import math
import torch

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')
print(f"Using device: {device}")

def adv_optimize_O_eps():
    """
    Adversarial GPU optimization of the capped octave-occupation functional:
      O_eps(v, mu) = sum_{m=1}^{M_eps} E_{(xi, eta) ~ mu} [
          min(1, (1 / r_m) * int_0^1 1_{r_m <= R_t < 2 r_m} |v_t(Phi_t(xi)) - v_t(Phi_t(eta))| dt)
      ]
    subject to unit L^1_t W^{1,1}_x budget int_0^1 ||D_x v(t)||_{L^1_F(T^2)} dt = 1!
    Test across increasing grid resolutions N = 32, 64, 128 and eps = 1/16, 1/32, 1/64, 1/128
    with T = 12 independent divergence-free velocity fields v_t = grad^perp H_t AND adversarial initial shifts!
    """
    for N in [32, 64, 128]:
        eps = 0.5 / N  # sub-grid scale!
        M_eps = int(round(math.log2(1.0 / eps)))
        T_steps = 12
        dt = 1.0 / T_steps

        # Grid points xi in [0, 1)^2
        gx = torch.arange(N, dtype=torch.float64, device=device) / N
        GX, GY = torch.meshgrid(gx, gx, indexing='ij')
        xi0 = torch.stack([GX.reshape(-1), GY.reshape(-1)], dim=-1)  # (N^2, 2)

        # Test multiple bistochastic couplings mu: (a) shift by (1/N, 0), (b) multi-scale block shifts!
        eta0 = xi0.clone()
        # Multi-scale dyadic block permutation on GX index:
        idx_x = torch.arange(N, device=device)
        perm_x = idx_x ^ 1  # nearest neighbor swap (distance 1/N = 2*eps)
        # Mix half with nearest-neighbor swap, quarter with ^2, eighth with ^4...
        IY = torch.arange(N, device=device)
        IX_grid, IY_grid = torch.meshgrid(idx_x, IY, indexing='ij')
        ix_flat = IX_grid.reshape(-1)
        iy_flat = IY_grid.reshape(-1)
        px_flat = ix_flat.clone()
        # Partition rows iy_flat dyadically across shifts 2^0, 2^1, ...
        row_cursor = 0
        for s in range(int(math.log2(N)) - 1):
            rows = max(1, N // (2 ** (s + 1)))
            m_row = (iy_flat >= row_cursor) & (iy_flat < row_cursor + rows)
            px_flat[m_row] = ix_flat[m_row] ^ (1 << s)
            row_cursor += rows
        px_flat[iy_flat >= row_cursor] = ix_flat[iy_flat >= row_cursor] ^ 1
        eta0 = torch.stack([px_flat.to(torch.float64) / N, iy_flat.to(torch.float64) / N], dim=-1)

        # Parameterize T_steps streamfunctions H_t on N x N grid (smooth spectral/FD gradient!)
        torch.manual_seed(7)
        H_param = (0.02 * torch.randn((T_steps, N, N), dtype=torch.float64, device=device)).detach().requires_grad_(True)
        opt = torch.optim.Adam([H_param], lr=0.03)

        best_val = 0.0
        for it in range(60):
            opt.zero_grad()
            # Finite-difference velocity v = (d_y H, -d_x H) and D_x v on N x N grid
            Hx = (torch.roll(H_param, -1, dims=1) - torch.roll(H_param, 1, dims=1)) * (0.5 * N)
            Hy = (torch.roll(H_param, -1, dims=2) - torch.roll(H_param, 1, dims=2)) * (0.5 * N)
            vx = Hy
            vy = -Hx
            v_dx_x = (torch.roll(vx, -1, dims=1) - vx) * N
            v_dx_y = (torch.roll(vx, -1, dims=2) - vx) * N
            v_dy_x = (torch.roll(vy, -1, dims=1) - vy) * N
            v_dy_y = (torch.roll(vy, -1, dims=2) - vy) * N
            frob = torch.sqrt(v_dx_x**2 + v_dx_y**2 + v_dy_x**2 + v_dy_y**2 + 1e-20)
            budget = frob.mean()  # average over t and x equals int_0^1 ||Dv_t||_{L^1_F} dt!
            scale = 1.0 / (budget + 1e-12)
            vx_s = vx * scale
            vy_s = vy * scale

            def interp_v(pts, vx_g, vy_g):
                # Bilinear periodic interpolation on [0, 1)^2
                u = (pts[:, 0] % 1.0) * N
                w = (pts[:, 1] % 1.0) * N
                i0 = torch.floor(u).long() % N
                j0 = torch.floor(w).long() % N
                i1 = (i0 + 1) % N
                j1 = (j0 + 1) % N
                fu = u - torch.floor(u)
                fw = w - torch.floor(w)
                w00 = (1 - fu) * (1 - fw)
                w10 = fu * (1 - fw)
                w01 = (1 - fu) * fw
                w11 = fu * fw
                ux = w00 * vx_g[i0, j0] + w10 * vx_g[i1, j0] + w01 * vx_g[i0, j1] + w11 * vx_g[i1, j1]
                uy = w00 * vy_g[i0, j0] + w10 * vy_g[i1, j0] + w01 * vy_g[i0, j1] + w11 * vy_g[i1, j1]
                return torch.stack([ux, uy], dim=-1)

            pxi = xi0.clone()
            peta = eta0.clone()
            acc = torch.zeros((M_eps, xi0.shape[0]), dtype=torch.float64, device=device)
            n_sub = 4
            dts = dt / n_sub
            for t_idx in range(T_steps):
                for _ in range(n_sub):
                    v1 = interp_v(pxi, vx_s[t_idx], vy_s[t_idx])
                    v2 = interp_v(peta, vx_s[t_idx], vy_s[t_idx])
                    dv = torch.sqrt(((v1 - v2) ** 2).sum(dim=-1) + 1e-24)
                    diff = pxi - peta
                    diff = diff - torch.round(diff)
                    R_t = torch.sqrt((diff ** 2).sum(dim=-1) + 1e-24) + eps
                    for m in range(1, M_eps + 1):
                        r_m = (2.0 ** m) * eps
                        # Smooth indicator for gradient flow + exact eval!
                        in_oct = ((R_t >= r_m) & (R_t < 2.0 * r_m)).to(torch.float64)
                        acc[m - 1] = acc[m - 1] + in_oct * dv * dts / r_m
                    pxi = (pxi + v1 * dts) % 1.0
                    peta = (peta + v2 * dts) % 1.0

            # Exact capped value + smooth soft-cap for optimization
            exact_val = torch.clamp(acc, max=1.0).sum(dim=0).mean().item()
            best_val = max(best_val, exact_val)
            soft_cap = torch.tanh(acc).sum(dim=0).mean()
            (-soft_cap).backward()
            opt.step()

        print(f"N={N:3d} (eps=1/{2*N:3d}, M_eps={M_eps}): max O_eps(v, mu) at unit L1_t W11_x budget = {best_val:.4f}")

if __name__ == '__main__':
    adv_optimize_O_eps()

import math
import torch
from scipy.optimize import linear_sum_assignment

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')

def test_eps_zero_Lsym():
    """
    Test the completely scale-free (eps = 0!) Symmetric Lusin-Kantorovich functional:
      2 * L^sym_0(Phi_1) = max_{mu in Pi(Leb, Leb)} E_{(xi, eta) ~ mu} [ log_+( |Phi_1(xi) - Phi_1(eta)| / |xi - eta| ) ]
    (where on the diagonal xi = eta, the ratio is |D Phi_1(xi)|_op)
    under unit L^1_t W^{1,1}_x budget int_0^1 ||D_x v(t)||_{L^1_F(T^2)} dt = 1,
    using exact Birkhoff-von Neumann Hungarian matching at every step of Adam ascent,
    across N = 12, 16, 20, 24, 28!
    """
    for N in [12, 16, 20, 24, 28]:
        T_steps = 10
        dt = 1.0 / T_steps
        M_pts = N * N
        gx = torch.arange(N, dtype=torch.float64, device=device) / N
        GX, GY = torch.meshgrid(gx, gx, indexing='ij')
        xi0 = torch.stack([GX.reshape(-1), GY.reshape(-1)], dim=-1)

        torch.manual_seed(99)
        H_param = (0.03 * torch.randn((T_steps, N, N), dtype=torch.float64, device=device)).detach().requires_grad_(True)
        opt = torch.optim.Adam([H_param], lr=0.04)

        diff0 = xi0.unsqueeze(1) - xi0.unsqueeze(0)
        diff0 = diff0 - torch.round(diff0)
        dist0 = torch.sqrt((diff0 ** 2).sum(dim=-1))
        diag_mask = torch.eye(M_pts, dtype=torch.bool, device=device)

        best_val = 0.0
        for it in range(40):
            opt.zero_grad()
            Hx = (torch.roll(H_param, -1, dims=1) - torch.roll(H_param, 1, dims=1)) * (0.5 * N)
            Hy = (torch.roll(H_param, -1, dims=2) - torch.roll(H_param, 1, dims=2)) * (0.5 * N)
            vx, vy = Hy, -Hx
            v_dx_x = (torch.roll(vx, -1, dims=1) - vx) * N
            v_dx_y = (torch.roll(vx, -1, dims=2) - vx) * N
            v_dy_x = (torch.roll(vy, -1, dims=1) - vy) * N
            v_dy_y = (torch.roll(vy, -1, dims=2) - vy) * N
            frob = torch.sqrt(v_dx_x**2 + v_dx_y**2 + v_dy_x**2 + v_dy_y**2 + 1e-20)
            scale = 1.0 / (frob.mean() + 1e-12)
            vx_s, vy_s = vx * scale, vy * scale

            def interp_v(pts, vx_g, vy_g):
                u = (pts[:, 0] % 1.0) * N
                w = (pts[:, 1] % 1.0) * N
                i0 = torch.floor(u).long() % N
                j0 = torch.floor(w).long() % N
                i1, j1 = (i0 + 1) % N, (j0 + 1) % N
                fu, fw = u - torch.floor(u), w - torch.floor(w)
                ux = (1-fu)*(1-fw)*vx_g[i0,j0] + fu*(1-fw)*vx_g[i1,j0] + (1-fu)*fw*vx_g[i0,j1] + fu*fw*vx_g[i1,j1]
                uy = (1-fu)*(1-fw)*vy_g[i0,j0] + fu*(1-fw)*vy_g[i1,j0] + (1-fu)*fw*vy_g[i0,j1] + fu*fw*vy_g[i1,j1]
                return torch.stack([ux, uy], dim=-1)

            pts = xi0.clone()
            n_sub = 4
            dts = dt / n_sub
            for t_idx in range(T_steps):
                for _ in range(n_sub):
                    v_all = interp_v(pts, vx_s[t_idx], vy_s[t_idx])
                    pts = (pts + v_all * dts) % 1.0

            diff1 = pts.unsqueeze(1) - pts.unsqueeze(0)
            diff1 = diff1 - torch.round(diff1)
            dist1 = torch.sqrt((diff1 ** 2).sum(dim=-1) + 1e-30)
            # Off-diagonal exact log_+(dist1 / dist0); zero out diagonal (since int log_+|DPhi_1| <= B = 1 separately!)
            ratio = torch.where(diag_mask, torch.ones_like(dist1), dist1 / (dist0 + 1e-30))
            K0 = torch.clamp(torch.log(ratio), min=0.0)

            with torch.no_grad():
                _, col = linear_sum_assignment(-K0.detach().cpu().numpy())
                rows = torch.arange(M_pts, device=device)
                val = K0[rows, torch.tensor(col, device=device)].mean().item()
                best_val = max(best_val, val)

            loss = -K0[rows, torch.tensor(col, device=device)].mean()
            loss.backward()
            opt.step()

        print(f"N={N:2d} (M={M_pts:3d} pts, eps=0!): max_mu 2*L^sym_0(Phi_1) = {best_val:.4f}")

if __name__ == '__main__':
    test_eps_zero_Lsym()

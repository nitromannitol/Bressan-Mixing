import math
import torch
from scipy.optimize import linear_sum_assignment
import numpy as np

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')
print(f"Using device: {device}")

def test_joint_v_and_optimal_mu():
    """
    Jointly optimize v_t (divergence-free on T_steps=10 slices, unit L^1_t W^{1,1}_x budget = 1)
    AGAINST THE EXACT WORST-CASE BISTOCHASTIC PERMUTATION COUPLING mu_* in Pi(Leb, Leb)
    (computed via exact Hungarian algorithm linear_sum_assignment on all M = N^2 grid cells!)
    for THREE functionals:
      1) Symmetric Lusin-Kantorovich:  2 * L^{sym}_eps(Phi_1) = max_mu E_mu[ log_+((|Phi_1(xi)-Phi_1(eta)|+eps)/(|xi-eta|+eps)) ]
      2) Capped Octave-Occupation:     max_mu O_eps(v, mu)
      3) Pathwise Max/Min Log-Ratio:   max_mu E_mu[ log( max_t R_t / min_t R_t ) ]
    Across N = 12, 16, 20, 24 (M = 144, 256, 400, 576 points => exact M x M pairwise trajectory matrix on GPU!).
    """
    for N in [12, 16, 20, 24]:
        eps = 0.25 / N
        M_eps = max(3, int(round(math.log2(1.0 / eps))))
        T_steps = 10
        dt = 1.0 / T_steps
        M_pts = N * N

        gx = torch.arange(N, dtype=torch.float64, device=device) / N
        GX, GY = torch.meshgrid(gx, gx, indexing='ij')
        xi0 = torch.stack([GX.reshape(-1), GY.reshape(-1)], dim=-1)  # (M_pts, 2)

        torch.manual_seed(123)
        H_param = (0.03 * torch.randn((T_steps, N, N), dtype=torch.float64, device=device)).detach().requires_grad_(True)
        opt = torch.optim.Adam([H_param], lr=0.04)

        best_Lsym = 0.0
        best_Oeps = 0.0
        best_MaxMin = 0.0

        for it in range(35):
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
            n_sub = 3
            dts = dt / n_sub
            # Track ALL M_pts x M_pts pairs simultaneously on GPU!
            diff0 = pts.unsqueeze(1) - pts.unsqueeze(0)
            diff0 = diff0 - torch.round(diff0)
            R0 = torch.sqrt((diff0 ** 2).sum(dim=-1) + 1e-24) + eps
            R_min = R0.clone()
            R_max = R0.clone()
            acc_oct = torch.zeros((M_eps, M_pts, M_pts), dtype=torch.float64, device=device)

            for t_idx in range(T_steps):
                for _ in range(n_sub):
                    v_all = interp_v(pts, vx_s[t_idx], vy_s[t_idx])  # (M_pts, 2)
                    dv_mat = torch.sqrt(((v_all.unsqueeze(1) - v_all.unsqueeze(0)) ** 2).sum(dim=-1) + 1e-24)
                    diff = pts.unsqueeze(1) - pts.unsqueeze(0)
                    diff = diff - torch.round(diff)
                    R_t = torch.sqrt((diff ** 2).sum(dim=-1) + 1e-24) + eps
                    R_min = torch.minimum(R_min, R_t)
                    R_max = torch.maximum(R_max, R_t)
                    for m in range(1, M_eps + 1):
                        r_m = (2.0 ** m) * eps
                        in_oct = ((R_t >= r_m) & (R_t < 2.0 * r_m)).to(torch.float64)
                        acc_oct[m - 1] = acc_oct[m - 1] + in_oct * dv_mat * dts / r_m
                    pts = (pts + v_all * dts) % 1.0

            diff1 = pts.unsqueeze(1) - pts.unsqueeze(0)
            diff1 = diff1 - torch.round(diff1)
            R1 = torch.sqrt((diff1 ** 2).sum(dim=-1) + 1e-24) + eps
            R_min = torch.minimum(R_min, R1)
            R_max = torch.maximum(R_max, R1)

            K_Lsym = torch.clamp(torch.log(R1 / R0), min=0.0)
            K_Oeps = torch.clamp(acc_oct, max=1.0).sum(dim=0)
            K_MaxMin = torch.log(R_max / R_min)

            # Exact Birkhoff-von Neumann optimal coupling mu_* via Hungarian algorithm!
            with torch.no_grad():
                _, col_L = linear_sum_assignment(-K_Lsym.detach().cpu().numpy())
                _, col_O = linear_sum_assignment(-K_Oeps.detach().cpu().numpy())
                _, col_M = linear_sum_assignment(-K_MaxMin.detach().cpu().numpy())
                rows = torch.arange(M_pts, device=device)
                val_L = K_Lsym[rows, torch.tensor(col_L, device=device)].mean().item()
                val_O = K_Oeps[rows, torch.tensor(col_O, device=device)].mean().item()
                val_M = K_MaxMin[rows, torch.tensor(col_M, device=device)].mean().item()
                best_Lsym = max(best_Lsym, val_L)
                best_Oeps = max(best_Oeps, val_O)
                best_MaxMin = max(best_MaxMin, val_M)

            # Ascend on soft O_eps + MaxMin on the exact optimal matching col_O!
            soft_O = torch.tanh(acc_oct).sum(dim=0)[rows, torch.tensor(col_O, device=device)].mean()
            loss = -(soft_O + 0.5 * K_MaxMin[rows, torch.tensor(col_M, device=device)].mean())
            loss.backward()
            opt.step()

        print(f"N={N:2d} (eps=1/{4*N:2d}, M_eps={M_eps}): max_mu 2*L^sym={best_Lsym:.4f} | max_mu O_eps={best_Oeps:.4f} | max_mu log(R_max/R_min)={best_MaxMin:.4f}")

if __name__ == '__main__':
    test_joint_v_and_optimal_mu()

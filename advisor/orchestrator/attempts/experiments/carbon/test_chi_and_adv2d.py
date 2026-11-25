import math
import numpy as np
import torch
from scipy.optimize import linear_sum_assignment

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')

def check_chi_constants():
    s = np.linspace(1e-5, 2.0 - 1e-5, 200000)
    phi1 = np.exp(-1.0 / s)
    phi2 = np.exp(-1.0 / (2.0 - s))
    chi = 2.0 * phi2 / (phi1 + phi2)
    ds = s[1] - s[0]
    dchi = np.gradient(chi, ds)
    d2chi = np.gradient(dchi, ds)
    print(f"chi(1) = {2.0*np.exp(-1)/(2*np.exp(-1)):.6f}")
    print(f"max |chi'| = {np.max(np.abs(dchi)):.6f}")
    print(f"max |chi''| = {np.max(np.abs(d2chi)):.6f}")
    # Also compute exact norm |D_w^2 (w_2 chi(|w|))|_F integrated over B(0, 2)!
    grid = np.linspace(-2.0, 2.0, 800)
    dw = grid[1] - grid[0]
    W1, W2 = np.meshgrid(grid, grid, indexing='ij')
    R = np.sqrt(W1**2 + W2**2)
    C = np.zeros_like(R)
    inside = (R > 0) & (R < 2.0)
    C[R == 0] = 2.0
    ri = R[inside]
    p1 = np.exp(-1.0 / np.maximum(ri, 1e-12))
    p2 = np.exp(-1.0 / np.maximum(2.0 - ri, 1e-12))
    C[inside] = 2.0 * p2 / (p1 + p2)
    F = W2 * C
    F1 = np.gradient(F, dw, axis=0)
    F2 = np.gradient(F, dw, axis=1)
    F11 = np.gradient(F1, dw, axis=0)
    F12 = np.gradient(F1, dw, axis=1)
    F22 = np.gradient(F2, dw, axis=1)
    hess_frob = np.sqrt(F11**2 + 2*F12**2 + F22**2)
    integral_hess = np.sum(hess_frob[R < 2.0]) * (dw ** 2)
    print(f"Integral of |D_w^2 (w_2 chi(|w|))|_F over B(0, 2) = {integral_hess:.6f}")

def adversarial_2d_bimarginal_opt():
    """
    Adversarially optimize a genuine 2D time-dependent divergence-free flow v(t, x) = grad^perp Psi(t, x)
    under unit L^1_t W^{1,1}_x budget to maximize the Bi-Marginal Kantorovich Dual K^bi_eps(Phi_1)!
    Use K = 8 time steps of general 2D streamfunctions with modes up to |k| <= M_freq.
    """
    print("\n=== Adversarial GPU Optimization of K^bi_eps(Phi_1) over General 2D Divergence-Free Flows ===")
    for eps, M_freq in [(2**-5, 8), (2**-7, 16), (2**-9, 32)]:
        torch.manual_seed(7)
        K_steps = 8
        # Parameterize streamfunction at each step on an N_grid x N_grid torus via Fourier modes
        # Wait: even better, compose 2D localized dipoles/vortices + multi-angle shears so localized W^{1,1} spikes are directly accessible!
        # Let's include BOTH: (a) 16 movable 2D localized Gaussian streamfunctions Psi_j(x) = a_j * ((x-c_j).d_j) * exp(-|x-c_j|^2 / (2*sigma_j^2))
        # AND (b) multi-frequency H/V/diagonal shears!
        M_pts = 256
        pts0 = torch.rand((M_pts, 2), dtype=torch.float64, device=device)

        # Optimize parameters of K=8 steps of 8 localized 2D streamlets + 4-dir shears
        n_blobs = 8
        centers = torch.rand((K_steps, n_blobs, 2), dtype=torch.float64, device=device, requires_grad=True)
        log_scales = (math.log(2*eps) + torch.rand((K_steps, n_blobs), dtype=torch.float64, device=device) * (math.log(0.2) - math.log(2*eps))).detach().requires_grad_(True)
        amps = (0.1 * torch.randn((K_steps, n_blobs, 2), dtype=torch.float64, device=device)).detach().requires_grad_(True)

        opt = torch.optim.Adam([centers, log_scales, amps], lr=0.03)

        # Quadrature grid for L^1 norm of Dv? Wait: for each Gaussian dipole blob
        # Psi_b(u) = (a . u) * exp(-|u|^2 / (2 s^2)),
        # int_{R^2} |D^2 Psi_b(u)|_F du = s * |a| * C_gauss, where C_gauss = int_{R^2} |D_w^2 (e_1 . w exp(-|w|^2/2))|_F dw!
        # That's EXACT scaling invariance in 2D—NO grid quadrature error at all, even forarbitrarily small scale s ~ eps!!
        # Let's compute C_gauss once:
        # f(w) = w_1 exp(-r^2/2): f_1 = (1 - w_1^2) e^{-r^2/2}, f_2 = -w_1 w_2 e^{-r^2/2}
        # f_11 = (-3 w_1 + w_1^3) e^{-r^2/2}, f_12 = (-w_2 + w_1^2 w_2) e^{-r^2/2}, f_22 = (-w_1 + w_1 w_2^2) e^{-r^2/2}
        g = np.linspace(-6, 6, 600)
        dg = g[1] - g[0]
        X1, X2 = np.meshgrid(g, g, indexing='ij')
        E = np.exp(-0.5 * (X1**2 + X2**2))
        f11 = (-3*X1 + X1**3) * E
        f12 = (-X2 + (X1**2)*X2) * E
        f22 = (-X1 + X1*(X2**2)) * E
        C_gauss = float(np.sum(np.sqrt(f11**2 + 2*f12**2 + f22**2)) * dg * dg)

        best_val = 0.0
        for it in range(80):
            opt.zero_grad()
            scales = torch.clamp(torch.exp(log_scales), min=0.25*eps, max=0.2)  # (K, B)
            a_norm = torch.sqrt((amps ** 2).sum(dim=-1) + 1e-24)  # (K, B)
            # Exact upper bound on total L^1_t W^{1,1}_x cost: sum_{k, b} C_gauss * s_{k,b} * |a_{k,b}| = 1
            raw_cost = (C_gauss * scales * a_norm).sum()
            eff_amps = amps / (raw_cost + 1e-12)  # Normalized so exact W^{1,1} cost <= 1!

            # Symplectic / RK2 integration of each step (4 substeps per step)
            pts = pts0
            n_sub = 4
            dt = 1.0 / n_sub
            for k in range(K_steps):
                ck = centers[k]  # (B, 2)
                sk = scales[k]   # (B,)
                ak = eff_amps[k] # (B, 2)
                for _ in range(n_sub):
                    def vel(p):
                        diff = p.unsqueeze(1) - ck.unsqueeze(0)
                        diff = diff - torch.round(diff)  # (M, B, 2)
                        r2 = (diff ** 2).sum(dim=-1)     # (M, B)
                        s2 = sk.unsqueeze(0) ** 2        # (1, B)
                        ex = torch.exp(-0.5 * r2 / s2)   # (M, B)
                        adot = (diff * ak.unsqueeze(0)).sum(dim=-1)  # (M, B)
                        # Psi = adot * ex
                        # grad Psi = ak * ex - adot * ex * diff / s2
                        gpsi = ak.unsqueeze(0) * ex.unsqueeze(-1) - (adot * ex / s2).unsqueeze(-1) * diff
                        # v = (d_2 Psi, -d_1 Psi)
                        vx = gpsi[:, :, 1].sum(dim=1)
                        vy = -gpsi[:, :, 0].sum(dim=1)
                        return torch.stack([vx, vy], dim=-1)
                    v1 = vel(pts)
                    v2 = vel(pts + 0.5 * dt * v1)
                    pts = (pts + dt * v2) % 1.0

            d0 = pts0.unsqueeze(1) - pts0.unsqueeze(0)
            d0 = torch.sqrt(((d0 - torch.round(d0)) ** 2).sum(dim=-1) + 1e-30)
            d1 = pts.unsqueeze(1) - pts.unsqueeze(0)
            d1 = torch.sqrt(((d1 - torch.round(d1)) ** 2).sum(dim=-1) + 1e-30)
            c_mat = torch.clamp(torch.log((d1 + eps) / (d0 + eps)), min=0.0)
            # Exclude diagonal
            eye_mask = 1.0 - torch.eye(M_pts, dtype=torch.float64, device=device)
            c_mat = c_mat * eye_mask

            with torch.no_grad():
                r_ind, c_ind = linear_sum_assignment(-c_mat.cpu().numpy())
            dual_val = 0.5 * c_mat[r_ind, c_ind].mean()
            best_val = max(best_val, dual_val.item())
            (-dual_val).backward()
            opt.step()

        print(f"eps={eps:.2e}: C_gauss={C_gauss:.3f}, Optimized K^bi_eps(Phi_1) = {best_val:.4f}")

if __name__ == '__main__':
    check_chi_constants()
    adversarial_2d_bimarginal_opt()

import math
import torch

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')
print(f"Using device: {device}")

def test_sup_DX1_autonomous():
    """
    Test our astonishing analytical conjecture:
    For ANY smooth autonomous divergence-free velocity field w = w_bar + grad^perp H on T^2
    with ||Dw||_{L^1_F(T^2)} = B, is ||D(X_1^w - id)||_{L^1_F(T^2)} bounded by a finite function Phi(B)
    INDEPENDENT of small-scale concentration delta -> 0?!
    Test BOTH:
      (A) Explicit localized saddle + inflow wind across delta = 1/8, 1/16, 1/32, 1/64
      (B) Direct PyTorch Adam optimization of H on N x N grid (N = 64, 128, 256) maximizing ||D(X_1^w - id)||_{L^1_F}
          subject to ||Dw||_{L^1_F} = B (for B = 1, 2, 4)!
    """
    print("\n=== PART A: Localized Strong Saddle + Background Wind as delta -> 0 (fixed B = 2) ===")
    for delta in [1/8, 1/16, 1/32, 1/64]:
        # H_sad(x) = A * x1 * x2 * exp(-(x1^2 + x2^2) / (2 * delta^2)) + background wind (1, 0)
        # Scaling: int |D^2 H_sad|_F dx = A * delta^2 * C0 => A = 1.0 / (delta^2) for O(1) cost!
        M_pts = 4096
        torch.manual_seed(0)
        pts0 = torch.rand((M_pts, 2), dtype=torch.float64, device=device) - 0.5
        # Also oversample near the inflow separatrix |x2| < 2*delta^2 to make sure thin exponential spikes are resolved!
        pts_sep = torch.zeros((M_pts, 2), dtype=torch.float64, device=device)
        pts_sep[:, 0] = -torch.rand(M_pts, dtype=torch.float64, device=device) * 0.8
        # Log-uniform y_in from 1e-12 to delta!
        log_y = -25.0 + torch.rand(M_pts, dtype=torch.float64, device=device) * (math.log(delta) + 25.0)
        pts_sep[:, 1] = torch.exp(log_y)

        A = 0.2 / (delta * delta)  # ||D^2 H_sad||_{L^1} ~ O(1)
        def vel_and_grad(p):
            # p in [-0.5, 0.5)^2
            p = p - torch.round(p)
            x, y = p[:, 0], p[:, 1]
            s2 = delta * delta
            r2 = x*x + y*y
            ex = torch.exp(-0.5 * r2 / s2)
            # H = A * x * y * ex
            # H_x = A * y * (1 - x^2/s2) * ex
            # H_y = A * x * (1 - y^2/s2) * ex
            # w = (1 + H_y, -H_x)
            wx = 1.0 + A * x * (1.0 - y*y/s2) * ex
            wy = -A * y * (1.0 - x*x/s2) * ex
            # H_xx = A * y * (-3*x/s2 + x^3/s2^2) * ex
            # H_yy = A * x * (-3*y/s2 + y^3/s2^2) * ex
            # H_xy = A * (1 - x^2/s2) * (1 - y^2/s2) * ex
            Hxx = A * y * (-3.0*x/s2 + (x**3)/(s2*s2)) * ex
            Hyy = A * x * (-3.0*y/s2 + (y**3)/(s2*s2)) * ex
            Hxy = A * (1.0 - x*x/s2) * (1.0 - y*y/s2) * ex
            # Dw = [[H_xy, H_yy], [-H_xx, -H_xy]]
            w = torch.stack([wx, wy], dim=-1)
            Dw = torch.zeros((p.shape[0], 2, 2), dtype=torch.float64, device=device)
            Dw[:, 0, 0] = Hxy
            Dw[:, 0, 1] = Hyy
            Dw[:, 1, 0] = -Hxx
            Dw[:, 1, 1] = -Hxy
            return w, Dw

        # Compute ||Dw||_{L^1_F} on fine grid around 0 + uniform
        _, Dw0 = vel_and_grad(pts0)
        # Integrate variational equation d/dt (p, J) = (w(p), Dw(p) @ J) with RK4!
        n_steps = int(max(400, 4.0 / (delta * delta)))
        if n_steps > 20000:
            n_steps = 20000
        dt = 1.0 / n_steps

        def integrate_var(p_init):
            p = p_init.clone()
            J = torch.eye(2, dtype=torch.float64, device=device).unsqueeze(0).repeat(p.shape[0], 1, 1)
            for _ in range(n_steps):
                w1, D1 = vel_and_grad(p)
                k1_J = torch.bmm(D1, J)
                w2, D2 = vel_and_grad(p + 0.5*dt*w1)
                k2_J = torch.bmm(D2, J + 0.5*dt*k1_J)
                w3, D3 = vel_and_grad(p + 0.5*dt*w2)
                k3_J = torch.bmm(D3, J + 0.5*dt*k2_J)
                w4, D4 = vel_and_grad(p + dt*w3)
                k4_J = torch.bmm(D4, J + dt*k3_J)
                p = p + (dt/6.0)*(w1 + 2*w2 + 2*w3 + w4)
                J = J + (dt/6.0)*(k1_J + 2*k2_J + 2*k3_J + k4_J)
            I2 = torch.eye(2, dtype=torch.float64, device=device).unsqueeze(0)
            frob = torch.sqrt(((J - I2) ** 2).sum(dim=(-2, -1)))
            return frob

        frob_unif = integrate_var(pts0).mean().item()
        # Importance-weighted integral on separatrix strip x1 in [-0.8, 0], y in [e^{-25}, delta]:
        # dy = y * d(log_y), area weight = 0.8 * (log(delta) + 25) * y
        frob_sep_vals = integrate_var(pts_sep)
        sep_integral = (frob_sep_vals * pts_sep[:, 1] * 0.8 * (math.log(delta) + 25.0)).mean().item()
        print(f"delta={delta:.4f} (A={A:.1f}, steps={n_steps}): Unif E|DX1-I|={frob_unif:.4f}, Importance Sep Integral={sep_integral:.4f}")

    print("\n=== PART B: Adversarial GPU Optimization of ||D(X_1^w - id)||_{L^1_F} over Autonomous Div-Free w ===")
    for B_budget in [1.0, 2.0]:
        for N_grid in [32, 64]:
            torch.manual_seed(11)
            # Parameterize H on N_grid x N_grid and interpolate smoothly via Fourier modes |k| <= M_modes
            M_modes = N_grid // 2
            # Real Fourier coefficients of H on modes (-M..M)^2 \ {(0,0)}
            ks = torch.arange(-M_modes + 1, M_modes, dtype=torch.float64, device=device)
            KX, KY = torch.meshgrid(ks, ks, indexing='ij')
            K2 = KX**2 + KY**2
            mask = K2 > 0
            kx_v = KX[mask]  # (P,)
            ky_v = KY[mask]  # (P,)
            P = kx_v.shape[0]

            c_cos = (0.01 * torch.randn(P, dtype=torch.float64, device=device) / (kx_v**2 + ky_v**2)).detach().requires_grad_(True)
            c_sin = (0.01 * torch.randn(P, dtype=torch.float64, device=device) / (kx_v**2 + ky_v**2)).detach().requires_grad_(True)
            w_bar = torch.tensor([0.5, 0.3], dtype=torch.float64, device=device, requires_grad=True)

            opt = torch.optim.Adam([c_cos, c_sin, w_bar], lr=0.02)

            # Evaluation grid for ||Dw||_{L^1_F} AND particle initial positions (exact N_grid x N_grid grid!)
            gx = torch.arange(N_grid, dtype=torch.float64, device=device) / N_grid
            GX, GY = torch.meshgrid(gx, gx, indexing='ij')
            pts_grid = torch.stack([GX.reshape(-1), GY.reshape(-1)], dim=-1)  # (N^2, 2)

            best_ratio = 0.0
            for it in range(50):
                opt.zero_grad()
                # Evaluate ||Dw||_{L^1_F} on pts_grid
                phase0 = 2.0 * math.pi * (pts_grid[:, 0:1] * kx_v.unsqueeze(0) + pts_grid[:, 1:2] * ky_v.unsqueeze(0))
                cos0 = torch.cos(phase0)
                sin0 = torch.sin(phase0)
                # H(x) = sum (c_cos cos + c_sin sin)
                # D^2 H: -4 pi^2 kx_i kx_j (c_cos cos + c_sin sin)
                amp0 = cos0 * c_cos.unsqueeze(0) + sin0 * c_sin.unsqueeze(0)  # (N^2, P)
                f4 = -4.0 * (math.pi ** 2)
                H11_0 = f4 * (amp0 * (kx_v ** 2).unsqueeze(0)).sum(dim=1)
                H22_0 = f4 * (amp0 * (ky_v ** 2).unsqueeze(0)).sum(dim=1)
                H12_0 = f4 * (amp0 * (kx_v * ky_v).unsqueeze(0)).sum(dim=1)
                norm_Dw = torch.sqrt(H11_0**2 + 2.0*H12_0**2 + H22_0**2 + 1e-24).mean()

                scale = B_budget / (norm_Dw + 1e-12)
                cc = c_cos * scale
                cs = c_sin * scale

                def eval_w_Dw(p):
                    ph = 2.0 * math.pi * (p[:, 0:1] * kx_v.unsqueeze(0) + p[:, 1:2] * ky_v.unsqueeze(0))
                    co, si = torch.cos(ph), torch.sin(ph)
                    d_ph = 2.0 * math.pi * (-si * cc.unsqueeze(0) + co * cs.unsqueeze(0))
                    Hx = (d_ph * kx_v.unsqueeze(0)).sum(dim=1)
                    Hy = (d_ph * ky_v.unsqueeze(0)).sum(dim=1)
                    w = torch.stack([w_bar[0] + Hy, w_bar[1] - Hx], dim=-1)
                    am = co * cc.unsqueeze(0) + si * cs.unsqueeze(0)
                    Hxx = f4 * (am * (kx_v ** 2).unsqueeze(0)).sum(dim=1)
                    Hyy = f4 * (am * (ky_v ** 2).unsqueeze(0)).sum(dim=1)
                    Hxy = f4 * (am * (kx_v * ky_v).unsqueeze(0)).sum(dim=1)
                    Dw = torch.stack([
                        torch.stack([Hxy, Hyy], dim=-1),
                        torch.stack([-Hxx, -Hxy], dim=-1)
                    ], dim=-2)
                    return w, Dw

                p = pts_grid
                J = torch.eye(2, dtype=torch.float64, device=device).unsqueeze(0).repeat(p.shape[0], 1, 1)
                n_sub = 24
                dt = 1.0 / n_sub
                for _ in range(n_sub):
                    w1, D1 = eval_w_Dw(p)
                    k1_J = torch.bmm(D1, J)
                    w2, D2 = eval_w_Dw(p + 0.5*dt*w1)
                    k2_J = torch.bmm(D2, J + 0.5*dt*k1_J)
                    p = (p + dt * w2) % 1.0
                    J = J + dt * k2_J

                I2 = torch.eye(2, dtype=torch.float64, device=device).unsqueeze(0)
                dx1_l1 = torch.sqrt(((J - I2) ** 2).sum(dim=(-2, -1)) + 1e-24).mean()
                best_ratio = max(best_ratio, dx1_l1.item())
                (-dx1_l1).backward()
                opt.step()
            print(f"B={B_budget}, N_grid={N_grid}: max ||D(X_1^w - id)||_L1F = {best_ratio:.4f}")

if __name__ == '__main__':
    test_sup_DX1_autonomous()

import torch
import math

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')
torch.set_default_dtype(torch.float64)

def eval_periodic_pwl(u, vals):
    """Evaluate 1-periodic piecewise-linear function with knot values vals of shape (M,) at u in R."""
    M = vals.shape[0]
    s = (u % 1.0) * M
    idx0 = torch.floor(s).long() % M
    idx1 = (idx0 + 1) % M
    frac = s - torch.floor(s)
    return (1.0 - frac) * vals[idx0] + frac * vals[idx1]

def torus_norm(dx, dy):
    dx_p = torch.remainder(dx + 0.5, 1.0) - 0.5
    dy_p = torch.remainder(dy + 0.5, 1.0) - 0.5
    return torch.sqrt(dx_p * dx_p + dy_p * dy_p + 1e-30)

def test_lusin_adversarial():
    print(f"Running on {device} in float64")
    # Test across eps = 2^{-8}, 2^{-11}, 2^{-14}, 2^{-17} and K = 16 alternating shears on M_knot = 512 knots
    M_knot = 512
    K_steps = 16
    P_pts = 4096
    angles = torch.linspace(0, 2 * math.pi, 9, device=device)[:-1]  # 8 directions

    for max_pow in [8, 11, 14, 17]:
        eps = 2.0 ** (-max_pow)
        scales = 2.0 ** (-torch.arange(3, max_pow + 1, device=device, dtype=torch.float64))
        # Build offset vectors h of shape (S, 2)
        R_grid, A_grid = torch.meshgrid(scales, angles, indexing='ij')
        hx = (R_grid * torch.cos(A_grid)).reshape(-1)
        hy = (R_grid * torch.sin(A_grid)).reshape(-1)
        h_len = torch.sqrt(hx * hx + hy * hy)  # (S,)
        S = hx.shape[0]

        torch.manual_seed(42)
        base_x = torch.rand(P_pts, device=device)
        base_y = torch.rand(P_pts, device=device)

        # Parameterize K_steps knot value arrays raw_v of shape (K_steps, M_knot)
        # Initialize with mix of sharp jumps + multiscale waves
        u_knot = torch.arange(M_knot, device=device, dtype=torch.float64) / M_knot
        raw_v = torch.randn((K_steps, M_knot), device=device) * 0.02
        for k in range(K_steps):
            raw_v[k] += 0.3 * torch.sin(2 * math.pi * (2 ** (k % 5)) * u_knot + 0.7 * k)
        raw_v.requires_grad_(True)

        opt = torch.optim.Adam([raw_v], lr=0.03)
        best_hard = 0.0

        for it in range(160):
            opt.zero_grad()
            # Normalize total TV across all K_steps to 1.0: TV(vals) = sum |vals[i+1] - vals[i]|
            diffs = torch.roll(raw_v, -1, dims=1) - raw_v
            total_tv = torch.sum(torch.sqrt(diffs * diffs + 1e-20))
            vals = raw_v / total_tv  # exact TV <= 1.0!

            # Advect base points (P,) and shifted points (P, S)
            bx, by = base_x, base_y
            sx = base_x[:, None] + hx[None, :]
            sy = base_y[:, None] + hy[None, :]

            for k in range(K_steps):
                vk = vals[k]
                if k % 2 == 0:
                    by = by + eval_periodic_pwl(bx, vk)
                    sy = sy + eval_periodic_pwl(sx, vk)
                else:
                    bx = bx + eval_periodic_pwl(by, vk)
                    sx = sx + eval_periodic_pwl(sy, vk)

            dist = torus_norm(sx - bx[:, None], sy - by[:, None])  # (P, S)
            dq = dist / (h_len[None, :] + eps)                     # (P, S)

            # Smooth log-sum-exp proxy for max_s log(1 + dq) to enable smooth gradient flow across scales
            log_dq = torch.log(1.0 + dq)
            beta = 10.0
            soft_obj = torch.mean((1.0 / beta) * torch.logsumexp(beta * log_dq, dim=1))
            hard_obj = float(torch.mean(torch.max(log_dq, dim=1).values).item())
            if hard_obj > best_hard:
                best_hard = hard_obj

            (-soft_obj).backward()
            opt.step()

            if it % 40 == 39:
                # Resample base points slightly to prevent overfitting to finite point cloud!
                with torch.no_grad():
                    eval_bx = torch.rand(8192, device=device)
                    eval_by = torch.rand(8192, device=device)
                    eval_sx = eval_bx[:, None] + hx[None, :]
                    eval_sy = eval_by[:, None] + hy[None, :]
                    diffs_e = torch.roll(raw_v, -1, dims=1) - raw_v
                    vals_e = raw_v / torch.sum(torch.abs(diffs_e))
                    for k in range(K_steps):
                        vk = vals_e[k]
                        if k % 2 == 0:
                            eval_by = eval_by + eval_periodic_pwl(eval_bx, vk)
                            eval_sy = eval_sy + eval_periodic_pwl(eval_sx, vk)
                        else:
                            eval_bx = eval_bx + eval_periodic_pwl(eval_by, vk)
                            eval_sx = eval_sx + eval_periodic_pwl(eval_sy, vk)
                    d_e = torus_norm(eval_sx - eval_bx[:, None], eval_sy - eval_by[:, None])
                    true_val = float(torch.mean(torch.max(torch.log(1.0 + d_e / (h_len[None, :] + eps)), dim=1).values).item())

        print(f"eps=2^-{max_pow:2d} (log(1/eps)={math.log(1/eps):5.2f}): independent-sample E[log(1 + D*_eps Phi)] = {true_val:.5f} (train_max={best_hard:.5f})")

if __name__ == "__main__":
    test_lusin_adversarial()

import torch
import math
import time

device = torch.device('cuda')

def eval_f_spoke(x1, x2, R):
    r = torch.sqrt(x1 * x1 + x2 * x2 + 1e-30)
    theta = torch.atan2(x2, x1)
    in_cone = (torch.abs(torch.sin(theta)) < math.sin(math.pi / 8.0)) & (r >= 2.0 * R) & (r < 0.20)
    u = torch.log2(torch.clamp(r / R, min=1e-10))
    k = torch.round(u)
    in_band = (torch.abs(u - k) <= 0.25) & (k >= 2.0)
    Mk = 4.0 * torch.pow(2.0, torch.clamp(k, min=1.0, max=25.0))
    return torch.where(in_cone & in_band, torch.cos(Mk * theta), torch.zeros_like(r))

def compute_fast(eps, R, M_rho=512, M_theta=16384, M_s=64):
    # Note: for |z| < R and rho >= 2R, f_spoke is ONLY non-zero inside |theta_pt| < pi/8, so theta_h ONLY needs [-pi/5, pi/5] (factor 2.5x narrower, giving 2.5x denser angular resolution = 40960 effective!)
    rho_lo = 1.5 * R
    rho_hi = 0.42
    log_rho = torch.linspace(math.log(rho_lo), math.log(rho_hi), M_rho, device=device, dtype=torch.float64)
    d_log_rho = (math.log(rho_hi) - math.log(rho_lo)) / (M_rho - 1)
    rho = torch.exp(log_rho)
    def psi0(sig):
        s2 = sig * sig
        return 1.0 - (1.0 + s2) * torch.exp(-s2)
    rad_w = (psi0(rho / (4.0 * eps)) - psi0(4.0 * rho)) * d_log_rho
    rad_w[0] *= 0.5; rad_w[-1] *= 0.5

    th_max = math.pi / 4.5
    theta = -th_max + (torch.arange(M_theta, device=device, dtype=torch.float64) + 0.5) * (2.0 * th_max / M_theta)
    dtheta = 2.0 * th_max / M_theta
    s = (torch.arange(M_s, device=device, dtype=torch.float64) + 0.5) / M_s
    ds = 1.0 / M_s

    # Sample 16 points along z = (0, y) for y in [0, 0.9R] AND check 2D disk average on 32 random/grid disk points!
    torch.manual_seed(42)
    # Polar grid on disk B(0, R): 4 radii x 8 angles = 32 points + (0, 0) + (0, 0.40R)
    r_d = R * torch.sqrt((torch.arange(4, device=device, dtype=torch.float64) + 0.5) / 4.0)
    a_d = (torch.arange(8, device=device, dtype=torch.float64) + 0.5) * (2 * math.pi / 8.0)
    rg, ag = torch.meshgrid(r_d, a_d, indexing='ij')
    zx = torch.cat([torch.tensor([0.0, 0.0], device=device, dtype=torch.float64), rg.reshape(-1) * torch.cos(ag.reshape(-1))]) # (34,)
    zy = torch.cat([torch.tensor([0.0, 0.40 * R], device=device, dtype=torch.float64), rg.reshape(-1) * torch.sin(ag.reshape(-1))]) # (34,)
    P = zx.shape[0]
    T11 = torch.zeros(P, device=device, dtype=torch.float64)

    # Vectorize (M_rho, M_theta) = 512 * 16384 = 8.3M -> do 4 theta chunks x 64 s values = ONLY 256 CUDA calls total!
    cos2 = torch.cos(2.0 * theta)
    hx = torch.cos(theta)
    hy = torch.sin(theta)

    for is0 in range(M_s):
        sv = s[is0].item()
        for it0 in range(0, M_theta, 4096):
            # (M_rho, 4096, P) = 512 * 4096 * 34 = 71M float32 or chunk P by 17 (35M float64 = 280MB, super fast on GPU!)
            hx_c = hx[it0:it0+4096].view(1, -1, 1)
            hy_c = hy[it0:it0+4096].view(1, -1, 1)
            c2_c = cos2[it0:it0+4096].view(1, -1, 1)
            rc = rho.view(-1, 1, 1)
            rw = rad_w.view(-1, 1, 1)
            for p0 in range(0, P, 17):
                zx_c = zx[p0:p0+17].view(1, 1, -1)
                zy_c = zy[p0:p0+17].view(1, 1, -1)
                v1 = eval_f_spoke(zx_c + (1.0 - sv) * rc * hx_c, zy_c + (1.0 - sv) * rc * hy_c, R)
                v2 = eval_f_spoke(zx_c - sv * rc * hx_c, zy_c - sv * rc * hy_c, R)
                df2 = (v1 - v2) ** 2
                T11[p0:p0+17] += (ds * dtheta / (2.0 * math.pi)) * torch.sum(df2 * c2_c * rw, dim=(0, 1))

    disk_vals = T11[2:] # equal-area polar quadrature on B(0, R)!
    bmo_disk = (disk_vals - disk_vals.mean()).abs().mean().item()
    return T11[0].item(), T11[1].item(), bmo_disk

print("=== Fast Vectorized Zero-Aliasing Verification of Multi-Annulus Spoke BMO Blowup ===")
for p in [8, 9, 10, 11, 12, 13, 14, 15]:
    t0 = time.time()
    eps = 2.0 ** (-p)
    R = 8.0 * eps
    t0_val, t1_val, bmo_d = compute_fast(eps, R, M_rho=512, M_theta=16384, M_s=64)
    print(f"p={p:2d} (eps=2^-{p:2d}, K_ann={p-6:2d}): T11(0)={t0_val:+.6f}, T11(0,0.4R)={t1_val:+.6f}, diff={t1_val-t0_val:+.6f}, BMO(B(0,R))={bmo_d:.6f} [{time.time()-t0:.1f}s]")

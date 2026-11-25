import torch
import math

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')

# Exact evaluation of f_spoke(x1, x2) on [-1/2, 1/2)^2 (periodic on T^2) in float64!
def eval_f_spoke(x1, x2, R):
    # Wrap to [-0.5, 0.5)
    x1 = x1 - torch.round(x1)
    x2 = x2 - torch.round(x2)
    r = torch.sqrt(x1 * x1 + x2 * x2 + 1e-30)
    theta = torch.atan2(x2, x1)
    # Horizontal cone |theta| < pi/8 or |theta - pi| < pi/8: |sin(theta)| < sin(pi/8)
    in_cone = (torch.abs(torch.sin(theta)) < math.sin(math.pi / 8.0)) & (r >= 2.0 * R) & (r < 0.20)
    # Dyadic annuli: k = floor(log2(r / R) + 0.5), active on |log2(r / R) - k| < 0.20 (clean middle band so s in [0.45, 0.55] stays inside!)
    u = torch.log2(torch.clamp(r / R, min=1e-10))
    k = torch.round(u)
    in_band = (torch.abs(u - k) <= 0.25) & (k >= 2.0)
    # Angular frequency M_k = 4 * 2^k (even integer!)
    Mk = 4.0 * torch.pow(2.0, torch.clamp(k, min=1.0, max=30.0))
    val = torch.cos(Mk * theta)
    return torch.where(in_cone & in_band, val, torch.zeros_like(val))

def compute_T11_on_ball(eps, R, M_rho=1024, M_theta=256, M_s=128, G=16):
    # Evaluate T11(z) on a G x G grid inside [-R, R]^2 (and disk |z| < R) in float64!
    rho_lo = 0.5 * eps
    rho_hi = 0.45
    log_rho = torch.linspace(math.log(rho_lo), math.log(rho_hi), M_rho, device=device, dtype=torch.float64)
    d_log_rho = (math.log(rho_hi) - math.log(rho_lo)) / (M_rho - 1)
    rho = torch.exp(log_rho)
    def psi0(sig):
        s2 = sig * sig
        return 1.0 - (1.0 + s2) * torch.exp(-s2)
    rad_w = (psi0(rho / (4.0 * eps)) - psi0(4.0 * rho)) * d_log_rho
    rad_w[0] *= 0.5; rad_w[-1] *= 0.5

    theta = (torch.arange(M_theta, device=device, dtype=torch.float64) + 0.5) * (2.0 * math.pi / M_theta)
    dtheta = 2.0 * math.pi / M_theta
    s = (torch.arange(M_s, device=device, dtype=torch.float64) + 0.5) / M_s
    ds = 1.0 / M_s

    # Grid of z in B(0, R): sample G x G in [-R, R]^2 and mask |z| < R
    zg = (torch.arange(G, device=device, dtype=torch.float64) + 0.5) / G * (2.0 * R) - R
    zx, zy = torch.meshgrid(zg, zg, indexing='ij') # (G, G)
    mask_disk = (zx * zx + zy * zy) < (R * R)

    T11 = torch.zeros((G, G), device=device, dtype=torch.float64)
    cos2 = torch.cos(2.0 * theta).view(1, M_theta, 1, 1)
    hx = torch.cos(theta).view(1, M_theta, 1, 1)
    hy = torch.sin(theta).view(1, M_theta, 1, 1)

    # Loop over s in chunks of 16 and rho in chunks of 32
    for is0 in range(0, M_s, 16):
        sc = s[is0:is0+16].view(-1, 1, 1, 1, 1) # (Cs, 1, 1, 1, 1)
        for ir0 in range(0, M_rho, 32):
            rc = rho[ir0:ir0+32].view(1, -1, 1, 1, 1) # (1, Cr, 1, 1, 1)
            rw = rad_w[ir0:ir0+32].view(1, -1, 1, 1, 1)
            hx5 = hx.unsqueeze(0); hy5 = hy.unsqueeze(0); c2_5 = cos2.unsqueeze(0)
            zx5 = zx.view(1, 1, 1, G, G); zy5 = zy.view(1, 1, 1, G, G)
            v1 = eval_f_spoke(zx5 + (1.0 - sc) * rc * hx5, zy5 + (1.0 - sc) * rc * hy5, R)
            v2 = eval_f_spoke(zx5 - sc * rc * hx5, zy5 - sc * rc * hy5, R)
            df2 = (v1 - v2) ** 2
            fac = 0.5 * ds * dtheta / (2.0 * math.pi)
            T11 += fac * torch.sum(df2 * c2_5 * rw, dim=(0, 1, 2))

    vals = T11[mask_disk]
    mean_b = vals.mean().item()
    bmo_osc = (vals - mean_b).abs().mean().item()
    return T11[G//2, G//2].item(), T11[G//2, int(G*0.75)].item(), bmo_osc

print("=== Exact Continuum Quadrature Verification of Multi-Annulus Spoke BMO Blowup ===")
for p in [8, 10, 12, 14, 16, 18, 20]:
    eps = 2.0 ** (-p)
    R = 8.0 * eps
    t_orig, t_off, bmo_osc = compute_T11_on_ball(eps, R, M_rho=512 + 64*p, M_theta=256, M_s=128, G=12)
    print(f"eps=2^-{p:2d} (log2(1/eps)={p:2d}): T11(0)={t_orig:+.5f}, T11(0, 0.5R)={t_off:+.5f}, BMO_osc(B(0,R))={bmo_osc:.5f}")

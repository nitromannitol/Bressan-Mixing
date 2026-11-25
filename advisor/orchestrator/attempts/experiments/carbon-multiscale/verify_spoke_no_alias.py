import torch
import math
import time

device = torch.device('cuda')

def eval_f_spoke(x1, x2, R):
    r = torch.sqrt(x1 * x1 + x2 * x2 + 1e-30)
    theta = torch.atan2(x2, x1)
    # Active in horizontal cone |sin(theta)| < sin(pi/8) and 2R <= r < 0.20
    in_cone = (torch.abs(torch.sin(theta)) < math.sin(math.pi / 8.0)) & (r >= 2.0 * R) & (r < 0.20)
    u = torch.log2(torch.clamp(r / R, min=1e-10))
    k = torch.round(u)
    in_band = (torch.abs(u - k) <= 0.25) & (k >= 2.0)
    Mk = 4.0 * torch.pow(2.0, torch.clamp(k, min=1.0, max=25.0))
    return torch.where(in_cone & in_band, torch.cos(Mk * theta), torch.zeros_like(r))

def compute_two_points(eps, R, M_rho=1024, M_theta_cone=16384, M_s=128):
    # Note: outside |theta| < pi/6 and |theta - pi| < pi/6, for |z| < R and rho >= 4R, BOTH z+(1-s)h and z-sh lie outside |theta_pt| < pi/8 when s in [0.2, 0.8]!
    # Better yet: integrate over ALL theta in [0, pi) (by h <-> -h symmetry, int_0^{2pi} |f(z+(1-s)h)-f(z-sh)|^2 dh: swap s -> 1-s and h -> -h gives EXACT factor 2 on theta in [-pi/2, pi/2]!)
    # Check symmetry: let h' = -h, s' = 1 - s: z + (1 - s')h' = z - s h, z - s' h' = z + (1 - s)h, cos(2(theta+pi)) = cos(2theta)!
    # YES! Exact identity: int_0^1 ds int_0^{2pi} dtheta = 2 * int_0^1 ds int_{-pi/2}^{pi/2} dtheta!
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

    theta = -0.5 * math.pi + (torch.arange(M_theta_cone, device=device, dtype=torch.float64) + 0.5) * (math.pi / M_theta_cone)
    dtheta = math.pi / M_theta_cone
    s = (torch.arange(M_s, device=device, dtype=torch.float64) + 0.5) / M_s
    ds = 1.0 / M_s

    # Evaluate at 4 points along z = (0, alpha * R) for alpha = 0.0, 0.25, 0.45, 0.65 (all strictly inside B(0, R)!)
    zx = torch.zeros(4, device=device, dtype=torch.float64)
    zy = torch.tensor([0.0, 0.25 * R, 0.45 * R, 0.65 * R], device=device, dtype=torch.float64)
    T11 = torch.zeros(4, device=device, dtype=torch.float64)

    cos2 = torch.cos(2.0 * theta).view(1, 1, -1, 1)
    hx = torch.cos(theta).view(1, 1, -1, 1)
    hy = torch.sin(theta).view(1, 1, -1, 1)
    zx4 = zx.view(1, 1, 1, 4)
    zy4 = zy.view(1, 1, 1, 4)

    # Chunk over s (8) and rho (16) and theta (4096): 8*16*4096*4 = 2M float64s (~16MB)!
    for is0 in range(0, M_s, 8):
        sc = s[is0:is0+8].view(-1, 1, 1, 1)
        for ir0 in range(0, M_rho, 32):
            rc = rho[ir0:ir0+32].view(1, -1, 1, 1)
            rw = rad_w[ir0:ir0+32].view(1, -1, 1, 1)
            for it0 in range(0, M_theta_cone, 2048):
                hx_c = hx[:, :, it0:it0+2048, :]
                hy_c = hy[:, :, it0:it0+2048, :]
                c2_c = cos2[:, :, it0:it0+2048, :]
                v1 = eval_f_spoke(zx4 + (1.0 - sc) * rc * hx_c, zy4 + (1.0 - sc) * rc * hy_c, R)
                v2 = eval_f_spoke(zx4 - sc * rc * hx_c, zy4 - sc * rc * hy_c, R)
                df2 = (v1 - v2) ** 2
                # Factor 2 from [-pi/2, pi/2] symmetry * 0.5 / (2 pi) = 1 / (2 pi)
                T11 += (ds * dtheta / (2.0 * math.pi)) * torch.sum(df2 * c2_c * rw, dim=(0, 1, 2))

    return T11.cpu().numpy()

print("=== Zero-Aliasing Verification (M_theta = 32768 on [-pi/2, pi/2], max Mk <= 4096) ===")
for p in [7, 8, 9, 10, 11, 12, 13, 14]:
    t0 = time.time()
    eps = 2.0 ** (-p)
    R = 8.0 * eps # max r < 0.20 => max k = round(log2(0.20 / R)) = p - 5 => max Mk = 4 * 2^{p-5} = 2^{p-3} <= 2048 << 32768!
    vals = compute_two_points(eps, R, M_rho=1024, M_theta_cone=16384, M_s=128)
    diff = vals[2] - vals[0]
    print(f"p={p:2d} (eps=2^-{p:2d}, max_Mk={2**(p-3):4d}): T11(0)={vals[0]:+.6f}, T11(0.45R)={vals[2]:+.6f}, T11(0.65R)={vals[3]:+.6f}, jump(0.45R - 0)={diff:+.6f} [{time.time()-t0:.1f}s]")

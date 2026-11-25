import torch
import math

device = torch.device('cuda')

# Test BOTH:
# 1. Binary indicator f_bin(x) in {-1, +1} everywhere on T^2 (f_bin = sgn(cos(Mk theta)) on Ak cap C, and high-freq checkerboard sgn(cos(2 pi M_hi x1)) outside so mean=0!)
#    AND plain binary indicator f_bin2(x) = 1 - 2 * 1_{F_eps}(x) in {-1, +1} (literally +1 outside F_eps, -1 on F_eps, NO checkerboard needed!)
# 2. Direct comparison on smooth f_spoke between full stress T_{f, eps} and smooth paraproduct P_eps[f] on B(0, R)!

def eval_f_smooth_spoke(x1, x2, R, K_eps):
    r = torch.sqrt(x1 * x1 + x2 * x2 + 1e-30)
    theta = torch.atan2(x2, x1)
    # Smooth radial bump on (-3/8, 3/8), equal to 1 on [-1/4, 1/4]
    u = torch.log2(torch.clamp(r / R, min=1e-12))
    k = torch.round(u)
    du = torch.abs(u - k)
    t_rad = torch.clamp((0.375 - du) / 0.125, 0.0, 1.0)
    chi_rad = t_rad * t_rad * (3.0 - 2.0 * t_rad)
    valid_k = (k >= 3.0) & (k <= float(K_eps))
    chi_rad = torch.where(valid_k, chi_rad, torch.zeros_like(chi_rad))

    # Smooth pi-periodic angular bump on (-pi/6, pi/6) mod pi, equal to 1 on [-pi/8, pi/8]
    th_mod = torch.abs(torch.atan2(torch.sin(theta), torch.abs(torch.cos(theta)))) # in [0, pi/2]
    t_ang = torch.clamp((math.pi / 6.0 - th_mod) / (math.pi / 6.0 - math.pi / 8.0), 0.0, 1.0)
    chi_ang = t_ang * t_ang * (3.0 - 2.0 * t_ang)

    Mk = 4.0 * torch.pow(2.0, torch.clamp(k, min=1.0, max=25.0))
    return chi_rad * chi_ang * torch.cos(Mk * theta)

def eval_f_binary_set(x1, x2, R, K_eps):
    # Explicit binary set E_eps: f(x) = 2 * 1_{E_eps}(x) - 1 in {-1, +1} EVERYWHERE!
    # Inside A_k cap {|theta mod pi| < pi/8}, f(x) = sgn(cos(Mk theta)); OUTSIDE, f(x) = +1!
    r = torch.sqrt(x1 * x1 + x2 * x2 + 1e-30)
    theta = torch.atan2(x2, x1)
    u = torch.log2(torch.clamp(r / R, min=1e-12))
    k = torch.round(u)
    in_ann = (torch.abs(u - k) <= 0.25) & (k >= 3.0) & (k <= float(K_eps))
    th_mod = torch.abs(torch.atan2(torch.sin(theta), torch.abs(torch.cos(theta))))
    in_cone = th_mod < (math.pi / 8.0)
    Mk = 4.0 * torch.pow(2.0, torch.clamp(k, min=1.0, max=25.0))
    spoke_sgn = torch.where(torch.cos(Mk * theta) >= 0.0, 1.0, -1.0)
    return torch.where(in_ann & in_cone, spoke_sgn, torch.ones_like(r))

def compute_disk_bmo(eval_fn, eps, R, K_eps, M_rho=512, M_theta=16384, M_s=64):
    # Full [0, pi) integration in theta with exact factor 2 (by (h,s)->(-h,1-s) symmetry, valid for ALL f without needing f(-x)=f(x)!)
    rho_lo = 2.0 * eps
    rho_hi = 0.42
    log_rho = torch.linspace(math.log(rho_lo), math.log(rho_hi), M_rho, device=device, dtype=torch.float64)
    d_log_rho = (math.log(rho_hi) - math.log(rho_lo)) / (M_rho - 1)
    rho = torch.exp(log_rho)
    def psi0(sig):
        s2 = sig * sig
        return 1.0 - (1.0 + s2) * torch.exp(-s2)
    rad_w = (psi0(rho / (4.0 * eps)) - psi0(4.0 * rho)) * d_log_rho
    rad_w[0] *= 0.5; rad_w[-1] *= 0.5

    theta = (torch.arange(M_theta, device=device, dtype=torch.float64) + 0.5) * (math.pi / M_theta)
    dtheta = math.pi / M_theta # factor 2 from [0, 2pi) = 2 * [0, pi) cancels 1/2 in T_{f,eps}!
    s = (torch.arange(M_s, device=device, dtype=torch.float64) + 0.5) / M_s
    ds = 1.0 / M_s

    r_d = R * torch.sqrt((torch.arange(4, device=device, dtype=torch.float64) + 0.5) / 4.0)
    a_d = (torch.arange(8, device=device, dtype=torch.float64) + 0.5) * (2.0 * math.pi / 8.0)
    rg, ag = torch.meshgrid(r_d, a_d, indexing='ij')
    zx = torch.cat([torch.tensor([0.0, 0.0], device=device, dtype=torch.float64), rg.reshape(-1) * torch.cos(ag.reshape(-1))])
    zy = torch.cat([torch.tensor([0.0, 0.50 * R], device=device, dtype=torch.float64), rg.reshape(-1) * torch.sin(ag.reshape(-1))])
    P = zx.shape[0]
    T11 = torch.zeros(P, device=device, dtype=torch.float64)

    cos2 = torch.cos(2.0 * theta) / math.pi # Note: K^{quad}_{11}(h) = cos(2 theta) / (2 pi |h|^2) * psi_diff; 1/2 * 2 (from [0,pi)) * 1/(2pi) = 1/(2pi)!
    cos2 = torch.cos(2.0 * theta) / (2.0 * math.pi)
    hx = torch.cos(theta)
    hy = torch.sin(theta)
    rc = rho.view(-1, 1, 1)
    rw = rad_w.view(-1, 1, 1)

    for is0 in range(M_s):
        sv = s[is0].item()
        for it0 in range(0, M_theta, 4096):
            hx_c = hx[it0:it0+4096].view(1, -1, 1)
            hy_c = hy[it0:it0+4096].view(1, -1, 1)
            c2_c = cos2[it0:it0+4096].view(1, -1, 1)
            for p0 in range(0, P, 17):
                zx_c = zx[p0:p0+17].view(1, 1, -1)
                zy_c = zy[p0:p0+17].view(1, 1, -1)
                v1 = eval_fn(zx_c + (1.0 - sv) * rc * hx_c, zy_c + (1.0 - sv) * rc * hy_c, R, K_eps)
                v2 = eval_fn(zx_c - sv * rc * hx_c, zy_c - sv * rc * hy_c, R, K_eps)
                df2 = (v1 - v2) ** 2
                T11[p0:p0+17] += ds * dtheta * torch.sum(df2 * c2_c * rw, dim=(0, 1))

    disk_vals = T11[2:]
    bmo_disk = (disk_vals - disk_vals.mean()).abs().mean().item()
    return T11[0].item(), T11[1].item(), bmo_disk

print("=== Testing BOTH Smooth C^infty Spoke AND Binary Indicator Set E_eps (f in {-1, +1}) ===")
for p in [10, 12, 14]:
    eps = 2.0 ** (-p)
    R = 8.0 * eps
    K_eps = p - 7 # 2^{K_eps} R = 2^{-4} = 1/16
    t0_s, t1_s, bmo_s = compute_disk_bmo(eval_f_smooth_spoke, eps, R, K_eps, M_rho=384, M_theta=8192, M_s=48)
    t0_b, t1_b, bmo_b = compute_disk_bmo(eval_f_binary_set, eps, R, K_eps, M_rho=384, M_theta=8192, M_s=48)
    print(f"p={p:2d} (K_eps={K_eps:2d}) | SMOOTH: diff={t1_s-t0_s:+.6f}, BMO={bmo_s:.6f} | BINARY {-1,+1}: diff={t1_b-t0_b:+.6f}, BMO={bmo_b:.6f}")

import torch
import torch.nn.functional as F
import math
import time

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')

# Exact discrete / spectral or high-order quadrature test of T_quad!
# Even better: compute T_quad(f) with circular wrap (periodic bilinear interpolation) and M_s = 64, M_theta = 64!
def periodic_sample(f, u, v):
    # f: (N, N), u, v: (B, N, N) coordinates in R (1-periodic)
    N = f.shape[0]
    gx = torch.remainder(u * N, float(N)) # in [0, N)
    gy = torch.remainder(v * N, float(N))
    x0 = torch.floor(gx).long() % N
    y0 = torch.floor(gy).long() % N
    x1 = (x0 + 1) % N
    y1 = (y0 + 1) % N
    wx = gx - torch.floor(gx)
    wy = gy - torch.floor(gy)
    v00 = f[y0, x0]
    v01 = f[y0, x1]
    v10 = f[y1, x0]
    v11 = f[y1, x1]
    return (1 - wy) * ((1 - wx) * v00 + wx * v01) + wy * ((1 - wx) * v10 + wx * v11)

def compute_T_exact_quad(f, r_min, M_rho=64, M_theta=32, M_s=32):
    N = f.shape[0]
    eps = r_min / 4.0
    rho_lo = 0.5 * eps
    rho_hi = 0.45
    log_rho = torch.linspace(math.log(rho_lo), math.log(rho_hi), M_rho, device=device)
    d_log_rho = (math.log(rho_hi) - math.log(rho_lo)) / (M_rho - 1)
    rho = torch.exp(log_rho)
    def psi0(sig):
        s2 = sig * sig
        return 1.0 - (1.0 + s2) * torch.exp(-s2)
    rad_w = (psi0(rho / (4.0 * eps)) - psi0(4.0 * rho)) * d_log_rho
    rad_w[0] *= 0.5
    rad_w[-1] *= 0.5

    theta = torch.arange(M_theta, device=device, dtype=torch.float32) * (2.0 * math.pi / M_theta)
    dtheta = 2.0 * math.pi / M_theta
    s = (torch.arange(M_s, device=device, dtype=torch.float32) + 0.5) / M_s
    ds = 1.0 / M_s

    idx = torch.arange(N, device=device, dtype=torch.float32) / N
    zy, zx = torch.meshgrid(idx, idx, indexing='ij')

    T11 = torch.zeros((N, N), device=device)
    T12 = torch.zeros((N, N), device=device)

    th_g, s_g = torch.meshgrid(theta, s, indexing='ij')
    th_flat = th_g.reshape(-1)
    s_flat = s_g.reshape(-1)
    B = th_flat.shape[0]
    chunk = 128

    for ir in range(M_rho):
        rv = rho[ir]
        rw = rad_w[ir]
        if rw.abs().item() < 1e-7:
            continue
        fac = (0.5 * ds * dtheta / (2.0 * math.pi)) * rw
        for b0 in range(0, B, chunk):
            th_c = th_flat[b0:b0+chunk].view(-1, 1, 1)
            s_c = s_flat[b0:b0+chunk].view(-1, 1, 1)
            c2 = torch.cos(2.0 * th_c)
            s2 = torch.sin(2.0 * th_c)
            hx = torch.cos(th_c)
            hy = torch.sin(th_c)
            val1 = periodic_sample(f, zx.unsqueeze(0) + (1.0 - s_c) * rv * hx, zy.unsqueeze(0) + (1.0 - s_c) * rv * hy)
            val2 = periodic_sample(f, zx.unsqueeze(0) - s_c * rv * hx, zy.unsqueeze(0) - s_c * rv * hy)
            df2 = (val1 - val2) ** 2
            T11 = T11 + fac * torch.sum(df2 * c2, dim=0)
            T12 = T12 + fac * torch.sum(df2 * s2, dim=0)

    return T11, T12

def bmo_metrics(g):
    N = g.shape[0]
    soft_list = []
    hard_max = 0.0
    max_L = 0
    L = 2
    while L <= N:
        blocks = g.view(N // L, L, N // L, L)
        means = blocks.mean(dim=(1, 3), keepdim=True)
        osc = (blocks - means).abs().mean(dim=(1, 3)).reshape(-1)
        m_val = osc.max().item()
        if m_val > hard_max:
            hard_max = m_val
            max_L = L
        soft_list.append(torch.logsumexp(osc * 25.0, dim=0) / 25.0)
        L *= 2
    return torch.stack(soft_list).max(), hard_max, max_L

for N in [64, 128]:
    t0 = time.time()
    r_min = 4.0 / N
    torch.manual_seed(42 + N)
    x = torch.arange(N, device=device, dtype=torch.float32) / N - 0.5
    X, Y = torch.meshgrid(x, x, indexing='ij')
    theta = torch.atan2(Y, X)
    f_sec = torch.where(theta.abs() < math.pi/4, 1.0, torch.where((theta.abs() > 3*math.pi/4), -1.0, 0.0))
    raw_f = (2.0 * f_sec + 0.5 * torch.randn((N, N), device=device)).detach().requires_grad_(True)
    opt = torch.optim.Adam([raw_f], lr=0.1)
    # Optimize with M_s=16, M_theta=16, then evaluate at M_s=128, M_theta=64!
    for st in range(60):
        opt.zero_grad()
        f = torch.tanh(raw_f)
        T11, T12 = compute_T_exact_quad(f, r_min=r_min, M_rho=40, M_theta=16, M_s=16)
        s11, _, _ = bmo_metrics(T11)
        s12, _, _ = bmo_metrics(T12)
        (-(s11 + s12)).backward()
        opt.step()
    with torch.no_grad():
        f = torch.tanh(raw_f)
        T11_lo, T12_lo = compute_T_exact_quad(f, r_min=r_min, M_rho=40, M_theta=16, M_s=16)
        _, h11_lo, L11_lo = bmo_metrics(T11_lo)
        T11_hi, T12_hi = compute_T_exact_quad(f, r_min=r_min, M_rho=96, M_theta=64, M_s=128)
        _, h11_hi, L11_hi = bmo_metrics(T11_hi)
        _, h12_hi, L12_hi = bmo_metrics(T12_hi)
        linf_hi = torch.sqrt(2*(T11_hi**2 + T12_hi**2)).max().item()
        print(f"N={N:3d}: LowQuad BMO(T11)={h11_lo:.4f}(L={L11_lo}) -> HighQuad(Ms=128) BMO(T11)={h11_hi:.4f}(L={L11_hi}), BMO(T12)={h12_hi:.4f}(L={L12_hi}), ||T||_Linf={linf_hi:.4f} [{time.time()-t0:.1f}s]")

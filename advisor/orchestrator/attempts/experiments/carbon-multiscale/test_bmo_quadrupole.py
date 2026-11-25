import torch
import torch.nn.functional as F
import math
import time

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')

def compute_T_quad(f, r_min, r_max=0.25, M_r=24, M_theta=16, M_s=8):
    # f: (N, N) periodic on T^2
    N = f.shape[0]
    # Quadrature in log r, theta in [0, 2pi), s in (0, 1)
    # Using exact integral: int_{4eps}^{1/4} dr/r int_0^1 ds int_{R^2} (2 / (pi r^4)) e^{-rho^2/r^2} rho^2 (w x w - I/2) * (1/2)|df|^2 rho drho dtheta
    # Even simpler: integrate directly in polar coordinates h = rho (cos theta, sin theta) using closed kernel K^{quad}_eps(h)!
    # K^{quad}_eps(h) rho drho dtheta = ((cos 2theta, sin 2theta) / (2 pi)) * (psi0(rho / (4 eps)) - psi0(4 rho)) * (drho / rho) dtheta!
    eps = r_min / 4.0
    M_rho = 48
    rho_lo = max(0.5 * eps, 0.5 / N)
    rho_hi = 0.45
    log_rho = torch.linspace(math.log(rho_lo), math.log(rho_hi), M_rho, device=device)
    d_log_rho = (math.log(rho_hi) - math.log(rho_lo)) / (M_rho - 1)
    rho = torch.exp(log_rho) # (M_rho,)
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

    # Base grid z in [0, 1)^2
    idx = (torch.arange(N, device=device, dtype=torch.float32) + 0.5) / N
    zy, zx = torch.meshgrid(idx, idx, indexing='ij') # note grid_sample uses (x, y) in [-1, 1]

    # Accumulate T11 - T22 (= 2 T11) and 2 T12: note |T|_F^2 = 2(T11^2 + T12^2)
    T11 = torch.zeros((N, N), device=device)
    T12 = torch.zeros((N, N), device=device)

    # Pad f circularly once or wrap coordinates mod 1 and map to [-1, 1]
    f_4d = f.view(1, 1, N, N)
    # Batch over M_theta * M_s = 128 per rho chunk!
    th_g, s_g = torch.meshgrid(theta, s, indexing='ij') # (M_theta, M_s)
    th_flat = th_g.reshape(-1) # B = 128
    s_flat = s_g.reshape(-1)
    B = th_flat.shape[0]
    cos2 = torch.cos(2.0 * th_flat).view(B, 1, 1)
    sin2 = torch.sin(2.0 * th_flat).view(B, 1, 1)
    hx_u = torch.cos(th_flat).view(B, 1, 1)
    hy_u = torch.sin(th_flat).view(B, 1, 1)
    s_v = s_flat.view(B, 1, 1)
    f_batch = f_4d.expand(B, 1, N, N)

    for ir in range(M_rho):
        rv = rho[ir]
        rw = rad_w[ir]
        if rw.abs().item() < 1e-7:
            continue
        # z + (1-s)h and z - s h mod 1
        x1 = torch.remainder(zx.unsqueeze(0) + (1.0 - s_v) * rv * hx_u, 1.0) * 2.0 - 1.0
        y1 = torch.remainder(zy.unsqueeze(0) + (1.0 - s_v) * rv * hy_u, 1.0) * 2.0 - 1.0
        x2 = torch.remainder(zx.unsqueeze(0) - s_v * rv * hx_u, 1.0) * 2.0 - 1.0
        y2 = torch.remainder(zy.unsqueeze(0) - s_v * rv * hy_u, 1.0) * 2.0 - 1.0
        g1 = torch.stack([x1, y1], dim=-1)
        g2 = torch.stack([x2, y2], dim=-1)
        v1 = F.grid_sample(f_batch, g1, mode='bilinear', padding_mode='border', align_corners=False).squeeze(1)
        v2 = F.grid_sample(f_batch, g2, mode='bilinear', padding_mode='border', align_corners=False).squeeze(1)
        df2 = (v1 - v2) ** 2 # (B, N, N)
        # Weight: (1/2) * ds * dtheta * rw / (2 pi) -> factor 1/(4 pi)
        fac = (0.5 * ds * dtheta / (2.0 * math.pi)) * rw
        T11 = T11 + fac * torch.sum(df2 * cos2, dim=0)
        T12 = T12 + fac * torch.sum(df2 * sin2, dim=0)

    return T11, T12

def bmo_dyadic_max(g):
    # Max over all dyadic square sizes L = 2, 4, 8, ..., N of mean |g - mean_Q(g)|
    N = g.shape[0]
    best = torch.tensor(0.0, device=device)
    L = 2
    while L <= N:
        # Reshape into (N//L, L, N//L, L)
        blocks = g.view(N // L, L, N // L, L)
        means = blocks.mean(dim=(1, 3), keepdim=True)
        osc = (blocks - means).abs().mean(dim=(1, 3)) # (N//L, N//L)
        # Use smooth max for gradient optimization, return exact max too
        L *= 2
    # Also compute exact max and soft-max for optimization
    soft_list = []
    hard_max = 0.0
    for shift in [0, 1]:
        gs = torch.roll(g, shifts=(shift * 3, shift * 5), dims=(0, 1))
        L = 2
        while L <= N:
            blocks = gs.view(N // L, L, N // L, L)
            means = blocks.mean(dim=(1, 3), keepdim=True)
            osc = (blocks - means).abs().mean(dim=(1, 3)).reshape(-1)
            hard_max = max(hard_max, osc.max().item())
            soft_list.append(torch.logsumexp(osc * 20.0, dim=0) / 20.0)
            L *= 2
    return torch.stack(soft_list).max(), hard_max

for N in [64, 128, 256]:
    t0 = time.time()
    r_min = 4.0 / N
    torch.manual_seed(42 + N)
    x = (torch.arange(N, device=device, dtype=torch.float32) + 0.5) / N - 0.5
    X, Y = torch.meshgrid(x, x, indexing='ij')
    # Initialize with sector / sgn(x)sgn(y) + multiscale!
    raw_f = (2.0 * torch.sign(X) * torch.sign(Y) + 0.5 * torch.randn((N, N), device=device)).detach().requires_grad_(True)
    opt = torch.optim.Adam([raw_f], lr=0.1)
    for st in range(80):
        opt.zero_grad()
        f = torch.tanh(raw_f)
        T11, T12 = compute_T_quad(f, r_min=r_min)
        s11, h11 = bmo_dyadic_max(T11)
        s12, h12 = bmo_dyadic_max(T12)
        loss = -(s11 + s12)
        loss.backward()
        opt.step()
    with torch.no_grad():
        f = torch.tanh(raw_f)
        T11, T12 = compute_T_quad(f, r_min=r_min)
        _, h11 = bmo_dyadic_max(T11)
        _, h12 = bmo_dyadic_max(T12)
        linf = torch.sqrt(2*(T11**2 + T12**2)).max().item()
        l2 = torch.sqrt(2*(T11**2 + T12**2)).pow(2).mean().sqrt().item()
        print(f"N={N:3d} (log(1/16eps)={math.log(0.25/r_min):.2f}): max_BMO(T11)={h11:.4f}, max_BMO(T12)={h12:.4f}, ||T||_L2={l2:.4f}, ||T||_Linf={linf:.4f} [{time.time()-t0:.1f}s]")

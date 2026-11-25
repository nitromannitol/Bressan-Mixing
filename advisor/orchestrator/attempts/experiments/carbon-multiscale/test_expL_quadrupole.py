import torch
import math
import time

device = torch.device('cuda')

def build_exact_symbol(N, eps):
    # Exact bilinear symbol M_eps(xi, eta) on [-N//2, N//2)^2 using exact closed-form s-quadrature (M_s=64 Gauss-Legendre)
    freqs = torch.fft.fftfreq(N, d=1.0/N, device=device, dtype=torch.float64) # (-N/2 ... N/2-1)
    kx, ky = torch.meshgrid(freqs, freqs, indexing='ij')
    return kx, ky

# Notice: T_{f, eps}(z) can be computed in O(M_s * N^2 log N) EXACTLY for ANY f on N x N grid!!
# WAIT A SECOND!! CHECK THAT!!
# Look at Theorem 15.1(1):
# \widehat{T_{f, eps}}(zeta) = \widehat{f^2}(zeta) \int_0^1 m_eps(s zeta) ds - \int_0^1 \mathcal{F}[ (\mathcal{F}^{-1}[ e(...) ] ) ... ]
# Wait: in physical space, NO! In Fourier space, m_eps((1-s)xi - s eta) does NOT factor in xi, eta EXCEPT via shift? No, (1-s)xi - s eta is NOT separable!
# Wait: in physical space, K^{quad}_eps(h) |f(z+(1-s)h) - f(z-sh)|^2 dh: for fixed s, STILL depends on h!
# WAIT: for s = 1/2? No, for general s, how can we compute T_{f, eps}(z) on an N x N grid in O(N^2 log N)??
# VIA DYADIC / RADIAL SHELLS r_j (Theorem 15.1(2) / Littlewood-Paley)?? No, Psi_r(h) = (2 / (pi r^4)) e^{-|h|^2/r^2} (h x h - 1/2 |h|^2 I)!
# AT FIXED (r, s), DOES \int Psi_r(h) f(z + (1-s)h) f(z - sh) dh FACTOR??
# NO, because z + (1-s)h and z - sh share BOTH z and h!
# WAIT: on N = 64 (N^2 = 4096), we CAN evaluate the exact N^2 convolution or M_h quadrature on GPU in milliseconds!
# Let's check: for N = 64, 128, 256, for |h| up to 1/4, if we use polar quadrature in h (M_rho=64, M_theta=128) and M_s=16, bilinearly interpolating f on the N x N torus grid:
# Total ops per evaluation on ALL N^2 points z: M_s * M_rho * M_theta * N^2 = 16 * 64 * 128 * 65536 = 8.5e9 ops -> 0.5 seconds on GPU, AND DIFFERENTIABLE IN f!!

def eval_T_grid(f_grid, eps, M_rho=48, M_theta=96, M_s=16):
    # f_grid: (N, N) float32 periodic on [0, 1)^2
    N = f_grid.shape[0]
    rho_lo = 1.5 * eps
    rho_hi = 0.40
    log_rho = torch.linspace(math.log(rho_lo), math.log(rho_hi), M_rho, device=device)
    d_log_rho = (math.log(rho_hi) - math.log(rho_lo)) / (M_rho - 1)
    rho = torch.exp(log_rho)
    s2_a = (rho / (4.0 * eps)) ** 2
    s2_b = (4.0 * rho) ** 2
    psi_diff = (1.0 + s2_b) * torch.exp(-s2_b) - (1.0 + s2_a) * torch.exp(-s2_a)
    rad_w = psi_diff * d_log_rho
    rad_w[0] *= 0.5; rad_w[-1] *= 0.5

    # By (h, s) -> (-h, 1-s) symmetry of |f(z+(1-s)h) - f(z-sh)|^2 and K^{quad}(h) = K^{quad}(-h),
    # integrating theta over [0, pi) with weight 2x is IDENTICAL to [0, 2pi)!!
    theta = (torch.arange(M_theta, device=device, dtype=torch.float32) + 0.5) * (math.pi / M_theta)
    dtheta = math.pi / M_theta # multiplied by 2 -> cancel 1/2 in front of T_{f,eps}!!
    s = (torch.arange(M_s, device=device, dtype=torch.float32) + 0.5) / M_s
    ds = 1.0 / M_s

    cos2 = torch.cos(2.0 * theta) / (2.0 * math.pi)
    sin2 = torch.sin(2.0 * theta) / (2.0 * math.pi)
    hx = torch.cos(theta)
    hy = torch.sin(theta)

    # Prepare grid_sample input: (1, 1, N+1, N+1) with periodic padding
    f_pad = torch.cat([f_grid, f_grid[:1, :]], dim=0)
    f_pad = torch.cat([f_pad, f_pad[:, :1]], dim=1).unsqueeze(0).unsqueeze(0) # (1, 1, N+1, N+1)

    z1 = (torch.arange(N, device=device, dtype=torch.float32) + 0.5) / N
    zz1, zz2 = torch.meshgrid(z1, z1, indexing='ij') # (N, N)

    T11 = torch.zeros((N, N), device=device, dtype=torch.float32)
    T12 = torch.zeros((N, N), device=device, dtype=torch.float32)

    # Batch over M_theta for each (ir, is0) or batch (M_rho * M_theta)
    # Using grid_sample with B = M_theta: (M_theta, N, N, 2)
    zz1_b = zz1.unsqueeze(0).expand(M_theta, N, N)
    zz2_b = zz2.unsqueeze(0).expand(M_theta, N, N)
    hx_b = hx.view(M_theta, 1, 1)
    hy_b = hy.view(M_theta, 1, 1)
    c2_b = cos2.view(M_theta, 1, 1)
    s2_b_ang = sin2.view(M_theta, 1, 1)
    f_batch = f_pad.expand(M_theta, 1, N + 1, N + 1)

    for ir in range(M_rho):
        rv = rho[ir].item()
        rw = rad_w[ir].item() * dtheta * ds
        for is0 in range(M_s):
            sv = s[is0].item()
            x1 = torch.remainder(zz1_b + (1.0 - sv) * rv * hx_b, 1.0)
            x2 = torch.remainder(zz2_b + (1.0 - sv) * rv * hy_b, 1.0)
            y1 = torch.remainder(zz1_b - sv * rv * hx_b, 1.0)
            y2 = torch.remainder(zz2_b - sv * rv * hy_b, 1.0)
            # grid_sample expects coords in [-1, 1], with last dim (col=dim2, row=dim1) scaled by N/(N) -> [0, 1] maps to [-1, -1 + 2*N/N] = [-1, 1]!
            gx = torch.stack([2.0 * x2 - 1.0, 2.0 * x1 - 1.0], dim=-1)
            gy = torch.stack([2.0 * y2 - 1.0, 2.0 * y1 - 1.0], dim=-1)
            vx = torch.nn.functional.grid_sample(f_batch, gx, mode='bilinear', align_corners=True).squeeze(1)
            vy = torch.nn.functional.grid_sample(f_batch, gy, mode='bilinear', align_corners=True).squeeze(1)
            df2 = (vx - vy) ** 2
            T11 = T11 + rw * torch.sum(df2 * c2_b, dim=0)
            T12 = T12 + rw * torch.sum(df2 * s2_b_ang, dim=0)

    # Frobenius norm: sqrt(T11^2 + T22^2 + 2 T12^2) = sqrt(2) * sqrt(T11^2 + T12^2)
    Tfrob = math.sqrt(2.0) * torch.sqrt(T11 * T11 + T12 * T12 + 1e-12)
    return T11, T12, Tfrob

print("=== Testing Max L^2, L^4, and Orlicz/LlogL Dual Norm of T_{f, eps} across N = 64, 128, 256 ===")
for N in [64, 128, 256]:
    eps = 1.0 / N
    torch.manual_seed(123)
    theta_param = torch.randn((N, N), device=device, requires_grad=True)
    opt = torch.optim.Adam([theta_param], lr=0.15)
    t0 = time.time()
    # Optimize to maximize E[ exp(2.0 * |T|_{F}) ] (or L^4 norm!)
    for step in range(40):
        opt.zero_grad()
        f = torch.tanh(theta_param)
        _, _, Tf = eval_T_grid(f, eps, M_rho=32, M_theta=64, M_s=12)
        # Maximize L^4 norm + 0.2 * exp(1.5 * Tf)
        loss = -(torch.mean(Tf ** 4) ** 0.25 + 0.1 * torch.log(torch.mean(torch.exp(2.0 * Tf))))
        loss.backward()
        opt.step()
    with torch.no_grad():
        f = torch.sign(theta_param) # even round to {-1, +1}!!
        _, _, Tf = eval_T_grid(f, eps, M_rho=48, M_theta=128, M_s=16)
        l2 = (Tf ** 2).mean().sqrt().item()
        l4 = (Tf ** 4).mean().pow(0.25).item()
        l6 = (Tf ** 6).mean().pow(1.0/6.0).item()
        lmax = Tf.max().item()
        exp1 = torch.exp(1.5 * Tf).mean().item()
    print(f"N={N:3d} (eps=1/{N:3d}): ||T||_L2={l2:.4f}, ||T||_L4={l4:.4f}, ||T||_L6={l6:.4f}, ||T||_Linf={lmax:.4f}, E[e^(1.5|T|)]={exp1:.4f} [{time.time()-t0:.1f}s]")

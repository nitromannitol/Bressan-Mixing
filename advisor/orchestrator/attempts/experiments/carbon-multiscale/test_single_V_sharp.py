import torch
import math
import time

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')

def make_w_eps(N, r_min, r_max=0.25):
    freq = torch.fft.fftfreq(N, d=1.0/N, device=device)
    kx, ky = torch.meshgrid(freq, freq, indexing='ij')
    xi2 = kx**2 + ky**2
    M_quad = 512
    log_r = torch.linspace(math.log(r_min), math.log(r_max), M_quad, device=device)
    d_log_r = (math.log(r_max) - math.log(r_min)) / (M_quad - 1)
    weights = torch.ones(M_quad, device=device) * d_log_r
    weights[0] *= 0.5
    weights[-1] *= 0.5
    r = torch.exp(log_r)
    w = torch.zeros_like(xi2)
    for i in range(0, M_quad, 64):
        rc = r[i:i+64].view(-1, 1, 1)
        wc = weights[i:i+64].view(-1, 1, 1)
        w += torch.sum(wc * (1.0 - torch.exp(-(math.pi**2) * (rc**2) * xi2.unsqueeze(0))), dim=0)
    w[0, 0] = 0.0
    return w

def compute_Q_batch(f, w_eps):
    fh = torch.fft.fft2(f, norm='forward')
    return torch.sum((fh.real**2 + fh.imag**2) * w_eps.unsqueeze(0), dim=(-2, -1))

N = 1024
r_min = 2.0 / N
w_eps = make_w_eps(N, r_min=r_min)
freq = torch.fft.fftfreq(N, d=1.0/N, device=device)

# Packed Whitney initialization (fills [-0.5, 0.5] using shifted copies or full square waves!)
x = torch.arange(N, device=device, dtype=torch.float32) / N - 0.5
X, Y = torch.meshgrid(x, x + 0.5, indexing='ij')
f_w = torch.zeros((N, N), device=device)
for k in range(1, int(math.log2(N // 2)) + 1):
    nk = max(1, 2**(k - 2))
    mp = (X >= 2**(-k-1)) & (X < 2**(-k))
    mm = (X <= -2**(-k-1)) & (X > -2**(-k))
    f_w[mp] = torch.sign(torch.sin(2 * math.pi * nk * Y[mp]))
    f_w[mm] = torch.sign(torch.cos(2 * math.pi * nk * Y[mm]))

print("=== Single-step supremum L(V) vs V = 1/m at N=1024 ===")
R = 4
for m in [1, 2, 4, 8, 16, 32, 64, 128, 256]:
    V = 1.0 / m
    torch.manual_seed(77 + m)
    raw_f = torch.randn((R, N, N), device=device) * 0.5
    raw_f[0] = torch.atanh(torch.clamp(f_w * 0.98, -0.98, 0.98))
    raw_f[1] = 3.0 * torch.sin(2 * math.pi * Y)
    raw_f.requires_grad_(True)
    raw_dpsi = (torch.randn((R, N), device=device) * 0.05)
    raw_dpsi[0].zero_()
    raw_dpsi[0, N//2] = -1.0
    raw_dpsi[0, 0] = 1.0
    raw_dpsi.requires_grad_(True)

    opt = torch.optim.Adam([raw_f, raw_dpsi], lr=0.08)
    for st in range(220):
        opt.zero_grad()
        f0 = torch.tanh(raw_f)
        dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
        psi = torch.cumsum(dpsi, dim=-1)
        psi = psi - psi.mean(dim=-1, keepdim=True)
        tv = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1, keepdim=True) + 1e-12
        psi = (psi / tv) * V
        f1 = torch.fft.ifft(torch.fft.fft(f0, dim=-1) * torch.exp(2j * math.pi * psi.unsqueeze(-1) * freq.view(1, 1, N)), dim=-1).real
        gains = compute_Q_batch(f1, w_eps) - compute_Q_batch(f0, w_eps)
        (-gains.sum()).backward()
        opt.step()

    with torch.no_grad():
        f0 = torch.tanh(raw_f)
        dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
        psi = torch.cumsum(dpsi, dim=-1)
        psi = psi - psi.mean(dim=-1, keepdim=True)
        tv = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1, keepdim=True) + 1e-12
        psi = (psi / tv) * V
        f1 = torch.fft.ifft(torch.fft.fft(f0, dim=-1) * torch.exp(2j * math.pi * psi.unsqueeze(-1) * freq.view(1, 1, N)), dim=-1).real
        gains = compute_Q_batch(f1, w_eps) - compute_Q_batch(f0, w_eps)
        best = gains.argmax().item()
        g = gains[best].item()
        print(f"V=1/{m:3d}: max_dQ = {g:.6f},  m * max_dQ = {m*g:.4f},  max_dQ / (V log(e/V)) = {g / (V * math.log(math.e / V)):.4f} (seed={best})")

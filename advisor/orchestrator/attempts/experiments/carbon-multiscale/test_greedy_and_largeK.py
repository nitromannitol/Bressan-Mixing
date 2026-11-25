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

def compute_Q(f, w_eps):
    f_hat = torch.fft.fft2(f, norm='forward')
    return torch.sum((f_hat.real**2 + f_hat.imag**2) * w_eps, dim=(-2, -1))

def make_whitney_2d(N):
    x = torch.arange(N, device=device, dtype=torch.float32) / N - 0.5
    X, Y = torch.meshgrid(x, x + 0.5, indexing='ij')
    f_w = torch.zeros((N, N), device=device)
    for k in range(2, int(math.log2(N // 2)) + 1):
        nk = 2**(k - 2)
        mp = (X >= 2**(-k-1)) & (X < 2**(-k))
        mm = (X <= -2**(-k-1)) & (X > -2**(-k))
        f_w[mp] = torch.sin(2 * math.pi * nk * Y[mp])
        f_w[mm] = torch.cos(2 * math.pi * nk * Y[mm])
    return f_w

# 1. Verify exact V log(e/V) scaling for a SINGLE step on f_W!
N = 1024
r_min = 2.0 / N
w_eps = make_w_eps(N, r_min=r_min)
freq = torch.fft.fftfreq(N, d=1.0/N, device=device)
f_w = make_whitney_2d(N)
print("=== Check 1: Single step V log(1/V) on Whitney f_W at N=1024 ===")
x = torch.arange(N, device=device, dtype=torch.float32) / N - 0.5
# Sawtooth / localized step of TV = V: psi(x) = - (V/4) sgn(x) on (-1/4, 1/4), linear return outside
psi_unit = torch.zeros(N, device=device)
psi_unit[(x >= 0) & (x < 0.25)] = -0.25
psi_unit[(x < 0) & (x >= -0.25)] = 0.25
# Smooth linear return on |x| >= 0.25: at x=0.25 it's -0.25, at x=0.5 (-0.5) it's 0, at x=-0.25 it's +0.25
mask_pos = x >= 0.25
mask_neg = x < -0.25
psi_unit[mask_pos] = -0.25 + (x[mask_pos] - 0.25) # goes from -0.25 to 0 at 0.5
psi_unit[mask_neg] = 0.25 + (x[mask_neg] + 0.25)  # goes from 0 at -0.5 to +0.25 at -0.25
tv_u = torch.sum(torch.abs(torch.roll(psi_unit, -1) - psi_unit)).item()
psi_unit = psi_unit / tv_u # exact TV = 1

q0_w = compute_Q(f_w, w_eps).item()
for K in [1, 2, 4, 8, 16, 32, 64, 128, 256]:
    V = 1.0 / K
    p = V * psi_unit
    f1 = torch.fft.ifft(torch.fft.fft(f_w, dim=-1) * torch.exp(2j * math.pi * p.unsqueeze(-1) * freq.unsqueeze(0)), dim=-1).real
    dq = compute_Q(f1, w_eps).item() - q0_w
    print(f"V=1/{K:3d}: dQ = {dq:.6f},  dq / V = {dq/V:.4f},  dq / (V log(e/V)) = {dq / (V * math.log(math.e / V)):.4f}")

# 2. Greedy step-by-step adversary for K=32 and K=64 on 2D symmetric Whitney: 0.5*f_W(x,y) + 0.5*f_W(y,x)
# AND on multi-location Whitney profiles!
print("\n=== Check 2: Greedy step-by-step maximization (TV_j = 1/K each step, K=32) at N=512 ===")
N = 512
r_min = 2.0 / N
w_eps = make_w_eps(N, r_min=r_min)
freq = torch.fft.fftfreq(N, d=1.0/N, device=device)
f_w512 = make_whitney_2d(N)
# Construct a profile with BOTH vertical and horizontal Whitney structures on disjoint quadrants!
f_2d = torch.zeros((N, N), device=device)
# Shift f_w512 to x=0.25 (vertical shear active) and f_w512.T to y=0.25? No, if we sum 0.5*f_w + 0.5*f_w.T, ||f||_Linf <= 1!
f_2d = 0.5 * f_w512 + 0.5 * f_w512.T

K = 32
fk = f_2d.clone()
q_init = compute_Q(fk, w_eps).item()
cum_gain = 0.0
step_gains = []
for j in range(K):
    # Optimize psi_j of TV = 1/K with 8 random + localized initializations in batch!
    R = 8
    raw_dpsi = torch.randn((R, N), device=device) * 0.05
    with torch.no_grad():
        # Include sharp step jumps at 0, 1/4, -1/4, etc.
        for r_i in range(R - 2):
            idx = (N // 2 + r_i * (N // 8)) % N
            raw_dpsi[r_i].zero_()
            raw_dpsi[r_i, idx] = 1.0
            raw_dpsi[r_i, (idx + N // 2) % N] = -1.0
    raw_dpsi.requires_grad_(True)
    opt = torch.optim.Adam([raw_dpsi], lr=0.05)
    fk_batch = fk.unsqueeze(0).expand(R, N, N)
    q_prev = compute_Q(fk, w_eps).item()
    for st in range(120):
        opt.zero_grad()
        dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
        psi = torch.cumsum(dpsi, dim=-1)
        psi = psi - psi.mean(dim=-1, keepdim=True)
        tv = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1, keepdim=True) + 1e-12
        psi = (psi / tv) * (1.0 / K)
        if j % 2 == 0:
            f_next = torch.fft.ifft(torch.fft.fft(fk_batch, dim=-1) * torch.exp(2j * math.pi * psi.unsqueeze(-1) * freq.view(1, 1, N)), dim=-1).real
        else:
            f_next = torch.fft.ifft(torch.fft.fft(fk_batch, dim=-2) * torch.exp(2j * math.pi * freq.view(1, N, 1) * psi.unsqueeze(-1)), dim=-2).real
        qs = compute_Q(f_next, w_eps)
        loss = -torch.sum(qs)
        loss.backward()
        opt.step()
    with torch.no_grad():
        dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
        psi = torch.cumsum(dpsi, dim=-1)
        psi = psi - psi.mean(dim=-1, keepdim=True)
        tv = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1, keepdim=True) + 1e-12
        psi = (psi / tv) * (1.0 / K)
        if j % 2 == 0:
            f_next = torch.fft.ifft(torch.fft.fft(fk_batch, dim=-1) * torch.exp(2j * math.pi * psi.unsqueeze(-1) * freq.view(1, 1, N)), dim=-1).real
        else:
            f_next = torch.fft.ifft(torch.fft.fft(fk_batch, dim=-2) * torch.exp(2j * math.pi * freq.view(1, N, 1) * psi.unsqueeze(-1)), dim=-2).real
        qs = compute_Q(f_next, w_eps)
        best = torch.argmax(qs).item()
        fk = f_next[best].clone()
        dg = qs[best].item() - q_prev
        cum_gain += dg
        step_gains.append(round(dg, 5))

print(f"Greedy step gains (j=1..32): {step_gains}")
print(f"Total greedy gain over K=32 steps: {cum_gain:.5f} (32 * dQ_1 = {32 * step_gains[0]:.5f})")

# 3. Also test joint optimization at N=512 for K=32, 64!
print("\n=== Check 3: Joint optimization at N=512, K=32 and K=64 (equal_budget=True and False) ===")
for eq in [False, True]:
    for K in [32, 64]:
        t0 = time.time()
        R = 3
        torch.manual_seed(999 + K)
        raw_f = torch.randn((R, N, N), device=device) * 0.5
        raw_f[0] = torch.atanh(torch.clamp(0.5 * f_w512 + 0.5 * f_w512.T, -0.98, 0.98))
        y = torch.arange(N, device=device, dtype=torch.float32) / N
        raw_f[1] = 2.0 * torch.sin(2 * math.pi * y).unsqueeze(0).expand(N, N)
        raw_f.requires_grad_(True)
        raw_dpsi = (torch.randn((R, K, N), device=device) * 0.05).detach().requires_grad_(True)
        opt = torch.optim.Adam([raw_f, raw_dpsi], lr=0.07)
        for st in range(250):
            opt.zero_grad()
            f0 = torch.tanh(raw_f)
            dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
            psi = torch.cumsum(dpsi, dim=-1)
            psi = psi - psi.mean(dim=-1, keepdim=True)
            tv_each = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1)
            if eq:
                psi = psi / ((tv_each.unsqueeze(-1) + 1e-12) * K)
            else:
                psi = psi / (torch.sum(tv_each, dim=-1, keepdim=True).unsqueeze(-1) + 1e-12)
            fk = f0
            for j in range(K):
                p = psi[:, j, :]
                if j % 2 == 0:
                    fk = torch.fft.ifft(torch.fft.fft(fk, dim=-1) * torch.exp(2j * math.pi * p.unsqueeze(-1) * freq.view(1, 1, N)), dim=-1).real
                else:
                    fk = torch.fft.ifft(torch.fft.fft(fk, dim=-2) * torch.exp(2j * math.pi * freq.view(1, N, 1) * p.unsqueeze(-1)), dim=-2).real
            gains = compute_Q(fk, w_eps) - compute_Q(f0, w_eps)
            (-torch.sum(gains)).backward()
            opt.step()
        with torch.no_grad():
            f0 = torch.tanh(raw_f)
            dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
            psi = torch.cumsum(dpsi, dim=-1)
            psi = psi - psi.mean(dim=-1, keepdim=True)
            tv_each = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1)
            if eq:
                psi = psi / ((tv_each.unsqueeze(-1) + 1e-12) * K)
            else:
                psi = psi / (torch.sum(tv_each, dim=-1, keepdim=True).unsqueeze(-1) + 1e-12)
            fk = f0
            for j in range(K):
                p = psi[:, j, :]
                if j % 2 == 0:
                    fk = torch.fft.ifft(torch.fft.fft(fk, dim=-1) * torch.exp(2j * math.pi * p.unsqueeze(-1) * freq.view(1, 1, N)), dim=-1).real
                else:
                    fk = torch.fft.ifft(torch.fft.fft(fk, dim=-2) * torch.exp(2j * math.pi * freq.view(1, N, 1) * p.unsqueeze(-1)), dim=-2).real
            gains = compute_Q(fk, w_eps) - compute_Q(f0, w_eps)
            print(f"eq={str(eq):5s}, K={K:2d}: max_gain = {gains.max().item():.5f} [{time.time()-t0:.1f}s]")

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
    # f: (R, N, N)
    f_hat = torch.fft.fft2(f, norm='forward')
    return torch.sum((f_hat.real**2 + f_hat.imag**2) * w_eps.unsqueeze(0), dim=(-2, -1))

def run_test(N, K_list, equal_budget=False, steps=350, R=6):
    r_min = 2.0 / N # 4*eps = 2/N => eps = 1/(2N)
    w_eps = make_w_eps(N, r_min=r_min, r_max=0.25)
    freq = torch.fft.fftfreq(N, d=1.0/N, device=device) # (N,)
    print(f"\n=== N={N}, r_min={r_min:.5f}, log(r_max/r_min)={math.log(0.25/r_min):.3f}, equal_budget={equal_budget} ===")
    for K in K_list:
        t0 = time.time()
        torch.manual_seed(1000 + N + 17 * K)
        raw_f = torch.randn((R, N, N), device=device) * 0.5
        # Seed 0: Whitney profile
        x = torch.arange(N, device=device, dtype=torch.float32) / N - 0.5
        X, Y = torch.meshgrid(x, x + 0.5, indexing='ij')
        f_w = torch.zeros((N, N), device=device)
        for k in range(2, int(math.log2(N // 2)) + 1):
            nk = 2**(k - 2)
            mp = (X >= 2**(-k-1)) & (X < 2**(-k))
            mm = (X <= -2**(-k-1)) & (X > -2**(-k))
            f_w[mp] = torch.sin(2 * math.pi * nk * Y[mp])
            f_w[mm] = torch.cos(2 * math.pi * nk * Y[mm])
        raw_f[0] = torch.atanh(torch.clamp(f_w * 0.98, -0.98, 0.98))
        # Seed 1: 2D Whitney / radial / diagonal multiscale
        raw_f[1] = torch.atanh(torch.clamp(0.7 * (f_w + f_w.T) * 0.7, -0.98, 0.98))
        # Seed 2: Smooth low frequency sin(2pi y) + cos(2pi x)
        raw_f[2] = 2.0 * torch.sin(2 * math.pi * Y)

        raw_f = raw_f.detach().requires_grad_(True)
        raw_dpsi = (torch.randn((R, K, N), device=device) * 0.05).detach().requires_grad_(True)
        # Seed 0 dpsi: step jumps near 0
        with torch.no_grad():
            raw_dpsi[0, :, N//2] = 2.0
            raw_dpsi[0, :, 0] = -2.0

        opt = torch.optim.Adam([raw_f, raw_dpsi], lr=0.08)
        sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=0.005)

        for st in range(steps):
            opt.zero_grad()
            f0 = torch.tanh(raw_f) # (R, N, N)
            dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
            psi = torch.cumsum(dpsi, dim=-1)
            psi = psi - psi.mean(dim=-1, keepdim=True) # (R, K, N)
            tv_each = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1) # (R, K)
            if equal_budget:
                psi = psi / ((tv_each.unsqueeze(-1) + 1e-12) * K)
            else:
                tv_tot = torch.sum(tv_each, dim=-1, keepdim=True).unsqueeze(-1) + 1e-12
                psi = psi / tv_tot

            fk = f0
            for j in range(K):
                p = psi[:, j, :] # (R, N)
                if j % 2 == 0:
                    fh = torch.fft.fft(fk, dim=-1)
                    phase = torch.exp(2j * math.pi * p.unsqueeze(-1) * freq.view(1, 1, N))
                    fk = torch.fft.ifft(fh * phase, dim=-1).real
                else:
                    fh = torch.fft.fft(fk, dim=-2)
                    phase = torch.exp(2j * math.pi * freq.view(1, N, 1) * p.unsqueeze(-1))
                    fk = torch.fft.ifft(fh * phase, dim=-2).real

            gains = compute_Q_batch(fk, w_eps) - compute_Q_batch(f0, w_eps)
            loss = -torch.sum(gains)
            loss.backward()
            opt.step()
            sched.step()

        with torch.no_grad():
            f0 = torch.tanh(raw_f)
            dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
            psi = torch.cumsum(dpsi, dim=-1)
            psi = psi - psi.mean(dim=-1, keepdim=True)
            tv_each = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1)
            if equal_budget:
                psi = psi / ((tv_each.unsqueeze(-1) + 1e-12) * K)
            else:
                psi = psi / (torch.sum(tv_each, dim=-1, keepdim=True).unsqueeze(-1) + 1e-12)
            tv_final = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1)
            fk = f0
            for j in range(K):
                p = psi[:, j, :]
                if j % 2 == 0:
                    fk = torch.fft.ifft(torch.fft.fft(fk, dim=-1) * torch.exp(2j * math.pi * p.unsqueeze(-1) * freq.view(1, 1, N)), dim=-1).real
                else:
                    fk = torch.fft.ifft(torch.fft.fft(fk, dim=-2) * torch.exp(2j * math.pi * freq.view(1, N, 1) * p.unsqueeze(-1)), dim=-2).real
            q0 = compute_Q_batch(f0, w_eps)
            qk = compute_Q_batch(fk, w_eps)
            gains = qk - q0
            best_idx = torch.argmax(gains).item()
            odd_tv = tv_final[best_idx, 1::2].sum().item() if K > 1 else 0.0
            even_tv = tv_final[best_idx, 0::2].sum().item()
            print(f"K={K:2d}: max_gain={gains[best_idx].item():.5f} (seed={best_idx}, Q0={q0[best_idx].item():.3f}, QK={qk[best_idx].item():.3f}, evenTV={even_tv:.3f}, oddTV={odd_tv:.3f}) [{time.time()-t0:.1f}s]")

for N in [128, 256, 512]:
    run_test(N, [1, 2, 4, 8, 16], equal_budget=False, steps=300, R=5)
    run_test(N, [1, 2, 4, 8, 16], equal_budget=True, steps=300, R=5)

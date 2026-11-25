import torch
import math
import time

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')
print(f"Using device: {device}")

def make_w_eps(N, eps=None):
    if eps is None:
        eps = 1.0 / N
    # Frequencies in Z^2 mapped to [-N//2, N//2 - 1]
    freq = torch.fft.fftfreq(N, d=1.0/N, device=device)
    kx, ky = torch.meshgrid(freq, freq, indexing='ij')
    xi2 = kx**2 + ky**2
    # Quadrature in log(r) from 4*eps to 1/4
    r_min = 4.0 * eps
    r_max = 0.25
    if r_min >= r_max:
        return torch.zeros((N, N), device=device)
    M_quad = 512
    log_r = torch.linspace(math.log(r_min), math.log(r_max), M_quad, device=device)
    d_log_r = (math.log(r_max) - math.log(r_min)) / (M_quad - 1)
    weights = torch.ones(M_quad, device=device) * d_log_r
    weights[0] *= 0.5
    weights[-1] *= 0.5
    r = torch.exp(log_r) # (M_quad,)
    # w_eps(xi) = int (1 - exp(-pi^2 r^2 |xi|^2)) dr/r
    # Compute in chunks if N is large
    w = torch.zeros_like(xi2)
    for i in range(0, M_quad, 64):
        r_chunk = r[i:i+64].view(-1, 1, 1)
        w_chunk = weights[i:i+64].view(-1, 1, 1)
        w += torch.sum(w_chunk * (1.0 - torch.exp(-(math.pi**2) * (r_chunk**2) * xi2.unsqueeze(0))), dim=0)
    w[0, 0] = 0.0
    return w

def compute_Q(f, w_eps):
    # f: (..., N, N), real
    N = f.shape[-1]
    f_hat = torch.fft.fft2(f, norm='forward') # hat(f)(xi) = (1/N^2) sum f(x) e^{-2pi i xi.x}
    return torch.sum((f_hat.real**2 + f_hat.imag**2) * w_eps, dim=(-2, -1))

def apply_vertical_shear(f, psi):
    # f: (N, N), psi: (N,)
    # (f o S_psi)(x1, x2) = f(x1, x2 + psi(x1))
    N = f.shape[-1]
    freq_y = torch.fft.fftfreq(N, d=1.0/N, device=device) # (N,)
    f_hat_y = torch.fft.fft(f, dim=-1) # (N, N)
    phase = torch.exp(2j * math.pi * psi.unsqueeze(-1) * freq_y.unsqueeze(0))
    return torch.fft.ifft(f_hat_y * phase, dim=-1).real

def apply_horizontal_shear(f, phi):
    # (f o S_phi)(x1, x2) = f(x1 + phi(x2), x2)
    N = f.shape[-1]
    freq_x = torch.fft.fftfreq(N, d=1.0/N, device=device) # (N,)
    f_hat_x = torch.fft.fft(f, dim=-2) # (N, N)
    phase = torch.exp(2j * math.pi * freq_x.unsqueeze(-1) * phi.unsqueeze(0))
    return torch.fft.ifft(f_hat_x * phase, dim=-2).real

def total_variation_1d(psi):
    # Periodic TV on grid of size N: sum |psi[i+1] - psi[i]|
    return torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1)

def optimize_shears(N, K, steps=800, n_restarts=4, mode='Linf', lr=0.05):
    eps = 1.0 / (4.0 * (N // 8)) # so 4*eps = 8/N, giving plenty of grid resolution at scale 4*eps!
    # Actually let's also allow eps = 1/N (4*eps = 4/N)
    eps = 1.0 / N
    w_eps = make_w_eps(N, eps=eps)
    best_gain = -1e9
    best_Q0 = 0.0
    best_QK = 0.0

    for restart in range(n_restarts):
        torch.manual_seed(42 + restart * 100 + K + N)
        raw_f = torch.randn((N, N), device=device) * 0.5
        if restart == 0:
            # Initialize near Whitney-like / multiscale or low-freq
            x = torch.arange(N, device=device, dtype=torch.float32) / N
            X, Y = torch.meshgrid(x, x, indexing='ij')
            raw_f = 2.0 * torch.sin(2 * math.pi * Y) + 0.5 * torch.randn((N, N), device=device)
        elif restart == 1:
            # Whitney strip initialization!
            x = torch.arange(N, device=device, dtype=torch.float32) / N - 0.5
            X, Y = torch.meshgrid(x, x + 0.5, indexing='ij')
            f_init = torch.zeros((N, N), device=device)
            max_k = int(math.log2(N // 4))
            for k in range(2, max_k + 1):
                nk = 2**(k - 2)
                mask_p = (X >= 2**(-k-1)) & (X < 2**(-k))
                mask_m = (X <= -2**(-k-1)) & (X > -2**(-k))
                f_init[mask_p] = torch.sin(2 * math.pi * nk * Y[mask_p])
                f_init[mask_m] = torch.cos(2 * math.pi * nk * Y[mask_m])
            raw_f = torch.atanh(torch.clamp(f_init * 0.99, -0.99, 0.99)) + 0.05 * torch.randn((N, N), device=device)

        raw_f = raw_f.detach().requires_grad_(True)
        # Parameterize psi_j via increments dpsi_j of zero mean!
        raw_dpsi = (torch.randn((K, N), device=device) * 0.1).detach().requires_grad_(True)

        opt = torch.optim.Adam([raw_f, raw_dpsi], lr=lr)
        sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=lr*0.05)

        for step in range(steps):
            opt.zero_grad()
            if mode == 'Linf':
                f0 = torch.tanh(raw_f)
            elif mode == 'strip':
                # Fixed strip E0!
                y = torch.arange(N, device=device, dtype=torch.float32) / N
                f0 = ((y > 0.0) & (y < 0.5)).float().unsqueeze(0).expand(N, N)
            elif mode == 'indicator':
                beta = 2.0 + 30.0 * (step / steps)
                f0 = 0.5 * (1.0 + torch.tanh(beta * raw_f))

            # Construct zero-mean increments with sum_{j, i} |dpsi_{j,i}| = 1.0
            dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
            psi = torch.cumsum(dpsi, dim=-1)
            psi = psi - psi.mean(dim=-1, keepdim=True)
            tv_sum = torch.sum(total_variation_1d(psi)) + 1e-12
            psi = psi / tv_sum # Exact total variation sum_{j=1}^K TV(psi_j) = 1.0!

            fk = f0
            for j in range(K):
                if j % 2 == 0:
                    fk = apply_vertical_shear(fk, psi[j])
                else:
                    fk = apply_horizontal_shear(fk, psi[j])

            Q0 = compute_Q(f0, w_eps)
            QK = compute_Q(fk, w_eps)
            gain = QK - Q0
            loss = -gain
            loss.backward()
            if mode == 'strip':
                raw_f.grad.zero_()
            opt.step()
            sched.step()

        with torch.no_grad():
            if mode == 'Linf':
                f0 = torch.tanh(raw_f)
            elif mode == 'strip':
                y = torch.arange(N, device=device, dtype=torch.float32) / N
                f0 = ((y > 0.0) & (y < 0.5)).float().unsqueeze(0).expand(N, N)
            elif mode == 'indicator':
                f0 = (raw_f > 0).float()
            dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
            psi = torch.cumsum(dpsi, dim=-1)
            psi = psi - psi.mean(dim=-1, keepdim=True)
            psi = psi / (torch.sum(total_variation_1d(psi)) + 1e-12)
            fk = f0
            for j in range(K):
                if j % 2 == 0:
                    fk = apply_vertical_shear(fk, psi[j])
                else:
                    fk = apply_horizontal_shear(fk, psi[j])
            Q0 = compute_Q(f0, w_eps).item()
            QK = compute_Q(fk, w_eps).item()
            gain = QK - Q0
            if gain > best_gain:
                best_gain = gain
                best_Q0 = Q0
                best_QK = QK
                best_tvs = total_variation_1d(psi).cpu().numpy()

    return best_gain, best_Q0, best_QK, best_tvs

print("=== TEST 1: Joint optimization over ||f0||_Linf <= 1 and K alternating shears (sum TV = 1) ===")
for N in [64, 128, 256, 512]:
    print(f"\n--- Grid N = {N} (eps = 1/{N}, log(1/16eps) = {math.log(max(1.0, N/16.0)):.3f}) ---")
    for K in [1, 2, 4, 8, 16, 32]:
        t0 = time.time()
        gain, q0, qk, tvs = optimize_shears(N, K, steps=500, n_restarts=3, mode='Linf')
        top_tvs = sorted(tvs, reverse=True)[:4]
        print(f"K={K:2d}: max(QK - Q0) = {gain:.5f} (Q0={q0:.4f}, QK={qk:.4f}), top4 TV_j = {[round(x, 4) for x in top_tvs]} ({time.time()-t0:.1f}s)")

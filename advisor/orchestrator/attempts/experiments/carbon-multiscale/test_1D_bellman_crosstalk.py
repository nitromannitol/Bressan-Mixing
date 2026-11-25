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

def shear_v(f, psi, freq):
    fh = torch.fft.fft(f, dim=-1)
    return torch.fft.ifft(fh * torch.exp(2j * math.pi * psi.unsqueeze(-1) * freq.view(1, 1, -1)), dim=-1).real

def shear_h(f, phi, freq):
    fh = torch.fft.fft(f, dim=-2)
    return torch.fft.ifft(fh * torch.exp(2j * math.pi * freq.view(1, -1, 1) * phi.unsqueeze(-1)), dim=-2).real

def norm_psi(raw_dpsi):
    dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
    psi = torch.cumsum(dpsi, dim=-1)
    psi = psi - psi.mean(dim=-1, keepdim=True)
    tv = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1, keepdim=True) + 1e-12
    return psi / tv, tv.squeeze(-1)

# Test 1: Pure cross-commutator Delta_{psi, phi}(f) = (Q(f o S_psi^v o S_phi^h) - Q(f o S_psi^v)) - (Q(f o S_phi^h) - Q(f))
# when TV(psi) = V and TV(phi) = W!
N = 512
r_min = 2.0 / N
w_eps = make_w_eps(N, r_min=r_min)
freq = torch.fft.fftfreq(N, d=1.0/N, device=device)

x = torch.arange(N, device=device, dtype=torch.float32) / N - 0.5
X, Y = torch.meshgrid(x, x + 0.5, indexing='ij')
# Horizontal Whitney profile around y = 0.5 (x2 = 0 mod 1)
f_wh = torch.zeros((N, N), device=device)
Yn = Y - 0.5
for k in range(2, int(math.log2(N // 2)) + 1):
    nk = 2**(k - 2)
    mp = (Yn >= 2**(-k-1)) & (Yn < 2**(-k))
    mm = (Yn <= -2**(-k-1)) & (Yn > -2**(-k))
    f_wh[mp] = torch.sign(torch.sin(2 * math.pi * nk * X[mp]))
    f_wh[mm] = torch.sign(torch.cos(2 * math.pi * nk * X[mm]))

# Two-peak cancelled horizontal Whitney profile (positive on X > 0, negative on X < 0)
f_cancel = f_wh.clone()
f_cancel[X < 0] = -f_wh[X < 0] # Wait: flipping sign of BOTH sin and cos keeps Im(f_n bar(f_n)) SAME! Instead swap sin and cos on X < 0!
for k in range(2, int(math.log2(N // 2)) + 1):
    nk = 2**(k - 2)
    mp = (X < 0) & (Yn >= 2**(-k-1)) & (Yn < 2**(-k))
    mm = (X < 0) & (Yn <= -2**(-k-1)) & (Yn > -2**(-k))
    f_cancel[mp] = torch.sign(torch.cos(2 * math.pi * nk * X[mp]))
    f_cancel[mm] = torch.sign(torch.sin(2 * math.pi * nk * X[mm]))

print("=== Test A: Max upper bound min(Delta_{psi,phi1}(f), F(f o S_psi, phi1)) and exact R^{1D,e1}(f o S_psi) - R^{1D,e1}(f) ===")
for C_star in [0.5, 1.0]:
    print(f"\n--- C_star = {C_star} (note single-step max dQ/TV at TV=1 is ~0.44, while as TV->0 chiral slope is ~0.04*log(1/TV)) ---")
    # Wait: to make R^{1D} active at small W, let's also test C_star = 0.05 and C_star = 0.5!
for C_star in [0.05, 0.20, 0.50]:
    print(f"\n--- C_star = {C_star} ---")
    for m in [2, 4, 8, 16, 32, 64, 128]:
        V = 1.0 / m
        R = 4
        torch.manual_seed(300 + m)
        raw_f = torch.randn((R, N, N), device=device) * 0.5
        raw_f[0] = torch.atanh(torch.clamp(f_cancel * 0.98, -0.98, 0.98))
        raw_f[1] = torch.atanh(torch.clamp(0.5 * f_wh + 0.5 * f_wh.T, -0.98, 0.98))
        raw_f[2] = 2.0 * torch.sin(2 * math.pi * X) * torch.cos(2 * math.pi * Y)
        raw_f.requires_grad_(True)

        raw_dpsi = (torch.randn((R, N), device=device) * 0.05)
        raw_dpsi[0].zero_(); raw_dpsi[0, N//2] = 1.0; raw_dpsi[0, 0] = -1.0
        raw_dpsi.requires_grad_(True)

        raw_dphi1 = (torch.randn((R, N), device=device) * 0.05)
        raw_dphi1[0].zero_(); raw_dphi1[0, N//2 - max(1, N//(4*m))] = 1.0; raw_dphi1[0, N//2 + max(1, N//(4*m))] = -1.0
        raw_dphi1.requires_grad_(True)

        raw_logW = torch.tensor([-2.0, -1.5, -1.0, -2.5], device=device, requires_grad=True)

        opt = torch.optim.Adam([raw_f, raw_dpsi, raw_dphi1, raw_logW], lr=0.07)
        for st in range(180):
            opt.zero_grad()
            f0 = torch.tanh(raw_f)
            psi_u, _ = norm_psi(raw_dpsi)
            psi = psi_u * V
            phi1_u, _ = norm_psi(raw_dphi1)
            W = torch.exp(raw_logW).clamp(1e-5, 2.0)
            phi1 = phi1_u * W.unsqueeze(-1)

            f_v = shear_v(f0, psi, freq)
            f_vh = shear_h(f_v, phi1, freq)
            f_h = shear_h(f0, phi1, freq)

            q0 = compute_Q_batch(f0, w_eps)
            qv = compute_Q_batch(f_v, w_eps)
            qvh = compute_Q_batch(f_vh, w_eps)
            qh = compute_Q_batch(f_h, w_eps)

            F_after = (qvh - qv) - C_star * W
            F_before_same = (qh - q0) - C_star * W
            # Upper bound on R(f_v) - R(f0) is F_after - max(0, F_before_same)!
            ub = F_after - torch.relu(F_before_same)
            (-ub.sum()).backward()
            opt.step()

        # Now pick best candidate and also optimize phi2 on f0 to get TRUE R(f0)!
        with torch.no_grad():
            f0 = torch.tanh(raw_f)
            psi = norm_psi(raw_dpsi)[0] * V
            W = torch.exp(raw_logW).clamp(1e-5, 2.0)
            phi1 = norm_psi(raw_dphi1)[0] * W.unsqueeze(-1)
            f_v = shear_v(f0, psi, freq)
            q0 = compute_Q_batch(f0, w_eps)
            qv = compute_Q_batch(f_v, w_eps)
            qvh = compute_Q_batch(shear_h(f_v, phi1, freq), w_eps)
            qh = compute_Q_batch(shear_h(f0, phi1, freq), w_eps)
            F_after = (qvh - qv) - C_star * W
            ub = F_after - torch.relu((qh - q0) - C_star * W)
            best = ub.argmax().item()

        # Inner maximization for R(f0[best]) over 8 restarts of phi2!
        f_best = f0[best:best+1].expand(8, N, N).detach()
        q0_b = q0[best].item()
        raw_dp2 = (torch.randn((8, N), device=device) * 0.05)
        with torch.no_grad():
            raw_dp2[0] = raw_dphi1[best]
            raw_dp2[1] = torch.roll(raw_dphi1[best], 1)
            raw_dp2[2] = torch.roll(raw_dphi1[best], -1)
        raw_dp2.requires_grad_(True)
        raw_lw2 = torch.full((8,), raw_logW[best].item(), device=device, requires_grad=True)
        opt2 = torch.optim.Adam([raw_dp2, raw_lw2], lr=0.07)
        for st in range(120):
            opt2.zero_grad()
            W2 = torch.exp(raw_lw2).clamp(1e-5, 2.0)
            p2 = norm_psi(raw_dp2)[0] * W2.unsqueeze(-1)
            qh2 = compute_Q_batch(shear_h(f_best, p2, freq), w_eps)
            F2 = (qh2 - q0_b) - C_star * W2
            (-F2.sum()).backward()
            opt2.step()
        with torch.no_grad():
            W2 = torch.exp(raw_lw2).clamp(1e-5, 2.0)
            p2 = norm_psi(raw_dp2)[0] * W2.unsqueeze(-1)
            qh2 = compute_Q_batch(shear_h(f_best, p2, freq), w_eps)
            R_before = max(0.0, ((qh2 - q0_b) - C_star * W2).max().item())
            R_after = max(0.0, F_after[best].item())
            diff = R_after - R_before
            print(f"V=1/{m:3d}: dR = {diff:.6f},  dR/V = {diff/V:.4f},  ub/V = {ub[best].item()/V:.4f},  W_opt = {W[best].item():.5f} (seed={best})")

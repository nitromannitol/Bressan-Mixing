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
    # f: (R, N, N), psi: (R, N) depending on x1 (dim -2), shifting x2 (dim -1)
    fh = torch.fft.fft(f, dim=-1)
    return torch.fft.ifft(fh * torch.exp(2j * math.pi * psi.unsqueeze(-1) * freq.view(1, 1, -1)), dim=-1).real

def shear_h(f, phi, freq):
    # f: (R, N, N), phi: (R, N) depending on x2 (dim -1), shifting x1 (dim -2)
    fh = torch.fft.fft(f, dim=-2)
    return torch.fft.ifft(fh * torch.exp(2j * math.pi * freq.view(1, -1, 1) * phi.unsqueeze(-2)), dim=-2).real

# Sanity check that shear_h is exact L2 unitary and equals transpose of shear_v!
N_chk = 64
freq_c = torch.fft.fftfreq(N_chk, d=1.0/N_chk, device=device)
fc = torch.randn((2, N_chk, N_chk), device=device)
pc = torch.randn((2, N_chk), device=device) * 0.1
err_u = (shear_h(fc, pc, freq_c).pow(2).mean() - fc.pow(2).mean()).abs().item()
err_t = (shear_h(fc, pc, freq_c) - shear_v(fc.transpose(-1, -2), pc, freq_c).transpose(-1, -2)).abs().max().item()
print(f"Sanity check shear_h: L2_err={err_u:.2e}, transpose_err={err_t:.2e}")

def norm_psi(raw_dpsi):
    dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
    psi = torch.cumsum(dpsi, dim=-1)
    psi = psi - psi.mean(dim=-1, keepdim=True)
    tv = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1, keepdim=True) + 1e-12
    return psi / tv

# PART 1: Re-verify K-step alternating shears with TRUE shear_h at N=256 and N=512!
for N in [256, 512]:
    r_min = 2.0 / N
    w_eps = make_w_eps(N, r_min=r_min)
    freq = torch.fft.fftfreq(N, d=1.0/N, device=device)
    x = torch.arange(N, device=device, dtype=torch.float32) / N - 0.5
    X, Y = torch.meshgrid(x, x, indexing='ij')
    f_wv = torch.zeros((N, N), device=device)
    for k in range(2, int(math.log2(N // 2)) + 1):
        nk = 2**(k - 2)
        mp = (X >= 2**(-k-1)) & (X < 2**(-k))
        mm = (X <= -2**(-k-1)) & (X > -2**(-k))
        f_wv[mp] = torch.sign(torch.sin(2 * math.pi * nk * (Y[mp] + 0.5)))
        f_wv[mm] = torch.sign(torch.cos(2 * math.pi * nk * (Y[mm] + 0.5)))

    for eq in [False, True]:
        print(f"\n=== K-step TRUE H/V Shears: N={N}, eq_budget={eq} ===")
        for K in [1, 2, 4, 8, 16, 32]:
            t0 = time.time()
            R = 4
            torch.manual_seed(500 + N + 13 * K)
            raw_f = torch.randn((R, N, N), device=device) * 0.5
            raw_f[0] = torch.atanh(torch.clamp(0.5 * f_wv + 0.5 * f_wv.T, -0.98, 0.98))
            raw_f[1] = 2.0 * torch.sin(2 * math.pi * (Y + 0.5))
            raw_f.requires_grad_(True)
            raw_dpsi = (torch.randn((R, K, N), device=device) * 0.05).detach().requires_grad_(True)
            opt = torch.optim.Adam([raw_f, raw_dpsi], lr=0.08)
            for st in range(200):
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
                    if j % 2 == 0:
                        fk = shear_v(fk, psi[:, j, :], freq)
                    else:
                        fk = shear_h(fk, psi[:, j, :], freq)
                gains = compute_Q_batch(fk, w_eps) - compute_Q_batch(f0, w_eps)
                (-gains.sum()).backward()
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
                tv_f = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1)
                fk = f0
                for j in range(K):
                    fk = shear_v(fk, psi[:, j, :], freq) if j % 2 == 0 else shear_h(fk, psi[:, j, :], freq)
                gains = compute_Q_batch(fk, w_eps) - compute_Q_batch(f0, w_eps)
                bi = gains.argmax().item()
                etv = tv_f[bi, 0::2].sum().item()
                otv = tv_f[bi, 1::2].sum().item() if K > 1 else 0.0
                print(f"K={K:2d}: max_gain={gains[bi].item():.5f} (evenTV={etv:.3f}, oddTV={otv:.3f}) [{time.time()-t0:.1f}s]")

# PART 2: Test 1D Bellman cross-talk R^{1D,e1}(f o S_psi^{e2}) - R^{1D,e1}(f) with TRUE shear_h at N=512!
N = 512
r_min = 2.0 / N
w_eps = make_w_eps(N, r_min=r_min)
freq = torch.fft.fftfreq(N, d=1.0/N, device=device)
x = torch.arange(N, device=device, dtype=torch.float32) / N - 0.5
X, Y = torch.meshgrid(x, x, indexing='ij')
f_wh = f_wv.T.clone() # Horizontal Whitney around Y = 0 (index N//2)
f_cancel = f_wh.clone()
for k in range(2, int(math.log2(N // 2)) + 1):
    nk = 2**(k - 2)
    mp = (X < 0) & (Y >= 2**(-k-1)) & (Y < 2**(-k))
    mm = (X < 0) & (Y <= -2**(-k-1)) & (Y > -2**(-k))
    f_cancel[mp] = torch.sign(torch.cos(2 * math.pi * nk * (X[mp] + 0.5)))
    f_cancel[mm] = torch.sign(torch.sin(2 * math.pi * nk * (X[mm] + 0.5)))

# First check single horizontal step on f_wh to verify positive chiral slope!
phi_test = torch.zeros((1, N), device=device)
phi_test[0, (x >= 0) & (x < 0.25)] = -0.25
phi_test[0, (x < 0) & (x >= -0.25)] = 0.25
phi_test[0, x >= 0.25] = -0.25 + (x[x >= 0.25] - 0.25)
phi_test[0, x < -0.25] = 0.25 + (x[x < -0.25] + 0.25)
phi_test = phi_test / torch.sum(torch.abs(torch.roll(phi_test, -1, dims=-1) - phi_test))
for m in [4, 16, 64]:
    W = 1.0 / m
    dq = (compute_Q_batch(shear_h(f_wh.unsqueeze(0), phi_test * W, freq), w_eps) - compute_Q_batch(f_wh.unsqueeze(0), w_eps)).item()
    print(f"Horizontal Whitney check W=1/{m:2d}: dQ = {dq:.6f}, dQ/W = {dq/W:.4f}")

for C_star in [0.05, 0.20, 0.45]:
    print(f"\n=== TRUE Bellman Cross-Talk R^{{1D,e1}}(f o S_psi^{{e2}}) - R^{{1D,e1}}(f) at N=512, C_star={C_star} ===")
    for m in [4, 8, 16, 32, 64, 128]:
        V = 1.0 / m
        R = 4
        torch.manual_seed(700 + m)
        raw_f = torch.randn((R, N, N), device=device) * 0.5
        raw_f[0] = torch.atanh(torch.clamp(f_cancel * 0.98, -0.98, 0.98))
        raw_f[1] = torch.atanh(torch.clamp(0.5 * f_wh + 0.5 * f_wv, -0.98, 0.98))
        raw_f[2] = 2.0 * torch.sin(2 * math.pi * (X + 0.5))
        raw_f.requires_grad_(True)

        raw_dpsi = (torch.randn((R, N), device=device) * 0.05)
        raw_dpsi[0].zero_(); raw_dpsi[0, N//2] = -1.0; raw_dpsi[0, 0] = 1.0
        raw_dpsi.requires_grad_(True)

        raw_dphi1 = (torch.randn((R, N), device=device) * 0.05)
        sep = max(1, int(round(N * V / 4.0)))
        raw_dphi1[0].zero_(); raw_dphi1[0, N//2 - sep] = 1.0; raw_dphi1[0, N//2 + sep] = -1.0
        raw_dphi1[1].zero_(); raw_dphi1[1, N//2] = -1.0; raw_dphi1[1, 0] = 1.0
        raw_dphi1.requires_grad_(True)

        raw_logW = torch.tensor([math.log(V/4), math.log(V), -1.0, -2.0], device=device, requires_grad=True)
        opt = torch.optim.Adam([raw_f, raw_dpsi, raw_dphi1, raw_logW], lr=0.07)
        for st in range(180):
            opt.zero_grad()
            f0 = torch.tanh(raw_f)
            psi = norm_psi(raw_dpsi) * V
            W = torch.exp(raw_logW).clamp(1e-5, 2.0)
            phi1 = norm_psi(raw_dphi1) * W.unsqueeze(-1)
            f_v = shear_v(f0, psi, freq)
            q0 = compute_Q_batch(f0, w_eps)
            qv = compute_Q_batch(f_v, w_eps)
            qvh = compute_Q_batch(shear_h(f_v, phi1, freq), w_eps)
            qh = compute_Q_batch(shear_h(f0, phi1, freq), w_eps)
            F_after = torch.relu((qvh - qv) - C_star * W)
            F_before = torch.relu((qh - q0) - C_star * W)
            ub = F_after - F_before
            (-ub.sum()).backward()
            opt.step()

        with torch.no_grad():
            f0 = torch.tanh(raw_f)
            psi = norm_psi(raw_dpsi) * V
            W = torch.exp(raw_logW).clamp(1e-5, 2.0)
            phi1 = norm_psi(raw_dphi1) * W.unsqueeze(-1)
            f_v = shear_v(f0, psi, freq)
            q0 = compute_Q_batch(f0, w_eps)
            qv = compute_Q_batch(f_v, w_eps)
            qvh = compute_Q_batch(shear_h(f_v, phi1, freq), w_eps)
            qh = compute_Q_batch(shear_h(f0, phi1, freq), w_eps)
            F_after = torch.relu((qvh - qv) - C_star * W)
            ub = F_after - torch.relu((qh - q0) - C_star * W)
            best = ub.argmax().item()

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
            p2 = norm_psi(raw_dp2) * W2.unsqueeze(-1)
            qh2 = compute_Q_batch(shear_h(f_best, p2, freq), w_eps)
            F2 = (qh2 - q0_b) - C_star * W2
            (-F2.sum()).backward()
            opt2.step()
        with torch.no_grad():
            W2 = torch.exp(raw_lw2).clamp(1e-5, 2.0)
            p2 = norm_psi(raw_dp2) * W2.unsqueeze(-1)
            qh2 = compute_Q_batch(shear_h(f_best, p2, freq), w_eps)
            R_before = max(0.0, ((qh2 - q0_b) - C_star * W2).max().item())
            R_after = F_after[best].item()
            diff = R_after - R_before
            print(f"V=1/{m:3d}: dR={diff:.6f}, dR/V={diff/V:.4f}, ub/V={ub[best].item()/V:.4f}, W_opt={W[best].item():.5f} (seed={best})")

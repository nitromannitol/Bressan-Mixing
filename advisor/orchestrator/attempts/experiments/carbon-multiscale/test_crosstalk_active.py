import torch
import math

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')

def make_w_eps(N, r_min, r_max=0.25):
    freq = torch.fft.fftfreq(N, d=1.0/N, device=device)
    kx, ky = torch.meshgrid(freq, freq, indexing='ij')
    xi2 = kx**2 + ky**2
    M_quad = 512
    log_r = torch.linspace(math.log(r_min), math.log(r_max), M_quad, device=device)
    d_log_r = (math.log(r_max) - math.log(r_min)) / (M_quad - 1)
    weights = torch.ones(M_quad, device=device) * d_log_r
    weights[0] *= 0.5; weights[-1] *= 0.5
    r = torch.exp(log_r)
    w = torch.zeros_like(xi2)
    for i in range(0, M_quad, 64):
        rc = r[i:i+64].view(-1, 1, 1); wc = weights[i:i+64].view(-1, 1, 1)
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
    return torch.fft.ifft(fh * torch.exp(2j * math.pi * freq.view(1, -1, 1) * phi.unsqueeze(-2)), dim=-2).real

def norm_psi(raw_dpsi):
    dpsi = raw_dpsi - raw_dpsi.mean(dim=-1, keepdim=True)
    psi = torch.cumsum(dpsi, dim=-1)
    psi = psi - psi.mean(dim=-1, keepdim=True)
    tv = torch.sum(torch.abs(torch.roll(psi, -1, dims=-1) - psi), dim=-1, keepdim=True) + 1e-12
    return psi / tv

N = 512
r_min = 2.0 / N
w_eps = make_w_eps(N, r_min=r_min)
freq = torch.fft.fftfreq(N, d=1.0/N, device=device)
x = torch.arange(N, device=device, dtype=torch.float32) / N - 0.5
X, Y = torch.meshgrid(x, x, indexing='ij')

# Pure cross-commutator test AND active Bellman cross-talk (without dead relu on F_after!)
for C_star in [0.0, 0.04, 0.50]:
    print(f"\n=== Cross-Talk (no dead relu) N=512, C_star = {C_star} ===")
    for m in [2, 4, 8, 16, 32, 64, 128]:
        V = 1.0 / m
        R = 6
        torch.manual_seed(900 + m)
        raw_f = torch.randn((R, N, N), device=device) * 0.5
        raw_f[0] = 2.0 * torch.sin(2 * math.pi * (X + 0.5))
        raw_f[1] = 2.0 * torch.sin(2 * math.pi * (X + 0.5)) * torch.cos(2 * math.pi * (Y + 0.5))
        raw_f.requires_grad_(True)
        raw_dpsi = (torch.randn((R, N), device=device) * 0.1).detach().requires_grad_(True)
        raw_dphi1 = (torch.randn((R, N), device=device) * 0.1).detach().requires_grad_(True)
        raw_logW = torch.tensor([-0.5, -1.0, -2.0, -3.0, math.log(V), -1.5], device=device, requires_grad=True)

        opt = torch.optim.Adam([raw_f, raw_dpsi, raw_dphi1, raw_logW], lr=0.08)
        for st in range(160):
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
            F_after = (qvh - qv) - C_star * W # NO dead relu here!
            F_before = (qh - q0) - C_star * W
            if C_star == 0.0:
                obj = F_after - F_before # Pure mixed commutator Delta_{psi, phi}(f)!
            else:
                obj = F_after - torch.nn.functional.softplus(F_before * 50.0) / 50.0
            (-obj.sum()).backward()
            opt.step()

        with torch.no_grad():
            f0 = torch.tanh(raw_f)
            psi = norm_psi(raw_dpsi) * V
            W = torch.exp(raw_logW).clamp(1e-5, 2.0)
            phi1 = norm_psi(raw_dphi1) * W.unsqueeze(-1)
            f_v = shear_v(f0, psi, freq)
            q0 = compute_Q_batch(f0, w_eps); qv = compute_Q_batch(f_v, w_eps)
            qvh = compute_Q_batch(shear_h(f_v, phi1, freq), w_eps); qh = compute_Q_batch(shear_h(f0, phi1, freq), w_eps)
            Fa = (qvh - qv) - C_star * W
            Fb = (qh - q0) - C_star * W
            comm = (qvh - qv) - (qh - q0)
            ub = torch.relu(Fa) - torch.relu(Fb)
            best = (comm if C_star == 0.0 else ub).argmax().item()
            print(f"V=1/{m:3d}: comm/V={comm[best].item()/V:.4f}, (relu(Fa)-relu(Fb))/V={ub[best].item()/V:.4f}, Fa={Fa[best].item():.5f}, W={W[best].item():.4f}")

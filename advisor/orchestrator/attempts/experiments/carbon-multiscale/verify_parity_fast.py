import torch, math
device = torch.device('cuda')
N = 4096
r_min = 2.0 / N
freq = torch.fft.fftfreq(N, d=1.0/N, device=device)
kx, ky = torch.meshgrid(freq, freq, indexing='ij')
xi2 = kx**2 + ky**2
M_quad = 512
log_r = torch.linspace(math.log(r_min), math.log(0.25), M_quad, device=device)
d_log_r = (math.log(0.25) - math.log(r_min)) / (M_quad - 1)
weights = torch.ones(M_quad, device=device) * d_log_r; weights[0] *= 0.5; weights[-1] *= 0.5
r = torch.exp(log_r)
w_eps = torch.zeros_like(xi2)
for i in range(0, M_quad, 32):
    rc = r[i:i+32].view(-1, 1, 1); wc = weights[i:i+32].view(-1, 1, 1)
    w_eps += torch.sum(wc * (1.0 - torch.exp(-(math.pi**2) * (rc**2) * xi2.unsqueeze(0))), dim=0)
w_eps[0, 0] = 0.0

def compute_Q(f):
    fh = torch.fft.fft2(f, norm='forward')
    return torch.sum((fh.real**2 + fh.imag**2) * w_eps).item()
def shear_v(f, psi):
    return torch.fft.ifft(torch.fft.fft(f, dim=-1) * torch.exp(2j * math.pi * psi.unsqueeze(-1) * freq.unsqueeze(0)), dim=-1).real
def shear_h(f, phi):
    return torch.fft.ifft(torch.fft.fft(f, dim=-2) * torch.exp(2j * math.pi * freq.unsqueeze(-1) * phi.unsqueeze(0)), dim=-2).real

x = torch.arange(N, device=device, dtype=torch.float32) / N - 0.5
X, Y = torch.meshgrid(x, x, indexing='ij')

W0 = 2.0 / 7.0
phi0 = torch.zeros(N, device=device)
phi0[(x >= 0) & (x < 0.25)] = -W0 / 4.0
phi0[(x < 0) & (x >= -0.25)] = +W0 / 4.0
phi0[x >= 0.25] = -W0 / 4.0 + W0 * (x[x >= 0.25] - 0.25)
phi0[x < -0.25] = +W0 / 4.0 + W0 * (x[x < -0.25] + 0.25)

f_cross = torch.zeros((N, N), device=device)
for k in [4, 6, 8, 10, 12]:
    nk = 2**(k - 3) # 2, 8, 32, 128, 512: pairwise distance >= 6 > 2!
    mk = 2**(k - 2)
    sig = -1.0 if math.sin(2 * math.pi * nk * (W0 / 2.0)) >= 0 else 1.0
    mp = (Y >= 2**(-k-1)) & (Y < 2**(-k))
    mm = (Y <= -2**(-k-1)) & (Y > -2**(-k))
    f_cross[mp] = sig * torch.sin(2 * math.pi * X[mp]) * torch.sin(2 * math.pi * nk * X[mp]) * torch.sin(2 * math.pi * mk * Y[mp])
    f_cross[mm] = torch.cos(2 * math.pi * nk * X[mm])

qp = compute_Q(shear_h(f_cross, phi0)); qm = compute_Q(shear_h(f_cross, -phi0))
print(f"Parity check V=0: odd_diff = {qp - qm:.2e}")
for m in [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]:
    V = 1.0 / m
    psi = (V / 4.0) * torch.sin(2 * math.pi * x)
    fv = shear_v(f_cross, psi)
    odd_after = 0.5 * (compute_Q(shear_h(fv, phi0)) - compute_Q(shear_h(fv, -phi0)))
    print(f"V=1/{m:4d}: odd_after = {odd_after:+.8f},  |odd_after| / V = {abs(odd_after) / V:.5f}")

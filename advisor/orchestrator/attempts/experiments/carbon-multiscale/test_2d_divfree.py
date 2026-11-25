import torch
import math
import time

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')

def make_w_eps(N, r_min, r_max=0.25):
    freq = torch.fft.fftfreq(N, d=1.0/N, device=device)
    kx, ky = torch.meshgrid(freq, freq, indexing='ij')
    xi2 = kx**2 + ky**2
    M_quad = 256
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
    fh = torch.fft.fft2(f, norm='forward')
    return torch.sum((fh.real**2 + fh.imag**2) * w_eps, dim=(-2, -1))

# Test general 2D divergence-free flows via splitting or semi-Lagrangian / RK2 advection!
# Even better: exact area-preserving composition of 2D Hamiltonian shear/vortex or general streamfunction H(t, x)
# Wait: semi-Lagrangian bilinear interpolation is diffusive; instead use RK4 / midpoint spectral advection with div-free b = (-d_y H, d_x H) and check L2 norm conservation!
def test_2d_divfree_Q(N, K=16, steps=200):
    r_min = 2.0 / N
    w_eps = make_w_eps(N, r_min=r_min)
    freq = torch.fft.fftfreq(N, d=1.0/N, device=device)
    kx, ky = torch.meshgrid(freq, freq, indexing='ij')
    # Dealiasing mask (2/3 rule)
    dealias = ((kx.abs() < N / 3.0) & (ky.abs() < N / 3.0)).float()
    # Smooth filter for H so RK2 is accurate and L2-conserving
    k2 = kx**2 + ky**2
    k2[0, 0] = 1.0

    torch.manual_seed(42 + N)
    x = torch.arange(N, device=device, dtype=torch.float32) / N - 0.5
    X, Y = torch.meshgrid(x, x, indexing='ij')
    # Sector initial condition + random!
    theta = torch.atan2(Y, X)
    f_sec = torch.cos(2 * theta) * torch.exp(-8.0 * (X**2 + Y**2))
    raw_f = torch.atanh(torch.clamp(f_sec * 0.95, -0.95, 0.95)).detach().requires_grad_(True)
    # Parameterize vorticity omega(t, x) directly in physical space! H = (-Delta)^{-1} omega!
    raw_omega = (torch.randn((K, N, N), device=device) * 0.1).detach().requires_grad_(True)

    opt = torch.optim.Adam([raw_f, raw_omega], lr=0.05)
    for st in range(steps):
        opt.zero_grad()
        f0 = torch.tanh(raw_f)
        omega = raw_omega - raw_omega.mean(dim=(-2, -1), keepdim=True)
        omega_hat = torch.fft.fft2(omega) * dealias.unsqueeze(0)
        H_hat = omega_hat / (4.0 * (math.pi**2) * k2.unsqueeze(0))
        H_hat[:, 0, 0] = 0.0
        bx = torch.fft.ifft2(-2j * math.pi * ky.unsqueeze(0) * H_hat).real
        by = torch.fft.ifft2( 2j * math.pi * kx.unsqueeze(0) * H_hat).real
        # Compute ||Db||_{L^1([0,1] x T^2)} with dt = 1/K
        dbxx = torch.fft.ifft2(2j * math.pi * kx.unsqueeze(0) * torch.fft.fft2(bx)).real
        dbxy = torch.fft.ifft2(2j * math.pi * ky.unsqueeze(0) * torch.fft.fft2(bx)).real
        dbyx = torch.fft.ifft2(2j * math.pi * kx.unsqueeze(0) * torch.fft.fft2(by)).real
        dbyy = -dbxx
        db_frob = torch.sqrt(dbxx**2 + dbxy**2 + dbyx**2 + dbyy**2 + 1e-12)
        cost = db_frob.mean() + 1e-12 # average over K steps (dt=1/K, sum dt=1) and N^2 grid (dx=1/N^2)!
        # Wait: ensure max_x |b| * (1/K) * N < 0.5 for CFL stability, or scale by cost = 1!
        bx = bx / cost
        by = by / cost

        # Advect f0 using unitary Crank-Nicolson / exponential midpoint or 4-substep RK4 per step!
        dt = 1.0 / K
        f = f0
        for j in range(K):
            # 2 substeps of RK4 if needed; check CFL
            ux, uy = bx[j], by[j]
            def rhs(u):
                uh = torch.fft.fft2(u) * dealias
                ux_g = torch.fft.ifft2(2j * math.pi * kx * uh).real
                uy_g = torch.fft.ifft2(2j * math.pi * ky * uh).real
                return -(ux * ux_g + uy * uy_g)
            k1 = rhs(f)
            k2_r = rhs(f + 0.5 * dt * k1)
            k3_r = rhs(f + 0.5 * dt * k2_r)
            k4_r = rhs(f + dt * k3_r)
            f = f + (dt / 6.0) * (k1 + 2*k2_r + 2*k3_r + k4_r)

        # Normalize L2 slight drift if any, or penalize CFL violation
        l2_ratio = (f.pow(2).mean() / (f0.pow(2).mean() + 1e-12)).item()
        gain = compute_Q(f, w_eps) - compute_Q(f0, w_eps)
        cfl_pen = torch.relu(torch.max(bx.abs() + by.abs()) * dt * (N / 3.0) - 1.5) * 10.0
        loss = -gain + cfl_pen
        loss.backward()
        opt.step()

    with torch.no_grad():
        print(f"2D Div-Free N={N:3d}: gain = {gain.item():.5f} (Q0={compute_Q(f0, w_eps).item():.4f}, QK={compute_Q(f, w_eps).item():.4f}, L2_ratio={l2_ratio:.4f})")

for N in [64, 128, 256]:
    test_2d_divfree_Q(N, K=16, steps=180)

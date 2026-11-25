import torch
import math
import time

device = torch.device('cuda')

def compute_Q_eps(f, eps):
    N = f.shape[0]
    freqs = torch.fft.fftfreq(N, d=1.0/N, device=device)
    kx, ky = torch.meshgrid(freqs, freqs, indexing='ij')
    k2 = kx * kx + ky * ky
    # Exact spectral weight w_eps(|xi|) = \int_{4 pi eps |xi|}^{(pi/4)|xi|} (1 - e^{-u^2})/u du
    # Evaluate via 32-pt log-grid quadrature in r in [4*eps, 0.25]:
    r_grid = torch.exp(torch.linspace(math.log(4.0 * eps), math.log(0.25), 32, device=device))
    d_log_r = (math.log(0.25) - math.log(4.0 * eps)) / 31.0
    rw = torch.ones(32, device=device) * d_log_r
    rw[0] *= 0.5; rw[-1] *= 0.5
    # w(|xi|) = \sum_m rw[m] * (1 - exp(-pi^2 r_m^2 k2))
    w = torch.sum(rw.view(-1, 1, 1) * (1.0 - torch.exp(-(math.pi ** 2) * (r_grid.view(-1, 1, 1) ** 2) * k2.unsqueeze(0))), dim=0)
    w[0, 0] = 0.0
    f_hat = torch.fft.fft2(f) / (N * N)
    return torch.sum((f_hat.real ** 2 + f_hat.imag ** 2) * w)

def warp_grid_periodic(f, x1, x2):
    # f: (N, N), x1, x2 in [0, 1) periodic
    N = f.shape[0]
    f_pad = torch.cat([f, f[:1, :]], dim=0)
    f_pad = torch.cat([f_pad, f_pad[:, :1]], dim=1).unsqueeze(0).unsqueeze(0)
    u1 = torch.remainder(x1, 1.0)
    u2 = torch.remainder(x2, 1.0)
    grid = torch.stack([2.0 * u2 - 1.0, 2.0 * u1 - 1.0], dim=-1).unsqueeze(0)
    return torch.nn.functional.grid_sample(f_pad, grid, mode='bilinear', align_corners=True).squeeze(0).squeeze(0)

print("=== 2D Interleaved Localized Vortex + H/V Shear Unit-Budget Sweep on Q_eps ===")
for N in [64, 128, 256]:
    eps = 1.0 / (2.0 * N) # 4*eps = 2/N
    t0 = time.time()
    torch.manual_seed(7)
    K_stages = 8 # each stage = 1 H-shear + 1 V-shear + 1 localized 2D vortex = 24 non-commuting 2D maps!
    psi_h = torch.randn((K_stages, N), device=device, requires_grad=True)
    psi_v = torch.randn((K_stages, N), device=device, requires_grad=True)
    v_centers = torch.rand((K_stages, 2), device=device, requires_grad=True)
    v_log_rad = torch.full((K_stages,), -2.5, device=device, requires_grad=True)
    v_amp = torch.randn((K_stages,), device=device, requires_grad=True)
    f_param = torch.randn((N, N), device=device, requires_grad=True)

    z = (torch.arange(N, device=device, dtype=torch.float32) + 0.5) / N
    zz1, zz2 = torch.meshgrid(z, z, indexing='ij')

    opt = torch.optim.Adam([psi_h, psi_v, v_centers, v_log_rad, v_amp, f_param], lr=0.08)
    best_gain = 0.0
    for step in range(80):
        opt.zero_grad()
        # Compute exact W^{1,1} cost of all H-shears, V-shears, and 2D vortices, and normalize total cost = 1.0!
        dh = torch.abs(torch.roll(psi_h, -1, dims=1) - psi_h).sum(dim=1) # (K,) TV on T^1
        dv = torch.abs(torch.roll(psi_v, -1, dims=1) - psi_v).sum(dim=1) # (K,) TV on T^1
        rad = 0.02 + 0.18 * torch.sigmoid(v_log_rad) # in [0.02, 0.20]
        # Vortex: angle(r) = amp * exp(-r^2 / rad^2); v(y) = angle(r) * (-y2, y1)
        # Exact ||Dv||_{L^1(R^2)} for omega(r) = A * exp(-r^2/R^2): scaling y = R u gives |A| * R^2 * C_univ!
        # Compute C_univ: D(e^{-|u|^2}(-u2, u1)) = e^{-|u|^2}[[0,-1],[1,0]] - 2 e^{-|u|^2}[[-u1 u2, -u2^2],[u1^2, u1 u2]], Frobenius <= (sqrt(2) + 2|u|^2) e^{-|u|^2}
        # Integral over R^2 of (sqrt(2) + 2 r^2) e^{-r^2} * 2 pi r dr = pi * (sqrt(2) + 2) < 10.73!
        cost_vortex = 10.73 * torch.abs(v_amp) * (rad ** 2)
        tot_cost = dh.sum() + dv.sum() + cost_vortex.sum() + 1e-8

        # Compose backward map X1, X2 starting from (zz1, zz2), normalized by 1/tot_cost:
        X1, X2 = zz1, zz2
        scale = 1.0 / tot_cost
        for k in range(K_stages):
            # 1. H-shear: x1 -> x1 + s * psi_h[k](x2)
            idx2 = torch.remainder(X2 * N - 0.5, float(N))
            i0 = torch.floor(idx2).long() % N
            i1 = (i0 + 1) % N
            fr = idx2 - torch.floor(idx2)
            sh_h = scale * ((1.0 - fr) * psi_h[k, i0] + fr * psi_h[k, i1])
            X1 = X1 + sh_h

            # 2. V-shear: x2 -> x2 + s * psi_v[k](x1)
            idx1 = torch.remainder(X1 * N - 0.5, float(N))
            j0 = torch.floor(idx1).long() % N
            j1 = (j0 + 1) % N
            fr1 = idx1 - torch.floor(idx1)
            sh_v = scale * ((1.0 - fr1) * psi_v[k, j0] + fr1 * psi_v[k, j1])
            X2 = X2 + sh_v

            # 3. 2D localized vortex around v_centers[k]: exact area-preserving rotation!
            c1 = torch.remainder(v_centers[k, 0], 1.0)
            c2 = torch.remainder(v_centers[k, 1], 1.0)
            dx1 = torch.remainder(X1 - c1 + 0.5, 1.0) - 0.5
            dx2 = torch.remainder(X2 - c2 + 0.5, 1.0) - 0.5
            r2 = dx1 * dx1 + dx2 * dx2
            ang = (scale * v_amp[k]) * torch.exp(-r2 / (rad[k] ** 2)) * torch.clamp(1.0 - r2 / 0.20, min=0.0) ** 2
            ca = torch.cos(ang); sa = torch.sin(ang)
            X1 = c1 + ca * dx1 - sa * dx2
            X2 = c2 + sa * dx1 + ca * dx2

        f0 = torch.tanh(2.0 * f_param)
        f1 = warp_grid_periodic(f0, X1, X2)
        gain = compute_Q_eps(f1, eps) - compute_Q_eps(f0, eps)
        loss = -gain
        loss.backward()
        opt.step()
        if gain.item() > best_gain:
            best_gain = gain.item()

    print(f"N={N:3d} (4*eps={4*eps:.4f}, log(1/16eps)={math.log(1.0/(16*eps)):.2f}): max unit-budget 2D gain Delta Q_eps = {best_gain:.4f} [{time.time()-t0:.1f}s]")

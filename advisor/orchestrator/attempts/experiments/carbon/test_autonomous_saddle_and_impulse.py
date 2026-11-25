import math
import torch
import numpy as np

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')
print(f"Using device: {device}")

def test_autonomous_regime_B_candidates():
    """
    Test whether ANY autonomous divergence-free flow b = grad^perp H + b_bar in Regime B (|b_bar| <= C B^2)
    with hyperbolic saddles (M_parallel = infinity) can reduce multiscale mixing Q_eps(1_{X_1(E_0)}) or
    achieve eps-mixing at cost o(eps^{-1})!
    Compare:
      (1) Asymmetric sheared cellular + drift flow: H(x) = A1 sin(2pi x1) sin(2pi x2) + A2 cos(2pi K x1) ...
      (2) Multi-scale saddle-channel network with static islands {b=0} and thin fast channels!
    """
    print("\n=== Independent Test 1: Autonomous Saddle/Channel Flows vs. eps-Mixing & Q_eps ===")
    N = 512
    gx = torch.arange(N, dtype=torch.float64, device=device) / N
    X1, X2 = torch.meshgrid(gx, gx, indexing='ij')
    E0 = ((X2 > 0.0) & (X2 < 0.5)).to(torch.float64)

    # Family 1: Steady cellular + oblique drift b = (1, alpha) * M + grad^perp H at fixed W^{1,1} norm B = 10
    for M_drift in [1.0, 4.0, 16.0]:
        # H(x1, x2) = c * sin(2pi x1) * sin(2pi x2)
        # |D^2 H|_F = c * 4 pi^2 * sqrt(sin^2 sin^2 + 2 cos^2 cos^2 + sin^2 sin^2), mean ~ c * 4 pi^2
        B_target = 10.0
        c = B_target / (4.0 * math.pi * math.pi)
        bbar = torch.tensor([M_drift, M_drift * 0.61803398875], dtype=torch.float64, device=device)

        # Integrate backward X_{-1} on N x N grid with RK4
        pos = torch.stack([X1, X2], dim=-1)  # (N, N, 2)
        n_steps = int(max(200, 40 * M_drift))
        dt = -1.0 / n_steps

        def vel(p):
            s1 = torch.sin(2 * math.pi * p[..., 0])
            c1 = torch.cos(2 * math.pi * p[..., 0])
            s2 = torch.sin(2 * math.pi * p[..., 1])
            c2 = torch.cos(2 * math.pi * p[..., 1])
            # d1 H = 2 pi c c1 s2, d2 H = 2 pi c s1 c2; grad^perp H = (d2 H, -d1 H)
            vx = bbar[0] + 2 * math.pi * c * s1 * c2
            vy = bbar[1] - 2 * math.pi * c * c1 * s2
            return torch.stack([vx, vy], dim=-1)

        for _ in range(n_steps):
            k1 = vel(pos)
            k2 = vel(pos + 0.5 * dt * k1)
            k3 = vel(pos + 0.5 * dt * k2)
            k4 = vel(pos + dt * k3)
            pos = (pos + (dt / 6.0) * (k1 + 2*k2 + 2*k3 + k4)) % 1.0

        f1 = ((pos[..., 1] > 0.0) & (pos[..., 1] < 0.5)).to(torch.float64)
        # Compute minimum mixing fraction min_z min(|B(z, eps) cap E1|, |B \ E1|) / |B| for eps = 1/32, 1/64, 1/128
        F_hat = torch.fft.fft2(f1)
        ky = torch.fft.fftfreq(N, d=1.0/N, device=device, dtype=torch.float64)
        KX, KY = torch.meshgrid(ky, ky, indexing='ij')
        K2 = KX**2 + KY**2
        # Compute Q_eps(f1) for eps = 1/128
        eps = 1.0 / 128.0
        # w_eps(|xi|) = int_{4 pi eps |xi|}^{(pi/4)|xi|} (1 - e^{-u^2})/u du
        # Approximate via 32-point log-quadrature over r in [4*eps, 0.25]
        rs = torch.exp(torch.linspace(math.log(4*eps), math.log(0.25), 48, dtype=torch.float64, device=device))
        dlogr = (math.log(0.25) - math.log(4*eps)) / 47.0
        power = (torch.abs(F_hat) ** 2) / (N ** 4)
        Q_val = 0.0
        for idx, r in enumerate(rs):
            w = 0.5 if (idx == 0 or idx == 47) else 1.0
            Q_val += w * dlogr * (power * (1.0 - torch.exp(-(math.pi**2) * (r**2) * K2))).sum().item()
        # Also check worst-case local Gaussian density at scale eps = 1/64
        r_test = 1.0 / 64.0
        u_r = torch.fft.ifft2(F_hat * torch.exp(-(math.pi**2) * (r_test**2) * K2)).real
        min_mix = torch.min(torch.minimum(u_r, 1.0 - u_r)).item()
        print(f"Cellular+Drift (M={M_drift:4.1f}, B={B_target}): Q_eps(E1) = {Q_val:.4f}, min_z min(u_r, 1-u_r) = {min_mix:.4e}")

    # Family 2: Static islands + thin fast channels with saddles (testing Proposition 2's B_bad separation question!)
    # Take streamfunction H(x1, x2) = (delta / (2pi)) * phi(x1 / delta) * (1 + 0.5 * cos(2pi x2))?
    # Wait: if H(x1, x2) has K channels spaced by 1/K, for ||D^2 H||_{L^1} = B = 10:
    # Each channel of speed V_ch = 0.5 and width w has jump of d1 H equal to 0.5, so ||d1^2 H||_{L^1} >= K * 0.5!
    # Notice that! Even if the channels have saddles along x2 (modulated by 1 + 0.5 cos(2pi x2)),
    # ANY K channels where |b_2| = |d_1 H| reaches 0.5 separated by static islands {b = 0} MUST have
    # int_{T^1} |d_1^2 H(x_1, x_2)| dx_1 >= 2 * K * 0.5 = K at height x_2!!
    print("Note: K channels of speed >= c_0 separated by slow islands force int |D^2 H| >= c_0 K ~ c_0 / eps!")

if __name__ == '__main__':
    test_autonomous_regime_B_candidates()

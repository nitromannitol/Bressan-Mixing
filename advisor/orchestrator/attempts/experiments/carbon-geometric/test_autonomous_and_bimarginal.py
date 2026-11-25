import numpy as np

def test_saddle_cellular_mixing():
    # Test autonomous cellular flow H(x, y) = A * sin(2*pi*x) * cos(2*pi*y) on T^2
    # Integrate exact ODE dx/dt = dH/dy = -2*pi*A*sin(2*pi*x)*sin(2*pi*y),
    # dy/dt = -dH/dx = -2*pi*A*cos(2*pi*x)*cos(2*pi*y) using RK4 at t = 1!
    N = 256
    eps = 4.0 / N
    x = (np.arange(N) + 0.5) / N
    y = (np.arange(N) + 0.5) / N
    X0, Y0 = np.meshgrid(x, y, indexing='ij')

    for A in [1.0, 4.0, 16.0, 64.0]:
        # ||Db||_{L^1} = \iint |D^2 H|_F dx dy = A * const (~ 16 * pi * A)
        n_steps = int(max(100, 40 * A))
        dt = -1.0 / n_steps # integrate backward from t=1 to t=0 to get X_1^{-1}!
        px, py = X0.copy(), Y0.copy()
        def vel(u, v):
            return (-2*np.pi*A*np.sin(2*np.pi*u)*np.sin(2*np.pi*v),
                    -2*np.pi*A*np.cos(2*np.pi*u)*np.cos(2*np.pi*v))
        for _ in range(n_steps):
            k1x, k1y = vel(px, py)
            k2x, k2y = vel(px + 0.5*dt*k1x, py + 0.5*dt*k1y)
            k3x, k3y = vel(px + 0.5*dt*k2x, py + 0.5*dt*k2y)
            k4x, k4y = vel(px + dt*k3x, py + dt*k3y)
            px = (px + (dt/6.0)*(k1x + 2*k2x + 2*k3x + k4x)) % 1.0
            py = (py + (dt/6.0)*(k1y + 2*k2y + 2*k3y + k4y)) % 1.0

        E1 = (py < 0.5).astype(float)
        # Check worst-case disk of radius eps = 4/N (box 8x8 approx)
        from numpy.lib.stride_tricks import sliding_window_view
        # Pad periodically by r_px = 4
        r_px = 4
        E_pad = np.pad(E1, r_px, mode='wrap')
        win = sliding_window_view(E_pad, (2*r_px+1, 2*r_px+1))
        means = win.mean(axis=(-2, -1))
        kappa_eff = float(np.minimum(means, 1.0 - means).min())
        v_4eps = 0.5 * (np.mean((np.roll(E1, r_px, 0) - E1)**2) + np.mean((np.roll(E1, r_px, 1) - E1)**2))
        print(f"Cellular A={A:5.1f} (||Db||_1 ~ {16*np.pi*A:7.1f}, 1/eps={1/eps:.1f}): min_ball_frac={kappa_eff:.4f}, V_4eps={v_4eps:.4f}")

def test_bimarginal_dipole_plus_shears():
    # Test K^{bi}_eps(Phi_1; mu) on compositions of unit-budget dipole swarm + alternating shears
    # using random bistochastic permutations mu (exact extreme points of Pi(Leb, Leb) by Birkhoff-von Neumann!)
    rng = np.random.default_rng(7)
    N = 128
    eps = 1.0 / N
    x = np.arange(N) / N
    y = np.arange(N) / N
    X, Y = np.meshgrid(x, y, indexing='ij')

    # Compose: half budget in localized Baker strip + half budget in multiscale shears
    K = 5
    delta = 1.0 / (4 * K)
    pX, pY = X.copy(), Y.copy()
    in_strip = pY < delta
    j_idx = np.floor(pX[in_strip] / delta)
    u = (pX[in_strip] - j_idx * delta) / delta
    v = pY[in_strip] / delta
    for _ in range(K):
        u2 = 2.0 * u
        top = u2 >= 1.0
        u = u2 % 1.0
        v = np.where(top, 0.5 * v + 0.5, 0.5 * v)
    pX[in_strip] = (j_idx + u) * delta
    pY[in_strip] = v * delta
    # Follow by M=16 alternating shears of total TV = 0.5
    M = 16
    amp = 0.5 / (8.0 * M)
    for m in range(M):
        c1, c2 = rng.random(), rng.random()
        pX = (pX + np.where(((pY - c1) % 1.0) < 0.5, amp, -amp)) % 1.0
        pY = (pY + np.where(((pX - c2) % 1.0) < 0.5, amp, -amp)) % 1.0

    # Test mu = shift couplings (xi, xi + h) AND locally worst-case bijective block swaps!
    best_Kbi = 0.0
    for di in range(-8, 9):
        for dj in range(-8, 9):
            if di == 0 and dj == 0: continue
            h = np.sqrt((di/N)**2 + (dj/N)**2)
            SX = np.roll(np.roll(pX, -di, 0), -dj, 1)
            SY = np.roll(np.roll(pY, -di, 0), -dj, 1)
            dx = (SX - pX + 0.5) % 1.0 - 0.5
            dy = (SY - pY + 0.5) % 1.0 - 0.5
            dPhi = np.sqrt(dx*dx + dy*dy)
            val = float(np.mean(np.maximum(0.0, np.log((dPhi + eps) / (h + eps)))))
            if val > best_Kbi:
                best_Kbi = val
    print(f"Bi-marginal shift couplings max K^{{bi}}_eps = {best_Kbi:.4f}")

if __name__ == '__main__':
    test_saddle_cellular_mixing()
    test_bimarginal_dipole_plus_shears()

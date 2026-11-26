import numpy as np

def torus_dist(x, y):
    d = np.abs(x - y)
    d = np.minimum(d, 1.0 - d)
    return np.hypot(d[:, 0], d[:, 1])

def rk2_step(x, dt, mode):
    """Divergence-free smooth 2D cellular / dipole / tilted shear velocity step."""
    kind, freq, phase1, phase2, angle = mode
    # Rotate coordinates by angle (for integer-periodic modes use cellular streamfunctions)
    def vel(p):
        if kind == "cellular":
            # Streamfunction psi = (1/(2*pi*freq)) sin(2*pi*freq*x1 + phase1) sin(2*pi*freq*x2 + phase2)
            s1 = np.sin(2 * np.pi * freq * p[:, 0] + phase1)
            c1 = np.cos(2 * np.pi * freq * p[:, 0] + phase1)
            s2 = np.sin(2 * np.pi * freq * p[:, 1] + phase2)
            c2 = np.cos(2 * np.pi * freq * p[:, 1] + phase2)
            # b = (d_2 psi, -d_1 psi) = (s1*c2, -c1*s2); ||nabla b||_L1 = freq * 8 / pi
            return np.column_stack([s1 * c2, -c1 * s2])
        elif kind == "localized_dipole":
            # Localized vortex dipole of radius r0 = 1/freq centered at (phase1, phase2)
            r0 = 1.0 / freq
            dx = ((p[:, 0] - phase1 + 0.5) % 1.0) - 0.5
            dy = ((p[:, 1] - phase2 + 0.5) % 1.0) - 0.5
            r2 = (dx**2 + dy**2) / (r0**2)
            mask = r2 < 1.0
            # psi = r0 * (dx/r0) * (1 - r2)^3 => smooth compactly supported dipole!
            u = np.zeros_like(p)
            xm = dx[mask] / r0
            ym = dy[mask] / r0
            fac = (1.0 - r2[mask])**2
            # psi = r0 * xm * (1 - xm^2 - ym^2)^3
            # d_y psi = r0 * xm * 3 * (1 - r2)^2 * (-2 ym / r0) = -6 xm ym (1 - r2)^2
            # -d_x psi = -(1 - r2)^3 + 6 xm^2 (1 - r2)^2
            u[mask, 0] = -6.0 * xm * ym * fac
            u[mask, 1] = -(1.0 - r2[mask]) * fac + 6.0 * (xm**2) * fac
            return u
    k1 = vel(x)
    k2 = vel((x + 0.5 * dt * k1) % 1.0)
    return (x + dt * k2) % 1.0

def estimate_grad_l1(mode, grid_n=128):
    g = np.linspace(0, 1, grid_n, endpoint=False)
    X1, X2 = np.meshgrid(g, g, indexing="ij")
    pts = np.column_stack([X1.ravel(), X2.ravel()])
    kind, freq, phase1, phase2, angle = mode
    # Finite difference gradient L1 on fine grid
    h = 1e-5
    p0 = rk2_step(pts, 1.0, mode) - pts  # nonsense if wrapped; call vel directly:
    # Let's compute directly from small dt = 1e-5
    dt = 1e-5
    v0 = ((rk2_step(pts, dt, mode) - pts + 0.5) % 1.0 - 0.5) / dt
    vx = ((rk2_step((pts + [h, 0]) % 1.0, dt, mode) - (pts + [h, 0]) % 1.0 + 0.5) % 1.0 - 0.5) / dt
    vy = ((rk2_step((pts + [0, h]) % 1.0, dt, mode) - (pts + [0, h]) % 1.0 + 0.5) % 1.0 - 0.5) / dt
    dvx = (vx - v0) / h
    dvy = (vy - v0) / h
    grad_norm = np.sqrt(dvx[:, 0]**2 + dvx[:, 1]**2 + dvy[:, 0]**2 + dvy[:, 1]**2)
    return np.mean(grad_norm)

def test_2d_cellular_and_dipoles():
    rng = np.random.default_rng(123)
    print("=== Test (*): General 2D Cellular & Localized Vortex-Dipole Unit-Action Flows ===")
    # Precompute unit-L1-grad normalized modes
    modes = []
    for freq in [1, 2, 4, 8, 16]:
        for _ in range(4):
            m = ("cellular", freq, rng.uniform(0, 2*np.pi), rng.uniform(0, 2*np.pi), 0.0)
            modes.append((m, estimate_grad_l1(m, 128)))
    for freq in [4, 8, 16, 32]:
        for _ in range(5):
            m = ("localized_dipole", freq, rng.uniform(0, 1), rng.uniform(0, 1), 0.0)
            modes.append((m, estimate_grad_l1(m, 256)))

    for eps in [2**-8, 2**-11, 2**-14]:
        # Oblique multiscale coupling
        K = int(np.floor(np.log2(0.125 / eps)))
        xs, ys, ws = [], [], []
        for k in range(K):
            s_lo, s_hi = eps * (2**k), eps * (2**(k + 1))
            a = rng.uniform(0, 1, 200)
            s = rng.uniform(s_lo, s_hi, 200)
            xs.append(np.column_stack([a, s]) % 1.0)
            ys.append(np.column_stack([a - s, -s]) % 1.0)
            ws.append(np.full(200, (s_hi - s_lo) / 200.0))
        x = np.vstack(xs); y = np.vstack(ys); w = np.concatenate(ws)
        L0 = np.sum(w * np.log(torus_dist(x, y) + eps))

        # 32 greedy steps of action 1/32 each (total L1 action = 1.0)
        N_steps = 32
        for _ in range(N_steps):
            best_L = -1e99
            best_xy = None
            for m, g_l1 in modes:
                dt = (1.0 / N_steps) / max(g_l1, 1e-8)
                for sgn in (-1.0, 1.0):
                    xn = rk2_step(x, sgn * dt, m)
                    yn = rk2_step(y, sgn * dt, m)
                    val = np.sum(w * np.log(torus_dist(xn, yn) + eps))
                    if val > best_L:
                        best_L = val
                        best_xy = (xn, yn)
            x, y = best_xy
        L1 = np.sum(w * np.log(torus_dist(x, y) + eps))
        print(f"  eps=2^{int(np.log2(eps)):3d}: greedy 32-step 2D cellular+dipole net log gain = {L1 - L0:.5f}")

if __name__ == "__main__":
    test_2d_cellular_and_dipoles()

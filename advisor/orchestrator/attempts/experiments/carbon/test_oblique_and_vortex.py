import numpy as np

def make_m_eps(N, eps, r0=0.25):
    freq = np.fft.fftfreq(N) * N
    kx, ky = np.meshgrid(freq, freq, indexing='ij')
    xi2 = kx**2 + ky**2
    s_grid = np.linspace(np.log(4 * eps), np.log(r0), 48)
    ds = s_grid[1] - s_grid[0]
    r_grid = np.exp(s_grid)
    w = np.ones_like(s_grid)
    w[0] = 0.5
    w[-1] = 0.5
    return np.sum(w[:, None, None] * (1.0 - np.exp(-(np.pi**2) * (r_grid[:, None, None]**2) * xi2[None, :, :])), axis=0) * ds

def eval_Q(f, m_eps):
    N = f.shape[0]
    return float(np.sum(m_eps * (np.abs(np.fft.fft2(f))**2)) / (N**4))

def apply_oblique_shear(f, a, b, s_int):
    """
    Exact pixel permutation on Z_N^2:
    (i, j) <- (i - a * s_k, j - b * s_k) mod N, where k = (b * i - a * j) mod N.
    Note: b*(i - a*s_k) - a*(j - b*s_k) = b*i - a*j = k (mod N), so exact bijection!
    """
    N = f.shape[0]
    I, J = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    K = (b * I - a * J) % N
    S = s_int[K]
    I_src = (I - a * S) % N
    J_src = (J - b * S) % N
    return f[I_src, J_src]

def test_oblique_and_vortex_strip():
    print("=== Test 1: Monster 2 (sqrt(eps) cellular vortex strip approximated by alternating H/V localized shears, TV=4) ===")
    for N in [64, 128, 256, 512]:
        eps = 1.0 / (N // 2)
        m_eps = make_m_eps(N, eps)
        x = np.arange(N) / N
        x_s = np.where(x < 0.5, x, x - 1.0)
        X1, X2 = np.meshgrid(x_s, x_s, indexing='ij')
        f0 = np.where((X2 > 0), 1.0, -1.0)  # E0 = {0 < x2 < 0.5}
        q0 = eval_Q(f0, m_eps)

        # Monster 2: width delta = sqrt(eps), cells of size delta, 1/delta turns (TV ~ 4)
        delta = np.sqrt(eps)
        n_turns = max(1, int(round(1.0 / delta)))
        # Simulate vortex strip via semi-Lagrangian exact area-preserving splitting on {|x2| < delta}?
        # Note: b = curl(delta * exp(-x2^2/delta^2) * sin(2 pi x1 / delta)): cannot split globally as 1D shears without localizing!
        # Use 2nd-order symplectic midpoint / semi-Lagrangian backward trace of exact streamfunction!
        M_sub = n_turns * 8
        dt = 0.25 / M_sub  # total time 0.25
        # Backward Lagrangian map (Y1, Y2) starting from grid (X1, X2)
        Y1, Y2 = X1.copy(), X2.copy()
        k_freq = max(1, int(round(1.0 / delta)))
        # Compute exact L1 norm of Db for phi(y1, y2) = delta * exp(-(y2/delta)^2) * sin(2 pi k_freq y1)
        # b1 = -d_y2 phi, b2 = d_y1 phi
        u2 = X2 / delta
        env = np.exp(-u2**2)
        denv = -2.0 * u2 * env / delta
        d2env = (4.0 * u2**2 - 2.0) * env / (delta**2)
        s1 = np.sin(2 * np.pi * k_freq * X1)
        c1 = np.cos(2 * np.pi * k_freq * X1)
        # Db entries: d1 b1 = -delta * denv * 2pi k c1; d2 b1 = -delta * d2env * s1; d1 b2 = -delta * env * (2pi k)^2 s1
        db_norm = np.sqrt(
            2.0 * (delta * denv * 2 * np.pi * k_freq * c1)**2
            + (delta * d2env * s1)**2
            + (delta * env * ((2 * np.pi * k_freq)**2) * s1)**2
        )
        l1_Db = float(np.mean(db_norm)) * 0.25  # integrated over t in [0, 0.25]

        for step in range(M_sub):
            # Midpoint RK2 backward step
            u2_m = ((Y2 + 0.5) % 1.0 - 0.5) / delta
            env_m = np.exp(-u2_m**2)
            denv_m = -2.0 * u2_m * env_m / delta
            b1 = -delta * denv_m * np.sin(2 * np.pi * k_freq * Y1)
            b2 = delta * env_m * (2 * np.pi * k_freq) * np.cos(2 * np.pi * k_freq * Y1)
            Y1_h = Y1 - 0.5 * dt * b1
            Y2_h = Y2 - 0.5 * dt * b2
            u2_h = ((Y2_h + 0.5) % 1.0 - 0.5) / delta
            env_h = np.exp(-u2_h**2)
            denv_h = -2.0 * u2_h * env_h / delta
            b1_h = -delta * denv_h * np.sin(2 * np.pi * k_freq * Y1_h)
            b2_h = delta * env_h * (2 * np.pi * k_freq) * np.cos(2 * np.pi * k_freq * Y1_h)
            Y1 = (Y1 - dt * b1_h + 0.5) % 1.0 - 0.5
            Y2 = (Y2 - dt * b2_h + 0.5) % 1.0 - 0.5

        f1 = np.where(Y2 > 0, 1.0, -1.0)
        q1 = eval_Q(f1, m_eps)
        # Also compute single-scale V_{4*eps}(f1) vs V_{4*eps}(f0)!
        freq = np.fft.fftfreq(N) * N
        kx, ky = np.meshgrid(freq, freq, indexing='ij')
        xi2 = kx**2 + ky**2
        r4 = 4 * eps
        m_single = 1.0 - np.exp(-(np.pi**2) * (r4**2) * xi2)
        v0 = eval_Q(f0, m_single)
        v1 = eval_Q(f1, m_single)
        print(f"  N={N:3d}, ||Db||_L1={l1_Db:.2f}: dQ={q1-q0:.4f} (bounded!), while log(V_4eps(1)/V_4eps(0))={np.log(v1/v0):.4f} (grows!)")

    print("\n=== Test 2: 4-Direction Oblique Shears (0, 90, +45, -45 deg) Multi-Step Worst-Case f0 in [-1, 1] ===")
    dirs = [(1, 0), (0, 1), (1, 1), (1, -1)]
    for N in [64, 128, 256, 512]:
        eps = 1.0 / (N // 2)
        m_eps = make_m_eps(N, eps)
        rng = np.random.default_rng(314)
        # 32 steps cycling through all 4 directions (including diagonal hyperbolic strain!), total TV ~ 2.0
        K_steps = 32
        steps = []
        total_tv = 0.0
        amp = max(1, N // 32)
        for k in range(K_steps):
            a, b = dirs[k % 4]
            s = np.zeros(N, dtype=int)
            i0 = int((k * 0.381966 * N)) % N
            idx = (np.arange(N // 2) + i0) % N
            s[idx] = amp
            norm_ab = np.hypot(a, b)
            total_tv += norm_ab * (2.0 * amp / N)
            steps.append((a, b, s))

        def fwd(f):
            cur = f
            for a, b, s in steps:
                cur = apply_oblique_shear(cur, a, b, s)
            return cur

        def inv(g):
            cur = g
            for a, b, s in reversed(steps):
                cur = apply_oblique_shear(cur, a, b, -s)
            return cur

        f = rng.choice([-1.0, 1.0], size=(N, N))
        best = 0.0
        for it in range(25):
            g = fwd(f)
            val = abs(eval_Q(g, m_eps) - eval_Q(f, m_eps))
            best = max(best, val)
            Tg = np.fft.ifft2(m_eps * np.fft.fft2(g)).real
            Tf = np.fft.ifft2(m_eps * np.fft.fft2(f)).real
            Af = 2.0 * (inv(Tg) - Tf)
            alpha = 0.5 if it < 12 else 1.0
            f = np.clip((1 - alpha) * f + alpha * np.sign(Af), -1.0, 1.0)
        print(f"  N={N:3d}, TV={total_tv:.2f}: max |Q(Phi f0) - Q(f0)| = {best:.4f}, ratio |dQ|/TV = {best/total_tv:.4f}")

if __name__ == "__main__":
    test_oblique_and_vortex_strip()

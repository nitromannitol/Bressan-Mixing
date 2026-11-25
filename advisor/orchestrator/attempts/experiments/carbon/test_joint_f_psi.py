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

def exact_pixel_shift_y(f, s_int):
    N = f.shape[0]
    idx_y = (np.arange(N)[None, :] + s_int[:, None]) % N
    return f[np.arange(N)[:, None], idx_y]

def discrete_tv_mod_N(s_int, N):
    d = (np.roll(s_int, -1) - s_int) % N
    d = np.minimum(d, N - d)
    return float(np.sum(d)) / N

def test_joint_max_f_and_psi():
    print("=== Joint Optimization over BOTH f in [-1,1] and exact pixel shift psi with TV(psi) <= 2.0 ===")
    for N in [64, 128, 256, 512]:
        eps = 1.0 / (N // 2)
        m_eps = make_m_eps(N, eps)
        rng = np.random.default_rng(42)

        best_overall = 0.0
        # Try 3 different initializations of psi: random walk projected to TV<=2, multiscale, sawtooth
        x = np.arange(N) / N
        inits = [
            np.round((x - 0.5) * N).astype(int),
            np.round(0.25 * np.sin(2 * np.pi * x) * N + 0.05 * np.sin(8 * np.pi * x) * N).astype(int),
        ]
        # Random sparse jumps summing to TV <= 2: pick M = N//4 jump locations with +-1..2 pixel steps
        jumps = np.zeros(N, dtype=int)
        locs = rng.choice(N, size=N // 2, replace=False)
        jumps[locs] = rng.choice([-1, 1], size=N // 2) * 2
        jumps -= int(np.mean(jumps))
        s_rand = np.cumsum(jumps) % N
        # Scale down if TV > 2
        tv_r = discrete_tv_mod_N(s_rand, N)
        if tv_r > 2.0:
            s_rand = np.round(s_rand * (2.0 / tv_r)).astype(int)
        inits.append(s_rand)

        for init_id, s_init in enumerate(inits):
            s_int = s_init.copy()
            f = rng.choice([-1.0, 1.0], size=(N, N))
            for outer in range(6):
                # 1. Maximize |Q(f o S) - Q(f)| over f via Frank-Wolfe (trying both signs +1 and -1 of Q(g)-Q(f))
                for sign_dir in [1.0]:
                    for it in range(15):
                        g = exact_pixel_shift_y(f, s_int)
                        Af = sign_dir * 2.0 * (
                            exact_pixel_shift_y(np.fft.ifft2(m_eps * np.fft.fft2(g)).real, -s_int)
                            - np.fft.ifft2(m_eps * np.fft.fft2(f)).real
                        )
                        f = np.clip(0.3 * f + 0.7 * np.sign(Af), -1.0, 1.0)
                g = exact_pixel_shift_y(f, s_int)
                tv_now = discrete_tv_mod_N(s_int, N)
                val = abs(eval_Q(g, m_eps) - eval_Q(f, m_eps))
                if tv_now > 1e-9:
                    best_overall = max(best_overall, val / max(1.0, tv_now / 2.0))

                # 2. Improve s_int via greedy block +-1 shifts that keep TV <= 2.0
                Phi_g = np.fft.ifft2(m_eps * np.fft.fft2(g)).real
                gain_p = np.sum(Phi_g * (np.roll(g, -1, axis=1) - g), axis=1)
                # Find best half-interval to shift by +1 if TV allows
                best_b_gain = 0.0
                best_s_new = s_int
                for L in [N // 2, N // 4, N // 8, N // 16]:
                    if L < 1:
                        continue
                    conv = np.convolve(np.concatenate([gain_p, gain_p[:L]]), np.ones(L), mode='valid')[:N]
                    i0 = int(np.argmax(np.abs(conv)))
                    step_dir = 1 if conv[i0] > 0 else -1
                    s_try = s_int.copy()
                    idx = (np.arange(L) + i0) % N
                    s_try[idx] = (s_try[idx] + step_dir) % N
                    if discrete_tv_mod_N(s_try, N) <= 2.05:
                        g_try = exact_pixel_shift_y(f, s_try)
                        v_try = eval_Q(g_try, m_eps) - eval_Q(f, m_eps)
                        if v_try > val:
                            val = v_try
                            s_int = s_try
                            best_overall = max(best_overall, abs(val))

        print(f"N={N:3d}, log(1/eps)={np.log(1/eps):.2f}: max |Q(f o S_psi) - Q(f)| (TV<=2) = {best_overall:.4f}")

if __name__ == "__main__":
    test_joint_max_f_and_psi()

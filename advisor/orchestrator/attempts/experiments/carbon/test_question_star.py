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

def shift_y_int(f, s_int):
    N = f.shape[0]
    idx_y = (np.arange(N)[None, :] + s_int[:, None]) % N
    return f[np.arange(N)[:, None], idx_y]

def shift_x_int(f, s_int):
    N = f.shape[0]
    idx_x = (np.arange(N)[:, None] + s_int[None, :]) % N
    return f[idx_x, np.arange(N)[None, :]]

def test_multistep_question_star():
    print("=== Test Question Star: Optimize BOTH arbitrary initial set E (f0 in {-1,+1}) AND K=16 alternating H/V shears (total TV <= 2.0) ===")
    K_steps = 16
    for N in [64, 128, 256, 512]:
        eps = 1.0 / (N // 2)
        m_eps = make_m_eps(N, eps)
        rng = np.random.default_rng(2026)

        # Construct K_steps shears of total TV = 2.0 (each shear has TV = 2.0 / K_steps = 1/8)
        # Try several multi-step shear ensembles:
        # Ensemble 1: K_steps shears at shifted random locations, each a step of height 1/(2*K_steps) (~ N/(16) pixels)
        best_dQ = 0.0
        for trial, mode in enumerate(["shifted_steps", "multiscale_alternating", "tiny_1px_steps"]):
            if mode == "shifted_steps":
                steps = []
                amp = max(1, N // (2 * K_steps))
                actual_tv = 0.0
                for k in range(K_steps):
                    s = np.zeros(N, dtype=int)
                    i0 = (k * (N // K_steps) + 7 * k) % N
                    idx = (np.arange(N // 2) + i0) % N
                    s[idx] = amp
                    actual_tv += 2.0 * amp / N
                    steps.append(s)
            elif mode == "multiscale_alternating":
                steps = []
                actual_tv = 0.0
                x = np.arange(N) / N
                for k in range(K_steps):
                    m = (k // 2) % max(1, int(np.log2(N)) - 3) + 1
                    # TV of A * sin(2 pi 2^m x) is 4 * 2^m * A; set TV = 2.0 / K_steps -> A = 2.0 / (K_steps * 4 * 2^m)
                    A = 2.0 / (K_steps * 4.0 * (2**m))
                    s = np.round(A * np.sin(2 * np.pi * (2**m) * x + 0.5 * k) * N).astype(int)
                    d = (np.roll(s, -1) - s) % N
                    d = np.minimum(d, N - d)
                    actual_tv += np.sum(d) / N
                    steps.append(s)
            elif mode == "tiny_1px_steps":
                # N steps of 1-pixel half-torus shifts alternating H and V at golden-ratio positions! (Total TV = 2.0)
                steps = []
                actual_tv = 0.0
                for k in range(N):
                    s = np.zeros(N, dtype=int)
                    i0 = int((k * 0.6180339887 * N)) % N
                    idx = (np.arange(N // 2) + i0) % N
                    s[idx] = 1
                    actual_tv += 2.0 / N
                    steps.append(s)

            def forward_map(f):
                cur = f
                for k, s in enumerate(steps):
                    cur = shift_y_int(cur, s) if (k % 2 == 0) else shift_x_int(cur, s)
                return cur

            def inverse_map(g):
                cur = g
                for k in range(len(steps) - 1, -1, -1):
                    s = steps[k]
                    cur = shift_y_int(cur, -s) if (k % 2 == 0) else shift_x_int(cur, -s)
                return cur

            # Exact Frank-Wolfe to find WORST-CASE f0 in [-1, 1]^{N^2} for the composite diffeomorphism Phi = forward_map!
            # Since Phi is an EXACT pixel permutation, J(f0) = Q(Phi(f0)) - Q(f0) = <f0, (Phi^{-1} T_eps Phi - T_eps) f0>!
            f = rng.choice([-1.0, 1.0], size=(N, N))
            best_mode = 0.0
            for it in range(30):
                g = forward_map(f)
                val = abs(eval_Q(g, m_eps) - eval_Q(f, m_eps))
                best_mode = max(best_mode, val)
                Tg = np.fft.ifft2(m_eps * np.fft.fft2(g)).real
                Tf = np.fft.ifft2(m_eps * np.fft.fft2(f)).real
                Af = 2.0 * (inverse_map(Tg) - Tf)
                alpha = 0.5 if it < 15 else 1.0
                f = np.clip((1 - alpha) * f + alpha * np.sign(Af), -1.0, 1.0)
            norm_val = best_mode / max(1.0, actual_tv / 2.0)
            best_dQ = max(best_dQ, norm_val)
            print(f"  N={N:3d} {mode:22s} (TV={actual_tv:.2f}): max |Q(Phi f0)-Q(f0)| = {best_mode:.4f} (norm={norm_val:.4f})")

if __name__ == "__main__":
    test_multistep_question_star()

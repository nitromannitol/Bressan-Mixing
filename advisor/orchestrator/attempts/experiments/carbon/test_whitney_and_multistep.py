import numpy as np

def make_m_eps(N, eps, r0=0.25):
    freq = np.fft.fftfreq(N) * N
    kx, ky = np.meshgrid(freq, freq, indexing='ij')
    xi2 = kx**2 + ky**2
    s_grid = np.linspace(np.log(4 * eps), np.log(r0), 64)
    ds = s_grid[1] - s_grid[0]
    r_grid = np.exp(s_grid)
    weights = np.ones_like(s_grid)
    weights[0] = 0.5
    weights[-1] = 0.5
    m_eps = np.sum(weights[:, None, None] * (1.0 - np.exp(-(np.pi**2) * (r_grid[:, None, None]**2) * xi2[None, :, :])), axis=0) * ds
    return m_eps

def eval_Q(f, m_eps):
    N = f.shape[0]
    f_hat = np.fft.fft2(f)
    return float(np.sum(m_eps * (np.abs(f_hat)**2)) / (N**4))

def shift_y(f, psi):
    N = f.shape[0]
    ky = np.fft.fftfreq(N) * N
    f_hat_y = np.fft.fft(f, axis=1)
    phase = np.exp(2j * np.pi * psi[:, None] * ky[None, :])
    return np.fft.ifft(f_hat_y * phase, axis=1).real

def shift_x(f, phi):
    N = f.shape[0]
    kx = np.fft.fftfreq(N) * N
    f_hat_x = np.fft.fft(f, axis=0)
    phase = np.exp(2j * np.pi * phi[None, :] * kx[:, None])
    return np.fft.ifft(f_hat_x * phase, axis=0).real

def test_whitney_derivative():
    print("=== Test A: Exact Whitney-strip instantaneous derivative dQ/dtau at tau->0 vs finite tau=1/3 ===")
    for n_pow in [6, 7, 8, 9, 10]:
        N = 2**n_pow
        eps = 1.0 / (N // 4)
        m_eps = make_m_eps(N, eps)
        x = np.arange(N) / N
        # Signed x1 in [-0.5, 0.5)
        x1_signed = np.where(x < 0.5, x, x - 1.0)
        X1, X2 = np.meshgrid(x1_signed, x, indexing='ij')

        f = np.zeros((N, N))
        for k in range(2, n_pow - 1):
            mask_pos = (X1 >= 2.0**(-k - 1)) & (X1 < 2.0**(-k))
            mask_neg = (X1 <= -2.0**(-k - 1)) & (X1 > -2.0**(-k))
            f[mask_pos] = np.sin(2 * np.pi * (2**k) * X2[mask_pos])
            f[mask_neg] = np.cos(2 * np.pi * (2**k) * X2[mask_neg])

        # Sawtooth g with jump -1 at x1=0: g(x1) = x1 - 0.5 on (0, 1)
        g = x - 0.5  # TV(g) = 2
        tau_tiny = 1e-6
        q0 = eval_Q(f, m_eps)
        q_tiny = eval_Q(shift_y(f, tau_tiny * g), m_eps)
        q_third = eval_Q(shift_y(f, (1.0 / 3.0) * g), m_eps)
        deriv = (q_tiny - q0) / tau_tiny
        print(f"N={N:4d}, log(1/eps)={np.log(1/eps):.2f}: q0={q0:.4f}, dQ/dtau|_{0}={deriv:.4f}, |Q(tau=1/3)-Q(0)|={abs(q_third - q0):.4f}")

def cantor_function(N, levels):
    # Approximate devil's staircase on [0, 1] made periodic by subtracting x
    u = np.linspace(0, 1, N, endpoint=False)
    # ternary expansion
    c = np.zeros(N)
    rem = u.copy()
    reached_one = np.zeros(N, dtype=bool)
    for k in range(1, levels + 1):
        digit = np.floor(3 * rem).astype(int)
        rem = 3 * rem - digit
        is_one = (digit == 1) & (~reached_one)
        c[is_one] += 0.5**k
        c[(digit == 2) & (~reached_one)] += 0.5**k
        reached_one |= (digit == 1)
    psi = c - u  # periodic, TV <= 2
    tv = np.sum(np.abs(np.roll(psi, -1) - psi))
    return psi / tv

def test_cantor_and_multistep():
    print("\n=== Test B: Multi-step alternating 2D shears optimized from E_0 (total TV budget B = 2.0) ===")
    K_steps = 8  # 8 alternating H/V shears
    B_budget = 2.0
    for N in [64, 128, 256]:
        eps = 1.0 / (N // 4)
        m_eps = make_m_eps(N, eps)
        x = np.arange(N) / N
        _, X2 = np.meshgrid(x, x, indexing='ij')
        f0 = np.where((X2 > 0) & (X2 < 0.5), 1.0, 0.0)
        q0 = eval_Q(f0, m_eps)

        rng = np.random.default_rng(123)
        # Parameterize K_steps shear profiles v[k, i]
        v = rng.standard_normal((K_steps, N)) * 0.1
        # Also initialize half with Cantor and sawtooth modes
        v[0] = cantor_function(N, 6)
        v[1] = np.sin(2 * np.pi * x)

        freq = np.fft.fftfreq(N) * N
        best_dQ = 0.0
        lr = 0.08
        for it in range(200):
            # Normalize total TV across all K_steps to B_budget
            diffs = np.roll(v, -1, axis=1) - v
            abs_diffs = np.sqrt(diffs**2 + 1e-12)
            total_tv = np.sum(abs_diffs)
            profiles = v * (B_budget / total_tv)

            # Forward pass
            states = [f0]
            curr = f0
            for k in range(K_steps):
                if k % 2 == 0:
                    curr = shift_y(curr, profiles[k])
                else:
                    curr = shift_x(curr, profiles[k])
                states.append(curr)

            f_final = states[-1]
            f_hat = np.fft.fft2(f_final)
            q_final = float(np.sum(m_eps * (np.abs(f_hat)**2)) / (N**4))
            dQ = q_final - q0
            if dQ > best_dQ:
                best_dQ = dQ

            # Backward pass
            adj = 2.0 * np.fft.ifft2(m_eps * f_hat).real / (N**2)
            grad_profiles = np.zeros_like(profiles)
            for k in range(K_steps - 1, -1, -1):
                out_k = states[k + 1]
                if k % 2 == 0:
                    out_hat_y = np.fft.fft(out_k, axis=1)
                    dout = np.fft.ifft(2j * np.pi * freq[None, :] * out_hat_y, axis=1).real
                    grad_profiles[k] = np.sum(adj * dout, axis=1)
                    adj = shift_y(adj, -profiles[k])
                else:
                    out_hat_x = np.fft.fft(out_k, axis=0)
                    dout = np.fft.ifft(2j * np.pi * freq[:, None] * out_hat_x, axis=0).real
                    grad_profiles[k] = np.sum(adj * dout, axis=0)
                    adj = shift_x(adj, -profiles[k])

            # Backprop normalization profiles = v * (B_budget / total_tv)
            s_f = diffs / abs_diffs
            dtv_dv = -s_f + np.roll(s_f, 1, axis=1)
            dot_vp = np.sum(v * grad_profiles)
            grad_v = (B_budget / total_tv) * grad_profiles - (B_budget * dot_vp / (total_tv**2)) * dtv_dv

            v += lr * grad_v / (np.linalg.norm(grad_v) + 1e-12)

        print(f"N={N:4d}, log(1/eps)={np.log(1/eps):.2f}: q0={q0:.4f}, max dQ (budget B={B_budget}) = {best_dQ:.5f}, ratio dQ/B = {best_dQ/B_budget:.5f}")

if __name__ == "__main__":
    test_whitney_derivative()
    test_cantor_and_multistep()

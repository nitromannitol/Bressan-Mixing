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

def test_prop_4_3():
    print("=== Verify Prop 4.3(1): Whitney-strip with n_k = 2^{k-3} and step g ===")
    for n_pow in [7, 8, 9, 10]:
        N = 2**n_pow
        eps = 1.0 / (N // 4)
        m_eps = make_m_eps(N, eps)
        x = np.arange(N) / N
        x1_signed = np.where(x < 0.5, x, x - 1.0)
        X1, X2 = np.meshgrid(x1_signed, x, indexing='ij')

        f = np.zeros((N, N))
        for k in range(3, n_pow - 1):
            nk = 2**(k - 3)
            mask_pos = (X1 >= 2.0**(-k - 1)) & (X1 < 2.0**(-k))
            mask_neg = (X1 <= -2.0**(-k - 1)) & (X1 > -2.0**(-k))
            f[mask_pos] = np.sin(2 * np.pi * nk * X2[mask_pos])
            f[mask_neg] = np.cos(2 * np.pi * nk * X2[mask_neg])

        g = np.where((x1_signed >= 0) & (x1_signed < 0.25), -0.5,
            np.where((x1_signed < 0) & (x1_signed > -0.25), 0.5, 0.0))
        q0 = eval_Q(f, m_eps)
        tau = 1e-6
        q_tiny = eval_Q(shift_y(f, tau * g), m_eps)
        q_finite = eval_Q(shift_y(f, 0.37 * g), m_eps)
        print(f"N={N:4d}, log(1/eps)={np.log(1/eps):.2f}: dQ/dtau|_0={(q_tiny - q0)/tau:.4f}, |Q(0.37)-Q(0)|={abs(q_finite - q0):.4f}")

def test_proper_multistep_optimization():
    print("\n=== Test Proper Multi-Step Optimization from E_0 (parameterized by jump increments w_k) ===")
    # Parameterize each profile psi_k as cumulative sum of zero-mean jump increments d_k!
    # Then TV(psi_k) = sum_i |d_k[i]| (L1 norm of increments, completely scale-free!).
    K_steps = 12
    B_budget = 2.0
    for N in [64, 128, 256, 512]:
        eps = 1.0 / (N // 2)
        m_eps = make_m_eps(N, eps)
        x = np.arange(N) / N
        _, X2 = np.meshgrid(x, x, indexing='ij')
        f0 = np.where((X2 > 0) & (X2 < 0.5), 1.0, -1.0)
        q0 = eval_Q(f0, m_eps)

        rng = np.random.default_rng(7)
        # Initialize with smooth sinusoidal shears (known good mixer) + random sparse spikes
        d = rng.standard_normal((K_steps, N)) * (0.2 / N)
        for k in range(K_steps):
            s = np.sin(2 * np.pi * x + 0.7 * k)
            d[k] += np.roll(s, -1) - s

        freq = np.fft.fftfreq(N) * N
        best_dQ = 0.0
        lr = 0.15
        for it in range(180):
            # Enforce zero-sum per row so cumsum is periodic
            d_zero = d - np.mean(d, axis=1, keepdims=True)
            abs_d = np.sqrt(d_zero**2 + (1e-8 / N)**2)
            total_tv = np.sum(abs_d)
            d_norm = d_zero * (B_budget / total_tv)
            profiles = np.cumsum(d_norm, axis=1)
            profiles -= np.mean(profiles, axis=1, keepdims=True)

            states = [f0]
            curr = f0
            for k in range(K_steps):
                curr = shift_y(curr, profiles[k]) if (k % 2 == 0) else shift_x(curr, profiles[k])
                states.append(curr)

            f_final = states[-1]
            f_hat = np.fft.fft2(f_final)
            q_final = float(np.sum(m_eps * (np.abs(f_hat)**2)) / (N**4))
            dQ = q_final - q0
            if dQ > best_dQ:
                best_dQ = dQ

            adj = 2.0 * np.fft.ifft2(m_eps * f_hat).real / (N**2)
            grad_profiles = np.zeros_like(profiles)
            for k in range(K_steps - 1, -1, -1):
                out_k = states[k + 1]
                if k % 2 == 0:
                    out_hat = np.fft.fft(out_k, axis=1)
                    dout = np.fft.ifft(2j * np.pi * freq[None, :] * out_hat, axis=1).real
                    grad_profiles[k] = np.sum(adj * dout, axis=1)
                    adj = shift_y(adj, -profiles[k])
                else:
                    out_hat = np.fft.fft(out_k, axis=0)
                    dout = np.fft.ifft(2j * np.pi * freq[:, None] * out_hat, axis=0).real
                    grad_profiles[k] = np.sum(adj * dout, axis=0)
                    adj = shift_x(adj, -profiles[k])

            # Backprop profiles -> d_norm: profiles[k, j] = sum_{i <= j} d_norm[k, i] - mean
            gp_zero = grad_profiles - np.mean(grad_profiles, axis=1, keepdims=True)
            grad_d_norm = np.cumsum(gp_zero[:, ::-1], axis=1)[:, ::-1]

            # Backprop d_norm = d_zero * (B / total_tv)
            dot_dg = np.sum(d_zero * grad_d_norm)
            grad_d_zero = (B_budget / total_tv) * grad_d_norm - (B_budget * dot_dg / (total_tv**2)) * (d_zero / abs_d)
            grad_d = grad_d_zero - np.mean(grad_d_zero, axis=1, keepdims=True)

            d += lr * grad_d / (np.linalg.norm(grad_d) + 1e-12)
            if it == 100:
                lr *= 0.4

        print(f"N={N:4d}, log(1/eps)={np.log(1/eps):.2f}: q0={q0:.4f}, max dQ (B={B_budget}) = {best_dQ:.5f}, dQ/B = {best_dQ/B_budget:.5f}")

if __name__ == "__main__":
    test_prop_4_3()
    test_proper_multistep_optimization()

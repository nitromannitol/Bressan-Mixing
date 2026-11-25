import numpy as np

def compute_Q_eps(f, eps, r0=0.25):
    """
    Compute logarithmic Sobolev quadratic form Q_eps(f) on T^2 (grid N x N):
    Q_eps(f) = sum_{xi != 0} m_eps(xi) |f_hat(xi)|^2 / N^4
    where m_eps(xi) = int_{2*eps}^{r0} (1 - exp(-pi^2 r^2 |xi|^2)) dr/r
    """
    N = f.shape[0]
    f_hat = np.fft.fft2(f)
    freq = np.fft.fftfreq(N) * N  # integer frequencies
    kx, ky = np.meshgrid(freq, freq, indexing='ij')
    xi2 = kx**2 + ky**2

    # Integrate (1 - exp(-pi^2 r^2 xi2)) / r from 2*eps to r0 using Gauss-Legendre in log(r)
    s_grid = np.linspace(np.log(2 * eps), np.log(r0), 64)
    ds = s_grid[1] - s_grid[0]
    r_grid = np.exp(s_grid)  # shape (64,)
    # kernel (64, N, N)
    weights = np.ones_like(s_grid)
    weights[0] = 0.5
    weights[-1] = 0.5
    m_eps = np.sum(weights[:, None, None] * (1.0 - np.exp(-(np.pi**2) * (r_grid[:, None, None]**2) * xi2[None, :, :])), axis=0) * ds

    energy = np.sum(m_eps * (np.abs(f_hat)**2)) / (N**4)
    return float(energy), m_eps

def apply_vertical_shear_fft(f, psi):
    """
    Compute g(x1, x2) = f(x1, x2 + psi(x1) mod 1) exactly in Fourier x2!
    f: (N, N), psi: (N,)
    """
    N = f.shape[0]
    f_hat_y = np.fft.fft(f, axis=1)  # FFT along x2
    ky = np.fft.fftfreq(N) * N       # (N,)
    phase = np.exp(2j * np.pi * psi[:, None] * ky[None, :])
    g = np.fft.ifft(f_hat_y * phase, axis=1).real
    return g

def tv_periodic(psi):
    """Total variation int_{T^1} |psi'(x)| dx of periodic array psi."""
    return float(np.sum(np.abs(np.roll(psi, -1) - psi)))

def test_multiscale_adversary():
    print("=== Test 1: Multiscale shear adversary vs Q_eps(f) ===")
    for n_pow in [6, 7, 8, 9, 10]:
        N = 2**n_pow
        eps = 1.0 / (N // 2)
        x = np.arange(N) / N
        X1, X2 = np.meshgrid(x, x, indexing='ij')

        # Multiscale psi: sum_{m=1}^M (1/M) * 2^{-m} * sgn(sin(2 pi 2^m x1))
        M = n_pow - 2
        psi = np.zeros(N)
        for m in range(1, M + 1):
            psi += (1.0 / M) * (2.0**(-m)) * np.sign(np.sin(2 * np.pi * (2**m) * x + 0.123 * m))
        psi /= tv_periodic(psi)  # normalize TV(psi) = 1

        # Test A: Whitney-strip f around jumps
        f_whitney = np.zeros((N, N))
        for m in range(1, M + 1):
            # near jumps of 2^m, put sin/cos of various frequencies
            f_whitney += np.sin(2 * np.pi * (2**m) * X1) * np.cos(2 * np.pi * (2**m) * X2)
        f_whitney = np.sign(f_whitney)

        q0, _ = compute_Q_eps(f_whitney, eps)
        q1, _ = compute_Q_eps(apply_vertical_shear_fft(f_whitney, psi), eps)
        print(f"N={N:4d}, log(1/eps)={np.log(1/eps):.2f}: Whitney |dQ|/TV = {abs(q1 - q0):.5f} (q0={q0:.4f}, q1={q1:.4f})")

def test_gradient_ascent_adversary():
    print("\n=== Test 2: Adversarial optimization of (f, psi) to maximize (Q_eps(f o S_psi) - Q_eps(f)) ===")
    for N in [64, 128, 256, 512]:
        eps = 2.0 / N
        _, m_eps = compute_Q_eps(np.zeros((N, N)), eps)
        rng = np.random.default_rng(42)

        # Parameterize f in [-1, 1] via tanh(u), psi via v normalized to TV(psi) = 1
        u = rng.standard_normal((N, N)) * 0.5
        v = rng.standard_normal(N) * 0.1

        ky = np.fft.fftfreq(N) * N
        best_diff = 0.0

        lr_u = 2.0
        lr_v = 0.05
        for step in range(250):
            f = np.tanh(2.0 * u)
            tv = np.sum(np.sqrt((np.roll(v, -1) - v)**2 + 1e-12))
            psi = v / tv

            # g = f o S_psi
            f_hat_y = np.fft.fft(f, axis=1)
            phase = np.exp(2j * np.pi * psi[:, None] * ky[None, :])
            g_hat_y = f_hat_y * phase
            g = np.fft.ifft(g_hat_y, axis=1).real

            # Objective J = Q_eps(g) - Q_eps(f)
            f_hat = np.fft.fft2(f)
            g_hat = np.fft.fft2(g)
            J = float(np.sum(m_eps * (np.abs(g_hat)**2 - np.abs(f_hat)**2)) / (N**4))
            if abs(J) > best_diff:
                best_diff = abs(J)

            # Exact gradient wrt g and f:
            # d Q_eps(h) / d h = 2 * ifft2(m_eps * fft2(h)).real / N^2
            grad_g = 2.0 * np.fft.ifft2(m_eps * g_hat).real / (N**2)
            grad_f_direct = -2.0 * np.fft.ifft2(m_eps * f_hat).real / (N**2)

            # Backprop g -> (f, psi):
            # J_g = sum_{x1, x2} grad_g(x1, x2) g(x1, x2)
            # dg / dpsi(x1) = ifft(2j pi ky * g_hat_y, axis=1).real
            dg_dpsi = np.fft.ifft(2j * np.pi * ky[None, :] * g_hat_y, axis=1).real
            grad_psi = np.sum(grad_g * dg_dpsi, axis=1)

            # grad_f from g: adjoint of shift by +psi is shift by -psi
            grad_g_hat_y = np.fft.fft(grad_g, axis=1)
            grad_f_from_g = np.fft.ifft(grad_g_hat_y * np.conj(phase), axis=1).real
            grad_f = grad_f_direct + grad_f_from_g

            grad_u = grad_f * (1.0 - f**2) * 2.0

            # Backprop psi = v / tv -> v
            diff_f = np.roll(v, -1) - v
            s_f = diff_f / np.sqrt(diff_f**2 + 1e-12)
            dtv_dv = -s_f + np.roll(s_f, 1)
            dot_vp = np.sum(v * grad_psi)
            grad_v = grad_psi / tv - (dot_vp / (tv**2)) * dtv_dv

            u += lr_u * grad_u / (np.linalg.norm(grad_u) + 1e-12)
            v += lr_v * grad_v / (np.linalg.norm(grad_v) + 1e-12)

        print(f"N={N:4d}, log(1/eps)={np.log(1/eps):.2f}: max |Q_eps(f o S_psi) - Q_eps(f)| (TV=1, |f|<=1) = {best_diff:.5f}")

if __name__ == "__main__":
    test_multiscale_adversary()
    test_gradient_ascent_adversary()

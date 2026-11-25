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

def shift_y(f, psi):
    N = f.shape[0]
    ky = np.fft.fftfreq(N) * N
    return np.fft.ifft(np.fft.fft(f, axis=1) * np.exp(2j * np.pi * psi[:, None] * ky[None, :]), axis=1).real

def shift_x(f, phi):
    N = f.shape[0]
    kx = np.fft.fftfreq(N) * N
    return np.fft.ifft(np.fft.fft(f, axis=0) * np.exp(2j * np.pi * phi[None, :] * kx[:, None]), axis=0).real

def eval_Q(f, m_eps):
    N = f.shape[0]
    return float(np.sum(m_eps * (np.abs(np.fft.fft2(f))**2)) / (N**4))

def test_step_A_scale_free():
    print("=== Scale-Free Test of Step A: sup_{|f|<=1, TV(psi)=2} |Q_eps(f o S_psi) - Q_eps(f)| ===")
    for N in [64, 128, 256, 512]:
        eps = 1.0 / (N // 2)
        m_eps = make_m_eps(N, eps)
        x = np.arange(N) / N
        ky = np.fft.fftfreq(N) * N

        # Test structured psi candidates: (1) sawtooth, (2) Cantor, (3) Weierstrass-BV sum_{m} (1/M) 2^{-m} sgn(sin(2^m))
        M = int(np.log2(N)) - 2
        psi_list = []
        # 1. Sawtooth
        p1 = x - 0.5
        p1 *= 2.0 / np.sum(np.abs(np.roll(p1, -1) - p1))
        psi_list.append(("sawtooth", p1))
        # 2. Multiscale BV
        p2 = sum((1.0 / M) * (2.0**(-m)) * np.sign(np.sin(2 * np.pi * (2**m) * x + 0.3 * m)) for m in range(1, M + 1))
        p2 *= 2.0 / np.sum(np.abs(np.roll(p2, -1) - p2))
        psi_list.append(("multiscale_step", p2))
        # 3. Multiscale tiny jumps: M_k = 2^m jumps of tiny size
        p3 = sum((1.0 / (m**1.5)) * (2.0**(-m)) * ((2**m * x) % 1.0 - 0.5) for m in range(1, M + 1))
        p3 *= 2.0 / np.sum(np.abs(np.roll(p3, -1) - p3))
        psi_list.append(("multiscale_saw", p3))

        results = []
        rng = np.random.default_rng(99)
        for name, psi in psi_list:
            # Maximize Q_eps(f o S_psi) - Q_eps(f) over f in [-1, 1] using Frank-Wolfe / sign gradient!
            # Note: J(f) = <f, (S_psi^* T_eps S_psi - T_eps) f> is a QUADRATIC FORM on [-1, 1]^{N^2}!
            # Power iteration / Frank-Wolfe with sign(A f) finds near-global maximum of quadratic form on hypercube!
            f = rng.choice([-1.0, 1.0], size=(N, N))
            best = 0.0
            for it in range(40):
                g = shift_y(f, psi)
                Af = 2.0 * shift_y(np.fft.ifft2(m_eps * np.fft.fft2(g)).real, -psi) - 2.0 * np.fft.ifft2(m_eps * np.fft.fft2(f)).real
                val = eval_Q(g, m_eps) - eval_Q(f, m_eps)
                if abs(val) > best:
                    best = abs(val)
                # Mix toward sign(Af)
                f_new = np.sign(Af)
                alpha = 0.5 if it < 20 else 1.0
                f = np.clip((1 - alpha) * f + alpha * f_new, -1.0, 1.0)
            results.append(f"{name}:{best:.4f}")
        print(f"N={N:3d}, log(1/eps)={np.log(1/eps):.2f} -> " + ", ".join(results))

def test_depauw_vs_budget():
    print("\n=== Explicit Multiscale Alternating Shear Cascade from E_0 with Fixed Budget B = 4.0 vs B = log2(N) ===")
    for N in [64, 128, 256, 512]:
        eps = 1.0 / (N // 2)
        m_eps = make_m_eps(N, eps)
        x = np.arange(N) / N
        X1, X2 = np.meshgrid(x, x, indexing='ij')
        f0 = np.where((X2 > 0) & (X2 < 0.5), 1.0, -1.0)
        q0 = eval_Q(f0, m_eps)

        K = int(np.log2(N)) - 2
        # Case 1: Depauw-type cascade with FIXED total TV budget B = 4.0 spread equally (4.0 / (2K) per shear)
        f_fixed = f0.copy()
        for k in range(1, K + 1):
            # shear at frequency 2^{k-1}: TV of A sin(2 pi 2^{k-1} x) is 4 * 2^{k-1} * A
            # To make TV = 4.0 / (2K), set A = (4.0 / (2K)) / (4 * 2^{k-1}) = 1 / (2 K 2^{k-1})
            A = 4.0 / (2 * K * 4 * (2**(k - 1)))
            f_fixed = shift_y(f_fixed, A * np.sin(2 * np.pi * (2**(k - 1)) * x))
            f_fixed = shift_x(f_fixed, A * np.sin(2 * np.pi * (2**(k - 1)) * x))
        dQ_fixed = eval_Q(f_fixed, m_eps) - q0

        # Case 2: Standard Baker/Pierrehumbert cascade with TV = 2.0 PER STEP (total TV = 4 K ~ 4 log2(1/eps))
        f_log = f0.copy()
        for k in range(1, K + 1):
            # Macroscopic shear A sin(2 pi x) with A = 0.5 -> TV = 2.0 per shear!
            f_log = shift_y(f_log, 0.5 * np.sin(2 * np.pi * x + 0.9 * k))
            f_log = shift_x(f_log, 0.5 * np.sin(2 * np.pi * x + 1.7 * k))
        dQ_log = eval_Q(f_log, m_eps) - q0

        print(f"N={N:3d}, K={K}: Fixed-TV(B=4) dQ={dQ_fixed:.4f} | Log-TV(B={4*K}) dQ={dQ_log:.4f} (dQ/B={dQ_log/(4*K):.4f})")

if __name__ == "__main__":
    test_step_A_scale_free()
    test_depauw_vs_budget()

import numpy as np

def make_logbesov_multiplier(n, eps):
    """Exact Fourier multiplier m_eps(k) = int_{eps^2}^1 (1 - exp(-8*pi^2*|k|^2*s)) ds/s."""
    from scipy.special import exp1
    freqs = np.fft.fftfreq(n) * n
    kx, ky = np.meshgrid(freqs, freqs, indexing='ij')
    k2 = kx**2 + ky**2
    c = 8.0 * np.pi**2 * k2
    m = np.zeros_like(c)
    nz = c > 0
    # int_{eps^2}^1 (1 - e^{-c s}) ds/s = log(1/eps^2) - (E_1(c*eps^2) - E_1(c))
    m[nz] = np.log(1.0 / eps**2) - (exp1(c[nz] * eps**2) - exp1(c[nz]))
    return m, kx, ky

def dF_dt(g, b1, b2, m, kx, ky):
    """Exact d/dt F_eps(g) = -2 * <g, b . grad(T_eps g)> = 2 * <b . grad(g), T_eps g> (div b = 0)."""
    ghat = np.fft.fft2(g)
    Tg_hat = m * ghat
    dTg_x = np.fft.ifft2(2j * np.pi * kx * Tg_hat).real
    dTg_y = np.fft.ifft2(2j * np.pi * ky * Tg_hat).real
    return float(-2.0 * np.mean(g * (b1 * dTg_x + b2 * dTg_y)))

def grad_g_dF_dt(g, b1, b2, m, kx, ky):
    """Exact gradient wrt g of d/dt F_eps(g) = -2 <g, b.grad(T_eps g)> = -<g, (b.grad T + T b.grad^T) g>."""
    # Note: d/dt F_eps(g) = -2 <g, b.grad(T g)>.
    # Since div b = 0, (b.grad)^* = -b.grad, so adjoint of (b.grad T) is -T (b.grad)!
    # Hence functional derivative wrt g is: -2 * (b.grad(T g) - T(b.grad g)) = -2 * [b.grad, T] g!
    ghat = np.fft.fft2(g)
    Tg_hat = m * ghat
    dTg_x = np.fft.ifft2(2j * np.pi * kx * Tg_hat).real
    dTg_y = np.fft.ifft2(2j * np.pi * ky * Tg_hat).real
    term1 = b1 * dTg_x + b2 * dTg_y

    dg_x = np.fft.ifft2(2j * np.pi * kx * ghat).real
    dg_y = np.fft.ifft2(2j * np.pi * ky * ghat).real
    b_dg = b1 * dg_x + b2 * dg_y
    term2 = np.fft.ifft2(m * np.fft.fft2(b_dg)).real
    return -2.0 * (term1 - term2)

def max_dF_dt(b1, b2, m, kx, ky, n_starts=6, n_iters=60):
    """Maximize |d/dt F_eps(g)| over g in [-1, 1]^{n x n} via projected power/ascent."""
    n = b1.shape[0]
    rng = np.random.default_rng(42)
    best = 0.0
    best_g = None
    for s in range(n_starts):
        if s == 0:
            g = np.sign(rng.standard_normal((n, n)))
        elif s == 1:
            # Multi-scale radial/angular pattern around (0.5, 0.5)
            coords = (np.arange(n) + 0.5) / n - 0.5
            gx, gy = np.meshgrid(coords, coords, indexing='ij')
            r = np.sqrt(gx**2 + gy**2) + 1e-9
            th = np.arctan2(gy, gx)
            g = np.sign(np.sin(2*th) * np.sin(2*np.pi*np.log2(r + 1/n)))
        else:
            # Smooth random + sign
            g = rng.standard_normal((n, n))
            g /= (np.abs(g).max() + 1e-12)
        sgn = 1.0 if s % 2 == 0 else -1.0
        for _ in range(n_iters):
            gr = grad_g_dF_dt(g, b1, b2, m, kx, ky)
            g_new = np.sign(sgn * gr)
            if np.array_equal(g_new, g):
                break
            g = g_new
        val = abs(dF_dt(g, b1, b2, m, kx, ky))
        if val > best:
            best = val
            best_g = g.copy()
    return best, best_g

if __name__ == "__main__":
    print("=== Testing max_{|g|<=1} |d/dt F_eps(g)| for UNIT H^1-norm localized vortices/quadrupoles/jets ===")
    for n in [64, 128]:
        eps = 1.0 / n
        m, kx, ky = make_logbesov_multiplier(n, eps)
        coords = np.arange(n) / n - 0.5
        gx, gy = np.meshgrid(coords, coords, indexing='ij')
        print(f"\n--- n = {n}, log(n) = {np.log(n):.3f} ---")
        for r in [0.16, 0.08, 0.04, 0.02]:
            if r < 1.5 / n:
                continue
            R2 = (gx**2 + gy**2) / (r**2)
            for name, psi_raw in [
                ("vortex", np.exp(-0.5 * R2)),
                ("quad", (gx * gy / r**2) * np.exp(-0.5 * R2)),
            ]:
                psi_hat = np.fft.fft2(psi_raw)
                b1 = np.fft.ifft2(-2j * np.pi * ky * psi_hat).real
                b2 = np.fft.ifft2(2j * np.pi * kx * psi_hat).real
                db1x = np.fft.ifft2(2j * np.pi * kx * np.fft.fft2(b1)).real
                db1y = np.fft.ifft2(2j * np.pi * ky * np.fft.fft2(b1)).real
                db2x = np.fft.ifft2(2j * np.pi * kx * np.fft.fft2(b2)).real
                db2y = np.fft.ifft2(2j * np.pi * ky * np.fft.fft2(b2)).real
                Db = np.sqrt(db1x**2 + db1y**2 + db2x**2 + db2y**2)
                L1 = float(np.mean(Db))
                b1 /= L1; b2 /= L1; Db /= L1
                LlogL = float(np.mean(Db * np.log1p(Db)))
                val, _ = max_dF_dt(b1, b2, m, kx, ky)
                print(f"  r={r:.3f} (log(1/r)={np.log(1/r):.2f}) | {name:6s} | ||Db||_L1=1.00 | ||Db||_LlogL={LlogL:5.2f} | max|dF/dt|={val:6.3f}")
            b1 = np.exp(-0.5 * (gy / r)**2)
            b1 -= b1.mean()
            b2 = np.zeros_like(b1)
            db1y = np.fft.ifft2(2j * np.pi * ky * np.fft.fft2(b1)).real
            L1 = float(np.mean(np.abs(db1y)))
            b1 /= L1; db1y /= L1
            LlogL = float(np.mean(np.abs(db1y) * np.log1p(np.abs(db1y))))
            val, _ = max_dF_dt(b1, b2, m, kx, ky)
            print(f"  r={r:.3f} (log(1/r)={np.log(1/r):.2f}) | jet    | ||Db||_L1=1.00 | ||Db||_LlogL={LlogL:5.2f} | max|dF/dt|={val:6.3f}")
            b1 = np.tanh(np.sin(2*np.pi*gy) / (2*np.pi*r))
            b1 -= b1.mean()
            b2 = np.zeros_like(b1)
            db1y = np.fft.ifft2(2j * np.pi * ky * np.fft.fft2(b1)).real
            L1 = float(np.mean(np.abs(db1y)))
            b1 /= L1; db1y /= L1
            LlogL = float(np.mean(np.abs(db1y) * np.log1p(np.abs(db1y))))
            val, _ = max_dF_dt(b1, b2, m, kx, ky)
            print(f"  r={r:.3f} (log(1/r)={np.log(1/r):.2f}) | step   | ||Db||_L1=1.00 | ||Db||_LlogL={LlogL:5.2f} | max|dF/dt|={val:6.3f}")

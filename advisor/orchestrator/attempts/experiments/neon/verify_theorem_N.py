import numpy as np

def verify_H1_difference_quotient():
    """Numerically verify Theorem N's cancellation-preserving maximal inequality:
      |b(x) - b(y)| / d(x, y) <= N_phi(Db)(x) + M_psi(Db)(x) + M_psi(Db)(y)
    and verify that ||N_phi(Db)||_{L^1} + ||M_psi(Db)||_{L^1} stays O(1) uniformly as r -> 0
    on BOTH divergence-free AND compressible localized flows (where ||M(|Db|)||_{L^1} blows up as log(1/r)!).
    """
    n = 128
    xs = np.arange(n) / n
    X, Y = np.meshgrid(xs, xs, indexing='ij')

    # Periodic smooth radial kernel phi(z) = C * exp(-|z|^2 / (2*sigma^2))?
    # Better: use exact compactly supported C^2 radial kernel phi(z) = C * (1 - |z|^2)^3_+ on |z| <= 1,
    # computed via FFT!
    def eval_kernels_fft(t, n):
        """Return FFTs of phi_t(w), psi1_t(w) = w1/t * phi_t(w), psi2_t(w) = w2/t * phi_t(w) on T^2."""
        # Centered coordinates in [-0.5, 0.5)
        u = np.fft.fftfreq(n)  # in [-0.5, 0.5)
        U, V = np.meshgrid(u, u, indexing='ij')
        # Handle torus wraparound for t up to 0.5 (actually check t in [1/n, 0.45])
        phi = np.zeros((n, n), dtype=np.float64)
        psi1 = np.zeros((n, n), dtype=np.float64)
        psi2 = np.zeros((n, n), dtype=np.float64)
        for mx in (-1, 0, 1):
            for my in (-1, 0, 1):
                wx = (U + mx) / t
                wy = (V + my) / t
                r2 = wx**2 + wy**2
                mask = r2 < 1.0
                val = np.where(mask, (1.0 - r2)**3, 0.0)
                phi += val
                psi1 += val * wx
                psi2 += val * wy
        # Normalize so sum(phi) = 1 (discrete integral = 1)
        s = np.sum(phi)
        phi /= s
        psi1 /= s
        psi2 /= s
        return np.fft.fft2(phi), np.fft.fft2(psi1), np.fft.fft2(psi2)

    def compute_maximal_G_and_HL(b1, b2):
        """Compute:
        1) G(x) = N_phi(Db)(x) + M_psi1(Db)(x) + M_psi2(Db)(x) (cancellation-preserving!)
        2) HL(x) = M(|Db|)(x) (classical Hardy-Littlewood maximal function of |Db|!)
        using dyadic/fine scales t from 1.5/n to 0.45."""
        # Spectral derivatives of b1, b2
        freqs = np.fft.fftfreq(n, d=1.0/n)
        kx, ky = np.meshgrid(freqs, freqs, indexing='ij')
        b1h, b2h = np.fft.fft2(b1), np.fft.fft2(b2)
        db11 = np.fft.ifft2(2j*np.pi*kx * b1h).real
        db12 = np.fft.ifft2(2j*np.pi*ky * b1h).real
        db21 = np.fft.ifft2(2j*np.pi*kx * b2h).real
        db22 = np.fft.ifft2(2j*np.pi*ky * b2h).real
        Db_abs = np.sqrt(db11**2 + db12**2 + db21**2 + db22**2)
        db_hats = [np.fft.fft2(db11), np.fft.fft2(db12), np.fft.fft2(db21), np.fft.fft2(db22)]
        abs_hat = np.fft.fft2(Db_abs)

        # Normalize to ||Db||_{L^1} = 1
        norm1 = float(np.mean(Db_abs))
        db_hats = [h / norm1 for h in db_hats]
        abs_hat = abs_hat / norm1
        b1_n, b2_n = b1 / norm1, b2 / norm1

        N_phi = np.zeros((n, n), dtype=np.float64)
        M_psi = np.zeros((n, n), dtype=np.float64)
        HL = np.zeros((n, n), dtype=np.float64)

        ts = np.geomspace(2.0/n, 0.45, 22)
        for t in ts:
            phi_h, psi1_h, psi2_h = eval_kernels_fft(t, n)
            # Db * phi_t (4 components -> Frobenius norm)
            c_phi = [np.fft.ifft2(h * phi_h).real for h in db_hats]
            mag_phi = np.sqrt(sum(c**2 for c in c_phi))
            # Non-tangential max over |z - x| <= t: approximate by max over shifts in disk of radius t
            rad = max(1, int(np.ceil(t * n)))
            if rad <= 8:
                nt_mag = mag_phi.copy()
                for dx in range(-rad, rad + 1):
                    for dy in range(-rad, rad + 1):
                        if dx*dx + dy*dy <= rad*rad:
                            nt_mag = np.maximum(nt_mag, np.roll(np.roll(mag_phi, dx, axis=0), dy, axis=1))
            else:
                # Sample 24 points on disk of radius rad + center (fast and accurate for smooth mag_phi)
                nt_mag = mag_phi.copy()
                for r_frac in (0.5, 1.0):
                    for ang in np.linspace(0, 2*np.pi, 16, endpoint=False):
                        dx = int(round(r_frac * rad * np.cos(ang)))
                        dy = int(round(r_frac * rad * np.sin(ang)))
                        nt_mag = np.maximum(nt_mag, np.roll(np.roll(mag_phi, dx, axis=0), dy, axis=1))
            N_phi = np.maximum(N_phi, nt_mag)

            # (d1 b * psi1_t + d2 b * psi2_t) -> vector of 2 components (for b1 and b2)
            v1 = np.fft.ifft2(db_hats[0] * psi1_h + db_hats[1] * psi2_h).real
            v2 = np.fft.ifft2(db_hats[2] * psi1_h + db_hats[3] * psi2_h).real
            M_psi = np.maximum(M_psi, np.hypot(v1, v2))

            # Classical Hardy-Littlewood M(|Db|)
            hl_t = np.fft.ifft2(abs_hat * phi_h).real
            HL = np.maximum(HL, hl_t)

        G = N_phi + M_psi
        # Verify pointwise difference quotient inequality on 5000 random pairs (x, y)!
        rng = np.random.default_rng(7)
        ix = rng.integers(0, n, size=5000)
        iy = rng.integers(0, n, size=5000)
        jx = rng.integers(0, n, size=5000)
        jy = rng.integers(0, n, size=5000)
        dx = np.abs(ix - jx) / n
        dx = np.minimum(dx, 1.0 - dx)
        dy = np.abs(iy - jy) / n
        dy = np.minimum(dy, 1.0 - dy)
        dist = np.hypot(dx, dy)
        valid = dist >= 2.0 / n
        lhs = np.hypot(b1_n[ix, iy] - b1_n[jx, jy], b2_n[ix, iy] - b2_n[jx, jy])[valid] / dist[valid]
        rhs = (N_phi[ix, iy] + M_psi[ix, iy] + M_psi[jx, jy])[valid]
        max_quot = float(np.max(lhs / np.maximum(rhs, 1e-12)))
        return float(np.mean(G)), float(np.mean(HL)), max_quot

    print(f"{'Velocity family (||Db||_L1 = 1)':32s} | {'r':>6s} | {'||G||_L1 (H1)':>13s} | {'||M(|Db|)||_L1':>14s} | {'max LHS/RHS':>11s}")
    print("-" * 88)
    for r in [0.16, 0.08, 0.04, 0.02]:
        dx = X - 0.5
        dy = Y - 0.5
        r2 = dx**2 + dy**2
        # 1. Compressible localized radial pump (div b != 0, curl b = 0!)
        # b = nabla(exp(-r^2/(2 r0^2))) -> compactly localized, div b != 0, int Db = 0!
        g_gauss = np.exp(-r2 / (2.0 * r**2))
        b1_c = -(dx / r**2) * g_gauss
        b2_c = -(dy / r**2) * g_gauss
        g_l1, hl_l1, mq = compute_maximal_G_and_HL(b1_c, b2_c)
        print(f"{'Compressible radial pump':32s} | {r:6.3f} | {g_l1:13.4f} | {hl_l1:14.4f} | {mq:11.4f}")

    print("-" * 88)
    for r in [0.16, 0.08, 0.04, 0.02]:
        dx = X - 0.5
        dy = Y - 0.5
        r2 = dx**2 + dy**2
        # 2. Compressible localized unidirectional bump: b = (exp(-r^2/(2r0^2)), 0) (div != 0, curl != 0!)
        b1_u = np.exp(-r2 / (2.0 * r**2))
        b2_u = np.zeros_like(b1_u)
        g_l1, hl_l1, mq = compute_maximal_G_and_HL(b1_u, b2_u)
        print(f"{'Compressible 2D bump (b1, 0)':32s} | {r:6.3f} | {g_l1:13.4f} | {hl_l1:14.4f} | {mq:11.4f}")

    print("-" * 88)
    for r in [0.16, 0.08, 0.04, 0.02]:
        dx = X - 0.5
        dy = Y - 0.5
        r2 = dx**2 + dy**2
        # 3. Divergence-free localized Gaussian vortex
        g_gauss = np.exp(-r2 / (2.0 * r**2))
        b1_v = (dy / r**2) * g_gauss
        b2_v = -(dx / r**2) * g_gauss
        g_l1, hl_l1, mq = compute_maximal_G_and_HL(b1_v, b2_v)
        print(f"{'Div-free Gaussian vortex':32s} | {r:6.3f} | {g_l1:13.4f} | {hl_l1:14.4f} | {mq:11.4f}")

    print("-" * 88)
    for r in [0.16, 0.08, 0.04, 0.02]:
        # 4. Ornstein step shear (smoothed at width r): b = (tanh((y-0.25)/r) - tanh((y-0.75)/r), 0)
        b1_s = np.tanh((Y - 0.25) / r) - np.tanh((Y - 0.75) / r) - np.tanh((Y + 0.75) / r) + np.tanh((Y - 1.25) / r)
        b2_s = np.zeros_like(b1_s)
        g_l1, hl_l1, mq = compute_maximal_G_and_HL(b1_s, b2_s)
        print(f"{'Ornstein step shear (width r)':32s} | {r:6.3f} | {g_l1:13.4f} | {hl_l1:14.4f} | {mq:11.4f}")

if __name__ == "__main__":
    verify_H1_difference_quotient()

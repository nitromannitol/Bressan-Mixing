"""
Adversarial Test of CONJECTURE DET-MAX (Pure 2D Harmonic Analysis / Compensated Compactness):

  Does there exist a universal constant C_0 < infinity such that for EVERY smooth
  divergence-free (and general!) 2D vector field v in C^infty(T^2; R^2):

      int_{T^2} sup_{0 < r <= 1/4} sqrt(|det(D_z v * phi_r)(z)|) dz  <=  C_0 * int_{T^2} |D_z v(z)| dz  ?

Tests BOTH divergence-free (v = nabla^perp psi) AND general 2D vector fields v = (v_1, v_2) on n x n torus
(n = 32, 64, 128, 256) across ALL sharp geometric extremizers:
  1. Single step shear (horizontal & 45-degree) -> det === 0!
  2. Crossing H/V step shears (delta -> 0)
  3. Wiggly vortex sheet y = (alpha / k) sin(k x) exp(-k |y|) (k = 4, 8, 16, 32, delta -> 0)
  4. Short 2D jet / circular vortex sheet (R = 0.3, 0.15, 0.06, delta -> 0)
  5. Multi-scale M^2-dipole cloud (Obstruction 35)
  6. Nested concentric rings / Hollow-ring eddies (Obstruction 54)
  7. Sharp hyperbolic saddle (smooth & cutoff)
  8. Starburst / radial fan of K crossing step shears at angles pi*j/K (K = 2, 4, 8, 16, 32)
  9. Direct L-BFGS / Adam / gradient ascent optimizing psi(x, y) (div-free) and (v_1, v_2) (general)
     on n = 32, 64, 128 to MAXIMIZE the exact ratio!
"""
import math
import numpy as np


def make_gaussian_kernels(n):
    kx = np.fft.fftfreq(n) * n
    ky = np.fft.fftfreq(n) * n
    K2 = kx[:, None] ** 2 + ky[None, :] ** 2
    # Also derivative multipliers 2*pi*i*k_x, 2*pi*i*k_y (using exact spectral derivatives)
    # Use dyadic Gaussian scales r = 0 (exact), 1/n, 2/n, 4/n, ..., 1/4!
    radii = []
    r = 1.0 / n
    while r <= 0.25 + 1e-9:
        radii.append(r)
        r *= 1.5
    kernels = [np.ones((n, n), dtype=np.float64)]  # r = 0
    for r in radii:
        kernels.append(np.exp(-2.0 * (math.pi ** 2) * (r ** 2) * K2))
    return kx, ky, kernels


def eval_det_max_from_dv(a, b, c, d, kernels):
    """
    Given Dv = [[a, b], [c, d]] on n x n grid, compute:
      num = mean( sup_r sqrt(|det(Dv * phi_r)|) )
      den = mean( sqrt(a^2 + b^2 + c^2 + d^2) )
    """
    n = a.shape[0]
    af = np.fft.fft2(a)
    bf = np.fft.fft2(b)
    cf = np.fft.fft2(c)
    df = np.fft.fft2(d)
    sup_val = np.zeros((n, n), dtype=np.float64)
    for ker in kernels:
        ar = np.fft.ifft2(af * ker).real
        br = np.fft.ifft2(bf * ker).real
        cr = np.fft.ifft2(cf * ker).real
        dr = np.fft.ifft2(df * ker).real
        det_r = ar * dr - br * cr
        val = np.sqrt(np.abs(det_r))
        sup_val = np.maximum(sup_val, val)
    num = float(np.mean(sup_val))
    den = float(np.mean(np.sqrt(a * a + b * b + c * c + d * d)))
    return num / max(den, 1e-15), num, den


def dv_from_psi(psi, kx, ky):
    """v = (d_y psi, -d_x psi) => Dv = [[psi_xy, psi_yy], [-psi_xx, -psi_xy]]."""
    pf = np.fft.fft2(psi)
    pxx = np.fft.ifft2(-4.0 * (math.pi ** 2) * (kx[:, None] ** 2) * pf).real
    pxy = np.fft.ifft2(-4.0 * (math.pi ** 2) * (kx[:, None] * ky[None, :]) * pf).real
    pyy = np.fft.ifft2(-4.0 * (math.pi ** 2) * (ky[None, :] ** 2) * pf).real
    return pxy, pyy, -pxx, -pxy


def dv_from_v(v1, v2, kx, ky):
    f1 = np.fft.fft2(v1)
    f2 = np.fft.fft2(v2)
    ix = 2j * math.pi * kx[:, None]
    iy = 2j * math.pi * ky[None, :]
    a = np.fft.ifft2(ix * f1).real
    b = np.fft.ifft2(iy * f1).real
    c = np.fft.ifft2(ix * f2).real
    d = np.fft.ifft2(iy * f2).real
    return a, b, c, d


def test_benchmarks():
    print("=== PART 1: CONJECTURE DET-MAX BENCHMARKS (n = 128, 256) ===")
    for n in [128, 256]:
        kx, ky, kernels = make_gaussian_kernels(n)
        X, Y = np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing="ij")
        u = np.where(X > 0.5, X - 1.0, X)
        v = np.where(Y > 0.5, Y - 1.0, Y)
        rr = np.sqrt(u * u + v * v)
        print(f"\n--- n = {n} ---")

        # 1. Single smooth step shear (div-free)
        delta = 2.0 / n
        psi_step = np.log(np.cosh(v / delta)) * delta - 0.5 * (v * v)  # periodic-ish; better use smooth periodic!
        # Exact periodic smooth step shear: v1 = tanh(sin(2*pi*Y)/delta), v2 = 0
        v1_step = np.tanh(np.sin(2.0 * math.pi * Y) / delta)
        r_step, _, _ = eval_det_max_from_dv(*dv_from_v(v1_step, np.zeros_like(X), kx, ky), kernels)
        print(f"  step_H (d=2/n):         ratio = {r_step:.6f}")

        # 2. Crossing H/V step shears (div-free!)
        v2_step = np.tanh(np.sin(2.0 * math.pi * X) / delta)
        r_cross, _, _ = eval_det_max_from_dv(*dv_from_v(v1_step, v2_step, kx, ky), kernels)
        print(f"  cross_HV (d=2/n):       ratio = {r_cross:.6f}")

        # 3. Wiggly vortex sheet psi_k = smooth_abs(y - (0.1/k)*sin(2*pi*k*x)*exp(-2*pi*k*|y|))
        for k_wig in [2, 4, 8, 16]:
            if k_wig * 4 >= n:
                continue
            # Smooth periodic version: y_shift = sin(2*pi*Y)/(2*pi) - (0.1/(2*pi*k))*sin(2*pi*k*X)*exp(-2*pi*k*abs(sin(2*pi*Y))/(2*pi))
            dist_y = np.abs(v)
            arg = v - (0.1 / (2.0 * math.pi * k_wig)) * np.sin(2.0 * math.pi * k_wig * X) * np.exp(-2.0 * math.pi * k_wig * dist_y)
            # Smooth ramp near y=0, periodic by multiplying envelope (1 - 4*v^2)^2? Better: use smooth_abs(arg) * bump(v)
            bump_y = np.exp(-8.0 * (v * v))
            psi_wig = np.sqrt(arg * arg + delta * delta) * bump_y
            r_wig, _, _ = eval_det_max_from_dv(*dv_from_psi(psi_wig, kx, ky), kernels)
            print(f"  wiggly_sheet (k={k_wig:2d}):    ratio = {r_wig:.6f}")

        # 4. Circular vortex sheet of radius R = 0.25, 0.1, 0.04
        for R in [0.25, 0.10, 0.04]:
            psi_circ = np.sqrt((R - rr) ** 2 + delta * delta) - (rr - R)  # ~ 2*(R - rr)_+
            psi_circ = 0.5 * psi_circ * np.exp(-((rr / (R + 0.05)) ** 4))
            r_circ, _, _ = eval_det_max_from_dv(*dv_from_psi(psi_circ, kx, ky), kernels)
            print(f"  circ_sheet (R={R:4.2f}):    ratio = {r_circ:.6f}")

        # 5. Starburst fan of K crossing step shears at angles pi*j/K (div-free!)
        for K_star in [2, 4, 8, 16, 32]:
            v1_st = np.zeros_like(X)
            v2_st = np.zeros_like(X)
            for j in range(K_star):
                # Use rational/near-periodic or localized starburst inside B_0.4(0)!
                th = math.pi * j / K_star
                ct, st = math.cos(th), math.sin(th)
                dn = -st * u + ct * v
                amp = np.tanh(dn / delta) * np.exp(-12.0 * (u * u + v * v))
                v1_st += ct * amp / K_star
                v2_st += st * amp / K_star
            r_st, _, _ = eval_det_max_from_dv(*dv_from_v(v1_st, v2_st, kx, ky), kernels)
            print(f"  starburst (K={K_star:2d}):       ratio = {r_st:.6f}")

        # 6. Multi-scale M^2 dipole cloud (Obs 35: sum of K^2 dipoles of radius 1/(4K))
        for K_cl in [2, 4, 8]:
            psi_cl = np.zeros_like(X)
            r_d = 0.2 / K_cl
            for ix in range(K_cl):
                for iy in range(K_cl):
                    cx = (ix + 0.5) / K_cl
                    cy = (iy + 0.5) / K_cl
                    du = np.where((X - cx) % 1.0 > 0.5, (X - cx) % 1.0 - 1.0, (X - cx) % 1.0)
                    dv_c = np.where((Y - cy) % 1.0 > 0.5, (Y - cy) % 1.0 - 1.0, (Y - cy) % 1.0)
                    psi_cl += dv_c * np.exp(-0.5 * (du * du + dv_c * dv_c) / (r_d * r_d))
            r_cl, _, _ = eval_det_max_from_dv(*dv_from_psi(psi_cl, kx, ky), kernels)
            print(f"  dipole_cloud (K={K_cl}):     ratio = {r_cl:.6f}")

        # 7. Nested concentric hollow-ring eddies (Obs 54)
        psi_hr = np.zeros_like(X)
        for k_hr in range(1, int(math.log2(n)) - 1):
            rk = 0.4 * (2.0 ** (-k_hr))
            psi_hr += (rk * rk) * np.exp(-0.5 * ((rr - rk) / (0.15 * rk)) ** 2)
        r_hr, _, _ = eval_det_max_from_dv(*dv_from_psi(psi_hr, kx, ky), kernels)
        print(f"  hollow_rings:           ratio = {r_hr:.6f}")

        # 8. Compressible 1D shock (v1 = tanh(sin(2pi X)/delta), v2 = 0) -> det === 0!
        v1_sh = np.tanh(np.sin(2.0 * math.pi * X) / delta)
        r_sh, _, _ = eval_det_max_from_dv(*dv_from_v(v1_sh, np.zeros_like(X), kx, ky), kernels)
        print(f"  comp_1D_shock:          ratio = {r_sh:.6f}")

        # 9. Compressible 2D point sink/source (v = (u, v) / (r^2 + delta^2)^{1/2} * bump) -> det = 1/r^2!
        env = np.exp(-10.0 * (u * u + v * v))
        denom = np.sqrt(u * u + v * v + delta * delta)
        r_rad, _, _ = eval_det_max_from_dv(*dv_from_v(u / denom * env, v / denom * env, kx, ky), kernels)
        print(f"  comp_radial_point:      ratio = {r_rad:.6f}")

        # 10. Multi-scale Cantor/fractal sum of hyperbolic saddles at dyadic scales!
        psi_sad = np.zeros_like(X)
        for k_s in range(1, int(math.log2(n)) - 1):
            rk = 0.4 * (2.0 ** (-k_s))
            psi_sad += (u * v) * np.exp(-0.5 * (rr / rk) ** 2)
        r_sad, _, _ = eval_det_max_from_dv(*dv_from_psi(psi_sad, kx, ky), kernels)
        print(f"  nested_saddles:         ratio = {r_sad:.6f}")


def test_adversarial_ascent():
    print("\n=== PART 2: DIRECT GRADIENT ASCENT MAXIMIZING DET-MAX RATIO (n = 32, 64, 128) ===")
    rng = np.random.default_rng(2026)
    for n in [32, 64, 128]:
        kx, ky, kernels = make_gaussian_kernels(n)
        K_stack = np.array(kernels)  # (R, n, n)
        R = len(kernels)

        def grad_ascent(div_free=True, steps=120):
            if div_free:
                # Start from random multi-scale streamfunction + nested saddles
                X, Y = np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing="ij")
                u = np.where(X > 0.5, X - 1.0, X)
                v = np.where(Y > 0.5, Y - 1.0, Y)
                psi = 0.3 * rng.standard_normal((n, n)) + (u * v) * np.exp(-20.0 * (u * u + v * v))
                # Low-pass slightly so smooth
                K2 = kx[:, None] ** 2 + ky[None, :] ** 2
                psi = np.fft.ifft2(np.fft.fft2(psi) / (1.0 + 0.01 * K2)).real
                m_adam = np.zeros_like(psi); v_adam = np.zeros_like(psi)
            else:
                v1 = rng.standard_normal((n, n))
                v2 = rng.standard_normal((n, n))
                K2 = kx[:, None] ** 2 + ky[None, :] ** 2
                v1 = np.fft.ifft2(np.fft.fft2(v1) / (1.0 + 0.01 * K2)).real
                v2 = np.fft.ifft2(np.fft.fft2(v2) / (1.0 + 0.01 * K2)).real
                m1 = np.zeros_like(v1); s1 = np.zeros_like(v1)
                m2 = np.zeros_like(v2); s2 = np.zeros_like(v2)

            best_ratio = 0.0
            eps_s = 1e-8
            ix = 2j * math.pi * kx[:, None]
            iy = 2j * math.pi * ky[None, :]
            mxx = -4.0 * (math.pi ** 2) * (kx[:, None] ** 2)
            mxy = -4.0 * (math.pi ** 2) * (kx[:, None] * ky[None, :])
            myy = -4.0 * (math.pi ** 2) * (ky[None, :] ** 2)

            for it in range(1, steps + 1):
                if div_free:
                    a, b, c, d = dv_from_psi(psi, kx, ky)
                else:
                    a, b, c, d = dv_from_v(v1, v2, kx, ky)

                af, bf, cf, df = np.fft.fft2(a), np.fft.fft2(b), np.fft.fft2(c), np.fft.fft2(d)
                # Compute all scales
                vals = np.empty((R, n, n), dtype=np.float64)
                ars = np.empty((R, n, n), dtype=np.float64)
                brs = np.empty((R, n, n), dtype=np.float64)
                crs = np.empty((R, n, n), dtype=np.float64)
                drs = np.empty((R, n, n), dtype=np.float64)
                dets = np.empty((R, n, n), dtype=np.float64)
                for r_i in range(R):
                    ker = K_stack[r_i]
                    ar = np.fft.ifft2(af * ker).real
                    br = np.fft.ifft2(bf * ker).real
                    cr = np.fft.ifft2(cf * ker).real
                    dr = np.fft.ifft2(df * ker).real
                    det_r = ar * dr - br * cr
                    ars[r_i], brs[r_i], crs[r_i], drs[r_i], dets[r_i] = ar, br, cr, dr, det_r
                    vals[r_i] = np.sqrt(np.sqrt(det_r * det_r + eps_s))

                argmax_r = np.argmax(vals, axis=0)
                ii, jj = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
                max_v = vals[argmax_r, ii, jj]
                num = float(np.mean(max_v))
                frob = np.sqrt(a * a + b * b + c * c + d * d + eps_s)
                den = float(np.mean(frob))
                ratio = num / den
                if ratio > best_ratio:
                    best_ratio = ratio

                # Backprop d(num/den) w.r.t. (a, b, c, d):
                # d(max_v)/d(det) = 0.5 * det / ((det^2 + eps_s)^(3/4))
                # Accumulate in Fourier space per scale r_i:
                ga_f = np.zeros((n, n), dtype=np.complex128)
                gb_f = np.zeros((n, n), dtype=np.complex128)
                gc_f = np.zeros((n, n), dtype=np.complex128)
                gd_f = np.zeros((n, n), dtype=np.complex128)
                inv_N_den = 1.0 / (n * n * den)
                for r_i in range(R):
                    mask = (argmax_r == r_i)
                    if not np.any(mask):
                        continue
                    det_r = dets[r_i]
                    w = np.where(mask, 0.5 * det_r / ((det_r * det_r + eps_s) ** 0.75), 0.0) * inv_N_den
                    ker = K_stack[r_i]
                    ga_f += np.fft.fft2(w * drs[r_i]) * ker
                    gd_f += np.fft.fft2(w * ars[r_i]) * ker
                    gb_f += np.fft.fft2(-w * crs[r_i]) * ker
                    gc_f += np.fft.fft2(-w * brs[r_i]) * ker

                # Subtract (ratio / den) * d(den)/d(a,b,c,d):
                coef_den = -ratio * inv_N_den
                ga = np.fft.ifft2(ga_f).real + coef_den * (a / frob)
                gb = np.fft.ifft2(gb_f).real + coef_den * (b / frob)
                gc = np.fft.ifft2(gc_f).real + coef_den * (c / frob)
                gd = np.fft.ifft2(gd_f).real + coef_den * (d / frob)

                if div_free:
                    # a = psi_xy, b = psi_yy, c = -psi_xx, d = -psi_xy
                    g_psi_f = mxy * np.fft.fft2(ga - gd) + myy * np.fft.fft2(gb) - mxx * np.fft.fft2(gc)
                    g_psi = np.fft.ifft2(g_psi_f).real
                    # Adam ascent
                    lr = 0.02 / (1.0 + 0.02 * it)
                    m_adam = 0.9 * m_adam + 0.1 * g_psi
                    v_adam = 0.999 * v_adam + 0.001 * (g_psi * g_psi)
                    mh = m_adam / (1.0 - 0.9 ** it)
                    vh = v_adam / (1.0 - 0.999 ** it)
                    psi += lr * mh / (np.sqrt(vh) + 1e-8)
                else:
                    # adjoint of i*k is -i*k
                    g1 = np.fft.ifft2(-ix * np.fft.fft2(ga) - iy * np.fft.fft2(gb)).real
                    g2 = np.fft.ifft2(-ix * np.fft.fft2(gc) - iy * np.fft.fft2(gd)).real
                    lr = 0.02 / (1.0 + 0.02 * it)
                    m1 = 0.9 * m1 + 0.1 * g1; s1 = 0.999 * s1 + 0.001 * (g1 * g1)
                    m2 = 0.9 * m2 + 0.1 * g2; s2 = 0.999 * s2 + 0.001 * (g2 * g2)
                    v1 += lr * (m1 / (1.0 - 0.9 ** it)) / (np.sqrt(s1 / (1.0 - 0.999 ** it)) + 1e-8)
                    v2 += lr * (m2 / (1.0 - 0.9 ** it)) / (np.sqrt(s2 / (1.0 - 0.999 ** it)) + 1e-8)
            return best_ratio

        r_df = grad_ascent(div_free=True, steps=100 if n <= 64 else 60)
        r_gen = grad_ascent(div_free=False, steps=100 if n <= 64 else 60)
        print(f"  n={n:3d} (log n={math.log(n):.2f}): Adam_max div-free = {r_df:.4f} | Adam_max general = {r_gen:.4f}")


if __name__ == "__main__":
    test_benchmarks()
    test_adversarial_ascent()

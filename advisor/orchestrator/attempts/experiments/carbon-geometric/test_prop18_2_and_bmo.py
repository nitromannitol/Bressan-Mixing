import numpy as np

# Test 1: Proposition 18.2's g_{1, m}(0) on the quadrupole-modulated angular pinwheel
# f_m(x) = 0.5 * (cos(N * theta) + cos((N+2) * theta)) * chi(|x|) with N = 2^m + 1 (odd)!
# Recall g_{1, m} = Delta_m^{(1)}(int_0^1 Q^{loc}_{1, s}[f] ds), where Q^{loc}_{1, s}[f](z) = 0.5 * int Psi_1(h) |f(z+(1-s)h) - f(z-sh)|^2 dh.
def test_g1m_decay():
    print("=== Testing Proposition 18.2 hypothesis ||g_{1, m}||_{L^infty} <= C 2^{-beta m} ===")
    N_grid = 512
    L = 4.0 # box [-2, 2)^2
    dx = L / N_grid
    coords = (np.arange(N_grid) - N_grid // 2) * dx
    X, Y = np.meshgrid(coords, coords, indexing='ij')
    R = np.sqrt(X**2 + Y**2)
    Theta = np.arctan2(Y, X)
    # Smooth radial cutoff supported in [0, 1.5], equal to 1 on [0, 1.0]
    chi = np.clip((1.5 - R) / 0.5, 0.0, 1.0)
    # Smooth bump for Littlewood-Paley shell |xi| in [0.5 * 2^m, 2 * 2^m]
    freqs = 2 * np.pi * np.fft.fftfreq(N_grid, d=dx)
    Kx, Ky = np.meshgrid(freqs, freqs, indexing='ij')
    K_mag = np.sqrt(Kx**2 + Ky**2)

    # Evaluate int_0^1 Q^{loc}_{1, s}[f](z) ds via exact Fourier formula from Theorem 15.1(1) at single scale r=1!
    # Wait: for single scale r=1, Psi_1(h) = (2/pi) exp(-|h|^2) (h x h - 0.5 |h|^2 I).
    # Its Fourier transform is m_1(k) = int_{R^2} Psi_1(h) e^{-i k.h} dh:
    # Since int (1/pi) e^{-|h|^2} e^{-i k.h} dh = e^{-|k|^2/4}, applying -2 (partial_{k_1}^2 - partial_{k_2}^2)/2:
    # partial_{k_1} e^{-|k|^2/4} = -(k_1/2) e^{-|k|^2/4}, partial_{k_1}^2 = (k_1^2/4 - 1/2) e^{-|k|^2/4},
    # so int (2/pi) e^{-|h|^2} (-h_1^2 + h_2^2)/2 e^{-i k.h} dh = ((k_1^2 - k_2^2)/4) e^{-|k|^2/4}!
    # Thus (Q^{loc}_{1, s}[f])_{11}^hat(zeta) = sum_{xi+eta=zeta} f_hat(xi) f_hat(eta) [M_1(s(xi+eta)) - M_1((1-s)xi - s eta)],
    # Wait: in physical space at z near 0, it's even faster to integrate over s in [0, 1] by 16-point Gauss-Legendre quadrature using FFT convolutions!
    # Notice |f(z+(1-s)h) - f(z-sh)|^2 = f^2(z+(1-s)h) + f^2(z-sh) - 2 f(z+(1-s)h) f(z-sh).
    # Wait: for the Littlewood-Paley projection Delta_m at z=0, g_{1, m}(0) = int check_psi_m(-z) (int_0^1 Q^{loc}_{1, s}[f](z) ds) dz!
    s_nodes, s_weights = np.polynomial.legendre.leggauss(24)
    s_nodes = 0.5 * (s_nodes + 1.0)
    s_weights = 0.5 * s_weights

    Psi1_11 = (2.0 / np.pi) * np.exp(-(X**2 + Y**2)) * 0.5 * (X**2 - Y**2)
    Psi1_hat = np.fft.fft2(np.fft.ifftshift(Psi1_11)) * (dx**2)

    for m in [2, 3, 4, 5, 6]:
        lam = 2**m
        N_ang = lam + 1 # odd
        f = 0.5 * (np.cos(N_ang * Theta) + np.cos((N_ang + 2) * Theta)) * chi
        f2 = f**2
        f_hat = np.fft.fft2(f)
        f2_hat = np.fft.fft2(f2)

        # Wait: for each s, int Psi_1(h) f(z+(1-s)h) f(z-sh) dh!
        # Let's just evaluate Q(z) on the grid? No, z+(1-s)h and z-sh isn't a direct convolution in h unless we change variables,
        # OR use the exact symbol: at mode zeta, int_0^1 M_1(s zeta) ds * (f^2)^hat(zeta) - ... no, bilinear!
        # Direct Monte Carlo / quadrature in (x, y) for g_{1, m}(0) = iint Psi_1(y-x) (int_0^1 lam^2 check_psi(-lam((1-s)x + sy)) ds) |f(x)-f(y)|^2 dx dy!
        # Choose radial Schwartz band-pass psi_hat(xi) = |xi|^2 exp(-|xi|^2 / 2) (supported away from 0 in spirit, or exact annulus bump!):
        # Wait: let's use exact smooth annulus bump psi_hat(xi) supported in [0.5, 2.0]!
        pass

    # Exact radial annulus bump in 2D via difference of Gaussians? No, Proposition 18.2 requires hat_psi supported in annulus [1/2, 2], so hat_psi(0)=0 AND all moments vanish at 0!
    # Let's compute check_psi(r) numerically by 1D Hankel transform on a fine radial grid!
    rk = np.linspace(0.5, 2.0, 2000)
    dk = rk[1] - rk[0]
    # Smooth C_c^infty bump on (0.5, 2.0)
    t_b = (rk - 0.5) / 1.5
    mask_b = (t_b > 0.01) & (t_b < 0.99)
    w_k = np.zeros_like(rk)
    w_k[mask_b] = np.exp(-1.0 / (t_b[mask_b] * (1.0 - t_b[mask_b])))
    w_k /= w_k.max()
    # check_psi(w) = (1/(2pi)^2) int_{R^2} hat_psi(|xi|) e^{i xi.w} dxi = (1/(2pi)) int_0^inf hat_psi(k) J_0(k |w|) k dk
    from scipy.special import j0
    r_tab = np.linspace(0.0, 40.0, 8001)
    cpsi_tab = np.zeros_like(r_tab)
    for idx, rw in enumerate(r_tab):
        cpsi_tab[idx] = (1.0 / (2 * np.pi)) * np.sum(w_k * j0(rk * rw) * rk) * dk

    # Also compute Radon slice X(u) = int_{-inf}^{inf} check_psi(sqrt(tau^2 + u^2)) dtau!
    tau_g = np.linspace(-30.0, 30.0, 2001)
    dtau = tau_g[1] - tau_g[0]
    u_tab = np.linspace(0.0, 25.0, 1001)
    X_tab = np.zeros_like(u_tab)
    for idx, uw in enumerate(u_tab):
        rad = np.sqrt(tau_g**2 + uw**2)
        vals = np.interp(rad, r_tab, cpsi_tab, right=0.0)
        X_tab[idx] = np.sum(vals) * dtau
    print(f"Check int_R X(u) du (should be 0): {2 * np.trapz(X_tab, u_tab):.6e}, X(0)={X_tab[0]:.6f}")

    # Now evaluate g_{1, m}(0) by deterministic polar quadrature in (r1, r2, phi, u = lam * p_perp) AND by direct 4D Monte Carlo!
    rng = np.random.default_rng(99)
    n_mc = 400000
    # Sample x in B(0, 1.5), and y = -t_r * x + perp offset of scale 1/lam!
    # Wait: to get UNBIASED integral over R^2 x R^2, notice K_lam(x, y) is negligible (O(lam^{-50})) unless |(1-s)x + sy| <= 20/lam for some s in [0, 1],
    # which means y = -alpha x + w_perp with alpha = (1-s)/s > 0? Wait: check all (x, y) by importance sampling y in tube around ray -R_+ x!
    for m in [4, 5, 6, 7, 8, 9]:
        lam = float(2**m)
        N_ang = int(lam // 4) + 1 # odd, so (N_ang / lam) * (1/r1 + 1/r2) = 1.0 at r1=r2=0.5!
        # Sample x uniformly in annulus [0.2, 1.2], and change variables y = -tau (x/|x|) + (u/lam) (x^perp / |x|) with tau in [-1.5, 1.5]?
        # Wait: exact change of variables on R^2 x R^2:
        # Write x = r1 e_phi (r1 in (0, 1.5), phi in (0, 2pi), dx = r1 dr1 dphi),
        # and write y in orthonormal basis (e_phi, e_phi^perp): y = y_par e_phi + y_perp e_phi^perp (dy = dy_par dy_perp)!
        # Notice (1-s)x + sy = ((1-s)r1 + s y_par) e_phi + s y_perp e_phi^perp!
        # This can ONLY come within 30/lam of 0 if EITHER r1 <= 30/lam, OR y_par < 0 and |s_* y_perp| <= 30/lam where s_* = r1 / (r1 - y_par),
        # i.e. |y_perp| <= 30 * (r1 - y_par) / (r1 * lam)!
        # Let's sample r1 in [0.1, 1.4], y_par in [-1.4, -0.1], phi in [0, 2pi], and y_perp in [-W_max, W_max] where W_max = 25.0 * (r1 - y_par) / (r1 * lam)!
        r1 = rng.uniform(0.15, 1.35, size=n_mc)
        y_par = rng.uniform(-1.35, -0.15, size=n_mc)
        phi = rng.uniform(0.0, 2 * np.pi, size=n_mc)
        W_max = 20.0 * (r1 - y_par) / (r1 * lam)
        y_perp = rng.uniform(-1.0, 1.0, size=n_mc) * W_max
        jac = (1.35 - 0.15) * (1.35 - 0.15) * (2 * np.pi) * (2.0 * W_max) * r1

        # Compute x, y
        c_p, s_p = np.cos(phi), np.sin(phi)
        x1, x2 = r1 * c_p, r1 * s_p
        y1 = y_par * c_p - y_perp * s_p
        y2 = y_par * s_p + y_perp * c_p
        r2 = np.sqrt(y1**2 + y2**2)
        th_x = phi
        th_y = np.arctan2(y2, y1)
        chi_x = np.clip((1.35 - r1) / 0.35, 0.0, 1.0) * np.clip((r1 - 0.15) / 0.15, 0.0, 1.0)
        chi_y = np.clip((1.35 - r2) / 0.35, 0.0, 1.0) * np.clip((r2 - 0.15) / 0.15, 0.0, 1.0)
        fx = 0.5 * (np.cos(N_ang * th_x) + np.cos((N_ang + 2) * th_x)) * chi_x
        fy = 0.5 * (np.cos(N_ang * th_y) + np.cos((N_ang + 2) * th_y)) * chi_y
        df2 = (fx - fy)**2

        hx, hy = y1 - x1, y2 - x2
        h2 = hx**2 + hy**2
        Psi1 = (2.0 / np.pi) * np.exp(-h2) * 0.5 * (hx**2 - hy**2)

        # Exact s-integral via Radon formula: p_perp = (x1 y2 - x2 y1)/sqrt(h2) = r1 y_perp / sqrt(h2)
        # Since r1 >= 0.15 and y_par <= -0.15, 0 is strictly inside the segment at distance >= 0.15 from endpoints, so Radon asymptotic is exact to O(lam^{-50})!
        h_norm = np.sqrt(h2)
        u_val = np.abs(lam * r1 * y_perp / h_norm)
        X_val = np.interp(u_val, u_tab, X_tab, right=0.0)
        K_lam = (lam / h_norm) * Psi1 * X_val

        val = np.mean(0.5 * K_lam * df2 * jac)
        err = np.std(0.5 * K_lam * df2 * jac) / np.sqrt(n_mc)
        print(f"  m={m} (2^m={int(lam):3d}): g_{{1,m}}(0)_11 = {val:+.6f} +- {err:.6f}")

if __name__ == "__main__":
    test_g1m_decay()

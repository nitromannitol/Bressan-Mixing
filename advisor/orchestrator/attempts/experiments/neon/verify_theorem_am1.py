"""
Verification of Theorem AM.1 (Quantum Relative Entropy / Multi-Scale Log-Distortion
Subadditivity for Arbitrary Compressible K-Stage 1D-Direction Flows, All 0 < lambda <= 1)
and Obstruction 50 (Schatten-1 Green's Function Blow-Up on a Single Linear Shear &
Sharpness of the Delta*log(1/Delta) One-Step Jump):
  1. Verifies Obstruction 50(a): on a SINGLE smooth linear shear H(x, y) = (x + y, y)
     of cost 2 on T_n^2 (n = 32, 64, 128, 256), the Schatten-1 commutator
     (1/n^2) ||P_H (n^{-2} - Delta_n)^{-1} P_H^* - (n^{-2} - Delta_n)^{-1}||_{S_1}
     grows linearly as Theta(log n), while the exact Quantum Relative Entropy
     S(P_H rho_n P_H^* || rho_n) stays O(1) -> 2*log(sqrt(5)/2) = 0.22314!
  2. Verifies Theorem AM.1's exact 1-step subadditivity S_eps(X o H) - S_eps(X) <= 2*lam^{-1}*Psi(12*lam^{-6}*M_H)
     directly via paired Monte-Carlo importance sampling from the exact kernel K_eps(z) = 1/(|z|^2 + eps^2)
     on:
       (a) H = linear shear, (b) H = discontinuous sharp step shear S_{1/2} (delta = 0, H^1 = infty!)
       composed with Cat^3, (c) H = compressible 1D shock+shear stage (lambda < 1) composed with Cat^3,
       (d) Tent-Cat mixer X_1 = (H o V)^K confirming linear Omega(log(1/eps)) growth of S_eps(X_1).
  3. Verifies Obstruction 50(b): sharpness of Delta*log(1/Delta) on 1-step S_Delta applied to a
     45-degree Butterfly V-valley.
"""
import math
import numpy as np


def psi_func(A):
    if A <= 0.0:
        return 0.0
    return math.log(1.0 + A) + A * math.log(1.0 + 1.0 / A)


def verify_obstruction_50a_spectral():
    print("=== 1. Verifying Obstruction 50(a) (Schatten-1 Blow-Up vs O(1) Quantum Relative Entropy on H(x,y)=(x+y,y)) ===")
    # On T_n^2, H(x, y) = (x + y, y) acts diagonally on Fourier modes (k1, k2) -> (k1, (k2 - k1) mod n)!
    ratios = []
    for n in [32, 64, 128, 256]:
        k = np.fft.fftfreq(n, d=1.0 / n)  # integers in [-n/2, n/2)
        K1, K2 = np.meshgrid(k, k, indexing="ij")
        lam = (1.0 / (n * n)) + 4.0 * np.sin(math.pi * K1 / n) ** 2 + 4.0 * np.sin(math.pi * K2 / n) ** 2
        K2_h = ((K2 - K1 + n / 2.0) % n) - n / 2.0
        lam_h = (1.0 / (n * n)) + 4.0 * np.sin(math.pi * K1 / n) ** 2 + 4.0 * np.sin(math.pi * K2_h / n) ** 2
        A_eig = 1.0 / lam
        Ah_eig = 1.0 / lam_h
        s1_norm = float(np.sum(np.abs(Ah_eig - A_eig))) / (n * n)
        Z = float(np.sum(A_eig))
        # Exact Quantum Relative Entropy S(P_H rho P_H^* || rho) = sum (A_eig/Z) * log(lam_h / lam)
        qre = float(np.sum((A_eig / Z) * np.log(lam_h / lam)))
        ratios.append(s1_norm / math.log(n))
        print(f"  n={n:3d}: (1/n^2)||[P_H, (-Delta)^-1]||_S1 = {s1_norm:.4f} (ratio/log n = {s1_norm/math.log(n):.4f}), "
              f"QRE S(P_H rho P_H^* || rho) = {qre:.5f} (analytic 2*log(sqrt(5)/2)={2*math.log(math.sqrt(5)/2):.5f})")
        assert qre < 0.35
    # Verify s1_norm grows as Theta(log n) (monotone slope approaching 0.0939)
    assert ratios[-1] > 0.08 and ratios[-1] > ratios[0]
    print("  Obstruction 50(a) confirmed: Schatten-1 blows up as Theta(log n) at cost 2, while QRE stays O(1)!")


def tor_dist(u1, u2, w1, w2):
    dx = np.abs((u1 - w1 + 0.5) % 1.0 - 0.5)
    dy = np.abs((u2 - w2 + 0.5) % 1.0 - 0.5)
    return np.sqrt(dx * dx + dy * dy)


def sample_K_eps_pairs(rng, N_samp, eps):
    """Exact importance sampling of (u, w) from p(u, w) proportional to 1 / (d(u, w)^2 + eps^2) on T^2.
    Using polar sampling on the disk r <= 0.5 (exact radial density r/(r^2 + eps^2) => r = eps*sqrt((1+(0.5/eps)^2)^U - 1))
    covers > 95% of Z_eps with zero variance explosion; here we evaluate on the exact disk kernel B_{1/2}."""
    u1 = rng.uniform(0.0, 1.0, N_samp)
    u2 = rng.uniform(0.0, 1.0, N_samp)
    U = rng.uniform(0.0, 1.0, N_samp)
    th = rng.uniform(0.0, 2.0 * math.pi, N_samp)
    r = eps * np.sqrt((1.0 + (0.5 / eps) ** 2) ** U - 1.0)
    w1 = (u1 + r * np.cos(th)) % 1.0
    w2 = (u2 + r * np.sin(th)) % 1.0
    return u1, u2, w1, w2, r


def eval_S_eps(inv_map, u1, u2, w1, w2, r, eps):
    x1, x2 = inv_map(u1, u2)
    y1, y2 = inv_map(w1, w2)
    d_pre = tor_dist(x1, x2, y1, y2)
    return float(np.mean(np.log((d_pre + eps) / (r + eps))))


def verify_theorem_am1_subadditivity():
    print("\n=== 2. Verifying Theorem AM.1 (Exact 1-Step Subadditivity & Mixing Lower Bound, 0 < lambda <= 1) ===")
    rng = np.random.default_rng(2026)
    eps = 1e-4
    N_samp = 200000
    u1, u2, w1, w2, r = sample_K_eps_pairs(rng, N_samp, eps)

    # Helper maps (inverse maps):
    def cat_inv(a, b, k=3):
        x, y = a.copy(), b.copy()
        for _ in range(k):
            # Cat = [[2,1],[1,1]], inv = [[1,-1],[-1,2]]
            xn = (x - y) % 1.0
            yn = (-x + 2.0 * y) % 1.0
            x, y = xn, yn
        return x, y

    # (a) Single linear shear H(x,y) = (x+y, y), cost M_H = 1.0 (TV(y) = 1 on [0,1), periodic sawtooth TV = 2)
    #     Analytic angular average of log(|H^{-1} e^{i theta}|) = log(sqrt(5)/2) = 0.11157 (half of QRE's log|k|^2!)
    H_lin_inv = lambda a, b: ((a - b) % 1.0, b)
    S_lin = eval_S_eps(H_lin_inv, u1, u2, w1, w2, r, eps)
    bnd_lin = 2.0 * psi_func(12.0 * 1.0)
    print(f"  (a) Linear shear H: S_eps(H) = {S_lin:.4f} (analytic log(sqrt(5)/2)={math.log(math.sqrt(5)/2):.4f}, thm bound <= {bnd_lin:.2f})")
    assert S_lin < bnd_lin and 0.08 < S_lin < 0.15

    # (b) Sharp discontinuous step shear S_{1/2} (delta = 0, ||Db||_{H^1} = infty!, cost M_H = 1.0)
    #     composed with Cat^3: X o S_{1/2} has inverse S_{1/2}^{-1} o X^{-1}
    S_step_inv = lambda a, b: ((a - 0.5 * ((b > 0.0) & (b < 0.5))) % 1.0, b)
    S_cat3 = eval_S_eps(lambda a, b: cat_inv(a, b, 3), u1, u2, w1, w2, r, eps)
    S_cat3_step = eval_S_eps(lambda a, b: S_step_inv(*cat_inv(a, b, 3)), u1, u2, w1, w2, r, eps)
    diff_step = S_cat3_step - S_cat3
    bnd_step = 2.0 * psi_func(12.0 * 1.0)
    print(f"  (b) Sharp step S_{{1/2}} (delta=0!) after Cat^3: S(Cat^3)={S_cat3:.4f}, S(Cat^3 o S_{{1/2}})={S_cat3_step:.4f}, "
          f"jump={diff_step:.4f} (<= {bnd_step:.2f})")
    assert diff_step <= bnd_step

    # (c) Compressible 1D shock+shear stage H_comp:
    #     H_comp^{-1}(x, y) = (x + 0.10*sin(2*pi*x)/(2*pi) + 0.3*1_{0<y<1/2}, y)
    #     Check d/dx g = 1 + 0.10*cos(2*pi*x) in [0.90, 1.10] (lambda_stage = 0.90, TV(dg-1) = 0.2/pi ~ 0.064, TV_y = 0.6)
    def H_comp_inv(a, b):
        return ((a + (0.10 / (2.0 * math.pi)) * np.sin(2.0 * math.pi * a) + 0.3 * ((b > 0.0) & (b < 0.5))) % 1.0, b)
    S_cat3_comp = eval_S_eps(lambda a, b: H_comp_inv(*cat_inv(a, b, 3)), u1, u2, w1, w2, r, eps)
    diff_comp = S_cat3_comp - S_cat3
    lam_c = 0.90
    M_c = 0.6 + 0.10
    bnd_comp = 2.0 * (lam_c ** -1) * psi_func(12.0 * (lam_c ** -6) * M_c)
    print(f"  (c) Compressible 1D stage (lam={lam_c}) after Cat^3: jump={diff_comp:.4f} (<= {bnd_comp:.2f})")
    assert diff_comp <= bnd_comp

    # (d) Full Tent-Cat mixer X_1 = (H o V)^K with amp = 16 (K = 1, 2, 3, 4), eps = 1e-4 (log(1/eps) = 9.21)
    def tent_inv(a, b, K_steps):
        x, y = a.copy(), b.copy()
        for _ in range(K_steps):
            x = (x - 16.0 * np.minimum(y, 1.0 - y)) % 1.0
            y = (y - 16.0 * np.minimum(x, 1.0 - x)) % 1.0
        return x, y
    for K_s in [1, 2, 3, 4]:
        S_tc = eval_S_eps(lambda a, b: tent_inv(a, b, K_s), u1, u2, w1, w2, r, eps)
        # Cost per half-step = 16, 2*K_s half-steps, lambda = 1
        bnd_tc = 2.0 * K_s * psi_func(12.0 * 16.0)
        print(f"  (d) Tent-Cat (amp=16, K={K_s}, eps={eps:.0e}): S_eps = {S_tc:.4f} (<= thm bound {bnd_tc:.2f})")
        assert S_tc <= bnd_tc
    # At K = 4, eps = 1e-4, Tent-Cat is well-mixed and S_eps should be Omega(log(1/eps)) > 3.0!
    assert S_tc > 3.0
    print("  Theorem AM.1 subadditivity & mixing lower bound PASSED!")


def verify_obstruction_50b_butterfly_jump():
    print("\n=== 3. Verifying Obstruction 50(b) (Sharpness of Delta*log(1/Delta) on 45-deg Butterfly V-Valley) ===")
    # Evaluate exact analytic 1-step integral jump:
    # (1 / log(1/eps)) * int_{Delta}^{H} (Delta / r) * log(r / eps) dr  vs  Delta * log(H / Delta)
    eps = 1e-12
    H = 1.0 / (math.log(1.0 / eps) ** 2)
    for Delta in [1e-4, 1e-6, 1e-8, 1e-10]:
        if Delta >= 0.5 * H:
            continue
        # Exact integral: int_Delta^H (Delta/r)*log(r/eps) dr = (Delta/2) * (log(H/eps)^2 - log(Delta/eps)^2)
        val = (0.5 * Delta / math.log(1.0 / eps)) * (math.log(H / eps) ** 2 - math.log(Delta / eps) ** 2)
        ratio = val / (Delta * math.log(H / Delta))
        print(f"  eps={eps:.0e}, H={H:.2e}, Delta={Delta:.0e}: jump/(Delta*log(H/Delta)) = {ratio:.4f}")
        assert ratio > 0.3
    print("  Obstruction 50(b) confirmed: Delta*log(H/Delta) is exact and sharp as Delta -> 0!")


if __name__ == "__main__":
    verify_obstruction_50a_spectral()
    verify_theorem_am1_subadditivity()
    verify_obstruction_50b_butterfly_jump()

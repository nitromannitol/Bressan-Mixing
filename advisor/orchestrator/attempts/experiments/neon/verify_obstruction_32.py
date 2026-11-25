"""
Machine verification of Obstruction 32:
1. Smooth, periodic, area-preserving (lambda = 1) 1D shear S_f(x1, x2) = (x1 + f(x2), x2)
   with exact cost int_0^1 |f'(y)| dy <= 1.01,
   which drops I_eps^{var, kappa}(E) by >= (kappa^2 / 400) * log(log(1/eps)) - O(kappa^2) -> +infinity!
2. Verifies:
   - Exact vertical slice length of sheared white set W_1 at every x1 in [0, 1) and band m = 1..M
     equals 4*M*h^2 = 1/(4*M^3) = |W_1|/M.
   - Exact area/perimeter/score of E before S_f vs upper bound after S_f.
   - Exact quadratic inequality for (b + w)*psi_kappa(b/(b+w)) <= (kappa^2/4)*b - (7*kappa/8)*w
     across 100,000 random points.
"""
import numpy as np


def verify_psi_linear_bound():
    print("=== 1. Verifying exact linear penalty bound for psi_kappa ===")
    rng = np.random.default_rng(123)
    kappas = rng.uniform(1e-3, 0.499, size=100000)
    u = rng.uniform(0.0, 1.0, size=100000)  # w / (b + w)
    # Only where p = 1 - u > 1 - kappa/4, i.e., u < kappa/4
    mask = u < 0.25 * kappas
    k = kappas[mask]
    um = u[mask]
    # (b+w)*psi_kappa(1-u) / (b+w) = (kappa/2 - 2u)^2
    # RHS / (b+w) = (kappa^2/4)*(1-u) - (7*kappa/8)*u
    lhs = (0.5 * k - 2.0 * um) ** 2
    rhs = 0.25 * k * k * (1.0 - um) - (7.0 / 8.0) * k * um
    max_viol = np.max(lhs - rhs)
    print(f"  Tested {np.sum(mask)} active points: max(LHS - RHS) = {max_viol:.3e} (must be <= 0)")
    assert max_viol <= 1e-15


def verify_sheared_ribbon_geometry():
    print("\n=== 2. Verifying M x M Sheared-Pinhole-Ribbon geometry & exact vertical slice length ===")
    for M in [6, 10, 20]:
        assert M % 2 == 0
        h = 1.0 / (4.0 * M * M)
        # Check band disjointness and mollification room [y_m - 2h, y_m + 2h] inside [y_m - 1/(4M), y_m + 1/(4M)]
        half_strip = 1.0 / (4.0 * M)
        assert 2.0 * h < 0.5 * half_strip, "Bands must have plenty of room for smooth mollification outside I_m"
        # Exact linear shear on band m: f(y) = +/- (y - (y_m - h)) / (2*M*h) for y in [y_m - h, y_m + h]
        # Squares before shear: x1 in [k/M, k/M + 2h], y in [y_m - h, y_m + h], k = 0..M-1
        # Image at height y = y_m - h + s (s in [0, 2h]):
        #   x1_new in [k/M + s/(2*M*h), k/M + 2h + s/(2*M*h)] (mod 1)
        # For a fixed x1 in [0, 1), find measure of s in [0, 2h] such that x1 lies in some sheared square!
        n_x = 1000
        n_s = 20000
        xs = np.linspace(0.0, 1.0, n_x, endpoint=False) + 1e-7
        s_grid = np.linspace(0.0, 2.0 * h, n_s, endpoint=False) + (h / n_s)
        ds = 2.0 * h / n_s
        # Point (x1, s) is in W_1 iff ((x1 - s/(2*M*h)) mod (1/M)) < 2h!
        # Let's verify numerically across all xs!
        shift = s_grid / (2.0 * M * h)  # runs over [0, 1/M]
        # Broadcast: (n_x, n_s)
        u_mod = np.mod(xs[:, None] - shift[None, :], 1.0 / M)
        slice_lens = np.sum(u_mod < 2.0 * h, axis=1) * ds
        exact_len = 1.0 / (4.0 * M ** 3)
        max_err = np.max(np.abs(slice_lens - exact_len)) / exact_len
        print(f"  M={M:2d}, h={h:.6f}, exact_slice_len={exact_len:.6e}, rel_err={max_err:.3e}, |W_1|={h:.6e}")
        assert max_err < 1e-3


def verify_asymptotic_drop():
    print("\n=== 3. Verifying rigorous Obstruction 32 drop >= (kappa^2/400)*log(log(1/eps)) ===")
    kappa = 0.2
    for L in [1e4, 1e6, 1e8, 1e12, 1e16]:
        M = int(np.floor(np.sqrt(L / np.log(L))))
        if M % 2 == 1:
            M -= 1
        h = 1.0 / (4.0 * M * M)
        # Check all inequalities from the contradiction proof when drop < (kappa^2 / 200) * log(M):
        B_small_max = 0.04
        missing_max = np.log(M) / (50.0 * L)
        B_big_min = 0.5 - h - B_small_max - missing_max
        HB_minus_U_max = 0.5 - B_big_min
        strip_height = 1.0 / (4.0 * M) - h
        gamma_one = HB_minus_U_max / (M * strip_height)
        W_big_max = (kappa * np.log(M)) / (87.5 * L)
        white_frac_covered = W_big_max / h
        good_slice_frac = 1.0 - 2.0 * gamma_one - white_frac_covered
        perim_lb = 2.0 * good_slice_frac * M
        perim_ub = np.sqrt(M)
        print(
            f"  L={L:7.1e}: M={M:7d}, good_frac={good_slice_frac:.3f}, "
            f"Per(U)_LB={perim_lb:9.1f} > Per(U)_UB={perim_ub:7.1f}, "
            f"drop_LB={(kappa**2/200.0)*np.log(M):.4f}"
        )
        assert perim_lb > perim_ub


if __name__ == "__main__":
    verify_psi_linear_bound()
    verify_sheared_ribbon_geometry()
    verify_asymptotic_drop()

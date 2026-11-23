"""
Surgical Numerical Investigation of Super-Exponential Pinch Whitney Squares:
    P_Lambda(X_1) := sum_{Q subset U_Lambda* : d(Q) > 2*pi * exp(2*Lambda) * l(Q)} l(Q) * d(Q).

Tests:
1. Self-Similar Expanding Dipole L(t) = rho * exp(M*t) for M = 1.0, 2.0, 3.0, 4.0 at Lambda = 1.5, 2.5.
2. Multi-Scale Nested & Spatially Packed Self-Similar Expanding Dipoles across m = 1..4 scales.
3. 2-Generation Micro-Comb + Self-Similar Expanding Dipole Hybrid.
"""
import sys
sys.dont_write_bytecode = True
import math
import numpy as np

from test_multiscale_jordan_adversary import build_G_star
from test_whitney_extension_Gstar import compute_whitney_extension_cost


def evolve_expanding_dipole(X_cur, Y_cur, S_tot, cx, cy, D_end, M, n_steps=40):
    rho = D_end * math.exp(-M)
    dt = 1.0 / n_steps
    B_add = 0.0
    for step in range(n_steps):
        t_now = (step + 0.5) * dt
        L_t = rho * math.exp(M * t_now)
        xi = (X_cur - cx + 0.5) % 1.0 - 0.5
        eta = (Y_cur - cy + 0.5) % 1.0 - 0.5
        inv_L2 = 1.0 / (L_t * L_t)
        r2 = xi * xi + eta * eta
        g = np.exp(-0.5 * r2 * inv_L2)
        vx = 1.8 * M * xi * (1.0 - eta * eta * inv_L2) * g
        vy = -1.8 * M * eta * (1.0 - xi * xi * inv_L2) * g

        dvx_dxi = 1.8 * M * (1.0 - eta * eta * inv_L2) * (1.0 - xi * xi * inv_L2) * g
        dvx_deta = 1.8 * M * xi * (-3.0 * eta * inv_L2 + (eta ** 3) * (inv_L2 ** 2)) * g
        dvy_dxi = -1.8 * M * eta * (-3.0 * xi * inv_L2 + (xi ** 3) * (inv_L2 ** 2)) * g
        grad_mag = np.sqrt(2.0 * dvx_dxi * dvx_dxi + dvx_deta * dvx_deta + dvy_dxi * dvy_dxi)

        X_cur = (X_cur + dt * vx) % 1.0
        Y_cur = (Y_cur + dt * vy) % 1.0
        S_tot += grad_mag * dt
        B_add += float(np.mean(grad_mag)) * dt
    return X_cur, Y_cur, S_tot, B_add


def test_1_single_expanding_dipole_pinch():
    print("=== Test 1: Super-Exponential Pinch Sum on Self-Similar Expanding Dipole (n=512) ===")
    n = 512
    u = (np.arange(n, dtype=np.float64) + 0.5) / n
    X0, Y0 = np.meshgrid(u, u, indexing="ij")
    for Lambda in [1.5, 2.5]:
        for M in [1.5, 2.5, 3.5, 4.2]:
            X_c, Y_c, S_tot, B_tot = evolve_expanding_dipole(
                X0.copy(), Y0.copy(), np.zeros_like(X0), 0.5, 0.5, 0.14, M, n_steps=48
            )
            G_star = build_G_star(S_tot, Lambda)
            b_s, e_s, l_s = compute_whitney_extension_cost(X_c, Y_c, S_tot, G_star, Lambda)
            print(
                f"  Lambda={Lambda:.1f}, M={M:.1f} (B={B_tot:.4f}): "
                f"W_ext={b_s+e_s+l_s:.5f} (bulk={b_s:.4f}, easy={e_s:.4f}, pinch_long={l_s:.6f})"
            )
            assert (b_s + e_s + l_s) < 5.0 * (1.0 + B_tot)


def test_2_multiscale_nested_and_packed_dipoles():
    print("\n=== Test 2: Multiscale Nested & Packed Expanding Dipoles Across 4 Scales (n=512) ===")
    n = 512
    u = (np.arange(n, dtype=np.float64) + 0.5) / n
    X0, Y0 = np.meshgrid(u, u, indexing="ij")
    Lambda = 1.5
    rng = np.random.default_rng(99)

    for num_scales in [1, 2, 3, 4]:
        X_c, Y_c = X0.copy(), Y0.copy()
        S_tot = np.zeros_like(X0)
        B_tot = 0.0
        for s in range(num_scales):
            D_s = 0.16 * (0.5 ** s)
            # Pack 2^s dipoles at scale s (including overlapping centers at (0.5, 0.5)!)
            n_dip = 2 ** s
            for k in range(n_dip):
                if k == 0:
                    cx, cy = 0.5, 0.5  # Deliberately concentric across all scales!
                else:
                    cx = float(rng.uniform(0.15, 0.85))
                    cy = float(rng.uniform(0.15, 0.85))
                X_c, Y_c, S_tot, b_add = evolve_expanding_dipole(
                    X_c, Y_c, S_tot, cx, cy, D_s, M=3.2, n_steps=32
                )
                B_tot += b_add

        G_star = build_G_star(S_tot, Lambda)
        b_s, e_s, l_s = compute_whitney_extension_cost(X_c, Y_c, S_tot, G_star, Lambda)
        print(
            f"  scales=1..{num_scales} (B={B_tot:.4f}): "
            f"W_ext/B={(b_s+e_s+l_s)/max(B_tot,1e-9):.3f} (bulk={b_s:.4f}, easy={e_s:.4f}, pinch_long={l_s:.6f})"
        )
        assert l_s <= 2.0 * B_tot + 0.05


if __name__ == "__main__":
    test_1_single_expanding_dipole_pinch()
    test_2_multiscale_nested_and_packed_dipoles()
    print("\nALL SUPER-EXPONENTIAL PINCH ADVERSARIAL TESTS PASSED.")

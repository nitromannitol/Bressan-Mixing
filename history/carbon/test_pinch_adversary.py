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


def test_3_exact_flat_core_expanding_dipole():
    print("\n=== Test 3: Exact Flat-Core Expanding Dipole (psi = -0.5*M*L*eta*tau(xi/L)*chi(r/2L), n=768) ===")
    n = 768
    u_grid = (np.arange(n, dtype=np.float64) + 0.5) / n
    X0, Y0 = np.meshgrid(u_grid, u_grid, indexing="ij")
    D_end = 0.16
    Lambda = 3.0  # Retains flat cores u = +-0.50 in G_3* while testing pinch_long and W_ext!

    def smooth_step(s):
        """C^2 smooth step from 0 (s<=0) to 1 (s>=1): 6s^5 - 15s^4 + 10s^3."""
        sc = np.clip(s, 0.0, 1.0)
        val = sc * sc * sc * (10.0 + sc * (-15.0 + 6.0 * sc))
        d1 = 30.0 * sc * sc * (1.0 - sc) ** 2
        d2 = 60.0 * sc * (1.0 - 3.0 * sc + 2.0 * sc * sc)
        d1[(s <= 0.0) | (s >= 1.0)] = 0.0
        d2[(s <= 0.0) | (s >= 1.0)] = 0.0
        return val, d1, d2

    for M in [2.0, 3.0, 4.0, 4.8]:
        rho = D_end * math.exp(-M)
        X_cur, Y_cur = X0.copy(), Y0.copy()
        S_tot = np.zeros_like(X0)
        B_tot = 0.0
        n_steps = 64
        dt = 1.0 / n_steps

        for step in range(n_steps):
            t_now = (step + 0.5) * dt
            L_t = rho * math.exp(M * t_now)
            xi = (X_cur - 0.5 + 0.5) % 1.0 - 0.5
            eta = (Y_cur - 0.5 + 0.5) % 1.0 - 0.5
            u = xi / L_t
            v = eta / L_t
            rad = np.hypot(u, v)

            # tau(u): -1 on u <= -0.25, +1 on u >= +0.25, smooth step on [-0.25, +0.25] (slope ~ 7.5 at 0 -> 3.75*M saddle!)
            st, dst, d2st = smooth_step((u + 0.25) / 0.50)
            tau = -1.0 + 2.0 * st
            dtau = (2.0 / 0.50) * dst
            d2tau = (2.0 / 0.25) * d2st

            # chi(rad): 1 on rad <= 1.0, 0 on rad >= 2.0
            sc, dsc, d2sc = smooth_step(2.0 - rad)
            chi = sc
            dchi_dr = -dsc
            d2chi_dr2 = d2sc

            rad_safe = np.maximum(rad, 1e-12)
            dr_du = np.where(rad > 1.0, u / rad_safe, 0.0)
            dr_dv = np.where(rad > 1.0, v / rad_safe, 0.0)

            # Dimensionless streamfunction Psi(u, v) = -0.5 * v * tau(u) * chi(rad), physical psi = M * L_t^2 * Psi(u, v)
            # => vx = -d_eta psi = -M * L_t * dPsi_dv, vy = d_xi psi = M * L_t * dPsi_du
            # Notice on |u| in [0.25, 0.8] and |v| <= 0.4 (rad <= 0.9 < 1): chi = 1, tau = +-1, so Psi = -+ 0.5*v => vx = +-0.5*M*L_t, vy = 0, |Db| === 0!
            dPsi_dv = -0.5 * tau * (chi + v * dchi_dr * dr_dv)
            dPsi_du = -0.5 * v * (dtau * chi + tau * dchi_dr * dr_du)
            vx = -M * L_t * dPsi_dv
            vy = M * L_t * dPsi_du

            # Exact derivatives wrt (u, v) for |Db| = M * |D_(u,v) (Vx, Vy)|
            d2r_duv = np.where(rad > 1.0, -u * v / (rad_safe ** 3), 0.0)
            d2r_du2 = np.where(rad > 1.0, (v * v) / (rad_safe ** 3), 0.0)
            d2r_dv2 = np.where(rad > 1.0, (u * u) / (rad_safe ** 3), 0.0)

            d2Psi_dudv = -0.5 * (
                dtau * (chi + v * dchi_dr * dr_dv)
                + tau * (dchi_dr * dr_du + v * d2chi_dr2 * dr_du * dr_dv + v * dchi_dr * d2r_duv)
            )
            d2Psi_dv2 = -0.5 * tau * (2.0 * dchi_dr * dr_dv + v * (d2chi_dr2 * dr_dv * dr_dv + dchi_dr * d2r_dv2))
            d2Psi_du2 = -0.5 * v * (
                d2tau * chi + 2.0 * dtau * dchi_dr * dr_du + tau * (d2chi_dr2 * dr_du * dr_du + dchi_dr * d2r_du2)
            )
            grad_mag = M * np.sqrt(2.0 * (d2Psi_dudv ** 2) + d2Psi_dv2 ** 2 + d2Psi_du2 ** 2)

            X_cur = (X_cur + dt * vx) % 1.0
            Y_cur = (Y_cur + dt * vy) % 1.0
            S_tot += grad_mag * dt
            B_tot += float(np.mean(grad_mag)) * dt

        G_star = build_G_star(S_tot, Lambda)
        # Check center row j_mid = n // 2
        j_mid = n // 2
        good_mid = np.where(G_star[:, j_mid])[0]
        max_row_ratio = 1.0
        for idx in range(len(good_mid)):
            i1, i2 = good_mid[idx], good_mid[(idx + 1) % len(good_mid)]
            gc = (i2 - i1) % n
            if 1 < gc < n // 2:
                d_g = math.hypot(
                    (X_cur[i2, j_mid] - X_cur[i1, j_mid] + 0.5) % 1.0 - 0.5,
                    (Y_cur[i2, j_mid] - Y_cur[i1, j_mid] + 0.5) % 1.0 - 0.5,
                )
                max_row_ratio = max(max_row_ratio, d_g / (gc / n))

        b_s, e_s, l_s = compute_whitney_extension_cost(X_cur, Y_cur, S_tot, G_star, Lambda)
        print(
            f"  M={M:.1f} (e^M={math.exp(M):5.1f}, B={B_tot:.4f}): 1D_d/w={max_row_ratio:6.1f} | "
            f"W_ext={b_s+e_s+l_s:.5f} (bulk={b_s:.4f}, easy={e_s:.4f}, pinch_long={l_s:.6f})"
        )
        assert l_s <= 2.0 * B_tot + 0.05


if __name__ == "__main__":
    test_1_single_expanding_dipole_pinch()
    test_2_multiscale_nested_and_packed_dipoles()
    test_3_exact_flat_core_expanding_dipole()
    print("\nALL SUPER-EXPONENTIAL PINCH ADVERSARIAL TESTS PASSED.")

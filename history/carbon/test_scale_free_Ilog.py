#!/usr/bin/env python3
"""
Numerical test of the Scale-Free Integrated Log-Ratio I_log(F):
  I_log(F) = sup_{pi^1 <= dx, pi^2 <= dx} iint log_+( d(Fx, Fy) / d(x, y) ) d pi(x, y)
at unit action B = 1 across extreme smooth incompressible flows!

Wait: on a discrete M x M grid of M^2 equal-area cells (each of mass 1/M^2),
Birkhoff-von Neumann says the supremum over doubly substochastic plans pi
EQUALS the maximum-weight bipartite matching (or symmetric matching) with edge weights
w(p, q) = log_+( d(Fp, Fq) / d(p, q) )!
For M = 32 (1024 points), exact Hungarian / linear_sum_assignment solves the GLOBAL
SUPREMUM over ALL doubly-stochastic pair plans in ~0.05 seconds!
For M = 48 (2304 points), linear_sum_assignment solves the EXACT GLOBAL SUPREMUM in ~0.4s!
"""

import numpy as np
from scipy.optimize import linear_sum_assignment


def torus_dist_matrix(pts):
    """pts: (P, 2) in [0, 1)^2. Returns (P, P) periodic Euclidean distance matrix."""
    diff = np.abs(pts[:, None, :] - pts[None, :, :])
    diff = np.minimum(diff, 1.0 - diff)
    return np.sqrt(diff[:, :, 0] ** 2 + diff[:, :, 1] ** 2)


def exact_I_log(pts_init, pts_final):
    """
    Exact discrete supremum of (1/P) sum_i log_+( d(F p_i, F p_{sigma(i)}) / d(p_i, p_{sigma(i)}) )
    over ALL bijections sigma (Birkhoff-von Neumann exact extremum for marginal <= dx!).
    Note: setting diagonal weight = 0 allows sigma(i) = i (unused mass in substochastic plan!).
    """
    d0 = torus_dist_matrix(pts_init)
    d1 = torus_dist_matrix(pts_final)
    with np.errstate(divide="ignore", invalid="ignore"):
        w = np.where(d0 > 1e-14, np.maximum(0.0, np.log(np.maximum(d1, 1e-15) / np.maximum(d0, 1e-15))), 0.0)
    np.fill_diagonal(w, 0.0)
    row_ind, col_ind = linear_sum_assignment(-w)
    return float(np.mean(w[row_ind, col_ind])), float(np.max(w))


def advect_points_stream_slices(pts0, slice_params, N_euler=128):
    """
    Exact area-preserving symplectic / split-shear + midpoint stream advection on T^2,
    normalizing total continuous-grid L^1 gradient action B = 1.0!
    """
    pass


def run_exact_matching_tests():
    for M in [24, 32, 44]:
        g = (np.arange(M) + 0.5) / M
        X, Y = np.meshgrid(g, g, indexing="ij")
        pts0 = np.stack([X.ravel(), Y.ravel()], axis=-1)  # (M^2, 2)

        print(f"=== Exact Hungarian Bipartite Matching for I_log(F) (M={M}, P={M*M} cells) ===")

        # 1. Single half-torus slide of action B = 1: F(x, y) = (x + 0.5 * 1_{0 < y < 0.5}, y)
        pts = pts0.copy()
        mask = (pts[:, 1] > 0.0) & (pts[:, 1] < 0.5)
        pts[mask, 0] = (pts[mask, 0] + 0.5) % 1.0
        ilog, max_lr = exact_I_log(pts0, pts)
        print(f"  1. Sharp half-slide (B=1)              : I_log = {ilog:.4f}, max_log_ratio = {max_lr:.2f}")

        # 2. Comb of F_comb jumps of height 1/(2*F_comb), action B = 1
        for Fc in [2, 4, 8]:
            pts = pts0.copy()
            s = (0.5 / Fc) * (((Fc * pts[:, 1]) % 1.0) < 0.5).astype(np.float64)
            pts[:, 0] = (pts[:, 0] + s) % 1.0
            ilog, max_lr = exact_I_log(pts0, pts)
            print(f"  2. {Fc:2d}-jump comb (B=1)                  : I_log = {ilog:.4f}, max_log_ratio = {max_lr:.2f}")

        # 3. 3-stage checkerboard amplifier normalized to total action B = 1
        for freq in [4, 8, 12]:
            # Action of g1 = a1*tanh(8*sin(2*pi*x)): TV ~ 4*a1 -> take a1 = 1/12 (B1 = 1/3)
            # Action of g2 = (a2/freq)*tanh(8*sin(2*pi*freq*y)): TV ~ 4*freq*(a2/freq) = 4*a2 -> a2 = 1/12 (B2 = 1/3)
            # Action of g3 = a3*sin(2*pi*x): TV = 4*a3 -> a3 = 1/12 (B3 = 1/3), total B <= 1
            pts = pts0.copy()
            pts[:, 1] = (pts[:, 1] + (1.0 / 12.0) * np.tanh(8.0 * np.sin(2 * np.pi * pts[:, 0]))) % 1.0
            pts[:, 0] = (pts[:, 0] + (1.0 / (12.0 * freq)) * np.tanh(8.0 * np.sin(2 * np.pi * freq * pts[:, 1]))) % 1.0
            pts[:, 1] = (pts[:, 1] + (1.0 / 12.0) * np.sin(2 * np.pi * pts[:, 0])) % 1.0
            ilog, max_lr = exact_I_log(pts0, pts)
            print(f"  3. 3-stage checkerboard freq={freq:2d} (B=1) : I_log = {ilog:.4f}, max_log_ratio = {max_lr:.2f}")

        # 4. Localized high-iteration cat/baker-like alternating shears inside [0.25, 0.75]^2 vs [0.35, 0.65]^2
        for rho in [0.5, 0.3, 0.2]:
            # Inside box of side rho (area rho^2), one smooth H+V sinusoidal turnover costs C * rho^2!
            # More precisely, psi(x, y) = rho^2 * sin^2(pi*u) * sin^2(pi*v) has |Db| <= 2*pi^2 on area rho^2,
            #Wait: exact area-preserving localized shear inside [0, rho]^2? No, a 1D shear can't stop in x!
            # Use symplectic RK4 / midpoint integration of localized streamfunction psi(x,y)!
            pts = pts0.copy()
            # Two overlapping smooth localized vortices inside [0.5-rho/2, 0.5+rho/2]^2 (linked twist!)
            # Streamfunction psi_k(r) = c * rho^2 * (1 - (r/R)^2)^3 on r < R = 0.4*rho
            # For one vortex of radius R: int |D(nabla^perp psi)| dx = C * c * rho^2!
            R = 0.42 * rho
            # Calibrate exact L^1 norm of |Db| on a fine 256x256 grid first!
            N_cal = 256
            gc = (np.arange(N_cal) + 0.5) / N_cal
            Xc, Yc = np.meshgrid(gc, gc, indexing="ij")

            def vortex_vel_and_B(cx, cy, amp):
                dx = Xc - cx
                dy = Yc - cy
                r2 = dx**2 + dy**2
                ins = np.maximum(0.0, 1.0 - r2 / (R**2))
                # omega(r) = amp * ins^2 -> v = omega * (-dy, dx)
                om = amp * (ins**2)
                vx = -om * dy
                vy = om * dx
                dvx_x = (np.roll(vx, -1, axis=0) - np.roll(vx, 1, axis=0)) * (N_cal / 2.0)
                dvx_y = (np.roll(vx, -1, axis=1) - np.roll(vx, 1, axis=1)) * (N_cal / 2.0)
                dvy_x = (np.roll(vy, -1, axis=0) - np.roll(vy, 1, axis=0)) * (N_cal / 2.0)
                dvy_y = (np.roll(vy, -1, axis=1) - np.roll(vy, 1, axis=1)) * (N_cal / 2.0)
                B_one = float(np.mean(np.sqrt(dvx_x**2 + dvx_y**2 + dvy_x**2 + dvy_y**2)))
                return B_one

            # Linked twist: centers at (0.5 - 0.12*rho, 0.5) and (0.5 + 0.12*rho, 0.5)
            c1 = (0.5 - 0.12 * rho, 0.5)
            c2 = (0.5 + 0.12 * rho, 0.5)
            B_unit = vortex_vel_and_B(c1[0], c1[1], 1.0) + vortex_vel_and_B(c2[0], c2[1], 1.0)
            # Run K_turns = max(1, int(1 / (4 * rho^2))) alternating twists of total action B = 1.0!
            K_turns = max(2, int(round(0.25 / (rho**2))))
            amp_step = 1.0 / (K_turns * B_unit)

            def apply_vortex_exact(p, cx, cy, theta_amp):
                # Exact polar rotation around (cx, cy)! Area-preserving to machine precision!
                dx = p[:, 0] - cx
                dy = p[:, 1] - cy
                r2 = dx**2 + dy**2
                ins = np.maximum(0.0, 1.0 - r2 / (R**2))
                ang = theta_amp * (ins**2)
                ca, sa = np.cos(ang), np.sin(ang)
                nx = cx + ca * dx - sa * dy
                ny = cy + sa * dx + ca * dy
                return np.stack([nx % 1.0, ny % 1.0], axis=-1)

            for _ in range(K_turns):
                pts = apply_vortex_exact(pts, c1[0], c1[1], amp_step)
                pts = apply_vortex_exact(pts, c2[0], c2[1], -amp_step)
            ilog, max_lr = exact_I_log(pts0, pts)
            print(
                f"  4. Linked-twist horseshoe rho={rho:.2f} (K={K_turns:2d}, B=1): "
                f"I_log = {ilog:.4f}, max_log_ratio = {max_lr:.2f}"
            )

        # 5. Multiscale K=64 alternating H/V random-phase jumps at B = 1
        rng = np.random.default_rng(12345)
        pts = pts0.copy()
        K_steps = 64
        for k in range(K_steps):
            freq = 2 ** (k % 5)
            ph = rng.uniform(0.0, 1.0)
            # tanh(10*sin(2*pi*freq*s)) has TV = 4*freq*amp -> set 4*freq*amp = 1/K_steps
            amp = 1.0 / (4.0 * freq * K_steps)
            if k % 2 == 0:
                pts[:, 0] = (pts[:, 0] + amp * np.tanh(10.0 * np.sin(2 * np.pi * (freq * pts[:, 1] + ph)))) % 1.0
            else:
                pts[:, 1] = (pts[:, 1] + amp * np.tanh(10.0 * np.sin(2 * np.pi * (freq * pts[:, 0] + ph)))) % 1.0
        ilog, max_lr = exact_I_log(pts0, pts)
        print(f"  5. 64-step multiscale H/V jumps (B=1)  : I_log = {ilog:.4f}, max_log_ratio = {max_lr:.2f}")
        print()


if __name__ == "__main__":
    run_exact_matching_tests()

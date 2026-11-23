#!/usr/bin/env python3
"""
Adversarial (1+8)-ES optimization of the exact Birkhoff-von Neumann / Hungarian
Scale-Free Integrated Log-Ratio I_log(F) / B at unit action B = 1!

Tests:
  1. K rotating oblique sharp slides at angles theta_1..theta_K (testing whether
     oblique delta*log(1/delta) gains across K slides can ever add constructively!).
  2. Singular power-law Hamiltonian saddle psi = -c * x*y * (r^2 + delta^2)^(-3/4).
  3. (1+8)-ES optimization over 12-stage compositions of exact polar vortices +
     oblique sinusoidal/tanh shears, with exact continuous-grid L^1 action normalization!
"""

import numpy as np
from scipy.optimize import linear_sum_assignment


def torus_dist_matrix(pts):
    diff = np.abs(pts[:, None, :] - pts[None, :, :])
    diff = np.minimum(diff, 1.0 - diff)
    return np.sqrt(diff[:, :, 0] ** 2 + diff[:, :, 1] ** 2)


def exact_I_log(pts0, pts1):
    d0 = torus_dist_matrix(pts0)
    d1 = torus_dist_matrix(pts1)
    with np.errstate(divide="ignore", invalid="ignore"):
        w = np.where(d0 > 1e-14, np.maximum(0.0, np.log(np.maximum(d1, 1e-15) / np.maximum(d0, 1e-15))), 0.0)
    np.fill_diagonal(w, 0.0)
    r, c = linear_sum_assignment(-w)
    return float(np.mean(w[r, c])), float(np.max(w))


def run_tests():
    M = 28  # 784 cells -> Hungarian takes ~0.025s!
    g = (np.arange(M) + 0.5) / M
    X, Y = np.meshgrid(g, g, indexing="ij")
    pts0 = np.stack([X.ravel(), Y.ravel()], axis=-1)

    print(f"=== Test 1: K Rotating / Alternating Lattice Shears at B = 1 (M={M}) ===")
    # On T^2, primitive lattice shears F(x) = x + amp * u(n . x) * n^perp for n in {(1,0),(0,1),(1,1),(1,-1)}
    lattice_vecs = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2)]
    rng = np.random.default_rng(999)
    for K in [2, 4, 8, 16, 32, 64]:
        pts = pts0.copy()
        for k in range(K):
            nx, ny = lattice_vecs[k % len(lattice_vecs)]
            norm_n = np.hypot(nx, ny)
            # Direction along shear: (-ny, nx) / norm_n
            # u(s) = amp * tanh(12 * sin(2*pi*(nx*x + ny*y + ph)))
            # Action of u(n.x) * e_perp on T^2: int |u'(n.x)| * |n| dx = norm_n * 4 * amp = 1/K
            amp = 1.0 / (4.0 * norm_n * K)
            ph = rng.uniform(0.0, 1.0)
            arg = nx * pts[:, 0] + ny * pts[:, 1] + ph
            val = amp * np.tanh(12.0 * np.sin(2.0 * np.pi * arg))
            pts[:, 0] = (pts[:, 0] - (ny / norm_n) * val) % 1.0
            pts[:, 1] = (pts[:, 1] + (nx / norm_n) * val) % 1.0
        ilog, mlr = exact_I_log(pts0, pts)
        print(f"  K={K:2d} rotating lattice jumps (B=1) : I_log = {ilog:.4f}, max_log_ratio = {mlr:.2f}")

    print(f"\n=== Test 2: Singular W^{{1,1}} Power-Law Saddle psi = -x*y*(r^2+delta^2)^(-3/4) ===")
    N_cal = 256
    gc = (np.arange(N_cal) + 0.5) / N_cal - 0.5
    Xc, Yc = np.meshgrid(gc, gc, indexing="ij")
    for delta in [0.08, 0.04, 0.02, 0.01]:
        # Smooth cutoff at r = 0.42
        def vel_saddle(px, py, delta=delta):
            # px, py centered in [-0.5, 0.5)
            r2 = px**2 + py**2
            cut = np.clip((0.44**2 - r2) / (0.44**2 - 0.30**2), 0.0, 1.0) ** 2
            # psi = -px * py * (r2 + delta^2)**(-0.75) * cut
            eps_h = 1e-6

            def psi_fn(x, y):
                rr2 = x**2 + y**2
                cc = np.clip((0.44**2 - rr2) / (0.44**2 - 0.30**2), 0.0, 1.0) ** 2
                return -x * y * ((rr2 + delta**2) ** (-0.75)) * cc

            vx = (psi_fn(px, py + eps_h) - psi_fn(px, py - eps_h)) / (2 * eps_h)
            vy = -(psi_fn(px + eps_h, py) - psi_fn(px - eps_h, py)) / (2 * eps_h)
            return vx, vy

        vx_c, vy_c = vel_saddle(Xc, Yc)
        dvx_x = (np.roll(vx_c, -1, axis=0) - np.roll(vx_c, 1, axis=0)) * (N_cal / 2.0)
        dvx_y = (np.roll(vx_c, -1, axis=1) - np.roll(vx_c, 1, axis=1)) * (N_cal / 2.0)
        dvy_x = (np.roll(vy_c, -1, axis=0) - np.roll(vy_c, 1, axis=0)) * (N_cal / 2.0)
        dvy_y = (np.roll(vy_c, -1, axis=1) - np.roll(vy_c, 1, axis=1)) * (N_cal / 2.0)
        B_raw = float(np.mean(np.sqrt(dvx_x**2 + dvx_y**2 + dvy_x**2 + dvy_y**2)))
        scale = 1.0 / B_raw

        # RK4 integration of particles with 80 steps
        pts = pts0.copy()
        n_rk = 80
        dt = scale / n_rk
        for _ in range(n_rk):
            p1x, p1y = ((pts[:, 0] - 0.5 + 0.5) % 1.0) - 0.5, ((pts[:, 1] - 0.5 + 0.5) % 1.0) - 0.5
            k1x, k1y = vel_saddle(p1x, p1y)
            p2x, p2y = ((pts[:, 0] + 0.5 * dt * k1x) % 1.0) - 0.5, ((pts[:, 1] + 0.5 * dt * k1y) % 1.0) - 0.5
            k2x, k2y = vel_saddle(p2x, p2y)
            p3x, p3y = ((pts[:, 0] + 0.5 * dt * k2x) % 1.0) - 0.5, ((pts[:, 1] + 0.5 * dt * k2y) % 1.0) - 0.5
            k3x, k3y = vel_saddle(p3x, p3y)
            p4x, p4y = ((pts[:, 0] + dt * k3x) % 1.0) - 0.5, ((pts[:, 1] + dt * k3y) % 1.0) - 0.5
            k4x, k4y = vel_saddle(p4x, p4y)
            pts[:, 0] = (pts[:, 0] + (dt / 6.0) * (k1x + 2 * k2x + 2 * k3x + k4x)) % 1.0
            pts[:, 1] = (pts[:, 1] + (dt / 6.0) * (k1y + 2 * k2y + 2 * k3y + k4y)) % 1.0

        ilog, mlr = exact_I_log(pts0, pts)
        print(f"  Power-law saddle delta={delta:.2f} (B=1) : I_log = {ilog:.4f}, max_log_ratio = {mlr:.2f}")

    print(f"\n=== Test 3: (1+8)-ES Direct Maximization of I_log(F) at B = 1 (40 gens, M={M}) ===")
    # Parameterize K=12 exact area-preserving lattice tanh-shears:
    # Each step k has: [vec_idx_logit(6), freq_logit(4), phase, steepness, weight]
    K_es = 12
    D_es = 10

    def apply_params(theta):
        pts = pts0.copy()
        weights = np.exp(np.clip(theta[:, 0], -3.0, 3.0))
        weights /= np.sum(weights)
        for k in range(K_es):
            v_idx = int(np.argmax(theta[k, 1:7]))
            nx, ny = lattice_vecs[v_idx]
            freq = 2 ** int(np.clip(np.floor(np.abs(theta[k, 7])), 0, 3))
            nx *= freq
            ny *= freq
            norm_n = np.hypot(nx, ny)
            ph = theta[k, 8]
            steep = np.exp(np.clip(theta[k, 9], 0.0, 3.5))  # 1 to ~33
            # Exact TV of amp * tanh(steep * sin(2*pi*(nx*x + ny*y + ph))) along direction (-ny, nx)/norm_n:
            # 1D function g(s) = tanh(steep * sin(2*pi*s)) on [0,1] is monotone on [-1/4, 1/4] and [1/4, 3/4],
            # so its exact TV on [0,1] is 4 * tanh(steep)!
            # With spatial wavevector (nx, ny) = freq * v0, |nabla(nx*x + ny*y)| = norm_n,
            # and by primitive-lattice periodicity + scaling by freq, exact TV on T^2 is norm_n * 4 * tanh(steep) * amp!
            # Wait: check (nx, ny) = (1, 1): as (x, y) ranges over T^2, s = (x + y) mod 1 is uniform on [0, 1]!
            # By coarea: int_{T^2} |nabla(g(nx*x + ny*y))| dx = sqrt(nx^2+ny^2) * int_0^1 |g'(s)| ds = norm_n * 4 * tanh(steep)!
            # EXACT ANALYTICAL ACTION FORMULA!
            amp = weights[k] / (4.0 * norm_n * np.tanh(steep))
            arg = nx * pts[:, 0] + ny * pts[:, 1] + ph
            val = amp * np.tanh(steep * np.sin(2.0 * np.pi * arg))
            pts[:, 0] = (pts[:, 0] - (ny / norm_n) * val) % 1.0
            pts[:, 1] = (pts[:, 1] + (nx / norm_n) * val) % 1.0
        return pts

    best_th = rng.normal(size=(K_es, D_es))
    best_val, best_mlr = exact_I_log(pts0, apply_params(best_th))
    print(f"  Gen  0 | I_log = {best_val:.4f}, max_log_ratio = {best_mlr:.2f}")
    sig_es = 0.4
    for gen in range(1, 41):
        c_best = -1.0
        c_mlr = 0.0
        c_th = None
        for _ in range(8):
            cand = best_th + sig_es * rng.normal(size=(K_es, D_es))
            v, mlr = exact_I_log(pts0, apply_params(cand))
            if v > c_best:
                c_best = v
                c_mlr = mlr
                c_th = cand
        if c_best > best_val:
            best_val = c_best
            best_mlr = c_mlr
            best_th = c_th
            sig_es = min(0.6, sig_es * 1.08)
        else:
            sig_es = max(0.05, sig_es * 0.93)
        if gen % 10 == 0:
            print(f"  Gen {gen:2d} | I_log = {best_val:.4f}, max_log_ratio = {best_mlr:.2f}")

    # Verify the best ES champion at higher resolution M = 44!
    M_hi = 44
    gh = (np.arange(M_hi) + 0.5) / M_hi
    Xh, Yh = np.meshgrid(gh, gh, indexing="ij")
    pts0_hi = np.stack([Xh.ravel(), Yh.ravel()], axis=-1)
    pts0_bak = pts0
    pts0 = pts0_hi
    hi_val, hi_mlr = exact_I_log(pts0_hi, apply_params(best_th))
    pts0 = pts0_bak
    print(f"  ES Champion re-evaluated at M={M_hi} (P={M_hi*M_hi}): I_log = {hi_val:.4f}, max_log_ratio = {hi_mlr:.2f}")
    print(f"  Analytical 2-comb oblique golden-ratio benchmark (5/2)*log(phi) = {2.5 * np.log((1 + np.sqrt(5)) / 2):.5f}")


if __name__ == "__main__":
    run_tests()

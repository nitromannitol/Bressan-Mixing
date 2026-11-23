#!/usr/bin/env python3
"""
Numerical test of the Time-Integrated Lagrangian Maximal Operator M^Lag and
the Monotone-Increasing-Scale Operator V_+^Lag at unit L^1 action B = 1.

Tests whether sup_{lambda > 0} lambda * |{V_+^Lag > lambda}| / B remains bounded
across adversarial smooth incompressible flows:
  1. Sweeping sharp shear jump (where Crippa-De Lellis M_CDL -> +infty everywhere)
  2. Steady circular swirl + concentrated strain dipole (testing 1/rho * 2*pi*rho cancellation)
  3. 3-stage checkerboard BV amplifier (N = 8, 16, 32, 64)
  4. K-step alternating H/V multiscale concentrated strip jumps (K = 8, 16, 32, 64)
  5. Hopping localized vortex dipoles across scales
"""

import numpy as np


def box_averages_dyadic(field_2d, max_power):
    """
    Compute periodic square/disk averages of nonneg 2D array (N x N)
    at dyadic radii R_m = 2^m / N (window size (2*2^m) x (2*2^m) or 1x1 at m=-1)
    via FFT. Returns array of shape (n_scales, N, N), ordered from SMALLEST to LARGEST R!
    """
    N = field_2d.shape[0]
    f_hat = np.fft.rfft2(field_2d)
    scales = []
    # Radii in grid cells: r_px = 1, 2, 4, ..., 2^max_power (< N/2)
    yy = np.fft.fftfreq(N)[:, None] * N
    xx = np.fft.rfftfreq(N)[None, :] * N
    dist_sq = xx**2 + yy**2
    for m in range(max_power + 1):
        r_px = 2**m
        if r_px >= N // 2:
            break
        # Exact periodic disk indicator centered at 0
        # Use full grid then rfft2
        y_full = np.fft.fftfreq(N)[:, None] * N
        x_full = np.fft.fftfreq(N)[None, :] * N
        disk = ((x_full**2 + y_full**2) <= r_px**2).astype(np.float64)
        disk /= disk.sum()
        d_hat = np.fft.rfft2(disk)
        avg = np.fft.irfft2(f_hat * d_hat, s=(N, N))
        scales.append(np.maximum(avg, 0.0))
    return np.stack(scales, axis=0)  # (S, N, N), R_0 < R_1 < ... < R_{S-1}


def evaluate_lagrangian_operators(steps, N=256):
    """
    steps: list of (axis, profile_u, dt_or_weight) OR callable step(x1, x2) -> (x1', x2', db_grid_dt)
    Tracks Lagrangian particles on an M x M grid (M = N), computes:
      - M_CDL(a)   = sum_t dt * max_s avg_s(X_t a)
      - V_plus(a)  = max_{0 <= s_1 <= s_2 <= ...} sum_t dt * avg_{s_t}(X_t a) with STRICT doubling
                     Wait: in Proposition 1, within an interval I_k the scale s_k is constant,
                     and when jumping to a larger scale s' > s, it never returns to smaller scales!
                     Wait: check Prop 1 eq (1): R_1 < R_2 < ... < R_M strictly increases across I_1..I_M,
                     so along [0,1] the scale sequence s(t) is ANY nondecreasing step function
                     taking each scale value on at most one interval -- which is IDENTICAL to
                     any nondecreasing scale sequence s(t_1) <= s(t_2) <= ... <= s(t_T)!
      - M_Lag(a)   = max_s sum_t dt * avg_s(X_t a)
    """
    max_power = int(np.log2(N // 4))
    # Initialize particle positions in [0, 1)^2
    grid_1d = (np.arange(N) + 0.5) / N
    x1, x2 = np.meshgrid(grid_1d, grid_1d, indexing="ij")

    # Determine number of scales S
    dummy_scales = box_averages_dyadic(np.zeros((N, N)), max_power)
    S = dummy_scales.shape[0]

    m_cdl = np.zeros((N, N), dtype=np.float64)
    # DP state for nondecreasing scale path: dp[s, i, j] = max sum up to current time ending at scale <= s
    dp_vplus = np.zeros((S, N, N), dtype=np.float64)
    cum_per_scale = np.zeros((S, N, N), dtype=np.float64)
    total_B = 0.0

    for x1_new, x2_new, db_dt in steps:
        # db_dt is |Db_t| * dt on the Eulerian N x N grid; its Riemann sum mean is slice action
        slice_B = float(np.mean(db_dt))
        total_B += slice_B
        avgs = box_averages_dyadic(db_dt, max_power)  # (S, N, N)

        # Sample Eulerian averages at midpoint / current particle positions
        ix = np.floor(x1 * N).astype(np.int64) % N
        iy = np.floor(x2 * N).astype(np.int64) % N
        sampled = avgs[:, ix, iy]  # (S, N, N)

        m_cdl += np.max(sampled, axis=0)
        cum_per_scale += sampled

        # Nondecreasing scale DP: dp_new[s] = max_{s' <= s} dp[s'] + sampled[s]
        # Since we maintain prefix_max[s] = max_{s' <= s} dp[s'], update is O(S * N^2)!
        prefix_max = np.maximum.accumulate(dp_vplus, axis=0)
        dp_vplus = prefix_max + sampled

        x1, x2 = x1_new % 1.0, x2_new % 1.0

    m_lag = np.max(cum_per_scale, axis=0)
    v_plus = np.max(dp_vplus, axis=0)

    def weak_l1_norm(arr):
        flat = np.sort(arr.ravel())[::-1]
        n_pts = flat.size
        probs = (np.arange(1, n_pts + 1)) / n_pts
        # sup_{lambda} lambda * P(arr >= lambda), also check at p = 0.01, 0.05
        w11 = float(np.max(flat * probs))
        q01 = float(np.quantile(flat, 0.99))
        q05 = float(np.quantile(flat, 0.95))
        return w11 / total_B, q01 / total_B, q05 / total_B

    return {
        "B": total_B,
        "M_Lag": weak_l1_norm(m_lag),
        "V_plus": weak_l1_norm(v_plus),
        "M_CDL": weak_l1_norm(m_cdl),
    }


def make_sweeping_shear_jump(N=256, T=128):
    """b(t, x) = (0.5 * 1_{|x2 - t - 0.25| < 0.25}, 0): two sharp jumps sweeping across T^2."""
    grid_1d = (np.arange(N) + 0.5) / N
    X1, X2 = np.meshgrid(grid_1d, grid_1d, indexing="ij")
    steps = []
    dt = 1.0 / T
    # Track particle update via callable? Let's pass generator or precompute particle positions!
    return T, dt


def run_all_tests(N=256):
    grid_1d = (np.arange(N) + 0.5) / N
    E1, E2 = np.meshgrid(grid_1d, grid_1d, indexing="ij")
    max_power = int(np.log2(N // 4))
    S = box_averages_dyadic(np.zeros((N, N)), max_power).shape[0]

    def run_flow(name, step_gen):
        x1, x2 = E1.copy(), E2.copy()
        m_cdl = np.zeros((N, N))
        dp_vplus = np.zeros((S, N, N))
        cum_scale = np.zeros((S, N, N))
        total_B = 0.0
        for vx, vy, db_dt in step_gen(E1, E2):
            total_B += float(np.mean(db_dt))
            avgs = box_averages_dyadic(db_dt, max_power)
            ix = np.floor(x1 * N).astype(np.int64) % N
            iy = np.floor(x2 * N).astype(np.int64) % N
            sampled = avgs[:, ix, iy]
            m_cdl += np.max(sampled, axis=0)
            cum_scale += sampled
            dp_vplus = np.maximum.accumulate(dp_vplus, axis=0) + sampled
            # Midpoint / Euler advection of particles (vx, vy already scaled by dt)
            v1_p = vx[ix, iy]
            v2_p = vy[ix, iy]
            x1 = (x1 + v1_p) % 1.0
            x2 = (x2 + v2_p) % 1.0

        m_lag = np.max(cum_scale, axis=0)
        v_plus = np.max(dp_vplus, axis=0)

        def stats(arr):
            flat = np.sort(arr.ravel())[::-1] / total_B
            probs = np.arange(1, flat.size + 1) / flat.size
            return float(np.max(flat * probs)), float(np.quantile(flat, 0.99)), float(np.mean(flat))

        w_ml, q_ml, mu_ml = stats(m_lag)
        w_vp, q_vp, mu_vp = stats(v_plus)
        w_cd, q_cd, mu_cd = stats(m_cdl)
        print(
            f"{name:42s} | w11: ML={w_ml:5.2f} V+={w_vp:5.2f} CDL={w_cd:6.2f} "
            f"| Q99: ML={q_ml:5.2f} V+={q_vp:5.2f} CDL={q_cd:6.2f}"
        )

    print(f"Grid N={N}, dyadic scales S={S}")
    print("-" * 108)

    # 1. Sweeping sharp shear jump across T = 64, 128, 256 steps
    for T in [32, 64, 128]:
        def gen_sweep(X1, X2, T=T):
            dt = 1.0 / T
            w = 1.0 / N
            for k in range(T):
                t = (k + 0.5) / T
                # Smooth jump of width 1/N at x2 = t and x2 = (t + 0.5) % 1
                d1 = ((X2 - t + 0.5) % 1.0) - 0.5
                u = 0.5 * np.tanh(d1 / w)
                vx = u * dt
                vy = np.zeros_like(vx)
                # Derivative concentrated at d1 ~ 0 and d1 ~ +/-0.5
                du = np.abs(np.roll(u, -1, axis=1) - np.roll(u, 1, axis=1)) * (N / 2.0)
                yield vx, vy, du * dt
        run_flow(f"1. Sweeping shear jump (T={T})", gen_sweep)

    # 2. Steady swirl + localized strain dipole (testing 1/rho * 2*pi*rho cancellation)
    for T in [32, 64, 128]:
        def gen_swirl_atom(X1, X2, T=T):
            dt = 1.0 / T
            dx = X1 - 0.5
            dy = X2 - 0.5
            r = np.sqrt(dx**2 + dy**2) + 1e-12
            # Smooth swirl inside r < 0.45 rotating ~1 full turn
            omega = 2.0 * np.pi * np.clip((0.45 - r) / 0.15, 0.0, 1.0)
            vx_swirl = -omega * dy * dt
            vy_swirl = omega * dx * dt
            # Plus high-strain stationary micro-dipole at (0.65, 0.5) carrying half the action
            atom = np.zeros((N, N))
            ix0, iy0 = int(0.65 * N), int(0.5 * N)
            atom[ix0 - 1 : ix0 + 2, iy0 - 1 : iy0 + 2] = (N**2) / 9.0
            dvx_y = (np.roll(vx_swirl, -1, axis=1) - np.roll(vx_swirl, 1, axis=1)) * (N / 2.0)
            dvy_x = (np.roll(vy_swirl, -1, axis=0) - np.roll(vy_swirl, 1, axis=0)) * (N / 2.0)
            db_swirl = np.sqrt(dvx_y**2 + dvy_x**2)
            for _ in range(T):
                yield vx_swirl, vy_swirl, db_swirl + atom * dt
        run_flow(f"2. Swirl + micro-strain atom (T={T})", gen_swirl_atom)

    # 3. 3-stage checkerboard BV amplifier (freq F = 8, 16, 32, 64)
    for F in [8, 16, 32, 64]:
        def gen_checker(X1, X2, F=F):
            # Sub-step each shear into 16 Euler steps for accurate trajectories
            sub = 16
            # Stage 1: vertical shear (0, g1(x1)), width 1/(2F)
            g1 = 0.25 * np.tanh(8.0 * np.sin(2 * np.pi * X1))
            dg1 = np.abs(np.roll(g1, -1, axis=0) - np.roll(g1, 1, axis=0)) * (N / 2.0)
            for _ in range(sub):
                yield np.zeros_like(X1), g1 / sub, dg1 / sub
            # Stage 2: horizontal high-freq jump at freq F on thin strip, total action ~0.5
            # Note: F periods of jump height 1/(4F) has total TV = 2 * F * 1/(4F) = 0.5!
            g2 = (0.25 / F) * np.tanh(6.0 * np.sin(2 * np.pi * F * X2))
            dg2 = np.abs(np.roll(g2, -1, axis=1) - np.roll(g2, 1, axis=1)) * (N / 2.0)
            for _ in range(sub):
                yield g2 / sub, np.zeros_like(X1), dg2 / sub
            # Stage 3: vertical shear at freq F? No, in 3-stage checkerboard G3 has freq 1, amplitude 1!
            g3 = 0.5 * np.sin(2 * np.pi * X1)
            dg3 = np.abs(np.roll(g3, -1, axis=0) - np.roll(g3, 1, axis=0)) * (N / 2.0)
            for _ in range(sub):
                yield np.zeros_like(X1), g3 / sub, dg3 / sub
        run_flow(f"3. 3-stage checkerboard (freq={F})", gen_checker)

    # 4. K-step alternating H/V multiscale thin-strip shears (K = 8, 16, 32, 64)
    rng = np.random.default_rng(20261123)
    for K in [8, 16, 32, 64]:
        def gen_multiscale(X1, X2, K=K):
            for k in range(K):
                freq = 2 ** (k % int(np.log2(N // 8)))
                phase = rng.uniform(0.0, 1.0)
                amp = 1.0 / (4.0 * K * freq)
                if k % 2 == 0:
                    u = amp * np.tanh(8.0 * np.sin(2 * np.pi * (freq * X2 + phase)))
                    du = np.abs(np.roll(u, -1, axis=1) - np.roll(u, 1, axis=1)) * (N / 2.0)
                    yield u, np.zeros_like(u), du
                else:
                    v = amp * np.tanh(8.0 * np.sin(2 * np.pi * (freq * X1 + phase)))
                    dv = np.abs(np.roll(v, -1, axis=0) - np.roll(v, 1, axis=0)) * (N / 2.0)
                    yield np.zeros_like(v), v, dv
        run_flow(f"4. Alternating multiscale H/V (K={K})", gen_multiscale)


if __name__ == "__main__":
    run_all_tests(N=256)

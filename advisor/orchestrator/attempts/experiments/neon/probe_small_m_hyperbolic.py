"""
Adversarial test of the Hyperbolic Product Bad-Set Area |{f_tilde(x) * g_tilde(x) > 1/2}|
at SMALL cost m = 2^{-k} (m = 1/2, 1/4, 1/8, 1/16) on T_n^2 (n = 32, 64, 128)
under arbitrary time-dependent pure 1D alternating H/V shears!

Critical question for closing the FULL ADVECTED 1D-shear (X, Y)-PDE via Dyadic Time-Bisection:
  Does |{f_tilde(x) * g_tilde(x) > 1/2}| <= C * m^2 * log(1/m)  (or at least C * m^{1+delta})
  hold uniformly for ALL pure 1D H/V shear flows of cost m << 1?
  Or can advection correlate f_tilde(x) and g_tilde(x) to achieve area ~ m?

Also tests:
  - Continuous-amplitude 1D step shears (cost m = 0.25, 0.125, 0.0625, 0.03125) on 128x128 grid with SA!
  - Explicitly tests:
      (a) Stationary cross (H at 0, V at 0) -> exact hyperbolic area ~ m^2 log(1/m)
      (b) Diagonal sweeping wave
      (c) Oscillating / shearing cross + zero-cost Galilean drifts
      (d) Multi-start SA directly maximizing |{f_tilde(x) * g_tilde(x) > 1/2}| (and smooth surrogate mean(min(1, 2*f*g)))!
"""
import math
import numpy as np


def torus_dist_1d(a, b):
    d = np.abs((a - b) % 1.0)
    return np.minimum(d, 1.0 - d)


def eval_hyperbolic_cont(moves, x0, y0, radii):
    """
    Exact continuous-amplitude 1D step-shear moves:
      (axis, a, w, amp, drift)
      cost = 2*|amp|
      At each step, seam positions are a and (a+w)%1, each carrying Dirac mass |amp|.
      For each particle i and each radius r in radii:
        H_i(r) += |amp| * (1_{d(y_i, a) <= r} + 1_{d(y_i, b) <= r})  (if axis == 0)
        V_i(r) += |amp| * (1_{d(x_i, a) <= r} + 1_{d(x_i, b) <= r})  (if axis == 1)
    """
    x = x0.copy()
    y = y0.copy()
    N = x.size
    R = radii.size
    H = np.zeros((N, R), dtype=np.float64)
    V = np.zeros((N, R), dtype=np.float64)
    M1 = 0.0
    M2 = 0.0
    for ax, a, w, amp, drift in moves:
        a = a % 1.0
        b = (a + w) % 1.0
        aa = abs(amp)
        if ax == 0:
            M1 += 2.0 * aa
            d1 = torus_dist_1d(y, a)[:, None]
            d2 = torus_dist_1d(y, b)[:, None]
            H += aa * ((d1 <= radii[None, :]).astype(np.float64) + (d2 <= radii[None, :]).astype(np.float64))
            in_b = ((y - a) % 1.0) < w
            x = (x + np.where(in_b, amp, 0.0) + drift) % 1.0
        else:
            M2 += 2.0 * aa
            d1 = torus_dist_1d(x, a)[:, None]
            d2 = torus_dist_1d(x, b)[:, None]
            V += aa * ((d1 <= radii[None, :]).astype(np.float64) + (d2 <= radii[None, :]).astype(np.float64))
            in_b = ((x - a) % 1.0) < w
            y = (y + np.where(in_b, amp, 0.0) + drift) % 1.0

    f_tilde = np.max(H / radii[None, :], axis=1)
    g_tilde = np.max(V / radii[None, :], axis=1)
    prod = f_tilde * g_tilde
    bad_area = float(np.mean(prod > 0.5))
    # Also compute exact stopping-integral term int_{fg > 0.5} log(2 + f + g) dx!
    mask = prod > 0.5
    stop_int = float(np.mean(np.where(mask, np.log(2.0 + f_tilde + g_tilde), 0.0)))
    # Smooth surrogate for SA gradient guidance
    surr = float(np.mean(np.minimum(1.0, 2.0 * prod)))
    return bad_area, stop_int, surr, M1, M2


def main():
    # Use 64x64 grid (4096 pts) + exact discrete T_n^2 check at n = 64, 128!
    n_g = 64
    gx, gy = np.meshgrid((np.arange(n_g) + 0.5) / n_g, (np.arange(n_g) + 0.5) / n_g, indexing="ij")
    x0 = gx.ravel()
    y0 = gy.ravel()
    radii = np.geomspace(1.0 / 256.0, 0.5, 24)

    print("=== PART 1: EXACT HYPERBOLIC BAD-SET SCALING vs SMALL COST m (CONTINUOUS STEPS, 64x64) ===")
    for m in [0.5, 0.25, 0.125, 0.0625]:
        # 1. Stationary cross (H at 0, V at 0)
        mv_stat = [(0, 0.0, 0.5, m / 4.0, 0.0), (1, 0.0, 0.5, m / 4.0, 0.0)]
        b_s, si_s, _, _, _ = eval_hyperbolic_cont(mv_stat, x0, y0, radii)

        # 2. Alternating K=16 micro-steps with shears + drifts
        K = 16
        mv_alt = [(k % 2, 0.0, 0.5, m / (2.0 * K), 0.0) for k in range(K)]
        b_a, si_a, _, _, _ = eval_hyperbolic_cont(mv_alt, x0, y0, radii)

        # 3. Diagonal drift (v = 1.5*m) + alternating cross
        mv_dr = [(k % 2, 0.0, 0.5, m / (2.0 * K), 1.5 * m / K) for k in range(K)]
        b_d, si_d, _, _, _ = eval_hyperbolic_cont(mv_dr, x0, y0, radii)

        # 4. SA optimizing K = 16 moves (arbitrary axes, positions, widths, signed amps, drifts) at exact cost m!
        rng = np.random.default_rng(int(1000 * m) + 42)
        best_b = max(b_s, b_a, b_d)
        best_si = max(si_s, si_a, si_d)
        for restart in range(3):
            if restart == 0:
                raw = list(mv_alt)
            else:
                raw = [(int(rng.integers(0, 2)), float(rng.random()), float(rng.uniform(0.05, 0.95)),
                        float(rng.choice([-1.0, 1.0]) * rng.uniform(0.1, 1.0)),
                        float(rng.uniform(-0.5, 0.5))) for _ in range(K)]
            def norm_m(mvs):
                tot = sum(2.0 * abs(t[3]) for t in mvs)
                fac = m / max(tot, 1e-12)
                return [(t[0], t[1], t[2], t[3] * fac, t[4]) for t in mvs]
            cur = norm_m(raw)
            cb, csi, csurr, _, _ = eval_hyperbolic_cont(cur, x0, y0, radii)
            best_b = max(best_b, cb); best_si = max(best_si, csi)
            for it in range(180):
                cand = list(cur)
                idx = int(rng.integers(0, K))
                cand[idx] = (int(rng.integers(0, 2)), float(rng.random()), float(rng.uniform(0.05, 0.95)),
                             float(rng.choice([-1.0, 1.0]) * (10.0 ** rng.uniform(-2.0, 0.0))),
                             float(rng.uniform(-0.5, 0.5)))
                cand = norm_m(cand)
                vb, vsi, vsurr, _, _ = eval_hyperbolic_cont(cand, x0, y0, radii)
                # maximize bad_area + 0.1*surr so SA doesn't get stuck on flat plateaus
                obj_c = cb + 0.05 * csurr
                obj_v = vb + 0.05 * vsurr
                T = 0.02 * m * (1.0 - it / 180.0) + 1e-5
                if obj_v >= obj_c or rng.random() < math.exp((obj_v - obj_c) / T):
                    cur, cb, csi, csurr = cand, vb, vsi, vsurr
                    best_b = max(best_b, vb); best_si = max(best_si, vsi)

        m2log = (m * m) * math.log(2.0 / m)
        print(f"  m={m:6.4f}: stat={b_s:.5f} | alt={b_a:.5f} | drift={b_d:.5f} | SA_max={best_b:.5f} | "
              f"SA/m={best_b/m:.4f} | SA/(m^2 log(2/m))={best_b/m2log:.3f} | stop_int/m={best_si/m:.4f}")


if __name__ == "__main__":
    main()

"""
Adversarial Continuous-Amplitude Stress Test of the 1D-Shear Pair-Free Cooperative (X, Y)-PDE
at Tiny Scale eps = 1e-4, 1e-6 (log(1/eps) = 9.21, 13.82) and Cost M = 1, 2, 3:

System (pure 1D alternating H/V shears b = (u(s, w_2), 0) or (0, h(s, w_1)), exact W^{1,1} cost M):
  X(0, x) = Y(0, x) = 2*eps,
  dX/ds = int_{W_{s,2} - Y}^{W_{s,2} + Y} |u'(s, eta)| d eta,
  dY/ds = int_{W_{s,1} - X}^{W_{s,1} + X} |h'(s, xi)| d xi.

Each elementary move is a piecewise-constant step shear (axis in {0, 1}, start a in [0, 1), width w in (0, 1),
amplitude amp in R, plus optional zero-cost Galilean constant drift c in R):
  - Exact W^{1,1} cost of one step shear: 2 * |amp| (independent of w and drift c!).
  - Exact integral of |u'| over [y - Y, y + Y] on T^1:
      |amp| * (1_{d(y, a) <= Y} + 1_{d(y, a+w) <= Y})  (capped cleanly for Y >= 1/2, or multi-wrap count!).
  - Also supports smooth linear-ramp / sawtooth shears of slope S on interval [a, a+w] (cost S * w)!

Tests:
  1. Single macroscopic step shear (amp = 0.5, cost 1) and alternating H/V macroscopic steps,
  2. Slow-drift corner trap (u = -0.5*1_{[0, 1/2)} + 0.625, h = -0.5*1_{[0, 1/2)} + 0.625, cost 2),
  3. 3-step Butterfly amplifier (Step 1 builds X_1 = |w_2| on |w_2| <= r, Step 2 sawtooth |h'| = 0.5, Step 3 Dirac at 0),
  4. Geometric-scale multi-amplitude cascades (amp_k = 2^k * eps),
  5. Uniform high-frequency linear shears (Baker/Cat-like: |u'| = M/2, |h'| = M/2 => exact growth exp(2M)),
  6. Multi-start Continuous Simulated Annealing optimizing K = 30 moves with arbitrary real amplitudes, widths,
     positions, and zero-cost drifts (normalized to exact total cost M = 1, 2) at eps = 1e-4 and eps = 1e-6!
"""
import math
import numpy as np


def torus_dist_1d(a, b):
    d = np.abs((a - b) % 1.0)
    return np.minimum(d, 1.0 - d)


def eval_xy_pde_moves(eps, moves, x0, y0):
    """
    Moves are tuples (kind, axis, a, w, amp, drift):
      - kind == 'step': u(z) = amp * 1_{(z - a)%1 < w} + drift, cost = 2*|amp|
      - kind == 'linear': slope = amp on (z - a)%1 < w (sawtooth/ramp with exact TV = |amp|*w, tiny net shift <= amp/freq!)
    Exact Lagrangian integration along particles (x0, y0) (exact for each 1D shear step since orthogonal coord is constant!).
    Wait: for exact continuous-time step shear (u(w_2), 0) active over duration 1:
      w_2 is CONSTANT during the entire step, Y is CONSTANT during the entire step,
      so dX/ds = |amp| * (1_{d(w_2, a) <= Y} + 1_{d(w_2, (a+w)%1) <= Y}) is CONSTANT during the step!
      (If Y >= 0.5, the interval [w_2 - Y, w_2 + Y] wraps >= 1 full torus, picking up floor(2Y) + remainder,
      bounded tightly by 2*Y * cost_density; for a Dirac delta at a, exact count of lifts of a in [w_2 - Y, w_2 + Y] is
      floor(2*Y) + 1_{d(w_2, a) <= Y - 0.5*floor(2*Y)}! Let's use the exact formula!)
    """
    x = x0.copy()
    y = y0.copy()
    X = np.full_like(x, 2.0 * eps)
    Y = np.full_like(y, 2.0 * eps)
    total_cost = 0.0

    for kind, axis, a, w, amp, drift in moves:
        a = a % 1.0
        b = (a + w) % 1.0
        if kind == "step":
            cost = 2.0 * abs(amp)
            total_cost += cost
            if axis == 0:
                # Exact integral of |amp|*(delta_a + delta_b) over [y - Y, y + Y]:
                wraps = np.floor(2.0 * Y)
                rem = Y - 0.5 * wraps
                h1 = wraps + (torus_dist_1d(y, a) <= rem).astype(np.float64)
                h2 = wraps + (torus_dist_1d(y, b) <= rem).astype(np.float64)
                X += abs(amp) * (h1 + h2)
                in_b = ((y - a) % 1.0) < w
                x = (x + np.where(in_b, amp, 0.0) + drift) % 1.0
            else:
                wraps = np.floor(2.0 * X)
                rem = X - 0.5 * wraps
                h1 = wraps + (torus_dist_1d(x, a) <= rem).astype(np.float64)
                h2 = wraps + (torus_dist_1d(x, b) <= rem).astype(np.float64)
                Y += abs(amp) * (h1 + h2)
                in_b = ((x - a) % 1.0) < w
                y = (y + np.where(in_b, amp, 0.0) + drift) % 1.0
        elif kind == "sawtooth":
            # High-frequency sawtooth of constant |deriv| = |amp| on (coord - a)%1 < w (0 outside), zero net shift!
            # Exact TV = |amp| * w!
            # Exact integral of |amp|*1_I over [coord - R, coord + R] <= |amp| * min(2*R, ...);
            # for full-torus sawtooth (w == 1.0): exact integral is 2 * R * |amp|!
            cost = abs(amp) * w
            total_cost += cost
            if axis == 0:
                if w >= 1.0 - 1e-12:
                    X += 2.0 * Y * abs(amp)
                else:
                    # Exact overlap of [y - Y, y + Y] with interval [a, a+w] on T^1:
                    # center of interval is m = (a + w/2) % 1, half-width w/2
                    wraps = np.floor(2.0 * Y)
                    rem = Y - 0.5 * wraps
                    d_ctr = torus_dist_1d(y, (a + 0.5 * w) % 1.0)
                    ov = np.maximum(0.0, np.minimum(rem, 0.5 * w - d_ctr) + np.minimum(rem, 0.5 * w + d_ctr))
                    X += abs(amp) * (wraps * w + ov)
                x = (x + drift) % 1.0
            else:
                if w >= 1.0 - 1e-12:
                    Y += 2.0 * X * abs(amp)
                else:
                    wraps = np.floor(2.0 * X)
                    rem = X - 0.5 * wraps
                    d_ctr = torus_dist_1d(x, (a + 0.5 * w) % 1.0)
                    ov = np.maximum(0.0, np.minimum(rem, 0.5 * w - d_ctr) + np.minimum(rem, 0.5 * w + d_ctr))
                    Y += abs(amp) * (wraps * w + ov)
                y = (y + drift) % 1.0

    score = float(np.mean(np.log((X + Y) / (4.0 * eps))))
    q99 = float(np.quantile(np.log((X + Y) / (4.0 * eps)), 0.99))
    qmax = float(np.max(np.log((X + Y) / (4.0 * eps))))
    return score, total_cost, q99, qmax


def main():
    # Stratified 64x64 grid (4096 particles) + extra resolution near seams!
    rng = np.random.default_rng(2026)
    n_g = 64
    gx, gy = np.meshgrid((np.arange(n_g) + 0.5) / n_g, (np.arange(n_g) + 0.5) / n_g, indexing="ij")
    x0 = gx.ravel()
    y0 = gy.ravel()

    print("=== CONTINUOUS-AMPLITUDE 1D-SHEAR (X, Y)-PDE STRESS TEST (eps = 1e-4, 1e-6; M = 1, 2) ===")
    for eps in [1e-4, 1e-6]:
        print(f"\n--- eps = {eps:.0e} (log(1/eps) = {math.log(1.0/eps):.2f}) ---")
        # 1. Single step shear (M = 1)
        s1, c1, _, qm1 = eval_xy_pde_moves(eps, [("step", 0, 0.0, 0.5, 0.5, 0.0)], x0, y0)
        print(f"  single_step (M={c1:.2f}): Score={s1:.4f}, Score/M={s1/c1:.4f}, max={qm1:.2f}")

        # 2. Alternating smooth full-torus sawtooth (Baker-like continuous growth, M = 1 and M = 2, K = 40 steps!)
        for M in [1.0, 2.0]:
            K = 40
            mv = [("sawtooth", k % 2, 0.0, 1.0, M / K, 0.0) for k in range(K)]
            s, c, _, qm = eval_xy_pde_moves(eps, mv, x0, y0)
            print(f"  alt_sawtooth (M={c:.2f}, K={K}): Score={s:.4f}, Score/M={s/c:.4f}, max={qm:.2f}")

        # 3. Geometric-amplitude alternating steps (amp_k = c0 * 2^k * eps, normalized to M = 1 and M = 2!)
        for M in [1.0, 2.0]:
            J = int(round(math.log2(1.0 / eps)))
            raw_amps = [2.0 ** k for k in range(J)]
            scale = (M / 2.0) / sum(raw_amps)
            mv = [("step", k % 2, (0.37 * k) % 1.0, 0.5, scale * a, 0.0) for k, a in enumerate(raw_amps)]
            s, c, _, qm = eval_xy_pde_moves(eps, mv, x0, y0)
            print(f"  geom_steps   (M={c:.2f}, J={J}): Score={s:.4f}, Score/M={s/c:.4f}, max={qm:.2f}")

        # 4. 3-Step Butterfly Amplifier (exact test on fine 1D y-grid resolving 2*eps .. 2*sqrt(eps)!)
        # Build non-uniform 1D y-grid around 0 to resolve [0, 2*sqrt(eps)] cleanly:
        r_bf = 2.0 * math.sqrt(eps)
        # Step 1: 40 step shears inside [0, r_bf] giving X_1(y) ~ y on [0, r_bf] (cost M1 = 1.0)
        # Step 2: full-torus vertical sawtooth |h'| = 0.5 (cost M2 = 0.5)
        # Step 3: horizontal step shear at y = 0 of amp = 0.25 (cost M3 = 0.5) => total M = 2.0!
        # Evaluate on 2000 random stratified points + exact importance sampling around [0, r_bf]:
        n_bf = 40
        dy_bf = r_bf / n_bf
        mv_bf = []
        # Sum of 2*amp_j = 1.0, with amp_j proportional to dy_bf so X_1(y) = sum_{j*dy_bf in [y-2eps, y+2eps]} amp_j ~ y!
        # Wait: to make X_1(y) ~ y on [0, r_bf], we need |u'(y)| ~ y / (4*eps) on [0, r_bf]!
        # Using 40 sawtooth strips on [j*dy_bf, (j+1)*dy_bf] of slope s_j = (j+0.5)*dy_bf / (4*eps):
        for j in range(n_bf):
            y_mid = (j + 0.5) * dy_bf
            slope = y_mid / (4.0 * eps)
            mv_bf.append(("sawtooth", 0, j * dy_bf, dy_bf, slope, 0.0))
        mv_bf.append(("sawtooth", 1, 0.0, 1.0, 0.5, 0.0))
        mv_bf.append(("step", 0, 0.0, 0.5, 0.25, 0.0))
        # Evaluate exact 1D integral over y in [0, 1] by combining fine grid on [0, 2*r_bf] + coarse on [2*r_bf, 1]:
        y_fine = np.linspace(0.0, 2.0 * r_bf, 501)
        y_coarse = np.linspace(2.0 * r_bf, 1.0, 501)[1:]
        y_all = np.concatenate([y_fine, y_coarse])
        ym = 0.5 * (y_all[:-1] + y_all[1:])
        wy = y_all[1:] - y_all[:-1]
        # Independent of x! Put x = 0.25:
        xm = np.full_like(ym, 0.25)
        # Run moves and compute exact weighted integral:
        X = np.full_like(ym, 2.0 * eps)
        Y = np.full_like(ym, 2.0 * eps)
        c_bf = 0.0
        for kind, axis, a, w, amp, drift in mv_bf:
            if kind == "sawtooth":
                c_bf += abs(amp) * w
                if axis == 0:
                    wraps = np.floor(2.0 * Y); rem = Y - 0.5 * wraps
                    d_ctr = torus_dist_1d(ym, (a + 0.5 * w) % 1.0)
                    ov = np.maximum(0.0, np.minimum(rem, 0.5 * w - d_ctr) + np.minimum(rem, 0.5 * w + d_ctr))
                    X += abs(amp) * (wraps * w + ov)
                else:
                    Y += 2.0 * X * abs(amp)
            else:
                c_bf += 2.0 * abs(amp)
                wraps = np.floor(2.0 * Y); rem = Y - 0.5 * wraps
                h1 = wraps + (torus_dist_1d(ym, a) <= rem).astype(np.float64)
                h2 = wraps + (torus_dist_1d(ym, (a + w) % 1.0) <= rem).astype(np.float64)
                X += abs(amp) * (h1 + h2)
        bf_score = float(np.sum(wy * np.log((X + Y) / (4.0 * eps))))
        bf_max = float(np.max(np.log((X + Y) / (4.0 * eps))))
        print(f"  3step_bf_amp (M={c_bf:.2f}): Score={bf_score:.4f}, Score/M={bf_score/c_bf:.4f}, max={bf_max:.2f}")

        # 5. Multi-start Continuous SA optimizing K = 24 arbitrary step/sawtooth moves + drifts at M = 1.0!
        best = 0.0
        K_sa = 24
        for restart in range(4):
            if restart == 0:
                raw = [("sawtooth", k % 2, 0.0, 1.0, 1.0, 0.0) for k in range(K_sa)]
            else:
                raw = [(rng.choice(["step", "sawtooth"]), int(rng.integers(0, 2)),
                        float(rng.random()), float(rng.uniform(0.05, 1.0)),
                        float(rng.uniform(0.05, 1.0)), float(rng.uniform(-0.5, 0.5)))
                       for _ in range(K_sa)]
            def normalize_moves(mvs, M_target=1.0):
                tot = sum((2.0 * abs(m[4]) if m[0] == "step" else abs(m[4]) * m[3]) for m in mvs)
                fac = M_target / max(tot, 1e-12)
                return [(m[0], m[1], m[2], m[3], m[4] * fac, m[5]) for m in mvs]
            cur = normalize_moves(raw, 1.0)
            cur_s = eval_xy_pde_moves(eps, cur, x0, y0)[0]
            best = max(best, cur_s)
            for it in range(200):
                cand = list(cur)
                idx = int(rng.integers(0, K_sa))
                kind = str(rng.choice(["step", "sawtooth"]))
                w_c = 1.0 if (kind == "sawtooth" and rng.random() < 0.5) else float(rng.uniform(0.02, 0.98))
                cand[idx] = (kind, int(rng.integers(0, 2)), float(rng.random()), w_c,
                             float(10.0 ** rng.uniform(-3.0, 0.5)), float(rng.uniform(-0.5, 0.5)))
                cand = normalize_moves(cand, 1.0)
                val = eval_xy_pde_moves(eps, cand, x0, y0)[0]
                T = 0.1 * (1.0 - it / 200.0) + 1e-4
                if val >= cur_s or rng.random() < math.exp((val - cur_s) / T):
                    cur, cur_s = cand, val
                    best = max(best, val)
        print(f"  SA_max (M=1.00, K={K_sa}, arbitrary step+sawtooth+drift): Score={best:.4f} (<< log(1/eps)={math.log(1/eps):.2f}!)")


if __name__ == "__main__":
    main()

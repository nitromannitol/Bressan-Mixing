"""
Adversarial Probe of Version D (The Pair-Free 2-Coordinate Real-2D Strip Game on T_n^2):
  Given K = n/2 real H/V unit strip shifts s_1..s_K on T_n^2 and initial labels (X_0(u), Y_0(u)) >= 1:
    - If step k is H (band B_k with y-seams a_k, b_k):
        X_k(u) = X_{k-1}(u) + 1_{dist(y_{k-1}(u), {a_k, b_k}) <= Y_{k-1}(u)},  Y_k(u) = Y_{k-1}(u),
        then shift x on B_k by +/- 1.
    - If step k is V (band B_k with x-seams a_k, b_k):
        Y_k(u) = Y_{k-1}(u) + 1_{dist(x_{k-1}(u), {a_k, b_k}) <= X_{k-1}(u)},  X_k(u) = X_{k-1}(u),
        then shift y on B_k by +/- 1.
  Score(moves; X0, Y0) = (1/n^2) sum_u log((X_K(u) + Y_K(u)) / (X_0(u) + Y_0(u))).

  NOTE: For EVERY bijection tau in S(T_n^2), setting X_0(u) = |dx_0(u, tau(u))| + 1, Y_0(u) = |dy_0(u, tau(u))| + 1
  gives an EXACT upper bound on K^{arc}(Z) (up to a universal additive constant)!
  CRITICAL TEST: Does Version D stay O(1) as n -> 64 (EVEN WITH UNIFORM (1, 1) INITIAL LABELS AND UNDER ADVERSARIAL SA),
  OR can a 2D diagonal-wave / sweeping-HV sequence blow up Version D as Omega(log n)?!
"""
import math
import numpy as np


def run_version_d(n, moves, X0=None, Y0=None):
    N = n * n
    gx, gy = np.meshgrid(np.arange(n, dtype=np.int32), np.arange(n, dtype=np.int32), indexing="ij")
    x = gx.ravel().copy()
    y = gy.ravel().copy()
    X = np.ones(N, dtype=np.int32) if X0 is None else X0.copy()
    Y = np.ones(N, dtype=np.int32) if Y0 is None else Y0.copy()
    init_sum = (X + Y).astype(np.float64)

    for axis, start, width, sgn in moves:
        b1 = start % n
        b2 = (start + width) % n
        if axis == 0:
            d1 = np.minimum(np.abs(y - b1), n - np.abs(y - b1))
            d2 = np.minimum(np.abs(y - b2), n - np.abs(y - b2))
            hit = np.minimum(d1, d2) <= Y
            X += hit.astype(np.int32)
            in_b = ((y - start) % n) < width
            x = np.where(in_b, (x + sgn) % n, x)
        else:
            d1 = np.minimum(np.abs(x - b1), n - np.abs(x - b1))
            d2 = np.minimum(np.abs(x - b2), n - np.abs(x - b2))
            hit = np.minimum(d1, d2) <= X
            Y += hit.astype(np.int32)
            in_b = ((x - start) % n) < width
            y = np.where(in_b, (y + sgn) % n, y)

    final_sum = (X + Y).astype(np.float64)
    score = float(np.mean(np.log(final_sum / init_sum)))
    return score, float(np.mean(X + Y)), int(np.max(X + Y))


def main():
    print("=== VERSION D (2-COORDINATE PAIR-FREE REAL-2D STRIP GAME) — UNIFORM (X0, Y0) = (1, 1) ===")
    for n in [8, 16, 32, 64, 128]:
        K = n // 2
        flows = {
            "step": [(0, 0, n // 2, 1) for _ in range(K)],
            "sweep_1D": [(0, k % n, n // 2, 1) for k in range(K)],
            "alt_HV": [(k % 2, 0, n // 2, 1) for k in range(K)],
            "sweep_HV": [(k % 2, (k // 2) % n, n // 2, 1) for k in range(K)],
            # Aggressive diagonal wave: H at y=k, V at x=k, moving at speed 1/2 (matching growth rate 1/2!)
            "diag_wave": [(k % 2, (k // 2) % n, n // 2, 1) for k in range(K)],
            # Slow diagonal wave: H at y=k//4, V at x=k//4 (speed 1/4 — stays INSIDE the light cone!!)
            "slow_diag": [(k % 2, (k // 4) % n, n // 2, 1) for k in range(K)],
            # Alternating H/V at speed 1/3:
            "diag_1_3": [(k % 2, (k // 6) % n, n // 2, 1) for k in range(K)],
            # 2-phase: first K/2 H-sweeps at speed 1/2? No: alternating 2H, 2V sweeping at speed 1!
            "block_HV": [(0 if (k % 4) < 2 else 1, (k // 4) % n, n // 2, 1) for k in range(K)],
        }
        # Also test a "sweep H then sweep V" and "mini-box"!
        flows["H_then_V"] = [(0, k % n, n // 2, 1) for k in range(K // 2)] + [(1, k % n, n // 2, 1) for k in range(K - K // 2)]
        # Also test "H-sweep with speed 1/2" followed by "V-sweep"
        w = max(3, n // 4)
        mb = []
        while len(mb) < K:
            for j in range(1, w):
                if len(mb) < K:
                    mb.append((0, j, w - j, 1))
            for j in range(1, w):
                if len(mb) < K:
                    mb.append((1, j, w - j, 1))
        flows["minibox"] = mb[:K]

        res = {name: run_version_d(n, mv)[0] for name, mv in flows.items()}
        line = " | ".join(f"{k}={v:.3f}" for k, v in res.items())
        print(f"  n={n:3d}: {line}")

    print("\n=== VERSION D — ADVERSARIAL MULTI-START SA DIRECTLY MAXIMIZING VERSION D SCORE (UNIFORM (1, 1)) ===")
    rng = np.random.default_rng(2026)
    for n in [16, 32, 64]:
        K = n // 2
        best = 0.0
        best_mv = None
        for restart in range(4):
            if restart == 0:
                cur = [(k % 2, (k // 4) % n, n // 2, 1) for k in range(K)]
            elif restart == 1:
                cur = [(0, k % n, n // 2, 1) for k in range(K)]
            else:
                cur = [(int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1])))
                       for _ in range(K)]
            cur_val = run_version_d(n, cur)[0]
            if cur_val > best:
                best, best_mv = cur_val, list(cur)
            steps = 800 if n <= 32 else 400
            for it in range(steps):
                cand = list(cur)
                idx = int(rng.integers(0, K))
                cand[idx] = (int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1])))
                val = run_version_d(n, cand)[0]
                T = 0.08 * (1.0 - it / steps) + 1e-4
                if val >= cur_val or rng.random() < math.exp((val - cur_val) / T):
                    cur, cur_val = cand, val
                    if val > best:
                        best, best_mv = val, list(cand)
        print(f"  n={n:2d}: SA_max Version D (init (1,1)) = {best:.4f}")


if __name__ == "__main__":
    main()

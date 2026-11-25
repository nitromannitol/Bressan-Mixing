"""
Adversarial test of the 1D-Shear Cooperative (X, Y)-PDE from ARBITRARY initial data (X_0, Y_0):
Part 1 (Discrete T_n^2 Version D, n = 8, 16, 32, 64; M = 1, 2):
  Jointly optimizes BOTH arbitrary initial fields (X_0(i,j), Y_0(i,j)) >= 1
  AND a sequence of K = M*n//2 1D H/V strip shifts (axis, start, width, shift in {-1, +1})
  to maximize Delta_Phi = mean(log((X_K + Y_K) / (X_0 + Y_0))).
  Tests explicit adversarial initial data:
    - uniform (1, 1)
    - butterfly_y: X_0 = 1, Y_0(i, j) = 1 + dist(j, 0)
    - diag_butterfly: X_0 = 1, Y_0(i, j) = 1 + dist(j, i)
    - cross_butterfly: X_0(i, j) = 1 + dist(i, 0), Y_0(i, j) = 1 + dist(j, 0)
    - checkerboard / alternating spikes: X_0, Y_0 in {1, n/2}
    - multi-scale log-grid: X_0 = 1, Y_0 = 2^{k} on blocks
    - joint SA over BOTH (X_0, Y_0) and moves!

Part 2 (Exact Continuous-Time 1D-Shear (X, Y)-PDE with EXACT/ADAPTIVE resolution down to 2*eps = 2e-6):
  Tests exact analytic/high-res cascades at eps = 1e-4, 1e-6, 1e-8 (no grid under-resolution!):
    - single step shear (exact analytic)
    - butterfly initial data Y_0 = |y| + 2*eps, X_0 = 2*eps + multi-step alternating H/V shears
    - cross-butterfly initial data X_0 = |x| + 2*eps, Y_0 = |y| + 2*eps + sweeping / alternating steps
    - multi-scale nested H/V strip cascades
"""
import math
import numpy as np


def run_version_d_init(n, moves, X0, Y0):
    X = X0.astype(np.float64).copy()
    Y = Y0.astype(np.float64).copy()
    idx = np.arange(n)
    init_phi = float(np.mean(np.log(X + Y)))
    for ax, a, w, sh in moves:
        b = (a + w) % n
        if ax == 0:
            # Horizontal shear: seams at rows a and b (between a-1, a and b-1, b)
            # Distance of row j to seam a: min((j - a)%n, (a - 1 - j)%n) + 1 <= Y
            # Wait: let's match probe_version_d.py convention exactly!
            # Let's use exact circle distance on Z_n: seam at a-0.5 hits j iff dist(j, a-0.5) <= Y - 0.5, i.e., min((j-a)%n, (a-1-j)%n) < Y
            d1 = np.minimum((idx - a) % n, (a - 1 - idx) % n)  # 0 at a and a-1
            d2 = np.minimum((idx - b) % n, (b - 1 - idx) % n)
            hit1 = (d1[None, :] < Y).astype(np.float64)
            hit2 = (d2[None, :] < Y).astype(np.float64)
            # Also handle Y >= n/2 wraps cleanly:
            wraps = np.floor(2.0 * Y / n)
            rem = Y - 0.5 * wraps * n
            hit1 = wraps + (d1[None, :] < rem).astype(np.float64)
            hit2 = wraps + (d2[None, :] < rem).astype(np.float64)
            X += abs(sh) * (hit1 + hit2)
            # Advect rows in [a, a+w) horizontally by sh
            rows = ((idx - a) % n) < w
            if np.any(rows):
                X[:, rows] = np.roll(X[:, rows], sh, axis=0)
                Y[:, rows] = np.roll(Y[:, rows], sh, axis=0)
        else:
            d1 = np.minimum((idx - a) % n, (a - 1 - idx) % n)
            d2 = np.minimum((idx - b) % n, (b - 1 - idx) % n)
            wraps = np.floor(2.0 * X / n)
            rem = X - 0.5 * wraps * n
            hit1 = wraps + (d1[:, None] < rem).astype(np.float64)
            hit2 = wraps + (d2[:, None] < rem).astype(np.float64)
            Y += abs(sh) * (hit1 + hit2)
            cols = ((idx - a) % n) < w
            if np.any(cols):
                X[cols, :] = np.roll(X[cols, :], sh, axis=1)
                Y[cols, :] = np.roll(Y[cols, :], sh, axis=1)
    end_phi = float(np.mean(np.log(X + Y)))
    return end_phi - init_phi, X, Y


def make_inits(n):
    i, j = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
    di = np.minimum(i, n - i).astype(np.float64)
    dj = np.minimum(j, n - j).astype(np.float64)
    dd = np.minimum((j - i) % n, (i - j) % n).astype(np.float64)
    ones = np.ones((n, n), dtype=np.float64)
    return {
        "uniform": (ones, ones),
        "bf_y": (ones, 1.0 + dj),
        "diag_bf": (ones, 1.0 + dd),
        "cross_bf": (1.0 + di, 1.0 + dj),
        "asym_cross": (1.0 + 0.5 * di, 1.0 + dj),
        "max_spike": (ones, np.where((j == 0), float(n // 2), 1.0)),
        "checker": (np.where((i + j) % 2 == 0, float(n // 2), 1.0),
                    np.where((i + j) % 2 == 1, float(n // 2), 1.0)),
        "log_bf_y": (ones, 1.0 + np.minimum(dj, float(n // 2))),
        "wide_bf": (ones, 1.0 + 2.0 * dj),
    }


def make_moves_list(n, M):
    K = (M * n) // 2
    res = {}
    res["stat_H0"] = [(0, 0, n // 2, 1) for _ in range(K)]
    res["stat_HV"] = [(k % 2, 0, n // 2, 1) for k in range(K)]
    res["sweep_H"] = [(0, (2 * k) % n, n // 2, 1) for k in range(K)]
    res["alt_sw"] = [(k % 2, ((k // 2) * 2) % n, n // 2, 1) for k in range(K)]
    res["diag_sw"] = [(0, k % n, n // 2, 1) for k in range(K)]
    # Half H at 0, half V at 0
    res["H0_then_V0"] = [(0, 0, n // 2, 1)] * (K // 2) + [(1, 0, n // 2, 1)] * (K - K // 2)
    # 1 step at 0, then V-sweep, then H at 0...
    res["osc_H0_Vsw"] = [((0, 0, n // 2, 1) if k % 2 == 0 else (1, k % n, n // 2, 1)) for k in range(K)]
    return res


def test_part1():
    print("=== PART 1: DISCRETE VERSION D DELTA_PHI FROM ARBITRARY (X0, Y0) (M = 1) ===")
    for n in [8, 16, 32, 64]:
        inits = make_inits(n)
        mvs = make_moves_list(n, 1)
        best_val = -1.0
        best_pair = ""
        row_str = []
        for iname, (X0, Y0) in inits.items():
            b = max((run_version_d_init(n, mv, X0, Y0)[0], mname) for mname, mv in mvs.items())
            if b[0] > best_val:
                best_val, best_pair = b[0], f"{iname}+{b[1]}"
            if iname in ("uniform", "bf_y", "diag_bf", "cross_bf", "wide_bf"):
                row_str.append(f"{iname}:{b[0]:.3f}({b[1]})")
        print(f"  n={n:2d}: best={best_val:.4f} ({best_pair}) | " + " | ".join(row_str))

    print("\n=== PART 1B: JOINT SA OVER BOTH ARBITRARY (X0, Y0) AND MOVES (M = 1, n = 8, 12, 16, 24) ===")
    rng = np.random.default_rng(12345)
    for n in [8, 12, 16, 24]:
        K = n // 2
        best_all = 0.0
        best_desc = ""
        for restart in range(4):
            if restart == 0:
                X0, Y0 = make_inits(n)["cross_bf"]
                mv = make_moves_list(n, 1)["stat_HV"]
            elif restart == 1:
                X0, Y0 = make_inits(n)["bf_y"]
                mv = make_moves_list(n, 1)["stat_H0"]
            elif restart == 2:
                X0, Y0 = make_inits(n)["diag_bf"]
                mv = make_moves_list(n, 1)["sweep_H"]
            else:
                X0 = np.exp(rng.uniform(0.0, math.log(n), size=(n, n)))
                Y0 = np.exp(rng.uniform(0.0, math.log(n), size=(n, n)))
                mv = [(int(rng.integers(0, 2)), int(rng.integers(0, n)),
                       int(rng.integers(1, n)), int(rng.choice([-1, 1]))) for _ in range(K)]
            X0 = X0.copy(); Y0 = Y0.copy(); mv = list(mv)
            cur = run_version_d_init(n, mv, X0, Y0)[0]
            if cur > best_all:
                best_all, best_desc = cur, f"r{restart}"
            iters = 1200 if n <= 16 else 700
            for it in range(iters):
                T = 0.15 * (1.0 - it / iters) + 1e-4
                r = rng.random()
                if r < 0.45:
                    # mutate a move
                    cand_mv = list(mv)
                    idx = int(rng.integers(0, K))
                    cand_mv[idx] = (int(rng.integers(0, 2)), int(rng.integers(0, n)),
                                    int(rng.integers(1, n)), int(rng.choice([-1, 1])))
                    val = run_version_d_init(n, cand_mv, X0, Y0)[0]
                    if val >= cur or rng.random() < math.exp((val - cur) / T):
                        mv, cur = cand_mv, val
                        if val > best_all:
                            best_all, best_desc = val, f"r{restart}@{it}"
                elif r < 0.75:
                    # mutate a row or col or block of X0/Y0
                    cand_X = X0.copy(); cand_Y = Y0.copy()
                    arr = cand_X if rng.random() < 0.5 else cand_Y
                    mode = int(rng.integers(0, 3))
                    fac = float(np.exp(rng.uniform(-1.5, 1.5)))
                    if mode == 0:
                        row = int(rng.integers(0, n))
                        arr[:, row] = np.clip(arr[:, row] * fac, 1.0, float(n))
                    elif mode == 1:
                        col = int(rng.integers(0, n))
                        arr[col, :] = np.clip(arr[col, :] * fac, 1.0, float(n))
                    else:
                        ci, cj = int(rng.integers(0, n)), int(rng.integers(0, n))
                        arr[ci, cj] = float(np.clip(arr[ci, cj] * fac, 1.0, float(n)))
                    val = run_version_d_init(n, mv, cand_X, cand_Y)[0]
                    if val >= cur or rng.random() < math.exp((val - cur) / T):
                        X0, Y0, cur = cand_X, cand_Y, val
                        if val > best_all:
                            best_all, best_desc = val, f"r{restart}@{it}"
                else:
                    # mutate parametric butterfly X0, Y0!
                    cand_X = X0.copy(); cand_Y = Y0.copy()
                    arr = cand_X if rng.random() < 0.5 else cand_Y
                    i_idx, j_idx = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
                    sh = int(rng.integers(0, n))
                    alpha = float(10.0 ** rng.uniform(-1.0, 1.0))
                    if rng.random() < 0.5:
                        d = np.minimum((j_idx - sh) % n, (sh - j_idx) % n)
                    else:
                        d = np.minimum((i_idx - sh) % n, (sh - i_idx) % n)
                    arr[:] = np.clip(1.0 + alpha * d, 1.0, float(n))
                    val = run_version_d_init(n, mv, cand_X, cand_Y)[0]
                    if val >= cur or rng.random() < math.exp((val - cur) / T):
                        X0, Y0, cur = cand_X, cand_Y, val
                        if val > best_all:
                            best_all, best_desc = val, f"r{restart}@{it}"
        print(f"  n={n:2d} (log(n)={math.log(n):.3f}): Joint_SA_max Delta_Phi = {best_all:.4f} ({best_desc})")


def test_part2():
    print("\n=== PART 2: EXACT CONTINUOUS-TIME CROSS-BUTTERFLY ATTACK (eps = 1e-4, 1e-6, 1e-8) ===")
    # Test cross-butterfly X0(x, y) = c*|x| + 2*eps, Y0(x, y) = c*|y| + 2*eps under alternating H at y=0 and V at x=0!
    # Wait: what if we alternate K tiny steps at y=0 and x=0 of amplitude a = 1/(4*K) (total cost M = 1)?
    # On |x| <= 1/2, |y| <= 1/2, notice that AT EVERY STEP:
    #   - Every point with |y| <= Y gets X += a; since Y_0 = |y| (or c*|y| with c >= 1), ALL points get X += a!
    #   - Every point with |x| <= X gets Y += a; since X_0 = |x| (or c*|x| with c >= 1), ALL points get Y += a!
    # Wait: what if X_0 = 2*eps + 0.01*|x|, Y_0 = 2*eps + |y|?
    # Let's check exact quadrature on log-spaced 2D grid resolving [0, 0.5]^2 down to 1e-9!
    for eps in [1e-4, 1e-6, 1e-8]:
        edges = np.concatenate([[0.0], np.geomspace(eps * 0.1, 0.5, 160)])
        mids = 0.5 * (edges[:-1] + edges[1:])
        w = edges[1:] - edges[:-1]
        X_g, Y_g = np.meshgrid(mids, mids, indexing="ij")
        W_g = np.outer(w, w) * 4.0  # symmetry across 4 quadrants of [-0.5, 0.5]^2!

        # Test A: X0 = 2*eps, Y0 = |y| + 2*eps; single H step at y=0 of amp 0.5 (M=1)
        X0 = np.full_like(X_g, 2.0 * eps)
        Y0 = Y_g + 2.0 * eps
        # Hit y=0 with amp 0.5 (all points have |y| <= Y0, so X -> X0 + 0.5!)
        dA = float(np.sum(W_g * np.log((X0 + 0.5 + Y0) / (X0 + Y0))))

        # Test B: Cross-butterfly X0 = |x| + 2*eps, Y0 = |y| + 2*eps; K=200 alt steps at y=0, x=0 (total M=1)
        X = X_g + 2.0 * eps
        Y = Y_g + 2.0 * eps
        phi0 = float(np.sum(W_g * np.log(X + Y)))
        K = 200
        amp = 1.0 / (2.0 * K)  # wait: 1 step has 2 seams (at 0 and 0.5), cost = 2*amp; K steps total cost 2*K*amp = 1
        for k in range(K):
            if k % 2 == 0:
                X += amp * ((Y_g <= Y).astype(np.float64) + ((0.5 - Y_g) <= Y).astype(np.float64))
            else:
                Y += amp * ((X_g <= X).astype(np.float64) + ((0.5 - X_g) <= X).astype(np.float64))
        dB = float(np.sum(W_g * np.log(X + Y))) - phi0

        # Test C: EXTREME c*y butterfly (Y0 = 10*|y| + 2*eps) + X0 = 2*eps + amp=0.5 at y=0!
        X0c = np.full_like(X_g, 2.0 * eps)
        Y0c = 10.0 * Y_g + 2.0 * eps
        dC = float(np.sum(W_g * np.log((X0c + 0.5 + Y0c) / (X0c + Y0c))))

        # Test D: TINY c*y butterfly (Y0 = 1.001*|y| + 2*eps), K=1000 alternating H at y=0 and V at x=0,
        # WITH advection?! Wait: without advection first, then WITH shear shift!
        X = np.full_like(X_g, 2.0 * eps)
        Y = 1.001 * Y_g + 2.0 * eps
        phi0d = float(np.sum(W_g * np.log(X + Y)))
        # Wait: after H at y=0 of amp a1, X becomes a1 everywhere; THEN V sawtooth of slope M2 makes Y += 2*M2*a1!
        # Let's check optimal split M1 + M2 = 1:
        best_D = 0.0
        for M1 in [0.01, 0.1, 0.3, 0.5, 0.8]:
            M2 = 1.0 - M1
            X_d = X + (M1 / 2.0) * (Y_g <= Y)
            Y_d = Y + 2.0 * M2 * X_d
            val_D = float(np.sum(W_g * np.log((X_d + Y_d) / (X + Y))))
            best_D = max(best_D, val_D)
        print(f"  eps={eps:.0e}: bf_y+H0={dA:.4f} | cross_bf+alt200={dB:.4f} | 10*bf_y+H0={dC:.4f} | bf_y+H0+Vsaw={best_D:.4f}")


if __name__ == "__main__":
    test_part1()
    test_part2()

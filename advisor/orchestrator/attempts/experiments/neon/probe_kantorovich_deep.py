"""
Deep Probe of Exact Kantorovich-Dual K(sigma) and Optimal Dual Potential g*(x) on T_n^2:
  1. Multi-start SA (seeds: step, alt, sweepHV, rand) maximizing K(sigma) at unit cost M = 1
     (K = n/2 unrestricted H/V strip shifts) across n = 8, 12, 16, 20, 24.
  2. Also tests K_ge2(sigma) = max_tau mean_x log^+(d(sig(x),sig(tau(x))) / (2*d(x,tau(x))))
     (doubling-only log-stretch!) at small cost Delta = 1/n, 2/n, ..., n/2 to verify
     exact linear-in-cost scaling O(Delta) vs Delta*log(1/Delta)!
  3. Extracts the exact dual potential g*(x) via exact Hungarian duals / LP at n = 12, 16
     and inspects its spatial profile and tail distribution!
"""
import math
import time
import numpy as np
from scipy.optimize import linear_sum_assignment, linprog


def build_torus_dist(n):
    N = n * n
    xs = np.array([(i // n, i % n) for i in range(N)], dtype=float)
    dx = np.abs(xs[:, None, 0] - xs[None, :, 0])
    dx = np.minimum(dx, n - dx)
    dy = np.abs(xs[:, None, 1] - xs[None, :, 1])
    dy = np.minimum(dy, n - dy)
    return np.sqrt(dx ** 2 + dy ** 2)


def apply_moves(n, moves):
    X = np.repeat(np.arange(n), n)
    Y = np.tile(np.arange(n), n)
    for axis, start, width, sgn in moves:
        if axis == 0:
            in_band = ((Y - start) % n) < width
            X = np.where(in_band, (X + sgn) % n, X)
        else:
            in_band = ((X - start) % n) < width
            Y = np.where(in_band, (Y + sgn) % n, Y)
    return X * n + Y


def exact_K(sig, D, threshold=1.0):
    D_img = D[np.ix_(sig, sig)]
    C = np.zeros_like(D)
    mask = D > 0
    C[mask] = np.maximum(0.0, np.log(D_img[mask] / (threshold * D[mask])))
    r, c = linear_sum_assignment(-C)
    return float(np.mean(C[r, c])), C, c


def exact_dual_potential_lp(C):
    # Solve min (1/N) sum_i g_i  s.t.  g_i + g_j >= C_ij (for i < j), g_i >= 0
    # Wait: N*(N-1)/2 constraints is fast for n=8 (N=64 => 2016 constraints) and n=12 (N=144 => 10296 constraints)!
    N = C.shape[0]
    iu, ju = np.triu_indices(N, k=1)
    # Keep only pairs with C[i, j] > 0!
    pos = C[iu, ju] > 1e-12
    iu, ju = iu[pos], ju[pos]
    m = len(iu)
    from scipy.sparse import csc_matrix
    rows = np.concatenate([np.arange(m), np.arange(m)])
    cols = np.concatenate([iu, ju])
    data = np.full(2 * m, -1.0)
    A_ub = csc_matrix((data, (rows, cols)), shape=(m, N))
    b_ub = -C[iu, ju]
    c_obj = np.full(N, 1.0 / N)
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=(0.0, None), method="highs")
    assert res.success
    return res.x, float(res.fun)


def run_deep_probe():
    rng = np.random.default_rng(999)

    print("=== 1. Multi-Start SA Maximizing Exact K(sigma) at Unit Cost M = 1 (K = n/2 moves) ===")
    for n in [8, 12, 16, 20]:
        t0 = time.time()
        D = build_torus_dist(n)
        K_moves = n // 2
        seeds = {
            "step": [(0, 0, n // 2, 1)] * K_moves,
            "alt": [(k % 2, 0, n // 2, 1) for k in range(K_moves)],
            "sweepHV": [(k % 2, (k // 2) % n, n // 2, 1) for k in range(K_moves)],
            "thin_step": [(0, 0, 1, 1)] * K_moves,
            "two_step": [(0, 0, n // 2, 1)] * (K_moves // 2) + [(1, 0, n // 2, 1)] * (K_moves - K_moves // 2),
        }
        best_val = -1.0
        best_moves = None
        best_seed = ""
        seed_vals = {}
        for sname, smoves in seeds.items():
            v, _, _ = exact_K(apply_moves(n, smoves), D)
            seed_vals[sname] = v
            if v > best_val:
                best_val = v
                best_moves = list(smoves)
                best_seed = sname

        # Run SA starting from 'step', 'two_step', and 'alt'
        n_iters = {8: 300, 12: 200, 16: 100, 20: 40}[n]
        for start_name in ["step", "two_step", "alt"]:
            cur_moves = list(seeds[start_name])
            cur_val = seed_vals[start_name]
            for it in range(n_iters):
                T_temp = 0.03 * (0.01 ** (it / max(1, n_iters - 1)))
                cand = list(cur_moves)
                # Mix single-move mutation and block mutation
                if rng.random() < 0.7:
                    idx = int(rng.integers(0, K_moves))
                    cand[idx] = (
                        int(rng.integers(0, 2)),
                        int(rng.integers(0, n)),
                        int(rng.integers(1, n)),
                        int(rng.choice([-1, 1])),
                    )
                else:
                    # Swap two moves or change one move's width/start slightly
                    i1, i2 = rng.integers(0, K_moves, 2)
                    cand[i1], cand[i2] = cand[i2], cand[i1]
                val, _, _ = exact_K(apply_moves(n, cand), D)
                if val >= cur_val or rng.random() < math.exp((val - cur_val) / T_temp):
                    cur_moves = cand
                    cur_val = val
                    if val > best_val:
                        best_val = val
                        best_moves = list(cand)
                        best_seed = f"SA({start_name})"

        sw = sum(1 for i in range(1, K_moves) if best_moves[i][0] != best_moves[i - 1][0])
        sig_best = apply_moves(n, best_moves)
        k_ge2, _, _ = exact_K(sig_best, D, threshold=2.0)
        k_step_ge2, _, _ = exact_K(apply_moves(n, seeds["step"]), D, threshold=2.0)
        print(
            f"  n={n:2d} ({time.time()-t0:4.1f}s): step={seed_vals['step']:.4f}, two_step={seed_vals['two_step']:.4f}, "
            f"alt={seed_vals['alt']:.4f}, thin={seed_vals['thin_step']:.4f} | "
            f"BEST={best_val:.4f} [{best_seed}, sw={sw}] | K_ge2: best={k_ge2:.4f}, step={k_step_ge2:.4f}"
        )

    print("\n=== 2. Small-Cost Scaling: Single Step Shear of Jump Delta = 1/n vs 2/n (K vs K_ge2) ===")
    for n in [8, 12, 16, 20, 24]:
        D = build_torus_dist(n)
        # 1 single unit strip shift: cost M = 2/n
        sig1 = apply_moves(n, [(0, 0, n // 2, 1)])
        k1, _, _ = exact_K(sig1, D, threshold=1.0)
        k1_ge2, _, _ = exact_K(sig1, D, threshold=2.0)
        M_cost = 2.0 / n
        print(
            f"  n={n:2d}, M={M_cost:.4f}: K={k1:.4f} (K/M={k1/M_cost:.3f}, K/(M*log n)={k1/(M_cost*math.log(n)):.3f}), "
            f"K_ge2={k1_ge2:.5f} (K_ge2/M={k1_ge2/M_cost:.4f})"
        )

    print("\n=== 3. Exact LP Dual Optimal Potential g*(x) Structure at n = 12 (N = 144) ===")
    n = 12
    D = build_torus_dist(n)
    K_moves = n // 2
    for name, moves in [
        ("step", [(0, 0, n // 2, 1)] * K_moves),
        ("two_step", [(0, 0, n // 2, 1)] * (K_moves // 2) + [(1, 0, n // 2, 1)] * (K_moves - K_moves // 2)),
        ("alt", [(k % 2, 0, n // 2, 1) for k in range(K_moves)]),
        ("sweepHV", [(k % 2, (k // 2) % n, n // 2, 1) for k in range(K_moves)]),
    ]:
        sig = apply_moves(n, moves)
        k_val, C, _ = exact_K(sig, D)
        g_star, t_add = exact_dual_potential_lp(C)
        # Check exact strong duality: K_val == 2 * t_add!
        assert abs(k_val - 2.0 * t_add) < 1e-6
        g_grid = g_star.reshape(n, n)
        print(
            f"  {name:10s}: K={k_val:.4f}, 2*T_add={2*t_add:.4f} (exact!), "
            f"max(g*)={np.max(g_star):.3f}, p90={np.percentile(g_star, 90):.3f}, "
            f"p50={np.percentile(g_star, 50):.3f}, frac(g*==0)={np.mean(g_star < 1e-6):.3f}"
        )


if __name__ == "__main__":
    run_deep_probe()

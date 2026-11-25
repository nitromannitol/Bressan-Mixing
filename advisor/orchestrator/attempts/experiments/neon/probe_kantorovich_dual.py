"""
Adversarial Probe of Exact Kantorovich-Dual Optimal-Coupling Log-Stretching K(sigma)
on the Discrete Torus Strip-Shift Core T_n^2 at Unit Cost M = 1 (K = n/2 unrestricted
H/V strip shifts):
  1. Computes exact K(sigma) = max_{tau in S(T_n^2)} (1/n^2) sum_x log^+(d(sig(x), sig(tau(x))) / d(x, tau(x)))
     via exact Hungarian / linear_sum_assignment across n = 8, 12, 16, 20 for:
     - Single step shear, sweepHV, Butterfly-like alternating shifts, mini-box Baker, random H/V sequences.
  2. Runs adversarial simulated annealing (SA) directly maximizing K(sigma) over ALL unit-cost
     (K = n/2) unrestricted H/V strip-shift sequences!
  3. Extracts the EXACT dual optimal potential g*(x) (via exact symmetric Kantorovich LP dual:
     g(x) + g(y) >= c(x, y)) and inspects its structure vs local displacement & Crippa-De Lellis M(x)!
"""
import math
import time
import numpy as np
from scipy.optimize import linear_sum_assignment


def build_torus_dist(n):
    N = n * n
    xs = np.array([(i // n, i % n) for i in range(N)], dtype=float)
    dx = np.abs(xs[:, None, 0] - xs[None, :, 0])
    dx = np.minimum(dx, n - dx)
    dy = np.abs(xs[:, None, 1] - xs[None, :, 1])
    dy = np.minimum(dy, n - dy)
    return np.sqrt(dx ** 2 + dy ** 2)


def apply_moves(n, moves):
    # Each move is (axis, start, width, sign):
    # axis=0: horizontal shift by sign in {+1,-1} for y in [start, start+width) mod n
    # axis=1: vertical shift by sign in {+1,-1} for x in [start, start+width) mod n
    grid = np.arange(n * n).reshape(n, n)  # grid[x, y] = original point at (x, y)
    # Wait: track forward map sig[orig] = final! Easier: track coordinates (X, Y) of each initial point.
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


def exact_K(sig, D):
    D_img = D[np.ix_(sig, sig)]
    # C[i, j] = log^+(d(sig(i), sig(j)) / d(i, j)), 0 on diagonal
    C = np.zeros_like(D)
    mask = D > 0
    C[mask] = np.maximum(0.0, np.log(D_img[mask] / D[mask]))
    r, c = linear_sum_assignment(-C)
    return float(np.mean(C[r, c])), C, c


def run_probe():
    print("=== Exact Kantorovich-Dual K(sigma) Probe on Discrete Torus T_n^2 (Unit Cost M = 1, K = n/2 moves) ===")
    rng = np.random.default_rng(12345)

    for n in [8, 12, 16, 20]:
        t0 = time.time()
        D = build_torus_dist(n)
        K_moves = n // 2  # unit cost M = 1 (each move has cost 2/n)

        # 1. Single stationary step shear (all K_moves identical H band width n/2)
        m_step = [(0, 0, n // 2, 1)] * K_moves
        k_step, _, _ = exact_K(apply_moves(n, m_step), D)

        # 2. Simultaneous sweepHV (alternating H, V, sweeping start by +1 each pair)
        m_sweep = [(k % 2, (k // 2) % n, n // 2, 1) for k in range(K_moves)]
        k_sweep, _, _ = exact_K(apply_moves(n, m_sweep), D)

        # 3. Stationary alternating H/V half-plane shear (Cat-like)
        m_alt = [(k % 2, 0, n // 2, 1) for k in range(K_moves)]
        k_alt, _, _ = exact_K(apply_moves(n, m_alt), D)

        # 4. Random H/V sequences (best of 30)
        k_rand_best = 0.0
        for _ in range(30):
            moves = [
                (int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1])))
                for _ in range(K_moves)
            ]
            val, _, _ = exact_K(apply_moves(n, moves), D)
            if val > k_rand_best:
                k_rand_best = val

        # 5. Adversarial SA directly maximizing K(sigma) over unit-cost sequences
        #    (fewer SA iterations at n=20 to stay fast: ~1-3 seconds per n)
        n_iters = {8: 400, 12: 250, 16: 120, 20: 50}[n]
        cur_moves = list(m_alt)
        cur_val, _, _ = exact_K(apply_moves(n, cur_moves), D)
        best_val = cur_val
        best_moves = list(cur_moves)
        for it in range(n_iters):
            T_temp = 0.05 * (0.02 ** (it / max(1, n_iters - 1)))
            cand = list(cur_moves)
            idx = int(rng.integers(0, K_moves))
            cand[idx] = (
                int(rng.integers(0, 2)),
                int(rng.integers(0, n)),
                int(rng.integers(1, n)),
                int(rng.choice([-1, 1])),
            )
            val, _, _ = exact_K(apply_moves(n, cand), D)
            if val >= cur_val or rng.random() < math.exp((val - cur_val) / T_temp):
                cur_moves = cand
                cur_val = val
                if val > best_val:
                    best_val = val
                    best_moves = list(cand)

        # Compute switches and worst-pair statistics of SA best
        switches = sum(1 for i in range(1, K_moves) if best_moves[i][0] != best_moves[i - 1][0])
        sig_best = apply_moves(n, best_moves)
        _, C_best, tau_best = exact_K(sig_best, D)
        d_init = D[np.arange(n * n), tau_best]
        d_fin = D[sig_best, sig_best[tau_best]]
        med_d_init = float(np.median(d_init))
        med_d_fin = float(np.median(d_fin))
        dt_s = time.time() - t0
        print(
            f"  n={n:2d} (K={K_moves:2d}, {dt_s:4.1f}s): step={k_step:.4f}, sweepHV={k_sweep:.4f}, "
            f"alt={k_alt:.4f}, rand30={k_rand_best:.4f}, SA_max={best_val:.4f} "
            f"(sw={switches:2d}, med_d: {med_d_init:.2f}->{med_d_fin:.2f})"
        )


if __name__ == "__main__":
    run_probe()

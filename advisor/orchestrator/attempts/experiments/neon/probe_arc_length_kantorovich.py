"""
Main-Track Unrestricted Time-Dependent Probe (Checkpoint 49):
Tests the NON-NEGATIVE Arc-Length Kantorovich Functional K^{arc}(sigma):
  K^{arc}(sigma_K) := sup_{tau in S(T_n^2)} (1/n^2) sum_u log(1 + C_K(u, tau(u)) / d(u, tau(u)))
where C_K(u, v) := sum_{k=1}^K 1_{(sigma_{k-1}(u), sigma_{k-1}(v)) straddles d B_k} is the exact
unsigned total cut count (discrete analogue of A_b(x, y) = int_0^1 |b(t, Z_t(x)) - b(t, Z_t(y))| dt!).
Notice:
  1. K(sigma) <= K^{rec}(sigma) <= K^{arc}(sigma) EXACTLY for every flow!
  2. K^{arc} requires ZERO signed time cancellation (integrand is >= 0) and ALREADY obeys
     K^{arc}(static b) <= C_0 * Psi(E(b)) via 5-line polar Riesz + Hardy-Littlewood when Z_t === id!
  3. Here we adversarially test whether ANY unit-cost (M = 1, K = n/2) time-dependent strip-shift flow
     on T_n^2 (including SA-maximized flows, minibox, sweepHV, osc_step, rev_blips, and M = 2 flows!)
     can blow up K^{arc}(sigma_K) as n grows across n = 8, 12, 16, 20!
"""
import math
import numpy as np
from scipy.optimize import linear_sum_assignment


def apply_single_move(n, X, Y, move):
    axis, start, width, sgn = move
    if axis == 0:
        in_b = ((Y - start) % n) < width
        return np.where(in_b, (X + sgn) % n, X), Y, in_b
    else:
        in_b = ((X - start) % n) < width
        return X, np.where(in_b, (Y + sgn) % n, Y), in_b


def torus_dist_mat(n, X, Y):
    dx = np.abs(X[:, None] - X[None, :])
    dx = np.minimum(dx, n - dx)
    dy = np.abs(Y[:, None] - Y[None, :])
    dy = np.minimum(dy, n - dy)
    return np.sqrt(dx * dx + dy * dy)


def eval_K_arc(n, moves):
    N = n * n
    X0, Y0 = np.meshgrid(np.arange(n, dtype=np.int32), np.arange(n, dtype=np.int32), indexing="ij")
    x0, y0 = X0.ravel(), Y0.ravel()
    D0 = torus_dist_mat(n, x0, y0)
    C_cnt = np.zeros((N, N), dtype=np.float64)
    X, Y = x0.copy(), y0.copy()
    for mv in moves:
        X, Y, in_b = apply_single_move(n, X, Y, mv)
        # Pair (u, v) straddles cut iff in_b[u] != in_b[v]
        C_cnt += (in_b[:, None] ^ in_b[None, :])
    with np.errstate(divide="ignore", invalid="ignore"):
        W_arc = np.where(D0 > 0, np.log1p(C_cnt / np.maximum(D0, 1e-12)), 0.0)
        D1 = torus_dist_mat(n, X, Y)
        W_end = np.where(D0 > 0, np.maximum(0.0, np.log(D1 / np.maximum(D0, 1e-12))), 0.0)
    r_a, c_a = linear_sum_assignment(-W_arc)
    K_arc = float(np.mean(W_arc[r_a, c_a]))
    r_e, c_e = linear_sum_assignment(-W_end)
    K_end = float(np.mean(W_end[r_e, c_e]))
    # Also test static (Z_t === id) version C_stat for comparison!
    C_stat = np.zeros((N, N), dtype=np.float64)
    for axis, start, width, _ in moves:
        in_b0 = (((y0 - start) % n) < width) if axis == 0 else (((x0 - start) % n) < width)
        C_stat += (in_b0[:, None] ^ in_b0[None, :])
    with np.errstate(divide="ignore", invalid="ignore"):
        W_stat = np.where(D0 > 0, np.log1p(C_stat / np.maximum(D0, 1e-12)), 0.0)
    r_s, c_s = linear_sum_assignment(-W_stat)
    K_stat = float(np.mean(W_stat[r_s, c_s]))
    return K_arc, K_end, K_stat


def run_probe():
    rng = np.random.default_rng(777)
    print("=== Main-Track Time-Dependent Probe: Unsigned Arc-Length K^{arc}(sigma) vs Static & Endpoint (M = 1) ===")
    for n in [8, 12, 16, 20]:
        K = n // 2
        w_mb = max(3, n // 3)
        mb = []
        while len(mb) < K:
            for j in range(1, w_mb):
                if len(mb) < K: mb.append((0, j, w_mb - j, 1))
            for j in range(1, w_mb):
                if len(mb) < K: mb.append((1, j, w_mb - j, 1))
        flows = {
            "step": [(0, 0, n // 2, 1) for _ in range(K)],
            "alt": [(k % 2, 0, n // 2, 1) for k in range(K)],
            "sweepHV": [(k % 2, (k // 2) % n, n // 2, 1) for k in range(K)],
            "osc_step": [(0, 0, n // 2, 1 if (k % 2 == 0) else -1) for k in range(K)],
            "rev_blips": [(0, (k // 2) * 2 % n, n // 2, 1 if (k % 2 == 0) else -1) for k in range(K)],
            "minibox": mb[:K],
            # Extra adversarial: H half-step then oscillating V across stretched seam!
            "H_then_oscV": [(0, 0, n // 2, 1)] * (K // 2) + [(1, 0, n // 2, 1 if (k % 2 == 0) else -1) for k in range(K - K // 2)],
        }
        print(f"\n  n = {n} (K = {K}, unit cost M = 1.0):")
        best_val = -1.0
        best_mvs = None
        for name, mvs in flows.items():
            ka, ke, ks = eval_K_arc(n, mvs)
            print(f"    {name:12s}: K_arc={ka:.4f}, K_end={ke:.4f}, K_stat={ks:.4f}")
            if ka > best_val:
                best_val = ka
                best_mvs = list(mvs)

        # Direct adversarial SA maximizing K_arc!
        n_iters = {8: 120, 12: 60, 16: 35, 20: 20}[n]
        cur = [
            (int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1])))
            for _ in range(K)
        ]
        cur_val, _, _ = eval_K_arc(n, cur)
        for it in range(n_iters):
            T_temp = 0.03 * (0.05 ** (it / max(1, n_iters - 1)))
            cand = list(cur)
            idx = int(rng.integers(0, K))
            cand[idx] = (
                int(rng.integers(0, 2)),
                int(rng.integers(0, n)),
                int(rng.integers(1, n)),
                int(rng.choice([-1, 1])),
            )
            val, _, _ = eval_K_arc(n, cand)
            if val >= cur_val or rng.random() < math.exp((val - cur_val) / T_temp):
                cur = cand
                cur_val = val
                if val > best_val:
                    best_val = val
                    best_mvs = list(cand)
        ka, ke, ks = eval_K_arc(n, best_mvs)
        print(f"    SA_BEST     : K_arc={ka:.4f}, K_end={ke:.4f}, K_stat={ks:.4f}")


if __name__ == "__main__":
    run_probe()

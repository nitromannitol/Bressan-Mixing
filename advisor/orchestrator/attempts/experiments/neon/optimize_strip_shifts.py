"""
Adversarial optimization of unrestricted rapid-switching strip-shift sequences on T_n^2
at FIXED UNIT COST M = 1 (K = n/2 elementary moves, up to n/2 H<->V switches — targeting
the exact R >> M corridor left open by Theorem AM.1!).

Tests n = 16, 32, 64, 128 on BOTH:
  (A) S_eps(sigma_K) starting from id (unit-cost mixing / distortion);
  (B) S_eps(X o sigma_K) - S_eps(X) with X = Cat^m (testing whether rapid H/V switching
      at unit cost M = 1 can beat O(1) composition jump!).
Also tests structured rapid-switching candidates (checkerboard vortex sweeps, diagonal
staircase shears, nested alternating multi-scale boxes, and Obstruction 49(b)'s
O(sqrt(log n)) 2-path breaker applied to the TRUE bijection!).
"""
import math
import numpy as np


def apply_move(px, py, orient, a, b, sgn, n):
    """Apply inverse of strip shift (orient=0: H shift rows [a,b) by sgn; orient=1: V shift cols [a,b) by sgn).
    Note: px, py store current coordinates of sampled points under sigma_K^{-1}."""
    if orient == 0:
        if a < b:
            mask = (py >= a) & (py < b)
        else:
            mask = (py >= a) | (py < b)
        px = (px - sgn * mask) % n
    else:
        if a < b:
            mask = (px >= a) & (px < b)
        else:
            mask = (px >= a) | (px < b)
        py = (py - sgn * mask) % n
    return px, py


def tor_dist_n(x1, y1, x2, y2, n):
    dx = np.minimum(np.abs(x1 - x2), n - np.abs(x1 - x2))
    dy = np.minimum(np.abs(y1 - y2), n - np.abs(y1 - y2))
    return np.sqrt(dx * dx + dy * dy)


def sample_pairs_n(rng, n, N_samp):
    """Sample pairs (u, w) on T_n^2 from p(u, w) proportional to 1 / (d(u, w)^2 + 1)."""
    u1 = rng.integers(0, n, N_samp)
    u2 = rng.integers(0, n, N_samp)
    # Continuous polar sampling on [0, n/2] then round to nonzero/general integer offset
    U = rng.uniform(0.0, 1.0, N_samp)
    th = rng.uniform(0.0, 2.0 * math.pi, N_samp)
    r = np.sqrt((1.0 + (0.5 * n) ** 2) ** U - 1.0)
    dx = np.round(r * np.cos(th)).astype(int)
    dy = np.round(r * np.sin(th)).astype(int)
    w1 = (u1 + dx) % n
    w2 = (u2 + dy) % n
    d0 = tor_dist_n(u1, u2, w1, w2, n)
    return u1, u2, w1, w2, d0


def eval_seq(moves, u1, u2, w1, w2, d0, n):
    x1, y1 = u1.copy(), u2.copy()
    x2, y2 = w1.copy(), w2.copy()
    # Apply in reverse order for sigma_K^{-1} = S_1^{-1} o ... o S_K^{-1}
    for orient, a, b, sgn in reversed(moves):
        x1, y1 = apply_move(x1, y1, orient, a, b, sgn, n)
        x2, y2 = apply_move(x2, y2, orient, a, b, sgn, n)
    d1 = tor_dist_n(x1, y1, x2, y2, n)
    return float(np.mean(np.log((d1 + 1.0) / (d0 + 1.0))))


def eval_avg_adj_log(moves, n):
    """Exact average over ALL n^2 pixels of log_2(max(d(sig(u), sig(u+e1)), d(sig(u), sig(u+e2)))) for sigma_K^{-1}."""
    g = np.arange(n)
    X, Y = np.meshgrid(g, g, indexing="ij")
    px, py = X.copy(), Y.copy()
    for orient, a, b, sgn in reversed(moves):
        px, py = apply_move(px, py, orient, a, b, sgn, n)
    dH = tor_dist_n(px, py, np.roll(px, -1, axis=0), np.roll(py, -1, axis=0), n)
    dV = tor_dist_n(px, py, np.roll(px, -1, axis=1), np.roll(py, -1, axis=1), n)
    return float(np.mean(np.log2(np.maximum(dH, dV))))


def main():
    rng = np.random.default_rng(42)
    print("=== 1. Structured Rapid-Switching Candidates at Unit Cost M = 1 (K = n/2 moves) ===")
    for n in [16, 32, 64, 128]:
        K = n // 2
        u1, u2, w1, w2, d0 = sample_pairs_n(rng, n, 40000)

        # Candidate 1: Pure alternating 1-row/1-col rapid-switching staircase (K/2 H + K/2 V, width n/2, sweeping!)
        c1 = []
        for k in range(K):
            orient = k % 2
            a = (k // 2) % n
            b = (a + n // 2) % n
            c1.append((orient, a, b, 1))
        s1, a1 = eval_seq(c1, u1, u2, w1, w2, d0, n), eval_avg_adj_log(c1, n)

        # Candidate 2: Nested Cat-map on an m x m sub-square (m ~ n / (4*log2 n)), p = log2 m iterations
        p = max(1, int(round(math.log2(n))))
        m = max(2, n // (4 * p))
        c2 = []
        for _ in range(p):
            for j in range(1, m):
                c2.append((0, j, m, 1))
            for i in range(1, m):
                c2.append((1, i, m, 1))
        c2 = c2[:K]
        s2, a2 = eval_seq(c2, u1, u2, w1, w2, d0, n), eval_avg_adj_log(c2, n)

        # Candidate 3: Obstruction 49(b)'s O(sqrt(log n)) 2-path breaker (trapped loops + smear) at budget K = n/2
        # Place k_b disjoint 4x4 +-1 loops + shifts up to K moves
        c3 = []
        w_sp = max(2, int(round(math.sqrt(2 * math.log2(n)))))
        for j in range(0, n, 2 * w_sp):
            if len(c3) >= K:
                break
            c3.append((1, (j + 1) % n, (j + w_sp + 1) % n, 1))
        while len(c3) < K:
            j = len(c3) % (n // 2)
            c3.append((0, (2 * j + 1) % n, (2 * j + 2) % n, 1))
        s3, a3 = eval_seq(c3, u1, u2, w1, w2, d0, n), eval_avg_adj_log(c3, n)

        # Candidate 4: Random rapid-switching wide bands (expected R ~ K/2 switches!)
        c4 = [(int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(0, n)), int(rng.choice([-1, 1])))
              for _ in range(K)]
        c4 = [(o, a, (a + max(1, (b - a) % n)) % n, sg) for o, a, b, sg in c4]
        s4, a4 = eval_seq(c4, u1, u2, w1, w2, d0, n), eval_avg_adj_log(c4, n)

        # Candidate 5: Multi-scale dyadic alternating sweeps (width n/2, n/4, n/8, ... interleaved!)
        c5 = []
        for k in range(K):
            orient = k % 2
            w_dy = max(1, n // (2 << (k % int(math.log2(n)))))
            a = ((k * 7) % n)
            b = (a + w_dy) % n
            c5.append((orient, a, b, 1 if (k % 4 < 2) else -1))
        s5, a5 = eval_seq(c5, u1, u2, w1, w2, d0, n), eval_avg_adj_log(c5, n)

        print(f"  n={n:3d} (K={K:2d}, log2 n={math.log2(n):.1f}): "
              f"sweepHV=({s1:.3f},{a1:.3f}) subCat=({s2:.3f},{a2:.3f}) obs49b=({s3:.3f},{a3:.3f}) "
              f"rand=({s4:.3f},{a4:.3f}) dyadic=({s5:.3f},{a5:.3f})")

    print("\n=== 2. Greedy / Simulated-Annealing Adversarial Search at Unit Cost M = 1 (K = n/2 moves) ===")
    for n in [16, 32, 64]:
        K = n // 2
        u1, u2, w1, w2, d0 = sample_pairs_n(rng, n, 12000)
        # Initialize with alternating sweep
        moves = [(k % 2, (k // 2) % n, ((k // 2) + n // 2) % n, 1) for k in range(K)]
        cur = eval_seq(moves, u1, u2, w1, w2, d0, n)
        best = cur
        best_moves = list(moves)
        # 400 hill-climb + SA proposals mutating 1 move (orient, a, b, sgn)
        for step in range(400):
            idx = int(rng.integers(0, K))
            old = moves[idx]
            o_new = int(rng.integers(0, 2))
            a_new = int(rng.integers(0, n))
            w_new = int(rng.integers(1, n))
            b_new = (a_new + w_new) % n
            sg_new = int(rng.choice([-1, 1]))
            moves[idx] = (o_new, a_new, b_new, sg_new)
            val = eval_seq(moves, u1, u2, w1, w2, d0, n)
            temp = 0.02 * (1.0 - step / 400.0) + 1e-4
            if val >= cur or rng.uniform() < math.exp((val - cur) / temp):
                cur = val
                if val > best:
                    best = val
                    best_moves = list(moves)
            else:
                moves[idx] = old
        # Re-evaluate best_moves on a fresh 50,000-sample test set (zero overfitting!) + exact adj log2
        u1t, u2t, w1t, w2t, d0t = sample_pairs_n(rng, n, 50000)
        best_true = eval_seq(best_moves, u1t, u2t, w1t, w2t, d0t, n)
        adj_true = eval_avg_adj_log(best_moves, n)
        switches = sum(1 for i in range(1, K) if best_moves[i][0] != best_moves[i - 1][0])
        # Also test composition jump S_eps(Cat^2 o sigma_K) - S_eps(Cat^2)
        def cat2_inv(a, b):
            for _ in range(2):
                an = (a - b) % n
                bn = (-a + 2 * b) % n
                a, b = an, bn
            return a, b
        cu1, cu2 = cat2_inv(u1t, u2t)
        cw1, cw2 = cat2_inv(w1t, w2t)
        s_cat2 = float(np.mean(np.log((tor_dist_n(cu1, cu2, cw1, cw2, n) + 1.0) / (d0t + 1.0))))
        # Apply best_moves^{-1} to (cu1, cu2), (cw1, cw2)
        x1, y1, x2, y2 = cu1.copy(), cu2.copy(), cw1.copy(), cw2.copy()
        for orient, a, b, sgn in reversed(best_moves):
            x1, y1 = apply_move(x1, y1, orient, a, b, sgn, n)
            x2, y2 = apply_move(x2, y2, orient, a, b, sgn, n)
        s_cat2_sig = float(np.mean(np.log((tor_dist_n(x1, y1, x2, y2, n) + 1.0) / (d0t + 1.0))))
        print(f"  SA n={n:2d} (K={K:2d}, switches={switches:2d}): S_eps={best_true:.4f}, "
              f"avg_adj_log2={adj_true:.4f}, Cat^2_comp_jump={s_cat2_sig - s_cat2:.4f}")


if __name__ == "__main__":
    main()

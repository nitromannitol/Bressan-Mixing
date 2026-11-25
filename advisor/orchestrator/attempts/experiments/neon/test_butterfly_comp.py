"""
Direct test of whether rapid-switching unit-cost strip shifts sigma_K (K = n/2 moves, M = 1)
applied to an EXACT 45-degree Butterfly V-valley X_B on T_n^2 (n = 32, 64, 128) can make
S_eps(X_B o sigma_K) - S_eps(X_B) grow with log n, or whether multi-step cancellation keeps it O(1).
"""
import math
import numpy as np


def build_45deg_butterfly_inv(n):
    """Exact bijection X_B^{-1} on T_n^2 placing a 45-degree Butterfly V-valley of height H = n//4
    along row y = 0: for k = 0..H-1, (x + k, k) and (x, n - 1 - k) map to adjacent vertical
    neighbors (x, 2*k) and (x, 2*k + 1) (so d(X_B(x, 2k), X_B(x, 2k+1)) = sqrt(k^2 + (2k+1)^2)
    while d_pre = 1, OR in reverse: X_B maps (x, 2k) -> (x+k, k) and (x, 2k+1) -> (x, n-1-k)!).
    Here we build the exact bijection X_B (forward) on T_n^2!"""
    H = n // 4
    # Map y -> (dx(y), y_new(y)) bijectively on Z_n
    dx = np.zeros(n, dtype=int)
    y_new = np.zeros(n, dtype=int)
    used = np.zeros(n, dtype=bool)
    for k in range(H):
        # 2k -> row k shifted by +k
        y_new[2 * k] = k
        dx[2 * k] = k
        used[k] = True
        # 2k+1 -> row (n - 1 - k) shifted by 0
        y_new[2 * k + 1] = n - 1 - k
        dx[2 * k + 1] = 0
        used[n - 1 - k] = True
    rem_src = [y for y in range(2 * H, n)]
    rem_dst = [y for y in range(n) if not used[y]]
    for ys, yd in zip(rem_src, rem_dst):
        y_new[ys] = yd
        dx[ys] = 0
    # Build inverse tables: given (u1, u2), find (x1, x2) = X_B^{-1}(u1, u2)
    y_inv = np.zeros(n, dtype=int)
    dx_inv = np.zeros(n, dtype=int)
    for y in range(n):
        y_inv[y_new[y]] = y
        dx_inv[y_new[y]] = dx[y]

    def X_inv(u1, u2):
        return (u1 - dx_inv[u2]) % n, y_inv[u2]

    return X_inv


def apply_move(px, py, orient, a, b, sgn, n):
    if orient == 0:
        mask = ((py >= a) & (py < b)) if a < b else ((py >= a) | (py < b))
        return (px - sgn * mask) % n, py
    else:
        mask = ((px >= a) & (px < b)) if a < b else ((px >= a) | (px < b))
        return px, (py - sgn * mask) % n


def tor_dist_n(x1, y1, x2, y2, n):
    dx = np.minimum(np.abs(x1 - x2), n - np.abs(x1 - x2))
    dy = np.minimum(np.abs(y1 - y2), n - np.abs(y1 - y2))
    return np.sqrt(dx * dx + dy * dy)


def main():
    rng = np.random.default_rng(99)
    print("=== Testing S_eps(X_B o sigma_K) - S_eps(X_B) on EXACT 45-deg Butterfly V-Valley ===")
    for n in [32, 64, 128]:
        X_inv = build_45deg_butterfly_inv(n)
        # Sample (u, w) from K_eps kernel on T_n^2 (u, w are in TARGET space of X_B)
        N_s = 60000
        u1 = rng.integers(0, n, N_s)
        u2 = rng.integers(0, n, N_s)
        U = rng.uniform(0.0, 1.0, N_s)
        th = rng.uniform(0.0, 2.0 * math.pi, N_s)
        r = np.sqrt((1.0 + (0.5 * n) ** 2) ** U - 1.0)
        w1 = (u1 + np.round(r * np.cos(th)).astype(int)) % n
        w2 = (u2 + np.round(r * np.sin(th)).astype(int)) % n
        # Preimages x = X_B^{-1}(u), y = X_B^{-1}(w)
        # Wait: in S_eps(X o Z) - S_eps(X), X is the Butterfly mapping x -> X(x) so that
        # pairs (x, y) across y_2 = 0 have SMALL d(X(x), X(y))!
        # In build_45deg_butterfly_inv, X_B maps (x, 2k) and (x, 2k+1) (close!) to (x+k, k) and (x, n-1-k) (45-deg V-valley!).
        # So to put X(x), X(y) CLOSE when (x, y) form a 45-deg V-valley across x_2 = 0, use X := X_B^{-1}!
        # Then X^{-1} = X_B maps close (u, w) (u=(x,2k), w=(x,2k+1)) to 45-deg V-valley ((x+k, k), (x, n-1-k))!
        H = n // 4
        # Forward X_B(u1, u2):
        dx_f = np.zeros(n, dtype=int)
        yn_f = np.zeros(n, dtype=int)
        used = np.zeros(n, dtype=bool)
        for k in range(H):
            yn_f[2 * k] = k; dx_f[2 * k] = k; used[k] = True
            yn_f[2 * k + 1] = n - 1 - k; dx_f[2 * k + 1] = 0; used[n - 1 - k] = True
        rem_dst = [y for y in range(n) if not used[y]]
        for ys, yd in zip(range(2 * H, n), rem_dst):
            yn_f[ys] = yd; dx_f[ys] = 0

        x1, y1 = (u1 + dx_f[u2]) % n, yn_f[u2]
        x2, y2 = (w1 + dx_f[w2]) % n, yn_f[w2]
        d_xy = tor_dist_n(x1, y1, x2, y2, n)

        def eval_jump(moves):
            a1, b1, a2, b2 = x1.copy(), y1.copy(), x2.copy(), y2.copy()
            for orient, a, b, sgn in reversed(moves):
                a1, b1 = apply_move(a1, b1, orient, a, b, sgn, n)
                a2, b2 = apply_move(a2, b2, orient, a, b, sgn, n)
            d_new = tor_dist_n(a1, b1, a2, b2, n)
            return float(np.mean(np.log((d_new + 1.0) / (d_xy + 1.0))))

        # 1. Single tiny move S_1 at seam y = 0 (rows [0, n/2) right by +1 vs -1, cost = 2/n)
        j_plus = eval_jump([(0, 0, n // 2, 1)])
        j_minus = eval_jump([(0, 0, n // 2, -1)])
        # 2. Macroscopic shift S_{n/2} (K = n/2 moves at seam y = 0, cost = 1.0)
        j_macro = eval_jump([(0, 0, n // 2, 1)] * (n // 2))
        # 3. SA optimizing K = n/2 unrestricted moves directly on eval_jump!
        K = n // 2
        moves = [(0, 0, n // 2, 1)] * K
        cur = j_macro
        best = cur
        best_m = list(moves)
        # Fast subsample for SA
        sub = slice(0, 10000)
        def eval_sub(mvs):
            a1, b1, a2, b2 = x1[sub].copy(), y1[sub].copy(), x2[sub].copy(), y2[sub].copy()
            for orient, a, b, sgn in reversed(mvs):
                a1, b1 = apply_move(a1, b1, orient, a, b, sgn, n)
                a2, b2 = apply_move(a2, b2, orient, a, b, sgn, n)
            d_new = tor_dist_n(a1, b1, a2, b2, n)
            return float(np.mean(np.log((d_new + 1.0) / (d_xy[sub] + 1.0))))
        cur = eval_sub(moves)
        best = cur
        for step in range(250):
            idx = int(rng.integers(0, K))
            old = moves[idx]
            o_n = int(rng.integers(0, 2))
            a_n = int(rng.integers(0, n))
            b_n = (a_n + int(rng.integers(1, n))) % n
            sg_n = int(rng.choice([-1, 1]))
            moves[idx] = (o_n, a_n, b_n, sg_n)
            v = eval_sub(moves)
            if v >= cur or rng.uniform() < math.exp((v - cur) / 0.01):
                cur = v
                if v > best:
                    best = v
                    best_m = list(moves)
            else:
                moves[idx] = old
        j_sa = eval_jump(best_m)
        print(f"  n={n:3d} (log n={math.log(n):.2f}): 1-move jump(+1)={j_plus:.5f} (n*jump={n*j_plus:.3f}), "
              f"1-move(-1)={j_minus:.5f}, macro(M=1)={j_macro:.4f}, SA_opt(M=1)={j_sa:.4f}")


if __name__ == "__main__":
    main()

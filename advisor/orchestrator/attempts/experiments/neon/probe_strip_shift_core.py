"""
Probing the exact combinatorial core of Bressan's conjecture on T_n^2:
  1. Per-step jump profile Delta_k S along unit-cost SA (K = n/2 unrestricted H/V strip shifts)
     applied to the exact 45-deg Butterfly V-valley X_B (n = 32, 64, 128):
     Does rapid H<->V switching ever sustain Omega((log n)/n) jumps beyond the first few steps,
     or does Delta_k S decay like O(log(n/k)/n) across ALL k?
  2. Direct SA optimization of Phi_edge(sigma_K) = avg log2(edge length) AND worst-case
     1-step / K-step distortion at unit cost M = 1 (K = n/2) for n = 16, 32, 64.
  3. Direct SA optimization of H^{-1} mixing norm of E_0 = {0 <= y < n/2} at sub-logarithmic
     and logarithmic budgets K (comparing unrestricted rapid H/V switching vs Tent-Cat / Cat).
"""
import math
import numpy as np


def apply_move(px, py, orient, a, b, sgn, n):
    if orient == 0:
        mask = ((py >= a) & (py < b)) if a < b else ((py >= a) | (py < b))
        return (px - sgn * mask) % n, py
    else:
        mask = ((px >= a) & (px < b)) if a < b else ((px >= a) | (px < b))
        return px, (py - sgn * mask) % n


def apply_move_grid(grid, orient, a, b, sgn, n):
    """Forward strip shift on an n x n image grid (axis 0 = x, axis 1 = y)."""
    out = grid.copy()
    if orient == 0:
        idx = np.arange(n)
        mask = ((idx >= a) & (idx < b)) if a < b else ((idx >= a) | (idx < b))
        ys = np.where(mask)[0]
        out[:, ys] = np.roll(out[:, ys], sgn, axis=0)
    else:
        idx = np.arange(n)
        mask = ((idx >= a) & (idx < b)) if a < b else ((idx >= a) | (idx < b))
        xs = np.where(mask)[0]
        out[xs, :] = np.roll(out[xs, :], sgn, axis=1)
    return out


def tor_dist_n(x1, y1, x2, y2, n):
    dx = np.minimum(np.abs(x1 - x2), n - np.abs(x1 - x2))
    dy = np.minimum(np.abs(y1 - y2), n - np.abs(y1 - y2))
    return np.sqrt(dx * dx + dy * dy)


def probe_1_butterfly_step_profile():
    print("=== Probe 1: Per-Step Jump Profile on 45-deg Butterfly X_B under Unrestricted Unit-Cost SA ===")
    rng = np.random.default_rng(123)
    for n in [32, 64, 128]:
        H = n // 4
        dx_f = np.zeros(n, dtype=int)
        yn_f = np.zeros(n, dtype=int)
        used = np.zeros(n, dtype=bool)
        for k in range(H):
            yn_f[2 * k] = k; dx_f[2 * k] = k; used[k] = True
            yn_f[2 * k + 1] = n - 1 - k; dx_f[2 * k + 1] = 0; used[n - 1 - k] = True
        rem_dst = [y for y in range(n) if not used[y]]
        for ys, yd in zip(range(2 * H, n), rem_dst):
            yn_f[ys] = yd; dx_f[ys] = 0

        N_s = 40000
        u1 = rng.integers(0, n, N_s)
        u2 = rng.integers(0, n, N_s)
        U = rng.uniform(0.0, 1.0, N_s)
        th = rng.uniform(0.0, 2.0 * math.pi, N_s)
        r = np.sqrt((1.0 + (0.5 * n) ** 2) ** U - 1.0)
        w1 = (u1 + np.round(r * np.cos(th)).astype(int)) % n
        w2 = (u2 + np.round(r * np.sin(th)).astype(int)) % n
        x1, y1 = (u1 + dx_f[u2]) % n, yn_f[u2]
        x2, y2 = (w1 + dx_f[w2]) % n, yn_f[w2]
        d_xy = tor_dist_n(x1, y1, x2, y2, n)

        # Greedy step-by-step adversary: at EVERY step k = 1..K, pick the BEST single H or V move
        # out of 60 random + seam-targeted candidates to maximize S(X_B o S_k o ... o S_1)!
        # Note: applying S_k on the right means S_k^{-1} acts FIRST on (x, y) if we append at front,
        # OR applying S_k on the left of sigma_{k-1} means S_k^{-1} acts LAST on (a1, b1)!
        # Let's do greedy LEFT composition on sigma_K^{-1} (which is greedy RIGHT composition on X_B o sigma_K,
        # i.e., building Z_t forward in time by picking the optimal next tiny flow step at every time t!).
        K = n // 2
        a1, b1, a2, b2 = x1.copy(), y1.copy(), x2.copy(), y2.copy()
        sub = slice(0, 12000)
        d_cur = d_xy.copy()
        jumps = []
        orients = []
        for k in range(K):
            best_j = -1e9
            best_mv = None
            # Candidate pool: seam-0 H moves, random H & V moves
            cands = [(0, 0, n // 2, 1), (0, 0, n // 2, -1), (0, 0, n // 4, 1), (1, 0, n // 2, 1)]
            for _ in range(36):
                o = int(rng.integers(0, 2))
                a = int(rng.integers(0, n))
                b = (a + int(rng.integers(1, n))) % n
                sg = int(rng.choice([-1, 1]))
                cands.append((o, a, b, sg))
            s_prev = float(np.mean(np.log((d_cur[sub] + 1.0) / (d_xy[sub] + 1.0))))
            for mv in cands:
                na1, nb1 = apply_move(a1[sub], b1[sub], *mv, n)
                na2, nb2 = apply_move(a2[sub], b2[sub], *mv, n)
                dn = tor_dist_n(na1, nb1, na2, nb2, n)
                val = float(np.mean(np.log((dn + 1.0) / (d_xy[sub] + 1.0))))
                if val - s_prev > best_j:
                    best_j = val - s_prev
                    best_mv = mv
            a1, b1 = apply_move(a1, b1, *best_mv, n)
            a2, b2 = apply_move(a2, b2, *best_mv, n)
            d_new = tor_dist_n(a1, b1, a2, b2, n)
            true_j = float(np.mean(np.log((d_new + 1.0) / (d_cur + 1.0))))
            d_cur = d_new
            jumps.append(true_j)
            orients.append(best_mv[0])
        tot = sum(jumps)
        q1 = sum(jumps[:K // 4])
        q2 = sum(jumps[K // 4:K // 2])
        q3 = sum(jumps[K // 2:3 * K // 4])
        q4 = sum(jumps[3 * K // 4:])
        sw = sum(1 for i in range(1, K) if orients[i] != orients[i - 1])
        print(f"  n={n:3d} (K={K:2d}): total={tot:.4f}, switches={sw:2d}, "
              f"n*j[0]={n*jumps[0]:.3f}, n*j[1]={n*jumps[1]:.3f}, n*j[K//4]={n*jumps[K//4]:.3f}, n*j[-1]={n*jumps[-1]:.3f} | "
              f"quarters=({q1:.3f}, {q2:.3f}, {q3:.3f}, {q4:.3f})")


def probe_2_phi_edge_and_star0():
    print("\n=== Probe 2: Optimizing Phi_edge = avg log2(edge len) at Unit Cost M = 1 (K = n/2) ===")
    rng = np.random.default_rng(77)
    for n in [16, 32, 64]:
        K = n // 2
        g = np.arange(n)
        X, Y = np.meshgrid(g, g, indexing="ij")

        def eval_phi_edge(moves):
            px, py = X.copy(), Y.copy()
            for o, a, b, sg in reversed(moves):
                px, py = apply_move(px, py, o, a, b, sg, n)
            dH = tor_dist_n(px, py, np.roll(px, -1, axis=0), np.roll(py, -1, axis=0), n)
            dV = tor_dist_n(px, py, np.roll(px, -1, axis=1), np.roll(py, -1, axis=1), n)
            return float(0.5 * (np.mean(np.log2(dH)) + np.mean(np.log2(dV))))

        # Start from alternating checkerboard / rapid switch
        moves = [(k % 2, (2 * k) % n, (2 * k + n // 2) % n, 1) for k in range(K)]
        cur = eval_phi_edge(moves)
        best = cur
        best_m = list(moves)
        steps = 600 if n <= 32 else 300
        for st in range(steps):
            idx = int(rng.integers(0, K))
            old = moves[idx]
            o = int(rng.integers(0, 2))
            a = int(rng.integers(0, n))
            b = (a + int(rng.integers(1, n))) % n
            sg = int(rng.choice([-1, 1]))
            moves[idx] = (o, a, b, sg)
            v = eval_phi_edge(moves)
            temp = 0.03 * (1.0 - st / steps) + 1e-4
            if v >= cur or rng.uniform() < math.exp((v - cur) / temp):
                cur = v
                if v > best:
                    best = v
                    best_m = list(moves)
            else:
                moves[idx] = old
        sw = sum(1 for i in range(1, K) if best_m[i][0] != best_m[i - 1][0])
        # Also evaluate max over single-pixel neighborhoods (log2 of max of 4 neighbors)
        px, py = X.copy(), Y.copy()
        for o, a, b, sg in reversed(best_m):
            px, py = apply_move(px, py, o, a, b, sg, n)
        d1 = tor_dist_n(px, py, np.roll(px, -1, axis=0), np.roll(py, -1, axis=0), n)
        d2 = tor_dist_n(px, py, np.roll(px, 1, axis=0), np.roll(py, 1, axis=0), n)
        d3 = tor_dist_n(px, py, np.roll(px, -1, axis=1), np.roll(py, -1, axis=1), n)
        d4 = tor_dist_n(px, py, np.roll(px, 1, axis=1), np.roll(py, 1, axis=1), n)
        avg_max = float(np.mean(np.log2(np.maximum(np.maximum(d1, d2), np.maximum(d3, d4)))))
        frac_gt2 = float(np.mean(np.maximum(d1, d3) > 2.0))
        frac_gt4 = float(np.mean(np.maximum(d1, d3) > 4.0))
        print(f"  n={n:2d} (K={K:2d}, log2 n={math.log2(n):.1f}): best Phi_edge={best:.4f}, "
              f"avg_max4_log2={avg_max:.4f}, P(d>2)={frac_gt2:.3f}, P(d>4)={frac_gt4:.3f}, switches={sw}")


def probe_3_direct_mixing_Hminus1():
    print("\n=== Probe 3: Direct H^{-1} Mixing Norm of E_0 = {0 <= y < n/2} — Unrestricted SA vs Arnold's Cat ===")
    rng = np.random.default_rng(2026)
    for n in [16, 32]:
        E0 = np.zeros((n, n), dtype=float)
        E0[:, :n // 2] = 1.0
        E0_c = E0 - 0.5
        k = np.fft.fftfreq(n, d=1.0 / n)
        K1, K2 = np.meshgrid(k, k, indexing="ij")
        lam = 4.0 * np.sin(math.pi * K1 / n) ** 2 + 4.0 * np.sin(math.pi * K2 / n) ** 2
        inv_lam = np.where(lam > 0, 1.0 / lam, 0.0)

        def h_minus1(img):
            fh = np.fft.fft2(img)
            return math.sqrt(float(np.sum((np.abs(fh) ** 2) * inv_lam)) / (n ** 4))

        h0 = h_minus1(E0_c)

        # Reference: p iterations of Arnold's Cat (each Cat step = 2 linear shears = ~n moves each?
        # Wait: linear shear (x + y, y) has TV = 2 (periodic sawtooth), i.e. n unit strip shifts!
        # Let's build exact linear shear H(x,y)=(x+y, y) in n-1 moves: shift rows [j, n) by +1 for j=1..n-1!)
        cat_img = E0_c.copy()
        cat_vals = []
        for p in range(1, 5):
            # H: (x + y, y) -> shift row y by y (cost = n - 1 moves)
            for j in range(1, n):
                cat_img = apply_move_grid(cat_img, 0, j, n, 1, n)
            # V: (x, y + x) -> cost = n - 1 moves
            for i in range(1, n):
                cat_img = apply_move_grid(cat_img, 1, i, n, 1, n)
            cat_vals.append((2 * p * (n - 1), h_minus1(cat_img)))
        print(f"  n={n:2d}: initial H^-1 = {h0:.5f}; Cat reference (K, H^-1) = "
              + ", ".join(f"({K_c}, {hv:.5f})" for K_c, hv in cat_vals))

        # Now run SA for budgets K = n, 2*n, 3*n with COMPLETELY UNRESTRICTED moves!
        for mult in [1, 2, 3]:
            K = mult * n
            # Initialize with random moves
            moves = [(int(rng.integers(0, 2)), int(rng.integers(0, n)),
                      (int(rng.integers(0, n)) + 1) % n, int(rng.choice([-1, 1]))) for _ in range(K)]
            moves = [(o, a, (a + max(1, (b - a) % n)) % n, sg) for o, a, b, sg in moves]

            def eval_mix(mvs):
                img = E0_c.copy()
                for mv in mvs:
                    img = apply_move_grid(img, *mv, n)
                return h_minus1(img)

            cur = eval_mix(moves)
            best = cur
            best_m = list(moves)
            steps = 700 if n == 16 else 400
            for st in range(steps):
                idx = int(rng.integers(0, K))
                old = moves[idx]
                o = int(rng.integers(0, 2))
                a = int(rng.integers(0, n))
                b = (a + int(rng.integers(1, n))) % n
                sg = int(rng.choice([-1, 1]))
                moves[idx] = (o, a, b, sg)
                v = eval_mix(moves)
                temp = 0.005 * (1.0 - st / steps) + 1e-5
                if v <= cur or rng.uniform() < math.exp((cur - v) / temp):
                    cur = v
                    if v < best:
                        best = v
                        best_m = list(moves)
                else:
                    moves[idx] = old
            sw = sum(1 for i in range(1, K) if best_m[i][0] != best_m[i - 1][0])
            print(f"    SA budget K={K:3d} (M={2*K/n:.1f}): best H^-1 = {best:.5f} (ratio to h0 = {best/h0:.4f}, switches={sw})")


if __name__ == "__main__":
    probe_1_butterfly_step_profile()
    probe_2_phi_edge_and_star0()
    probe_3_direct_mixing_Hminus1()

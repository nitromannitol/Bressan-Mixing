import heapq
import time
import numpy as np


# ============================================================
# PART 1: EXACT DIJKSTRA BELLMAN VALUE FUNCTION ON T_4^2
# ============================================================
def run_exact_bellman_t4():
    print("=" * 72)
    print("PART 1: EXACT BELLMAN VALUE FUNCTION V(E) ON T_4^2 (ALL 12,870 SETS)")
    print("=" * 72)
    n = 4
    N = n * n  # 16 pixels, bit index idx = y*4 + x

    # Precompute all nontrivial 1-pixel row shifts H_Y (+1 or -1) and col shifts V_X (+1 or -1)
    # Note: shifting Y by +1 is equivalent (up to global shift) to shifting Y^c by -1,
    # so we include BOTH +1 and -1 shifts (and global shifts cost 0!).
    def bdry_1d(mask):
        cnt = 0
        for i in range(n):
            b0 = (mask >> i) & 1
            b1 = (mask >> ((i + 1) % n)) & 1
            if b0 != b1:
                cnt += 1
        return cnt

    # Build elementary move lookup tables on 16-bit states
    # Each move is (cost_int, name, perm_tuple) where cost_real = cost_int / n
    moves = []
    # Global shifts cost 0: (x+1, y), (x-1, y), (x, y+1), (x, y-1)
    for dx, dy, name in [(1, 0, "G+x"), (-1, 0, "G-x"), (0, 1, "G+y"), (0, -1, "G-y")]:
        perm = [0] * N
        for y in range(n):
            for x in range(n):
                nx = (x + dx) % n
                ny = (y + dy) % n
                perm[ny * n + nx] = y * n + x  # new bit at (nx,ny) comes from (x,y)
        moves.append((0, name, perm))

    # Row shifts H_Y (+1 and -1)
    for mask in range(1, (1 << n) - 1):
        c = bdry_1d(mask)
        for sgn, sname in [(1, "+"), (-1, "-")]:
            perm = [0] * N
            for y in range(n):
                dx = sgn if ((mask >> y) & 1) else 0
                for x in range(n):
                    nx = (x + dx) % n
                    perm[y * n + nx] = y * n + x
            moves.append((c, f"H{sname}({mask:04b})", perm))

    # Col shifts V_X (+1 and -1)
    for mask in range(1, (1 << n) - 1):
        c = bdry_1d(mask)
        for sgn, sname in [(1, "+"), (-1, "-")]:
            perm = [0] * N
            for x in range(n):
                dy = sgn if ((mask >> x) & 1) else 0
                for y in range(n):
                    ny = (y + dy) % n
                    perm[ny * n + x] = y * n + x
            moves.append((c, f"V{sname}({mask:04b})", perm))

    def apply_move(state, perm):
        out = 0
        for dst in range(N):
            if (state >> perm[dst]) & 1:
                out |= (1 << dst)
        return out

    # Initial state E_0 = {0 <= y < 2}
    E0 = 0
    for y in range(2):
        for x in range(n):
            E0 |= (1 << (y * n + x))

    # Checkerboard state
    E_chk = 0
    for y in range(n):
        for x in range(n):
            if (x + y) % 2 == 0:
                E_chk |= (1 << (y * n + x))

    # 2x2 blocks checkerboard
    E_2x2 = 0
    for y in range(n):
        for x in range(n):
            if ((x // 2) + (y // 2)) % 2 == 0:
                E_2x2 |= (1 << (y * n + x))

    # Vertical stripes of width 1
    E_v1 = 0
    for y in range(n):
        for x in range(n):
            if x % 2 == 0:
                E_v1 |= (1 << (y * n + x))

    # Horizontal stripes of width 1
    E_h1 = 0
    for y in range(n):
        for x in range(n):
            if y % 2 == 0:
                E_h1 |= (1 << (y * n + x))

    # Diagonal stripes (x+y)%4 < 2
    E_diag = 0
    for y in range(n):
        for x in range(n):
            if (x + y) % 4 < 2:
                E_diag |= (1 << (y * n + x))

    t0 = time.time()
    dist = {E0: 0}
    parent = {E0: (None, None)}
    pq = [(0, E0)]

    while pq:
        d, u = heapq.heappop(pq)
        if d > dist[u]:
            continue
        for c, name, perm in moves:
            v = apply_move(u, perm)
            nd = d + c
            if v not in dist or nd < dist[v]:
                dist[v] = nd
                parent[v] = (u, name)
                heapq.heappush(pq, (nd, v))

    elapsed = time.time() - t0
    print(f"Reached {len(dist)} / 12870 half-area states in {elapsed:.2f}s")
    max_d = max(dist.values())
    print(f"Max Bellman cost V(E) on T_4^2: {max_d}/{n} = {max_d/n:.4f}")

    # Distribution of costs
    hist = {}
    for s, d in dist.items():
        hist[d] = hist.get(d, 0) + 1
    print("Cost histogram (cost_real: count):",
          {round(k / n, 3): v for k, v in sorted(hist.items())})

    def show_path(target, label):
        d = dist[target]
        path = []
        cur = target
        while parent[cur][0] is not None:
            p, nm = parent[cur]
            if not nm.startswith("G"):
                path.append(nm)
            cur = p
        path.reverse()
        print(f"  {label:14s}: V = {d}/{n} = {d/n:.4f} | steps ({len(path)}): {' -> '.join(path)}")

    show_path(E_h1, "Horiz-1px")
    show_path(E_v1, "Vert-1px")
    show_path(E_2x2, "Blocks-2x2")
    show_path(E_diag, "Diag-width2")
    show_path(E_chk, "Checkerboard")

    # Find ALL states that are 2x2-disk mixed (every 2x2 square has 1, 2, or 3 black pixels;
    # and strictly balanced: every 2x2 square has exactly 2 black pixels)
    def min_max_2x2(s):
        mn, mx = 4, 0
        for y in range(n):
            for x in range(n):
                cnt = 0
                for dy in range(2):
                    for dx in range(2):
                        ny = (y + dy) % n
                        nx = (x + dx) % n
                        cnt += (s >> (ny * n + nx)) & 1
                if cnt < mn:
                    mn = cnt
                if cnt > mx:
                    mx = cnt
        return mn, mx

    mixed_13 = [s for s in dist if min_max_2x2(s)[0] >= 1 and min_max_2x2(s)[1] <= 3]
    mixed_22 = [s for s in dist if min_max_2x2(s) == (2, 2)]
    print(f"\n2x2-mixed states (count in [1,3]): {len(mixed_13)}, "
          f"min V = {min(dist[s] for s in mixed_13)/n:.4f}, "
          f"max V = {max(dist[s] for s in mixed_13)/n:.4f}")
    best_13 = min(mixed_13, key=lambda s: dist[s])
    show_path(best_13, "Cheapest [1,3]")

    print(f"2x2-exact-half states (count == 2): {len(mixed_22)}, "
          f"min V = {min(dist[s] for s in mixed_22)/n:.4f}, "
          f"max V = {max(dist[s] for s in mixed_22)/n:.4f}")
    best_22 = min(mixed_22, key=lambda s: dist[s])
    show_path(best_22, "Cheapest [2,2]")

    # Compare V(E) against Fourier Q_eps(E) and exact Per(E)
    # Build discrete Q_eps multiplier w(kx,ky) = 0.5*log(1 + k^2) on T_4^2
    freqs = np.fft.fftfreq(n) * n
    KX, KY = np.meshgrid(freqs, freqs)
    K2 = KX**2 + KY**2
    W_log = 0.5 * np.log(1.0 + K2)

    q_vals = np.zeros(len(dist))
    v_vals = np.zeros(len(dist))
    per_vals = np.zeros(len(dist))
    states = list(dist.keys())
    q_map = {}
    for idx, s in enumerate(states):
        arr = np.array([((s >> i) & 1) for i in range(N)], dtype=float).reshape(n, n)
        f = arr - 0.5
        fhat = np.fft.fft2(f) / N
        q = float(np.sum(W_log * (np.abs(fhat)**2)))
        px = np.sum(np.abs(arr - np.roll(arr, 1, axis=1)))
        py = np.sum(np.abs(arr - np.roll(arr, 1, axis=0)))
        q_vals[idx] = q
        v_vals[idx] = dist[s] / n
        per_vals[idx] = (px + py) / n
        q_map[s] = q

    # Check exact worst 1-step jump ratio |Q(m(E)) - Q(E)| / cost(m) across ALL 12,870 states!
    max_q_ratio = 0.0
    worst_info = None
    for s in states:
        qs = q_map[s]
        for c, name, perm in moves:
            if c == 0:
                continue
            ns = apply_move(s, perm)
            ratio = (q_map[ns] - qs) / (c / n)
            if ratio > max_q_ratio:
                max_q_ratio = ratio
                worst_info = (s, ns, name, c / n, qs, q_map[ns])

    corr_vq = np.corrcoef(v_vals, q_vals)[0, 1]
    corr_vp = np.corrcoef(v_vals, np.log(per_vals))[0, 1]
    print(f"\nCorrelation corr(V, Q_eps) = {corr_vq:.4f}, corr(V, log Per) = {corr_vp:.4f}")
    print(f"Max 1-step dQ/cost over ALL 12,870 states on T_4^2: {max_q_ratio:.4f} "
          f"via {worst_info[2]} (cost={worst_info[3]:.2f}, Q: {worst_info[4]:.4f}->{worst_info[5]:.4f})")

    # Also check max |V(E)| attained states
    hardest = [s for s in states if dist[s] == max_d]
    print(f"Number of hardest states (V={max_d/n:.4f}): {len(hardest)}")
    h0 = hardest[0]
    arr0 = np.array([((h0 >> i) & 1) for i in range(N)]).reshape(n, n)
    print("Sample hardest state:\n", arr0)


# ============================================================
# PART 2: ADVERSARIAL 2D ROW/COLUMN 1-PIXEL MIXING & STRETCHING
#         ACROSS n = 8, 16, 32, 64
# ============================================================
def l2d_metric(px, py, n):
    # px, py are (n, n) arrays of current positions of initial grid points
    # Horizontal edges: (x, y) ~ (x+1, y)
    dx_h = np.abs(px - np.roll(px, -1, axis=1))
    dx_h = np.minimum(dx_h, n - dx_h)
    dy_h = np.abs(py - np.roll(py, -1, axis=1))
    dy_h = np.minimum(dy_h, n - dy_h)
    d2_h = np.sqrt(dx_h * dx_h + dy_h * dy_h)

    dx_v = np.abs(px - np.roll(px, -1, axis=0))
    dx_v = np.minimum(dx_v, n - dx_v)
    dy_v = np.abs(py - np.roll(py, -1, axis=0))
    dy_v = np.minimum(dy_v, n - dy_v)
    d2_v = np.sqrt(dx_v * dx_v + dy_v * dy_v)

    return float(0.5 * (np.mean(np.log(d2_h)) + np.mean(np.log(d2_v))))


def q_eps_grid(E, n):
    # E is (n, n) binary array
    freqs = np.fft.fftfreq(n) * n
    KX, KY = np.meshgrid(freqs, freqs)
    K2 = KX**2 + KY**2
    W = 0.5 * np.log(1.0 + K2)
    f = E.astype(float) - np.mean(E)
    fhat = np.fft.fft2(f) / (n * n)
    return float(np.sum(W * (np.abs(fhat)**2)))


def apply_row_shift_grid(px, py, mask, sgn, n):
    # Forward map H_Y(x, y) = (x + sgn*1_Y(y), y) applied to pixel coordinates (px, py)
    shift = mask[py] * sgn
    px_new = (px + shift) % n
    return px_new, py


def apply_col_shift_grid(px, py, mask, sgn, n):
    shift = mask[px] * sgn
    py_new = (py + shift) % n
    return px, py_new


def bdry_arr(mask):
    return int(np.sum(mask != np.roll(mask, -1)))


def test_strip_butterfly_and_adversarial(n):
    # 1. Explicit +45 deg Tilted Strip-Butterfly + alternating H/V restoration attempts
    # Construct a true bijection by folding rows into Strip-Butterfly of height H,
    # then test BOTH pure H shearing and alternating H+V restoration!
    print(f"\n--- Grid n = {n} (log2 n = {np.log2(n):.2f}, log n = {np.log(n):.3f}) ---")

    # Benchmark A: Arnold's Cat (1 round = linear H shear + linear V shear, total cost 4.0)
    # Realized strictly by 1-pixel row/col shifts!
    # H_lin(x, y) = (x + y, y) decomposed into n-1 nested 1-pixel shifts:
    # sum_{k=1}^{n-1} 1_{y >= k}: each step has |dY| = 2, cost 2/n, total cost 2(n-1)/n ~ 2.0
    yy, xx = np.mgrid[0:n, 0:n]
    px, py = xx.copy(), yy.copy()
    cost_cat = 0.0
    for k in range(1, n):
        m = (np.arange(n) >= k).astype(np.int32)
        px, py = apply_row_shift_grid(px, py, m, 1, n)
        cost_cat += bdry_arr(m) / n
    for k in range(1, n):
        m = (np.arange(n) >= k).astype(np.int32)
        px, py = apply_col_shift_grid(px, py, m, 1, n)
        cost_cat += bdry_arr(m) / n
    l_cat = l2d_metric(px, py, n)
    print(f"  ArnoldCat (1 round):   cost={cost_cat:.3f}, L2D={l_cat:.4f}, L2D/cost={l_cat/cost_cat:.4f}")

    # Benchmark B: StepShear (half-plane shifted by n/2, cost = 1.0)
    px, py = xx.copy(), yy.copy()
    m_half = (np.arange(n) < n // 2).astype(np.int32)
    cost_sh = 0.0
    for _ in range(n // 2):
        px, py = apply_row_shift_grid(px, py, m_half, 1, n)
        cost_sh += bdry_arr(m_half) / n
    l_sh = l2d_metric(px, py, n)
    print(f"  StepShear (shift n/2): cost={cost_sh:.3f}, L2D={l_sh:.4f}, L2D/cost={l_sh/cost_sh:.4f}")

    # Benchmark C: Multi-round ArnoldCat until fully mixed (log_phi(n))
    px, py = xx.copy(), yy.copy()
    cost_tot = 0.0
    for rnd in range(1, int(np.ceil(np.log2(n))) + 2):
        # 1 round of Cat: (x,y)->(x+y,y)->(x+y, x+2y), exact cost 4*(n-1)/n
        px = (px + py) % n
        py = (py + px) % n
        cost_tot += 4.0 * (n - 1) / n
        # Check Q_eps of E_0 pushed forward by (px, py)
        E_out = np.zeros((n, n), dtype=np.int32)
        E_out[py, px] = (yy < n // 2).astype(np.int32)
        q_val = q_eps_grid(E_out, n)
        l_val = l2d_metric(px, py, n)
        if rnd <= 3 or rnd == int(np.ceil(np.log2(n))):
            print(f"    Cat round {rnd}: cost={cost_tot:.2f}, L2D={l_val:.4f} (L/c={l_val/cost_tot:.4f}), "
                  f"Q={q_val:.4f} (Q/c={q_val/cost_tot:.4f})")

    # Benchmark D: Randomized / Greedy-Max-dL2D Adversarial Sequence of 1-pixel H/V Shifts!
    # At EACH step (cost = 2/n, single interval Y or X!), greedily pick the BEST interval
    # (over sampled intervals) maximizing delta L_2D! Run for T = n steps (total cost = 2.0).
    rng = np.random.default_rng(42 + n)
    px, py = xx.copy(), yy.copy()
    cost_g = 0.0
    max_step_gain_ratio = 0.0
    n_steps = n  # total cost = 2.0 (each single-interval step costs 2/n)
    n_cand = 24 if n <= 32 else 16
    cur_l = 0.0
    for step in range(n_steps):
        best_l = -1.0
        best_move = None
        for _ in range(n_cand):
            is_h = bool(rng.integers(0, 2))
            a = int(rng.integers(0, n))
            w = int(rng.integers(1, n))
            sgn = 1 if rng.integers(0, 2) else -1
            idx = np.arange(n)
            m = (((idx - a) % n) < w).astype(np.int32)
            if is_h:
                px2, py2 = apply_row_shift_grid(px, py, m, sgn, n)
            else:
                px2, py2 = apply_col_shift_grid(px, py, m, sgn, n)
            l2 = l2d_metric(px2, py2, n)
            if l2 > best_l:
                best_l = l2
                best_move = (px2, py2)
        gain_ratio = (best_l - cur_l) / (2.0 / n)
        if gain_ratio > max_step_gain_ratio:
            max_step_gain_ratio = gain_ratio
        px, py = best_move
        cur_l = best_l
        cost_g += 2.0 / n
    E_out = np.zeros((n, n), dtype=np.int32)
    E_out[py, px] = (yy < n // 2).astype(np.int32)
    q_g = q_eps_grid(E_out, n)
    print(f"  Greedy-Interval (cost={cost_g:.2f}): L2D={cur_l:.4f} (L/c={cur_l/cost_g:.4f}), "
          f"max_1step_dL/dc={max_step_gain_ratio:.4f}, Q={q_g:.4f}")

    # Benchmark E: Multi-Scale Commutator / Hierarchical H/V Blocks at cost = 2.0
    # Test dyadic interval sizes w = n/2, n/4, ..., 1 with alternating H and V shifts
    px, py = xx.copy(), yy.copy()
    cost_ms = 0.0
    # Allocate equal budget 2.0 / log2(n) to each dyadic scale!
    J = int(np.log2(n))
    for j in range(J):
        w = n // (2 ** (j + 1))
        # Periodic stripes of width w -> |dY| = n / w, cost per 1px shift = 1/w
        # Do 1 H-shift and 1 V-shift if cost fits, or single interval of width w repeated
        # Wait: single interval of width w costs 2/n per 1px shift!
        reps = max(1, n // (2 * J))
        for r in range(reps):
            a = (r * w) % n
            idx = np.arange(n)
            m = (((idx - a) % n) < w).astype(np.int32)
            px, py = apply_row_shift_grid(px, py, m, 1, n)
            cost_ms += bdry_arr(m) / n
            px, py = apply_col_shift_grid(px, py, m, 1, n)
            cost_ms += bdry_arr(m) / n
    l_ms = l2d_metric(px, py, n)
    print(f"  MultiScale-HV (cost={cost_ms:.2f}):   L2D={l_ms:.4f} (L/c={l_ms/cost_ms:.4f})")

    # Benchmark F: 2D Alternating 1px H/V with MULTI-INTERVAL (general subset Y, X)
    # Specifically test greedy over 1-interval, 2-interval, and dyadic-block shifts maximizing dL/dc!
    px, py = xx.copy(), yy.copy()
    cost_gen = 0.0
    cur_l = 0.0
    max_step_r = 0.0
    while cost_gen < 2.0 - 1e-9:
        best_r = -1e9
        best_next = None
        for _ in range(n_cand):
            is_h = bool(rng.integers(0, 2))
            # Pick k = 1, 2, or 4 intervals (or dyadic)
            k_int = int(rng.choice([1, 1, 2, 4]))
            m = np.zeros(n, dtype=np.int32)
            for _ in range(k_int):
                a = int(rng.integers(0, n))
                w = int(rng.integers(1, max(2, n // k_int)))
                idx = np.arange(n)
                m |= (((idx - a) % n) < w).astype(np.int32)
            c = bdry_arr(m) / n
            if c == 0 or cost_gen + c > 2.0 + 1e-9:
                continue
            sgn = 1 if rng.integers(0, 2) else -1
            if is_h:
                px2, py2 = apply_row_shift_grid(px, py, m, sgn, n)
            else:
                px2, py2 = apply_col_shift_grid(px, py, m, sgn, n)
            l2 = l2d_metric(px2, py2, n)
            r = (l2 - cur_l) / c
            if r > best_r:
                best_r = r
                best_next = (px2, py2, l2, c)
        if best_next is None:
            break
        px, py, cur_l, c = best_next
        cost_gen += c
        if best_r > max_step_r:
            max_step_r = best_r
    print(f"  Greedy-MultiInt(cost={cost_gen:.2f}): L2D={cur_l:.4f} (L/c={cur_l/cost_gen:.4f}), "
          f"max_1step_dL/dc={max_step_r:.4f}")


if __name__ == "__main__":
    run_exact_bellman_t4()
    print("\n" + "=" * 72)
    print("PART 2: SCALING OF 2D ALTERNATING 1-PIXEL ROW/COLUMN SHIFTS (n = 8..64)")
    print("=" * 72)
    for n in [8, 16, 32, 64]:
        test_strip_butterfly_and_adversarial(n)

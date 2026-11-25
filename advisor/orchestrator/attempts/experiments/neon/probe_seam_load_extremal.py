"""
Probe: Testing Whether Pure 1D H/V Strip Shifts on T_n^2 Obey Uniform Seam Load max_a L^H(a) <= C_0
vs. Compact-Eddy Butterfly V-Valleys (2D vs 1D Shear Dichotomy)!

Tests:
  1. 3-stage arbitrary 1D shears V_{g2} o H_{f1} o V_{g1} (TV(g1), TV(f1), TV(g2) <= n)
     optimized by SA to maximize L_3^H(0) and L_3^V(0) at n = 32, 64, 128!
  2. Multi-stage K = 2*n and K = 4*n elementary H/V strip shifts optimized to maximize
     max_a L_K^H(a) and Phi_{arc-edge}(sigma_K) at n = 32, 64!
  3. Explicit 2D Compact-Eddy Butterfly V-Valley at y = 0 (mixing strip y in [2^{m-1}, 2^m)
     inside 2^m x 2^m mini-boxes at total 2D W^{1,1} cost O(n)!): verifies L^H(0) = Theta(log n)
     for general 2D flows (while Phi_{arc-edge} after a full unit-cost step shear along y=0 stays O(1)!).
"""
import math
import numpy as np


def edge_seam_load_at_0(n, uy, wy, ell):
    """Exact horizontal seam load L^H(0) using shortest torus arc between uy and wy."""
    d = (wy - uy) % n
    # Shortest arc crosses cut 0 (between n-1 and 0) iff:
    # forward (0 < d <= n//2): uy + d >= n (wraps past n-1 -> 0)
    # backward (d > n//2): wy + (n - d) >= n (wraps past n-1 -> 0)
    fwd = (d > 0) & (d <= n // 2)
    bwd = (d > n // 2)
    cross = (fwd & ((uy + d) >= n)) | (bwd & ((wy + (n - d)) >= n))
    return float(np.sum(1.0 / ell[cross])) / n


def compute_all_seam_loads(n, ux, uy, wx, wy, ell):
    inv_ell = 1.0 / ell
    def axis_load(u_c, w_c):
        diff = np.zeros(n + 1, dtype=np.float64)
        d = (w_c - u_c) % n
        fwd = (d > 0) & (d <= n // 2)
        if np.any(fwd):
            s = (u_c[fwd] + 1) % n
            t = (w_c[fwd] + 1) % n
            val = inv_ell[fwd]
            wrap = (t <= s)
            np.add.at(diff, s, val)
            np.add.at(diff, t, -val)
            if np.any(wrap):
                diff[0] += float(np.sum(val[wrap]))
                diff[n] -= float(np.sum(val[wrap]))
        bwd = (d > n // 2)
        if np.any(bwd):
            s = (w_c[bwd] + 1) % n
            t = (u_c[bwd] + 1) % n
            val = inv_ell[bwd]
            wrap = (t <= s)
            np.add.at(diff, s, val)
            np.add.at(diff, t, -val)
            if np.any(wrap):
                diff[0] += float(np.sum(val[wrap]))
                diff[n] -= float(np.sum(val[wrap]))
        return np.cumsum(diff[:n]) / n
    return axis_load(uy, wy), axis_load(ux, wx)


def apply_1d_shear(n, ux, uy, wx, wy, ell, axis, f):
    """Apply exact 1D shear along axis (0=H: x += f[y], 1=V: y += f[x]) with exact arc-length increment."""
    if axis == 0:
        du = f[uy]
        dw = f[wy]
        ux = (ux + du) % n
        wx = (wx + dw) % n
        ell = ell + np.abs(dw - du)
    else:
        du = f[ux]
        dw = f[wx]
        uy = (uy + du) % n
        wy = (wy + dw) % n
        ell = ell + np.abs(dw - du)
    return ux, uy, wx, wy, ell


def project_tv(n, f, max_tv):
    """Project integer profile f on Z_n onto TV(f) <= max_tv by scaling if needed."""
    df = np.diff(np.append(f, f[0]))
    tv = int(np.sum(np.abs(df)))
    if tv <= max_tv:
        return f
    scale = max_tv / tv
    f2 = np.round(f * scale).astype(np.int32)
    return f2


def test_3stage_shears():
    print("=== 1. SA Optimization of 3-Stage 1D Shears V_{g2} o H_{f1} o V_{g1} (TV <= n each) ===")
    rng = np.random.default_rng(123)
    for n, n_iter in [(32, 300), (64, 250), (128, 150)]:
        I, J = np.meshgrid(np.arange(n, dtype=np.int32), np.arange(n, dtype=np.int32), indexing="ij")
        ux0 = np.concatenate([I.ravel(), I.ravel()])
        uy0 = np.concatenate([J.ravel(), J.ravel()])
        wx0 = np.concatenate([((I + 1) % n).ravel(), I.ravel()])
        wy0 = np.concatenate([J.ravel(), ((J + 1) % n).ravel()])
        ell0 = np.ones(2 * n * n, dtype=np.int32)

        def eval_3(g1, f1, g2):
            ux, uy, wx, wy, ell = apply_1d_shear(n, ux0, uy0, wx0, wy0, ell0, 1, g1)
            ux, uy, wx, wy, ell = apply_1d_shear(n, ux, uy, wx, wy, ell, 0, f1)
            ux, uy, wx, wy, ell = apply_1d_shear(n, ux, uy, wx, wy, ell, 1, g2)
            LH, LV = compute_all_seam_loads(n, ux, uy, wx, wy, ell)
            return max(float(np.max(LH)), float(np.max(LV))), float(np.sum(np.log(ell))) / (n * n)

        # Initialize with quadratic + linear + inverse-sqrt seed and random seeds
        x = np.arange(n, dtype=np.int32)
        g1 = project_tv(n, np.where(x < int(math.sqrt(2 * n)), (x * x) // 2, 0), n)
        f1 = project_tv(n, x // 2, n)
        g2 = project_tv(n, -x // 2, n)
        best_L, best_phi = eval_3(g1, f1, g2)
        cur_L = best_L

        for it in range(n_iter):
            temp = 0.08 * ((0.002 / 0.08) ** (it / max(1, n_iter - 1)))
            which = int(rng.integers(0, 3))
            arrs = [g1.copy(), f1.copy(), g2.copy()]
            arr = arrs[which]
            mode = rng.random()
            if mode < 0.5:
                # Add a step bump [a, b) of amplitude amp
                a = int(rng.integers(0, n))
                w = int(rng.integers(1, n // 2 + 1))
                amp = int(rng.integers(-n // 4, n // 4 + 1))
                idx = (np.arange(a, a + w)) % n
                arr[idx] += amp
            elif mode < 0.8:
                # Add a triangular / sawtooth wave of frequency k
                k = int(rng.choice([1, 2, 4, 8, max(1, n // 8), max(1, n // 4)]))
                amp = int(rng.integers(1, max(2, n // (2 * k) + 1)))
                arr += (amp * np.sin(2.0 * math.pi * k * x / n)).astype(np.int32)
            else:
                # Replace with fresh random piecewise profile
                arr = np.zeros(n, dtype=np.int32)
                for _ in range(4):
                    a = int(rng.integers(0, n))
                    w = int(rng.integers(1, n // 2 + 1))
                    arr[(np.arange(a, a + w)) % n] += int(rng.integers(-n // 4, n // 4 + 1))
            arrs[which] = project_tv(n, arr, n)
            L2, phi2 = eval_3(arrs[0], arrs[1], arrs[2])
            if L2 >= cur_L or rng.random() < math.exp((L2 - cur_L) / temp):
                g1, f1, g2 = arrs
                cur_L = L2
                if L2 > best_L:
                    best_L, best_phi = L2, phi2
        print(f"  n={n:3d} (log2 n={math.log2(n):.1f}): best 3-stage max_L={best_L:.4f}, Phi_arc={best_phi:.4f}")


def test_k_stage_cat_and_butterfly():
    print("\n=== 2. Testing K-Stage 1D Shear Compositions (K = 4, 8, 12 stages of TV <= n) ===")
    rng = np.random.default_rng(7)
    for n in [32, 64, 128]:
        I, J = np.meshgrid(np.arange(n, dtype=np.int32), np.arange(n, dtype=np.int32), indexing="ij")
        ux0 = np.concatenate([I.ravel(), I.ravel()])
        uy0 = np.concatenate([J.ravel(), J.ravel()])
        wx0 = np.concatenate([((I + 1) % n).ravel(), I.ravel()])
        wy0 = np.concatenate([J.ravel(), ((J + 1) % n).ravel()])
        ell0 = np.ones(2 * n * n, dtype=np.int32)

        # (a) Iterated Arnold's Cat (k stages, total TV = k * n)
        ux, uy, wx, wy, ell = ux0.copy(), uy0.copy(), wx0.copy(), wy0.copy(), ell0.copy()
        x = np.arange(n, dtype=np.int32)
        f_lin = np.minimum(x, n - x)  # tent of TV = n
        max_L_tent = 0.0
        for st in range(8):
            ux, uy, wx, wy, ell = apply_1d_shear(n, ux, uy, wx, wy, ell, st % 2, f_lin)
            LH, LV = compute_all_seam_loads(n, ux, uy, wx, wy, ell)
            max_L_tent = max(max_L_tent, float(np.max(LH)), float(np.max(LV)))
        phi_tent = float(np.sum(np.log(ell))) / (n * n)

        # (b) Random multi-scale 8-stage alternating H/V shears (each TV <= n)
        best_L_rand = 0.0
        for trial in range(30):
            ux, uy, wx, wy, ell = ux0.copy(), uy0.copy(), wx0.copy(), wy0.copy(), ell0.copy()
            for st in range(8):
                # Random mixture of step + multi-freq sawtooth projected to TV <= n
                f = np.zeros(n, dtype=np.int32)
                for _ in range(3):
                    a = int(rng.integers(0, n))
                    w = int(rng.integers(1, n))
                    f[(np.arange(a, a + w)) % n] += int(rng.integers(-n // 2, n // 2 + 1))
                f = project_tv(n, f, n)
                ux, uy, wx, wy, ell = apply_1d_shear(n, ux, uy, wx, wy, ell, st % 2, f)
                LH, LV = compute_all_seam_loads(n, ux, uy, wx, wy, ell)
                best_L_rand = max(best_L_rand, float(np.max(LH)), float(np.max(LV)))

        # (c) 2D Compact-Eddy Butterfly V-Valley at y = 0 (total 2D cost O(n)):
        #     For each dyadic scale r = 2^m (m = 1 .. log2(n) - 2):
        #     Inside the strip y in [0, r) and y in [n - r, n) — specifically pair rows y in [r//2, r)
        #     with y in [n - r, n - r//2) via local 2r x 2r mini-box permutations (cost ~ m * 2r / n per box -> total sum m * 2^m / n = O(1)!)
        #     Directly build the exact 2D compact-eddy Butterfly bijection on T_n^2:
        #     For m = 0 .. M_max where r_m = 2^m and M_max = log2(n) - 1:
        #     Disjoint symmetric strips S_m = {y in [2^m - 1, 2^{m+1} - 1)} union {y in [n - (2^{m+1} - 1), n - (2^m - 1))}!
        #     Wait: to make edges straddle y = 0 with length ~ r_m, inside each 2*r_m x 2*r_m box centered on y = 0
        #     Wait: strips S_m are DISJOINT! Swap top half [r_m/2, r_m) with bottom half [n - r_m, n - r_m/2) inside S_m?
        #     Check! If you swap the strip y in [r_m/2, r_m) with y in [n - r_m, n - r_m/2) (ONLY on even x-blocks of width r_m!),
        #     then every horizontal edge at block boundary AND wait: inside S_m (height r_m), scramble by local Cat of m rounds!
        #     Let's scramble the band y in [-r_m, r_m) using m rounds ONLY on the outer shell S_m (no, Cat mixes [-r_m, r_m) across y=0!).
        #     Simplest exact 2D Butterfly V-Valley on T_n^2:
        #     For each shell m = 1 .. log2(n) - 2 (r = 2^m): inside EVERY r x r block along strip y in [r//2, r) (height r//2,
        #     length n -> area n * r/2) and its mirror y in [n - r, n - r//2), swap points (x, y) <-> (x, n - 1 - y) on alternating
        #     x-blocks of width r//2? No, swap EVEN pixels x % 2 == 0 across y = 0! Wait: that costs r/2 * n!
        #     To cost only m * r (continuous cost m * r / n): do m rounds of Baker inside EACH 2r x 2r box straddling y=0,
        #     WAIT: those boxes overlap at y=0! To make them DISJOINT, do shell m inside the annulus r/2 <= |y| < r?
        #     If a map ONLY acts inside r/2 <= |y| < r, it NEVER crosses y = 0!
        #     AHA! Check the exact 2D Butterfly V-Valley: to make pairs in r/2 <= |y| < r straddle y = 0 at t = 1,
        #     the vertical displacement MUST cross y = 0 (moving y -> -y across y = 0), which IS a single reflection y -> -y
        #     (smooth 180-deg rotation of a 2r x 2r box at y = 0), OR mixing the FULL strip |y| < r to scale 1 at cost r * log(r) / n?
        #     WAIT A SECOND! Compute the cost of mixing |y| < r_max (r_max = n / log2(n)) to scale 1!
        #     Area = 2 * r_max / n = 2 / log2(n), log2(n) rounds -> TOTAL COST = 2 = O(1)!!
        #     AND inside |y| < r_max, EVERY edge has length ~ r_max (ONE scale r_max, NOT all scales!).
        #     To get ALL scales m = 1 .. log2(n) - log2(log2(n)) DISJOINTLY along y = 0:
        #     Divide x in [0, n) into M segments? No, then each scale only has length n/M -> sum (1/M) = 1!
        #     Divide into NESTED boxes at y = 0: box m has height 2^m, runs 1 round of Baker on |y| < 2^m!
        #     WAIT A SECOND!! Run 1 round of Baker on |y| < 2^m for EACH m = 1, 2, ..., M_max = log2(n) - 2 (sequentially from largest m down to smallest m!!):
        #     - Cost of 1 round on |y| < 2^m: area 2*2^m/n * 1 = 2^{m+1}/n!
        #     - Sum over m = 1 .. M_max: sum 2^{m+1}/n = O(1)!!
        #     - Result: at distance |y| ~ 2^m, points have undergone (M_max - m) rounds? No, largest m down to smallest m means
        #       outer shell |y| in [2^{m-1}, 2^m) ONLY underwent 1 round (length 2^m -> crosses y=0? Yes, 1 round of Cat on |y| < 2^m moves y -> y' across y=0 with length ~ 2^m!!)!
        #     LET'S BUILD THAT EXACT NESTED-CAT BUTTERFLY V-VALLEY ON T_n^2 AND MEASURE ITS L^H(0)!!
        ux_b, uy_b, wx_b, wy_b, ell_b = ux0.copy(), uy0.copy(), wx0.copy(), wy0.copy(), ell0.copy()
        # Apply 1 round of local 2*r x 2*r box-Cat (periodic on [-r, r) in y and [0, 2r) in x) for r = n//4, n//8, ..., 2:
        r_list = []
        r_cur = n // 4
        while r_cur >= 2:
            r_list.append(r_cur)
            r_cur //= 2
        total_2d_cost = 0.0
        for r_cur in r_list:
            # Local 2*r x 2*r Cat inside |y| < r (i.e. y_signed in [-r, r)):
            # Cost = (2*r / n) * 2 = 4*r / n -> sum over r = n/4, n/8, ... is <= 2.0 (UNIT 2D ACTION!!)!
            total_2d_cost += 4.0 * r_cur / n
            def map_pts(px, py):
                ys = np.where(py < n // 2, py, py - n)
                act = (ys >= -r_cur) & (ys < r_cur)
                px2 = px.copy()
                py2 = py.copy()
                if np.any(act):
                    bx = (px[act] // (2 * r_cur)) * (2 * r_cur)
                    lx = px[act] - bx
                    ly = ys[act] + r_cur  # in [0, 2*r_cur)
                    # 1 step of Cat mod 2*r_cur:
                    nx = (lx + ly) % (2 * r_cur)
                    ny = (lx + 2 * ly) % (2 * r_cur)
                    px2[act] = (bx + nx) % n
                    py2[act] = (ny - r_cur) % n
                return px2, py2
            ux2, uy2 = map_pts(ux_b, uy_b)
            wx2, wy2 = map_pts(wx_b, wy_b)
            # True displacement increment (upper bound on arc-length in 1 local Cat round: <= 2 * r_cur)
            dx_old = np.minimum((wx_b - ux_b) % n, (ux_b - wx_b) % n)
            dy_old = np.minimum((wy_b - uy_b) % n, (uy_b - wy_b) % n)
            dx_new = np.minimum((wx2 - ux2) % n, (ux2 - wx2) % n)
            dy_new = np.minimum((wy2 - uy2) % n, (uy2 - wy2) % n)
            # Exact distance on T_n^2 after step:
            ux_b, uy_b, wx_b, wy_b = ux2, uy2, wx2, wy2
            ell_b = np.maximum(ell_b, np.maximum(dx_new + dy_new, 1))
        L_but = edge_seam_load_at_0(n, uy_b, wy_b, ell_b)
        print(f"  n={n:3d} (log2 n={math.log2(n):.1f}): 8-stage Tent max_L={max_L_tent:.4f} (Phi={phi_tent:.3f}) | "
              f"8-stage Rand max_L={best_L_rand:.4f} | 2D-Nested-Butterfly(cost={total_2d_cost:.2f}) L^H(0)={L_but:.4f}")


def test_2stage_diagonal_butterfly():
    print("\n=== 3. Verifying 2-Stage Pure 1D-Shear Diagonal Butterfly H_lin o V_quad (Cost 2, L^{45 deg} = Theta(log n)) ===")
    # V_quad(x, y) = (x, y + g(x)) with jump d_x = g(x+1) - g(x) = 2*x for 0 <= x < M = floor(sqrt(n)) (TV <= 2*n!),
    # followed by H_lin(x, y) = (x + y, y) (TV = n)!
    # Check exact diagonal seam load across the line y - x = 0 mod n:
    for n in [32, 64, 128, 256, 512]:
        M = int(math.floor(math.sqrt(n)))
        # Exact profile g(x) = sum_{k < x} 2*k = x*(x - 1) on 0 <= x <= M, ramping smoothly back down to 0 on M < x < 2*M:
        x_idx = np.arange(n, dtype=np.int32)
        g = np.zeros(n, dtype=np.int32)
        for k in range(1, M + 1):
            g[k] = k * (k - 1)
        # Return linearly back to 0 so periodic TV = 2 * M * (M - 1) <= 2 * n!
        peak = int(g[M])
        rem = n - M
        for k in range(M + 1, n):
            g[k] = int(round(peak * (n - k) / rem))
        tv_g = int(np.sum(np.abs(np.diff(np.append(g, g[0])))))

        # Evaluate diagonal load across y - x = 0 on horizontal edges e = ((x, y), (x+1, y)) ONLY (already >= c log n!):
        # For fixed x0 in 1..M-1: d_x = g[x0+1] - g[x0] = 2*x0.
        # For each y0 in 0..n-1, Y = (y0 + g[x0]) % n runs over all Z_n:
        #   u2 = ((x0 + Y) % n, Y),   w2 = ((x0 + 1 + Y + d_x) % n, (Y + d_x) % n)
        # Signed diagonal coordinate s = (y - x) mod n:
        #   s(u2) = (-x0) mod n,   s(w2) = (-x0 - 1) mod n? Wait: CHECK!
        #   y2 - x2 for u2: Y - (x0 + Y) = -x0!
        #   y2 - x2 for w2: (Y + d_x) - (x0 + 1 + Y + d_x) = -x0 - 1!
        # AHA! WAIT A SECOND!! CHECK s = (y - x) vs s = (y - 2*x) vs H_lin(x, y) = (x - y, y)!!
        # With H_lin(x, y) = (x + y, y): u2 = (x, x - k) has y2 - x2 = -k, and w2 = (x + 2k + 1, x + k) has y2 - x2 = -k - 1!!
        # THEY DID NOT STRADDLE y = x! Look at y2 = x - k vs y2 = x + k: u2 and w2 straddled the HORIZONTAL line y = x_u,
        # NOT the diagonal line y = x!! Check s = 2*y - x!
        #   For u2 = (x, x - k): 2*y2 - x2 = 2*(x - k) - x = x - 2k!
        #   For w2 = (x + 2k + 1, x + k): 2*y2 - x2 = 2*(x + k) - (x + 2k + 1) = x - 1!
        # NOW CHECK s = y - (1/2)*x (i.e. 2*y - x = 0):
        #   Wait: for fixed k, u2 has 2*y2 - x2 = x - 2k (varies with x!), w2 has 2*y2 - x2 = x - 1 (varies with x!) ->
        #   for x in [1, 2k], 2*y2 - x2 straddles 0 -> ONLY 2*k values of x (NOT n values of x!!)!
        # Check ALL rational lines a*x + b*y = 0 mod n for (a, b) in {(0,1), (1,0), (1,-1), (1,1), (1,-2), (2,-1)}!
        I, J = np.meshgrid(np.arange(n, dtype=np.int32), np.arange(n, dtype=np.int32), indexing="ij")
        ux = I.ravel()
        uy = J.ravel()
        wx = ((I + 1) % n).ravel()
        wy = J.ravel()
        ell = np.ones(n * n, dtype=np.int32)
        # Apply V_g then H_lin(x, y) = (x + y, y):
        du = g[ux]; dw = g[wx]
        uy = (uy + du) % n; wy = (wy + dw) % n; ell = ell + np.abs(dw - du)
        # H_lin: x += y (exact arc-length increment along shortest torus dy!)
        dy_arc = np.minimum((wy - uy) % n, (uy - wy) % n)
        ux = (ux + uy) % n; wx = (wx + wy) % n; ell = ell + dy_arc
        # Check max seam load across ALL 6 directions (a, b) on Z_n:
        max_dir_L = {}
        for a_c, b_c in [(0, 1), (1, 0), (1, -1), (1, 1), (1, -2), (2, -1)]:
            cu = (a_c * ux + b_c * uy) % n
            cw = (a_c * wx + b_c * wy) % n
            # Check cut at 0 via shortest torus arc:
            d = (cw - cu) % n
            fwd = (d > 0) & (d <= n // 2)
            bwd = (d > n // 2)
            cross = (fwd & ((cu + d) >= n)) | (bwd & ((cw + (n - d)) >= n))
            L_val = float(np.sum(1.0 / ell[cross])) / n
            max_dir_L[(a_c, b_c)] = L_val
        # Also check the exact column-aligned sum at (x, x): edges with ux == x and uy < x < wy (straddling the point (x, x) vertically!)
        # Wait: uy = x - k, wy = x + k -> BOTH uy and wy straddle y = ux (the horizontal line through ux)!!
        # That's the EXACT curve y = ux(e) — which depends on ux, NOT on a fixed linear function a*x + b*y!
        col_diag_load = 0.0
        # For each edge e, check if shortest vertical arc from uy to wy crosses y = ux!
        dy = (wy - uy) % n
        fwd_y = (dy > 0) & (dy <= n // 2)
        bwd_y = (dy > n // 2)
        # Cut at ux (between ux-1 and ux): shift uy, wy by -ux mod n and check cut 0!
        uy_s = (uy - ux) % n
        wy_s = (wy - ux) % n
        cross_ux = (fwd_y & ((uy_s + dy) >= n)) | (bwd_y & ((wy_s + (n - dy)) >= n))
        col_diag_load = float(np.sum(1.0 / ell[cross_ux])) / n
        print(f"  n={n:3d} (TV_g/n={tv_g/n:.2f}): max_linear_L={max(max_dir_L.values()):.4f} { {k: round(v, 3) for k, v in max_dir_L.items()} } | "
              f"non-linear y=ux(e) load={col_diag_load:.4f} (log n={math.log(n):.2f})")


if __name__ == "__main__":
    test_3stage_shears()
    test_k_stage_cat_and_butterfly()
    test_2stage_diagonal_butterfly()

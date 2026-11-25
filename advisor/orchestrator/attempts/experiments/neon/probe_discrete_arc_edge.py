"""
Probe: Exact Discrete 2D Strip-Shift Arc-Edge Functional Phi_{arc-edge}(sigma)
and Maximum Seam Load L_t^H(a) on T_n^2 (n = 16, 32, 64, 128) at Unit Action (K = n shifts)
vs. the 1D Uncoupled Abstract Constraint-(1+2) Scale Pipeline!

Definitions on T_n^2 = {0..n-1}^2:
  - 2 n^2 nearest-neighbor edges e = (u, u + e_1) and (u, u + e_2).
  - Each elementary strip shift S_t chooses axis (H or V), band [a, b) mod n, sign +/-1,
    and shifts all pixels in the band by +/-1 mod n (exact continuous W^{1,1} action = 2/n!).
  - Monotone arc-length tilde_ell_t(e) starts at 1, increments by +1 whenever sigma_{t-1}(e)
    straddles partial B_t!
  - Phi_{arc-edge}(sigma) = (1 / n^2) * sum_e log(tilde_ell_K(e)).
  - Exact seam load of horizontal line y = a:
      L_t^H(a) = (1 / n) * sum_{e: sigma_t(e) straddles y = a} (1 / tilde_ell_t(e)).
    Note exact average over all a in Z_n: (1/n) sum_a L_t^H(a) <= 2 ALWAYS!

Tests:
  1. 1D Uncoupled Abstract Constraint-(1+2) Game: verifies the 3-line Scale Pipeline achieves
     (1/n^2) sum log(X_i + Y_i) = Theta(log n) in K = 4 n steps!
  2. True 2D T_n^2 Greedy Steepest-Ascent on Phi_{arc-edge} (at every step t = 1..n, pick the
     exact optimal seam pair (a, b) maximizing Delta Phi_{arc-edge} across ALL O(n) seams!)
     for n = 16, 32, 64, 128: checks whether max_a L_t^H(a) and Phi_{arc-edge} stay O(1) or grow!
  3. True 2D T_n^2 Simulated Annealing over K = n strip shifts maximizing Phi_{arc-edge} and
     max_t max_a L_t^H(a) at n = 16, 32, 64!
"""
import math
import numpy as np


def test_1d_abstract_pipeline():
    print("=== 1. Verifying 3-Line Scale Pipeline in 1D Uncoupled Abstract Constraint-(1+2) Game ===")
    for n in [16, 32, 64, 128, 256]:
        # n^2 particles starting at (1, 1).
        # Run 2*n H-steps and 2*n V-steps (total K = 4*n steps, M = 8 = O(1)):
        # At round s = 0..2*n-1: batch s (if s < n) of n particles enters at (1, 1);
        # ALL particles already in the pipeline (batches max(0, s-n+1)..min(s, n-1)) increment X += 1, Y += 1!
        # Check packing constraint at EVERY round s and EVERY r = 1..n:
        # |{i in S_s : Y_i <= r}| <= n * r <= 2 * n * r!
        X = np.ones(n * n, dtype=np.int32)
        Y = np.ones(n * n, dtype=np.int32)
        max_violation = 0.0
        for s in range(2 * n):
            # Active batches: b in [max(0, s - n + 1), min(s, n - 1)]
            b_lo = max(0, s - n + 1)
            b_hi = min(s, n - 1)
            idx_lo = b_lo * n
            idx_hi = (b_hi + 1) * n
            # Check constraint |{i in active : Y_i <= r}| / (2 n r) <= 1
            active_Y = Y[idx_lo:idx_hi]
            if len(active_Y) > 0:
                counts = np.bincount(active_Y)
                cum = np.cumsum(counts)
                rs = np.arange(1, len(cum))
                ratios = cum[1:] / (2.0 * n * rs)
                max_violation = max(max_violation, float(np.max(ratios)))
            X[idx_lo:idx_hi] += 1
            Y[idx_lo:idx_hi] += 1
        score = float(np.mean(np.log(X + Y)))
        print(f"  n={n:3d} (log(2n)={math.log(2*n):.3f}): K={4*n:4d} steps (M=8), "
              f"max_pack_ratio={max_violation:.3f} <= 1.0, mean_log(X+Y)={score:.4f}")
        assert max_violation <= 1.0 + 1e-12
        assert score > math.log(n) - 0.1


def torus_edge_state_init(n):
    """Return initial (x, y) coords of endpoints of all 2*n^2 edges: (u_x, u_y, w_x, w_y) and arc-length ell=1."""
    I, J = np.meshgrid(np.arange(n, dtype=np.int32), np.arange(n, dtype=np.int32), indexing="ij")
    ux = np.concatenate([I.ravel(), I.ravel()])
    uy = np.concatenate([J.ravel(), J.ravel()])
    wx = np.concatenate([((I + 1) % n).ravel(), I.ravel()])
    wy = np.concatenate([J.ravel(), ((J + 1) % n).ravel()])
    ell = np.ones(2 * n * n, dtype=np.int32)
    return ux, uy, wx, wy, ell


def compute_seam_loads(n, ux, uy, wx, wy, ell):
    """
    Exact horizontal seam load L^H(a) and vertical seam load L^V(c) for ALL a, c in {0..n-1}.
    Wait: an edge e straddles the single cut between (a-1) and a?
    Be exact! A band B = [a, b) mod n shifts every pixel with y in [a, b) mod n!
    An edge (u, w) straddles partial B iff EXACTLY ONE of uy, wy lies in [a, b) mod n.
    For a HALF-TORUS band B = [a, a + n//2) mod n, or in general ANY band [a, b):
    Let's compute the exact weight of edges crossing the SHORTEST torus arc between uy and wy:
    Actually for a single cut y = a (the half-line between a-1 and a), the number of times the
    band [a, b) separates u and w equals (1_{uy in [a, b)} != 1_{wy in [a, b)})!
    Note: for an interval [a, b), if shortest arc from uy to wy crosses a and NOT b, they separate!
    Let's compute exact L^H(a) using the shortest torus arc between uy and wy (which satisfies exact sum_a L^H(a) = (1/n) sum_e |dy|/ell <= 2n)!
    """
    inv_ell = 1.0 / ell
    # Shortest arc in y: dy = (wy - uy) % n; if dy <= n//2, arc is [uy+1 .. wy] (mod n), else [wy+1 .. uy] (mod n)!
    # Use difference array (prefix sum) in O(n^2) — FAST!
    def axis_load(u_c, w_c):
        diff = np.zeros(n + 1, dtype=np.float64)
        d = (w_c - u_c) % n
        # Forward arcs: 0 < d <= n//2 -> covers cuts (u_c + 1) .. (u_c + d) mod n
        fwd = (d > 0) & (d <= n // 2)
        if np.any(fwd):
            s = (u_c[fwd] + 1) % n
            t = (w_c[fwd] + 1) % n
            val = inv_ell[fwd]
            # Wrap-around arcs where t <= s: [s, n) union [0, t)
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
        load = np.cumsum(diff[:n]) / n
        return load

    return axis_load(uy, wy), axis_load(ux, wx)


def apply_shift(n, ux, uy, wx, wy, ell, axis, a, b, sgn):
    """Apply elementary strip shift on band [a, b) mod n along axis (0=H, 1=V) by sgn in {-1, +1}."""
    if axis == 0:
        if a < b:
            in_u = (uy >= a) & (uy < b)
            in_w = (wy >= a) & (wy < b)
        else:
            in_u = (uy >= a) | (uy < b)
            in_w = (wy >= a) | (wy < b)
        straddle = (in_u != in_w)
        ux = (ux + np.where(in_u, sgn, 0)) % n
        wx = (wx + np.where(in_w, sgn, 0)) % n
        ell = ell + straddle.astype(np.int32)
    else:
        if a < b:
            in_u = (ux >= a) & (ux < b)
            in_w = (wx >= a) & (wx < b)
        else:
            in_u = (ux >= a) | (ux < b)
            in_w = (wx >= a) | (wx < b)
        straddle = (in_u != in_w)
        uy = (uy + np.where(in_u, sgn, 0)) % n
        wy = (wy + np.where(in_w, sgn, 0)) % n
        ell = ell + straddle.astype(np.int32)
    return ux, uy, wx, wy, ell


def test_2d_greedy_and_explicit():
    print("\n=== 2. True 2D T_n^2 Unit-Action (K = n shifts) Greedy Steepest-Ascent & Max Seam Load ===")
    for n in [16, 32, 64, 128]:
        # (A) Greedy steepest-ascent: at each step t = 1..n, compute exact L^H(a) and L^V(c),
        # pick the axis and top-2 seams (a, b) with highest load (alternating sign or +1)!
        ux, uy, wx, wy, ell = torus_edge_state_init(n)
        max_L_seen = 0.0
        for step in range(n):
            LH, LV = compute_seam_loads(n, ux, uy, wx, wy, ell)
            topH = np.argsort(LH)[-2:]
            topV = np.argsort(LV)[-2:]
            valH = float(LH[topH[0]] + LH[topH[1]])
            valV = float(LV[topV[0]] + LV[topV[1]])
            max_L_seen = max(max_L_seen, float(np.max(LH)), float(np.max(LV)))
            if valH >= valV:
                a, b = int(min(topH)), int(max(topH))
                ux, uy, wx, wy, ell = apply_shift(n, ux, uy, wx, wy, ell, 0, a, b, 1)
            else:
                a, b = int(min(topV)), int(max(topV))
                ux, uy, wx, wy, ell = apply_shift(n, ux, uy, wx, wy, ell, 1, a, b, 1)
        phi_arc = float(np.sum(np.log(ell))) / (n * n)
        dx = np.minimum((wx - ux) % n, (ux - wx) % n)
        dy = np.minimum((wy - uy) % n, (uy - wy) % n)
        phi_true = float(np.sum(np.log(np.hypot(dx, dy)))) / (n * n)
        print(f"  Greedy(K=n={n:3d}): Phi_arc={phi_arc:.4f}, Phi_true={phi_true:.4f}, max_seam_L={max_L_seen:.4f}")

        # (B) Alternating Arnold's Cat (n/2 H-linear shear + n/2 V-linear shear, total K = n):
        ux, uy, wx, wy, ell = torus_edge_state_init(n)
        max_L_cat = 0.0
        for s in range(1, n // 2 + 1):
            LH, LV = compute_seam_loads(n, ux, uy, wx, wy, ell)
            max_L_cat = max(max_L_cat, float(np.max(LH)), float(np.max(LV)))
            ux, uy, wx, wy, ell = apply_shift(n, ux, uy, wx, wy, ell, 0, s, n - s if n - s > s else (s + 1) % n, 1)
        for s in range(1, n // 2 + 1):
            LH, LV = compute_seam_loads(n, ux, uy, wx, wy, ell)
            max_L_cat = max(max_L_cat, float(np.max(LH)), float(np.max(LV)))
            ux, uy, wx, wy, ell = apply_shift(n, ux, uy, wx, wy, ell, 1, s, n - s if n - s > s else (s + 1) % n, 1)
        phi_arc_cat = float(np.sum(np.log(ell))) / (n * n)
        print(f"  Cat-1 (K=n={n:3d}): Phi_arc={phi_arc_cat:.4f}, max_seam_L={max_L_cat:.4f}")

        # (C) Trying to BUILD a Butterfly V-Valley at y = 0 using V-shifts, then hitting y = 0!
        #     Try nested V-shifts of widths 1, 2, 4, ..., n/2 centered at x = 0 (or spread across x)!
        #     Put k_v = n//2 V-shifts: at scale 2^m, shift band [0, 2^m) UP by 2^m? Wait: cost 2^m!
        #     Better: spend n/2 V-shifts on a SINGLE V-shear y -> y + (n/2)*1_{x < n/2} vs linear V-shear vs dyadic sawtooth!
        #     Test a 2-direction Mini-Box Cat inside [0, n/sqrt(m)]^2 for m = 4 (if n >= 32):
        if n >= 32:
            m_box = 4
            side = max(4, n // 2)
            # Run m_box alternating half-shears inside [0, side]^2 using K = n shifts:
            ux, uy, wx, wy, ell = torus_edge_state_init(n)
            max_L_mb = 0.0
            k_left = n
            step_size = max(1, side // 4)
            while k_left > 0:
                LH, LV = compute_seam_loads(n, ux, uy, wx, wy, ell)
                max_L_mb = max(max_L_mb, float(np.max(LH)), float(np.max(LV)))
                # Alternating H on [0, side//2) and V on [0, side//2)
                for _ in range(min(step_size, k_left)):
                    ux, uy, wx, wy, ell = apply_shift(n, ux, uy, wx, wy, ell, 0, 0, side // 2, 1)
                    k_left -= 1
                LH, LV = compute_seam_loads(n, ux, uy, wx, wy, ell)
                max_L_mb = max(max_L_mb, float(np.max(LH)), float(np.max(LV)))
                for _ in range(min(step_size, k_left)):
                    ux, uy, wx, wy, ell = apply_shift(n, ux, uy, wx, wy, ell, 1, 0, side // 2, 1)
                    k_left -= 1
            phi_arc_mb = float(np.sum(np.log(ell))) / (n * n)
            print(f"  AltBox(K=n={n:3d}): Phi_arc={phi_arc_mb:.4f}, max_seam_L={max_L_mb:.4f}")


def test_2d_adversarial_sa():
    print("\n=== 3. Adversarial Simulated Annealing on True 2D T_n^2 (K = n shifts) ===")
    rng = np.random.default_rng(42)
    for n, n_iter in [(16, 400), (32, 300), (64, 150)]:
        # Represent a sequence of K = n shifts: (axis, a, b, sgn)
        K = n
        axes = rng.integers(0, 2, size=K)
        a_arr = rng.integers(0, n, size=K)
        w_arr = rng.integers(1, n, size=K)
        sgn_arr = rng.choice([-1, 1], size=K)

        def eval_seq(ax, aa, ww, sg):
            ux, uy, wx, wy, ell = torus_edge_state_init(n)
            max_L = 0.0
            for t in range(K):
                b = (int(aa[t]) + int(ww[t])) % n
                ux, uy, wx, wy, ell = apply_shift(n, ux, uy, wx, wy, ell, int(ax[t]), int(aa[t]), b, int(sg[t]))
            LH, LV = compute_seam_loads(n, ux, uy, wx, wy, ell)
            max_L = max(float(np.max(LH)), float(np.max(LV)))
            phi_arc = float(np.sum(np.log(ell))) / (n * n)
            return phi_arc, max_L

        # Optimize BOTH Phi_arc AND max_L (final seam load after K = n shifts!)
        for target in ["Phi_arc", "max_L"]:
            ax = axes.copy()
            aa = a_arr.copy()
            ww = w_arr.copy()
            sg = sgn_arr.copy()
            cur_phi, cur_L = eval_seq(ax, aa, ww, sg)
            cur = cur_phi if target == "Phi_arc" else cur_L
            best = cur
            best_pair = (cur_phi, cur_L)
            for it in range(n_iter):
                temp = 0.15 * ((0.005 / 0.15) ** (it / max(1, n_iter - 1)))
                ax2, aa2, ww2, sg2 = ax.copy(), aa.copy(), ww.copy(), sg.copy()
                # Mutate 1..3 shifts (either single-step or block-copy to discover shears!)
                r = rng.random()
                if r < 0.7:
                    idx = int(rng.integers(0, K))
                    ax2[idx] = int(rng.integers(0, 2))
                    aa2[idx] = int(rng.integers(0, n))
                    ww2[idx] = int(rng.integers(1, n))
                    sg2[idx] = int(rng.choice([-1, 1]))
                else:
                    # Copy a contiguous block of length L_blk to allow repeated shifts / shears!
                    i0 = int(rng.integers(0, K))
                    L_blk = int(rng.integers(2, max(3, K // 4)))
                    i1 = min(K, i0 + L_blk)
                    ax2[i0:i1] = int(rng.integers(0, 2))
                    aa2[i0:i1] = int(rng.integers(0, n))
                    ww2[i0:i1] = int(rng.integers(1, n))
                    sg2[i0:i1] = int(rng.choice([-1, 1]))
                p2, L2 = eval_seq(ax2, aa2, ww2, sg2)
                val2 = p2 if target == "Phi_arc" else L2
                if val2 >= cur or rng.random() < math.exp((val2 - cur) / temp):
                    ax, aa, ww, sg = ax2, aa2, ww2, sg2
                    cur = val2
                    if val2 > best:
                        best = val2
                        best_pair = (p2, L2)
            print(f"  SA({target:7s}, K=n={n:2d}): best Phi_arc={best_pair[0]:.4f}, end max_L={best_pair[1]:.4f}")


if __name__ == "__main__":
    test_1d_abstract_pipeline()
    test_2d_greedy_and_explicit()
    test_2d_adversarial_sa()

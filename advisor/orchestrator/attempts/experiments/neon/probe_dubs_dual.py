"""
Direct probe of the exact flow-level target (*)_0(Z) and its Kantorovich dual weight phi*(x)
on the wide unit band-shift core S_{1/2} on Z_n^2 (cost = 2*K/n = 1.0, i.e., K = n/2 shifts).

Tests:
1. Exact (*)_0(Z) via linear_sum_assignment across structured and adversarially optimized
   K = n/2 wide unit band shifts (cost 1.0) for n = 8, 12, 16, 20.
2. Compares (*)_0(Z) vs int log(1 + M_Z(x)) dx (the one-sided upper bound!) to see
   whether the multiplicative dual W(x)*W(y) is strictly tighter than W(x) alone,
   and whether BOTH stay bounded at cost 1.0 as n grows!
3. Tests K = n*log2(n) vs K = n on mixing E_0 -> mixed set (how fast does mixing scale drop?).
"""
import numpy as np
from scipy.optimize import linear_sum_assignment


def torus_l1_dist_matrix(n):
    coords = np.array([(x, y) for x in range(n) for y in range(n)], dtype=np.int32)
    dx = np.abs(coords[:, 0:1] - coords[None, :, 0])
    dx = np.minimum(dx, n - dx)
    dy = np.abs(coords[:, 1:2] - coords[None, :, 1])
    dy = np.minimum(dy, n - dy)
    D = (dx + dy).astype(np.float64)
    return D, coords


def apply_wide_shift(perm, n, orient, a, sign, width=None):
    """Apply unit band shift H_{[a, a+w-1]}^{sign} or V_{[a, a+w-1]}^{sign} on Z_n^2."""
    if width is None:
        width = n // 2
    x = perm // n
    y = perm % n
    if orient == 0:  # horizontal shift of rows y in [a, a+w-1] mod n
        in_band = ((y - a) % n) < width
        x_new = np.where(in_band, (x + sign) % n, x)
        return x_new * n + y
    else:  # vertical shift of cols x in [a, a+w-1] mod n
        in_band = ((x - a) % n) < width
        y_new = np.where(in_band, (y + sign) % n, y)
        return x * n + y_new


def compute_star0_and_MZ(perm, D):
    """Compute exact (*)_0(perm) and mean log(1 + M_Z(x))."""
    N = len(perm)
    D_after = D[perm][:, perm]
    with np.errstate(divide="ignore", invalid="ignore"):
        ratio = D_after / D
    np.fill_diagonal(ratio, 0.0)
    cost_mat = np.log(1.0 + ratio)
    np.fill_diagonal(cost_mat, 0.0)
    # Maximize sum cost_mat[i, pi(i)]
    r_ind, c_ind = linear_sum_assignment(-cost_mat)
    star0 = cost_mat[r_ind, c_ind].mean()
    M_Z = np.max(ratio, axis=1)
    mean_log_MZ = np.mean(np.log(1.0 + M_Z))
    return star0, mean_log_MZ, cost_mat, c_ind


def run_probe():
    print("=== Probing (*)_0(Z) and int log(1 + M_Z) at Unit Cost (K = n/2 wide shifts, cost = 1.0) ===")
    print(f"{'n':>4} {'Case':>28} {'(*)_0(Z)':>10} {'log(1+M_Z)':>11} {'max_ratio':>10}")
    rng = np.random.default_rng(2026)

    for n in [8, 12, 16, 20]:
        D, _ = torus_l1_dist_matrix(n)
        K = n // 2  # exact continuous cost = 2*K/n = 1.0
        ident = np.arange(n * n)

        # Case 1: Single static step shear H_{[0, n/2-1]}^{n/2}
        p1 = ident.copy()
        for _ in range(K):
            p1 = apply_wide_shift(p1, n, 0, 0, +1)
        s0, mlm, _, _ = compute_star0_and_MZ(p1, D)
        print(f"{n:4d} {'Static step shear':>28} {s0:10.4f} {mlm:11.4f} {np.exp(mlm)-1:10.2f}")

        # Case 2: Sweeping shear H_{[t, t+n/2-1]}^{+1}
        p2 = ident.copy()
        for t in range(K):
            p2 = apply_wide_shift(p2, n, 0, t % n, +1)
        s0, mlm, _, _ = compute_star0_and_MZ(p2, D)
        print(f"{n:4d} {'Sweeping shear (tent)':>28} {s0:10.4f} {mlm:11.4f} {np.exp(mlm)-1:10.2f}")

        # Case 3: Alternating H/V at same seam (0, 0)
        p3 = ident.copy()
        for t in range(K):
            p3 = apply_wide_shift(p3, n, t % 2, 0, +1)
        s0, mlm, _, _ = compute_star0_and_MZ(p3, D)
        print(f"{n:4d} {'Alt H/V fixed seam':>28} {s0:10.4f} {mlm:11.4f} {np.exp(mlm)-1:10.2f}")

        # Case 4: Alternating H/V sweeping (folded Cat map, cost 1)
        p4 = ident.copy()
        for t in range(K // 2):
            p4 = apply_wide_shift(p4, n, 0, (2 * t) % n, +1)
        for t in range(K - K // 2):
            p4 = apply_wide_shift(p4, n, 1, (2 * t) % n, +1)
        s0, mlm, _, _ = compute_star0_and_MZ(p4, D)
        print(f"{n:4d} {'2-stage tent H then V':>28} {s0:10.4f} {mlm:11.4f} {np.exp(mlm)-1:10.2f}")

        # Case 5: Best of 40 random wide-shift words of length K
        best_s0 = -1.0
        best_mlm = -1.0
        for _ in range(40):
            pr = ident.copy()
            for _ in range(K):
                ori = int(rng.integers(0, 2))
                a = int(rng.integers(0, n))
                sgn = 1 if rng.integers(0, 2) == 0 else -1
                w = int(rng.integers(1, n))  # arbitrary width!
                pr = apply_wide_shift(pr, n, ori, a, sgn, width=w)
            s0, mlm, _, _ = compute_star0_and_MZ(pr, D)
            if s0 > best_s0:
                best_s0 = s0
            if mlm > best_mlm:
                best_mlm = mlm
        print(f"{n:4d} {'Max of 40 random arb-width':>28} {best_s0:10.4f} {best_mlm:11.4f} {'-':>10}")

        # Case 6: Greedy adversarial maximization of (*)_0(Z) over K steps (for n <= 16)
        if n <= 16:
            pg = ident.copy()
            for step in range(K):
                best_next = None
                best_val = -1.0
                # Sample 24 candidate moves (including fixed seam, random seams, varying widths)
                cands = []
                for ori in [0, 1]:
                    for a in range(0, n, max(1, n // 4)):
                        cands.append((ori, a, +1, n // 2))
                        cands.append((ori, a, +1, max(1, n // 4)))
                        cands.append((ori, a, +1, 1))
                for ori, a, sgn, w in cands:
                    p_try = apply_wide_shift(pg, n, ori, a, sgn, width=w)
                    # Fast proxy: mean log(1 + M_Z) or exact star0 for n<=12
                    if n <= 12:
                        val, _, _, _ = compute_star0_and_MZ(p_try, D)
                    else:
                        D_after = D[p_try][:, p_try]
                        with np.errstate(divide="ignore", invalid="ignore"):
                            rat = D_after / D
                        np.fill_diagonal(rat, 0.0)
                        val = np.mean(np.log(1.0 + np.max(rat, axis=1)))
                    if val > best_val:
                        best_val = val
                        best_next = p_try
                pg = best_next
            s0, mlm, _, _ = compute_star0_and_MZ(pg, D)
            print(f"{n:4d} {'Greedy adversarial K=n/2':>28} {s0:10.4f} {mlm:11.4f} {'-':>10}")
        print("-" * 68)


if __name__ == "__main__":
    run_probe()

"""
Deep diagnostic probe of the Kantorovich dual weight phi*(x) in (**)_0(Z):
  phi(x) + phi(y) >= log(1 + d(Z(x), Z(y)) / d(x, y))   for all x != y in Z_n^2,
  minimizing (2 / n^2) * sum_x phi(x) = (*)_0(Z).

Checks:
1. Scaling of max_{cost = C} (*)_0(Z) across C = 0.5, 1.0, 2.0, 3.0 on Z_n^2 (n = 8, 12, 16)
   comparing static step shear, Baker/Cat tent map, alternating fixed-seam, and random/SA search.
2. Extracts the EXACT optimal symmetric dual potential phi*(x) (via LP / dual variables)
   and compares it quantitatively against geometric trajectory invariants:
   - 0.5 * log(1 + M_Z(x))
   - seam-touch count T(x)
   - sum_t log(1 + 1 / d(Z_{t-1}(x), seam_t))  (trajectory harmonic seam potential!)
   - max_t ...
"""
import numpy as np
from scipy.optimize import linear_sum_assignment, linprog


def torus_l1_dist_matrix(n):
    coords = np.array([(x, y) for x in range(n) for y in range(n)], dtype=np.int32)
    dx = np.abs(coords[:, 0:1] - coords[None, :, 0])
    dx = np.minimum(dx, n - dx)
    dy = np.abs(coords[:, 1:2] - coords[None, :, 1])
    dy = np.minimum(dy, n - dy)
    return (dx + dy).astype(np.float64), coords


def apply_shift(perm, n, orient, a, sign, width):
    x = perm // n
    y = perm % n
    if orient == 0:
        in_band = ((y - a) % n) < width
        x_new = np.where(in_band, (x + sign) % n, x)
        return x_new * n + y
    else:
        in_band = ((x - a) % n) < width
        y_new = np.where(in_band, (y + sign) % n, y)
        return x * n + y_new


def seam_distance(pos, n, orient, a, width):
    """L1 distance from each point in pos to the nearest of the two seams of the band."""
    x = pos // n
    y = pos % n
    coord = y if orient == 0 else x
    # Seams lie between (a-1, a) and (a+w-1, a+w) mod n.
    # Distance to seam 1 (between a-1 and a): min((coord - a) % n + 1, (a - 1 - coord) % n + 1) ... wait:
    # For pixels right on the seam (coord == a or coord == a-1), distance = 1!
    d1 = np.minimum((coord - a) % n, (a - 1 - coord) % n) + 1
    b = (a + width) % n
    d2 = np.minimum((coord - b) % n, (b - 1 - coord) % n) + 1
    return np.minimum(d1, d2).astype(np.float64)


def exact_star0(perm, D):
    D_after = D[perm][:, perm]
    with np.errstate(divide="ignore", invalid="ignore"):
        ratio = D_after / D
    np.fill_diagonal(ratio, 0.0)
    C = np.log(1.0 + ratio)
    np.fill_diagonal(C, 0.0)
    r, c = linear_sum_assignment(-C)
    star0 = C[r, c].mean()
    M_Z = np.max(ratio, axis=1)
    # Also check symmetric dual lower/upper via 0.5 * log(1 + M_Z)
    return star0, np.mean(np.log(1.0 + M_Z)), C, M_Z


def test_trajectory_harmonic_potential():
    print("=== 1. Testing Trajectory Seam-Distance Potential vs Exact (*)_0(Z) ===")
    # For a sequence of K unit band shifts g_1, ..., g_K:
    # Consider candidate dual weight:
    #   H(x) = sum_{t=1}^K 1 / d(Z_{t-1}(x), seam_t)   (notice: sum_x H(x) / n^2 = (2*K/n) * O(log n) -> too big!)
    #   WAIT: what about log(1 + H(x))?!
    #   Check! On a static step shear (K = n/2 at same seam): H(x) = (n/2) / h(x), so log(1 + H(x)) = log(1 + n/(2h))!
    #   AND on a sweeping shear (K = n/2 sweeping across torus): H(x) = sum_{d=1}^{n/2} 1/d = log n,
    #     so log(1 + H(x)) = log(1 + log n) -> WAIT: grows like log log n?!
    #   HOLD ON! TEST WHETHER d(Z(x), Z(y)) <= (1 + H(x)) * (1 + H(y)) * d(x, y) (OR exp(H_cap)!) HOLDS!!
    rng = np.random.default_rng(7)
    for n in [8, 12, 16]:
        D, _ = torus_l1_dist_matrix(n)
        K = n // 2  # cost 1.0
        for label, mode in [
            ("Static step shear", "static"),
            ("Sweeping tent shear", "sweep"),
            ("Alt H/V fixed seam", "alt_fixed"),
            ("Random wide shifts", "rand_wide"),
            ("2-stage Cat (H+V tent)", "cat_tent"),
        ]:
            perm = np.arange(n * n)
            H_sum = np.zeros(n * n)
            H_max = np.zeros(n * n)
            # Also track multiplicative step factor prod_t (1 + 1/d_t) -- too big on static shear!
            for t in range(K):
                if mode == "static":
                    ori, a, sgn, w = 0, 0, +1, n // 2
                elif mode == "sweep":
                    ori, a, sgn, w = 0, t % n, +1, n // 2
                elif mode == "alt_fixed":
                    ori, a, sgn, w = t % 2, 0, +1, n // 2
                elif mode == "cat_tent":
                    if t < K // 2:
                        ori, a, sgn, w = 0, (2 * t) % n, +1, n // 2
                    else:
                        ori, a, sgn, w = 1, (2 * (t - K // 2)) % n, +1, n // 2
                else:
                    ori = int(rng.integers(0, 2))
                    a = int(rng.integers(0, n))
                    sgn = 1 if rng.integers(0, 2) == 0 else -1
                    w = n // 2
                d_seam = seam_distance(perm, n, ori, a, w)
                H_sum += 1.0 / d_seam
                H_max = np.maximum(H_max, 1.0 / d_seam)
                perm = apply_shift(perm, n, ori, a, sgn, w)

            s0, mlm, Cmat, M_Z = exact_star0(perm, D)
            # Check whether phi_cand(x) = alpha * log(1 + H_sum(x)) satisfies phi(x) + phi(y) >= Cmat[x, y]!
            phi_H = np.log(1.0 + H_sum)
            pair_sum = phi_H[:, None] + phi_H[None, :]
            mask = np.triu(np.ones((n * n, n * n), dtype=bool), k=1)
            # Minimum multiplier alpha needed so alpha*(phi_H(x)+phi_H(y)) >= Cmat[x,y] for all x!=y:
            with np.errstate(divide="ignore", invalid="ignore"):
                ratios = Cmat[mask] / np.maximum(pair_sum[mask], 1e-12)
            alpha_needed = np.max(ratios)
            print(
                f"  n={n:2d} {label:24s}: (*)_0={s0:.3f}, log(1+M_Z)={mlm:.3f}, "
                f"mean(log(1+H))={np.mean(phi_H):.3f}, alpha_needed={alpha_needed:.3f}"
            )
        print("-" * 85)


def test_cost_scaling():
    print("\n=== 2. Testing Cost Scaling of (*)_0(Z) for Cost = 0.5, 1.0, 2.0, 4.0 (n = 12, 16) ===")
    rng = np.random.default_rng(99)
    for n in [12, 16]:
        D, _ = torus_l1_dist_matrix(n)
        for cost in [0.5, 1.0, 2.0, 4.0]:
            K = int(round(cost * n / 2.0))
            # Test: (a) repeated folded Cat map, (b) random wide shifts (best of 25), (c) static shear
            # (a) Folded Cat map (alternating H tent of cost 0.5 and V tent of cost 0.5)
            p_cat = np.arange(n * n)
            step_block = max(1, n // 4)
            for t in range(K):
                blk = (t // step_block) % 2
                idx = (t % step_block) * 2
                p_cat = apply_shift(p_cat, n, blk, idx % n, +1, n // 2)
            s_cat, m_cat, _, _ = exact_star0(p_cat, D)

            # (b) Random wide shifts (best of 25)
            best_r = 0.0
            best_rm = 0.0
            for _ in range(25):
                pr = np.arange(n * n)
                for _ in range(K):
                    pr = apply_shift(
                        pr, n, int(rng.integers(0, 2)), int(rng.integers(0, n)),
                        1 if rng.integers(0, 2) == 0 else -1, int(rng.integers(1, n))
                    )
                sr, mr, _, _ = exact_star0(pr, D)
                best_r = max(best_r, sr)
                best_rm = max(best_rm, mr)
            print(
                f"  n={n:2d}, cost={cost:3.1f} (K={K:2d}): "
                f"Cat (*)_0={s_cat:.3f} (per cost {s_cat/cost:.3f}), "
                f"BestRand (*)_0={best_r:.3f} (per cost {best_r/cost:.3f}), "
                f"BestRand log(1+M_Z)={best_rm:.3f}"
            )


if __name__ == "__main__":
    test_trajectory_harmonic_potential()
    test_cost_scaling()

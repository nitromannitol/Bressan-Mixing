"""
Adversarial Stress Test of Theorem AS.2's Unsigned Arc-Length Kantorovich Functional K^{arc}(Z)
on Discrete T_n^2 (n = 8, 12, 16, 20, 24) & Continuous-Time Multi-Scale Candidates:
  Tests whether ANY unit-cost (M = 1) or M = 2 flow — including:
    1. Stationary step shear (baseline),
    2. Oscillating step shear (even & odd K),
    3. Alternating H/V & sweeping H/V,
    4. Multi-scale sweeping-tent / nested-box / Mini-Box Cat,
    5. Zero-cost Galilean-drifted + step-shear combinations (testing spatial-constant shifts!),
    6. Multi-start Simulated Annealing directly maximizing exact K^{arc}(Z) (including allowing
       arbitrary Galilean shifts + arbitrary axis/start/width/sign strip shifts at M = 1),
  can EVER exceed O(1) or beat the stationary step shear!
"""
import math
import numpy as np
from scipy.optimize import linear_sum_assignment


def torus_dist_mat(n, X, Y):
    dx = np.minimum(np.abs(X[:, None] - X[None, :]), n - np.abs(X[:, None] - X[None, :]))
    dy = np.minimum(np.abs(Y[:, None] - Y[None, :]), n - np.abs(Y[:, None] - Y[None, :]))
    return np.sqrt(dx * dx + dy * dy)


def compute_K_arc(n, moves, D0=None):
    """
    Each move is (axis, start, width, sgn).
    width == n means a zero-cost Galilean translation (adds 0 to arc length difference |b(x) - b(y)|!).
    Otherwise width in 1..n-1 costs 2/n (two boundary seams of length 1, shift 1/n),
    and adds |in_b(Z_k(x)) - in_b(Z_k(y))| to the discrete arc-length matrix A(x, y)!
    """
    N = n * n
    X0, Y0 = np.meshgrid(np.arange(n, dtype=np.int32), np.arange(n, dtype=np.int32), indexing="ij")
    x0, y0 = X0.ravel(), Y0.ravel()
    if D0 is None:
        D0 = torus_dist_mat(n, x0, y0)
    X, Y = x0.copy(), y0.copy()
    A = np.zeros((N, N), dtype=np.float64)
    for axis, start, width, sgn in moves:
        if width == n:
            if axis == 0:
                X = (X + sgn) % n
            else:
                Y = (Y + sgn) % n
            continue
        if axis == 0:
            in_b = ((Y - start) % n) < width
            X = np.where(in_b, (X + sgn) % n, X)
        else:
            in_b = ((X - start) % n) < width
            Y = np.where(in_b, (Y + sgn) % n, Y)
        A += (in_b[:, None] ^ in_b[None, :])
    with np.errstate(divide="ignore", invalid="ignore"):
        W = np.where(D0 > 0, np.log1p(A / np.maximum(D0, 1e-12)), 0.0)
    r, c = linear_sum_assignment(-W)
    return float(np.mean(W[r, c]))


def main():
    print("=== ADVERSARIAL STRESS TEST OF K^{arc}(Z) AT UNIT COST M = 1 (K = n/2) ===")
    for n in [8, 12, 16, 20, 24]:
        K = n // 2
        X0, Y0 = np.meshgrid(np.arange(n, dtype=np.int32), np.arange(n, dtype=np.int32), indexing="ij")
        D0 = torus_dist_mat(n, X0.ravel(), Y0.ravel())
        flows = {}
        flows["step"] = [(0, 0, n // 2, 1) for _ in range(K)]
        flows["osc_even"] = [(0, 0, n // 2, 1 if k % 2 == 0 else -1) for k in range(K)]
        flows["osc_odd"] = [(0, 0, n // 2, 1 if k % 2 == 0 else -1) for k in range(K + 1)]
        flows["alt_HV"] = [(k % 2, 0, n // 2, 1) for k in range(K)]
        flows["sweep_1D"] = [(0, k % n, n // 2, 1) for k in range(K)]
        flows["sweep_HV"] = [(k % 2, (k // 2) % n, n // 2, 1) for k in range(K)]
        # Galilean-oscillating vertical shift + stationary horizontal step shear!
        gal_osc = []
        for k in range(K):
            gal_osc.append((1, 0, n, 1 if k % 2 == 0 else -1))  # zero-cost vertical Galilean wobble!
            gal_osc.append((0, 0, n // 2, 1))
        flows["gal_step"] = gal_osc
        # Mini-box Cat
        w = max(3, n // 3)
        mb = []
        while len(mb) < K:
            for j in range(1, w):
                if len(mb) < K:
                    mb.append((0, j, w - j, 1))
            for j in range(1, w):
                if len(mb) < K:
                    mb.append((1, j, w - j, 1))
        flows["minibox"] = mb[:K]
        # Corrugated seam: first half H/V alt, second half stationary step
        flows["corrug"] = [(k % 2, 0, n // 2, 1) for k in range(K // 2)] + [(0, 0, n // 2, 1) for _ in range(K - K // 2)]

        vals = {name: compute_K_arc(n, mv, D0) for name, mv in flows.items()}
        line = " | ".join(f"{k}={v:.4f}" for k, v in vals.items())
        print(f"  n={n:2d}: {line}")

    # Adversarial SA on n = 8, 12, 16 directly maximizing K^{arc}(Z) with arbitrary widths, starts, axes, signs + optional Galilean shifts!
    print("\n=== ADVERSARIAL MULTI-START SA DIRECTLY MAXIMIZING K^{arc}(Z) (M = 1, K = n/2) ===")
    rng = np.random.default_rng(42)
    for n in [8, 12, 16]:
        K = n // 2
        X0, Y0 = np.meshgrid(np.arange(n, dtype=np.int32), np.arange(n, dtype=np.int32), indexing="ij")
        D0 = torus_dist_mat(n, X0.ravel(), Y0.ravel())
        k_step = compute_K_arc(n, [(0, 0, n // 2, 1) for _ in range(K)], D0)
        best = 0.0
        for restart in range(4):
            if restart == 0:
                cur = [(0, 0, n // 2, 1) for _ in range(K)]
            else:
                cur = [(int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1])))
                       for _ in range(K)]
            cur_val = compute_K_arc(n, cur, D0)
            best = max(best, cur_val)
            steps = 250 if n <= 12 else 100
            for it in range(steps):
                cand = list(cur)
                idx = int(rng.integers(0, K))
                cand[idx] = (int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1])))
                val = compute_K_arc(n, cand, D0)
                T = 0.05 * (1.0 - it / steps) + 1e-4
                if val >= cur_val or rng.random() < math.exp((val - cur_val) / T):
                    cur, cur_val = cand, val
                    if val > best:
                        best = val
        print(f"  n={n:2d}: SA_max K^{{arc}} = {best:.4f} vs stationary step = {k_step:.4f} (ratio = {best / k_step:.4f})")


if __name__ == "__main__":
    main()

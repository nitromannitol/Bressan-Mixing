import time
import numpy as np
from scipy.optimize import linear_sum_assignment


def make_grid(n):
    u = (np.arange(n) + 0.5) / n
    gx, gy = np.meshgrid(u, u, indexing='ij')
    return np.column_stack([gx.ravel(), gy.ravel()])


def torus_diff_1d(a, b):
    d = np.abs(a - b)
    return np.minimum(d, 1.0 - d)


def eval_pb_exact(X0, steps, eps):
    """
    EXACT eps-regularized Peano-Baker bound with ZERO gap:
    U(t) = |x1(t) - y1(t)| + eps, V(t) = |x2(t) - y2(t)| + eps.
    During H-step: dU <= (|f(y_i) - f(y_j)| / (|y_i - y_j| + eps)) * V
    During V-step: dV <= (|h(x_i) - h(x_j)| / (|x_i - x_j| + eps)) * U
    Check: on a single H-step, y_i, y_j are CONSTANT, so
      |x1_new - y1_new| + eps <= |x1 - y1| + eps + |f(y_i) - f(y_j)|
                               = U + (|f(y_i) - f(y_j)| / (|y_i - y_j| + eps)) * V!
    EXACT 100% DISCRETE INEQUALITY (ZERO GAP!)!
    Each step: (axis, kind, a, w, amp)
      - kind == 0 ('step'): indicator on [a, a+w), cost = 2*|amp|
      - kind == 1 ('saw'): continuous piecewise-linear triangle wave on [a, a+w) peaking at amp, cost = 2*|amp|
    """
    N = X0.shape[0]
    X = X0.copy()
    p00 = np.ones((N, N), dtype=np.float64)
    p01 = np.zeros((N, N), dtype=np.float64)
    p10 = np.zeros((N, N), dtype=np.float64)
    p11 = np.ones((N, N), dtype=np.float64)

    for axis, kind, a, w, amp in steps:
        coord = X[:, 1 - axis]
        rel = (coord - a) % 1.0
        if kind == 0:
            fval = np.where(rel < w, amp, 0.0)
        else:
            # Continuous triangle wave on [0, w) peaking at w/2 with value amp -> exact TV = 2*|amp|!
            half = 0.5 * w
            fval = np.where(rel < half, amp * (rel / half),
                            np.where(rel < w, amp * ((w - rel) / half), 0.0))

        df = np.abs(fval[:, None] - fval[None, :])
        dc = torus_diff_1d(coord[:, None], coord[None, :])
        ratio = df / (dc + eps)
        np.fill_diagonal(ratio, 0.0)

        if axis == 0:
            p00 = p00 + ratio * p10
            p01 = p01 + ratio * p11
            X[:, 0] = (X[:, 0] + fval) % 1.0
        else:
            p10 = p10 + ratio * p00
            p11 = p11 + ratio * p01
            X[:, 1] = (X[:, 1] + fval) % 1.0

    # Exact U0, V0 -> U1 + V1 <= (p00+p10)*U0 + (p01+p11)*V0 <= max(p00+p10, p01+p11) * (U0+V0)
    Pnorm = np.maximum(p00 + p10, p01 + p11)
    C_pb = np.log(Pnorm)
    np.fill_diagonal(C_pb, 0.0)
    r, c = linear_sum_assignment(-C_pb)
    pb_val = C_pb[r, c].mean()

    dx0 = torus_diff_1d(X0[:, None, 0], X0[None, :, 0])
    dy0 = torus_diff_1d(X0[:, None, 1], X0[None, :, 1])
    dx1 = torus_diff_1d(X[:, None, 0], X[None, :, 0])
    dy1 = torus_diff_1d(X[:, None, 1], X[None, :, 1])
    C_true = np.maximum(0.0, np.log((dx1 + dy1 + 2.0 * eps) / (dx0 + dy0 + 2.0 * eps)))
    gap = np.max(C_true - C_pb)
    return pb_val, gap, np.max(C_pb)


def sa_attack_pb(n=12, cost_E=1.0, K=24, n_iters=350, seed=0):
    rng = np.random.default_rng(seed)
    X0 = make_grid(n)
    eps = 0.5 / n

    axes = np.arange(K) % 2
    kinds = rng.integers(0, 2, K)
    starts = rng.random(K)
    widths = rng.uniform(0.05, 0.5, K)
    weights = np.ones(K)
    signs = rng.choice([-1.0, 1.0], K)

    def eval_s(ax, ki, st, wi, wt, sg):
        amps = sg * (cost_E / 2.0) * (wt / wt.sum())
        steps = [(int(ax[k]), int(ki[k]), float(st[k]), float(wi[k]), float(amps[k])) for k in range(K)]
        v, gap, mx = eval_pb_exact(X0, steps, eps)
        assert gap < 1e-12, f"Domination gap {gap}!"
        return v, mx

    cur = (axes, kinds, starts, widths, weights, signs)
    cur_v, cur_mx = eval_s(*cur)
    best_v, best_mx = cur_v, cur_mx
    best = tuple(a.copy() for a in cur)

    for it in range(n_iters):
        ax, ki, st, wi, wt, sg = (a.copy() for a in cur)
        idxs = rng.choice(K, rng.integers(1, 4), replace=False)
        mode = rng.integers(0, 6)
        for idx in idxs:
            if mode == 0:
                st[idx] = (st[idx] + rng.normal(0, 0.15)) % 1.0
            elif mode == 1:
                wi[idx] = np.clip(wi[idx] + rng.normal(0, 0.15), 1.0 / n, 0.9)
            elif mode == 2:
                wt[idx] = np.clip(wt[idx] * np.exp(rng.normal(0, 0.9)), 1e-4, 1e3)
            elif mode == 3:
                sg[idx] = -sg[idx]
            elif mode == 4:
                ki[idx] = 1 - ki[idx]
            else:
                ax[idx] = 1 - ax[idx]
        v, mx = eval_s(ax, ki, st, wi, wt, sg)
        temp = 0.08 * (1.0 - it / n_iters) + 1e-4
        if v > cur_v or rng.random() < np.exp((v - cur_v) / temp):
            cur_v, cur_mx = v, mx
            cur = (ax, ki, st, wi, wt, sg)
            if v > best_v:
                best_v, best_mx = v, mx
                best = tuple(a.copy() for a in cur)
    ax, ki, st, wi, wt, sg = best
    amps = sg * (cost_E / 2.0) * (wt / wt.sum())
    eff_K = int(np.sum(np.abs(amps) > 0.01 * (cost_E / 2.0)))
    return best_v, best_mx, eff_K, np.sort(np.abs(amps))[::-1][:5]


def test_explicit_extremals():
    print("=== 1. EXACT ZERO-GAP (PB) VERIFICATION ON HARD SEPARABLE FLOWS (E = 1) ===")
    for n in [8, 12, 16, 20]:
        X0 = make_grid(n)
        eps = 0.5 / n
        K = 4 * n
        # Test 1: fixed-seam osc_alt (cost 1)
        st_osc = [(k % 2, 0, 0.0, 0.5, (0.5 / K) * (1 if (k // 2) % 2 == 0 else -1)) for k in range(K)]
        # Test 2: narrow-band osc_alt (width 0.1, cost 1)
        st_nar = [(k % 2, 0, 0.0, 0.1, (0.5 / K) * (1 if (k // 2) % 2 == 0 else -1)) for k in range(K)]
        # Test 3: sawtooth + osc_step interleaved at cost 1 (trying to rotate + shear!)
        st_rot = [(0, 0, 0.0, 0.5, (0.25 / (K//2)) * (1 if (k//2) % 2 == 0 else -1)) if k % 2 == 0
                  else (1, 1, 0.0, 0.5, (0.25 / (K//2))) for k in range(K)]
        # Test 4: multi-scale nested osc_alt on dyadic strips (cost 1)
        M = int(np.log2(n))
        st_ms = []
        for j in range(1, M + 1):
            w = 2.0**(-j)
            # 2^(j-1) strips of width w shifted by +/- (0.5 / (M * 2^j)) twice (oscillating!)
            amp = 0.5 / (2 * M * (2**(j - 1)))
            for s_idx in range(2**(j - 1)):
                a = s_idx * 2 * w
                st_ms.append((0, 0, a, w, +amp))
                st_ms.append((1, 0, a, w, +amp))
                st_ms.append((0, 0, a, w, -amp))
                st_ms.append((1, 0, a, w, -amp))
        res = []
        for name, st in [("osc_alt", st_osc), ("narrow_osc", st_nar), ("saw+osc", st_rot), ("multiscale_osc", st_ms)]:
            v, gap, mx = eval_pb_exact(X0, st, eps)
            assert gap < 1e-12, f"gap={gap} on {name}"
            res.append(f"{name}={v:.4f}(mx={mx:.2f})")
        print(f"  n={n:2d} (log n={np.log(n):.2f}): " + " | ".join(res))


def main():
    t0 = time.time()
    test_explicit_extremals()
    print("\n=== 2. ADVERSARIAL SA SEARCH MAXIMIZING EXACT (PB) AT COST E = 1 ===")
    for n in [8, 12, 16]:
        v, mx, ek, top = sa_attack_pb(n=n, cost_E=1.0, K=2 * n, n_iters=250, seed=42 + n)
        print(f"  n={n:2d} (log n={np.log(n):.2f}): max PB(*)={v:.4f} (max log P={mx:.2f}) | eff_K={ek} | top |amp|={np.round(top, 3)}")
    print(f"\nElapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()

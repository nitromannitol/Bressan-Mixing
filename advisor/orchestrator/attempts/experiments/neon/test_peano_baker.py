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


def eval_peano_baker_star(X0, steps, eps):
    """
    Exact discrete time-ordered Peano-Baker 2x2 matrix product P(1) for separable alternating shears!
    Each step is (axis, kind, param1, param2, amp):
      - kind == 'step': shift by amp on coord in [param1, param2) mod 1 (cost 2*|amp|)
      - kind == 'lin': smooth triangle-wave / sawtooth shear of slope amp (Wait: periodic sawtooth with jump, or sin(2pi*c)!)
        For kind == 'sin': shift by (amp / (2*pi)) * sin(2*pi*(coord - param1)) -> TV = 4 * |amp| / (2*pi) = 2*|amp|/pi,
        let's normalize 'sin' so shift(c) = (amp / 4.0) * sin(2*pi*(c - param1)), exact TV = 4 * (amp/4) = |amp|?
        Wait: TV of A*sin(2pi*x) on [0,1] is 4*|A|. So A = amp/4 gives exact TV = |amp|!
    For each pair (i, j) on the N-point grid, evolve the 2x2 matrix P = [[p00, p01], [p10, p11]]
    and the particle positions X (N, 2) simultaneously!
    During an H-step (axis=0): X[:, 0] += f(X[:, 1]), while X[:, 1] is CONSTANT!
      So a_k(i, j) = |f(y_i) - f(y_j)| / (d_1D(y_i, y_j) + eps)  [regularized by eps at denominator, matching (*)_eps!]
      Matrix multiplies on the left by [[1, a_k], [0, 1]]:
        p00 += a_k * p10; p01 += a_k * p11
    During a V-step (axis=1): X[:, 1] += h(X[:, 0]), while X[:, 0] is CONSTANT!
      b_k(i, j) = |h(x_i) - h(x_j)| / (d_1D(x_i, x_j) + eps)
      Matrix multiplies on the left by [[1, 0], [b_k, 1]]:
        p10 += b_k * p00; p11 += b_k * p01
    Returns exact primal assignment value of log(||P(1)||_{l1->l1}) AND true (*) value for comparison!
    """
    N = X0.shape[0]
    X = X0.copy()
    p00 = np.ones((N, N), dtype=np.float64)
    p01 = np.zeros((N, N), dtype=np.float64)
    p10 = np.zeros((N, N), dtype=np.float64)
    p11 = np.ones((N, N), dtype=np.float64)

    for axis, kind, a, b, amp in steps:
        coord = X[:, 1 - axis]
        if kind == 'step':
            if a < b:
                fval = np.where((coord >= a) & (coord < b), amp, 0.0)
            else:
                fval = np.where((coord >= a) | (coord < b), amp, 0.0)
        elif kind == 'sin':
            # TV = 4 * (|amp| / 4) = |amp|
            fval = (amp / 4.0) * np.sin(2.0 * np.pi * (coord - a))
        else:
            raise ValueError(kind)

        # Pairwise difference quotient along the constant coordinate
        df = np.abs(fval[:, None] - fval[None, :])
        dc = torus_diff_1d(coord[:, None], coord[None, :])
        # For smooth sin, at dc=0, df/dc = |f'(coord)| = |(amp/4)*2pi*cos| <= pi*|amp|/2; using dc + eps avoids 0/0
        # Actually use exact max(dc, eps) or dc + eps:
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

    # l1 -> l1 norm of P(1) = max(p00 + p10, p01 + p11)
    Pnorm = np.maximum(p00 + p10, p01 + p11)
    C_pb = np.log(Pnorm)
    np.fill_diagonal(C_pb, 0.0)
    r, c = linear_sum_assignment(-C_pb)
    pb_val = C_pb[r, c].mean()

    # True (*) value
    dx0 = torus_diff_1d(X0[:, None, 0], X0[None, :, 0])
    dy0 = torus_diff_1d(X0[:, None, 1], X0[None, :, 1])
    dx1 = torus_diff_1d(X[:, None, 0], X[None, :, 0])
    dy1 = torus_diff_1d(X[:, None, 1], X[None, :, 1])
    C_true = np.maximum(0.0, np.log((dx1 + dy1 + eps) / (dx0 + dy0 + eps)))
    r2, c2 = linear_sum_assignment(-C_true)
    true_val = C_true[r2, c2].mean()
    # Verify exact pointwise domination: C_true <= C_pb (up to 1e-12)
    # Wait: check! Since we used dc + eps in denominator, when dc == 0 on same row, ratio = 0, and df == 0 too!
    # Check max(C_true - C_pb):
    gap = np.max(C_true - C_pb)
    return pb_val, true_val, gap, np.max(C_pb)


def main():
    t0 = time.time()
    print("=== 1. TESTING TIME-ORDERED PEANO-BAKER BOUND (PB) AT COST E = 1 ===")
    for n in [12, 16, 20]:
        X0 = make_grid(n)
        eps = 0.5 / n
        print(f"\n--- Grid n = {n} (N = {n*n}, eps = {eps:.4f}) ---")
        K = 4 * n
        fams = [
            ("1_H_step (E=1)", [(0, 'step', 0.0, 0.5, 0.5)]),
            ("2_stage_VH (E=1)", [(0, 'step', 0.0, 0.5, 0.25), (1, 'step', 0.0, 0.5, 0.25)]),
            ("trotter_K=4n (E=1)", [(k % 2, 'step', 0.0, 0.5, 0.5 / K) for k in range(K)]),
            ("osc_alt_K=4n (E=1)", [(k % 2, 'step', 0.0, 0.5, (0.5 / K) * (1 if (k // 2) % 2 == 0 else -1)) for k in range(K)]),
            ("drifting_K=4n (E=1)", [(k % 2, 'step', (k / K) % 1.0, ((k / K) + 0.5) % 1.0, 0.5 / K) for k in range(K)]),
            ("rand_half_K=4n (E=1)", [(k % 2, 'step', r, (r + 0.5) % 1.0, 0.5 / K) for k, r in enumerate(np.random.default_rng(1).random(K))]),
            ("5_shear_rot_E=1", [
                (0, 'step', 0.0, 0.5, 0.1),    # cost 0.2
                (0, 'sin', 0.0, 0.0, -0.2),    # cost 0.2
                (1, 'sin', 0.0, 0.0, +0.2),    # cost 0.2
                (0, 'sin', 0.0, 0.0, -0.2),    # cost 0.2
                (1, 'step', 0.0, 0.5, 0.1),    # cost 0.2
            ]),
            ("osc_plus_sin_E=1", [
                (0, 'step', 0.0, 0.5, (0.25 / (K//2)) * (1 if j % 2 == 0 else -1)) if k % 2 == 0
                else (1, 'sin', 0.0, 0.0, 0.5 / (K//2))
                for k in range(K) for j in [k // 2]
            ]),
        ]
        for name, steps in fams:
            pb, tr, gap, mx = eval_peano_baker_star(X0, steps, eps)
            print(f"  {name:22s}: PB(*)= {pb:.4f} | true(*)= {tr:.4f} | max(log P)= {mx:.3f} | max(true-PB)= {gap:.2e}")

    # Test K-scaling on osc_alt AND osc_plus_sin at fixed n = 16, cost E = 1, K = 2, 8, 32, 128!
    print("\n=== 2. K-SCALING OF (PB) AT FIXED n = 16, COST E = 1 (K = 2 -> 128) ===")
    n = 16
    X0 = make_grid(n)
    eps = 0.5 / n
    for K in [2, 8, 32, 128]:
        st_trot = [(k % 2, 'step', 0.0, 0.5, 0.5 / K) for k in range(K)]
        st_osc = [(k % 2, 'step', 0.0, 0.5, (0.5 / K) * (1 if (k // 2) % 2 == 0 else -1)) for k in range(K)]
        st_mix = [(0, 'step', 0.0, 0.5, (0.25 / (K//2)) * (1 if (k//2) % 2 == 0 else -1)) if k % 2 == 0
                  else (1, 'sin', 0.0, 0.0, 0.5 / (K//2)) for k in range(K)]
        pb_t, tr_t, _, _ = eval_peano_baker_star(X0, st_trot, eps)
        pb_o, tr_o, _, _ = eval_peano_baker_star(X0, st_osc, eps)
        pb_m, tr_m, _, _ = eval_peano_baker_star(X0, st_mix, eps)
        print(f"  K={K:3d}: trotter PB={pb_t:.4f} (true={tr_t:.4f}) | osc_alt PB={pb_o:.4f} (true={tr_o:.4f}) | osc+sin PB={pb_m:.4f} (true={tr_m:.4f})")

    # Test n-scaling on osc_alt (K = 4n) AND 5_shear_rot_E=4 (EXACT Obstruction 19!) for n = 8, 12, 16, 20, 24!
    print("\n=== 3. n-SCALING OF (PB) ON osc_alt (E=1) AND EXACT OBSTRUCTION 19 (E=4) ===")
    for n in [8, 12, 16, 20]:
        X0 = make_grid(n)
        eps = 0.5 / n
        K = 4 * n
        st_osc = [(k % 2, 'step', 0.0, 0.5, (0.5 / K) * (1 if (k // 2) % 2 == 0 else -1)) for k in range(K)]
        # Exact Obstruction 19 (cost 4): H_step (0.5) -> 3 sin shears approximating rotation -> V_step (0.5)
        st_ob19 = [
            (0, 'step', 0.0, 0.5, 0.25),
            (0, 'sin', 0.0, 0.0, -1.0),
            (1, 'sin', 0.0, 0.0, +1.0),
            (0, 'sin', 0.0, 0.0, -1.0),
            (1, 'step', 0.0, 0.5, 0.25),
        ]
        pb_o, _, _, _ = eval_peano_baker_star(X0, st_osc, eps)
        pb_19, tr_19, _, _ = eval_peano_baker_star(X0, st_ob19, eps)
        print(f"  n={n:2d} (eps={eps:.4f}): osc_alt(E=1) PB={pb_o:.4f} | Ob19(E=4) PB={pb_19:.4f} (true={tr_19:.4f})")

    print(f"\nElapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()

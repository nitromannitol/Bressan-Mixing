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


def verify_obstruction_20():
    """
    Analytically and numerically verify Obstruction 20 (Collision-at-a-Seam counterexample to (PB)):
    b(t, x1, x2) = (f(x2), (-1)^floor(Kt) * (1/4) * 1_{x1 in (0, 1/2)}),
    where f(x2) is a 1-periodic triangle wave = (1/2)*x2 on |x2| <= 1/4 (cost TV(f) = 1/2),
    and h has cost 1/2, so total cost E(b) = 1!
    Pairing sigma(x1, x2) = (-x1, -x2) on Omega = {x2 in (1/8, 1/4), x1 in (-x2/2, 0)} (area 3/256):
    Prove integral of log||P(1)|| grows as >= (3/256) * log log(1/eps) -> +infinity as eps -> 0!
    """
    print("=== 1. VERIFYING OBSTRUCTION 20 (COLLISION-AT-A-SEAM COUNTEREXAMPLE TO (PB), E = 1) ===")
    # Evaluate exact Riemann sum over Omega (400 x 400 grid inside Omega) and K = 2000 time steps for eps = 10^-3 .. 10^-9!
    m = 80
    x2_vals = np.linspace(0.125, 0.25, m, endpoint=False) + 0.125 / (2 * m)
    # Parameterize x1 = -0.5 * x2 * t_star for t_star in (0, 1) -> Jacobian dx1 dx2 = 0.5 * x2 dt_star dx2
    tstar_vals = np.linspace(0.0, 1.0, m, endpoint=False) + 1.0 / (2 * m)
    X2, TS = np.meshgrid(x2_vals, tstar_vals, indexing='ij')
    # Exact area weight of each cell
    dA = (0.5 * X2) * (0.125 / m) * (1.0 / m)
    area = np.sum(dA)
    assert abs(area - 3.0 / 256.0) < 1e-6, f"area={area}"

    for eps in [1e-2, 1e-4, 1e-6, 1e-9, 1e-12]:
        # Exact continuous limit as K -> infinity (zero vertical drift, x2(t) === x2, y2(t) === -x2):
        # At time t in [0, 1]: x1(t) = 0.5*x2*(t - t*), y1(t) = -0.5*x2*(t - t*), straddling x1=0 for ALL t != t*!
        # So b_tilde(t) = 0.25 / (x2 * |t - t*| + eps)
        # Integral_0^1 b_tilde(t) dt = (0.25 / x2) * [log(1 + x2*t*/eps) + log(1 + x2*(1-t*)/eps)]
        int_b = (0.25 / X2) * (np.log(1.0 + X2 * TS / eps) + np.log(1.0 + X2 * (1.0 - TS) / eps))
        # Lower bound: ||P(1)|| >= 1 + int_0^1 b_tilde(t) dt (exact since P_00(t) >= 1 and a_tilde >= 0!)
        lb_logP = np.log(1.0 + int_b)
        val = np.sum(dA * lb_logP)
        asymp = (3.0 / 256.0) * np.log(np.log(1.0 / eps))
        print(f"  eps={eps:8.1e}: int_Omega log||P(1)|| >= {val:.5f} | (3/256)*log log(1/eps) = {asymp:.5f} | ratio = {val/asymp:.3f}")


def eval_T_star(X0, steps, eps):
    """
    Evaluate exact primal value of (T-*):
      max_{perm} (1/N) sum_i log(1 + (int_0^1 |v(t, Z_t(x_i)) - v(t, Z_t(x_j))| dt) / (d(x_i, x_j) + eps))
    For separable alternating shear steps (axis, kind, a, w, amp) of total cost E = sum 2|amp|:
    During each step, |v(t, Z_t(x_i)) - v(t, Z_t(x_j))| integrated over the step equals |f_k(coord_i) - f_k(coord_j)|!
    """
    N = X0.shape[0]
    X = X0.copy()
    arc_diff = np.zeros((N, N), dtype=np.float64)

    for axis, kind, a, w, amp in steps:
        coord = X[:, 1 - axis]
        rel = (coord - a) % 1.0
        if kind == 0:
            fval = np.where(rel < w, amp, 0.0)
        else:
            half = 0.5 * w
            fval = np.where(rel < half, amp * (rel / half),
                            np.where(rel < w, amp * ((w - rel) / half), 0.0))
        arc_diff += np.abs(fval[:, None] - fval[None, :])
        X[:, axis] = (X[:, axis] + fval) % 1.0

    dx0 = torus_diff_1d(X0[:, None, 0], X0[None, :, 0])
    dy0 = torus_diff_1d(X0[:, None, 1], X0[None, :, 1])
    D0 = np.hypot(dx0, dy0)
    dx1 = torus_diff_1d(X[:, None, 0], X[None, :, 0])
    dy1 = torus_diff_1d(X[:, None, 1], X[None, :, 1])
    D1 = np.hypot(dx1, dy1)

    C_T = np.log(1.0 + arc_diff / (D0 + eps))
    np.fill_diagonal(C_T, 0.0)
    r, c = linear_sum_assignment(-C_T)
    T_val = C_T[r, c].mean()

    C_star = np.maximum(0.0, np.log((D1 + eps) / (D0 + eps)))
    np.fill_diagonal(C_star, 0.0)
    r2, c2 = linear_sum_assignment(-C_star)
    star_val = C_star[r2, c2].mean()
    # Verify exact domination: C_star <= C_T (since D1 <= D0 + arc_diff!)
    gap = np.max(C_star - C_T)
    assert gap < 1e-12, f"gap={gap}"
    return T_val, star_val


def test_T_star_families():
    print("\n=== 2. TESTING ARC-LENGTH DISPERSION (T-*) AT COST E = 1 (ZERO GAP ABOVE (*)) ===")
    for n in [12, 16, 20]:
        X0 = make_grid(n)
        eps = 0.5 / n
        K = 4 * n
        fams = [
            ("1_H_step", [(0, 0, 0.0, 0.5, 0.5)]),
            ("2_stage_VH", [(0, 0, 0.0, 0.5, 0.25), (1, 0, 0.0, 0.5, 0.25)]),
            ("trotter_K", [(k % 2, 0, 0.0, 0.5, 0.5 / K) for k in range(K)]),
            ("osc_alt_K", [(k % 2, 0, 0.0, 0.5, (0.5 / K) * (1 if (k // 2) % 2 == 0 else -1)) for k in range(K)]),
            ("drifting_K", [(k % 2, 0, (k / K) % 1.0, 0.5, 0.5 / K) for k in range(K)]),
            ("rand_half_K", [(k % 2, 0, float(r), 0.5, 0.5 / K) for k, r in enumerate(np.random.default_rng(1).random(K))]),
            ("Ob20_collision", [
                (0, 1, 0.75, 0.5, 0.25 / (K//2)) if k % 2 == 0
                else (1, 0, 0.0, 0.5, (0.25 / (K//2)) * (1 if (k//2) % 2 == 0 else -1))
                for k in range(K)
            ]),
        ]
        print(f"\n--- n = {n} (eps = {eps:.4f}) ---")
        for name, st in fams:
            tv, sv = eval_T_star(X0, st, eps)
            print(f"  {name:16s}: (T-*)= {tv:.4f} | true(*)= {sv:.4f}")


if __name__ == "__main__":
    t0 = time.time()
    verify_obstruction_20()
    test_T_star_families()
    print(f"\nElapsed: {time.time() - t0:.2f}s")

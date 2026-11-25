import time
import numpy as np
from scipy.optimize import linear_sum_assignment, linprog


def torus_dist_matrix(P, Q):
    """Pairwise Euclidean distance on T^2 = [0,1)^2 between P (N,2) and Q (N,2)."""
    dx = np.abs(P[:, None, 0] - Q[None, :, 0])
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(P[:, None, 1] - Q[None, :, 1])
    dy = np.minimum(dy, 1.0 - dy)
    return np.hypot(dx, dy)


def exact_star_value(X0, X1, eps):
    """
    Exact primal value of (*) for discrete map X0 -> X1 on N points:
      max_{perm sigma} (1/N) sum_i log^+((d(X1[i], X1[sigma(i)]) + eps) / (d(X0[i], X0[sigma(i)]) + eps))
    """
    D0 = torus_dist_matrix(X0, X0)
    D1 = torus_dist_matrix(X1, X1)
    C = np.maximum(0.0, np.log((D1 + eps) / (D0 + eps)))
    row_ind, col_ind = linear_sum_assignment(-C)
    val = C[row_ind, col_ind].mean()
    return val, C, col_ind


def exact_dual_phi_lp(C):
    """
    Solve exact dual of symmetric assignment:
      min (1/N) sum_i phi_i  s.t. phi_i + phi_j >= C[i,j] (and phi_i >= 0).
    Using symmetrized LP: since C is symmetric, optimal u = v = phi exists!
    Wait: check dual of max sum_{i,j} C_{ij} X_{ij} s.t. sum_j X_{ij} <= 1/N, sum_i X_{ij} <= 1/N, X >= 0:
    Dual is min (1/N) sum_i (u_i + v_i) s.t. u_i + v_j >= C_{ij}, u, v >= 0.
    By symmetry C_{ij} = C_{ji}, setting phi = (u + v)/2 satisfies phi_i + phi_j >= C_{ij}
    with (2/N) sum_i phi_i = (1/N) sum_i (u_i + v_i) = primal value!
    Here we compute optimal (u, v) via Bellman-Ford / Hungarian dual or scipy linprog for small N.
    Let's extract exact dual potentials from optimal assignment via shortest paths on residual graph!
    """
    N = C.shape[0]
    row_ind, col_ind = linear_sum_assignment(-C)
    # Build reduced cost graph to get exact dual variables u, v:
    # We need u_i + v_j >= C[i, j] with equality at (i, col_ind[i]).
    # Eliminate v_{col_ind[i]} = C[i, col_ind[i]] - u_i:
    # Then u_i - u_k >= C[i, col_ind[k]] - C[k, col_ind[k]] for all i, k!
    # Wait: let w(k -> i) = C[k, col_ind[k]] - C[i, col_ind[k]].
    # We need u_i - u_k >= -w(k -> i) <=> u_k <= u_i + w(k -> i).
    # Equivalently, let y_k = -u_k: y_i <= y_k + w(k -> i).
    # Since assignment is optimal, no negative cycles exist!
    # Run Bellman-Ford from a super-source with y_k = 0 (at most N iterations, vectorized!).
    match_c = C[np.arange(N), col_ind]  # shape (N,)
    # W[k, i] = C[k, col_ind[k]] - C[i, col_ind[k]] = match_c[k] - C[i, col_ind[k]]
    W = match_c[:, None] - C[:, col_ind].T  # W[k, i]
    y = np.zeros(N)
    for _ in range(N):
        y_new = np.minimum(y, np.min(y[:, None] + W, axis=0))
        if np.max(np.abs(y_new - y)) < 1e-12:
            y = y_new
            break
        y = y_new
    u = -y
    v = np.zeros(N)
    v[col_ind] = match_c - u
    # Shift u, v by constant c so min(u) >= 0 and min(v) >= 0?
    # Actually we also know C_{ii} = 0, so u_i + v_i >= 0, and phi = 0.5*(u + v) >= 0 automatically!
    # Wait: check! Since C is symmetric, u_i + v_j >= C_{ij} and u_j + v_i >= C_{ji} = C_{ij}.
    # Adding gives (u_i + v_i)/2 + (u_j + v_j)/2 >= C_{ij}!
    # And for i = j: u_i + v_i >= C_{ii} = 0 => phi_i = (u_i + v_i)/2 >= 0 AUTOMATICALLY!!
    phi = 0.5 * (u + v)
    # Check feasibility & optimality
    viol = np.max(C - (phi[:, None] + phi[None, :]))
    primal = match_c.mean()
    dual = 2.0 * phi.mean()
    return phi, primal, dual, viol


def apply_continuous_alt_shears(X0, steps):
    """
    steps: list of (axis, a, b, shift)
    If axis == 0 (H-shear): x1 += shift if y in [a, b) mod 1
    If axis == 1 (V-shear): x2 += shift if x in [a, b) mod 1
    Exact W^{1,1} cost of one step = 2 * |shift| (for 0 < width < 1).
    """
    X = X0.copy()
    for axis, a, b, shift in steps:
        coord = X[:, 1 - axis]
        if a < b:
            mask = (coord >= a) & (coord < b)
        else:
            mask = (coord >= a) | (coord < b)
        X[mask, axis] = (X[mask, axis] + shift) % 1.0
    return X


def make_grid(n):
    u = (np.arange(n) + 0.5) / n
    gx, gy = np.meshgrid(u, u, indexing='ij')
    return np.column_stack([gx.ravel(), gy.ravel()])


def test_continuous_families():
    print("=== 1. EXACT (*) AND DUAL PHI ON CONTINUOUS ALTERNATING SHEARS (COST E = 1) ===")
    for n in [12, 16, 24]:
        X0 = make_grid(n)
        eps = 0.5 / n
        print(f"\n--- Grid n = {n} (N = {n*n}, eps = {eps:.4f}) ---")
        for name, gen in [
            ("1_H_step (E=1)", lambda: [(0, 0.0, 0.5, 0.5)]),
            ("2_stage_VH (E=1)", lambda: [(0, 0.0, 0.5, 0.25), (1, 0.0, 0.5, 0.25)]),
            ("trotter_K=4n (E=1)", lambda: [(k % 2, 0.0, 0.5, 0.5 / (4 * n)) for k in range(4 * n)]),
            ("drifting_K=4n (E=1)", lambda: [(k % 2, (k / (4 * n)) % 1.0, ((k / (4 * n)) + 0.5) % 1.0, 0.5 / (4 * n)) for k in range(4 * n)]),
            ("rand_half_K=4n (E=1)", lambda: [((k % 2), r, (r + 0.5) % 1.0, 0.5 / (4 * n)) for k, r in enumerate(np.random.default_rng(42).random(4 * n))]),
            ("rand_sign_K=4n (E=1)", lambda: [((k % 2), r, (r + 0.5) % 1.0, (0.5 / (4 * n)) * s) for k, (r, s) in enumerate(zip(np.random.default_rng(43).random(4 * n), np.random.default_rng(44).choice([-1, 1], 4 * n)))]),
            ("multiscale_dyadic (E=1)", lambda: [(k % 2, (k * 0.6180339) % 1.0, ((k * 0.6180339) + 0.5**(1 + (k % 5))) % 1.0, 0.5 / (4 * n)) for k in range(4 * n)]),
            ("baker_like_K=n (E=1)", lambda: [(k % 2, (k % 4) * 0.25, ((k % 4) * 0.25 + 0.5) % 1.0, 0.5 / n) for k in range(n)]),
        ]:
            steps = gen()
            X1 = apply_continuous_alt_shears(X0, steps)
            val, C, _ = exact_star_value(X0, X1, eps)
            if n <= 16:
                phi, primal, dual, viol = exact_dual_phi_lp(C)
                phi_grid = phi.reshape(n, n)
                q50, q90, qmax = np.percentile(phi, [50, 90, 100])
                print(f"  {name:24s}: (*)= {val:.4f} | dual= {dual:.4f} (viol={viol:.1e}) | phi: mean={phi.mean():.4f}, med={q50:.4f}, p90={q90:.4f}, max={qmax:.4f}")
            else:
                print(f"  {name:24s}: (*)= {val:.4f}")


def adversarial_search_star(n=16, cost_E=1.0, K=64, n_iters=600, seed=0):
    """
    Simulated annealing / random-mutation hill climb trying to MAXIMIZE exact (*)
    over ALL K-step continuous alternating shears of fixed total cost E = sum 2|shift| = cost_E!
    Allows arbitrary strip starts, arbitrary strip widths, arbitrary step sizes (fixed total cost)!
    """
    rng = np.random.default_rng(seed)
    X0 = make_grid(n)
    eps = 0.5 / n

    # Parametrize K steps: axis[k], a[k], w[k] in (0.01, 0.5], weight[k] >= 0, sign[k] in {-1, +1}
    # shift[k] = sign[k] * (cost_E / 2) * weight[k] / sum(weight)
    axes = np.arange(K) % 2
    starts = rng.random(K)
    widths = rng.uniform(0.05, 0.5, K)
    weights = np.ones(K)
    signs = rng.choice([-1.0, 1.0], K)

    def eval_state(ax, st, wi, wt, sg):
        shifts = sg * (cost_E / 2.0) * (wt / wt.sum())
        steps = [(int(ax[k]), float(st[k]), float((st[k] + wi[k]) % 1.0), float(shifts[k])) for k in range(K)]
        X1 = apply_continuous_alt_shears(X0, steps)
        val, _, _ = exact_star_value(X0, X1, eps)
        return val

    best_val = eval_state(axes, starts, widths, weights, signs)
    cur_val = best_val
    cur = (axes.copy(), starts.copy(), widths.copy(), weights.copy(), signs.copy())
    best = tuple(arr.copy() for arr in cur)

    for it in range(n_iters):
        ax, st, wi, wt, sg = (arr.copy() for arr in cur)
        # Mutate 1 to 4 steps
        m = rng.integers(1, 5)
        idxs = rng.choice(K, m, replace=False)
        mode = rng.integers(0, 5)
        for idx in idxs:
            if mode == 0:
                st[idx] = (st[idx] + rng.normal(0, 0.15)) % 1.0
            elif mode == 1:
                wi[idx] = np.clip(wi[idx] + rng.normal(0, 0.15), 1.0 / n, 0.5)
            elif mode == 2:
                wt[idx] = np.clip(wt[idx] * np.exp(rng.normal(0, 0.7)), 1e-4, 1e3)
            elif mode == 3:
                sg[idx] = -sg[idx]
            else:
                ax[idx] = 1 - ax[idx]
                st[idx] = rng.random()
                wi[idx] = rng.uniform(1.0 / n, 0.5)
        v = eval_state(ax, st, wi, wt, sg)
        temp = 0.05 * (1.0 - it / n_iters) + 1e-4
        if v > cur_val or rng.random() < np.exp((v - cur_val) / temp):
            cur_val = v
            cur = (ax, st, wi, wt, sg)
            if v > best_val:
                best_val = v
                best = tuple(arr.copy() for arr in cur)
    ax, st, wi, wt, sg = best
    shifts = sg * (cost_E / 2.0) * (wt / wt.sum())
    eff_K = np.sum(np.abs(shifts) > 0.01 * (cost_E / 2.0))
    top_shifts = np.sort(np.abs(shifts))[::-1][:6]
    return best_val, eff_K, top_shifts, wi[np.argsort(np.abs(shifts))[::-1][:6]]


def test_single_step_scaling():
    """Verify A log(1/A) scaling of (*) for a single step shear of height A vs K parallel/alt steps."""
    print("\n=== 2. SINGLE STEP A*log(1/A) VS COMPOSITION OF K STEPS OF HEIGHT 1/(2K) ===")
    n = 24
    X0 = make_grid(n)
    eps = 0.25 / n
    for K in [1, 2, 4, 8, 16, 32]:
        A = 0.5 / K
        # Single step of height A (cost 2A = 1/K)
        X_one = apply_continuous_alt_shears(X0, [(0, 0.0, 0.5, A)])
        v_one, _, _ = exact_star_value(X0, X_one, eps)
        # K alternating steps of height A at fixed seams (total cost 1)
        X_alt = apply_continuous_alt_shears(X0, [(k % 2, 0.0, 0.5, A) for k in range(K)])
        v_alt, _, _ = exact_star_value(X0, X_alt, eps)
        # K alternating steps of height A at random seams (total cost 1)
        rng = np.random.default_rng(100 + K)
        X_rnd = apply_continuous_alt_shears(X0, [(k % 2, r, (r + 0.5) % 1.0, A) for k, r in enumerate(rng.random(K))])
        v_rnd, _, _ = exact_star_value(X0, X_rnd, eps)
        print(f"  K={K:2d} (A={A:.4f}): single_step={v_one:.4f}, K*single={K*v_one:.4f} | alt_fixed={v_alt:.4f} | alt_rand={v_rnd:.4f}")


if __name__ == "__main__":
    t0 = time.time()
    test_continuous_families()
    test_single_step_scaling()
    print("\n=== 3. ADVERSARIAL SA SEARCH MAXIMIZING (*) AT COST E = 1 ===")
    for n in [8, 12, 16]:
        val, eff_K, top_s, top_w = adversarial_search_star(n=n, cost_E=1.0, K=4 * n, n_iters=400, seed=7)
        print(f"  n={n:2d} (eps={0.5/n:.4f}): max (*) found = {val:.4f} | eff_K={eff_K} | top |shift|={np.round(top_s, 3)} | widths={np.round(top_w, 3)}")
    print(f"\nElapsed: {time.time() - t0:.2f}s")

import numpy as np
from scipy.optimize import linear_sum_assignment

def torus_dist_matrix(coords1, coords2):
    # coords1, coords2: shape (M, 2) in [0, 1)^2
    dx = np.abs(coords1[:, None, 0] - coords2[None, :, 0])
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(coords1[:, None, 1] - coords2[None, :, 1])
    dy = np.minimum(dy, 1.0 - dy)
    return np.sqrt(dx * dx + dy * dy)

def eval_star(n, X_coords, eps=None):
    """
    Given bijection X on n x n torus grid (X_coords shape (n^2, 2) in [0,1)^2),
    compute max over permutations pi of (1/n^2) sum_p log^+((d(X(p), X(pi(p))) + eps)/(d(p, pi(p)) + eps)).
    Also return the matching and check Kantorovich dual!
    """
    if eps is None:
        eps = 1.0 / n
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1).reshape(-1, 2)
    D0 = torus_dist_matrix(grid, grid)
    D1 = torus_dist_matrix(X_coords, X_coords)
    C = np.maximum(0.0, np.log((D1 + eps) / (D0 + eps)))
    row_ind, col_ind = linear_sum_assignment(-C)
    val = C[row_ind, col_ind].mean()
    return val, C

def apply_h_shear(coords, f_vals):
    # coords: (M, 2), f_vals: array of length n indexed by floor(y*n)%n
    n = len(f_vals)
    iy = np.floor(coords[:, 1] * n + 1e-9).astype(int) % n
    out = coords.copy()
    out[:, 0] = (out[:, 0] + f_vals[iy]) % 1.0
    return out

def apply_v_shear(coords, g_vals):
    n = len(g_vals)
    ix = np.floor(coords[:, 0] * n + 1e-9).astype(int) % n
    out = coords.copy()
    out[:, 1] = (out[:, 1] + g_vals[ix]) % 1.0
    return out

def tv_periodic(arr):
    return np.sum(np.abs(np.diff(np.append(arr, arr[0]))))

def test_families(n):
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1).reshape(-1, 2)
    print(f"\n=== Grid n={n} (n^2={n*n}) ===")

    # 1. Single step-function shear of cost 1 (shift 1/2 on half-torus)
    f = np.where(np.arange(n) < n // 2, 0.5, 0.0)
    X = apply_h_shear(grid, f)
    val, _ = eval_star(n, X)
    print(f"1. Single step shear (cost={tv_periodic(f):.3f}): L(X) = {val:.4f}, L/cost = {val/tv_periodic(f):.4f}")

    # 2. Small step shear of cost 2*Delta (Delta = 1/n)
    f = np.where(np.arange(n) < n // 2, 1.0 / n, 0.0)
    X = apply_h_shear(grid, f)
    val, _ = eval_star(n, X)
    cost = tv_periodic(f)
    print(f"2. Tiny step shear Delta=1/n (cost={cost:.4f}): L(X) = {val:.4f}, L/cost = {val/cost:.4f}, log(n)={np.log(n):.4f}")

    # 3. Checkerboard mixing cascade (all log2(n) scales, cost ~ 3 log2(n))
    X = grid.copy()
    total_cost = 0.0
    k = 1
    while (1 << k) <= n:
        step = n // (1 << k)
        # horizontal shift on alternating strips of width 2^-k by 2^-(k-1)
        f = np.where((np.arange(n) // step) % 2 == 1, 2.0 / (1 << k), 0.0)
        X = apply_h_shear(X, f)
        total_cost += tv_periodic(f)
        # vertical shift on alternating strips of width 2^-k by 2^-k
        g = np.where((np.arange(n) // step) % 2 == 1, 1.0 / (1 << k), 0.0)
        X = apply_v_shear(X, g)
        total_cost += tv_periodic(g)
        k += 1
    val, _ = eval_star(n, X)
    print(f"3. Full checkerboard cascade (cost={total_cost:.3f}): L(X) = {val:.4f}, L/cost = {val/total_cost:.4f}")

    # 4. Random alternating elementary shears of total cost 1 (K = n//2 steps of shift 1/n, cost 2/n each)
    rng = np.random.default_rng(42)
    best_val = 0.0
    for trial in range(10):
        X = grid.copy()
        total_cost = 0.0
        for step in range(n // 2):
            a, b = sorted(rng.choice(n, 2, replace=False))
            shift = 1.0 / n
            arr = np.zeros(n)
            arr[a:b] = shift
            if step % 2 == 0:
                X = apply_h_shear(X, arr)
            else:
                X = apply_v_shear(X, arr)
            total_cost += tv_periodic(arr)
        val, _ = eval_star(n, X)
        if val > best_val:
            best_val = val
    print(f"4. Random K={n//2} elementary shears (cost={total_cost:.3f}): max L(X) = {best_val:.4f}, L/cost = {best_val/total_cost:.4f}")

    # 5. Sweeping / alternating shears at same line vs shifted lines (cost 1)
    # 5a: n//4 horizontal + n//4 vertical shears at random single intervals of length n//2
    X = grid.copy()
    total_cost = 0.0
    for step in range(n // 2):
        start = (step * 2) % n
        arr = np.zeros(n)
        for j in range(n // 2):
            arr[(start + j) % n] = 1.0 / n
        if step % 2 == 0:
            X = apply_h_shear(X, arr)
        else:
            X = apply_v_shear(X, arr)
        total_cost += tv_periodic(arr)
    val, _ = eval_star(n, X)
    print(f"5. Sweeping alternating shears (cost={total_cost:.3f}): L(X) = {val:.4f}, L/cost = {val/total_cost:.4f}")

    # 6. Multi-scale localized shears: half cost on half-box, quarter cost on quarter-box, etc.
    # Actually: concentrated on a single 1/2^k strip? Let's do a standard Arnold Cat map (cost = 2)
    X = grid.copy()
    f = np.arange(n) / n
    X = apply_h_shear(X, f)
    g = np.arange(n) / n
    X = apply_v_shear(X, g)
    cost = tv_periodic(f) + tv_periodic(g) # note periodic wraparound adds 1!
    val, _ = eval_star(n, X)
    print(f"6. Cat map (1 step, cost={cost:.3f}): L(X) = {val:.4f}, L/cost = {val/cost:.4f}")

    # 7. Binary / dyadic partial cascade of cost ~ 1: scale k gets 1/log2(n) of its normal shift? No, normal shift is 2^-k.
    # Try repeating a single cut of shift 1/n at DIFFERENT lines with alternating directions at Fibonacci/golden offsets
    X = grid.copy()
    total_cost = 0.0
    phi = (np.sqrt(5) - 1) / 2
    for step in range(n // 2):
        s1 = int((step * phi * n)) % n
        s2 = (s1 + n // 2) % n
        arr = np.zeros(n)
        if s1 < s2:
            arr[s1:s2] = 1.0 / n
        else:
            arr[s1:] = 1.0 / n
            arr[:s2] = 1.0 / n
        if step % 2 == 0:
            X = apply_h_shear(X, arr)
        else:
            X = apply_v_shear(X, arr)
        total_cost += tv_periodic(arr)
    val, _ = eval_star(n, X)
    print(f"7. Golden-offset alternating shears (cost={total_cost:.3f}): L(X) = {val:.4f}, L/cost = {val/total_cost:.4f}")

for n in [8, 16, 32]:
    test_families(n)

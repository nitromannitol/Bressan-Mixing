import numpy as np
from scipy.optimize import linear_sum_assignment

def torus_dist_matrix(coords1, coords2):
    dx = np.abs(coords1[:, None, 0] - coords2[None, :, 0])
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(coords1[:, None, 1] - coords2[None, :, 1])
    dy = np.minimum(dy, 1.0 - dy)
    return np.sqrt(dx * dx + dy * dy)

def eval_star(n, X_coords, eps=None):
    if eps is None:
        eps = 1.0 / n
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1).reshape(-1, 2)
    D0 = torus_dist_matrix(grid, grid)
    D1 = torus_dist_matrix(X_coords, X_coords)
    C = np.maximum(0.0, np.log((D1 + eps) / (D0 + eps)))
    row_ind, col_ind = linear_sum_assignment(-C)
    return C[row_ind, col_ind].mean()

def apply_h_shear(coords, f_vals):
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

def check_mixing(n, X_coords):
    # E0 = {0 <= y < 0.5} at t=0
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1).reshape(-1, 2)
    in_E0 = (grid[:, 1] < 0.5 - 1e-9)
    # Build image grid of E1 = X(E0)
    img = np.zeros((n, n), dtype=int)
    ix = np.floor(X_coords[:, 0] * n + 1e-9).astype(int) % n
    iy = np.floor(X_coords[:, 1] * n + 1e-9).astype(int) % n
    img[ix, iy] = in_E0.astype(int)
    # Check 2x2 block averages
    blocks = img.reshape(n // 2, 2, n // 2, 2).mean(axis=(1, 3))
    return blocks.min(), blocks.max(), img

# Test TRUE checkerboard mixing cascade
for n in [8, 16, 32]:
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1).reshape(-1, 2)
    X = grid.copy()
    total_cost = 0.0
    # Start from E0: rows 0..n/2-1 are 1, n/2..n-1 are 0.
    # Step 1: shift right half columns up by n/2 -> 2x2 checkerboard!
    g = np.where(np.arange(n) >= n // 2, 0.5, 0.0)
    X = apply_v_shear(X, g)
    total_cost += tv_periodic(g)
    # Refine 2^(k-1) x 2^(k-1) checkerboard to 2^k x 2^k checkerboard
    k = 2
    while (1 << k) <= n:
        w = n // (1 << k)  # strip width in pixels
        # Shift alternating horizontal strips of width w right by 2*w/n (= 2^-(k-1))
        f = np.where((np.arange(n) // w) % 2 == 1, (2.0 * w) / n, 0.0)
        X = apply_h_shear(X, f)
        total_cost += tv_periodic(f)
        # Shift alternating vertical strips of width w up by w/n (= 2^-k)
        g = np.where((np.arange(n) // w) % 2 == 1, (1.0 * w) / n, 0.0)
        X = apply_v_shear(X, g)
        total_cost += tv_periodic(g)
        k += 1
    bmin, bmax, img = check_mixing(n, X)
    # Evaluate L(X) and L(X^-1)
    val_fwd = eval_star(n, X)
    # Compute X^-1 on grid
    inv_X = np.zeros_like(X)
    ix = np.floor(X[:, 0] * n + 1e-9).astype(int) % n
    iy = np.floor(X[:, 1] * n + 1e-9).astype(int) % n
    inv_X[ix * n + iy] = grid
    val_inv = eval_star(n, inv_X)
    print(f"n={n:2d}: 2x2 block density in [{bmin:.2f}, {bmax:.2f}], cost={total_cost:.2f}, L(X)={val_fwd:.4f}, L(X^-1)={val_inv:.4f}, log(n)={np.log(n):.4f}")

# Now test: what is the MAX L(X) achievable at cost <= 1 by greedy search over elementary shifts?
print("\n=== Greedy optimization of L(X) at total cost <= 1.0 ===")
for n in [8, 16, 24]:
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1).reshape(-1, 2)
    # Try different step budgets: K steps of shift 1/n (cost 2/n each -> K = n//2 steps for cost 1)
    rng = np.random.default_rng(123)
    X = grid.copy()
    cost = 0.0
    K = n // 2
    for step in range(K):
        best_X = X
        best_v = -1.0
        # Sample 30 candidate elementary shifts (half horiz, half vert)
        for _ in range(30):
            a, b = sorted(rng.choice(n, 2, replace=False))
            sgn = rng.choice([-1, 1])
            arr = np.zeros(n)
            arr[a:b] = sgn / n
            cand = apply_h_shear(X, arr) if rng.random() < 0.5 else apply_v_shear(X, arr)
            v = eval_star(n, cand)
            if v > best_v:
                best_v = v
                best_X = cand
        X = best_X
        cost += 2.0 / n
    print(f"n={n:2d}, K={K:2d} greedy elementary steps (cost={cost:.2f}): L(X) = {best_v:.4f}")

# Also test: what about multi-step Arnold Cat map of cost ~ 1, 2, 4, 8?
print("\n=== Iterated Cat map (each step smooth shear (x+y,y) then (x,y+x)) ===")
for n in [16, 32]:
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1).reshape(-1, 2)
    X = grid.copy()
    for it in range(1, 6):
        f = np.arange(n) / n
        X = apply_h_shear(X, f)
        X = apply_v_shear(X, f)
        val = eval_star(n, X)
        # True smooth W^{1,1} cost of Cat map per iteration is 2 (no jump on torus!)
        print(f"n={n}, iter={it} (smooth cost={2*it}): L(X) = {val:.4f}, L/cost = {val/(2*it):.4f}")

import numpy as np
from scipy.optimize import linear_sum_assignment, linprog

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
    return C[row_ind, col_ind].mean(), row_ind, col_ind, C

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
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1).reshape(-1, 2)
    in_E0 = (grid[:, 1] < 0.5 - 1e-9)
    img = np.zeros((n, n), dtype=int)
    ix = np.floor(X_coords[:, 0] * n + 1e-9).astype(int) % n
    iy = np.floor(X_coords[:, 1] * n + 1e-9).astype(int) % n
    img[ix, iy] = in_E0.astype(int)
    blocks = img.reshape(n // 2, 2, n // 2, 2).mean(axis=(1, 3))
    return blocks.min(), blocks.max(), img

# 1. TRUE checkerboard mixer (from E0 = {0 <= y < 1/2} to exact 1x1 pixel checkerboard!)
print("=== 1. TRUE 1x1 Checkerboard Mixer ===")
for n in [8, 16, 32]:
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1).reshape(-1, 2)
    X = grid.copy()
    total_cost = 0.0
    # Start: img[x, y] = 1 iff y < n/2 (bit N-1 of y is 0).
    # Goal: img[x, y] = (x + y) % 2 (XOR of bit 0 of x and bit 0 of y).
    # First make vertical stripes of width 1? No, refine checkerboard from 2^1 to 2^N!
    # At stage k (2^k x 2^k checkerboard, square size w = n / 2^k):
    # Stage 1: vertical shift on x >= n/2 by n/2 -> 2x2 checkerboard (w = n/2)
    g = np.where(np.arange(n) >= n // 2, 0.5, 0.0)
    X = apply_v_shear(X, g)
    total_cost += tv_periodic(g)
    k = 2
    while (1 << k) <= n:
        w = n // (1 << k) # new square side (half of previous side 2w)
        # Currently (x//(2w) + y//(2w)) % 2.
        # Want (x//w + y//w) % 2.
        # Notice: flip rows where (y//w) % 2 == 1 horizontally by 2w (cost = 2^(k-1) * 2 * (2w/n) = 2)
        f = np.where((np.arange(n) // w) % 2 == 1, (2.0 * w) / n, 0.0)
        X = apply_h_shear(X, f)
        total_cost += tv_periodic(f)
        # Now value is (x//(2w) + y//w) % 2!
        # Next flip columns where (x//w) % 2 == 1 vertically by w (cost = 2^(k-1) * 2 * (w/n) = 1)
        g = np.where((np.arange(n) // w) % 2 == 1, (1.0 * w) / n, 0.0)
        X = apply_v_shear(X, g)
        total_cost += tv_periodic(g)
        # Now value is (x//w + y//w) % 2!!
        k += 1
    bmin, bmax, img = check_mixing(n, X)
    val_fwd, _, _, _ = eval_star(n, X)
    inv_X = np.zeros_like(X)
    ix = np.floor(X[:, 0] * n + 1e-9).astype(int) % n
    iy = np.floor(X[:, 1] * n + 1e-9).astype(int) % n
    inv_X[ix * n + iy] = grid
    val_inv, _, _, _ = eval_star(n, inv_X)
    print(f"n={n:2d}: 2x2 block density in [{bmin:.2f}, {bmax:.2f}], cost={total_cost:.2f}, L(X)={val_fwd:.4f}, L(X^-1)={val_inv:.4f}, log(n)={np.log(n):.4f}")

# 2. Test adversarial multi-scale / localized / non-shear flows of cost <= 1!
print("\n=== 2. Testing Diverse Cost-1 Flows for L(X) ===")
for n in [16, 32]:
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1).reshape(-1, 2)
    # 2a. Baker's map (1 step: stretch x by 2, compress y by 1/2, stack -> smooth cost ~ 2)
    # Discrete Baker on n x n: (x, y) -> (2x % 1 + (y>=0.5)/n?, wait: (2*ix % n, iy//2 + (n//2)*(2*ix // n)))
    ix = np.floor(grid[:, 0] * n + 1e-9).astype(int) % n
    iy = np.floor(grid[:, 1] * n + 1e-9).astype(int) % n
    X_baker = np.stack([((2 * ix + (iy % 2)) % n) / n, ((iy // 2) + (n // 2) * ((2 * ix) // n)) / n], axis=-1)
    v_b, _, _, _ = eval_star(n, X_baker)
    print(f"n={n:2d}: 1-step Baker (cost~2): L(X) = {v_b:.4f}")

    # 2b. 2-step Baker (cost~4)
    X2 = X_baker.copy()
    ix2 = np.floor(X2[:, 0] * n + 1e-9).astype(int) % n
    iy2 = np.floor(X2[:, 1] * n + 1e-9).astype(int) % n
    X_baker2 = np.stack([((2 * ix2 + (iy2 % 2)) % n) / n, ((iy2 // 2) + (n // 2) * ((2 * ix2) // n)) / n], axis=-1)
    v_b2, _, _, _ = eval_star(n, X_baker2)
    print(f"n={n:2d}: 2-step Baker (cost~4): L(X) = {v_b2:.4f}")

    # 2c. Localized Baker inside a subsquare of side r = 1/2 (area 1/4) iterated 4 times (cost ~ 4 * 2 * 1/4 = 2)
    # Check: if we iterate log2(n) times on a subsquare of area 1/log2(n), cost ~ 2!
    # Let's iterate k_iter times on a subsquare of side m (m <= n): area = (m/n)^2, cost ~ 2 * k_iter * (m/n)^2.
    m = n // 2
    X_loc = grid.copy()
    k_iter = int(np.log2(m)) * 2
    for _ in range(k_iter):
        ix = np.floor(X_loc[:, 0] * n + 1e-9).astype(int) % n
        iy = np.floor(X_loc[:, 1] * n + 1e-9).astype(int) % n
        mask = (ix < m) & (iy < m)
        nx = ((2 * ix + (iy % 2)) % m) / n
        ny = ((iy // 2) + (m // 2) * ((2 * ix) // m)) / n
        X_loc[mask, 0] = nx[mask]
        X_loc[mask, 1] = ny[mask]
    v_loc, _, _, _ = eval_star(n, X_loc)
    est_cost = 2.0 * k_iter * (m / n) ** 2
    print(f"n={n:2d}: Localized Baker on (1/2)^2 x {k_iter} iters (est cost={est_cost:.2f}): L(X) = {v_loc:.4f}, L/cost = {v_loc/est_cost:.4f}")

    # 2d. Single-line concentrated shear with many tiny cuts? Wait: let's test f(y) = sum of dyadic jumps!
    # f(y) = sum_{k=1}^{log2 n} 2^-k * 1_{y > 2^-k} -> total TV = sum 2 * 2^-k ~ 2
    f = np.zeros(n)
    k = 1
    while (1 << k) <= n:
        pos = n // (1 << k)
        f[pos:] += 1.0 / (1 << k)
        k += 1
    f = np.round(f * n) / n
    X_dyad = apply_h_shear(grid, f)
    v_d, _, _, _ = eval_star(n, X_dyad)
    print(f"n={n:2d}: Dyadic staircase shear (cost={tv_periodic(f):.3f}): L(X) = {v_d:.4f}, L/cost = {v_d/tv_periodic(f):.4f}")

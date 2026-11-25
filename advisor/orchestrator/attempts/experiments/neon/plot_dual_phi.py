import numpy as np
from scipy.optimize import linear_sum_assignment, linprog

def torus_dist_matrix(coords1, coords2):
    dx = np.abs(coords1[:, None, 0] - coords2[None, :, 0])
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(coords1[:, None, 1] - coords2[None, :, 1])
    dy = np.minimum(dy, 1.0 - dy)
    return np.sqrt(dx * dx + dy * dy)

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

def eval_star(n, X_coords):
    eps = 1.0 / n
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1).reshape(-1, 2)
    D0 = torus_dist_matrix(grid, grid)
    D1 = torus_dist_matrix(X_coords, X_coords)
    C = np.maximum(0.0, np.log((D1 + eps) / (D0 + eps)))
    r, c = linear_sum_assignment(-C)
    return C[r, c].mean(), C

# 1. Verify the FIXED checkerboard mixer (cost = 1.5 log2(n) - 0.5)!!
print("=== FIXED 1x1 Checkerboard Mixer (cost ~ 1.5 log2(n)) ===")
for n in [8, 16, 32]:
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1).reshape(-1, 2)
    X = grid.copy()
    total_cost = 0.0
    # Stage 1: vertical shift on x >= n/2 by 1/2 -> 2x2 checkerboard
    g = np.where(np.arange(n) >= n // 2, 0.5, 0.0)
    X = apply_v_shear(X, g)
    total_cost += tv_periodic(g)
    k = 2
    while (1 << k) <= n:
        w = n // (1 << k)
        # Flip horizontal strips y % (4w) in [w, 3w) by 2w/n
        f = np.where(((np.arange(n) % (4 * w)) >= w) & ((np.arange(n) % (4 * w)) < 3 * w), (2.0 * w) / n, 0.0)
        X = apply_h_shear(X, f)
        total_cost += tv_periodic(f)
        # Flip vertical strips x % (4w) in [w, 3w) by w/n
        g = np.where(((np.arange(n) % (4 * w)) >= w) & ((np.arange(n) % (4 * w)) < 3 * w), (1.0 * w) / n, 0.0)
        X = apply_v_shear(X, g)
        total_cost += tv_periodic(g)
        k += 1
    bmin, bmax, img = check_mixing(n, X)
    val_fwd, _ = eval_star(n, X)
    inv_X = np.zeros_like(X)
    ix = np.floor(X[:, 0] * n + 1e-9).astype(int) % n
    iy = np.floor(X[:, 1] * n + 1e-9).astype(int) % n
    inv_X[ix * n + iy] = grid
    val_inv, _ = eval_star(n, inv_X)
    print(f"n={n:2d}: 2x2 block density in [{bmin:.2f}, {bmax:.2f}], cost={total_cost:.2f}, L(X)={val_fwd:.4f}, L(X^-1)={val_inv:.4f}, log(n)={np.log(n):.4f}, L/cost={val_inv/total_cost:.4f}")

# 2. Check the EXACT Kantorovich dual phi for n=8 on a 2-step alternating shear (H then V, cost=1)
n = 8
grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1).reshape(-1, 2)
f = np.where(np.arange(n) < n // 2, 0.25, 0.0) # cost 0.5
g = np.where(np.arange(n) < n // 2, 0.25, 0.0) # cost 0.5
X = apply_v_shear(apply_h_shear(grid, f), g)
val, C = eval_star(n, X)
# Solve dual LP: min (1/M) sum_i phi_i s.t. phi_i + phi_j >= C_ij, phi_i >= 0
M = n * n
# Build sparse constraints for upper triangle i <= j where C_ij > 0
from scipy.sparse import lil_matrix
rows, cols = np.where(np.triu(C) > 1e-12)
A_ub = lil_matrix((len(rows), M))
b_ub = -C[rows, cols]
for idx, (i, j) in enumerate(zip(rows, cols)):
    A_ub[idx, i] -= 1.0
    A_ub[idx, j] -= 1.0
res = linprog(np.ones(M) / M, A_ub=A_ub.tocsr(), b_ub=b_ub, bounds=(0, None), method='highs')
phi = res.x.reshape(n, n)
print(f"\n=== Dual phi for H(1/4) then V(1/4) (cost=1.0) on n={n} ===")
print(f"Primal L(X)={val:.5f}, Dual 2*mean(phi)={2*res.fun:.5f}")
print(np.round(phi, 2))

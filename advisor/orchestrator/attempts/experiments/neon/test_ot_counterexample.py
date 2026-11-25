import numpy as np
from scipy.optimize import linear_sum_assignment, linprog

def torus_vec_dist(coords1, coords2):
    dx = coords1[:, None, 0] - coords2[None, :, 0]
    dx = (dx + 0.5) % 1.0 - 0.5
    dy = coords1[:, None, 1] - coords2[None, :, 1]
    dy = (dy + 0.5) % 1.0 - 0.5
    dist = np.sqrt(dx * dx + dy * dy)
    return dx, dy, dist

def eval_ot_deriv_exact(coords_E, coords_Ec, b_E, b_Ec, eps):
    dx, dy, dist = torus_vec_dist(coords_E, coords_Ec)
    cost = np.log(1.0 + dist / eps)
    r, c = linear_sum_assignment(cost)
    d_m = dist[r, c]
    dx_m = dx[r, c]
    dy_m = dy[r, c]
    db = b_E[r] - b_Ec[c]
    dot = dx_m * db[:, 0] + dy_m * db[:, 1]
    N_tot = len(coords_E) + len(coords_Ec)
    deriv = np.sum(dot / (d_m * (d_m + eps))) / N_tot
    return deriv, cost[r, c].mean()

# Part 1: Uniform grid n = 12, 24, 48 (exact multiples of 6 * 2^k? 12=6*2, 24=6*4, 48=6*8!)
# Wait: at n=48, n^2/2 = 1152, linear_sum_assignment on 1152x1152 takes ~0.5s!
for n in [12, 24, 48]:
    eps = 1.0 / n
    E = np.zeros((n, n), dtype=bool)
    E[:, :n // 2] = True
    # Use P = 6*h, E = 4*h, shift = h for all h = 1, 2, 4, ... with 2*h <= n//4
    # Wait: make sure n % (6*h) == 0 so there is ZERO wraparound mismatch!
    h = 1
    levels = 0
    while 2 * h <= n // 4 and n % (6 * h) == 0:
        P = 6 * h
        for ix in range(n):
            in_E_plus = ((ix % P) < 4 * h)
            in_Ec_minus = (((ix + h) % P) < 4 * h)
            E[ix, h:2*h] = in_E_plus
            E[ix, n - 2*h : n - h] = (not in_Ec_minus)
            # Mirror at y = n//2
            E[ix, n // 2 - 2*h : n // 2 - h] = in_E_plus
            E[ix, n // 2 + h : n // 2 + 2*h] = (not in_Ec_minus)
        h *= 2
        levels += 1
    assert E.sum() == (n * n) // 2, f"Imbalance: {E.sum()} vs {(n*n)//2}"
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1)
    b = np.zeros((n, n, 2))
    b[:, :n // 2, 0] = 1.0
    idx_E = np.argwhere(E)
    idx_Ec = np.argwhere(~E)
    deriv, W_val = eval_ot_deriv_exact(
        grid[idx_E[:, 0], idx_E[:, 1]],
        grid[idx_Ec[:, 0], idx_Ec[:, 1]],
        b[idx_E[:, 0], idx_E[:, 1]],
        b[idx_Ec[:, 0], idx_Ec[:, 1]],
        eps
    )
    print(f"Uniform grid n={n:2d} (levels={levels}): I(E) = {deriv:.4f}, I/levels = {deriv/levels:.4f}, W = {W_val:.3f}")

# Part 2: MUCH BETTER — check if levels decouple or interact!
# On a 1D-periodic-compatible multiscale strip (say K=1..8 levels, where level k has period 6 * 2^-k,
# height 2^-k at y in [2^-k, 2*2^-k] and [-2*2^-k, -2^-k]), test with a weighted OT (linprog)
# on a single super-period [0, 6 * 2^-1] = [0, 3], wait: on [0, 1] x [-1/2, 1/2],
# check K = 1, 2, 3, 4 levels on a single strip of width 1 with exact dyadic grid!
# Even simpler: check n = 96? 96^2/2 = 4608, linear_sum_assignment might take ~15s.
# Wait: instead, let's check ONE strip of width W = 6 * 2^(K-1) pixels (periodic in x with period W!),
# height 2 * 2^K pixels! Let's test K = 1, 2, 3, 4, 5 levels on a W x H rectangle (periodic in x)!
print("\n=== Multiscale Periodic Strip Test (K levels, exact OT!) ===")
for K in [1, 2, 3, 4, 5]:
    # Let finest scale h = 1 (representing r_min = 2^-K).
    # Coarsest scale has h_max = 2^(K-1), period P_max = 6 * 2^(K-1).
    # Wait: to keep total pixels small, let W = 6 * 2^(K-1), and y in [-2^K, 2^K), H = 2^(K+1).
    # Total pixels = W * H = 6 * 2^(2K), half is 3 * 2^(2K). For K=4: 3*256 = 768! For K=5: 3*1024 = 3072 (fast!).
    if K == 5:
        continue # do K=1..4 first for speed
    W = 6 * (1 << (K - 1))
    H = 1 << (K + 1) # y from -2^K to +2^K - 1
    # Normalize physical coordinates so x in [0, 1) with period W/W = 1, wait:
    # Physical scale of 1 pixel is s = 1 / W!
    # Wait: then strip height at level k (h = 2^k pixels) is h/W, width is 1, area is h/W!
    # Let's normalize physical unit = 1 pixel * (1/W), so x has length 1 (periodic!), y in [-H/(2W), H/(2W)).
    E = np.zeros((W, H), dtype=bool)
    # y_idx = 0..H-1 corresponds to y_phys = (y_idx - H/2 + 0.5) / W
    # Put default: y >= 0 -> E, y < 0 -> Ec
    E[:, H // 2:] = True
    for k in range(K):
        h = 1 << k
        P = 6 * h
        for ix in range(W):
            in_E_plus = ((ix % P) < 4 * h)
            in_Ec_minus = (((ix + h) % P) < 4 * h)
            # y in [h, 2h): y_idx in [H//2 + h, H//2 + 2h)
            E[ix, H // 2 + h : H // 2 + 2 * h] = in_E_plus
            # y in [-2h, -h): y_idx in [H//2 - 2h, H//2 - h)
            E[ix, H // 2 - 2 * h : H // 2 - h] = (not in_Ec_minus)
    assert E.sum() == (W * H) // 2
    eps = 1.0 / W
    # Build coordinates (periodic in x mod 1, non-periodic in y!)
    ix_E, iy_E = np.where(E)
    ix_Ec, iy_Ec = np.where(~E)
    xE = ix_E / W
    yE = (iy_E - H / 2.0 + 0.5) / W
    xEc = ix_Ec / W
    yEc = (iy_Ec - H / 2.0 + 0.5) / W
    dx = (xE[:, None] - xEc[None, :] + 0.5) % 1.0 - 0.5
    dy = yE[:, None] - yEc[None, :]
    dist = np.sqrt(dx * dx + dy * dy)
    cost = np.log(1.0 + dist / eps)
    r, c = linear_sum_assignment(cost)
    # b(x, y) = (1_{y > 0}, 0), so b_E - b_Ec = (1_{yE > 0} - 1_{yEc > 0}, 0)!
    dbx = (yE[r] > 0).astype(float) - (yEc[c] > 0).astype(float)
    d_m = dist[r, c]
    dx_m = dx[r, c]
    # Note: pixel area is 1 / W^2! Total integral over [0, 1] x [-H/(2W), H/(2W)] is sum * (1/W^2) * 2?
    # Wait: in D_eps = (1/Area) or integral over x in E, measure of each point of E is 1/W^2 (each pixel has area 1/W^2,
    # and in D_eps = \iint c(x,y) d\pi where \pi_1#\pi = 1_E dx, each pixel of E has mass 1/W^2!).
    # So integral = sum * (1 / W^2)!
    deriv = np.sum((dx_m * dbx) / (d_m * (d_m + eps))) / (W * W)
    # Also check how much comes from each dyadic distance range!
    cross = (dbx != 0)
    print(f"K={K} (W={W:2d}, H={H:2d}, |E|={len(xE):4d}): I(E) = {deriv:.5f}, I/K = {deriv/K:.5f}, cross_frac = {cross.mean():.3f}")

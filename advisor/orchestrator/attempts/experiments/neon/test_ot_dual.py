import numpy as np
from scipy.optimize import linear_sum_assignment

def torus_vec_dist(coords1, coords2):
    # Signed shortest displacement coords1 - coords2 on T^2
    dx = coords1[:, None, 0] - coords2[None, :, 0]
    dx = (dx + 0.5) % 1.0 - 0.5
    dy = coords1[:, None, 1] - coords2[None, :, 1]
    dy = (dy + 0.5) % 1.0 - 0.5
    dist = np.sqrt(dx * dx + dy * dy)
    return dx, dy, dist

def eval_ot_deriv(n, E_mask, b_vec, eps=None):
    """
    E_mask: boolean array of shape (n, n) with sum == n^2 // 2.
    b_vec: velocity array of shape (n, n, 2).
    Compute optimal transport pi* between E and E^c for cost log(1 + d / eps),
    and evaluate I(E) = |(1/|E|) sum_{(x,y) in pi*} ((x-y).(b(x)-b(y))) / (|x-y|(|x-y|+eps))|.
    """
    if eps is None:
        eps = 1.0 / n
    grid = np.stack(np.meshgrid(np.arange(n) / n, np.arange(n) / n, indexing='ij'), axis=-1)
    idx_E = np.argwhere(E_mask)
    idx_Ec = np.argwhere(~E_mask)
    cE = grid[idx_E[:, 0], idx_E[:, 1]]
    cEc = grid[idx_Ec[:, 0], idx_Ec[:, 1]]
    bE = b_vec[idx_E[:, 0], idx_E[:, 1]]
    bEc = b_vec[idx_Ec[:, 0], idx_Ec[:, 1]]

    dx, dy, dist = torus_vec_dist(cE, cEc)
    cost = np.log(1.0 + dist / eps)
    r, c = linear_sum_assignment(cost)

    # Evaluate exact derivative along optimal matching
    d_matched = dist[r, c]
    dx_m = dx[r, c]
    dy_m = dy[r, c]
    db = bE[r] - bEc[c]
    dot = dx_m * db[:, 0] + dy_m * db[:, 1]
    deriv = np.sum(dot / (d_matched * (d_matched + eps))) / (n * n)
    abs_deriv = np.sum(np.abs(dot) / (d_matched * (d_matched + eps))) / (n * n)
    return deriv, abs_deriv, cost[r, c].mean()

def make_shear_b(n):
    # b(x, y) = (1_{0 <= y < 0.5}, 0), TV = 2
    b = np.zeros((n, n, 2))
    b[:, :n // 2, 0] = 1.0
    return b

for n in [8, 12, 16, 20, 24]:
    b = make_shear_b(n)
    rng = np.random.default_rng(42)

    # Test 1: Half-torus E0
    E0 = np.zeros((n, n), dtype=bool)
    E0[:, :n // 2] = True
    d0, ad0, c0 = eval_ot_deriv(n, E0, b)

    # Test 2: Tilted 45 deg half-torus
    ix, iy = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    E_tilt = ((ix + iy) % n) < (n // 2)
    dt, adt, ct = eval_ot_deriv(n, E_tilt, b)

    # Test 3: Random search + local swap hill-climbing to MAXIMIZE |deriv|!
    # Start from best of 20 random balanced sets + tilted + counterexample-3-like
    best_d = 0.0
    best_E = None
    for init_id in range(5):
        if init_id == 0:
            E = E_tilt.copy()
        elif init_id == 1:
            # 2-quadrant / shifted checkerboard
            E = ((ix + 2 * iy) % n) < (n // 2)
        else:
            perm = rng.permutation(n * n)
            E = np.zeros(n * n, dtype=bool)
            E[perm[:(n * n) // 2]] = True
            E = E.reshape(n, n)
        d_cur, _, _ = eval_ot_deriv(n, E, b)
        if d_cur < 0:
            E = ~E
            d_cur = -d_cur
        # Hill climb by swapping pairs (one in E, one in E^c)
        iters = 80 if n <= 16 else 40
        for it in range(iters):
            inE = np.argwhere(E)
            inEc = np.argwhere(~E)
            p1 = inE[rng.integers(len(inE))]
            p2 = inEc[rng.integers(len(inEc))]
            E[p1[0], p1[1]] = False
            E[p2[0], p2[1]] = True
            d_new, _, _ = eval_ot_deriv(n, E, b)
            if d_new > d_cur:
                d_cur = d_new
            else:
                E[p1[0], p1[1]] = True
                E[p2[0], p2[1]] = False
        if d_cur > best_d:
            best_d = d_cur
            best_E = E.copy()

    # Also test Counterexample-3-like dyadic strips with density imbalance or shifted
    # Put dyadic strips near y=0 (and y=n//2)
    d_best, ad_best, c_best = eval_ot_deriv(n, best_E, b)
    print(f"n={n:2d} (log n={np.log(n):.3f}): E0={d0:.4f}, Tilt={dt:.4f} (abs={adt:.4f}), HillClimb max={d_best:.4f} (abs={ad_best:.4f}, W={c_best:.3f})")

import numpy as np

def torus_dist_matrix(n):
    coords = np.arange(n) / n
    gx, gy = np.meshgrid(coords, coords, indexing='ij')
    pts = np.stack([gx.ravel(), gy.ravel()], axis=1) # (N, 2)
    dx = np.abs(pts[:, None, 0] - pts[None, :, 0])
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(pts[:, None, 1] - pts[None, :, 1])
    dy = np.minimum(dy, 1.0 - dy)
    return np.sqrt(dx**2 + dy**2)

def log_besov_kernel(n):
    """K_eps(x-y) = 1 / (d(x,y) + eps)^2, normalized by 1/n^4 so F_eps(g) = sum K_ij (g_i - g_j)^2 / n^4."""
    eps = 1.0 / n
    D = torus_dist_matrix(n)
    # Use smooth cutoff or pure 1/(d+eps)^2 (differs by O(1))
    K = 1.0 / (D + eps)**2
    np.fill_diagonal(K, 0.0)
    return K / (n**4)

def F_eps_matrix(K):
    """Return symmetric matrix L such that g^T L g = sum_{i,j} K_ij (g_i - g_j)^2 for g in {0,1}^N or {-1,1}^N.
    Note: sum K_ij (g_i - g_j)^2 = 2 * g^T (diag(rowsum) - K) g."""
    deg = K.sum(axis=1)
    L = 2.0 * (np.diag(deg) - K)
    return L

def max_binary_quad(M, n_restarts=30, seed=0):
    """Heuristic maximization of g^T M g over g in {0, 1}^N (and {-1, 1}^N / 4) via greedy coordinate ascent + spectral init."""
    rng = np.random.default_rng(seed)
    N = M.shape[0]
    best_val = -1e18
    best_g = None

    # Compute top eigenvectors for good initializations
    evals, evecs = np.linalg.eigh(M)
    top_k = min(8, N)
    inits = []
    for k in range(1, top_k + 1):
        v = evecs[:, -k]
        inits.append((v > 0).astype(float))
        inits.append((v >= np.median(v)).astype(float))
    for _ in range(n_restarts):
        inits.append(rng.integers(0, 2, size=N).astype(float))

    diagM = np.diag(M)
    for g0 in inits:
        g = g0.copy()
        Mg = M @ g
        val = float(g @ Mg)
        for _ in range(30):
            # Delta if we flip g_i -> 1 - g_i: dg_i = 1 - 2*g_i
            dg = 1.0 - 2.0 * g
            # new_val - val = 2 * dg_i * Mg_i + dg_i^2 * M_ii = 2 * dg_i * Mg_i + M_ii
            gains = 2.0 * dg * Mg + diagM
            i = int(np.argmax(gains))
            if gains[i] <= 1e-12:
                break
            g[i] = 1.0 - g[i]
            val += gains[i]
            Mg += dg[i] * M[:, i]
        if val > best_val:
            best_val = val
            best_g = g.copy()
    return best_val, best_g

def apply_perm(n, perm_func):
    """Return permutation array p of length n^2 where p[idx(x,y)] = idx(X(x,y))."""
    p = np.zeros(n*n, dtype=int)
    for i in range(n):
        for j in range(n):
            ni, nj = perm_func(i, j, n)
            p[i*n + j] = (ni % n)*n + (nj % n)
    return p

def test_flow(name, n, p, L):
    # U_X g has (U_X g)[p[idx]] = g[idx], so F(U_X g) = sum_{u,v} L[u,v] g[p^-1(u)] g[p^-1(v)] = g^T L[p, p] g
    L_after = L[np.ix_(p, p)]
    D = L_after - L
    val_pos, _ = max_binary_quad(D, n_restarts=20, seed=42)
    val_neg, _ = max_binary_quad(-D, n_restarts=20, seed=43)
    # Also check l1 norm of off-diagonal entries of D (upper bound for {0,1})
    # Note: for g in {0,1}, g^T D g = sum_{i,j} (K[p_i,p_j] - K[i,j]) (g_i - g_j)^2
    # Also check L2 operator norm of D
    evals = np.linalg.eigvalsh(D)
    op_norm = max(abs(evals[0]), abs(evals[-1]))
    # Also check trace-norm/nuclear or sum of |eigs|/N (not tight, skip)
    print(f"n={n:2d} | {name:28s} | max(+D)={val_pos:7.4f} | max(-D)={val_neg:7.4f} | L2_op={op_norm:7.4f}")

def make_checkerboard_mixer(n):
    """Exact pure cutting-and-shuffling checkerboard mixer of cost 1.5*log2(n) - 0.5."""
    N = int(round(np.log2(n)))
    p = np.arange(n*n)
    # Stage 1: vertical shift of x >= n//2 by n//2
    def compose(p_cur, step_func):
        q = apply_perm(n, step_func)
        return q[p_cur]
    p = compose(p, lambda i, j, n: (i, j + (n//2 if i >= n//2 else 0)))
    cost = 1.0
    for k in range(2, N + 1):
        w = n // (2**k)
        # horizontal shift on y mod 4w in [w, 3w) by 2w
        p = compose(p, lambda i, j, n, w=w: (i + (2*w if w <= (j % (4*w)) < 3*w else 0), j))
        cost += 1.0
        # vertical shift on x mod 4w in [w, 3w) by w
        p = compose(p, lambda i, j, n, w=w: (i, j + (w if w <= (i % (4*w)) < 3*w else 0)))
        cost += 0.5
    return p, cost

def make_alternating_unit_cost(n, K_steps, seed=1):
    """Compose K_steps alternating elementary step shears of total cost 1."""
    rng = np.random.default_rng(seed)
    p = np.arange(n*n)
    # Each step shifts a random half-strip by 1 grid unit (cost 2/n)
    # Total steps = n//2 -> total cost = 1.0
    for s in range(K_steps):
        offset = int(rng.integers(0, n))
        width = int(rng.integers(1, n))
        if s % 2 == 0:
            q = apply_perm(n, lambda i, j, n, o=offset, w=width: (i + (1 if ((j - o) % n) < w else 0), j))
        else:
            q = apply_perm(n, lambda i, j, n, o=offset, w=width: (i, j + (1 if ((i - o) % n) < w else 0)))
        p = q[p]
    return p

for n in [8, 16, 24, 32]:
    K = log_besov_kernel(n)
    L = F_eps_matrix(K)
    # Check F_eps(checkerboard) vs F_eps(E0)
    g_E0 = np.array([1.0 if j < n//2 else 0.0 for i in range(n) for j in range(n)])
    g_cb = np.array([float((i + j) % 2) for i in range(n) for j in range(n)])
    print(f"=== n={n} | F_eps(E0)={g_E0 @ L @ g_E0:.4f} | F_eps(checkerboard)={g_cb @ L @ g_cb:.4f} ===")

    # 1. Step shear cost 1 (shift by 1/2 on 0<=y<1/2)
    p_step = apply_perm(n, lambda i, j, n: (i + (n//2 if j < n//2 else 0), j))
    test_flow("step shear (cost 1)", n, p_step, L)

    # 2. Tiny step shear cost 2/n (shift by 1/n on 0<=y<1/2)
    p_tiny = apply_perm(n, lambda i, j, n: (i + (1 if j < n//2 else 0), j))
    test_flow(f"tiny shear (cost {2/n:.3f})", n, p_tiny, L)

    # 3. Linear shear (x+y, y) cost 1
    p_lin = apply_perm(n, lambda i, j, n: (i + j, j))
    test_flow("linear shear (cost 1)", n, p_lin, L)

    # 4. Steep ramp shear: shift by j*2 on 0<=j<n/4 (slope 2, width 1/4, cost ~1)
    def steep_f(j, n):
        m = max(1, n // 8)
        if j < m:
            return (j * (n // 2)) // m
        elif j < 2*m:
            return ((2*m - j) * (n // 2)) // m
        return 0
    p_ramp = apply_perm(n, lambda i, j, n: (i + steep_f(j, n), j))
    test_flow("steep ramp (cost 1)", n, p_ramp, L)

    # 5. K=n/2 random alternating step shears of total cost 1
    p_alt = make_alternating_unit_cost(n, n // 2, seed=7)
    test_flow(f"alt rand K={n//2} (cost 1)", n, p_alt, L)

    # 6. Cat map (2x+y, x+y), smooth cost ~2
    p_cat = apply_perm(n, lambda i, j, n: (2*i + j, i + j))
    test_flow("Arnold cat (cost ~2)", n, p_cat, L)

    # 7. Checkerboard mixer if n is power of 2
    if (n & (n - 1)) == 0:
        p_mix, c_mix = make_checkerboard_mixer(n)
        test_flow(f"cb mixer (cost {c_mix:.1f})", n, p_mix, L)

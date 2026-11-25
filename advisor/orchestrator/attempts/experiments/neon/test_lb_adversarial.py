import numpy as np

def log_besov_L(n):
    """Exact heat-kernel / 1/(d+eps)^2 Log-Besov quadratic form matrix L on n x n torus.
    Use exact Fourier multiplier m_eps(k) = log(1 + min(|k|, n)^2) / (2*n^2)?
    Better: exact spatial kernel K_ij = 1/(d(i,j) + 1/n)^2 / n^4 so F(g) = g^T L g."""
    coords = np.arange(n) / n
    gx, gy = np.meshgrid(coords, coords, indexing='ij')
    pts = np.stack([gx.ravel(), gy.ravel()], axis=1)
    dx = np.abs(pts[:, None, 0] - pts[None, :, 0])
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(pts[:, None, 1] - pts[None, :, 1])
    dy = np.minimum(dy, 1.0 - dy)
    D = np.sqrt(dx**2 + dy**2)
    K = 1.0 / (D + 1.0/n)**2
    np.fill_diagonal(K, 0.0)
    K /= (n**4)
    return 2.0 * (np.diag(K.sum(axis=1)) - K)

def F_fast(g_2d, m_hat):
    """Exact FFT computation of F_eps(g) = sum_k m_hat[k] |g_hat[k]|^2 on n x n grid."""
    gh = np.fft.fft2(g_2d) / (g_2d.size)
    return float(np.sum(m_hat * (gh.real**2 + gh.imag**2)))

def make_m_hat(n):
    """Compute exact 2D FFT multiplier of L = 2*(deg - K) using K(z) = 1/(d(z)+1/n)^2 / n^4."""
    coords = np.arange(n) / n
    gx, gy = np.meshgrid(coords, coords, indexing='ij')
    dx = np.minimum(gx, 1.0 - gx)
    dy = np.minimum(gy, 1.0 - gy)
    D = np.sqrt(dx**2 + dy**2)
    K0 = 1.0 / (D + 1.0/n)**2
    K0[0, 0] = 0.0
    # Note: (K*g)[x] = sum_y K(x-y) g(y) / n^4, so in FFT:
    # g^T L g = 2/n^4 * sum_{x,y} K0(x-y) (g(x)^2 - g(x)g(y))
    #         = 2/n^2 * sum_k (K0_hat(0) - K0_hat(k)) |g_hat(k)|^2
    # Wait: check normalization! gh = fft2(g)/n^2 => sum_x g(x)^2 = n^2 * sum_k |gh(k)|^2.
    # K0_hat = fft2(K0) (unnormalized), so (K0*g)_hat = K0_hat * gh.
    # sum_x g(x) (K0*g)(x) = n^2 * sum_k K0_hat(k) |gh(k)|^2.
    # Thus g^T L g = (2/n^4) * n^2 * sum_k (K0_hat(0) - K0_hat(k)) |gh(k)|^2.
    K0_hat = np.fft.fft2(K0).real
    m_hat = (2.0 / (n**2)) * (K0_hat[0, 0] - K0_hat)
    return m_hat

def shift_strip(g, axis, start, width, direction):
    """Shift strip of rows (axis=0 -> shift along x, i.e. axis 0 of g[x,y] for y in strip) by direction."""
    n = g.shape[0]
    out = g.copy()
    idx = (start + np.arange(width)) % n
    if axis == 0:
        # horizontal shear: shift x by direction for y in idx
        out[:, idx] = np.roll(g[:, idx], direction, axis=0)
    else:
        # vertical shear: shift y by direction for x in idx
        out[idx, :] = np.roll(g[idx, :], direction, axis=1)
    return out

def greedy_max_F_gain(n, K_moves, g_init, m_hat, n_candidates=80, seed=0):
    """Starting from g_init, greedily pick K_moves elementary strip shifts to maximize F(g_K) - F(g_0)."""
    rng = np.random.default_rng(seed)
    g = g_init.copy()
    F0 = F_fast(g, m_hat)
    F_cur = F0
    for step in range(K_moves):
        best_F = F_cur
        best_g = g
        # Sample random strip moves + all half-strip moves
        cands = []
        for axis in [0, 1]:
            for start in range(0, n, max(1, n // 8)):
                cands.append((axis, start, n // 2, 1))
                cands.append((axis, start, n // 2, -1))
        for _ in range(n_candidates):
            axis = int(rng.integers(0, 2))
            start = int(rng.integers(0, n))
            width = int(rng.integers(1, n))
            direction = int(rng.choice([-1, 1]))
            cands.append((axis, start, width, direction))
        for axis, start, width, direction in cands:
            g_try = shift_strip(g, axis, start, width, direction)
            F_try = F_fast(g_try, m_hat)
            if F_try > best_F:
                best_F = F_try
                best_g = g_try
        g = best_g
        F_cur = best_F
    return F_cur - F0, F0, F_cur

def make_ce3(n):
    """Counterexample 3 on n x n grid."""
    g = np.zeros((n, n))
    # Strips at y in [2^{-k-1}, 2^{-k}] and [-2^{-k}, -2^{-k-1}]
    N = int(round(np.log2(n)))
    for k in range(2, N):
        y1 = n // (2**(k + 1))
        y2 = n // (2**k)
        if y2 <= y1:
            continue
        freq = max(1, 2**(k - 2))
        xs = np.arange(n) / n
        top_pat = (np.cos(2 * np.pi * freq * xs) > 0).astype(float)
        bot_pat = (-np.sin(2 * np.pi * freq * xs) > 0).astype(float)
        g[:, y1:y2] = top_pat[:, None]
        g[:, (n - y2):(n - y1)] = bot_pat[:, None]
    return g

def make_stripes(n, period):
    xs = np.arange(n)
    g = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            g[i, j] = float(((i + j) // period) % 2)
    return g

# Verify FFT matches exact matrix
L8 = log_besov_L(8)
m8 = make_m_hat(8)
g_test = np.random.default_rng(0).integers(0, 2, size=(8, 8)).astype(float)
assert abs(float(g_test.ravel() @ L8 @ g_test.ravel()) - F_fast(g_test, m8)) < 1e-10, "FFT mismatch!"
print("FFT check passed exactly.")

print("\n=== Adversarial K = n/2 elementary strip shifts (cost = 1.0) ===")
for n in [8, 16, 32, 64]:
    m_hat = make_m_hat(n)
    K = n // 2
    g_E0 = np.zeros((n, n)); g_E0[:, :n//2] = 1.0
    g_cb = np.fromfunction(lambda i, j: (i + j) % 2, (n, n)).astype(float)
    F_E0 = F_fast(g_E0, m_hat)
    F_cb = F_fast(g_cb, m_hat)

    # Test 1: starting from E0
    d_E0, _, _ = greedy_max_F_gain(n, K, g_E0, m_hat, n_candidates=60, seed=1)
    # Test 2: starting from CE3
    g_ce3 = make_ce3(n)
    d_ce3, F_ce3, _ = greedy_max_F_gain(n, K, g_ce3, m_hat, n_candidates=60, seed=2)
    # Test 3: starting from diagonal stripes of period 2 (mid-scale)
    g_st2 = make_stripes(n, max(1, n // 8))
    d_st2, _, _ = greedy_max_F_gain(n, K, g_st2, m_hat, n_candidates=60, seed=3)
    # Test 4: starting from random 50-50 stripes of width 2
    g_v2 = np.fromfunction(lambda i, j: (i // 2) % 2, (n, n)).astype(float)
    d_v2, _, _ = greedy_max_F_gain(n, K, g_v2, m_hat, n_candidates=60, seed=4)
    # Test 5: starting from fine-grained diagonal stripes period 1 (checkerboard) -> minimize F (i.e., backward!)
    # Actually test reverse: start from random half-frequency pattern
    rng = np.random.default_rng(10)
    # 2x2 block checkerboard (period 4)
    g_2x2 = np.fromfunction(lambda i, j: ((i // 2) + (j // 2)) % 2, (n, n)).astype(float)
    d_2x2, _, _ = greedy_max_F_gain(n, K, g_2x2, m_hat, n_candidates=60, seed=5)
    # 4x4 block checkerboard
    g_4x4 = np.fromfunction(lambda i, j: ((i // 4) + (j // 4)) % 2, (n, n)).astype(float)
    d_4x4, _, _ = greedy_max_F_gain(n, K, g_4x4, m_hat, n_candidates=60, seed=6)

    print(f"n={n:2d} | F(cb)-F(E0)={F_cb-F_E0:.3f} | d(E0)={d_E0:.3f} | d(CE3)={d_ce3:.3f} | d(diag)={d_st2:.3f} | d(v2)={d_v2:.3f} | d(2x2)={d_2x2:.3f} | d(4x4)={d_4x4:.3f}")

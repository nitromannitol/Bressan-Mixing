import numpy as np
from scipy.optimize import linear_sum_assignment

def torus_dist_matrix(n):
    coords = np.arange(n) / n
    gx, gy = np.meshgrid(coords, coords, indexing='ij')
    pts = np.stack([gx.ravel(), gy.ravel()], axis=1)
    dx = np.abs(pts[:, None, 0] - pts[None, :, 0])
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(pts[:, None, 1] - pts[None, :, 1])
    dy = np.minimum(dy, 1.0 - dy)
    return np.sqrt(dx**2 + dy**2)

def L_exact(n, p, D):
    eps = 1.0 / n
    D_after = D[np.ix_(p, p)]
    C = np.maximum(0.0, np.log((D_after + eps) / (D + eps)))
    r, c = linear_sum_assignment(-C)
    return float(C[r, c].mean())

def apply_and_track(n, moves):
    """Apply list of (axis, start, width, direction) to T_n^2; return X and Eulerian 2-shear tilde_X = V o H!"""
    N = n * n
    p = np.arange(N)
    F = np.zeros(n, dtype=int)  # cumulative horizontal displacement as function of y
    G = np.zeros(n, dtype=int)  # cumulative vertical displacement as function of x
    ys_1d = np.arange(n)
    xs_1d = np.arange(n)
    for axis, start, width, d in moves:
        x = p // n
        y = p % n
        if axis == 0:
            mask = ((y - start) % n) < width
            x = (x + np.where(mask, d, 0)) % n
            F += np.where(((ys_1d - start) % n) < width, d, 0)
        else:
            mask = ((x - start) % n) < width
            y = (y + np.where(mask, d, 0)) % n
            G += np.where(((xs_1d - start) % n) < width, d, 0)
        p = x * n + y
    # Eulerian 2-shear tilde_X = V o H:
    x0 = np.arange(N) // n
    y0 = np.arange(N) % n
    x1 = (x0 + F[y0]) % n
    y1 = (y0 + G[x1]) % n
    p_tilde = x1 * n + y1
    # Commutator E = X o tilde_X^{-1}:
    inv_tilde = np.empty(N, dtype=int)
    inv_tilde[p_tilde] = np.arange(N)
    E = p[inv_tilde]
    # Also compute support size |{z : E(z) != z}| / N and L1 norm ||X - tilde_X||_1!
    supp_frac = float(np.mean(E != np.arange(N)))
    return p, p_tilde, E, supp_frac

print("=== Testing E = X o tilde_X^{-1}: supp_frac and L_eps(E) vs c^2 and c^2*log(n) ===")
for n in [16, 24, 32]:
    D = torus_dist_matrix(n)
    print(f"\n--- n = {n} (log n = {np.log(n):.3f}) ---")
    for K in [2, 4, 8, 12]:
        if K > n // 2:
            continue
        c = 2.0 * K / n  # total W^{1,1} cost (each move has cost 2/n)

        # Case 1: fixed_alt (half-strip at 0)
        m1 = [(k % 2, 0, n // 2, 1) for k in range(K)]
        # Case 2: concentrated box-mixer on tiny strip of width w = max(1, K//2)
        w = max(1, K // 2)
        m2 = [(k % 2, 0, w, 1 if (k // 2) % 2 == 0 else -1) for k in range(K)]
        # Case 3: sweeping shear (cuts move by 1 each step!)
        m3 = [(k % 2, (k // 2) % n, n // 2, 1) for k in range(K)]
        # Case 4: random alternating strip shifts (max over 10 trials)
        rng = np.random.default_rng(100 + n + K)
        best_E_rand = 0.0
        best_supp_rand = 0.0
        for _ in range(10):
            mr = [(k % 2, int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1]))) for k in range(K)]
            _, _, Er, sr = apply_and_track(n, mr)
            Le = L_exact(n, Er, D)
            if Le > best_E_rand:
                best_E_rand = Le
                best_supp_rand = sr

        # Case 5: ALL moves narrow width=1 strips at DIFFERENT positions (to try to maximize support of E!)
        m5 = [(k % 2, (k * (n // K)) % n, 1, 1) for k in range(K)]
        # Case 6: Comb of width=1 strips interleaved with half-strip shifts!
        # Put K/2 horizontal width-1 shifts at spaced y, and K/2 vertical half-strip shifts at x=0!
        m6 = []
        for j in range(K // 2):
            m6.append((0, (j * 2) % n, 1, 1))
            m6.append((1, 0, n // 2, 1))

        row = f"K={K:2d} c={c:.3f} c^2={c**2:.4f} |"
        for label, mv in [("fixed", m1), ("box", m2), ("sweep", m3), ("comb", m6)]:
            p, pt, E, sf = apply_and_track(n, mv)
            Le = L_exact(n, E, D)
            row += f" {label}:(sf={sf:.3f},L={Le:.4f},L/c^2={Le/c**2:.2f})"
        row += f" rand:(sf={best_supp_rand:.3f},L={best_E_rand:.4f},L/c^2={best_E_rand/c**2:.2f})"
        print(row)

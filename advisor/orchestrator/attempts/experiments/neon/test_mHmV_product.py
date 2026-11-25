import numpy as np

def dist_to_seam(coord, a, b, n):
    d1 = np.abs(((coord - a + 0.5 + n/2.0) % n) - n/2.0)
    d2 = np.abs(((coord - b - 0.5 + n/2.0) % n) - n/2.0)
    return np.minimum(d1, d2)

def apply_shift(x, y, orient, a, b, sign, n):
    if orient == 0:
        mask = ((y >= a) & (y <= b)) if a <= b else ((y >= a) | (y <= b))
        x = (x + sign * mask) % n
    else:
        mask = ((x >= a) & (x <= b)) if a <= b else ((x >= a) | (x <= b))
        y = (y + sign * mask) % n
    return x, y

def compute_mH_mV(moves, n):
    yy, xx = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    x = xx.ravel().copy()
    y = yy.ravel().copy()
    N = n * n
    dH_list, dV_list = [], []
    for orient, a, b, sign in moves:
        if orient == 0:
            dH_list.append(dist_to_seam(y, a, b, n))
        else:
            dV_list.append(dist_to_seam(x, a, b, n))
        x, y = apply_shift(x, y, orient, a, b, sign, n)

    def max_1d(d_list):
        if not d_list:
            return np.zeros(N, dtype=np.float64)
        D = np.array(d_list, dtype=np.float32)
        bins = np.ceil(D).astype(np.int32)
        Rmax = n // 2
        counts = np.zeros((Rmax + 1, N), dtype=np.int32)
        for row in bins:
            np.add.at(counts, (row, np.arange(N)), 1)
        cum = np.cumsum(counts[1:], axis=0)
        rs = np.arange(1, Rmax + 1, dtype=np.float64)[:, None]
        return np.max(cum / (2.0 * rs), axis=0)

    return max_1d(dH_list), max_1d(dV_list)

print("=== Testing |{4 * mH_tilde * mV_tilde > 1/2}| vs delta0^2 * log(2/delta0) ===")
for n in [64, 128, 256]:
    for K in [4, 8, 16, 32]:
        if K > n // 2:
            continue
        delta0 = 2.0 * K / n
        # 1. Half static H at y=0, half static V at x=0
        mv1 = [(0, 0, n//2-1, 1)] * (K//2) + [(1, 0, n//2-1, 1)] * (K - K//2)
        # 2. Alternating static H and V
        mv2 = [(t%2, 0, n//2-1, 1) for t in range(K)]
        # 3. Diagonal sweep H and V
        mv3 = [(t%2, (t//2)%n, (t//2 + n//2 - 1)%n, 1) for t in range(K)]
        # 4. Random shifts
        rng = np.random.default_rng(n * 100 + K)
        mv4 = [(int(rng.integers(0,2)), int(a:=rng.integers(0,n)), int((a+n//2-1)%n), 1) for _ in range(K)]
        # 5. Thin box (width = 2) alternating
        mv5 = [(t%2, 0, 1, 1) for t in range(K)]
        res = []
        for name, mv in [('stat', mv1), ('alt', mv2), ('diag', mv3), ('rand', mv4), ('box2', mv5)]:
            mH, mV = compute_mH_mV(mv, n)
            frac = np.mean(4.0 * mH * mV > 0.5)
            norm_ratio = frac / (delta0**2 * np.log(2.0 / delta0))
            res.append(f"{name}:{frac:.5f}({norm_ratio:.2f})")
        print(f"n={n:3d} K={K:2d} d0={delta0:.4f}: " + " ".join(res))

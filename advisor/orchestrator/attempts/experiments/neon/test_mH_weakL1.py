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

def compute_mH_tilde(moves, n):
    """
    Compute exact Lagrangian 1D maximal function along moving trajectories:
    mH_tilde(u) = max_{r in {1, 2, ..., n//2}} (1 / (2*r)) * sum_{t: H} 1_{delta_t^H(u) <= r}
    and similarly mV_tilde(u).
    """
    yy, xx = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    x = xx.ravel().copy()
    y = yy.ravel().copy()
    N = n * n
    K = len(moves)
    dH_list = []
    dV_list = []
    for orient, a, b, sign in moves:
        if orient == 0:
            dH_list.append(dist_to_seam(y, a, b, n))
        else:
            dV_list.append(dist_to_seam(x, a, b, n))
        x, y = apply_shift(x, y, orient, a, b, sign, n)

    def max_1d(d_list):
        if not d_list:
            return np.zeros(N, dtype=np.float64)
        D = np.array(d_list, dtype=np.float32) # (KH, N)
        # bucket distances into integer ceil(d) in 1..n//2
        bins = np.ceil(D).astype(np.int32) # values in 1..n//2
        # For each u, cumsum over r = 1..n//2
        Rmax = n // 2
        counts = np.zeros((Rmax + 1, N), dtype=np.int32)
        for row in bins:
            np.add.at(counts, (row, np.arange(N)), 1)
        cum = np.cumsum(counts[1:], axis=0) # (Rmax, N)
        rs = np.arange(1, Rmax + 1, dtype=np.float64)[:, None]
        return np.max(cum / (2.0 * rs), axis=0)

    return max_1d(dH_list), max_1d(dV_list)

def weak_L1_norm(arr):
    s = np.sort(arr)[::-1]
    N = len(s)
    ranks = np.arange(1, N + 1, dtype=np.float64) / N
    return np.max(s * ranks)

# Test SA to maximize weak_L1_norm(mH_tilde) and mean(log(1 + mH_tilde)) at unit cost K = n/2!
def sa_mH(n, steps=400, seed=0):
    K = n // 2
    rng = np.random.default_rng(seed)
    moves = [(int(rng.integers(0,2)), int(a:=rng.integers(0,n)), int((a+rng.integers(1,n)-1)%n), int(rng.choice([-1,1]))) for _ in range(K)]
    mH, mV = compute_mH_tilde(moves, n)
    best = weak_L1_norm(mH)
    cur = best
    best_moves = list(moves)
    for it in range(steps):
        T = 0.05 * (0.02 ** (it / steps))
        cand = list(moves)
        idx = int(rng.integers(0, K))
        r = rng.random()
        if r < 0.35:
            o = int(rng.integers(0, 2))
            a = int(rng.integers(0, n))
            w = int(rng.integers(1, n))
            cand[idx] = (o, a, (a + w - 1) % n, int(rng.choice([-1, 1])))
        elif r < 0.7:
            j = int(rng.integers(0, K))
            cand[idx] = cand[j]
        else:
            o, a, b, s = cand[idx]
            a = (a + int(rng.choice([-1, 1]))) % n
            if (b - a) % n != n - 1:
                cand[idx] = (o, a, b, s)
        mH, _ = compute_mH_tilde(cand, n)
        sc = weak_L1_norm(mH)
        if sc >= cur or rng.random() < np.exp((sc - cur) / T):
            moves = cand
            cur = sc
            if sc > best:
                best = sc
                best_moves = list(moves)
    mH, mV = compute_mH_tilde(best_moves, n)
    return best, np.mean(np.log(1 + mH)), best_moves

print("=== Testing weak-L1 norm of Lagrangian 1D maximal function mH_tilde at K = n/2 ===")
for n in [16, 32, 64]:
    K = n // 2
    # 1. Static H
    mH_st, _ = compute_mH_tilde([(0, 0, n//2 - 1, 1)] * K, n)
    # 2. Fast vertical advection + static H (half V, half H)
    mv_adv = [(0, 0, n//2 - 1, 1) if t%2==0 else (1, 0, n//2 - 1, 1) for t in range(K)]
    mH_adv, _ = compute_mH_tilde(mv_adv, n)
    # 3. Slow vertical advection (1 V every 4 H)
    mv_slow = [(1, 0, n//2 - 1, 1) if t%5==0 else (0, 0, n//2 - 1, 1) for t in range(K)]
    mH_slow, _ = compute_mH_tilde(mv_slow, n)
    # 4. SA search
    w_sa, mlog_sa, _ = sa_mH(n, steps=350, seed=n)
    print(f"n={n:2d}: static_wL1={weak_L1_norm(mH_st):.4f} (mlog={np.mean(np.log(1+mH_st)):.4f}) | adv_wL1={weak_L1_norm(mH_adv):.4f} | slow_wL1={weak_L1_norm(mH_slow):.4f} | SA_wL1={w_sa:.4f} (mlog={mlog_sa:.4f})")

# Also test an explicit Obstruction-16 style multi-speed vertical flow + static H at n=64, 128, 256!
print("\n=== Explicit multi-scale / Baker-advected mH_tilde tests ===")
for n in [32, 64, 128, 256]:
    K = n // 2
    # 1. Baker-like vertical scrambling during static H: alternate H at y=0 with V at varying bands
    # Actually try moving a V-band at speed 1/Lambda across y=0, and also multi-band V
    # Try: K/2 H-shifts at y=0, interleaved with V-shifts that swap fresh strips across y=0!
    # Best attempt to maximize |{mH_tilde >= L}| for L = 4:
    L = 4
    moves_cyc = []
    # Do 2*L H-shifts at y=0, then 2 V-shifts on [0, n/2] -> repeats!
    for t in range(K):
        if (t % (2*L + 2)) < 2*L:
            moves_cyc.append((0, 0, n//2 - 1, 1))
        else:
            moves_cyc.append((1, 0, n//2 - 1, 1))
    mH_cyc, _ = compute_mH_tilde(moves_cyc, n)
    # Also try multi-scale: jump V by 1 every 8 steps on [0, n/4], by 2 every 16 on [n/4, n/2], etc.
    moves_ms = []
    B = int(np.log2(n)) - 2
    w_col = max(1, n // B)
    for t in range(K):
        if t % 2 == 0:
            moves_ms.append((0, 0, n//2 - 1, 1))
        else:
            # pick which band moves
            j = (t // 2) % B
            moves_ms.append((1, (j * w_col) % n, ((j + 1) * w_col - 1) % n, 1))
    mH_ms, _ = compute_mH_tilde(moves_ms, n)
    # Also try: H seam at y=0, V shifts jumping back and forth (oscillating)
    moves_vosc = [(0, 0, n//2-1, 1) if t%2==0 else (1, 0, n//2-1, 1 if (t//2)%2==0 else -1) for t in range(K)]
    mH_vosc, _ = compute_mH_tilde(moves_vosc, n)
    print(f"n={n:3d}: cyc_wL1={weak_L1_norm(mH_cyc):.4f} (mlog={np.mean(np.log(1+mH_cyc)):.4f}) | ms_wL1={weak_L1_norm(mH_ms):.4f} | vosc_wL1={weak_L1_norm(mH_vosc):.4f}")

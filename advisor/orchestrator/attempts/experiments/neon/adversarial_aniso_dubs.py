import numpy as np

def dist_to_seam(coord, a, b, n):
    d1 = np.abs(((coord - a + 0.5 + n/2.0) % n) - n/2.0)
    d2 = np.abs(((coord - b - 0.5 + n/2.0) % n) - n/2.0)
    return np.minimum(d1, d2)

def apply_shift(x, y, orient, a, b, sign, n):
    if orient == 0:
        if a <= b:
            mask = (y >= a) & (y <= b)
        else:
            mask = (y >= a) | (y <= b)
        x = (x + sign * mask) % n
    else:
        if a <= b:
            mask = (x >= a) & (x <= b)
        else:
            mask = (x >= a) | (x <= b)
        y = (y + sign * mask) % n
    return x, y

def precompute_deltas(moves, n, frozen=False):
    K = len(moves)
    yy, xx = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    x = xx.ravel().copy()
    y = yy.ravel().copy()
    N = n * n
    orients = np.empty(K, dtype=np.int8)
    deltas = np.empty((K, N), dtype=np.float32)
    for t, (orient, a, b, sign) in enumerate(moves):
        orients[t] = orient
        if orient == 0:
            deltas[t] = dist_to_seam(y, a, b, n)
        else:
            deltas[t] = dist_to_seam(x, a, b, n)
        if not frozen:
            x, y = apply_shift(x, y, orient, a, b, sign, n)
    return orients, deltas

def eval_W_aniso_fast(moves, n, frozen=False, pairs=None):
    orients, deltas = precompute_deltas(moves, n, frozen=frozen)
    K, N = deltas.shape
    if pairs is None:
        # Use all (dx0, dy0) with dx0, dy0 in {0, 1, 2, ..., n//2} for small n, or dyadic+dense
        if n <= 20:
            vals = list(range(0, n//2 + 1))
        else:
            vals = sorted(set([0, 1, 2, 3, 4, 6, 8, 12, 16, n//4, n//2]))
            vals = [v for v in vals if v <= n//2]
        pairs = [(dx0, dy0) for dx0 in vals for dy0 in vals if dx0 + dy0 > 0]
    W = np.ones(N, dtype=np.float64)
    # Vectorize across all pairs simultaneously! (P, N)
    P = len(pairs)
    dx = np.array([p[0] for p in pairs], dtype=np.int32)[:, None] * np.ones((1, N), dtype=np.int32)
    dy = np.array([p[1] for p in pairs], dtype=np.int32)[:, None] * np.ones((1, N), dtype=np.int32)
    s0 = (dx + dy).astype(np.float64)
    for t in range(K):
        d_t = deltas[t][None, :]
        if orients[t] == 0:
            dx += (d_t <= dy)
        else:
            dy += (d_t <= dx)
    ratios = (dx + dy) / s0
    W = np.max(ratios, axis=0)
    return np.mean(np.log(W)), np.max(W), W

def optimize_sa(n, K, frozen=False, steps=400, seed=0):
    rng = np.random.default_rng(seed)
    # Start from random moves (arbitrary widths!)
    moves = []
    for _ in range(K):
        o = int(rng.integers(0, 2))
        a = int(rng.integers(0, n))
        w = int(rng.integers(1, n))
        b = (a + w - 1) % n
        s = int(rng.choice([-1, 1]))
        moves.append((o, a, b, s))

    # Fast dyadic+small pairs for SA
    vals = sorted(set([0, 1, 2, 3, 4, 6, 8, n//4, n//2]))
    vals = [v for v in vals if v <= n//2]
    pairs = [(dx0, dy0) for dx0 in vals for dy0 in vals if dx0 + dy0 > 0]

    best_score, _, _ = eval_W_aniso_fast(moves, n, frozen=frozen, pairs=pairs)
    cur_score = best_score
    best_moves = list(moves)

    for it in range(steps):
        T = 0.08 * (0.01 ** (it / steps))
        cand = list(moves)
        idx = int(rng.integers(0, K))
        r = rng.random()
        if r < 0.25:
            # change one move completely
            o = int(rng.integers(0, 2))
            a = int(rng.integers(0, n))
            w = int(rng.integers(1, n))
            cand[idx] = (o, a, (a + w - 1) % n, int(rng.choice([-1, 1])))
        elif r < 0.55:
            # jitter seam a or b
            o, a, b, s = cand[idx]
            if rng.random() < 0.5:
                a = (a + int(rng.choice([-2, -1, 1, 2]))) % n
            else:
                b = (b + int(rng.choice([-2, -1, 1, 2]))) % n
            if (b - a) % n != n - 1:
                cand[idx] = (o, a, b, s)
        elif r < 0.80:
            # copy a neighbor move (encourages coherent stacks/blocks)
            j = int(rng.integers(0, K))
            cand[idx] = cand[j]
        else:
            # swap two moves
            j = int(rng.integers(0, K))
            cand[idx], cand[j] = cand[j], cand[idx]

        sc, _, _ = eval_W_aniso_fast(cand, n, frozen=frozen, pairs=pairs)
        if sc >= cur_score or rng.random() < np.exp((sc - cur_score) / T):
            moves = cand
            cur_score = sc
            if sc > best_score:
                best_score = sc
                best_moves = list(moves)

    # Exact evaluation on best_moves
    full_vals = list(range(0, n//2 + 1))
    full_pairs = [(dx0, dy0) for dx0 in full_vals for dy0 in full_vals if dx0 + dy0 > 0]
    exact_score, max_W, _ = eval_W_aniso_fast(best_moves, n, frozen=frozen, pairs=full_pairs)
    return exact_score, max_W, best_moves

print("=== Adversarial SA search maximizing mean(log W_aniso) at unit cost K = n/2 ===")
for n in [12, 16, 24]:
    K = n // 2
    # Compare with static step shear
    static = [(0, 0, n//2 - 1, 1)] * K
    full_vals = list(range(0, n//2 + 1))
    full_pairs = [(dx0, dy0) for dx0 in full_vals for dy0 in full_vals if dx0 + dy0 > 0]
    sc_stat, _, _ = eval_W_aniso_fast(static, n, frozen=False, pairs=full_pairs)

    sc_mov, mw_mov, bm_mov = optimize_sa(n, K, frozen=False, steps=500, seed=100+n)
    sc_frz, mw_frz, bm_frz = optimize_sa(n, K, frozen=True, steps=500, seed=200+n)
    print(f"n={n:2d} (K={K:2d}): static={sc_stat:.4f} | SA_moving={sc_mov:.4f} (maxW={mw_mov:.1f}) | SA_frozen={sc_frz:.4f} (maxW={mw_frz:.1f})")
    # Print summary of best moving sequence (how many H vs V, unique seam positions)
    nH = sum(1 for m in bm_mov if m[0]==0)
    nV = K - nH
    print(f"   best_moving: nH={nH}, nV={nV}, moves[:6]={bm_mov[:6]}")

print("\n=== Test multi-seam interleaved / Cantor / fractal seam constructions at n=32, 64, 128 ===")
for n in [32, 64, 128]:
    K = n // 2
    # 1. Interleaved static H and V with 2 pairs of seams (4 H seams, 4 V seams -> wait each shift has 2 seams!)
    # Try M equidistant H seams + M equidistant V seams
    res_str = []
    for M in [1, 2, 4, 8, max(1, int(np.sqrt(n)))]:
        moves = []
        for t in range(K):
            o = t % 2
            idx = (t // 2) % M
            a = (idx * (n // M)) % n
            b = (a + max(1, n // (2 * M)) - 1) % n
            moves.append((o, a, b, 1))
        sc, mw, _ = eval_W_aniso_fast(moves, n, frozen=False)
        res_str.append(f"M={M}:{sc:.4f}")
    # 2. Geometric/dyadic progression of seams!
    moves_geo = []
    for t in range(K):
        o = t % 2
        # choose seam at distance 2^j mod n
        j = (t // 2) % int(np.log2(n))
        a = (1 << j) % n
        b = (a + n//2 - 1) % n
        moves_geo.append((o, a, b, 1))
    sc_geo, _, _ = eval_W_aniso_fast(moves_geo, n, frozen=False)
    # 3. 1D-only multi-seam (pure H with M seams)
    moves_1d = []
    M = int(np.sqrt(n))
    for t in range(K):
        a = ((t % M) * (n // M)) % n
        b = (a + n // (2 * M) - 1) % n
        moves_1d.append((0, a, b, 1))
    sc_1d, _, _ = eval_W_aniso_fast(moves_1d, n, frozen=False)
    # 4. Concentric H & V alternating with speed 1/2^j (multi-scale surfing attempt)
    moves_ms = []
    for t in range(K):
        # bit-reversal order of seam positions!
        bits = int(np.log2(n)) - 1
        val = int(f"{t:0{bits}b}"[::-1], 2)
        o = t % 2
        a = val % n
        b = (a + n//2 - 1) % n
        moves_ms.append((o, a, b, 1))
    sc_ms, _, _ = eval_W_aniso_fast(moves_ms, n, frozen=False)
    print(f"n={n:3d}: " + " ".join(res_str) + f" | geo={sc_geo:.4f} | 1D_sqrt={sc_1d:.4f} | bitrev={sc_ms:.4f}")

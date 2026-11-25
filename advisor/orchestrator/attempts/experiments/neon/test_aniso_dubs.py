import numpy as np
import time

def apply_shift(x, y, orient, a, b, sign, n):
    """Apply single band shift to arrays x, y (mod n)."""
    # band is [a, b] mod n (inclusive)
    if orient == 0:  # Horizontal shift of rows y in [a, b]
        if a <= b:
            mask = (y >= a) & (y <= b)
        else:
            mask = (y >= a) | (y <= b)
        x = (x + sign * mask) % n
    else:  # Vertical shift of cols x in [a, b]
        if a <= b:
            mask = (x >= a) & (x <= b)
        else:
            mask = (x >= a) | (x <= b)
        y = (y + sign * mask) % n
    return x, y

def dist_to_seam(coord, a, b, n):
    """
    1D distance from integer grid point coord in {0,...,n-1}
    to nearest of the two half-integer seams s1 = a - 0.5, s2 = b + 0.5 (mod n).
    Note: doubled integer distance 2*dist is always an odd integer >= 1.
    Returns float distance in {0.5, 1.5, ..., n/2 - 0.5}.
    """
    # distance to a - 0.5:
    # if coord == a, dist = 0.5; if coord == a-1, dist = 0.5
    d1 = np.abs(((coord - a + 0.5 + n/2.0) % n) - n/2.0)
    d2 = np.abs(((coord - b - 0.5 + n/2.0) % n) - n/2.0)
    return np.minimum(d1, d2)

def compute_W_aniso(moves, n, exact_all_pairs=False):
    """
    Compute exact W_aniso(u) for all u in Z_n^2 under sequence `moves`
    of (orient, a, b, sign).
    First precompute trajectories and seam distances delta_t(u) for t = 0..K-1.
    """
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
        x, y = apply_shift(x, y, orient, a, b, sign, n)

    # Check all initial (dx0, dy0) with 0 <= dx0, dy0 <= n//2, dx0+dy0 >= 1
    # Wait: for fast testing on larger n, notice if we test all dx0, dy0 in {0, 1, 2, ..., n//2}
    # for n <= 32, (n//2+1)^2 <= 289 pairs, super fast in numpy!
    # For larger n, test dyadic + dense small values!
    if exact_all_pairs or n <= 32:
        vals = np.arange(0, n // 2 + 1)
    else:
        vals = np.unique(np.concatenate([
            np.arange(0, 12),
            np.unique(np.round(np.geomspace(12, n // 2, 16)).astype(int))
        ]))

    # Vectorize over (dx0, dy0) pairs in batches or loop over pairs
    W = np.ones(N, dtype=np.float64)
    for dx0 in vals:
        for dy0 in vals:
            s0 = dx0 + dy0
            if s0 == 0:
                continue
            dx = np.full(N, dx0, dtype=np.int32)
            dy = np.full(N, dy0, dtype=np.int32)
            for t in range(K):
                if orients[t] == 0:
                    dx += (deltas[t] <= dy)
                else:
                    dy += (deltas[t] <= dx)
            ratio = (dx + dy) / float(s0)
            np.maximum(W, ratio, out=W)
    return W, x, y

def verify_upper_bound(moves, n):
    """Verify 100% rigorously that d(sigma(u), sigma(v)) <= min(W(u), W(v)) * d(u, v) for all u, v."""
    W, xf, yf = compute_W_aniso(moves, n, exact_all_pairs=True)
    yy, xx = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    x0 = xx.ravel()
    y0 = yy.ravel()
    dx0 = np.abs(x0[:, None] - x0[None, :])
    dx0 = np.minimum(dx0, n - dx0)
    dy0 = np.abs(y0[:, None] - y0[None, :])
    dy0 = np.minimum(dy0, n - dy0)
    d0 = dx0 + dy0

    dxf = np.abs(xf[:, None] - xf[None, :])
    dxf = np.minimum(dxf, n - dxf)
    dyf = np.abs(yf[:, None] - yf[None, :])
    dyf = np.minimum(dyf, n - dyf)
    df = dxf + dyf

    Wmin = np.minimum(W[:, None], W[None, :])
    mask = d0 > 0
    max_excess = np.max(df[mask] - Wmin[mask] * d0[mask])
    return max_excess, np.mean(np.log(W)), np.max(W)

def make_benchmarks(n):
    K = n // 2
    benches = {}
    # 1. Static step shear
    benches['static_step'] = [(0, 0, n//2 - 1, 1)] * K
    # 2. Sweeping shear speed 1
    benches['sweep_1'] = [(0, t % n, (t + n//2 - 1) % n, 1) for t in range(K)]
    # 3. Sweeping shear speed 0.5
    benches['sweep_0.5'] = [(0, (t//2) % n, (t//2 + n//2 - 1) % n, 1) for t in range(K)]
    # 4. Alternating static H and V (+1)
    benches['alt_static_pos'] = [(t % 2, 0, n//2 - 1, 1) for t in range(K)]
    # 5. Alternating static H and V (oscillating +-1)
    benches['alt_static_osc'] = [(t % 2, 0, n//2 - 1, 1 if (t//2)%2==0 else -1) for t in range(K)]
    # 6. Coupled diagonal sweep (H and V moving at speed 1 per pair)
    benches['diag_sweep_pos'] = [(t % 2, (t//2) % n, (t//2 + n//2 - 1) % n, 1) for t in range(K)]
    benches['diag_sweep_osc'] = [(t % 2, (t//2) % n, (t//2 + n//2 - 1) % n, 1 if (t//2)%2==0 else -1) for t in range(K)]
    # 7. Coupled diagonal sweep slower (speed 0.5 per pair)
    benches['diag_sweep_slow'] = [(t % 2, (t//4) % n, (t//4 + n//2 - 1) % n, 1) for t in range(K)]
    # 8. Obstruction 20 style: sweep H + static osc V
    benches['obs20_mix'] = [(0, (t//2) % n, (t//2 + n//2 - 1) % n, 1) if t%2==0 else (1, 0, n//2-1, 1 if (t//2)%2==0 else -1) for t in range(K)]
    # 9. Random wide shifts
    rng = np.random.default_rng(42)
    benches['random_wide'] = [(int(rng.integers(0,2)), int(a := rng.integers(0,n)), int((a + n//2 - 1)%n), int(rng.choice([-1,1]))) for _ in range(K)]
    # 10. Multi-pass Cat/Baker-like: alternating H and V sweeps with step 2
    benches['multipass_2'] = [(t % 2, ((t//2)*2) % n, ((t//2)*2 + n//2 - 1) % n, 1) for t in range(K)]
    # 11. Concentric shrinking box-mixer style (localized widths)
    moves_box = []
    m = max(2, int(np.sqrt(n)))
    for t in range(K):
        a = (t // 2) % m
        moves_box.append((t % 2, a, (a + m//2) % n, 1))
    benches['box_sqrt_n'] = moves_box
    # 12. Very small box m = 2
    benches['box_2'] = [(t % 2, 0, 1, 1) for t in range(K)]
    return benches

print("=== Exact verification of d(sigma(u),sigma(v)) <= min(W(u),W(v)) d(u,v) at n=16 ===")
for name, moves in make_benchmarks(16).items():
    exc, mlog, wmax = verify_upper_bound(moves, 16)
    print(f"{name:18s}: max_excess={exc:7.3f}, mean_log_W={mlog:.4f}, max_W={wmax:.2f}")

print("\n=== Scaling of mean(log W_aniso) with n = 16, 32, 64, 128 ===")
for name in ['static_step', 'sweep_1', 'sweep_0.5', 'alt_static_pos', 'alt_static_osc',
             'diag_sweep_pos', 'diag_sweep_osc', 'diag_sweep_slow', 'obs20_mix',
             'random_wide', 'multipass_2', 'box_sqrt_n', 'box_2']:
    res = []
    for n in [16, 32, 64, 128]:
        moves = make_benchmarks(n)[name]
        W, _, _ = compute_W_aniso(moves, n, exact_all_pairs=(n <= 32))
        res.append(f"{np.mean(np.log(W)):.4f}")
    print(f"{name:18s}: " + "  ".join(res))

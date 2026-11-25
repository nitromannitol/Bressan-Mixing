import numpy as np
import time

def build_logbesov_multiplier(n, eps=None):
    if eps is None:
        eps = 1.0 / n
    freqs = np.fft.fftfreq(n, d=1.0/n)
    kx, ky = np.meshgrid(freqs, freqs, indexing='ij')
    k2 = kx**2 + ky**2
    u_nodes, u_weights = np.polynomial.legendre.leggauss(48)
    a, b = np.log(eps**2), 0.0
    s_vals = np.exp(0.5 * (b - a) * u_nodes + 0.5 * (a + b))
    w_vals = 0.5 * (b - a) * u_weights
    M = np.zeros((n, n), dtype=np.float64)
    for s, w in zip(s_vals, w_vals):
        M += w * (1.0 - np.exp(-8.0 * (np.pi**2) * k2 * s))
    return M

def F_eps(g, M):
    ghat = np.fft.fft2(g) / g.size
    return float(np.sum(M * (np.abs(ghat)**2)))

def apply_K(g, M):
    return np.fft.ifft2(M * np.fft.fft2(g)).real

def compose_perm(n, moves):
    """Return index arrays (X, Y) such that (g o pi)[i, j] = g[X[i,j], Y[i,j]].
    Wait: applying move m to image g maps g -> g_new.
    For move ('H', a, w, d): g_new[i, j] = g[(i - d)%n, j] if j in [a, a+w) else g[i, j]."""
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    for direction, a, w, d in moves:
        if direction == 'H':
            rows = (np.arange(w) + a) % n
            X[:, rows] = np.roll(X[:, rows], d, axis=0)
            Y[:, rows] = np.roll(Y[:, rows], d, axis=0)
        else:
            cols = (np.arange(w) + a) % n
            X[cols, :] = np.roll(X[cols, :], d, axis=1)
            Y[cols, :] = np.roll(Y[cols, :], d, axis=1)
    return X, Y

def invert_perm(X, Y):
    n = X.shape[0]
    Xi = np.empty_like(X)
    Yi = np.empty_like(Y)
    I, J = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    Xi[X, Y] = I
    Yi[X, Y] = J
    return Xi, Yi

def max_delta_F_over_Linf(X, Y, M, restarts=5, iters=60, seed=0):
    """Maximize F_eps(g o pi) - F_eps(g) over g in [0, 1]^{n x n}
    (equivalently 1/4 * max over h in [-1, 1]^{n x n} since F_eps(const) = 0).
    Uses projected gradient ascent + binary sign rounding."""
    rng = np.random.default_rng(seed)
    n = X.shape[0]
    Xi, Yi = invert_perm(X, Y)
    best_val = -1e18
    for r in range(restarts):
        if r == 0:
            # Start from top eigenvector of A = pi^* K pi - K (via power shift)
            h = rng.standard_normal((n, n))
            h /= np.linalg.norm(h)
            shift = float(np.max(M)) + 1.0
            for _ in range(40):
                hp = h[X, Y]
                Khp = apply_K(hp, M)
                Ah = Khp[Xi, Yi] - apply_K(h, M)
                h = Ah + shift * h
                h /= np.linalg.norm(h)
            h = np.sign(h)
        elif r == 1:
            # Start from coarse horizontal half
            h = np.ones((n, n))
            h[:, n//2:] = -1.0
        else:
            h = rng.choice([-1.0, 1.0], size=(n, n))
        # Projected gradient ascent on h in [-1, 1]
        lr = 2.0
        for it in range(iters):
            hp = h[X, Y]
            Khp = apply_K(hp, M)
            grad = 2.0 * (Khp[Xi, Yi] - apply_K(h, M))  # gradient of n^2 * Delta F(h)
            # Optimal Frank-Wolfe / steep step
            h_new = np.clip(h + lr * grad, -1.0, 1.0)
            val_new = 0.25 * (F_eps(h_new[X, Y], M) - F_eps(h_new, M))
            val_old = 0.25 * (F_eps(h[X, Y], M) - F_eps(h, M))
            if val_new > val_old + 1e-12:
                h = h_new
            else:
                lr *= 0.5
                if lr < 1e-3:
                    break
        # Try sign-rounded too
        for cand in (h, np.sign(h)):
            val = 0.25 * (F_eps(cand[X, Y], M) - F_eps(cand, M))
            if val > best_val:
                best_val = val
    return best_val

def make_flows(n, rng):
    """Build diverse alternating-shear flows of FIXED continuous cost E(b) = 2 (K = n moves)."""
    flows = {}
    # 1. Single horizontal half-shift of amplitude 1/2 (K = n/2) + vertical half-shift of 1/2 (K = n/2)
    flows['2_stage_VH'] = [('H', 0, n//2, 1)] * (n//2) + [('V', 0, n//2, 1)] * (n//2)
    # 2. Rapidly alternating fixed half-shifts (Trotter autonomous)
    moves = []
    for k in range(n // 2):
        moves.append(('H', 0, n//2, 1))
        moves.append(('V', 0, n//2, 1))
    flows['trotter_fixed'] = moves
    # 3. Random half-torus alternating shifts (w = n/2, random start, random sign)
    moves = []
    for k in range(n):
        d = 'H' if k % 2 == 0 else 'V'
        a = int(rng.integers(0, n))
        s = int(rng.choice([-1, 1]))
        moves.append((d, a, n//2, s))
    flows['rand_half_alt'] = moves
    # 4. Random arbitrary-width alternating shifts
    moves = []
    for k in range(n):
        d = 'H' if k % 2 == 0 else 'V'
        a = int(rng.integers(0, n))
        w = int(rng.integers(1, n//2 + 1))
        s = int(rng.choice([-1, 1]))
        moves.append((d, a, w, s))
    flows['rand_anyw_alt'] = moves
    # 5. Multi-scale checkerboard partial (first n moves of optimal checkerboard mixer)
    # Stage m uses 2^m strips of width n/2^{m+1} shifted by n/2^{m+1}, cost = n/2 per half-stage
    # Wait: total n moves = 1 full doubling stage! Let's instead do 1 move at EVERY dyadic scale!
    moves = []
    # Mix of fine & coarse alternating cuts:
    scales = [1 << j for j in range(int(np.log2(n)))]  # 1, 2, 4, ..., n/2
    for k in range(n):
        d = 'H' if k % 2 == 0 else 'V'
        w = scales[k % len(scales)]
        a = int(rng.integers(0, n))
        s = int(rng.choice([-1, 1]))
        moves.append((d, a, w, s))
    flows['multiscale_alt'] = moves
    # 6. Drifting-seam alternating half-shifts (flushing seam by +1 each step!)
    moves = []
    for k in range(n // 2):
        moves.append(('H', k % n, n//2, 1))
        moves.append(('V', k % n, n//2, 1))
    flows['drifting_half'] = moves
    # 7. Standard cat-like linear shear approximation: H by i, V by j (cost = 2)
    # Wait: linear shear (x, y) -> (x + y, y) has TV(y) = 2 on T^1 (triangle wave)!
    # Implement triangle wave of amplitude n/4 (max shift n/4, TV = n/2 -> n/2 moves each H and V)
    moves = []
    for step in range(n // 4):
        # shift rows [step, n/2 - step) right by 1 (builds triangle wave of height n/4)
        w = n // 2 - 2 * step
        if w > 0:
            moves.append(('H', step, w, 1))
            moves.append(('H', n // 2 + step, w, -1))
    for step in range(n // 4):
        w = n // 2 - 2 * step
        if w > 0:
            moves.append(('V', step, w, 1))
            moves.append(('V', n // 2 + step, w, -1))
    flows['triangle_cat'] = moves[:n]
    return flows

if __name__ == "__main__":
    rng = np.random.default_rng(42)
    print(f"{'Flow family':16s} | {'n=16':>8s} | {'n=32':>8s} | {'n=64':>8s} | {'n=128':>8s} | {'128/log':>7s}")
    print("-" * 70)
    results = {}
    ns = [16, 32, 64, 128]
    for n in ns:
        M = build_logbesov_multiplier(n, eps=1.0/n)
        flows = make_flows(n, np.random.default_rng(100 + n))
        for name, moves in flows.items():
            X, Y = compose_perm(n, moves)
            val = max_delta_F_over_Linf(X, Y, M, restarts=4, iters=50, seed=7)
            results.setdefault(name, {})[n] = val
    for name in results:
        vals = [results[name][n] for n in ns]
        print(f"{name:16s} | {vals[0]:8.4f} | {vals[1]:8.4f} | {vals[2]:8.4f} | {vals[3]:8.4f} | {vals[3]/np.log(128):7.4f}")

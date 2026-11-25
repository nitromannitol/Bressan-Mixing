import numpy as np
import math

def build_log_weight(n):
    """Exact discrete analogue of w_eps(k) = 0.5 * log((1 + |k|^2) / (1 + eps^2 |k|^2))
    with eps = 1/n, matching sum_{k != 0} log_2(1 + |k|) |f_hat(k)|^2."""
    kx = np.fft.fftfreq(n) * n
    ky = np.fft.fftfreq(n) * n
    KX, KY = np.meshgrid(kx, ky, indexing='ij')
    k2 = KX**2 + KY**2
    eps = 1.0 / n
    # Exact Löwner-monotone weight: 0.5 * log((1 + k2) / (1 + eps^2 * k2))
    w = 0.5 * np.log((1.0 + k2) / (1.0 + (eps**2) * k2))
    w[0, 0] = 0.0
    return w

def Q_eps(f, w):
    """Compute sum_{k} w(k) |f_hat(k)|^2 for f on T_n^2 (normalized so ||f||_2^2 = mean(f^2))."""
    fhat = np.fft.fft2(f) / f.size
    return float(np.sum(w * (np.abs(fhat)**2)))

def apply_perm(f, px, py):
    """Pushforward f_1(x, y) = f_0(W^{-1}(x, y)), i.e. f_1[px, py] = f_0."""
    out = np.empty_like(f)
    out[px, py] = f
    return out

def apply_shear_H(px, py, shift_y):
    n = px.shape[0]
    return (px + shift_y[py]) % n, py

def apply_shear_V(px, py, shift_x):
    n = px.shape[0]
    return px, (py + shift_x[px]) % n

def make_cantor_1d(n):
    """Discrete 1D nested Cantor-like staircase of TV = n."""
    # Place jumps on a nested subset of rows so density spikes across scales
    g = np.zeros(n, dtype=np.int64)
    # Build recursive Cantor measure of total mass n//2
    mass = np.ones(n, dtype=np.float64)
    # Concentrate recursively onto left/right thirds-like blocks
    def refine(lo, hi, depth):
        if hi - lo <= 2 or depth <= 0:
            return
        mid1 = lo + (hi - lo) // 4
        mid2 = hi - (hi - lo) // 4
        mass[mid1:mid2] = 0.0
        mass[lo:mid1] *= 2.0
        mass[mid2:hi] *= 2.0
        refine(lo, mid1, depth - 1)
        refine(mid2, hi, depth - 1)
    refine(0, n, int(math.log2(n)) - 1)
    mass = mass * (n / 2.0) / np.sum(mass)
    g = np.round(np.cumsum(mass)).astype(np.int64)
    tv = int(np.sum(np.abs(np.diff(np.append(g, g[0])))))
    return g % n, tv / float(n)

def max_Q_jump_over_f(px, py, w, n_restarts=12, n_steps=400, rng=None):
    """Adversarially maximize Q_eps(f o W^{-1}) - Q_eps(f) over f in {-1, +1}^{n x n}
    using exact spectral-gradient steepest ascent + continuous L^infty relaxation (projected gradient)."""
    n = px.shape[0]
    # Inverse map: inv_px[px, py] = X, inv_py[px, py] = Y
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    inv_px = np.empty_like(X)
    inv_py = np.empty_like(Y)
    inv_px[px, py] = X
    inv_py[px, py] = Y

    # Notice: Q_eps(f o W^{-1}) - Q_eps(f) = <f, (U^* L U - L) f>
    # Since gradient wrt f (in L^2) is 2 (U^* L U - L) f, projected gradient ascent onto [-1, 1]^{n^2}
    # finds local/global maxima over ||f||_infty <= 1 (and extreme points lie in {-1, +1} when convex,
    # plus we round to {-1, +1} too!).
    def L_op(g):
        return np.fft.ifft2(w * np.fft.fft2(g)).real

    def grad(f):
        f1 = f[inv_px, inv_py]
        Lf1 = L_op(f1)
        # U^* Lf1 = Lf1[px, py]
        return 2.0 * (Lf1[px, py] - L_op(f))

    best_cont = -1e9
    best_bin = -1e9
    if rng is None:
        rng = np.random.default_rng(42)

    # Structured seeds: half-bands, high-freq stripes, butterfly V-valley, checkerboard, random
    seeds = []
    seeds.append(np.where(Y < n // 2, 1.0, -1.0))
    seeds.append(np.where(X < n // 2, 1.0, -1.0))
    # Tilted 45-deg Butterfly V-Valley around y = 0 and y = n/2
    d_y = np.minimum(Y, n - Y)
    d_y_safe = np.maximum(d_y, 1)
    scale = 2.0 ** np.floor(np.log2(d_y_safe))
    seeds.append(np.sign(np.sin(2.0 * np.pi * (X - 0.5 * Y) / np.maximum(scale, 2.0))))
    seeds.append(np.sign(np.sin(2.0 * np.pi * (X + 0.5 * Y) / np.maximum(scale, 2.0))))
    for freq in [1, 2, 4, max(8, n // 8), max(16, n // 4)]:
        seeds.append(np.cos(2.0 * np.pi * freq * X / n))
        seeds.append(np.cos(2.0 * np.pi * freq * Y / n))
    for _ in range(n_restarts):
        seeds.append(rng.choice([-1.0, 1.0], size=(n, n)))

    for f0 in seeds:
        f = f0.copy()
        lr = 0.5
        for it in range(n_steps):
            g = grad(f)
            f_new = np.clip(f + lr * g, -1.0, 1.0)
            if np.max(np.abs(f_new - f)) < 1e-6:
                f = f_new
                break
            f = f_new
        val_c = Q_eps(f[inv_px, inv_py], w) - Q_eps(f, w)
        f_bin = np.where(f >= 0.0, 1.0, -1.0)
        val_b = Q_eps(f_bin[inv_px, inv_py], w) - Q_eps(f_bin, w)
        if val_c > best_cont:
            best_cont = val_c
        if val_b > best_bin:
            best_bin = val_b
    return best_cont, best_bin

def make_minibox_cat(n, m_rounds):
    """Mini-Box Cat: m_rounds of Arnold's Cat inside a box of side s ~ n / sqrt(m_rounds),
    total discrete action ~ O(n) (normalized cost ~ 1)."""
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    px, py = X.copy(), Y.copy()
    s = max(4, int(round(n / math.sqrt(m_rounds))))
    # Apply m_rounds of Cat map on [0, s) x [0, s)
    mask = (px < s) & (py < s)
    bx, by = px[mask].copy(), py[mask].copy()
    for _ in range(m_rounds):
        bx_new = (bx + by) % s
        by_new = (bx + 2 * by) % s
        bx, by = bx_new, by_new
    px[mask] = bx
    py[mask] = by
    # Action per round on box of side s is ~ 4 * s^2 / n^2 * n = 4 s^2 / n; total action / n = 4 m s^2 / n^2
    norm_cost = 4.0 * m_rounds * (s * s) / float(n * n)
    return px, py, norm_cost

def make_obs58_stage(n, k):
    """Stage k of Obstruction 58: 180-deg rotation of each 2^{-k} x 2^{-k} cell (side s = n // 2^k)
    where vertical bit k and k+1 differ? Here full checkerboard 180-deg half-turn of all cells of side s,
    cost = O(1) independent of k."""
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    s = max(2, n // (2 ** k))
    # Rotate each s x s cell by 180 deg if its vertical block index is odd/all
    bx = (X // s) * s
    by = (Y // s) * s
    lx = X - bx
    ly = Y - by
    # Half-turn swapping bit k and bit k+1 inside 2*s x 2*s? Simpler: exact bit-swap of y bit k and k+1
    # Bit k is (Y >> (log2n - k)) & 1
    J = int(round(math.log2(n)))
    b1 = (Y >> (J - k)) & 1
    b2 = (Y >> (J - k - 1)) & 1
    swap = (b1 != b2)
    px = X.copy()
    py = Y.copy()
    # Swap b1 and b2 on Y, and rotate X inside cell of side 2*s
    # Actually 180-deg rotation inside the middle band of each 2^{-(k-1)} block:
    # cell side = n // 2^k, half-turn maps (lx, ly) -> (s-1-lx, s-1-ly) inside the 01/10 sub-square!
    cell_y = (Y // (2 * s)) * (2 * s) + (s // 2)  # shifted by s/2 so [s/2, 3s/2) covers 01 and 10
    in_mid = ((Y - (Y // (2 * s)) * (2 * s)) >= s // 2) & ((Y - (Y // (2 * s)) * (2 * s)) < (3 * s) // 2)
    # Use exact bit swap on y:
    py_sw = Y ^ (swap.astype(np.int64) << (J - k)) ^ (swap.astype(np.int64) << (J - k - 1))
    # Flip x inside each s-cell where swap happens to mimic 180-deg half-turn
    px_sw = np.where(swap, bx + (s - 1 - lx), X)
    return px_sw, py_sw

def main():
    rng = np.random.default_rng(123)
    print("=== Probing Conjecture B: sup_{||f||_inf <= 1} |Q_eps(f o W^{-1}) - Q_eps(f)| ===")
    for n in [32, 64, 128]:
        w = build_log_weight(n)
        logn = math.log(n)
        X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')

        # 1. Single Step Shear (jump n/2, cost 1)
        sh = np.where(np.arange(n) < n // 2, n // 2, 0)
        px, py = apply_shear_H(X, Y, sh)
        c_step, b_step = max_Q_jump_over_f(px, py, w, n_restarts=8, n_steps=250, rng=rng)

        # 2. 1D Nested Cantor-Strip Shear (cost 1)
        g_c, tv_c = make_cantor_1d(n)
        px, py = apply_shear_H(X, Y, g_c)
        c_cant, b_cant = max_Q_jump_over_f(px, py, w, n_restarts=8, n_steps=250, rng=rng)

        # 3. 1-step Arnold's Cat (cost 2)
        px = (X + Y) % n
        py = (X + 2 * Y) % n
        c_cat, b_cat = max_Q_jump_over_f(px, py, w, n_restarts=8, n_steps=250, rng=rng)

        # 4. Mini-Box Cat (m = log2(n) rounds in box of area 1/m, cost ~ 4)
        m_r = int(round(math.log2(n)))
        px, py, cost_mb = make_minibox_cat(n, m_r)
        c_mb, b_mb = max_Q_jump_over_f(px, py, w, n_restarts=8, n_steps=250, rng=rng)

        # 5. Obstruction 58: 1 stage vs all J-1 stages
        J = int(round(math.log2(n)))
        px1, py1 = make_obs58_stage(n, J // 2)
        c_o1, b_o1 = max_Q_jump_over_f(px1, py1, w, n_restarts=8, n_steps=250, rng=rng)
        # Full J-1 stages of Obs 58
        pxA, pyA = X.copy(), Y.copy()
        for k in range(1, J):
            pkx, pky = make_obs58_stage(n, k)
            pxA, pyA = pkx[pxA, pyA], pky[pxA, pyA]
        # Check E0 = {Y < n/2} on Full Obs 58
        fE0 = np.where(Y < n // 2, 1.0, -1.0)
        invA_x, invA_y = np.empty_like(X), np.empty_like(Y)
        invA_x[pxA, pyA] = X
        invA_y[pxA, pyA] = Y
        qE0_0 = Q_eps(fE0, w)
        qE0_1 = Q_eps(fE0[invA_x, invA_y], w)

        # 6. Random 8-stage 1D shears (each TV ~ n/4, total cost ~ 2)
        pxR, pyR = X.copy(), Y.copy()
        tot_tv = 0.0
        for st in range(8):
            # Random jump shear of amplitude n//8
            a, b_idx = sorted(rng.choice(n, 2, replace=False))
            sh_r = np.zeros(n, dtype=np.int64)
            sh_r[a:b_idx] = max(1, n // 8)
            tot_tv += 2.0 * (n // 8) / float(n)
            if st % 2 == 0:
                pxR, pyR = apply_shear_H(pxR, pyR, sh_r)
            else:
                pxR, pyR = apply_shear_V(pxR, pyR, sh_r)
        c_rnd, b_rnd = max_Q_jump_over_f(pxR, pyR, w, n_restarts=8, n_steps=250, rng=rng)

        print(f"n={n:3d} (log n={logn:.2f}):")
        print(f"  StepShear(cost=1.0)    : cont={c_step:.4f}, bin={b_step:.4f}")
        print(f"  Cantor1D(cost={tv_c:.2f})   : cont={c_cant:.4f}, bin={b_cant:.4f}")
        print(f"  ArnoldCat(cost=2.0)    : cont={c_cat:.4f}, bin={b_cat:.4f}")
        print(f"  MiniBoxCat(m={m_r},c={cost_mb:.1f}): cont={c_mb:.4f}, bin={b_mb:.4f}")
        print(f"  Obs58-1stage(k={J//2})     : cont={c_o1:.4f}, bin={b_o1:.4f}")
        print(f"  Obs58-ALL({J-1} stages)  : Q(E0)={qE0_0:.4f} -> Q(X1(E0))={qE0_1:.4f} (gain={qE0_1-qE0_0:.4f}, gain/J={(qE0_1-qE0_0)/(J-1):.4f})")
        print(f"  8-stageRand(c={tot_tv:.2f})   : cont={c_rnd:.4f}, bin={b_rnd:.4f}")

if __name__ == "__main__":
    main()

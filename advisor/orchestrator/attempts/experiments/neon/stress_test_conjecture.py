import time
import numpy as np
from scipy.optimize import linear_sum_assignment


def torus_dist_matrix(P, Q):
    dx = np.abs(P[:, None, 0] - Q[None, :, 0])
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(P[:, None, 1] - Q[None, :, 1])
    dy = np.minimum(dy, 1.0 - dy)
    return np.hypot(dx, dy)


def exact_star_value(X0, X1, eps):
    D0 = torus_dist_matrix(X0, X0)
    D1 = torus_dist_matrix(X1, X1)
    C = np.maximum(0.0, np.log((D1 + eps) / (D0 + eps)))
    row_ind, col_ind = linear_sum_assignment(-C)
    return C[row_ind, col_ind].mean(), C, col_ind


def make_grid(n):
    u = (np.arange(n) + 0.5) / n
    gx, gy = np.meshgrid(u, u, indexing='ij')
    return np.column_stack([gx.ravel(), gy.ravel()])


# ============================================================
# PART 1: EXACT ADVERSARIAL OPTIMIZATION OF LOG-BESOV (clubsuit)
# ============================================================

def build_logbesov_multiplier(n, eps):
    """Fourier multiplier m(k) = int_{eps^2}^1 (1 - exp(-8 pi^2 |k|^2 s)) ds/s."""
    freqs = np.fft.fftfreq(n, d=1.0 / n)
    kx, ky = np.meshgrid(freqs, freqs, indexing='ij')
    k2 = kx**2 + ky**2
    # Quadrature in log(s) for s in [eps^2, 1]
    u = np.linspace(np.log(eps**2), 0.0, 60)
    du = u[1] - u[0]
    s = np.exp(u)
    m = np.zeros_like(k2)
    for si in s:
        m += (1.0 - np.exp(-8.0 * np.pi**2 * k2 * si)) * du
    m[0, 0] = 0.0
    return m


def apply_L_eps(g, m):
    G = np.fft.fft2(g)
    return np.fft.ifft2(G * m).real


def apply_discrete_strips(n, moves):
    """
    moves: list of (axis, start, width, shift_int)
    Returns index map (ix_new, iy_new) such that (g o Z^{-1})[x, y] = g[inv_x[x,y], inv_y[x,y]].
    Specifically, track inverse map Z^{-1} directly on grid!
    """
    idx = np.arange(n)
    X, Y = np.meshgrid(idx, idx, indexing='ij')
    # To compute Z^{-1}, apply inverse moves in reverse order
    for axis, start, width, sh in reversed(moves):
        if axis == 0:  # H-shear: x -> x + sh for y in [start, start+width) mod n
            rel = (Y - start) % n
            mask = rel < width
            X = np.where(mask, (X - sh) % n, X)
        else:  # V-shear: y -> y + sh for x in [start, start+width) mod n
            rel = (X - start) % n
            mask = rel < width
            Y = np.where(mask, (Y - sh) % n, Y)
    return X, Y


def max_logbesov_change(n, invX, invY, m, sign=+1.0, n_restarts=4, n_steps=35, seed=0):
    """
    Maximize sign * (F_eps(g o Z^{-1}) - F_eps(g)) over g in [-1, 1]^{n x n}.
    Gradient wrt g is 2 * sign * (U_Z^* L_eps U_Z g - L_eps g),
    where (U_Z g)[x, y] = g[invX[x, y], invY[x, y]],
    and (U_Z^* h)[invX[x, y], invY[x, y]] = h[x, y].
    """
    rng = np.random.default_rng(seed)
    # Precompute forward map from inverse map (bijection!)
    fwdX = np.empty_like(invX)
    fwdY = np.empty_like(invY)
    idx = np.arange(n)
    GX, GY = np.meshgrid(idx, idx, indexing='ij')
    fwdX[invX, invY] = GX
    fwdY[invX, invY] = GY

    best_val = -1e9
    for r in range(n_restarts):
        if r == 0:
            # Start from Counterexample-3-like multi-scale oscillatory pattern
            g = rng.choice([-1.0, 1.0], size=(n, n))
        elif r == 1:
            g = np.where(GY < n // 2, 1.0, -1.0)
        elif r == 2:
            g = np.where(GX < n // 2, 1.0, -1.0)
        else:
            g = rng.uniform(-1.0, 1.0, size=(n, n))
        for _ in range(n_steps):
            Ug = g[invX, invY]
            LUg = apply_L_eps(Ug, m)
            Lg = apply_L_eps(g, m)
            # U^* (LUg)
            UtLUg = LUg[fwdX, fwdY]
            grad = sign * (UtLUg - Lg)
            # Exact maximization of linear surrogate over [-1, 1]^{n x n} (Frank-Wolfe / sign step)
            g_next = np.sign(grad)
            g_next[g_next == 0] = 1.0
            # Line search between g and g_next
            Ug2 = g_next[invX, invY]
            val1 = sign * (np.mean(Ug * LUg) - np.mean(g * Lg))
            LUg2 = apply_L_eps(Ug2, m)
            Lg2 = apply_L_eps(g_next, m)
            val2 = sign * (np.mean(Ug2 * LUg2) - np.mean(g_next * Lg2))
            if val2 > val1:
                g = g_next
                if val2 > best_val:
                    best_val = val2
            else:
                # Half-step blend
                g = np.clip(0.5 * g + 0.5 * g_next, -1.0, 1.0)
                if val1 > best_val:
                    best_val = val1
    return best_val


def run_logbesov_adversarial():
    print("=== 1. ADVERSARIAL MAXIMIZATION OF |F_eps(g o Z^{-1}) - F_eps(g)| AT COST E = 2 (K = n moves) ===")
    for n in [16, 32, 64]:
        eps = 1.0 / n
        m = build_logbesov_multiplier(n, eps)
        # Baseline: 1_H_step of shift n/2 (cost 2, Wait: shift n/2 has cost 2*(n/2)/n = 1; shift n/2 + V shift n/2 has cost 2!)
        fams = [
            ("1_H_step (E=1)", [(0, 0, n // 2, n // 2)]),
            ("2_stage_VH (E=2)", [(0, 0, n // 2, n // 2), (1, 0, n // 2, n // 2)]),
            ("trotter_half (E=2)", [(k % 2, 0, n // 2, 1) for k in range(n)]),
            ("drifting_half (E=2)", [(k % 2, (k // 2) % n, n // 2, 1) for k in range(n)]),
            ("rand_half_pos (E=2)", [(k % 2, int(r), n // 2, 1) for k, r in enumerate(np.random.default_rng(1).integers(0, n, n))]),
            ("rand_half_pm (E=2)", [(k % 2, int(r), n // 2, int(s)) for k, (r, s) in enumerate(zip(np.random.default_rng(2).integers(0, n, n), np.random.default_rng(3).choice([-1, 1], n)))]),
            ("multiscale_half (E=2)", [(k % 2, int((k * 0.6180339 * n) % n), n // 2, 1) for k in range(n)]),
            ("dyadic_widths (E=2)", [(k % 2, int((k * 0.6180339 * n) % n), max(1, n // (2 ** (1 + (k % 4)))), 1) for k in range(n)]),
        ]
        print(f"\n--- n = {n} (log(1/eps) = {np.log(n):.3f}) ---")
        for name, moves in fams:
            invX, invY = apply_discrete_strips(n, moves)
            vp = max_logbesov_change(n, invX, invY, m, sign=+1.0, n_restarts=4, n_steps=25, seed=10)
            vm = max_logbesov_change(n, invX, invY, m, sign=-1.0, n_restarts=4, n_steps=25, seed=20)
            print(f"  {name:22s}: max +dF = {vp:.4f}, max -dF = {vm:.4f} | ratio/log(n) = {max(vp, vm)/np.log(n):.3f}")

        # Now run SA search over K = n half-torus strip shifts (cost E = 2) trying to maximize max(|dF|)
        rng = np.random.default_rng(99 + n)
        K = n
        axes = np.arange(K) % 2
        starts = rng.integers(0, n, K)
        signs = rng.choice([-1, 1], K)
        best_v = -1.0
        for it in range(120):
            ax_c, st_c, sg_c = axes.copy(), starts.copy(), signs.copy()
            if it > 0:
                idx_m = rng.choice(K, rng.integers(1, 5), replace=False)
                mode = rng.integers(0, 3)
                for ii in idx_m:
                    if mode == 0:
                        st_c[ii] = rng.integers(0, n)
                    elif mode == 1:
                        sg_c[ii] = -sg_c[ii]
                    else:
                        ax_c[ii] = 1 - ax_c[ii]
            moves = [(int(ax_c[k]), int(st_c[k]), n // 2, int(sg_c[k])) for k in range(K)]
            invX, invY = apply_discrete_strips(n, moves)
            v = max_logbesov_change(n, invX, invY, m, sign=+1.0, n_restarts=2, n_steps=15, seed=it)
            if v > best_v:
                best_v = v
                axes, starts, signs = ax_c, st_c, sg_c
        print(f"  SA_half_torus (E=2)   : best +dF = {best_v:.4f} | ratio/log(n) = {best_v/np.log(n):.3f}")


# ============================================================
# PART 2: COMPRESSIBLE FLOWS (lambda = 1/2) IN (*)
# ============================================================

def apply_compressible_flow(X0, kind, K=64, lam=0.5):
    """
    Test compressible flows with det DX_t in [lam, 1/lam] and E(b) = O(1)!
    1. 'travelling_shock': b(t, x) = (0, g(x2 - c*t)) with g in [0, c*(1-lam)]
       Solved by RK2 over K*4 steps, exact det DX_t in [lam, 1/lam], E(b) = 2*(1-lam) = 1.0!
    2. 'alt_shock_shear': alternating travelling shock wave + step shear!
    3. 'alt_1d_compress_shear': alternating 1D smooth compression (within [lam, 1/lam]) + shear!
    """
    X = X0.copy()
    if kind == "travelling_shock":
        # c = 1, g(s) = 0.5 * smooth_indicator([0, 0.5)), T = 0.5 (half period), E = 0.5 * 2 * 0.5 = 0.5
        dt = 1.0 / (4 * K)
        for step in range(2 * K):
            t = (step + 0.5) * dt
            # Smoothed boxcar of width delta = 0.02
            s = (X[:, 1] - t) % 1.0
            v2 = 0.5 * (0.5 * (np.tanh((s - 0.0) / 0.01) - np.tanh((s - 0.5) / 0.01)) + 0.5 * (np.tanh((s - 1.0) / 0.01)))
            # Even simpler exact periodic smooth boxcar:
            v2 = 0.25 * (1.0 + np.tanh(np.sin(2.0 * np.pi * s) / 0.05))
            X[:, 1] = (X[:, 1] + dt * v2) % 1.0
    elif kind == "alt_shock_shear":
        # Alternate small travelling shock (cost 0.5 total) and step shear (cost 0.5 total)
        dt = 1.0 / (2 * K)
        for k in range(K):
            t = k / K
            # Shock step in y (duration dt, speed 0.5, TV = 1.0 => cost dt)
            s = (X[:, 1] - 2.0 * t) % 1.0
            v2 = 0.25 * (1.0 + np.tanh(np.sin(2.0 * np.pi * s) / 0.05))
            X[:, 1] = (X[:, 1] + dt * v2) % 1.0
            # Shear step in x (jump = 0.25/K => cost 0.5/K, total 0.5)
            mask = (X[:, 1] >= (t % 1.0)) & (X[:, 1] < ((t + 0.5) % 1.0)) if (t % 1.0) < 0.5 else ((X[:, 1] >= (t % 1.0)) | (X[:, 1] < ((t + 0.5) % 1.0)))
            X[mask, 0] = (X[mask, 0] + 0.25 / K) % 1.0
    elif kind == "alt_2d_compress_expand":
        # Oscillating compressible waves in x and y staying in det DX_t in [0.5, 2.0]
        # x' = a(t) sin(2pi x), y' = b(t) sin(2pi y) -> det stays bounded if |int a|, |int b| <= 0.1
        # Mix with alternating shears!
        for k in range(K):
            sign = 1.0 if (k % 2 == 0) else -1.0
            # Compression/expansion pulse of amplitude 0.25/K (total cost ~ 0.5)
            X[:, 0] = (X[:, 0] + (sign * 0.08 / K) * np.sin(2.0 * np.pi * X[:, 0])) % 1.0
            # Shear pulse of jump 0.25/K (total cost 0.5)
            mask = X[:, 1] < 0.5
            X[mask, 0] = (X[mask, 0] + 0.25 / K) % 1.0
            mask2 = X[:, 0] < 0.5
            X[mask2, 1] = (X[mask2, 1] + 0.25 / K) % 1.0
    return X


def run_compressible_star_test():
    print("\n=== 2. COMPRESSIBLE FLOWS (det DX_t in [0.5, 2.0], E <= 1) IN (*) ===")
    for n in [12, 16, 24]:
        X0 = make_grid(n)
        eps = 0.5 / n
        vals = {}
        for kind in ["travelling_shock", "alt_shock_shear", "alt_2d_compress_expand"]:
            X1 = apply_compressible_flow(X0, kind, K=4 * n)
            v, _, _ = exact_star_value(X0, X1, eps)
            vals[kind] = v
        print(f"  n={n:2d}: travelling_shock={vals['travelling_shock']:.4f} | alt_shock_shear={vals['alt_shock_shear']:.4f} | alt_2d_comp_exp={vals['alt_2d_compress_expand']:.4f}")


if __name__ == "__main__":
    t0 = time.time()
    run_logbesov_adversarial()
    run_compressible_star_test()
    print(f"\nElapsed: {time.time() - t0:.2f}s")

import numpy as np

def torus_dist(x, y):
    d = np.abs(x - y)
    d = np.minimum(d, 1.0 - d)
    return np.hypot(d[:, 0], d[:, 1])

def make_multiscale_coupling(eps, n_per_scale=400, kind="oblique"):
    """Create bounded-marginal coupling on T^2 across dyadic scales [eps, 1/8]."""
    rng = np.random.default_rng(42)
    K = int(np.floor(np.log2(0.125 / eps)))
    xs, ys, weights = [], [], []
    if kind == "oblique":
        # Astra/Carbon oblique reflection: x = (a, s), y = (a - s, -s) mod 1, da ds on T x [eps, 1/8]
        for k in range(K):
            s_lo = eps * (2**k)
            s_hi = eps * (2**(k + 1))
            a = rng.uniform(0.0, 1.0, n_per_scale)
            s = rng.uniform(s_lo, s_hi, n_per_scale)
            x = np.column_stack([a, s]) % 1.0
            y = np.column_stack([a - s, -s]) % 1.0
            w = np.full(n_per_scale, (s_hi - s_lo) / n_per_scale)
            xs.append(x); ys.append(y); weights.append(w)
    elif kind == "dual_oblique":
        # Put oblique multiscale pairs near BOTH x_2 = 0 AND x_1 = 0.5 (disjoint halves!)
        for k in range(K):
            s_lo = eps * (2**k)
            s_hi = eps * (2**(k + 1))
            m = n_per_scale // 2
            a = rng.uniform(0.0, 0.4, m)
            s = rng.uniform(s_lo, s_hi, m)
            x1 = np.column_stack([a, s]) % 1.0
            y1 = np.column_stack([a - s, -s]) % 1.0
            b = rng.uniform(0.2, 0.8, m)
            s2 = rng.uniform(s_lo, s_hi, m)
            x2 = np.column_stack([0.5 + s2, b]) % 1.0
            y2 = np.column_stack([0.5 - s2, b - s2]) % 1.0
            xs.extend([x1, x2]); ys.extend([y1, y2])
            weights.extend([np.full(m, 0.4 * (s_hi - s_lo) / m), np.full(m, 0.6 * (s_hi - s_lo) / m)])
    elif kind == "uniform_eps":
        # Uniform random x in T^2, y = x + eps * random angle (marginals = 1, total mass = 1)
        M = K * n_per_scale
        x = rng.uniform(0.0, 1.0, (M, 2))
        ang = rng.uniform(0.0, 2 * np.pi, M)
        y = (x + eps * np.column_stack([np.cos(ang), np.sin(ang)])) % 1.0
        xs.append(x); ys.append(y); weights.append(np.full(M, 1.0 / M))
    return np.vstack(xs), np.vstack(ys), np.concatenate(weights)

def greedy_adversarial_shears(eps, N_steps, kind="oblique", n_grid=32):
    """Total L^1 action = 1.0 split into N_steps shears (each of jump tau = 1/(2*N_steps), action = 1/N_steps).
    At each step, greedily pick direction (horiz/vert), cut location c in [0,1), and sign (+/-1)
    to MAXIMIZE net log(d + eps) gain!
    """
    x, y, w = make_multiscale_coupling(eps, n_per_scale=300, kind=kind)
    d0 = torus_dist(x, y)
    L0 = np.sum(w * np.log(d0 + eps))
    tau = 0.5 / N_steps  # jump tau across 2 interfaces => action 2*tau = 1/N_steps; total action = 1.0
    cs = np.linspace(0.0, 0.5, n_grid, endpoint=False)

    for step in range(N_steps):
        best_val = -1e99
        best_move = None
        # Test horizontal and vertical two-plateau shears: shift by +/- tau on [c, c + 0.5)
        for axis in (0, 1):
            other = 1 - axis
            xo = x[:, other]
            yo = y[:, other]
            for c in cs:
                mx = ((xo - c) % 1.0) < 0.5
                my = ((yo - c) % 1.0) < 0.5
                diff_mask = (mx.astype(float) - my.astype(float))
                if not np.any(diff_mask != 0):
                    continue
                for sgn in (-1.0, 1.0):
                    xn = x.copy()
                    yn = y.copy()
                    xn[mx, axis] = (xn[mx, axis] + sgn * tau) % 1.0
                    yn[my, axis] = (yn[my, axis] + sgn * tau) % 1.0
                    val = np.sum(w * np.log(torus_dist(xn, yn) + eps))
                    if val > best_val:
                        best_val = val
                        best_move = (axis, c, sgn)
        axis, c, sgn = best_move
        other = 1 - axis
        mx = ((x[:, other] - c) % 1.0) < 0.5
        my = ((y[:, other] - c) % 1.0) < 0.5
        x[mx, axis] = (x[mx, axis] + sgn * tau) % 1.0
        y[my, axis] = (y[my, axis] + sgn * tau) % 1.0

    d1 = torus_dist(x, y)
    L1 = np.sum(w * np.log(d1 + eps))
    return L1 - L0

if __name__ == "__main__":
    print("=== Greedy Adversarial Unit-Action Shear Sequence Test for Net Log Expansion (*) ===")
    for kind in ["oblique", "dual_oblique", "uniform_eps"]:
        print(f"\nCoupling type: {kind}")
        for eps in [2**-8, 2**-11, 2**-14]:
            vals = []
            for N in [1, 4, 16, 64, 256]:
                gain = greedy_adversarial_shears(eps, N, kind=kind, n_grid=24)
                vals.append(f"N={N:3d}: {gain:.4f}")
            print(f"  eps=2^{int(np.log2(eps)):3d}: " + " | ".join(vals))

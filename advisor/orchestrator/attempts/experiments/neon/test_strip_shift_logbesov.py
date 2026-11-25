import numpy as np
import time

def build_logbesov_kernel(n, eps=None):
    """Build Fourier multiplier M(k) = int_{eps^2}^1 (1 - exp(-8 pi^2 |k|^2 s)) ds/s
    Wait: for exact finite-time increments of F_eps(g) = sum_k M(k) |ghat(k)|^2,
    using standard continuous periodic frequencies k in {-n/2..n/2-1}^2."""
    if eps is None:
        eps = 1.0 / n
    freqs = np.fft.fftfreq(n, d=1.0/n)  # integers -n/2..n/2-1
    kx, ky = np.meshgrid(freqs, freqs, indexing='ij')
    k2 = kx**2 + ky**2
    # Gauss-Legendre quadrature in u = log(s) from log(eps^2) to 0
    u_nodes, u_weights = np.polynomial.legendre.leggauss(48)
    a, b = np.log(eps**2), 0.0
    s_vals = np.exp(0.5 * (b - a) * u_nodes + 0.5 * (a + b))
    w_vals = 0.5 * (b - a) * u_weights
    M = np.zeros((n, n), dtype=np.float64)
    for s, w in zip(s_vals, w_vals):
        M += w * (1.0 - np.exp(-8.0 * (np.pi**2) * k2 * s))
    return M

def F_eps(g, M):
    ghat = np.fft.fft2(g) / (g.size)
    return float(np.sum(M * (np.abs(ghat)**2)))

def build_spatial_kernel(M):
    """F_eps(g) = <g, K * g> / n^2 where K = ifft2(M) * n^2?
    Check: sum_k M(k) |ghat(k)|^2 = (1/n^2) sum_x g(x) (ifft2(M * fft2(g)))(x)
    Wait: let's verify: sum_x g(x) h(x) / n^2 = sum_k conj(ghat(k)) hhat(k) where ghat = fft2(g)/n^2.
    So with h = ifft2(M * fft2(g)).real, F_eps(g) = np.mean(g * h)."""
    K = np.fft.ifft2(M).real  # so (h)[x] = sum_y K[x-y] g[y]
    return K

def exact_all_strip_deltas(g, K, direction='H', widths=None):
    """For a binary/real image g (shape n x n, axis 0 = x, axis 1 = y):
    If direction == 'H', shifting rows j in [a, b) right by +1 (axis 0 rolled by +1)
    Wait: let's compute exact Delta F_eps for shifting a SINGLE block of rows [a, a+w) by d in {+1, -1}
    fast using the quadratic form!
    Let g_shift(x, y) = g((x - d) mod n, y) for y in A, else g(x, y).
    Write g_new = g + u, where u(x, y) = (g(x-d, y) - g(x, y)) * 1_{y in A}.
    Then F(g + u) - F(g) = (2/n^2) <u, K*g> + (1/n^2) <u, K*u>.
    Notice u(x, y) = delta_g(x, y) * 1_A(y), where delta_g(x, y) = g(x-d, y) - g(x, y).
    Let's precompute:
      L[y] = (2/n^2) sum_x delta_g(x, y) (K*g)(x, y)   (shape n)
      Q[y1, y2] = (1/n^2) sum_{x1, x2} delta_g(x1, y1) K(x1-x2, y1-y2) delta_g(x2, y2)  (shape n x n)
    Using FFT along axis 0:
      Q[y1, y2] = (1/n^2) * (1/n) sum_kx conj(dghat_x[kx, y1]) Khat_x[kx, y1-y2] dghat_x[kx, y2]?
      Let's compute Q directly via 1D FFT along x!
      For each y2, compute h_{y2}(x, y) = conv_x(K(:, y-y2), delta_g(:, y2)), no, even simpler:
      (1/n^2) sum_{x1,x2} a(x1) k(x1-x2) b(x2) = (1/n^3) sum_kx conj(ahat[kx]) khat[kx] bhat[kx]
      where ahat = fft(a), khat = fft(k), bhat = fft(b)!
    Then for ANY subset A of rows, Delta F(A) = sum_{y in A} L[y] + sum_{y1, y2 in A} Q[y1, y2]!
    And for intervals A = [a, a+w) mod n, we can evaluate ALL (a, w) in O(n^2) using prefix sums!"""
    n = g.shape[0]
    if direction == 'V':
        g_use = g.T
        K_use = K.T
    else:
        g_use = g
        K_use = K

    M_fft = np.fft.fft2(K_use)
    Kg = np.fft.ifft2(M_fft * np.fft.fft2(g_use)).real
    K_x = np.fft.fft(K_use, axis=0)  # shape (n, n): axis 0 is kx, axis 1 is dy

    best = (-1e18, None)
    for d in (1, -1):
        dg = np.roll(g_use, d, axis=0) - g_use  # shape (n, n)
        L = (2.0 / (n * n)) * np.sum(dg * Kg, axis=0)  # shape (n,)
        dg_x = np.fft.fft(dg, axis=0)  # (kx, y)
        # Q[y1, y2] = (1/n^3) sum_kx conj(dg_x[kx, y1]) * K_x[kx, (y1-y2)%n] * dg_x[kx, y2]
        # Build indices for (y1 - y2) % n
        idx = (np.arange(n)[:, None] - np.arange(n)[None, :]) % n  # (n, n)
        # Vectorize over y1, y2: for small n <= 64, n^3 <= 262144 is tiny!
        # Wait: (conj(dg_x[:, :, None]) * dg_x[:, None, :]) has shape (n, n, n) -> 64^3 * 16B = 4MB!
        Q = np.einsum('ki,kij,kj->ij', np.conj(dg_x), K_x[:, idx], dg_x).real / (n**3)

        # Prefix sums on doubled array [0..2n-1]
        L2 = np.concatenate([L, L])
        P1 = np.concatenate([[0.0], np.cumsum(L2)])
        Q2 = np.block([[Q, Q], [Q, Q]])
        P2 = np.zeros((2*n + 1, 2*n + 1), dtype=np.float64)
        P2[1:, 1:] = np.cumsum(np.cumsum(Q2, axis=0), axis=1)

        w_list = widths if widths is not None else range(1, n // 2 + 1)
        for w in w_list:
            a = np.arange(n)
            b = a + w
            lin = P1[b] - P1[a]
            quad = P2[b, b] - P2[a, b] - P2[b, a] + P2[a, a]
            deltas = lin + quad
            idx_max = int(np.argmax(deltas))
            val = float(deltas[idx_max])
            if val > best[0]:
                best = (val, (direction, idx_max, w, d))
    return best

def apply_move(g, move):
    direction, a, w, d = move
    n = g.shape[0]
    g2 = g.copy()
    rows = (np.arange(w) + a) % n
    if direction == 'H':
        g2[:, rows] = np.roll(g2[:, rows], d, axis=0)
    else:
        g2[rows, :] = np.roll(g2[rows, :], d, axis=1)
    return g2

def make_obstruction4_image(n):
    """Dyadic stack of phase-shifted vertical stripes near y = 0 and y = n/2."""
    g = np.zeros((n, n), dtype=np.float64)
    x = np.arange(n)
    for y in range(n):
        dist = min(y, n - y)
        if dist == 0:
            r = 1
        else:
            r = 1 << (int(np.floor(np.log2(dist))))
            r = max(1, min(r, n // 4))
        # On y < n/2, phase 0; on y >= n/2, phase shifted by r/2 (quarter period of 2r)
        if y < n // 2:
            g[:, y] = ((x // r) % 2).astype(np.float64)
        else:
            shift = max(1, r // 2)
            g[:, y] = (((x + shift) // r) % 2).astype(np.float64)
    return g

def run_experiment():
    for n in [16, 32, 64]:
        M = build_logbesov_kernel(n, eps=1.0/n)
        K = build_spatial_kernel(M)
        # Sanity check fast formula vs direct FFT
        g0 = np.zeros((n, n))
        g0[:, :n//2] = 1.0
        g_obs = make_obstruction4_image(n)
        val_fast, move = exact_all_strip_deltas(g_obs, K, 'H')
        val_exact = F_eps(apply_move(g_obs, move), M) - F_eps(g_obs, M)
        assert abs(val_fast - val_exact) < 1e-11, f"Mismatch {val_fast} vs {val_exact}"

        print(f"\n================ n = {n} (log(n) = {np.log(n):.3f}) ================")
        # Check checkerboard target value
        cb = ((np.arange(n)[:, None] + np.arange(n)[None, :]) % 2).astype(np.float64)
        print(f"F_eps(E0) = {F_eps(g0, M):.4f}, F_eps(checkerboard) = {F_eps(cb, M):.4f}, F_eps(obs4) = {F_eps(g_obs, M):.4f}")

        for init_name, g_init in [("E0_half", g0), ("Obstruction4", g_obs)]:
            for mode_name, widths in [("ALL_widths", None), ("HALF_only(w=n/2)", [n//2])]:
                g = g_init.copy()
                f0 = F_eps(g, M)
                f_curr = f0
                max_step = 0.0
                steps = n  # total continuous cost E(b) = 2*K/n = 2.0
                checkpoints = {}
                t0 = time.time()
                h_count = 0
                w_hist = []
                for step in range(1, steps + 1):
                    vH, mH = exact_all_strip_deltas(g, K, 'H', widths=widths)
                    vV, mV = exact_all_strip_deltas(g, K, 'V', widths=widths)
                    if vH >= vV:
                        v, m = vH, mH
                        h_count += 1
                    else:
                        v, m = vV, mV
                    g = apply_move(g, m)
                    f_curr += v
                    if step == 1:
                        first_step = v
                    if v > max_step:
                        max_step = v
                    w_hist.append(m[2])
                    if step in (1, n//4, n//2, n):
                        checkpoints[step] = f_curr - f0
                dt = time.time() - t0
                # Exact check at end
                f_exact = F_eps(g, M)
                assert abs(f_curr - f_exact) < 1e-9
                print(f"  {init_name:13s} | {mode_name:16s} | 1st*n={first_step*n:.3f} | "
                      f"dF(n/4)={checkpoints[n//4]:.4f} | dF(n/2)={checkpoints[n//2]:.4f} | "
                      f"dF(n)={checkpoints[n]:.4f} | dF(n)/log(n)={checkpoints[n]/np.log(n):.4f} | "
                      f"H={h_count}/{steps} | avg_w={np.mean(w_hist):.1f} ({dt:.2f}s)")

if __name__ == "__main__":
    run_experiment()

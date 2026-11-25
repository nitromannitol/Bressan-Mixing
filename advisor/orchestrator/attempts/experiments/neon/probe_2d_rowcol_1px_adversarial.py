import numpy as np
import math

def torus_d2(a, b, n):
    dx = np.abs(a[..., 0] - b[..., 0])
    dx = np.minimum(dx, n - dx)
    dy = np.abs(a[..., 1] - b[..., 1])
    dy = np.minimum(dy, n - dy)
    return np.sqrt(dx * dx + dy * dy)

def make_id(n):
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    return np.stack([X, Y], axis=-1)

def apply_row_shift(sig, Y_mask, direction, n):
    """Apply (x, y) -> (x + dir * 1_{Y}(y), y) to positions stored in sig (shape n,n,2)."""
    out = sig.copy()
    mask = Y_mask[sig[:, :, 1]]
    out[:, :, 0] = (out[:, :, 0] + direction * mask) % n
    return out

def apply_col_shift(sig, X_mask, direction, n):
    """Apply (x, y) -> (x, y + dir * 1_{X}(x)) to positions stored in sig."""
    out = sig.copy()
    mask = X_mask[sig[:, :, 0]]
    out[:, :, 1] = (out[:, :, 1] + direction * mask) % n
    return out

def mask_cost(mask, n):
    """Exact discrete W^{1,1} cost (1/n) sum_i |mask[i+1] - mask[i]|."""
    return float(np.sum(np.abs(mask.astype(int) - np.roll(mask.astype(int), -1))) / n)

def L2D_euclid(sig, n):
    """Mean log(1 + d_2) or log(d_2) over all 2 n^2 grid edges."""
    rx = np.roll(sig, -1, axis=0)
    ry = np.roll(sig, -1, axis=1)
    dx = torus_d2(sig, rx, n)
    dy = torus_d2(sig, ry, n)
    return float((np.sum(np.log(np.maximum(1.0, dx))) + np.sum(np.log(np.maximum(1.0, dy)))) / (2.0 * n * n))

def H_minus1_mix(sig, n):
    """Exact H^{-1} mixing norm of sigma(E_0) - 1/2 where E_0 = {0 <= y < n/2}."""
    # Place color of each particle (i, j) at its final position sig[i, j]
    theta = np.zeros((n, n), dtype=float)
    E0 = np.zeros((n, n), dtype=float)
    E0[:, :n // 2] = 1.0
    theta[sig[:, :, 0], sig[:, :, 1]] = E0 - 0.5
    fhat = np.fft.fft2(theta) / (n * n)
    kx = np.fft.fftfreq(n, d=1.0 / n)
    ky = np.fft.fftfreq(n, d=1.0 / n)
    KX, KY = np.meshgrid(kx, ky, indexing='ij')
    lam2 = (2.0 * math.pi) ** 2 * (KX ** 2 + KY ** 2)
    lam2[0, 0] = 1.0
    val = float(np.sum((np.abs(fhat) ** 2) / lam2))
    val -= float((np.abs(fhat[0, 0]) ** 2))
    return math.sqrt(max(0.0, val))

def max_line_flux(sig, n):
    """Compute max over all horizontal/vertical lines y=y0 or x=x0 of (1/n) sum_{e crosses line} 1/d_2(e)."""
    rx = np.roll(sig, -1, axis=0)
    ry = np.roll(sig, -1, axis=1)
    # Edges: list of (u, v) for all 2 n^2 edges
    u = np.concatenate([sig.reshape(-1, 2), sig.reshape(-1, 2)], axis=0)
    v = np.concatenate([rx.reshape(-1, 2), ry.reshape(-1, 2)], axis=0)
    d = torus_d2(u, v, n)
    inv_d = 1.0 / np.maximum(1.0, d)
    # Check crossings of horizontal cut y0 + 0.5 using shortest vertical arc
    uy, vy = u[:, 1], v[:, 1]
    dy_signed = (vy - uy + n // 2) % n - n // 2
    max_f = 0.0
    for y0 in range(n):
        # Arc from uy to uy + dy_signed crosses y0 + 0.5 iff:
        # shift coordinates so y0 is at 0 -> uy' = (uy - y0 - 1) % n
        # Wait: simpler direct check in shifted coords where cut is between n-1 and 0:
        a = (uy - y0 - 1) % n
        b = a + dy_signed
        crosses = (b < 0) | (b >= n)
        f_val = float(np.sum(inv_d[crosses]) / n)
        if f_val > max_f:
            max_f = f_val
    # Same for vertical cuts x0 + 0.5
    ux, vx = u[:, 0], v[:, 0]
    dx_signed = (vx - ux + n // 2) % n - n // 2
    for x0 in range(n):
        a = (ux - x0 - 1) % n
        b = a + dx_signed
        crosses = (b < 0) | (b >= n)
        f_val = float(np.sum(inv_d[crosses]) / n)
        if f_val > max_f:
            max_f = f_val
    return max_f

def make_interval_mask(n, start, width):
    m = np.zeros(n, dtype=int)
    for i in range(width):
        m[(start + i) % n] = 1
    return m

def main():
    print("=== 2D Alternating 1-Pixel Row/Column Shift Model: Adversarial Rapid-Switching Probe ===")
    H1_init_ref = None
    for n in [16, 24, 32]:
        sig0 = make_id(n)
        h0 = H_minus1_mix(sig0, n)
        print(f"\n--- Grid T_{n}^2 (H^-1(E_0) = {h0:.4f}, log n = {math.log(n):.3f}) ---")

        # 1. Stationary Step Shear (cost = 1.0: n/2 steps of 2/n)
        sig = make_id(n)
        m_half = make_interval_mask(n, 0, n // 2)
        tot_c = 0.0
        for _ in range(n // 2):
            sig = apply_row_shift(sig, m_half, 1, n)
            tot_c += mask_cost(m_half, n)
        print(f"StepShear(1.0):       cost={tot_c:.3f}, L2D={L2D_euclid(sig,n):.4f}, L2D/c={L2D_euclid(sig,n)/tot_c:.4f}, maxFlux={max_line_flux(sig,n):.3f}, H^-1={H_minus1_mix(sig,n):.4f}")

        # 2. Simultaneous H+V Step Shear (cost = 1.0: n/4 alternating H and V steps!)
        sig = make_id(n)
        tot_c = 0.0
        for _ in range(n // 4):
            sig = apply_row_shift(sig, m_half, 1, n)
            tot_c += mask_cost(m_half, n)
            sig = apply_col_shift(sig, m_half, 1, n)
            tot_c += mask_cost(m_half, n)
        print(f"SimHV_Step(1.0):      cost={tot_c:.3f}, L2D={L2D_euclid(sig,n):.4f}, L2D/c={L2D_euclid(sig,n)/tot_c:.4f}, maxFlux={max_line_flux(sig,n):.3f}, H^-1={H_minus1_mix(sig,n):.4f}")

        # 3. Sweeping H+V Step Shear (cost = 1.0: seam sweeps by 1px every step!)
        sig = make_id(n)
        tot_c = 0.0
        for t in range(n // 4):
            mh = make_interval_mask(n, t, n // 2)
            mv = make_interval_mask(n, t, n // 2)
            sig = apply_row_shift(sig, mh, 1, n)
            tot_c += mask_cost(mh, n)
            sig = apply_col_shift(sig, mv, 1, n)
            tot_c += mask_cost(mv, n)
        print(f"SweepHV_Step(1.0):    cost={tot_c:.3f}, L2D={L2D_euclid(sig,n):.4f}, L2D/c={L2D_euclid(sig,n)/tot_c:.4f}, maxFlux={max_line_flux(sig,n):.3f}, H^-1={H_minus1_mix(sig,n):.4f}")

        # 4. Discrete Arnold Cat via 1-pixel row/col shifts (cost = 4.0: n row shifts + n col shifts!)
        sig = make_id(n)
        tot_c = 0.0
        # Horizontal shear (x+y, y): for t=1..n-1 shift rows y >= t by +1
        for t in range(1, n):
            mh = make_interval_mask(n, t, n - t)
            sig = apply_row_shift(sig, mh, 1, n)
            tot_c += mask_cost(mh, n)
        # Vertical shear (x, x+y): for t=1..n-1 shift cols x >= t by +1
        for t in range(1, n):
            mv = make_interval_mask(n, t, n - t)
            sig = apply_col_shift(sig, mv, 1, n)
            tot_c += mask_cost(mv, n)
        print(f"ArnoldCat_1px(1rd):   cost={tot_c:.3f}, L2D={L2D_euclid(sig,n):.4f}, L2D/c={L2D_euclid(sig,n)/tot_c:.4f}, maxFlux={max_line_flux(sig,n):.3f}, H^-1={H_minus1_mix(sig,n):.4f}")

        # 5. Evolutionary / SA Search over RAPIDLY SWITCHING 1-pixel H/V sequences of budget cost = 2.0 (n steps of 2/n!)
        # Search BOTH for MAX L2D AND for MIN H^-1(sigma(E_0))!
        rng = np.random.default_rng(555 + n)
        n_steps = n  # each single-interval shift has cost 2/n, so n steps have exact cost = 2.0!

        def eval_seq(seq):
            s = make_id(n)
            for ax, st, w, d in seq:
                m = make_interval_mask(n, st, w)
                if ax == 0:
                    s = apply_row_shift(s, m, d, n)
                else:
                    s = apply_col_shift(s, m, d, n)
            return s

        def rand_seq():
            return [(int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1]))) for _ in range(n_steps)]

        # Optimize max L2D at fixed cost = 2.0
        best_seq_L = rand_seq()
        best_sig_L = eval_seq(best_seq_L)
        best_L = L2D_euclid(best_sig_L, n)
        for it in range(150):
            cand = list(best_seq_L)
            # Mutate 1 to 3 steps
            for _ in range(int(rng.integers(1, 4))):
                j = int(rng.integers(0, n_steps))
                cand[j] = (int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1])))
            csig = eval_seq(cand)
            cL = L2D_euclid(csig, n)
            if cL > best_L:
                best_L = cL
                best_seq_L = cand
                best_sig_L = csig
        print(f"SA_MaxL2D(cost=2.0):  cost=2.000, L2D={best_L:.4f}, L2D/c={best_L/2.0:.4f}, maxFlux={max_line_flux(best_sig_L,n):.3f}, H^-1={H_minus1_mix(best_sig_L,n):.4f}")

        # Optimize min H^-1(sigma(E_0)) at fixed cost = 2.0
        best_seq_H = rand_seq()
        best_sig_H = eval_seq(best_seq_H)
        best_H = H_minus1_mix(best_sig_H, n)
        for it in range(150):
            cand = list(best_seq_H)
            for _ in range(int(rng.integers(1, 4))):
                j = int(rng.integers(0, n_steps))
                cand[j] = (int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1])))
            csig = eval_seq(cand)
            cH = H_minus1_mix(csig, n)
            if cH < best_H:
                best_H = cH
                best_seq_H = cand
                best_sig_H = csig
        print(f"SA_MinH-1(cost=2.0):  cost=2.000, L2D={L2D_euclid(best_sig_H,n):.4f}, L2D/c={L2D_euclid(best_sig_H,n)/2.0:.4f}, maxFlux={max_line_flux(best_sig_H,n):.3f}, H^-1={best_H:.4f}")

if __name__ == "__main__":
    main()

import numpy as np
import math

def torus_dist_vec(x1, y1, x2, y2):
    dx = np.abs(x1 - x2)
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(y1 - y2)
    dy = np.minimum(dy, 1.0 - dy)
    return np.sqrt(dx * dx + dy * dy)

def exact_all_shell_I1_I2(d0, p, eps, q=0.85):
    d1 = d0[np.ix_(p, p)]
    N = d0.shape[0]
    u0 = d0[0]
    shells = np.unique(np.round(u0[(u0 > 0) & (u0 <= 0.25 + 1e-12)], 12))
    L85 = np.ones(N)
    for r in shells:
        mask = (d0 <= r + 1e-12)
        m = int(np.sum(mask[0]))
        k_exceed = int(math.floor((1.0 - q) * m + 1e-12))
        idx_ord = m - 1 - k_exceed
        vals = ((d1[mask].reshape(N, m)) + eps) / (r + eps)
        kth = np.partition(vals, idx_ord, axis=1)[:, idx_ord]
        L85 = np.maximum(L85, kth)
    logL = np.log(L85)
    I1 = float(np.mean(logL))
    I2 = float(np.mean(np.maximum(0.0, logL - math.log(2.0))))
    return I1, I2, float(np.max(logL))

def discrete_cat_step_cost(n, s):
    """Exact discrete W^{1,1} cost of 1 Arnold Cat round inside s x s sub-box of T_n^2:
    H-shear (x + y mod s, y) + V-shear (x, y + x mod s) inside [0,s)^2."""
    # Inside s x s box, continuous W^{1,1} action of 1 Cat round = 2 * (s/n)^2
    return 2.0 * (float(s) / float(n)) ** 2

def main():
    n = 32
    eps = 1.0 / n
    N = n * n
    xs = (np.arange(n) + 0.5) / n
    X0, Y0 = np.meshgrid(xs, xs, indexing='ij')
    X0, Y0 = X0.ravel(), Y0.ravel()
    d0 = torus_dist_vec(X0[:, None], Y0[:, None], X0[None, :], Y0[None, :])
    ix = np.arange(N) // n
    iy = np.arange(N) % n

    print(f"=== Global Linear Bound Test I_2(W) / Action across Small-Action, Nested, and Full Mixers (n={n}, exact all-shell) ===")
    print(f"{'Flow':24s} | {'Act':7s} | {'I_1':7s} | {'I_2':7s} | {'I_2/Act':7s} | {'maxLogL':7s}")

    # 1. Arnold Cat m = 1, 2, 3, 4, 5 rounds (action = 2 * m)
    p = np.arange(N)
    for m_rnd in range(1, 6):
        x, y = p // n, p % n
        nx = (x + y) % n
        ny = (nx + y) % n
        p = nx * n + ny
        act = 2.0 * m_rnd
        I1, I2, ml = exact_all_shell_I1_I2(d0, p, eps)
        print(f"{f'ArnoldCat({m_rnd} rounds)':24s} | {act:7.3f} | {I1:7.4f} | {I2:7.4f} | {I2/act:7.4f} | {ml:7.4f}", flush=True)

    # 2. Nested Mini-Box Cats: 3 nested boxes s=32 (1 rnd), s=16 (2 more rnds), s=8 (4 more rnds)
    p = np.arange(N)
    act = 0.0
    for s, rnds in [(32, 1), (16, 2), (8, 4)]:
        for _ in range(rnds):
            x, y = p // n, p % n
            inb = (x < s) & (y < s)
            nx = np.where(inb, (x + y) % s, x)
            ny = np.where(inb, (nx + y) % s, y)
            p = nx * n + ny
            act += discrete_cat_step_cost(n, s)
    I1, I2, ml = exact_all_shell_I1_I2(d0, p, eps)
    print(f"{'NestedMiniBoxCat(3lvl)':24s} | {act:7.3f} | {I1:7.4f} | {I2:7.4f} | {I2/act:7.4f} | {ml:7.4f}", flush=True)

    # 3. Obs58 stages k=1..4 individually and composed (180-deg block rotations of side 32/2^k, cost ~ 2 per stage)
    p_all = np.arange(N)
    act_all = 0.0
    for k in range(1, 5):
        b = n // (2 ** k)  # 16, 8, 4, 2
        bx, by = ix // b, iy // b
        lx, ly = ix % b, iy % b
        pk = (bx * b + (b - 1 - lx)) * n + (by * b + (b - 1 - ly))
        act_k = 2.0  # approx unit-order action per stage of Obs58
        I1, I2, ml = exact_all_shell_I1_I2(d0, pk, eps)
        print(f"{f'Obs58_stage(b={b})':24s} | {act_k:7.3f} | {I1:7.4f} | {I2:7.4f} | {I2/act_k:7.4f} | {ml:7.4f}", flush=True)
        # Swap adjacent bit via block flip on odd/even bands (actual adjacent bit swap mixer!)
        # Actually compose bit-swap of vertical bits (k-1, k)
        mask_k = ((iy >> (5 - k)) & 1) ^ ((iy >> (4 - k)) & 1)
        p_swap = np.where(mask_k == 1, ix * n + (iy ^ (1 << (5 - k)) ^ (1 << (4 - k))), np.arange(N))
        p_all = p_swap[p_all]
        act_all += 2.0
    I1, I2, ml = exact_all_shell_I1_I2(d0, p_all, eps)
    print(f"{'Obs58_FullBitSwap(4st)':24s} | {act_all:7.3f} | {I1:7.4f} | {I2:7.4f} | {I2/act_all:7.4f} | {ml:7.4f}", flush=True)

    # 4. High-frequency switching 2D grid of K=8 alternating H/V shears (total action = 1.0)
    p = np.arange(N)
    # 8 alternating H and V shifts of 2 pixels on alternating bands of width 4 (each move cuts 8 lines of length n -> cost 8/n per pixel)
    # Wait: exact cost of shifting 1 pixel on 4 bands (8 seams) is 8*n / n^2 = 8/n = 0.25 -> 4 moves = cost 1.0!
    act_grid = 0.0
    for step in range(4):
        x, y = p // n, p % n
        if step % 2 == 0:
            band = ((y // 4) % 2 == 0)
            p = np.where(band, ((x + 1) % n) * n + y, p)
        else:
            band = ((x // 4) % 2 == 0)
            p = np.where(band, x * n + ((y + 1) % n), p)
        act_grid += 8.0 / n
    I1, I2, ml = exact_all_shell_I1_I2(d0, p, eps)
    print(f"{'2D_SwitchGrid(cost=1)':24s} | {act_grid:7.3f} | {I1:7.4f} | {I2:7.4f} | {I2/act_grid:7.4f} | {ml:7.4f}", flush=True)

if __name__ == "__main__":
    main()

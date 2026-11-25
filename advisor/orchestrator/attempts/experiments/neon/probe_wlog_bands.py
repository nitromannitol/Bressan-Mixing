import numpy as np
import math
from scipy.optimize import linear_sum_assignment

def band_breakdown(n, mult=4):
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    y_signed = np.where(Y < n // 2, Y, Y - n)
    y_c = y_signed + 0.5
    abs_y = np.abs(y_c)
    band = np.floor(np.log2(np.maximum(abs_y, 0.5))).astype(np.int64)
    # Use scale-invariant dyadic bands: |y_c| in [0.5, 1), [1, 2), [2, 4), ..., [n/4, n/2)
    # Note: y_c has two seams: y = 0 (between -0.5 and +0.5) and y = +/- n/2!
    # Check contributions ONLY near the y = 0 seam (|y_c| < n/4)!
    period = np.maximum(2.0, mult * (2.0 ** band))
    phase = np.mod(X - y_c, period)
    E = (phase < 0.5 * period)

    nE = int(np.sum(E))
    N = n * n
    diff = nE - N // 2
    if diff != 0:
        idx_far = np.argsort(-abs_y.reshape(-1))
        E_flat = E.reshape(-1).copy()
        for ii in idx_far:
            if diff > 0 and E_flat[ii]:
                E_flat[ii] = False; diff -= 1
            elif diff < 0 and not E_flat[ii]:
                E_flat[ii] = True; diff += 1
            if diff == 0: break
        E = E_flat.reshape(n, n)

    pts_E = np.argwhere(E)
    pts_Ec = np.argwhere(~E)
    M = pts_E.shape[0]
    dx = (pts_E[:, 0:1] - pts_Ec[None, :, 0]) / float(n)
    dy = (pts_E[:, 1:2] - pts_Ec[None, :, 1]) / float(n)
    dx -= np.round(dx); dy -= np.round(dy)
    dist = np.sqrt(dx**2 + dy**2)
    eps = 1.0 / float(n)
    row_ind, col_ind = linear_sum_assignment(np.log(1.0 + dist / eps))
    u, w = pts_E[row_ind], pts_Ec[col_ind]
    dux = (u[:, 0] - w[:, 0]) / float(n); dux -= np.round(dux)
    duy = (u[:, 1] - w[:, 1]) / float(n); duy -= np.round(duy)
    d_pair = np.sqrt(dux**2 + duy**2)
    bu = np.where(u[:, 1] < n // 2, 1.0, 0.0)
    bw = np.where(w[:, 1] < n // 2, 1.0, 0.0)
    dbx = bu - bw

    # Separate y=0 seam crossings from y=n/2 seam crossings!
    u_yc = np.where(u[:, 1] < n // 2, u[:, 1], u[:, 1] - n) + 0.5
    w_yc = np.where(w[:, 1] < n // 2, w[:, 1], w[:, 1] - n) + 0.5
    near0 = (np.abs(u_yc) < n / 4.0) & (np.abs(w_yc) < n / 4.0) & (dbx != 0)
    near_half = (~near0) & (dbx != 0)

    term = (dbx * dux) / (d_pair * (d_pair + eps))
    print(f"n={n}, mult={mult}: total={np.mean(term):+.4f} | near_y0={np.sum(term[near0])/M:+.4f} (n_pairs={np.sum(near0)}) | near_yhalf={np.sum(term[near_half])/M:+.4f} (n_pairs={np.sum(near_half)})")
    # Band breakdown by pair distance d_pair in dyadic bins [2^k/n, 2^{k+1}/n)
    d_pix = d_pair * n
    for k in range(0, int(round(math.log2(n)))):
        lo, hi = 2**k, 2**(k+1)
        m0 = near0 & (d_pix >= lo) & (d_pix < hi)
        mh = near_half & (d_pix >= lo) & (d_pix < hi)
        if np.any(m0) or np.any(mh):
            print(f"   d_pix in [{lo:2d},{hi:2d}): y0_contrib={np.sum(term[m0])/M:+.4f} ({np.sum(m0):3d} pairs) | yhalf_contrib={np.sum(term[mh])/M:+.4f} ({np.sum(mh):3d} pairs)")

for mult in [4, 8]:
    band_breakdown(32, mult=mult)
    band_breakdown(64, mult=mult)

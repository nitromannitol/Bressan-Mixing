import numpy as np
import math
from scipy.optimize import linear_sum_assignment

def test_wlog_optimal_coupling(n, mult=4):
    """Build 45-deg Tilted Butterfly V-Valley E (exact area 1/2) on T_n^2,
    compute EXACT optimal coupling pi* for c(d) = log(1 + d / eps) (eps = 1/n)
    via Hungarian algorithm, and evaluate instantaneous derivative under
    divergence-free horizontal step shear b(x, y) = (1_{0 <= y < n/2}, 0) (TV = 2)."""
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    # Distance to the two horizontal shear seams y = 0 and y = n/2?
    # Better: use y in [-n/2, n/2), single seam at y = 0 (and wraparound at y = +/- n/2)
    y_signed = np.where(Y < n // 2, Y, Y - n)  # in [-n/2, n/2 - 1]
    # Shift by +0.5 so seam y = 0 lies strictly between y_signed = -1 and y_signed = 0
    y_c = y_signed + 0.5  # in [-(n/2)+0.5, (n/2)-0.5], |y_c| >= 0.5

    # Dyadic band m for |y_c| in [2^{m-1}, 2^m)
    abs_y = np.abs(y_c)
    band = np.floor(np.log2(np.maximum(abs_y, 0.5))).astype(np.int64)
    # Period of 45-deg stripes in band m: mult * 2^band
    period = np.maximum(2.0, mult * (2.0 ** band))
    # Tilted phase (x - y_c) mod period < period / 2
    phase = np.mod(X - y_c, period)
    E = (phase < 0.5 * period)

    # Ensure exact 50/50 split
    nE = int(np.sum(E))
    N = n * n
    if nE != N // 2:
        # Adjust at farthest rows |y_c| max
        diff = nE - N // 2
        idx_far = np.argsort(-abs_y.reshape(-1))
        E_flat = E.reshape(-1).copy()
        for ii in idx_far:
            if diff > 0 and E_flat[ii]:
                E_flat[ii] = False
                diff -= 1
            elif diff < 0 and not E_flat[ii]:
                E_flat[ii] = True
                diff += 1
            if diff == 0:
                break
        E = E_flat.reshape(n, n)

    pts_E = np.argwhere(E)      # (N/2, 2)
    pts_Ec = np.argwhere(~E)    # (N/2, 2)
    M = pts_E.shape[0]

    # Periodic torus distances on [0, 1)^2
    dx = (pts_E[:, 0:1] - pts_Ec[None, :, 0]) / float(n)
    dy = (pts_E[:, 1:2] - pts_Ec[None, :, 1]) / float(n)
    dx = dx - np.round(dx)
    dy = dy - np.round(dy)
    dist = np.sqrt(dx**2 + dy**2)
    eps = 1.0 / float(n)
    cost = np.log(1.0 + dist / eps)

    row_ind, col_ind = linear_sum_assignment(cost)
    # Matched pairs (u = pts_E[row_ind], w = pts_Ec[col_ind])
    u = pts_E[row_ind]
    w = pts_Ec[col_ind]
    dux = (u[:, 0] - w[:, 0]) / float(n)
    duy = (u[:, 1] - w[:, 1]) / float(n)
    dux = dux - np.round(dux)
    duy = duy - np.round(duy)
    d_pair = np.sqrt(dux**2 + duy**2)

    # Horizontal step shear b(x, y) = (1, 0) for 0 <= y < n/2, (0, 0) for n/2 <= y < n
    # TV(b) = 2 (one jump at y=0, one jump at y=n/2)
    bu = np.where(u[:, 1] < n // 2, 1.0, 0.0)
    bw = np.where(w[:, 1] < n // 2, 1.0, 0.0)
    dbx = bu - bw
    # Rate = (1/M) sum (dbx * dux) / (d_pair * (d_pair + eps))
    rate = float(np.mean((dbx * dux) / (d_pair * (d_pair + eps))))
    # Also compute unsigned seam crossing rate |dbx * dux| / (d_pair * (d_pair + eps))
    unsigned_rate = float(np.mean(np.abs(dbx * dux) / (d_pair * (d_pair + eps))))
    # Fraction of pairs crossing the seam y=0 or y=n/2
    cross_frac = float(np.mean(dbx != 0))
    # Also test a SMOOTH affine-like divergence-free check & sign-aligned optimal seam
    return rate, unsigned_rate, cross_frac, float(np.mean(cost[row_ind, col_ind]))

def test_adversarial_set_rate(n):
    """Also test a set E constructed specifically to put E on upper-left of y=0 and Ec on lower-right
    at MULTIPLE nested scales (self-similar diagonal wedge / Cantor staircase across y=0)."""
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    y_signed = np.where(Y < n // 2, Y, Y - n)
    y_c = y_signed + 0.5
    # Test 2: Pure 45-deg shifted wedge on each dyadic x-block?
    # Specifically: nested dyadic x-intervals [0, 1/2), [1/2, 3/4), [3/4, 7/8), ...
    # Inside block k of x-width 2^{-k}, put 45-deg tilted line y = x - x_mid_k!
    # Wait: that only covers total x-length 1 once!
    # What about: E = {y_c > 0} XOR small 45-deg sawtooth? No, test y_c > phi(x) where phi(x) is sawtooth!
    # Build sawtooth of slope +1 on [0, period) with vertical drops at multiples of period!
    results = []
    for k_teeth in [1, 2, 4, max(8, n // 4)]:
        period = float(n) / k_teeth
        phi = np.mod(X, period) - 0.5 * period  # slope +1 everywhere except vertical drop!
        E = (y_c > phi)
        # Adjust exact 50/50
        nE = int(np.sum(E))
        N = n * n
        E_flat = E.reshape(-1).copy()
        diff = nE - N // 2
        if diff != 0:
            idx = np.argsort(-np.abs(y_c).reshape(-1))
            for ii in idx:
                if diff > 0 and E_flat[ii]:
                    E_flat[ii] = False; diff -= 1
                elif diff < 0 and not E_flat[ii]:
                    E_flat[ii] = True; diff += 1
                if diff == 0: break
        E = E_flat.reshape(n, n)
        pts_E = np.argwhere(E)
        pts_Ec = np.argwhere(~E)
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
        rate = float(np.mean(((bu - bw) * dux) / (d_pair * (d_pair + eps))))
        results.append((k_teeth, rate))
    return results

def main():
    print("=== Testing Instantaneous Rate of W_{log, eps}(mu, nu) under Div-Free Step Shear (TV=2) ===")
    for n in [16, 32, 64]:
        print(f"\n--- n={n} (log n={math.log(n):.2f}) ---")
        for mult in [2, 4, 8]:
            r, ur, cf, wval = test_wlog_optimal_coupling(n, mult=mult)
            print(f"  TiltedBVV(mult={mult}): signed_rate={r:+.4f}, unsigned={ur:.4f}, cross_frac={cf:.3f}, W_log={wval:.3f}")
        saw = test_adversarial_set_rate(n)
        print("  Sawtooth (k_teeth, signed_rate):", [(k, round(val, 4)) for k, val in saw])

if __name__ == "__main__":
    main()

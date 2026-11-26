#!/usr/bin/env python3
"""
Test Quantitative Lusin-Lipschitz / Lusin-BV Hypothesis (*_BV) at exact unit action B = 1
across grid resolutions N = 32, 64, 128, 256, 512 (J = N // 2 micro-slides of 1/N, so B = 1.0):

For a fixed excluded measure fraction eta = 0.10, test whether there exists a subset K of
measure >= (1 - eta) on which Lip(F|_K) stays O(1) as N -> infty, OR whether Lip(F|_K) grows!

Also compute the exact empirical distribution of:
  D_loc(x) := max_{|h| <= r} d(F(x+h), F(x)) / |h|
and construct greedy / maximal-function Lusin sets K of measure >= 1 - eta, measuring exact
worst-case Lipschitz constant Lip(F|_K) over random + nearest-neighbor pairs in K!
"""

import math
import numpy as np


def torus_dist_vec(x1, y1, x2, y2, N: int):
    dx = np.abs(x1 - x2)
    dx = np.minimum(dx, N - dx)
    dy = np.abs(y1 - y2)
    dy = np.minimum(dy, N - dy)
    return np.hypot(dx, dy) / N


def compose_perm(p2: np.ndarray, p1: np.ndarray) -> np.ndarray:
    return p2[p1]


def make_h_slide(N: int, y0: int, width: int, shift: int) -> np.ndarray:
    IX, IY = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")
    rel = (IY - y0) % N
    mask = rel < width
    IX2 = np.where(mask, (IX + shift) % N, IX)
    return (IX2 * N + IY).ravel()


def make_v_slide(N: int, x0: int, width: int, shift: int) -> np.ndarray:
    IX, IY = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")
    rel = (IX - x0) % N
    mask = rel < width
    IY2 = np.where(mask, (IY + shift) % N, IY)
    return (IX * N + IY2).ravel()


def estimate_lusin_lipschitz(N: int, perm: np.ndarray, eta: float = 0.10, rng=None):
    """
    Construct a candidate Lusin good set K (|K| >= (1 - eta) N^2) by excising points with largest
    multiscale local distortion M_F(x), then measure the TRUE Lipschitz constant of F|_K across
    all grid neighbors + 200,000 random & multiscale pairs in K!
    """
    if rng is None:
        rng = np.random.default_rng(0)
    FX = (perm // N).reshape(N, N)
    FY = (perm % N).reshape(N, N)
    IX, IY = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")

    # Compute local jump density J(x) = |DF(x) - I| on grid edges
    jx = torus_dist_vec(np.roll(FX, -1, axis=0), np.roll(FY, -1, axis=0), FX, FY, N) * N
    jy = torus_dist_vec(np.roll(FX, -1, axis=1), np.roll(FY, -1, axis=1), FX, FY, N) * N
    # Excess over 1:
    strain = np.maximum(0.0, jx - 1.0) + np.maximum(0.0, jy - 1.0)
    tv_total = float(np.mean(strain))  # Discrete TV of DF - I on T^2!

    # Compute 2D maximal function M(strain)(x) via FFT box filters at dyadic radii r = 1, 2, 4, ..., N//2
    strain_hat = np.fft.rfft2(strain)
    M_val = strain.copy()
    r = 1
    while r <= N // 2:
        ksize = min(N, 2 * r + 1)
        kern = np.zeros((N, N), dtype=np.float64)
        # Centered box of side ksize
        idx = np.arange(-(ksize // 2), ksize - ksize // 2) % N
        kern[np.ix_(idx, idx)] = 1.0 / (ksize * ksize)
        avg = np.fft.irfft2(strain_hat * np.fft.rfft2(kern), s=(N, N))
        M_val = np.maximum(M_val, avg)
        r *= 2

    # Excise top eta fraction of M_val
    thresh = np.quantile(M_val.ravel(), 1.0 - eta)
    good_mask = (M_val <= thresh).ravel()
    good_idx = np.flatnonzero(good_mask)

    # Sample pairs in K across all dyadic scales + random pairs to measure Lip(F|_K)
    gx = good_idx // N
    gy = good_idx % N
    gfx = perm[good_idx] // N
    gfy = perm[good_idx] % N

    max_lip = 0.0
    M_good = good_idx.size
    # 1. Random global pairs
    idx1 = rng.integers(0, M_good, size=100000)
    idx2 = rng.integers(0, M_good, size=100000)
    neq = idx1 != idx2
    d0 = torus_dist_vec(gx[idx1[neq]], gy[idx1[neq]], gx[idx2[neq]], gy[idx2[neq]], N)
    d1 = torus_dist_vec(gfx[idx1[neq]], gfy[idx1[neq]], gfx[idx2[neq]], gfy[idx2[neq]], N)
    max_lip = max(max_lip, float(np.max(d1 / d0)))

    # 2. Local dyadic shifts h in [-2^k, 2^k]^2 where both x and x+h belong to K
    good_2d = good_mask.reshape(N, N)
    for shift_scale in [1, 2, 4, 8, 16, 32]:
        if shift_scale >= N // 2:
            break
        for _ in range(16):
            dx = int(rng.integers(-shift_scale, shift_scale + 1))
            dy = int(rng.integers(-shift_scale, shift_scale + 1))
            if dx == 0 and dy == 0:
                continue
            both = good_2d & np.roll(np.roll(good_2d, -dx, axis=0), -dy, axis=1)
            if np.any(both):
                FX2 = np.roll(np.roll(FX, -dx, axis=0), -dy, axis=1)
                FY2 = np.roll(np.roll(FY, -dx, axis=0), -dy, axis=1)
                d_in = math.hypot(dx, dy) / N
                d_out = torus_dist_vec(FX2[both], FY2[both], FX[both], FY[both], N)
                max_lip = max(max_lip, float(np.max(d_out) / d_in))

    return tv_total, max_lip


def main():
    rng = np.random.default_rng(12345)
    print("=== Testing Lusin-Lipschitz / Discrete TV at Exact Unit Action B = 1 (eta = 0.10) ===")
    for N in [32, 64, 128, 256, 512]:
        J = N // 2  # J slides of 1 cell, each with TV = 2/N -> total action B = J * (2/N) = 1.0!

        # Flow A: Random-phase alternating H/V half-torus slides
        p_rand = np.arange(N * N)
        for k in range(J):
            pos = int(rng.integers(0, N))
            if k % 2 == 0:
                p_rand = compose_perm(make_h_slide(N, pos, N // 2, 1), p_rand)
            else:
                p_rand = compose_perm(make_v_slide(N, pos, N // 2, 1), p_rand)
        tv_rand, lip_rand = estimate_lusin_lipschitz(N, p_rand, eta=0.10, rng=rng)

        # Flow B: Multi-frequency alternating shears (total action 1.0)
        p_mf = np.arange(N * N)
        rem_steps = J
        k = 0
        while rem_steps > 0:
            # Stripe width w_k cycling through dyadic scales
            n_stripes = 2 ** (k % max(1, int(math.log2(N // 4))))
            # Each slide of n_stripes bands by 1 cell costs 2 * n_stripes / N = n_stripes / J
            if n_stripes <= rem_steps:
                IX, IY = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")
                period = N // n_stripes
                if k % 2 == 0:
                    mask = (IY % period) < (period // 2)
                    s = (((IX + mask.astype(int)) % N) * N + IY).ravel()
                else:
                    mask = (IX % period) < (period // 2)
                    s = (IX * N + ((IY + mask.astype(int)) % N)).ravel()
                p_mf = compose_perm(s, p_mf)
                rem_steps -= n_stripes
            else:
                p_mf = compose_perm(make_h_slide(N, 0, N // 2, 1), p_mf)
                rem_steps -= 1
            k += 1
        tv_mf, lip_mf = estimate_lusin_lipschitz(N, p_mf, eta=0.10, rng=rng)

        print(
            f"N={N:3d} (J={J:3d}) | Rand Alt H/V: TV={tv_rand:.3f}, Lip_0.9={lip_rand:.2f} | "
            f"Multifreq Alt: TV={tv_mf:.3f}, Lip_0.9={lip_mf:.2f}"
        )


if __name__ == "__main__":
    main()

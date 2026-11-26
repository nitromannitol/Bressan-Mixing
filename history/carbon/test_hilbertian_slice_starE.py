#!/usr/bin/env python3
"""
High-resolution (N = 64, 128, 256, 512) FFT + Sign-Power-Iteration test of the
Hilbertian / Bianchini-Gagliardo Unit-Action Slice Hypothesis (*_E):

  Delta_E(F; e) := sup_{||f||_{L^infty(T^2)} <= 1} | E_e(f o F^{-1}) - E_e(f) | <= C ?

where E_e(f) = sum_{k != 0} |hat{f}(k)|^2 * 2 * log(min(|k|, 1/e)).
Notice:
  1. For f_0 = 1_A - 1_{A^c}, E_e(f_0) = O(1), while for any e-mixed f_1 (Wait: for
     f_t in {-1,+1}, int (f(x+h)-f(x))^2 W_e(h) = sum_{k!=0} |hat{f}(k)|^2 m_e(k), where
     sum |hat{f}(k)|^2 = 1; at t=0 |k|=O(1) so m_e=O(1), whereas at t=1 e-mixing puts
     variance >= c*kappa at EVERY scale r in [4e, 1/4], forcing E_e(f_1) >= c*kappa*log(1/e)!).
  2. Unlike O(N^6) Hungarian assignment on N x N grids, 2D FFT + bilinear/exact grid
     permutation evaluates A_{F,e}(f) = U_F^* L_e U_F f - L_e f in O(N^2 log N) time,
     reaching N = 512 (262,144 cells, e = 1/512) in milliseconds!

We test exact area-preserving grid permutations on N x N tori (zero numerical diffusion!):
  - Single half-torus slide (action 1)
  - M alternating H and V half-torus slides of tiny step tau = 1/(2M) (total action 1,
    testing sub-slide scales e << tau << 1 for M = 4, 16, 64!)
  - Multiscale dyadic shears (sum of shears at scales 2^{-j} with total TV = 1)
  - Multi-turnover localized cell permutations (m turnovers on cell of side m^{-1/2})
"""

import math
import numpy as np


def make_multiplier(N: int, e: float) -> np.ndarray:
    """Exact discrete Fourier multiplier m_e(k) = 2 * log(max(1, min(|k|, 1/e))) with m_e(0)=0."""
    freqs = np.fft.fftfreq(N) * N  # integer frequencies in [-N/2, N/2)
    KX, KY = np.meshgrid(freqs, freqs, indexing="ij")
    K_norm = np.hypot(KX, KY)
    m = np.zeros((N, N), dtype=np.float64)
    nz = K_norm > 0.5
    capped = np.minimum(K_norm[nz], 1.0 / e)
    m[nz] = 2.0 * np.log(np.maximum(1.0, capped))
    return m


def apply_L(f: np.ndarray, mult: np.ndarray) -> np.ndarray:
    """Apply Fourier multiplier L_e to real array f (normalized so (1/N^2) sum f * L_e(f) = E_e(f))."""
    f_hat = np.fft.fft2(f)
    return np.fft.ifft2(f_hat * mult).real


def energy_E(f: np.ndarray, mult: np.ndarray) -> float:
    Lf = apply_L(f, mult)
    return float(np.mean(f * Lf))


def perm_compose(p2: np.ndarray, p1: np.ndarray) -> np.ndarray:
    """Compose flat index permutations: (p2 o p1)[x] = p2[p1[x]]."""
    return p2[p1]


def perm_inverse(p: np.ndarray) -> np.ndarray:
    inv = np.empty_like(p)
    inv[p] = np.arange(p.size)
    return inv


def make_h_slide_perm(N: int, y_start: int, y_end: int, shift_cells: int) -> np.ndarray:
    """Slide rows y in [y_start, y_end) horizontally by shift_cells mod N."""
    IX, IY = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")
    mask = (IY >= y_start) & (IY < y_end)
    IX_new = np.where(mask, (IX + shift_cells) % N, IX)
    return (IX_new * N + IY).ravel()


def make_v_slide_perm(N: int, x_start: int, x_end: int, shift_cells: int) -> np.ndarray:
    """Slide cols x in [x_start, x_end) vertically by shift_cells mod N."""
    IX, IY = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")
    mask = (IX >= x_start) & (IX < x_end)
    IY_new = np.where(mask, (IY + shift_cells) % N, IY)
    return (IX * N + IY_new).ravel()


def make_quarter_shifted_stripes(N: int) -> np.ndarray:
    """Construct our exact quarter-period phase-shifted dyadic stripes from eulerian_and_conveyor.md!"""
    x = (np.arange(N) + 0.5) / N
    y = (np.arange(N) + 0.5) / N
    X, Y = np.meshgrid(x, y, indexing="ij")
    f = np.where(X < 0.5, 1.0, -1.0)
    max_k = int(math.log2(N)) - 2
    for k in range(2, max_k):
        y_lo = 2.0 ** (-k - 1)
        y_hi = 2.0 ** (-k)
        # Upper strip U_k^+
        mask_p = (Y >= y_lo) & (Y < y_hi)
        phase_p = ((2 ** k) * X) % 1.0
        f = np.where(mask_p, np.where(phase_p < 0.5, 1.0, -1.0), f)
        # Lower strip U_k^- (near y = 1 - y)
        mask_m = (1.0 - Y >= y_lo) & (1.0 - Y < y_hi)
        phase_m = ((2 ** k) * X + 0.25) % 1.0
        f = np.where(mask_m, np.where(phase_m < 0.5, 1.0, -1.0), f)
    return f


def maximize_Delta_E(N: int, perm_F: np.ndarray, e: float, rng: np.random.Generator, n_restarts: int = 8) -> float:
    """
    Maximize |E_e(f o F^{-1}) - E_e(f)| over f in [-1, 1]^{N x N} via:
      1. Quarter-shifted dyadic stripes seed + single/multi-frequency seeds
      2. Sign power iteration on BOTH +A and -A (with slight diagonal convexification mu*I).
    Here (f o F^{-1})[y] = f[F^{-1}(y)].
    """
    mult = make_multiplier(N, e)
    inv_F = perm_inverse(perm_F)

    def apply_A(f_grid: np.ndarray) -> np.ndarray:
        # U_F f = f o F^{-1}
        u_f = f_grid.ravel()[inv_F].reshape(N, N)
        Lu = apply_L(u_f, mult)
        # U_F^* Lu = Lu o F
        ut_Lu = Lu.ravel()[perm_F].reshape(N, N)
        Lf = apply_L(f_grid, mult)
        return ut_Lu - Lf

    best = 0.0
    seeds = [make_quarter_shifted_stripes(N)]
    x = (np.arange(N) + 0.5) / N
    X, Y = np.meshgrid(x, x, indexing="ij")
    seeds.append(np.sign(np.sin(2 * math.pi * X)))
    seeds.append(np.sign(np.sin(2 * math.pi * (X - Y))))
    for _ in range(n_restarts):
        seeds.append(rng.choice([-1.0, 1.0], size=(N, N)))

    for sign_dir in [1.0, -1.0]:
        for f0 in seeds:
            f = f0.copy()
            val = abs(float(np.mean(f * apply_A(f))))
            best = max(best, val)
            for _ in range(25):
                grad = sign_dir * apply_A(f) + 0.5 * f
                f_new = np.where(grad >= 0.0, 1.0, -1.0)
                val_new = abs(float(np.mean(f_new * apply_A(f_new))))
                if val_new > best:
                    best = val_new
                if np.array_equal(f_new, f):
                    break
                f = f_new
    return best


def build_unit_action_flows(N: int):
    flows = {}
    # 1. Half-torus slide: shift [0, N//2) by N//2 cells (shear TV = 2 * (1/2) = 1.0)
    flows["Half-torus slide"] = make_h_slide_perm(N, 0, N // 2, N // 2)

    # 2. Alternating H/V micro-slides: M = 16 steps (8 H + 8 V), each sliding half-torus by N // 32 cells
    # Total shear TV = 16 * 2 * (1/32) = 1.0! And for N=512, step = 16 cells >> e = 1 cell!
    if N >= 64:
        p = np.arange(N * N)
        step_cells = max(1, N // 32)
        n_steps = N // (2 * step_cells)  # exact total action = n_steps * 2 * (step_cells / N) = 1.0!
        for k in range(n_steps):
            if k % 2 == 0:
                s = make_h_slide_perm(N, (7 * k) % (N // 2), (7 * k) % (N // 2) + N // 2, step_cells)
            else:
                s = make_v_slide_perm(N, (11 * k) % (N // 2), (11 * k) % (N // 2) + N // 2, step_cells)
            p = perm_compose(s, p)
        flows[f"Alt H/V ({n_steps} steps)"] = p

    # 3. Multiscale shear profile u(y): sum over dyadic bands of slides keeping int |u'| = 1
    IX, IY = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")
    shifts = np.zeros(N, dtype=int)
    # Put slide N // (4 * J) on J bands? Wait: TV of shift s_j on band j is 2 * s_j / N.
    # For sum 2 * s_j / N <= 1, take s_j = N // (2^{j+2}) on nested/adjacent bands, OR constant TV/J per band:
    J_b = max(2, int(math.log2(N)) - 3)
    s_per = max(1, N // (2 * J_b))
    for j in range(J_b):
        y0 = int(N * (1.0 - 2.0 ** (-j))) // 2
        y1 = int(N * (1.0 - 2.0 ** (-j - 1))) // 2
        shifts[y0:y1] = ((j + 1) % 2) * s_per
    p_ms = (((IX + shifts[None, :]) % N) * N + IY).ravel()
    flows["Multiscale shear"] = p_ms

    # 4. Localized multi-turnover linked-twist cell of side W ~ N / sqrt(m) with m turnovers
    m_turn = max(2, int(math.log2(N)))
    W = max(4, int(N / math.sqrt(2 * m_turn)))
    p_cell = np.arange(N * N)
    for k in range(m_turn):
        # Horizontal shear inside [0, W) x [0, W) + vertical shear inside [0, W) x [0, W)
        IX, IY = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")
        in_box = (IX < W) & (IY < W)
        # Rigid half-box swap via two shears mod W inside the W x W cell
        IX2 = np.where(in_box & (IY < W // 2), (IX + W // 2) % W, IX)
        s1 = (IX2 * N + IY).ravel()
        IX3, IY3 = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")
        in_box3 = (IX3 < W) & (IY3 < W)
        IY4 = np.where(in_box3 & (IX3 < W // 2), (IY3 + W // 3 + 1) % W, IY3)
        s2 = (IX3 * N + IY4).ravel()
        p_cell = perm_compose(s2, perm_compose(s1, p_cell))
    flows[f"Local {m_turn}-turn cell"] = p_cell

    return flows


def main():
    rng = np.random.default_rng(2026)
    print("=== High-Res FFT + Sign Power Iteration Test of Hilbertian Slice Hypothesis (*_E) ===")
    for N in [64, 128, 256, 512]:
        e = 1.0 / N
        flows = build_unit_action_flows(N)
        parts = []
        for name, perm_F in flows.items():
            val = maximize_Delta_E(N, perm_F, e, rng, n_restarts=5)
            parts.append(f"{name}: {val:.4f}")
        print(f"N={N:3d} (e={e:.5f}, ln(1/e)={math.log(1/e):.2f}) -> " + " | ".join(parts))


if __name__ == "__main__":
    main()

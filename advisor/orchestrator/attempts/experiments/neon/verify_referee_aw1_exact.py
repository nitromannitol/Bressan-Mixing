import numpy as np
import math

def torus_dist_vec(x1, y1, x2, y2):
    dx = np.abs(x1 - x2)
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(y1 - y2)
    dy = np.minimum(dy, 1.0 - dy)
    return np.sqrt(dx * dx + dy * dy)

def exact_all_shell_L85(X0, Y0, X1, Y1, eps, q=0.85):
    """Exact all-shell discrete inverse-CDF for Theorem AW.1:
    L^{0.85}(u) = max_{0 < r <= 1/4} inf{L >= 1 : |{z in B_r(u) : (d1(u,z)+eps)/(r+eps) > L}| / |B_r(u)| <= 1 - q}.
    On a uniform grid, all distinct shells r = d0(u, z) <= 1/4 are exact."""
    d0 = torus_dist_vec(X0[:, None], Y0[:, None], X0[None, :], Y0[None, :])
    d1 = torus_dist_vec(X1[:, None], Y1[:, None], X1[None, :], Y1[None, :])
    N = d0.shape[0]
    # All distinct positive torus distances <= 0.25 (rounded to 1e-12)
    u0 = d0[0]
    shells = np.unique(np.round(u0[(u0 > 0) & (u0 <= 0.25 + 1e-12)], 12))
    L85 = np.ones(N)
    # Vectorized over u for each shell radius r!
    for r in shells:
        mask = (d0 <= r + 1e-12)
        m = int(np.sum(mask[0]))  # translation-invariant grid => identical ball cardinality m!
        # Largest allowable count strictly > L is floor((1 - q) * m)
        k_exceed = int(math.floor((1.0 - q) * m + 1e-12))
        # Exact inf{L >= 1 : count(vals > L) <= k_exceed} is the (m - 1 - k_exceed)-th order statistic (0-indexed)
        idx_ord = m - 1 - k_exceed
        # Extract m values per row u
        # Since grid is uniform, mask has exact m Trues per row
        vals = ((d1[mask].reshape(N, m)) + eps) / (r + eps)
        # partition along axis 1
        kth = np.partition(vals, idx_ord, axis=1)[:, idx_ord]
        L85 = np.maximum(L85, kth)
    return float(np.mean(np.log(L85))), len(shells)

def main():
    n = 32
    eps = 1.0 / n
    xs = (np.arange(n) + 0.5) / n
    X0, Y0 = np.meshgrid(xs, xs, indexing='ij')
    X0, Y0 = X0.ravel(), Y0.ravel()

    # Exact 32-grid step shear from probe_2d_extremal_and_dual.py: v = (0.5*0.5*tanh(sin(2pi y)/delta), 0), delta = 0.5/n
    delta = 0.5 / n
    X1 = (X0 + 0.25 * np.tanh(np.sin(2.0 * np.pi * Y0) / delta)) % 1.0
    Y1 = Y0.copy()
    val, n_sh = exact_all_shell_L85(X0, Y0, X1, Y1, eps, q=0.85)
    print(f"n=32 1D_StepShear exact all-shell inverse-CDF int log L^0.85 = {val:.4f} (shells={n_sh})")

    # Also test discrete half-torus step shear (shift 0.5 on y < 0.5)
    X1_disc = np.where(Y0 < 0.5, (X0 + 0.5) % 1.0, X0)
    val_d, _ = exact_all_shell_L85(X0, Y0, X1_disc, Y1, eps, q=0.85)
    print(f"n=32 Discrete Half-StepShear (shift=0.5) exact all-shell int log L^0.85 = {val_d:.4f}")

if __name__ == "__main__":
    main()

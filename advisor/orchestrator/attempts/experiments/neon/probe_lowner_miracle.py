import numpy as np
from scipy.linalg import eigh


# ============================================================
# 2-SECOND DEFINITIVE TEST OF (MIRACLE?):
# For ANY subset G = T \ B with |B| = delta, and ANY ||f||_inf <= 1:
#   < Lambda_eps^{(G)} (f 1_G), f 1_G >  -  < Lambda_eps^{(T)} f, f >  <=  C * delta * log(1/eps) ??
#
# Where in 1D (N points, eps = 1/N):
#   B_{G, eps}(h) = (1 / (2 pi)) * sum_{i,j in G} |h_i - h_j|^2 / ((d(i,j)^2 + eps^2)) * dx^2
#   Wait: in 1D, the exact H^{1/2} kernel is 1 / (d^2 + eps^2) (Fourier symbol ~ (1 - e^{-2pi|k|eps})/eps!)
#   Wait: check! In 1D, int_{-inf}^inf (1/pi) * eps / (x^2 + eps^2) e^{-i w x} dx = e^{-eps |w|}!
#   So (1/pi) * 1 / (x^2 + eps^2) has 1D Fourier symbol (1/eps) e^{-eps |w|}!
#   Therefore (1/(2 pi)) sum_{i,j} |h_i - h_j|^2 / (d^2 + eps^2) * dx^2 = sum_k ((1 - e^{-2pi|k|eps})/eps) |h_hat(k)|^2!
#   EXACT 1D ANALOG OF 2D 1/(d^2+eps^2)^{3/2}!!
#
# Also test 2D on n x n grid (n = 16, 24)!
# ============================================================

def build_Lambda_1d(N, mask_G):
    eps = 1.0 / N
    dx = 1.0 / N
    idx = np.arange(N)
    d = np.minimum(np.abs(idx[:, None] - idx[None, :]), N - np.abs(idx[:, None] - idx[None, :])) * dx
    # 1D kernel K(d) = (1/pi) / (d^2 + eps^2), weight dx
    K = (1.0 / np.pi) / (d ** 2 + eps ** 2) * dx
    np.fill_diagonal(K, 0.0)
    # Full torus operator T_T: (T h)_i = sum_j K_ij (h_i - h_j)
    T_T = np.diag(np.sum(K, axis=1)) - K

    # Restricted operator T_G on indices G:
    G_idx = np.where(mask_G)[0]
    K_G = K[np.ix_(G_idx, G_idx)]
    T_G = np.diag(np.sum(K_G, axis=1)) - K_G

    # Compute exact Lambda = int_eps^1 (r T + I)^{-1} dr/r via eigendecomposition!
    # For eigenvalue lam >= 0: int_eps^1 1/(r lam + 1) dr/r = log((1 + 1/(eps*lam))/(1 + 1/lam))
    #                        = log((1 + eps*lam) / (eps * (1 + lam))) ? Wait:
    # Let u = r * lam: int_{eps*lam}^{lam} du/(u(u+1)) = [log(u/(u+1))]_{eps*lam}^{lam}
    #   = log(lam/(lam+1)) - log(eps*lam/(eps*lam+1)) = log((1 + eps*lam)/(eps*(1 + lam)))!
    # Check lam -> 0: log(1/eps)! Check lam -> 1/eps: log(2 / (1 + eps)) ~ log 2! EXACT!
    def calc_Lambda(T):
        evals, evecs = eigh(0.5 * (T + T.T))
        evals = np.maximum(0.0, evals)
        mult = np.log((1.0 + eps * evals) / (eps * (1.0 + evals)))
        return (evecs * mult[None, :]) @ evecs.T

    Lam_T = calc_Lambda(T_T)
    Lam_G_sub = calc_Lambda(T_G)
    Lam_G = np.zeros((N, N))
    Lam_G[np.ix_(G_idx, G_idx)] = Lam_G_sub
    return Lam_T, Lam_G


def max_linf_quad(M, n_restarts=10):
    """Maximize (1/N) f^T M f over f in {-1, +1}^N."""
    N = M.shape[0]
    rng = np.random.default_rng(42)
    best = -1e9
    best_f = None
    # Start from top eigenvector sign + random restarts
    evals, evecs = eigh(0.5 * (M + M.T))
    for r in range(n_restarts):
        if r == 0:
            f = np.sign(evecs[:, -1])
            f[f == 0] = 1.0
        elif r == 1:
            f = np.ones(N)
        else:
            f = rng.choice([-1.0, 1.0], size=N)
        for _ in range(40):
            g = M @ f
            f_new = np.where(g >= 0, 1.0, -1.0)
            if np.array_equal(f_new, f):
                break
            f = f_new
        val = float(f @ (M @ f)) / N
        if val > best:
            best = val
            best_f = f.copy()
    return best, float(evals[-1]), best_f


def main():
    print("=" * 94)
    print("TEST OF (MIRACLE?): max_{||f||_inf<=1} (<Lam_G f, f> - <Lam_T f, f>) vs delta * log(1/eps)")
    print("=" * 94)
    for delta in [0.125, 0.0625]:
        print(f"\n--- [delta = {delta}] ---")
        for N in [64, 128, 256, 512]:
            eps = 1.0 / N
            logN = np.log(N)
            m = max(1, int(round(delta * N)))
            # Test 4 adversarial choices of bad set B of size m:
            # 1. Single contiguous interval [0, m)
            B1 = np.zeros(N, dtype=bool); B1[:m] = True
            # 2. Periodic evenly spaced holes (1 point every N/m)
            B2 = np.zeros(N, dtype=bool); B2[::max(1, N // m)][:m] = True
            # 3. Swiss cheese / random subset of size m
            rng = np.random.default_rng(123)
            B3 = np.zeros(N, dtype=bool); B3[rng.choice(N, size=m, replace=False)] = True
            # 4. Two wide moats cutting T into two halves (size m/2 each)
            B4 = np.zeros(N, dtype=bool); B4[:m // 2] = True; B4[N // 2:N // 2 + m - m // 2] = True

            # Wait: also test f_1 1_G vs f_1 (NOTE: <Lam_G (f 1_G), f 1_G> - <Lam_T f, f>
            # can be tested BOTH with same f on B and optimized f on B = -anything,
            # AND with <Lam_G (f 1_G), f 1_G> - <Lam_T (f 1_G), f 1_G>!)
            print(f"  N={N:3d} (logN={logN:.2f}, d*logN={delta*logN:.4f}):")
            for name, B in [("Interval", B1), ("Periodic", B2), ("Random  ", B3), ("TwoMoats", B4)]:
                G = ~B
                Lam_T, Lam_G = build_Lambda_1d(N, G)
                # Case A: M_diff_full = Lam_G - Lam_T  (adversarial f in [-1, 1]^N!)
                M_full = Lam_G - Lam_T
                val_f, eig_f, _ = max_linf_quad(M_full)
                # Case B: M_diff_G = Lam_G - P_G Lam_T P_G  (f = 0 on B!)
                G_idx = np.where(G)[0]
                Lam_TG = np.zeros((N, N))
                Lam_TG[np.ix_(G_idx, G_idx)] = Lam_T[np.ix_(G_idx, G_idx)]
                M_G = Lam_G - Lam_TG
                val_g, eig_g, _ = max_linf_quad(M_G)
                print(f"    {name}: [full f] max_inf={val_f:+.4f} (/(d*logN)={val_f/(delta*logN):+.3f}, L2_eig={eig_f:+.3f}) | "
                      f"[f 1_G] max_inf={val_g:+.4f} (/(d*logN)={val_g/(delta*logN):+.3f}, L2_eig={eig_g:+.3f})")


if __name__ == "__main__":
    main()

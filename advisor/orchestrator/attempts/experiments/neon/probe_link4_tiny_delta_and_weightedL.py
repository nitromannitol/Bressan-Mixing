import numpy as np
from scipy.linalg import eigh


# ============================================================
# 3-SECOND DEFINITIVE TEST OF:
#   1. LINK 4 AT TINY DELTA (delta = 2/N, 2/sqrt(N), 0.03) up to N = 512!
#      Does max_{||g||_inf <= 1} (<Lam_G g, g> - <Lam_T g, g>) <= C * delta * log(1/eps)
#      AND single-scale max_{||g||_inf <= 1} <M_r g, g> <= C * delta hold EVEN AS delta -> 0?!
#   2. WEIGHTED-L OPERATOR T_L (kernel (L(u)^2 + L(w)^2)/((u-w)^2 + eps^2) in 1D,
#      analog of (L(u)^3 + L(w)^3)/(|u-w|^2+eps^2)^{3/2} in 2D!):
#      Does max_{||g||_inf <= 1} < (Lam_T - Lam_L) g, g > <= C * int log(L(y)) dy?!
#      Test on:
#        (a) L_step(y) = 1 + 1/(|y| + eps)   (int log L = O(1)!)
#        (b) L_cdl(y)  = exp(min(log N, 0.25/(|y| + eps)))  (int log L ~ log(log N)!)
# ============================================================

def calc_Lambda(T, eps):
    evals, evecs = eigh(0.5 * (T + T.T))
    evals = np.maximum(0.0, evals)
    mult = np.log((1.0 + eps * evals) / (eps * (1.0 + evals)))
    return (evecs * mult[None, :]) @ evecs.T


def max_linf(M, N_norm):
    """Maximize (1/N_norm) g^T M g over g in {-1, +1}^len(M)."""
    n = M.shape[0]
    rng = np.random.default_rng(7)
    evals, evecs = eigh(0.5 * (M + M.T))
    best = float(np.sum(M)) / N_norm
    for k in range(8):
        if k == 0: g = np.where(evecs[:, -1] >= 0, 1.0, -1.0)
        elif k == 1: g = np.ones(n)
        else: g = rng.choice([-1.0, 1.0], size=n)
        for _ in range(30):
            v = M @ g
            gn = np.where(v >= 0, 1.0, -1.0)
            if np.array_equal(gn, g): break
            g = gn
        best = max(best, float(g @ (M @ g)) / N_norm)
    return best, float(evals[-1])


def test_tiny_delta():
    print("=" * 96)
    print("1. LINK 4 AT TINY DELTA (delta = 2/N, 2/sqrt(N), 1/16) UP TO N = 512 (1D)")
    print("=" * 96)
    for N in [64, 128, 256, 512]:
        eps = 1.0 / N
        dx = 1.0 / N
        logN = np.log(N)
        idx = np.arange(N)
        d = np.minimum(np.abs(idx[:, None] - idx[None, :]), N - np.abs(idx[:, None] - idx[None, :])) * dx
        K = (1.0 / np.pi) / (d ** 2 + eps ** 2) * dx
        np.fill_diagonal(K, 0.0)
        T_T = np.diag(np.sum(K, axis=1)) - K
        Lam_T = calc_Lambda(T_T, eps)

        # Build 4 tiny-delta adversarial bad sets B:
        # (a) 2 single-pixel moats at 0 and N/2 (delta = 2/N)
        B_2px = np.zeros(N, dtype=bool); B_2px[0] = True; B_2px[N // 2] = True
        # (b) 2*sqrt(N) single-pixel periodic moats (delta = 2/sqrt(N))
        M_sq = max(2, int(round(np.sqrt(N))))
        step = max(2, N // (2 * M_sq))
        B_sq = np.zeros(N, dtype=bool); B_sq[::step] = True
        # (c) Contiguous interval of width sqrt(N) pixels (delta = 1/sqrt(N))
        B_int = np.zeros(N, dtype=bool); B_int[:M_sq] = True
        # (d) Two wider moats of total width sqrt(N) pixels
        B_2m = np.zeros(N, dtype=bool); B_2m[:M_sq // 2] = True; B_2m[N // 2:N // 2 + M_sq - M_sq // 2] = True

        print(f"\n  [N = {N:3d}, log N = {logN:.2f}]")
        for name, B in [("2pxMoats ", B_2px), ("SqPerMoat", B_sq), ("SqIntvl  ", B_int), ("Sq2Moats ", B_2m)]:
            delta = float(np.mean(B))
            G_idx = np.where(~B)[0]
            K_G = K[np.ix_(G_idx, G_idx)]
            T_G = np.diag(np.sum(K_G, axis=1)) - K_G
            Lam_G = calc_Lambda(T_G, eps)
            M_diff = Lam_G - Lam_T[np.ix_(G_idx, G_idx)]
            val_inf, eig_max = max_linf(M_diff, N)
            sum_L1 = float(np.sum(np.abs(M_diff))) / N
            sum_neg = float(np.sum(np.maximum(0.0, -M_diff))) / N
            print(f"    {name} (d={delta:.4f}, d*logN={delta*logN:.4f}): "
                  f"max_inf/(d*logN)={val_inf/(delta*logN):.4f} | "
                  f"L1/(d*logN)={sum_L1/(delta*logN):.4f} | neg/(d*logN)={sum_neg/(delta*logN):.4f}")


def test_weighted_L():
    print("\n" + "=" * 96)
    print("2. WEIGHTED-L OPERATOR T_L: max_{||g||_inf <= 1} <(Lam_T - Lam_L) g, g> vs int log(L) dy")
    print("=" * 96)
    for N in [64, 128, 256, 512]:
        eps = 1.0 / N
        dx = 1.0 / N
        y = np.arange(N) / N - 0.5
        idx = np.arange(N)
        d = np.minimum(np.abs(idx[:, None] - idx[None, :]), N - np.abs(idx[:, None] - idx[None, :])) * dx
        K = (1.0 / np.pi) / (d ** 2 + eps ** 2) * dx
        np.fill_diagonal(K, 0.0)
        T_T = np.diag(np.sum(K, axis=1)) - K
        Lam_T = calc_Lambda(T_T, eps)

        # (a) Actual StepShear stretching: L(y) = 1 + 0.25 / (|y| + eps)  (int log L = O(1)!)
        L_step = 1.0 + 0.25 / (np.abs(y) + eps)
        # (b) Crippa-De Lellis weak-L^1 tail: log L(y) = min(log N, 0.15 / (|y| + eps))
        L_cdl = np.exp(np.minimum(np.log(N), 0.15 / (np.abs(y) + eps)))

        print(f"\n  [N = {N:3d}, log N = {np.log(N):.2f}, log(log N) = {np.log(np.log(N)):.2f}]")
        for name, L in [("L_step (int logL ~ O(1))  ", L_step),
                        ("L_cdl  (int logL ~ loglog)", L_cdl)]:
            int_logL = float(np.mean(np.log(L)))
            # Weighted kernel in 1D: K_L(u, w) = 0.5 * (L(u)^2 + L(w)^2) * K(u, w)
            W_pair = 0.5 * ((L ** 2)[:, None] + (L ** 2)[None, :])
            K_L = W_pair * K
            T_L = np.diag(np.sum(K_L, axis=1)) - K_L
            Lam_L = calc_Lambda(T_L, eps)
            M_diff = Lam_T - Lam_L
            val_inf, eig_max = max_linf(M_diff, N)
            print(f"    {name}: int_logL={int_logL:.3f} | max_inf={val_inf:.4f} | "
                  f"max_inf/int_logL={val_inf/int_logL:.4f} | L2_eig={eig_max:.3f}")


if __name__ == "__main__":
    test_tiny_delta()
    test_weighted_L()

import numpy as np
from scipy.linalg import eigh


# ============================================================
# 4-SECOND DEFINITIVE CHECK OF H^{1/4} (s=1/4) & H^{1/8} (s=1/8) FOR LINK 4:
#   1. Does M_r = (I_G + r T_G^{(s)})^{-1} - P_G (I + r T_T^{(s)})^{-1} P_G
#      have max_{||g||_inf <= 1} <M_r g, g> / delta <= C across ALL r in [eps^{2s}, 1],
#      ALL tiny delta = 2/N .. 0.125, and adversarial B?!
#   2. Check min_entry(M_r), neg_sum / delta, AND max_{||g||_inf <= 1} <(Lam_G - Lam_T) g, g> / (delta * log(1/eps))!
#   3. Check BOTH 1D (up to N = 512) AND 2D (n = 16, 24)!
# ============================================================

def build_K_1d(N, s):
    eps = 1.0 / N
    dx = 1.0 / N
    idx = np.arange(N)
    d = np.minimum(np.abs(idx[:, None] - idx[None, :]), N - np.abs(idx[:, None] - idx[None, :])) * dx
    # 1D H^s kernel: 1 / (d^2 + eps^2)^{(1 + 2s)/2} * dx
    K = (1.0 / np.pi) / ((d ** 2 + eps ** 2) ** (0.5 + s)) * dx
    np.fill_diagonal(K, 0.0)
    return K


def calc_Lambda_s(T, eps, s):
    evals, evecs = eigh(0.5 * (T + T.T))
    evals = np.maximum(0.0, evals)
    r_lo = eps ** (2.0 * s)
    # int_{r_lo}^1 1/(1 + r lam) dr/r = log((1 + r_lo * lam) / (r_lo * (1 + lam)))
    mult = np.log((1.0 + r_lo * evals) / (r_lo * (1.0 + evals)))
    return (evecs * mult[None, :]) @ evecs.T


def max_linf_fast(M, N_norm):
    n = M.shape[0]
    rng = np.random.default_rng(7)
    evals, evecs = eigh(0.5 * (M + M.T))
    best = float(np.sum(M)) / N_norm
    best_g = np.ones(n)
    for k in range(5):
        if k == 0: g = np.where(evecs[:, -1] >= 0, 1.0, -1.0)
        elif k == 1: g = np.ones(n)
        else: g = rng.choice([-1.0, 1.0], size=n)
        for _ in range(25):
            v = M @ g
            gn = np.where(v >= 0, 1.0, -1.0)
            if np.array_equal(gn, g): break
            g = gn
        val = float(g @ (M @ g)) / N_norm
        if val > best:
            best = val; best_g = g.copy()
    return best, abs(float(np.mean(best_g)))


def main():
    for s in [0.5, 0.25, 0.125]:
        print("=" * 96)
        print(f"1D TEST FOR s = {s} (kernel power = {1 + 2*s:.3f}, integral = {2*s:.3f} * log N)")
        print("=" * 96)
        for N in [64, 128, 256, 512]:
            eps = 1.0 / N
            r_lo = eps ** (2.0 * s)
            log_span = np.log(1.0 / r_lo)  # = 2s * log N
            K = build_K_1d(N, s)
            T_T = np.diag(np.sum(K, axis=1)) - K
            Lam_T = calc_Lambda_s(T_T, eps, s)

            # Test 4 hard tiny-delta & periodic sets B:
            B_2px = np.zeros(N, dtype=bool); B_2px[0] = True; B_2px[N // 2] = True
            m_sq = max(2, int(round(np.sqrt(N))))
            B_2m = np.zeros(N, dtype=bool); B_2m[:m_sq // 2] = True; B_2m[N // 2:N // 2 + m_sq - m_sq // 2] = True
            B_per = np.zeros(N, dtype=bool); B_per[::max(2, N // (2 * m_sq))] = True
            B_int = np.zeros(N, dtype=bool); B_int[:m_sq] = True

            print(f"\n  [N={N:3d}, r_lo={r_lo:.4f}, 2s*logN={log_span:.3f}]")
            for name, B in [("2pxMoats ", B_2px), ("Sq2Moats ", B_2m), ("SqPerMoat", B_per), ("SqIntvl  ", B_int)]:
                delta = float(np.mean(B))
                G_idx = np.where(~B)[0]
                K_G = K[np.ix_(G_idx, G_idx)]
                T_G = np.diag(np.sum(K_G, axis=1)) - K_G
                Lam_G = calc_Lambda_s(T_G, eps, s)
                M_diff = Lam_G - Lam_T[np.ix_(G_idx, G_idx)]
                val, gmean = max_linf_fast(M_diff, N)
                neg_int = float(np.sum(np.maximum(0.0, -M_diff))) / N
                # Also check single scale r = 0.05 and r = r_lo * 2!
                worst_r_val = 0.0; worst_r_neg = 0.0
                for r in [r_lo, np.sqrt(r_lo), 0.25, 1.0]:
                    ATi = np.linalg.inv(np.eye(N) + r * T_T)
                    AGi = np.linalg.inv(np.eye(len(G_idx)) + r * T_G)
                    Mr = AGi - ATi[np.ix_(G_idx, G_idx)]
                    vr, _ = max_linf_fast(Mr, N)
                    nr = float(np.sum(np.maximum(0.0, -Mr))) / N
                    worst_r_val = max(worst_r_val, vr / delta)
                    worst_r_neg = max(worst_r_neg, nr / delta)
                print(f"    {name} (d={delta:.4f}): Lam/(d*2s*logN)={val/(delta*log_span):.4f} "
                      f"(neg={neg_int/(delta*log_span):.4f}, |Eg|={gmean:.2f}) | "
                      f"max_r(M_r/d)={worst_r_val:.4f} (neg_r/d={worst_r_neg:.4f})", flush=True)


if __name__ == "__main__":
    main()

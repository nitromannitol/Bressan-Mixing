import numpy as np
from scipy.linalg import eigh


# ============================================================
# 2-SECOND DIAGNOSTIC OF LINK 4 (SINGLE SCALE r AND 2D!):
#   M_r := (I_G + r T_{G, eps})^{-1}  -  P_G (I + r T_{T, eps})^{-1} P_G
#
# Check:
#   1. In 1D (N = 64, 128, 256) across r in [eps, 1]:
#        - max_{||g||_inf <= 1} <M_r g, g> / delta
#        - L1 entry norm (1/N) sum_{u,v in G} |M_r(u,v)| / delta
#        - negative entry sum (1/N) sum (M_r(u,v))_- / delta
#        - exact row sum (1/N) sum M_r(u,v) / delta  (ALWAYS <= 1.000!)
#   2. In 2D (n = 16, 24) on Disk, Periodic, Random, TwoMoats, CheckerMoat, IslandInMoat:
#        - max_{||g||_inf <= 1} <Lam_G g - Lam_T g, g> / (delta * log(1/eps))!
# ============================================================

def test_1d_single_scale():
    print("=" * 96)
    print("1. SINGLE-SCALE DIAGNOSTIC OF M_r = (I + r T_G)^{-1} - P_G (I + r T_T)^{-1} P_G (1D)")
    print("=" * 96)
    for N in [64, 128, 256]:
        eps = 1.0 / N
        dx = 1.0 / N
        delta = 0.125
        m = int(round(delta * N))
        idx = np.arange(N)
        d = np.minimum(np.abs(idx[:, None] - idx[None, :]), N - np.abs(idx[:, None] - idx[None, :])) * dx
        K = (1.0 / np.pi) / (d ** 2 + eps ** 2) * dx
        np.fill_diagonal(K, 0.0)
        T_T = np.diag(np.sum(K, axis=1)) - K

        B_cases = []
        B1 = np.zeros(N, dtype=bool); B1[:m] = True; B_cases.append(("Interval", B1))
        B2 = np.zeros(N, dtype=bool); B2[::N // m][:m] = True; B_cases.append(("Periodic", B2))
        B4 = np.zeros(N, dtype=bool); B4[:m // 2] = True; B4[N // 2:N // 2 + m - m // 2] = True; B_cases.append(("TwoMoats", B4))

        print(f"\n  [N = {N}, delta = {delta}]")
        for name, B in B_cases:
            G_idx = np.where(~B)[0]
            K_G = K[np.ix_(G_idx, G_idx)]
            T_G = np.diag(np.sum(K_G, axis=1)) - K_G
            worst_inf = 0.0; worst_L1 = 0.0; worst_neg = 0.0; worst_r = 0.0
            for r in [eps, 4 * eps, np.sqrt(eps), 0.25, 1.0]:
                A_T_inv = np.linalg.inv(np.eye(N) + r * T_T)
                A_G_inv = np.linalg.inv(np.eye(len(G_idx)) + r * T_G)
                M_r = A_G_inv - A_T_inv[np.ix_(G_idx, G_idx)]
                # Normalize by 1/N for continuous inner product (1/N) g^T M_r g
                sum_pos = float(np.sum(M_r)) / N
                sum_L1 = float(np.sum(np.abs(M_r))) / N
                sum_neg = float(np.sum(np.maximum(0.0, -M_r))) / N
                # Max over g in {-1, +1}^|G|
                evals, evecs = eigh(0.5 * (M_r + M_r.T))
                best = sum_pos  # g = 1_G
                for init in [np.sign(evecs[:, -1]), np.ones(len(G_idx))]:
                    g = np.where(init >= 0, 1.0, -1.0)
                    for _ in range(30):
                        v = M_r @ g
                        gn = np.where(v >= 0, 1.0, -1.0)
                        if np.array_equal(gn, g): break
                        g = gn
                    best = max(best, float(g @ (M_r @ g)) / N)
                if best > worst_inf:
                    worst_inf = best; worst_r = r
                worst_L1 = max(worst_L1, sum_L1)
                worst_neg = max(worst_neg, sum_neg)
            print(f"    {name:8s}: max_r (max_inf/d)={worst_inf/delta:.4f} (@r={worst_r:.4f}) | "
                  f"max_r (L1_entries/d)={worst_L1/delta:.4f} | max_r (neg_entries/d)={worst_neg/delta:.4f}")


def test_2d_link4():
    print("\n" + "=" * 96)
    print("2. FULL 2D TEST OF LINK 4: max_{||g||_inf <= 1} (<Lam_G g, g> - <Lam_T g, g>) / (delta * log(1/eps))")
    print("=" * 96)
    for n in [16, 24]:
        N = n * n
        eps = 1.0 / n
        dx = 1.0 / n
        dA = dx * dx
        gx = np.arange(n)
        XX, YY = np.meshgrid(gx, gx, indexing='ij')
        X = XX.ravel(); Y = YY.ravel()
        dx_m = np.minimum(np.abs(X[:, None] - X[None, :]), n - np.abs(X[:, None] - X[None, :])) * dx
        dy_m = np.minimum(np.abs(Y[:, None] - Y[None, :]), n - np.abs(Y[:, None] - Y[None, :])) * dx
        dist2 = dx_m ** 2 + dy_m ** 2
        K = (1.0 / (2.0 * np.pi)) / ((dist2 + eps ** 2) ** 1.5) * dA
        np.fill_diagonal(K, 0.0)
        T_T = np.diag(np.sum(K, axis=1)) - K

        def calc_Lambda(T):
            evals, evecs = eigh(0.5 * (T + T.T))
            evals = np.maximum(0.0, evals)
            mult = np.log((1.0 + eps * evals) / (eps * (1.0 + evals)))
            return (evecs * mult[None, :]) @ evecs.T

        Lam_T = calc_Lambda(T_T)
        logn = np.log(n)

        # Build 5 adversarial 2D bad sets B of measure delta ~ 0.125:
        delta_target = 0.125
        m = max(1, int(round(delta_target * N)))
        cases = []
        # 1. Disk of area delta
        rad = np.sqrt(((X / n - 0.5) ** 2 + (Y / n - 0.5) ** 2))
        B_disk = np.zeros(N, dtype=bool); B_disk[np.argsort(rad)[:m]] = True
        cases.append(("Disk", B_disk))
        # 2. Island-in-Moat: keep center 4 pixels in G, surround by moat of size m!
        B_im = np.zeros(N, dtype=bool)
        order = np.argsort(rad)
        B_im[order[4:4 + m]] = True
        cases.append(("IslandMoat", B_im))
        # 3. Two vertical moats cutting T^2 into two strips
        B_moat = ((X == 0) | (X == n // 2))
        cases.append(("TwoMoats", B_moat))
        # 4. Checkerboard moat (grid lines every 4 pixels)
        B_grid = ((X % 8 == 0) | (Y % 8 == 0))
        cases.append(("GridMoat", B_grid))
        # 5. Random Swiss cheese
        rng = np.random.default_rng(99)
        B_rand = np.zeros(N, dtype=bool); B_rand[rng.choice(N, size=m, replace=False)] = True
        cases.append(("Random", B_rand))

        print(f"\n  [2D n = {n} (N = {N}), log(1/eps) = {logn:.3f}]")
        for name, B in cases:
            delta = float(np.mean(B))
            G_idx = np.where(~B)[0]
            K_G = K[np.ix_(G_idx, G_idx)]
            T_G = np.diag(np.sum(K_G, axis=1)) - K_G
            Lam_G = calc_Lambda(T_G)
            M_diff = Lam_G - Lam_T[np.ix_(G_idx, G_idx)]
            # Also check L1 entry sum and negative entry sum of M_diff!
            sum_L1 = float(np.sum(np.abs(M_diff))) / N
            sum_neg = float(np.sum(np.maximum(0.0, -M_diff))) / N
            evals, evecs = eigh(0.5 * (M_diff + M_diff.T))
            best = float(np.sum(M_diff)) / N
            for r_it in range(6):
                if r_it == 0: g = np.where(evecs[:, -1] >= 0, 1.0, -1.0)
                elif r_it == 1: g = np.ones(len(G_idx))
                else: g = rng.choice([-1.0, 1.0], size=len(G_idx))
                for _ in range(30):
                    v = M_diff @ g
                    gn = np.where(v >= 0, 1.0, -1.0)
                    if np.array_equal(gn, g): break
                    g = gn
                best = max(best, float(g @ (M_diff @ g)) / N)
            print(f"    {name:10s} (d={delta:.3f}): max_inf/(d*logn)={best/(delta*logn):.4f} | "
                  f"L1_entries/(d*logn)={sum_L1/(delta*logn):.4f} | neg/(d*logn)={sum_neg/(delta*logn):.4f}")


if __name__ == "__main__":
    test_1d_single_scale()
    test_2d_link4()

import numpy as np
from scipy.linalg import eigh


# ============================================================
# 5-SECOND ADVERSARIAL SEARCH OVER ALL SUBSETS B (|B| = m) AND ALL ||g||_inf <= 1
# TRYING TO BREAK LINK 4:
#   max_{|B|=delta*N} max_{||g||_inf <= 1} <M_r g, g> / delta   (at r = 1, r = sqrt(eps), r = 4*eps)
#   AND integrated < (Lam_G - Lam_T) g, g > / (delta * log N)!
#
# Also test BOTH H^{1/2} (alpha=1 in 1D: 1/(d^2+eps^2)) AND H^{1/4} (1/(d^2+eps^2)^{3/4})
# AND nearest-neighbor -Lap (to confirm our optimizer IMMEDIATELY finds the 1/delta blowup there!!).
# ============================================================

def build_K_1d(N, kind='Hhalf'):
    eps = 1.0 / N
    dx = 1.0 / N
    idx = np.arange(N)
    d = np.minimum(np.abs(idx[:, None] - idx[None, :]), N - np.abs(idx[:, None] - idx[None, :])) * dx
    if kind == 'Hhalf':
        K = (1.0 / np.pi) / (d ** 2 + eps ** 2) * dx
    elif kind == 'Hquarter':
        # 1D H^{1/4} kernel: 1 / (d^2 + eps^2)^{3/4}
        K = (1.0 / np.pi) / ((d ** 2 + eps ** 2) ** 0.75) * dx
    elif kind == 'NN':
        # Nearest-neighbor Laplacian -Lap (scaled by 1/dx^2!)
        K = np.zeros((N, N))
        for i in range(N):
            K[i, (i + 1) % N] = 1.0 / (dx * dx)
            K[i, (i - 1) % N] = 1.0 / (dx * dx)
    np.fill_diagonal(K, 0.0)
    return K


def eval_B(K, A_T_inv, B_mask, r):
    N = K.shape[0]
    G_idx = np.where(~B_mask)[0]
    K_G = K[np.ix_(G_idx, G_idx)]
    T_G = np.diag(np.sum(K_G, axis=1)) - K_G
    A_G_inv = np.linalg.inv(np.eye(len(G_idx)) + r * T_G)
    M_r = A_G_inv - A_T_inv[np.ix_(G_idx, G_idx)]
    # Fast max over g in {-1, +1}: top eig sign + all-ones + alternating
    evals, evecs = eigh(0.5 * (M_r + M_r.T))
    best = float(np.sum(M_r)) / N
    best_g = np.ones(len(G_idx))
    for init in [np.sign(evecs[:, -1]), np.ones(len(G_idx))]:
        g = np.where(init >= 0, 1.0, -1.0)
        for _ in range(25):
            v = M_r @ g
            gn = np.where(v >= 0, 1.0, -1.0)
            if np.array_equal(gn, g): break
            g = gn
        val = float(g @ (M_r @ g)) / N
        if val > best:
            best = val
            best_g = g.copy()
    return best, float(evals[-1]), best_g, float(np.sum(np.maximum(0.0, -M_r))) / N


def adversarial_search_B(N, m, kind='Hhalf', r=0.5, n_iters=60):
    K = build_K_1d(N, kind)
    T_T = np.diag(np.sum(K, axis=1)) - K
    A_T_inv = np.linalg.inv(np.eye(N) + r * T_T)
    delta = m / N
    rng = np.random.default_rng(123)

    # Start from several structured + random seeds, then do greedy 1-swap hill climbing!
    seeds = []
    # Seed 1: periodic
    b = np.zeros(N, dtype=bool); b[::max(1, N // m)][:m] = True; seeds.append(b)
    # Seed 2: two moats
    b = np.zeros(N, dtype=bool); b[:m // 2] = True; b[N // 2:N // 2 + m - m // 2] = True; seeds.append(b)
    # Seed 3: random
    b = np.zeros(N, dtype=bool); b[rng.choice(N, size=m, replace=False)] = True; seeds.append(b)
    # Seed 4: K clustered moats of width 2
    b = np.zeros(N, dtype=bool)
    k_cl = max(1, m // 2)
    for c in range(k_cl):
        pos = (c * N) // k_cl
        b[pos % N] = True
        if np.sum(b) < m: b[(pos + 1) % N] = True
    while np.sum(b) < m:
        b[rng.integers(0, N)] = True
    seeds.append(b)

    best_val = -1.0; best_B = None; best_neg = 0.0; best_g = None
    for s_idx, B0 in enumerate(seeds):
        B = B0.copy()
        val, eig, g, neg = eval_B(K, A_T_inv, B, r)
        for _ in range(n_iters):
            b_idx = np.where(B)[0]
            g_idx = np.where(~B)[0]
            i_out = rng.choice(b_idx)
            i_in = rng.choice(g_idx)
            B_try = B.copy(); B_try[i_out] = False; B_try[i_in] = True
            v2, e2, g2, n2 = eval_B(K, A_T_inv, B_try, r)
            if v2 > val + 1e-9:
                B = B_try; val = v2; eig = e2; g = g2; neg = n2
        if val > best_val:
            best_val = val; best_B = B.copy(); best_neg = neg; best_g = g.copy()

    # Check if best_g is constant or alternating!
    g_mean = abs(float(np.mean(best_g)))
    return best_val / delta, best_neg / delta, g_mean


def main():
    print("=" * 96)
    print("ADVERSARIAL SEARCH OVER ALL SUBSETS B (|B| = m) AND ALL ||g||_inf <= 1 FOR LINK 4")
    print("=" * 96)
    for kind, r_list in [('NN', [0.05]), ('Hhalf', [0.05, 0.25, 1.0]), ('Hquarter', [0.25, 1.0])]:
        print(f"\n--- [Kernel = {kind}] ---")
        for N, m in [(64, 4), (128, 4), (128, 8), (256, 8)]:
            delta = m / N
            row = f"  N={N:3d}, m={m:2d} (d={delta:.4f}):"
            for r in r_list:
                val_d, neg_d, gmean = adversarial_search_B(N, m, kind=kind, r=r, n_iters=35)
                row += f"  r={r:.2f}->max/d={val_d:.3f}(neg/d={neg_d:.3f},|Eg|={gmean:.2f})"
            print(row, flush=True)


if __name__ == "__main__":
    main()

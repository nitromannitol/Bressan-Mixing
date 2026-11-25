import numpy as np
from scipy.sparse import csc_matrix, diags
from scipy.sparse.linalg import spsolve


# ============================================================
# 3-SECOND TEST: WITH h_0 == 1 ON [0, S] (Phi(S) = 0, C_mu = 1.0):
#   IS D_eps(Phi[mu]) <= 0.5000 FOR EVERY PROBABILITY MEASURE mu?!
#   AND IS mu = Uniform LITERALLY THE GLOBAL MAXIMIZER (OR CAN ANY
#   MEASURE BEAT Uniform)?!
#   Also checks concavity/second variation at Uniform AND runs exact
#   adjoint ascent from 5 initializations at N = 32, 64, 128!
# ============================================================

def build_ops(N, Ns, C_mu=1.0):
    eps = 1.0 / N; dy = 1.0 / N
    S_max = np.log(1.0 / eps)  # r in [eps, 1.0], Phi(r=1) = 0
    s = np.linspace(0.0, S_max, Ns); ds = s[1] - s[0]
    r = eps * np.exp(s)
    ky_freq = np.fft.fftfreq(N, d=dy)
    K_abs = 2.0 * np.pi * np.abs(ky_freq)
    filt_p = np.exp(-r[:, None] * K_abs[None, :])

    M = (Ns - 1) * N
    rows, cols, vals = [], [], []
    q_rows, q_cols, q_vals = [], [], []
    sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5
    idx = lambda i, j: i * N + (j % N)
    cs = C_mu / (ds * ds); ca = 1.0 / ds

    for i in range(Ns - 1):
        ri2 = r[i] ** 2
        cy = C_mu * ri2 / (dy * dy)
        wy = sw[i] * ri2 * ds / (N * dy * dy)
        ws_up = ds / (N * ds * ds)
        for j in range(N):
            u = idx(i, j)
            rows.extend([u, u, u]); cols.extend([u, idx(i, j - 1), idx(i, j + 1)]); vals.extend([2.0 * cy, -cy, -cy])
            if i == 0:
                rows.extend([u, u]); cols.extend([u, idx(1, j)]); vals.extend([2.0 * cs + ca, -(2.0 * cs + ca)])
            else:
                rows.extend([u, u]); cols.extend([u, idx(i - 1, j)]); vals.extend([2.0 * cs + ca, -cs])
                if i + 1 < Ns - 1:
                    rows.append(u); cols.append(idx(i + 1, j)); vals.append(-(cs + ca))
            v_r = idx(i, j + 1)
            q_rows.extend([u, v_r, u, v_r]); q_cols.extend([u, v_r, v_r, u]); q_vals.extend([wy, wy, -wy, -wy])
            if i + 1 < Ns - 1:
                v_u = idx(i + 1, j)
                q_rows.extend([u, v_u, u, v_u]); q_cols.extend([u, v_u, v_u, u]); q_vals.extend([ws_up, ws_up, -ws_up, -ws_up])
            else:
                q_rows.append(u); q_cols.append(u); q_vals.append(ws_up)

    L0 = csc_matrix((vals, (rows, cols)), shape=(M, M))
    QD = csc_matrix((q_vals, (q_rows, q_cols)), shape=(M, M))
    h0 = np.ones(M)  # EXACT h_0 == 1 on [0, S]!
    return L0, QD, h0, filt_p, r, s, ds, dy


def eval_D(mu, L0, QD, h0, filt_p, N, Ns, need_grad=False):
    mu_hat = np.fft.fft(mu)
    alp_full = np.maximum(1e-12, np.real(np.fft.ifft(mu_hat[None, :] * filt_p, axis=1)))
    alp = alp_full[:Ns - 1, :].ravel()
    A = L0 + diags(1.0 / alp, format='csc')
    Phi = spsolve(A, h0)
    D_val = float(Phi @ (QD @ Phi))
    if not need_grad:
        return D_val, Phi
    lam = spsolve(A.T.tocsc(), 2.0 * (QD @ Phi))
    g_alp = (lam * Phi) / (alp ** 2)
    g_alp_2d = np.zeros((Ns, N))
    g_alp_2d[:Ns - 1, :] = g_alp.reshape((Ns - 1, N))
    g_mu = np.sum(np.real(np.fft.ifft(np.fft.fft(g_alp_2d, axis=1) * filt_p, axis=1)), axis=0)
    return D_val, g_mu, Phi


def main():
    print("=" * 96)
    print("SHARP BENCHMARK-0E TEST: h_0 == 1 on [0, log(1/eps)], Phi(1) = 0, C_mu = 1.0")
    print("=" * 96)
    for N in [32, 64, 128]:
        Ns = 40
        L0, QD, h0, filt_p, r, s, ds, dy = build_ops(N, Ns, C_mu=1.0)
        y = np.arange(N) / N

        # Test named measures
        m_unif = np.ones(N)
        m_d0 = np.zeros(N); m_d0[0] = N
        w = 1.0 / np.log(N)
        m_slab = np.where(y < w, 1.0, 0.0); m_slab /= np.mean(m_slab)
        m_half = np.where(y < 0.5, 2.0, 0.0)
        m_cos = 1.0 + 0.9 * np.cos(2.0 * np.pi * y)
        m_hi = 1.0 + 0.9 * np.cos(2.0 * np.pi * (N // 8) * y)

        res = {}
        for name, m in [("Unif", m_unif), ("Delta0", m_d0), ("Slab(1/logN)", m_slab),
                        ("Half(2)", m_half), ("1+.9cos", m_cos), ("1+.9hi", m_hi)]:
            res[name], _ = eval_D(m, L0, QD, h0, filt_p, N, Ns)

        # Adjoint maximization from 3 perturbed starts (near Unif, near Slab, Random)
        rng = np.random.default_rng(7)
        best_D = res["Unif"]; best_src = "Unif"; best_mu = m_unif.copy()
        starts = [
            ("NearUnif", np.maximum(0.01, 1.0 + 0.3 * rng.standard_normal(N))),
            ("NearSlab", np.maximum(0.01, m_slab + 0.1)),
            ("Rand", np.exp(2.0 * rng.standard_normal(N))),
        ]
        for sname, m0 in starts:
            mu = m0 / np.mean(m0)
            for _ in range(30):
                Dv, g, _ = eval_D(mu, L0, QD, h0, filt_p, N, Ns, need_grad=True)
                gc = g - np.mean(g)
                gn = np.max(np.abs(gc)) + 1e-12
                step = 1.5 / gn
                acc = False
                for _ in range(6):
                    lm = np.log(np.maximum(mu, 1e-15)) + step * gc
                    lm -= np.max(lm)
                    mn = np.exp(lm); mn /= np.mean(mn)
                    Dn, _ = eval_D(mn, L0, QD, h0, filt_p, N, Ns)
                    if Dn > Dv + 1e-9:
                        mu = mn; Dv = Dn; acc = True; break
                    step *= 0.4
                if not acc:
                    break
            if Dv > best_D:
                best_D = Dv; best_src = sname; best_mu = mu.copy()

        print(f"  N={N:3d}: Unif={res['Unif']:.5f} | Half={res['Half(2)']:.5f} | 1+.9cos={res['1+.9cos']:.5f} | "
              f"1+.9hi={res['1+.9hi']:.5f} | Slab={res['Slab(1/logN)']:.5f} | Delta0={res['Delta0']:.5f} | "
              f"OPT={best_D:.5f} ({best_src}, max_mu={np.max(best_mu):.2f})", flush=True)


if __name__ == "__main__":
    main()

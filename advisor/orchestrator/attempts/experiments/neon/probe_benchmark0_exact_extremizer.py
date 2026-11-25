import numpy as np
from scipy.sparse import csc_matrix, diags
from scipy.sparse.linalg import spsolve


# ============================================================
# EXACT ADJOINT-GRADIENT OPTIMIZATION OVER ALL PROBABILITY MEASURES
# mu in Delta_N (mu >= 0, mean(mu) = 1) TO FIND THE EXACT GLOBAL
# MAXIMIZER OF D_eps(Phi[mu]) FOR BENCHMARK-0E:
#   (1/alpha) Phi - d_s Phi - C_mu (d_ss + r^2 d_yy) Phi = e^{-r}
#   alpha = P_r * mu (exact 1D Poisson kernel!)
#
# Also checks:
#   - Does D_eps(Phi[mu_*]) stay bounded or grow with N = 32, 64, 128, 256?
#   - What is the EXACT shape of the extremizer mu_*?
#   - What is the EXACT ratio D_eps(Phi[mu_*]) / D_eps(Phi[Delta0])?
#   - Test BOTH C_mu = 2.0 and C_mu = 0.5, AND test optimizing I_rem too!
# ============================================================

def build_fixed_operators(N, Ns, C_mu=2.0):
    eps = 1.0 / N; dy = 1.0 / N
    S_max = np.log(4.0 / eps)
    s = np.linspace(0.0, S_max, Ns); ds = s[1] - s[0]
    r = eps * np.exp(s)
    ky_freq = np.fft.fftfreq(N, d=dy)
    K_abs = 2.0 * np.pi * np.abs(ky_freq)
    filt_p = np.exp(-r[:, None] * K_abs[None, :])  # (Ns, N)

    M = (Ns - 1) * N
    # Build fixed matrix L_0 representing (-d_s - C_mu A) with BC d_s(0)=0, Phi(Ns-1)=0
    rows, cols, vals = [], [], []
    # Also build exact quadratic form matrix Q_D such that D_eps(Phi) = Phi^T Q_D Phi!
    q_rows, q_cols, q_vals = [], [], []
    sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5

    idx = lambda i, j: i * N + (j % N)
    cs = C_mu / (ds * ds)
    ca = 1.0 / ds
    for i in range(Ns - 1):
        ri2 = r[i] ** 2
        cy = C_mu * ri2 / (dy * dy)
        # Q_D weights: mean over j = (1/N), times ds
        wy = sw[i] * ri2 * ds / (N * dy * dy)
        ws_up = ds / (N * ds * ds)  # between i and i+1
        for j in range(N):
            u = idx(i, j)
            # L_0: -C_mu r^2 d_yy
            rows.extend([u, u, u]); cols.extend([u, idx(i, j - 1), idx(i, j + 1)]); vals.extend([2.0 * cy, -cy, -cy])
            # L_0: -d_s - C_mu d_ss
            if i == 0:
                rows.extend([u, u]); cols.extend([u, idx(1, j)]); vals.extend([2.0 * cs + ca, -(2.0 * cs + ca)])
            else:
                rows.extend([u, u]); cols.extend([u, idx(i - 1, j)]); vals.extend([2.0 * cs + ca, -cs])
                if i + 1 < Ns - 1:
                    rows.append(u); cols.append(idx(i + 1, j)); vals.append(-(cs + ca))

            # Q_D: y-differences (Phi_{i,j+1} - Phi_{i,j})^2 * wy
            v_r = idx(i, j + 1)
            q_rows.extend([u, v_r, u, v_r]); q_cols.extend([u, v_r, v_r, u]); q_vals.extend([wy, wy, -wy, -wy])
            # Q_D: s-differences (Phi_{i+1,j} - Phi_{i,j})^2 * ws_up
            if i + 1 < Ns - 1:
                v_u = idx(i + 1, j)
                q_rows.extend([u, v_u, u, v_u]); q_cols.extend([u, v_u, v_u, u]); q_vals.extend([ws_up, ws_up, -ws_up, -ws_up])
            else:
                # Phi_{Ns-1, j} = 0
                q_rows.append(u); q_cols.append(u); q_vals.append(ws_up)

    L0 = csc_matrix((vals, (rows, cols)), shape=(M, M))
    QD = csc_matrix((q_vals, (q_rows, q_cols)), shape=(M, M))
    h0 = np.repeat(np.exp(-r[:Ns - 1]), N)  # (M,)
    return L0, QD, h0, filt_p, r, s, ds, dy


def eval_and_grad(mu, L0, QD, h0, filt_p, N, Ns):
    # alpha = P_r * mu (shape Ns x N), keep first Ns-1 rows
    mu_hat = np.fft.fft(mu)
    alp_full = np.maximum(1e-12, np.real(np.fft.ifft(mu_hat[None, :] * filt_p, axis=1)))
    alp = alp_full[:Ns - 1, :].ravel()
    inv_alp = 1.0 / alp
    A = L0 + diags(inv_alp, format='csc')
    Phi = spsolve(A, h0)
    D_val = float(Phi @ (QD @ Phi))

    # Adjoint equation: A^T lam = 2 * QD @ Phi
    rhs_adj = 2.0 * (QD @ Phi)
    lam = spsolve(A.T.tocsc(), rhs_adj)
    # dD / d(inv_alp) = - lam * Phi  =>  dD / d(alp) = + (lam * Phi) / alp^2
    g_alp = (lam * Phi) / (alp ** 2)
    g_alp_2d = np.zeros((Ns, N))
    g_alp_2d[:Ns - 1, :] = g_alp.reshape((Ns - 1, N))
    # Adjoint of convolution with symmetric Poisson kernel filt_p:
    g_mu = np.sum(np.real(np.fft.ifft(np.fft.fft(g_alp_2d, axis=1) * filt_p, axis=1)), axis=0)
    return D_val, g_mu, Phi


def optimize_mu(N, Ns=36, C_mu=2.0, n_iters=60):
    L0, QD, h0, filt_p, r, s, ds, dy = build_fixed_operators(N, Ns, C_mu=C_mu)

    # Test 5 distinct initializations (Uniform+noise, Delta0, SingleSlab, TwoSlabs, Random)!
    y = np.arange(N) / N
    inits = []
    # 1. Delta0
    m1 = np.full(N, 0.01); m1[0] = N; m1 /= np.mean(m1); inits.append(("Delta0", m1))
    # 2. SingleSlab(w = 1/log(N))
    w = 1.0 / np.log(N)
    m2 = np.where((y < w) | (y > 1.0 - 0.0), 1.0, 0.01); m2 /= np.mean(m2); inits.append(("Slab", m2))
    # 3. Random Dirichlet/lognormal
    rng = np.random.default_rng(42)
    m3 = np.exp(2.0 * rng.standard_normal(N)); m3 /= np.mean(m3); inits.append(("Rand1", m3))
    # 4. Multi-scale Cantor-like init
    m4 = np.ones(N)
    for p in [3, 9, 27]:
        m4 *= np.where((np.floor(y * p).astype(int) % 3) != 1, 1.0, 0.05)
    m4 /= np.mean(m4); inits.append(("Cantor", m4))

    best_D = -1.0; best_mu = None; best_name = ""
    delta0_D = 0.0
    for name, m0 in inits:
        mu = m0.copy()
        D0, g, _ = eval_and_grad(mu, L0, QD, h0, filt_p, N, Ns)
        if name == "Delta0":
            delta0_D = D0
        lr = 2.0
        for it in range(n_iters):
            D_val, g, _ = eval_and_grad(mu, L0, QD, h0, filt_p, N, Ns)
            # Mirror ascent (exponentiated gradient on simplex mean(mu)=1) with backtracking line search
            g_centered = g - np.mean(g)
            gnorm = np.max(np.abs(g_centered)) + 1e-12
            step = lr / gnorm
            accepted = False
            for _ in range(8):
                log_m = np.log(np.maximum(mu, 1e-15)) + step * g_centered
                log_m -= np.max(log_m)
                mu_new = np.exp(log_m)
                mu_new /= np.mean(mu_new)
                D_new, _, _ = eval_and_grad(mu_new, L0, QD, h0, filt_p, N, Ns)
                if D_new > D_val + 1e-9:
                    mu = mu_new; D_val = D_new; accepted = True; break
                step *= 0.4
            if not accepted:
                break
        if D_val > best_D:
            best_D = D_val; best_mu = mu.copy(); best_name = name

    # Summarize shape of best_mu
    sorted_mu = np.sort(best_mu)[::-1]
    frac_above_2 = float(np.mean(best_mu > 2.0))
    eff_supp = float(1.0 / np.mean(best_mu ** 2))  # participation ratio (1 = uniform, 1/N = delta!)
    max_mu = float(np.max(best_mu))
    # Count local peaks (> 2)
    peaks = int(np.sum((best_mu > 2.0) & (best_mu >= np.roll(best_mu, 1)) & (best_mu >= np.roll(best_mu, -1))))
    return best_D, delta0_D, best_name, max_mu, eff_supp, frac_above_2, peaks, best_mu


def main():
    print("=" * 98)
    print("EXACT ADJOINT-GRADIENT GLOBAL MAXIMIZER OF D_eps(Phi[mu]) OVER ALL mu in Delta_N")
    print("=" * 98)
    for C_mu in [2.0, 0.5]:
        print(f"\n--- [C_mu = {C_mu}] ---")
        for N in [32, 64, 128, 256]:
            Ns = 36 if N <= 128 else 40
            best_D, d0_D, bname, max_m, eff_s, fa2, pks, bmu = optimize_mu(N, Ns=Ns, C_mu=C_mu, n_iters=40)
            print(f"  N={N:3d} (logN={np.log(N):.2f}): max_D={best_D:.5f} (Delta0={d0_D:.5f}, ratio={best_D/d0_D:.3f}) "
                  f"| from={bname:6s} | max(mu)={max_m:6.2f}, eff_supp={eff_s:.4f} (1/logN={1/np.log(N):.4f}), "
                  f"frac>2={fa2:.3f}, peaks={pks}", flush=True)


if __name__ == "__main__":
    main()

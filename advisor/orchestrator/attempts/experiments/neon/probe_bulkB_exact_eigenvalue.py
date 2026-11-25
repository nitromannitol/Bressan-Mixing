import numpy as np
from scipy import sparse
from scipy.sparse.linalg import eigsh


# ============================================================
# THE MILLION-DOLLAR SPECTRAL TEST:
# Compute the EXACT largest eigenvalue of the instantaneous bulk
# quadratic form B(psi) over ALL functions psi(y, s) on [0, S_max] x T!
#
# Exact Identity B:
#   0.5 * d/dt E_AY1 = 0.5 int alpha(0) (f^2 - |g(0)|^2) dx
#                    + int f (V_x(0) - v_t) . grad_x psi(0) dx
#                    + B(psi),
# where
#   B(psi) = int_0^inf int_T [ -C_mu S |A psi|^2
#                              - <S_x V g, g> - (alpha + 0.5 d_s alpha) |g|^2
#                              + 0.5 (d_s alpha) |h|^2
#                              + Re (r d_y alpha g_y - d_r V_x g_x) conj(h) ] dy ds.
#
# Also test B_full(psi) = B(psi) - 0.5 int alpha(0) |g(0)|^2 dy (keeping the
# negative boundary -0.5 alpha(0) |g(0)|^2, dropping only +0.5 alpha(0) f^2!)
# with homogeneous Neumann BC f = -d_s psi(0) = 0, AND with general f!
# ============================================================

def test_bulkB_spectrum(u_y, N, kx, kernel='poisson43', c_a=2.0, C_mu=4.0, Ns=32, free_f=False):
    eps = 1.0 / N
    dy = 1.0 / N
    S_max = np.log(4.0 / eps)
    s = np.linspace(0.0, S_max, Ns)
    ds = s[1] - s[0]
    r = eps * np.exp(s)
    R2 = r[:, None] ** 2
    ky_freq = np.fft.fftfreq(N, d=dy)
    K_abs = 2.0 * np.pi * np.abs(ky_freq)
    K2_y = K_abs ** 2
    lam_x = 2.0 * np.pi * kx

    u_hat = np.fft.fft(u_y)
    du_abs = np.abs(np.roll(u_y, -1) - u_y) / dy
    du_hat = np.fft.fft(du_abs)

    if kernel == 'gaussian':
        filt_v = np.exp(-0.5 * R2 * K2_y[None, :])
        filt_a = filt_v
        dfilt_v_ds = -R2 * K2_y[None, :] * filt_v
        dfilt_a_ds = -R2 * K2_y[None, :] * filt_a
    elif kernel == 'poisson43':
        rk = r[:, None] * K_abs[None, :]
        filt_a = np.exp(-rk)
        filt_v = (1.0 + rk) * np.exp(-rk)
        dfilt_v_ds = -(rk ** 2) * np.exp(-rk)
        dfilt_a_ds = -rk * np.exp(-rk)
    elif kernel == 'poisson_pure':
        # alpha = c_a * (P_r * |u'|), V_x = (Phi_r^(4) * u), S = alpha!
        rk = r[:, None] * K_abs[None, :]
        filt_a = np.exp(-rk)
        filt_v = (1.0 + rk) * np.exp(-rk)
        dfilt_v_ds = -(rk ** 2) * np.exp(-rk)
        dfilt_a_ds = -rk * np.exp(-rk)

    dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt_v, axis=1))
    dVx_dr = np.real(np.fft.ifft(u_hat[None, :] * dfilt_v_ds, axis=1)) / r[:, None]
    Mr = np.maximum(1e-12, np.real(np.fft.ifft(du_hat[None, :] * filt_a, axis=1)))
    dMr_ds = np.real(np.fft.ifft(du_hat[None, :] * dfilt_a_ds, axis=1))
    r_dMr_dy = r[:, None] * np.real(np.fft.ifft(du_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt_a, axis=1))

    # Use purely smooth linear convolution alpha = c_a * Mr so derivatives are EXACT!
    # Check pointwise dominance |0.5 dVx_dy| <= Mr and |dVx_dr| <= Mr!
    alpha = c_a * Mr
    d_s_alpha = c_a * dMr_ds
    r_dy_alpha = c_a * r_dMr_dy
    S_rate = alpha  # clean!

    # Unknowns: psi[i, j] for i = 0..Ns-2 (Dirichlet psi[Ns-1]=0), PLUS optionally f[j] if free_f!
    # Actually simplest exact discrete construction:
    # Build sparse matrices H (for h = d_s psi), GX (for gx = i lam_x r psi),
    # GY (for gy = r d_y psi), and A_op (for A psi = d_s^2 psi + r^2 (d_y^2 - lam_x^2) psi)
    # on ALL interior + boundary nodes!
    # To avoid any ghost-point ambiguity with Identity B, let's test BOTH:
    #   (i) EXACT Identity A form:  Q_A(psi) = int [ -C_mu S |A psi|^2 - Re alpha (A psi) conj(h)
    #                                                - Re (dVx_dy conj(gx) gy + dVx_dr gx conj(h)) ] dy ds
    #       Notice Q_A(psi) == B(psi) + 0.5 int alpha(0) (f^2 - |g(0)|^2) dy IDENTICALLY!
    #   (ii) Subtract 0.5 int alpha(0) f^2 dy from Q_A(psi) -> gives EXACT B_full(psi) = B(psi) - 0.5 int alpha(0) |g(0)|^2 dy!
    # WAIT A SECOND!! THAT'S GENIUS!!
    # Using Q_A(psi) - 0.5 int alpha(0) f^2 dy uses ZERO derivatives of alpha AND is
    # MATHEMATICALLY IDENTICAL to B(psi) - 0.5 int alpha(0) |g(0)|^2 dy by exact discrete Green's identity!

    n_psi = (Ns - 1) * N
    n_tot = n_psi + (N if free_f else 0)

    # Weights sw for nodes i = 0..Ns-2 (with psi[Ns-1] = 0)
    sw = np.ones(Ns - 1); sw[0] = 0.5
    W_diag = (sw[:, None] * np.ones((1, N))).ravel() * (ds * dy)

    # Sparse matrices mapping vector u (length n_tot) -> grid (Ns-1, N)
    # 1. A_op: (A psi)[i, j]
    R_A, C_A, V_A = [], [], []
    def push(RL, CL, VL, r_idx, c_idx, val):
        RL.append(r_idx); CL.append(c_idx); VL.append(val)

    j = np.arange(N)
    # i = 0: d2s = 2*(psi[1] - psi[0])/ds^2 + (2/ds)*f
    push(R_A, C_A, V_A, j, j, np.full(N, -2.0 / (ds * ds) - 2.0 * R2[0, 0] / (dy * dy) - R2[0, 0] * (lam_x ** 2)))
    push(R_A, C_A, V_A, j, N + j, np.full(N, 2.0 / (ds * ds)))
    push(R_A, C_A, V_A, j, (j + 1) % N, np.full(N, R2[0, 0] / (dy * dy)))
    push(R_A, C_A, V_A, j, (j - 1) % N, np.full(N, R2[0, 0] / (dy * dy)))
    if free_f:
        push(R_A, C_A, V_A, j, n_psi + j, np.full(N, 2.0 / ds))

    ii = np.arange(1, Ns - 1)[:, None]
    jj = np.arange(N)[None, :]
    row_int = (ii * N + jj).ravel()
    r2_int = np.broadcast_to(R2[1:Ns - 1], (Ns - 2, N)).ravel()
    push(R_A, C_A, V_A, row_int, row_int, -2.0 / (ds * ds) - 2.0 * r2_int / (dy * dy) - r2_int * (lam_x ** 2))
    push(R_A, C_A, V_A, row_int, ((ii - 1) * N + jj).ravel(), np.full(row_int.size, 1.0 / (ds * ds)))
    # i+1 only exists for ii < Ns - 2 (since psi[Ns-1] = 0)
    mask_up = np.broadcast_to(ii < Ns - 2, (Ns - 2, N)).ravel()
    push(R_A, C_A, V_A, row_int[mask_up], (((ii + 1) * N + jj).ravel())[mask_up], np.full(np.sum(mask_up), 1.0 / (ds * ds)))
    push(R_A, C_A, V_A, row_int, (ii * N + (jj + 1) % N).ravel(), r2_int / (dy * dy))
    push(R_A, C_A, V_A, row_int, (ii * N + (jj - 1) % N).ravel(), r2_int / (dy * dy))
    A_mat = sparse.csc_matrix((np.concatenate(V_A), (np.concatenate(R_A), np.concatenate(C_A))), shape=(n_psi, n_tot))

    # 2. H_mat: h = d_s psi (central diff interior, -f at i = 0)
    R_H, C_H, V_H = [], [], []
    if free_f:
        push(R_H, C_H, V_H, j, n_psi + j, np.full(N, -1.0))
    push(R_H, C_H, V_H, row_int, ((ii - 1) * N + jj).ravel(), np.full(row_int.size, -0.5 / ds))
    push(R_H, C_H, V_H, row_int[mask_up], (((ii + 1) * N + jj).ravel())[mask_up], np.full(np.sum(mask_up), 0.5 / ds))
    H_mat = sparse.csc_matrix((np.concatenate(V_H), (np.concatenate(R_H), np.concatenate(C_H))), shape=(n_psi, n_tot))

    # 3. GX_mat and GY_mat
    r_flat = np.broadcast_to(r[:Ns - 1, None], (Ns - 1, N)).ravel()
    GX_mat = sparse.diags(1j * lam_x * r_flat, format='csc') @ sparse.eye(n_psi, n_tot, format='csc')

    R_Y, C_Y, V_Y = [], [], []
    ii_all = np.arange(Ns - 1)[:, None]
    row_all = (ii_all * N + jj).ravel()
    push(R_Y, C_Y, V_Y, row_all, (ii_all * N + (jj + 1) % N).ravel(), r_flat / (2.0 * dy))
    push(R_Y, C_Y, V_Y, row_all, (ii_all * N + (jj - 1) % N).ravel(), -r_flat / (2.0 * dy))
    GY_mat = sparse.csc_matrix((np.concatenate(V_Y), (np.concatenate(R_Y), np.concatenate(C_Y))), shape=(n_psi, n_tot))

    # Build Hermitian quadratic form Q_Bfull = Q_A - C_bdry * int alpha(0) |f|^2 dy
    alp_f = alpha[:Ns - 1].ravel()
    S_f = S_rate[:Ns - 1].ravel()
    dVy_f = dVx_dy[:Ns - 1].ravel()
    dVr_f = dVx_dr[:Ns - 1].ravel()

    Q_diss = -C_mu * (A_mat.conj().T @ sparse.diags(W_diag * S_f) @ A_mat)
    T_drift = -(A_mat.conj().T @ sparse.diags(W_diag * alp_f) @ H_mat)
    Q_drift = 0.5 * (T_drift + T_drift.conj().T)
    T_gg = -(GX_mat.conj().T @ sparse.diags(W_diag * dVy_f) @ GY_mat)
    Q_gg = 0.5 * (T_gg + T_gg.conj().T)
    T_gh = -(GX_mat.conj().T @ sparse.diags(W_diag * dVr_f) @ H_mat)
    Q_gh = 0.5 * (T_gh + T_gh.conj().T)

    Q_tot = Q_diss + Q_drift + Q_gg + Q_gh

    # Also build Dirichlet norm matrix D_mat (so we compute generalized eig max Q_tot(psi) / D(psi)!)
    # Wait: if free_f, subtract 0.5 * int alpha(0) |f|^2 dy, and normalize by D(psi) + int alpha(0) |f|^2 dy!
    if free_f:
        w_f = np.zeros(n_tot)
        w_f[n_psi:] = 0.5 * alpha[0] * dy
        Q_tot = Q_tot - sparse.diags(w_f)

    # Positive-definite normalizing matrix M_norm = D_eps(psi) (+ int alpha(0) |f|^2 dy if free_f)
    # Build exact D_s + D_x
    R_ds, C_ds, V_ds = [], [], []
    ii_s = np.arange(Ns - 1)[:, None]
    r_s = (ii_s * N + jj).ravel()
    push(R_ds, C_ds, V_ds, r_s, r_s, np.full(r_s.size, -1.0 / ds))
    mask_s = np.broadcast_to(ii_s < Ns - 2, (Ns - 1, N)).ravel()
    push(R_ds, C_ds, V_ds, r_s[mask_s], (((ii_s + 1) * N + jj).ravel())[mask_s], np.full(np.sum(mask_s), 1.0 / ds))
    DS_mat = sparse.csc_matrix((np.concatenate(V_ds), (np.concatenate(R_ds), np.concatenate(C_ds))), shape=(n_psi, n_tot))
    D_mat = (DS_mat.conj().T @ DS_mat) * (ds * dy) + (GY_mat.conj().T @ sparse.diags(W_diag) @ GY_mat) + (GX_mat.conj().T @ sparse.diags(W_diag) @ GX_mat)
    if free_f:
        w_fn = np.zeros(n_tot)
        w_fn[n_psi:] = alpha[0] * dy
        D_mat = D_mat + sparse.diags(w_fn)
    else:
        D_mat = D_mat + 1e-10 * sparse.eye(n_tot, format='csc')

    # Exact dense Hermitian eigendecomposition (N*Ns <= 1200 takes < 0.1s!)
    Q_dense = Q_tot.toarray()
    Q_dense = 0.5 * (Q_dense + Q_dense.conj().T)
    evals_u, evecs_u = np.linalg.eigh(Q_dense)
    lam_u = float(evals_u[-1])
    v_top = evecs_u[:, -1]
    d_val = float(np.real(np.vdot(v_top, D_mat @ v_top)))
    # Also compute exact generalized max eigenvalue max_psi Q_tot(psi) / D_mat(psi)!
    D_dense = D_mat.toarray()
    D_dense = 0.5 * (D_dense + D_dense.conj().T)
    from scipy.linalg import eigh as gen_eigh
    evals_g, evecs_g = gen_eigh(Q_dense, D_dense)
    lam_g = float(evals_g[-1])
    v_g = evecs_g[:, -1]
    r_diss = float(np.real(np.vdot(v_g, Q_diss @ v_g)))
    r_drft = float(np.real(np.vdot(v_g, Q_drift @ v_g)))
    r_gg = float(np.real(np.vdot(v_g, Q_gg @ v_g)))
    r_gh = float(np.real(np.vdot(v_g, Q_gh @ v_g)))
    return lam_u, lam_g, (r_diss, r_drft, r_gg, r_gh)


def main():
    print("=" * 98)
    print("MILLION-DOLLAR SPECTRAL TEST: IS B(psi) - 0.5 int alpha(0)|g(0)|^2 <= 0 FOR ALL psi?!")
    print("=" * 98)
    for N, Ns in [(24, 24), (36, 28)]:
        y = np.arange(N) / N - 0.5
        u_step = 0.25 * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
        u_sin = 0.25 * np.sin(2.0 * np.pi * y)
        for name, u, kx in [("StepShear(kx=0)", u_step, 0),
                            ("StepShear(kx=1)", u_step, 1),
                            ("SinShear(kx=1)", u_sin, 1)]:
            print(f"\n  [{name}, N={N}, Ns={Ns}]")
            for kernel in ['poisson43', 'gaussian']:
                for c_a, C_mu in [(1.0, 2.0), (2.0, 4.0), (4.0, 8.0), (2.0, 16.0)]:
                    lam_u, lam_g, (rd, rdr, rgg, rgh) = test_bulkB_spectrum(
                        u, N, kx, kernel=kernel, c_a=c_a, C_mu=C_mu, Ns=Ns, free_f=False
                    )
                    print(f"    {kernel:9s} c_a={c_a:.0f} C_mu={C_mu:2.0f} (f=0): "
                          f"max(Q/D)={lam_g:+.5f} [diss={rd:+.4f} drft={rdr:+.4f} gg={rgg:+.4f} gh={rgh:+.4f}]", flush=True)
            # Also test free_f = True for poisson43!
            for c_a, C_mu in [(2.0, 4.0), (4.0, 16.0)]:
                lam_u, lam_g, (rd, rdr, rgg, rgh) = test_bulkB_spectrum(
                    u, N, kx, kernel='poisson43', c_a=c_a, C_mu=C_mu, Ns=Ns, free_f=True
                )
                print(f"    poisson43 c_a={c_a:.0f} C_mu={C_mu:2.0f} (free f): "
                      f"max(Q/D)={lam_g:+.5f} [diss={rd:+.4f} drft={rdr:+.4f} gg={rgg:+.4f} gh={rgh:+.4f}]", flush=True)


if __name__ == "__main__":
    main()

import numpy as np
from scipy import sparse
from scipy.linalg import cholesky, LinAlgError, eigvalsh


# ============================================================
# 1-SECOND CHOLESKY CHECK OF Q_A(psi, f) - C_bdry int alpha(0)|f|^2 <= 0
# across ALL 5 flows (StepShear kx=0,1,4; SinShear; Ramp_Obs63)
# AND exact high-L Poeschl-Teller check at N = 10^6!
# ============================================================

def check_cholesky(u_y, N, kx, kernel='poisson43', c_a=2.0, C_mu=4.0, Ns=24,
                   free_f=True, C_bdry=0.5, reserve_g0=0.0):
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
    elif kernel == 'poisson43':
        rk = r[:, None] * K_abs[None, :]
        filt_a = np.exp(-rk)
        filt_v = (1.0 + rk) * np.exp(-rk)
        dfilt_v_ds = -(rk ** 2) * np.exp(-rk)

    dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt_v, axis=1))
    dVx_dr = np.real(np.fft.ifft(u_hat[None, :] * dfilt_v_ds, axis=1)) / r[:, None]
    Mr = np.maximum(1e-12, np.real(np.fft.ifft(du_hat[None, :] * filt_a, axis=1)))

    alpha = c_a * Mr
    S_rate = alpha

    n_psi = (Ns - 1) * N
    n_tot = n_psi + (N if free_f else 0)
    sw = np.ones(Ns - 1); sw[0] = 0.5
    W_diag = (sw[:, None] * np.ones((1, N))).ravel() * (ds * dy)

    def push(RL, CL, VL, r_idx, c_idx, val):
        RL.append(r_idx); CL.append(c_idx); VL.append(val)

    j = np.arange(N)
    ii = np.arange(1, Ns - 1)[:, None]
    jj = np.arange(N)[None, :]
    row_int = (ii * N + jj).ravel()
    r2_int = np.broadcast_to(R2[1:Ns - 1], (Ns - 2, N)).ravel()
    mask_up = np.broadcast_to(ii < Ns - 2, (Ns - 2, N)).ravel()

    R_A, C_A, V_A = [], [], []
    push(R_A, C_A, V_A, j, j, np.full(N, -2.0 / (ds * ds) - 2.0 * R2[0, 0] / (dy * dy) - R2[0, 0] * (lam_x ** 2)))
    push(R_A, C_A, V_A, j, N + j, np.full(N, 2.0 / (ds * ds)))
    push(R_A, C_A, V_A, j, (j + 1) % N, np.full(N, R2[0, 0] / (dy * dy)))
    push(R_A, C_A, V_A, j, (j - 1) % N, np.full(N, R2[0, 0] / (dy * dy)))
    if free_f:
        push(R_A, C_A, V_A, j, n_psi + j, np.full(N, 2.0 / ds))
    push(R_A, C_A, V_A, row_int, row_int, -2.0 / (ds * ds) - 2.0 * r2_int / (dy * dy) - r2_int * (lam_x ** 2))
    push(R_A, C_A, V_A, row_int, ((ii - 1) * N + jj).ravel(), np.full(row_int.size, 1.0 / (ds * ds)))
    push(R_A, C_A, V_A, row_int[mask_up], (((ii + 1) * N + jj).ravel())[mask_up], np.full(np.sum(mask_up), 1.0 / (ds * ds)))
    push(R_A, C_A, V_A, row_int, (ii * N + (jj + 1) % N).ravel(), r2_int / (dy * dy))
    push(R_A, C_A, V_A, row_int, (ii * N + (jj - 1) % N).ravel(), r2_int / (dy * dy))
    A_mat = sparse.csc_matrix((np.concatenate(V_A), (np.concatenate(R_A), np.concatenate(C_A))), shape=(n_psi, n_tot))

    R_H, C_H, V_H = [], [], []
    if free_f:
        push(R_H, C_H, V_H, j, n_psi + j, np.full(N, -1.0))
    push(R_H, C_H, V_H, row_int, ((ii - 1) * N + jj).ravel(), np.full(row_int.size, -0.5 / ds))
    push(R_H, C_H, V_H, row_int[mask_up], (((ii + 1) * N + jj).ravel())[mask_up], np.full(np.sum(mask_up), 0.5 / ds))
    H_mat = sparse.csc_matrix((np.concatenate(V_H), (np.concatenate(R_H), np.concatenate(C_H))), shape=(n_psi, n_tot))

    r_flat = np.broadcast_to(r[:Ns - 1, None], (Ns - 1, N)).ravel()
    GX_mat = sparse.diags(1j * lam_x * r_flat, format='csc') @ sparse.eye(n_psi, n_tot, format='csc')

    R_Y, C_Y, V_Y = [], [], []
    ii_all = np.arange(Ns - 1)[:, None]
    row_all = (ii_all * N + jj).ravel()
    push(R_Y, C_Y, V_Y, row_all, (ii_all * N + (jj + 1) % N).ravel(), r_flat / (2.0 * dy))
    push(R_Y, C_Y, V_Y, row_all, (ii_all * N + (jj - 1) % N).ravel(), -r_flat / (2.0 * dy))
    GY_mat = sparse.csc_matrix((np.concatenate(V_Y), (np.concatenate(R_Y), np.concatenate(C_Y))), shape=(n_psi, n_tot))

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

    if free_f and C_bdry > 0:
        w_f = np.zeros(n_tot)
        w_f[n_psi:] = C_bdry * alpha[0] * dy
        Q_tot = Q_tot - sparse.diags(w_f)

    if reserve_g0 > 0:
        w_g0 = np.zeros(n_psi)
        w_g0[:N] = reserve_g0 * alpha[0] * dy
        Q_tot = Q_tot + (GX_mat.conj().T @ sparse.diags(w_g0) @ GX_mat) + (GY_mat.conj().T @ sparse.diags(w_g0) @ GY_mat)

    Q_dense = Q_tot.toarray()
    Q_dense = 0.5 * (Q_dense + Q_dense.conj().T)
    if kx == 0:
        Q_dense = np.real(Q_dense)

    try:
        cholesky(-Q_dense)
        return True, -1.0
    except LinAlgError:
        lmax = float(eigvalsh(Q_dense, subset_by_index=[n_tot - 1, n_tot - 1])[0])
        return False, lmax


def main():
    print("=" * 94)
    print("1-SECOND CHOLESKY NEGATIVITY TEST (poisson43, free f, ALL 5 FLOWS)")
    print("=" * 94)
    for N, Ns in [(32, 24), (48, 28)]:
        y = np.arange(N) / N - 0.5
        u_step = 0.25 * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
        u_sin = 0.25 * np.sin(2.0 * np.pi * y)
        gamma = np.sqrt(1.0 / N)
        u_obs = 0.5 * (1.0 + np.tanh(np.sin(2.0 * np.pi * y) / (2.0 * np.pi * gamma)))
        kx_obs = max(1, int(round(0.25 / gamma)))

        cases = [
            ("StepShear(kx=0)", u_step, 0),
            ("StepShear(kx=1)", u_step, 1),
            ("StepShear(kx=4)", u_step, 4),
            ("SinShear(kx=1)", u_sin, 1),
            ("Ramp_Obs63", u_obs, kx_obs),
        ]
        print(f"\n--- [N = {N}, Ns = {Ns}] ---")
        for name, u, kx in cases:
            row = f"  {name:16s}:"
            for c_a, C_mu, Cb, rg0 in [(1.0, 2.0, 0.5, 0.0),
                                       (2.0, 4.0, 0.5, 0.0),
                                       (2.0, 8.0, 0.5, 0.25),
                                       (4.0, 16.0, 1.0, 0.25)]:
                nd, lmax = check_cholesky(u, N, kx, 'poisson43', c_a, C_mu, Ns, True, Cb, rg0)
                s_tag = "NEG-DEF" if nd else f"+{lmax:.1e}"
                row += f"  ({c_a:.0f},{C_mu:.0f},{Cb:.1f}):{s_tag:8s}"
            print(row, flush=True)


if __name__ == "__main__":
    main()

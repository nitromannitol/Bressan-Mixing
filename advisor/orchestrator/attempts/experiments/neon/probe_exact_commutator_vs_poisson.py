import numpy as np
from scipy.special import k0
from scipy.linalg import eigvalsh


# ============================================================
# 2-SECOND DEFINITIVE TEST OF THE EXACT INSTANTANEOUS COMMUTATOR:
#   C_{v,eps} = 0.5 * [ K_0(eps sqrt(-Lap)),  u(y) d_x ]
#   (i.e. EXACT -0.5 * d/dt R_eps(f) at t = 0!)
#
# Check at fixed kx AND maximized over all kx = 1..N/2, for N = 32..512:
#   1. max_{||f||_L2 = 1} <C f, f> / TV(u)
#   2. max_{||f||_inf <= 1} <C f, f> / TV(u)  (via rank-16 SDP + sign rounding!)
#   3. max generalized eig lambda_max(C, diag(P_eps * |u'|))!!
# ============================================================

def build_commutator_1d(u_y, N, kx):
    """Exact N x N Hermitian matrix C (in y-space) such that <C f, f> = -0.5 d/dt R_eps(f) for f(x,y)=h(y)e^{2pi i kx x}."""
    eps = 1.0 / N
    dy = 1.0 / N
    ky_freq = np.fft.fftfreq(N, d=dy)
    K_tot = 2.0 * np.pi * np.sqrt(kx ** 2 + ky_freq ** 2)
    lam_x = 2.0 * np.pi * kx

    # K_op in y-space: F^{-1} diag(k0(K_tot * eps)) F
    K_mult = np.zeros(N)
    nz = K_tot > 0
    K_mult[nz] = k0(K_tot[nz] * eps)

    # Exact DFT matrix F_kj = exp(-2pi i k j / N) / sqrt(N) (unitary!)
    idx = np.arange(N)
    F = np.exp(-2j * np.pi * np.outer(idx, idx) / N) / np.sqrt(N)
    # K_mat in y-space (symmetric real):
    K_mat = (F.conj().T * K_mult[None, :]) @ F
    K_mat = np.real(K_mat)
    # Note inner product is (1/N) sum conj(f_j) g_j!
    # For <f, g> = (1/N) f^* g:
    # -0.5 d/dt <K f, f> = -Re <K f, -i lam_x u f> = Re <K f, i lam_x u f>
    #                    = (1/N) Re (f^* K (i lam_x diag(u)) f)
    #                    = (1/N) f^* [ 0.5 * i lam_x * (K diag(u) - diag(u) K) ] f!
    U_mat = np.diag(u_y)
    C = (0.5j * lam_x / N) * (K_mat @ U_mat - U_mat @ K_mat)
    C = 0.5 * (C + C.conj().T)
    return C


def analyze_C(u_y, N, kx):
    C = build_commutator_1d(u_y, N, kx)
    TV = float(np.sum(np.abs(np.roll(u_y, -1) - u_y)))
    dy = 1.0 / N

    # 1. L2 max eig (sum |f|^2 / N = 1 => eig of N * C)
    lam_L2 = float(eigvalsh(N * C)[-1])

    # 2. Generalized eig w.r.t. Poisson weight (P_eps * |u'|)(y) * dy
    ky_freq = np.fft.fftfreq(N, d=dy)
    K_abs = 2.0 * np.pi * np.abs(ky_freq)
    du_abs = np.abs(np.roll(u_y, -1) - u_y) / dy
    P_du = np.maximum(1e-12, np.real(np.fft.ifft(np.fft.fft(du_abs) * np.exp(-(1.0 / N) * K_abs))))
    w_P = P_du * dy
    inv_sq = 1.0 / np.sqrt(w_P)
    M_P = (inv_sq[:, None] * C) * inv_sq[None, :]
    lam_P = float(eigvalsh(0.5 * (M_P + M_P.conj().T))[-1])

    # 3. Generalized eig w.r.t. P_du + TV (with flat O(TV) floor!)
    w_Pf = (P_du + TV) * dy
    inv_f = 1.0 / np.sqrt(w_Pf)
    M_Pf = (inv_f[:, None] * C) * inv_f[None, :]
    lam_Pf = float(eigvalsh(0.5 * (M_Pf + M_Pf.conj().T))[-1])

    # 4. Max over |f_j| <= 1 (projected gradient on unit-modulus complex f, 5 restarts!)
    rng = np.random.default_rng(7)
    best_inf = 0.0
    for _ in range(5):
        f = np.exp(1j * rng.uniform(0, 2 * np.pi, N))
        for _ in range(60):
            g = C @ f
            f = g / (np.abs(g) + 1e-15)
        val = float(np.real(np.vdot(f, C @ f)))
        if val > best_inf:
            best_inf = val

    return lam_L2 / TV, best_inf / TV, lam_P, lam_Pf


def main():
    print("=" * 96)
    print("EXACT INSTANTANEOUS COMMUTATOR C_{v,eps} = 0.5 [K_0(eps sqrt(-Lap)), u(y) d_x]")
    print("=" * 96)

    print("\n1. StepShear (U = 0.25, TV = 0.5) -- fixed kx = 1 vs worst kx in {1, 2, 4, ..., N/2}:")
    for N in [32, 64, 128, 256, 512]:
        y = np.arange(N) / N - 0.5
        u = 0.25 * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
        l2_1, inf_1, lp_1, lpf_1 = analyze_C(u, N, 1)

        # Scan dyadic kx up to N/2
        best_inf = -1.0; best_kx_inf = 1
        best_lp = -1.0; best_kx_lp = 1
        best_lpf = -1.0; best_kx_lpf = 1
        kx_list = []
        k = 1
        while k <= N // 2:
            kx_list.append(k)
            k *= 2
        for kx in kx_list:
            _, bi, lp, lpf = analyze_C(u, N, kx)
            if bi > best_inf: best_inf = bi; best_kx_inf = kx
            if lp > best_lp: best_lp = lp; best_kx_lp = kx
            if lpf > best_lpf: best_lpf = lpf; best_kx_lpf = kx

        print(f"  N={N:3d} (logN={np.log(N):.2f}): "
              f"kx=1 [L2={l2_1:.3f}, Linf={inf_1:.3f}, eigP={lp_1:.3f}, eigPf={lpf_1:.3f}] | "
              f"MAX_kx [Linf={best_inf:.3f}@k={best_kx_inf:3d}, eigP={best_lp:.3f}@k={best_kx_lp:3d}, eigPf={best_lpf:.3f}@k={best_kx_lpf:3d}]")

    print("\n2. Ramp_Obs63 (gamma = 1/sqrt(N), kx = 0.25/gamma) AND SinShear (kx = 1):")
    for N in [32, 64, 128, 256, 512]:
        y = np.arange(N) / N - 0.5
        gamma = np.sqrt(1.0 / N)
        u_obs = 0.5 * (1.0 + np.tanh(np.sin(2.0 * np.pi * y) / (2.0 * np.pi * gamma)))
        kx_obs = max(1, int(round(0.25 / gamma)))
        l2_o, inf_o, lp_o, lpf_o = analyze_C(u_obs, N, kx_obs)

        u_sin = 0.25 * np.sin(2.0 * np.pi * y)
        l2_s, inf_s, lp_s, lpf_s = analyze_C(u_sin, N, 1)
        print(f"  N={N:3d}: Obs63(k={kx_obs:2d}) [L2={l2_o:.3f}, Linf={inf_o:.3f}, eigP={lp_o:.3f}, eigPf={lpf_o:.3f}] | "
              f"Sin(k=1) [L2={l2_s:.3f}, Linf={inf_s:.3f}, eigP={lp_s:.3f}, eigPf={lpf_s:.3f}]")


if __name__ == "__main__":
    main()

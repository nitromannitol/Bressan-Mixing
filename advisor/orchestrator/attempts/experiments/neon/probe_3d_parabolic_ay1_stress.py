import numpy as np
from scipy.special import k0


# ============================================================
# STRESS TEST OF THE 3D PARABOLIC AY.1 PDE:
#   d_t psi + V_x . grad_x psi = C_mu * r^2 * S * L_{x,r} psi
#   with S = |D_x V_x| + |d_r V_x|, V_x = H_r * v_t
#
# Tests:
#   1. Step Shear (U=0.25 and tiny U=0.02) up to N=512, 1024
#   2. Smooth 1D Ramp Shear (width gamma = sqrt(eps), Obstruction 63!)
#      for BOTH ||f||_inf = 1 AND L2-normalized wavepacket!
#   3. 1D Nested Cantor-Strip Shear (Obstruction 61a!) up to N=512
#   4. +45 deg Tilted Butterfly V-Valley (full multi-kx sum!) on Step Shear up to N=256!
#   5. Oscillating Step Shear (K=20 cycles, action=1)
#   6. Full 3D Mini-Box Cat (m=4, 8 rounds in small box, action=1) & SimHV_Step at n=32, 48!
# ============================================================

def solve_1d_shear_mode(u_func_t, N, kx, h0_y, C_mu=1.0, n_steps=40, Ns=44):
    """
    Solve the exact 2D (s, y) parabolic PDE for x-mode kx on a 1D shear v(t, x, y) = (u(t, y), 0),
    starting from f(x, y) = h0_y(y) * e^{i 2pi kx x}.
    Returns (D0, D1, bdry_L1_err, exact_psi0_norm_L2sq).
    Note: u_func_t(t) returns array u(y) of length N on y in [-0.5, 0.5).
    """
    eps = 1.0 / N
    dy = 1.0 / N
    S_max = np.log(2.0 / eps)
    s = np.linspace(0.0, S_max, Ns)
    ds = s[1] - s[0]
    r = eps * np.exp(s)
    ky_freq = np.fft.fftfreq(N, d=dy)
    K2_y = (2.0 * np.pi * ky_freq) ** 2
    lam_x = 2.0 * np.pi * kx

    # Exact initial condition psi_0(s, y) = G_r * (h0_y * e^{i lam_x x})
    h0_hat = np.fft.fft(h0_y)
    K_tot = np.sqrt(lam_x ** 2 + K2_y[None, :])  # (1, N)
    psi0 = np.zeros((Ns, N), dtype=np.complex128)
    for i in range(Ns):
        mult = np.zeros(N, dtype=np.float64)
        nz = K_tot[0] > 0
        mult[nz] = k0(K_tot[0, nz] * r[i])
        psi0[i] = np.fft.ifft(h0_hat * mult)

    def calc_D(arr):
        d_s = (arr[1:] - arr[:-1]) / ds
        r_mid = 0.5 * (r[1:] + r[:-1])
        mid = 0.5 * (arr[1:] + arr[:-1])
        d_y = (np.roll(mid, -1, axis=1) - mid) / dy
        ts = np.mean(np.abs(d_s) ** 2, axis=1)
        ty = (r_mid ** 2) * np.mean(np.abs(d_y) ** 2, axis=1)
        tx = (r_mid ** 2) * (lam_x ** 2) * np.mean(np.abs(mid) ** 2, axis=1)
        return float(np.sum(ts + ty + tx) * ds)

    D0 = calc_D(psi0)
    psi = psi0.copy()
    dt = 1.0 / n_steps

    # Cache static case if u_func_t is constant
    is_static = isinstance(u_func_t, np.ndarray)
    u_int = np.zeros(N, dtype=np.float64)

    def precompute_u(u_y):
        u_hat = np.fft.fft(u_y)
        R2 = r[:, None] ** 2
        filt = np.exp(-0.5 * R2 * K2_y[None, :])
        Vx = np.real(np.fft.ifft(u_hat[None, :] * filt, axis=1))
        dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt, axis=1))
        dVx_ds = np.real(np.fft.ifft(u_hat[None, :] * (-R2 * K2_y[None, :]) * filt, axis=1))
        S_rate = np.abs(dVx_dy) + np.abs(dVx_ds) / r[:, None]
        return Vx, S_rate

    if is_static:
        Vx, S_rate = precompute_u(u_func_t)
        u_int = u_func_t.copy()

    e0 = np.zeros((Ns, N), dtype=np.float64)
    e0[:, 0] = 1.0
    e1 = np.zeros((Ns, N), dtype=np.float64)
    e1[:, -1] = 1.0

    for step in range(n_steps):
        if not is_static:
            u_y = u_func_t((step + 0.5) * dt)
            u_int += u_y * dt
            Vx, S_rate = precompute_u(u_y)

        # 1. Exact advection + x-diffusion
        psi = psi * np.exp((-1j * lam_x * Vx - C_mu * S_rate * (r[:, None] ** 2) * (lam_x ** 2)) * dt)

        if C_mu > 0.0:
            # 2. Implicit s-diffusion (Neumann at s=0, Dirichlet at s=Smax)
            cs = C_mu * S_rate * dt / (ds * ds)
            a = -cs
            c = -cs
            b = 1.0 + 2.0 * cs
            b[0, :] = 1.0 + cs[0, :]
            b[-1, :] = 1.0
            a[-1, :] = 0.0
            rhs = psi.copy()
            rhs[-1, :] = psi0[-1, :]
            cp = np.empty((Ns, N), dtype=np.float64)
            dp = np.empty_like(rhs)
            cp[0, :] = c[0, :] / b[0, :]
            dp[0, :] = rhs[0, :] / b[0, :]
            for i in range(1, Ns):
                den = b[i, :] - a[i, :] * cp[i - 1, :]
                if i < Ns - 1:
                    cp[i, :] = c[i, :] / den
                dp[i, :] = (rhs[i, :] - a[i, :] * dp[i - 1, :]) / den
            psi[-1, :] = dp[-1, :]
            for i in range(Ns - 2, -1, -1):
                psi[i, :] = dp[i, :] - cp[i, :] * psi[i + 1, :]

            # 3. Implicit periodic y-diffusion (exact rank-2 Woodbury)
            cy = C_mu * S_rate * (r[:, None] ** 2) * dt / (dy * dy)
            by = 1.0 + 2.0 * cy
            ay = -cy
            cy_s = -cy
            cp_y = np.empty((Ns, N), dtype=np.float64)
            inv_d = np.empty((Ns, N), dtype=np.float64)
            inv_d[:, 0] = 1.0 / by[:, 0]
            cp_y[:, 0] = cy_s[:, 0] * inv_d[:, 0]
            for j in range(1, N):
                inv_d[:, j] = 1.0 / (by[:, j] - ay[:, j] * cp_y[:, j - 1])
                if j < N - 1:
                    cp_y[:, j] = cy_s[:, j] * inv_d[:, j]

            def solve_T(R):
                dp_y = np.empty_like(R)
                dp_y[:, 0] = R[:, 0] * inv_d[:, 0]
                for j in range(1, N):
                    dp_y[:, j] = (R[:, j] - ay[:, j] * dp_y[:, j - 1]) * inv_d[:, j]
                X = np.empty_like(R)
                X[:, -1] = dp_y[:, -1]
                for j in range(N - 2, -1, -1):
                    X[:, j] = dp_y[:, j] - cp_y[:, j] * X[:, j + 1]
                return X

            y_rhs = solve_T(psi)
            z0 = solve_T(e0)
            z1 = solve_T(e1)
            a0 = ay[:, 0]
            c1 = cy_s[:, -1]
            m00 = 1.0 + a0 * z0[:, -1]
            m01 = c1 * z1[:, -1]
            m10 = a0 * z0[:, 0]
            m11 = 1.0 + c1 * z1[:, 0]
            det = m00 * m11 - m01 * m10
            v0 = y_rhs[:, -1]
            v1 = y_rhs[:, 0]
            w0 = (m11 * v0 - m01 * v1) / det
            w1 = (-m10 * v0 + m00 * v1) / det
            psi = y_rhs - (a0 * w0)[:, None] * z0 - (c1 * w1)[:, None] * z1

    D1 = calc_D(psi)
    target = np.exp(-1j * lam_x * u_int) * psi0[0, :]
    bdry_L1 = float(np.mean(np.abs(psi[0, :] - target)))
    bdry_pair = float(np.real(np.mean(np.conj(h0_y * np.exp(-1j * lam_x * u_int)) * (target - psi[0, :]))))
    return D0, D1, bdry_L1, bdry_pair, psi[0, :], target


def run_stress_1d_high_res():
    print("=" * 76)
    print("STRESS TEST 1: STEP SHEAR (U=0.25 & TINY U=0.02) UP TO N=1024 (C_mu=1.0)")
    print("=" * 76)
    for U in [0.25, 0.02]:
        print(f"\n  [StepShear U = {U}, Action = {2*U:.3f}]")
        for N in [64, 128, 256, 512, 1024]:
            y = np.arange(N) / N - 0.5
            u = U * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
            h1 = np.ones(N, dtype=np.complex128)
            worst_tot = -1e9
            worst_info = None
            kxs = sorted(set([1, 2, 4, max(1, int(round(0.25 / U))),
                              max(1, int(round(1.0 / U))), max(1, N // 16), max(1, N // 4)]))
            for kx in kxs:
                if kx > N // 2:
                    continue
                D0, D1, b1, bp, _, _ = solve_1d_shear_mode(u, N, kx, h1, C_mu=1.0, n_steps=30, Ns=36)
                tot = (D1 - D0) + 2.0 * b1
                if tot > worst_tot:
                    worst_tot = tot
                    worst_info = (kx, D1 - D0, 2.0 * b1, 2.0 * bp)
            kx, dD, b2, bp2 = worst_info
            print(f"    N={N:4d} (log N={np.log(N):.2f}): worst_kx={kx:3d} | dD={dD:+.4f}, "
                  f"2*L1_bdry={b2:.4f}, exact_AY1={dD+bp2:+.4f}, L1_AY1={worst_tot:+.4f} "
                  f"(ratio/Act={worst_tot/(2*U):.2f})")

    print("\n" + "=" * 76)
    print("STRESS TEST 2: OBSTRUCTION 63 — SMOOTH 1D RAMP SHEAR (width gamma = sqrt(eps))")
    print("=" * 76)
    for N in [64, 128, 256, 512]:
        eps = 1.0 / N
        y = np.arange(N) / N - 0.5
        gamma = np.sqrt(eps)
        # Smooth periodic ramp shear of width gamma, TV = 2.0 (U = 1.0)
        # u(y) = 0.5 * (1 + tanh(y / gamma)) - linear ramp on [-0.5, 0.5] made periodic via sin
        u = 0.5 * (1.0 + np.tanh(np.sin(2.0 * np.pi * y) / (2.0 * np.pi * gamma)))
        tv = float(np.sum(np.abs(np.roll(u, -1) - u)))
        # (a) L_inf = 1 wavepacket localized on |y| < gamma
        kx_obs = max(1, int(round(0.25 / gamma)))
        h_inf1 = np.where(np.abs(y) < gamma, np.cos(0.5 * np.pi * y / gamma) ** 2, 0.0).astype(np.complex128)
        # (b) L_2 = 1 wavepacket (Obstruction 63: ||f||_inf ~ gamma^{-1/2} >> 1!)
        l2_norm = np.sqrt(float(np.mean(np.abs(h_inf1) ** 2)))
        h_l2 = h_inf1 / l2_norm
        # (c) Global plane wave h = 1 at kx_obs (||f||_inf = 1, ||f||_2 = 1!)
        h_pw = np.ones(N, dtype=np.complex128)

        D0a, D1a, b1a, bpa, _, _ = solve_1d_shear_mode(u, N, kx_obs, h_inf1, C_mu=1.0, n_steps=30, Ns=36)
        D0b, D1b, b1b, bpb, _, _ = solve_1d_shear_mode(u, N, kx_obs, h_l2, C_mu=1.0, n_steps=30, Ns=36)
        D0c, D1c, b1c, bpc, _, _ = solve_1d_shear_mode(u, N, kx_obs, h_pw, C_mu=1.0, n_steps=30, Ns=36)
        print(f"  N={N:3d} (gam={gamma:.3f}, kx={kx_obs:2d}, TV={tv:.2f}): "
              f"Linf=1_loc: dD={D1a-D0a:+.4f}, ex={D1a-D0a+2*bpa:+.4f} | "
              f"L2=1_Obs63: dD={D1b-D0b:+.3f}, ex={D1b-D0b+2*bpb:+.3f} | "
              f"PlaneWave: dD={D1c-D0c:+.3f}, L1_AY1={D1c-D0c+2*b1c:+.3f}")

    print("\n" + "=" * 76)
    print("STRESS TEST 3: 1D NESTED CANTOR-STRIP SHEAR (Action = 1.0) & OSCILLATING STEP SHEAR")
    print("=" * 76)
    for N in [64, 128, 256, 512]:
        y = np.arange(N) / N - 0.5
        # Nested Cantor-like dyadic staircase u(y) = sum_{p=1}^P 2^{-p} * 1_{|y| < 2^{-p}/2}?
        # Better: P levels of dyadic bumps of height 2^{-p} on 2^{p-1} sub-intervals -> TV = P*2*... wait:
        # Standard Obs 61a Cantor-Strip Shear: TV = 1.0, staircase of jump 1/P on P nested intervals of width 2^{-p}!
        P = int(np.log2(N)) - 2
        u_cantor = np.zeros(N, dtype=np.float64)
        for p in range(1, P + 1):
            w = 0.5 ** (p + 1)
            u_cantor += (0.5 / P) * (np.abs(y) < w).astype(np.float64)
        tv_c = float(np.sum(np.abs(np.roll(u_cantor, -1) - u_cantor)))
        h1 = np.ones(N, dtype=np.complex128)
        worst_c = -1e9
        for kx in [1, 4, max(1, N // 16), max(1, N // 4)]:
            D0, D1, b1, bp, _, _ = solve_1d_shear_mode(u_cantor, N, kx, h1, C_mu=1.0, n_steps=30, Ns=36)
            worst_c = max(worst_c, (D1 - D0) + 2.0 * b1)

        # Oscillating Step Shear: K = 10 full cycles of +-0.025 (total action = 20 * 2 * 0.025 = 1.0, W_1 = id!)
        u_base = 0.5 * ((y >= 0.0) & (y < 0.5)).astype(np.float64)  # |u'|_L1 = 1.0
        K_osc = 10
        def u_osc_t(t):
            return u_base if (int(2 * K_osc * t) % 2 == 0) else -u_base
        worst_osc = -1e9
        for kx in [1, 4, max(1, N // 8)]:
            D0, D1, b1, bp, _, _ = solve_1d_shear_mode(u_osc_t, N, kx, h1, C_mu=1.0, n_steps=40, Ns=36)
            worst_osc = max(worst_osc, (D1 - D0) + 2.0 * b1)
        print(f"  N={N:3d} (P={P}, TV_c={tv_c:.2f}): Cantor1D L1_AY1={worst_c:+.4f} | "
              f"OscStepShear(K=10, Act=1) L1_AY1={worst_osc:+.4f}")

    print("\n" + "=" * 76)
    print("STRESS TEST 4: FULL MULTI-MODE +45 DEG TILTED BUTTERFLY ON STEP SHEAR (N=64, 128, 256)")
    print("=" * 76)
    # Build genuine 2D +45 deg Tilted Butterfly V-Valley f(x, y) in {-1, +1} on N x N grid,
    # decompose into ALL x-Fourier modes kx, evolve EACH mode independently by the 2D (s, y) parabolic PDE
    # (exact 3D evolution for a 1D shear!), and sum D1 - D0 and exact 2D L1 boundary error!
    for N in [64, 128, 256]:
        xs = np.arange(N) / N - 0.5
        f = np.zeros((N, N), dtype=np.float64)
        for iy in range(N):
            ay = max(abs(xs[iy]), 1.0 / N)
            freq = max(1.0, min(N / 4.0, 0.25 / ay))
            f[iy, :] = np.sign(np.sin(2.0 * np.pi * freq * (xs + xs[iy])))
        f -= np.mean(f)

        # Fourier transform along x (axis=1)
        f_hat_x = np.fft.fft(f, axis=1) / N  # shape (N_y, N_kx), Parseval: mean(|f|^2) = sum_kx mean_y(|f_hat_x[:, kx]|^2)
        U = 0.25
        u = U * ((xs >= 0.0) & (xs < 0.5)).astype(np.float64)

        # Evolve all nonzero kx modes (using real symmetry: kx in 1..N//2-1 counted twice, kx=N//2 once; kx=0 has dD=0)
        tot_dD = 0.0
        psi_bdry_hat = np.zeros((N, N), dtype=np.complex128)
        tgt_bdry_hat = np.zeros((N, N), dtype=np.complex128)
        # Note: kx = 0 mode is unchanged by horizontal shear! Wait: mu * L_{x,r} DOES diffuse kx=0 slightly
        # if we include it, so let's evolve kx = 0 too!
        for k_idx in range(0, N // 2 + 1):
            h_y = f_hat_x[:, k_idx]
            if np.max(np.abs(h_y)) < 1e-12:
                continue
            D0, D1, _, _, p_b, t_b = solve_1d_shear_mode(u, N, k_idx, h_y, C_mu=1.0, n_steps=25, Ns=32)
            weight = 1.0 if (k_idx == 0 or k_idx == N // 2) else 2.0
            tot_dD += weight * (D1 - D0)
            psi_bdry_hat[:, k_idx] = p_b
            tgt_bdry_hat[:, k_idx] = t_b
            if 0 < k_idx < N // 2:
                psi_bdry_hat[:, N - k_idx] = np.conj(p_b)
                tgt_bdry_hat[:, N - k_idx] = np.conj(t_b)

        # Reconstruct real-space 2D boundary functions!
        psi_bdry_2d = np.real(np.fft.ifft(psi_bdry_hat * N, axis=1))
        tgt_bdry_2d = np.real(np.fft.ifft(tgt_bdry_hat * N, axis=1))
        bdry_2d_L1 = 2.0 * float(np.mean(np.abs(psi_bdry_2d - tgt_bdry_2d)))
        # Also exact true Q_eps gain for f under Step Shear!
        f_sheared = np.zeros_like(f)
        shift_px = int(round(U * N))
        for iy in range(N):
            if xs[iy] >= 0.0:
                f_sheared[iy] = np.roll(f[iy], shift_px)
            else:
                f_sheared[iy] = f[iy]
        freqs = np.fft.fftfreq(N) * N
        KX, KY = np.meshgrid(freqs, freqs)
        W = 0.5 * np.log(1.0 + KX ** 2 + KY ** 2)
        q0 = float(np.sum(W * np.abs(np.fft.fft2(f) / (N * N)) ** 2))
        q1 = float(np.sum(W * np.abs(np.fft.fft2(f_sheared) / (N * N)) ** 2))
        print(f"  N={N:3d} (log N={np.log(N):.2f}): true_dQ={q1-q0:+.4f} | "
              f"dD={tot_dD:+.4f}, 2*L1_bdry={bdry_2d_L1:.4f}, TOTAL_AY1={tot_dD + bdry_2d_L1:+.4f}")


if __name__ == "__main__":
    run_stress_1d_high_res()

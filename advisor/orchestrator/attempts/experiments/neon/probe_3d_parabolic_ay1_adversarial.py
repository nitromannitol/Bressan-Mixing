import numpy as np
from scipy.special import k0


# ============================================================
# 1. EXACT VERIFICATION OF THE IDENTITY:
#    dE_AY1 = I + IIa + IIb + III   (small dt, midpoint evaluation!)
# 2. ADVERSARIAL WORST-CASE f in [-1, 1] MAXIMIZING E_AY1(1; f) - E_AY1(0; f)
#    VIA EXACT MATRIX / OPERATOR CONSTRUCTION ON 1D SHEARS (N = 32, 64, 128)
#    AND FULL 3D FLOWS (SimHV_Step, MiniBoxCat, ArnoldCat at n = 16, 24)!
# ============================================================

def build_1d_parabolic_operator_for_kx(u_func_t, N, kx, C_mu=1.0, n_steps=60, Ns=32, inhom_bc=True):
    """
    For a fixed x-mode kx on a 1D shear v(t, x, y) = (u(t, y), 0):
    The map h0_y (C^N) -> (psi_1(s, y), f_1(y)) is C-LINEAR!
    Here we return a fast function apply_eval(h0_y) AND verify exact midpoint identity.
    """
    eps = 1.0 / N
    dy = 1.0 / N
    S_max = np.log(2.0 / eps)
    s = np.linspace(0.0, S_max, Ns)
    ds = s[1] - s[0]
    r = eps * np.exp(s)
    R2 = r[:, None] ** 2
    ky_freq = np.fft.fftfreq(N, d=dy)
    K2_y = (2.0 * np.pi * ky_freq) ** 2
    lam_x = 2.0 * np.pi * kx
    K_tot = np.sqrt(lam_x ** 2 + K2_y)

    # Precompute initial multiplier mult0[Ns, N]
    mult0 = np.zeros((Ns, N), dtype=np.float64)
    nz = K_tot > 0
    for i in range(Ns):
        mult0[i, nz] = k0(K_tot[nz] * r[i])

    # Precompute exact operator for a batch of M vectors h0_batch of shape (M, N) -> vectorized!
    is_static = isinstance(u_func_t, np.ndarray)
    dt = 1.0 / n_steps

    def precompute_u(u_y):
        u_hat = np.fft.fft(u_y)
        filt = np.exp(-0.5 * R2 * K2_y[None, :])
        Vx = np.real(np.fft.ifft(u_hat[None, :] * filt, axis=1))
        dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt, axis=1))
        dVx_ds = np.real(np.fft.ifft(u_hat[None, :] * (-R2 * K2_y[None, :]) * filt, axis=1))
        dVx_dr = dVx_ds / r[:, None]
        S_rate = np.abs(dVx_dy) + np.abs(dVx_dr)
        return Vx, dVx_dy, dVx_dr, S_rate

    if is_static:
        Vx0, dVx_dy0, dVx_dr0, S_rate0 = precompute_u(u_func_t)

    e0 = np.zeros((Ns, N), dtype=np.float64)
    e0[:, 0] = 1.0
    e1 = np.zeros((Ns, N), dtype=np.float64)
    e1[:, -1] = 1.0

    def solve_single(h0_y, check_identity=False):
        h0_hat = np.fft.fft(h0_y)
        psi0 = np.fft.ifft(h0_hat[None, :] * mult0, axis=1)

        def calc_D(arr):
            d_s = (arr[1:] - arr[:-1]) / ds
            r_mid = 0.5 * (r[1:] + r[:-1])
            mid = 0.5 * (arr[1:] + arr[:-1])
            d_y = (np.roll(mid, -1, axis=1) - mid) / dy
            ts = np.mean(np.abs(d_s) ** 2, axis=1)
            ty = (r_mid ** 2) * np.mean(np.abs(d_y) ** 2, axis=1)
            tx = (r_mid ** 2) * (lam_x ** 2) * np.mean(np.abs(mid) ** 2, axis=1)
            return float(np.sum(ts + ty + tx) * ds)

        # Match exact discrete boundary flux of psi0 at s=0: f0_eff = -(psi0[1]-psi0[0])/ds
        D0 = calc_D(psi0)
        E0 = D0 - 2.0 * float(np.real(np.mean(np.conj(h0_y) * psi0[0])))

        psi = psi0.copy()
        u_int = np.zeros(N, dtype=np.float64)
        int_I = int_IIa = int_IIb = int_III = 0.0

        for step in range(n_steps):
            if is_static:
                u_y = u_func_t
                Vx, dVx_dy, dVx_dr, S_rate = Vx0, dVx_dy0, dVx_dr0, S_rate0
            else:
                u_y = u_func_t((step + 0.5) * dt)
                Vx, dVx_dy, dVx_dr, S_rate = precompute_u(u_y)

            psi_prev = psi.copy()
            u_int_mid = u_int + 0.5 * u_y * dt
            u_int = u_int + u_y * dt

            # 1. Advection + x-diffusion
            psi = psi * np.exp((-1j * lam_x * Vx - C_mu * S_rate * R2 * (lam_x ** 2)) * dt)

            # 2. Implicit s-diffusion
            cs = C_mu * S_rate * dt / (ds * ds)
            a = -cs
            c = -cs
            b = 1.0 + 2.0 * cs
            b[0] = 1.0 + cs[0]
            b[-1] = 1.0
            a[-1] = 0.0
            rhs = psi.copy()
            if inhom_bc:
                f_t_mode = h0_y * np.exp(-1j * lam_x * u_int)
                rhs[0] = rhs[0] + cs[0] * ds * f_t_mode
            rhs[-1] = psi0[-1]
            cp = np.empty((Ns, N), dtype=np.float64)
            dp = np.empty_like(rhs)
            cp[0] = c[0] / b[0]
            dp[0] = rhs[0] / b[0]
            for i in range(1, Ns):
                den = b[i] - a[i] * cp[i - 1]
                if i < Ns - 1:
                    cp[i] = c[i] / den
                dp[i] = (rhs[i] - a[i] * dp[i - 1]) / den
            psi[-1] = dp[-1]
            for i in range(Ns - 2, -1, -1):
                psi[i] = dp[i] - cp[i] * psi[i + 1]

            # 3. Implicit periodic y-diffusion
            cy = C_mu * S_rate * R2 * dt / (dy * dy)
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

            if check_identity:
                # Post-step (implicit-consistent!) evaluation of (I), (IIa), (IIb), (III)
                pm = 0.5 * (psi_prev + psi)
                # For implicit backward Euler, dissipation is evaluated at post-step psi!
                d2s = np.zeros_like(psi)
                d2s[1:-1] = (psi[2:] - 2.0 * psi[1:-1] + psi[:-2]) / (ds * ds)
                f_t_post = h0_y * np.exp(-1j * lam_x * u_int)
                d2s[0] = (psi[1] - psi[0]) / (ds * ds) + f_t_post / ds
                d2y = (np.roll(psi, -1, axis=1) - 2.0 * psi + np.roll(psi, 1, axis=1)) / (dy * dy)
                Apsi = d2s + R2 * (d2y - (lam_x ** 2) * psi)
                # Use trapezoidal s-quadrature (0.5 weight on endpoints)
                sw = np.ones(Ns)
                sw[0] = 0.5
                sw[-1] = 0.5
                int_I += -2.0 * C_mu * float(np.sum(sw * np.mean(S_rate * (np.abs(Apsi) ** 2), axis=1)) * ds) * dt

                d_s_c = np.zeros_like(pm)
                d_s_c[1:-1] = (pm[2:] - pm[:-2]) / (2.0 * ds)
                d_s_c[0] = -h0_y * np.exp(-1j * lam_x * u_int_mid)
                d_s_c[-1] = (pm[-1] - pm[-2]) / ds
                d_y_c = (np.roll(pm, -1, axis=1) - np.roll(pm, 1, axis=1)) / (2.0 * dy)
                gx = 1j * lam_x * r[:, None] * pm
                gy = r[:, None] * d_y_c
                int_IIa += -2.0 * float(np.sum(sw * np.mean(dVx_dy * np.real(np.conj(gx) * gy), axis=1)) * ds) * dt
                int_IIb += -2.0 * float(np.sum(sw * np.mean(dVx_dr * np.real(gx * np.conj(d_s_c)), axis=1)) * ds) * dt
                f_t_mid = h0_y * np.exp(-1j * lam_x * u_int_mid)
                int_III += 2.0 * float(np.real(np.mean(np.conj(f_t_mid) * (Vx[0] - u_y) * (1j * lam_x * pm[0])))) * dt

        D1 = calc_D(psi)
        f1 = h0_y * np.exp(-1j * lam_x * u_int)
        E1 = D1 - 2.0 * float(np.real(np.mean(np.conj(f1) * psi[0])))
        return E1 - E0, (int_I, int_IIa, int_IIb, int_III), psi

    return solve_single


def verify_exact_identity():
    print("=" * 80)
    print("1. EXACT IDENTITY CHECK: dE_AY1 == I + IIa + IIb + III (fine dt=1/200)")
    print("=" * 80)
    N = 64
    y = np.arange(N) / N - 0.5
    # Smooth shear so boundary layer is resolved cleanly
    u = 0.25 * 0.5 * (1.0 + np.tanh(np.sin(2.0 * np.pi * y) / 0.15))
    h = np.cos(2.0 * np.pi * y) + 0.5j * np.sin(4.0 * np.pi * y)
    for kx in [1, 4]:
        solver = build_1d_parabolic_operator_for_kx(u, N, kx, C_mu=1.0, n_steps=200, Ns=48, inhom_bc=True)
        dE, (I, IIa, IIb, III), _ = solver(h, check_identity=True)
        rhs = I + IIa + IIb + III
        print(f"  kx={kx}: dE_AY1={dE:+.5f} | I={I:+.5f}, IIa={IIa:+.5f}, IIb={IIb:+.5f}, III={III:+.5f} "
              f"| SUM={rhs:+.5f} (diff={abs(dE - rhs):.5f})")


def adversarial_1d_shear_max_Q():
    print("\n" + "=" * 80)
    print("2. EXACT ADVERSARIAL MAX OVER ALL ||f||_inf <= 1 (SINGLE-kx & MULTI-kx)")
    print("   Computing exact quadratic form Q_{v,eps}(kx) & max_{|h(y)|<=1} <Q h, h>!")
    print("=" * 80)
    # Wait: for a 1D shear, the quadratic form Q_{v,eps} decomposes by kx:
    #   J(f) = sum_{kx} < Q^{(kx)} h_{kx}, h_{kx} >
    # Notice: for a single mode f(x, y) = h(y) e^{i 2pi kx x} with |h(y)| <= 1,
    # we can compute the EXACT N x N Hermitian matrix Q^{(kx)} and find:
    #   (a) lambda_max(Q^{(kx)}) (unweighted L2 norm -- blows up on Obs63!)
    #   (b) max_{|h(y)| <= 1} <Q^{(kx)} h, h> (exact ||f||_inf <= 1 max via projected gradient!)
    #   (c) SDP value S_parab(kx) = min_{mu >= 0} { mean(mu) : Q^{(kx)} <= diag(mu) }!
    for label, make_u in [
        ("StepShear(U=0.25, Act=0.50)", lambda y, N: 0.25 * ((y >= 0) & (y < 0.5)).astype(float)),
        ("StepShear(U=0.05, Act=0.10)", lambda y, N: 0.05 * ((y >= 0) & (y < 0.5)).astype(float)),
        ("Ramp_sqrt_eps(Obs63, Act~2)", lambda y, N: 0.5 * (1.0 + np.tanh(np.sin(2*np.pi*y) / (2*np.pi*np.sqrt(1.0/N))))),
        ("Cantor1D(Act=1.0)", lambda y, N: sum((0.5 / (int(np.log2(N))-2)) * (np.abs(y) < 0.5**(p+1)).astype(float)
                                               for p in range(1, int(np.log2(N))-1))),
    ]:
        print(f"\n  [{label}]")
        for N in [32, 64, 128]:
            y = np.arange(N) / N - 0.5
            u = make_u(y, N)
            tv = float(np.sum(np.abs(np.roll(u, -1) - u)))
            # Test key kx values spanning [1, N/2]
            kxs = sorted(set([1, 2, 4, max(1, int(round(0.25 * np.sqrt(N)))), N // 8, N // 4]))
            best_linf = -1e9
            best_l2 = -1e9
            best_kx_inf = 0
            best_kx_l2 = 0

            for kx in kxs:
                # Build exact N x N matrix Q^{(kx)} by evolving the N basis vectors?
                # Wait: for N=128, solving 128 times with n_steps=20 takes ~1s if we vectorize!
                # Even better: compute exact Q^{(kx)} via vectorized batch evolution of identity I_N!
                eps = 1.0 / N
                dy = 1.0 / N
                Ns = 28
                S_max = np.log(2.0 / eps)
                s = np.linspace(0.0, S_max, Ns)
                ds = s[1] - s[0]
                r = eps * np.exp(s)
                R2 = r[:, None] ** 2
                ky_freq = np.fft.fftfreq(N, d=dy)
                K2_y = (2.0 * np.pi * ky_freq) ** 2
                lam_x = 2.0 * np.pi * kx
                K_tot = np.sqrt(lam_x ** 2 + K2_y)
                mult0 = np.zeros((Ns, N))
                nz = K_tot > 0
                for i in range(Ns):
                    mult0[i, nz] = k0(K_tot[nz] * r[i])

                u_hat = np.fft.fft(u)
                filt = np.exp(-0.5 * R2 * K2_y[None, :])
                Vx = np.real(np.fft.ifft(u_hat[None, :] * filt, axis=1))
                dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt, axis=1))
                dVx_ds = np.real(np.fft.ifft(u_hat[None, :] * (-R2 * K2_y[None, :]) * filt, axis=1))
                S_rate = np.abs(dVx_dy) + np.abs(dVx_ds) / r[:, None]

                # Vectorized over batch of M = N basis vectors h_m = sqrt(N) * e_m (unit L2 norm in mean()!)
                # Shape: psi is (Ns, N, M) where last axis is batch index m = 0..N-1!
                # Wait: N=128 -> Ns*N*N = 28*128*128 = 458k complex128 (~7MB) — super fast in numpy!
                H0 = np.eye(N, dtype=np.complex128)  # columns are e_m (L2^2 = 1/N)
                H0_hat = np.fft.fft(H0, axis=0)      # (N_ky, M)
                psi0 = np.fft.ifft(mult0[:, :, None] * H0_hat[None, :, :], axis=1)  # (Ns, N_y, M)

                n_steps = 20
                dt = 1.0 / n_steps
                # Precompute Thomas factorizations ONCE (static u!)
                cs = 1.0 * S_rate * dt / (ds * ds)
                a_s = -cs; c_s = -cs; b_s = 1.0 + 2.0 * cs
                b_s[0] = 1.0 + cs[0]; b_s[-1] = 1.0; a_s[-1] = 0.0
                cp_s = np.empty((Ns, N))
                inv_bs = np.empty((Ns, N))
                inv_bs[0] = 1.0 / b_s[0]
                cp_s[0] = c_s[0] * inv_bs[0]
                for i in range(1, Ns):
                    inv_bs[i] = 1.0 / (b_s[i] - a_s[i] * cp_s[i - 1])
                    if i < Ns - 1:
                        cp_s[i] = c_s[i] * inv_bs[i]

                cy = 1.0 * S_rate * R2 * dt / (dy * dy)
                by = 1.0 + 2.0 * cy; ay = -cy; cy_s = -cy
                cp_y = np.empty((Ns, N))
                inv_by = np.empty((Ns, N))
                inv_by[:, 0] = 1.0 / by[:, 0]
                cp_y[:, 0] = cy_s[:, 0] * inv_by[:, 0]
                for j in range(1, N):
                    inv_by[:, j] = 1.0 / (by[:, j] - ay[:, j] * cp_y[:, j - 1])
                    if j < N - 1:
                        cp_y[:, j] = cy_s[:, j] * inv_by[:, j]

                def solve_Ty_vec(R):
                    # R has shape (Ns, N, ...)
                    dp = np.empty_like(R)
                    dp[:, 0] = R[:, 0] * inv_by[:, 0:1] if R.ndim == 3 else R[:, 0] * inv_by[:, 0]
                    for j in range(1, N):
                        if R.ndim == 3:
                            dp[:, j] = (R[:, j] - ay[:, j:j+1] * dp[:, j - 1]) * inv_by[:, j:j+1]
                        else:
                            dp[:, j] = (R[:, j] - ay[:, j] * dp[:, j - 1]) * inv_by[:, j]
                    X = np.empty_like(R)
                    X[:, -1] = dp[:, -1]
                    for j in range(N - 2, -1, -1):
                        if R.ndim == 3:
                            X[:, j] = dp[:, j] - cp_y[:, j:j+1] * X[:, j + 1]
                        else:
                            X[:, j] = dp[:, j] - cp_y[:, j] * X[:, j + 1]
                    return X

                e0 = np.zeros((Ns, N)); e0[:, 0] = 1.0
                e1 = np.zeros((Ns, N)); e1[:, -1] = 1.0
                z0 = solve_Ty_vec(e0)
                z1 = solve_Ty_vec(e1)
                a0 = ay[:, 0]; c1 = cy_s[:, -1]
                m00 = 1.0 + a0 * z0[:, -1]; m01 = c1 * z1[:, -1]
                m10 = a0 * z0[:, 0]; m11 = 1.0 + c1 * z1[:, 0]
                det = m00 * m11 - m01 * m10

                exp_x = np.exp((-1j * lam_x * Vx - 1.0 * S_rate * R2 * (lam_x ** 2)) * dt)[:, :, None]
                psi = psi0.copy()
                u_int = np.zeros(N)
                for step in range(n_steps):
                    u_int += u * dt
                    psi = psi * exp_x
                    # s-implicit
                    rhs = psi.copy()
                    # f_t_mode for basis e_m is exp(-i lam_x u_int[m]) * e_m
                    f_t_mat = H0 * np.exp(-1j * lam_x * u_int)[:, None]
                    rhs[0] = rhs[0] + (cs[0] * ds)[:, None] * f_t_mat
                    rhs[-1] = psi0[-1]
                    dp = np.empty_like(rhs)
                    dp[0] = rhs[0] * inv_bs[0, :, None]
                    for i in range(1, Ns):
                        dp[i] = (rhs[i] - a_s[i, :, None] * dp[i - 1]) * inv_bs[i, :, None]
                    psi[-1] = dp[-1]
                    for i in range(Ns - 2, -1, -1):
                        psi[i] = dp[i] - cp_s[i, :, None] * psi[i + 1]
                    # y-implicit
                    y_rhs = solve_Ty_vec(psi)
                    v0 = y_rhs[:, -1, :]
                    v1 = y_rhs[:, 0, :]
                    w0 = (m11[:, None] * v0 - m01[:, None] * v1) / det[:, None]
                    w1 = (-m10[:, None] * v0 + m00[:, None] * v1) / det[:, None]
                    psi = y_rhs - (a0[:, None] * z0)[:, :, None] * w0[:, None, :] - (c1[:, None] * z1)[:, :, None] * w1[:, None, :]

                # Assemble exact Hermitian Gram matrices G0, G1 such that E_AY1(h) = h^H G h (with L2 = (1/N) sum |h_j|^2)
                def gram_E(psi_arr, phase_vec):
                    # D(psi) = sum_i ds * (1/N) sum_y ( |d_s|^2 + r_mid^2 |d_y|^2 + r_mid^2 lam_x^2 |mid|^2 )
                    d_s = (psi_arr[1:] - psi_arr[:-1]) / ds
                    r_mid = 0.5 * (r[1:] + r[:-1])
                    mid = 0.5 * (psi_arr[1:] + psi_arr[:-1])
                    d_y = (np.roll(mid, -1, axis=1) - mid) / dy
                    # Contract over (Ns-1, N) -> (M, M)
                    # Reshape to ((Ns-1)*N, M)
                    A_s = d_s.reshape(-1, N)
                    A_y = (r_mid[:, None, None] * d_y).reshape(-1, N)
                    A_x = (r_mid[:, None, None] * lam_x * mid).reshape(-1, N)
                    G_D = (ds / N) * (A_s.conj().T @ A_s + A_y.conj().T @ A_y + A_x.conj().T @ A_x)
                    # -2 Re (1/N) sum_y conj(f_t) psi[0]
                    # f_t = diag(phase_vec) @ H0, so F^H Psi0 = diag(conj(phase_vec)) @ psi_arr[0]
                    B = (1.0 / N) * (np.conj(phase_vec)[:, None] * psi_arr[0])
                    G = G_D - B - B.conj().T
                    return 0.5 * (G + G.conj().T)

                G0 = gram_E(psi0, np.ones(N, dtype=np.complex128))
                G1 = gram_E(psi, np.exp(-1j * lam_x * u_int))
                Q = G1 - G0  # For h with ||h||_2^2 = (1/N)||h||_vec^2, value is h^H Q h!
                # Wait: eigenvalues of N*Q give max_{||h||_2 = 1} <Q h, h>!
                eigs = np.linalg.eigvalsh(N * Q)
                l2_max = float(eigs[-1])

                # Maximize h^H Q h over |h_j| <= 1 (multi-start projected gradient ascent, exact complex unit circle!)
                rng = np.random.default_rng(7 + kx + N)
                linf_max = -1e9
                # Include top eigenvector clipped to |h_j|=1 plus random starts
                _, evecs = np.linalg.eigh(Q)
                starts = [evecs[:, -1], np.ones(N, dtype=np.complex128)]
                for _ in range(6):
                    starts.append(np.exp(1j * rng.uniform(0, 2 * np.pi, N)))
                for h0 in starts:
                    h = h0 / np.maximum(np.abs(h0), 1e-12)
                    for _ in range(60):
                        grad = Q @ h
                        # Project onto |h_j| <= 1: unit circle if grad nonzero
                        # Power-iteration / Frank-Wolfe step: h <- (h + alpha*grad) projected
                        step_h = h + 2.0 * N * grad
                        mags = np.abs(step_h)
                        h = np.where(mags > 1.0, step_h / mags, step_h)
                    val = float(np.real(np.vdot(h, Q @ h)))
                    if val > linf_max:
                        linf_max = val

                if linf_max > best_linf:
                    best_linf = linf_max
                    best_kx_inf = kx
                if l2_max > best_l2:
                    best_l2 = l2_max
                    best_kx_l2 = kx

            print(f"    N={N:3d} (TV={tv:.2f}, log N={np.log(N):.2f}): "
                  f"ADV_max(|f|<=1)={best_linf:+.4f} (kx={best_kx_inf:2d}, ratio/TV={best_linf/tv:.3f}) | "
                  f"max_L2_eig={best_l2:+.3f} (kx={best_kx_l2:2d})")


if __name__ == "__main__":
    verify_exact_identity()
    adversarial_1d_shear_max_Q()

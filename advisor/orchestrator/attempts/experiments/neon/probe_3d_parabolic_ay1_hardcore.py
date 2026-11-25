import numpy as np
from scipy.special import k0


# ============================================================
# HARDCORE ADVERSARIAL STRESS TEST OF THE 3D PARABOLIC AY.1 PDE:
#   1. Sweeping Step Shear v_t = (U * 1_{y > t}, 0) on:
#      (a) worst single mode kx
#      (b) multiscale f(x) = sgn(sum cos(2pi 2^j x)) (N=64, 128, 256, 512)
#      (c) multiscale +45 deg f(x, y) = sgn(sum cos(2pi 2^j (x + y))) (N=64, 128, 256)
#   2. Exact Inhomogeneous Neumann BC (-d_s psi_t(x, 0) = f_t(x)) vs Homogeneous BC:
#      Track E_AY1(t), ||g_t||_inf, ||h_t||_inf, and bulk vs boundary terms!
#   3. Full 3D Mini-Box Cat (m=2, 4, 8 rounds at fixed Action ~ 1.0) &
#      Obstruction 58 Stage k (box-swap walls at fixed Action ~ 1.0)!
# ============================================================

def solve_1d_shear_mode_bc(u_func_t, N, kx, h0_y, C_mu=1.0, n_steps=40, Ns=36, inhom_bc=False):
    eps = 1.0 / N
    dy = 1.0 / N
    S_max = np.log(2.0 / eps)
    s = np.linspace(0.0, S_max, Ns)
    ds = s[1] - s[0]
    r = eps * np.exp(s)
    ky_freq = np.fft.fftfreq(N, d=dy)
    K2_y = (2.0 * np.pi * ky_freq) ** 2
    lam_x = 2.0 * np.pi * kx

    h0_hat = np.fft.fft(h0_y)
    K_tot = np.sqrt(lam_x ** 2 + K2_y)
    psi0 = np.zeros((Ns, N), dtype=np.complex128)
    for i in range(Ns):
        mult = np.zeros(N, dtype=np.float64)
        nz = K_tot > 0
        mult[nz] = k0(K_tot[nz] * r[i])
        psi0[i] = np.fft.ifft(h0_hat * mult)

    # Exact initial normal derivative -d_s psi0|_{s=0} = Phi_eps * h0_y (nearly h0_y for k*eps << 1)
    # For inhom_bc=True, we enforce -d_s psi_t(y, 0) = f_t_mode(y) = exp(-i lam_x u_int(t, y)) * h0_y!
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
    E0_ay1 = D0 - 2.0 * float(np.real(np.mean(np.conj(h0_y) * psi0[0, :])))

    psi = psi0.copy()
    dt = 1.0 / n_steps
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

    e0 = np.zeros((Ns, N), dtype=np.float64)
    e0[:, 0] = 1.0
    e1 = np.zeros((Ns, N), dtype=np.float64)
    e1[:, -1] = 1.0

    for step in range(n_steps):
        if not is_static:
            u_y = u_func_t((step + 0.5) * dt)
            u_int += u_y * dt
            Vx, S_rate = precompute_u(u_y)
        else:
            u_int += u_func_t * dt

        # 1. Exact advection + x-diffusion
        psi = psi * np.exp((-1j * lam_x * Vx - C_mu * S_rate * (r[:, None] ** 2) * (lam_x ** 2)) * dt)

        if C_mu > 0.0:
            # 2. Implicit s-diffusion:
            #    With inhom_bc: ghost psi[-1] = psi[0] + ds * f_t (so (psi[0]-psi[-1])/ds = -f_t)
            #    Wait: D2_s psi[0] = (psi[1] - 2*psi[0] + psi[-1])/ds^2 = (psi[1] - psi[0])/ds^2 + f_t / ds!
            cs = C_mu * S_rate * dt / (ds * ds)
            a = -cs
            c = -cs
            b = 1.0 + 2.0 * cs
            b[0, :] = 1.0 + cs[0, :]
            b[-1, :] = 1.0
            a[-1, :] = 0.0
            rhs = psi.copy()
            if inhom_bc:
                f_t_mode = h0_y * np.exp(-1j * lam_x * u_int)
                rhs[0, :] = rhs[0, :] + cs[0, :] * ds * f_t_mode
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

            # 3. Implicit periodic y-diffusion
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
    f1_mode = h0_y * np.exp(-1j * lam_x * u_int)
    E1_ay1 = D1 - 2.0 * float(np.real(np.mean(np.conj(f1_mode) * psi[0, :])))
    target = np.exp(-1j * lam_x * u_int) * psi0[0, :]
    bdry_L1 = float(np.mean(np.abs(psi[0, :] - target)))
    return D0, D1, E1_ay1 - E0_ay1, bdry_L1, psi[0, :], target


def test_sweeping_and_inhom_bc():
    print("=" * 78)
    print("HARDCORE TEST 1: SWEEPING STEP SHEAR v_t = (U * 1_{y > t}, 0), U = 0.25 (Act = 0.50)")
    print("  Testing Multiscale f(x) = sgn(sum cos(2pi 2^j x)) & +45 deg Multiscale f(x+y)!")
    print("=" * 78)
    U = 0.25
    for inhom_bc in [False, True]:
        print(f"\n  [BC mode: {'INHOMOGENEOUS (-d_s psi = f_t)' if inhom_bc else 'HOMOGENEOUS (d_s psi = 0)'}]")
        for N in [64, 128, 256]:
            xs = np.arange(N) / N - 0.5
            # Sweeping step shear: seam sweeps across ENTIRE [-0.5, 0.5) at speed 1!
            def u_sweep(t):
                # Periodic indicator of length 0.5 sweeping at speed 1.0
                shift = t
                pos = (xs - shift + 0.5) % 1.0
                return U * (pos < 0.5).astype(np.float64)

            # (a) Multiscale 1D-x function f_ms(x) = sgn(sum_{j=0}^{J-2} cos(2pi * 2^j * x))
            J = int(np.log2(N)) - 1
            s_x = np.zeros(N)
            for j in range(J):
                s_x += np.cos(2.0 * np.pi * (2 ** j) * xs)
            f_ms_1d = np.sign(s_x)
            f_ms_1d -= np.mean(f_ms_1d)
            f_ms_hat = np.fft.fft(f_ms_1d) / N

            dE_ms1 = 0.0
            dD_ms1 = 0.0
            psi_b = np.zeros((N, N), dtype=np.complex128)
            tgt_b = np.zeros((N, N), dtype=np.complex128)
            for k in range(0, N // 2 + 1):
                amp = f_ms_hat[k]
                if abs(amp) < 1e-10:
                    continue
                h_y = amp * np.ones(N, dtype=np.complex128)
                D0, D1, dE, _, pb, tb = solve_1d_shear_mode_bc(
                    u_sweep, N, k, h_y, C_mu=1.0, n_steps=32, Ns=32, inhom_bc=inhom_bc
                )
                w = 1.0 if (k == 0 or k == N // 2) else 2.0
                dE_ms1 += w * dE
                dD_ms1 += w * (D1 - D0)
                psi_b[:, k] = pb
                tgt_b[:, k] = tb
                if 0 < k < N // 2:
                    psi_b[:, N - k] = np.conj(pb)
                    tgt_b[:, N - k] = np.conj(tb)
            b2d_1 = 2.0 * float(np.mean(np.abs(np.real(np.fft.ifft(psi_b * N, axis=1) - np.fft.ifft(tgt_b * N, axis=1)))))

            # (b) Multiscale +45 deg function f_diag(x, y) = sgn(sum_{j=0}^{J-2} cos(2pi * 2^j * (x + y)))
            X, Y = np.meshgrid(xs, xs)
            s_xy = np.zeros((N, N))
            for j in range(J):
                s_xy += np.cos(2.0 * np.pi * (2 ** j) * (X + Y))
            f_diag = np.sign(s_xy)
            f_diag -= np.mean(f_diag)
            f_diag_hx = np.fft.fft(f_diag, axis=1) / N

            dE_diag = 0.0
            dD_diag = 0.0
            psi_b2 = np.zeros((N, N), dtype=np.complex128)
            tgt_b2 = np.zeros((N, N), dtype=np.complex128)
            for k in range(0, N // 2 + 1):
                h_y = f_diag_hx[:, k]
                if np.max(np.abs(h_y)) < 1e-10:
                    continue
                D0, D1, dE, _, pb, tb = solve_1d_shear_mode_bc(
                    u_sweep, N, k, h_y, C_mu=1.0, n_steps=32, Ns=32, inhom_bc=inhom_bc
                )
                w = 1.0 if (k == 0 or k == N // 2) else 2.0
                dE_diag += w * dE
                dD_diag += w * (D1 - D0)
                psi_b2[:, k] = pb
                tgt_b2[:, k] = tb
                if 0 < k < N // 2:
                    psi_b2[:, N - k] = np.conj(pb)
                    tgt_b2[:, N - k] = np.conj(tb)
            b2d_2 = 2.0 * float(np.mean(np.abs(np.real(np.fft.ifft(psi_b2 * N, axis=1) - np.fft.ifft(tgt_b2 * N, axis=1)))))

            print(f"    N={N:3d} (log N={np.log(N):.2f}) | "
                  f"MS_1D: dE_AY1={dE_ms1:+.4f} (dD={dD_ms1:+.4f}, 2L1={b2d_1:.4f}) | "
                  f"MS_+45: dE_AY1={dE_diag:+.4f} (dD={dD_diag:+.4f}, 2L1={b2d_2:.4f})")


def test_full_3d_minibox_and_obs58():
    print("\n" + "=" * 78)
    print("HARDCORE TEST 2: FULL 3D MINI-BOX CAT (m=2,4,8 rounds, Act~1) & OBS 58 STAGE k")
    print("=" * 78)
    n = 32
    eps = 1.0 / n
    dx = 1.0 / n
    Ns = 20
    S_max = np.log(1.5 / eps)
    s = np.linspace(0.0, S_max, Ns)
    ds = s[1] - s[0]
    r = eps * np.exp(s)
    xs = np.arange(n) * dx - 0.5
    X, Y = np.meshgrid(xs, xs)
    freqs = np.fft.fftfreq(n, d=dx)
    KX, KY = np.meshgrid(freqs, freqs)
    K2_2d = (2.0 * np.pi) ** 2 * (KX ** 2 + KY ** 2)
    K_mag = np.sqrt(K2_2d)

    def interp2(field, xq, yq):
        u = ((xq + 0.5) % 1.0) * n
        v = ((yq + 0.5) % 1.0) * n
        i0 = np.floor(u).astype(int) % n
        j0 = np.floor(v).astype(int) % n
        i1 = (i0 + 1) % n
        j1 = (j0 + 1) % n
        fu = u - np.floor(u)
        fv = v - np.floor(v)
        return ((1 - fu) * (1 - fv) * field[j0, i0] +
                fu * (1 - fv) * field[j0, i1] +
                (1 - fu) * fv * field[j1, i0] +
                fu * fv * field[j1, i1])

    def run_3d_flow(label, vel_func_t, f, n_t=32, C_mu=1.0, inhom_bc=True):
        f_hat = np.fft.fft2(f)
        psi0 = np.zeros((Ns, n, n))
        for k in range(Ns):
            mult = np.zeros_like(K_mag)
            nz = K_mag > 0
            mult[nz] = k0(K_mag[nz] * r[k])
            psi0[k] = np.real(np.fft.ifft2(f_hat * mult))

        def calc_D3(arr):
            d_s = (arr[1:] - arr[:-1]) / ds
            r_mid = 0.5 * (r[1:] + r[:-1])
            mid = 0.5 * (arr[1:] + arr[:-1])
            d_x = (np.roll(mid, -1, axis=2) - mid) / dx
            d_y = (np.roll(mid, -1, axis=1) - mid) / dx
            ts = np.mean(d_s ** 2, axis=(1, 2))
            tx = (r_mid ** 2) * np.mean(d_x ** 2 + d_y ** 2, axis=(1, 2))
            return float(np.sum(ts + tx) * ds)

        D0 = calc_D3(psi0)
        E0_ay1 = D0 - 2.0 * float(np.mean(f * psi0[0]))

        # Track forward-pushed f_t (via backward map from t to 0) & action
        psi = psi0.copy()
        dt = 1.0 / n_t
        E_act = 0.0
        # Backward flow map from current t to 0: p0_x(t), p0_y(t) obeys d_t p0 + v . grad p0 = 0
        p0_x, p0_y = X.copy(), Y.copy()
        f_t = f.copy()

        max_g_inf = 0.0
        max_h_inf = 0.0

        for step in range(n_t):
            t_mid = (step + 0.5) * dt
            vx0, vy0 = vel_func_t(t_mid)
            vx0_h = np.fft.fft2(vx0)
            vy0_h = np.fft.fft2(vy0)
            g11 = np.real(np.fft.ifft2(vx0_h * 1j * 2 * np.pi * KX))
            g12 = np.real(np.fft.ifft2(vx0_h * 1j * 2 * np.pi * KY))
            g21 = np.real(np.fft.ifft2(vy0_h * 1j * 2 * np.pi * KX))
            g22 = np.real(np.fft.ifft2(vy0_h * 1j * 2 * np.pi * KY))
            E_act += float(np.mean(np.sqrt(g11**2 + g12**2 + g21**2 + g22**2))) * dt

            # Advance f_t by semi-Lagrangian advection on fine grid
            f_t = interp2(f_t, X - dt * vx0, Y - dt * vy0)

            Vx = np.zeros((Ns, n, n))
            Vy = np.zeros((Ns, n, n))
            S_rate = np.zeros((Ns, n, n))
            for k in range(Ns):
                rk = r[k]
                filt = np.exp(-0.5 * (rk ** 2) * K2_2d)
                Vx[k] = np.real(np.fft.ifft2(vx0_h * filt))
                Vy[k] = np.real(np.fft.ifft2(vy0_h * filt))
                sg11 = np.real(np.fft.ifft2(vx0_h * 1j * 2 * np.pi * KX * filt))
                sg12 = np.real(np.fft.ifft2(vx0_h * 1j * 2 * np.pi * KY * filt))
                sg21 = np.real(np.fft.ifft2(vy0_h * 1j * 2 * np.pi * KX * filt))
                sg22 = np.real(np.fft.ifft2(vy0_h * 1j * 2 * np.pi * KY * filt))
                drx = np.real(np.fft.ifft2(vx0_h * (-rk * K2_2d) * filt))
                dry = np.real(np.fft.ifft2(vy0_h * (-rk * K2_2d) * filt))
                S_rate[k] = np.sqrt(sg11**2 + sg12**2 + sg21**2 + sg22**2) + np.sqrt(drx**2 + dry**2)

            # 1. Advect psi
            for k in range(Ns):
                psi[k] = interp2(psi[k], X - dt * Vx[k], Y - dt * Vy[k])

            # 2. Implicit s-diffusion (with optional inhom Neumann BC -d_s psi = f_t)
            coef_s = C_mu * S_rate * dt / (ds * ds)
            a = -coef_s.copy()
            c = -coef_s.copy()
            b = 1.0 + 2.0 * coef_s
            b[0] = 1.0 + coef_s[0]
            b[-1] = 1.0
            a[-1] = 0.0
            rhs = psi.copy()
            if inhom_bc:
                rhs[0] = rhs[0] + coef_s[0] * ds * f_t
            rhs[-1] = psi0[-1]
            cp = np.empty_like(c)
            dp = np.empty_like(rhs)
            cp[0] = c[0] / b[0]
            dp[0] = rhs[0] / b[0]
            for k in range(1, Ns):
                den = b[k] - a[k] * cp[k - 1]
                if k < Ns - 1:
                    cp[k] = c[k] / den
                dp[k] = (rhs[k] - a[k] * dp[k - 1]) / den
            psi[-1] = dp[-1]
            for k in range(Ns - 2, -1, -1):
                psi[k] = dp[k] - cp[k] * psi[k + 1]

            # 3. Substepped 2D (x, y) diffusion
            c_xy = C_mu * S_rate * (r[:, None, None] ** 2) / (dx * dx)
            max_c = float(np.max(c_xy))
            n_sub = max(1, int(np.ceil(5.0 * max_c * dt)))
            dt_sub = dt / n_sub
            for _ in range(n_sub):
                lap = (np.roll(psi, 1, axis=2) + np.roll(psi, -1, axis=2) +
                       np.roll(psi, 1, axis=1) + np.roll(psi, -1, axis=1) - 4.0 * psi)
                psi = psi + (c_xy * dt_sub) * lap

            # Track hyperbolic gradient norms ||g_t||_inf and ||h_t||_inf
            d_s_cur = (psi[1:] - psi[:-1]) / ds
            r_mid = 0.5 * (r[1:] + r[:-1])
            mid = 0.5 * (psi[1:] + psi[:-1])
            gx = r_mid[:, None, None] * (np.roll(mid, -1, axis=2) - mid) / dx
            gy = r_mid[:, None, None] * (np.roll(mid, -1, axis=1) - mid) / dx
            max_g_inf = max(max_g_inf, float(np.max(np.sqrt(gx**2 + gy**2))))
            max_h_inf = max(max_h_inf, float(np.max(np.abs(d_s_cur))))

        D1 = calc_D3(psi)
        E1_ay1 = D1 - 2.0 * float(np.mean(f_t * psi[0]))
        print(f"  {label:24s} (E={E_act:.3f}): dE_AY1={E1_ay1 - E0_ay1:+.4f} "
              f"(ratio/E={(E1_ay1 - E0_ay1)/max(E_act,1e-9):+.3f}), "
              f"dD={D1-D0:+.3f}, max||g||_inf={max_g_inf:.2f}, max||h||_inf={max_h_inf:.2f}")

    # Test function f: checkerboard + vertical stripes + tilted butterfly
    f_vx = np.where(X >= 0, 1.0, -1.0)
    f_bfly = np.zeros((n, n))
    for iy in range(n):
        ay = max(abs(xs[iy]), dx)
        freq = max(1.0, min(n / 4.0, 0.25 / ay))
        f_bfly[iy, :] = np.sign(np.sin(2.0 * np.pi * freq * (xs + xs[iy])))
    f_bfly -= np.mean(f_bfly)

    # 1. Mini-Box Cat (m rounds of smooth alternating cellular shears inside box of radius s ~ 1/sqrt(m)!)
    for m_rnd in [2, 4, 8]:
        rad = 0.35 / np.sqrt(m_rnd)
        # Smooth localized stream function psi_box(x,y) = (rad^2 / pi) * sin(pi x/rad)^2 * sin(pi y/rad)^2?
        # Even better: alternating localized saddle / vortex inside [-rad, rad]^2 with amplitude m_rnd!
        def minibox_vel(t, m=m_rnd, R=rad):
            # Alternate between two non-commuting localized cellular flows inside |x|,|y| < R
            phase = int(2 * m * t) % 2
            cx = 0.0 if phase == 0 else 0.35 * R
            cy = 0.0 if phase == 0 else 0.35 * R
            rx = X - cx
            ry = Y - cy
            # Smooth Gaussian cellular vortex of amplitude proportional to m * R^2
            # Wait: |Dv| ~ m inside radius R -> action ~ m * R^2 = O(1) independent of m!
            sig = 0.6 * R
            amp = 1.2 * m * (sig ** 2)
            e = np.exp(-(rx ** 2 + ry ** 2) / (2 * sig ** 2))
            if phase == 0:
                vx = -(amp / sig ** 2) * ry * e
                vy = +(amp / sig ** 2) * rx * e
            else:
                # Hyperbolic saddle stream function psi = amp * (rx*ry/sig^2) * e
                vx = amp * (rx / sig ** 2) * (1.0 - ry ** 2 / sig ** 2) * e
                vy = -amp * (ry / sig ** 2) * (1.0 - rx ** 2 / sig ** 2) * e
            return vx, vy

        run_3d_flow(f"MiniBox(m={m_rnd})_vx", minibox_vel, f_vx, n_t=4 * m_rnd, C_mu=1.0, inhom_bc=True)
        run_3d_flow(f"MiniBox(m={m_rnd})_bfly", minibox_vel, f_bfly, n_t=4 * m_rnd, C_mu=1.0, inhom_bc=True)

    # 2. Obstruction 58 Stage k (array of k_cells x k_cells cellular vortices swapping adjacent boxes!)
    for k_cells in [2, 4, 8]:
        def obs58_vel(t, kc=k_cells):
            # Stream function psi = (1 / (2*pi*kc)^2) * sin(2pi kc x) * sin(2pi kc y) * A
            # |Dv| ~ A everywhere? Wait: Obs58 Stage k swaps boxes of side 1/kc with velocity ~ 1/kc -> |Dv| ~ 1!
            A = 0.5 / (2.0 * np.pi * kc)
            vx = A * (2.0 * np.pi * kc) * np.sin(2.0 * np.pi * kc * X) * np.cos(2.0 * np.pi * kc * Y)
            vy = -A * (2.0 * np.pi * kc) * np.cos(2.0 * np.pi * kc * X) * np.sin(2.0 * np.pi * kc * Y)
            return vx, vy

        run_3d_flow(f"Obs58_k={k_cells}_vx", obs58_vel, f_vx, n_t=24, C_mu=1.0, inhom_bc=True)
        run_3d_flow(f"Obs58_k={k_cells}_bfly", obs58_vel, f_bfly, n_t=24, C_mu=1.0, inhom_bc=True)


if __name__ == "__main__":
    test_sweeping_and_inhom_bc()
    test_full_3d_minibox_and_obs58()

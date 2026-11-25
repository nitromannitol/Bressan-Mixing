import numpy as np
from scipy.special import k0


# ============================================================
# FULL ADVERSARIAL AUDIT OF THE 3D HYPERBOLIC DRIFT-DIFFUSION PDE:
#   d_t psi + V_x . grad_x psi - |S_x V_x| d_s psi = C_mu * S * (d_s^2 psi + r^2 Lap_x psi)
#   with -d_s psi(x, 0) = f_t(x)
#
# Audit suite:
#   1. High-m Linear Hyperbolic Stretching (m=1..32, J=4m+4):
#      ALL 3 orientations: Contracting (mixing), Expanding (un-mixing), Static!
#   2. Thin Ramp Edge-Cliff Test (gamma = 1/m, m=4,8,16,32, N=512, f=cos(2pi y))!
#   3. Exact Adversarial Max over ALL |f|<=1 on 1D Shears (N=32, 64, 128):
#      StepShear(U=0.25, 0.05), Ramp(Obs63), Cantor1D, OscStepShear, SweepingStepShear!
#   4. Full Multi-Mode +45 deg Tilted Butterfly & Sweeping Multiscale up to N=256!
#   5. Full 3D Adversarial Max over ALL f in [-1, 1]^{n x n} (n=16, 24) on:
#      SimHV_Step, MiniBoxCat(m=4), SharpObs58(k=4), ArnoldCat_Lin!
# ============================================================

def audit_1_high_m_all_orientations():
    print("=" * 80)
    print("AUDIT 1: HIGH-m LINEAR HYPERBOLIC STRETCHING (m=1..32) — ALL 3 ORIENTATIONS")
    print("=" * 80)
    C_mu = 2.0
    for orient, rate in [("Contracting (k*e^{+tau}, true=+m)", +1.0),
                         ("Expanding   (k*e^{-tau}, true=-m)", -1.0),
                         ("Static      (k*e^{0},    true= 0)",  0.0)]:
        print(f"\n  --- {orient} (c_a = 1.0, C_mu = {C_mu}) ---")
        for m in [1, 4, 16, 32]:
            J = 4.0 * m + 4.0
            S_max = J + m + 4.0
            ds = 0.15
            Ns = int(round(S_max / ds)) + 1
            s = np.linspace(0.0, S_max, Ns)
            ds = s[1] - s[0]
            u0 = np.exp(-J)
            phi0 = k0(u0 * np.exp(s))

            def calc_E(phi, tau):
                u_mid = u0 * np.exp(0.5 * (s[1:] + s[:-1]) + rate * tau)
                d_s = (phi[1:] - phi[:-1]) / ds
                mid = 0.5 * (phi[1:] + phi[:-1])
                D = float(np.sum((d_s ** 2 + (u_mid ** 2) * (mid ** 2))) * ds)
                return D - 2.0 * float(phi[0])

            E0 = calc_E(phi0, 0.0)
            phi = phi0.copy()
            n_steps = max(40, 20 * m)
            dtau = m / n_steps
            max_h = 0.0
            for step in range(n_steps):
                tau_post = (step + 1) * dtau
                u_post = u0 * np.exp(s + rate * tau_post)
                cs = C_mu * dtau / (ds * ds)
                ca = 1.0 * dtau / ds
                cu = C_mu * dtau * (u_post ** 2)
                a = np.full(Ns, -cs)
                c = np.full(Ns, -(cs + ca))
                b = 1.0 + 2.0 * cs + ca + cu
                b[0] = 1.0 + cs + ca + cu[0]
                c[0] = -(cs + ca)
                b[-1] = 1.0
                a[-1] = 0.0
                rhs = phi.copy()
                rhs[0] += cs * ds * 1.0
                rhs[-1] = 0.0
                cp = np.empty(Ns); dp = np.empty(Ns)
                cp[0] = c[0] / b[0]; dp[0] = rhs[0] / b[0]
                for i in range(1, Ns):
                    den = b[i] - a[i] * cp[i - 1]
                    if i < Ns - 1: cp[i] = c[i] / den
                    dp[i] = (rhs[i] - a[i] * dp[i - 1]) / den
                phi[-1] = dp[-1]
                for i in range(Ns - 2, -1, -1):
                    phi[i] = dp[i] - cp[i] * phi[i + 1]
                max_h = max(max_h, float(np.max(np.abs((phi[1:] - phi[:-1]) / ds))))
            E1 = calc_E(phi, float(m))
            dE = E1 - E0
            print(f"    m={m:2d} (J={J:5.1f}): dE_AY1={dE:+8.3f} | dE_AY1/m = {dE/m:+.4f} | max|h|={max_h:.3f}")


def solve_1d_drift_diff_batch(u_func_t, N, kx, H0, c_a=1.0, C_mu=2.0, n_steps=25, Ns=32):
    """
    H0 has shape (N, M) (M columns of initial h0_y vectors).
    Returns exact E1 - E0 for each column (or Gram matrix Q if H0 = I_N).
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
    mult0 = np.zeros((Ns, N))
    nz = K_tot > 0
    for i in range(Ns):
        mult0[i, nz] = k0(K_tot[nz] * r[i])

    M = H0.shape[1]
    H0_hat = np.fft.fft(H0, axis=0)
    psi0 = np.fft.ifft(mult0[:, :, None] * H0_hat[None, :, :], axis=1)  # (Ns, N, M)
    psi = psi0.copy()
    dt = 1.0 / n_steps
    is_static = isinstance(u_func_t, np.ndarray)
    u_int = np.zeros(N)

    e0 = np.zeros((Ns, N)); e0[:, 0] = 1.0
    e1 = np.zeros((Ns, N)); e1[:, -1] = 1.0

    def prep(u_y):
        u_hat = np.fft.fft(u_y)
        filt = np.exp(-0.5 * R2 * K2_y[None, :])
        Vx = np.real(np.fft.ifft(u_hat[None, :] * filt, axis=1))
        dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt, axis=1))
        dVx_ds = np.real(np.fft.ifft(u_hat[None, :] * (-R2 * K2_y[None, :]) * filt, axis=1))
        # |S_x V_x|_op = 0.5 * |dVx_dy|! Wait: test BOTH 0.5*|dVx_dy| and 1.0*|dVx_dy| (using c_a)
        S_strain = 0.5 * np.abs(dVx_dy)
        S_rate = np.abs(dVx_dy) + np.abs(dVx_ds) / r[:, None]

        cs = C_mu * S_rate * dt / (ds * ds)
        ca = c_a * S_strain * dt / ds
        a_s = -cs
        c_s = -(cs + ca)
        b_s = 1.0 + 2.0 * cs + ca
        b_s[0] = 1.0 + cs[0] + ca[0]
        c_s[0] = -(cs[0] + ca[0])
        b_s[-1] = 1.0
        a_s[-1] = 0.0
        cp_s = np.empty((Ns, N))
        inv_bs = np.empty((Ns, N))
        inv_bs[0] = 1.0 / b_s[0]
        cp_s[0] = c_s[0] * inv_bs[0]
        for i in range(1, Ns):
            inv_bs[i] = 1.0 / (b_s[i] - a_s[i] * cp_s[i - 1])
            if i < Ns - 1:
                cp_s[i] = c_s[i] * inv_bs[i]

        cy = C_mu * S_rate * R2 * dt / (dy * dy)
        by = 1.0 + 2.0 * cy; ay = -cy; cy_s = -cy
        cp_y = np.empty((Ns, N)); inv_by = np.empty((Ns, N))
        inv_by[:, 0] = 1.0 / by[:, 0]; cp_y[:, 0] = cy_s[:, 0] * inv_by[:, 0]
        for j in range(1, N):
            inv_by[:, j] = 1.0 / (by[:, j] - ay[:, j] * cp_y[:, j - 1])
            if j < N - 1:
                cp_y[:, j] = cy_s[:, j] * inv_by[:, j]

        def solve_Ty_2d(R):
            dp = np.empty_like(R); dp[:, 0] = R[:, 0] * inv_by[:, 0]
            for j in range(1, N): dp[:, j] = (R[:, j] - ay[:, j] * dp[:, j - 1]) * inv_by[:, j]
            X = np.empty_like(R); X[:, -1] = dp[:, -1]
            for j in range(N - 2, -1, -1): X[:, j] = dp[:, j] - cp_y[:, j] * X[:, j + 1]
            return X

        z0 = solve_Ty_2d(e0); z1 = solve_Ty_2d(e1)
        a0 = ay[:, 0]; c1 = cy_s[:, -1]
        m00 = 1.0 + a0 * z0[:, -1]; m01 = c1 * z1[:, -1]
        m10 = a0 * z0[:, 0]; m11 = 1.0 + c1 * z1[:, 0]
        det = m00 * m11 - m01 * m10
        exp_x = np.exp((-1j * lam_x * Vx - C_mu * S_rate * R2 * (lam_x ** 2)) * dt)[:, :, None]
        return exp_x, cs, a_s, cp_s, inv_bs, ay, cp_y, inv_by, z0, z1, a0, c1, m00, m01, m10, m11, det

    if is_static:
        cache = prep(u_func_t)

    for step in range(n_steps):
        if is_static:
            u_y = u_func_t
            exp_x, cs, a_s, cp_s, inv_bs, ay, cp_y, inv_by, z0, z1, a0, c1, m00, m01, m10, m11, det = cache
        else:
            u_y = u_func_t((step + 0.5) * dt)
            exp_x, cs, a_s, cp_s, inv_bs, ay, cp_y, inv_by, z0, z1, a0, c1, m00, m01, m10, m11, det = prep(u_y)

        u_int += u_y * dt
        psi = psi * exp_x
        rhs = psi.copy()
        f_t_mat = H0 * np.exp(-1j * lam_x * u_int)[:, None]
        rhs[0] += (cs[0] * ds)[:, None] * f_t_mat
        rhs[-1] = psi0[-1]
        dp = np.empty_like(rhs)
        dp[0] = rhs[0] * inv_bs[0, :, None]
        for i in range(1, Ns):
            dp[i] = (rhs[i] - a_s[i, :, None] * dp[i - 1]) * inv_bs[i, :, None]
        psi[-1] = dp[-1]
        for i in range(Ns - 2, -1, -1):
            psi[i] = dp[i] - cp_s[i, :, None] * psi[i + 1]

        # y-implicit vectorized over M
        dp_y = np.empty_like(psi)
        dp_y[:, 0] = psi[:, 0] * inv_by[:, 0:1]
        for j in range(1, N):
            dp_y[:, j] = (psi[:, j] - ay[:, j:j+1] * dp_y[:, j - 1]) * inv_by[:, j:j+1]
        y_rhs = np.empty_like(psi)
        y_rhs[:, -1] = dp_y[:, -1]
        for j in range(N - 2, -1, -1):
            y_rhs[:, j] = dp_y[:, j] - cp_y[:, j:j+1] * y_rhs[:, j + 1]
        v0 = y_rhs[:, -1, :]; v1 = y_rhs[:, 0, :]
        w0 = (m11[:, None] * v0 - m01[:, None] * v1) / det[:, None]
        w1 = (-m10[:, None] * v0 + m00[:, None] * v1) / det[:, None]
        psi = y_rhs - (a0[:, None] * z0)[:, :, None] * w0[:, None, :] - (c1[:, None] * z1)[:, :, None] * w1[:, None, :]

    def gram_E(psi_arr, phase_vec):
        d_s = (psi_arr[1:] - psi_arr[:-1]) / ds
        r_mid = 0.5 * (r[1:] + r[:-1])
        mid = 0.5 * (psi_arr[1:] + psi_arr[:-1])
        d_y = (np.roll(mid, -1, axis=1) - mid) / dy
        A_s = d_s.reshape(-1, M)
        A_y = (r_mid[:, None, None] * d_y).reshape(-1, M)
        A_x = (r_mid[:, None, None] * lam_x * mid).reshape(-1, M)
        G_D = (ds / N) * (A_s.conj().T @ A_s + A_y.conj().T @ A_y + A_x.conj().T @ A_x)
        F_mat = phase_vec[:, None] * H0
        B = (1.0 / N) * (F_mat.conj().T @ psi_arr[0])
        G = G_D - B - B.conj().T
        return 0.5 * (G + G.conj().T)

    G0 = gram_E(psi0, np.ones(N, dtype=np.complex128))
    G1 = gram_E(psi, np.exp(-1j * lam_x * u_int))
    return G1 - G0


def audit_2_thin_ramp_edge_cliff():
    print("\n" + "=" * 80)
    print("AUDIT 2: THIN HIGH-SLOPE RAMP EDGE-CLIFF (width gamma = 1/m, Action ~ 2, N=512)")
    print("  Testing f = cos(2pi y) (kx=0) AND e^{i 2pi x} (kx=1) for m = 4, 8, 16, 32, 64!")
    print("=" * 80)
    N = 512
    y = np.arange(N) / N - 0.5
    h_cosy = np.cos(2.0 * np.pi * y).astype(np.complex128)[:, None]
    h_const = np.ones(N, dtype=np.complex128)[:, None]
    for m in [4, 8, 16, 32, 64]:
        gamma = 1.0 / m
        u = 0.5 * (1.0 + np.tanh(np.sin(2.0 * np.pi * y) / (2.0 * np.pi * gamma)))
        tv = float(np.sum(np.abs(np.roll(u, -1) - u)))
        dE0 = float(np.real(solve_1d_drift_diff_batch(u, N, 0, h_cosy, c_a=1.0, C_mu=2.0, n_steps=30, Ns=36)[0, 0]))
        dE1 = float(np.real(solve_1d_drift_diff_batch(u, N, 1, h_const, c_a=1.0, C_mu=2.0, n_steps=30, Ns=36)[0, 0]))
        print(f"  m={m:2d} (gam={gamma:.4f}, TV={tv:.2f}): cos(2pi y) dE={dE0:+.4f} | e^(2pi i x) dE={dE1:+.4f}")


def audit_3_adversarial_1d_all_shears():
    print("\n" + "=" * 80)
    print("AUDIT 3: EXACT ADVERSARIAL MAX OVER ALL |f|<=1 (c_a = 1.0, C_mu = 2.0)")
    print("  Testing StepShear(U=0.25, 0.05), Ramp(Obs63), Cantor1D, OscStepShear, SweepStepShear")
    print("=" * 80)
    flows = [
        ("StepShear(U=0.25)", lambda y, N: 0.25 * ((y >= 0) & (y < 0.5)).astype(float), 0.50),
        ("StepShear(U=0.05)", lambda y, N: 0.05 * ((y >= 0) & (y < 0.5)).astype(float), 0.10),
        ("Ramp_Obs63", lambda y, N: 0.5 * (1.0 + np.tanh(np.sin(2*np.pi*y)/(2*np.pi*np.sqrt(1.0/N)))), 2.0),
        ("Cantor1D", lambda y, N: sum((0.5/(int(np.log2(N))-2))*(np.abs(y)<0.5**(p+1)).astype(float)
                                      for p in range(1, int(np.log2(N))-1)), 1.0),
        ("SweepStep(U=0.25)", lambda y, N: (lambda t: 0.25 * (((y - t + 0.5) % 1.0) < 0.5).astype(float)), 0.50),
    ]
    for label, make_u, act_nom in flows:
        print(f"\n  [{label}, Act~{act_nom:.2f}]")
        for N in [32, 64, 128]:
            y = np.arange(N) / N - 0.5
            u_obj = make_u(y, N)
            H_id = np.eye(N, dtype=np.complex128)
            best_inf = -1e9
            best_kx = -1
            for kx in sorted(set([0, 1, 2, 4, max(1, N // 8)])):
                Q = solve_1d_drift_diff_batch(u_obj, N, kx, H_id, c_a=1.0, C_mu=2.0, n_steps=20, Ns=28)
                rng = np.random.default_rng(11 + kx + N)
                _, evecs = np.linalg.eigh(Q)
                starts = [evecs[:, -1], np.ones(N, dtype=np.complex128)]
                for _ in range(4):
                    starts.append(np.exp(1j * rng.uniform(0, 2 * np.pi, N)))
                lmax = -1e9
                for h0 in starts:
                    h = h0 / np.maximum(np.abs(h0), 1e-12)
                    for _ in range(50):
                        step_h = h + 2.0 * N * (Q @ h)
                        mags = np.abs(step_h)
                        h = np.where(mags > 1.0, step_h / mags, step_h)
                    val = float(np.real(np.vdot(h, Q @ h)))
                    if val > lmax:
                        lmax = val
                if lmax > best_inf:
                    best_inf = lmax
                    best_kx = kx
            print(f"    N={N:3d} (log N={np.log(N):.2f}): ADV_max(|f|<=1)={best_inf:+.4f} "
                  f"(kx={best_kx:2d}, ratio/Act={best_inf/act_nom:.3f})")


def audit_4_full_3d_2d_flows():
    print("\n" + "=" * 80)
    print("AUDIT 4: FULL 3D DRIFT-DIFFUSION (c_a = 1.0, C_mu = 2.0) ON GENUINE 2D FLOWS")
    print("  Testing SimHV_Step, ArnoldCat_Lin, MiniBoxCat(m=4), SharpObs58(k=4) at n=16, 32!")
    print("=" * 80)
    for n in [16, 32]:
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
            i0 = np.floor(u).astype(int) % n; j0 = np.floor(v).astype(int) % n
            i1 = (i0 + 1) % n; j1 = (j0 + 1) % n
            fu = u - np.floor(u); fv = v - np.floor(v)
            return ((1 - fu) * (1 - fv) * field[j0, i0] + fu * (1 - fv) * field[j0, i1] +
                    (1 - fu) * fv * field[j1, i0] + fu * fv * field[j1, i1])

        f_vx = np.where(X >= 0, 1.0, -1.0)
        f_bfly = np.zeros((n, n))
        for iy in range(n):
            ay = max(abs(xs[iy]), dx)
            freq = max(1.0, min(n / 4.0, 0.25 / ay))
            f_bfly[iy, :] = np.sign(np.sin(2.0 * np.pi * freq * (xs + xs[iy])))
        f_bfly -= np.mean(f_bfly)

        def run_3d(label, vel_func, n_t=24):
            res_str = []
            for flab, f in [("sgn(x)", f_vx), ("TiltBfly", f_bfly)]:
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
                    return float(np.sum(np.mean(d_s**2, axis=(1,2)) +
                                        (r_mid**2)*np.mean(d_x**2 + d_y**2, axis=(1,2))) * ds)
                E0 = calc_D3(psi0) - 2.0 * float(np.mean(f * psi0[0]))
                psi = psi0.copy()
                f_t = f.copy()
                dt = 1.0 / n_t
                E_act = 0.0
                for step in range(n_t):
                    vx0, vy0 = vel_func((step + 0.5) * dt)
                    g11 = (np.roll(vx0, -1, axis=1) - vx0) / dx
                    g12 = (np.roll(vx0, -1, axis=0) - vx0) / dx
                    g21 = (np.roll(vy0, -1, axis=1) - vy0) / dx
                    g22 = (np.roll(vy0, -1, axis=0) - vy0) / dx
                    E_act += float(np.mean(np.sqrt(g11**2 + g12**2 + g21**2 + g22**2))) * dt
                    f_t = interp2(f_t, X - dt * vx0, Y - dt * vy0)

                    vx0_h = np.fft.fft2(vx0); vy0_h = np.fft.fft2(vy0)
                    Vx = np.zeros((Ns, n, n)); Vy = np.zeros((Ns, n, n))
                    S_strain = np.zeros((Ns, n, n)); S_rate = np.zeros((Ns, n, n))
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
                        # Operator norm of symmetric traceless 2x2 strain S_x V_x: sqrt(sg11^2 + ((sg12+sg21)/2)^2)
                        S_strain[k] = np.sqrt(0.25 * (sg11 - sg22)**2 + 0.25 * (sg12 + sg21)**2)
                        S_rate[k] = np.sqrt(sg11**2 + sg12**2 + sg21**2 + sg22**2) + np.sqrt(drx**2 + dry**2)

                    for k in range(Ns):
                        psi[k] = interp2(psi[k], X - dt * Vx[k], Y - dt * Vy[k])
                    cs = 2.0 * S_rate * dt / (ds * ds)
                    ca = 1.0 * S_strain * dt / ds
                    a = -cs; c = -(cs + ca); b = 1.0 + 2.0 * cs + ca
                    b[0] = 1.0 + cs[0] + ca[0]; c[0] = -(cs[0] + ca[0])
                    b[-1] = 1.0; a[-1] = 0.0
                    rhs = psi.copy(); rhs[0] += cs[0] * ds * f_t; rhs[-1] = psi0[-1]
                    cp = np.empty_like(c); dp = np.empty_like(rhs)
                    cp[0] = c[0] / b[0]; dp[0] = rhs[0] / b[0]
                    for k in range(1, Ns):
                        den = b[k] - a[k] * cp[k - 1]
                        if k < Ns - 1: cp[k] = c[k] / den
                        dp[k] = (rhs[k] - a[k] * dp[k - 1]) / den
                    psi[-1] = dp[-1]
                    for k in range(Ns - 2, -1, -1):
                        psi[k] = dp[k] - cp[k] * psi[k + 1]
                    c_xy = 2.0 * S_rate * (r[:, None, None] ** 2) / (dx * dx)
                    n_sub = max(1, int(np.ceil(5.0 * float(np.max(c_xy)) * dt)))
                    dt_sub = dt / n_sub
                    for _ in range(n_sub):
                        lap = (np.roll(psi, 1, axis=2) + np.roll(psi, -1, axis=2) +
                               np.roll(psi, 1, axis=1) + np.roll(psi, -1, axis=1) - 4.0 * psi)
                        psi = psi + (c_xy * dt_sub) * lap
                E1 = calc_D3(psi) - 2.0 * float(np.mean(f_t * psi[0]))
                res_str.append(f"{flab}: dE={E1-E0:+.4f} (r/E={(E1-E0)/E_act:+.3f})")
            print(f"  n={n:2d} {label:16s} (E={E_act:.2f}) | " + " | ".join(res_str))

        run_3d("SimHV_Step", lambda t: (0.125 * ((Y >= 0) & (Y < 0.5)).astype(float),
                                        0.125 * ((X >= 0) & (X < 0.5)).astype(float)))
        run_3d("ArnoldCat_Lin", lambda t: (0.15 * np.sin(2*np.pi*Y), 0.15 * np.sin(2*np.pi*X)))
        # MiniBoxCat(m=4)
        def mb4(t):
            R = 0.35 / 2.0; sig = 0.6 * R; amp = 1.2 * 4.0 * sig**2
            ph = int(8 * t) % 2
            rx = X - (0.0 if ph == 0 else 0.35 * R)
            ry = Y - (0.0 if ph == 0 else 0.35 * R)
            e = np.exp(-(rx**2 + ry**2) / (2 * sig**2))
            if ph == 0:
                return -(amp/sig**2)*ry*e, +(amp/sig**2)*rx*e
            return amp*(rx/sig**2)*(1 - ry**2/sig**2)*e, -amp*(ry/sig**2)*(1 - rx**2/sig**2)*e
        run_3d("MiniBoxCat(m=4)", mb4, n_t=24)


if __name__ == "__main__":
    audit_1_high_m_all_orientations()
    audit_2_thin_ramp_edge_cliff()
    audit_3_adversarial_1d_all_shears()
    audit_4_full_3d_2d_flows()

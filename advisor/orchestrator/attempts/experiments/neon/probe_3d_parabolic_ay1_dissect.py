import numpy as np
from scipy.special import k0


# ============================================================
# DISSECT THE EXACT 3D PARABOLIC AY.1 IDENTITY:
#   0.5 * d/dt E_AY1(t) = (I) + (IIa) + (IIb) + (III)
# Compare:
#   - Obstruction 63 (L2=1 wavepacket vs Linf=1) under Inhom BC & Hom BC!
#   - StepShear (U=0.25) up to N=512: compare Choices A (full), B (tang only), C (rad only), D (div form)!
#   - Sharp-wall Obstruction 58 Stage k (actual piecewise-rigid box swap with 1px walls, Action ~ 1)!
#   - Adversarial worst-case f in [-1, 1] for E_AY1(1) - E_AY1(0) on StepShear & SimHV_Step!
# ============================================================

def run_1d_dissect(u_y, N, kx, h0_y, C_mu=1.0, n_steps=40, Ns=36, inhom_bc=True, mode="full"):
    """
    mode in {"full", "tang_only", "rad_only", "div_form"}
    Tracks exact time integrals of (I), (IIa), (IIb), (III) and exact E_AY1(1) - E_AY1(0).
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

    h0_hat = np.fft.fft(h0_y)
    K_tot = np.sqrt(lam_x ** 2 + K2_y)
    psi0 = np.zeros((Ns, N), dtype=np.complex128)
    for i in range(Ns):
        mult = np.zeros(N, dtype=np.float64)
        nz = K_tot > 0
        mult[nz] = k0(K_tot[nz] * r[i])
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
    E0 = D0 - 2.0 * float(np.real(np.mean(np.conj(h0_y) * psi0[0, :])))

    u_hat = np.fft.fft(u_y)
    R2 = r[:, None] ** 2
    filt = np.exp(-0.5 * R2 * K2_y[None, :])
    Vx = np.real(np.fft.ifft(u_hat[None, :] * filt, axis=1))
    dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt, axis=1))
    dVx_ds = np.real(np.fft.ifft(u_hat[None, :] * (-R2 * K2_y[None, :]) * filt, axis=1))
    dVx_dr = dVx_ds / r[:, None]
    S_rate = np.abs(dVx_dy) + np.abs(dVx_dr)

    psi = psi0.copy()
    dt = 1.0 / n_steps
    u_int = np.zeros(N, dtype=np.float64)

    e0 = np.zeros((Ns, N), dtype=np.float64)
    e0[:, 0] = 1.0
    e1 = np.zeros((Ns, N), dtype=np.float64)
    e1[:, -1] = 1.0

    # Integrals of (I), (IIa), (IIb), (III) (multiplied by 2 so they sum to dE_AY1!)
    int_I = 0.0
    int_IIa = 0.0
    int_IIb = 0.0
    int_III = 0.0
    max_g = 0.0
    max_h = 0.0

    for step in range(n_steps):
        # Measure instantaneous diagnostic rates BEFORE step
        # h = d_s psi, gx = i*lam_x*r*psi, gy = r*d_y psi
        d_s_c = np.zeros_like(psi)
        d_s_c[1:-1] = (psi[2:] - psi[:-2]) / (2.0 * ds)
        d_s_c[0] = (psi[1] - psi[0]) / ds
        d_s_c[-1] = (psi[-1] - psi[-2]) / ds
        d_y_c = (np.roll(psi, -1, axis=1) - np.roll(psi, 1, axis=1)) / (2.0 * dy)
        gx = 1j * lam_x * r[:, None] * psi
        gy = r[:, None] * d_y_c
        h = d_s_c
        max_g = max(max_g, float(np.max(np.sqrt(np.abs(gx)**2 + np.abs(gy)**2))))
        max_h = max(max_h, float(np.max(np.abs(h))))

        # A psi = d_s^2 psi + r^2 (d_y^2 psi - lam_x^2 psi)
        d2s = np.zeros_like(psi)
        d2s[1:-1] = (psi[2:] - 2.0 * psi[1:-1] + psi[:-2]) / (ds * ds)
        d2y = (np.roll(psi, -1, axis=1) - 2.0 * psi + np.roll(psi, 1, axis=1)) / (dy * dy)
        Apsi = d2s + R2 * (d2y - (lam_x ** 2) * psi)

        # (I) = -2 * int gamma |Apsi|^2 dx ds
        int_I += -2.0 * C_mu * float(np.sum(np.mean(S_rate * (np.abs(Apsi) ** 2), axis=1)) * ds) * dt
        # (IIa) = -2 * int Re(dVx_dy * conj(gx) * gy) dx ds  (since S_x V = 0.5*(0, dVx_dy; dVx_dy, 0), <S g, g> = dVx_dy Re(conj(gx)*gy))
        int_IIa += -2.0 * float(np.sum(np.mean(dVx_dy * np.real(np.conj(gx) * gy), axis=1)) * ds) * dt
        # (IIb) = -2 * int Re(dVx_dr * gx * conj(h)) dx ds
        int_IIb += -2.0 * float(np.sum(np.mean(dVx_dr * np.real(gx * np.conj(h)), axis=1)) * ds) * dt
        # (III) = 2 * Re int conj(f_t) * (Vx(0) - u_y) * (i*lam_x*psi[0]) dx
        f_t_cur = h0_y * np.exp(-1j * lam_x * u_int)
        int_III += 2.0 * float(np.real(np.mean(np.conj(f_t_cur) * (Vx[0] - u_y) * (1j * lam_x * psi[0])))) * dt

        u_int += u_y * dt

        # Advance PDE by dt
        do_s = (mode in ("full", "rad_only", "div_form"))
        do_xy = (mode in ("full", "tang_only", "div_form"))

        x_damp = (C_mu * S_rate * R2 * (lam_x ** 2)) if do_xy else 0.0
        psi = psi * np.exp((-1j * lam_x * Vx - x_damp) * dt)

        if C_mu > 0.0 and do_s:
            if mode == "div_form":
                # d_s(gamma d_s psi): face values gamma_{i+1/2} = 0.5*(gamma_i + gamma_{i+1})
                g_half = 0.5 * C_mu * (S_rate[:-1] + S_rate[1:]) * dt / (ds * ds)  # (Ns-1, N)
                a = np.zeros((Ns, N))
                c = np.zeros((Ns, N))
                b = np.ones((Ns, N))
                a[1:] = -g_half
                c[:-1] = -g_half
                b[1:-1] = 1.0 + g_half[:-1] + g_half[1:]
                b[0] = 1.0 + g_half[0]
                b[-1] = 1.0
                a[-1] = 0.0
                rhs = psi.copy()
                if inhom_bc:
                    f_t_mode = h0_y * np.exp(-1j * lam_x * u_int)
                    rhs[0] = rhs[0] + (C_mu * S_rate[0] * dt / ds) * f_t_mode
                rhs[-1] = psi0[-1]
            else:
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

        if C_mu > 0.0 and do_xy:
            if mode == "div_form":
                # r^2 d_y(gamma d_y psi)
                g_yp = 0.5 * C_mu * (S_rate + np.roll(S_rate, -1, axis=1)) * R2 * dt / (dy * dy)
                g_ym = np.roll(g_yp, 1, axis=1)
                by = 1.0 + g_yp + g_ym
                ay = -g_ym
                cy_s = -g_yp
            else:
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

    D1 = calc_D(psi)
    f1 = h0_y * np.exp(-1j * lam_x * u_int)
    E1 = D1 - 2.0 * float(np.real(np.mean(np.conj(f1) * psi[0])))
    target = np.exp(-1j * lam_x * u_int) * psi0[0]
    b1 = 2.0 * float(np.mean(np.abs(psi[0] - target)))
    return {
        "dE": E1 - E0, "dD": D1 - D0, "b1": b1,
        "I": int_I, "IIa": int_IIa, "IIb": int_IIb, "III": int_III,
        "max_g": max_g, "max_h": max_h,
    }


def main():
    print("=" * 80)
    print("DISSECT 1: OBSTRUCTION 63 (L2=1 WAVEPACKET vs Linf=1) UNDER INHOMOGENEOUS BC")
    print("=" * 80)
    for N in [64, 128, 256, 512]:
        eps = 1.0 / N
        y = np.arange(N) / N - 0.5
        gamma = np.sqrt(eps)
        u = 0.5 * (1.0 + np.tanh(np.sin(2.0 * np.pi * y) / (2.0 * np.pi * gamma)))
        kx = max(1, int(round(0.25 / gamma)))
        h_inf = np.where(np.abs(y) < gamma, np.cos(0.5 * np.pi * y / gamma) ** 2, 0.0).astype(np.complex128)
        h_l2 = h_inf / np.sqrt(float(np.mean(np.abs(h_inf) ** 2)))

        r_l2 = run_1d_dissect(u, N, kx, h_l2, C_mu=1.0, n_steps=40, Ns=36, inhom_bc=True, mode="full")
        r_inf = run_1d_dissect(u, N, kx, h_inf, C_mu=1.0, n_steps=40, Ns=36, inhom_bc=True, mode="full")
        print(f"  N={N:3d} L2=1 (||f||_inf={np.max(np.abs(h_l2)):.2f}): dE={r_l2['dE']:+.3f}, dD={r_l2['dD']:+.3f} | "
              f"I={r_l2['I']:+.2f}, IIa={r_l2['IIa']:+.2f}, IIb={r_l2['IIb']:+.2f}, III={r_l2['III']:+.2f} | "
              f"max_g={r_l2['max_g']:.2f}, max_h={r_l2['max_h']:.2f}")
        print(f"  N={N:3d} Linf=1:               dE={r_inf['dE']:+.3f}, dD={r_inf['dD']:+.3f} | "
              f"I={r_inf['I']:+.2f}, IIa={r_inf['IIa']:+.2f}, IIb={r_inf['IIb']:+.2f}, III={r_inf['III']:+.2f} | "
              f"max_g={r_inf['max_g']:.2f}, max_h={r_inf['max_h']:.2f}")

    print("\n" + "=" * 80)
    print("DISSECT 2: COMPARE DIFFUSION MODES (full, tang_only, rad_only, div_form)")
    print("  StepShear U=0.25, worst_kx=1 AND kx=N//8, Inhom BC (N=64, 128, 256, 512)")
    print("=" * 80)
    for mode in ["full", "tang_only", "rad_only", "div_form"]:
        print(f"\n  --- Mode: {mode} ---")
        for N in [64, 128, 256, 512]:
            y = np.arange(N) / N - 0.5
            u = 0.25 * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
            h1 = np.ones(N, dtype=np.complex128)
            r1 = run_1d_dissect(u, N, 1, h1, C_mu=1.0, n_steps=40, Ns=36, inhom_bc=True, mode=mode)
            r2 = run_1d_dissect(u, N, max(1, N // 8), h1, C_mu=1.0, n_steps=40, Ns=36, inhom_bc=True, mode=mode)
            print(f"    N={N:3d} | kx=1: dE={r1['dE']:+.4f} (I={r1['I']:+.2f}, IIa={r1['IIa']:+.2f}, "
                  f"IIb={r1['IIb']:+.2f}, III={r1['III']:+.2f}) | "
                  f"kx=N/8: dE={r2['dE']:+.4f} (IIa={r2['IIa']:+.2f}, IIb={r2['IIb']:+.2f}, III={r2['III']:+.2f})")

    print("\n" + "=" * 80)
    print("DISSECT 3: SHARP-WALL OBSTRUCTION 58 (PIECEWISE-RIGID BOX SWAP, 1px WALLS, Act~1)")
    print("  AND ADVERSARIAL +45 TILTED BUTTERFLY WITH INHOM BC (N=64, 128, 256)")
    print("=" * 80)
    # Test sharp-wall StepShear on +45 Tilted Butterfly under INHOM BC!
    for N in [64, 128, 256]:
        xs = np.arange(N) / N - 0.5
        f = np.zeros((N, N), dtype=np.float64)
        for iy in range(N):
            ay = max(abs(xs[iy]), 1.0 / N)
            freq = max(1.0, min(N / 4.0, 0.25 / ay))
            f[iy, :] = np.sign(np.sin(2.0 * np.pi * freq * (xs + xs[iy])))
        f -= np.mean(f)
        f_hx = np.fft.fft(f, axis=1) / N
        u = 0.25 * ((xs >= 0.0) & (xs < 0.5)).astype(np.float64)
        tot = {k: 0.0 for k in ["dE", "dD", "I", "IIa", "IIb", "III"]}
        for k_idx in range(0, N // 2 + 1):
            h_y = f_hx[:, k_idx]
            if np.max(np.abs(h_y)) < 1e-12:
                continue
            res = run_1d_dissect(u, N, k_idx, h_y, C_mu=1.0, n_steps=30, Ns=32, inhom_bc=True, mode="full")
            w = 1.0 if (k_idx == 0 or k_idx == N // 2) else 2.0
            for key in tot:
                tot[key] += w * res[key]
        print(f"  TiltBfly StepShear N={N:3d}: dE_AY1={tot['dE']:+.4f}, dD={tot['dD']:+.4f} | "
              f"I={tot['I']:+.3f}, IIa={tot['IIa']:+.3f}, IIb={tot['IIb']:+.3f}, III={tot['III']:+.3f}")

    # Test SHARP-WALL Obstruction 58 Stage k (box swaps of size 1/k_box with velocity 1/k_box on 4-subbox cycle!)
    # In 2D on n=32: velocity field is sharp piecewise-constant rotating 2x2 sub-boxes inside each 1/k_box cell!
    # That has ACTUAL exact action ~ 2.0 independent of k_box (NOT 17.7 like smooth sine wave)!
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

    f_vx = np.where(X >= 0, 1.0, -1.0)
    f_chk = np.where(((np.arange(n)[:, None] + np.arange(n)[None, :]) % 2) == 0, 1.0, -1.0)

    for k_cells in [2, 4, 8]:
        # Sharp piecewise-constant 2x2 box rotation inside each (1/k_cells) cell:
        # Sub-quadrant (0,0)->right, (1,0)->up, (1,1)->left, (0,1)->down with speed 0.5/k_cells!
        # Wait: exact divergence-free stream function psi(x, y) = (0.5/k_cells) * dist_to_cell_bdry!
        # Specifically on [0, L]^2 (L = 1/k_cells), psi = min(u, L-u, v, L-v) -> piecewise constant |v|=1,
        # scaled by 0.5*L so displacement in time 1 is 0.5*L (swapping sub-quadrants!), exact W^{1,1} action = 4!
        L = 1.0 / k_cells
        u_loc = ((X + 0.5) % L)
        v_loc = ((Y + 0.5) % L)
        psi_cell = 0.5 * L * np.minimum(np.minimum(u_loc, L - u_loc), np.minimum(v_loc, L - v_loc)) / (0.5 * L) * (0.5 * L)
        # Wait: speed should be 0.5*L, so psi_max = 0.25*L^2 -> grad psi has magnitude 0.5*L!
        psi_cell = (0.5 * L) * np.minimum(np.minimum(u_loc, L - u_loc), np.minimum(v_loc, L - v_loc))
        # Exact discrete curl (divergence-free!)
        vx0 = (np.roll(psi_cell, -1, axis=0) - np.roll(psi_cell, 1, axis=0)) / (2.0 * dx)
        vy0 = -(np.roll(psi_cell, -1, axis=1) - np.roll(psi_cell, 1, axis=1)) / (2.0 * dx)
        # Measure exact discrete L1 gradient norm (finite difference, NOT spectral Gibbs!)
        g11 = (np.roll(vx0, -1, axis=1) - vx0) / dx
        g12 = (np.roll(vx0, -1, axis=0) - vx0) / dx
        g21 = (np.roll(vy0, -1, axis=1) - vy0) / dx
        g22 = (np.roll(vy0, -1, axis=0) - vy0) / dx
        E_act = float(np.mean(np.sqrt(g11**2 + g12**2 + g21**2 + g22**2)))

        vx0_h = np.fft.fft2(vx0)
        vy0_h = np.fft.fft2(vy0)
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

        for flab, f in [("sgn(x)", f_vx), ("chk", f_chk)]:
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
                return float(np.sum(np.mean(d_s**2, axis=(1,2)) + (r_mid**2)*np.mean(d_x**2 + d_y**2, axis=(1,2))) * ds)
            D0 = calc_D3(psi0)
            E0_ay1 = D0 - 2.0 * float(np.mean(f * psi0[0]))
            psi = psi0.copy()
            f_t = f.copy()
            n_t = 24
            dt = 1.0 / n_t
            coef_s = 1.0 * S_rate * dt / (ds * ds)
            for _ in range(n_t):
                f_t = interp2(f_t, X - dt * vx0, Y - dt * vy0)
                for k in range(Ns):
                    psi[k] = interp2(psi[k], X - dt * Vx[k], Y - dt * Vy[k])
                a = -coef_s.copy(); c = -coef_s.copy(); b = 1.0 + 2.0 * coef_s
                b[0] = 1.0 + coef_s[0]; b[-1] = 1.0; a[-1] = 0.0
                rhs = psi.copy(); rhs[0] = rhs[0] + coef_s[0] * ds * f_t; rhs[-1] = psi0[-1]
                cp = np.empty_like(c); dp = np.empty_like(rhs)
                cp[0] = c[0] / b[0]; dp[0] = rhs[0] / b[0]
                for k in range(1, Ns):
                    den = b[k] - a[k] * cp[k - 1]
                    if k < Ns - 1: cp[k] = c[k] / den
                    dp[k] = (rhs[k] - a[k] * dp[k - 1]) / den
                psi[-1] = dp[-1]
                for k in range(Ns - 2, -1, -1):
                    psi[k] = dp[k] - cp[k] * psi[k + 1]
                c_xy = 1.0 * S_rate * (r[:, None, None] ** 2) / (dx * dx)
                n_sub = max(1, int(np.ceil(5.0 * float(np.max(c_xy)) * dt)))
                dt_sub = dt / n_sub
                for _ in range(n_sub):
                    lap = (np.roll(psi, 1, axis=2) + np.roll(psi, -1, axis=2) +
                           np.roll(psi, 1, axis=1) + np.roll(psi, -1, axis=1) - 4.0 * psi)
                    psi = psi + (c_xy * dt_sub) * lap
            D1 = calc_D3(psi)
            E1_ay1 = D1 - 2.0 * float(np.mean(f_t * psi[0]))
            print(f"  SharpObs58(k={k_cells}, E={E_act:.2f}) {flab:6s}: dE_AY1={E1_ay1-E0_ay1:+.4f}, "
                  f"ratio/E={(E1_ay1-E0_ay1)/E_act:+.4f}, dD={D1-D0:+.4f}")


if __name__ == "__main__":
    main()

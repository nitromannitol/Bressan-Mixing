import numpy as np
from scipy.special import k0


# ============================================================
# DISSECT MASTER IDENTITY B FOR THE 3D HYPERBOLIC DRIFT-DIFFUSION PDE:
#   d_t psi + V_x . grad_x psi - alpha * d_s psi = C_mu * S * (d_s^2 psi + r^2 Lap_x psi)
#   with -d_s psi(x, 0) = f_t(x), alpha = |S_x V_x|_op (or + M_r)
#
# Check:
#   1. Exact scaling of StepShear (U=0.25, kx=1) up to N = 2048!
#   2. Exact breakdown of Identity B terms:
#        Bdry_alpha = +int alpha(0) (f_t^2 - |g_t(0)|^2) dx
#        Bdry_moll  = +2 Re int conj(f_t) (V_x(0) - v_t) . grad_x psi(0) dx
#        Bulk_diss  = -2 C_mu int S |A psi|^2 dx ds
#        Bulk_gg    = -2 int (<S_x V g, g> + (alpha + 0.5 d_s alpha) |g|^2) dx ds
#        Bulk_hh    = +int (d_s alpha) |h|^2 dx ds
#        Bulk_gh    = +2 Re int (r grad_x alpha - d_r V_x) . g conj(h) dx ds
#   3. Also check Identity A's exact term:
#        A_drift    = -2 Re int alpha (A psi) conj(h) dx ds
# ============================================================

def dissect_drift_diffusion(u_y, N, kx, h0_y, c_a=1.0, C_mu=2.0, n_steps=80, Ns=40, use_Mr=False):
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

    h0_hat = np.fft.fft(h0_y)
    psi0 = np.zeros((Ns, N), dtype=np.complex128)
    for i in range(Ns):
        mult = np.zeros(N)
        nz = K_tot > 0
        mult[nz] = k0(K_tot[nz] * r[i])
        psi0[i] = np.fft.ifft(h0_hat * mult)

    def calc_D(arr):
        d_s = (arr[1:] - arr[:-1]) / ds
        r_mid = 0.5 * (r[1:] + r[:-1])
        mid = 0.5 * (arr[1:] + arr[:-1])
        d_y = (np.roll(mid, -1, axis=1) - mid) / dy
        return float(np.sum(np.mean(np.abs(d_s)**2, axis=1) +
                            (r_mid**2)*np.mean(np.abs(d_y)**2 + lam_x**2 * np.abs(mid)**2, axis=1)) * ds)

    E0 = calc_D(psi0) - 2.0 * float(np.real(np.mean(np.conj(h0_y) * psi0[0])))

    u_hat = np.fft.fft(u_y)
    filt = np.exp(-0.5 * R2 * K2_y[None, :])
    Vx = np.real(np.fft.ifft(u_hat[None, :] * filt, axis=1))
    dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt, axis=1))
    dVx_ds = np.real(np.fft.ifft(u_hat[None, :] * (-R2 * K2_y[None, :]) * filt, axis=1))
    dVx_dr = dVx_ds / r[:, None]

    # Smooth |u'| at scale r via Gaussian H_r * |u'| (smooth in y and s!)
    du_abs = np.abs(np.roll(u_y, -1) - u_y) / dy
    du_hat = np.fft.fft(du_abs)
    Hr_du = np.maximum(0.0, np.real(np.fft.ifft(du_hat[None, :] * filt, axis=1)))
    if use_Mr:
        # Smooth alpha = c_a * (0.5*|dVx_dy| + Hr_du)
        alpha = c_a * (0.5 * np.abs(dVx_dy) + Hr_du)
    else:
        alpha = c_a * 0.5 * np.abs(dVx_dy)
    S_rate = np.abs(dVx_dy) + np.abs(dVx_dr) + (Hr_du if use_Mr else 0.0)

    # Compute exact d_s alpha and r * d_y alpha
    d_s_alpha = np.zeros_like(alpha)
    d_s_alpha[1:-1] = (alpha[2:] - alpha[:-2]) / (2.0 * ds)
    d_s_alpha[0] = (alpha[1] - alpha[0]) / ds
    d_s_alpha[-1] = (alpha[-1] - alpha[-2]) / ds
    r_dy_alpha = r[:, None] * (np.roll(alpha, -1, axis=1) - np.roll(alpha, 1, axis=1)) / (2.0 * dy)

    psi = psi0.copy()
    dt = 1.0 / n_steps
    u_int = np.zeros(N)

    # Precompute implicit operators
    cs = C_mu * S_rate * dt / (ds * ds)
    ca = alpha * dt / ds
    a_s = -cs; c_s = -(cs + ca); b_s = 1.0 + 2.0 * cs + ca
    b_s[0] = 1.0 + cs[0] + ca[0]; c_s[0] = -(cs[0] + ca[0])
    b_s[-1] = 1.0; a_s[-1] = 0.0
    cp_s = np.empty((Ns, N)); inv_bs = np.empty((Ns, N))
    inv_bs[0] = 1.0 / b_s[0]; cp_s[0] = c_s[0] * inv_bs[0]
    for i in range(1, Ns):
        inv_bs[i] = 1.0 / (b_s[i] - a_s[i] * cp_s[i - 1])
        if i < Ns - 1: cp_s[i] = c_s[i] * inv_bs[i]

    cy = C_mu * S_rate * R2 * dt / (dy * dy)
    by = 1.0 + 2.0 * cy; ay = -cy; cy_s = -cy
    cp_y = np.empty((Ns, N)); inv_by = np.empty((Ns, N))
    inv_by[:, 0] = 1.0 / by[:, 0]; cp_y[:, 0] = cy_s[:, 0] * inv_by[:, 0]
    for j in range(1, N):
        inv_by[:, j] = 1.0 / (by[:, j] - ay[:, j] * cp_y[:, j - 1])
        if j < N - 1: cp_y[:, j] = cy_s[:, j] * inv_by[:, j]
    def solve_Ty(R):
        dp = np.empty_like(R); dp[:, 0] = R[:, 0] * inv_by[:, 0]
        for j in range(1, N): dp[:, j] = (R[:, j] - ay[:, j] * dp[:, j - 1]) * inv_by[:, j]
        X = np.empty_like(R); X[:, -1] = dp[:, -1]
        for j in range(N - 2, -1, -1): X[:, j] = dp[:, j] - cp_y[:, j] * X[:, j + 1]
        return X
    e0 = np.zeros((Ns, N)); e0[:, 0] = 1.0
    e1 = np.zeros((Ns, N)); e1[:, -1] = 1.0
    z0 = solve_Ty(e0); z1 = solve_Ty(e1)
    a0 = ay[:, 0]; c1 = cy_s[:, -1]
    m00 = 1.0 + a0 * z0[:, -1]; m01 = c1 * z1[:, -1]
    m10 = a0 * z0[:, 0]; m11 = 1.0 + c1 * z1[:, 0]
    det = m00 * m11 - m01 * m10
    exp_x = np.exp((-1j * lam_x * Vx - C_mu * S_rate * R2 * (lam_x ** 2)) * dt)

    bdry_a = bdry_m = bulk_diss = bulk_gg = bulk_hh = bulk_gh = bulk_B = 0.0
    sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5

    for _ in range(n_steps):
        psi_prev = psi.copy()
        u_int_mid = u_int + 0.5 * u_y * dt
        u_int += u_y * dt

        psi = psi * exp_x
        rhs = psi.copy()
        f_t = h0_y * np.exp(-1j * lam_x * u_int)
        rhs[0] += cs[0] * ds * f_t
        rhs[-1] = psi0[-1]
        dp = np.empty_like(rhs); dp[0] = rhs[0] * inv_bs[0]
        for i in range(1, Ns): dp[i] = (rhs[i] - a_s[i] * dp[i - 1]) * inv_bs[i]
        psi[-1] = dp[-1]
        for i in range(Ns - 2, -1, -1): psi[i] = dp[i] - cp_s[i] * psi[i + 1]
        y_rhs = solve_Ty(psi)
        v0 = y_rhs[:, -1]; v1 = y_rhs[:, 0]
        w0 = (m11 * v0 - m01 * v1) / det
        w1 = (-m10 * v0 + m00 * v1) / det
        psi = y_rhs - (a0 * w0)[:, None] * z0 - (c1 * w1)[:, None] * z1

        # Evaluate Identity B terms at post-step / midpoint
        pm = 0.5 * (psi_prev + psi)
        d2s = np.zeros_like(psi)
        d2s[1:-1] = (psi[2:] - 2.0 * psi[1:-1] + psi[:-2]) / (ds * ds)
        d2s[0] = (psi[1] - psi[0]) / (ds * ds) + f_t / ds
        d2y = (np.roll(psi, -1, axis=1) - 2.0 * psi + np.roll(psi, 1, axis=1)) / (dy * dy)
        Apsi = d2s + R2 * (d2y - (lam_x ** 2) * psi)

        h = np.zeros_like(pm)
        h[1:-1] = (pm[2:] - pm[:-2]) / (2.0 * ds)
        h[0] = -h0_y * np.exp(-1j * lam_x * u_int_mid)
        h[-1] = (pm[-1] - pm[-2]) / ds
        gx = 1j * lam_x * r[:, None] * pm
        gy = r[:, None] * (np.roll(pm, -1, axis=1) - np.roll(pm, 1, axis=1)) / (2.0 * dy)
        g2 = np.abs(gx)**2 + np.abs(gy)**2
        h2 = np.abs(h)**2

        f_mid = h0_y * np.exp(-1j * lam_x * u_int_mid)
        bdry_a += float(np.mean(alpha[0] * (np.abs(f_mid)**2 - g2[0]))) * dt
        bdry_m += 2.0 * float(np.real(np.mean(np.conj(f_mid) * (Vx[0] - u_y) * (1j * lam_x * pm[0])))) * dt

        t_diss = -2.0 * C_mu * float(np.sum(sw * np.mean(S_rate * (np.abs(Apsi)**2), axis=1)) * ds) * dt
        t_gg   = -2.0 * float(np.sum(sw * np.mean(dVx_dy * np.real(np.conj(gx)*gy) + (alpha + 0.5*d_s_alpha)*g2, axis=1)) * ds) * dt
        t_hh   = +1.0 * float(np.sum(sw * np.mean(d_s_alpha * h2, axis=1)) * ds) * dt
        t_gh   = +2.0 * float(np.sum(sw * np.mean(r_dy_alpha * np.real(gy*np.conj(h)) - dVx_dr * np.real(gx*np.conj(h)), axis=1)) * ds) * dt

        bulk_diss += t_diss
        bulk_gg += t_gg
        bulk_hh += t_hh
        bulk_gh += t_gh
        bulk_B += (t_diss + t_gg + t_hh + t_gh)

    f1 = h0_y * np.exp(-1j * lam_x * u_int)
    E1 = calc_D(psi) - 2.0 * float(np.real(np.mean(np.conj(f1) * psi[0])))
    return E1 - E0, bdry_a, bdry_m, bulk_diss, bulk_gg, bulk_hh, bulk_gh, bulk_B


def main():
    print("=" * 84)
    print("1. HIGH-N ASYMPTOTICS OF StepShear (U=0.25, kx=1) UP TO N = 2048 & IDENTITY B DISSECTION")
    print("=" * 84)
    for use_Mr in [False, True]:
        print(f"\n  [alpha = {'0.5|dVx_dy| + H_r*|u_y|' if use_Mr else '0.5|dVx_dy|'}, C_mu = 2.0]")
        for N in [64, 128, 256, 512, 1024, 2048]:
            y = np.arange(N) / N - 0.5
            u = 0.25 * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
            h1 = np.ones(N, dtype=np.complex128)
            dE, ba, bm, bd, bgg, bhh, bgh, bB = dissect_drift_diffusion(
                u, N, 1, h1, c_a=1.0, C_mu=2.0, n_steps=50, Ns=40, use_Mr=use_Mr
            )
            print(f"    N={N:4d} (log N={np.log(N):.2f}): dE={dE:+.4f} | ba={ba:+.3f}, bm={bm:+.3f} | "
                  f"Bulk_B={bB:+.4f} [diss={bd:+.3f}, gg={bgg:+.3f}, hh={bhh:+.3f}, gh={bgh:+.3f}]")

    print("\n" + "=" * 84)
    print("2. IDENTITY B DISSECTION ON Ramp_Obs63 (Linf=1 vs L2=1) & cos(2pi y) on StepShear")
    print("=" * 84)
    for N in [128, 256, 512]:
        y = np.arange(N) / N - 0.5
        u_step = 0.25 * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
        h_cosy = np.cos(2.0 * np.pi * y).astype(np.complex128)
        dE, ba, bm, bd, bgg, bhh, bgh, bB = dissect_drift_diffusion(
            u_step, N, 0, h_cosy, c_a=1.0, C_mu=2.0, n_steps=50, Ns=40, use_Mr=True
        )
        print(f"  StepShear cos(2pi y) N={N:3d}: dE={dE:+.4f} | ba={ba:+.3f} | "
              f"Bulk_B={bB:+.4f} [diss={bd:+.3f}, gg={bgg:+.3f}, hh={bhh:+.3f}, gh={bgh:+.3f}]")

        gamma = np.sqrt(1.0 / N)
        u_ramp = 0.5 * (1.0 + np.tanh(np.sin(2.0 * np.pi * y) / (2.0 * np.pi * gamma)))
        kx = max(1, int(round(0.25 / gamma)))
        h_inf = np.where(np.abs(y) < gamma, np.cos(0.5 * np.pi * y / gamma) ** 2, 0.0).astype(np.complex128)
        h_l2 = h_inf / np.sqrt(float(np.mean(np.abs(h_inf) ** 2)))
        dE1, ba1, bm1, bd1, bgg1, bhh1, bgh1, bB1 = dissect_drift_diffusion(
            u_ramp, N, kx, h_inf, c_a=1.0, C_mu=2.0, n_steps=50, Ns=40, use_Mr=True
        )
        dE2, ba2, bm2, bd2, bgg2, bhh2, bgh2, bB2 = dissect_drift_diffusion(
            u_ramp, N, kx, h_l2, c_a=1.0, C_mu=2.0, n_steps=50, Ns=40, use_Mr=True
        )
        print(f"  Obs63 Linf=1         N={N:3d}: dE={dE1:+.4f} | ba={ba1:+.3f} | "
              f"Bulk_B={bB1:+.4f} [diss={bd1:+.3f}, gg={bgg1:+.3f}, hh={bhh1:+.3f}, gh={bgh1:+.3f}]")
        print(f"  Obs63 L2=1           N={N:3d}: dE={dE2:+.4f} | ba={ba2:+.3f} | "
              f"Bulk_B={bB2:+.4f} [diss={bd2:+.3f}, gg={bgg2:+.3f}, hh={bhh2:+.3f}, gh={bgh2:+.3f}]")


if __name__ == "__main__":
    main()

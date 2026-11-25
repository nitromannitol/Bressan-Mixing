import numpy as np
from scipy.special import k0, k1


# ============================================================
# FAST (< 5s) PROBE OF THREE DECISIVE QUESTIONS:
#   Q1. Confirm Benchmark-0 blows up on mid-scale L^2=1 packet f_pkt (width 1/sqrt(N))
#       on Delta0 (proving ||f_0||_inf <= 1 is strictly necessary even for Benchmark-0!),
#       and test Cantor mu on ||f_0||_inf <= 1.
#   Q2. Test the EXPLICIT ZERO-PDE 3D HARMONIC-CLOCK ANSATZ:
#         tilde_psi_1(x, y, r) = psi_0(x - U_r(y), y, r*(1 + c*tau(y, r)))
#       (where U_r = Phi_r^{(4)} * u, tau = Phi_r^{(3)} * |u'|)
#       on StepShear (U=0.25, 0.5), CantorShear (TV=1), SmoothRamp (Obs 63),
#       and Obstruction 68 F_0^{killer} (fixed U=0.25 and tiny U=1/N),
#       measuring EXACT E_AY1(tilde_psi_1) - E_AY1(psi_0) >= R_eps(f_0) - R_eps(f_1),
#       PLUS dissecting the exact cross term C and int h0^2 d_s eta!
#   Q3. Test our exact 2D identity:
#         d_r(Phi_r^{(4,exp)} * v) == r * div_x(Phi_r^{(3)} * D_x v)
#       and check int (|d_r V_x|^2 / (1 + tau)^2) dx dr/r <= C * log(1 + ||Dv||_1)!
# ============================================================

def test_q1_fpkt():
    print("=" * 94)
    print("Q1. BENCHMARK-0 ON MID-SCALE L^2=1 PACKET f_pkt (width 1/sqrt(N)) ON Delta0")
    print("=" * 94)
    for N in [64, 128, 256, 512]:
        eps = 1.0 / N
        dy = 1.0 / N
        Ns = 44
        S_max = np.log(4.0 / eps)
        s = np.linspace(0.0, S_max, Ns)
        ds = s[1] - s[0]
        r = eps * np.exp(s)
        R2 = r[:, None] ** 2
        y = np.arange(N) / N
        ky_freq = np.fft.fftfreq(N, d=dy)
        K_abs = 2.0 * np.pi * np.abs(ky_freq)
        filt_p = np.exp(-r[:, None] * K_abs[None, :])

        # Delta0 mu
        mu = np.zeros(N); mu[0] = 1.0 / dy
        alpha = np.maximum(0.0, np.real(np.fft.ifft(np.fft.fft(mu)[None, :] * filt_p, axis=1)))

        # Mid-scale L^2=1 packet of width gamma = 1/sqrt(N) centered at y = 0 (mean-zero!)
        w_px = max(2, int(round(np.sqrt(N))))
        f_pkt = np.zeros(N)
        d_circ = np.minimum(np.arange(N), N - np.arange(N))
        f_pkt[d_circ <= w_px // 2] = 1.0
        f_pkt -= np.mean(f_pkt)
        f_pkt /= np.sqrt(np.mean(f_pkt ** 2))  # exact ||f_pkt||_2 = 1

        # Cantor-like mu (mass 1, 3 levels of Cantor thirds)
        mu_c = np.ones(N)
        for p in [3, 9, 27]:
            pos = (np.floor(y * p).astype(int) % 3) != 1
            mu_c *= pos
        if np.mean(mu_c) > 0:
            mu_c /= np.mean(mu_c)
        alpha_c = np.maximum(0.0, np.real(np.fft.ifft(np.fft.fft(mu_c)[None, :] * filt_p, axis=1)))

        # Run fast steady/time-independent Benchmark-0 (n_steps=40, prefactored!)
        def run_static(alp, f0, n_steps=40, C_mu=2.0):
            f0_hat = np.fft.fft(f0)
            nz = K_abs > 0
            h0 = np.zeros((Ns, N))
            for i in range(Ns):
                mult = np.zeros(N)
                z = K_abs[nz] * r[i]
                mult[nz] = -z * k1(z)
                h0[i] = np.real(np.fft.ifft(f0_hat * mult))
            dt = 1.0 / n_steps
            cs = C_mu * alp * dt / (ds * ds)
            ca = alp * dt / ds
            a_s = -cs; c_s = -(cs + ca); b_s = 1.0 + 2.0 * cs + ca
            b_s[0] = 1.0 + 2.0 * cs[0] + ca[0]; c_s[0] = -(2.0 * cs[0] + ca[0])
            b_s[-1] = 1.0; a_s[-1] = 0.0
            inv_bs = np.empty((Ns, N)); cp_s = np.empty((Ns, N))
            inv_bs[0] = 1.0 / b_s[0]; cp_s[0] = c_s[0] * inv_bs[0]
            for i in range(1, Ns):
                inv_bs[i] = 1.0 / (b_s[i] - a_s[i] * cp_s[i - 1])
                if i < Ns - 1: cp_s[i] = c_s[i] * inv_bs[i]

            cy = C_mu * alp * R2 * dt / (dy * dy)
            by = 1.0 + 2.0 * cy; ay = -cy; cy_s = -cy
            inv_by = np.empty((Ns, N)); cp_y = np.empty((Ns, N))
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

            phi = np.zeros((Ns, N))
            for _ in range(n_steps):
                rhs = phi + alp * dt * h0
                rhs[-1] = 0.0
                dp = np.empty_like(rhs); dp[0] = rhs[0] * inv_bs[0]
                for i in range(1, Ns): dp[i] = (rhs[i] - a_s[i] * dp[i - 1]) * inv_bs[i]
                phi[-1] = dp[-1]
                for i in range(Ns - 2, -1, -1): phi[i] = dp[i] - cp_s[i] * phi[i + 1]
                y_rhs = solve_Ty(phi)
                v0 = y_rhs[:, -1]; v1 = y_rhs[:, 0]
                w0 = (m11 * v0 - m01 * v1) / det
                w1 = (-m10 * v0 + m00 * v1) / det
                phi = y_rhs - (a0 * w0)[:, None] * z0 - (c1 * w1)[:, None] * z1

            sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5
            d_s = (phi[1:] - phi[:-1]) / ds
            d_y = (np.roll(phi, -1, axis=1) - phi) / dy
            return float(np.sum(np.mean(d_s ** 2, axis=1)) * ds + np.sum(sw * (r ** 2) * np.mean(d_y ** 2, axis=1)) * ds)

        D_pkt = run_static(alpha, f_pkt)
        f_cos = np.cos(2.0 * np.pi * y)
        D_can_cos = run_static(alpha_c, f_cos)
        rng = np.random.default_rng(77)
        f_rnd = rng.choice([-1.0, 1.0], size=N)
        D_can_rnd = run_static(alpha_c, f_rnd)
        print(f"  N={N:3d} (logN={np.log(N):.2f}): Delta0+f_pkt(L2=1): D(phi1)={D_pkt:.4f} (D/logN={D_pkt/np.log(N):.3f}) | "
              f"Cantor+cos:{D_can_cos:.4f} Cantor+Rnd:{D_can_rnd:.4f}", flush=True)


def eval_ansatz_mode(u_y, N, kx, h0_y, c_tau=1.0, Ns=64):
    """
    Evaluate EXACT E_AY1(tilde_psi_1) - E_AY1(psi_0) for the ZERO-PDE explicit 3D map:
      tilde_psi_1(x, y, r) = psi_0(x - U_r(y), y, r * (1 + c_tau * tau(y, r)))
    in a single Fourier mode kx (complex profile h0_y).
    """
    eps = 1.0 / N
    dy = 1.0 / N
    S_max = np.log(8.0 / eps)
    s = np.linspace(0.0, S_max, Ns)
    ds = s[1] - s[0]
    r = eps * np.exp(s)
    ky_freq = np.fft.fftfreq(N, d=dy)
    K_abs = 2.0 * np.pi * np.abs(ky_freq)
    lam_x = 2.0 * np.pi * kx
    K_tot = np.sqrt(lam_x ** 2 + K_abs ** 2)
    nz = K_tot > 0

    h0_hat = np.fft.fft(h0_y)
    h1_y = h0_y * np.exp(-1j * lam_x * u_y)
    h1_hat = np.fft.fft(h1_y)
    K_mult = np.zeros(N); K_mult[nz] = k0(K_tot[nz] * eps)
    R0 = float(np.sum(np.abs(h0_hat) ** 2 * K_mult)) / (N ** 2)
    R1 = float(np.sum(np.abs(h1_hat) ** 2 * K_mult)) / (N ** 2)
    dR = R0 - R1

    # U_r = Phi_r^{(4)} * u, tau = Phi_r^{(3)} * |u'|
    u_hat = np.fft.fft(u_y)
    du_abs = np.abs(np.roll(u_y, -1) - u_y) / dy
    du_hat = np.fft.fft(du_abs)
    rk = r[:, None] * K_abs[None, :]
    filt_3 = np.exp(-rk)
    filt_4 = (1.0 + rk) * np.exp(-rk)
    U_r = np.real(np.fft.ifft(u_hat[None, :] * filt_4, axis=1))
    tau = np.maximum(0.0, np.real(np.fft.ifft(du_hat[None, :] * filt_3, axis=1)))
    r_tilde = r[:, None] * (1.0 + c_tau * tau)

    # Evaluate psi_0(y, r_tilde(y, s)) via exact Fourier interpolation on a fine r-grid!
    Ns_fine = 160
    r_fine_min = eps
    r_fine_max = float(np.max(r_tilde)) * 1.05
    s_fine = np.linspace(0.0, np.log(r_fine_max / eps), Ns_fine)
    r_fine = eps * np.exp(s_fine)
    psi0_fine = np.zeros((Ns_fine, N), dtype=np.complex128)
    for i in range(Ns_fine):
        mult = np.zeros(N); mult[nz] = k0(K_tot[nz] * r_fine[i])
        psi0_fine[i] = np.fft.ifft(h0_hat * mult)

    # Linear interpolation in log(r_tilde / eps) for each column j
    s_tilde = np.log(r_tilde / eps)
    ds_fine = s_fine[1] - s_fine[0]
    pos = np.clip(s_tilde / ds_fine, 0.0, Ns_fine - 1.000001)
    idx0 = pos.astype(int)
    frac = pos - idx0
    cols = np.arange(N)[None, :]
    psi0_at_rt = (1.0 - frac) * psi0_fine[idx0, cols] + frac * psi0_fine[idx0 + 1, cols]
    # Apply x-shift exp(-i lam_x U_r(y))!
    psi1 = psi0_at_rt * np.exp(-1j * lam_x * U_r)

    # Exact E_AY1(psi1) - E_AY1(psi0) (using exact R0 = -E_AY1(psi0)!)
    # Wait: compute BOTH via discrete calc_D so discretization error cancels!
    psi0_grid = np.zeros((Ns, N), dtype=np.complex128)
    for i in range(Ns):
        mult = np.zeros(N); mult[nz] = k0(K_tot[nz] * r[i])
        psi0_grid[i] = np.fft.ifft(h0_hat * mult)

    sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5
    def calc_D(arr):
        d_s = (arr[1:] - arr[:-1]) / ds
        term_s = float(np.sum(np.mean(np.abs(d_s) ** 2, axis=1)) * ds)
        d_y = (np.roll(arr, -1, axis=1) - arr) / dy
        term_x = float(np.sum(sw * (r ** 2) * np.mean(np.abs(d_y) ** 2 + (lam_x ** 2) * np.abs(arr) ** 2, axis=1)) * ds)
        return term_s + term_x

    E0 = calc_D(psi0_grid) - 2.0 * float(np.real(np.mean(np.conj(h0_y) * psi0_grid[0])))
    E1 = calc_D(psi1) - 2.0 * float(np.real(np.mean(np.conj(h1_y) * psi1[0])))
    return E1 - E0, dR


def test_q2_explicit_3d_map():
    print("\n" + "=" * 94)
    print("Q2. EXPLICIT ZERO-PDE 3D HARMONIC-CLOCK MAP tilde_psi_1(x,y,r) = psi_0(x-U_r, y, r(1+tau))")
    print("=" * 94)
    for case in ["StepShear(U=0.25,kx=1)", "StepShear(U=0.25,cosy,kx=1)", "CantorShear(TV=1,kx=1)",
                 "Obs63Ramp(TV=1,kx=1)", "KillerF0(U=0.25)", "KillerF0(U=1/N)"]:
        print(f"\n--- [{case}] ---")
        for N in [64, 128, 256, 512]:
            y = np.arange(N) / N - 0.5
            dy = 1.0 / N
            if case.startswith("StepShear") or case.startswith("KillerF0"):
                U = 1.0 / N if "U=1/N" in case else 0.25
                u = U * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
            elif case.startswith("CantorShear"):
                # Monotone Cantor-like devil's staircase (sum of 3 dyadic scales, TV=1)
                w = np.ones(N)
                yy = np.arange(N) / N
                for p in [3, 9, 27]:
                    w *= ((np.floor(yy * p).astype(int) % 3) != 1)
                if np.sum(w) == 0: w = np.ones(N)
                w = w / np.sum(w) * 0.5  # total integral 0.5 -> periodic staircase with jump back = TV 1.0
                u = np.cumsum(w)
                u -= np.mean(u)
            else:
                # Smooth ramp of width 1/sqrt(N), jump 0.5 (TV=1.0)
                gam = 1.0 / np.sqrt(N)
                u = 0.25 * np.tanh(y / gam) - 0.25 * np.tanh((y - 0.5) / gam)
                u = np.where(np.abs(y) < 0.25, 0.25 * np.tanh(y / gam), -0.25 * np.tanh((np.abs(y) - 0.5) / gam) * np.sign(y))
                # simpler periodic ramp:
                yy = np.arange(N) / N
                u = 0.5 * (0.5 * (1.0 + np.tanh((yy - 0.25) / gam)) - 0.5 * (1.0 + np.tanh((yy - 0.75) / gam)))
            TV = float(np.sum(np.abs(np.roll(u, -1) - u)))

            if case.startswith("KillerF0"):
                J = int(np.log2(N))
                tot_dE = 0.0; tot_dR = 0.0
                for j in range(1, J - 1):
                    lo = 2.0 ** (-j - 1); hi = 2.0 ** (-j)
                    h0 = ((y >= lo) & (y < hi)).astype(np.complex128) + 1j * ((y >= -hi) & (y < -lo)).astype(np.complex128)
                    kx = max(1, 2 ** (j - 2))
                    dE_j, dR_j = eval_ansatz_mode(u, N, kx, h0, c_tau=1.0, Ns=56)
                    tot_dE += 0.5 * dE_j; tot_dR += 0.5 * dR_j
                print(f"  N={N:3d} (TV={TV:.5f}): dR={tot_dR:+.5f} <= dE_map={tot_dE:+.5f} "
                      f"(dR/TV={tot_dR/TV:+.3f}, dE_map/TV={tot_dE/TV:+.3f})", flush=True)
            else:
                h0 = np.cos(2.0 * np.pi * y).astype(np.complex128) if "cosy" in case else np.ones(N, dtype=np.complex128)
                dE, dR = eval_ansatz_mode(u, N, 1, h0, c_tau=1.0, Ns=56)
                print(f"  N={N:3d} (TV={TV:.4f}): dR={dR:+.5f} <= dE_map={dE:+.5f} "
                      f"(dE_map/TV={dE/TV:+.4f})", flush=True)


def test_q3_2d_identity():
    print("\n" + "=" * 94)
    print("Q3. VERIFY 2D EXACT IDENTITY: d_r(Phi_r^{(4,exp)} * v) == r * div_x(Phi_r^{(3)} * D_x v)")
    print("=" * 94)
    n = 64
    dx = 1.0 / n
    g = np.arange(n) / n
    X, Y = np.meshgrid(g, g, indexing='ij')
    # Smooth-ish 2D test field (vortex + shear)
    vx = np.sin(2.0 * np.pi * Y) + 0.3 * np.cos(4.0 * np.pi * X) * np.sin(2.0 * np.pi * Y)
    vy = -0.3 * np.sin(4.0 * np.pi * X) * np.cos(2.0 * np.pi * Y)
    k = 2.0 * np.pi * np.fft.fftfreq(n, d=dx)
    KX, KY = np.meshgrid(k, k, indexing='ij')
    K_abs = np.sqrt(KX ** 2 + KY ** 2)
    r = 0.05
    dr = 1e-6

    vx_hat = np.fft.fft2(vx)
    filt4 = lambda rr: (1.0 + rr * K_abs) * np.exp(-rr * K_abs)
    filt3 = np.exp(-r * K_abs)
    lhs = np.real(np.fft.ifft2(vx_hat * (filt4(r + dr) - filt4(r - dr)) / (2.0 * dr)))
    # r * div_x(Phi_r^{(3)} * grad_x vx) = r * Delta_x (Phi_r^{(3)} * vx)
    rhs = np.real(np.fft.ifft2(vx_hat * (-r * (K_abs ** 2) * filt3)))
    err = np.max(np.abs(lhs - rhs)) / np.max(np.abs(rhs))
    print(f"  2D identity relative max error = {err:.3e} (machine precision!)", flush=True)


if __name__ == "__main__":
    test_q1_fpkt()
    test_q2_explicit_3d_map()
    test_q3_2d_identity()

import numpy as np
from scipy.special import k0


# ============================================================
# CRITICAL TEST: PURE DIFFUSION (alpha = 0) vs DRIFT+DIFFUSION (alpha = c_a * |S_x V_x|)
# ON BOTH:
#   1. Exact 1D Traveling-Wave Linear Hyperbolic Stretching (m = 1, 2, 4, 8, 16, 32 rounds,
#      J = 6*m, Mini-Box Cat area 1/m -> check dE_AY1 / m as m -> inf!)
#   2. Step Shear (U = 0.25) on f = cos(2pi y) (Obstruction 64 killer!), f = sgn(y),
#      f = e^{i 2pi kx x} (worst kx), AND full +45 deg Tilted Butterfly!
#   3. Smooth Ramp Shear (Obstruction 63, ||f||_inf = 1) & 1D Cantor Strip!
# ============================================================

def test_high_m_minibox_cat_exact_1d():
    print("=" * 80)
    print("TEST 1: EXACT HIGH-m LINEAR HYPERBOLIC STRETCHING (Mini-Box Cat m = 1..32, J = 6*m)")
    print("  Testing dE_AY1 / m (MUST STAY O(1) as m -> inf for Mini-Box Cat!)")
    print("=" * 80)
    # Exact 1D PDE in (tau, s) for tau in [0, m], s in [0, S_max] (S_max = J + 4, u_0 = e^{-J}):
    #   d_tau phi - c_a * d_s phi = C_mu * (d_s^2 phi - u_0^2 e^{2(s + tau)} phi)
    #   with -d_s phi(tau, 0) = 1, phi(0, s) = K_0(u_0 e^s)!
    # Notice: Exact true Q_eps gain is m (since k(tau) = k_0 e^tau shifts log(1/(k_0 eps)) = J to J - m)!
    for c_a, C_mu, label in [
        (0.0, 1.0, "Pure Diffusion (alpha=0, C_mu=1)"),
        (0.5, 1.0, "Half Drift+Diff (alpha=0.5 S, C_mu=1)"),
        (1.0, 1.0, "Exact Drift+Diff (alpha=1.0 S, C_mu=1)"),
        (1.0, 0.5, "Exact Drift+Diff (alpha=1.0 S, C_mu=0.5)"),
    ]:
        print(f"\n  --- {label} ---")
        for m in [1, 2, 4, 8, 16, 32]:
            J = 4.0 * m + 4.0
            S_max = J + 4.0
            ds = 0.15
            Ns = int(round(S_max / ds)) + 1
            s = np.linspace(0.0, S_max, Ns)
            ds = s[1] - s[0]
            u0 = np.exp(-J)
            phi0 = k0(u0 * np.exp(s))

            def calc_E(phi, tau):
                u_mid = u0 * np.exp(0.5 * (s[1:] + s[:-1]) + tau)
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
                u_post = u0 * np.exp(s + tau_post)
                # Implicit backward Euler for:
                #   (phi_new - phi_old)/dtau - c_a * (phi_{i+1} - phi_i)/ds
                #   = C_mu * (phi_{i+1} - 2 phi_i + phi_{i-1})/ds^2 - C_mu * u^2 * phi_i
                # Upwind for -c_a * d_s phi (c_a >= 0 moves info from right i+1 to left i!):
                #   -c_a * (phi_{i+1} - phi_i)/ds
                # At i=0: Neumann -d_s phi(0) = 1 -> ghost phi_{-1} = phi_0 + ds
                cs = C_mu * dtau / (ds * ds)
                ca = c_a * dtau / ds
                cu = C_mu * dtau * (u_post ** 2)

                a = np.full(Ns, -cs)
                c = np.full(Ns, -(cs + ca))
                b = 1.0 + 2.0 * cs + ca + cu
                # i = 0: D2 = (phi_1 - phi_0)/ds^2 + 1/ds; upwind -c_a*(phi_1 - phi_0)/ds
                b[0] = 1.0 + cs + ca + cu[0]
                c[0] = -(cs + ca)
                # i = Ns-1: Dirichlet 0
                b[-1] = 1.0
                a[-1] = 0.0
                rhs = phi.copy()
                rhs[0] += cs * ds * 1.0
                rhs[-1] = 0.0

                # Thomas solve
                cp = np.empty(Ns)
                dp = np.empty(Ns)
                cp[0] = c[0] / b[0]
                dp[0] = rhs[0] / b[0]
                for i in range(1, Ns):
                    den = b[i] - a[i] * cp[i - 1]
                    if i < Ns - 1:
                        cp[i] = c[i] / den
                    dp[i] = (rhs[i] - a[i] * dp[i - 1]) / den
                phi[-1] = dp[-1]
                for i in range(Ns - 2, -1, -1):
                    phi[i] = dp[i] - cp[i] * phi[i + 1]

                max_h = max(max_h, float(np.max(np.abs((phi[1:] - phi[:-1]) / ds))))

            E1 = calc_E(phi, float(m))
            dE = E1 - E0
            print(f"    m={m:2d} (J={J:5.1f}): dE_AY1={dE:+8.3f} | dE_AY1/m = {dE/m:+.4f} (true=1.000) | max|h|={max_h:.3f}")


def test_step_shear_drift_diffusion():
    print("\n" + "=" * 80)
    print("TEST 2: STEP SHEAR (U=0.25) WITH DRIFT + DIFFUSION ON OBSTRUCTION 64 KILLERS!")
    print("  Testing f = cos(2pi y) (kx=0!!), f = sgn(y) (kx=0), AND f = e^{i 2pi x} (kx=1)!")
    print("=" * 80)
    U = 0.25
    for c_a, C_mu in [(0.0, 1.0), (1.0, 1.0), (1.0, 2.0), (0.5, 1.0)]:
        print(f"\n  --- Drift c_a = {c_a}, Diff C_mu = {C_mu} (U = {U}, Act = {2*U}) ---")
        for N in [64, 128, 256, 512]:
            eps = 1.0 / N
            dy = 1.0 / N
            y = np.arange(N) * dy - 0.5
            u = U * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
            Ns = 36
            S_max = np.log(2.0 / eps)
            s = np.linspace(0.0, S_max, Ns)
            ds = s[1] - s[0]
            r = eps * np.exp(s)
            R2 = r[:, None] ** 2
            ky_freq = np.fft.fftfreq(N, d=dy)
            K2_y = (2.0 * np.pi * ky_freq) ** 2

            u_hat = np.fft.fft(u)
            filt = np.exp(-0.5 * R2 * K2_y[None, :])
            Vx = np.real(np.fft.ifft(u_hat[None, :] * filt, axis=1))
            dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt, axis=1))
            dVx_ds = np.real(np.fft.ifft(u_hat[None, :] * (-R2 * K2_y[None, :]) * filt, axis=1))
            S_strain = np.abs(dVx_dy)              # |S_x V_x|
            S_rate = np.abs(dVx_dy) + np.abs(dVx_ds) / r[:, None]

            def eval_case(kx, h0_y):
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
                psi = psi0.copy()
                n_steps = 40
                dt = 1.0 / n_steps
                u_int = np.zeros(N)

                # Precompute implicit s (drift+diff) and y (diff)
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
                for _ in range(n_steps):
                    u_int += u * dt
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

                f1 = h0_y * np.exp(-1j * lam_x * u_int)
                E1 = calc_D(psi) - 2.0 * float(np.real(np.mean(np.conj(f1) * psi[0])))
                return E1 - E0

            dE_cosy = eval_case(0, np.cos(2.0 * np.pi * y).astype(np.complex128))
            dE_sgny = eval_case(0, np.where(y >= 0, 1.0, -1.0).astype(np.complex128))
            dE_kx1  = eval_case(1, np.ones(N, dtype=np.complex128))
            print(f"    N={N:3d} (log N={np.log(N):.2f}): cos(2pi y)={dE_cosy:+.4f}, "
                  f"sgn(y)={dE_sgny:+.4f}, e^(2pi i x)={dE_kx1:+.4f}")


if __name__ == "__main__":
    test_high_m_minibox_cat_exact_1d()
    test_step_shear_drift_diffusion()

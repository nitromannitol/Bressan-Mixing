import numpy as np
from scipy.special import k0


# ============================================================
# CRITICAL TEST OF F_0^{killer} (THE EXACT STRADDLING 90-DEGREE
# MULTI-SCALE DYADIC WAVE WITH ||F_0||_inf = 1):
#   F_0^{killer}(x, y) = sum_{j=1}^{J-2} [
#       1_{[2^{-j-1}, 2^{-j})}(y) * cos(2pi k_j x)
#     + 1_{[-2^{-j}, -2^{-j-1})}(y) * sin(2pi k_j x) ],   k_j = 2^{j-2}.
#
# In complex mode k_j:
#   cos(2pi k_j x) = Re(e^{2pi i k_j x}),  sin(2pi k_j x) = Re(-i e^{2pi i k_j x})
#   => complex y-profile h_0^{(j)}(y) = 1_{[r_j/2, r_j)}(y) - i * 1_{[-r_j, -r_j/2)}(y)
#   (and factor 0.5 on energy from Re(h e^{i kx x}) = 0.5*(h e^{i} + conj(h) e^{-i})!).
#
# Test BOTH:
#   1. EXACT dR_eps(F_0^{killer}) = R_eps(F_0) - R_eps(F_1)
#   2. 3D Hyperbolic Drift-Diffusion PDE dE_AY1(F_0^{killer})
# for:
#   (A) Fixed U = 0.25 (TV = 0.5) at N = 64..1024
#   (B) Tiny U = 1/N = eps (TV = 2/N) at N = 64..1024
#   (C) Intermediate U = 1/sqrt(N) (TV = 2/sqrt(N)) at N = 64..1024
# ============================================================

def run_mode(u_y, N, kx, h0_y, kernel='gaussian', c_a=1.0, C_mu=2.0, n_steps=80, Ns=44):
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
    K_tot = np.sqrt(lam_x ** 2 + K2_y)

    # Exact R_eps(f0) - R_eps(f1)
    h0_hat = np.fft.fft(h0_y)
    h1_y = h0_y * np.exp(-1j * lam_x * u_y)
    h1_hat = np.fft.fft(h1_y)
    nz = K_tot > 0
    K_mult = np.zeros(N)
    K_mult[nz] = k0(K_tot[nz] * eps)
    R0 = float(np.sum(np.abs(h0_hat) ** 2 * K_mult)) / (N ** 2)
    R1 = float(np.sum(np.abs(h1_hat) ** 2 * K_mult)) / (N ** 2)
    dR = R0 - R1

    psi0 = np.zeros((Ns, N), dtype=np.complex128)
    for i in range(Ns):
        mult = np.zeros(N)
        mult[nz] = k0(K_tot[nz] * r[i])
        psi0[i] = np.fft.ifft(h0_hat * mult)

    u_hat = np.fft.fft(u_y)
    du_abs = np.abs(np.roll(u_y, -1) - u_y) / dy
    du_hat = np.fft.fft(du_abs)

    if kernel == 'gaussian':
        filt_v = np.exp(-0.5 * R2 * K2_y[None, :])
        filt_a = filt_v
        dfilt_v_ds = -R2 * K2_y[None, :] * filt_v
    else:
        rk = r[:, None] * K_abs[None, :]
        filt_a = np.exp(-rk)
        filt_v = (1.0 + rk) * np.exp(-rk)
        dfilt_v_ds = -(rk ** 2) * np.exp(-rk)

    Vx = np.real(np.fft.ifft(u_hat[None, :] * filt_v, axis=1))
    dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt_v, axis=1))
    dVx_dr = np.real(np.fft.ifft(u_hat[None, :] * dfilt_v_ds, axis=1)) / r[:, None]
    Mr = np.maximum(0.0, np.real(np.fft.ifft(du_hat[None, :] * filt_a, axis=1)))
    alpha = c_a * (0.5 * np.abs(dVx_dy) + Mr)
    S_rate = np.abs(dVx_dy) + np.abs(dVx_dr) + Mr

    sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5
    def calc_D(arr):
        d_s = (arr[1:] - arr[:-1]) / ds
        term_s = float(np.sum(np.mean(np.abs(d_s) ** 2, axis=1)) * ds)
        d_y = (np.roll(arr, -1, axis=1) - arr) / dy
        term_x = float(np.sum(sw * (r ** 2) * np.mean(np.abs(d_y) ** 2 + (lam_x ** 2) * np.abs(arr) ** 2, axis=1)) * ds)
        return term_s + term_x

    E0 = calc_D(psi0) - 2.0 * float(np.real(np.mean(np.conj(h0_y) * psi0[0])))

    dt = 1.0 / n_steps
    cs = C_mu * S_rate * dt / (ds * ds)
    ca = alpha * dt / ds
    a_s = -cs; c_s = -(cs + ca); b_s = 1.0 + 2.0 * cs + ca
    b_s[0] = 1.0 + 2.0 * cs[0] + ca[0]; c_s[0] = -(2.0 * cs[0] + ca[0])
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

    psi = psi0.copy()
    u_int = np.zeros(N)
    for _ in range(n_steps):
        u_int += u_y * dt
        psi = psi * exp_x
        y_rhs = solve_Ty(psi)
        v0 = y_rhs[:, -1]; v1 = y_rhs[:, 0]
        w0 = (m11 * v0 - m01 * v1) / det
        w1 = (-m10 * v0 + m00 * v1) / det
        psi = y_rhs - (a0 * w0)[:, None] * z0 - (c1 * w1)[:, None] * z1
        rhs = psi.copy()
        f_t = h0_y * np.exp(-1j * lam_x * u_int)
        rhs[0] += (2.0 * cs[0]) * ds * f_t
        rhs[-1] = psi0[-1]
        dp = np.empty_like(rhs); dp[0] = rhs[0] * inv_bs[0]
        for i in range(1, Ns): dp[i] = (rhs[i] - a_s[i] * dp[i - 1]) * inv_bs[i]
        psi[-1] = dp[-1]
        for i in range(Ns - 2, -1, -1): psi[i] = dp[i] - cp_s[i] * psi[i + 1]

    f1 = h0_y * np.exp(-1j * lam_x * u_int)
    E1 = calc_D(psi) - 2.0 * float(np.real(np.mean(np.conj(f1) * psi[0])))
    return E1 - E0, dR


def main():
    print("=" * 96)
    print("STRADDLING 90-DEG MULTI-SCALE KILLER F_0^{killer} (||F_0||_inf = 1) ON StepShear")
    print("=" * 96)
    for regime in ["Fixed U=0.25", "Medium U=1/sqrt(N)", "Tiny U=1/N (eps)"]:
        print(f"\n--- [{regime}] ---")
        for N in [64, 128, 256, 512, 1024]:
            y = np.arange(N) / N - 0.5  # in [-0.5, 0.5)
            if regime == "Fixed U=0.25":
                U = 0.25
            elif regime == "Medium U=1/sqrt(N)":
                U = 1.0 / np.sqrt(N)
            else:
                U = 1.0 / N
            u = U * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
            TV = 2.0 * U
            J = int(np.log2(N))
            tot_dE = 0.0; tot_dR = 0.0
            for j in range(1, J - 1):
                lo = 2.0 ** (-j - 1)
                hi = 2.0 ** (-j)
                # Straddling y = 0 with 90-deg phase shift (try BOTH +i and -i to pick positive mixing!)
                h0 = ((y >= lo) & (y < hi)).astype(np.complex128) + 1j * ((y >= -hi) & (y < -lo)).astype(np.complex128)
                kx = max(1, 2 ** (j - 2))
                ns = max(50, min(300, int(np.ceil(2.0 * np.pi * kx * U / 0.25))))
                dE_j, dR_j = run_mode(u, N, kx, h0, kernel='poisson43', c_a=1.0, C_mu=2.0, n_steps=ns, Ns=40)
                tot_dE += 0.5 * dE_j
                tot_dR += 0.5 * dR_j
            print(f"  N={N:4d} (logN={np.log(N):.2f}, TV={TV:.5f}): "
                  f"dR={tot_dR:+.5f} (dR/TV={tot_dR/TV:+.3f}) <= "
                  f"dE={tot_dE:+.5f} (dE/TV={tot_dE/TV:+.3f}, dE/(TV*log(1/U))={tot_dE/(TV*max(1.0,np.log(1.0/U))):+.3f})",
                  flush=True)


if __name__ == "__main__":
    main()

import numpy as np
from scipy.special import k0


# ============================================================
# 1. TEST THE MULTI-SCALE DYADIC STRIP ADVERSARIAL KILLER:
#      F_0(x, y) = sum_{j=1}^{J-1} 1_{[2^{-j-1}, 2^{-j})}(y) * cos(2pi k_j x)
#    (supported strictly inside y in (0, 1/2) where u(y) = U is constant,
#     so ||F_0||_inf = 1 and TRUE dR_eps = 0!)
#    Since the modes k_j = 2^{j-1} are orthogonal in x, exact dE_AY1(F_0)
#    is the SUM over j of dE_AY1(f_0^{(j)})!
#    Test BOTH Gaussian kernel (H_r) AND Poisson-4/3 kernel (Phi_r^{(4)}, Phi_r^{(3)})
#    up to N = 1024!
#
# 2. TEST POISSON-4/3 KERNEL (where |d_s alpha| <= 2 alpha and |r grad alpha| <= 3/2 alpha
#    UNIFORMLY EVERYWHERE!) on StepShear, Obs63, and matched tiny-U!
# ============================================================

def solve_1d_fast(u_y, N, kx, h0_y, kernel='gaussian', c_a=1.0, C_mu=2.0, n_steps=80, Ns=48):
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

    h0_hat = np.fft.fft(h0_y)
    psi0 = np.zeros((Ns, N), dtype=np.complex128)
    for i in range(Ns):
        mult = np.zeros(N)
        nz = K_tot > 0
        mult[nz] = k0(K_tot[nz] * r[i])
        psi0[i] = np.fft.ifft(h0_hat * mult)

    u_hat = np.fft.fft(u_y)
    du_abs = np.abs(np.roll(u_y, -1) - u_y) / dy
    du_hat = np.fft.fft(du_abs)

    if kernel == 'gaussian':
        filt_v = np.exp(-0.5 * R2 * K2_y[None, :])
        filt_a = filt_v
        dfilt_v_ds = -R2 * K2_y[None, :] * filt_v
    elif kernel == 'poisson43':
        # 1D Fourier transform of 1D Cauchy/Poisson kernel (1/pi) r/(r^2+y^2) is exp(-r |k|)!
        # 1D Fourier transform of (2/pi) r^3/(r^2+y^2)^2 is (1 + r|k|) exp(-r |k|)!
        rk = r[:, None] * K_abs[None, :]
        filt_a = np.exp(-rk)
        filt_v = (1.0 + rk) * np.exp(-rk)
        dfilt_v_ds = -(rk ** 2) * np.exp(-rk)
    else:
        raise ValueError(kernel)

    Vx = np.real(np.fft.ifft(u_hat[None, :] * filt_v, axis=1))
    dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt_v, axis=1))
    dVx_ds = np.real(np.fft.ifft(u_hat[None, :] * dfilt_v_ds, axis=1))
    dVx_dr = dVx_ds / r[:, None]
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
    return E1 - E0


def main():
    print("=" * 90)
    print("1. MULTI-SCALE DYADIC STRIP KILLER F_0 = sum 1_{[2^{-j-1}, 2^{-j})}(y) cos(2pi k_j x)")
    print("   on StepShear (U = 0.25, TV = 0.5) -- TRUE dR_eps == 0!")
    print("=" * 90)
    for kernel in ['gaussian', 'poisson43']:
        print(f"\n  [Kernel = {kernel}]")
        for N in [64, 128, 256, 512, 1024]:
            y = np.arange(N) / N  # in [0, 1)
            u = 0.25 * (y < 0.5).astype(np.float64)
            J = int(np.log2(N))
            tot_dE = 0.0
            per_shell = []
            # Each mode cos(2pi k_j x) = 0.5*(e^{i} + e^{-i}), factor 0.5 on quadratic form!
            for j in range(1, J):
                lo = 2.0 ** (-j - 1)
                hi = 2.0 ** (-j)
                h0 = ((y >= lo) & (y < hi)).astype(np.complex128)
                kx = max(1, 2 ** (j - 2))
                # Use enough steps so 2pi * kx * 0.25 * dt <= 0.3
                ns = max(60, int(np.ceil(2.0 * np.pi * kx * 0.25 / 0.3)))
                ns = min(ns, 400)
                dE_j = 0.5 * solve_1d_fast(u, N, kx, h0, kernel=kernel, c_a=1.0, C_mu=2.0, n_steps=ns, Ns=44)
                tot_dE += dE_j
                per_shell.append((j, kx, dE_j))
            shell_str = ", ".join([f"j={j}:{v:+.4f}" for j, _, v in per_shell[:6]])
            print(f"    N={N:4d} (J={J:2d}): SUM dE={tot_dE:+.5f}, SUM dE/TV={tot_dE/0.5:+.5f} | [{shell_str}]")

    print("\n" + "=" * 90)
    print("2. POISSON-4/3 KERNEL CHECK ON StepShear(kx=1), StepShear(cosy), Obs63(Linf=1)")
    print("=" * 90)
    for N in [64, 128, 256, 512]:
        y = np.arange(N) / N - 0.5
        u_step = 0.25 * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
        dE_kx1 = solve_1d_fast(u_step, N, 1, np.ones(N, dtype=np.complex128), kernel='poisson43', n_steps=80, Ns=48)
        dE_cosy = solve_1d_fast(u_step, N, 0, np.cos(2.0 * np.pi * y).astype(np.complex128), kernel='poisson43', n_steps=80, Ns=48)
        gamma = np.sqrt(1.0 / N)
        u_ramp = 0.5 * (1.0 + np.tanh(np.sin(2.0 * np.pi * y) / (2.0 * np.pi * gamma)))
        kx = max(1, int(round(0.25 / gamma)))
        h_inf = np.where(np.abs(y) < gamma, np.cos(0.5 * np.pi * y / gamma) ** 2, 0.0).astype(np.complex128)
        dE_obs = solve_1d_fast(u_ramp, N, kx, h_inf, kernel='poisson43', n_steps=80, Ns=48)
        print(f"  N={N:3d}: Step(kx=1)={dE_kx1:+.5f} (r/TV={dE_kx1/0.5:.4f}) | "
              f"Step(cosy)={dE_cosy:+.5f} | Obs63(Linf)={dE_obs:+.5f}")


if __name__ == "__main__":
    main()

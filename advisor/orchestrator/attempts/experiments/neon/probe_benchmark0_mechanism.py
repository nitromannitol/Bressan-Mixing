import numpy as np
from scipy.special import k0, k1


def run_b0(alpha_grid, f0, N, Ns=44, C_mu=2.0, n_steps=50):
    eps = 1.0 / N
    dy = 1.0 / N
    S_max = np.log(4.0 / eps)
    s = np.linspace(0.0, S_max, Ns)
    ds = s[1] - s[0]
    r = eps * np.exp(s)
    R2 = r[:, None] ** 2
    ky_freq = np.fft.fftfreq(N, d=dy)
    K_abs = 2.0 * np.pi * np.abs(ky_freq)
    nz = K_abs > 0
    f0_hat = np.fft.fft(f0)
    h0 = np.zeros((Ns, N))
    for i in range(Ns):
        mult = np.zeros(N)
        z = K_abs[nz] * r[i]
        mult[nz] = -z * k1(z)
        h0[i] = np.real(np.fft.ifft(f0_hat * mult))

    dt = 1.0 / n_steps
    alp = alpha_grid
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
    D_phi = float(np.sum(np.mean(d_s ** 2, axis=1)) * ds + np.sum(sw * (r ** 2) * np.mean(d_y ** 2, axis=1)) * ds)
    # Also compute max |d_s psi_1| and max |r d_y psi_1|!
    psi0 = np.zeros((Ns, N))
    for i in range(Ns):
        mult = np.zeros(N); mult[nz] = k0(K_abs[nz] * r[i])
        psi0[i] = np.real(np.fft.ifft(f0_hat * mult))
    psi1 = psi0 + phi
    ds_psi1 = (psi1[1:] - psi1[:-1]) / ds
    dy_psi1 = r[:, None] * (np.roll(psi1, -1, axis=1) - psi1) / dy
    return D_phi, float(np.max(np.abs(ds_psi1))), float(np.max(np.abs(dy_psi1))), float(np.max(np.abs(phi)))


def main():
    print("=" * 94)
    print("1. NON-HARMONIC ALTERNATING-COLUMN alpha(y, s) (int_T alpha dy = 1 at every s!)")
    print("=" * 94)
    for N in [64, 128, 256, 512]:
        Ns = 48
        eps = 1.0 / N; S_max = np.log(4.0 / eps)
        s = np.linspace(0.0, S_max, Ns)
        y = np.arange(N) / N
        # Alternating width w=1/8 columns in s-octaves (period 2 in s):
        w = 0.125
        alpha_alt = np.zeros((Ns, N))
        for i in range(Ns):
            if int(np.floor(s[i])) % 2 == 0:
                mask = (y < w)
            else:
                mask = (y >= 0.5) & (y < 0.5 + w)
            alpha_alt[i, mask] = 1.0 / np.mean(mask)
        f_cos = np.cos(2.0 * np.pi * y)
        D_alt, m_ds, m_dy, m_p = run_b0(alpha_alt, f_cos, N, Ns=Ns, C_mu=2.0, n_steps=60)
        print(f"  N={N:3d} (logN={np.log(N):.2f}): AltCol D(phi1)={D_alt:.4f} (D/logN={D_alt/np.log(N):.4f}) | "
              f"max|ds_psi|={m_ds:.2f} max|rdy_psi|={m_dy:.2f} max|phi|={m_p:.2f}", flush=True)

    print("\n" + "=" * 94)
    print("2. HARMONIC Delta0 WITH ADVERSARIAL f_0: sin, 1_{|y|>1/sqrt(N)}, DyadicAnnuli, AltAnnuli")
    print("=" * 94)
    for N in [64, 128, 256, 512]:
        Ns = 48
        eps = 1.0 / N; dy = 1.0 / N; S_max = np.log(4.0 / eps)
        s = np.linspace(0.0, S_max, Ns); r = eps * np.exp(s)
        y = np.arange(N) / N - 0.5
        ky_freq = np.fft.fftfreq(N, d=dy)
        K_abs = 2.0 * np.pi * np.abs(ky_freq)
        filt_p = np.exp(-r[:, None] * K_abs[None, :])
        mu = np.zeros(N); mu[N // 2] = 1.0 / dy  # delta at y = 0!
        alpha = np.maximum(0.0, np.real(np.fft.ifft(np.fft.fft(mu)[None, :] * filt_p, axis=1)))

        f_sin = np.sin(2.0 * np.pi * y)
        f_hole = (np.abs(y) > 1.0 / np.sqrt(N)).astype(float)
        f_hole -= np.mean(f_hole)
        # Dyadic annuli around y = 0: +1 on [2^{-2k-1}, 2^{-2k}], -1 on [2^{-2k-2}, 2^{-2k-1}]
        ay = np.maximum(np.abs(y), 1e-12)
        octv = np.floor(-np.log2(ay)).astype(int)
        f_ann = np.where((octv % 2) == 0, 1.0, -1.0)
        f_ann -= np.mean(f_ann)
        # Anti-symmetric dyadic annuli
        f_as = np.sign(y) * np.where((octv % 2) == 0, 1.0, -1.0)
        f_as -= np.mean(f_as)

        out = []
        for name, f0 in [("sin", f_sin), ("hole", f_hole), ("DyAnn", f_ann), ("AsAnn", f_as)]:
            D_p, m_ds, m_dy, m_p = run_b0(alpha, f0, N, Ns=Ns, C_mu=2.0, n_steps=50)
            out.append(f"{name}:D={D_p:.4f}(ds={m_ds:.2f},dy={m_dy:.2f})")
        print(f"  N={N:3d}: " + " | ".join(out), flush=True)


if __name__ == "__main__":
    main()

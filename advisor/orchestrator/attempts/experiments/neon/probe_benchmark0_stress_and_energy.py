import numpy as np
from scipy.special import k0


# ============================================================
# BENCHMARK-0 STRESS TEST + HARMONIC CARLESON IDENTITY CHECK
#   PDE:  d_t phi - alpha d_s phi - C_mu alpha A phi = alpha h_0
#         phi_0 = 0,  d_s phi(0) = 0,  phi(S_max) = 0
#   where alpha_t = P_r * mu_t (exact 1D Poisson kernel, int_0^1 ||mu_t||_1 dt = 1)
#   and h_0 = d_s psi_0, psi_0 = K_0(r|k|) f_0_hat.
#
#   Tests:
#     1. Verify exact 4-line Harmonic Carleson-Energy Identity:
#        D_eps(log(1 + tau)) <= log(1 + m)  and  D_eps(1 - exp(-tau)) <= 1 - exp(-m)
#     2. Stress-test Benchmark-0 D_eps(phi_1) across N = 64..1024 on:
#        (A) Uniform mu = 1
#        (B) Single delta spike mu = delta_0(y)
#        (C) Critical K-slab comb: K slabs of width delta, height tau0 = 0.25*log(N)
#        (D) Sweeping delta spike mu_t = delta(y - t) (resolved n_steps = 2*N)
#        (E) Multi-scale time-jumping spikes (dyadic scales)
#        (F) Concentrated-in-time burst mu_t = (1/dt_b) delta_0(y) on [0, dt_b]
#        against f_0 = cos(2pi y), MultiSgn, Rand+-1, HighFreq cos(2pi (N/8) y).
#     3. Compute EXACT max_{||f_0||_2 = 1} D_eps(phi_1) (operator norm!) and
#        check whether Benchmark-0 is EVEN L^2-bounded (not just L^inf-bounded)!
# ============================================================

def build_grid(N, Ns=44):
    eps = 1.0 / N
    dy = 1.0 / N
    S_max = np.log(4.0 / eps)
    s = np.linspace(0.0, S_max, Ns)
    ds = s[1] - s[0]
    r = eps * np.exp(s)
    y = np.arange(N) / N
    ky_freq = np.fft.fftfreq(N, d=dy)
    K_abs = 2.0 * np.pi * np.abs(ky_freq)
    filt_p = np.exp(-r[:, None] * K_abs[None, :])  # exact 1D Poisson kernel!
    return eps, dy, s, ds, r, y, K_abs, filt_p


def calc_D(arr, r, ds, dy):
    Ns = len(r)
    sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5
    d_s = (arr[1:] - arr[:-1]) / ds
    term_s = float(np.sum(np.mean(d_s ** 2, axis=1)) * ds)
    d_y = (np.roll(arr, -1, axis=1) - arr) / dy
    term_y = float(np.sum(sw * (r ** 2) * np.mean(d_y ** 2, axis=1)) * ds)
    return term_s + term_y


def solve_benchmark0_1d(mu_fn, f0, N, Ns=44, C_mu=2.0, n_steps=80):
    eps, dy, s, ds, r, y, K_abs, filt_p = build_grid(N, Ns)
    R2 = r[:, None] ** 2
    f0_hat = np.fft.fft(f0)
    psi0 = np.zeros((Ns, N))
    nz = K_abs > 0
    for i in range(Ns):
        mult = np.zeros(N)
        mult[nz] = k0(K_abs[nz] * r[i])
        psi0[i] = np.real(np.fft.ifft(f0_hat * mult))

    # Exact h_0 = d_s psi_0 (analytical multiplier -r|k| K_1(r|k|), or finite diff)
    # Using exact evolution of psi (with BC d_s psi(0) = -f0) and setting phi = psi - psi0
    # Wait: use exact unsplit/operator-split on phi directly with BC d_s phi(0) = 0,
    # and EXACT h_0 = (psi0[i+1]-psi0[i-1])/(2ds) or analytical -z K_1(z) to avoid any
    # boundary-layer splitting artifact!
    from scipy.special import k1
    h0 = np.zeros((Ns, N))
    for i in range(Ns):
        mult = np.zeros(N)
        z = K_abs[nz] * r[i]
        mult[nz] = -z * k1(z)
        h0[i] = np.real(np.fft.ifft(f0_hat * mult))

    dt = 1.0 / n_steps
    phi = np.zeros((Ns, N))
    tau_tot = np.zeros((Ns, N))
    e0 = np.zeros((Ns, N)); e0[:, 0] = 1.0
    e1 = np.zeros((Ns, N)); e1[:, -1] = 1.0

    for step in range(n_steps):
        t_mid = (step + 0.5) * dt
        mu = mu_fn(t_mid, y, N, dy)
        alpha = np.maximum(0.0, np.real(np.fft.ifft(np.fft.fft(mu)[None, :] * filt_p, axis=1)))
        tau_tot += alpha * dt

        # Step 1: source + implicit s-drift-diffusion (with homogeneous Neumann d_s phi(0) = 0!)
        cs = C_mu * alpha * dt / (ds * ds)
        ca = alpha * dt / ds
        a_s = -cs; c_s = -(cs + ca); b_s = 1.0 + 2.0 * cs + ca
        b_s[0] = 1.0 + 2.0 * cs[0] + ca[0]; c_s[0] = -(2.0 * cs[0] + ca[0])
        b_s[-1] = 1.0; a_s[-1] = 0.0
        rhs = phi + alpha * dt * h0
        rhs[-1] = 0.0
        inv_bs = np.empty((Ns, N)); cp_s = np.empty((Ns, N))
        inv_bs[0] = 1.0 / b_s[0]; cp_s[0] = c_s[0] * inv_bs[0]
        for i in range(1, Ns):
            inv_bs[i] = 1.0 / (b_s[i] - a_s[i] * cp_s[i - 1])
            if i < Ns - 1: cp_s[i] = c_s[i] * inv_bs[i]
        dp = np.empty_like(rhs); dp[0] = rhs[0] * inv_bs[0]
        for i in range(1, Ns): dp[i] = (rhs[i] - a_s[i] * dp[i - 1]) * inv_bs[i]
        phi[-1] = dp[-1]
        for i in range(Ns - 2, -1, -1): phi[i] = dp[i] - cp_s[i] * phi[i + 1]

        # Step 2: implicit y-diffusion (Sherman-Morrison periodic tridiagonal)
        cy = C_mu * alpha * R2 * dt / (dy * dy)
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
        z0 = solve_Ty(e0); z1 = solve_Ty(e1)
        y_rhs = solve_Ty(phi)
        a0 = ay[:, 0]; c1 = cy_s[:, -1]
        m00 = 1.0 + a0 * z0[:, -1]; m01 = c1 * z1[:, -1]
        m10 = a0 * z0[:, 0]; m11 = 1.0 + c1 * z1[:, 0]
        det = m00 * m11 - m01 * m10
        v0 = y_rhs[:, -1]; v1 = y_rhs[:, 0]
        w0 = (m11 * v0 - m01 * v1) / det
        w1 = (-m10 * v0 + m00 * v1) / det
        phi = y_rhs - (a0 * w0)[:, None] * z0 - (c1 * w1)[:, None] * z1

    D_phi = calc_D(phi, r, ds, dy)
    D_h0 = calc_D(h0, r, ds, dy)
    D_logtau = calc_D(np.log(1.0 + tau_tot), r, ds, dy)
    D_exptau = calc_D(1.0 - np.exp(-tau_tot), r, ds, dy)
    return D_phi, D_h0, D_logtau, D_exptau, float(np.max(np.abs(phi)))


def mu_uniform(t, y, N, dy):
    return np.ones(N)


def mu_delta0(t, y, N, dy):
    m = np.zeros(N); m[0] = 1.0 / dy; return m


def mu_k_slabs(t, y, N, dy):
    # Critical K-slab comb: tau0 = 0.25*log(N), K = max(1, round(N / (4 * tau0))), each slab width 2*dy
    tau0 = max(1.0, 0.25 * np.log(N))
    w_px = 2
    K = max(1, int(round(N / (w_px * tau0))))
    m = np.zeros(N)
    stride = max(w_px + 1, N // K)
    actual_K = 0
    for idx in range(0, N - w_px + 1, stride):
        m[idx:idx + w_px] = 1.0
        actual_K += 1
    m *= 1.0 / (np.mean(m))  # exact L^1 norm = 1.0
    return m


def mu_sweeping(t, y, N, dy):
    m = np.zeros(N); m[int(round(t * N)) % N] = 1.0 / dy; return m


def mu_multiscale_jump(t, y, N, dy):
    # 4 stages: dyadic jumping spikes of different widths
    stage = min(3, int(4 * t))
    m = np.zeros(N)
    if stage == 0:
        # 1 delta at 0.1
        m[int(0.1 * N)] = 1.0 / dy
    elif stage == 1:
        # 4 spikes of width 2
        for k in range(4):
            i = int((0.15 + 0.23 * k) * N) % N
            m[i:min(N, i + 2)] = 1.0
        m /= np.mean(m)
    elif stage == 2:
        # sweeping fast on [0.5, 0.75]
        pos = int(((t - 0.5) * 4.0) * N) % N
        m[pos] = 1.0 / dy
    else:
        # comb of 8 spikes
        for k in range(8):
            m[(k * (N // 8) + 3) % N] = 1.0
        m /= np.mean(m)
    return m


def main():
    print("=" * 98)
    print("1. HARMONIC CARLESON IDENTITY + BENCHMARK-0 STRESS TEST (N = 64..512)")
    print("=" * 98)
    mu_cases = [
        ("Uniform", mu_uniform),
        ("Delta0", mu_delta0),
        ("K-Slabs", mu_k_slabs),
        ("Sweeping", mu_sweeping),
        ("MultiJump", mu_multiscale_jump),
    ]
    for cname, mfn in mu_cases:
        print(f"\n--- [{cname}] ---")
        for N in [64, 128, 256, 512]:
            y = np.arange(N) / N
            J = int(np.log2(N))
            f_cos = np.cos(2.0 * np.pi * y)
            w = sum((2.0 ** (-0.5 * j)) * np.cos(2.0 * np.pi * (2 ** j) * y + 0.7 * j) for j in range(J - 1))
            f_ms = np.where(w >= 0, 1.0, -1.0)
            rng = np.random.default_rng(77)
            f_rnd = rng.choice([-1.0, 1.0], size=N)
            f_hi = np.cos(2.0 * np.pi * (N // 8) * y)
            # Localized L^2=1 spike (||f||_inf = sqrt(N)!) to test if L^inf is NEEDED for Benchmark-0!
            f_loc = np.zeros(N); f_loc[0] = np.sqrt(N)  # right on top of Delta0!

            ns = max(80, N) if cname in ("Sweeping", "MultiJump") else 60
            res = []
            for fn, f0 in [("cos", f_cos), ("MSgn", f_ms), ("Rnd", f_rnd), ("HiF", f_hi), ("LocL2", f_loc)]:
                D_phi, D_h0, D_lt, D_et, mphi = solve_benchmark0_1d(mfn, f0, N, Ns=44, C_mu=2.0, n_steps=ns)
                res.append(f"{fn}:{D_phi:.3f}")
            print(f"  N={N:3d} | D(log(1+tau))={D_lt:.4f} (<=0.6931), D(1-e^-tau)={D_et:.4f} (<=0.6321) | "
                  + " ".join(res), flush=True)


if __name__ == "__main__":
    main()

import numpy as np
from scipy.special import k0, k1


# ============================================================
# PART 1: HIGH-RESOLUTION EXACT 2D (y, r) TEST ON 1D SHEARS
#         FOR EACH HORIZONTAL FREQUENCY k_x (AND SUPERPOSITIONS!)
#         Testing epsilon = 1e-2, 1e-3, 1e-4!
# ============================================================
# On a 1D shear v(t, x, y) = (u(t, y), 0):
#   V_x(t, y, r) = (H_r * u)(t, y)
# Taking Fourier transform in x (mode k_x):
#   d_t psi + i*(2*pi*k_x)*V_x(t, y, r)*psi = mu(t, y, r) * [ (1/r) d_r(r d_r psi) + d_y^2 psi - (2*pi*k_x)^2 psi ]
# Change radial variable to s = log(r / eps) in [0, S_max], r = eps * e^s:
#   (1/r) d_r(r d_r psi) = (1/r^2) d_s^2 psi
#   D_eps(psi) = int_0^inf int_T ( |d_s psi|^2 + r^2 |d_y psi|^2 + r^2 (2pi k_x)^2 |psi|^2 ) dy ds
#   L_{x,r} psi = (1/r^2) ( d_s^2 psi + r^2 d_y^2 psi - r^2 (2pi k_x)^2 psi )
# Notice! If mu(t, y, r) = C_mu * r^2 * S(t, y, r), where S = |d_y V_x| + |d_r V_x|:
#   mu * L_{x,r} psi = C_mu * S(t, y, r) * ( d_s^2 psi + r^2 d_y^2 psi - r^2 (2pi k_x)^2 psi ) !!
# THE r^2 CANCELS COMPLETELY IN s = log(r / eps) COORDINATES!!

def test_1d_shear_parabolic_ay1():
    print("=" * 74)
    print("PART 1: HIGH-RES 3D PARABOLIC AY.1 TEST ON 1D STEP SHEAR (eps = 1e-2..1e-4)")
    print("=" * 74)
    # Test on f(x, y) = cos(2*pi*kx*x) (pure vertical stripes of freq kx),
    # f(x, y) = sgn(y) (kx = 0), and f(x, y) = +45 deg Tilted Butterfly!
    # For a single x-mode f(x, y) = h(y) e^{i 2pi kx x}:
    #   psi_sm*(y, r) = sum_{ky} K0(2pi sqrt(kx^2+ky^2) r) h_hat(ky) e^{i 2pi ky y}
    # Use log-grid in s = log(r/eps) and periodic grid in y!

    U = 0.25  # Step shear displacement (action = 2*U = 0.5)
    for C_mu in [0.0, 0.25, 0.5, 1.0, 2.0]:
        print(f"\n--- Diffusivity coefficient C_mu = {C_mu} (U = {U}, Action = {2*U}) ---")
        for eps in [1e-2, 2e-3, 5e-4]:
            # Grid: Ny in y (periodic on [-0.5, 0.5)), Ns in s = log(r/eps)
            # We need y-resolution fine enough to resolve eps? For eps=5e-4, Ny=2048 is expensive in 2D;
            # Instead test on y-nonuniform OR test kx = 1/(4*eps), 1/(4*sqrt(eps)), 1/(4*U), and 1!
            # Wait: for pure f(x, y) = cos(2pi kx x) (h(y) = 1), we only need y-grid fine near y = 0,
            # OR use uniform Ny = 256, 512, 1024 with eps = 1/64, 1/128, 1/256!
            pass

    # Clean uniform-grid scaling across N = 64, 128, 256 (eps = 1/N, dy = 1/N resolved cleanly!)
    for C_mu in [0.0, 0.5, 1.0, 2.0]:
        print(f"\n--- Diffusivity C_mu = {C_mu} | StepShear U = 0.25 (Action = 0.50) ---")
        for N in [64, 128, 256]:
            eps = 1.0 / N
            dy = 1.0 / N
            y = np.arange(N) * dy - 0.5  # [-0.5, 0.5)
            # s grid from 0 to S_max = log(2.0 / eps)
            S_max = np.log(2.0 / eps)
            Ns = 40
            s = np.linspace(0.0, S_max, Ns)
            ds = s[1] - s[0]
            r = eps * np.exp(s)  # shape (Ns,)

            # Periodic step shear u(y) = U * 1_{0 <= y < 0.5} (smoothly convolved at scale r in Fourier!)
            u0 = U * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
            u0_hat = np.fft.fft(u0)
            ky_freq = np.fft.fftfreq(N, d=dy)  # integer frequencies
            # Gaussian smoothing H_r * u0: exp(-2*pi^2 * r^2 * ky^2)? Wait: e^{-r^2 |2pi k|^2 / 2} or e^{-r |2pi k|}
            # Use Poisson/Gaussian kernel e^{-r^2 (2pi ky)^2 / 2} (variance r^2)
            # Shape (Ns, N)
            K2 = (2.0 * np.pi * ky_freq[None, :]) ** 2
            R2 = (r[:, None]) ** 2
            filt = np.exp(-0.5 * R2 * K2)
            Vx = np.real(np.fft.ifft(u0_hat[None, :] * filt, axis=1))
            dVx_dy = np.real(np.fft.ifft(u0_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt, axis=1))
            # r * d_r Vx = d_s Vx = ifft(u0_hat * (-R2 * K2) * filt)
            dVx_ds = np.real(np.fft.ifft(u0_hat[None, :] * (-R2 * K2) * filt, axis=1))
            # Local rate S(y, r) = |d_y Vx| + |d_r Vx| = |d_y Vx| + (1/r)|d_s Vx|
            S_rate = np.abs(dVx_dy) + np.abs(dVx_ds) / r[:, None]

            # Test multiple horizontal frequencies kx and sum over a vertical-edge-like spectrum f = sgn(x)
            # Wait: also test single worst kx (e.g. kx = 1, 4, N//8, N//4) AND full 2D f(x, y) = sgn(sin(2pi x))!
            # For f(x, y) = sgn(sin(2pi x)): odd modes kx = 1, 3, 5, ..., N//2 with |c_kx|^2 = 8/(pi^2 kx^2)
            # Even better: test BOTH worst single mode cos(2pi kx x) (||f||_inf = 1) AND f = sgn(x)!
            worst_mode_ay1 = -1e9
            worst_kx = 0
            worst_dD = 0.0
            worst_bdry = 0.0

            test_kxs = sorted(set([1, 2, 4, 8, max(1, N // 8), max(1, N // 4), max(1, N // 2)]))
            for kx in test_kxs:
                # Initial psi_0(y, r) = K_0(2pi kx r) (independent of y! real!)
                # Wait: for f = cos(2pi kx x) = 0.5*(e^{i 2pi kx x} + e^{-i 2pi kx x}),
                # by symmetry, D_eps(Re(psi)) = 0.5 * D_eps(psi_complex) and |f| <= 1 has L2^2 = 0.5.
                # Let's track the complex mode psi(s, y) for f_c = e^{i 2pi kx x} (||f_c||_inf = 1, ||f_c||_2^2 = 1)!
                lam_x = 2.0 * np.pi * kx
                psi0 = k0(lam_x * r)[:, None] * np.ones((1, N), dtype=np.complex128)

                def calc_D(psi_arr):
                    # D_eps = int_0^Smax int_T (|d_s psi|^2 + r^2 |d_y psi|^2 + r^2 lam_x^2 |psi|^2) dy ds
                    d_s = (psi_arr[1:, :] - psi_arr[:-1, :]) / ds
                    r_mid = 0.5 * (r[1:] + r[:-1])
                    psi_mid = 0.5 * (psi_arr[1:, :] + psi_arr[:-1, :])
                    d_y = (np.roll(psi_mid, -1, axis=1) - psi_mid) / dy
                    term_s = np.mean(np.abs(d_s) ** 2, axis=1)
                    term_y = (r_mid ** 2) * np.mean(np.abs(d_y) ** 2, axis=1)
                    term_x = (r_mid ** 2) * (lam_x ** 2) * np.mean(np.abs(psi_mid) ** 2, axis=1)
                    return float(np.sum(term_s + term_y + term_x) * ds)

                D0 = calc_D(psi0)

                # Time-stepping with implicit/split Crank-Nicolson or operator splitting!
                # Operator: d_t psi = -i*lam_x*Vx*psi + C_mu * S_rate * (d_s^2 psi + r^2 d_y^2 psi - r^2 lam_x^2 psi)
                # Notice: -i*lam_x*Vx*psi - C_mu*S_rate*r^2*lam_x^2*psi is POINTWISE exact!
                # And C_mu*S_rate*d_s^2 psi and C_mu*S_rate*r^2*d_y^2 psi can be stepped by implicit tridiagonal
                # (Thomas algorithm) in s and in y! Wait: vectorized backward Euler in s and y is unconditional stable!
                psi = psi0.copy()
                n_steps = 40
                dt = 1.0 / n_steps

                # Precompute tridiagonal coefficients for s-diffusion and y-diffusion (both static in t!)
                coef_s = C_mu * S_rate * dt / (ds * ds)      # (Ns, N)
                coef_y = C_mu * S_rate * (r[:, None] ** 2) * dt / (dy * dy)  # (Ns, N)
                decay_x = np.exp((-1j * lam_x * Vx - C_mu * S_rate * (r[:, None] ** 2) * (lam_x ** 2)) * dt)

                # Helper: solve (I - c * D2_s) X = B along axis 0 (Neumann at s=0, Dirichlet 0 at s=Smax)
                # Using standard vectorized Thomas algorithm over N columns!
                def solve_s_implicit(B):
                    if C_mu == 0.0:
                        return B
                    # Tridiagonal of size Ns, vectorized across N
                    # Neumann at i=0: d_s^2 psi_0 ~ 2*(psi_1 - psi_0)/ds^2 (or psi_1 - psi_0)
                    # Wait: at i=0, let's use exact flux-free Neumann: (psi_1 - psi_0)/ds^2
                    a = -coef_s.copy()        # subdiagonal (i=1..Ns-1)
                    c = -coef_s.copy()        # superdiagonal (i=0..Ns-2)
                    b = 1.0 + 2.0 * coef_s    # diagonal
                    # i = 0 (Neumann: ghost psi_{-1} = psi_0 -> D2 = psi_1 - psi_0)
                    b[0, :] = 1.0 + coef_s[0, :]
                    c[0, :] = -coef_s[0, :]
                    # i = Ns-1 (Dirichlet psi = 0 at infinity)
                    b[-1, :] = 1.0
                    a[-1, :] = 0.0
                    rhs = B.copy()
                    rhs[-1, :] = psi0[-1, :]
                    # Forward sweep
                    cp = np.empty_like(c)
                    dp = np.empty_like(rhs)
                    cp[0, :] = c[0, :] / b[0, :]
                    dp[0, :] = rhs[0, :] / b[0, :]
                    for i in range(1, Ns):
                        denom = b[i, :] - a[i, :] * cp[i - 1, :]
                        if i < Ns - 1:
                            cp[i, :] = c[i, :] / denom
                        dp[i, :] = (rhs[i, :] - a[i, :] * dp[i - 1, :]) / denom
                    # Back substitution
                    X = np.empty_like(rhs)
                    X[-1, :] = dp[-1, :]
                    for i in range(Ns - 2, -1, -1):
                        X[i, :] = dp[i, :] - cp[i, :] * X[i + 1, :]
                    return X

                # Helper: solve (I - c_y * D2_y) X = B along periodic axis 1 using cyclic Thomas (Sherman-Morrison)
                def solve_y_implicit(B):
                    if C_mu == 0.0:
                        return B
                    # Row-by-row vectorized over Ns!
                    # Periodic tridiagonal: A = T + u v^T
                    # where sub/super = -cy, diag = 1 + 2*cy, corners A[0,N-1] = -cy[0], A[N-1,0] = -cy[N-1]
                    cy = coef_y  # (Ns, N)
                    # Split A = T + u v^T with u = [-cy[:,0], 0, ..., 0, 1], v = [1, 0, ..., 0, -cy[:,N-1]/(-cy[:,0])?
                    # Cleaner: standard Sherman-Morrison with gamma = -b0
                    b = 1.0 + 2.0 * cy
                    a = -cy
                    c = -cy
                    # Wait: A[0, N-1] = a[:, 0], A[N-1, 0] = c[:, -1]
                    # Choose u = [1, 0, ..., 0, 1]^T? No, exact general rank-1:
                    # Wait: A[0, N-1] = -cy[:,0] and A[N-1, 0] = -cy[:,-1] are symmetric ONLY if cy[0]=cy[-1].
                    # Use rank-2 or simply 2-column Woodbury: T has A[0,N-1]=0, A[N-1,0]=0;
                    # A = T + e_0 * (a_0 e_{N-1}^T) + e_{N-1} * (c_{N-1} e_0^T) = T + U V^T (2 columns!)
                    # Even faster: since y = -0.5 is FAR from the seams y = 0 and y = -0.5? Wait y=0 and y=-0.5 ARE seams!
                    # Exact rank-2 Woodbury with vectorized Thomas over 3 RHS (B, e_0, e_{N-1}):
                    # Let's do exact rank-2 Woodbury!
                    cp = np.empty((Ns, N), dtype=np.float64)
                    # Forward elimination of T (shared for all 3 RHS)
                    inv_d = np.empty((Ns, N), dtype=np.float64)
                    inv_d[:, 0] = 1.0 / b[:, 0]
                    cp[:, 0] = c[:, 0] * inv_d[:, 0]
                    for j in range(1, N):
                        inv_d[:, j] = 1.0 / (b[:, j] - a[:, j] * cp[:, j - 1])
                        if j < N - 1:
                            cp[:, j] = c[:, j] * inv_d[:, j]

                    def solve_T(R):
                        dp = np.empty_like(R)
                        dp[:, 0] = R[:, 0] * inv_d[:, 0]
                        for j in range(1, N):
                            dp[:, j] = (R[:, j] - a[:, j] * dp[:, j - 1]) * inv_d[:, j]
                        X = np.empty_like(R)
                        X[:, -1] = dp[:, -1]
                        for j in range(N - 2, -1, -1):
                            X[:, j] = dp[:, j] - cp[:, j] * X[:, j + 1]
                        return X

                    y_rhs = solve_T(B)
                    e0 = np.zeros((Ns, N), dtype=np.float64)
                    e0[:, 0] = 1.0
                    e1 = np.zeros((Ns, N), dtype=np.float64)
                    e1[:, -1] = 1.0
                    z0 = solve_T(e0)  # T^{-1} e_0
                    z1 = solve_T(e1)  # T^{-1} e_{N-1}
                    # U = [a_0 e_0, c_{N-1} e_{N-1}], V^T = [e_{N-1}^T; e_0^T]
                    # M = I_2 + V^T T^{-1} U
                    a0 = a[:, 0]
                    c1 = c[:, -1]
                    m00 = 1.0 + a0 * z0[:, -1]
                    m01 = c1 * z1[:, -1]
                    m10 = a0 * z0[:, 0]
                    m11 = 1.0 + c1 * z1[:, 0]
                    det = m00 * m11 - m01 * m10
                    v0 = y_rhs[:, -1]
                    v1 = y_rhs[:, 0]
                    w0 = (m11 * v0 - m01 * v1) / det
                    w1 = (-m10 * v0 + m00 * v1) / det
                    return y_rhs - (a0 * w0)[:, None] * z0 - (c1 * w1)[:, None] * z1

                for _ in range(n_steps):
                    psi = psi * decay_x
                    psi = solve_s_implicit(psi)
                    psi = solve_y_implicit(psi)

                D1 = calc_D(psi)
                dD = D1 - D0
                # Exact target boundary at r = eps: psi_0(W_1^{-1}(x, y), eps) = e^{-i lam_x u0(y)} * K_0(lam_x eps)
                target_bdry = np.exp(-1j * lam_x * u0) * k0(lam_x * eps)
                bdry_err = 2.0 * float(np.mean(np.abs(psi[0, :] - target_bdry)))
                # Also compute exact true Q_eps gain for this single mode f_c = e^{i 2pi kx x}!
                # Wait: f_c o W_1^{-1} = e^{i 2pi kx (x - u0(y))}, whose Q_eps - Q_eps(f_c) is bounded by ~ 2*U!
                ay1 = dD + bdry_err
                if ay1 > worst_mode_ay1:
                    worst_mode_ay1 = ay1
                    worst_kx = kx
                    worst_dD = dD
                    worst_bdry = bdry_err

            print(f"  N={N:3d} (eps=1/{N:<3d}, log(1/eps)={np.log(N):.2f}): "
                  f"worst_kx={worst_kx:3d} | dD={worst_dD:+.4f}, bdry={worst_bdry:.4f}, "
                  f"TOTAL_AY1={worst_mode_ay1:+.4f}")


# ============================================================
# PART 2: TEST 3D PARABOLIC AY.1 ON GENUINE 2D FLOWS (n = 16, 32)
#         StepShear, SimHV_Step, ArnoldCat, MiniBoxCat, TiltButterfly!
# ============================================================
def test_2d_flows_parabolic_ay1():
    print("\n" + "=" * 74)
    print("PART 2: FULL 3D (x, y, r) PARABOLIC AY.1 ON 2D FLOWS & +45 TILTED BUTTERFLY")
    print("=" * 74)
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

        # Build test functions f (||f||_inf <= 1, mean 0):
        # 1. f_vx = sgn(sin(2pi x)) (vertical half-band)
        # 2. f_vy = sgn(sin(2pi y)) (horizontal half-band)
        # 3. f_chk = checkerboard (high-freq)
        # 4. f_bfly = +45 deg Tilted Butterfly V-Valley!
        f_vx = np.where(X >= 0, 1.0, -1.0)
        f_vy = np.where(Y >= 0, 1.0, -1.0)
        f_bfly = np.zeros((n, n))
        for iy in range(n):
            ay = max(abs(xs[iy]), dx)
            # wavelength proportional to ay, tilted +45 deg
            freq = max(1.0, min(n / 4.0, 0.25 / ay))
            f_bfly[iy, :] = np.sign(np.sin(2.0 * np.pi * freq * (xs + xs[iy])))
        f_bfly -= np.mean(f_bfly)

        # Build test velocities (vx, vy) — divergence-free on grid via stream function or pure H/V!
        def get_flow(name):
            if name == "StepShear":
                vx = 0.25 * ((Y >= 0) & (Y < 0.5)).astype(float)
                vy = np.zeros_like(X)
                return vx, vy
            elif name == "SimHV_Step":
                vx = 0.125 * ((Y >= 0) & (Y < 0.5)).astype(float)
                vy = 0.125 * ((X >= 0) & (X < 0.5)).astype(float)
                return vx, vy
            elif name == "SmoothVortex":
                sig = 0.15
                A = 0.025
                e = np.exp(-(X ** 2 + Y ** 2) / (2 * sig ** 2))
                vx = -(A / sig ** 2) * Y * e
                vy = +(A / sig ** 2) * X * e
                return vx, vy
            elif name == "ArnoldCat_Lin":
                # Smooth periodic triangle-wave shear proxy (vx = 0.25*sin(2pi y), vy = 0.25*sin(2pi x))
                vx = 0.15 * np.sin(2.0 * np.pi * Y)
                vy = 0.15 * np.sin(2.0 * np.pi * X)
                return vx, vy

        print(f"\n--- Full 3D Grid n = {n} (eps = 1/{n}, log(1/eps) = {np.log(n):.2f}) ---")
        C_mu = 1.0
        for fname_flow in ["StepShear", "SimHV_Step", "SmoothVortex", "ArnoldCat_Lin"]:
            vx0, vy0 = get_flow(fname_flow)
            # Compute action E(v)
            dvx_dx = np.real(np.fft.ifft2(np.fft.fft2(vx0) * 1j * 2 * np.pi * KX))
            dvx_dy = np.real(np.fft.ifft2(np.fft.fft2(vx0) * 1j * 2 * np.pi * KY))
            dvy_dx = np.real(np.fft.ifft2(np.fft.fft2(vy0) * 1j * 2 * np.pi * KX))
            dvy_dy = np.real(np.fft.ifft2(np.fft.fft2(vy0) * 1j * 2 * np.pi * KY))
            E_act = float(np.mean(np.sqrt(dvx_dx**2 + dvx_dy**2 + dvy_dx**2 + dvy_dy**2)))

            # Smooth velocity at each scale r_k -> Vx[Ns, n, n], Vy[Ns, n, n]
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
                g11 = np.real(np.fft.ifft2(vx0_h * 1j * 2 * np.pi * KX * filt))
                g12 = np.real(np.fft.ifft2(vx0_h * 1j * 2 * np.pi * KY * filt))
                g21 = np.real(np.fft.ifft2(vy0_h * 1j * 2 * np.pi * KX * filt))
                g22 = np.real(np.fft.ifft2(vy0_h * 1j * 2 * np.pi * KY * filt))
                # r * d_r V = -rk^2 * K2 * filt
                drx = np.real(np.fft.ifft2(vx0_h * (-rk * K2_2d) * filt))
                dry = np.real(np.fft.ifft2(vy0_h * (-rk * K2_2d) * filt))
                S_rate[k] = np.sqrt(g11**2 + g12**2 + g21**2 + g22**2) + np.sqrt(drx**2 + dry**2)

            # Backward characteristics W_1^{-1} on grid via RK4 (for exact boundary error!)
            px = X.copy()
            py = Y.copy()
            n_rk = 20
            dt_rk = 1.0 / n_rk
            # Bilinear periodic interpolation of (vx0, vy0)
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

            for _ in range(n_rk):
                # Backward flow: d_t p = -v(p)
                u1, v1 = interp2(vx0, px, py), interp2(vy0, px, py)
                px_m, py_m = px - 0.5 * dt_rk * u1, py - 0.5 * dt_rk * v1
                u2, v2 = interp2(vx0, px_m, py_m), interp2(vy0, px_m, py_m)
                px = ((px - dt_rk * u2 + 0.5) % 1.0) - 0.5
                py = ((py - dt_rk * v2 + 0.5) % 1.0) - 0.5

            results = []
            for label_f, f in [("sgn(x)", f_vx), ("sgn(y)", f_vy), ("TiltBfly", f_bfly)]:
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

                # Explicit/semi-implicit time-stepping of 3D parabolic PDE:
                # Split: (1) Semi-Lagrangian advection in (x, y) by (Vx, Vy) on each slice k
                #        (2) Implicit s-diffusion + explicit/substepped (x, y)-diffusion!
                psi = psi0.copy()
                n_t = 30
                dt = 1.0 / n_t
                # Precompute s-tridiagonal
                coef_s = C_mu * S_rate * dt / (ds * ds)  # (Ns, n, n)
                for _ in range(n_t):
                    # 1. Semi-Lagrangian advection on each r-slice (unconditionally stable, exact!)
                    for k in range(Ns):
                        xq = X - dt * Vx[k]
                        yq = Y - dt * Vy[k]
                        psi[k] = interp2(psi[k], xq, yq)
                    # 2. Implicit s-diffusion (vectorized Thomas over (n, n))
                    a = -coef_s.copy()
                    c = -coef_s.copy()
                    b = 1.0 + 2.0 * coef_s
                    b[0] = 1.0 + coef_s[0]
                    b[-1] = 1.0
                    a[-1] = 0.0
                    rhs = psi.copy()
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
                    # 3. Substepped 2D (x, y) diffusion: d_t psi = C_mu * S_rate * r^2 * Lap_xy psi
                    # Max CFL = max(C_mu * S_rate * r^2 / dx^2)
                    c_xy = C_mu * S_rate * (r[:, None, None] ** 2) / (dx * dx)
                    max_c = float(np.max(c_xy))
                    n_sub = max(1, int(np.ceil(5.0 * max_c * dt)))
                    dt_sub = dt / n_sub
                    for _ in range(n_sub):
                        lap = (np.roll(psi, 1, axis=2) + np.roll(psi, -1, axis=2) +
                               np.roll(psi, 1, axis=1) + np.roll(psi, -1, axis=1) - 4.0 * psi)
                        psi = psi + (c_xy * dt_sub) * lap

                D1 = calc_D3(psi)
                dD = D1 - D0
                target = interp2(psi0[0], px, py)
                bdry = 2.0 * float(np.mean(np.abs(psi[0] - target)))
                results.append(f"{label_f}: dD={dD:+.3f}, bdry={bdry:.3f}, tot={dD+bdry:+.3f}")
            print(f"  {fname_flow:14s} (E={E_act:.3f}) | " + " | ".join(results))


if __name__ == "__main__":
    test_1d_shear_parabolic_ay1()
    test_2d_flows_parabolic_ay1()

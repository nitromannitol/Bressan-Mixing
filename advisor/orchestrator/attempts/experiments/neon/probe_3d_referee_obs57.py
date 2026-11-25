import numpy as np
from scipy.special import k0


# ============================================================
# 1. VERIFY kx=32, U=0.25 AT N=256 WITH FINE TIME STEPS (EXACT PHASE!)
# 2. FULL 3D (x, y, s) TEST OF REFEREE OBSTRUCTIONS 57(a) & 57(b):
#    - Obs 57(a): Smooth radial vortex of support radius rho = n^{-1/3}, n^{-1/2}
#                 rigid on inner disk, angular speed ~ A / rho^2 (fixed action A=1)
#    - Obs 57(b): DET-MAX horizontal jump shear + disjoint lacunary bands
#                 stream function a_j r_j cos(x/r_j) chi(y/r_j)
#    - Sharp Obs 58 + MiniBoxCat(m=4)
#    Evaluated under the 3D Hyperbolic Drift-Diffusion PDE:
#      d_t psi + V_x . grad_x psi - alpha d_s psi = C_mu S (d_s^2 psi + r^2 Lap_x psi)
#      -d_s psi(x, 0) = f_t(x)
# ============================================================

def check_kx32_convergence():
    print("=" * 88)
    print("1. PHASE-ACCURACY CHECK ON StepShear (N=256, U=0.25, kx=32)")
    print("=" * 88)
    N = 256
    eps = 1.0 / N
    dy = 1.0 / N
    Ns = 48
    S_max = np.log(4.0 / eps)
    s = np.linspace(0.0, S_max, Ns)
    ds = s[1] - s[0]
    r = eps * np.exp(s)
    R2 = r[:, None] ** 2
    y = np.arange(N) / N - 0.5
    u_y = 0.25 * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
    ky_freq = np.fft.fftfreq(N, d=dy)
    K2_y = (2.0 * np.pi * ky_freq) ** 2
    kx = 32
    lam_x = 2.0 * np.pi * kx
    K_tot = np.sqrt(lam_x ** 2 + K2_y)

    h0_y = np.ones(N, dtype=np.complex128)
    h0_hat = np.fft.fft(h0_y)
    psi0 = np.zeros((Ns, N), dtype=np.complex128)
    for i in range(Ns):
        mult = np.zeros(N)
        nz = K_tot > 0
        mult[nz] = k0(K_tot[nz] * r[i])
        psi0[i] = np.fft.ifft(h0_hat * mult)

    u_hat = np.fft.fft(u_y)
    filt = np.exp(-0.5 * R2 * K2_y[None, :])
    Vx = np.real(np.fft.ifft(u_hat[None, :] * filt, axis=1))
    dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt, axis=1))
    dVx_ds = np.real(np.fft.ifft(u_hat[None, :] * (-R2 * K2_y[None, :]) * filt, axis=1))
    dVx_dr = dVx_ds / r[:, None]
    du_abs = np.abs(np.roll(u_y, -1) - u_y) / dy
    Hr_du = np.maximum(0.0, np.real(np.fft.ifft(np.fft.fft(du_abs)[None, :] * filt, axis=1)))
    alpha = 0.5 * np.abs(dVx_dy) + Hr_du
    S_rate = np.abs(dVx_dy) + np.abs(dVx_dr) + Hr_du
    C_mu = 2.0

    sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5
    def calc_D(arr):
        d_s = (arr[1:] - arr[:-1]) / ds
        term_s = float(np.sum(np.mean(np.abs(d_s) ** 2, axis=1)) * ds)
        d_y = (np.roll(arr, -1, axis=1) - arr) / dy
        term_x = float(np.sum(sw * (r ** 2) * np.mean(np.abs(d_y) ** 2 + (lam_x ** 2) * np.abs(arr) ** 2, axis=1)) * ds)
        return term_s + term_x

    E0 = calc_D(psi0) - 2.0 * float(np.real(np.mean(np.conj(h0_y) * psi0[0])))

    # Strang splitting with EXACT exponential advection exp(-i lam_x Vx dt)!
    for n_steps in [60, 150, 400]:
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
        print(f"  n_steps={n_steps:3d} (exact exp advection): dE={E1 - E0:+.5f}, dE/TV={(E1 - E0)/0.5:+.5f}")


def eval_3d_drift_diffusion_2d_flow(v_func, n, f0, c_a=1.0, C_mu=2.0, n_steps=40, Ns=24, use_Mr=True):
    """Full 3D (x, y, s) solver on T_n^2 x [0, S_max] for a general 2D divergence-free flow v(t, x, y)."""
    eps = 1.0 / n
    dx = 1.0 / n
    S_max = np.log(2.0 / eps)
    s = np.linspace(0.0, S_max, Ns)
    ds = s[1] - s[0]
    r = eps * np.exp(s)
    R2 = r[:, None, None] ** 2

    k1 = np.fft.fftfreq(n, d=dx)
    KX, KY = np.meshgrid(k1, k1, indexing='ij')
    K2 = (2.0 * np.pi) ** 2 * (KX ** 2 + KY ** 2)
    K_norm = np.sqrt(K2)

    # Exact psi0
    f0_hat = np.fft.fft2(f0)
    psi0 = np.zeros((Ns, n, n), dtype=np.float64)
    nz = K_norm > 0
    for i in range(Ns):
        mult = np.zeros((n, n))
        mult[nz] = k0(K_norm[nz] * r[i])
        psi0[i] = np.real(np.fft.ifft2(f0_hat * mult))

    sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5
    def calc_D(arr):
        d_s = (arr[1:] - arr[:-1]) / ds
        term_s = float(np.sum(np.mean(d_s ** 2, axis=(1, 2))) * ds)
        d_x = (np.roll(arr, -1, axis=1) - arr) / dx
        d_y = (np.roll(arr, -1, axis=2) - arr) / dx
        term_xy = float(np.sum(sw * (r ** 2) * np.mean(d_x ** 2 + d_y ** 2, axis=(1, 2))) * ds)
        return term_s + term_xy

    E0 = calc_D(psi0) - 2.0 * float(np.mean(f0 * psi0[0]))

    def bilinear_interp(field, X_pos, Y_pos):
        gx = (X_pos % 1.0) * n
        gy = (Y_pos % 1.0) * n
        ix = np.floor(gx).astype(np.int64) % n
        iy = np.floor(gy).astype(np.int64) % n
        fx = gx - np.floor(gx)
        fy = gy - np.floor(gy)
        ix1 = (ix + 1) % n
        iy1 = (iy + 1) % n
        return ((1 - fx) * (1 - fy) * field[ix, iy] +
                fx * (1 - fy) * field[ix1, iy] +
                (1 - fx) * fy * field[ix, iy1] +
                fx * fy * field[ix1, iy1])

    def bilinear_interp_3d(field3, X_pos, Y_pos):
        gx = (X_pos % 1.0) * n
        gy = (Y_pos % 1.0) * n
        ix = np.floor(gx).astype(np.int64) % n
        iy = np.floor(gy).astype(np.int64) % n
        fx = gx - np.floor(gx)
        fy = gy - np.floor(gy)
        ix1 = (ix + 1) % n
        iy1 = (iy + 1) % n
        idx_s = np.arange(Ns)[:, None, None]
        return ((1 - fx) * (1 - fy) * field3[idx_s, ix, iy] +
                fx * (1 - fy) * field3[idx_s, ix1, iy] +
                (1 - fx) * fy * field3[idx_s, ix, iy1] +
                fx * fy * field3[idx_s, ix1, iy1])

    xg = np.arange(n) / n
    XX, YY = np.meshgrid(xg, xg, indexing='ij')

    psi = psi0.copy()
    # Track exact back-to-label map for f_t = f_0(X_t^{-1}(x))
    X_inv = XX.copy(); Y_inv = YY.copy()
    dt = 1.0 / n_steps
    action = 0.0

    # Precompute periodic Gaussian filter in Fourier space
    filt = np.exp(-0.5 * R2 * K2[None, :, :])
    ikx = 1j * 2.0 * np.pi * KX[None, :, :]
    iky = 1j * 2.0 * np.pi * KY[None, :, :]

    for step in range(n_steps):
        t_mid = (step + 0.5) * dt
        vx, vy = v_func(t_mid, XX, YY)

        # Compute exact W^{1,1} action of v(t_mid) via spectral/FD derivatives
        dvx_dx = (np.roll(vx, -1, axis=0) - np.roll(vx, 1, axis=0)) / (2.0 * dx)
        dvx_dy = (np.roll(vx, -1, axis=1) - np.roll(vx, 1, axis=1)) / (2.0 * dx)
        dvy_dx = (np.roll(vy, -1, axis=0) - np.roll(vy, 1, axis=0)) / (2.0 * dx)
        dvy_dy = (np.roll(vy, -1, axis=1) - np.roll(vy, 1, axis=1)) / (2.0 * dx)
        Dv_norm = np.sqrt(dvx_dx ** 2 + dvx_dy ** 2 + dvy_dx ** 2 + dvy_dy ** 2)
        action += float(np.mean(Dv_norm)) * dt

        # Update inverse flow map by RK2 semi-Lagrangian
        vx_b, vy_b = v_func(t_mid, XX - 0.5 * dt * vx, YY - 0.5 * dt * vy)
        X_dep = XX - dt * vx_b
        Y_dep = YY - dt * vy_b
        # Periodic unwrap trick for smooth map interpolation: track f_t directly by semi-Lagrangian?
        # Even better: store cos/sin of 2pi X_inv, Y_inv OR track f_t directly via RK4 on particles!
        # Here track X_inv, Y_inv via unwrapped displacement:
        # Actually f_t on grid is easiest by updating f_t? Wait: bilinear diffuses f_t slightly;
        # use exact backward ODE from time t to 0? No, for steady v_func we can integrate exact RK4!
        # Even simpler: keep (X_inv, Y_inv) modulo 1 by interpolating cos/sin!
        cX = np.cos(2.0 * np.pi * X_inv); sX = np.sin(2.0 * np.pi * X_inv)
        cY = np.cos(2.0 * np.pi * Y_inv); sY = np.sin(2.0 * np.pi * Y_inv)
        X_inv = (np.arctan2(bilinear_interp(sX, X_dep, Y_dep), bilinear_interp(cX, X_dep, Y_dep)) / (2.0 * np.pi)) % 1.0
        Y_inv = (np.arctan2(bilinear_interp(sY, X_dep, Y_dep), bilinear_interp(cY, X_dep, Y_dep)) / (2.0 * np.pi)) % 1.0
        f_t = bilinear_interp(f0, X_inv, Y_inv)

        # Mollified velocity V = (Vx, Vy) at all scales r
        vx_hat = np.fft.fft2(vx)[None, :, :]
        vy_hat = np.fft.fft2(vy)[None, :, :]
        Vx = np.real(np.fft.ifft2(vx_hat * filt))
        Vy = np.real(np.fft.ifft2(vy_hat * filt))
        dVx_dx = np.real(np.fft.ifft2(vx_hat * ikx * filt))
        dVx_dy = np.real(np.fft.ifft2(vx_hat * iky * filt))
        dVy_dx = np.real(np.fft.ifft2(vy_hat * ikx * filt))
        dVy_dy = np.real(np.fft.ifft2(vy_hat * iky * filt))
        dVx_dr = np.real(np.fft.ifft2(vx_hat * (-R2 * K2[None, :, :]) * filt)) / r[:, None, None]
        dVy_dr = np.real(np.fft.ifft2(vy_hat * (-R2 * K2[None, :, :]) * filt)) / r[:, None, None]

        # Symmetric gradient operator norm |S_x V|_op (exact 2x2 formula for trace-free S)
        # S = [[a, b], [b, -a]] with a = 0.5*(dVx_dx - dVy_dy), b = 0.5*(dVx_dy + dVy_dx)
        sym_norm = np.sqrt((0.5 * (dVx_dx - dVy_dy)) ** 2 + (0.5 * (dVx_dy + dVy_dx)) ** 2)
        dV_frob = np.sqrt(dVx_dx ** 2 + dVx_dy ** 2 + dVy_dx ** 2 + dVy_dy ** 2)
        dV_r_norm = np.sqrt(dVx_dr ** 2 + dVy_dr ** 2)
        Hr_Dv = np.maximum(0.0, np.real(np.fft.ifft2(np.fft.fft2(Dv_norm)[None, :, :] * filt)))

        alpha = c_a * (sym_norm + (Hr_Dv if use_Mr else 0.0))
        S_rate = dV_frob + dV_r_norm + (Hr_Dv if use_Mr else 0.0)

        # 1. Semi-Lagrangian advection in (x, y) by V(r)
        X_back = XX[None, :, :] - dt * Vx
        Y_back = YY[None, :, :] - dt * Vy
        psi = bilinear_interp_3d(psi, X_back, Y_back)

        # 2. Implicit diffusion in x and y (operator-split, using 2-step damped Jacobi/CG or exact periodic Thomas!)
        # Periodic Thomas along axis 1 (x) then axis 2 (y):
        for axis in [1, 2]:
            c_xy = C_mu * S_rate * R2 * dt / (dx * dx)
            # Vectorized periodic Thomas along `axis`
            arr = np.moveaxis(psi, axis, -1)
            cc = np.moveaxis(c_xy, axis, -1)
            # Solve (1 + 2 c) u_j - c (u_{j-1} + u_{j+1}) = rhs_j via Sherman-Morrison
            b = 1.0 + 2.0 * cc
            a = -cc; c_u = -cc
            inv_b = np.empty_like(b); cp = np.empty_like(b)
            inv_b[..., 0] = 1.0 / b[..., 0]; cp[..., 0] = c_u[..., 0] * inv_b[..., 0]
            for j in range(1, n):
                inv_b[..., j] = 1.0 / (b[..., j] - a[..., j] * cp[..., j - 1])
                if j < n - 1: cp[..., j] = c_u[..., j] * inv_b[..., j]
            def solve_T(R):
                dp = np.empty_like(R); dp[..., 0] = R[..., 0] * inv_b[..., 0]
                for j in range(1, n): dp[..., j] = (R[..., j] - a[..., j] * dp[..., j - 1]) * inv_b[..., j]
                X = np.empty_like(R); X[..., -1] = dp[..., -1]
                for j in range(n - 2, -1, -1): X[..., j] = dp[..., j] - cp[..., j] * X[..., j + 1]
                return X
            e0 = np.zeros_like(arr); e0[..., 0] = 1.0
            e1 = np.zeros_like(arr); e1[..., -1] = 1.0
            z0 = solve_T(e0); z1 = solve_T(e1)
            y_sol = solve_T(arr)
            a0 = a[..., 0]; c1 = c_u[..., -1]
            m00 = 1.0 + a0 * z0[..., -1]; m01 = c1 * z1[..., -1]
            m10 = a0 * z0[..., 0]; m11 = 1.0 + c1 * z1[..., 0]
            det = m00 * m11 - m01 * m10
            v0 = y_sol[..., -1]; v1 = y_sol[..., 0]
            w0 = (m11 * v0 - m01 * v1) / det
            w1 = (-m10 * v0 + m00 * v1) / det
            out = y_sol - (a0 * w0)[..., None] * z0 - (c1 * w1)[..., None] * z1
            psi = np.moveaxis(out, -1, axis)

        # 3. Implicit drift-diffusion in s with EXACT Neumann BC -d_s psi(0) = f_t
        cs = C_mu * S_rate * dt / (ds * ds)
        ca = alpha * dt / ds
        a_s = -cs; c_s = -(cs + ca); b_s = 1.0 + 2.0 * cs + ca
        b_s[0] = 1.0 + 2.0 * cs[0] + ca[0]; c_s[0] = -(2.0 * cs[0] + ca[0])
        b_s[-1] = 1.0; a_s[-1] = 0.0
        rhs = psi.copy()
        rhs[0] += (2.0 * cs[0]) * ds * f_t
        rhs[-1] = psi0[-1]
        inv_bs = np.empty_like(b_s); cp_s = np.empty_like(b_s)
        inv_bs[0] = 1.0 / b_s[0]; cp_s[0] = c_s[0] * inv_bs[0]
        for i in range(1, Ns):
            inv_bs[i] = 1.0 / (b_s[i] - a_s[i] * cp_s[i - 1])
            if i < Ns - 1: cp_s[i] = c_s[i] * inv_bs[i]
        dp = np.empty_like(rhs); dp[0] = rhs[0] * inv_bs[0]
        for i in range(1, Ns): dp[i] = (rhs[i] - a_s[i] * dp[i - 1]) * inv_bs[i]
        psi[-1] = dp[-1]
        for i in range(Ns - 2, -1, -1): psi[i] = dp[i] - cp_s[i] * psi[i + 1]

    E1 = calc_D(psi) - 2.0 * float(np.mean(f_t * psi[0]))
    # Also compute exact R_eps(f0) - R_eps(f1) directly from FFT!
    f1_hat = np.fft.fft2(f_t)
    R0 = float(np.sum(np.abs(f0_hat[nz]) ** 2 * k0(K_norm[nz] * eps))) / (n ** 4)
    R1 = float(np.sum(np.abs(f1_hat[nz]) ** 2 * k0(K_norm[nz] * eps))) / (n ** 4)
    return E1 - E0, R0 - R1, action


def make_radial_vortex(rho, amp=1.0):
    """Referee Obstruction 57(a): smooth radial vortex of support radius rho, rigid on r <= rho/2."""
    def v_func(t, X, Y):
        dx = ((X - 0.5 + 0.5) % 1.0) - 0.5
        dy = ((Y - 0.5 + 0.5) % 1.0) - 0.5
        rad = np.sqrt(dx ** 2 + dy ** 2)
        # Smooth bump omega(rad): constant omega0 on rad <= rho/2, smooth cosine cutoff to 0 at rad = rho
        # Action = int |Dv| ~ omega0 * rho^2, so set omega0 = amp / (rho^2) -> fixed O(1) action!
        omega0 = amp / (rho ** 2)
        u = np.clip((rad - 0.5 * rho) / (0.5 * rho), 0.0, 1.0)
        omega = omega0 * 0.5 * (1.0 + np.cos(np.pi * u))
        omega = np.where(rad < rho, omega, 0.0)
        return -omega * dy, omega * dx
    return v_func


def make_detmax_flow(n):
    """Referee Obstruction 57(b): horizontal jump shear + disjoint lacunary bands."""
    def v_func(t, X, Y):
        # Smooth horizontal jump shear (smoothed at scale 1/(2n))
        dy = ((Y - 0.5 + 0.5) % 1.0) - 0.5
        vx = 0.25 * np.tanh(dy * (0.5 * n)) * np.cos(2.0 * np.pi * dy)
        vy = np.zeros_like(X)
        # Add disjoint lacunary bands with stream function psi_j = a_j r_j cos(2pi k_j x) chi((y - y_j)/r_j)
        # Choose k_j = 4, 8, 16 (or up to n/4), r_j = 1/(2pi k_j), a_j = 1/j^2
        centers = [0.15, 0.30, 0.72, 0.85]
        ks = [2, 4, 8, 16]
        for idx, (yc, kj) in enumerate(zip(centers, ks)):
            if kj > n // 4:
                continue
            j = idx + 1
            aj = 0.5 / (j * j)
            rj = 1.0 / (2.0 * np.pi * kj)
            yy = ((Y - yc + 0.5) % 1.0) - 0.5
            env = np.exp(-0.5 * (yy / rj) ** 2)
            denv_dy = -(yy / (rj * rj)) * env
            # psi_j = aj * rj * cos(2pi kj x) * env
            # vx += d(psi_j)/dy, vy += -d(psi_j)/dx
            vx += aj * rj * np.cos(2.0 * np.pi * kj * X) * denv_dy
            vy += aj * rj * (2.0 * np.pi * kj) * np.sin(2.0 * np.pi * kj * X) * env
        return vx, vy
    return v_func


def main():
    check_kx32_convergence()

    print("\n" + "=" * 88)
    print("2. FULL 3D REFEREE OBSTRUCTION 57(a) (RADIAL VORTEX) & 57(b) (DET-MAX) AUDIT")
    print("=" * 88)
    for n in [32, 64]:
        xg = np.arange(n) / n
        XX, YY = np.meshgrid(xg, xg, indexing='ij')
        f_sgn = np.where(YY < 0.5, 1.0, -1.0)
        f_tilt = np.cos(2.0 * np.pi * (XX + YY)) + 0.5 * np.cos(4.0 * np.pi * (XX - YY))
        f_tilt /= np.max(np.abs(f_tilt))

        print(f"\n  [n = {n}, eps = 1/{n}]")
        for label, rho in [("Vortex(rho=n^-1/3)", n ** (-1/3)), ("Vortex(rho=n^-1/2)", n ** (-1/2))]:
            vf = make_radial_vortex(rho, amp=0.15)
            for fname, f0 in [("sgn(y)", f_sgn), ("Tilt", f_tilt)]:
                dE, dR, act = eval_3d_drift_diffusion_2d_flow(vf, n, f0, c_a=1.0, C_mu=2.0, n_steps=40, Ns=24)
                print(f"    {label:20s} {fname:6s}: act={act:.4f} | dR={dR:+.4f} <= dE={dE:+.4f} | dE/act={dE/(act+1e-12):+.4f}")

        vf_dm = make_detmax_flow(n)
        for fname, f0 in [("sgn(y)", f_sgn), ("Tilt", f_tilt)]:
            dE, dR, act = eval_3d_drift_diffusion_2d_flow(vf_dm, n, f0, c_a=1.0, C_mu=2.0, n_steps=40, Ns=24)
            print(f"    {'Referee_DETMAX':20s} {fname:6s}: act={act:.4f} | dR={dR:+.4f} <= dE={dE:+.4f} | dE/act={dE/(act+1e-12):+.4f}")


if __name__ == "__main__":
    main()

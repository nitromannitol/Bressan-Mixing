import numpy as np
import math
from scipy.special import k0, k1

def verify_unweighted_l2_counterexample():
    print("=== Part 1: Verify Unweighted L^2 Operator Counterexample (1D Smooth Ramp Shear, Action = 1) ===")
    # On T^2, smooth 1D ramp shear W_1^{-1}(x, y) = (x - g(y), y) with TV(g) = 1.
    # Take g(y) = 0.5 * tanh(y / gamma) (periodicized on [-0.5, 0.5] via smooth bump).
    # Actually simplest exact periodic version: g(y) = 0.25 * (1 + erf(y/gamma)) for |y| < 0.25, smoothed back at y=0.5.
    # For clean exact 1D+1D FFT, use g(y) = 0.5 * sin(2 pi y) concentrated? Better: exact bump ramp:
    # g(y) = 0.5 * (1 / (1 + exp(-y/gamma)) - 1 / (1 + exp(-(y-0.5)/gamma)) ...)
    # Even simpler: 1D periodic smooth ramp g(y) with slope 1/(2*gamma) on |y| <= gamma, action TV(g) <= 2.
    for N in [256, 512, 1024]:
        eps = 1.0 / N
        gamma = math.sqrt(eps)
        ys = np.linspace(-0.5, 0.5, N, endpoint=False)
        # Periodic smooth ramp of amplitude 0.5, transition width gamma at y=0 and return at y=+-0.5
        # Use cosine ramp on [-gamma, gamma] and linear return on [gamma, 0.5] -> TV(g) = 1.0
        g = np.zeros(N)
        for i, y in enumerate(ys):
            if abs(y) <= gamma:
                g[i] = 0.25 * math.sin(0.5 * math.pi * y / gamma)
            elif y > gamma:
                g[i] = 0.25 * (1.0 - 2.0 * (y - gamma) / (0.5 - gamma))
            else:
                g[i] = -0.25 * (1.0 - 2.0 * (-y - gamma) / (0.5 - gamma))
        tv_g = float(np.sum(np.abs(np.diff(np.append(g, g[0])))))
        # Mode kx = round(0.5 / gamma) -> horizontal wavelength ~ 2 gamma
        kx = max(1, int(round(0.25 / gamma)))
        # f(x, y) = chi(y / gamma) * e^{2 pi i kx x}
        chi = np.where(np.abs(ys) < gamma, np.cos(0.5 * math.pi * ys / gamma) ** 2, 0.0)
        chi = chi / math.sqrt(np.mean(chi ** 2))  # ||f||_L2 = 1
        # After shear W_1^{-1}(x, y) = (x - g(y), y), single kx mode multiplies chi(y) by exp(-2 pi i kx g(y))!
        chi_sh = chi * np.exp(-2j * math.pi * kx * g)

        # Compute exact Q_eps(f) and Q_eps(f o W_1^{-1}) via 1D FFT in y (exact because single kx mode!)
        ky = np.fft.fftfreq(N, d=1.0 / N)
        lam2 = (2.0 * math.pi) ** 2 * (kx ** 2 + ky ** 2)
        L_eps = 0.5 * np.log((1.0 + lam2) / (1.0 + (eps ** 2) * lam2))

        fhat = np.fft.fft(chi) / N
        ghat = np.fft.fft(chi_sh) / N
        Q_before = float(np.sum(L_eps * (np.abs(fhat) ** 2)))
        Q_after = float(np.sum(L_eps * (np.abs(ghat) ** 2)))
        diff = Q_after - Q_before
        print(f"N={N:4d} (eps=1/{N:4d}, log(1/eps)={math.log(N):.3f}): TV(g)={tv_g:.3f}, kx={kx:3d}, Q_bef={Q_before:.4f}, Q_aft={Q_after:.4f}, gain={diff:.4f}, gain/log(1/eps)={diff/math.log(N):.4f}")

def test_3d_flow_step_shear():
    print("\n=== Part 2: Exact 3D Hyperbolic Flow Test on Step Shear (Varying eps, U) ===")
    # Velocity v(x, y) = (U * H(y), 0) smoothed at scale r by Gaussian H_r:
    # V_x(y, r) = (U/2) * erf(y / (2 r))
    # d_y V_x = U / (2 sqrt(pi) r) * exp(-y^2 / (4 r^2))
    # d_r V_x = -U y / (2 sqrt(pi) r^2) * exp(-y^2 / (4 r^2))
    # Test radial velocity V_r = -c * U * exp(-y^2 / (4 r^2))  (i.e. alpha = c U / r * exp(-y^2 / (4 r^2)))
    # Integrate backward from t=1 to t=0: dR/ds = +c U exp(-y^2 / (4 R^2)), dX/ds = -V_x(y, R)
    # Note y is invariant! Compute EXACT H_eps(Psi) and B_eps(Psi; W_1) on y in [-0.5, 0.5], r in [eps, 1]!
    U = 0.1
    c_val = 2.0
    for eps in [1e-2, 1e-3, 1e-4]:
        # Build log-spaced grid in r and adaptive grid in y (fine near 0)
        ns = 80
        s_grid = np.linspace(0.0, math.log(1.0 / eps), ns)  # r = eps * exp(s)
        r_grid = eps * np.exp(s_grid)
        ds_step = s_grid[1] - s_grid[0]

        # Symmetric log-spaced y grid on [0, 0.5]
        y_pos = np.concatenate(([0.0], np.geomspace(eps * 0.2, 0.5, 120)))
        y_grid = np.concatenate((-y_pos[::-1][:-1], y_pos))
        ny = len(y_grid)

        # Solve ODE backward in time s_t in [0, 1] using RK4 with n_steps = 200
        # For each (y, r0), track X_0(y, r0) and R_0(y, r0) (since y_t = y is constant!)
        # Actually compute X_0(y, r), R_0(y, r) on the 2D (y, r) grid simultaneously!
        Y, R = np.meshgrid(y_grid, r_grid, indexing='ij')  # shape (ny, ns)
        X = np.zeros_like(Y)

        from scipy.special import erf
        n_t = 200
        dt = 1.0 / n_t
        Rc = R.copy()
        Xc = X.copy()
        for _ in range(n_t):
            # RK2 midpoint
            vx1 = 0.5 * U * erf(Y / (2.0 * Rc))
            vr1 = c_val * U * np.exp(-(Y ** 2) / (4.0 * Rc ** 2))
            Rm = Rc + 0.5 * dt * vr1
            vx2 = 0.5 * U * erf(Y / (2.0 * Rm))
            vr2 = c_val * U * np.exp(-(Y ** 2) / (4.0 * Rm ** 2))
            Xc = Xc - dt * vx2
            Rc = Rc + dt * vr2

        # Compute numerical derivatives dX/dy, dX/dr, dR/dy, dR/dr on interior grid
        # Map Psi(x, y, r) = (x + Xc(y, r), y, Rc(y, r))
        # D_{x, y, r} Psi = [[1, dX/dy, dX/dr], [0, 1, 0], [0, dR/dy, dR/dr]]
        # det D_{x, y, r} Psi = dR/dr
        # J_cyl = (r / Rc) * (dR/dr)
        # D_{H3} Psi = (r / Rc) * D_{x, y, r} Psi
        dX_dy = np.gradient(Xc, y_grid, axis=0)
        dR_dy = np.gradient(Rc, y_grid, axis=0)
        dX_dr = np.gradient(Xc, s_grid, axis=1) / R  # d/dr = (1/r) d/ds
        dR_dr = np.gradient(Rc, s_grid, axis=1) / R

        # Compute exact operator norm squared ||A||_op^2 and J_cyl at every grid point
        # A = (R / Rc) * [[1, dX_dy, dX_dr], [0, 1, 0], [0, dR_dy, dR_dr]]
        scale = R / Rc
        J_cyl = scale * dR_dr
        # Compute largest singular value squared of 3x3 matrix at each point
        A = np.zeros((ny, ns, 3, 3))
        A[:, :, 0, 0] = scale
        A[:, :, 0, 1] = scale * dX_dy
        A[:, :, 0, 2] = scale * dX_dr
        A[:, :, 1, 1] = scale
        A[:, :, 2, 1] = scale * dR_dy
        A[:, :, 2, 2] = scale * dR_dr
        svals = np.linalg.svd(A, compute_uv=False)  # shape (ny, ns, 3)
        op2 = svals[:, :, 0] ** 2
        excess = np.maximum(0.0, op2 - J_cyl)

        # Integrate excess dy ds (recall measure is dx dy dr / r = dx dy ds!)
        H_eps = float(np.trapz(np.trapz(excess, y_grid, axis=0), s_grid))

        # Boundary mismatch at r = eps (index 0 in s_grid):
        # Target W_1^{-1}(x, y) = (x - 0.5 * U * sgn(y), y)
        R_bnd = Rc[:, 0]
        X_bnd = Xc[:, 0]
        X_tgt = -0.5 * U * np.sign(y_grid)
        b_term = np.log(R_bnd / eps) + np.log(1.0 + np.abs(X_bnd - X_tgt) / R_bnd)
        B_eps = float(np.trapz(b_term, y_grid))

        # Also check exact D_eps(psi_1) - D_eps(psi_0) for adversarial f(x, y) = sgn(y)!
        # For f(x, y) = sgn(y), q = (r d_x psi, r d_y psi, r d_r psi) = (0, r/(r^2+y^2)?):
        # Exact G_r * sgn(y): d_r psi^* = -(1/r) * (Phi_r * sgn(y)), where Phi_r(y) = (1/2) r^2 / (r^2 + y^2)^(3/2)
        # Integral of Phi_r from -y to y: int_{-y}^y (1/2) r^2 / (r^2 + u^2)^(3/2) du = y / sqrt(r^2 + y^2)
        # So r d_r psi^* = -y / sqrt(r^2 + y^2), and r d_y psi^* = r * int Phi_r'(y-u) sgn(u) du = r / sqrt(r^2 + y^2)
        # Check: |q|^2 = (y^2 + r^2) / (r^2 + y^2) = 1 identically!
        qy = Rc / np.sqrt(Rc ** 2 + Y ** 2)
        qr = -Y / np.sqrt(Rc ** 2 + Y ** 2)
        # A^T q at (y, r): (0, scale*qy + scale*dR_dy*qr, scale*dR_dr*qr)
        Atq_y = scale * qy + scale * dR_dy * qr
        Atq_r = scale * dR_dr * qr
        diff_sgn = (Atq_y ** 2 + Atq_r ** 2) - 1.0  # since |q(y, r)|^2 = 1 everywhere!
        D_gain_sgn = float(np.trapz(np.trapz(diff_sgn, y_grid, axis=0), s_grid))

        print(f"eps={eps:.0e} (log(1/eps)={math.log(1/eps):.2f}): H_eps={H_eps:.4f} (H/U={H_eps/U:.2f}), B_eps={B_eps:.5f} (B/U={B_eps/U:.3f}), D_gain(sgn y)={D_gain_sgn:+.4f}")

if __name__ == "__main__":
    verify_unweighted_l2_counterexample()
    test_3d_flow_step_shear()

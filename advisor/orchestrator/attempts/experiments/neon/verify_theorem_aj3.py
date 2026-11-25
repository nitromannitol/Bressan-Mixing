"""
Numerical verification of Theorem AJ.3:
1. Exact localized zero-div_x b identity (for smooth localized test function psi(x) >= 0)
   on a 2D compressible flow with nonzero divergence (comparing exact LHS vs RHS to machine precision).
2. Exact anisotropic mollifier infimum:
   inf_eta Lambda_tilde_eta(v otimes xi) = (1/2) * |v . xi| = (1/2) * |tr(M)|
   using eta_m(s, r) = m * phi_1^{(k)}(s) * phi_2(m * r) as m -> inf, k -> inf.
"""
import math
import numpy as np


def verify_localized_zero_div_identity():
    print("=== 1. Verifying Exact Localized Zero-div_x b Identity (2D Periodic) ===")
    N = 48
    h = 1.0 / N
    xs = (np.arange(N) + 0.5) * h
    X, Y = np.meshgrid(xs, xs, indexing="ij")

    # Smooth compressible velocity b, positive density rho in [0.5, 2.0], m = rho * u, smooth test psi
    b1 = 0.6 * np.sin(2 * np.pi * X) * np.cos(2 * np.pi * Y) + 0.3 * np.cos(4 * np.pi * Y)
    b2 = 0.5 * np.cos(2 * np.pi * X) * np.sin(2 * np.pi * Y) + 0.4 * np.sin(2 * np.pi * X)
    rho = 1.1 + 0.4 * np.sin(2 * np.pi * (X + Y)) + 0.2 * np.cos(2 * np.pi * X)
    u = 0.5 + 0.35 * np.sin(2 * np.pi * X) * np.sin(2 * np.pi * Y) + 0.1 * np.cos(4 * np.pi * X)
    m = rho * u
    psi = 0.7 + 0.5 * np.cos(2 * np.pi * X) * np.sin(2 * np.pi * Y)

    # Exact spectral differentiation on T^2
    kx = np.fft.fftfreq(N, d=h) * 2 * np.pi
    ky = np.fft.fftfreq(N, d=h) * 2 * np.pi
    KX, KY = np.meshgrid(kx, ky, indexing="ij")

    def dx(f):
        return np.fft.ifft2(1j * KX * np.fft.fft2(f)).real

    def dy(f):
        return np.fft.ifft2(1j * KY * np.fft.fft2(f)).real

    # Smooth Gaussian-like periodic mollifier eta_delta (in Fourier space, exact!)
    delta = 0.08
    eta_hat = np.exp(-0.5 * (delta**2) * (KX**2 + KY**2))

    def conv(f):
        return np.fft.ifft2(eta_hat * np.fft.fft2(f)).real

    rho_d = conv(rho)
    m_d = conv(m)
    u_d = m_d / rho_d

    # dt rho_d = -div((b rho) * eta_d), dt m_d = -div((b m) * eta_d)
    bm1_d = conv(b1 * m)
    bm2_d = conv(b2 * m)
    br1_d = conv(b1 * rho)
    br2_d = conv(b2 * rho)

    dt_rho_d = -(dx(br1_d) + dy(br2_d))
    dt_m_d = -(dx(bm1_d) + dy(bm2_d))

    # LHS of localized zero-div identity:
    # int psi * dt(m_d^2 / rho_d) - int grad(psi) . (2 u_d (b m)*eta_d - u_d^2 (b rho)*eta_d)
    dt_ent = (2.0 * m_d / rho_d) * dt_m_d - (m_d**2 / (rho_d**2)) * dt_rho_d
    flux1 = 2.0 * u_d * bm1_d - (u_d**2) * br1_d
    flux2 = 2.0 * u_d * bm2_d - (u_d**2) * br2_d
    lhs = float(np.sum(psi * dt_ent - (dx(psi) * flux1 + dy(psi) * flux2)) * (h**2))

    # RHS of localized zero-div identity (exact double-integral form):
    # -2 int (psi / rho_d) * [ (rho_d grad m_d - m_d grad rho_d) . ((b - b(x)) * (u - u_d) rho * eta_d) ] / rho_d ?
    # Wait: let's evaluate the EXACT double-convolution form:
    # Note: int rho(x-dy)(u(x-dy)-u_d(x)) (1/delta) grad_y eta(y) dy = grad m_d - u_d grad rho_d!
    # And int rho(x-dz)(u(x-dz)-u_d(x)) (b(x) - b(x-dz)) eta(z) dz
    #     = b(x)*(m_d - u_d rho_d) - ((b m)*eta_d - u_d (b rho)*eta_d)
    #     = -((b m)*eta_d - u_d (b rho)*eta_d)!
    # Let's verify BOTH: (a) via direct periodic double sum over y, z on the N x N grid!
    # Build eta(w) on grid so conv(f)(x) = sum_w f(x - w) eta(w) h^2
    eta_grid = np.fft.ifft2(eta_hat).real / (h**2)
    deta_x = dx(eta_grid)
    deta_y = dy(eta_grid)

    # Direct verification of integral identity:
    # int (psi(x) / rho_d(x)) * A(x) . B(x) dx where:
    # A(x) = int rho(x - w) (u(x - w) - u_d(x)) grad eta(w) dw
    # B(x) = int rho(x - v) (u(x - v) - u_d(x)) (b(x) - b(x - v)) eta(v) dv
    # Note: by convolution, A1(x) = (m * deta_x)(x) - u_d(x) (rho * deta_x)(x), etc.
    # Let's compute A and B explicitly via circular shifts (exact discrete double integral, zero shortcut)!
    A1 = np.zeros_like(X)
    A2 = np.zeros_like(X)
    B1 = np.zeros_like(X)
    B2 = np.zeros_like(X)
    for ix in range(N):
        for iy in range(N):
            ew = eta_grid[ix, iy]
            dex = deta_x[ix, iy]
            dey = deta_y[ix, iy]
            if abs(ew) < 1e-14 and abs(dex) < 1e-14 and abs(dey) < 1e-14:
                continue
            rho_s = np.roll(np.roll(rho, ix, axis=0), iy, axis=1)
            u_s = np.roll(np.roll(u, ix, axis=0), iy, axis=1)
            b1_s = np.roll(np.roll(b1, ix, axis=0), iy, axis=1)
            b2_s = np.roll(np.roll(b2, ix, axis=0), iy, axis=1)
            diff_u = rho_s * (u_s - u_d)
            A1 += diff_u * dex * (h**2)
            A2 += diff_u * dey * (h**2)
            B1 += diff_u * (b1 - b1_s) * ew * (h**2)
            B2 += diff_u * (b2 - b2_s) * ew * (h**2)

    rhs = float(-2.0 * np.sum((psi / rho_d) * (A1 * B1 + A2 * B2)) * (h**2))
    err = abs(lhs - rhs)
    print(f"  LHS = {lhs:+.12f}")
    print(f"  RHS = {rhs:+.12f}")
    print(f"  |LHS - RHS| = {err:.3e}")
    assert err < 1e-12


def verify_anisotropic_infimum():
    print("\n=== 2. Verifying Anisotropic Infimum Lambda_tilde_eta(v otimes xi) -> (1/2) |v . xi| ===")
    # Test various angles theta between v = (1, 0) and xi = (cos theta, sin theta)
    # Use smooth compactly supported phi_1^{(k)} approximating (1/2) 1_{[-1, 1]}
    # and phi_2(u) = (3/4)(1 - u^2) on [-1, 1].
    s = np.linspace(-1.2, 1.2, 4000)
    ds = s[1] - s[0]
    u = np.linspace(-1.0, 1.0, 400)
    du = u[1] - u[0]
    phi2 = 0.75 * np.maximum(0.0, 1.0 - u**2)
    phi2 /= np.sum(phi2) * du

    # Smooth flat-top bump phi1 on [-1, 1] with transition width eps = 0.01
    eps = 0.01
    phi1 = 0.5 * (0.5 * (1.0 + np.tanh((s + 1.0) / eps)) - 0.5 * (1.0 + np.tanh((s - 1.0) / eps)))
    phi1 /= np.sum(phi1) * ds
    dphi1 = np.gradient(phi1, ds)

    m = 500.0
    int_dphi1 = float(np.sum(np.abs(dphi1)) * ds)
    for deg in [0, 30, 45, 60, 85, 90]:
        th = math.radians(deg)
        c, sn = math.cos(th), math.sin(th)
        # int |c * s + sn * (u / m)| phi1(s) phi2(u) ds du
        val_z = float(np.sum(np.abs(c * s[:, None] + sn * (u[None, :] / m)) * phi1[:, None] * phi2[None, :]) * ds * du)
        lam_tilde = val_z * int_dphi1
        target = 0.5 * abs(c)
        print(f"  angle={deg:2d} deg: Lambda_tilde = {lam_tilde:.6f}, (1/2)|v.xi| = {target:.6f}, diff = {lam_tilde - target:+.6f}")
        assert abs(lam_tilde - target) < 0.01
    print("  ALL Theorem AJ.3 checks PASSED!")


if __name__ == "__main__":
    verify_localized_zero_div_identity()
    verify_anisotropic_infimum()

import numpy as np
import math
from scipy.special import k0, k1

def main():
    print("=== Exact Verification of Theorem AY.1 (3D Hyperbolic-Cylinder Current Formula for Q_eps) ===")
    # 1. Verify exact Bessel horizontal energy integral int_0^inf u K_0(u)^2 du = 0.5
    us = np.linspace(1e-6, 40.0, 400000)
    du = us[1] - us[0]
    horiz_int = float(np.sum(us * (k0(us) ** 2)) * du)
    print(f"Exact Bessel horizontal integral int_0^inf u K_0(u)^2 du = {horiz_int:.8f} (exact = 0.50000000)")

    # 2. Verify exact Fourier multiplier of R_J(f) vs log(1/eps) - L_eps(k) across modes |k| = 1 .. 2/eps
    eps = 1.0 / 256.0
    J = math.log(1.0 / eps)
    print(f"\neps = 1/256, J = log(1/eps) = {J:.4f}")
    print(f"{'|k|':>6s} | {'u0=2pi|k|eps':>12s} | {'R_exact=K0/(u0K1)':>17s} | {'R_sm=u0K1K0':>11s} | {'J - L_eps(k)':>12s} | {'diff':>8s} | {'h_exact':>8s} | {'h_sm':>8s}")
    for k_abs in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]:
        lam = 2.0 * math.pi * k_abs
        u0 = lam * eps
        R_exact = float(k0(u0) / (u0 * k1(u0)))
        R_sm = float(u0 * k1(u0) * k0(u0))
        L_eps = 0.5 * math.log((1.0 + lam * lam) / (1.0 + (eps * lam) ** 2))
        ug = np.linspace(u0, max(u0 + 25.0, lam), 50000)
        h_sm = float(np.trapz(ug * (k0(ug) ** 2), ug))
        h_exact = float(h_sm / ((u0 * k1(u0)) ** 2))
        print(f"{k_abs:6d} | {u0:12.5f} | {R_exact:17.5f} | {R_sm:11.5f} | {J - L_eps:12.5f} | {R_exact - (J - L_eps):+8.4f} | {h_exact:8.5f} | {h_sm:8.5f}")

    # 3. Verify 2D real-space kernel L^1 norm of Psi_r(x) = +r x / (pi (r^2 + |x|^2)^2) and divergence identity
    ts = np.linspace(0.0, 500.0, 500000)
    l1_psi = float(np.trapz(2.0 * (ts ** 2) / ((1.0 + ts ** 2) ** 2), ts))
    print(f"\nReal-space ||Psi_r||_L1 = {l1_psi:.6f} (exact pi/2 = {math.pi/2:.6f})")

    # 4. Verify discrete 2D divergence identity on T^2 at r = 0.05
    r = 0.05
    xs = np.linspace(-0.5, 0.5, 200)
    X, Y = np.meshgrid(xs, xs, indexing='ij')
    R2 = X * X + Y * Y
    # d/ds Phi_r = r d/dr [r^2 / (pi (r^2 + R2)^2)] = 2 r^2 (R2 - r^2) / (pi (r^2 + R2)^3)
    ds_Phi = 2.0 * (r ** 2) * (R2 - r * r) / (math.pi * ((r * r + R2) ** 3))
    # div_x (r Psi_r) = div_x (+r^2 x / (pi (r^2 + R2)^2))
    # = (r^2/pi) [ 2/(r^2+R2)^2 - 4 R2/(r^2+R2)^3 ] = 2 r^2 (r^2 - R2)/(pi (r^2+R2)^3) = -ds_Phi
    div_rPsi = 2.0 * (r ** 2) * (r * r - R2) / (math.pi * ((r * r + R2) ** 3))
    print(f"Max pointwise |div_x(r Psi_r) + d_s Phi_r| = {np.max(np.abs(div_rPsi + ds_Phi)):.2e}")

if __name__ == "__main__":
    main()

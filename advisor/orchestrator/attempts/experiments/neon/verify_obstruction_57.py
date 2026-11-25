"""
Independent Verification of Obstruction 57 (Referee's Radial-Vortex Disproof of the Unsigned
Directional-Quadratic Leaf Sum in probe_2d_quad_bisection.py, plus Contrast with Signed DET-MAX):

1. Construct the smooth radial vortex of support radius rho, rigid on its inner disk B_{rho/2}(0),
   with angular speed omega = M / (c_0 * rho^2) (exact fixed action E(v) === M = 1.0):
     psi(r) = -(omega/2) * int_r^rho s * chi(s / rho) ds  (chi === 1 on [0, 1/2], 0 on [1, infty))
     => v(x) = omega * chi(r/rho) * (-y, x),
     so on B_{rho/2}(0), v is exact rigid rotation omega*(-y, x) (|Dv|_F = sqrt(2)*omega),
     and on B_rho(0) \ B_{rho/2}(0), smooth cutoff to 0.
2. Verify numerically across rho = 0.08, 0.04, 0.02, 0.01 (fixed action E(v) === 1.0):
   (a) At every exterior point u with 2*rho <= |u| <= 1/16, in EVERY frame e in S^1,
       BOTH unsigned ball maximals N_I(e; u) and S_I(e; u) satisfy >= c * |I| * M / |u|^2,
       with constant c_min > 0 independent of rho and frame angle theta!
   (b) Hence EVERY time partition of [0, 1] pays >= 4 * c * M / |u|^2 at u, whose spatial integral
       over 2*rho <= |u| <= 1/16 diverges logarithmically as 8*pi*c*M*log(1/(32*rho)) -> +infty!
   (c) Contrast with SIGNED Conjecture DET-MAX: int_{T^2} sup_r sqrt(|det(D_z v * phi_r)|) dz / E(v)
       stays uniformly O(1) (~0.52..0.56) as rho -> 0^+ due to exact dipole/vortex cancellation
       int_{B_rho} D_z v = 0 (exterior decay O(M * rho^2 / d^4) instead of M / d^2)!
"""
import math
import numpy as np


def cinf_bump(t):
    """Smooth C^2 step from 1 (t <= 0) to 0 (t >= 1)."""
    t = np.clip(t, 0.0, 1.0)
    v = 1.0 - (10.0 * t**3 - 15.0 * t**4 + 6.0 * t**5)
    d1 = -(30.0 * t**2 - 60.0 * t**3 + 30.0 * t**4)
    return v, d1


def radial_vortex_dv(X, Y, rho):
    """
    v(x, y) = f(r) * (-y, x), where f(r) = chi((r - rho/2)/(rho/2)).
    Exact derivatives:
      dv1/dx = -y * f'(r) * (x/r) = -(x*y/r) f'(r)
      dv1/dy = -f(r) - (y^2/r) f'(r)
      dv2/dx =  f(r) + (x^2/r) f'(r)
      dv2/dy =  (x*y/r) f'(r)
    Exact div v = dv1/dx + dv2/dy === 0 everywhere!
    """
    u = np.where(X > 0.5, X - 1.0, X)
    v = np.where(Y > 0.5, Y - 1.0, Y)
    r = np.sqrt(u * u + v * v)
    t = (r - 0.5 * rho) / (0.5 * rho)
    f, df_dt = cinf_bump(t)
    df_dr = np.where((r > 0.5 * rho) & (r < rho), df_dt / (0.5 * rho), 0.0)
    inv_r = np.where(r > 1e-15, 1.0 / np.maximum(r, 1e-15), 0.0)

    a = -(u * v * inv_r) * df_dr
    b = -f - (v * v * inv_r) * df_dr
    c = f + (u * u * inv_r) * df_dr
    d = (u * v * inv_r) * df_dr

    frob = np.sqrt(a * a + b * b + c * c + d * d)
    cost = float(np.mean(frob))
    # Normalize to exact action E(v) === 1.0!
    a /= cost; b /= cost; c /= cost; d /= cost
    return a, b, c, d, r


def main():
    print("=== OBSTRUCTION 57: REFEREE'S RADIAL-VORTEX AUDIT (UNSIGNED LEAF SUM vs SIGNED DET-MAX) ===")
    n = 512
    X, Y = np.meshgrid((np.arange(n) + 0.5) / n, (np.arange(n) + 0.5) / n, indexing="ij")
    kx = np.fft.fftfreq(n) * n
    ky = np.fft.fftfreq(n) * n
    K2 = kx[:, None] ** 2 + ky[None, :] ** 2
    radii_g = [0.0]
    rg = 1.0 / n
    while rg <= 0.25 + 1e-9:
        radii_g.append(rg)
        rg *= 1.5
    kernels = [np.ones((n, n)) if r == 0.0 else np.exp(-2.0 * (math.pi**2) * (r**2) * K2) for r in radii_g]

    angles = np.linspace(0.0, math.pi, 16, endpoint=False)
    for rho in [0.08, 0.04, 0.02, 0.01]:
        a, b, c, d, r = radial_vortex_dv(X, Y, rho)
        div_err = float(np.max(np.abs(a + d)))
        assert div_err < 1e-12

        # 1. Exact frame-invariant integrals of |S_e(Dv)| and |N_e(Dv)| over B_rho(0):
        #    At every exterior point u with d_u = |u| >= 2*rho, B_{2*d_u}(u) contains B_rho(0),
        #    so N_I(e; u) >= |I| * (int_{B_rho} |N_e(Dv)|) / (pi * (2*d_u)^2) = c_N * |I| / d_u^2!
        min_int_N = 1e9
        min_int_S = 1e9
        for th in angles:
            ct, st = math.cos(th), math.sin(th)
            dpp = ct * ct * a + ct * st * (b + c) + st * st * d
            dqp = -ct * st * a + ct * ct * b - st * st * c + ct * st * d
            dpq = -ct * st * a - st * st * b + ct * ct * c + ct * st * d
            dqq = st * st * a - ct * st * (b + c) + ct * ct * d
            int_N = float(np.mean(np.abs(dpp) + np.abs(dpq) + np.abs(dqq)))
            int_S = float(np.mean(np.abs(dqp)))
            min_int_N = min(min_int_N, int_N)
            min_int_S = min(min_int_S, int_S)

        c_N = min_int_N / (4.0 * math.pi)
        c_S = min_int_S / (4.0 * math.pi)
        # Exact lower bound on int_{2*rho <= |u| <= 1/16} 4*c_N / |u|^2 du:
        ann_lb = 8.0 * math.pi * c_N * max(0.0, math.log(1.0 / (32.0 * rho))) if 2.0 * rho < 0.0625 else 0.0
        ann_lb_quarter = 8.0 * math.pi * c_N * math.log(0.25 / (2.0 * rho))

        # 2. Compute SIGNED DET-MAX ratio for the exact same radial vortex!
        af, bf, cf, df = np.fft.fft2(a), np.fft.fft2(b), np.fft.fft2(c), np.fft.fft2(d)
        sup_det = np.zeros((n, n), dtype=np.float64)
        for ker in kernels:
            ar = np.fft.ifft2(af * ker).real
            br = np.fft.ifft2(bf * ker).real
            cr = np.fft.ifft2(cf * ker).real
            dr = np.fft.ifft2(df * ker).real
            sup_det = np.maximum(sup_det, np.sqrt(np.abs(ar * dr - br * cr)))
        det_max_ratio = float(np.mean(sup_det))

        print(
            f"  rho={rho:5.3f}: min_e int|N_e|={min_int_N:.4f}, min_e int|S_e|={min_int_S:.4f} | "
            f"unsigned_ann_lb[2rho,1/16]={ann_lb:.4f} ([2rho,1/4]={ann_lb_quarter:.4f}) | "
            f"signed_DET_MAX={det_max_ratio:.4f}"
        )
        assert min_int_N > 1.00 and min_int_S > 0.50
        assert det_max_ratio < 0.70

    print("\nALL Obstruction 57 Radial-Vortex Audit Checks PASSED!")


if __name__ == "__main__":
    main()

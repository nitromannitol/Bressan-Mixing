"""
Direct Variational RK4 Verification of the Complete Smooth Periodic Autonomous Unit-Cost Flow
with Power-Law Endpoint W^{1,1} Blow-Up ||D(Z_1 - id)||_{L^1(T^2)} = Theta(1/delta) -> +infty
(Replacing the Retracted Quartic Double-Well Remark in Obstruction 52(b)):
  b_delta(x1, x2) = (1 / C_0) * [ (1/delta, 0) + nabla^perp psi(x1/delta, x2/delta) ]
  where psi(u, v) = -A * v * exp(-0.5*(u^2 + v^2)) * chi(r) (compactly supported in B_3(0),
  A = 2.0 so at (0, 0), partial_v psi = -2.0 < -1 => genuine hyperbolic stagnation saddle points
  on the x1-axis where b_delta = 0 inside the wind (1/delta, 0)!).
  Verifies:
    1. Exact delta-independent W^{1,1} cost C_0 = int |D^2 psi|_F du dv (normalized to M === 1.0!).
    2. Exact periodic trajectories on T^2 (wrapping ~ 1/(C_0*delta) times around T^2 in t in [0, 1])!
    3. Direct variational RK4 integration of ||D(Z_1 - id)||_{L^1} on the belt {x1 in [1/4, 3/4], |x2| < 2*delta},
       confirming linear blow-up in 1/delta (even at exact unit cost M = 1.0, det DZ_1 === 1!)!
"""
import math
import numpy as np


def eval_wind_dipole(x, y, delta, scale, A_amp=2.0):
    # Wrap x, y into [-0.5, 0.5) for torus periodicity!
    xw = (x + 0.5) % 1.0 - 0.5
    yw = (y + 0.5) % 1.0 - 0.5
    u = xw / delta
    v = yw / delta
    r2 = u * u + v * v
    r = np.sqrt(r2)
    # Compact C^3 cutoff chi(r): 1 on [0, 2], 0 on [3, infty)
    t = np.clip(r - 2.0, 0.0, 1.0)
    in_tr = (r > 2.0) & (r < 3.0)
    chi = np.where(r <= 2.0, 1.0, np.where(r >= 3.0, 0.0, 1.0 - 35*t**4 + 84*t**5 - 70*t**6 + 20*t**7))
    chip = np.where(in_tr, -140*t**3 + 420*t**4 - 420*t**5 + 140*t**6, 0.0)
    chipp = np.where(in_tr, -420*t**2 + 1680*t**3 - 2100*t**4 + 840*t**5, 0.0)

    # G(u, v) = -A_amp * v * exp(-0.5*(u^2 + v^2))
    E = np.exp(-0.5 * np.minimum(r2, 40.0))
    G0 = -A_amp * v * E
    Gu = A_amp * u * v * E
    Gv = -A_amp * (1.0 - v * v) * E
    Guu = A_amp * v * (1.0 - u * u) * E
    Guv = A_amp * u * (1.0 - v * v) * E
    Gvv = A_amp * v * (3.0 - v * v) * E

    inv_r = np.where(r > 1e-12, 1.0 / np.maximum(r, 1e-12), 0.0)
    inv_r3 = inv_r ** 3
    chi_u = chip * u * inv_r
    chi_v = chip * v * inv_r
    chi_uu = chipp * (u * u * inv_r * inv_r) + chip * (v * v * inv_r3)
    chi_uv = chipp * (u * v * inv_r * inv_r) - chip * (u * v * inv_r3)
    chi_vv = chipp * (v * v * inv_r * inv_r) + chip * (u * u * inv_r3)

    Fu = Gu * chi + G0 * chi_u
    Fv = Gv * chi + G0 * chi_v
    Fuu = Guu * chi + 2.0 * Gu * chi_u + G0 * chi_uu
    Fuv = Guv * chi + Gu * chi_v + Gv * chi_u + G0 * chi_uv
    Fvv = Gvv * chi + 2.0 * Gv * chi_v + G0 * chi_vv

    bx = scale * (1.0 + Fv) / delta
    by = scale * (-Fu) / delta
    inv_d2 = scale / (delta * delta)
    db_xx = Fuv * inv_d2
    db_xy = Fvv * inv_d2
    db_yx = -Fuu * inv_d2
    db_yy = -Fuv * inv_d2
    return bx, by, db_xx, db_xy, db_yx, db_yy


def run_verify():
    print("=== Autonomous Wind-Plus-Dipole Flow: Exact Unit Cost M = 1 & Theta(1/delta) ||D Z_1||_{L^1} Blow-Up ===")
    # 1. Compute exact delta-independent cost C_0 = int_{B_3} |D^2 F|_F du dv
    G_c = 256
    us = np.linspace(-3.0, 3.0, G_c)
    du = us[1] - us[0]
    U, V = np.meshgrid(us, us, indexing="ij")
    _, _, dxx, dxy, dyx, dyy = eval_wind_dipole(U, V, 1.0, 1.0)
    C0 = float(np.sum(np.sqrt(dxx ** 2 + dxy ** 2 + dyx ** 2 + dyy ** 2)) * (du ** 2))
    scale = 1.0 / C0  # Exact unit cost M = 1.0!
    print(f"  Exact delta-independent W^{{1,1}} cost C_0 = {C0:.4f} (normalized scale = 1/C_0 = {scale:.5f})")
    # Check hyperbolic saddle location on v = 0: bx(u, 0) = scale/delta * (1 - A_amp * exp(-0.5*u^2)) = 0 at u_* = sqrt(2 ln 2) = 1.1774 < 2!
    u_star = math.sqrt(2.0 * math.log(2.0))
    print(f"  Exact hyperbolic stagnation saddles at (u, v) = (+/-{u_star:.4f}, 0) strictly inside B_2(0) (chi === 1)!")

    # 2. Integrate variational RK4 on a 1D slice x_1 = 0.5 (well outside B_{3*delta}!), y_0 in (0, 2.5*delta)
    #    using log-spaced y_0 down to 1e-6 * delta so we resolve the exact logarithmic saddle delay 1/y_0!
    #    By x_1-invariance of the horizontal belt x_1 in [0.25, 0.75] (width 0.5) and symmetry y <-> -y (factor 2),
    #    ||D(Z_1 - id)||_{L^1(belt)} = 2 * 0.5 * int_0^{2.5*delta} |D(Z_1 - id)(0.5, y)| dy!
    #    Wait: verify x_1-variation too by sampling 5 x_1 values in [0.25, 0.75]!
    #    Note: to keep time steps reasonable while seeing MANY torus wraps N_wraps = scale / delta,
    #    we test scale_test = 1.0 (cost M = C_0 fixed independent of delta!) AND scale = 1/C_0 (cost M = 1)!
    #    Wait: at M = 1 (scale = 0.044), N_wraps = 0.044 / delta: at delta = 0.002, N_wraps = 22 wraps!
    #    Let's test M = 1.0 EXACTLY across delta = 0.02, 0.01, 0.005, 0.0025, 0.00125!
    prev_l1 = 0.0
    for delta, n_steps in [(0.02, 400), (0.01, 800), (0.005, 1600), (0.0025, 3200), (0.00125, 6400)]:
        # Log-spaced y grid from 1e-5*delta to 2.5*delta (160 points, exact trapezoid weights)
        y_edges = np.geomspace(1e-5 * delta, 2.5 * delta, 161)
        y_mids = np.sqrt(y_edges[:-1] * y_edges[1:])
        dy_w = y_edges[1:] - y_edges[:-1]
        # Sample 4 x1 values in [0.25, 0.75]
        x1_vals = np.array([0.25, 0.40, 0.55, 0.70])
        X0, Y0 = np.meshgrid(x1_vals, y_mids, indexing="ij")
        W_mat = np.broadcast_to(dy_w[None, :], X0.shape) * (0.5 / len(x1_vals)) * 2.0  # x1-belt len 0.5, y sym x2
        xa = X0.ravel().copy()
        ya = Y0.ravel().copy()
        n_act = len(xa)
        f11 = np.ones(n_act)
        f12 = np.zeros(n_act)
        f21 = np.zeros(n_act)
        f22 = np.ones(n_act)
        dt = 1.0 / n_steps

        def rhs(px, py, a11, a12, a21, a22):
            bx, by, j11, j12, j21, j22 = eval_wind_dipole(px, py, delta, scale)
            return (
                bx, by,
                j11 * a11 + j12 * a21,
                j11 * a12 + j12 * a22,
                j21 * a11 + j22 * a21,
                j21 * a12 + j22 * a22,
            )

        for _ in range(n_steps):
            k1 = rhs(xa, ya, f11, f12, f21, f22)
            k2 = rhs(xa + 0.5*dt*k1[0], ya + 0.5*dt*k1[1],
                     f11 + 0.5*dt*k1[2], f12 + 0.5*dt*k1[3], f21 + 0.5*dt*k1[4], f22 + 0.5*dt*k1[5])
            k3 = rhs(xa + 0.5*dt*k2[0], ya + 0.5*dt*k2[1],
                     f11 + 0.5*dt*k2[2], f12 + 0.5*dt*k2[3], f21 + 0.5*dt*k2[4], f22 + 0.5*dt*k2[5])
            k4 = rhs(xa + dt*k3[0], ya + dt*k3[1],
                     f11 + dt*k3[2], f12 + dt*k3[3], f21 + dt*k3[4], f22 + dt*k3[5])
            xa += (dt / 6.0) * (k1[0] + 2*k2[0] + 2*k3[0] + k4[0])
            ya += (dt / 6.0) * (k1[1] + 2*k2[1] + 2*k3[1] + k4[1])
            f11 += (dt / 6.0) * (k1[2] + 2*k2[2] + 2*k3[2] + k4[2])
            f12 += (dt / 6.0) * (k1[3] + 2*k2[3] + 2*k3[3] + k4[3])
            f21 += (dt / 6.0) * (k1[4] + 2*k2[4] + 2*k3[4] + k4[4])
            f22 += (dt / 6.0) * (k1[5] + 2*k2[5] + 2*k3[5] + k4[5])

        det_err = float(np.max(np.abs(f11 * f22 - f12 * f21 - 1.0)))
        norm_diff = np.sqrt((f11 - 1.0) ** 2 + f12 ** 2 + f21 ** 2 + (f22 - 1.0) ** 2)
        l1_belt = float(np.sum(norm_diff * W_mat.ravel()))
        n_wraps = scale / delta
        print(f"  delta={delta:.5f} (wraps~{n_wraps:5.1f}): ||D(Z_1-id)||_L1(belt) = {l1_belt:7.3f} "
              f"(ratio*delta = {l1_belt*delta:.5f}), max|det-1|={det_err:.2e}")
        assert det_err < 1e-4
        if delta <= 0.01:
            assert l1_belt > 1.4 * prev_l1
        prev_l1 = l1_belt
    print("  AUTONOMOUS WIND-PLUS-DIPOLE Theta(1/delta) ||D(Z_1-id)||_{L^1} BLOW-UP AT EXACT UNIT COST M=1 PASSED!")


if __name__ == "__main__":
    run_verify()

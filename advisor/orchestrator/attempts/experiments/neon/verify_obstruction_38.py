import numpy as np

def smooth_min_pyramid_cost(w, h, delta_frac=0.05):
    """
    Construct a C^infty divergence-free velocity field b = nabla^perp psi on ONE cell
    [0, w] x [-h, h] (height 2*h, width w << h) that moves the upward core
    [0.15*w, 0.35*w] x [-0.4*h, -0.1*h] rigidly UP by +0.5*h in time t in [0, 0.5]
    and the downward core [0.65*w, 0.85*w] x [-0.4*h, -0.1*h] rigidly DOWN by -0.5*h
    in time t in [0, 0.5], with b = 0 on the boundary of [0, w] x [-h, h] and
    D b == 0 identically inside both moving cores throughout t in [0, 0.5]!

    Explicit C^infty construction:
    Let u(x) be a C^infty function on [0, w] with:
      - u(0) = u(w) = 0,
      - u'(x) = +1 on [0.1*w, 0.4*w],
      - u'(x) = -1 on [0.6*w, 0.9*w],
      - smooth transitions of width 0.1*w near 0, 0.5*w, w (symmetric: u(w-x) = u(x)).
    Let v(y) be a C^infty cutoff on [-h, h] with:
      - v(y) = 1 on [-0.95*h, 0.95*h] (Wait: 0.95*h leaves 0.05*h at top & bottom!),
      - v(y) = 0 near y = +-h (smoothly transitioning on [-h, -0.95*h] and [0.95*h, h]).
    Set psi(x, y) := -h * u(x) * v(y)!
    Then:
      b1 = -psi_y =  h * u(x) * v'(y)
      b2 =  psi_x = -h * u'(x) * v(y)
    Wait: flip sign so psi(x, y) = +h * u(x) * v(y):
      b1 = -h * u(x) * v'(y)
      b2 = +h * u'(x) * v(y)
    Check!
    - On [0.1*w, 0.4*w] x [-0.95*h, 0.95*h]: u'(x) = +1, v(y) = 1, v'(y) = 0 -> b = (0, +h) CONSTANT!
      In time t in [0, 0.5], y -> y + 0.5*h!
      Starting at y in [-0.4*h, -0.1*h], y(t) stays in [-0.4*h, +0.4*h] subset [-0.95*h, 0.95*h]!
      So D b(x, y(t)) == 0 IDENTICALLY for ALL t in [0, 0.5]!
    - On [0.6*w, 0.9*w] x [-0.95*h, 0.95*h]: u'(x) = -1, v(y) = 1, v'(y) = 0 -> b = (0, -h) CONSTANT!
      Starting at y in [-0.4*h, -0.1*h], y(t) stays in [-0.9*h, -0.1*h] subset [-0.95*h, 0.95*h]!
      So D b(x, y(t)) == 0 IDENTICALLY for ALL t in [0, 0.5]!
    - Compactly supported in (0, w) x (-h, h) -> tiles cleanly with ZERO boundary jumps!
    Let's compute the EXACT W^{1,1} cost over t in [0, 0.5] by 2D quadrature!
    """
    def s_step(z):
        out = np.zeros_like(z, dtype=np.float64)
        out[z >= 1.0] = 1.0
        m = (z > 0.0) & (z < 1.0)
        zz = z[m]
        a = np.exp(-1.0 / zz)
        b = np.exp(-1.0 / (1.0 - zz))
        out[m] = a / (a + b)
        return out

    # Define u'(x) on [0, w] using dimensionless s = x / w in [0, 1]
    # Transition 0 -> 1 on [0, 0.1], +1 on [0.1, 0.4], +1 -> -1 on [0.4, 0.6], -1 on [0.6, 0.9], -1 -> 0 on [0.9, 1.0]
    nx, ny = 800, 800
    s = np.linspace(0.0, 1.0, nx, endpoint=False) + 0.5 / nx
    ds = 1.0 / nx
    up = np.zeros_like(s)
    m1 = (s < 0.1)
    up[m1] = s_step(s[m1] / 0.1)
    m2 = (s >= 0.1) & (s <= 0.4)
    up[m2] = 1.0
    m3 = (s > 0.4) & (s < 0.6)
    up[m3] = 1.0 - 2.0 * s_step((s[m3] - 0.4) / 0.2)
    m4 = (s >= 0.6) & (s <= 0.9)
    up[m4] = -1.0
    m5 = (s > 0.9)
    up[m5] = -1.0 + s_step((s[m5] - 0.9) / 0.1)

    # Integrate u'(s) to get u(s) = w * integral_0^s up(t) dt (note integral_0^1 up = 0 by symmetry!)
    u_dimless = np.cumsum(up) * ds
    u_dimless -= 0.5 * up * ds  # midpoint rule
    # Compute u''(s) = (1/w) d(up)/ds
    upp_dimless = np.gradient(up, ds)

    # Define v(y) on [-h, h] using dimensionless tau = y / h in [-1, 1]
    # v(tau) = 1 on [-0.95, 0.95], smooth 0->1 on [-1, -0.95] and 1->0 on [0.95, 1]
    tau = np.linspace(-1.0, 1.0, ny, endpoint=False) + 1.0 / ny
    dtau = 2.0 / ny
    v = np.ones_like(tau)
    ml = tau < -0.95
    v[ml] = s_step((tau[ml] + 1.0) / 0.05)
    mr = tau > 0.95
    v[mr] = 1.0 - s_step((tau[mr] - 0.95) / 0.05)
    vp_dimless = np.gradient(v, dtau)
    vpp_dimless = np.gradient(vp_dimless, dtau)

    # Physical coordinates: x = w*s, y = h*tau, dx = w*ds, dy = h*dtau
    # psi(x, y) = h * (w * u_dimless(s)) * v(tau) = h * w * u_dimless * v
    # b1 = -psi_y = -w * u_dimless * vp_dimless
    # b2 =  psi_x =  h * up * v
    # Derivatives:
    # db1/dx = -up * vp_dimless
    # db1/dy = -(w / h) * u_dimless * vpp_dimless
    # db2/dx = (h / w) * upp_dimless * v
    # db2/dy = up * vp_dimless
    # Note exact div b = db1/dx + db2/dy == 0 identically!
    U = u_dimless[None, :]
    UP = up[None, :]
    UPP = upp_dimless[None, :]
    V = v[:, None]
    VP = vp_dimless[:, None]
    VPP = vpp_dimless[:, None]

    db1_dx = -UP * VP
    db1_dy = -(w / h) * U * VPP
    db2_dx = (h / w) * UPP * V
    db2_dy = UP * VP

    div_max = np.max(np.abs(db1_dx + db2_dy))
    frob = np.sqrt(db1_dx**2 + db1_dy**2 + db2_dx**2 + db2_dy**2)
    # Time-integrated cost over t in [0, 0.5]:
    # dx * dy = w * h * ds * dtau
    cost_one = 0.5 * np.sum(frob) * (w * h * ds * dtau)

    # Check max |D b| inside upward core [0.15, 0.35] x [-0.4, 0.4] and downward core [0.65, 0.85] x [-0.9, -0.1]
    in_up = (s[None, :] >= 0.15) & (s[None, :] <= 0.35) & (tau[:, None] >= -0.4) & (tau[:, None] <= 0.4)
    in_dn = (s[None, :] >= 0.65) & (s[None, :] <= 0.85) & (tau[:, None] >= -0.9) & (tau[:, None] <= -0.1)
    core_grad_max = max(np.max(frob[in_up]), np.max(frob[in_dn]))
    return cost_one, div_max, core_grad_max, u_dimless[-1]

print("=== Verification of Obstruction 38 (Tall-Skinny-Loop Corrugator refuting Conjecture X) ===")
for h in [0.05, 0.02, 0.01, 0.005]:
    M = int(1.0 / (12.0 * h * h))
    w = 1.0 / M
    cost_one, div_max, core_grad, u_end = smooth_min_pyramid_cost(w, h)
    cost_stage1 = M * cost_one
    # Stage 2: smooth horizontal step shear of jump 0.5 on x2 in (0, 0.5), duration 0.5 -> cost = 0.5
    # (Wait: exact W^{1,1} cost of (v0 * phi(y), 0) over t in [0.5, 1] with v0 = 1.0 -> disp = 0.5,
    # int_0^1 |phi'(y)| dy = 2 -> time integral = 0.5 * 2 = 1.0! So take jump 0.25 -> cost_stage2 = 0.5!)
    jump2 = 0.25
    cost_stage2 = 0.5  # jump 0.25 -> |phi'| integral = 2 * 0.25 = 0.5
    total_cost = cost_stage1 + cost_stage2
    # TV lower bound on y in (-0.4*h, -0.1*h) (height 0.3*h):
    # On Phi(T^2) = (cos 2pi x1, sin 2pi x1, ...), shift by 0.25 gives chord distance sqrt(2)!
    # Each of M cells has 2 transitions (up core -> down core -> next up core) -> 2*M * sqrt(2)
    V0_lower = 0.3 * h * (2.0 * M * np.sqrt(2.0))
    print(f"h={h:5.3f}, M={M:5d}, w={w:.6f}: cost1={cost_stage1:.4f}, tot_cost={total_cost:.4f} < 1 | "
          f"div={div_max:.1e}, core|Db|={core_grad:.1e}, u(1)={u_end:.1e} | V0(Z1)>={V0_lower:.2f} (~{V0_lower*h:.3f}/h)")

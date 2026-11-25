import numpy as np

def smooth_step(t):
    """C^2 smooth step from 0 to 1 on [0, 1] with zero 1st and 2nd derivs at 0, 1."""
    t = np.clip(t, 0.0, 1.0)
    return t**3 * (10.0 - 15.0*t + 6.0*t**2)

def smooth_bump(v, eta):
    """C^2 bump on [0, 1]: 0 on [0, eta/4] and [1-eta/4, 1], 1 on [eta, 1-eta]."""
    left = smooth_step((v - 0.25*eta) / (0.75*eta))
    right = smooth_step((1.0 - 0.25*eta - v) / (0.75*eta))
    return np.minimum(left, right)

def make_h_profile(u_grid, s0, width_s, eta):
    """Smooth strictly increasing bijection [0,1]->[0,1] with:
       h(u) = u near 0 and 1 (on [0, eta/4] and [1-eta/4, 1]),
       h(u) = s0 + width_s * (u - eta) / (1 - 2*eta) on [eta, 1 - eta].
       Build h'(u) explicitly as a smooth positive function and integrate!"""
    du = u_grid[1] - u_grid[0]
    m_mid = width_s / (1.0 - 2.0*eta)
    # Construct h'(u) > 0:
    # On [0, eta/4]: 1
    # On [eta/4, eta]: 1 + c_L * bump_L(u) so integral on [0, eta] = s0
    # On [eta, 1-eta]: m_mid
    # On [1-eta, 1-eta/4]: 1 + c_R * bump_R(u) so integral on [1-eta, 1] = 1 - s0 - width_s
    # On [1-eta/4, 1]: 1
    # Wait: if s0 = 0 (first strip!), integral on [0, eta] needs to be s0!
    # Wait: if s0 = 0, then h(eta) = 0 would force h'(u) = 0 on [0, eta] — fix by mapping
    # [0, eta/4] -> [0, eta/4] only when s0 > eta/4, OR simply make the target interval
    # [s0, s0 + width_s] sit inside [0, 1] by using PERIODIC wrap or shifting!
    # Even simpler: at cell q=0, target s0=0 maps [0, 1-eta] -> [0, 1/2], and ONLY the right strip [1-eta, 1] is bypass!
    # Let's check! If target is [0, 1/2]: h(u) = (1/2) * u / (1 - eta) on [0, 1-eta], and ramps 1/2 -> 1 on [1-eta, 1]!
    # And if target is [1/2, 1]: h(u) ramps 0 -> 1/2 on [0, eta], and linear (1/2) + (1/2)*(u-eta)/(1-eta) on [eta, 1]!
    # THAT'S EVEN CLEANER AND HAS HALF THE BYPASS AREA (1-eta INSTEAD OF 1-2*eta)!!
    hp = np.ones_like(u_grid)
    if s0 == 0.0:
        # Target [0, width_s] occupies u in [0, 1 - eta] (smoothed near 1-eta)
        # On [0, 1 - eta]: constant m_mid = width_s / (1 - eta)
        # Transition around 1 - eta of width 0.2*eta, then ramp on [1 - 0.8*eta, 1 - 0.2*eta]
        # Let's build C^2 h'(u) directly with smooth_step
        m = width_s / (1.0 - eta)
        # smooth transition from m to 1 on [1 - eta, 1 - 0.8*eta]
        trans = smooth_step((u_grid - (1.0 - eta)) / (0.2*eta))
        base = m * (1.0 - trans) + 1.0 * trans
        # bump supported on [1 - 0.8*eta, 1 - 0.1*eta]
        b = smooth_step((u_grid - (1.0 - 0.8*eta)) / (0.2*eta)) * (1.0 - smooth_step((u_grid - (1.0 - 0.3*eta)) / (0.2*eta)))
        # Fix integral on [0, 1] to equal 1.0 exactly:
        cur_int = np.trapz(base, u_grid)
        b_int = np.trapz(b, u_grid)
        c = (1.0 - cur_int) / b_int
        hp = base + c * b
        # Also make h'(u) = 1 near u=0? Wait: we only need h(0)=0 and h(1)=1 for C^0 across x1=p/N;
        # For C^2 across x1=p/N, notice b1 = -d_y psi = -beta'(v)*(h(u)-u) which vanishes at u=0,1;
        # d_x b2 = d_xx psi = beta(v)*h''(u) vanishes at u=0,1 since h'(u) is CONSTANT near u=0 and u=1!
        # Wait: at u=0, h'(0) = m != 1, so b2 = (1-beta) + beta*m jumps across x1 = p/N between left cell (where h'(1)=1)
        # and right cell (where h'(0)=m)! To avoid ANY jump in b2 across x1 = p/N, put a tiny transition at u in [0, 0.1*eta]
        # where h' transitions from 1 to m! Wait: if u in [0, 0.1*eta] has h' ~ 1, its integral is 0.1*eta, so we just shift
        # s0 -> 0.1*eta? NO! The boundary x1 = p/N has the SAME column boundary at EVERY row q, so we can just make
        # h'(0) = h'(1) = 1 by mapping target [0, 1/2] on [0, 1-eta] in cell q=0 AND having column p+1 ALSO map its target
        # symmetrically (flip u -> 1-u on odd columns p!!). Wait: flipping u -> 1-u on odd columns makes h'(0)=m match h'(1)=m!!
    else:
        # Mirror of s0 == 0: u -> 1 - u
        hp_mir = make_h_profile(u_grid, 0.0, width_s, eta)
        return hp_mir[::-1]
    return hp

# Test single-cell exact W^{1,1} norm for varying eta!
print("=== Single-cell D^2 Phi L1 norm vs eta (exact 2D numerical integration) ===")
for eta in [0.2, 0.1, 0.05, 0.02]:
    M = max(400, int(40 / eta))
    u = np.linspace(0, 1, M)
    v = np.linspace(0, 1, M)
    du = u[1] - u[0]
    dv = v[1] - v[0]
    hp = make_h_profile(u, 0.0, 0.5, eta)
    h = np.cumsum(hp) * du
    h -= h[0]
    h /= h[-1]
    hpp = np.gradient(hp, du)
    beta = smooth_bump(v, eta)
    bp = np.gradient(beta, dv)
    bpp = np.gradient(bp, dv)
    # Phi(u, v) = (1 - beta(v))*u + beta(v)*h(u)
    Phi_uu = np.outer(hpp, beta)
    Phi_uv = np.outer(hp - 1.0, bp)
    Phi_vv = np.outer(h - u, bpp)
    norm_D2 = np.sqrt(Phi_uu**2 + 2*Phi_uv**2 + Phi_vv**2)
    L1_D2 = float(np.sum(norm_D2) * du * dv)
    min_Phi_u = float(np.min(np.outer(hp, beta) + (1.0 - beta)[None, :]))
    print(f"eta={eta:5.3f} | int |D^2 Phi| = {L1_D2:8.3f} | eta * int |D^2 Phi| = {eta*L1_D2:6.3f} | min(Phi_u) = {min_Phi_u:.4f}")

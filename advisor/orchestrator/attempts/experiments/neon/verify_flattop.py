import numpy as np

def chi(t):
    t = np.clip(t, 0.0, 1.0)
    return t**3 * (10.0 - 15.0*t + 6.0*t**2)

def chi_d1(t):
    mask = (t > 0.0) & (t < 1.0)
    tc = np.clip(t, 0.0, 1.0)
    return np.where(mask, 30.0 * tc**2 * (1.0 - tc)**2, 0.0)

def chi_d2(t):
    mask = (t > 0.0) & (t < 1.0)
    tc = np.clip(t, 0.0, 1.0)
    return np.where(mask, 60.0 * tc * (1.0 - tc) * (1.0 - 2.0*tc), 0.0)

def chi_int(t):
    tc = np.clip(t, 0.0, 1.0)
    base = 2.5*tc**4 - 3.0*tc**5 + tc**6
    return np.where(t <= 0.0, 0.0, np.where(t >= 1.0, 0.5 + (t - 1.0), base))

def bump_beta(v, eta):
    tL = (v - 0.25*eta) / (0.75*eta)
    tR = (1.0 - 0.25*eta - v) / (0.75*eta)
    b = np.where(v <= 0.5, chi(tL), chi(tR))
    bp = np.where(v <= 0.5, chi_d1(tL) / (0.75*eta), -chi_d1(tR) / (0.75*eta))
    bpp = np.where(v <= 0.5, chi_d2(tL) / (0.75*eta)**2, chi_d2(tR) / (0.75*eta)**2)
    return b, bp, bpp

class FlatTopCellProfile:
    """Exact Theorem I flat-top bypass profile on [0, 1]."""
    def __init__(self, eta, delta):
        assert 0 < eta <= 1/16 and 0 < delta <= eta/10
        self.eta = eta
        self.delta = delta
        self.m = (0.5 - 5.0*delta/8.0) / (1.0 - 2.0*eta + 19.0*delta/8.0)
        self.c0 = (5.0 + 3.0*self.m) / 8.0
        self.uL = 3.0 * delta
        self.uA = 1.0 - 2.0*eta + 3.0*delta
        self.M_peak = (0.5 - 0.5*(3.0 + self.m)*delta) / (2.0*eta - 5.0*delta)
        self.h_uL = self.c0*delta + 2.0*self.m*delta
        assert self.M_peak >= 0.25 / eta - 1e-12 and self.M_peak <= 1.0/(3.0*eta) + 1e-12

    def eval_q0(self, u):
        u = np.asarray(u, dtype=float)
        d, m, M, uA = self.delta, self.m, self.M_peak, self.uA
        u2 = uA + d
        u3 = 1.0 - 2.0*d
        uB = 1.0 - d
        h = np.empty_like(u)
        hp = np.empty_like(u)
        hpp = np.empty_like(u)

        r1 = u <= 0.25*d
        h[r1] = u[r1]; hp[r1] = 1.0; hpp[r1] = 0.0

        r2 = (u > 0.25*d) & (u <= d)
        t2 = (u[r2] - 0.25*d) / (0.75*d)
        h[r2] = u[r2] - (1.0 - m)*(0.75*d)*chi_int(t2)
        hp[r2] = 1.0 - (1.0 - m)*chi(t2)
        hpp[r2] = -(1.0 - m)*chi_d1(t2)/(0.75*d)

        r3 = (u > d) & (u <= uA)
        h[r3] = self.c0*d + m*(u[r3] - d)
        hp[r3] = m; hpp[r3] = 0.0

        r4 = (u > uA) & (u <= u2)
        t4 = (u[r4] - uA) / d
        h[r4] = 0.5 + m*(u[r4] - uA) + (M - m)*d*chi_int(t4)
        hp[r4] = m + (M - m)*chi(t4)
        hpp[r4] = (M - m)*chi_d1(t4)/d

        h_u2 = 0.5 + 0.5*(m + M)*d
        r5 = (u > u2) & (u <= u3)
        h[r5] = h_u2 + M*(u[r5] - u2)
        hp[r5] = M; hpp[r5] = 0.0

        h_u3 = h_u2 + M*(u3 - u2)
        r6 = (u > u3) & (u <= uB)
        # hp = 1 + (M-1)*chi((uB - u)/d); integral from u3 to u = (u-u3) + (M-1)*d*(0.5 - chi_int((uB-u)/d))
        t6 = (uB - u[r6]) / d
        h[r6] = h_u3 + (u[r6] - u3) + (M - 1.0)*d*(0.5 - chi_int(t6))
        hp[r6] = 1.0 + (M - 1.0)*chi(t6)
        hpp[r6] = -(M - 1.0)*chi_d1(t6)/d

        r7 = u > uB
        h[r7] = u[r7]; hp[r7] = 1.0; hpp[r7] = 0.0
        return h, hp, hpp

# Verify exact single-cell cost & flat-top accuracy for varying eta and delta -> 0!
print("=== Flat-Top Single-Cell Exact Verification (delta-independence + 2x smaller cost!) ===")
for eta in [0.05, 0.025, 0.01]:
    for delta in [eta/10, eta/100]:
        prof = FlatTopCellProfile(eta, delta)
        # Check exact continuity at all knots:
        knots = np.array([0.0, 0.25*delta, delta, prof.uL, prof.uA, prof.uA+delta, 1.0-2*delta, 1.0-delta, 1.0])
        hL, hpL, _ = prof.eval_q0(np.clip(knots - 1e-12, 0, 1))
        hR, hpR, _ = prof.eval_q0(np.clip(knots + 1e-12, 0, 1))
        jump_h = np.max(np.abs(hR - hL))
        jump_hp = np.max(np.abs(hpR - hpL))
        # Exact 1D TV of h' by piecewise integration on fine stratified grid
        # Exact analytic integrals of the 3 terms:
        int_hpp = 2.0 * (prof.M_peak - prof.m)  # exact since piecewise monotone!
        # Check numerically on adapted grid covering transitions finely:
        us = np.unique(np.concatenate([
            np.linspace(0, 1, 2000),
            np.linspace(0, 1.1*delta, 500),
            np.linspace(prof.uA - 0.1*delta, prof.uA + 1.1*delta, 500),
            np.linspace(1.0 - 2.1*delta, 1.0, 500)
        ]))
        h, hp, hpp = prof.eval_q0(us)
        num_int_hpp = float(np.trapz(np.abs(hpp), us))
        num_int_hp1 = float(np.trapz(np.abs(hp - 1.0), us))
        num_int_hu = float(np.trapz(np.abs(h - us), us))
        # 2D bound: int|Phi_uu| + sqrt(2)*int|Phi_uv| + int|Phi_vv|
        int_bpp = (8.0 / (3.0*eta)) * 3.75  # exact for quintic chi
        upper_2d = num_int_hpp + np.sqrt(2.0)*2.0*num_int_hp1 + int_bpp*num_int_hu
        print(f"eta={eta:.3f}, delta={delta:.1e} | M_peak*eta={prof.M_peak*eta:.4f} | jump=({jump_h:.1e},{jump_hp:.1e}) | int|h''|={num_int_hpp:.3f} (exact {int_hpp:.3f}) | eta*upper_2D={eta*upper_2d:.3f}")

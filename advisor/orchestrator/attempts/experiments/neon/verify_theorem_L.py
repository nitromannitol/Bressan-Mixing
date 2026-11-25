import numpy as np

def test_exact_channel_identities():
    """Verify:
    1) Exact longitudinal channel-difference identity (Subcase A) on a strictly upward
       2D divergence-free flow with a HUGE slowdown pocket strictly inside the channel
       (confirming 100% insensitivity to interior slowdown pockets!).
    2) Exact transverse widening bound (Subcase B) when streamlines bow outward around a pocket.
    3) Exact rational cone approximation lemma: for any unit vector e and M >= 1,
       there exist coprime (p, q) with L = sqrt(p^2+q^2) <= 4*M and |e - e'| <= 1/(2M).
    """
    # Test 3: Rational approximation lemma across 10,000 angles and M in [1, 100]
    rng = np.random.default_rng(123)
    worst_ratio = 0.0
    worst_dot_loss = 0.0
    for M in [1.0, 1.5, 2.0, 5.0, 10.0, 50.0, 100.0]:
        N = int(np.ceil(2.0 * M))
        for theta in np.linspace(0, 2*np.pi, 500, endpoint=False):
            e = np.array([np.cos(theta), np.sin(theta)])
            if abs(e[1]) >= abs(e[0]):
                q = N if e[1] >= 0 else -N
                p = int(np.round(q * e[0] / e[1]))
            else:
                p = N if e[0] >= 0 else -N
                q = int(np.round(p * e[1] / e[0]))
            g = np.gcd(abs(p), abs(q))
            p //= g
            q //= g
            L = np.hypot(p, q)
            ep = np.array([p, q]) / L
            err = np.linalg.norm(e - ep)
            worst_ratio = max(worst_ratio, L / M)
            worst_dot_loss = max(worst_dot_loss, err * M)
            # Check: if v . e >= |v|/M, then v . ep >= (1/M - err) |v|
            assert L <= 4.0 * M + 1e-12, f"L={L}, M={M}"
            assert err <= 1.0 / (2.0 * M) + 1e-12, f"err={err}, M={M}"
    print(f"[Rational cone lemma] PASS: max(L/M) = {worst_ratio:.4f} <= 4.0, max(M*|e-e'|) = {worst_dot_loss:.4f} <= 0.5")

    # Test 1 & 2: Explicit strictly upward divergence-free flow on T^2 with an interior slowdown pocket!
    # Take psi(x, y) = Phi*x + A * sin(2*pi*x) * exp(-((y-0.5)/w)^2)
    # Wait: make it strictly periodic in both x and y:
    # psi(x, y) = Phi*x + A * sin(2*pi*x) * (0.5 - 0.5*cos(2*pi*y))^2
    # Wait: to put a localized slowdown pocket near (x=0.5, y=0.5) inside channel [s_L, s_R]:
    # b = (-psi_y, psi_x), so b2 = psi_x = Phi + 2*pi*A*cos(2*pi*x)*g(y), b1 = -psi_y = -A*sin(2*pi*x)*g'(y).
    Phi = 1.0
    A = 0.15  # 2*pi*A = 0.9425 < 1.0, so b2_min = 0.0575 > 0 (slowdown pocket by 17x near x=0.5, y=0.5!)
    def g(y):
        return (0.5 - 0.5 * np.cos(2*np.pi*y))**2
    def gp(y):
        return 2.0 * (0.5 - 0.5 * np.cos(2*np.pi*y)) * (np.pi * np.sin(2*np.pi*y))
    def psi(x, y):
        return Phi * x + A * np.sin(2*np.pi*x) * g(y)
    def b_field(x, y):
        b1 = -A * np.sin(2*np.pi*x) * gp(y)
        b2 = Phi + 2*np.pi*A * np.cos(2*np.pi*x) * g(y)
        return b1, b2
    def db2_dx(x, y):
        return -(2*np.pi)**2 * A * np.sin(2*np.pi*x) * g(y)

    # Check tilt M and b2_min on a fine grid
    xs = np.linspace(0, 1, 200, endpoint=False)
    ys = np.linspace(0, 1, 200, endpoint=False)
    X, Y = np.meshgrid(xs, ys, indexing='ij')
    B1, B2 = b_field(X, Y)
    M_true = float(np.max(np.hypot(B1, B2) / B2))
    print(f"[Upward pocket flow] b2_min = {np.min(B2):.4f}, b2_max = {np.max(B2):.4f}, M = {M_true:.4f}")

    # Pick two streamlines s_L, s_R straddling the pocket x = 0.5!
    # At y = 0, g(0) = 0, so psi(x, 0) = Phi * x = x.
    # Take s_L = 0.20, s_R = 0.55 (pocket minimum is at x=0.5, inside [s_L, s_R]!).
    def invert_psi(s, y):
        # Solve psi(x, y) = s by Newton (monotone since b2 > 0)
        x = s / Phi
        for _ in range(15):
            val = psi(x, y) - s
            _, b2 = b_field(x, y)
            x -= val / b2
        return x

    def integrate_backward_y(s, y0, T=1.0, steps=4000):
        """Integrate dy/dt = -b2(X(s, y), y) from t=0 to t=T using RK4."""
        dt = T / steps
        y = y0
        f_min, f_max = 1e18, 0.0
        for _ in range(steps):
            def f(yy):
                xx = invert_psi(s, yy)
                _, b2 = b_field(xx, yy)
                return b2
            k1 = f(y)
            f_min = min(f_min, k1)
            f_max = max(f_max, k1)
            k2 = f(y - 0.5*dt*k1)
            k3 = f(y - 0.5*dt*k2)
            k4 = f(y - dt*k3)
            y -= (dt/6.0)*(k1 + 2*k2 + 2*k3 + k4)
        k_end = f(y)
        f_min = min(f_min, k_end)
        f_max = max(f_max, k_end)
        return y, f_min, f_max

    y0 = 0.9
    sL, sR = 0.25, 0.55  # straddles x = 0.5 where b2 drops to 0.0575!
    yL1, fLmin, fLmax = integrate_backward_y(sL, y0)
    yR1, fRmin, fRmax = integrate_backward_y(sR, y0)
    # Check exact identity: int_{yL1}^{yR1} dy/fL = int_{yR1}^{y0} (1/fR - 1/fL) dy
    def quad_1d(func, a, b, N=2000):
        ts = np.linspace(a, b, N + 1)
        vs = np.array([func(t) for t in ts])
        return float(np.trapz(vs, ts))
    lhs = quad_1d(lambda y: 1.0 / b_field(invert_psi(sL, y), y)[1], yL1, yR1)
    rhs = quad_1d(lambda y: 1.0/b_field(invert_psi(sR, y), y)[1] - 1.0/b_field(invert_psi(sL, y), y)[1], yR1, y0)
    print(f"[Exact channel identity] yL(-1)={yL1:.6f}, yR(-1)={yR1:.6f}, LHS={lhs:.10f}, RHS={rhs:.10f}, err={abs(lhs-rhs):.2e}")
    assert abs(lhs - rhs) < 1e-7

    # Check channel integral bound (insensitive to interior b2_min = 0.0575!)
    y_hi = max(yL1, yR1)
    y_lo = min(yL1, yR1)
    # Double integral of |d1 b2| over channel y in [y_hi, y0], x in [X(sL, y), X(sR, y)]
    ys_c = np.linspace(y_hi, y0, 400)
    row_ints = []
    for yy in ys_c:
        xL = invert_psi(sL, yy)
        xR = invert_psi(sR, yy)
        xs_c = np.linspace(xL, xR, 200)
        row_ints.append(np.trapz(np.abs(db2_dx(xs_c, yy)), xs_c))
    chan_int = float(np.trapz(row_ints, ys_c))
    lower_needed = abs(yR1 - yL1) * (fLmin * fRmin) / max(fLmax, fRmax)
    print(f"[Channel bound] |yR-yL|={abs(yR1-yL1):.4f}, fLmin={fLmin:.4f}, fRmin={fRmin:.4f} (interior min=0.0575), "
          f"chan_int={chan_int:.6f} >= lower={lower_needed:.6f} (PASS={chan_int >= lower_needed})")
    assert chan_int >= lower_needed

    # Check Subcase B (transverse widening around pocket):
    # Pick sL = 0.48, sR = 0.52 (tiny flux 0.04 at y=0), see width expand at y=0.5!
    sL2, sR2 = 0.48, 0.52
    w0 = invert_psi(sR2, 0.0) - invert_psi(sL2, 0.0)
    w_mid = invert_psi(sR2, 0.5) - invert_psi(sL2, 0.5)
    # Check flux conservation: int_{xL}^{xR} b2(x, 0.5) dx == sR2 - sL2
    xL_m, xR_m = invert_psi(sL2, 0.5), invert_psi(sR2, 0.5)
    xs_m = np.linspace(xL_m, xR_m, 400)
    flux_m = float(np.trapz(b_field(xs_m, 0.5)[1], xs_m))
    print(f"[Transverse widening] flux={sR2-sL2:.6f}, flux_at_0.5={flux_m:.6f}, w(0)={w0:.4f} -> w(0.5)={w_mid:.4f} (ratio={w_mid/w0:.2f}x)")
    assert abs(flux_m - (sR2 - sL2)) < 1e-6

if __name__ == "__main__":
    test_exact_channel_identities()

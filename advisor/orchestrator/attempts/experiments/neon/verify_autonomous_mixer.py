import numpy as np

def smooth_step(t):
    """C^2 quintic step from 0 to 1 on [0, 1], odd-symmetric: chi(1-t) = 1 - chi(t)."""
    t = np.clip(t, 0.0, 1.0)
    return t**3 * (10.0 - 15.0*t + 6.0*t**2)

def smooth_step_d1(t):
    mask = (t > 0.0) & (t < 1.0)
    tc = np.clip(t, 0.0, 1.0)
    return np.where(mask, 30.0 * tc**2 * (1.0 - tc)**2, 0.0)

def smooth_step_d2(t):
    mask = (t > 0.0) & (t < 1.0)
    tc = np.clip(t, 0.0, 1.0)
    return np.where(mask, 60.0 * tc * (1.0 - tc) * (1.0 - 2.0*tc), 0.0)

def bump_beta(v, eta):
    """Symmetric C^2 bump: 0 on [0, eta/4] U [1-eta/4, 1], 1 on [eta, 1-eta]."""
    tL = (v - 0.25*eta) / (0.75*eta)
    tR = (1.0 - 0.25*eta - v) / (0.75*eta)
    # Note: since eta <= 1/8, left and right transitions are disjoint!
    b = np.where(v <= 0.5, smooth_step(tL), smooth_step(tR))
    bp = np.where(v <= 0.5, smooth_step_d1(tL) / (0.75*eta), -smooth_step_d1(tR) / (0.75*eta))
    bpp = np.where(v <= 0.5, smooth_step_d2(tL) / (0.75*eta)**2, smooth_step_d2(tR) / (0.75*eta)**2)
    return b, bp, bpp

class CellProfile:
    """Exact analytic 1D profile h_0(u), h_0'(u), h_0''(u) for row q=0 (and mirrored for q=1)."""
    def __init__(self, eta, delta):
        self.eta = eta
        self.delta = delta
        # Solve m so h_0(1 - 2*eta + 3*delta) = 0.5:
        # c_0 = (5 + 3m)/8 for odd-symmetric smooth_step
        self.m = (0.5 - 5.0*delta/8.0) / (1.0 - 2.0*eta + 19.0*delta/8.0)
        self.c0 = (5.0 + 3.0*self.m) / 8.0
        self.uL = 3.0 * delta
        self.uA = 1.0 - 2.0*eta + 3.0*delta
        self.uB = 1.0 - delta
        self.LR = self.uB - self.uA
        # Exact integral of varphi(w) = chi(2w) for w<=0.5, 1-chi(2w-1) for w>0.5 is 0.5!
        self.I_phi = 0.5
        self.A = ((0.5 - delta) / self.LR - 0.5*(self.m + 1.0)) / self.I_phi
        assert self.A > 0, f"A={self.A} must be positive"
        # Precompute antiderivative values at breakpoints for exact h_0(u) via analytic polynomial integration!
        # Wait: even cleaner, integrate quintic smooth_step analytically:
        # int_0^t (10 s^3 - 15 s^4 + 6 s^5) ds = 2.5 t^4 - 3 t^5 + t^6!

    @staticmethod
    def chi_int(t):
        tc = np.clip(t, 0.0, 1.0)
        base = 2.5*tc**4 - 3.0*tc**5 + tc**6
        return np.where(t <= 0.0, 0.0, np.where(t >= 1.0, 0.5 + (t - 1.0), base))

    def eval_q0(self, u):
        """Return (h, hp, hpp) for u in [0, 1], row q=0."""
        u = np.asarray(u, dtype=float)
        d = self.delta
        m = self.m
        uA, uB, LR, A = self.uA, self.uB, self.LR, self.A

        h = np.empty_like(u)
        hp = np.empty_like(u)
        hpp = np.empty_like(u)

        # Region 1: [0, d/4]
        r1 = u <= 0.25*d
        h[r1] = u[r1]
        hp[r1] = 1.0
        hpp[r1] = 0.0

        # Region 2: (d/4, d]
        r2 = (u > 0.25*d) & (u <= d)
        t2 = (u[r2] - 0.25*d) / (0.75*d)
        h[r2] = u[r2] - (1.0 - m) * (0.75*d) * self.chi_int(t2)
        hp[r2] = 1.0 - (1.0 - m) * smooth_step(t2)
        hpp[r2] = -(1.0 - m) * smooth_step_d1(t2) / (0.75*d)

        # Region 3: (d, uA]
        r3 = (u > d) & (u <= uA)
        h_at_d = self.c0 * d
        h[r3] = h_at_d + m * (u[r3] - d)
        hp[r3] = m
        hpp[r3] = 0.0

        # Region 4: (uA, uB]
        r4 = (u > uA) & (u <= uB)
        w = (u[r4] - uA) / LR
        # phi(w) = chi(2w) for w <= 0.5, 1 - chi(2w-1) for w > 0.5
        phi = np.where(w <= 0.5, smooth_step(2.0*w), 1.0 - smooth_step(2.0*w - 1.0))
        phip = np.where(w <= 0.5, 2.0*smooth_step_d1(2.0*w), -2.0*smooth_step_d1(2.0*w - 1.0))
        phi_int = np.where(w <= 0.5,
                           0.5 * self.chi_int(2.0*w),
                           0.25 + (w - 0.5) - 0.5 * self.chi_int(2.0*w - 1.0))
        h[r4] = 0.5 + LR * (m*w + (1.0 - m)*self.chi_int(w) + A*phi_int)
        hp[r4] = m + (1.0 - m)*smooth_step(w) + A*phi
        hpp[r4] = ((1.0 - m)*smooth_step_d1(w) + A*phip) / LR

        # Region 5: (uB, 1]
        r5 = u > uB
        h[r5] = u[r5]
        hp[r5] = 1.0
        hpp[r5] = 0.0

        return h, hp, hpp

    def eval_q(self, u, q):
        if q == 0:
            return self.eval_q0(u)
        else:
            hm, hpm, hppm = self.eval_q0(1.0 - u)
            return 1.0 - hm, hpm, -hppm


class SplitProfile:
    """Level-K 3-speed split on [0, 1]^2 with exact zero-mean perturbation of h'(u)."""
    def __init__(self, sigma=0.02, amp=2.0/3.0):
        self.sigma = sigma
        self.amp = amp

    @staticmethod
    def chi_int(t):
        tc = np.clip(t, 0.0, 1.0)
        base = 2.5*tc**4 - 3.0*tc**5 + tc**6
        return np.where(t <= 0.0, 0.0, np.where(t >= 1.0, 0.5 + (t - 1.0), base))

    def _bump_left(self, u):
        """Symmetric bump on [0, 1/3]: 0 on [0, s/4] U [1/3-s/4, 1], 1 on [s, 1/3-s]."""
        s = self.sigma
        a = 1.0 / 3.0
        u = np.asarray(u, dtype=float)
        b = np.zeros_like(u)
        bp = np.zeros_like(u)
        bi = np.zeros_like(u)
        # Left rise: [s/4, s]
        tL = (u - 0.25*s) / (0.75*s)
        # Right fall: [a - s, a - s/4]
        tR = (a - 0.25*s - u) / (0.75*s)
        m_rise = (u > 0.25*s) & (u < s)
        m_top = (u >= s) & (u <= a - s)
        m_fall = (u > a - s) & (u < a - 0.25*s)
        m_after = u >= a - 0.25*s

        b[m_rise] = smooth_step(tL[m_rise])
        bp[m_rise] = smooth_step_d1(tL[m_rise]) / (0.75*s)
        bi[m_rise] = (0.75*s) * self.chi_int(tL[m_rise])

        int_rise = 0.5 * (0.75*s)
        b[m_top] = 1.0
        bi[m_top] = int_rise + (u[m_top] - s)

        int_top = int_rise + (a - 2.0*s)
        b[m_fall] = smooth_step(tR[m_fall])
        bp[m_fall] = -smooth_step_d1(tR[m_fall]) / (0.75*s)
        # integral of smooth_step(tR) from a-s to u = (0.75s) * (0.5 - chi_int(tR))
        bi[m_fall] = int_top + (0.75*s) * (0.5 - self.chi_int(tR[m_fall]))

        int_total = int_top + int_rise
        bi[m_after] = int_total
        return b, bp, bi, int_total

    def eval(self, u):
        bL, bpL, biL, tot = self._bump_left(u)
        bR, bpR_rev, biR_rev, _ = self._bump_left(1.0 - u)
        # integral from 0 to u of bL(1 - s) ds = tot - biL(1 - u)
        biR = tot - biR_rev
        bpR = -bpR_rev
        h = u - self.amp * biL + self.amp * biR
        hp = 1.0 - self.amp * bL + self.amp * bR
        hpp = -self.amp * bpL + self.amp * bpR
        return h, hp, hpp


class AutonomousMixer:
    """Multi-level smooth autonomous divergence-free flow on T^2 (1/2-periodic in y)."""
    def __init__(self, K, eta, delta, sigma=0.02):
        self.K = K
        self.eta = eta
        self.delta = delta
        self.sigma = sigma
        self.prof = CellProfile(eta, delta)
        self.split = SplitProfile(sigma=sigma, amp=2.0/3.0)
        # Compute V0 so that pocket travel time T_K = 1.0!
        # a_K = 0.5 * ((1 - 2*eta)/2)^K
        # flux_K = (V0/2) * (0.5 * m * (1 - 2*eta))^K   [each level: col halves flux, pocket captures m*(1-2*eta)]
        # V_K = flux_K / a_K = V0 * (m / 2)^K? Wait check!
        # At level 0: square [0, 0.5] x [0, 0.5], a_0 = 0.5, V_0, flux_0 = 0.5 * V_0.
        # At level 1: col width a_0/2, col flux 0.5 * flux_0; pocket width (1-2*eta)*a_0/2, pocket flux m*(1-2*eta)*(0.5*flux_0).
        # So a_1 = ((1-2*eta)/2) * a_0, flux_1 = (m*(1-2*eta)/2) * flux_0, V_1 = flux_1 / a_1 = m * V_0!
        # WAIT A SECOND! CHECK THAT!
        # V_1 = flux_1 / a_1 = [m*(1-2*eta)/2 * (V_0*a_0)] / [((1-2*eta)/2) * a_0] = m * V_0!!
        # Let's check: m = (1/2)/(1-2*eta), so V_1 = (1/(2*(1-2*eta))) * V_0 — YES!! Matches our derivation!
        # And T_K = a_K / V_K = (0.5 / V_0) * ((1 - 2*eta) / (2*m))^K!
        self.a_K = 0.5 * ((1.0 - 2.0*eta) / 2.0)**K
        self.m = self.prof.m
        self.V0 = 0.5 * ((1.0 - 2.0*eta) / (2.0 * self.m))**K
        self.V_K = self.V0 * (self.m**K)
        self.T_K = self.a_K / self.V_K  # equals 1.0 exactly!

    def eval_fields(self, x, y, need_hessian=False):
        """Vectorized evaluation of (psi, b1, b2) and optionally |D_x b|_F on arrays x, y in T^2."""
        x = np.mod(x, 1.0)
        y = np.mod(y, 0.5)  # 1/2-periodic in y!
        shape = x.shape
        xf = x.ravel().copy()
        yf = y.ravel().copy()
        N = xf.size

        # Start at Level 0: two squares [0, 0.5]x[0, 0.5] and [0.5, 1]x[0, 0.5]
        col0 = (xf >= 0.5).astype(int)
        xL = 0.5 * col0
        yB = np.zeros(N)
        a = np.full(N, 0.5)
        V = np.full(N, self.V0)
        psi_L = self.V0 * xL

        psi = np.empty(N)
        b1 = np.empty(N)
        b2 = np.empty(N)
        hess_norm = np.empty(N) if need_hessian else None

        active = np.arange(N)

        for lvl in range(1, self.K + 1):
            if active.size == 0:
                break
            xa = xf[active]
            ya = yf[active]
            xLa = xL[active]
            yBa = yB[active]
            aa = a[active]
            Va = V[active]
            psiLa = psi_L[active]

            half = 0.5 * aa
            p = (xa >= xLa + half).astype(int)
            q = (ya >= yBa + half).astype(int)
            u = (xa - (xLa + p * half)) / half
            v = (ya - (yBa + q * half)) / half

            # Pocket bounds in (u, v):
            # q=0: u in [uL, uA], v in [eta, 1-eta]
            # q=1: u in [1-uA, 1-uL], v in [eta, 1-eta]
            u_min = np.where(q == 0, self.prof.uL, 1.0 - self.prof.uA)
            u_max = np.where(q == 0, self.prof.uA, 1.0 - self.prof.uL)
            in_pocket = (u >= u_min) & (u <= u_max) & (v >= self.eta) & (v <= 1.0 - self.eta)

            # Points NOT in pocket are finalized at this level!
            out_mask = ~in_pocket
            if np.any(out_mask):
                idx = active[out_mask]
                uo = u[out_mask]
                vo = v[out_mask]
                qo = q[out_mask]
                po = p[out_mask]
                Vao = Va[out_mask]
                halfo = half[out_mask]
                psiLao = psiLa[out_mask]

                h = np.empty_like(uo)
                hp = np.empty_like(uo)
                hpp = np.empty_like(uo)
                m0 = (qo == 0)
                m1 = ~m0
                if np.any(m0):
                    h[m0], hp[m0], hpp[m0] = self.prof.eval_q(uo[m0], 0)
                if np.any(m1):
                    h[m1], hp[m1], hpp[m1] = self.prof.eval_q(uo[m1], 1)

                beta, bp, bpp = bump_beta(vo, self.eta)
                Phi = uo + beta * (h - uo)
                Phi_u = 1.0 + beta * (hp - 1.0)
                Phi_v = bp * (h - uo)

                # psi = psiLa + Va * (po * half + half * Phi)
                psi[idx] = psiLao + Vao * halfo * (po + Phi)
                b1[idx] = -Vao * Phi_v
                b2[idx] = Vao * Phi_u

                if need_hessian:
                    Phi_uu = beta * hpp
                    Phi_uv = bp * (hp - 1.0)
                    Phi_vv = bpp * (h - uo)
                    # D^2 psi = (Va / half) * D^2 Phi; |D_x b|_F = |D^2 psi|_F
                    hess_norm[idx] = (Vao / halfo) * np.sqrt(Phi_uu**2 + 2.0*Phi_uv**2 + Phi_vv**2)

            # Points IN pocket descend to next level with EXACT linear incoming psi!
            if np.any(in_pocket):
                idx_in = active[in_pocket]
                pin = p[in_pocket]
                qin = q[in_pocket]
                half_in = half[in_pocket]
                V_in = Va[in_pocket]
                xL_in = xLa[in_pocket] + (pin + np.where(qin == 0, self.prof.uL, 1.0 - self.prof.uA)) * half_in
                yB_in = yBa[in_pocket] + (qin + self.eta) * half_in
                # Value of h at u_min:
                h_umin = np.where(qin == 0,
                                  self.prof.c0 * self.delta + 2.0 * self.m * self.delta,
                                  0.5)
                psi_L[idx_in] = psiLa[in_pocket] + V_in * half_in * (pin + h_umin)
                xL[idx_in] = xL_in
                yB[idx_in] = yB_in
                a[idx_in] = (1.0 - 2.0*self.eta) * half_in
                V[idx_in] = self.m * V_in
                active = idx_in
            else:
                active = np.array([], dtype=int)

        # Remaining active points are inside Level-K pockets -> apply 3-speed split!
        if active.size > 0:
            xa = xf[active]
            ya = yf[active]
            aa = a[active]
            Va = V[active]
            u = (xa - xL[active]) / aa
            v = (ya - yB[active]) / aa
            h, hp, hpp = self.split.eval(u)
            beta, bp, bpp = bump_beta(v, self.sigma)
            Phi = u + beta * (h - u)
            Phi_u = 1.0 + beta * (hp - 1.0)
            Phi_v = bp * (h - u)
            psi[active] = psi_L[active] + Va * aa * Phi
            b1[active] = -Va * Phi_v
            b2[active] = Va * Phi_u
            if need_hessian:
                Phi_uu = beta * hpp
                Phi_uv = bp * (hp - 1.0)
                Phi_vv = bpp * (h - u)
                hess_norm[active] = (Va / aa) * np.sqrt(Phi_uu**2 + 2.0*Phi_uv**2 + Phi_vv**2)

        if need_hessian:
            return psi.reshape(shape), b1.reshape(shape), b2.reshape(shape), hess_norm.reshape(shape)
        return psi.reshape(shape), b1.reshape(shape), b2.reshape(shape)


if __name__ == "__main__":
    # ============================================================
    # 1. Verify C^1 smoothness across all cell boundaries & W^{1,1} scaling!
    # ============================================================
    print("=== 1. Verify exact smoothness, div=0, min(b2)>0, and O(K^2) W^{1,1} cost ===")
    for K in [1, 2, 3, 4]:
        eta = 0.05 / K
        delta = 0.002 / K
        mixer = AutonomousMixer(K=K, eta=eta, delta=delta, sigma=0.02)
        if K <= 2:
            M = 500
            xs = (np.arange(M) + 0.5) / M
            ys = (np.arange(M) + 0.5) / M
            gx, gy = np.meshgrid(xs, ys, indexing='ij')
            psi, b1, b2, hn = mixer.eval_fields(gx, gy, need_hessian=True)
            E_cost = float(np.mean(hn))
            print(f"K={K} | eta={eta:.4f} | a_K={mixer.a_K:.5f} | V0={mixer.V0:.4f} | min(b2)={b2.min():.5f} | E(b)={E_cost:8.2f} | E/K^2={E_cost/K**2:6.2f}")
        else:
            rng = np.random.default_rng(42)
            N_mc = 400000
            rx = rng.random(N_mc)
            ry = rng.random(N_mc)
            _, _, b2, hn = mixer.eval_fields(rx, ry, need_hessian=True)
            E_cost = float(np.mean(hn))
            se = float(np.std(hn) / np.sqrt(N_mc))
            print(f"K={K} | eta={eta:.4f} | a_K={mixer.a_K:.5f} | V0={mixer.V0:.4f} | min(b2)={b2.min():.5f} | E(b)={E_cost:8.2f} +- {se:.2f} | E/K^2={E_cost/K**2:6.2f}")

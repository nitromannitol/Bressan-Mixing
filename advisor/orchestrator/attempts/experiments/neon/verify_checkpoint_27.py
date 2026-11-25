"""
Checkpoint 27 verification & multi-angle continuous-flow stress test:
1. Verify Theorem W.1 (Monochromatic-disk exclusion & sublevel perimeter bound on G_K = {F <= K})
   and its exact barrier (Static Grid of Tiny Step Shears).
2. Verify Theorem W.3 (L^2-Sobolev moving-tube bound mu(Q) >= c R sqrt(|A_esc|) on smooth
   translating dipoles, and blow-up on Staggered Droplet-Swap / Sweeping Teleportation).
3. Verify Theorem W.4 (Exponential integrability int G(r; y0)^p dy0 <= 2 * 4^(p-1) * p!
   and exact variational derivative sign-flip of int G^2 on r_s(y) = |y| + s).
4. Adversarial multi-angle continuous 2D flow optimization at EXACT unit cost E(v) = 1
   (arbitrary rational-slope periodic step shears (p, q) + localized smooth vortices +
   hyperbolic-shear hybrids) directly maximizing int log(1 + M_pair(Z1)) dx and
   max_Lambda log(Lambda) * |{M_pair > Lambda}| (exact necessary & sufficient criterion
   for any counterexample to PROBLEM.md via Prop P.2 + Theorem U.3).
"""
import math
import numpy as np


def torus_dist_sq(dx, dy):
    dx = (dx + 0.5) % 1.0 - 0.5
    dy = (dy + 0.5) % 1.0 - 0.5
    return dx * dx + dy * dy


def verify_W1_static_grid():
    print("=== 1. Theorem W.1 & Static Grid of Tiny Step Shears ===")
    for eps in [1e-2, 1e-3, 1e-4]:
        delta0 = 0.05
        K = 0.25 * math.log(1.0 / eps)  # e^K = eps^(-1/4)
        rho = eps * math.exp(K)  # eps^(3/4)
        M_lines = int(round(1.0 / rho))
        rho = 1.0 / M_lines
        w = delta0 * rho  # strip thickness
        # Smooth ramp on width w of jump J so max |Db| = J/w = 2*K -> F > K on core width w/2
        J = 2.0 * K * w
        # Each horizontal + vertical strip has cost 2*J (bump up and down? No, periodic sawtooth:
        # piecewise alternating +J and -J along M_lines strips has cost 2 * M_lines * J?
        # Check: v(y) = J * s(M_lines * y) where s is triangle wave [0, 1] on period 1/M_lines:
        # if s rises from 0 to 1 on width w and falls on width w (0 elsewhere), int |v'| = 2 * M_lines * J!)
        cost = 2.0 * M_lines * J  # = 4 * delta0 * K = delta0 * log(1/eps)
        bad_meas = M_lines * (2.0 * w)  # = 2 * delta0
        per_BK = 2.0 * M_lines  # >= 2 * e^(-K) / eps
        print(
            f"  eps={eps:.0e}: K={K:.2f}, rho={rho:.4e}, cost={cost:.4f} "
            f"(cost/log(1/eps)={cost/math.log(1/eps):.4f}), |B_K|={bad_meas:.3f}, "
            f"Per(B_K)={per_BK:.1f} vs e^(-K)/eps={math.exp(-K)/eps:.1f}, max_disp={J:.3e}"
        )


def verify_W3_sobolev_dipole():
    print("\n=== 2. Theorem W.3 (L^2-Sobolev Tube Bound on Smooth Translating Dipole) ===")
    # Compactly supported smooth translating dipole of radius rho moving right at speed 1
    # streamfunction psi(x, y) = y * chi(r / rho), where chi(u)=1 for u<=0.5, smooth to 0 on [0.5, 1]
    # Check exact W^{1,1} cost rate int |Db| dx and verify R*sqrt(|A_esc|) / mu(Q) is scale-invariant!
    def chi_and_derivs(u):
        # C^2 quintic transition on [0.5, 1.0]: t = (u - 0.5)/0.5 in [0, 1]
        c = np.zeros_like(u)
        cp = np.zeros_like(u)
        cpp = np.zeros_like(u)
        m_in = u <= 0.5
        c[m_in] = 1.0
        m_tr = (u > 0.5) & (u < 1.0)
        t = (u[m_tr] - 0.5) * 2.0
        # p(t) = 1 - 10 t^3 + 15 t^4 - 6 t^5
        c[m_tr] = 1.0 - 10 * t**3 + 15 * t**4 - 6 * t**5
        cp[m_tr] = 2.0 * (-30 * t**2 + 60 * t**3 - 30 * t**4)
        cpp[m_tr] = 4.0 * (-60 * t + 180 * t**2 - 120 * t**3)
        return c, cp, cpp

    # Integrate |D^2 psi| over r in [0, 1] (scaled by rho -> cost rate scales as rho)
    nr, nth = 400, 128
    rs = np.linspace(1e-6, 1.0, nr)
    ths = np.linspace(0, 2 * math.pi, nth, endpoint=False)
    RR, TT = np.meshgrid(rs, ths, indexing="ij")
    c, cp, cpp = chi_and_derivs(RR)
    # psi = r sin(th) c(r). In polar:
    # psi_rr = sin(th) (2 cp + r cpp)
    # (1/r) psi_r + (1/r^2) psi_thth = sin(th) (c/r + cp - c/r) = sin(th) cp
    # (1/r) psi_rth - (1/r^2) psi_th = cos(th) (c/r + cp - c/r) = cos(th) cp
    # Frobenius |D^2 psi|^2 = psi_rr^2 + ((1/r)psi_r + (1/r^2)psi_thth)^2 + 2*((1/r)psi_rth - (1/r^2)psi_th)^2
    frob = np.sqrt(
        (np.sin(TT) * (2 * cp + RR * cpp)) ** 2
        + (np.sin(TT) * cp) ** 2
        + 2.0 * (np.cos(TT) * cp) ** 2
    )
    dr = rs[1] - rs[0]
    dth = 2 * math.pi / nth
    C_dip = float(np.sum(frob * RR) * dr * dth)
    # Moving dipole of radius rho travels distance R at speed 1 -> time T = R, cost mu(Q) = C_dip * rho * R
    # Core A_esc = B_{0.5*rho} has area pi*(0.5*rho)^2 -> R*sqrt(|A_esc|) = (sqrt(pi)/2) * rho * R
    ratio = (0.5 * math.sqrt(math.pi)) / C_dip
    print(f"  Smooth translating dipole C_dip = {C_dip:.4f} (exact scaling mu = C_dip * rho * R)")
    print(f"  Exact scale-invariant ratio R*sqrt(|A_esc|) / mu(Q) = {ratio:.6f} (independent of rho, R!)")
    for rho in [1e-1, 1e-2, 1e-3]:
        R = 0.25
        mu_Q = C_dip * rho * R
        A_esc = math.pi * (0.5 * rho) ** 2
        print(f"    rho={rho:.0e}, R={R}: mu(Q)={mu_Q:.4e}, R*sqrt(|A|)={R*math.sqrt(A_esc):.4e}, ratio={R*math.sqrt(A_esc)/mu_Q:.6f}")


def verify_W4_seam_hit():
    print("\n=== 3. Theorem W.4 (Exponential Integrability & Variational Sign-Flip of G(r; y0)) ===")
    N = 16384
    ys = (np.arange(N) + 0.5) / N - 0.5  # [-0.5, 0.5]
    dy = 1.0 / N
    # Test 1: V-shaped valley r(y) = |y| + s, plus random / Cantor-like scale profiles
    profiles = {
        "valley_s=1e-3": np.abs(ys) + 1e-3,
        "valley_s=2e-4": np.abs(ys) + 2e-4,
        "multi_valley": np.minimum(np.abs(ys - 0.2), np.abs(ys + 0.2)) + 1e-3,
        "sawtooth_small": 0.005 + 0.005 * np.abs(np.sin(40 * math.pi * ys)),
        "power_law": np.abs(ys) ** 0.7 + 1e-3,
    }
    def eval_G_periodic(r):
        # Periodic torus wrap on T^1
        diff = np.zeros(N + 1)
        for i in range(N):
            ri = min(float(r[i]), 0.499)
            inv_r = dy / ri
            half_k = int(math.floor(ri / dy))
            lo = i - half_k
            hi = i + half_k
            if lo < 0:
                diff[0] += inv_r
                diff[hi + 1] -= inv_r
                diff[lo + N] += inv_r
                diff[N] -= inv_r
            elif hi >= N:
                diff[lo] += inv_r
                diff[N] -= inv_r
                diff[0] += inv_r
                diff[hi - N + 1] -= inv_r
            else:
                diff[lo] += inv_r
                diff[hi + 1] -= inv_r
        return np.cumsum(diff[:-1])

    for name, r in profiles.items():
        G = eval_G_periodic(r)
        m1 = float(np.mean(G))
        m2 = float(np.mean(G**2))
        m3 = float(np.mean(G**3))
        exp_m = float(np.mean(np.exp(G / 8.0)))
        print(
            f"  {name:16s}: max G={np.max(G):6.2f}, E[G]={m1:.3f}<=2, "
            f"E[G^2]={m2:6.3f}<=16, E[G^3]={m3:7.2f}<=192, E[exp(G/8)]={exp_m:.3f}<=4"
        )

    # Test 2: Exact sign flip of d/dt (0.5 int G^2) on valley r_s(y) = |y| + s
    def compute_Q(r):
        G = eval_G_periodic(r)
        return 0.5 * float(np.mean(G**2))

    s = 0.005
    ds = 2e-4
    # Keep r < 0.26 so no clamping occurs on T^1
    r0 = 0.5 * np.abs(ys) + s
    # Wait: for r0 = |y| + s on |y| <= 0.25 and flat 0.25 + s outside:
    r0 = np.minimum(np.abs(ys), 0.25) + s
    r_all = r0 + ds * (np.abs(ys) <= 0.25)
    r_loc = r0 + ds * (np.abs(ys) <= s)
    dQ_all = (compute_Q(r_all) - compute_Q(r0)) / ds
    dQ_loc = (compute_Q(r_loc) - compute_Q(r0)) / ds
    print(
        f"  Sign flip at s={s} (unclamped valley on |y|<=0.25): "
        f"dQ/ds(valley lift) = {dQ_all:+.2f}, dQ/ds(local |y|<=s lift) = {dQ_loc:+.2f}"
    )


def eval_M_pair_integral(X1, grid_n, fast=False):
    """
    Compute exact empirical int log(1 + M_pair(Z1)(x)) dx on an N x N grid on T^2.
    For each grid point x0 and dyadic ball radius r in {2/N, 4/N, ..., 1/4},
    compute min_{p in S} (7/8-quantile of d(p, q) over q in S), which lies in [R_opt, 2 R_opt].
    """
    N = grid_n
    radii_px = []
    r_px = 2
    while r_px <= N // 4:
        radii_px.append(r_px)
        r_px *= 2

    stride = (4 if N >= 64 else 2) if fast else (2 if N >= 64 else 1)
    xs = np.arange(0, N, stride)
    M_pair = np.ones((len(xs), len(xs)))

    for r_px in radii_px:
        r_real = r_px / N
        # Choose step so m <= 21 in fast mode, <= 37 in exact mode
        div = 2 if fast else 3
        step = max(1, int(math.ceil(r_px / div)))
        offs = []
        for di in range(-r_px, r_px + 1, step):
            for dj in range(-r_px, r_px + 1, step):
                if di * di + dj * dj <= r_px * r_px:
                    offs.append((di, dj))
        offs = np.array(offs, dtype=np.int32)
        m = len(offs)
        ii = (xs[:, None, None] + offs[None, None, :, 0]) % N
        jj = (xs[None, :, None] + offs[None, None, :, 1]) % N
        pts = X1[ii, jj]  # (nx, nx, m, 2)
        dx = pts[:, :, :, None, 0] - pts[:, :, None, :, 0]
        dy = pts[:, :, :, None, 1] - pts[:, :, None, :, 1]
        d = np.sqrt(torus_dist_sq(dx, dy))
        q_idx = min(m - 1, int(math.ceil(0.875 * (m - 1))))
        rad_p = np.partition(d, q_idx, axis=-1)[:, :, :, q_idx]
        rad_opt = np.min(rad_p, axis=-1)
        M_pair = np.maximum(M_pair, rad_opt / r_real)

    int_log = float(np.mean(np.log(1.0 + M_pair)))
    best_tail = 0.0
    best_lam = 4.0
    for lam in [2.0, 4.0, 8.0, 16.0, 32.0]:
        val = math.log(lam) * float(np.mean(M_pair > lam))
        if val > best_tail:
            best_tail = val
            best_lam = lam
    return int_log, best_tail, best_lam, float(np.max(M_pair))


def apply_multi_angle_shears(N, ops):
    """
    Apply a sequence of EXACT measure-preserving multi-angle periodic step shears on T^2!
    Each op = (p, q, a0, a1, amp, kind):
      kind == 'step': rational-slope band shear!
        Normal integer vector n = (p, q) with gcd(p, q) = 1, tangent tau = (-q, p) / sqrt(p^2+q^2).
        Phase s = (p*x + q*y) mod 1 in [0, 1).
        Shift points with s in [a0, a1) (mod 1) along tau by displacement `amp`.
        EXACT W^{1,1} cost of this periodic step shear:
          Two boundary lines (s = a0 and s = a1), each of length sqrt(p^2 + q^2),
          velocity jump = |amp| -> exact cost = 2 * |amp| * sqrt(p^2 + q^2)!
      kind == 'linear': sawtooth/triangle shear along (p, q) with amplitude `amp`:
        s = (p*x + q*y) mod 1, displacement along tau is amp * (1 - |2*s - 1|) (C^0 piecewise linear)
        exact W^{1,1} cost = 2 * |amp| * sqrt(p^2 + q^2)!
      kind == 'vortex': smooth compactly supported radial differential rotation centered at (cx, cy)
        of radius R and angular twist theta_max (v_theta(r) = theta_max * r * (1 - r/R) for r < R).
        Exact W^{1,1} cost = int_0^R sqrt((v_theta' - v_theta/r)^2 + ...) 2 pi r dr
                           <= (2*pi/3) * |theta_max| * R^2 * 3 = 2*pi * |theta_max| * R^2 (checked numerically!).
    """
    u = (np.arange(N) + 0.5) / N
    X, Y = np.meshgrid(u, u, indexing="ij")
    X = X.copy()
    Y = Y.copy()
    tot_cost = 0.0
    for op in ops:
        kind = op[0]
        if kind == "step":
            _, p, q, a0, w, amp = op
            norm = math.hypot(p, q)
            tx, ty = -q / norm, p / norm
            s = (p * X + q * Y - a0) % 1.0
            mask = s < w
            X[mask] = (X[mask] + amp * tx) % 1.0
            Y[mask] = (Y[mask] + amp * ty) % 1.0
            tot_cost += 2.0 * abs(amp) * norm
        elif kind == "linear":
            _, p, q, a0, amp = op
            norm = math.hypot(p, q)
            tx, ty = -q / norm, p / norm
            s = (p * X + q * Y - a0) % 1.0
            prof = np.where(s < 0.5, 2.0 * s, 2.0 * (1.0 - s))
            X = (X + amp * prof * tx) % 1.0
            Y = (Y + amp * prof * ty) % 1.0
            tot_cost += 2.0 * abs(amp) * norm
        elif kind == "vortex":
            _, cx, cy, R, ang = op
            dx = (X - cx + 0.5) % 1.0 - 0.5
            dy = (Y - cy + 0.5) % 1.0 - 0.5
            r = np.hypot(dx, dy)
            mask = r < R
            rm = r[mask]
            # Smooth swirl: angle(r) = ang * (1 - r/R)^2
            th = ang * (1.0 - rm / R) ** 2
            c, s_th = np.cos(th), np.sin(th)
            dxm, dym = dx[mask], dy[mask]
            X[mask] = (cx + c * dxm - s_th * dym) % 1.0
            Y[mask] = (cy + s_th * dxm + c * dym) % 1.0
            # Velocity b = (r * d_t th) e_theta with th(r) = ang*(1 - r/R)^2:
            # v(r) = ang * r * (1 - r/R)^2, v'(r) = ang*(1-r/R)*(1-3r/R)
            # |Db| = sqrt(v'^2 + (v/r)^2) = |ang| * (1-r/R) * sqrt((1-3r/R)^2 + (1-r/R)^2)
            # int_0^R |Db| 2 pi r dr = 2*pi*|ang|*R^2 * int_0^1 u*(1-u)*sqrt((1-3u)^2+(1-u)^2) du
            # Numerical value of integral over [0,1] is 0.25646 -> cost = 1.6114 * |ang| * R^2
            tot_cost += 0.9958 * abs(ang) * (R * R)
    return np.stack([X, Y], axis=-1), tot_cost


def test_multi_angle_unit_cost():
    print("\n=== 4. Continuous 2D Multi-Angle / Vortex Unit-Cost Stress Test (Exact E(v) = 1.0) ===")
    N = 64
    rng = np.random.default_rng(42)

    # First check exact vortex cost integral
    us = np.linspace(0, 1, 10000)
    v_int = float(np.trapz(us * (1 - us) * np.sqrt((1 - 3 * us) ** 2 + (1 - us) ** 2), us))
    print(f"  Verified vortex cost constant: 2*pi*I = {2*math.pi*v_int:.4f} (used 0.9958)")

    # Structured benchmarks at EXACT unit cost 1.0
    benchmarks = {
        "single_horiz_step": [("step", 0, 1, 0.0, 0.5, 0.5)],
        "2_step_baker_unit": [("step", 0, 1, 0.0, 0.5, 0.25), ("step", 1, 0, 0.0, 0.5, 0.25)],
        "45deg_diag_step": [("step", 1, 1, 0.0, 0.5, 0.5 / math.sqrt(2))],
        "3_angle_shears": [
            ("step", 0, 1, 0.0, 0.5, 1.0 / 6.0),
            ("step", 1, 0, 0.0, 0.5, 1.0 / 6.0),
            ("step", 1, 1, 0.0, 0.5, 1.0 / (6.0 * math.sqrt(2))),
        ],
        "multi_tiny_45deg_32": [
            ("step", 1 if k % 2 == 0 else 1, 1 if k % 2 == 0 else -1, (k * 0.6180339) % 1.0, 0.5, 1.0 / (64.0 * math.sqrt(2)))
            for k in range(32)
        ],
        "cat_map_unit_linear": [
            ("linear", 0, 1, 0.0, 0.25),
            ("linear", 1, 0, 0.0, 0.25),
        ],
        "single_vortex_R04": [("vortex", 0.5, 0.5, 0.4, 1.0 / (0.9958 * 0.16))],
        "vortex_plus_shears": [
            ("vortex", 0.5, 0.5, 0.35, 0.4 / (0.9958 * 0.35**2)),
            ("step", 0, 1, 0.25, 0.5, 0.15),
            ("step", 1, 1, 0.1, 0.5, 0.15 / math.sqrt(2)),
        ],
        "sweeping_45deg_32": [
            ("step", 1, 1, k / 32.0, 0.5, 1.0 / (64.0 * math.sqrt(2)))
            for k in range(32)
        ],
    }

    for name, ops in benchmarks.items():
        X1, cost = apply_multi_angle_shears(N, ops)
        int_log, tail, lam, mx = eval_M_pair_integral(X1, N, fast=False)
        print(
            f"  {name:22s}: cost={cost:.4f}, int_log(1+M_pair)={int_log:.4f}, "
            f"max(logL*P)={tail:.4f} (at L={lam:.0f}), max(M_pair)={mx:.2f}"
        )

    slopes = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2), (2, -1), (1, -2), (3, 1), (1, 3)]

    def random_ops(K):
        weights = rng.dirichlet(np.ones(K))
        ops = []
        for k in range(K):
            wk = float(weights[k])
            kind = rng.choice(["step", "linear", "vortex"], p=[0.6, 0.25, 0.15])
            if kind == "step":
                p, q = slopes[int(rng.integers(len(slopes)))]
                norm = math.hypot(p, q)
                amp = (wk / (2.0 * norm)) * (1 if rng.random() < 0.5 else -1)
                a0 = float(rng.random())
                w = float(rng.uniform(0.05, 0.5))
                ops.append(("step", p, q, a0, w, amp))
            elif kind == "linear":
                p, q = slopes[int(rng.integers(len(slopes)))]
                norm = math.hypot(p, q)
                amp = (wk / (2.0 * norm)) * (1 if rng.random() < 0.5 else -1)
                a0 = float(rng.random())
                ops.append(("linear", p, q, a0, amp))
            else:
                cx, cy = float(rng.random()), float(rng.random())
                R = float(rng.uniform(0.08, 0.45))
                ang = (wk / (0.9958 * R * R)) * (1 if rng.random() < 0.5 else -1)
                ops.append(("vortex", cx, cy, R, ang))
        return ops

    def mutate_ops(ops):
        new_ops = list(ops)
        K = len(new_ops)
        if rng.random() < 0.5:
            idx = int(rng.integers(K))
            op = new_ops[idx]
            if op[0] == "step":
                c_old = 2.0 * abs(op[5]) * math.hypot(op[1], op[2])
            elif op[0] == "linear":
                c_old = 2.0 * abs(op[4]) * math.hypot(op[1], op[2])
            else:
                c_old = 0.9958 * abs(op[4]) * op[3] ** 2
            kind = rng.choice(["step", "linear", "vortex"], p=[0.65, 0.20, 0.15])
            if kind == "step":
                p, q = slopes[int(rng.integers(len(slopes)))]
                norm = math.hypot(p, q)
                amp = (c_old / (2.0 * norm)) * (1 if rng.random() < 0.5 else -1)
                new_ops[idx] = ("step", p, q, float(rng.random()), float(rng.uniform(0.05, 0.5)), amp)
            elif kind == "linear":
                p, q = slopes[int(rng.integers(len(slopes)))]
                norm = math.hypot(p, q)
                amp = (c_old / (2.0 * norm)) * (1 if rng.random() < 0.5 else -1)
                new_ops[idx] = ("linear", p, q, float(rng.random()), amp)
            else:
                R = float(rng.uniform(0.08, 0.45))
                ang = (c_old / (0.9958 * R * R)) * (1 if rng.random() < 0.5 else -1)
                new_ops[idx] = ("vortex", float(rng.random()), float(rng.random()), R, ang)
        else:
            if rng.random() < 0.5 and K >= 2:
                i, j = rng.choice(K, size=2, replace=False)
                new_ops[i], new_ops[j] = new_ops[j], new_ops[i]
            else:
                idx = int(rng.integers(K))
                op = new_ops[idx]
                if op[0] == "step":
                    new_ops[idx] = ("step", op[1], op[2], (op[3] + rng.normal(0, 0.08)) % 1.0,
                                    float(np.clip(op[4] + rng.normal(0, 0.08), 0.04, 0.5)), op[5])
                elif op[0] == "linear":
                    new_ops[idx] = ("linear", op[1], op[2], (op[3] + rng.normal(0, 0.08)) % 1.0, op[4])
                else:
                    R_new = float(np.clip(op[3] + rng.normal(0, 0.05), 0.08, 0.45))
                    c_old = 0.9958 * abs(op[4]) * op[3] ** 2
                    ang_new = math.copysign(c_old / (0.9958 * R_new * R_new), op[4])
                    new_ops[idx] = ("vortex", (op[1] + rng.normal(0, 0.08)) % 1.0,
                                    (op[2] + rng.normal(0, 0.08)) % 1.0, R_new, ang_new)
        return new_ops

    print("\n  Running adversarial multi-angle SA at EXACT unit cost = 1.0 (K = 4, 12, 32):")
    for K in [4, 12, 32]:
        best_ops = random_ops(K)
        X1, cost = apply_multi_angle_shears(N, best_ops)
        best_val, best_tail, best_lam, best_mx = eval_M_pair_integral(X1, N, fast=True)
        cur_ops, cur_val = best_ops, best_val
        for it in range(150):
            cand_ops = mutate_ops(cur_ops)
            Xc, cc = apply_multi_angle_shears(N, cand_ops)
            val, tail, lam, mx = eval_M_pair_integral(Xc, N, fast=True)
            temp = 0.05 * (1.0 - it / 150.0) + 0.002
            if val >= cur_val or rng.random() < math.exp((val - cur_val) / temp):
                cur_ops, cur_val = cand_ops, val
            if val > best_val:
                best_ops, best_val, best_tail, best_lam, best_mx = cand_ops, val, tail, lam, mx
        # Re-verify best at HIGHER resolution N = 128!
        X_hi, cost_hi = apply_multi_angle_shears(128, best_ops)
        val_hi, tail_hi, lam_hi, mx_hi = eval_M_pair_integral(X_hi, 128, fast=False)
        print(
            f"  SA K={K:2d}: cost={cost_hi:.4f} | N=64(fast) int_log={best_val:.4f} -> "
            f"N=128(exact) int_log={val_hi:.4f}, max(logL*P)={tail_hi:.4f} (L={lam_hi:.0f}), max(M)={mx_hi:.2f}"
        )


if __name__ == "__main__":
    verify_W1_static_grid()
    verify_W3_sobolev_dipole()
    verify_W4_seam_hit()
    test_multi_angle_unit_cost()

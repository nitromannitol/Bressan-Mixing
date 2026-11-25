import numpy as np


# ============================================================
# 1. VERIFY OBSTRUCTION 67: STAGGERED DIPOLE-DUST PUNCTURE OF Xi(E)
# ============================================================
def compute_xi(E):
    """Exact 2D run-length functional Xi(E) = mean log(n / min(l_H, l_V)) on T_n^2."""
    n = E.shape[0]
    lH = np.zeros((n, n), dtype=np.float64)
    lV = np.zeros((n, n), dtype=np.float64)

    for y in range(n):
        row = E[y]
        if np.all(row == row[0]):
            lH[y, :] = n
        else:
            # Find run transitions on circle
            jumps = np.where(row != np.roll(row, 1))[0]
            m = len(jumps)
            for idx in range(m):
                a = jumps[idx]
                b = jumps[(idx + 1) % m]
                length = (b - a) % n
                if length == 0:
                    length = n
                if a < b:
                    lH[y, a:b] = length
                else:
                    lH[y, a:] = length
                    lH[y, :b] = length

    for x in range(n):
        col = E[:, x]
        if np.all(col == col[0]):
            lV[:, x] = n
        else:
            jumps = np.where(col != np.roll(col, 1))[0]
            m = len(jumps)
            for idx in range(m):
                a = jumps[idx]
                b = jumps[(idx + 1) % m]
                length = (b - a) % n
                if length == 0:
                    length = n
                if a < b:
                    lV[a:b, x] = length
                else:
                    lV[a:, x] = length
                    lV[:b, x] = length

    lmin = np.minimum(lH, lV)
    return float(np.mean(np.log(n / lmin)))


def verify_obstruction_67():
    print("=" * 72)
    print("1. VERIFY OBSTRUCTION 67: STAGGERED DIPOLE-DUST PUNCTURE OF Xi(E)")
    print("=" * 72)
    for n in [16, 32, 64, 128, 256]:
        # Place K = floor(sqrt(n)) evenly spaced rows of alternating 0101... staggered by 1px
        # (Wait: E is 1 everywhere except 0-dots on K rows, staggered so every col hits a dot every 2*n/K!)
        s = int(round(np.sqrt(n)))
        rows = list(range(0, n, s))
        K = len(rows)
        E = np.ones((n, n), dtype=np.int32)
        for j, y in enumerate(rows):
            offset = j % 2
            E[y, offset::2] = 0
        # Also make half of the torus black? Wait: E0 has half area, so put E = 0 on bottom half
        # and puncture the top half (y in [0, n/2)) with K/2 staggered rows of 0-dots,
        # and puncture the bottom half (y in [n/2, n)) with K/2 staggered rows of 1-dots!
        E_bal = np.zeros((n, n), dtype=np.int32)
        E_bal[:n // 2, :] = 1
        for j, y in enumerate(rows):
            offset = j % 2
            if y < n // 2:
                E_bal[y, offset::2] = 0
            else:
                E_bal[y, offset::2] = 1
        # Exact total area of moved dust kappa_dust = (K * n/2) / n^2 ~ 1 / (2 sqrt(n))
        moved_area = float(np.mean(E_bal != (np.arange(n)[:, None] < n // 2)))
        # Exact Theorem AT.1 dipole-dust smooth lambda=1 action bound:
        # C0 * sqrt(moved_area) * log(n) (isotropic splitting to sqrt(n)xsqrt(n) + 1D horizontal split O(n^{-1/4}))
        at1_action = np.sqrt(moved_area) * (0.5 * np.log2(n) + 2.0)
        xi_unbal = compute_xi(E)
        xi_bal = compute_xi(E_bal)
        # Also check Q_eps of E_bal vs E_0
        freqs = np.fft.fftfreq(n) * n
        KX, KY = np.meshgrid(freqs, freqs)
        W = 0.5 * np.log(1.0 + KX**2 + KY**2)
        E0 = (np.arange(n)[:, None] < n // 2).astype(float)
        q0 = float(np.sum(W * np.abs(np.fft.fft2(E0 - 0.5) / (n * n))**2))
        qb = float(np.sum(W * np.abs(np.fft.fft2(E_bal - 0.5) / (n * n))**2))
        print(f"  n={n:3d} (s={s:2d}, K={K:2d}): moved_area={moved_area:.4f}, "
              f"AT1_action~{at1_action:.3f}, Xi(bal)={xi_bal:.4f} (log(n/2s)={np.log(n/(2*s)):.3f}), "
              f"dQ_eps={qb - q0:.4f}")


# ============================================================
# 2. VERIFY LEMMA BD.1: 3-LINE MOVING-SQUARE MASS-ESCAPE & MULTIPLICITY
# ============================================================
def verify_lemma_bd1():
    print("\n" + "=" * 72)
    print("2. VERIFY LEMMA BD.1: MOVING-SQUARE MASS-ESCAPE & MULTIPLICITY <= 10/lam")
    print("=" * 72)
    # Discrete 2D smooth velocity fields on M x M grid with RK4 integration
    M = 64
    dx = 1.0 / M
    xs = (np.arange(M) + 0.5) * dx
    X, Y = np.meshgrid(xs, xs)  # X[row, col], Y[row, col]

    def eval_vel_and_grad(name, t, x, y):
        # Returns vx, vy, |Dv| (Frobenius)
        if name == "SmoothStepShear":
            # v = (U * 0.5*(1 + tanh(sin(2pi y)/w)), 0)
            w = 0.06
            s = np.sin(2 * np.pi * y)
            c = np.cos(2 * np.pi * y)
            U = 0.25
            vx = U * 0.5 * (1.0 + np.tanh(s / w))
            vy = np.zeros_like(x)
            dvx_dy = U * 0.5 * (1.0 / np.cosh(s / w)**2) * (2 * np.pi * c / w)
            grad = np.abs(dvx_dy)
            return vx, vy, grad
        elif name == "SimHV_Smooth":
            w = 0.08
            U = 0.15
            sy, cy = np.sin(2 * np.pi * y), np.cos(2 * np.pi * y)
            sx, cx = np.sin(2 * np.pi * x), np.cos(2 * np.pi * x)
            vx = U * 0.5 * (1.0 + np.tanh(sy / w))
            vy = U * 0.5 * (1.0 + np.tanh(sx / w))
            dvx_dy = U * 0.5 * (1.0 / np.cosh(sy / w)**2) * (2 * np.pi * cy / w)
            dvy_dx = U * 0.5 * (1.0 / np.cosh(sx / w)**2) * (2 * np.pi * cx / w)
            grad = np.sqrt(dvx_dy**2 + dvy_dx**2)
            return vx, vy, grad
        elif name == "Comp_Accord+Sh":
            # Compressible lambda ~ 0.5: vx = A sin(2pi x) + B sin(2pi y), vy = 0
            A, B = 0.10, 0.20
            vx = A * np.sin(2 * np.pi * x) + B * np.sin(2 * np.pi * y)
            vy = np.zeros_like(x)
            dvx_dx = A * 2 * np.pi * np.cos(2 * np.pi * x)
            dvx_dy = B * 2 * np.pi * np.cos(2 * np.pi * y)
            grad = np.sqrt(dvx_dx**2 + dvx_dy**2)
            return vx, vy, grad
        elif name == "SwirlVortex":
            # Localized smooth vortex psi = A * exp(-d^2 / (2*sig^2))
            sig = 0.10
            A = 0.015
            rx = ((x - 0.5 + 0.5) % 1.0) - 0.5
            ry = ((y - 0.5 + 0.5) % 1.0) - 0.5
            r2 = rx**2 + ry**2
            e = np.exp(-r2 / (2 * sig**2))
            vx = -(A / sig**2) * ry * e
            vy = +(A / sig**2) * rx * e
            dvx_dx = (A / sig**4) * rx * ry * e
            dvx_dy = -(A / sig**2) * (1.0 - ry**2 / sig**2) * e
            dvy_dx = (A / sig**2) * (1.0 - rx**2 / sig**2) * e
            dvy_dy = -(A / sig**4) * rx * ry * e
            grad = np.sqrt(dvx_dx**2 + dvx_dy**2 + dvy_dx**2 + dvy_dy**2)
            return vx, vy, grad

    # Tile torus into m_side x m_side squares of side r = 1/m_side (m_side = 8, r = 1/8)
    m_side = 8
    r = 1.0 / m_side
    n_sq = m_side * m_side
    n_steps = 40
    dt = 1.0 / n_steps

    for name, lam in [("SmoothStepShear", 1.0), ("SimHV_Smooth", 1.0),
                      ("SwirlVortex", 1.0), ("Comp_Accord+Sh", 0.53)]:
        # Track particles at grid centers (M x M) and track n_sq moving squares
        px = X.copy()
        py = Y.copy()
        # Initial square index for each particle
        sq_ix = np.floor(X * m_side).astype(int) % m_side
        sq_iy = np.floor(Y * m_side).astype(int) % m_side
        sq_id = sq_iy * m_side + sq_ix  # each square has (M/m_side)^2 = 64 particles

        # Moving square centers (cx, cy)
        cx = np.array([(i % m_side + 0.5) * r for i in range(n_sq)])
        cy = np.array([(i // m_side + 0.5) * r for i in range(n_sq)])
        int_action = np.zeros(n_sq)
        stopped = np.zeros(n_sq, dtype=bool)
        max_mult = 0
        total_E = 0.0

        # Subgrid offsets inside a square of side r (8x8 quadrature)
        q_n = 8
        q_off = (np.arange(q_n) + 0.5) * (r / q_n) - 0.5 * r
        QX, QY = np.meshgrid(q_off, q_off)

        for step in range(n_steps):
            t = (step + 0.5) * dt
            # Global action
            _, _, g_all = eval_vel_and_grad(name, t, X, Y)
            total_E += float(np.mean(g_all)) * dt

            # Advance particles by RK2
            vx1, vy1, _ = eval_vel_and_grad(name, t, px, py)
            px_m = (px + 0.5 * dt * vx1) % 1.0
            py_m = (py + 0.5 * dt * vy1) % 1.0
            vx2, vy2, _ = eval_vel_and_grad(name, t, px_m, py_m)
            px = (px + dt * vx2) % 1.0
            py = (py + dt * vy2) % 1.0

            # Advance squares by cell-mean velocity & accumulate internal action
            for i in range(n_sq):
                sx = (cx[i] + QX) % 1.0
                sy = (cy[i] + QY) % 1.0
                svx, svy, sg = eval_vel_and_grad(name, t, sx, sy)
                mean_vx = float(np.mean(svx))
                mean_vy = float(np.mean(svy))
                act_dt = float(np.mean(sg)) * (r * r) * dt
                if not stopped[i]:
                    int_action[i] += act_dt
                    if int_action[i] / (r * r) >= lam / 60.0:
                        stopped[i] = True
                cx[i] = (cx[i] + dt * mean_vx) % 1.0
                cy[i] = (cy[i] + dt * mean_vy) % 1.0

            # Check overlap multiplicity of INTACT (unstopped) squares on grid
            counts = np.zeros((M, M), dtype=int)
            for i in range(n_sq):
                if not stopped[i]:
                    ddx = np.abs(((X - cx[i] + 0.5) % 1.0) - 0.5)
                    ddy = np.abs(((Y - cy[i] + 0.5) % 1.0) - 0.5)
                    counts += ((ddx <= 0.5 * r) & (ddy <= 0.5 * r))
            if int(np.max(counts)) > max_mult:
                max_mult = int(np.max(counts))

        # Check escape fraction vs Lemma BD.1 upper bound for ALL squares (ignoring stopping)
        # Re-run full integral without stopping to check escape ratio cleanly
        # Wait: let's measure escape fraction directly for all unstopped squares + full int_action!
        max_ratio = 0.0
        max_esc_unstopped = 0.0
        for i in range(n_sq):
            mask = (sq_id == i)
            ddx = np.abs(((px[mask] - cx[i] + 0.5) % 1.0) - 0.5)
            ddy = np.abs(((py[mask] - cy[i] + 0.5) % 1.0) - 0.5)
            escaped = float(np.mean((ddx > 0.5 * r) | (ddy > 0.5 * r)))
            if not stopped[i]:
                if escaped > max_esc_unstopped:
                    max_esc_unstopped = escaped
                rhs = (4 * np.sqrt(2) / lam) * (int_action[i] / (r * r))
                if rhs > 1e-6:
                    max_ratio = max(max_ratio, escaped / rhs)
        broken_area = float(np.mean(stopped))
        print(f"  {name:16s} (E={total_E:.3f}): broken_area={broken_area:.3f} (<= {600/lam**2*total_E:.1f}), "
              f"max_mult={max_mult} (<= {10/lam:.1f}), "
              f"max_esc_intact={max_esc_unstopped:.4f} (<=0.094), max(esc/RHS)={max_ratio:.3f} (<=1.0)")


# ============================================================
# 3. ADVERSARIAL MIXING & SEPARABLE TAIL |B(L)| ON T_n^2
# ============================================================
def exact_all_shell_L85(px, py, n):
    """Exact all-shell 85%-quantile local stretch L_{W, 1/n}^{0.85}(u) on T_n^2."""
    # px, py are (n, n) int arrays: image of (x, y) under W
    # Flatten to N = n*n points
    N = n * n
    xs = np.tile(np.arange(n), n)
    ys = np.repeat(np.arange(n), n)
    wx = px.reshape(N)
    wy = py.reshape(N)

    # Precompute torus distance matrix (N x N) using L2
    dx0 = np.abs(xs[:, None] - xs[None, :])
    dx0 = np.minimum(dx0, n - dx0)
    dy0 = np.abs(ys[:, None] - ys[None, :])
    dy0 = np.minimum(dy0, n - dy0)
    d0 = np.sqrt(dx0 * dx0 + dy0 * dy0)

    dx1 = np.abs(wx[:, None] - wx[None, :])
    dx1 = np.minimum(dx1, n - dx1)
    dy1 = np.abs(wy[:, None] - wy[None, :])
    dy1 = np.minimum(dy1, n - dy1)
    d1 = np.sqrt(dx1 * dx1 + dy1 * dy1)

    # Unique positive radii r <= n/4
    r_max = n / 4.0
    radii = np.unique(d0[0][(d0[0] > 0) & (d0[0] <= r_max + 1e-9)])
    L85 = np.ones(N, dtype=np.float64)
    for r in radii:
        # Mask of z in B_r(u) for each u (same cardinality for all u by translation invariance)
        in_ball = (d0 <= r + 1e-9)
        m = int(np.sum(in_ball[0]))
        # Exact inverse CDF: want smallest L s.t. #{d1 + 1 > L*(r + 1)} <= 0.15*m
        # i.e., at least ceil(0.85*m) points have d1 + 1 <= L*(r + 1)
        k_idx = int(np.ceil(0.85 * m)) - 1
        # Extract d1 values inside each ball
        # Since all rows have exact m True entries:
        vals = d1[in_ball].reshape(N, m)
        kth = np.partition(vals, k_idx, axis=1)[:, k_idx]
        ratios = (kth + 1.0) / (r + 1.0)
        L85 = np.maximum(L85, ratios)
    return L85


def q_eps_from_E(E, n):
    freqs = np.fft.fftfreq(n) * n
    KX, KY = np.meshgrid(freqs, freqs)
    W = 0.5 * np.log(1.0 + KX**2 + KY**2)
    f = E.astype(float) - np.mean(E)
    fhat = np.fft.fft2(f) / (n * n)
    return float(np.sum(W * (np.abs(fhat)**2)))


def bdry_arr(mask):
    return int(np.sum(mask != np.roll(mask, -1)))


def probe_separable_tail_and_mixing():
    print("\n" + "=" * 72)
    print("3. SEPARABLE FLOW TAIL |B(L)| (EXACT ALL-SHELL L85) & ADVERSARIAL MIXING")
    print("=" * 72)
    n = 32
    yy, xx = np.mgrid[0:n, 0:n]
    E0 = (yy < n // 2).astype(np.int32)
    q0 = q_eps_from_E(E0, n)

    def eval_flow(label, px, py, cost):
        L85 = exact_all_shell_L85(px, py, n)
        I2 = float(np.mean(np.maximum(0.0, np.log(L85) - np.log(2.0))))
        b2 = float(np.mean(L85 > 2.0))
        b4 = float(np.mean(L85 > 4.0))
        b8 = float(np.mean(L85 > 8.0))
        E_out = np.zeros((n, n), dtype=np.int32)
        E_out[py, px] = E0
        dq = q_eps_from_E(E_out, n) - q0
        print(f"  {label:24s} (M={cost:.3f}): I2/M={I2/cost:.4f}, "
              f"|B(2)|={b2:.4f}, |B(4)|={b4:.4f}, |B(8)|={b8:.4f}, dQ/M={dq/cost:.4f}")

    # (a) 1D StepShear (cost = 1.0)
    px, py = xx.copy(), yy.copy()
    m_half = (np.arange(n) < n // 2).astype(np.int32)
    for _ in range(n // 2):
        px = (px + m_half[py]) % n
    eval_flow("Sep_StepShear", px, py, 1.0)

    # (b) Simultaneous H+V StepShear (cost = 1.0: n/4 alternating H, V)
    px, py = xx.copy(), yy.copy()
    for _ in range(n // 4):
        px = (px + m_half[py]) % n
        py = (py + m_half[px]) % n
    eval_flow("Sep_SimHV_Step", px, py, 1.0)

    # (c) Sweeping H+V StepShear (cost = 1.0)
    px, py = xx.copy(), yy.copy()
    c_sw = 0.0
    for step in range(n // 4):
        a = (step * 4) % n
        m = (((np.arange(n) - a) % n) < n // 2).astype(np.int32)
        px = (px + m[py]) % n
        py = (py + m[px]) % n
        c_sw += 4.0 / n
    eval_flow("Sep_SweepHV_Step", px, py, c_sw)

    # (d) Separable Mini-Box Cat inside [0, s]^2: s = 4 (m = 4 rounds, cost = 4 * 4 * (2*4/n)?
    # Actually 1 linear shear on [0, s] has TV = 2*s/n, so 1 round (H+V) costs 4*s/n;
    # for s = 4, 1 round costs 16/32 = 0.5 -> 2 rounds cost 1.0!
    px, py = xx.copy(), yy.copy()
    s = 4
    c_mb = 0.0
    for rnd in range(4):  # 4 rounds inside 4x4 box -> cost ~ 2.0
        # Piecewise linear shear on [0, s) realized by s-1 nested 1-pixel shifts
        for k in range(1, s):
            m = ((np.arange(n) >= k) & (np.arange(n) < s)).astype(np.int32)
            px = (px + m[py]) % n
            c_mb += bdry_arr(m) / n
        for k in range(1, s):
            m = ((np.arange(n) >= k) & (np.arange(n) < s)).astype(np.int32)
            py = (py + m[px]) % n
            c_mb += bdry_arr(m) / n
    eval_flow("Sep_MiniBoxCat(s=4,4r)", px, py, c_mb)

    # (e) High-frequency commutator [V_w, H_u]^K (zero time average!)
    # u = 1px half-plane, w = 1px period-4 stripes (cost per cycle = 2*(2/n + (n/2)/n))
    # Better: w = 1px width-2 bump (cost 2/n), u = 1px half-plane (cost 2/n), cycle cost 8/n -> K = n/8 cycles (cost 1.0)
    px, py = xx.copy(), yy.copy()
    m_u = (np.arange(n) < n // 2).astype(np.int32)
    m_w = (np.arange(n) < 2).astype(np.int32)
    c_cm = 0.0
    for _ in range(n // 8):
        px = (px + m_u[py]) % n
        py = (py + m_w[px]) % n
        px = (px - m_u[py]) % n
        py = (py - m_w[px]) % n
        c_cm += 8.0 / n
    eval_flow("Sep_Comm_[Vw,Hu]^K", px, py, c_cm)

    # (f) Adversarial Greedy Max-dQ_eps on E_0 (directly attacking Bressan mixing at cost 2.0!)
    rng = np.random.default_rng(123)
    px, py = xx.copy(), yy.copy()
    E_cur = E0.copy()
    q_cur = q0
    c_adv = 0.0
    # Use 1-pixel H/V shifts (1 or 2 intervals), greedily maximizing dQ/cost
    while c_adv < 2.0 - 1e-9:
        best_r = -1e9
        best = None
        for _ in range(30):
            is_h = bool(rng.integers(0, 2))
            k_int = int(rng.choice([1, 1, 2, 4]))
            m = np.zeros(n, dtype=np.int32)
            for _ in range(k_int):
                a = int(rng.integers(0, n))
                w = int(rng.integers(1, max(2, n // k_int)))
                m |= (((np.arange(n) - a) % n) < w).astype(np.int32)
            c = bdry_arr(m) / n
            if c == 0 or c_adv + c > 2.0 + 1e-9:
                continue
            sgn = 1 if rng.integers(0, 2) else -1
            if is_h:
                px2, py2 = (px + sgn * m[py]) % n, py
            else:
                px2, py2 = px, (py + sgn * m[px]) % n
            E2 = np.zeros((n, n), dtype=np.int32)
            E2[py2, px2] = E0
            q2 = q_eps_from_E(E2, n)
            r = (q2 - q_cur) / c
            if r > best_r:
                best_r = r
                best = (px2, py2, q2, c)
        if best is None:
            break
        px, py, q_cur, c = best
        c_adv += c
    eval_flow("Adv_GreedyMaxQ(E0)", px, py, c_adv)


if __name__ == "__main__":
    verify_obstruction_67()
    verify_lemma_bd1()
    probe_separable_tail_and_mixing()

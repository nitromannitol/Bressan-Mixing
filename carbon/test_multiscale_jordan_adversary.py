"""
Hostile Multiscale & Multi-Stage Adversarial Tests for the Master Jordan Coarea Bound:
    N_t*(D) := int_0^1 sum_{gaps (a_m, b_m) of T \ G_Lambda*(t; x_2)}
                   |1_D(X_t(b_m, x_2)) - 1_D(X_t(a_m, x_2))| dx_2
            <= C(kappa') * exp(C * Lambda) * H^1(dD).

Tests four new mechanisms discovered during our analytical stress-testing:
1. Elongated Pancake Bullet-Train + Micro-Comb (aspect ratio rho/r -> 0).
2. M-Stage Compounded Micro-Action Cascade (M = 2, 4, 8, 12 stages at total action B = 1).
3. Multiscale Whitney Bullet Cascade across J_max dyadic shells around dD = {x_1 = 0.5}.
4. Self-Similar Expanding Dipole (showing 1D single-row bi-Lipschitz fails on G_Lambda*,
   whereas 2D dx_2-integrated Q_hor*(Lambda) and N_1*(D)/Per(D) stay O(1)).
"""
import sys
sys.dont_write_bytecode = True
import math
import numpy as np


def max_1d_periodic(f_row):
    """Exact discrete centered 1D Hardy-Littlewood maximal function on periodic 1D array."""
    n = len(f_row)
    f3 = np.concatenate([f_row, f_row, f_row])
    csum = np.zeros(3 * n + 1, dtype=np.float64)
    csum[1:] = np.cumsum(f3)
    idx = np.arange(n, 2 * n)
    m_out = f_row.copy()
    radii = sorted(set(
        list(range(1, min(24, n // 2 + 1)))
        + [int(round(1.35 ** k)) for k in range(1, 30) if int(round(1.35 ** k)) <= n // 2]
    ))
    for r in radii:
        avg = (csum[idx + r + 1] - csum[idx - r]) / (2 * r + 1)
        np.maximum(m_out, avg, out=m_out)
    return m_out


def max_2d_periodic(S):
    """2D centered box maximal function on periodic n x n grid."""
    n = S.shape[0]
    S3 = np.tile(S, (3, 3))
    P = np.zeros((3 * n + 1, 3 * n + 1), dtype=np.float64)
    P[1:, 1:] = np.cumsum(np.cumsum(S3, axis=0), axis=1)
    m2 = S.copy()
    radii = sorted(set(
        list(range(1, min(14, n // 2 + 1)))
        + [int(round(1.45 ** k)) for k in range(1, 25) if int(round(1.45 ** k)) <= n // 2]
    ))
    r0 = np.arange(n, 2 * n)[:, None]
    c0 = np.arange(n, 2 * n)[None, :]
    for r in radii:
        area = float((2 * r + 1) ** 2)
        tot = (
            P[r0 + r + 1, c0 + r + 1]
            - P[r0 - r, c0 + r + 1]
            - P[r0 + r + 1, c0 - r]
            + P[r0 - r, c0 - r]
        )
        np.maximum(m2, tot / area, out=m2)
    return m2


def build_G_star(S, Lambda):
    n = S.shape[0]
    M_hor = np.zeros_like(S)
    M_vert = np.zeros_like(S)
    for j in range(n):
        M_hor[:, j] = max_1d_periodic(S[:, j])
    for i in range(n):
        M_vert[i, :] = max_1d_periodic(S[i, :])
    M_2d = max_2d_periodic(S)
    W = np.maximum(S, np.log(1.0 + M_2d + M_hor + M_vert))
    return W <= Lambda


def extract_row_gaps(G_mask):
    """Extract cyclic endpoint pairs (i_left, i_right, j) of gaps of T \ G_mask[:, j]."""
    n = G_mask.shape[0]
    gaps = []
    for j in range(n):
        good = np.where(G_mask[:, j])[0]
        if len(good) < 2 or len(good) == n:
            continue
        m = len(good)
        for idx in range(m):
            i1 = good[idx]
            i2 = good[(idx + 1) % m]
            if (i2 - i1) % n > 1:
                gaps.append((i1, i2, j))
    return gaps


def torus_dist(X_a, X_b):
    dx = (X_a[0] - X_b[0] + 0.5) % 1.0 - 0.5
    dy = (X_a[1] - X_b[1] + 0.5) % 1.0 - 0.5
    return math.hypot(dx, dy)


def compute_Q_hor_and_master_ratio(X1, X2, G_mask, centers_extra=None):
    """Compute both Q_hor* and sup_D N_1*(D) / Per(D) over rich multi-scale Jordan domains."""
    n = X1.shape[0]
    dy_w = 1.0 / n
    gaps = extract_row_gaps(G_mask)
    if not gaps:
        return 0.0, 0.0, "no_gaps"

    i1 = np.array([g[0] for g in gaps])
    i2 = np.array([g[1] for g in gaps])
    jj = np.array([g[2] for g in gaps])

    dx = (X1[i2, jj] - X1[i1, jj] + 0.5) % 1.0 - 0.5
    dy = (X2[i2, jj] - X2[i1, jj] + 0.5) % 1.0 - 0.5
    Q_hor = float(np.sum(np.hypot(dx, dy)) * dy_w)

    z1_x, z1_y = X1[i1, jj] % 1.0, X2[i1, jj] % 1.0
    z2_x, z2_y = X1[i2, jj] % 1.0, X2[i2, jj] % 1.0

    best_ratio = 0.0
    best_desc = "none"

    centers = [(0.25, 0.5), (0.65, 0.5), (0.5, 0.5), (0.5, 0.25)]
    if centers_extra:
        centers.extend(centers_extra)
    rng = np.random.default_rng(123)
    for idx in rng.choice(len(gaps), size=min(12, len(gaps)), replace=False):
        centers.append((float(z1_x[idx]), float(z1_y[idx])))
        centers.append((float(z2_x[idx]), float(z2_y[idx])))

    for r in [0.006, 0.012, 0.025, 0.05, 0.10, 0.20]:
        perim = 2.0 * math.pi * r
        r2 = r * r
        for cx, cy in centers:
            d1 = ((z1_x - cx + 0.5) % 1.0 - 0.5) ** 2 + ((z1_y - cy + 0.5) % 1.0 - 0.5) ** 2 < r2
            d2 = ((z2_x - cx + 0.5) % 1.0 - 0.5) ** 2 + ((z2_y - cy + 0.5) % 1.0 - 0.5) ** 2 < r2
            val = float(np.sum(d1 ^ d2)) * dy_w / perim
            if val > best_ratio:
                best_ratio = val
                best_desc = f"Disk(r={r:.3f})"

    # Strips (perim = 2.0)
    for nx, ny in [(1, 0), (0, 1), (1, 1), (1, -1)]:
        perim = 2.0 * math.hypot(nx, ny)
        p1 = (nx * z1_x + ny * z1_y) % 1.0
        p2 = (nx * z2_x + ny * z2_y) % 1.0
        for phase in [0.0, 0.25, 0.5, 0.75]:
            for w in [0.02, 0.08, 0.25, 0.45]:
                in1 = ((p1 - phase) % 1.0) < w
                in2 = ((p2 - phase) % 1.0) < w
                val = float(np.sum(in1 ^ in2)) * dy_w / perim
                if val > best_ratio:
                    best_ratio = val
                    best_desc = f"Strip(n=({nx},{ny}),w={w:.2f})"

    return Q_hor, best_ratio, best_desc


def test_1_pancake_bullet_aspect_ratio():
    print("=== Test 1: Pancake Bullet-Train + Micro-Comb (Varying Aspect Ratio rho/r at Lambda=3.0) ===")
    n = 320
    grid = (np.arange(n) + 0.5) / n
    X0, Y0 = np.meshgrid(grid, grid, indexing="ij")
    r = 1.0 / 8.0
    V = 0.35
    Lambda = 3.0

    for ratio_inv in [1, 2, 4, 8]:
        rho = r / ratio_inv
        # Stage 1: vertical micro-comb of amplitude rho inside |x_1 - 0.25| < r/2, B_1 ~ 0.5
        N1 = max(1, int(round(0.25 / rho)))
        period = r / N1
        ramp = 0.20 * period
        X1 = X0.copy()
        Y1 = Y0.copy()
        S1 = np.zeros_like(X0)
        dx_c = (X0 - 0.25 + 0.5) % 1.0 - 0.5
        in_slab = np.abs(dx_c) < 0.5 * r
        u = ((dx_c + 0.5 * r) % period)
        # Trapezoidal wave between 0 and +rho
        s_val = np.zeros_like(u)
        ds_dx = np.zeros_like(u)
        m1 = u < ramp
        m2 = (u >= ramp) & (u < 0.5 * period)
        m3 = (u >= 0.5 * period) & (u < 0.5 * period + ramp)
        s_val[m1] = rho * (u[m1] / ramp)
        ds_dx[m1] = rho / ramp
        s_val[m2] = rho
        s_val[m3] = rho * (1.0 - (u[m3] - 0.5 * period) / ramp)
        ds_dx[m3] = rho / ramp

        # Smooth envelope on slab
        env = np.clip((0.5 * r - np.abs(dx_c)) / (0.1 * r), 0.0, 1.0)
        Y1 = (Y0 + env * s_val) % 1.0
        S1 = env * ds_dx + np.abs(s_val) * (1.0 / (0.1 * r)) * ((np.abs(dx_c) > 0.4 * r) & in_slab)
        B1 = float(np.mean(S1))

        # Stage 2: K2 co-moving divergence-free pancake bullets of length Lx = r/2, height Ry = 0.45*rho
        # Cost per bullet ~ V * Lx, so K2 = int(0.5 / (V * r)) keeps B2 = O(1) independent of rho!
        K2 = max(1, int(round(0.5 / (V * r))))
        Lx = 0.45 * r
        Ry = 0.45 * rho
        y_centers = np.array([(k + 0.5) / K2 for k in range(K2)])

        n_steps = 40
        dt = 1.0 / n_steps
        X_cur = X1.copy()
        Y_cur = Y1.copy()
        S2 = np.zeros_like(X0)
        B2 = 0.0

        def eval_pancake_vel_and_grad(px, py, t_now):
            cx = (0.25 + V * t_now) % 1.0
            xi = (px - cx + 0.5) % 1.0 - 0.5
            # Nearest bullet center in y
            dy_all = (py[:, :, None] - y_centers[None, None, :] + 0.5) % 1.0 - 0.5
            eta = np.min(np.abs(dy_all), axis=2)
            idx_min = np.argmin(np.abs(dy_all), axis=2)
            eta_signed = np.take_along_axis(dy_all, idx_min[:, :, None], axis=2)[:, :, 0]

            q = np.hypot(xi / Lx, eta_signed / Ry)
            # Smooth cutoff chi(q) = 1 for q <= 0.5, (1 - ((q-0.5)/0.5)^2)^2 for 0.5 < q < 1
            chi = np.zeros_like(q)
            dchi = np.zeros_like(q)
            d2chi = np.zeros_like(q)
            core = q <= 0.5
            ring = (q > 0.5) & (q < 1.0)
            chi[core] = 1.0
            s = (q[ring] - 0.5) / 0.5
            chi[ring] = (1.0 - s * s) ** 2
            dchi[ring] = 2.0 * (1.0 - s * s) * (-2.0 * s) / 0.5
            d2chi[ring] = ((-4.0) * (1.0 - 3.0 * s * s)) / (0.25)

            # psi = -V * eta_signed * chi(q) => vx = -d_eta psi, vy = d_xi psi
            q_safe = np.maximum(q, 1e-12)
            dq_dxi = (xi / (Lx * Lx)) / q_safe
            dq_deta = (eta_signed / (Ry * Ry)) / q_safe
            dq_dxi[core] = 0.0
            dq_deta[core] = 0.0

            vx = V * (chi + eta_signed * dchi * dq_deta)
            vy = -V * eta_signed * dchi * dq_dxi

            # Approximate Frobenius norm of Db via dominant shear + stretching derivatives
            dvx_deta = V * (2.0 * dchi * dq_deta + eta_signed * d2chi * (dq_deta ** 2))
            dvx_dxi = V * eta_signed * d2chi * dq_dxi * dq_deta
            dvy_dxi = -V * eta_signed * d2chi * (dq_dxi ** 2)
            grad_norm = np.sqrt(dvx_deta ** 2 + 2.0 * (dvx_dxi ** 2) + dvy_dxi ** 2)
            return vx, vy, grad_norm

        for step in range(n_steps):
            t0 = step * dt
            vx1, vy1, g1 = eval_pancake_vel_and_grad(X_cur, Y_cur, t0)
            B2 += float(np.mean(g1)) * dt
            X_mid = (X_cur + 0.5 * dt * vx1) % 1.0
            Y_mid = (Y_cur + 0.5 * dt * vy1) % 1.0
            vx2, vy2, g2 = eval_pancake_vel_and_grad(X_mid, Y_mid, t0 + 0.5 * dt)
            X_cur = (X_cur + dt * vx2) % 1.0
            Y_cur = (Y_cur + dt * vy2) % 1.0
            S2 += g2 * dt

        S_tot = S1 + S2
        G_naive = S_tot <= Lambda
        G_star = build_G_star(S_tot, Lambda)
        Q_naive, R_naive, _ = compute_Q_hor_and_master_ratio(X_cur, Y_cur, G_naive)
        Q_star, R_star, desc = compute_Q_hor_and_master_ratio(X_cur, Y_cur, G_star)
        print(
            f"  r/rho={ratio_inv:2d} (B={B1+B2:.2f}): Naive(Q={Q_naive:5.3f}, N/Per={R_naive:6.3f}) "
            f"| Refined G_3*(Q={Q_star:5.3f}, N/Per={R_star:5.3f} [{desc}])"
        )
        assert R_star < 5.0, f"Refined Master ratio blew up: {R_star}"


def test_2_m_stage_compounding():
    print("\n=== Test 2: M-Stage Concentrated Jump-Sheet Cascade (M = 2, 4, 8, 12 at Total B = 1.0) ===")
    n = 256
    grid = (np.arange(n) + 0.5) / n
    X0, Y0 = np.meshgrid(grid, grid, indexing="ij")
    Lambda = 2.0

    for M in [2, 4, 8, 12]:
        X_cur = X0.copy()
        Y_cur = Y0.copy()
        S_tot = np.zeros_like(X0)
        B_per_stage = 1.0 / M
        rng = np.random.default_rng(700 + M)
        for m in range(M):
            # Concentrated trapezoidal comb with thin ramps (ramp = 0.06 * period) so S >> Lambda on ramps!
            freq = 2 ** (1 + (m % 3))
            phase = float(rng.uniform(0.0, 1.0))
            period = 1.0 / freq
            ramp = 0.06 * period
            jump = B_per_stage / (2.0 * freq)
            coord = Y_cur if (m % 2 == 0) else X_cur
            u = (coord + phase) % period
            s = np.zeros_like(u)
            ds = np.zeros_like(u)
            m1 = u < ramp
            m2 = (u >= ramp) & (u < 0.5 * period)
            m3 = (u >= 0.5 * period) & (u < 0.5 * period + ramp)
            s[m1] = jump * (u[m1] / ramp)
            ds[m1] = jump / ramp
            s[m2] = jump
            s[m3] = jump * (1.0 - (u[m3] - 0.5 * period) / ramp)
            ds[m3] = jump / ramp
            if m % 2 == 0:
                X_cur = (X_cur + s) % 1.0
            else:
                Y_cur = (Y_cur + s) % 1.0
            S_tot += ds

        B_actual = float(np.mean(S_tot))
        G_star = build_G_star(S_tot, Lambda)
        Q_star, R_star, desc = compute_Q_hor_and_master_ratio(X_cur, Y_cur, G_star)
        print(
            f"  M={M:2d} stages (B={B_actual:.3f}, |G_2*c|={1.0-np.mean(G_star):.3f}): "
            f"Q_hor*={Q_star:.4f}, max N_1*(D)/Per(D)={R_star:.4f} [{desc}]"
        )
        assert (1.0 - np.mean(G_star)) > 0.02, "Expected non-trivial excised bad set!"
        assert R_star < 3.0, f"M-stage compounded beyond O(1): {R_star}"


def test_3_whitney_bullet_shells():
    print("\n=== Test 3: Multiscale Whitney Bullet Cascade Across J_max Dyadic Shells Around x_1=0.5 ===")
    n = 384
    grid = (np.arange(n) + 0.5) / n
    X0, Y0 = np.meshgrid(grid, grid, indexing="ij")
    Lambda = 2.5

    for J_max in [1, 2, 3, 4]:
        X_cur = X0.copy()
        Y_cur = Y0.copy()
        S_tot = np.zeros_like(X0)
        B_tot = 0.0

        for j in range(1, J_max + 1):
            r_j = 0.12 * (0.5 ** (j - 1))  # 0.12, 0.06, 0.03, 0.015
            dX_j = 3.0 * r_j
            R_j = 0.35 * r_j
            K_j = max(1, int(round(0.25 / R_j)))
            y_centers = np.array([((k + 0.5 + 0.37 * j) % K_j) / K_j for k in range(K_j)])

            n_steps = 24
            dt = 1.0 / n_steps
            V_j = dX_j
            for step in range(n_steps):
                t_now = step * dt
                cx = 0.5 - 1.5 * r_j + V_j * t_now
                xi = (X_cur - cx + 0.5) % 1.0 - 0.5
                dy_all = (Y_cur[:, :, None] - y_centers[None, None, :] + 0.5) % 1.0 - 0.5
                idx_min = np.argmin(np.abs(dy_all), axis=2)
                eta = np.take_along_axis(dy_all, idx_min[:, :, None], axis=2)[:, :, 0]

                q = np.hypot(xi, eta) / R_j
                chi = np.zeros_like(q)
                dchi = np.zeros_like(q)
                d2chi = np.zeros_like(q)
                core = q <= 0.5
                ring = (q > 0.5) & (q < 1.0)
                chi[core] = 1.0
                s = (q[ring] - 0.5) / 0.5
                chi[ring] = (1.0 - s * s) ** 2
                dchi[ring] = -4.0 * s * (1.0 - s * s) / 0.5
                d2chi[ring] = -4.0 * (1.0 - 3.0 * s * s) / 0.25

                q_safe = np.maximum(q * R_j, 1e-12)
                vx = V_j * (chi + eta * (dchi / R_j) * (eta / q_safe))
                vy = -V_j * eta * (dchi / R_j) * (xi / q_safe)
                vx[core] = V_j
                vy[core] = 0.0

                grad_mag = np.zeros_like(q)
                grad_mag[ring] = (V_j / R_j) * (np.abs(dchi[ring]) + 0.5 * np.abs(d2chi[ring]))

                X_cur = (X_cur + dt * vx) % 1.0
                Y_cur = (Y_cur + dt * vy) % 1.0
                S_tot += grad_mag * dt
                B_tot += float(np.mean(grad_mag)) * dt

        G_star = build_G_star(S_tot, Lambda)
        Q_star, R_star, desc = compute_Q_hor_and_master_ratio(
            X_cur, Y_cur, G_star, centers_extra=[(0.5, 0.5)]
        )
        print(
            f"  J_max={J_max} shells (B={B_tot:.3f}, |G_2.5*c|={1.0-np.mean(G_star):.3f}): "
            f"Q_hor*={Q_star:.4f}, max N_1*(D)/Per(D)={R_star:.4f} [{desc}]"
        )
        assert R_star < 3.0, f"Whitney shell cascade grew unboundedly: {R_star}"


def test_4_expanding_dipole():
    print("\n=== Test 4: Self-Similar Expanding Dipole L(t) = rho * exp(M*t) (Prop. 4 Verification) ===")
    n = 320
    grid = (np.arange(n) + 0.5) / n
    X0, Y0 = np.meshgrid(grid, grid, indexing="ij")
    D_end = 0.12
    Lambda = 2.5

    for M in [1.0, 1.8, 2.6, 3.2]:
        rho = D_end * math.exp(-M)
        X_cur = X0.copy()
        Y_cur = Y0.copy()
        S_tot = np.zeros_like(X0)
        B_tot = 0.0

        n_steps = 48
        dt = 1.0 / n_steps
        for step in range(n_steps):
            t_now = (step + 0.5) * dt
            L_t = rho * math.exp(M * t_now)
            # Streamfunction psi = M * x * y * exp(-(r^2)/(2 L_t^2)) centered at (0.5, 0.5)
            # Divergenceless hyperbolic stretch expanding self-similarly with scale L(t)!
            xi = (X_cur - 0.5 + 0.5) % 1.0 - 0.5
            eta = (Y_cur - 0.5 + 0.5) % 1.0 - 0.5
            r2 = xi * xi + eta * eta
            inv_L2 = 1.0 / (L_t * L_t)
            g = np.exp(-0.5 * r2 * inv_L2)
            # vx = -d_eta psi, vy = d_xi psi for psi = -1.5 * M * xi * eta * g
            # => vx = 1.5 * M * xi * (1 - eta^2 / L_t^2) * g
            # => vy = -1.5 * M * eta * (1 - xi^2 / L_t^2) * g
            vx = 1.5 * M * xi * (1.0 - eta * eta * inv_L2) * g
            vy = -1.5 * M * eta * (1.0 - xi * xi * inv_L2) * g

            dvx_dxi = 1.5 * M * (1.0 - eta * eta * inv_L2) * (1.0 - xi * xi * inv_L2) * g
            dvx_deta = 1.5 * M * xi * (-3.0 * eta * inv_L2 + (eta ** 3) * (inv_L2 ** 2)) * g
            dvy_dxi = -1.5 * M * eta * (-3.0 * xi * inv_L2 + (xi ** 3) * (inv_L2 ** 2)) * g
            grad_mag = np.sqrt(2.0 * dvx_dxi * dvx_dxi + dvx_deta * dvx_deta + dvy_dxi * dvy_dxi)

            X_cur = (X_cur + dt * vx) % 1.0
            Y_cur = (Y_cur + dt * vy) % 1.0
            S_tot += grad_mag * dt
            B_tot += float(np.mean(grad_mag)) * dt

        G_star = build_G_star(S_tot, Lambda)
        # Measure single-row stretch ratio on center row j_mid = n // 2
        j_mid = n // 2
        good_mid = np.where(G_star[:, j_mid])[0]
        max_row_ratio = 1.0
        for idx in range(len(good_mid)):
            i1 = good_mid[idx]
            i2 = good_mid[(idx + 1) % len(good_mid)]
            gap_cells = (i2 - i1) % n
            if 1 < gap_cells < n // 2:
                w_gap = gap_cells / n
                d_gap = torus_dist((X_cur[i1, j_mid], Y_cur[i1, j_mid]), (X_cur[i2, j_mid], Y_cur[i2, j_mid]))
                max_row_ratio = max(max_row_ratio, d_gap / w_gap)

        Q_star, R_star, desc = compute_Q_hor_and_master_ratio(
            X_cur, Y_cur, G_star, centers_extra=[(0.5, 0.5), (0.5 + 0.5 * D_end, 0.5)]
        )
        print(
            f"  M={M:.1f} (B={B_tot:.4f}): 1D_row_d/w={max_row_ratio:6.2f}, "
            f"2D Q_hor*={Q_star:.5f}, max N_1*(D)/Per(D)={R_star:.4f} [{desc}]"
        )
        assert B_tot < 0.25, f"Action should stay O(D^2): {B_tot}"
        assert Q_star < 0.10 and R_star < 1.5, f"2D integrals should stay bounded: {Q_star}, {R_star}"


if __name__ == "__main__":
    test_1_pancake_bullet_aspect_ratio()
    test_2_m_stage_compounding()
    test_3_whitney_bullet_shells()
    test_4_expanding_dipole()
    print("\nALL MULTISCALE & MULTI-STAGE JORDAN ADVERSARIAL TESTS PASSED.")

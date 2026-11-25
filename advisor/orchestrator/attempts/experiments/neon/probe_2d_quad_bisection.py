"""
Adversarial 2D Stress Test of the Directional Quadratic Time-Bisection Mechanism
for Step 4 of candidate-proof.md (General 2D Smooth Velocity Fields):

For any smooth 2D velocity field v(s, x) on [0, 1] x T^2 with cost E(v) = M,
and any time interval I = [a, b] of cost m_I:
  For each unit direction e = (cos th, sin th) in S^1 (orthogonal e_perp = (-sin th, cos th)),
  decompose D_z v(s, z) in the (e, e_perp) frame into:
    - Shear component:     S_e(z) = |partial_perp v_parallel| = |e^T (D_z v) e_perp|
    - Non-shear component: N_e(z) = |partial_parallel v_parallel| + |partial_parallel v_perp| + |partial_perp v_perp|
  (Notice: for ANY 1D shear at ANY angle theta, picking e = shear direction gives N_e === 0 identically!)

Define along the time interval I = [a, b] (static/Eulerian first to check scaling of the bad-set area |B_I|
and total bisection-tree sum int_{T^2} sum_{I in S(u)} [4*Phi_I^{quad}(u) + log(1 + S_I(u))] du!):
  Phi_I^{quad}(u) := min_{e in S^1} [ N_I(e; u) * (1 + S_I(e; u)) ],
  B_I := { u in T^2 : Phi_I^{quad}(u) > 1/8 }.

Tests ALL 7 general 2D killer benchmarks on 64x64 grid:
  1. Single horizontal step shear (width delta -> 0)
  2. 45-degree step shear (width delta -> 0)
  3. Crossing H/V step shears (delta -> 0)
  4. Continuously rotating step shear at speed omega = 1 and omega = 10
  5. Short 2D compactly supported jet / dipole of length L = 0.5, 0.2, 0.08
  6. Sequential K = 8 disjoint 2D dipoles of radius r = sqrt(M/K)
  7. Mini-Box Cat (m = 4, 8, 16 rounds inside [0, 1/sqrt(m)]^2, cost M = 1)

Checks TWO decisive metrics:
  (A) Does the leaf-sum integral int_{T^2} sum_{I in S(u)} g_I(u) du stay O(M) uniformly as delta -> 0, K -> infty, m -> infty?
  (B) Does |B_I| scale super-linearly (O(m_I^{3/2}) or O(m_I^2 log(1/m_I))) on 1D/rotating/crossing shears,
      and stop in O(1) sub-levels on sequential 2D dipoles / short jets?
"""
import math
import numpy as np


def compute_dv_grid(kind, s, X, Y, param):
    """Returns (dv1_dx, dv1_dy, dv2_dx, dv2_dy) at time s in [0, 1] on (X, Y) in [0, 1)^2."""
    n = X.shape[0]
    z = np.zeros_like(X)
    if kind == "step_H":
        delta = param
        dy = np.minimum(Y, 1.0 - Y)
        # Smooth Gaussian-like bump of width delta at y = 0 and y = 0.5
        dy2 = np.minimum(np.abs(Y - 0.5), 1.0 - np.abs(Y - 0.5))
        g = (np.exp(-0.5 * (dy / delta) ** 2) + np.exp(-0.5 * (dy2 / delta) ** 2)) / (2.0 * math.sqrt(2.0 * math.pi) * delta)
        return z, g, z, z
    elif kind == "step_45":
        delta = param
        d1 = np.abs(((X - Y + 0.5) % 1.0) - 0.5) / math.sqrt(2.0)
        d2 = np.abs(((X - Y) % 1.0) - 0.5) / math.sqrt(2.0)
        g = (np.exp(-0.5 * (d1 / delta) ** 2) + np.exp(-0.5 * (d2 / delta) ** 2)) / (2.0 * math.sqrt(2.0 * math.pi) * delta)
        # Shear along e = (1/sqrt(2), 1/sqrt(2)), normal (-1/sqrt(2), 1/sqrt(2)) => Dv = g * [[-1/2, 1/2], [-1/2, 1/2]]?
        # Wait: v = f(x - y) * (1, 1)/sqrt(2) => Dv = (f'/sqrt(2)) * [[1, -1], [1, -1]], |Dv|_F = 2*|f'|/sqrt(2) = sqrt(2)|f'|
        return 0.5 * g, -0.5 * g, 0.5 * g, -0.5 * g
    elif kind == "cross_HV":
        delta = param
        dy = np.minimum(Y, 1.0 - Y)
        dx = np.minimum(X, 1.0 - X)
        gh = np.exp(-0.5 * (dy / delta) ** 2) / (math.sqrt(2.0 * math.pi) * delta)
        gv = np.exp(-0.5 * (dx / delta) ** 2) / (math.sqrt(2.0 * math.pi) * delta)
        return z, 0.5 * gh, 0.5 * gv, z
    elif kind == "rot_shear":
        omega, delta = param
        th = math.pi * omega * s
        cx, sx = math.cos(th), math.sin(th)
        # Signed distance to line through (0.5, 0.5) with normal (-sx, cx)
        u = ((X - 0.5) % 1.0); u = np.where(u > 0.5, u - 1.0, u)
        v = ((Y - 0.5) % 1.0); v = np.where(v > 0.5, v - 1.0, v)
        dn = np.abs(-sx * u + cx * v)
        g = np.exp(-0.5 * (dn / delta) ** 2) / (math.sqrt(2.0 * math.pi) * delta)
        # v = f(-sx*u + cx*v) * (cx, sx) => Dv = g * [[-cx*sx, cx*cx], [-sx*sx, cx*sx]]
        return -cx * sx * g, cx * cx * g, -sx * sx * g, cx * sx * g
    elif kind == "short_jet":
        L, delta = param
        # Truncated horizontal shear of length L centered at (0.5, 0.5), width delta
        u = ((X - 0.5) % 1.0); u = np.where(u > 0.5, u - 1.0, u)
        v = ((Y - 0.5) % 1.0); v = np.where(v > 0.5, v - 1.0, v)
        # v_1 = eta(u/L) * phi(v/delta) * bump(v/L)
        eta = np.exp(-0.5 * (u / (0.5 * L)) ** 2)
        eta_x = -(u / ((0.5 * L) ** 2)) * eta
        phi = 0.5 * (1.0 + np.tanh(v / delta)) * np.exp(-0.5 * (v / (0.5 * L)) ** 2)
        phi_y = (0.5 / delta) * (1.0 / np.cosh(v / delta) ** 2) * np.exp(-0.5 * (v / (0.5 * L)) ** 2) \
                - (v / ((0.5 * L) ** 2)) * phi
        dv1_dx = eta_x * phi
        dv1_dy = eta * phi_y
        # Add divergence-free-like return v2_dy = -dv1_dx so div = 0!
        return dv1_dx, dv1_dy, z, -dv1_dx
    elif kind == "seq_dipoles":
        K = param
        idx = min(K - 1, int(s * K))
        # Place K disjoint dipoles on a grid
        cols = int(math.ceil(math.sqrt(K)))
        ix = idx % cols
        iy = idx // cols
        cx0 = (ix + 0.5) / cols
        cy0 = (iy + 0.5) / cols
        r_d = 0.25 / math.sqrt(K)
        u = ((X - cx0) % 1.0); u = np.where(u > 0.5, u - 1.0, u)
        v = ((Y - cy0) % 1.0); v = np.where(v > 0.5, v - 1.0, v)
        rr = np.sqrt(u * u + v * v)
        g = np.exp(-0.5 * (rr / r_d) ** 2) / (2.0 * math.pi * r_d * r_d)
        # Divergence-free rotational eddy Dv ~ g * [[0, 1], [-1, 0]]
        return z, g, -g, z
    elif kind == "minibox":
        m = param
        side = 1.0 / math.sqrt(m)
        in_box = (X < side) & (Y < side)
        # Alternating H and V linear shears inside [0, side]^2 (m rounds!)
        step = int(s * 2 * m) % 2
        g = np.where(in_box, float(m), 0.0)
        if step == 0:
            return z, g, z, z
        else:
            return z, z, g, z
    raise ValueError(kind)


def box_maximal_2d(F):
    """Fast dyadic-radius 2D circular/box maximal function on periodic n x n grid using FFT convolution."""
    n = F.shape[0]
    Ff = np.fft.rfft2(F)
    M = F.copy()
    kx = np.fft.fftfreq(n) * n
    ky = np.fft.rfftfreq(n) * n
    # Exact box averages at half-widths r = 1, 2, 4, 8, 16 (and 0)
    r_list = [1, 2, 4, 8, 16]
    coords = np.arange(n)
    dist1d = np.minimum(coords, n - coords)
    D2 = dist1d[:, None] ** 2 + dist1d[None, :] ** 2
    for r in r_list:
        if r >= n // 2:
            continue
        ker = (D2 <= r * r).astype(np.float64)
        ker /= np.sum(ker)
        avg = np.fft.irfft2(Ff * np.fft.rfft2(ker), s=(n, n))
        M = np.maximum(M, avg)
    return M


def eval_bisection_tree(kind, param, M_target=1.0, n=64, max_depth=6, n_angles=12):
    gx, gy = np.meshgrid((np.arange(n) + 0.5) / n, (np.arange(n) + 0.5) / n, indexing="ij")
    n_t = 2 ** max_depth  # 64 fine time slices
    # Precompute Dv on all n_t fine slices and normalize total cost to exact M_target!
    slices = []
    tot_cost = 0.0
    for j in range(n_t):
        s = (j + 0.5) / n_t
        a, b, c, d = compute_dv_grid(kind, s, gx, gy, param)
        frob = np.sqrt(a * a + b * b + c * c + d * d)
        tot_cost += float(np.mean(frob)) / n_t
        slices.append((a, b, c, d))
    scale = M_target / max(tot_cost, 1e-12)
    slices = [(a * scale, b * scale, c * scale, d * scale) for (a, b, c, d) in slices]

    angles = np.linspace(0.0, math.pi, n_angles, endpoint=False)

    def eval_interval(j0, j1):
        # Time-integrate the 4 signed components? Wait: N_e and S_e are UNSIGNED in time!
        # For each angle e, integrate |S_e(s, z)| and |N_e(s, z)| over s in I_{j0..j1} FIRST, then take 2D maximal function!
        dt = 1.0 / n_t
        best_phi = np.full((n, n), 1e30, dtype=np.float64)
        best_S = np.zeros((n, n), dtype=np.float64)
        for th in angles:
            ct, st = math.cos(th), math.sin(th)
            # In (e, e_perp) frame: e = (ct, st), e_perp = (-st, ct)
            # d_par v_par  = e^T Dv e      = ct^2*a + ct*st*(b+c) + st^2*d
            # d_perp v_par = e^T Dv e_perp = -ct*st*a + ct^2*b - st^2*c + ct*st*d
            # d_par v_perp = e_p^T Dv e    = -ct*st*a - st^2*b + ct^2*c + ct*st*d
            # d_perp v_perp= e_p^T Dv e_p  = st^2*a - ct*st*(b+c) + ct^2*d
            S_acc = np.zeros((n, n), dtype=np.float64)
            N_acc = np.zeros((n, n), dtype=np.float64)
            for j in range(j0, j1):
                a, b, c, d = slices[j]
                dpp = ct * ct * a + ct * st * (b + c) + st * st * d
                dqp = -ct * st * a + ct * ct * b - st * st * c + ct * st * d
                dpq = -ct * st * a - st * st * b + ct * ct * c + ct * st * d
                dqq = st * st * a - ct * st * (b + c) + ct * ct * d
                S_acc += np.abs(dqp) * dt
                N_acc += (np.abs(dpp) + np.abs(dpq) + np.abs(dqq)) * dt
            S_max = box_maximal_2d(S_acc)
            N_max = box_maximal_2d(N_acc)
            phi = N_max * (1.0 + S_max)
            better = phi < best_phi
            best_phi = np.where(better, phi, best_phi)
            best_S = np.where(better, S_max, best_S)
        return best_phi, best_S

    # Run recursive dyadic time-bisection tree!
    total_charge = np.zeros((n, n), dtype=np.float64)
    level_bad_sums = [0.0] * (max_depth + 1)

    def recurse(depth, j0, j1, active_mask):
        if not np.any(active_mask):
            return
        phi, S = eval_interval(j0, j1)
        if depth == max_depth:
            # Leaf at finest depth
            charge = 4.0 * phi + np.log1p(S)
            total_charge[active_mask] += charge[active_mask]
            return
        bad = active_mask & (phi > 0.125)
        good = active_mask & (~bad)
        level_bad_sums[depth] += float(np.mean(bad))
        if np.any(good):
            charge = 4.0 * phi + np.log1p(S)
            total_charge[good] += charge[good]
        if np.any(bad):
            mid = (j0 + j1) // 2
            recurse(depth + 1, j0, mid, bad)
            recurse(depth + 1, mid, j1, bad)

    recurse(0, 0, n_t, np.ones((n, n), dtype=bool))
    return float(np.mean(total_charge)), float(np.max(total_charge)), level_bad_sums


def main():
    print("=== 2D DIRECTIONAL QUADRATIC TIME-BISECTION TEST (7 GENERAL 2D KILLER BENCHMARKS, M = 1.0, n = 64) ===")
    cases = [
        ("step_H(d=0.04)", "step_H", 0.04),
        ("step_H(d=0.01)", "step_H", 0.01),
        ("step_45(d=0.01)", "step_45", 0.01),
        ("cross_HV(d=0.04)", "cross_HV", 0.04),
        ("cross_HV(d=0.01)", "cross_HV", 0.01),
        ("rot_shear(w=1)", "rot_shear", (1.0, 0.02)),
        ("rot_shear(w=8)", "rot_shear", (8.0, 0.02)),
        ("short_jet(L=0.4)", "short_jet", (0.4, 0.015)),
        ("short_jet(L=0.15)", "short_jet", (0.15, 0.015)),
        ("seq_dipoles(K=4)", "seq_dipoles", 4),
        ("seq_dipoles(K=16)", "seq_dipoles", 16),
        ("minibox(m=4)", "minibox", 4),
        ("minibox(m=16)", "minibox", 16),
    ]
    for label, kind, param in cases:
        mean_g, max_g, bads = eval_bisection_tree(kind, param, M_target=1.0, n=64, max_depth=5, n_angles=12)
        b_str = " ".join(f"{x:.3f}" for x in bads[:6])
        print(f"  {label:18s}: mean_g={mean_g:6.3f}, max_g={max_g:6.2f} | sum|B_k|=[{b_str}]")


if __name__ == "__main__":
    main()

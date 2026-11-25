"""
Adversarial Probe of Exact Optimal Birkhoff Coupling tau* Step-by-Step Seam Tension V_k(tau*)
& Discrete Moving-Tube Maximal Function M_tube Weak-L^1 on T_n^2 (n = 8, 12, 16, 20):
  1. For diverse unit-cost (M = 1, K = n/2) and M = 2 strip-shift sequences sigma_K on T_n^2
     (step, alt, tent_HV, sweepHV, minibox_cat, random), computes the EXACT optimal Birkhoff
     permutation tau* = argmax_tau (1/n^2) sum_u log^+(d(sigma(u), sigma(tau(u))) / d(u, tau(u)))
     via exact Hungarian / linear_sum_assignment.
  2. Traces tau_k = sigma_k o tau* o sigma_k^{-1} step by step (k = 1..K), measuring:
       - exact K(sigma) = sum_k Delta_k (signed telescoping sum),
       - unsigned positive sum sum_k (Delta_k)_+,
       - mean & max step seam tension V_k(tau*) = (1/n) sum_{a cut by s_k} 1 / d(a, tau_{k-1}(a))!
     Tests whether ANY unit-cost flow can achieve mean_k V_k(tau*) >> 1 on its optimal coupling tau*!
  3. Also tests whether the discrete trajectory-tube maximal function M_tube(u) satisfies
     uniform weak-L^1 sup_lam lam * P(M_tube > lam) <= C * M across all test flows!
"""
import math
import numpy as np
from scipy.optimize import linear_sum_assignment


def apply_single_move(n, X, Y, move):
    axis, start, width, sgn = move
    if axis == 0:
        in_b = ((Y - start) % n) < width
        return np.where(in_b, (X + sgn) % n, X), Y, in_b
    else:
        in_b = ((X - start) % n) < width
        return X, np.where(in_b, (Y + sgn) % n, Y), in_b


def torus_dist_mat(n, X, Y):
    dx = np.abs(X[:, None] - X[None, :])
    dx = np.minimum(dx, n - dx)
    dy = np.abs(Y[:, None] - Y[None, :])
    dy = np.minimum(dy, n - dy)
    return np.sqrt(dx * dx + dy * dy)


def make_flows(n, K):
    flows = {}
    # 1. Stationary step shear of width n/2
    flows["step"] = [(0, 0, n // 2, 1) for _ in range(K)]
    # 2. Alternating H/V step shear
    flows["alt"] = [(k % 2, 0, n // 2, 1) for k in range(K)]
    # 3. Sweeping H/V (moving boundary at speed 1)
    flows["sweepHV"] = [(k % 2, (k // 2) % n, n // 2, 1) for k in range(K)]
    # 4. Tent H then Tent V
    kh = K // 2
    kv = K - kh
    flows["tent_HV"] = (
        [(0, j % n, max(1, n - 2 * j), 1) for j in range(kh)]
        + [(1, j % n, max(1, n - 2 * j), 1) for j in range(kv)]
    )
    # 5. Oscillating step shear (zero net map? no, +1, -1 with 1-step offset)
    flows["osc_alt"] = [(0, 0, n // 2, 1 if (k % 2 == 0) else -1) for k in range(K)]
    # 6. Mini-box Cat inside [0, w)^2
    w = max(3, n // 3)
    mb = []
    while len(mb) < K:
        for j in range(1, w):
            if len(mb) < K:
                mb.append((0, j, w - j, 1))
        for j in range(1, w):
            if len(mb) < K:
                mb.append((1, j, w - j, 1))
    flows["minibox"] = mb[:K]
    return flows


def analyze_flow(n, moves):
    N = n * n
    X0, Y0 = np.meshgrid(np.arange(n, dtype=np.int32), np.arange(n, dtype=np.int32), indexing="ij")
    x0 = X0.ravel()
    y0 = Y0.ravel()
    # Record full trajectory states
    xs = [x0.copy()]
    ys = [y0.copy()]
    in_bs = []
    X, Y = x0.copy(), y0.copy()
    for mv in moves:
        X, Y, in_b = apply_single_move(n, X, Y, mv)
        xs.append(X.copy())
        ys.append(Y.copy())
        in_bs.append(in_b)

    # Exact optimal Birkhoff permutation tau* for K(sigma)
    D0 = torus_dist_mat(n, x0, y0)
    D1 = torus_dist_mat(n, xs[-1], ys[-1])
    with np.errstate(divide="ignore", invalid="ignore"):
        C = np.where(D0 > 0, np.maximum(0.0, np.log(D1 / np.maximum(D0, 1e-12))), 0.0)
    row_ind, col_ind = linear_sum_assignment(-C)
    K_opt = float(np.mean(C[row_ind, col_ind]))
    tau = col_ind  # tau(u) = col_ind[u]

    # Trace signed increments, positive-part increments, and seam tension V_k(tau*) along k=1..K
    deltas = []
    v_tens = []
    prev_logd = np.where(D0[np.arange(N), tau] > 0, np.log(np.maximum(D0[np.arange(N), tau], 1e-12)), 0.0)
    for k, mv in enumerate(moves):
        xk, yk = xs[k], ys[k]
        in_b = in_bs[k]
        # Pair distances before move k:
        dx = np.abs(xk - xk[tau]); dx = np.minimum(dx, n - dx)
        dy = np.abs(yk - yk[tau]); dy = np.minimum(dy, n - dy)
        dk = np.sqrt(dx * dx + dy * dy)
        # Straddling pairs: exactly one of u, tau(u) is in band!
        cut = in_b ^ in_b[tau]
        # Note: sum_{u cut} 1/d_k(u) divided by 2*n (since each unordered pair counted twice, seam length = 2*n!)
        vk = float(np.sum(1.0 / np.maximum(dk[cut], 1.0))) / (2.0 * n) if np.any(cut) else 0.0
        v_tens.append(vk)

        # Pair distances after move k:
        xk1, yk1 = xs[k + 1], ys[k + 1]
        dx1 = np.abs(xk1 - xk1[tau]); dx1 = np.minimum(dx1, n - dx1)
        dy1 = np.abs(yk1 - yk1[tau]); dy1 = np.minimum(dy1, n - dy1)
        dk1 = np.sqrt(dx1 * dx1 + dy1 * dy1)
        logd1 = np.where(dk1 > 0, np.log(np.maximum(dk1, 1e-12)), 0.0)
        deltas.append(float(np.mean(logd1 - prev_logd)))
        prev_logd = logd1

    # Also compute discrete trajectory-tube maximal function M_tube(u) for unit-cost moves!
    # At step k, |Db_k| puts mass 1/n along the 2 boundary lines of length n (each grid cell on boundary gets 1/n?
    # Wait: total gradient mass per move is 2*n * (1/n) = 2 in continuum units, or 2*n in grid units!
    # On grid of spacing 1/n, area of B_r is pi*r^2, mass of 1 boundary cell is 1/n^2 * n = 1/n (Wait:
    # continuum cost of 1 shift of disp 1/n along length 1 is 2*(1/n); each boundary pixel (1/n x 1/n) carries
    # gradient mass 1/n^2! Let's normalize so total space-time mass of K = n/2 moves is 1.0: each boundary pixel
    # at each step carries mass 1 / (2*n*K) = 1 / n^2!).
    # Compute M_tube(u) = max_{r in 1..n//2} (n^2 / (pi * r^2)) * sum_{k=0}^{K-1} mass_in_ball(Z_k(u), r)
    # where total space-time mass is M = 2*K/n.
    # For each move k, mark boundary pixels (cells adjacent to seam):
    radii = [1, 2, 3, 4, 6, 8]
    radii = [r for r in radii if r <= n // 2]
    tube_sums = np.zeros((len(radii), N))
    for k, mv in enumerate(moves):
        axis, start, width, _ = mv
        # Boundary coordinates along the cut axis: start and (start + width) % n
        b1 = start % n
        b2 = (start + width) % n
        coord = ys[k] if axis == 0 else xs[k]  # distance to boundary lines!
        d1 = np.minimum(np.abs(coord - b1), n - np.abs(coord - b1))
        d2 = np.minimum(np.abs(coord - b2), n - np.abs(coord - b2))
        for ri, r in enumerate(radii):
            # Length of line segment inside disk of radius r at perpendicular distance d is 2*sqrt(r^2 - d^2)_+
            # Each pixel on line has mass 1/n^2 (so continuum cost of 2 seams = 2/n per step, total = 2K/n = M!)
            l1 = np.where(d1 <= r, 2.0 * np.sqrt(np.maximum(0.0, r * r - d1 * d1)) + 1.0, 0.0)
            l2 = np.where(d2 <= r, 2.0 * np.sqrt(np.maximum(0.0, r * r - d2 * d2)) + 1.0, 0.0)
            tube_sums[ri] += (l1 + l2) / (n * n)
    M_tube = np.zeros(N)
    for ri, r in enumerate(radii):
        # Divide by continuum area pi * (r/n)^2 = pi * r^2 / n^2
        M_tube = np.maximum(M_tube, tube_sums[ri] / (math.pi * (r / n) ** 2))
    # Exact weak-L^1 norm sup_{lam} lam * P(M_tube >= lam)
    sorted_m = np.sort(M_tube)[::-1]
    ranks = np.arange(1, N + 1) / float(N)
    weak_l1 = float(np.max(sorted_m * ranks))

    pos_sum = float(np.sum(np.maximum(0.0, deltas)))
    signed_sum = float(np.sum(deltas))
    return K_opt, signed_sum, pos_sum, float(np.mean(v_tens)), float(np.max(v_tens)), weak_l1


def run_probe():
    print("=== Exact Birkhoff tau* Step Seam-Tension V_k(tau*) & M_tube Weak-L^1 Probe (M = 1, K = n/2) ===")
    for n in [8, 12, 16, 20]:
        K = n // 2
        print(f"\n  n = {n} (K = {K}, unit cost M = 1.0):")
        for name, moves in make_flows(n, K).items():
            K_opt, s_sum, p_sum, v_mean, v_max, wl1 = analyze_flow(n, moves)
            print(f"    {name:8s}: K_opt={K_opt:.4f}, sum_pos={p_sum:.4f}, "
                  f"V_mean={v_mean:.3f}, V_max={v_max:.3f}, weakL1(M_tube)={wl1:.3f}")


if __name__ == "__main__":
    run_probe()

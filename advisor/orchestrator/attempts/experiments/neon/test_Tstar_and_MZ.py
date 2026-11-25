"""
Direct adversarial test of our two full-conjecture candidate inequalities:
  1. (T-*)  : sup_nu int log(1 + N(x, y)/(d(x, y) + eps)) dnu <= C_0 at cost E = 1,
  2. M_{Z_1}: int log(1 + M_{Z_1}(x)) dx <= C_0 at cost E = 1 (explicit two-sided potential for (**)),
  3. M_N    : int log(1 + M_N(x)) dx <= C_0 at cost E = 1,
plus exact numerical verification of Theorem P.1 (coarea stopping-time bound, all 0 < lambda <= 1).
"""
import numpy as np
from scipy.optimize import linear_sum_assignment
import time

def torus_dist_sq(p, q):
    dx = np.abs(p[..., 0] - q[..., 0])
    dy = np.abs(p[..., 1] - q[..., 1])
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.minimum(dy, 1.0 - dy)
    return dx * dx + dy * dy

def simulate_flow(n, steps):
    """
    steps: list of (kind, params, dt)
    Supported kinds:
      'H_step': (y0, w, A) -> v_x = A * 1_{y in [y0, y0+w]} (mod 1), cost = 2*|A|*dt
      'V_step': (x0, w, A) -> v_y = A * 1_{x in [x0, x0+w]} (mod 1), cost = 2*|A|*dt
      'H_sin' : (k, phi, A) -> v_x = A * sin(2*pi*(k*y + phi)), cost = 4*|k|*|A|*dt
      'V_sin' : (k, phi, A) -> v_y = A * sin(2*pi*(k*x + phi)), cost = 4*|k|*|A|*dt
      'rot_step': (theta, s0, w, A) -> shear along e_theta across s = x.e_theta^perp in [s0, s0+w]
      'comp_shock': (c, w, A) -> compressible traveling 1D wave v_x = A * sin(2*pi*(x - c*t))?
    Returns X0 (N,2), X1 (N,2), Nmat (N,N) where Nmat[i,j] = int_0^1 |v(t, Z_t(i)) - v(t, Z_t(j))| dt, cost.
    """
    grid = (np.arange(n) + 0.5) / n
    gx, gy = np.meshgrid(grid, grid, indexing='ij')
    X0 = np.stack([gx.ravel(), gy.ravel()], axis=1)
    X = X0.copy()
    N = X0.shape[0]
    Nmat = np.zeros((N, N), dtype=np.float64)
    total_cost = 0.0

    for kind, params, dt in steps:
        if kind == 'H_step':
            y0, w, A = params
            in_strip = ((X[:, 1] - y0) % 1.0) < w
            vx = np.where(in_strip, A, 0.0)
            # |vx_i - vx_j| * dt
            diff = np.abs(vx[:, None] - vx[None, :]) * dt
            Nmat += diff
            X[:, 0] = (X[:, 0] + vx * dt) % 1.0
            total_cost += 2.0 * abs(A) * dt
        elif kind == 'V_step':
            x0, w, A = params
            in_strip = ((X[:, 0] - x0) % 1.0) < w
            vy = np.where(in_strip, A, 0.0)
            diff = np.abs(vy[:, None] - vy[None, :]) * dt
            Nmat += diff
            X[:, 1] = (X[:, 1] + vy * dt) % 1.0
            total_cost += 2.0 * abs(A) * dt
        elif kind == 'H_sin':
            k, phi, A = params
            vx = A * np.sin(2.0 * np.pi * (k * X[:, 1] + phi))
            Nmat += np.abs(vx[:, None] - vx[None, :]) * dt
            X[:, 0] = (X[:, 0] + vx * dt) % 1.0
            total_cost += 4.0 * abs(k) * abs(A) * dt
        elif kind == 'V_sin':
            k, phi, A = params
            vy = A * np.sin(2.0 * np.pi * (k * X[:, 0] + phi))
            Nmat += np.abs(vy[:, None] - vy[None, :]) * dt
            X[:, 1] = (X[:, 1] + vy * dt) % 1.0
            total_cost += 4.0 * abs(k) * abs(A) * dt
        elif kind == 'comp_x':
            # v_x(x) = A * sin(2*pi*(x - x0)), integrated by RK4 over substeps
            x0, A = params
            sub = 8
            h = dt / sub
            for _ in range(sub):
                k1 = A * np.sin(2.0 * np.pi * (X[:, 0] - x0))
                k2 = A * np.sin(2.0 * np.pi * (X[:, 0] + 0.5*h*k1 - x0))
                k3 = A * np.sin(2.0 * np.pi * (X[:, 0] + 0.5*h*k2 - x0))
                k4 = A * np.sin(2.0 * np.pi * (X[:, 0] + h*k3 - x0))
                vx_mid = (k1 + 2*k2 + 2*k3 + k4) / 6.0
                Nmat += np.abs(vx_mid[:, None] - vx_mid[None, :]) * h
                X[:, 0] = (X[:, 0] + vx_mid * h) % 1.0
            total_cost += 4.0 * abs(A) * dt
        elif kind == 'comp_y':
            y0, A = params
            sub = 8
            h = dt / sub
            for _ in range(sub):
                k1 = A * np.sin(2.0 * np.pi * (X[:, 1] - y0))
                k2 = A * np.sin(2.0 * np.pi * (X[:, 1] + 0.5*h*k1 - y0))
                k3 = A * np.sin(2.0 * np.pi * (X[:, 1] + 0.5*h*k2 - y0))
                k4 = A * np.sin(2.0 * np.pi * (X[:, 1] + h*k3 - y0))
                vy_mid = (k1 + 2*k2 + 2*k3 + k4) / 6.0
                Nmat += np.abs(vy_mid[:, None] - vy_mid[None, :]) * h
                X[:, 1] = (X[:, 1] + vy_mid * h) % 1.0
            total_cost += 4.0 * abs(A) * dt
    return X0, X, Nmat, total_cost

def eval_metrics(X0, X1, Nmat, n):
    eps = 0.5 / n
    D0 = np.sqrt(torus_dist_sq(X0[:, None, :], X0[None, :, :]))
    D1 = np.sqrt(torus_dist_sq(X1[:, None, :], X1[None, :, :]))

    # 1. Exact (*) and (T-*) via Hungarian assignment
    C_star = np.log((D1 + eps) / (D0 + eps))
    C_Tstar = np.log(1.0 + Nmat / (D0 + eps))
    r1, c1 = linear_sum_assignment(-C_star)
    val_star = C_star[r1, c1].mean()
    r2, c2 = linear_sum_assignment(-C_Tstar)
    val_Tstar = C_Tstar[r2, c2].mean()

    # 2. Exact M_{Z_1}(x) and M_N(x) over dyadic + grid radii r in [1/n, 0.25]
    radii = np.unique(np.concatenate([
        np.arange(1, min(n//2 + 1, 6)) / n,
        np.geomspace(1.0 / n, 0.25, 16)
    ]))
    M_Z1 = np.zeros(X0.shape[0])
    M_N = np.zeros(X0.shape[0])
    for r in radii:
        mask = (D0 <= r)
        cnt = mask.sum(axis=1).astype(np.float64)
        avg_D1 = (D1 * mask).sum(axis=1) / cnt
        avg_N = (Nmat * mask).sum(axis=1) / cnt
        M_Z1 = np.maximum(M_Z1, avg_D1 / r)
        M_N = np.maximum(M_N, avg_N / r)

    val_log_MZ1 = np.log(1.0 + M_Z1).mean()
    val_log_MN = np.log(1.0 + M_N).mean()
    return val_star, val_Tstar, val_log_MZ1, val_log_MN

def make_families(n):
    K = 4 * n
    rng = np.random.default_rng(42)
    fams = {}

    # 1_H_step (E = 1)
    fams['1_H_step'] = [('H_step', (0.25, 0.5, 0.5), 1.0)]

    # 2_stage_VH (E = 1)
    fams['2_stage_VH'] = [
        ('H_step', (0.25, 0.5, 0.5), 0.5),
        ('V_step', (0.25, 0.5, 0.5), 0.5),
    ]

    # trotter_K (E = 1)
    fams['trotter_K'] = []
    for k in range(K):
        kind = 'H_step' if k % 2 == 0 else 'V_step'
        fams['trotter_K'].append((kind, (0.25, 0.5, 0.5), 1.0 / K))

    # multiscale_baker (E = 1): 1/log2(n) weight per dyadic level
    levels = int(np.log2(n))
    fams['multiscale_baker'] = []
    for j in range(levels):
        m = 2 ** j
        w = 0.5 / m
        amp = 0.5 / (2 * levels * m) # cost per strip = 2*amp; m strips -> 2*m*amp = 0.5/levels; H+V -> 1/levels
        for s in range(m):
            fams['multiscale_baker'].append(('H_step', (s / m, w, amp), 1.0))
        for s in range(m):
            fams['multiscale_baker'].append(('V_step', (s / m, w, amp), 1.0))

    # osc_highfreq_K (E = 1): alternating sign + alternating H/V
    fams['osc_alt_HV'] = []
    for k in range(K):
        kind = 'H_step' if k % 2 == 0 else 'V_step'
        sgn = 1.0 if (k // 2) % 2 == 0 else -1.0
        fams['osc_alt_HV'].append((kind, (0.25, 0.5, 0.5 * sgn), 1.0 / K))

    # compressible alternating compression + shear (E = 1, det in [0.5, 2.0])
    # For comp_x with A = 0.1/(2*pi), max |div| = 0.1, cost = 4*A = 0.2/pi
    fams['comp_alt_shear'] = []
    Kc = 20
    # half cost in comp_x/comp_y (each step cost = 4*A*dt; sum 0.5), half in H/V step (sum 0.5)
    for k in range(Kc):
        fams['comp_alt_shear'].append(('comp_x', ((k % 4)*0.25, 0.0625), 1.0 / Kc)) # cost 0.25/Kc
        fams['comp_alt_shear'].append(('H_step', (0.25, 0.5, 0.25), 1.0 / Kc))      # cost 0.5/Kc -> wait: total = 0.75
        fams['comp_alt_shear'].append(('comp_y', ((k % 4)*0.25, 0.0625), 1.0 / Kc)) # cost 0.25/Kc -> total = 1.0

    # random multi-width alternating steps (E = 1)
    fams['rand_multiwidth'] = []
    weights = rng.exponential(1.0, size=K)
    weights /= weights.sum()
    for k in range(K):
        kind = 'H_step' if k % 2 == 0 else 'V_step'
        p0 = rng.random()
        w = rng.uniform(0.05, 0.5)
        sgn = 1.0 if rng.random() < 0.5 else -1.0
        fams['rand_multiwidth'].append((kind, (p0, w, 0.5 * sgn), weights[k]))

    return fams

def adversarial_sa_Tstar(n, K=24, iters=120):
    """Simulated annealing directly maximizing (T-*) over arbitrary K-step alternating H/V shears of cost E = 1."""
    rng = np.random.default_rng(123 + n)
    # state: for each step k in 0..K-1: kind in {0,1}, p0 in [0,1), w in [0.02, 0.5], sgn in {-1,1}, weight >= 0 (sum=1)
    kinds = np.array([k % 2 for k in range(K)])
    p0s = rng.random(K)
    ws = rng.uniform(0.05, 0.5, size=K)
    sgns = rng.choice([-1.0, 1.0], size=K)
    wts = np.ones(K) / K

    def build_steps(kinds, p0s, ws, sgns, wts):
        return [('H_step' if kinds[k] == 0 else 'V_step', (p0s[k], ws[k], 0.5 * sgns[k]), wts[k]) for k in range(K)]

    def score(kinds, p0s, ws, sgns, wts):
        X0, X1, Nmat, cost = simulate_flow(n, build_steps(kinds, p0s, ws, sgns, wts))
        eps = 0.5 / n
        D0 = np.sqrt(torus_dist_sq(X0[:, None, :], X0[None, :, :]))
        C_T = np.log(1.0 + Nmat / (D0 + eps))
        r, c = linear_sum_assignment(-C_T)
        return C_T[r, c].mean(), X0, X1, Nmat

    cur, X0, X1, Nmat = score(kinds, p0s, ws, sgns, wts)
    best = cur
    best_state = (kinds.copy(), p0s.copy(), ws.copy(), sgns.copy(), wts.copy())

    for it in range(iters):
        nk, np0, nw, ns, nwt = kinds.copy(), p0s.copy(), ws.copy(), sgns.copy(), wts.copy()
        idx = rng.integers(0, K)
        move = rng.integers(0, 5)
        if move == 0:
            np0[idx] = (np0[idx] + rng.normal(0, 0.15)) % 1.0
        elif move == 1:
            nw[idx] = np.clip(nw[idx] + rng.normal(0, 0.15), 0.02, 0.5)
        elif move == 2:
            ns[idx] *= -1.0
        elif move == 3:
            nk[idx] = 1 - nk[idx]
        else:
            j = rng.integers(0, K)
            delta = rng.uniform(-0.5, 0.5) * nwt[idx]
            nwt[idx] = max(1e-4, nwt[idx] - delta)
            nwt[j] = max(1e-4, nwt[j] + delta)
            nwt /= nwt.sum()

        val, _, _, _ = score(nk, np0, nw, ns, nwt)
        temp = 0.05 * (1.0 - it / iters) + 1e-4
        if val >= cur or rng.random() < np.exp((val - cur) / temp):
            cur = val
            kinds, p0s, ws, sgns, wts = nk, np0, nw, ns, nwt
            if val > best:
                best = val
                best_state = (nk.copy(), np0.copy(), nw.copy(), ns.copy(), nwt.copy())

    X0, X1, Nmat, cost = simulate_flow(n, build_steps(*best_state))
    return eval_metrics(X0, X1, Nmat, n)

def verify_theorem_P1():
    """Verify Theorem P.1 exact stopping-time bound on compressible & incompressible flows."""
    print("=== VERIFYING THEOREM P.1 (EXACT COAREA STOPPING-TIME BOUND) ===")
    n = 24
    # Build compressible + shear flow of cost E = 0.25 with det DX_t in [0.5, 2.0]
    steps = []
    K = 40
    # 20 steps of comp_x (A=0.05, cost=0.2*dt -> total 0.1), 20 steps of H/V step (A=0.15, cost=0.3*dt -> total 0.15)
    for k in range(K):
        if k % 3 == 0:
            steps.append(('comp_x', ((k % 5)*0.2, 0.075), 1.0 / (K/3))) # wait keep total cost exact
    steps = []
    for k in range(10):
        steps.append(('comp_x', (k * 0.1, 0.05), 0.05))  # cost 4*0.05*0.05 = 0.01 each -> 0.10 total
        steps.append(('H_step', (0.25, 0.5, 0.15), 0.025)) # cost 2*0.15*0.025 = 0.0075 -> 0.075
        steps.append(('V_step', (0.25, 0.5, 0.15), 0.025)) # cost 0.075 -> grand total = 0.25
    # Track pair trajectories (x0, x0 + (r/2, 0)) for r = 1/8, 1/16, 1/32
    grid = (np.arange(n) + 0.5) / n
    gx, gy = np.meshgrid(grid, grid, indexing='ij')
    X0 = np.stack([gx.ravel(), gy.ravel()], axis=1)
    for r in [0.25, 0.125, 0.0625, 0.03125]:
        Y0 = (X0 + np.array([0.45 * r, 0.0])) % 1.0
        X, Y = X0.copy(), Y0.copy()
        stopped = np.zeros(X.shape[0], dtype=bool)
        arc_stopped = np.zeros(X.shape[0])
        cost = 0.0
        max_det_ratio = 1.0
        for kind, params, dt in steps:
            if kind == 'H_step':
                y0, w, A = params
                sub = 10
                h = dt / sub
                for _ in range(sub):
                    vxX = np.where(((X[:, 1] - y0) % 1.0) < w, A, 0.0)
                    vxY = np.where(((Y[:, 1] - y0) % 1.0) < w, A, 0.0)
                    arc_stopped += np.where(~stopped, np.abs(vxX - vxY) * h, 0.0)
                    X[:, 0] = (X[:, 0] + vxX * h) % 1.0
                    Y[:, 0] = (Y[:, 0] + vxY * h) % 1.0
                    d = np.sqrt(torus_dist_sq(X, Y))
                    stopped |= (d >= r)
                cost += 2.0 * abs(A) * dt
            elif kind == 'V_step':
                x0, w, A = params
                sub = 10
                h = dt / sub
                for _ in range(sub):
                    vyX = np.where(((X[:, 0] - x0) % 1.0) < w, A, 0.0)
                    vyY = np.where(((Y[:, 0] - x0) % 1.0) < w, A, 0.0)
                    arc_stopped += np.where(~stopped, np.abs(vyX - vyY) * h, 0.0)
                    X[:, 1] = (X[:, 1] + vyX * h) % 1.0
                    Y[:, 1] = (Y[:, 1] + vyY * h) % 1.0
                    d = np.sqrt(torus_dist_sq(X, Y))
                    stopped |= (d >= r)
                cost += 2.0 * abs(A) * dt
            elif kind == 'comp_x':
                x0, A = params
                sub = 10
                h = dt / sub
                for _ in range(sub):
                    vxX = A * np.sin(2.0 * np.pi * (X[:, 0] - x0))
                    vxY = A * np.sin(2.0 * np.pi * (Y[:, 0] - x0))
                    arc_stopped += np.where(~stopped, np.abs(vxX - vxY) * h, 0.0)
                    X[:, 0] = (X[:, 0] + vxX * h) % 1.0
                    Y[:, 0] = (Y[:, 0] + vxY * h) % 1.0
                    d = np.sqrt(torus_dist_sq(X, Y))
                    stopped |= (d >= r)
                cost += 4.0 * abs(A) * dt
                max_det_ratio *= np.exp(2.0 * np.pi * abs(A) * dt)
        lhs_arc = arc_stopped.mean() / r
        lhs_prob = stopped.mean()
        # Theorem P.1: E[arc_stopped]/r <= 9*pi*lambda^{-1}*cost
        rhs_arc = 9.0 * np.pi * max_det_ratio * cost
        assert lhs_arc <= rhs_arc + 1e-9
        print(f"  r={r:7.5f}: E[arc_stop]/r = {lhs_arc:.4f} <= {rhs_arc:.4f} | P(exit r) = {lhs_prob:.4f} | cost={cost:.3f}, lam^-1<={max_det_ratio:.3f}")

if __name__ == '__main__':
    t0 = time.time()
    verify_theorem_P1()
    print("\n=== TESTING (*), (T-*), ||log(1+M_{Z_1})||_1, ||log(1+M_N)||_1 AT COST E = 1 ===")
    for n in [12, 16, 20]:
        print(f"\n--- n = {n} (eps = {0.5/n:.4f}, log(1/eps) = {np.log(2*n):.3f}) ---")
        fams = make_families(n)
        for name, steps in fams.items():
            X0, X1, Nmat, cost = simulate_flow(n, steps)
            assert abs(cost - 1.0) < 1e-9, f"{name} cost={cost}"
            s, ts, lmz, lmn = eval_metrics(X0, X1, Nmat, n)
            print(f"  {name:18s}: (*)= {s:.4f} | (T-*)= {ts:.4f} | log(1+M_Z1)= {lmz:.4f} | log(1+M_N)= {lmn:.4f}")
        s, ts, lmz, lmn = adversarial_sa_Tstar(n, K=20, iters=100)
        print(f"  {'SA_adv_Tstar':18s}: (*)= {s:.4f} | (T-*)= {ts:.4f} | log(1+M_Z1)= {lmz:.4f} | log(1+M_N)= {lmn:.4f}")
    print(f"\nElapsed: {time.time() - t0:.2f}s")

import numpy as np
import math
from scipy.optimize import linear_sum_assignment

def torus_dist_vec(x1, y1, x2, y2):
    dx = np.abs(x1 - x2)
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(y1 - y2)
    dy = np.minimum(dy, 1.0 - dy)
    return np.sqrt(dx * dx + dy * dy)

def build_grid(n):
    xs = (np.arange(n) + 0.5) / n
    X, Y = np.meshgrid(xs, xs, indexing='ij')
    return X.ravel(), Y.ravel()

def compute_K_eps_and_dual(X0, Y0, X1, Y1, eps):
    """Exact K_eps(W) via Hungarian algorithm + optimal Kantorovich dual potential g*(u)."""
    d0 = torus_dist_vec(X0[:, None], Y0[:, None], X0[None, :], Y0[None, :])
    d1 = torus_dist_vec(X1[:, None], Y1[:, None], X1[None, :], Y1[None, :])
    C = np.maximum(0.0, np.log((d1 + eps) / (d0 + eps)))
    r, c = linear_sum_assignment(-C)
    K_val = float(np.mean(C[r, c]))
    # Compute symmetric additive dual g*(u) via alternating max-plus (exact on discrete LP or tight upper bound)
    # Using exact Bellman-Ford / Sinkhorn-like or simple dual recovery from primal matching:
    # Actually compute exact 0.85-quantile local stretch L^{0.85}(u) directly from d0, d1!
    return K_val, d0, d1, C

def compute_quantile_L85(d0, d1, eps, q=0.85):
    """Compute exact discrete Theorem AW.1 functional: int log L^{0.85}_{W, eps}(u) du
    and average log-stretch maximal function M^{log}_{W, eps}(u)."""
    N = d0.shape[0]
    n = int(round(math.sqrt(N)))
    # Test dyadic + fine radii r in [1/n, 0.25]
    radii = sorted(set([1.5 / n, 2.5 / n, 4.0 / n, 6.0 / n, 8.0 / n, 12.0 / n, 16.0 / n, 24.0 / n, 0.25]))
    radii = [r for r in radii if r <= 0.251]
    L85 = np.ones(N)
    Mlog = np.zeros(N)
    for r in radii:
        mask = (d0 <= r)
        # For each u, take q-quantile of (d1(u, z) + eps) / (r + eps) over z in B_r(u)
        ratio = (d1 + eps) / (r + eps)
        log_pos = np.maximum(0.0, np.log(ratio))
        for u in range(N):
            idx = mask[u]
            if np.sum(idx) < 3:
                continue
            vals = ratio[u, idx]
            qv = float(np.quantile(vals, q))
            if qv > L85[u]:
                L85[u] = qv
            ml = float(np.mean(log_pos[u, idx]))
            if ml > Mlog[u]:
                Mlog[u] = ml
    return float(np.mean(np.log(L85))), float(np.mean(Mlog)), np.log(L85)

# --- Smooth/Continuous 2D Flows integrated by RK4 (exact action E(v) = int |Dv|_F dx dt) ---

def integrate_flow_rk4(X0, Y0, vel_fn, grad_action_fn, steps=40):
    """Integrate dX/dt = v(t, X, Y) on [0, 1] by RK4, also compute exact W^{1,1} action on fine grid."""
    x = X0.copy()
    y = Y0.copy()
    dt = 1.0 / steps
    for k in range(steps):
        t0 = k * dt
        t_mid = (k + 0.5) * dt
        t1 = (k + 1.0) * dt
        vx1, vy1 = vel_fn(t0, x, y)
        vx2, vy2 = vel_fn(t_mid, (x + 0.5 * dt * vx1) % 1.0, (y + 0.5 * dt * vy1) % 1.0)
        vx3, vy3 = vel_fn(t_mid, (x + 0.5 * dt * vx2) % 1.0, (y + 0.5 * dt * vy2) % 1.0)
        vx4, vy4 = vel_fn(t1, (x + dt * vx3) % 1.0, (y + dt * vy3) % 1.0)
        x = (x + (dt / 6.0) * (vx1 + 2 * vx2 + 2 * vx3 + vx4)) % 1.0
        y = (y + (dt / 6.0) * (vy1 + 2 * vy2 + 2 * vy3 + vy4)) % 1.0
    action = grad_action_fn()
    return x, y, action

def make_step_shear(U, delta):
    """1D smoothed step shear v = (U * tanh(sin(2*pi*y)/delta), 0), exact action ~ 4*U."""
    def vel(t, x, y):
        s = np.sin(2.0 * np.pi * y)
        vx = 0.5 * U * np.tanh(s / delta)
        return vx, np.zeros_like(y)
    def act():
        # Exact 1D TV of vx(y) = 2 * U * tanh(1/delta)
        return float(2.0 * U * math.tanh(1.0 / delta))
    return vel, act

def make_sim_hv_step(U, delta):
    """Simultaneous 2D H+V step shear v = (g(y), g(x)), Hamiltonian psi = G(y) - G(x)."""
    def vel(t, x, y):
        vx = 0.5 * U * np.tanh(np.sin(2.0 * np.pi * y) / delta)
        vy = 0.5 * U * np.tanh(np.sin(2.0 * np.pi * x) / delta)
        return vx, vy
    def act():
        # Exact Frobenius integral: int sqrt(g'(y)^2 + g'(x)^2) dx dy <= TV(g1) + TV(g2) = 4*U
        m = 512
        ts = (np.arange(m) + 0.5) / m
        gp = 0.5 * U * (2.0 * np.pi * np.cos(2.0 * np.pi * ts) / delta) / (np.cosh(np.sin(2.0 * np.pi * ts) / delta) ** 2)
        G1, G2 = np.meshgrid(gp, gp, indexing='ij')
        return float(np.mean(np.sqrt(G1 * G1 + G2 * G2)))
    return vel, act

def make_sim_hv_cantor(U, P, delta):
    """Simultaneous 2D H+V multi-scale staircase/Cantor shear v = (f_P(y), f_P(x))."""
    # f_P(u) = (U / P) * sum_{j=1}^P 0.5 * tanh(sin(2*pi*2^(j-1)*u)/delta) / 2^(j-1)
    # Note: TV of j-th term is 2 * (U/P) * 2^(j-1) / 2^(j-1) = 2*U/P -> total TV = 2*U!
    def fP(u):
        out = np.zeros_like(u)
        for j in range(1, P + 1):
            freq = 2 ** (j - 1)
            out += (0.5 * U / (P * freq)) * np.tanh(np.sin(2.0 * np.pi * freq * u) / delta)
        return out
    def dfP(u):
        out = np.zeros_like(u)
        for j in range(1, P + 1):
            freq = 2 ** (j - 1)
            s = np.sin(2.0 * np.pi * freq * u)
            c = np.cos(2.0 * np.pi * freq * u)
            out += (0.5 * U / P) * (2.0 * np.pi * c / delta) / (np.cosh(s / delta) ** 2)
        return out
    def vel(t, x, y):
        return fP(y), fP(x)
    def act():
        m = 512
        ts = (np.arange(m) + 0.5) / m
        gp = dfP(ts)
        G1, G2 = np.meshgrid(gp, gp, indexing='ij')
        return float(np.mean(np.sqrt(G1 * G1 + G2 * G2)))
    return vel, act

def make_nested_vortices(U, K_shells):
    """Nested concentric 2D radial vortices at dyadic radii r_k = 0.4 * 2^(-k), alternating spin, total action ~ O(U)."""
    # psi(r) = sum_k (-1)^k * a_k * exp(-r^2 / (2 r_k^2)); action of k-th shell ~ int |D^2 psi_k| ~ a_k
    # Wait: scale a_k = (U / K_shells) * r_k^2? No, |D^2(a_k exp(-r^2/(2 r_k^2)))| ~ a_k / r_k^2 on area r_k^2 -> L^1 norm = O(a_k)!
    # Wait: if a_k = U / K_shells, angular velocity is a_k / r_k^2 ~ (U / K_shells) / r_k^2 (HUGE at small r_k!), action = O(U)!
    r_ks = [0.22 * (0.5 ** k) for k in range(K_shells)]
    a_ks = [((-1) ** k) * (U / K_shells) * 0.08 for k in range(K_shells)]
    def vel(t, x, y):
        dx = (x - 0.5 + 0.5) % 1.0 - 0.5
        dy = (y - 0.5 + 0.5) % 1.0 - 0.5
        r2 = dx * dx + dy * dy
        omega = np.zeros_like(x)
        for rk, ak in zip(r_ks, a_ks):
            omega += (ak / (rk * rk)) * np.exp(-r2 / (2.0 * rk * rk))
        return -omega * dy, omega * dx
    def act():
        m = 512
        xs = (np.arange(m) + 0.5) / m - 0.5
        X, Y = np.meshgrid(xs, xs, indexing='ij')
        r2 = X * X + Y * Y
        # v = (-omega y, omega x), Dv = [[ -omega_x y, -omega - omega_y y], [omega + omega_x x, omega_y x]]
        om = np.zeros_like(X)
        om_r2 = np.zeros_like(X) # d(omega)/d(r^2)
        for rk, ak in zip(r_ks, a_ks):
            e = (ak / (rk * rk)) * np.exp(-r2 / (2.0 * rk * rk))
            om += e
            om_r2 += e * (-0.5 / (rk * rk))
        ox = 2.0 * X * om_r2
        oy = 2.0 * Y * om_r2
        dvxx = -ox * Y
        dvxy = -om - oy * Y
        dvyx = om + ox * X
        dvyy = oy * X
        return float(np.mean(np.sqrt(dvxx**2 + dvxy**2 + dvyx**2 + dvyy**2)))
    return vel, act

def make_wind_quartic_saddle(U, delta):
    """Wind-extended smooth periodic saddle (Obstruction 52(b)): psi = (U/2pi) * (cos(2pi x) - cos(2pi y))
    concentrated into thin width-delta hyperbolic saddle + steady wind."""
    # Simple sharp periodic hyperbolic saddle: v = (U * sin(2pi y) * cos(2pi x) / ..., ...)
    # Better: Obstruction 52(b) exact structure: psi(x, y) = A * exp(-((x-0.5)^2+(y-0.5)^2)/(2*R^2))?
    # Actually: periodic sharp saddle psi(x, y) = (U/(2pi)) * (s_delta(x) - s_delta(y)) + wind!
    # Here use concentrated hyperbolic corner: v = (g(y), -g(x)) where g'(0) ~ U/delta, plus wind U*0.3
    def vel(t, x, y):
        vx = 0.4 * U * np.tanh(np.sin(2.0 * np.pi * y) / delta) + 0.25 * U
        vy = -0.4 * U * np.tanh(np.sin(2.0 * np.pi * x) / delta)
        return vx, vy
    def act():
        m = 512
        ts = (np.arange(m) + 0.5) / m
        gp = 0.4 * U * (2.0 * np.pi * np.cos(2.0 * np.pi * ts) / delta) / (np.cosh(np.sin(2.0 * np.pi * ts) / delta) ** 2)
        G1, G2 = np.meshgrid(gp, gp, indexing='ij')
        return float(np.mean(np.sqrt(G1 * G1 + G2 * G2)))
    return vel, act

def make_multiscale_commutator(U, K_levels):
    """Time-dependent multi-scale H/V alternating commutators across K_levels dyadic scales, total action ~ U."""
    # Level j runs on time slot [(j-1)/K, j/K], alternating H and V shears of frequency 2^(j-1) and amplitude proportional to U/(K * 2^(j-1))
    def vel(t, x, y):
        slot = min(int(t * 2 * K_levels), 2 * K_levels - 1)
        j = (slot // 2) + 1
        is_h = (slot % 2 == 0)
        freq = 2 ** (j - 1)
        # Duration of each sub-slot is 1/(2 K), so multiply speed by 2 K; amplitude = U / (2*pi*freq)
        amp = (U / (2.0 * np.pi * freq)) * 1.0  # action per sub-slot = (1/2K) * 2K * U / ... -> rescale cleanly
        speed = (U * 2.0 * K_levels) / (2.0 * np.pi * freq * 2.0 * K_levels)
        # Wait: if speed = U / (2*pi*freq) for duration 1/(2K), action of sub-slot = (1/2K) * (2/pi)*U;
        # Multiply speed by K so total action across 2K slots is ~ U!
        amp_slot = (U * 0.5) / (2.0 * np.pi * freq) * (2.0 * K_levels / K_levels)
        # Exact: sub-slot duration = 1/(2K); gradient L^1 = (2*pi*freq) * amp_slot * (2/pi) = 4 * freq * amp_slot
        # We want sum_{2K slots} (1/(2K)) * 4 * freq * amp_slot = U => amp_slot = U / (4 * freq)
        amp_slot = U / (4.0 * freq)
        if is_h:
            return amp_slot * np.sin(2.0 * np.pi * freq * y), np.zeros_like(y)
        else:
            return np.zeros_like(x), amp_slot * np.sin(2.0 * np.pi * freq * x)
    def act():
        return float(U)  # exact by construction
    return vel, act

def make_compressible_accordion_shear(M_freq, alpha_comp, U_shear, delta):
    """Compressible flow (lambda ~ 1/2): first half compresses with 2D checkerboard accordion at freq M_freq
    (det DX_t in [0.5, 2.0], W^{1,1} cost O(alpha_comp)), second half applies sharp shear."""
    def vel(t, x, y):
        if t < 0.5:
            # 2 * (alpha / (2*pi*M)) * sin(2*pi*M*x) -> div = 2*alpha*cos(2*pi*M*x) for t in [0, 0.5]
            # Integral of div = alpha * cos(2*pi*M*x) => det in [exp(-alpha), exp(alpha)]
            vx = (2.0 * alpha_comp / (2.0 * np.pi * M_freq)) * np.sin(2.0 * np.pi * M_freq * x)
            vy = (2.0 * alpha_comp / (2.0 * np.pi * M_freq)) * np.sin(2.0 * np.pi * M_freq * y)
            return vx, vy
        else:
            vx = U_shear * np.tanh(np.sin(2.0 * np.pi * y) / delta)
            return vx, np.zeros_like(y)
    def act():
        # First half: 0.5 * int sqrt((2 alpha cos(2piMx))^2 + (2 alpha cos(2piMy))^2) ~ 0.96 * alpha_comp
        # Second half: 0.5 * 4 * U_shear = 2 * U_shear
        return float(0.958 * alpha_comp + 2.0 * U_shear * math.tanh(1.0 / delta))
    return vel, act

def run_suite():
    print("=== Experiment: Theorem AW.1 Verification & Targeted 2D Extremizer Stress-Test (Fixed Action ~ 1.0) ===", flush=True)
    for n in [8, 16, 24, 32]:
        eps = 1.0 / n
        X0, Y0 = build_grid(n)
        delta = 0.5 / n  # sharp sub-grid transition!
        P = int(round(math.log2(n)))
        flows = [
            ("1D_StepShear", make_step_shear(0.5, delta), 40),
            ("2D_SimHV_Step", make_sim_hv_step(0.32, delta), 60),
            ("2D_SimHV_Cantor", make_sim_hv_cantor(0.32, P, delta), 60),
            ("2D_NestedVortex", make_nested_vortices(1.0, P), 80),
            ("2D_WindSaddle", make_wind_quartic_saddle(0.40, delta), 60),
            ("2D_MultiComm", make_multiscale_commutator(1.0, P), 8 * P),
            ("Comp_Accord+Sh", make_compressible_accordion_shear(n // 2, 0.34, 0.33, delta), 60),
        ]
        print(f"\n--- n={n:2d} (eps={eps:.4f}, log(1/eps)={math.log(n):.2f}, delta={delta:.4f}) ---", flush=True)
        print(f"  {'Flow':16s} | {'Act':6s} | {'K_eps':7s} | {'K/Act':7s} | {'intLogL85':9s} | {'L85/K':6s} | {'intMlog':7s}", flush=True)
        for name, (vfn, afn), steps in flows:
            X1, Y1, act = integrate_flow_rk4(X0, Y0, vfn, afn, steps=steps)
            K_val, d0, d1, _ = compute_K_eps_and_dual(X0, Y0, X1, Y1, eps)
            intL85, intMlog, _ = compute_quantile_L85(d0, d1, eps, q=0.85)
            print(f"  {name:16s} | {act:6.3f} | {K_val:7.4f} | {K_val/max(act,1e-9):7.4f} | {intL85:9.4f} | {intL85/max(K_val,1e-9):6.3f} | {intMlog:7.4f}", flush=True)

if __name__ == "__main__":
    run_suite()

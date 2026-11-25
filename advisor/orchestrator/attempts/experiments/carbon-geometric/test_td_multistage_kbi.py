import numpy as np
from scipy.optimize import linear_sum_assignment

def torus_dist(a, b):
    d = (a - b + 0.5) % 1.0 - 0.5
    return np.sqrt(d[..., 0]**2 + d[..., 1]**2)

def compute_kbi(pts, out_pts, eps):
    d0 = torus_dist(pts[:, None, :], pts[None, :, :]) + eps
    d1 = torus_dist(out_pts[:, None, :], out_pts[None, :, :]) + eps
    cost = np.maximum(0.0, np.log(d1 / d0))
    r_ind, c_ind = linear_sum_assignment(-cost)
    return cost[r_ind, c_ind].mean(), r_ind, c_ind

# Exact smooth divergence-free shear map:
# S^{(d)}(x) = x + V * g_w(x . d^perp) * d, where ||g_w'||_{L1(T^1)} = 1!
# Note: g_w(u) = (1/4) * tanh_step_periodic(u, w) with total variation 1 on T^1!
def smooth_sawtooth_unit_tv(u, w):
    # Periodic on [0, 1): jumps smoothly from -1/4 to +1/4 across u=0 (width w), and linearly/smoothly back from +1/4 to -1/4 across u=1/2 (width 0.2)
    # Let's make an exact smooth periodic profile g(u) and normalize by its exact numerical TV on a fine grid!
    s1 = np.tanh(((u + 0.5) % 1.0 - 0.5) / w)
    s2 = np.tanh(((u) % 1.0 - 0.5) / 0.15)
    return s1 - s2

def build_unit_tv_profile(w, n_grid=4096):
    ug = np.linspace(0, 1, n_grid, endpoint=False)
    vals = smooth_sawtooth_unit_tv(ug, w)
    tv = np.sum(np.abs(np.roll(vals, -1) - vals))
    return tv

def apply_lattice_shear(pts, p, q, shift, V, w, tv_norm):
    # Direction vector d = (p, q), perpendicular n = (-q, p) (integer vector so u = n . x is Z^2-periodic!)
    # ||D_x (V * (d/|d|) * g(n . x))||_{L1(T^2)} = V * |n| * ||g'||_{L1(T^1)} = V * sqrt(p^2+q^2) * tv_norm -> so divide by sqrt(p^2+q^2)*tv_norm for exact unit L1 norm!
    norm_pq = np.sqrt(p**2 + q**2)
    u = (-q * pts[:, 0] + p * pts[:, 1] - shift) % 1.0
    g = smooth_sawtooth_unit_tv(u, w) / (tv_norm * norm_pq)
    out = pts.copy()
    out[:, 0] = (out[:, 0] + V * (p / norm_pq) * g) % 1.0
    out[:, 1] = (out[:, 1] + V * (q / norm_pq) * g) % 1.0
    return out

# Also localized 2D vortex / dipole kicks of exact L^1 W^{1,1} cost V_k!
def apply_vortex_array(pts, centers, r0, V_budget):
    # Each vortex at c_j of radius r0 rotates by angle alpha_j: H_j(u) = alpha_j * r0^2 * exp(-|u|^2 / r0^2)
    # ||D^2 H_j||_{L1} = C_gauss * |alpha_j| * r0^2? Wait: D^2(r0^2 exp(-|u|^2/r0^2)) = (D^2 exp)(u/r0), integral over R^2 is r0^2 * C_0!
    # Wait: velocity is |nabla H_j| ~ |alpha_j| * r0, so in time 1 displacement is |alpha_j| * r0, and L1(Dv) = C_0 * N_vort * |alpha| * r0^2!
    # Compute C_0 numerically once:
    # For phi(w) = exp(-|w|^2), phi_x = -2x phi, phi_xx = (4x^2-2)phi, phi_xy = 4xy phi, phi_yy = (4y^2-2)phi
    # int_{R^2} sqrt(phi_xx^2 + 2 phi_xy^2 + phi_yy^2) dw: in polar, radial 2nd deriv is (4r^2-2)e^{-r^2}, tangential is -2e^{-r^2}, Frob = 2 e^{-r^2} sqrt((2r^2-1)^2 + 1)
    # Integrate 2*pi*r dr from 0 to inf:
    rs = np.linspace(0, 6, 2000)
    C_0 = np.trapz(2 * np.pi * rs * 2 * np.exp(-rs**2) * np.sqrt((2*rs**2 - 1)**2 + 1), rs)
    N_v = len(centers)
    alpha = V_budget / (C_0 * N_v * (r0**2))
    # Integrate 8 substeps
    cur = pts.copy()
    dt = 1.0 / 8
    for _ in range(8):
        vx = np.zeros(len(cur))
        vy = np.zeros(len(cur))
        for (cx, cy, sgn) in centers:
            dx = (cur[:, 0] - cx + 0.5) % 1.0 - 0.5
            dy = (cur[:, 1] - cy + 0.5) % 1.0 - 0.5
            r2 = (dx**2 + dy**2) / (r0**2)
            mask = r2 < 12.0
            if np.any(mask):
                fac = 2.0 * sgn * alpha * np.exp(-r2[mask])
                # v = nabla^perp H = (-H_y, H_x) = (2 alpha dy e^{-r2}, -2 alpha dx e^{-r2})
                vx[mask] += fac * dy[mask]
                vy[mask] -= fac * dx[mask]
        cur[:, 0] = (cur[:, 0] + dt * vx) % 1.0
        cur[:, 1] = (cur[:, 1] + dt * vy) % 1.0
    return cur

if __name__ == "__main__":
    rng = np.random.default_rng(2026)
    for eps in [1/32, 1/64, 1/128, 1/256]:
        w = eps
        tv_norm = build_unit_tv_profile(w)
        m_side = 22
        gx, gy = np.meshgrid((np.arange(m_side) + 0.5) / m_side, (np.arange(m_side) + 0.5) / m_side, indexing='ij')
        pts = (np.stack([gx.ravel(), gy.ravel()], axis=-1) + (rng.random((m_side*m_side, 2)) - 0.5) / m_side) % 1.0

        # Protocol 1: K = int(1/eps) ultra-fine alternating (1,0) and (0,1) shears of budget 1/K each (TOTAL BUDGET = 1.0)!
        K = min(256, int(1.0 / eps))
        cur1 = pts.copy()
        for k in range(K):
            if k % 2 == 0:
                cur1 = apply_lattice_shear(cur1, 0, 1, (k * 0.6180339887) % 1.0, 1.0 / K, w, tv_norm)
            else:
                cur1 = apply_lattice_shear(cur1, 1, 0, (k * 0.4142135623) % 1.0, 1.0 / K, w, tv_norm)
        kbi1, _, _ = compute_kbi(pts, cur1, eps)

        # Protocol 2: K = int(1/eps) alternating shears AT FIXED ORIGIN shift=0 (trying to repeatedly harvest x_1=0 and x_2=0)!
        cur2 = pts.copy()
        for k in range(K):
            if k % 2 == 0:
                cur2 = apply_lattice_shear(cur2, 0, 1, 0.0, 1.0 / K, w, tv_norm)
            else:
                cur2 = apply_lattice_shear(cur2, 1, 0, 0.0, 1.0 / K, w, tv_norm)
        kbi2, _, _ = compute_kbi(pts, cur2, eps)

        # Protocol 3: Greedy adaptive stage-by-stage maximization of K_bi over K=20 stages (total budget = 1.0, V_k = 0.05)!
        K_adapt = 20
        cur3 = pts.copy()
        dirs = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2)]
        for k in range(K_adapt):
            best_step_pts = None
            best_val = -1.0
            for _ in range(12):
                p, q = dirs[rng.integers(len(dirs))]
                sh = rng.random()
                cand = apply_lattice_shear(cur3, p, q, sh, 1.0 / K_adapt, w, tv_norm)
                val, _, _ = compute_kbi(pts, cand, eps)
                if val > best_val:
                    best_val = val
                    best_step_pts = cand
            # Also try vortex array step
            r0 = np.exp(rng.uniform(np.log(2*eps), np.log(0.15)))
            n_v = max(1, int(0.2 / (r0**2)))
            centers = [(rng.random(), rng.random(), rng.choice([-1.0, 1.0])) for _ in range(min(n_v, 30))]
            cand_v = apply_vortex_array(cur3, centers, r0, 1.0 / K_adapt)
            val_v, _, _ = compute_kbi(pts, cand_v, eps)
            if val_v > best_val:
                best_val = val_v
                best_step_pts = cand_v
            cur3 = best_step_pts
        kbi3, _, _ = compute_kbi(pts, cur3, eps)

        print(f"eps={eps:.5f} (log(1/eps)={np.log(1/eps):.2f}, K={K}): K_bi_quasi={kbi1:.4f}, K_bi_origin={kbi2:.4f}, K_bi_greedy20={kbi3:.4f}")

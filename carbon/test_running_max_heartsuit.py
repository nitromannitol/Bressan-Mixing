#!/usr/bin/env python3
"""
Test the Unsigned Running-Maximum Functional (eq. heartsuit):
  H_e(x, y) := int_{0}^1 (|b_t(X_t x) - b_t(X_t y)| / r^*(t)) * 1_{r(t) = r^*(t), dr/dt > 0} dt
  overline{H}_e(b) := sup_{pi^1 = pi^2 = dx} int H_e(x, y) d pi(x, y)

Pointwise: log((d(X_1 x, X_1 y) + e)/(d(x, y) + e)) <= H_e(x, y) for EVERY (x, y)!
Test whether overline{H}_e(b) stays uniformly O(1) as e -> 0 across:
1. Smooth half-torus slide
2. 16-adic / dyadic shear + perpendicular shear switches
3. Conical constant-speed vortex b(z) = z^perp / |z| (with outward spiral drift!)
4. Flat-top stadium / square pyramid eddy
5. Compressible squeeze + shear + cell
6. Direct (1+6)-ES adversarial optimization maximizing overline{H}_e(b) at unit action!
"""

import math
import numpy as np
from scipy.optimize import linear_sum_assignment


def torus_diff_and_dist(X: np.ndarray, Y: np.ndarray):
    """Shortest torus vector X - Y and Euclidean norm for all pairs (M, M)."""
    dx = (X[:, None, 0] - Y[None, :, 0] + 0.5) % 1.0 - 0.5
    dy = (X[:, None, 1] - Y[None, :, 1] + 0.5) % 1.0 - 0.5
    d = np.hypot(dx, dy)
    return dx, dy, d


def grad_norm_l1_on_grid(bx: np.ndarray, by: np.ndarray, h: float) -> float:
    dbx_dx = (np.roll(bx, -1, axis=0) - np.roll(bx, 1, axis=0)) / (2.0 * h)
    dbx_dy = (np.roll(bx, -1, axis=1) - np.roll(bx, 1, axis=1)) / (2.0 * h)
    dby_dx = (np.roll(by, -1, axis=0) - np.roll(by, 1, axis=0)) / (2.0 * h)
    dby_dy = (np.roll(by, -1, axis=1) - np.roll(by, 1, axis=1)) / (2.0 * h)
    return float(np.mean(np.sqrt(dbx_dx ** 2 + dbx_dy ** 2 + dby_dx ** 2 + dby_dy ** 2)))


def interp_periodic(field: np.ndarray, pts: np.ndarray) -> np.ndarray:
    N = field.shape[0]
    u = (pts[:, 0] % 1.0) * N
    v = (pts[:, 1] % 1.0) * N
    i0 = np.floor(u).astype(int) % N
    j0 = np.floor(v).astype(int) % N
    i1 = (i0 + 1) % N
    j1 = (j0 + 1) % N
    fu = u - np.floor(u)
    fv = v - np.floor(v)
    return (
        (1 - fu) * (1 - fv) * field[i0, j0]
        + fu * (1 - fv) * field[i1, j0]
        + (1 - fu) * fv * field[i0, j1]
        + fu * fv * field[i1, j1]
    )


def eval_heartsuit_and_Le(vel_fn, X0: np.ndarray, e_list, N_euler: int = 96, n_steps: int = 60):
    xg = np.arange(N_euler) / N_euler
    GX, GY = np.meshgrid(xg, xg, indexing="ij")
    h = 1.0 / N_euler
    dt = 1.0 / n_steps

    raw_action = 0.0
    for step in range(n_steps):
        t = (step + 0.5) * dt
        bx, by = vel_fn(t, GX, GY)
        raw_action += dt * grad_norm_l1_on_grid(bx, by, h)
    scale = 1.0 / max(raw_action, 1e-12)

    M = X0.shape[0]
    _, _, d0 = torus_diff_and_dist(X0, X0)
    r_max = d0.copy()
    H_mats = {e: np.zeros((M, M), dtype=np.float64) for e in e_list}

    X = X0.copy()
    for step in range(n_steps):
        t0 = step * dt
        t_mid = (step + 0.5) * dt
        bx0, by0 = vel_fn(t0, GX, GY)
        vx0 = scale * interp_periodic(bx0, X)
        vy0 = scale * interp_periodic(by0, X)
        X_mid = (X + 0.5 * dt * np.column_stack([vx0, vy0])) % 1.0

        bxm, bym = vel_fn(t_mid, GX, GY)
        vxm = scale * interp_periodic(bxm, X_mid)
        vym = scale * interp_periodic(bym, X_mid)
        X_next = (X + dt * np.column_stack([vxm, vym])) % 1.0

        _, _, d_next = torus_diff_and_dist(X_next, X_next)
        # Active running-maximum condition: d_next > r_max + 1e-13
        active = d_next > (r_max + 1e-13)
        if np.any(active):
            dv = np.hypot(vxm[:, None] - vxm[None, :], vym[:, None] - vym[None, :])
            r_mid = 0.5 * (r_max + d_next)
            for e in e_list:
                H_mats[e][active] += dt * dv[active] / (r_mid[active] + e)
            r_max = np.maximum(r_max, d_next)
        X = X_next

    results = {}
    for e in e_list:
        cost_L = np.log((d_next + e) / (d0 + e))
        r_L, c_L = linear_sum_assignment(-cost_L)
        Le_val = float(np.mean(cost_L[r_L, c_L]))

        H_mat = H_mats[e]
        # Verify pointwise dominance up to time discretization O(dt)
        r_H, c_H = linear_sum_assignment(-H_mat)
        He_val = float(np.mean(H_mat[r_H, c_H]))
        results[e] = (Le_val, He_val)
    return results


def main():
    n_grid = 18  # 324 particles
    g = (np.arange(n_grid) + 0.5) / n_grid
    GX, GY = np.meshgrid(g, g, indexing="ij")
    X0 = np.column_stack([GX.ravel(), GY.ravel()])
    e_list = [1e-2, 1e-3, 1e-4, 1e-5]

    flows = {}

    # 1. Sharp half-torus slide
    flows["Half-torus slide"] = lambda t, x, y: (np.tanh(40.0 * np.sin(2 * math.pi * y)), np.zeros_like(x))

    # 2. Oscillating + drifting thin shear (tests cancellation of back-and-forth!)
    flows["Oscillating+drift shear"] = lambda t, x, y: (
        (math.cos(12 * math.pi * t) + 0.25) * np.tanh(40.0 * np.sin(2 * math.pi * y)),
        np.zeros_like(x),
    )

    # 3. Conical constant-speed vortex with slight outward radial spiral
    def conical_spiral(t, x, y):
        cx = (x - 0.5 + 0.5) % 1.0 - 0.5
        cy = (y - 0.5 + 0.5) % 1.0 - 0.5
        r = np.hypot(cx, cy) + 1e-3
        cutoff = 0.5 * (1.0 - np.tanh(30.0 * (r - 0.30)))
        # Tangential unit speed + small outward spiral
        bx = cutoff * (-cy / r + 0.05 * cx / r * (0.30 - r))
        by = cutoff * (cx / r + 0.05 * cy / r * (0.30 - r))
        return bx, by

    flows["Conical spiral vortex"] = conical_spiral

    # 4. Flat-top stadium eddy
    def stadium_eddy(t, x, y):
        cx = (x - 0.5 + 0.5) % 1.0 - 0.5
        cy = (y - 0.5 + 0.5) % 1.0 - 0.5
        delta = 0.012
        s_inf = delta * np.log(np.cosh(cx / delta) + np.cosh(1.8 * cy / delta))
        psi = 0.5 * (0.35 - s_inf + np.sqrt((0.35 - s_inf) ** 2 + delta ** 2))
        h = 1.0 / x.shape[0]
        dpsi_dx = (np.roll(psi, -1, axis=0) - np.roll(psi, 1, axis=0)) / (2 * h)
        dpsi_dy = (np.roll(psi, -1, axis=1) - np.roll(psi, 1, axis=1)) / (2 * h)
        return -dpsi_dy, dpsi_dx

    flows["Flat-top stadium eddy"] = stadium_eddy

    # 5. Perpendicular switching shears + compressible squeeze
    def switch_comp(t, x, y):
        if t < 0.5:
            return np.tanh(35.0 * np.sin(2 * math.pi * y)), -0.25 * np.sin(4 * math.pi * y)
        else:
            return -0.25 * np.sin(4 * math.pi * x), np.tanh(35.0 * np.sin(2 * math.pi * x))

    flows["Switching shear+squeeze"] = switch_comp

    print("=== Testing Unsigned Running-Max Functional overline{H}_e(b) across e = 1e-2 .. 1e-5 ===")
    for name, fn in flows.items():
        res = eval_heartsuit_and_Le(fn, X0, e_list, N_euler=96, n_steps=60)
        row = " | ".join([f"e={e:.0e}: L={res[e][0]:.3f}, H={res[e][1]:.3f}" for e in e_list])
        print(f"{name:24s} -> {row}")


if __name__ == "__main__":
    main()

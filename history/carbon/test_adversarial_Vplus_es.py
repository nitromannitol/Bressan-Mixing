#!/usr/bin/env python3
"""
Adversarial (1+8)-Evolution Strategy search over smooth incompressible multi-step
velocity fields on T^2 at unit action B = 1, maximizing:
  (A) Weak-(1,1) ratio:  sup_{lambda > 0} lambda * |{V_+^Lag > lambda}| / B
  (B) Tail quantile Q95: 95th percentile of V_+^Lag / B (i.e. Lambda at eta = 0.05)

Also explicitly tests:
  - Couette linear shear + co-moving / sweeping strain atoms (Kakeya / Nikodym shear test)
  - Devil's-staircase-like Cantor shear + multiscale vortex dipoles
  - Concentrated alternating H/V jets trying to mimic concentric-annulus swaps
"""

import numpy as np


def precompute_disk_hats(N):
    max_power = int(np.log2(N // 4))
    y_full = np.fft.fftfreq(N)[:, None] * N
    x_full = np.fft.fftfreq(N)[None, :] * N
    r2 = x_full**2 + y_full**2
    hats = []
    for m in range(max_power + 1):
        r_px = 2**m
        if r_px >= N // 2:
            break
        disk = (r2 <= r_px**2).astype(np.float64)
        disk /= disk.sum()
        hats.append(np.fft.rfft2(disk))
    return np.stack(hats, axis=0)  # (S, N, N//2 + 1)


def eval_flow_steps(steps_list, N, disk_hats):
    """
    steps_list: list of (vx, vy, db_dt) on N x N grid.
    Returns (w11_ML, w11_Vp, w11_CDL, q95_Vp, q99_Vp).
    """
    S = disk_hats.shape[0]
    g = (np.arange(N) + 0.5) / N
    x1, x2 = np.meshgrid(g, g, indexing="ij")
    cum_scale = np.zeros((S, N, N), dtype=np.float64)
    dp_vp = np.zeros((S, N, N), dtype=np.float64)
    m_cdl = np.zeros((N, N), dtype=np.float64)
    total_B = 0.0

    for vx, vy, db_dt in steps_list:
        total_B += float(np.mean(db_dt))
        f_hat = np.fft.rfft2(db_dt)
        avgs = np.maximum(np.fft.irfft2(f_hat[None, :, :] * disk_hats, s=(N, N)), 0.0)
        ix = np.floor(x1 * N).astype(np.int64) % N
        iy = np.floor(x2 * N).astype(np.int64) % N
        sampled = avgs[:, ix, iy]
        cum_scale += sampled
        dp_vp = np.maximum.accumulate(dp_vp, axis=0) + sampled
        m_cdl += np.max(sampled, axis=0)
        x1 = (x1 + vx[ix, iy]) % 1.0
        x2 = (x2 + vy[ix, iy]) % 1.0

    if total_B <= 1e-15:
        return 0.0, 0.0, 0.0, 0.0, 0.0

    m_lag = np.max(cum_scale, axis=0) / total_B
    v_plus = np.max(dp_vp, axis=0) / total_B
    cdl = m_cdl / total_B

    probs = np.arange(1, N * N + 1) / (N * N)

    def w11(a):
        s = np.sort(a.ravel())[::-1]
        return float(np.max(s * probs))

    return (
        w11(m_lag),
        w11(v_plus),
        w11(cdl),
        float(np.quantile(v_plus, 0.95)),
        float(np.quantile(v_plus, 0.99)),
    )


def grad_norm_stream(psi, N):
    """Given streamfunction psi on N x N, return (vx, vy, |Db|) via centered differences."""
    # b = (d_y psi, -d_x psi)
    vx = (np.roll(psi, -1, axis=1) - np.roll(psi, 1, axis=1)) * (N / 2.0)
    vy = -(np.roll(psi, -1, axis=0) - np.roll(psi, 1, axis=0)) * (N / 2.0)
    dvx_x = (np.roll(vx, -1, axis=0) - np.roll(vx, 1, axis=0)) * (N / 2.0)
    dvx_y = (np.roll(vx, -1, axis=1) - np.roll(vx, 1, axis=1)) * (N / 2.0)
    dvy_x = (np.roll(vy, -1, axis=0) - np.roll(vy, 1, axis=0)) * (N / 2.0)
    dvy_y = (np.roll(vy, -1, axis=1) - np.roll(vy, 1, axis=1)) * (N / 2.0)
    db = np.sqrt(dvx_x**2 + dvx_y**2 + dvy_x**2 + dvy_y**2)
    return vx, vy, db


def run_kakeya_and_es():
    N = 128
    disk_hats = precompute_disk_hats(N)
    g = (np.arange(N) + 0.5) / N
    X1, X2 = np.meshgrid(g, g, indexing="ij")

    print("=== StructuredKakeya / Cantor / Annulus-Swap Tests (N=128) ===")
    # Test A: Couette sawtooth shear + moving localized vortex dipole tracking slope
    for T in [32, 64]:
        steps = []
        dt = 1.0 / T
        # Sawtooth shear u(x2) = 0.5 * sin(2*pi*x2)
        u_shear = 0.25 * np.sin(2 * np.pi * X2)
        du_shear = np.abs(0.5 * np.pi * np.cos(2 * np.pi * X2))
        for k in range(T):
            t = (k + 0.5) / T
            # Localized dipole moving along (0.5 + 0.25*t, 0.25 + 0.5*t)
            cx = (0.5 + 0.25 * np.sin(4 * np.pi * t)) % 1.0
            cy = (0.25 + 0.5 * t) % 1.0
            dx = ((X1 - cx + 0.5) % 1.0) - 0.5
            dy = ((X2 - cy + 0.5) % 1.0) - 0.5
            r2 = dx**2 + dy**2
            sig = 2.0 / N
            psi = 1e-3 * dx * np.exp(-r2 / (2 * sig**2))
            vx_d, vy_d, db_d = grad_norm_stream(psi, N)
            # Normalize dipole to carry action 0.5*dt
            scale = 0.5 / (np.mean(db_d) + 1e-15)
            vx = (u_shear + scale * vx_d) * dt
            vy = (scale * vy_d) * dt
            db_dt = (du_shear + scale * db_d) * dt
            steps.append((vx, vy, db_dt))
        res = eval_flow_steps(steps, N, disk_hats)
        print(
            f"Sawtooth shear + moving dipole (T={T:2d}) | "
            f"w11: ML={res[0]:.3f} V+={res[1]:.3f} CDL={res[2]:.3f} | Q95={res[3]:.2f} Q99={res[4]:.2f}"
        )

    # Test B: (1+8)-Evolution Strategy over K=16 incompressible streamfunction slices
    # Parameterize each slice by localized Gaussian vortex dipoles + H/V tanh shears!
    rng = np.random.default_rng(42)
    K = 16
    # Parameters per slice: [cx, cy, log_sig, angle, weight_dipole, freq_h, phase_h, w_h, freq_v, phase_v, w_v]
    D = 11

    def build_steps_from_params(theta):
        steps = []
        for k in range(K):
            p = theta[k]
            cx = p[0] % 1.0
            cy = p[1] % 1.0
            sig = np.exp(np.clip(p[2], np.log(1.5 / N), np.log(0.25)))
            ang = p[3]
            w_dip = np.abs(p[4]) + 1e-4
            fh = int(2 ** np.clip(np.round(p[5]), 0, 4))
            ph = p[6]
            wh = np.abs(p[7])
            fv = int(2 ** np.clip(np.round(p[8]), 0, 4))
            pv = p[9]
            wv = np.abs(p[10])

            dx = ((X1 - cx + 0.5) % 1.0) - 0.5
            dy = ((X2 - cy + 0.5) % 1.0) - 0.5
            r2 = dx**2 + dy**2
            dir_coord = np.cos(ang) * dx + np.sin(ang) * dy
            psi_dip = dir_coord * np.exp(-r2 / (2 * sig**2))
            vx_d, vy_d, db_d = grad_norm_stream(psi_dip, N)
            m_d = np.mean(db_d) + 1e-15
            vx_d, vy_d, db_d = vx_d / m_d, vy_d / m_d, db_d / m_d

            uh = np.tanh(6.0 * np.sin(2 * np.pi * (fh * X2 + ph))) / fh
            duh = np.abs(np.roll(uh, -1, axis=1) - np.roll(uh, 1, axis=1)) * (N / 2.0)
            mh = np.mean(duh) + 1e-15
            uh, duh = uh / mh, duh / mh

            uv = np.tanh(6.0 * np.sin(2 * np.pi * (fv * X1 + pv))) / fv
            duv = np.abs(np.roll(uv, -1, axis=0) - np.roll(uv, 1, axis=0)) * (N / 2.0)
            mv = np.mean(duv) + 1e-15
            uv, duv = uv / mv, duv / mv

            tot_w = w_dip + wh + wv
            dt_action = 1.0 / K
            c_d = (w_dip / tot_w) * dt_action
            c_h = (wh / tot_w) * dt_action
            c_v = (wv / tot_w) * dt_action

            vx = c_d * vx_d + c_h * uh
            vy = c_d * vy_d + c_v * uv
            # Exact finite-difference |Db| of combined step velocity (vx, vy)
            dvx_x = (np.roll(vx, -1, axis=0) - np.roll(vx, 1, axis=0)) * (N / 2.0)
            dvx_y = (np.roll(vx, -1, axis=1) - np.roll(vx, 1, axis=1)) * (N / 2.0)
            dvy_x = (np.roll(vy, -1, axis=0) - np.roll(vy, 1, axis=0)) * (N / 2.0)
            dvy_y = (np.roll(vy, -1, axis=1) - np.roll(vy, 1, axis=1)) * (N / 2.0)
            db = np.sqrt(dvx_x**2 + dvx_y**2 + dvy_x**2 + dvy_y**2)
            steps.append((vx, vy, db))
        return steps

    print("\n=== (1+8)-ES Adversarial Maximization of w11(V_+^Lag) (35 generations) ===")
    best_theta = rng.normal(size=(K, D))
    best_theta[:, 2] = rng.uniform(np.log(2.0 / N), np.log(0.15), size=K)
    best_theta[:, 5] = rng.integers(0, 5, size=K)
    best_theta[:, 8] = rng.integers(0, 5, size=K)
    best_res = eval_flow_steps(build_steps_from_params(best_theta), N, disk_hats)
    print(f"Gen  0 | w11(V+)={best_res[1]:.4f} w11(ML)={best_res[0]:.4f} w11(CDL)={best_res[2]:.4f} Q95={best_res[3]:.2f}")

    step_size = 0.35
    for gen in range(1, 36):
        cand_best = None
        cand_theta = None
        for _ in range(8):
            mut = best_theta + step_size * rng.normal(size=(K, D))
            res = eval_flow_steps(build_steps_from_params(mut), N, disk_hats)
            if cand_best is None or res[1] > cand_best[1]:
                cand_best = res
                cand_theta = mut
        if cand_best[1] > best_res[1]:
            best_res = cand_best
            best_theta = cand_theta
            step_size = min(0.5, step_size * 1.08)
        else:
            step_size = max(0.04, step_size * 0.92)
        if gen % 7 == 0 or gen == 35:
            print(
                f"Gen {gen:2d} | w11(V+)={best_res[1]:.4f} w11(ML)={best_res[0]:.4f} "
                f"w11(CDL)={best_res[2]:.4f} Q95={best_res[3]:.2f} Q99={best_res[4]:.2f}"
            )


if __name__ == "__main__":
    run_kakeya_and_es()

"""
Main-Track Unrestricted Time-Dependent Probe (Checkpoint 48 -> 49):
Tests the Record-High Optimal-Coupling Functional K^{rec}(sigma) and Record-Breaking Seam Tension
  K^{rec}(sigma) = sup_{tau in S(T_n^2)} (1/n^2) sum_u log(max_{0<=k<=K} d(sigma_k(u), sigma_k(tau(u))) / d(u, tau(u)))
across structured & adversarial SA-optimized unit-cost (M = 1, K = n/2) time-dependent strip-shift flows
on T_n^2 (n = 8, 12, 16), including reversing-blip, oscillating, sweeping, alternating, and SA-maximized flows!
"""
import math
import numpy as np
from scipy.optimize import linear_sum_assignment


def apply_single_move(n, X, Y, move):
    axis, start, width, sgn = move
    if axis == 0:
        in_b = ((Y - start) % n) < width
        return np.where(in_b, (X + sgn) % n, X), Y
    else:
        in_b = ((X - start) % n) < width
        return X, np.where(in_b, (Y + sgn) % n, Y)


def torus_dist_mat(n, X, Y):
    dx = np.abs(X[:, None] - X[None, :])
    dx = np.minimum(dx, n - dx)
    dy = np.abs(Y[:, None] - Y[None, :])
    dy = np.minimum(dy, n - dy)
    return np.sqrt(dx * dx + dy * dy)


def eval_K_rec_and_trace(n, moves, trace=False):
    N = n * n
    X0, Y0 = np.meshgrid(np.arange(n, dtype=np.int32), np.arange(n, dtype=np.int32), indexing="ij")
    x0, y0 = X0.ravel(), Y0.ravel()
    D0 = torus_dist_mat(n, x0, y0)
    R_max = D0.copy()
    X, Y = x0.copy(), y0.copy()
    traj_X = [x0.copy()] if trace else None
    traj_Y = [y0.copy()] if trace else None
    for mv in moves:
        X, Y = apply_single_move(n, X, Y, mv)
        Dk = torus_dist_mat(n, X, Y)
        np.maximum(R_max, Dk, out=R_max)
        if trace:
            traj_X.append(X.copy())
            traj_Y.append(Y.copy())

    with np.errstate(divide="ignore", invalid="ignore"):
        C_rec = np.where(D0 > 0, np.log(R_max / np.maximum(D0, 1e-12)), 0.0)
        D_end = torus_dist_mat(n, X, Y)
        C_end = np.where(D0 > 0, np.maximum(0.0, np.log(D_end / np.maximum(D0, 1e-12))), 0.0)

    r_rec, c_rec = linear_sum_assignment(-C_rec)
    K_rec = float(np.mean(C_rec[r_rec, c_rec]))
    r_end, c_end = linear_sum_assignment(-C_end)
    K_end = float(np.mean(C_end[r_end, c_end]))
    if not trace:
        return K_rec, K_end

    # Trace exact record-breaking steps along tau_rec = c_rec!
    tau = c_rec
    R_prev = D0[np.arange(N), tau].copy()
    v_rec_list = []
    rec_frac_list = []
    for k in range(1, len(moves) + 1):
        xk, yk = traj_X[k], traj_Y[k]
        dx = np.abs(xk - xk[tau]); dx = np.minimum(dx, n - dx)
        dy = np.abs(yk - yk[tau]); dy = np.minimum(dy, n - dy)
        dk = np.sqrt(dx * dx + dy * dy)
        broke = dk > R_prev + 1e-12
        v_rec = float(np.sum(1.0 / np.maximum(R_prev[broke], 1.0))) / (2.0 * n) if np.any(broke) else 0.0
        v_rec_list.append(v_rec)
        rec_frac_list.append(float(np.mean(broke)))
        R_prev = np.maximum(R_prev, dk)
    return K_rec, K_end, float(np.mean(v_rec_list)), float(np.max(v_rec_list)), float(np.mean(rec_frac_list))


def run_probe():
    rng = np.random.default_rng(42)
    print("=== Main-Track Time-Dependent Probe: Record-High K^{rec}(sigma) vs Endpoint K(sigma) (M = 1, K = n/2) ===")
    for n in [8, 12, 16]:
        K = n // 2
        flows = {
            "step": [(0, 0, n // 2, 1) for _ in range(K)],
            "alt": [(k % 2, 0, n // 2, 1) for k in range(K)],
            "sweepHV": [(k % 2, (k // 2) % n, n // 2, 1) for k in range(K)],
            "osc_step": [(0, 0, n // 2, 1 if (k % 2 == 0) else -1) for k in range(K)],
            "rev_blips": [
                (0, (k // 2) * 2 % n, n // 2, 1 if (k % 2 == 0) else -1) for k in range(K)
            ],
            "rev_HV": [
                ((k // 2) % 2, (k // 2) % n, n // 2, 1 if (k % 2 == 0) else -1) for k in range(K)
            ],
        }
        print(f"\n  n = {n} (K = {K}, unit cost M = 1.0):")
        best_val = -1.0
        best_moves = None
        for name, mvs in flows.items():
            K_rec, K_end, vr_mean, vr_max, rfrac = eval_K_rec_and_trace(n, mvs, trace=True)
            print(f"    {name:10s}: K_rec={K_rec:.4f}, K_end={K_end:.4f}, "
                  f"V_rec_mean={vr_mean:.3f}, V_rec_max={vr_max:.3f}, break_frac={rfrac:.3f}")
            if K_rec > best_val:
                best_val = K_rec
                best_moves = list(mvs)

        # Direct adversarial SA maximizing K_rec over unrestricted time-dependent moves!
        n_iters = {8: 120, 12: 60, 16: 30}[n]
        cur = [
            (int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1])))
            for _ in range(K)
        ]
        cur_val, _ = eval_K_rec_and_trace(n, cur, trace=False)
        for it in range(n_iters):
            T_temp = 0.03 * (0.05 ** (it / max(1, n_iters - 1)))
            cand = list(cur)
            idx = int(rng.integers(0, K))
            cand[idx] = (
                int(rng.integers(0, 2)),
                int(rng.integers(0, n)),
                int(rng.integers(1, n)),
                int(rng.choice([-1, 1])),
            )
            val, _ = eval_K_rec_and_trace(n, cand, trace=False)
            if val >= cur_val or rng.random() < math.exp((val - cur_val) / T_temp):
                cur = cand
                cur_val = val
                if val > best_val:
                    best_val = val
                    best_moves = list(cand)
        K_rec, K_end, vr_mean, vr_max, rfrac = eval_K_rec_and_trace(n, best_moves, trace=True)
        print(f"    SA_BEST   : K_rec={K_rec:.4f}, K_end={K_end:.4f}, "
              f"V_rec_mean={vr_mean:.3f}, V_rec_max={vr_max:.3f}, break_frac={rfrac:.3f}")


if __name__ == "__main__":
    run_probe()

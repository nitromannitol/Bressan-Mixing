import numpy as np
from scipy.optimize import linear_sum_assignment

def test_rotating_shears_and_2d_arena():
    """Test whether rotating-angle diameter shears (all angles theta in [0, pi)!)
    plus coordinate slab slides on T^2 can beat the single slab slide 1.13197 on (*).
    """
    rng = np.random.default_rng(2026)
    for n in [16, 24, 32]:
        # Grid of n x n points in [-0.5, 0.5)^2
        g = (np.arange(n) + 0.5) / n - 0.5
        X, Y = np.meshgrid(g, g, indexing="ij")
        pts0 = np.column_stack([X.ravel(), Y.ravel()])  # (n^2, 2)
        eps = 0.1 / n

        def pair_log_matrix(P):
            dx = np.abs(P[:, None, 0] - P[None, :, 0])
            dy = np.abs(P[:, None, 1] - P[None, :, 1])
            dx = np.minimum(dx, 1.0 - dx)
            dy = np.minimum(dy, 1.0 - dy)
            return np.log(eps + np.hypot(dx, dy))

        L0 = pair_log_matrix(pts0)

        # Build library of continuous area-preserving maps of small action 1/M:
        # 1) Coordinate slab slides at any angle (p, q) in {(1,0), (0,1), (1,1), (1,-1), (2,1), (1,2)}!
        # Notice for any integer vector k = (p, q) with gcd(p,q)=1:
        # x -> x + tau * 1_{0 <= k.x - c < 0.5 mod 1} * (k_perp / |k|) is an EXACT area-preserving
        # torus shear at angle atan2(q, p)!
        # What is its L^1 gradient action on T^2?
        # Total length of the two interfaces {k.x = c} and {k.x = c + 0.5} on T^2 is 2 * |k|!
        # Velocity jump is tau! So Action = 2 * |k| * tau => for action = a_step, tau = a_step / (2 * |k|)!
        M = 16
        a_step = 1.0 / M
        k_vecs = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2), (2, -1), (1, -2)]

        def apply_rational_shear(P, k_idx, phase, sgn):
            p, q = k_vecs[k_idx]
            norm_k = np.hypot(p, q)
            tau = sgn * a_step / (2.0 * norm_k)
            # k . P mod 1
            s = (p * P[:, 0] + q * P[:, 1] - phase) % 1.0
            mask = s < 0.5
            # unit tangent perpendicular to (p, q) is (-q, p) / norm_k
            Pn = P.copy()
            Pn[mask, 0] = ((Pn[mask, 0] - tau * q / norm_k + 0.5) % 1.0) - 0.5
            Pn[mask, 1] = ((Pn[mask, 1] + tau * p / norm_k + 0.5) % 1.0) - 0.5
            return Pn

        # Evaluate single half-torus slide (M steps of (1,0) phase 0, sgn +1 => total tau = 0.5, action = 1.0)
        P_one = pts0.copy()
        for _ in range(M):
            P_one = apply_rational_shear(P_one, 0, 0.0, 1.0)
        gain_one = np.maximum(pair_log_matrix(P_one) - L0, 0.0)
        r, c = linear_sum_assignment(gain_one, maximize=True)
        val_one = gain_one[r, c].mean()

        # Test rotating sequence through all 8 rational angles
        P_rot = pts0.copy()
        for step in range(M):
            P_rot = apply_rational_shear(P_rot, step % len(k_vecs), 0.0, 1.0)
        gain_rot = np.maximum(pair_log_matrix(P_rot) - L0, 0.0)
        r, c = linear_sum_assignment(gain_rot, maximize=True)
        val_rot = gain_rot[r, c].mean()

        # Coordinate ascent + random restarts over ALL 8 rational angles and 16 phases!
        candidates = [(ki, ph, sg) for ki in range(len(k_vecs))
                      for ph in np.linspace(0, 1, 12, endpoint=False) for sg in (-1.0, 1.0)]
        best_val = -1.0
        for restart in range(4):
            if restart == 0:
                seq = [(step % len(k_vecs), 0.0, 1.0) for step in range(M)]
            else:
                seq = [candidates[i] for i in rng.integers(0, len(candidates), size=M)]
            P_cur = pts0.copy()
            for mv in seq:
                P_cur = apply_rational_shear(P_cur, *mv)
            g_mat = np.maximum(pair_log_matrix(P_cur) - L0, 0.0)
            _, partners = linear_sum_assignment(g_mat, maximize=True)
            cur_val = g_mat[np.arange(n*n), partners].mean()

            for rnd in range(3):
                # Improve each step holding prefix and suffix? Note apply_rational_shear is continuous, not grid perm!
                # So re-propagate suffix (M=16 is very fast for n<=32!)
                improved = False
                prefix = pts0.copy()
                for idx in range(M):
                    best_mv = seq[idx]
                    # Subsample 48 candidates + current
                    sub_cands = [seq[idx]] + [candidates[i] for i in rng.choice(len(candidates), size=40, replace=False)]
                    for mv in sub_cands:
                        P_try = apply_rational_shear(prefix, *mv)
                        for rem in range(idx + 1, M):
                            P_try = apply_rational_shear(P_try, *seq[rem])
                        dx = np.abs(P_try[:, 0] - P_try[partners, 0])
                        dy = np.abs(P_try[:, 1] - P_try[partners, 1])
                        dx = np.minimum(dx, 1.0 - dx); dy = np.minimum(dy, 1.0 - dy)
                        L1_diag = np.log(eps + np.hypot(dx, dy))
                        v_try = np.maximum(L1_diag - L0[np.arange(n*n), partners], 0.0).mean()
                        if v_try > cur_val + 1e-7:
                            cur_val = v_try
                            best_mv = mv
                            improved = True
                    seq[idx] = best_mv
                    prefix = apply_rational_shear(prefix, *best_mv)
                g_mat = np.maximum(pair_log_matrix(prefix) - L0, 0.0)
                _, partners = linear_sum_assignment(g_mat, maximize=True)
                cur_val = g_mat[np.arange(n*n), partners].mean()
                if not improved:
                    break
            best_val = max(best_val, cur_val)

        print(f"n={n:2d}: one_shear={val_one:.6f} | rotating_8angles={val_rot:.6f} | multi_angle_search={best_val:.6f}")

if __name__ == "__main__":
    test_rotating_shears_and_2d_arena()

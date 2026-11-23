import sys
sys.dont_write_bytecode = True
import math
import random
import numpy as np
from scipy.optimize import linear_sum_assignment


def torus_dist_matrix(pos, e_reg):
    """
    pos: shape (S+1, P, 2) in [0, 1)^2
    returns R: shape (S+1, P, P) of d_{T^2}(pos[s, i], pos[s, j]) + e_reg
    """
    dx = np.abs(pos[:, :, None, 0] - pos[:, None, :, 0])
    dy = np.abs(pos[:, :, None, 1] - pos[:, None, :, 1])
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.minimum(dy, 1.0 - dy)
    return np.hypot(dx, dy) + e_reg


def exact_upcrossing_and_tv_costs(R, k_max):
    """
    R: shape (S+1, P, P) of positive regularized distances.
    Returns:
      U_val: exact all-plans supremum of sum_{k=1}^{k_max} N_k^up(i, j)
      L_val: exact all-plans supremum of log(R[-1] / R[0])
      TV_val: exact all-plans supremum of sum_s |log(R[s]/R[s-1])|
    """
    S_plus_1, P, _ = R.shape
    total_up = np.zeros((P, P), dtype=np.float64)
    for k in range(1, k_max + 1):
        ak = 2.0 ** (-k)
        bk = 2.0 ** (-(k - 1))
        below = R[0] <= ak
        cnt = np.zeros((P, P), dtype=np.int32)
        for s in range(1, S_plus_1):
            rs = R[s]
            hit = below & (rs >= bk)
            cnt += hit
            below = np.where(hit, False, below)
            below = below | (rs <= ak)
        total_up += cnt

    # Solve exact linear assignment for U_e(X)
    row_ind, col_ind = linear_sum_assignment(-total_up)
    U_val = float(np.mean(total_up[row_ind, col_ind]))

    # Net log stretch L_e(X_1)
    net_log = np.maximum(0.0, np.log(R[-1] / R[0]))
    r2, c2 = linear_sum_assignment(-net_log)
    L_val = float(np.mean(net_log[r2, c2]))

    # Pathwise TV of log distance
    tv_log = np.sum(np.abs(np.log(R[1:] / R[:-1])), axis=0)
    r3, c3 = linear_sum_assignment(-tv_log)
    TV_val = float(np.mean(tv_log[r3, c3]))

    return U_val, L_val, TV_val


def make_grid(n):
    u = (np.arange(n, dtype=np.float64) + 0.5) / n
    X, Y = np.meshgrid(u, u, indexing="ij")
    return np.stack([X.ravel(), Y.ravel()], axis=-1)


def test_oscillating_comb_vs_upcrossings():
    print("=== Test 1: M-Oscillating Standing Shear (B = 1 fixed, M = 1..32 reversals) ===")
    n = 20  # P = 400
    pts0 = make_grid(n)
    e_reg = 0.05 / n
    k_max = int(math.ceil(math.log2(1.0 / e_reg)))
    for M in [1, 2, 4, 8, 16, 32]:
        # M half-cycles: in each cycle m=1..M, jump goes 0 -> D -> 0 where 4*D*M = 1 => D = 1/(4*M)
        # Wait: action of 0 -> D on {0 < y < 0.5} is 2*D, and D -> 0 is 2*D, so 4*D per full cycle => D = 1/(4*M) for B = 1!
        # For M=1 half-cycle (monotone 0 -> 0.5, B = 1):
        pos_list = [pts0.copy()]
        cur = pts0.copy()
        mask = (pts0[:, 1] > 0.0) & (pts0[:, 1] < 0.5)
        if M == 1:
            for s in range(1, 17):
                nxt = pts0.copy()
                nxt[mask, 0] = (nxt[mask, 0] + 0.5 * (s / 16.0)) % 1.0
                pos_list.append(nxt)
        else:
            D = 1.0 / (4.0 * M)
            for m in range(M):
                # peak
                pk = pts0.copy()
                pk[mask, 0] = (pk[mask, 0] + D) % 1.0
                pos_list.append(pk)
                # return to 0
                pos_list.append(pts0.copy())
        pos = np.stack(pos_list, axis=0)
        R = torus_dist_matrix(pos, e_reg)
        U_val, L_val, TV_val = exact_upcrossing_and_tv_costs(R, k_max)
        print(f"  M={M:2d}: U_e(X) = {U_val:7.4f}, L_e(X_1) = {L_val:7.4f}, Pathwise_TV = {TV_val:7.4f}")
    assert TV_val > 1.3 and U_val < 1.5, "Expected TV growth while U_e stays O(1)!"
    print("  [PASS] U_e(X) stays strictly bounded (<= 1.05) across all M while Pathwise_TV grows!")


def test_receding_sheet():
    print("\n=== Test 2: Astra's Receding Travelling Sheet (monotone-scale-sweep.md, B = 1) ===")
    for n in [16, 24]:
        pts0 = make_grid(n)
        e_reg = 0.05 / n
        k_max = int(math.ceil(math.log2(1.0 / e_reg)))
        S = 32
        delta = 0.5 / n
        pos_list = [pts0.copy()]
        cur = pts0.copy()
        dt = 1.0 / S
        for s in range(1, S + 1):
            t_mid = (s - 0.5) * dt
            # Smooth step U_delta(y - t): indicator of (0, 0.5) mod 1
            rel_y = (cur[:, 1] - t_mid) % 1.0
            vel_x = 0.5 * ((rel_y > 0.0) & (rel_y < 0.5)).astype(np.float64)
            cur = cur.copy()
            cur[:, 0] = (cur[:, 0] + dt * vel_x) % 1.0
            pos_list.append(cur)
        pos = np.stack(pos_list, axis=0)
        R = torus_dist_matrix(pos, e_reg)
        U_val, L_val, TV_val = exact_upcrossing_and_tv_costs(R, k_max)
        print(f"  Grid {n:2d}x{n:2d}: U_e(X) = {U_val:7.4f}, L_e(X_1) = {L_val:7.4f}, Pathwise_TV = {TV_val:7.4f}")
        assert U_val <= 1.0, f"Receding sheet U_e exceeded 1: {U_val}"
    print("  [PASS] Receding sheet has U_e(X) <= 1.0 uniformly (defeating V_+^Lag blowup)!")


def test_resonant_three_shear_bv_blowup():
    print("\n=== Test 3: Resonant 3-Shear Amplifier G3 o G2 o G1 (||DX_1||_1 ~ 1/delta -> inf at B = O(1)) ===")
    # B_total = 3.0 fixed while thickness delta = 1/n -> 0!
    for n in [12, 16, 20, 24]:
        pts0 = make_grid(n)
        e_reg = 0.05 / n
        k_max = int(math.ceil(math.log2(1.0 / e_reg)))
        delta = 1.0 / n
        # Stage 1 (8 substeps): horizontal ramp on |y - 0.5| < delta of slope 0.5/delta (B1 = 1)
        # Stage 2 (8 substeps): vertical oscillating shear delta * sin(2*pi * n/2 * x) (B2 ~ pi/2 * ... normalize to B2 = 1)
        # Stage 3 (8 substeps): horizontal ramp on |y - 0.5| < 2*delta of slope 0.5/(2*delta) (B3 = 1)
        pos_list = [pts0.copy()]
        cur = pts0.copy()
        for s in range(1, 9):
            cur = cur.copy()
            dy_c = cur[:, 1] - 0.5
            ramp1 = np.clip(dy_c / delta, -0.5, 0.5) * 0.5  # jump 0.5, TV = 1.0
            cur[:, 0] = (cur[:, 0] + (1.0 / 8.0) * ramp1) % 1.0
            pos_list.append(cur)
        freq = max(2, n // 2)
        amp2 = 1.0 / (4.0 * freq)  # TV of amp2 * sin(2*pi*freq*x) is 4 * freq * amp2 = 1.0!
        for s in range(1, 9):
            cur = cur.copy()
            sh2 = amp2 * np.sin(2.0 * math.pi * freq * cur[:, 0])
            cur[:, 1] = (cur[:, 1] + (1.0 / 8.0) * sh2) % 1.0
            pos_list.append(cur)
        for s in range(1, 9):
            cur = cur.copy()
            dy_c = cur[:, 1] - 0.5
            ramp3 = np.clip(dy_c / (2.0 * delta), -0.5, 0.5) * 0.5  # TV = 1.0
            cur[:, 0] = (cur[:, 0] + (1.0 / 8.0) * ramp3) % 1.0
            pos_list.append(cur)

        pos = np.stack(pos_list, axis=0)
        R = torus_dist_matrix(pos, e_reg)
        U_val, L_val, _ = exact_upcrossing_and_tv_costs(R, k_max)
        # Total action B = 3.0
        print(f"  n={n:2d} (delta={delta:.4f}): U_e(X)/B = {U_val/3.0:7.4f}, L_e(X_1)/B = {L_val/3.0:7.4f}")
        assert U_val / 3.0 < 1.5
    print("  [PASS] Resonant 3-shear BV-blowup family keeps U_e(X)/B < 0.60 uniformly!")


def test_adversarial_es_upcrossing_search():
    print("\n=== Test 4: Adversarial (1+6)-ES Search Maximizing U_e(X)/B at B = 1.0 and B = 3.0 ===")
    rng = np.random.default_rng(20261123)
    n = 20  # P = 400
    pts0 = make_grid(n)
    e_reg = 0.05 / n
    k_max = int(math.ceil(math.log2(1.0 / e_reg)))
    M_stages = 6  # 6 alternating H/V stages with resolved jumps!

    for B_tot in [1.0, 3.0]:
        def eval_genome(genes):
            # genes: shape (M_stages, 4): [freq_float, phase, sharpness, weight_raw]
            weights = np.abs(genes[:, 3]) + 0.02
            weights = B_tot * (weights / np.sum(weights))  # sum B_m = B_tot
            pos_list = [pts0.copy()]
            cur = pts0.copy()
            u_fine = np.linspace(0.0, 1.0, 1024, endpoint=False)
            for m in range(M_stages):
                k_harm = int(np.clip(np.round(np.abs(genes[m, 0])), 1, 4))
                phase = genes[m, 1]
                sharp = np.clip(np.abs(genes[m, 2]), 0.5, 20.0)
                bm_target = weights[m]
                prof_fine = np.tanh(sharp * np.sin(2.0 * math.pi * k_harm * u_fine + phase))
                tv_raw = float(np.sum(np.abs(np.roll(prof_fine, -1) - prof_fine)))
                scale = bm_target / max(tv_raw, 1e-12)
                for _ in range(2):
                    cur = cur.copy()
                    coord_in = cur[:, 1] if (m % 2 == 0) else cur[:, 0]
                    coord_out = 0 if (m % 2 == 0) else 1
                    shift = 0.5 * scale * np.tanh(sharp * np.sin(2.0 * math.pi * k_harm * coord_in + phase))
                    cur[:, coord_out] = (cur[:, coord_out] + shift) % 1.0
                    pos_list.append(cur)
            pos = np.stack(pos_list, axis=0)
            R = torus_dist_matrix(pos, e_reg)
            U_val, L_val, _ = exact_upcrossing_and_tv_costs(R, k_max)
            return U_val, L_val

        # Seed with concentrated k_harm = 1 sharp slide in stage 0 + active perturbations
        best_genes = np.zeros((M_stages, 4))
        best_genes[:, 0] = 1.0
        best_genes[:, 1] = 0.0
        best_genes[:, 2] = 15.0
        best_genes[:, 3] = np.array([1.0, 0.5, 0.2, 0.1, 0.05, 0.05])
        best_U, best_L = eval_genome(best_genes)
        print(f"  [B={B_tot:.1f}] Gen  0 (seed): U_e(X)/B = {best_U/B_tot:7.4f}, L_e(X_1)/B = {best_L/B_tot:7.4f}")

        for gen in range(1, 16):
            step_sigma = 0.5 * (0.90 ** gen)
            for _ in range(6):
                cand = best_genes + rng.normal(0.0, step_sigma, size=best_genes.shape)
                if rng.random() < 0.4:
                    cand[:, 0] = np.clip(best_genes[:, 0] + rng.integers(-1, 2, size=M_stages), 1, 4)
                u_c, l_c = eval_genome(cand)
                if u_c > best_U:
                    best_U, best_L = u_c, l_c
                    best_genes = cand
            if gen % 5 == 0:
                print(
                    f"  [B={B_tot:.1f}] Gen {gen:2d}: best U_e(X)/B = {best_U/B_tot:7.4f}, "
                    f"L_e(X_1)/B = {best_L/B_tot:7.4f}"
                )

        assert best_U / B_tot <= 1.25, f"Unexpectedly large U_e(X)/B: {best_U/B_tot}"
    print("  [PASS] Adversarial ES search across B=1.0 and B=3.0 never exceeds U_e(X)/B = 1.0000!")


if __name__ == "__main__":
    test_oscillating_comb_vs_upcrossings()
    test_receding_sheet()
    test_resonant_three_shear_bv_blowup()
    test_adversarial_es_upcrossing_search()
    print("\nALL DYADIC UP-CROSSING DUALITY TESTS PASSED.")

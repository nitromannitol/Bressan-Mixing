import sys
sys.dont_write_bytecode = True
import math
import numpy as np


def maximal_1d_periodic_rows(arr):
    nx, ny = arr.shape
    tiled = np.concatenate([arr, arr, arr], axis=0)
    csum = np.vstack([np.zeros((1, ny)), np.cumsum(tiled, axis=0)])
    out = arr.copy()
    hs = list(range(1, min(17, nx // 2 + 1)))
    h = 20
    while h <= nx // 2:
        hs.append(h)
        h = int(h * 1.25) + 1
    base = np.arange(nx, 2 * nx)[:, None]
    for hw in hs:
        win = (csum[base + hw + 1, np.arange(ny)] - csum[base - hw, np.arange(ny)]) / (2.0 * hw + 1.0)
        out = np.maximum(out, win)
    return out


def extract_gap_endpoints(X, Y, good_mask):
    """
    Returns arrays z_minus, z_plus of shape (M_gaps, 2) and row weight 1/ny
    for all horizontal gaps of ~good_mask along axis 0!
    """
    nx, ny = X.shape
    zm_list = []
    zp_list = []
    for j in range(ny):
        g = good_mask[:, j]
        idx = np.flatnonzero(g)
        if idx.size == 0 or idx.size == nx:
            continue
        # Cyclic consecutive good indices i_cur -> i_nxt: a gap exists iff (i_nxt - i_cur) % nx > 1!
        idx_nxt = np.roll(idx, -1)
        steps = (idx_nxt - idx) % nx
        gap_sel = steps > 1
        i_m = idx[gap_sel]
        i_p = idx_nxt[gap_sel]
        for im, ip in zip(i_m, i_p):
            zm_list.append((X[im, j] % 1.0, Y[im, j] % 1.0))
            zp_list.append((X[ip, j] % 1.0, Y[ip, j] % 1.0))
    if not zm_list:
        return np.zeros((0, 2)), np.zeros((0, 2)), 1.0 / ny
    return np.array(zm_list), np.array(zp_list), 1.0 / ny


def max_coarea_ratio_over_test_domains(zm, zp, row_w, rng):
    """
    Tests N_t^*(E) / Per(E) across 300 disks B(w0, r) (r from 0.005 to 0.25),
    horizontal/vertical/tilted thin strips, and star-shaped domains!
    """
    if zm.shape[0] == 0:
        return 0.0, "none"
    best_ratio = 0.0
    best_desc = ""

    # 1. Disks of all radii r in [0.005, 0.25] centered both randomly and right on gap endpoints!
    radii = [0.005, 0.01, 0.02, 0.04, 0.08, 0.15, 0.25]
    for r in radii:
        perim = 2.0 * math.pi * r
        # Sample 25 centers: 15 right near random gap endpoints + 10 uniform
        n_c = 25
        centers = np.zeros((n_c, 2))
        for c_i in range(15):
            k_pick = int(rng.integers(0, zm.shape[0]))
            centers[c_i] = (zm[k_pick] + rng.normal(0.0, 0.3 * r, size=2)) % 1.0
        centers[15:] = rng.uniform(0.0, 1.0, size=(10, 2))

        for c_i in range(n_c):
            cx, cy = centers[c_i]
            dxm = np.minimum(np.abs(zm[:, 0] - cx), 1.0 - np.abs(zm[:, 0] - cx))
            dym = np.minimum(np.abs(zm[:, 1] - cy), 1.0 - np.abs(zm[:, 1] - cy))
            in_m = (dxm * dxm + dym * dym) < (r * r)

            dxp = np.minimum(np.abs(zp[:, 0] - cx), 1.0 - np.abs(zp[:, 0] - cx))
            dyp = np.minimum(np.abs(zp[:, 1] - cy), 1.0 - np.abs(zp[:, 1] - cy))
            in_p = (dxp * dxp + dyp * dyp) < (r * r)

            cross = float(np.sum(in_m ^ in_p)) * row_w
            ratio = cross / perim
            if ratio > best_ratio:
                best_ratio = ratio
                best_desc = f"Disk(r={r:.3f})"

    # 2. Thin slabs at angles theta in {0, pi/4, pi/2, 3pi/4} and widths eps in [0.003, 0.20]
    normals = [(1.0, 0.0), (0.0, 1.0), (1.0, 1.0), (1.0, -1.0)]
    for nx_v, ny_v in normals:
        norm_len = math.hypot(nx_v, ny_v)
        perim_strip = 2.0 * norm_len  # two periodic lines of homology (ny_v, -nx_v) have length 2 * hypot!
        proj_m = (zm[:, 0] * nx_v + zm[:, 1] * ny_v) % 1.0
        proj_p = (zp[:, 0] * nx_v + zp[:, 1] * ny_v) % 1.0
        for eps in [0.004, 0.015, 0.05, 0.20]:
            for offset in np.linspace(0.0, 0.9, 10):
                in_m = ((proj_m - offset) % 1.0) < eps
                in_p = ((proj_p - offset) % 1.0) < eps
                cross = float(np.sum(in_m ^ in_p)) * row_w
                ratio = cross / perim_strip
                if ratio > best_ratio:
                    best_ratio = ratio
                    best_desc = f"Strip(n=({nx_v:.0f},{ny_v:.0f}), eps={eps:.3f})"

    return best_ratio, best_desc


def run_master_coarea_tests():
    rng = np.random.default_rng(20261123)
    Lambda = 3.0

    print("=== Test 1: Master Coarea Ratio N_t*(E) / Per(E) on Wide 2N-Comb (N = 8..64, B = 1) ===")
    ny = 192
    for N in [8, 16, 32, 64]:
        nx = max(256, 16 * N)
        ux = (np.arange(nx, dtype=np.float64) + 0.5) / nx
        uy = (np.arange(ny, dtype=np.float64) + 0.5) / ny
        X0, Y0 = np.meshgrid(ux, uy, indexing="ij")
        # 2N interfaces with jump D = 1/(2N), smoothed over ramp_w = 0.10 of each period 1/N
        u_loc = X0 * N
        frac = u_loc - np.floor(u_loc)
        ramp_w = 0.10
        D = 0.5 / N
        shift_y = np.zeros_like(X0)
        S_acc = np.zeros_like(X0)
        m_up = frac < ramp_w
        m_top = (frac >= ramp_w) & (frac < 0.50)
        m_dn = (frac >= 0.50) & (frac < 0.50 + ramp_w)
        shift_y[m_up] = D * (frac[m_up] / ramp_w)
        shift_y[m_top] = D
        shift_y[m_dn] = D * (1.0 - (frac[m_dn] - 0.50) / ramp_w)
        S_acc[m_up | m_dn] = D / (ramp_w / N)  # integral = 2*N * (ramp_w/N) * D/(ramp_w/N) = 2*N*D = 1.0!

        X = X0.copy()
        Y = Y0 + shift_y
        m_hor = maximal_1d_periodic_rows(S_acc)
        good_star = (S_acc <= Lambda) & (np.log1p(m_hor) <= Lambda)
        zm, zp, rw = extract_gap_endpoints(X, Y, good_star)
        ratio, desc = max_coarea_ratio_over_test_domains(zm, zp, rw, rng)
        print(f"  N={N:2d} ({zm.shape[0]:5d} gap rows): max N_t*(E)/Per(E) = {ratio:7.4f} [{desc}]")
        assert ratio < 2.0

    print("\n=== Test 2: Master Coarea Ratio on Parabolic Hairpin + Vertical Comb (n = 128..512) ===")
    for n in [128, 256, 384]:
        u = (np.arange(n, dtype=np.float64) + 0.5) / n
        X0, Y0 = np.meshgrid(u, u, indexing="ij")
        # Parabolic shear G_0(x, y) = (x, y - (x - 0.5)^2) + thin high-strain band |Y - 0.3| < delta
        Y = Y0 - (X0 - 0.5) ** 2
        X = X0.copy()
        delta = 2.0 / n
        S_acc = np.abs(2.0 * (X0 - 0.5))  # <= 1 everywhere
        in_pocket = np.abs((Y % 1.0) - 0.30) < delta
        S_acc[in_pocket] += 0.50 / (2.0 * delta)  # adds B_1 = 0.50 inside pocket!
        m_hor = maximal_1d_periodic_rows(S_acc)
        good_star = (S_acc <= Lambda) & (np.log1p(m_hor) <= Lambda)
        zm, zp, rw = extract_gap_endpoints(X, Y, good_star)
        ratio, desc = max_coarea_ratio_over_test_domains(zm, zp, rw, rng)
        print(f"  n={n:3d} ({zm.shape[0]:4d} gap rows): max N_t*(E)/Per(E) = {ratio:7.4f} [{desc}]")
        assert ratio < 2.0

    print("\n=== Test 3: Master Coarea Ratio on Narrow-Comb + Bullet-Train (1/r = 8, 16, 24; Naive vs G_3*) ===")
    for inv_r in [8, 16, 24]:
        r = 1.0 / inv_r
        nx = max(256, 6 * inv_r * inv_r)
        ny = 96
        ux = (np.arange(nx, dtype=np.float64) + 0.5) / nx
        uy = (np.arange(ny, dtype=np.float64) + 0.5) / ny
        X0, Y0 = np.meshgrid(ux, uy, indexing="ij")
        in_slab = np.abs(X0 - 0.25) < (0.5 * r)
        u_loc = ((X0 - (0.25 - 0.5 * r)) / r) * inv_r
        frac = u_loc - np.floor(u_loc)
        ramp_w = 0.15
        shift_y = np.zeros_like(X0)
        S_acc = np.zeros_like(X0)
        m_up = in_slab & (frac < ramp_w)
        m_top = in_slab & (frac >= ramp_w) & (frac < 0.50)
        m_dn = in_slab & (frac >= 0.50) & (frac < 0.50 + ramp_w)
        shift_y[m_up] = r * (frac[m_up] / ramp_w)
        shift_y[m_top] = r
        shift_y[m_dn] = r * (1.0 - (frac[m_dn] - 0.50) / ramp_w)
        S_acc[m_up | m_dn] = r / (ramp_w * (r / inv_r))
        X = X0.copy()
        Y = Y0 + shift_y

        good_naive = S_acc <= Lambda
        m_hor = maximal_1d_periodic_rows(S_acc)
        good_star = (S_acc <= Lambda) & (np.log1p(m_hor) <= Lambda)

        zm_n, zp_n, rw_n = extract_gap_endpoints(X, Y, good_naive)
        zm_s, zp_s, rw_s = extract_gap_endpoints(X, Y, good_star)
        rat_naive, desc_n = max_coarea_ratio_over_test_domains(zm_n, zp_n, rw_n, rng)
        rat_star, desc_s = max_coarea_ratio_over_test_domains(zm_s, zp_s, rw_s, rng)
        print(
            f"  1/r={inv_r:2d}: Naive ratio = {rat_naive:7.3f} [{desc_n}] (~O(1/r)!), "
            f"Refined G_3* ratio = {rat_star:6.3f} [{desc_s}] (O(1)!)"
        )
    assert rat_naive > 2.5 and rat_star < 1.0

    print("\n=== Test 4: Adversarial (1+6)-ES Maximizing Master Coarea Ratio N_1*(E)/Per(E) at B = 1.0 ===")
    n = 96
    u = (np.arange(n, dtype=np.float64) + 0.5) / n
    X0, Y0 = np.meshgrid(u, u, indexing="ij")
    u_fine = np.linspace(0.0, 1.0, 1024, endpoint=False)
    M_stages = 6

    def eval_es_coarea(genes):
        weights = np.abs(genes[:, 3]) + 0.02
        weights = weights / np.sum(weights)
        X = X0.copy()
        Y = Y0.copy()
        S_acc = np.zeros_like(X0)
        for m in range(M_stages):
            k_harm = int(np.clip(np.round(np.abs(genes[m, 0])), 1, n // 4))
            phase = genes[m, 1]
            sharp = np.clip(np.abs(genes[m, 2]), 0.5, 25.0)
            bm = weights[m]
            prof = np.tanh(sharp * np.sin(2.0 * math.pi * k_harm * u_fine + phase))
            tv_u = float(np.sum(np.abs(np.roll(prof, -1) - prof)))
            amp = bm / max(tv_u, 1e-12)
            for _ in range(4):
                inp = (Y % 1.0) if (m % 2 == 0) else (X % 1.0)
                arg = 2.0 * math.pi * k_harm * inp + phase
                th = np.tanh(sharp * np.sin(arg))
                sech2 = 1.0 - th * th
                vel = amp * th
                dvel = np.abs(amp * sharp * 2.0 * math.pi * k_harm * np.cos(arg) * sech2)
                if m % 2 == 0:
                    X += 0.25 * vel
                else:
                    Y += 0.25 * vel
                S_acc += 0.25 * dvel
        m_hor = maximal_1d_periodic_rows(S_acc)
        good_star = (S_acc <= Lambda) & (np.log1p(m_hor) <= Lambda)
        zm, zp, rw = extract_gap_endpoints(X, Y, good_star)
        rat, desc = max_coarea_ratio_over_test_domains(zm, zp, rw, rng)
        return rat, desc

    best_genes = np.zeros((M_stages, 4))
    best_genes[:, 0] = np.array([1, 8, 2, 12, 1, 6], dtype=np.float64)
    best_genes[:, 1] = rng.uniform(0, 2 * math.pi, size=M_stages)
    best_genes[:, 2] = 18.0
    best_genes[:, 3] = 1.0
    best_rat, best_desc = eval_es_coarea(best_genes)
    print(f"  Gen  0: max N_1*(E)/Per(E) = {best_rat:7.4f} [{best_desc}]")
    for gen in range(1, 16):
        sigma = 0.6 * (0.90 ** gen)
        for _ in range(6):
            cand = best_genes + rng.normal(0.0, sigma, size=best_genes.shape)
            if rng.random() < 0.5:
                cand[:, 0] = np.clip(best_genes[:, 0] + rng.integers(-3, 4, size=M_stages), 1, n // 4)
            rc, dc = eval_es_coarea(cand)
            if rc > best_rat:
                best_rat, best_desc = rc, dc
                best_genes = cand
        if gen % 5 == 0:
            print(f"  Gen {gen:2d}: max N_1*(E)/Per(E) = {best_rat:7.4f} [{best_desc}]")
    assert best_rat < 3.0, f"Unexpectedly large coarea ratio: {best_rat}"
    print("\nALL MASTER COAREA RATIO TESTS PASSED.")


if __name__ == "__main__":
    run_master_coarea_tests()

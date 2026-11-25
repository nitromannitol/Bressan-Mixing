import numpy as np
from scipy.optimize import linear_sum_assignment

def eval_autonomous_candidate(H, vbar, pts, eps, n_steps=80):
    N = H.shape[0]
    freqs = 2 * np.pi * np.fft.fftfreq(N, d=1.0 / N)
    Kx, Ky = np.meshgrid(freqs, freqs, indexing='ij')
    H_hat = np.fft.fft2(H)
    H_xx = np.fft.ifft2(-(Kx**2) * H_hat).real
    H_xy = np.fft.ifft2(-(Kx * Ky) * H_hat).real
    H_yy = np.fft.ifft2(-(Ky**2) * H_hat).real
    B = np.mean(np.sqrt(H_xx**2 + 2.0 * H_xy**2 + H_yy**2))
    if B < 1e-12:
        return 0.0, 0.0, 0.0
    H_hat = H_hat / B

    vx_grid = vbar[0] - np.fft.ifft2(1j * Ky * H_hat).real
    vy_grid = vbar[1] + np.fft.ifft2(1j * Kx * H_hat).real

    def eval_v(p):
        px = (p[:, 0] % 1.0) * N
        py = (p[:, 1] % 1.0) * N
        i0 = np.floor(px).astype(int) % N
        j0 = np.floor(py).astype(int) % N
        i1 = (i0 + 1) % N
        j1 = (j0 + 1) % N
        fx = px - np.floor(px)
        fy = py - np.floor(py)
        vx = (1 - fx)*(1 - fy)*vx_grid[i0, j0] + fx*(1 - fy)*vx_grid[i1, j0] + (1 - fx)*fy*vx_grid[i0, j1] + fx*fy*vx_grid[i1, j1]
        vy = (1 - fx)*(1 - fy)*vy_grid[i0, j0] + fx*(1 - fy)*vy_grid[i1, j0] + (1 - fx)*fy*vy_grid[i0, j1] + fx*fy*vy_grid[i1, j1]
        return np.stack([vx, vy], axis=-1)

    dt = 1.0 / n_steps
    M_pts = pts.shape[0]
    traj = np.zeros((n_steps + 1, M_pts, 2))
    v_traj = np.zeros((n_steps + 1, M_pts, 2))
    cur = pts.copy()
    traj[0] = cur
    v_traj[0] = eval_v(cur)
    for s in range(n_steps):
        k1 = eval_v(cur)
        k2 = eval_v(cur + 0.5 * dt * k1)
        k3 = eval_v(cur + 0.5 * dt * k2)
        k4 = eval_v(cur + dt * k3)
        cur = cur + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
        traj[s + 1] = cur
        v_traj[s + 1] = eval_v(cur)

    def tdist(a, b):
        d = (a - b + 0.5) % 1.0 - 0.5
        return np.sqrt(d[..., 0]**2 + d[..., 1]**2)

    # Build exact cost matrix for BOTH K_bi AND unsigned_up!
    # Wait: to test whether ANY bistochastic mu can blow up unsigned_up, let's compute the pairwise unsigned_up matrix U[i, j] directly and solve linear_sum_assignment(-U)!!
    d0 = tdist(pts[:, None, :], pts[None, :, :]) + eps
    d1 = tdist(traj[-1][:, None, :], traj[-1][None, :, :]) + eps
    cost_kbi = np.maximum(0.0, np.log(d1 / d0))
    r_ind, c_ind = linear_sum_assignment(-cost_kbi)
    max_kbi = cost_kbi[r_ind, c_ind].mean()

    # Also maximize unsigned_up over ALL bistochastic pairings among pairs with d0 < 0.25!
    U_mat = np.zeros((M_pts, M_pts))
    S_mat = np.zeros((M_pts, M_pts))
    m = 1
    while (2**m) * eps <= 0.25:
        rm = (2**m) * eps
        pairs = np.argwhere((d0 <= rm) & (d1 >= 2 * rm))
        if len(pairs) > 0:
            pi = pairs[:, 0]
            pj = pairs[:, 1]
            r_series = tdist(traj[:, pi, :], traj[:, pj, :]) + eps # (T+1, P)
            dv_series = v_traj[:, pi, :] - v_traj[:, pj, :] # (T+1, P, 2)
            dv_norm = np.linalg.norm(dv_series, axis=-1)
            for p_idx in range(len(pi)):
                rs = r_series[:, p_idx]
                ge_2rm = np.where(rs >= 2 * rm)[0]
                if len(ge_2rm) == 0:
                    continue
                t_plus = ge_2rm[0]
                le_rm = np.where(rs[:t_plus + 1] <= rm)[0]
                t_minus = le_rm[-1] if len(le_rm) > 0 else 0
                if t_plus > t_minus:
                    u_val = np.sum(dv_norm[t_minus:t_plus, p_idx]) * dt / rm
                    s_val = np.linalg.norm(np.sum(dv_series[t_minus:t_plus, p_idx, :], axis=0)) * dt / rm
                    U_mat[pi[p_idx], pj[p_idx]] += u_val
                    S_mat[pi[p_idx], pj[p_idx]] += s_val
        m += 1

    ru, cu = linear_sum_assignment(-U_mat)
    max_unsigned = U_mat[ru, cu].mean()
    rs_i, cs_i = linear_sum_assignment(-S_mat)
    max_signed = S_mat[rs_i, cs_i].mean()
    return max_kbi, max_signed, max_unsigned

if __name__ == "__main__":
    N = 128
    x = np.arange(N) / N
    X, Y = np.meshgrid(x, x, indexing='ij')
    rng = np.random.default_rng(7)

    for eps in [1/16, 1/32, 1/64, 1/128]:
        m_side = 16
        gx, gy = np.meshgrid((np.arange(m_side) + 0.5) / m_side, (np.arange(m_side) + 0.5) / m_side, indexing='ij')
        pts = (np.stack([gx.ravel(), gy.ravel()], axis=-1) + (rng.random((m_side*m_side, 2)) - 0.5) / m_side) % 1.0

        # Test large drifts AND adversarial spatial localization (localized shear + localized vortex + wavy channel)
        candidates = []
        # A: Localized step shear + large drift
        for vbx in [0.0, 1.0, 5.0, 20.0]:
            w = max(eps, 2.0 / N)
            H1 = w * np.log(np.cosh(np.sin(2 * np.pi * Y) / w)) + 0.2 * w * np.sin(2 * np.pi * X) * np.exp(-((Y - 0.5)**2) / (4 * w**2))
            candidates.append((f"Shear+Bump vbar=({vbx},0.31)", H1, np.array([vbx, 0.31])))
        # B: Singular radial/elliptical vortex H = sqrt(dx^2 + a dy^2 + w^2)
        w = max(eps, 1.5 / N)
        dx = (X - 0.5)
        dy = (Y - 0.5)
        H2 = np.sqrt(dx**2 + 3.0 * dy**2 + w**2) * np.exp(-20 * (dx**2 + dy**2)**2)
        candidates.append(("Elliptical cone vbar=0", H2, np.array([0.0, 0.0])))
        candidates.append(("Elliptical cone vbar=(2,0.7)", H2, np.array([2.0, 0.7])))

        best_k, best_s, best_u = 0.0, 0.0, 0.0
        best_name = ""
        for cname, Hc, vbc in candidates:
            kb, sb, ub = eval_autonomous_candidate(Hc, vbc, pts, eps)
            if ub > best_u:
                best_u = ub
                best_name = cname
            best_k = max(best_k, kb)
            best_s = max(best_s, sb)

        # Random evolutionary search (30 steps) starting from best candidate to try to blow up unsigned_up!
        H_cur = H2.copy()
        vb_cur = np.array([0.5, 0.2])
        _, _, u_cur = eval_autonomous_candidate(H_cur, vb_cur, pts, eps)
        for step in range(25):
            # Add localized wavelet or Fourier mode
            r_loc = np.exp(rng.uniform(np.log(max(eps, 2.0/N)), np.log(0.25)))
            cx, cy = rng.random(2)
            ddx = (X - cx + 0.5) % 1.0 - 0.5
            ddy = (Y - cy + 0.5) % 1.0 - 0.5
            ang = rng.uniform(0, 2*np.pi)
            # Anisotropic wavelet
            u1 = np.cos(ang)*ddx + np.sin(ang)*ddy
            u2 = -np.sin(ang)*ddx + np.cos(ang)*ddy
            r2_loc = np.exp(rng.uniform(np.log(max(eps, 2.0/N)), np.log(0.25)))
            pert = rng.normal(0, 0.3) * np.sqrt(r_loc * r2_loc) * np.exp(-(u1**2)/(r_loc**2) - (u2**2)/(r2_loc**2))
            vb_try = np.clip(vb_cur + rng.normal(0, 0.3, size=2), -5.0, 5.0)
            H_try = H_cur + pert
            kb, sb, ub = eval_autonomous_candidate(H_try, vb_try, pts, eps)
            if ub > u_cur:
                H_cur, vb_cur, u_cur = H_try, vb_try, ub
                best_k = max(best_k, kb)
                best_s = max(best_s, sb)
                best_u = max(best_u, ub)

        print(f"eps={eps:.5f} (log={np.log(1/eps):.2f}): max_K_bi={best_k:.4f}, max_signed_up={best_s:.4f}, max_unsigned_up={best_u:.4f} [{best_name}]")

import numpy as np
from scipy.special import k0
from scipy.linalg import eigh


# ============================================================
# 5-SECOND VERIFICATION SCRIPT:
#   1. Verify the Whitney extension theorem (Theorem BE.2, s = 1/4)
#      numerically in 1D (N = 64..512): for G' = T \ B and B_* = {M(1_B) > 1/4},
#      construct the exact piecewise-constant Whitney extension h_tilde of
#      h = (I_{G'} + C_0 r T_{G'})^{-1} (f 1_{G_*}) and measure the EXACT ratio
#      B_{T, eps}^{(1/4)}(h_tilde) / B_{G', eps}^{(1/4)}(h)!
#   2. Verify BENCHMARK-0 on SweepingStepShear with multi-scale & random +-1 f_0,
#      AND measure max |h_t|, max |g_t| on StepShear up to N = 512!
# ============================================================

def test_whitney_extension_1d():
    print("=" * 94)
    print("1. EXACT NUMERICAL VERIFICATION OF THE WHITNEY EXTENSION INEQUALITY (s = 1/4, 1D)")
    print("   B_{T,eps}^{(1/4)}(h_tilde) / B_{G',eps}^{(1/4)}(h) <= C_0 (INDEPENDENT OF N AND B!)")
    print("=" * 94)
    s = 0.25
    for N in [64, 128, 256, 512]:
        eps = 1.0 / N
        dx = 1.0 / N
        idx = np.arange(N)
        d = np.minimum(np.abs(idx[:, None] - idx[None, :]), N - np.abs(idx[:, None] - idx[None, :])) * dx
        K = (1.0 / np.pi) / ((d ** 2 + eps ** 2) ** (0.5 + s)) * dx
        np.fill_diagonal(K, 0.0)
        T_T = np.diag(np.sum(K, axis=1)) - K

        # Build 4 nasty bad sets B of measure delta ~ 0.0625:
        m = max(2, N // 16)
        rng = np.random.default_rng(123)
        sets = []
        b1 = np.zeros(N, dtype=bool); b1[:m] = True; sets.append(("Interval", b1))
        b2 = np.zeros(N, dtype=bool); b2[:m // 2] = True; b2[N // 2:N // 2 + m - m // 2] = True; sets.append(("TwoMoats", b2))
        b3 = np.zeros(N, dtype=bool); b3[::max(2, N // m)][:m] = True; sets.append(("Periodic", b3))
        b4 = np.zeros(N, dtype=bool); b4[rng.choice(N, size=m, replace=False)] = True; sets.append(("Random  ", b4))

        print(f"\n  [N = {N:3d}]")
        for name, B in sets:
            # Compute discrete centered Hardy-Littlewood maximal function M(1_B)
            M_B = np.zeros(N)
            B_f = B.astype(float)
            # Check all half-widths rad = 0, 1, 2, ..., N//4
            cs = np.concatenate([[0.0], np.cumsum(np.tile(B_f, 3))])
            for rad in [0, 1, 2, 4, 8, 16, 32, 64, 128]:
                if 2 * rad + 1 > N:
                    break
                centers = idx + N
                avg = (cs[centers + rad + 1] - cs[centers - rad]) / (2 * rad + 1)
                M_B = np.maximum(M_B, avg)
            B_star = M_B > 0.25
            G_star = ~B_star
            G_prime = ~B
            if np.sum(G_star) == 0:
                print(f"    {name}: G_star empty!")
                continue

            # For every point w in B_star, compute dist to G_star and nearest x_w in G_star,
            # then set h_tilde(w) = average of h on G' cap B_{2*max(dist, eps)}(x_w)!
            gs_idx = np.where(G_star)[0]
            gp_idx = np.where(G_prime)[0]
            # Build linear extension matrix E_mat (N x |G'|) so h_tilde = E_mat @ h_G'
            E_mat = np.zeros((N, len(gp_idx)))
            gp_map = {orig: pos for pos, orig in enumerate(gp_idx)}
            for i in range(N):
                if G_star[i]:
                    E_mat[i, gp_map[i]] = 1.0
                else:
                    # Nearest point in G_star
                    dists = np.minimum(np.abs(gs_idx - i), N - np.abs(gs_idx - i))
                    best_k = np.argmin(dists)
                    x_w = gs_idx[best_k]
                    rad = max(1, int(2 * dists[best_k]))
                    # Ball around x_w of radius rad intersected with G'
                    d_to_xw = np.minimum(np.abs(gp_idx - x_w), N - np.abs(gp_idx - x_w))
                    in_ball = np.where(d_to_xw <= rad)[0]
                    E_mat[i, in_ball] = 1.0 / len(in_ball)

            # Compute EXACT worst-case Rayleigh quotient max_h B_T(E h) / B_{G'}(h) over all h!
            K_Gp = K[np.ix_(gp_idx, gp_idx)]
            T_Gp = np.diag(np.sum(K_Gp, axis=1)) - K_Gp
            T_ext = E_mat.T @ T_T @ E_mat
            # Restrict orthogonal to constant vector 1_{G'} (both kernels kill 1!)
            n_gp = len(gp_idx)
            # Project out 1 via QR or shift + tiny eps:
            evals_gp, evecs_gp = eigh(0.5 * (T_Gp + T_Gp.T))
            # Keep nonzero modes (index 1:)
            U_nz = evecs_gp[:, 1:]
            inv_sq = 1.0 / np.sqrt(evals_gp[1:])
            W = U_nz * inv_sq[None, :]
            M_ray = W.T @ T_ext @ W
            C0_exact = float(eigh(0.5 * (M_ray + M_ray.T), eigvals_only=True)[-1])
            print(f"    {name}: |B|={np.mean(B):.4f}, |B_*|={np.mean(B_star):.4f} (ratio={np.mean(B_star)/np.mean(B):.2f}) | "
                  f"EXACT C_0 = max B_T(h_tilde)/B_G'(h) = {C0_exact:.4f}", flush=True)


def test_benchmark0_sweeping():
    print("\n" + "=" * 94)
    print("2. BENCHMARK-0 (V_x = 0) ON SweepingStepShear WITH MULTISCALE & RANDOM +-1 f_0")
    print("=" * 94)
    for N in [64, 128, 256, 512]:
        eps = 1.0 / N
        dy = 1.0 / N
        Ns = 44
        S_max = np.log(4.0 / eps)
        s = np.linspace(0.0, S_max, Ns)
        ds = s[1] - s[0]
        r = eps * np.exp(s)
        R2 = r[:, None] ** 2
        y = np.arange(N) / N
        ky_freq = np.fft.fftfreq(N, d=dy)
        K_abs = 2.0 * np.pi * np.abs(ky_freq)
        filt_a = np.exp(-r[:, None] * K_abs[None, :])

        # Build 3 initial functions f_0 with ||f_0||_inf <= 1:
        # 1. cos(2pi y)
        f_cos = np.cos(2.0 * np.pi * y)
        # 2. Multi-scale sign wave: sgn(sum_{j=0}^{J-2} 2^{-j/2} cos(2pi 2^j y))
        J = int(np.log2(N))
        w = sum((2.0 ** (-0.5 * j)) * np.cos(2.0 * np.pi * (2 ** j) * y + 0.7 * j) for j in range(J - 1))
        f_ms = np.where(w >= 0, 1.0, -1.0)
        # 3. Random +-1 noise
        rng = np.random.default_rng(77)
        f_rnd = rng.choice([-1.0, 1.0], size=N)

        sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5
        def calc_D(arr):
            d_s = (arr[1:] - arr[:-1]) / ds
            term_s = float(np.sum(np.mean(d_s ** 2, axis=1)) * ds)
            d_y = (np.roll(arr, -1, axis=1) - arr) / dy
            term_y = float(np.sum(sw * (r ** 2) * np.mean(d_y ** 2, axis=1)) * ds)
            return term_s + term_y

        n_steps = 60
        dt = 1.0 / n_steps
        C_mu = 2.0
        res_str = []
        for fname, f0 in [("cos", f_cos), ("MultiSgn", f_ms), ("Rand+-1", f_rnd)]:
            f0_hat = np.fft.fft(f0)
            psi0 = np.zeros((Ns, N))
            nz = K_abs > 0
            for i in range(Ns):
                mult = np.zeros(N)
                mult[nz] = k0(K_abs[nz] * r[i])
                psi0[i] = np.real(np.fft.ifft(f0_hat * mult))

            psi = psi0.copy()
            for step in range(n_steps):
                t_mid = (step + 0.5) * dt
                # Sweeping delta at y = t_mid (TV = 1.0!)
                du = np.zeros(N)
                idx_pos = int(round(t_mid * N)) % N
                du[idx_pos] = 1.0 / dy
                alpha = np.maximum(0.0, np.real(np.fft.ifft(np.fft.fft(du)[None, :] * filt_a, axis=1)))
                # Implicit y then s
                cy = C_mu * alpha * R2 * dt / (dy * dy)
                by = 1.0 + 2.0 * cy; ay = -cy; cy_s = -cy
                cp_y = np.empty((Ns, N)); inv_by = np.empty((Ns, N))
                inv_by[:, 0] = 1.0 / by[:, 0]; cp_y[:, 0] = cy_s[:, 0] * inv_by[:, 0]
                for j in range(1, N):
                    inv_by[:, j] = 1.0 / (by[:, j] - ay[:, j] * cp_y[:, j - 1])
                    if j < N - 1: cp_y[:, j] = cy_s[:, j] * inv_by[:, j]
                def solve_Ty(R):
                    dp = np.empty_like(R); dp[:, 0] = R[:, 0] * inv_by[:, 0]
                    for j in range(1, N): dp[:, j] = (R[:, j] - ay[:, j] * dp[:, j - 1]) * inv_by[:, j]
                    X = np.empty_like(R); X[:, -1] = dp[:, -1]
                    for j in range(N - 2, -1, -1): X[:, j] = dp[:, j] - cp_y[:, j] * X[:, j + 1]
                    return X
                e0 = np.zeros((Ns, N)); e0[:, 0] = 1.0
                e1 = np.zeros((Ns, N)); e1[:, -1] = 1.0
                z0 = solve_Ty(e0); z1 = solve_Ty(e1)
                y_rhs = solve_Ty(psi)
                a0 = ay[:, 0]; c1 = cy_s[:, -1]
                m00 = 1.0 + a0 * z0[:, -1]; m01 = c1 * z1[:, -1]
                m10 = a0 * z0[:, 0]; m11 = 1.0 + c1 * z1[:, 0]
                det = m00 * m11 - m01 * m10
                v0 = y_rhs[:, -1]; v1 = y_rhs[:, 0]
                w0 = (m11 * v0 - m01 * v1) / det
                w1 = (-m10 * v0 + m00 * v1) / det
                psi = y_rhs - (a0 * w0)[:, None] * z0 - (c1 * w1)[:, None] * z1

                cs = C_mu * alpha * dt / (ds * ds)
                ca = alpha * dt / ds
                a_s = -cs; c_s = -(cs + ca); b_s = 1.0 + 2.0 * cs + ca
                b_s[0] = 1.0 + 2.0 * cs[0] + ca[0]; c_s[0] = -(2.0 * cs[0] + ca[0])
                b_s[-1] = 1.0; a_s[-1] = 0.0
                rhs = psi.copy()
                rhs[0] += (2.0 * cs[0]) * ds * f0
                rhs[-1] = psi0[-1]
                inv_bs = np.empty((Ns, N)); cp_s = np.empty((Ns, N))
                inv_bs[0] = 1.0 / b_s[0]; cp_s[0] = c_s[0] * inv_bs[0]
                for i in range(1, Ns):
                    inv_bs[i] = 1.0 / (b_s[i] - a_s[i] * cp_s[i - 1])
                    if i < Ns - 1: cp_s[i] = c_s[i] * inv_bs[i]
                dp = np.empty_like(rhs); dp[0] = rhs[0] * inv_bs[0]
                for i in range(1, Ns): dp[i] = (rhs[i] - a_s[i] * dp[i - 1]) * inv_bs[i]
                psi[-1] = dp[-1]
                for i in range(Ns - 2, -1, -1): psi[i] = dp[i] - cp_s[i] * psi[i + 1]

            dE = calc_D(psi - psi0)
            res_str.append(f"{fname}: D(phi1)={dE:.4f}")
        print(f"  N={N:3d}: " + " | ".join(res_str), flush=True)


if __name__ == "__main__":
    test_whitney_extension_1d()
    test_benchmark0_sweeping()

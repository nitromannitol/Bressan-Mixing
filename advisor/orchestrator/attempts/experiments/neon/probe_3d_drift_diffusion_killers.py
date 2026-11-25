import numpy as np
from scipy.special import k0
from scipy import sparse
from scipy.sparse.linalg import splu


# ============================================================
# ADVERSARIAL KILLER SUITE FOR THE 3D HYPERBOLIC DRIFT-DIFFUSION PDE:
#   Test 1: High-k_x & matched tiny-U StepShear (U = 1/(2 kx), kx = 1..N/4)
#   Test 2: Exact Gram matrix Q_{v,eps} vs diag(alpha(0)):
#           Does Q <= C * diag(alpha(0)) hold? What is max generalized eig
#           of Q w.r.t. diag(alpha(0)) and w.r.t. diag(Hr_du(0))?
#   Test 3: Exact 2D Referee Obstruction 57(a) (Radial Vortex, rho = eps^{1/3}, eps^{1/2})
#           and Referee Obstruction 57(b) (DET-MAX lacunary bands) in full 3D!
# ============================================================

def solve_1d_exact(u_y, N, kx, h0_y, c_a=1.0, C_mu=2.0, n_steps=60, Ns=48, use_Mr=True):
    eps = 1.0 / N
    dy = 1.0 / N
    S_max = np.log(4.0 / eps)
    s = np.linspace(0.0, S_max, Ns)
    ds = s[1] - s[0]
    r = eps * np.exp(s)
    R2 = r[:, None] ** 2
    ky_freq = np.fft.fftfreq(N, d=dy)
    K2_y = (2.0 * np.pi * ky_freq) ** 2
    lam_x = 2.0 * np.pi * kx
    K_tot = np.sqrt(lam_x ** 2 + K2_y)

    h0_hat = np.fft.fft(h0_y)
    psi0 = np.zeros((Ns, N), dtype=np.complex128)
    for i in range(Ns):
        mult = np.zeros(N)
        nz = K_tot > 0
        mult[nz] = k0(K_tot[nz] * r[i])
        psi0[i] = np.fft.ifft(h0_hat * mult)

    u_hat = np.fft.fft(u_y)
    filt = np.exp(-0.5 * R2 * K2_y[None, :])
    Vx = np.real(np.fft.ifft(u_hat[None, :] * filt, axis=1))
    dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt, axis=1))
    dVx_ds = np.real(np.fft.ifft(u_hat[None, :] * (-R2 * K2_y[None, :]) * filt, axis=1))
    dVx_dr = dVx_ds / r[:, None]

    du_abs = np.abs(np.roll(u_y, -1) - u_y) / dy
    du_hat = np.fft.fft(du_abs)
    Hr_du = np.maximum(0.0, np.real(np.fft.ifft(du_hat[None, :] * filt, axis=1)))
    alpha = c_a * (0.5 * np.sqrt(dVx_dy ** 2 + 1e-12) + (Hr_du if use_Mr else 0.0))
    S_rate = np.abs(dVx_dy) + np.abs(dVx_dr) + (Hr_du if use_Mr else 0.0)

    M = Ns * N
    R_list, C_list, V_list = [], [], []
    def push(rr, cc, vv):
        R_list.append(rr); C_list.append(cc); V_list.append(vv)

    j = np.arange(N)
    gam0 = C_mu * S_rate[0]
    diag0 = -1j * lam_x * Vx[0] + gam0 * (-2.0 / (ds * ds) - 2.0 * R2[0] / (dy * dy) - R2[0] * (lam_x ** 2))
    push(j, j, diag0)
    push(j, N + j, gam0 * (2.0 / (ds * ds)))
    push(j, (j + 1) % N, gam0 * (R2[0] / (dy * dy)))
    push(j, (j - 1) % N, gam0 * (R2[0] / (dy * dy)))

    ii = np.arange(1, Ns - 1)[:, None]
    jj = np.arange(N)[None, :]
    row_int = (ii * N + jj).ravel()
    gam_int = (C_mu * S_rate[1:-1]).ravel()
    alp_int = alpha[1:-1].ravel()
    vx_int = Vx[1:-1].ravel()
    r2_int = np.broadcast_to(R2[1:-1], (Ns - 2, N)).ravel()

    diag_int = -1j * lam_x * vx_int + gam_int * (-2.0 / (ds * ds) - 2.0 * r2_int / (dy * dy) - r2_int * (lam_x ** 2))
    push(row_int, row_int, diag_int)
    push(row_int, ((ii + 1) * N + jj).ravel(), gam_int / (ds * ds) + alp_int / (2.0 * ds))
    push(row_int, ((ii - 1) * N + jj).ravel(), gam_int / (ds * ds) - alp_int / (2.0 * ds))
    push(row_int, (ii * N + (jj + 1) % N).ravel(), gam_int * r2_int / (dy * dy))
    push(row_int, (ii * N + (jj - 1) % N).ravel(), gam_int * r2_int / (dy * dy))

    L = sparse.csc_matrix((np.concatenate(V_list), (np.concatenate(R_list), np.concatenate(C_list))), shape=(M, M))
    I_mat = sparse.eye(M, format='csc', dtype=np.complex128)
    dt = 1.0 / n_steps
    theta = 0.5
    lu = splu(I_mat - theta * dt * L)
    A_rhs = I_mat + (1.0 - theta) * dt * L

    sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5
    def calc_D(arr):
        d_s = (arr[1:] - arr[:-1]) / ds
        term_s = float(np.sum(np.mean(np.abs(d_s) ** 2, axis=1)) * ds)
        d_y = (np.roll(arr, -1, axis=1) - arr) / dy
        term_x = float(np.sum(sw * (r ** 2) * np.mean(np.abs(d_y) ** 2 + (lam_x ** 2) * np.abs(arr) ** 2, axis=1)) * ds)
        return term_s + term_x

    E0 = calc_D(psi0) - 2.0 * float(np.real(np.mean(np.conj(h0_y) * psi0[0])))
    psi = psi0.copy()
    u_int = np.zeros(N)
    src_coef = gam0 * (2.0 / ds) - alpha[0]

    for _ in range(n_steps):
        f_old = h0_y * np.exp(-1j * lam_x * u_int)
        u_int = u_int + u_y * dt
        f_new = h0_y * np.exp(-1j * lam_x * u_int)
        rhs_vec = A_rhs.dot(psi.ravel())
        rhs_vec[:N] += dt * src_coef * (0.5 * f_old + 0.5 * f_new)
        psi = lu.solve(rhs_vec).reshape((Ns, N))

    f1 = h0_y * np.exp(-1j * lam_x * u_int)
    E1 = calc_D(psi) - 2.0 * float(np.real(np.mean(np.conj(f1) * psi[0])))
    return E1 - E0, alpha[0], Hr_du[0]


def build_exact_gram_1d(u_y, N, kx, c_a=1.0, C_mu=2.0, n_steps=40, Ns=36, use_Mr=True):
    """Build exact N x N Hermitian Gram matrix Q of E_AY1(1; f0) - E_AY1(0; f0) in y-space."""
    eps = 1.0 / N
    dy = 1.0 / N
    S_max = np.log(4.0 / eps)
    s = np.linspace(0.0, S_max, Ns)
    ds = s[1] - s[0]
    r = eps * np.exp(s)
    R2 = r[:, None] ** 2
    ky_freq = np.fft.fftfreq(N, d=dy)
    K2_y = (2.0 * np.pi * ky_freq) ** 2
    lam_x = 2.0 * np.pi * kx
    K_tot = np.sqrt(lam_x ** 2 + K2_y)

    u_hat = np.fft.fft(u_y)
    filt = np.exp(-0.5 * R2 * K2_y[None, :])
    Vx = np.real(np.fft.ifft(u_hat[None, :] * filt, axis=1))
    dVx_dy = np.real(np.fft.ifft(u_hat[None, :] * (1j * 2.0 * np.pi * ky_freq[None, :]) * filt, axis=1))
    dVx_ds = np.real(np.fft.ifft(u_hat[None, :] * (-R2 * K2_y[None, :]) * filt, axis=1))
    dVx_dr = dVx_ds / r[:, None]
    du_abs = np.abs(np.roll(u_y, -1) - u_y) / dy
    du_hat = np.fft.fft(du_abs)
    Hr_du = np.maximum(0.0, np.real(np.fft.ifft(du_hat[None, :] * filt, axis=1)))
    alpha = c_a * (0.5 * np.sqrt(dVx_dy ** 2 + 1e-12) + (Hr_du if use_Mr else 0.0))
    S_rate = np.abs(dVx_dy) + np.abs(dVx_dr) + (Hr_du if use_Mr else 0.0)

    M = Ns * N
    R_list, C_list, V_list = [], [], []
    def push(rr, cc, vv):
        R_list.append(rr); C_list.append(cc); V_list.append(vv)

    j = np.arange(N)
    gam0 = C_mu * S_rate[0]
    diag0 = -1j * lam_x * Vx[0] + gam0 * (-2.0 / (ds * ds) - 2.0 * R2[0] / (dy * dy) - R2[0] * (lam_x ** 2))
    push(j, j, diag0)
    push(j, N + j, gam0 * (2.0 / (ds * ds)))
    push(j, (j + 1) % N, gam0 * (R2[0] / (dy * dy)))
    push(j, (j - 1) % N, gam0 * (R2[0] / (dy * dy)))

    ii = np.arange(1, Ns - 1)[:, None]
    jj = np.arange(N)[None, :]
    row_int = (ii * N + jj).ravel()
    gam_int = (C_mu * S_rate[1:-1]).ravel()
    alp_int = alpha[1:-1].ravel()
    vx_int = Vx[1:-1].ravel()
    r2_int = np.broadcast_to(R2[1:-1], (Ns - 2, N)).ravel()
    diag_int = -1j * lam_x * vx_int + gam_int * (-2.0 / (ds * ds) - 2.0 * r2_int / (dy * dy) - r2_int * (lam_x ** 2))
    push(row_int, row_int, diag_int)
    push(row_int, ((ii + 1) * N + jj).ravel(), gam_int / (ds * ds) + alp_int / (2.0 * ds))
    push(row_int, ((ii - 1) * N + jj).ravel(), gam_int / (ds * ds) - alp_int / (2.0 * ds))
    push(row_int, (ii * N + (jj + 1) % N).ravel(), gam_int * r2_int / (dy * dy))
    push(row_int, (ii * N + (jj - 1) % N).ravel(), gam_int * r2_int / (dy * dy))

    L = sparse.csc_matrix((np.concatenate(V_list), (np.concatenate(R_list), np.concatenate(C_list))), shape=(M, M))
    I_mat = sparse.eye(M, format='csc', dtype=np.complex128)
    dt = 1.0 / n_steps
    lu = splu(I_mat - 0.5 * dt * L)
    A_rhs = I_mat + 0.5 * dt * L

    # Initial basis: N unit impulses (scaled by 1, so f0 = e_k)
    H0 = np.eye(N, dtype=np.complex128)
    H0_hat = np.fft.fft(H0, axis=0)  # (N_freq, N_basis)
    Psi0 = np.zeros((Ns, N, N), dtype=np.complex128)
    for i in range(Ns):
        mult = np.zeros(N)
        nz = K_tot > 0
        mult[nz] = k0(K_tot[nz] * r[i])
        Psi0[i] = np.fft.ifft(H0_hat * mult[:, None], axis=0)

    Psi = Psi0.reshape((M, N)).copy()
    u_int = np.zeros(N)
    src_coef = gam0 * (2.0 / ds) - alpha[0]

    for _ in range(n_steps):
        F_old = H0 * np.exp(-1j * lam_x * u_int)[:, None]
        u_int = u_int + u_y * dt
        F_new = H0 * np.exp(-1j * lam_x * u_int)[:, None]
        RHS = A_rhs.dot(Psi)
        RHS[:N, :] += (dt * src_coef)[:, None] * (0.5 * F_old + 0.5 * F_new)
        Psi = lu.solve(RHS)

    Psi1 = Psi.reshape((Ns, N, N))
    F1 = H0 * np.exp(-1j * lam_x * u_int)[:, None]

    sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5
    def gram_E(P, F):
        d_s = (P[1:] - P[:-1]) / ds
        G_s = np.einsum('ijk,ijl->kl', np.conj(d_s), d_s) * (ds / N)
        d_y = (np.roll(P, -1, axis=1) - P) / dy
        w = (sw * (r ** 2))[:, None]
        G_x = (np.einsum('ij,ijk,ijl->kl', w, np.conj(d_y), d_y) +
               (lam_x ** 2) * np.einsum('ij,ijk,ijl->kl', w, np.conj(P), P)) * (ds / N)
        B = np.einsum('jk,jl->kl', np.conj(F), P[0]) / N
        G = G_s + G_x - B - np.conj(B.T)
        return 0.5 * (G + np.conj(G.T))

    Q = gram_E(Psi1, F1) - gram_E(Psi0, H0)
    return Q, alpha[0], Hr_du[0]


def main():
    print("=" * 94)
    print("TEST 1: HIGH-kx & MATCHED TINY-U StepShear (U = 1/(2 kx) AND fixed U = 0.25)")
    print("=" * 94)
    for N in [128, 256]:
        y = np.arange(N) / N - 0.5
        print(f"\n  [N = {N}, eps = 1/{N}, alpha = 0.5|dVx_dy| + Hr_du, C_mu = 2.0]")
        print("  (a) Matched tiny-U step shear U = 1/(2 kx), TV = 2U:")
        for kx in [1, 2, 4, 8, 16, 32, 64]:
            if kx >= N // 2:
                continue
            U = 0.5 / kx
            u = U * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
            dE, _, _ = solve_1d_exact(u, N, kx, np.ones(N, dtype=np.complex128), c_a=1.0, C_mu=2.0, n_steps=60, Ns=48, use_Mr=True)
            print(f"      kx={kx:3d}, U={U:.5f} (TV={2*U:.5f}): dE={dE:+.5f}, dE/TV={dE/(2*U):.4f}")
        print("  (b) Fixed U = 0.25 (TV = 0.5), varying high kx:")
        u_fix = 0.25 * ((y >= 0.0) & (y < 0.5)).astype(np.float64)
        for kx in [1, 2, 4, 8, 16, 32, 64]:
            if kx >= N // 2:
                continue
            dE, _, _ = solve_1d_exact(u_fix, N, kx, np.ones(N, dtype=np.complex128), c_a=1.0, C_mu=2.0, n_steps=60, Ns=48, use_Mr=True)
            print(f"      kx={kx:3d}, U=0.25 (TV=0.5): dE={dE:+.5f}, dE/TV={dE/0.5:.4f}")

    print("\n" + "=" * 94)
    print("TEST 2: WEIGHTED OPERATOR BOUND Q_{v,eps} <= C * diag(mu) (ROUTE B DIAGNOSTIC!)")
    print("=" * 94)
    for N in [64, 128]:
        y = np.arange(N) / N - 0.5
        gamma = np.sqrt(1.0 / N)
        kx_obs = max(1, int(round(0.25 / gamma)))
        cases = [
            ("StepShear(U=0.25,kx=1)", 0.25 * ((y >= 0.0) & (y < 0.5)).astype(float), 1),
            ("StepShear(U=0.05,kx=10)", 0.05 * ((y >= 0.0) & (y < 0.5)).astype(float), 10),
            ("StepShear(U=0.25,kx=0)", 0.25 * ((y >= 0.0) & (y < 0.5)).astype(float), 0),
            ("Ramp_Obs63(kx_obs)", 0.5 * (1.0 + np.tanh(np.sin(2*np.pi*y)/(2*np.pi*gamma))), kx_obs),
        ]
        # Cantor-like 1D staircase
        u_c = np.zeros(N)
        for j in range(N):
            t = j / N
            val = 0.0; w = 0.5
            for _ in range(6):
                if t < 1/3: t *= 3
                elif t > 2/3: val += w; t = (t - 2/3) * 3
                else: val += 0.5 * w; break
                w *= 0.5
            u_c[j] = 0.5 * val
        cases.append(("Cantor1D(kx=1)", u_c, 1))

        print(f"\n  [N = {N}] Testing max generalized eig lambda_max(Q, diag(mu)/N) where mu = alpha(0) + eta:")
        for name, u, kx in cases:
            TV = float(np.sum(np.abs(np.roll(u, -1) - u)))
            Q, alp0, hr0 = build_exact_gram_1d(u, N, kx, c_a=1.0, C_mu=2.0, n_steps=40, Ns=36, use_Mr=True)
            # Also compute un-weighted max eig (on L^2 = 1, i.e., sum |f|^2 / N = 1 => Q_L2 = N * Q)
            evals_L2 = np.linalg.eigvalsh(N * Q)
            lam_L2 = float(evals_L2[-1])

            # Check generalized eig w.r.t. w_j = alpha(0)_j / N (with tiny floor 1e-6 * TV / N to avoid /0)
            w_alp = (alp0 + 1e-3 * TV) / N
            inv_sq = 1.0 / np.sqrt(w_alp)
            M_gen = (inv_sq[:, None] * Q) * inv_sq[None, :]
            lam_alp = float(np.linalg.eigvalsh(0.5 * (M_gen + M_gen.conj().T))[-1])

            # Check w.r.t. wider-mollified weight M_wide = int_eps^1 (H_r * |u'|) dr/r ? No, that has log N mass!
            # Check w.r.t. Cauchy/Poisson weight K_eps * |u'| (mass = O(TV) in 1D: 1/(eps + |y|)? No, that's log N.
            # Try H_{2eps} and (1 + |y|/eps)^{-2} / (2 eps) which HAS O(1) L^1 norm!
            yy = np.minimum(np.arange(N) / N, 1.0 - np.arange(N) / N)
            ker_cauchy2 = 1.0 / (1.0 + (yy / (1.0 / N)) ** 2)
            ker_cauchy2 /= np.sum(ker_cauchy2) / N
            du_abs = np.abs(np.roll(u, -1) - u) * N
            c2_du = np.real(np.fft.ifft(np.fft.fft(du_abs) * np.fft.fft(ker_cauchy2))) / N
            w_c2 = (c2_du + 1e-3 * TV) / N
            inv_c2 = 1.0 / np.sqrt(w_c2)
            M_c2 = (inv_c2[:, None] * Q) * inv_c2[None, :]
            lam_c2 = float(np.linalg.eigvalsh(0.5 * (M_c2 + M_c2.conj().T))[-1])

            # Also check nuclear-style bound: trace of Q_+ = sum(max(0, eig))!
            # Wait: for Q_L2 = N*Q, Tr(Q_+) = sum_i max(0, eig_i(Q)) = min_{Q <= M} Tr(M) <= sum mu_j?
            # Careful: min_{Q <= diag(mu)} sum mu_j is DIFFERENT from Tr(Q_+)!
            # Estimate min_{Q <= diag(mu)} sum(mu) via iterative multiplicative-weights / SDP dual!
            # Maximize Tr(Q X) s.t. X >= 0, diag(X) = 1 (complex Goemans-Williamson / Grothendieck SDP!)
            # Simple projected gradient on Cholesky factor V (N x r, row norms = 1): X = V V^*
            rng = np.random.default_rng(42)
            V = rng.standard_normal((N, min(16, N))) + 1j * rng.standard_normal((N, min(16, N)))
            V /= np.linalg.norm(V, axis=1, keepdims=True)
            best_sdp = 0.0
            for it in range(150):
                G = Q @ V
                # Step along gradient + normalize rows
                V_new = V + 0.5 * G / (np.linalg.norm(G) + 1e-12)
                V_new /= np.linalg.norm(V_new, axis=1, keepdims=True)
                val = float(np.real(np.sum(np.conj(V_new) * (Q @ V_new))))
                if val > best_sdp:
                    best_sdp = val
                V = V_new

            print(f"    {name:24s} (TV={TV:.3f}): L2_max={lam_L2/TV:.3f} | "
                  f"SDP/TV={best_sdp/TV:.3f} | eig(Q,alp0)={lam_alp:.3f} | eig(Q,c2)={lam_c2:.3f}")


if __name__ == "__main__":
    main()

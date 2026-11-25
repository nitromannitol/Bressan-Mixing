import numpy as np
import math

def build_L_matrix(n):
    """Build exact N x N symmetric matrix for L_eps = 0.5 * log((1 - Delta) / (1 - eps^2 Delta))
    on T_n^2 (N = n^2), normalized so <L_eps f, f> = (1/N) sum_{x} f(x) (L_eps f)(x) = sum_k w(k) |f_hat(k)|^2.
    Here matrix L_mat satisfies f^T L_mat f / N = Q_eps(f), i.e., L_mat = F^* diag(w) F (unitary 2D DFT)."""
    kx = np.fft.fftfreq(n) * n
    ky = np.fft.fftfreq(n) * n
    KX, KY = np.meshgrid(kx, ky, indexing='ij')
    k2 = (2.0 * np.pi)**2 * (KX**2 + KY**2)
    eps = 1.0 / n
    w = 0.5 * np.log((1.0 + k2) / (1.0 + (eps**2) * k2))
    w[0, 0] = 0.0
    # Compute translation-invariant kernel K(dx, dy) = ifft2(w).real
    K = np.fft.ifft2(w).real
    N = n * n
    idx = np.arange(N)
    ix = idx // n
    iy = idx % n
    dx = (ix[:, None] - ix[None, :]) % n
    dy = (iy[:, None] - iy[None, :]) % n
    L_mat = K[dx, dy]
    # Symmetrize numerically
    L_mat = 0.5 * (L_mat + L_mat.T)
    return L_mat, w

def perm_to_index(px, py):
    n = px.shape[0]
    return (px * n + py).reshape(-1)

def compute_T_matrix(L_mat, px, py):
    """T = U_W^* L_eps U_W - L_eps, where (U_W f)[W(u)] = f[u], so (U_W^* L U_W)_{u, w} = L_{W(u), W(w)}."""
    p = perm_to_index(px, py)
    return L_mat[np.ix_(p, p)] - L_mat

def solve_sdp_certified(T, n_iters=600, rank=16, rng=None):
    """Compute certified primal lower bound (P >= 0, diag(P) = 1) and certified dual upper bound
    (mu >= 0, T <= diag(mu)) for S_eps(W) = (1/N) inf { sum mu_i : mu >= 0, T <= diag(mu) }."""
    N = T.shape[0]
    if rng is None:
        rng = np.random.default_rng(7)

    # 1. Primal: maximize (1/N) tr(T V^T V) over V in R^{r x N} with ||V[:, i]||_2 = 1 (elliptope)
    r = min(rank, N)
    V = rng.standard_normal((r, N))
    V /= np.linalg.norm(V, axis=0, keepdims=True)
    # Also seed first few rows with top eigenvectors of T
    evals, evecs = np.linalg.eigh(T)
    k_top = min(4, r)
    V[:k_top, :] = evecs[:, -k_top:].T
    V /= np.maximum(np.linalg.norm(V, axis=0, keepdims=True), 1e-12)

    lr_p = 0.5 / max(float(evals[-1]), 1.0)
    best_primal = -1e9
    for it in range(n_iters):
        # Grad wrt V is 2 V T (since tr(T V^T V) = tr(V T V^T))
        G = V @ T
        # Project onto tangent space of unit spheres: G_i <- G_i - <G_i, V_i> V_i
        proj = np.sum(G * V, axis=0, keepdims=True)
        G_tan = G - proj * V
        V_new = V + lr_p * G_tan
        V_new /= np.maximum(np.linalg.norm(V_new, axis=0, keepdims=True), 1e-12)
        val = float(np.sum((V_new @ T) * V_new)) / N
        if val > best_primal:
            best_primal = val
            V = V_new
            lr_p = min(lr_p * 1.05, 5.0)
        else:
            lr_p *= 0.5
            if lr_p < 1e-8:
                break

    # Notice: at a local/global optimum V on the elliptope, Lagrange multiplier is
    # mu_i = (V T)_{:, i} . V_{:, i} = sum_j T_{ij} <V_i, V_j> !
    # Use this KKT multiplier (clamped >= 0) as warm start for exact dual optimization!
    mu_kkt = np.maximum(0.0, np.sum((V @ T) * V, axis=0))
    lam_max = float(np.linalg.eigvalsh(T - np.diag(mu_kkt))[-1])
    mu_best = mu_kkt + max(0.0, lam_max)
    best_dual = float(np.mean(mu_best))

    # Refine dual via subgradient descent on f(mu) = mean(mu) + max(0, eigmax(T - diag(mu)))
    mu = mu_kkt.copy()
    step0 = max(best_dual, 0.5)
    for it in range(1, 350):
        # Exact top eigenpair of T - diag(mu)
        ev, ec = np.linalg.eigh(T - np.diag(mu))
        lmax = float(ev[-1])
        # Certified feasible point: mu + max(0, lmax)
        cert_val = float(np.mean(mu)) + max(0.0, lmax)
        if cert_val < best_dual:
            best_dual = cert_val
        if best_dual - best_primal < 1e-3:
            break
        # Subgradient of (1/N) sum mu_i + alpha * max(0, lmax)
        # To stay feasible/balanced, update mu using top eigvec u: d(lmax)/d(mu_i) = -u_i^2
        u = ec[:, -1]
        step = step0 / math.sqrt(it)
        if lmax > 0:
            # Push mu up where u^2 is large, down uniformly
            grad_mu = (1.0 / N) - 2.0 * (u ** 2)
        else:
            grad_mu = np.full(N, 1.0 / N)
        mu = np.maximum(0.0, mu - step * N * grad_mu)

    # Also compute scalar L^infty lower bound (rank 1)
    f_scal = np.where(V[0] >= 0, 1.0, -1.0)
    # quick steepest ascent from top eigvec
    for seed_v in [evecs[:, -1], V[0]]:
        f = np.sign(seed_v)
        f[f == 0] = 1.0
        for _ in range(50):
            g = T @ f
            f_new = np.where(g >= 0, 1.0, -1.0)
            if np.array_equal(f_new, f):
                break
            f = f_new
        val_s = float(f @ (T @ f)) / N
        if val_s > float(f_scal @ (T @ f_scal)) / N:
            f_scal = f
    scalar_lb = float(f_scal @ (T @ f_scal)) / N

    return scalar_lb, best_primal, best_dual

def verify_1d_shear_operator_theorem(n, g, L_mat):
    """Directly verify our 8-line analytical theorem:
    U_W^* L_eps U_W - L_eps <= diag(mu) where mu(y) uses exact 1D maximal function of g'."""
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    px = (X + g[Y]) % n
    py = Y.copy()
    T = compute_T_matrix(L_mat, px, py)

    # Compute exact discrete one-sided Hardy-Littlewood maximal functions M_+ and M_- of |dg|
    # Periodic forward difference dg[y] = |g[(y+1)%n] - g[y]| (cyclic jump on torus Z/nZ!)
    def cyc_diff(a, b, n):
        d = (a - b) % n
        return min(d, n - d)
    dg = np.array([cyc_diff(int(g[(y + 1) % n]), int(g[y]), n) for y in range(n)], dtype=np.float64)
    # Note: in torus coordinates [0, 1), g_cont(y) = g(y)/n, dy = 1/n, so |g_cont'| = dg!
    # Check TV(g_cont) = sum(dg) / n
    tv = float(np.sum(dg)) / n
    M_plus = np.zeros(n)
    M_minus = np.zeros(n)
    for y in range(n):
        s_p = 0.0
        s_m = 0.0
        for L in range(1, n + 1):
            s_p += dg[(y + L - 1) % n]
            s_m += dg[(y - L) % n]
            M_plus[y] = max(M_plus[y], s_p / L)
            M_minus[y] = max(M_minus[y], s_m / L)

    def psi_pt(m):
        return np.where(m <= 1.0, m, 1.0 + np.log(np.maximum(m, 1.0)))

    # Analytical bound from Theorem AV.1: mu_an(y) = 2 * (psi_pt(M_plus) + psi_pt(M_minus))
    # (extra factor 2 absorbs discrete-vs-continuous periodic kernel tail)
    mu_1d = 2.0 * (psi_pt(M_plus) + psi_pt(M_minus))
    mu_2d = np.repeat(mu_1d[None, :], n, axis=0).reshape(-1)
    eigmax_err = float(np.linalg.eigvalsh(T - np.diag(mu_2d))[-1])
    return tv, float(np.mean(mu_2d)), eigmax_err

def make_minibox_cat(n, m_rounds):
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    px, py = X.copy(), Y.copy()
    s = max(4, int(round(n / math.sqrt(m_rounds))))
    mask = (px < s) & (py < s)
    bx, by = px[mask].copy(), py[mask].copy()
    for _ in range(m_rounds):
        bx, by = (bx + by) % s, (bx + 2 * by) % s
    px[mask], py[mask] = bx, by
    return px, py, 4.0 * m_rounds * (s * s) / float(n * n)

def make_obs58_stage(n, k):
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    J = int(round(math.log2(n)))
    s = max(2, n // (2 ** k))
    bx = (X // s) * s
    lx = X - bx
    b1 = (Y >> (J - k)) & 1
    b2 = (Y >> (J - k - 1)) & 1
    swap = (b1 != b2)
    py_sw = Y ^ (swap.astype(np.int64) << (J - k)) ^ (swap.astype(np.int64) << (J - k - 1))
    px_sw = np.where(swap, bx + (s - 1 - lx), X)
    return px_sw, py_sw

def make_radial_vortex_perm(n, turns=2.0):
    """Exact discrete area-preserving approximation of a 2D radial vortex via concentric ring rotations."""
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    px, py = X.copy(), Y.copy()
    cx, cy = (n - 1) / 2.0, (n - 1) / 2.0
    # Group cells into concentric square rings (exact area-preserving cyclic shifts along each ring!)
    half = n // 2
    for r in range(1, half):
        # Ring of radius r around center: perimeter cells of [half-r, half+r-1]^2
        lo, hi = half - r, half + r - 1
        ring = []
        for x in range(lo, hi + 1):
            ring.append((x, lo))
        for y in range(lo + 1, hi + 1):
            ring.append((hi, y))
        for x in range(hi - 1, lo - 1, -1):
            ring.append((x, hi))
        for y in range(hi - 1, lo, -1):
            ring.append((lo, y))
        L = len(ring)
        # Smooth angular velocity omega(r) = turns * (1 - r/half)^2
        shift = int(round(turns * ((1.0 - r / float(half)) ** 2) * L)) % L
        for idx_i, (x0, y0) in enumerate(ring):
            x1, y1 = ring[(idx_i + shift) % L]
            px[x0, y0] = x1
            py[x0, y0] = y1
    return px, py

def main():
    rng = np.random.default_rng(2026)
    print("=== Exact Certified SDP Probe of S_eps(W) = inf { int mu : U_W^* L_eps U_W - L_eps <= M_mu } ===")
    for n in [8, 16]:
        L_mat, w = build_L_matrix(n)
        X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
        J = int(round(math.log2(n)))
        print(f"\n--- Grid n={n} (N={n*n}, log n={math.log(n):.2f}) ---")

        # 1. Verify 8-line 1D shear operator inequality rigorously
        g_step = np.where(np.arange(n) < n // 2, n // 2, 0)
        tv_s, mean_mu_s, err_s = verify_1d_shear_operator_theorem(n, g_step, L_mat)
        # Cantor-like concentrated 1D shear
        g_cant = np.zeros(n, dtype=np.int64)
        g_cant[0:n//4] = np.linspace(0, n//2, n//4, dtype=np.int64)
        g_cant[n//4:] = n//2
        tv_c, mean_mu_c, err_c = verify_1d_shear_operator_theorem(n, g_cant, L_mat)
        print(f"  [8-Line 1D Theorem Check] StepShear(TV={tv_s:.2f}): int(mu_an)={mean_mu_s:.3f}, max_eig(T - M_mu)={err_s:+.5f}")
        print(f"  [8-Line 1D Theorem Check] ConcShear(TV={tv_c:.2f}): int(mu_an)={mean_mu_c:.3f}, max_eig(T - M_mu)={err_c:+.5f}")

        # 2. Certified SDP on benchmark flows
        flows = []
        flows.append(("StepShear(c=1)", (X + g_step[Y]) % n, Y))
        flows.append(("ArnoldCat(c=2)", (X + Y) % n, (X + 2 * Y) % n))
        px_mb, py_mb, c_mb = make_minibox_cat(n, J)
        flows.append((f"MiniBoxCat(m={J},c={c_mb:.1f})", px_mb, py_mb))
        px_v, py_v = make_radial_vortex_perm(n, turns=1.5)
        flows.append(("RadialVortex(2D)", px_v, py_v))
        px_o1, py_o1 = make_obs58_stage(n, max(1, J // 2))
        flows.append((f"Obs58-1stage(k={max(1, J//2)})", px_o1, py_o1))

        # Full Obs 58
        pxA, pyA = X.copy(), Y.copy()
        for k in range(1, J):
            pkx, pky = make_obs58_stage(n, k)
            pxA, pyA = pkx[pxA, pyA], pky[pxA, pyA]
        flows.append((f"Obs58-ALL({J-1}st)", pxA, pyA))

        # 2D 6-stage random H/V shears (cost ~ 1.5)
        pxR, pyR = X.copy(), Y.copy()
        for st in range(6):
            a, b_idx = sorted(rng.choice(n, 2, replace=False))
            sh = np.zeros(n, dtype=np.int64)
            sh[a:b_idx] = max(1, n // 8)
            if st % 2 == 0:
                pxR = (pxR + sh[pyR]) % n
            else:
                pyR = (pyR + sh[pxR]) % n
        flows.append(("6-stageRand(c=1.5)", pxR, pyR))

        for name, px, py in flows:
            T = compute_T_matrix(L_mat, px, py)
            sc, pr, du = solve_sdp_certified(T, n_iters=500, rank=min(24, n*n), rng=rng)
            print(f"  {name:22s}: scalar_LB={sc:.4f} | SDP_primal_LB={pr:.4f} <= S_eps <= SDP_dual_UB={du:.4f} (ratio SDP/scal={du/max(sc,1e-6):.2f})")

if __name__ == "__main__":
    main()

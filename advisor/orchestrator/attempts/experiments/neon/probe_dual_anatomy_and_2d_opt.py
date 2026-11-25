import numpy as np
import math
from scipy.optimize import linear_sum_assignment

def torus_dist_vec(x1, y1, x2, y2):
    dx = np.abs(x1 - x2)
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(y1 - y2)
    dy = np.minimum(dy, 1.0 - dy)
    return np.sqrt(dx * dx + dy * dy)

def build_L_mat(n):
    N = n * n
    idx = np.arange(N)
    ix = idx // n
    iy = idx % n
    dx = (ix[:, None] - ix[None, :]) % n
    dy = (iy[:, None] - iy[None, :]) % n
    kx = np.fft.fftfreq(n) * n
    ky = np.fft.fftfreq(n) * n
    KX, KY = np.meshgrid(kx, ky, indexing='ij')
    k2 = (2.0 * np.pi)**2 * (KX**2 + KY**2)
    eps = 1.0 / float(n)
    w = 0.5 * np.log((1.0 + k2) / (1.0 + (eps**2) * k2))
    w[0, 0] = 0.0
    K = np.fft.ifft2(w).real
    L_mat = K[dx, dy]
    return 0.5 * (L_mat + L_mat.T)

def exact_all_shell_L85_vec(d0, d1, eps, q=0.85):
    N = d0.shape[0]
    u0 = d0[0]
    shells = np.unique(np.round(u0[(u0 > 0) & (u0 <= 0.25 + 1e-12)], 12))
    L85 = np.ones(N)
    for r in shells:
        mask = (d0 <= r + 1e-12)
        m = int(np.sum(mask[0]))
        k_exceed = int(math.floor((1.0 - q) * m + 1e-12))
        idx_ord = m - 1 - k_exceed
        vals = ((d1[mask].reshape(N, m)) + eps) / (r + eps)
        kth = np.partition(vals, idx_ord, axis=1)[:, idx_ord]
        L85 = np.maximum(L85, kth)
    return np.log(L85)

def exact_sdp_S_eps_and_mu(p, L_mat):
    T = L_mat[np.ix_(p, p)] - L_mat
    N = T.shape[0]
    rng = np.random.default_rng(7)
    r = min(20, N)
    V = rng.standard_normal((r, N))
    evals, evecs = np.linalg.eigh(T)
    V[:6, :] = evecs[:, -6:].T
    V /= np.maximum(np.linalg.norm(V, axis=0, keepdims=True), 1e-12)
    lr = 0.5 / max(float(evals[-1]), 1.0)
    best_p = -1e9
    for _ in range(500):
        G = V @ T
        G_tan = G - np.sum(G * V, axis=0, keepdims=True) * V
        Vn = V + lr * G_tan
        Vn /= np.maximum(np.linalg.norm(Vn, axis=0, keepdims=True), 1e-12)
        val = float(np.sum((Vn @ T) * Vn)) / N
        if val > best_p:
            best_p = val
            V = Vn
            lr = min(lr * 1.05, 5.0)
        else:
            lr *= 0.5
            if lr < 1e-8:
                break
    mu_kkt = np.maximum(0.0, np.sum((V @ T) * V, axis=0))
    lmax = float(np.linalg.eigvalsh(T - np.diag(mu_kkt))[-1])
    best_d = float(np.mean(mu_kkt)) + max(0.0, lmax)
    return best_p, best_d, mu_kkt + max(0.0, lmax), T

def exact_K_eps_and_dual_g(d0, d1, eps):
    """Solve exact K_eps via Hungarian + compute tight symmetric Kantorovich dual g*(u) >= 0 with g(u)+g(w) >= C(u,w)."""
    C = np.maximum(0.0, np.log((d1 + eps) / (d0 + eps)))
    N = C.shape[0]
    r, c = linear_sum_assignment(-C)
    K_val = float(np.mean(C[r, c]))
    # Compute exact optimal symmetric dual via Bellman-Ford / Sinkhorn-like dual ascent on g(u)+g(w) >= C(u,w)
    # Specifically, exact LP dual from matching (r, c): on bipartite graph with edge weights C[i, j],
    # primal matching has c[i] = match of i. Finding u_i + v_j >= C[i, j] with u_i + v_{c[i]} = C[i, c[i]]:
    # Build directed residual graph on {0..N-1} with edge j -> i of weight C[i, c[j]] - C[j, c[j]]?
    # Better: simple exact Bellman-Ford on u_i - u_j >= C[i, c[j]] - C[j, c[j]] (longest paths, guaranteed no positive cycle!).
    # Wait: u_i + v_{c[j]} >= C[i, c[j]] and u_j + v_{c[j]} = C[j, c[j]] => u_i - u_j >= C[i, c[j]] - C[j, c[j]]!
    # Vectorized Bellman-Ford (N <= 256 takes < 0.05s)!
    M = C[:, c] - C[np.arange(N), c][None, :]  # M[i, j] = C[i, c[j]] - C[j, c[j]]
    u = np.zeros(N)
    for _ in range(N):
        u_new = np.max(M + u[None, :], axis=1)
        if np.max(np.abs(u_new - u)) < 1e-11:
            u = u_new
            break
        u = u_new
    v = np.zeros(N)
    v[c] = C[np.arange(N), c] - u
    g = 0.5 * (u + v)
    # Check feasibility: g[i] + g[j] >= C[i, j]
    viol = float(np.max(C - g[:, None] - g[None, :]))
    if viol > 1e-9:
        g = g + 0.5 * viol
    g = np.maximum(0.0, g)
    return K_val, g, float(2.0 * np.mean(g)), viol

def build_discrete_flows(n):
    N = n * n
    ix = np.arange(N) // n
    iy = np.arange(N) % n
    flows = []

    # 1. StepShear (cost 1.0): shift top half by n//2
    p_step = np.where(iy < n // 2, ((ix + n // 2) % n) * n + iy, ix * n + iy)
    flows.append(("StepShear", p_step))

    # 2. SimHV_Step (2-step H+V step shear, cost 1.0): H shift n//4 then V shift n//4
    p1 = np.where(iy < n // 2, ((ix + n // 4) % n) * n + iy, ix * n + iy)
    ix1, iy1 = p1 // n, p1 % n
    p_hv = np.where(ix1 < n // 2, ix1 * n + ((iy1 + n // 4) % n), p1)
    flows.append(("2D_HV_Step", p_hv))

    # 3. 4-step alternating H/V step (simulating simultaneous H+V step, cost 1.0)
    p = np.arange(N)
    sh = max(1, n // 8)
    for _ in range(2):
        x, y = p // n, p % n
        p = np.where(y < n // 2, ((x + sh) % n) * n + y, p)
        x, y = p // n, p % n
        p = np.where(x < n // 2, x * n + ((y + sh) % n), p)
    flows.append(("2D_AltHV4", p))

    # 4. MiniBoxCat (m = 4 rounds inside (n//2) x (n//2) box)
    s = n // 2
    p = np.arange(N)
    for _ in range(3):
        x, y = p // n, p % n
        inb = (x < s) & (y < s)
        nx = np.where(inb, (x + y) % s, x)
        ny = np.where(inb, (nx + y) % s, y)
        p = nx * n + ny
    flows.append(("MiniBoxCat", p))

    # 5. Obs58_1stage (180-deg rotation of each 4x4 block)
    b = 4
    bx, by = ix // b, iy // b
    lx, ly = ix % b, iy % b
    p_obs = (bx * b + (b - 1 - lx)) * n + (by * b + (b - 1 - ly))
    flows.append(("Obs58_4x4", p_obs))

    # 6. ArnoldCat (global)
    nx = (ix + iy) % n
    ny = (nx + iy) % n
    flows.append(("ArnoldCat", nx * n + ny))

    # 7. Solid-block Radial Vortex (concentric rings of n x n square rotated at angular speed ~ 1/r)
    p_vort = np.arange(N)
    for layer in range(n // 2):
        sl = n - 2 * layer
        if sl < 2: break
        ring = []
        for k in range(sl): ring.append((layer + k, layer))
        for k in range(1, sl): ring.append((layer + sl - 1, layer + k))
        for k in range(sl - 2, -1, -1): ring.append((layer + k, layer + sl - 1))
        for k in range(sl - 2, 0, -1): ring.append((layer, layer + k))
        L = len(ring)
        shift = max(1, (n // 2) % L)
        for ii in range(L):
            u0 = ring[ii][0] * n + ring[ii][1]
            u1 = ring[(ii + shift) % L][0] * n + ring[(ii + shift) % L][1]
            p_vort[u0] = u1
    flows.append(("RadialVortex", p_vort))

    return flows

def main():
    n = 16
    eps = 1.0 / n
    N = n * n
    xs = (np.arange(n) + 0.5) / n
    X0, Y0 = np.meshgrid(xs, xs, indexing='ij')
    X0, Y0 = X0.ravel(), Y0.ravel()
    d0 = torus_dist_vec(X0[:, None], Y0[:, None], X0[None, :], Y0[None, :])
    L_mat = build_L_mat(n)
    flows = build_discrete_flows(n)

    print(f"=== Spatial Dual Anatomy on n={n} (N={N}, eps={eps:.4f}): g*(u) vs log L^0.85(u) vs mu*(u) ===", flush=True)
    print(f"{'Flow':13s} | {'K_eps':6s} | {'L85':6s} | {'S_eps':6s} | {'S/K':5s} | {'corr(g,mu)':10s} | {'corr(L85,mu)':12s} | {'minC:T<=C*g':11s} | {'minC:T<=C*(L85+1)':17s}", flush=True)
    for name, p in flows:
        d1 = d0[np.ix_(p, p)]
        K_val, g_opt, K_dual, viol = exact_K_eps_and_dual_g(d0, d1, eps)
        logL85 = exact_all_shell_L85_vec(d0, d1, eps, q=0.85)
        Sp, Sd, mu_opt, T = exact_sdp_S_eps_and_mu(p, L_mat)
        # Correlations
        c_g_mu = float(np.corrcoef(g_opt, mu_opt)[0, 1]) if np.std(g_opt) > 1e-9 and np.std(mu_opt) > 1e-9 else 0.0
        c_L_mu = float(np.corrcoef(logL85, mu_opt)[0, 1]) if np.std(logL85) > 1e-9 and np.std(mu_opt) > 1e-9 else 0.0
        # Test operator domination: what smallest C makes T <= C * diag(g_opt + 0.05) and T <= C * diag(logL85 + 0.5)?
        # Generalized eigenvalue max eig of D^{-1/2} T D^{-1/2}!
        D1 = np.sqrt(g_opt + 0.1)
        C_g = float(np.linalg.eigvalsh((T / D1[:, None]) / D1[None, :])[-1])
        D2 = np.sqrt(logL85 + 0.5)
        C_L = float(np.linalg.eigvalsh((T / D2[:, None]) / D2[None, :])[-1])
        print(f"{name:13s} | {K_val:6.4f} | {np.mean(logL85):6.4f} | {Sp:6.4f} | {Sp/max(K_val,1e-9):5.3f} | {c_g_mu:10.4f} | {c_L_mu:12.4f} | {C_g:11.4f} | {C_L:17.4f}", flush=True)

if __name__ == "__main__":
    main()

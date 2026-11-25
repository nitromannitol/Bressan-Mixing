import numpy as np
import math
from scipy.optimize import linear_sum_assignment

def build_torus_dist_and_L(n):
    N = n * n
    idx = np.arange(N)
    ix = idx // n
    iy = idx % n
    dx = (ix[:, None] - ix[None, :]) % n
    dy = (iy[:, None] - iy[None, :]) % n
    dx_s = np.minimum(dx, n - dx) / float(n)
    dy_s = np.minimum(dy, n - dy) / float(n)
    dist = np.sqrt(dx_s**2 + dy_s**2)

    kx = np.fft.fftfreq(n) * n
    ky = np.fft.fftfreq(n) * n
    KX, KY = np.meshgrid(kx, ky, indexing='ij')
    k2 = (2.0 * np.pi)**2 * (KX**2 + KY**2)
    eps = 1.0 / float(n)
    w = 0.5 * np.log((1.0 + k2) / (1.0 + (eps**2) * k2))
    w[0, 0] = 0.0
    K = np.fft.ifft2(w).real
    L_mat = K[dx, dy]
    L_mat = 0.5 * (L_mat + L_mat.T)
    return dist, L_mat

def exact_K_eps(p, dist, n):
    """Exact K_eps(W) via Hungarian algorithm on log^+((d(W(u), W(w)) + 1/n)/(d(u, w) + 1/n))."""
    eps = 1.0 / float(n)
    dW = dist[np.ix_(p, p)]
    C = np.maximum(0.0, np.log((dW + eps) / (dist + eps)))
    r, c = linear_sum_assignment(-C)
    return float(np.mean(C[r, c]))

def fast_M_mix_and_eig(p, L_mat, n_restarts=4, fast_only=False):
    """Fast scalar L^infty lower bound for Q_eps(f o W^{-1}) - Q_eps(f)."""
    T = L_mat[np.ix_(p, p)] - L_mat
    N = T.shape[0]
    best = 0.0
    if fast_only:
        # Ultra-fast power-like ascent from 3 deterministic/random seeds (no eigh!)
        n = int(round(math.sqrt(N)))
        ix = np.arange(N) // n
        iy = np.arange(N) % n
        seeds = [
            np.where(iy < n // 2, 1.0, -1.0),
            np.where(ix < n // 2, 1.0, -1.0),
            np.where(((ix + iy) % n) < n // 2, 1.0, -1.0),
        ]
        for f0 in seeds:
            f = f0.copy()
            for _ in range(12):
                g = T @ f
                fn = np.where(g >= 0, 1.0, -1.0)
                if np.array_equal(fn, f):
                    break
                f = fn
            val = float(f @ (T @ f)) / N
            if val > best:
                best = val
        return best, 0.0
    evals, evecs = np.linalg.eigh(T)
    for k in range(1, min(n_restarts, N) + 1):
        f = np.where(evecs[:, -k] >= 0, 1.0, -1.0)
        for _ in range(25):
            g = T @ f
            fn = np.where(g >= 0, 1.0, -1.0)
            if np.array_equal(fn, f):
                break
            f = fn
        val = float(f @ (T @ f)) / N
        if val > best:
            best = val
    return best, float(evals[-1])

def exact_sdp_S_eps(p, L_mat):
    T = L_mat[np.ix_(p, p)] - L_mat
    N = T.shape[0]
    rng = np.random.default_rng(7)
    r = min(16, N)
    V = rng.standard_normal((r, N))
    evals, evecs = np.linalg.eigh(T)
    V[:4, :] = evecs[:, -4:].T
    V /= np.maximum(np.linalg.norm(V, axis=0, keepdims=True), 1e-12)
    lr = 0.5 / max(float(evals[-1]), 1.0)
    best_p = -1e9
    for _ in range(300):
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
            if lr < 1e-7:
                break
    mu_kkt = np.maximum(0.0, np.sum((V @ T) * V, axis=0))
    lmax = float(np.linalg.eigvalsh(T - np.diag(mu_kkt))[-1])
    best_d = float(np.mean(mu_kkt)) + max(0.0, lmax)
    return best_p, best_d

def build_2d_move_library(n):
    """Build rich library of exact area-preserving elementary 1-pixel 2D moves (with exact discrete W^{1,1} cost):
      1. 1D H-strip shifts (contiguous row band [a, b) shifted +/-1)
      2. 1D V-strip shifts (contiguous col band [a, b) shifted +/-1)
      3. 2D local box ring rotations (boundary ring of s x s square shifted +/-1, s = 2, 3, ..., n//2)
      4. 2D solid-block eddies (nested concentric rings of s x s square shifted by 1 together)
    Each move tau is stored as (perm_array, exact_cost, move_type)."""
    N = n * n
    ix = np.arange(N) // n
    iy = np.arange(N) % n

    def exact_move_cost(tau):
        # Displacement vector v(u) in {-1, 0, +1}^2 on torus
        tx, ty = tau // n, tau % n
        vx = (tx - ix + n // 2) % n - n // 2
        vy = (ty - iy + n // 2) % n - n // 2
        vx2 = vx.reshape(n, n)
        vy2 = vy.reshape(n, n)
        # Sum Euclidean norm of difference across all horizontal and vertical nearest-neighbor edges
        dhx = np.roll(vx2, -1, axis=0) - vx2
        dhy = np.roll(vy2, -1, axis=0) - vy2
        dvx = np.roll(vx2, -1, axis=1) - vx2
        dvy = np.roll(vy2, -1, axis=1) - vy2
        return float(np.sum(np.sqrt(dhx**2 + dhy**2)) + np.sum(np.sqrt(dvx**2 + dvy**2))) / float(N)

    moves = []
    # 1. H-strip shifts (sample all widths 1..n//2, all starts)
    for w in range(1, n // 2 + 1):
        for a in range(n):
            rows = set((a + d) % n for d in range(w))
            for sgn in (+1, -1):
                tau = np.arange(N)
                mask = np.isin(iy, list(rows))
                nx = np.where(mask, (ix + sgn) % n, ix)
                tau = nx * n + iy
                moves.append((tau, exact_move_cost(tau), "H"))
    # 2. V-strip shifts
    for w in range(1, n // 2 + 1):
        for a in range(n):
            cols = set((a + d) % n for d in range(w))
            for sgn in (+1, -1):
                mask = np.isin(ix, list(cols))
                ny = np.where(mask, (iy + sgn) % n, iy)
                tau = ix * n + ny
                moves.append((tau, exact_move_cost(tau), "V"))
    # 3. 2D local box ring rotations (all positions, sizes s = 2 .. n//2)
    for s in range(2, min(n // 2 + 1, 7)):
        step_pos = 1 if n <= 12 else 2
        for x0 in range(0, n, step_pos):
            for y0 in range(0, n, step_pos):
                ring = []
                for k in range(s): ring.append(((x0 + k) % n, y0))
                for k in range(1, s): ring.append(((x0 + s - 1) % n, (y0 + k) % n))
                for k in range(s - 2, -1, -1): ring.append(((x0 + k) % n, (y0 + s - 1) % n))
                for k in range(s - 2, 0, -1): ring.append((x0, (y0 + k) % n))
                L = len(ring)
                for sgn in (+1, -1):
                    tau = np.arange(N)
                    for ii in range(L):
                        u0 = ring[ii][0] * n + ring[ii][1]
                        u1 = ring[(ii + sgn) % L][0] * n + ring[(ii + sgn) % L][1]
                        tau[u0] = u1
                    moves.append((tau, exact_move_cost(tau), f"R{s}"))
    # 4. 2D solid-block eddies (nested concentric rings of s x s square moving together)
    for s in [4, 6]:
        if s <= n:
            step_pos = 1 if n <= 12 else 2
            for x0 in range(0, n, step_pos):
                for y0 in range(0, n, step_pos):
                    for sgn in (+1, -1):
                        tau = np.arange(N)
                        for layer in range(s // 2):
                            sl = s - 2 * layer
                            if sl < 2: break
                            lx0, ly0 = (x0 + layer) % n, (y0 + layer) % n
                            ring = []
                            for k in range(sl): ring.append(((lx0 + k) % n, ly0))
                            for k in range(1, sl): ring.append(((lx0 + sl - 1) % n, (ly0 + k) % n))
                            for k in range(sl - 2, -1, -1): ring.append(((lx0 + k) % n, (ly0 + sl - 1) % n))
                            for k in range(sl - 2, 0, -1): ring.append((lx0, (ly0 + k) % n))
                            L = len(ring)
                            for ii in range(L):
                                u0 = ring[ii][0] * n + ring[ii][1]
                                u1 = ring[(ii + sgn) % L][0] * n + ring[(ii + sgn) % L][1]
                                tau[u0] = u1
                        moves.append((tau, exact_move_cost(tau), f"E{s}"))
    return moves

def greedy_beam_search(n, budget, dist, L_mat, moves, objective="K", beam_w=4, sample_k=60, rng=None):
    """Greedy/beam search building an unrestricted 2D flow within exact discrete W^{1,1} action <= budget."""
    if rng is None:
        rng = np.random.default_rng(42)
    N = n * n
    # Beam entries: (score, used_cost, perm, move_counts)
    beam = [(0.0, 0.0, np.arange(N), {})]
    best_overall = (0.0, 0.0, np.arange(N), {})

    for step in range(4 * n):
        candidates = []
        progressed = False
        for sc, used, p, hist in beam:
            rem = budget - used
            feas = [i for i, m in enumerate(moves) if m[1] <= rem + 1e-12]
            if not feas:
                continue
            progressed = True
            if len(feas) > sample_k:
                idxs = rng.choice(feas, size=sample_k, replace=False)
            else:
                idxs = feas
            for idx in idxs:
                tau, c, mtype = moves[idx]
                pn = tau[p]
                if objective == "K":
                    val = exact_K_eps(pn, dist, n)
                else:
                    val, _ = fast_M_mix_and_eig(pn, L_mat, fast_only=True)
                # Rank by marginal gain per unit cost (with slight bias toward total score)
                ratio = (val - sc) / max(c, 1e-9)
                nh = dict(hist)
                nh[mtype] = nh.get(mtype, 0) + 1
                candidates.append((val, ratio, used + c, pn, nh))
                if val > best_overall[0]:
                    best_overall = (val, used + c, pn, nh)
        if not progressed or not candidates:
            break
        # Keep top half by total value, top half by marginal gain/cost
        candidates.sort(key=lambda x: -x[0])
        top_val = [(c[0], c[2], c[3], c[4]) for c in candidates[:max(1, beam_w // 2)]]
        candidates.sort(key=lambda x: -x[1])
        top_rat = [(c[0], c[2], c[3], c[4]) for c in candidates[:max(1, beam_w - len(top_val))]]
        beam = top_val + top_rat
    return best_overall

def main():
    rng = np.random.default_rng(2026)
    budget = 1.0
    print(f"=== Unrestricted 2D Adversarial Beam Search at Fixed Exact W^{{1,1}} Budget = {budget:.1f} ===")
    for n in [8, 12, 16]:
        dist, L_mat = build_torus_dist_and_L(n)
        moves = build_2d_move_library(n)
        # Benchmark: single step shear of jump n//2 (cost = 1.0)
        N = n * n
        ix, iy = np.arange(N) // n, np.arange(N) % n
        p_step = np.where(iy < n // 2, ((ix + n // 2) % n) * n + iy, ix * n + iy)
        K_step = exact_K_eps(p_step, dist, n)
        M_step, _ = fast_M_mix_and_eig(p_step, L_mat, n_restarts=6)
        Sp_step, Sd_step = exact_sdp_S_eps(p_step, L_mat)

        # Optimize K_eps (Step 4)
        sample_k = 50 if n <= 12 else 25
        beam_w = 3 if n <= 12 else 2
        valK, costK, pK, histK = greedy_beam_search(n, budget, dist, L_mat, moves, objective="K", beam_w=beam_w, sample_k=sample_k, rng=rng)
        # Optimize M_mix (Theorem AV.1)
        valM, costM, pM, histM = greedy_beam_search(n, budget, dist, L_mat, moves, objective="M", beam_w=beam_w, sample_k=sample_k, rng=rng)
        valM_full, _ = fast_M_mix_and_eig(pM, L_mat, n_restarts=6)
        valM = max(valM, valM_full)
        Sp_M, Sd_M = exact_sdp_S_eps(pM, L_mat)
        K_of_pM = exact_K_eps(pM, dist, n)

        print(f"\nn={n:2d} (log n={math.log(n):.2f}, |moves|={len(moves)}):", flush=True)
        print(f"  StepShear(cost=1.0)  : K_eps={K_step:.4f} | M_mix={M_step:.4f} | S_eps in [{Sp_step:.4f}, {Sd_step:.4f}]", flush=True)
        print(f"  Adv-2D max K_eps     : K_eps={valK:.4f} (cost={costK:.3f}, ratio/step={valK/K_step:.3f}) | moves={histK}", flush=True)
        print(f"  Adv-2D max M_mix     : M_mix={valM:.4f} (cost={costM:.3f}, ratio/step={valM/M_step:.3f}) | S_eps in [{Sp_M:.4f}, {Sd_M:.4f}] | K_eps={K_of_pM:.4f} | moves={histM}", flush=True)

if __name__ == "__main__":
    main()

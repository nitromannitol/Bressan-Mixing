import numpy as np
import math
from scipy.optimize import linear_sum_assignment

def d1_circle(a, b, N):
    diff = np.abs(a - b)
    return np.minimum(diff, N - diff)

def C1_cost(rho, N):
    nxt = np.roll(rho, -1)
    return float(np.sum(d1_circle(rho, nxt, N) - 1.0) / N)

def compute_K_1d(sig, N):
    idx = np.arange(N, dtype=float)
    duw = d1_circle(idx[:, None], idx[None, :], N)
    dsuw = d1_circle(sig[:, None].astype(float), sig[None, :].astype(float), N)
    cost = np.maximum(0.0, np.log((dsuw + 1.0) / (duw + 1.0)))
    r, c = linear_sum_assignment(-cost)
    return float(cost[r, c].mean())

def verify_theorem_bb1_1d():
    print("=== Part 1: Verify Proved Theorem BB.1 (1D Exact Linear Bound K_{1/N}(pi_T) <= (6 log 3 - 4 log 2) * sum C_1(rho_s)) ===")
    bound = 6.0 * math.log(3.0) - 4.0 * math.log(2.0)
    rng = np.random.default_rng(2026)
    for N in [31, 63, 127]:
        # Verify Key Lemma: min_c |{x : rho(x) != (x+c) mod N}| (or -x+c) <= N * C_1(rho)
        max_supp_ratio = 0.0
        max_k_ratio = 0.0
        max_small_k_ratio = 0.0
        for trial in range(150):
            # Generate diverse 1D permutations (tiny swaps, block swaps, Faros, cut-rearranges, multi-step compositions!)
            n_st = int(rng.integers(1, 8))
            pi = np.arange(N)
            tot_c = 0.0
            for _ in range(n_st):
                tp = int(rng.integers(0, 4))
                rho = np.arange(N)
                if tp == 0:
                    # Single swap
                    x = int(rng.integers(0, N))
                    y = (x + int(rng.integers(1, max(2, N // 6)))) % N
                    rho[x], rho[y] = y, x
                elif tp == 1:
                    # Block swap (including tiny L1, L2 = 1..N//4)
                    L1 = int(rng.integers(1, max(2, N // 4)))
                    L2 = int(rng.integers(1, max(2, N // 4)))
                    st = int(rng.integers(0, N))
                    b1 = np.array([(st + i) % N for i in range(L1)])
                    b2 = np.array([(st + L1 + i) % N for i in range(L2)])
                    rho[b1] = (b1 + L2) % N
                    rho[b2] = (b2 - L1) % N
                elif tp == 2:
                    # Interval Faro
                    L = int(rng.integers(3, N + 1)) | 1
                    L = min(L, N if N % 2 == 1 else N - 1)
                    st = int(rng.integers(0, N))
                    for i in range(L):
                        rho[(st + i) % N] = (st + (2 * i) % L) % N
                else:
                    # Interval reversal
                    L = int(rng.integers(2, max(3, N // 3)))
                    st = int(rng.integers(0, N))
                    idx = np.array([(st + i) % N for i in range(L)])
                    rho[idx] = idx[::-1]
                c = C1_cost(rho, N)
                if c > 0:
                    # Check min_c support bound on single step rho
                    idx = np.arange(N)
                    diff_plus = (rho - idx) % N
                    diff_minus = (rho + idx) % N
                    max_match = max(int(np.bincount(diff_plus).max()), int(np.bincount(diff_minus).max()))
                    min_supp = N - max_match
                    max_supp_ratio = max(max_supp_ratio, min_supp / (N * c))
                    pi = rho[pi]
                    tot_c += c
            if tot_c > 0:
                K = compute_K_1d(pi, N)
                rat = K / tot_c
                max_k_ratio = max(max_k_ratio, rat)
                if tot_c <= 0.15:
                    max_small_k_ratio = max(max_small_k_ratio, rat)
        print(f"N={N:3d}: max min_supp/(N*C1) = {max_supp_ratio:.4f} (<=1.0000), max K/sumC1 = {max_k_ratio:.4f}, small-cost(<=0.15) max K/sumC1 = {max_small_k_ratio:.4f} (proved <= {bound:.4f})")

def torus_d1_2d(a, b, n):
    dx = np.abs(a[..., 0] - b[..., 0])
    dx = np.minimum(dx, n - dx)
    dy = np.abs(a[..., 1] - b[..., 1])
    dy = np.minimum(dy, n - dy)
    return dx + dy

def edge_cost_2d(tau, n):
    rx = np.roll(tau, -1, axis=0)
    ry = np.roll(tau, -1, axis=1)
    return float((np.sum(torus_d1_2d(tau, rx, n) - 1.0) + np.sum(torus_d1_2d(tau, ry, n) - 1.0)) / (n * n))

def L_cycle_2d(pi, n):
    rx = np.roll(pi, -1, axis=0)
    ry = np.roll(pi, -1, axis=1)
    return float((np.sum(np.log(torus_d1_2d(pi, rx, n))) + np.sum(np.log(torus_d1_2d(pi, ry, n)))) / (2.0 * n * n))

def make_id_2d(n):
    X, Y = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
    return np.stack([X, Y], axis=-1)

def compose_2d(tau, sig):
    return tau[sig[:, :, 0], sig[:, :, 1]]

def test_2d_cycle_stretch():
    print("\n=== Part 2: 2D Naked Grid-Edge Log-Stretch L_2D(pi_T) / sum EdgeCost_1(rho_s) ===")
    rng = np.random.default_rng(4242)
    for n in [8, 12, 16]:
        # 1. Strip-Butterfly + Step Shear test!
        # Fold a strip of height 2H (using 1D butterfly on y in [0, 2H)), then shear y >= H by shift k!
        best_bf = 0.0
        best_bf_desc = ""
        for H in [2, max(2, n // 4), n // 2]:
            # Build folded strip on y in [0, 2H)
            rho1 = make_id_2d(n)
            order = [H]
            for j in range(1, H + 1):
                if H - j >= 0:
                    order.append(H - j)
                if H + j < 2 * H:
                    order.append(H + j)
            for y_i, val in enumerate(order[:2 * H]):
                rho1[:, y_i, 1] = val
            c1 = edge_cost_2d(rho1, n)
            for sh in [1, 2, n // 2]:
                rho2 = make_id_2d(n)
                rho2[:, H:, 0] = (rho2[:, H:, 0] + sh) % n
                c2 = edge_cost_2d(rho2, n)
                pi = compose_2d(rho2, rho1)
                Lv = L_cycle_2d(pi, n)
                rat = Lv / (c1 + c2)
                if rat > best_bf:
                    best_bf = rat
                    best_bf_desc = f"H={H}, sh={sh}: c1={c1:.3f}, c2={c2:.3f}, L2D={Lv:.4f}, L2D/sumC={rat:.4f}"

        # 2. Evolutionary search over 2D moves (1D shifts, 2x2 plaquettes, box swaps, Arnold Cat, 1D-S6 lifted to strips!)
        def rand_2d_move():
            tp = int(rng.integers(0, 5))
            tau = make_id_2d(n)
            if tp == 0:
                # 1D step shear / strip shift
                ax = int(rng.integers(0, 2))
                w = int(rng.integers(1, n // 2 + 1))
                sh = int(rng.integers(1, n // 2 + 1))
                st = int(rng.integers(0, n))
                idx = np.array([(st + i) % n for i in range(w)])
                if ax == 0:
                    tau[:, idx, 0] = (tau[:, idx, 0] + sh) % n
                else:
                    tau[idx, :, 1] = (tau[idx, :, 1] + sh) % n
            elif tp == 1:
                # Single 2-cell swap (adjacent)
                i, j = int(rng.integers(0, n)), int(rng.integers(0, n))
                if int(rng.integers(0, 2)) == 0:
                    i2, j2 = (i + 1) % n, j
                else:
                    i2, j2 = i, (j + 1) % n
                tau[i, j], tau[i2, j2] = [i2, j2], [i, j]
            elif tp == 2:
                # 2x2 plaquette 4-cycle
                i, j = int(rng.integers(0, n)), int(rng.integers(0, n))
                i2, j2 = (i + 1) % n, (j + 1) % n
                tau[i, j], tau[i2, j], tau[i2, j2], tau[i, j2] = [i2, j], [i2, j2], [i, j2], [i, j]
            elif tp == 3:
                # Local b x b box swap
                b = int(rng.integers(1, max(2, n // 3)))
                i, j = int(rng.integers(0, n - 2 * b + 1)), int(rng.integers(0, n - b + 1))
                tau[i:i + b, j:j + b, 0] += b
                tau[i + b:i + 2 * b, j:j + b, 0] -= b
            else:
                # 1D Faro on a sub-strip along x or y (analog of discrete 2D Baker/Faro!)
                ax = int(rng.integers(0, 2))
                L = int(rng.integers(3, n + 1)) | 1
                L = min(L, n if n % 2 == 1 else n - 1)
                st = int(rng.integers(0, n))
                w = int(rng.integers(1, n + 1))
                sw = int(rng.integers(0, n))
                for k in range(L):
                    src = (st + k) % n
                    dst = (st + (2 * k) % L) % n
                    for m in range(w):
                        c_idx = (sw + m) % n
                        if ax == 0:
                            tau[src, c_idx, 0] = dst
                        else:
                            tau[c_idx, src, 1] = dst
            return tau

        best_2d = 0.0
        best_2d_info = ""
        for _ in range(180):
            pi = make_id_2d(n)
            tot_c = 0.0
            for st in range(1, 10):
                m = rand_2d_move()
                c = edge_cost_2d(m, n)
                if c > 0:
                    pi = compose_2d(m, pi)
                    tot_c += c
                    Lv = L_cycle_2d(pi, n)
                    rat = Lv / tot_c
                    if rat > best_2d:
                        best_2d = rat
                        best_2d_info = f"st={st}, L2D={Lv:.4f}, sumC={tot_c:.4f}, L2D/sumC={rat:.4f}"
        print(f"T_{n:2d}^2: StripBF+Sh: [{best_bf_desc}] | Rand2D: [{best_2d_info}]")

if __name__ == "__main__":
    verify_theorem_bb1_1d()
    test_2d_cycle_stretch()

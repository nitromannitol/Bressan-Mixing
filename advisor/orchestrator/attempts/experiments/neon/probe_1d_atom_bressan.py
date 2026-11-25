import numpy as np
import math
from scipy.optimize import linear_sum_assignment

def d1_circle(a, b, N):
    diff = np.abs(a - b)
    return np.minimum(diff, N - diff)

def C1_cost(rho, N):
    """Exact 1D edge-stretching cost (1/N) sum_x (d(rho(x), rho(x+1)) - 1)."""
    nxt = np.roll(rho, -1)
    return float(np.sum(d1_circle(rho, nxt, N) - 1.0) / N)

def compute_K_1d(sig, N):
    """Exact 1D Kantorovich stretching K_{1/N}(sig)."""
    idx = np.arange(N, dtype=float)
    duw = d1_circle(idx[:, None], idx[None, :], N) / N
    dsuw = d1_circle(sig[:, None].astype(float), sig[None, :].astype(float), N) / N
    eps = 1.0 / N
    cost = np.maximum(0.0, np.log((dsuw + eps) / (duw + eps)))
    r, c = linear_sum_assignment(-cost)
    return float(cost[r, c].mean())

def make_block_swap(N, start, L1, L2):
    """Swap adjacent blocks [start, start+L1) and [start+L1, start+L1+L2) on T_N."""
    rho = np.arange(N)
    if L1 + L2 >= N:
        return rho
    b1 = np.array([(start + i) % N for i in range(L1)])
    b2 = np.array([(start + L1 + i) % N for i in range(L2)])
    # Map b1 -> shifted by +L2, b2 -> shifted by -L1
    rho[b1] = (b1 + L2) % N
    rho[b2] = (b2 - L1) % N
    return rho

def make_interval_faro(N, start, L):
    """Faro/doubling shuffle inside interval [start, start+L) of odd length L."""
    rho = np.arange(N)
    if L < 3 or L % 2 == 0 or L > N:
        return rho
    for i in range(L):
        src = (start + i) % N
        dst = (start + (2 * i) % L) % N
        rho[src] = dst
    return rho

def make_cut_rearrange(N, cuts, perm):
    """Cut T_N at sorted positions cuts = [c_0, ..., c_{k-1}] into k arcs and rearrange by perm."""
    k = len(cuts)
    arcs = []
    for i in range(k):
        a = cuts[i]
        b = cuts[(i + 1) % k]
        length = (b - a) % N
        if length == 0:
            length = N
        arcs.append(np.array([(a + j) % N for j in range(length)]))
    rho = np.arange(N)
    pos = cuts[0]
    for idx in perm:
        arc = arcs[idx]
        for v in arc:
            rho[v] = pos % N
            pos += 1
    return rho

def main():
    print("=== 1D Atom of Bressan's Conjecture: Adversarial Test of K_{1/N}(rho_T o ... o rho_1) / sum C_1(rho_s) ===")
    for N in [31, 63, 127]:
        print(f"\n--- Circle T_{N} (log N = {math.log(N):.3f}) ---")
        # 1. Global Faro shuffle rho(x) = 2x mod N
        faro = (2 * np.arange(N)) % N
        c_faro = C1_cost(faro, N)
        k_faro = compute_K_1d(faro, N)
        print(f"GlobalFaro(1rd):  C1={c_faro:.4f}, K={k_faro:.4f}, K/C1={k_faro/c_faro:.4f}")

        # 2. Half-circle block swap (analog of 2D StepShear(n/2))
        sw_half = make_block_swap(N, 0, N // 4, N // 4)
        c_swh = C1_cost(sw_half, N)
        k_swh = compute_K_1d(sw_half, N)
        print(f"BlockSwap(N/4):   C1={c_swh:.4f}, K={k_swh:.4f}, K/C1={k_swh/c_swh:.4f}")

        # 3. Mini-box Faro (m rounds inside interval of odd length L ~ N/m)
        m = 4
        L = (N // m) | 1
        sig_mf = np.arange(N)
        c_mf = 0.0
        step_mf = make_interval_faro(N, 0, L)
        for _ in range(m):
            sig_mf = step_mf[sig_mf]
            c_mf += C1_cost(step_mf, N)
        k_mf = compute_K_1d(sig_mf, N)
        print(f"MiniBoxFaro({m}rd): C1={c_mf:.4f}, K={k_mf:.4f}, K/C1={k_mf/c_mf:.4f}")

        # 4. Nested multi-scale block swaps (analog of Cantor / Obs58 stages)
        # Swap k disjoint pairs of blocks of size L = N//(2*k)
        sig_obs = np.arange(N)
        c_obs = 0.0
        for lvl_L in [max(2, N // 8), max(2, N // 16)]:
            rho = np.arange(N)
            for st in range(0, N - 2 * lvl_L + 1, 2 * lvl_L):
                b1 = np.arange(st, st + lvl_L)
                b2 = np.arange(st + lvl_L, st + 2 * lvl_L)
                rho[b1] = b2
                rho[b2] = b1
            c_l = C1_cost(rho, N)
            k_l = compute_K_1d(rho, N)
            print(f"Obs58_1D(L={lvl_L:2d}):   C1={c_l:.4f}, K={k_l:.4f}, K/C1={k_l/c_l:.4f}")

        # 5. Adversarial Evolutionary / Simulated Annealing Search over multi-step sequences!
        # Objective: maximize K_{1/N}(sigma) / max(1.0, sum C_1(rho_s)) (unit-cost Step 4 budget ~ 1.0!)
        rng = np.random.default_rng(1000 + N)

        def random_move():
            kind = int(rng.integers(0, 4))
            if kind == 0:
                # Random block swap of arbitrary lengths L1, L2
                L1 = int(rng.integers(1, max(2, N // 3)))
                L2 = int(rng.integers(1, max(2, N // 3)))
                st = int(rng.integers(0, N))
                return make_block_swap(N, st, L1, L2)
            elif kind == 1:
                # Random interval Faro (or k-shuffle)
                L = int(rng.integers(3, N + 1))
                if L % 2 == 0:
                    L -= 1
                st = int(rng.integers(0, N))
                return make_interval_faro(N, st, L)
            elif kind == 2:
                # Cut into k=3..6 random arcs and permute randomly
                k = int(rng.integers(3, 7))
                cuts = sorted(rng.choice(N, size=k, replace=False).tolist())
                perm = rng.permutation(k).tolist()
                return make_cut_rearrange(N, cuts, perm)
            else:
                # Interval reversal (reflection) of length L
                L = int(rng.integers(2, max(3, N // 2)))
                st = int(rng.integers(0, N))
                rho = np.arange(N)
                idx = np.array([(st + i) % N for i in range(L)])
                rho[idx] = idx[::-1]
                return rho

        # Test BOTH budget ~ 1.0 AND budget ~ 2.0 across 150 random/evolved sequences of 2..12 steps
        best_1 = (0.0, 0.0, 0.0, 0)
        best_any = (0.0, 0.0, 0.0, 0)
        # Keep top elite sequences and mutate them!
        pop = []
        for _ in range(120):
            seq = []
            sig = np.arange(N)
            tot_c = 0.0
            n_steps = int(rng.integers(2, 14))
            for _ in range(n_steps):
                m = random_move()
                c = C1_cost(m, N)
                if 0 < c and tot_c + c <= 2.5:
                    seq.append((m, c))
                    sig = m[sig]
                    tot_c += c
            if tot_c >= 0.5:
                k_val = compute_K_1d(sig, N)
                rat = k_val / tot_c
                pop.append((rat, k_val, tot_c, seq))
                if tot_c >= 0.8 and rat > best_1[0]:
                    best_1 = (rat, k_val, tot_c, len(seq))
                if rat > best_any[0]:
                    best_any = (rat, k_val, tot_c, len(seq))

        # Evolutionary refinement on top 15 sequences (80 mutations)
        pop.sort(key=lambda x: -x[0])
        elites = pop[:15]
        for _ in range(80):
            _, _, _, base_seq = elites[int(rng.integers(0, len(elites)))]
            seq = list(base_seq)
            op = int(rng.integers(0, 3))
            if op == 0 and len(seq) > 1:
                # Replace one move
                j = int(rng.integers(0, len(seq)))
                m = random_move()
                c = C1_cost(m, N)
                if c > 0:
                    seq[j] = (m, c)
            elif op == 1:
                # Append a move
                m = random_move()
                c = C1_cost(m, N)
                if c > 0:
                    seq.append((m, c))
            elif len(seq) > 2:
                # Delete a move
                seq.pop(int(rng.integers(0, len(seq))))
            tot_c = sum(c for _, c in seq)
            if 0.5 <= tot_c <= 2.5:
                sig = np.arange(N)
                for m, _ in seq:
                    sig = m[sig]
                k_val = compute_K_1d(sig, N)
                rat = k_val / tot_c
                if tot_c >= 0.8 and rat > best_1[0]:
                    best_1 = (rat, k_val, tot_c, len(seq))
                if rat > best_any[0]:
                    best_any = (rat, k_val, tot_c, len(seq))
                if rat > elites[-1][0]:
                    elites.append((rat, k_val, tot_c, seq))
                    elites.sort(key=lambda x: -x[0])
                    elites = elites[:15]

        print(f"Best Evolved(C>=0.8): K/C1={best_1[0]:.4f} (K={best_1[1]:.4f}, C1={best_1[2]:.4f}, steps={best_1[3]})")
        print(f"Best Evolved(C>=0.5): K/C1={best_any[0]:.4f} (K={best_any[1]:.4f}, C1={best_any[2]:.4f}, steps={best_any[3]})")

if __name__ == "__main__":
    main()

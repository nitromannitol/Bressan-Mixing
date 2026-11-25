import numpy as np
import math

def d1_circle(a, b, N):
    diff = np.abs(a - b)
    return np.minimum(diff, N - diff)

def C1_cost(rho, N):
    nxt = np.roll(rho, -1)
    return float(np.sum(d1_circle(rho, nxt, N) - 1.0) / N)

def L_cycle_1d(pi, N):
    """Mean log edge length (1/N) sum_x log d(pi(x), pi(x+1))."""
    nxt = np.roll(pi, -1)
    return float(np.mean(np.log(d1_circle(pi, nxt, N))))

def make_block_swap(N, start, L1, L2):
    rho = np.arange(N)
    if L1 + L2 >= N:
        return rho
    b1 = np.array([(start + i) % N for i in range(L1)])
    b2 = np.array([(start + L1 + i) % N for i in range(L2)])
    rho[b1] = (b1 + L2) % N
    rho[b2] = (b2 - L1) % N
    return rho

def make_interval_kshuffle(N, start, L, k=2):
    rho = np.arange(N)
    if L < 3 or math.gcd(k, L) != 1 or L > N:
        return rho
    for i in range(L):
        rho[(start + i) % N] = (start + (k * i) % L) % N
    return rho

def make_cut_rearrange(N, cuts, perm):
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
        for v in arcs[idx]:
            rho[v] = pos % N
            pos += 1
    return rho

def make_nested_butterfly_test(N):
    """Explicit test: create nested arcs of lengths 1, 3, ..., 2K crossing e*, then insert D pixels at e*."""
    # Step 1: fold interval [0, 2K) by mapping 0->K, 1->K-1, 2->K+1, 3->K-2, ... (wait: cost is ~K^2/N)
    best_r = 0.0
    best_desc = ""
    for K in [2, 4, 8, int(math.sqrt(N)), N // 6]:
        if 2 * K >= N - 2:
            continue
        rho1 = np.arange(N)
        order = [K]
        for j in range(1, K + 1):
            if K - j >= 0:
                order.append(K - j)
            if K + j < 2 * K:
                order.append(K + j)
        for idx_i, val in enumerate(order[:2 * K]):
            rho1[idx_i] = val
        c1 = C1_cost(rho1, N)
        # Step 2: insert block of length D at position K (swap [K, K+D) with [K+D, K+D+W)?)
        # Better: shift [K, N-D) right by D and move [N-D, N) into [K, K+D)
        for D in [1, 2, max(1, K // 2), K, N // 4]:
            if K + D >= N:
                continue
            rho2 = np.arange(N)
            # Move [N-D, N) to [K, K+D), shift [K, N-D) to [K+D, N)
            for x in range(N):
                if x < K:
                    rho2[x] = x
                elif x < N - D:
                    rho2[x] = x + D
                else:
                    rho2[x] = K + (x - (N - D))
            c2 = C1_cost(rho2, N)
            pi = rho2[rho1]
            Lval = L_cycle_1d(pi, N)
            rat = Lval / (c1 + c2)
            if rat > best_r:
                best_r = rat
                best_desc = f"K={K}, D={D}: c1={c1:.4f}, c2={c2:.4f}, L={Lval:.4f}, L/(c1+c2)={rat:.4f}"
    return best_r, best_desc

def test_1d_cycle_stretch():
    print("=== Part 1: 1D Naked Cycle-Stretching Inequality L(pi_T) <= C_0 * sum C_1(rho_s) ===")
    for N in [31, 63, 127, 255]:
        print(f"\n--- Circle T_{N} (log N = {math.log(N):.3f}) ---")
        # Analytical nested-butterfly + insertion test
        br, bdesc = make_nested_butterfly_test(N)
        print(f"NestedButterfly+Ins: {bdesc}")

        # Test multi-round Faro (k = 1..log2 N)
        faro = (2 * np.arange(N)) % N
        pi = np.arange(N)
        max_faro_r = 0.0
        for rd in range(1, int(math.log2(N)) + 1):
            pi = faro[pi]
            Lval = L_cycle_1d(pi, N)
            rat = Lval / float(rd)
            max_faro_r = max(max_faro_r, rat)
        print(f"MultiRoundFaro max L/sumC1 = {max_faro_r:.4f} (log 2 = {math.log(2):.4f})")

        # Test k-shuffles (k = 2, 3, 4, 5)
        for k in [2, 3, 4]:
            if math.gcd(k, N) == 1:
                rho = (k * np.arange(N)) % N
                c = C1_cost(rho, N)
                Lval = L_cycle_1d(rho, N)
                print(f"  {k}-shuffle: C1={c:.4f}, L={Lval:.4f}, L/C1={Lval/c:.4f}")

        # Massive evolutionary search over arbitrary multi-step sequences (NO lower bound on total cost!)
        rng = np.random.default_rng(777 + N)

        def rand_move():
            tp = int(rng.integers(0, 6))
            if tp == 0:
                # Single adjacent transposition
                x = int(rng.integers(0, N))
                rho = np.arange(N)
                rho[x], rho[(x + 1) % N] = (x + 1) % N, x
                return rho
            elif tp == 1:
                # Arbitrary 2-transposition (x, y)
                x = int(rng.integers(0, N))
                d = int(rng.integers(1, max(2, N // 4)))
                y = (x + d) % N
                rho = np.arange(N)
                rho[x], rho[y] = y, x
                return rho
            elif tp == 2:
                # Block swap (including very small blocks!)
                L1 = int(rng.integers(1, max(2, N // 3)))
                L2 = int(rng.integers(1, max(2, N // 3)))
                st = int(rng.integers(0, N))
                return make_block_swap(N, st, L1, L2)
            elif tp == 3:
                # Interval Faro
                L = int(rng.integers(3, N + 1))
                if L % 2 == 0:
                    L -= 1
                st = int(rng.integers(0, N))
                return make_interval_kshuffle(N, st, L, 2)
            elif tp == 4:
                # Cut-and-rearrange (3..6 arcs)
                k = int(rng.integers(3, 7))
                cuts = sorted(rng.choice(N, size=k, replace=False).tolist())
                perm = rng.permutation(k).tolist()
                return make_cut_rearrange(N, cuts, perm)
            else:
                # Insert single block of size D at position p
                p = int(rng.integers(0, N))
                D = int(rng.integers(1, max(2, N // 4)))
                L = int(rng.integers(1, max(2, N - D)))
                return make_block_swap(N, p, L, D)

        pop = []
        for _ in range(400):
            n_st = int(rng.integers(1, 25))
            seq = []
            pi = np.arange(N)
            tot_c = 0.0
            for _ in range(n_st):
                m = rand_move()
                c = C1_cost(m, N)
                if c > 0:
                    seq.append((m, c))
                    pi = m[pi]
                    tot_c += c
                    Lval = L_cycle_1d(pi, N)
                    if tot_c > 0:
                        pop.append((Lval / tot_c, Lval, tot_c, list(seq)))
        pop.sort(key=lambda x: -x[0])
        elites = pop[:20]
        # Evolutionary mutation (600 iterations)
        for _ in range(600):
            _, _, _, base = elites[int(rng.integers(0, len(elites)))]
            seq = list(base)
            op = int(rng.integers(0, 4))
            if op == 0 and len(seq) > 1:
                j = int(rng.integers(0, len(seq)))
                m = rand_move()
                c = C1_cost(m, N)
                if c > 0:
                    seq[j] = (m, c)
            elif op == 1 and len(seq) < 30:
                m = rand_move()
                c = C1_cost(m, N)
                if c > 0:
                    j = int(rng.integers(0, len(seq) + 1))
                    seq.insert(j, (m, c))
            elif op == 2 and len(seq) > 1:
                seq.pop(int(rng.integers(0, len(seq))))
            else:
                # Append a small swap or interval Faro
                m = rand_move()
                c = C1_cost(m, N)
                if c > 0:
                    seq.append((m, c))
            tot_c = sum(c for _, c in seq)
            if tot_c > 0:
                pi = np.arange(N)
                for m, _ in seq:
                    pi = m[pi]
                Lval = L_cycle_1d(pi, N)
                rat = Lval / tot_c
                if rat > elites[-1][0]:
                    elites.append((rat, Lval, tot_c, seq))
                    elites.sort(key=lambda x: -x[0])
                    elites = elites[:20]

        top = elites[0]
        print(f"Best Evolved 1D:  L/sumC1 = {top[0]:.5f} (L={top[1]:.4f}, sumC1={top[2]:.4f}, steps={len(top[3])})")

        # Also specifically test SMALL total cost regime (sum C_1 <= 0.1)
        small = [e for e in pop if e[2] <= 0.1]
        if small:
            small.sort(key=lambda x: -x[0])
            s0 = small[0]
            print(f"Best SmallCost:   L/sumC1 = {s0[0]:.5f} (L={s0[1]:.4f}, sumC1={s0[2]:.4f}, steps={len(s0[3])})")

if __name__ == "__main__":
    test_1d_cycle_stretch()

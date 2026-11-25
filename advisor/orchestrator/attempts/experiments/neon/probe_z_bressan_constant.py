import numpy as np
import math

def E_cost(rho):
    """Exact E(rho) = sum_{x} (|rho(x+1) - rho(x)| - 1) on Z, where rho is a permutation of 0..M-1 (fixed outside)."""
    M = len(rho)
    # Include boundary edges (-1, 0) and (M-1, M) where rho(-1)=-1, rho(M)=M!
    ext = np.empty(M + 2, dtype=np.int64)
    ext[0] = -1
    ext[1:M + 1] = rho
    ext[M + 1] = M
    return int(np.sum(np.abs(np.diff(ext)) - 1))

def L_log(pi):
    M = len(pi)
    ext = np.empty(M + 2, dtype=np.int64)
    ext[0] = -1
    ext[1:M + 1] = pi
    ext[M + 1] = M
    return float(np.sum(np.log(np.abs(np.diff(ext)))))

def main():
    print("=== Brute-Force & Adversarial Search for Sharp Constant C_* in Conjecture Z-Bressan ===")
    # 1. Exact check on M = 4, 5, 6 via shortest-path DP (Dijkstra on S_M for M=5, 6!)
    # For M=5 (120 perms) and M=6 (720 perms): compute EXACT minimum sum E(rho_s) to reach EVERY pi in S_M!
    import itertools
    import heapq
    for M in [4, 5, 6]:
        perms = list(itertools.permutations(range(M)))
        p2i = {p: i for i, p in enumerate(perms)}
        nP = len(perms)
        # Precompute E(rho) for all rho in S_M
        Es = [E_cost(np.array(p)) for p in perms]
        Ls = [L_log(np.array(p)) for p in perms]
        # Only need generator moves with E(rho) <= 10 (actually check ALL moves for M<=5, E<=8 for M=6)
        gens = [(i, perms[i], Es[i]) for i in range(nP) if 0 < Es[i] <= (100 if M <= 5 else 8)]
        # Dijkstra from id
        id_p = tuple(range(M))
        id_i = p2i[id_p]
        dist = [10**9] * nP
        dist[id_i] = 0
        parent = [None] * nP
        pq = [(0, id_i)]
        while pq:
            d, u = heapq.heappop(pq)
            if d > dist[u]:
                continue
            pu = perms[u]
            for gi, pg, cg in gens:
                # compose pg o pu
                nxt = tuple(pg[x] for x in pu)
                v = p2i[nxt]
                nd = d + cg
                if nd < dist[v]:
                    dist[v] = nd
                    parent[v] = (u, gi)
                    heapq.heappush(pq, (nd, v))
        best_r = 0.0
        best_v = -1
        for v in range(nP):
            if dist[v] > 0:
                r = Ls[v] / dist[v]
                if r > best_r:
                    best_r = r
                    best_v = v
        # Reconstruct optimal sequence
        seq = []
        cur = best_v
        while parent[cur] is not None:
            u, gi = parent[cur]
            seq.append((perms[gi], Es[gi]))
            cur = u
        seq.reverse()
        print(f"EXACT S_{M} ({nP} perms): max L(pi)/min_sum_E = {best_r:.6f}, L={Ls[best_v]:.4f}, min_E={dist[best_v]}, pi={perms[best_v]}")
        print(f"   optimal factorization: {[(p, c) for p, c in seq]}")

    # 2. Beam / Greedy / Evolutionary search on larger M = 12, 24, 48, 96!
    # Look at the structure of the exact S_6 optimizer and ALSO test unrestricted random moves (swaps, block swaps, 3-cycles, Faros, cut-rearrangements)!
    rng = np.random.default_rng(2026)
    for M in [16, 32, 64]:
        # Maintain beam of (ratio, L, tot_E, pi)
        # Moves: adjacent swaps (E=2), distance-2 swaps (E=4), block swaps, small Faros, random k-cycles
        best_r = 0.0
        best_info = ""

        # A. Test pure adjacent-transposition greedy + beam search (cost 2 per move!)
        beam = [(0.0, 0.0, 0, np.arange(M))]
        for depth in range(1, min(40, 2 * M)):
            cand = []
            seen = set()
            for _, _, tot_e, pi in beam:
                # Try all adjacent transpositions (i, i+1) (cost 2) AND all 2-step swaps (i, i+2) (cost 4)
                for i in range(M - 1):
                    # Swap values i and i+1 in pi (left-multiply by adjacent swap (i, i+1)!)
                    # Wait: rho swaps i and i+1, so rho[i]=i+1, rho[i+1]=i -> new pi = rho[pi]
                    npi = pi.copy()
                    pos_i = (pi == i)
                    pos_i1 = (pi == i + 1)
                    npi[pos_i] = i + 1
                    npi[pos_i1] = i
                    key = npi.tobytes()
                    if key in seen:
                        continue
                    seen.add(key)
                    ne = tot_e + 2
                    nl = L_log(npi)
                    nr = nl / ne
                    cand.append((nr, nl, ne, npi))
                    if nr > best_r:
                        best_r = nr
                        best_info = f"AdjSwap depth={depth}, L={nl:.4f}, E={ne}, L/E={nr:.6f}"
            cand.sort(key=lambda x: -x[0])
            beam = cand[:12]

        # B. Test larger-block moves (interleaved swaps, Faros, block insertions, random permutations)
        # Specifically test iterating the S_6 pattern recursively!
        best_r_gen = best_r
        best_gen_info = best_info
        for trial in range(200):
            pi = np.arange(M)
            tot_e = 0
            for st in range(1, 20):
                # Pick random block move on [a, b)
                tp = int(rng.integers(0, 4))
                if tp == 0:
                    # Adjacent swap
                    i = int(rng.integers(0, M - 1))
                    rho = np.arange(M)
                    rho[i], rho[i + 1] = i + 1, i
                elif tp == 1:
                    # Block swap [a, a+L1) and [a+L1, a+L1+L2)
                    a = int(rng.integers(0, M - 2))
                    L1 = int(rng.integers(1, max(2, (M - a) // 2)))
                    L2 = int(rng.integers(1, max(2, M - a - L1)))
                    rho = np.arange(M)
                    rho[a:a + L1] = np.arange(a + L2, a + L1 + L2)
                    rho[a + L1:a + L1 + L2] = np.arange(a, a + L2)
                elif tp == 2:
                    # Interval Faro of odd length L
                    L = int(rng.integers(3, M + 1))
                    if L % 2 == 0:
                        L -= 1
                    a = int(rng.integers(0, M - L + 1))
                    rho = np.arange(M)
                    for j in range(L):
                        rho[a + j] = a + (2 * j) % L
                else:
                    # Random permutation on a small sub-interval of length 4..8
                    L = int(rng.integers(3, min(9, M + 1)))
                    a = int(rng.integers(0, M - L + 1))
                    rho = np.arange(M)
                    rho[a:a + L] = a + rng.permutation(L)
                c = E_cost(rho)
                if c > 0:
                    pi = rho[pi]
                    tot_e += c
                    nl = L_log(pi)
                    nr = nl / tot_e
                    if nr > best_r_gen:
                        best_r_gen = nr
                        best_gen_info = f"RandMove st={st}, L={nl:.4f}, E={tot_e}, L/E={nr:.6f}"
        print(f"M={M:2d}: AdjBeam: {best_info} | Gen: {best_gen_info}")

if __name__ == "__main__":
    main()

"""
Adversarial Probe of Unit-Cost (M = 1) & Fixed-Cost (M = 2, 4) Strip-Shift Sequences on T_n^2
(n = 16, 32, 64, 128):
  1. Tests structured multi-scale candidate counterexamples (Tent, Tent-Cat, Nested Multi-Scale
     Corner, Dyadic-Frequency Alternating Sawtooth, Mini-Box Cat, Random) at unit cost M = 1
     (K = n/2 shifts) and cost M = 2 (K = n shifts).
  2. Runs fast multi-start SA directly maximizing Phi_edge(sigma) = (1/(2 n^2)) sum_e log2 d_e
     across n = 16, 32, 64, 128 at M = 1 and M = 2, and inspects the winning move structure!
  3. Tracks the exact per-step V-valley multiplier V_k = (1/n) sum_{e cut at step k} 1 / d_{k-1}(e)
     along every sequence, measuring whether ANY unit-cost sequence can sustain V_k >> 1!
"""
import math
import time
import numpy as np


def apply_moves_fast(n, moves):
    # Returns X, Y arrays of shape (n, n)
    X = np.repeat(np.arange(n, dtype=np.int32)[:, None], n, axis=1)
    Y = np.repeat(np.arange(n, dtype=np.int32)[None, :], n, axis=0)
    for axis, start, width, sgn in moves:
        if axis == 0:
            in_band = ((Y - start) % n) < width
            X = np.where(in_band, (X + sgn) % n, X)
        else:
            in_band = ((X - start) % n) < width
            Y = np.where(in_band, (Y + sgn) % n, Y)
    return X, Y


def eval_phi_edge(n, X, Y):
    def edge_logs_l1(ax):
        dx = np.abs(X - np.roll(X, -1, axis=ax))
        dx = np.minimum(dx, n - dx)
        dy = np.abs(Y - np.roll(Y, -1, axis=ax))
        dy = np.minimum(dy, n - dy)
        d2 = dx * dx + dy * dy
        return 0.5 * float(np.mean(np.log2(d2))), float(np.mean(dx + dy)), float(np.mean(d2 >= 16))

    p0, l0, t0 = edge_logs_l1(0)
    p1, l1, t1 = edge_logs_l1(1)
    return 0.5 * (p0 + p1), 0.5 * (l0 + l1), 0.5 * (t0 + t1)


def trace_v_valley(n, moves):
    # Compute exact step-by-step seam work V_k = (1/n) * sum_{e cut by move k} 1 / d_{k-1}(e)
    X = np.repeat(np.arange(n, dtype=np.int32)[:, None], n, axis=1)
    Y = np.repeat(np.arange(n, dtype=np.int32)[None, :], n, axis=0)
    V_list = []
    for axis, start, width, sgn in moves:
        # Compute current edge lengths BEFORE applying move
        in_b = (((Y - start) % n) < width) if axis == 0 else (((X - start) % n) < width)
        v_sum = 0.0
        for ax in (0, 1):
            cut = in_b ^ np.roll(in_b, -1, axis=ax)
            if np.any(cut):
                dx = np.abs(X - np.roll(X, -1, axis=ax))
                dx = np.minimum(dx, n - dx)
                dy = np.abs(Y - np.roll(Y, -1, axis=ax))
                dy = np.minimum(dy, n - dy)
                d = np.sqrt(dx[cut] ** 2 + dy[cut] ** 2)
                v_sum += float(np.sum(1.0 / d))
        V_list.append(v_sum / n)
        if axis == 0:
            X = np.where(in_b, (X + sgn) % n, X)
        else:
            Y = np.where(in_b, (Y + sgn) % n, Y)
    return float(np.mean(V_list)), float(np.max(V_list))


def make_candidates(n, K):
    cands = {}
    # 1. Tent shear (1D slope 1 on half-bands): K shifts at start=j, width=n//2 (or nested [j, n-j))
    cands["tent_1D"] = [(0, j % n, max(1, n - 2 * j), 1) for j in range(K)]
    # 2. Half-H + Half-V tent (slope 1/2 Cat-like)
    kh = K // 2
    kv = K - kh
    cands["tent_HV"] = (
        [(0, j % n, max(1, n - 2 * j), 1) for j in range(kh)]
        + [(1, j % n, max(1, n - 2 * j), 1) for j in range(kv)]
    )
    # 3. Alternating nested multi-scale corner (dyadic widths n/2, n/4, ..., 1)
    m_nest = []
    rem = K
    w = n // 2
    while rem > 0 and w >= 1:
        cnt = max(2, rem // 2) if w > 1 else rem
        cnt = min(cnt, rem)
        for j in range(cnt):
            m_nest.append((j % 2, 0, w, 1))
        rem -= cnt
        w //= 2
    cands["nested_corner"] = m_nest[:K]
    # 4. Dyadic checkerboard sawtooth (spread across all dyadic frequencies!)
    m_dyad = []
    for k in range(K):
        lvl = (k // 2) % int(round(math.log2(n)))
        w = max(1, n >> (lvl + 1))
        st = ((k * 37) % n)
        m_dyad.append((k % 2, st, w, 1 if (k % 4 < 2) else -1))
    cands["dyadic_freq"] = m_dyad
    # 5. Embedded Mini-Box Cat inside [0, w)^2 (w = max(4, n // 6))
    w_box = max(4, n // 6)
    m_box = []
    while len(m_box) < K:
        # H shear of slope 1 on [0, w_box)
        for j in range(1, w_box):
            if len(m_box) < K:
                m_box.append((0, j, w_box - j, 1))
        # V shear of slope 1 on [0, w_box)
        for j in range(1, w_box):
            if len(m_box) < K:
                m_box.append((1, j, w_box - j, 1))
        # Return shift
        for _ in range(w_box // 2):
            if len(m_box) < K:
                m_box.append((0, w_box, w_box, -1))
            if len(m_box) < K:
                m_box.append((1, w_box, w_box, -1))
    cands["minibox_cat"] = m_box[:K]
    return cands


def run_probe():
    rng = np.random.default_rng(2026)
    for M_cost in [1, 2]:
        print(f"\n=== Cost M = {M_cost} (K = {M_cost}*n/2 shifts) across n = 16, 32, 64, 128 ===")
        for n in [16, 32, 64, 128]:
            t0 = time.time()
            K = (M_cost * n) // 2
            cands = make_candidates(n, K)
            best_val = -1.0
            best_name = ""
            best_moves = None
            summary_parts = []
            for cname, moves in cands.items():
                X, Y = apply_moves_fast(n, moves)
                phi, l1, t4 = eval_phi_edge(n, X, Y)
                summary_parts.append(f"{cname}={phi:.3f}(L1={l1:.2f})")
                if phi > best_val:
                    best_val = phi
                    best_name = cname
                    best_moves = list(moves)

            # Fast SA starting from tent_HV and from random!
            n_iters = {16: 600, 32: 400, 64: 200, 128: 60}[n]
            for seed_id in range(2):
                if seed_id == 0:
                    cur = list(cands["tent_HV"])
                else:
                    cur = [
                        (int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1])))
                        for _ in range(K)
                    ]
                cur_val, _, _ = eval_phi_edge(n, *apply_moves_fast(n, cur))
                for it in range(n_iters):
                    T_temp = 0.02 * (0.01 ** (it / max(1, n_iters - 1)))
                    cand = list(cur)
                    idx = int(rng.integers(0, K))
                    if rng.random() < 0.7:
                        cand[idx] = (
                            int(rng.integers(0, 2)),
                            int(rng.integers(0, n)),
                            int(rng.integers(1, n)),
                            int(rng.choice([-1, 1])),
                        )
                    else:
                        idx2 = int(rng.integers(0, K))
                        cand[idx], cand[idx2] = cand[idx2], cand[idx]
                    val, _, _ = eval_phi_edge(n, *apply_moves_fast(n, cand))
                    if val >= cur_val or rng.random() < math.exp((val - cur_val) / T_temp):
                        cur = cand
                        cur_val = val
                        if val > best_val:
                            best_val = val
                            best_name = f"SA({seed_id})"
                            best_moves = list(cand)

            X_b, Y_b = apply_moves_fast(n, best_moves)
            phi_b, l1_b, t4_b = eval_phi_edge(n, X_b, Y_b)
            v_mean, v_max = trace_v_valley(n, best_moves)
            sw = sum(1 for i in range(1, K) if best_moves[i][0] != best_moves[i - 1][0])
            print(f"  n={n:3d} ({time.time()-t0:4.1f}s): " + ", ".join(summary_parts))
            print(f"       BEST={phi_b:.4f} [{best_name}, sw={sw}/{K}, L1={l1_b:.2f}, P(d>=4)={t4_b:.4f}, V_mean={v_mean:.2f}, V_max={v_max:.2f}]")


if __name__ == "__main__":
    run_probe()

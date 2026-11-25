"""
Adversarial Multi-Cost (M = 1, 2, 3, 4) Stress Test of Version D (2-Coordinate Pair-Free Real-2D Strip Game)
on T_n^2 (n = 16, 32, 64, 128) starting from UNIFORM (X_0, Y_0) = (1, 1) (exact backward-flow setup for
fixed half-band E_0 mixing in every terminal eps-disk!):
  1. Tests uniform alternating sweeps (which achieve (1+sqrt(2))^M => Score/M ~ 0.881),
     nested multi-scale cascades, butterfly-builders, and Baker/Cat flows across M = 1, 2, 3, 4.
  2. Runs multi-start Simulated Annealing directly maximizing Score / M on n = 16, 32, 64 at M = 1, 2, 3, 4!
  3. ALSO tests whether ANY single-step or multi-step exponential feedback (Score / M growing with n or M)
     occurs in Version D!
"""
import math
import numpy as np
from probe_version_d import run_version_d


def make_multiM_flows(n, M):
    K = (M * n) // 2
    flows = {}
    # 1. Uniform alternating H-sweep / V-sweep (each sweep of n/2 steps covers all n rows/cols evenly!)
    alt_sweeps = []
    for stage in range(M):
        ax = stage % 2
        for j in range(n // 2):
            alt_sweeps.append((ax, (2 * j) % n, n // 2, 1))
    flows["alt_sweep"] = alt_sweeps[:K]

    # 2. Simultaneous interwoven H/V sweeps (alternating every step!)
    inter_sw = []
    for k in range(K):
        ax = k % 2
        pos = ((k // 2) * 2) % n
        inter_sw.append((ax, pos, n // 2, 1))
    flows["inter_sw"] = inter_sw

    # 3. Stationary alternating H/V (all seams at 0 and n/2)
    flows["stat_HV"] = [(k % 2, 0, n // 2, 1) for k in range(K)]

    # 4. Butterfly-builder: harmonic concentration on rows 0..L then V-sweep then H-sweep!
    bb = []
    rem = K // 3
    j = 0
    while len(bb) < rem:
        cnt = max(1, rem // (2 ** (j + 1)))
        for _ in range(min(cnt, rem - len(bb))):
            bb.append((0, j % n, n // 2, 1))
        j += 1
    for t in range(K // 3):
        bb.append((1, (t * 2) % n, n // 2, 1))
    for t in range(K - len(bb)):
        bb.append((0, (t * 2) % n, n // 2, 1))
    flows["bf_build"] = bb[:K]

    # 5. Concentrated corner / mini-box Cat inside [0, w)^2 with w = n // (M + 1)
    w = max(3, n // (M + 1))
    mb = []
    while len(mb) < K:
        for j in range(1, w):
            if len(mb) < K:
                mb.append((0, j, w - j, 1))
        for j in range(1, w):
            if len(mb) < K:
                mb.append((1, j, w - j, 1))
    flows["minibox"] = mb[:K]

    # 6. Exact Arnold Cat / Tent-Cat (half-torus shears of slope 1: n/2 steps per shear!)
    cat = []
    for stage in range(M):
        ax = stage % 2
        for j in range(n // 2):
            # width = n - 2*j (tent profile)
            w_j = max(1, n - 2 * j)
            cat.append((ax, j % n, w_j, 1))
    flows["tent_cat"] = cat[:K]

    # 7. Narrow-width alternating sweeps (width = 1, 2, 4 — maximizing seam density? No, still 2 seams per step!)
    flows["narrow_sw"] = [(k % 2, (k // 2) % n, 1, 1) for k in range(K)]
    return flows


def main():
    print("=== VERSION D MULTI-COST STRESS TEST (M = 1, 2, 3, 4; init (X0, Y0) = (1, 1)) ===")
    for M in [1, 2, 3, 4]:
        print(f"\n--- Cost M = {M} ---")
        for n in [16, 32, 64, 128]:
            flows = make_multiM_flows(n, M)
            vals = {name: run_version_d(n, mv)[0] / M for name, mv in flows.items()}
            line = " | ".join(f"{k}={v:.3f}" for k, v in vals.items())
            print(f"  n={n:3d} (Score/M): {line}")

    print("\n=== VERSION D MULTI-START ADVERSARIAL SA ON Score/M (n = 16, 32, M = 1, 2, 3, 4) ===")
    rng = np.random.default_rng(777)
    for M in [1, 2, 3, 4]:
        for n in [16, 32]:
            K = (M * n) // 2
            flows = make_multiM_flows(n, M)
            best = 0.0
            best_src = ""
            starts = [
                ("alt_sweep", flows["alt_sweep"]),
                ("inter_sw", flows["inter_sw"]),
                ("random", [(int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1])))
                            for _ in range(K)]),
            ]
            for sname, init_mv in starts:
                cur = list(init_mv)
                cur_val = run_version_d(n, cur)[0]
                if cur_val > best:
                    best, best_src = cur_val, sname
                steps = 600 if n == 16 else 350
                for it in range(steps):
                    cand = list(cur)
                    idx = int(rng.integers(0, K))
                    cand[idx] = (int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1])))
                    val = run_version_d(n, cand)[0]
                    T = 0.08 * M * (1.0 - it / steps) + 1e-4
                    if val >= cur_val or rng.random() < math.exp((val - cur_val) / T):
                        cur, cur_val = cand, val
                        if val > best:
                            best, best_src = val, sname
            print(f"  M={M}, n={n:2d}: SA_max Score={best:.4f}, Score/M={best/M:.4f} (from {best_src})")


if __name__ == "__main__":
    main()

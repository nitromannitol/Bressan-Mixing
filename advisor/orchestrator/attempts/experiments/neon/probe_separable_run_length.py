import numpy as np


# ============================================================
# 3-SECOND ADVERSARIAL TEST OF Phi_run(E) AND Xi(E) ON SEPARABLE
# 2D FLOWS (1-pixel alternating row/column shifts H_Y, V_X on T_n^2)
# STARTING FROM E_0 = {0 <= y < n/2} AT FIXED COST M = 2.0!
#
#   Phi_run(E) = (1/n) sum_y log(1 + h(y)) + (1/n) sum_x log(1 + v(x))
#   Xi(E)      = (1/n^2) sum_{x,y} log(n / min(ell_H(x,y), ell_V(x,y)))
#   Also test general continuous separable flows (big multi-pixel shears
#   u(y), w(x) with sum (TV(u_k) + TV(w_k)) <= 2.0)!
# ============================================================

def calc_phi_run(E):
    # E shape (n, n) in {0, 1}, axis 0 = x, axis 1 = y
    n = E.shape[0]
    h = np.sum(E != np.roll(E, -1, axis=0), axis=0)  # horizontal jumps in each row y
    v = np.sum(E != np.roll(E, -1, axis=1), axis=1)  # vertical jumps in each col x
    return float(np.mean(np.log(1.0 + h)) + np.mean(np.log(1.0 + v)))


def calc_xi(E):
    n = E.shape[0]
    def run_lengths_1d(arr):
        # arr shape (n, n), compute run lengths along axis 0 (periodic)
        out = np.empty_like(arr, dtype=np.float64)
        for j in range(n):
            col = arr[:, j]
            diff = np.where(col != np.roll(col, 1))[0]
            if len(diff) == 0:
                out[:, j] = n
            else:
                k = len(diff)
                for idx in range(k):
                    a = diff[idx]
                    b = diff[(idx + 1) % k]
                    L = (b - a) % n
                    if a < b:
                        out[a:b, j] = L
                    else:
                        out[a:, j] = L
                        out[:b, j] = L
        return out
    ell_H = run_lengths_1d(E)
    ell_V = run_lengths_1d(E.T).T
    return float(np.mean(np.log(n / np.minimum(ell_H, ell_V))))


def apply_shift(E, axis, shifts):
    # shifts: integer array of length n; shift slice along `axis`
    # axis=0 means horizontal shear: x -> (x + u(y)) mod n (roll axis 0 by shifts[y])
    n = E.shape[0]
    out = np.empty_like(E)
    if axis == 0:
        for y in range(n):
            s = int(shifts[y]) % n
            out[:, y] = np.roll(E[:, y], s)
    else:
        for x in range(n):
            s = int(shifts[x]) % n
            out[x, :] = np.roll(E[x, :], s)
    return out


def tv_cost(shifts):
    n = len(shifts)
    # Periodic TV / n (in torus units [0, 1], pixel = 1/n)
    return float(np.sum(np.abs(np.roll(shifts, -1) - shifts))) / (n * n)


def greedy_1px_attack(n, budget=2.0, objective="phi_run"):
    E = np.zeros((n, n), dtype=np.int8)
    E[:, :n // 2] = 1
    score_fn = calc_phi_run if objective == "phi_run" else calc_xi
    spent = 0.0
    curr = score_fn(E)
    rng = np.random.default_rng(1234)
    # Try greedy 1-pixel interval/multi-interval H_Y, V_X AND multi-pixel teeth shears!
    while spent < budget - 1e-9:
        best_ratio = 0.0
        best_E = None
        best_cost = 0.0
        # Sample 120 candidate moves: intervals, combs, linear shears, random sparse shifts
        for _ in range(120):
            axis = int(rng.integers(0, 2))
            kind = int(rng.integers(0, 4))
            sh = np.zeros(n, dtype=int)
            if kind == 0:
                # 1-pixel interval shift
                a = int(rng.integers(0, n))
                L = int(rng.integers(1, n))
                idx = (a + np.arange(L)) % n
                sh[idx] = int(rng.choice([-1, 1]))
            elif kind == 1:
                # Multi-pixel step/block shift of amplitude amp
                a = int(rng.integers(0, n))
                L = int(rng.integers(1, max(2, n // 2)))
                amp = int(rng.integers(1, max(2, n // 2)))
                idx = (a + np.arange(L)) % n
                sh[idx] = amp * int(rng.choice([-1, 1]))
            elif kind == 2:
                # Periodic comb of K teeth of height amp
                K = int(rng.choice([2, 4, 8, max(2, int(np.sqrt(n)))]))
                K = min(K, n // 2)
                period = max(2, n // K)
                amp = int(rng.integers(1, max(2, n // (2 * K) + 1)))
                mask = (np.arange(n) % period) < (period // 2)
                sh[mask] = amp * int(rng.choice([-1, 1]))
            else:
                # Sawtooth / linear ramp of slope s
                s_val = int(rng.integers(1, max(2, n // 4)))
                pos = np.arange(n)
                sh = np.minimum(pos, n - pos) * s_val // (n // 2)
                sh = np.roll(sh, int(rng.integers(0, n)))

            c = tv_cost(sh)
            if c <= 1e-12 or spent + c > budget + 1e-9:
                continue
            E_new = apply_shift(E, axis, sh)
            sc = score_fn(E_new)
            gain = sc - curr
            if gain > 1e-9 and (gain / c) > best_ratio:
                best_ratio = gain / c
                best_E = E_new
                best_cost = c
        if best_E is None:
            break
        E = best_E
        spent += best_cost
        curr = score_fn(E)
    return curr, calc_phi_run(E), calc_xi(E), spent


def test_explicit_2stage_comb(n):
    # Explicit attempt to puncture EVERY column at cost O(1) via separable shears:
    # Stage 1: vertical comb of K = sqrt(n) teeth of height h = n / K? Wait: TV = 2*K*h / n^2 = 2/n?
    # NO! In torus units, pixel = 1/n: height H = h/n, TV = 2*K*H = 2*K*h/n!
    # Wait: check tv_cost(shifts)!!
    # shifts is in PIXELS (0..n), so physical u(y) = shifts[y] / n, and TV(u) = sum |u[y+1] - u[y]| = sum |shifts[y+1] - shifts[y]| / n!!
    # BUG CHECK! Earlier tv_cost divided by n*n instead of n!! FIX THAT RIGHT NOW!!
    pass


def main():
    # WAIT: fix tv_cost: physical u = shifts / n, so TV(u) = sum |shifts[i+1] - shifts[i]| / n!
    global tv_cost
    def tv_cost(shifts):
        n = len(shifts)
        return float(np.sum(np.abs(np.roll(shifts, -1) - shifts))) / n

    print("=" * 94)
    print("ADVERSARIAL TEST OF Phi_run(E) AND Xi(E) ON SEPARABLE SHEARS (BUDGET M = 2.0, n=8..64)")
    print("=" * 94)
    E0_scores = {}
    for n in [8, 16, 32, 64]:
        E0 = np.zeros((n, n), dtype=np.int8); E0[:, :n // 2] = 1
        p0, x0 = calc_phi_run(E0), calc_xi(E0)
        _, p1, x1, sp1 = greedy_1px_attack(n, budget=2.0, objective="phi_run")
        _, p2, x2, sp2 = greedy_1px_attack(n, budget=2.0, objective="xi")

        # Also test explicit "Shift narrow strip + Comb + Linear shear" (cost ~ 3.0)
        E_ex = E0.copy()
        w = max(1, int(round(np.sqrt(n))))
        # 1. Vertical shift of strip [0, w) by n/2 (TV = 2 * 0.5 = 1.0)
        sh1 = np.zeros(n, dtype=int); sh1[:w] = n // 2
        c1 = tv_cost(sh1); E_ex = apply_shift(E_ex, 1, sh1)
        # 2. Horizontal comb of K = n // (2*w) teeth of amp w (TV = 2*K*w/n = 1.0)
        sh2 = np.zeros(n, dtype=int); sh2[::2] = w
        # Wait: stride = 2*w or 2? If stride=2, K = n/2 teeth of amp 1 -> TV = 1.0!
        # Let's try K = sqrt(n) teeth of amp w = sqrt(n): TV = 2*sqrt(n)*sqrt(n)/n = 2.0!
        per = max(2, n // w)
        sh2 = np.where((np.arange(n) % per) < (per // 2), w, 0)
        c2 = tv_cost(sh2); E_ex = apply_shift(E_ex, 0, sh2)
        # 3. Linear vertical or horizontal shear (TV = 1.0)
        sh3 = np.minimum(np.arange(n), n - np.arange(n))
        c3 = tv_cost(sh3); E_ex = apply_shift(E_ex, 0, sh3)
        p_ex, x_ex = calc_phi_run(E_ex), calc_xi(E_ex)

        print(f"  n={n:2d} (logn={np.log(n):.2f}) | E0: Phi={p0:.3f}, Xi={x0:.3f} | "
              f"OptPhi(M={sp1:.2f}): Phi={p1:.3f}, Xi={x1:.3f} | "
              f"OptXi(M={sp2:.2f}): Phi={p2:.3f}, Xi={x2:.3f} | "
              f"Explicit(M={c1+c2+c3:.2f}): Phi={p_ex:.3f}, Xi={x_ex:.3f}", flush=True)


if __name__ == "__main__":
    main()

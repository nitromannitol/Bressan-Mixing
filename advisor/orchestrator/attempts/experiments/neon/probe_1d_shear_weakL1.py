"""
Test whether the 1D Moving-Trajectory Maximal Function f_tilde(x) obeys weak-(1,1)
under ARBITRARY time-dependent pure 1D alternating H/V shears (unlike 2D M_tube in Obstruction 56!):

  f_tilde(x) = sup_{r > 0} (1/r) * int_0^1 int_{W_{s,2}(x) - r}^{W_{s,2}(x) + r} |u'(s, eta)| d eta ds,
  g_tilde(x) = sup_{r > 0} (1/r) * int_0^1 int_{W_{s,1}(x) - r}^{W_{s,1}(x) + r} |h'(s, xi)| d xi ds.

On discrete T_n^2 (n = 16, 32, 64, 128), for a sequence of K = M*n//2 1D H/V strip shifts:
  - Horizontal move (0, a, w, sh) of cost 2*|sh|/n puts Dirac masses |sh|/n at seams a and a+w.
  - Along each trajectory x, we compute EXACTLY for every radius r = 1, 2, ..., n//2:
      H_x(r) = sum_{k: ax_k==0} |sh_k| * (1_{d(y_k(x), a_k) < r} + 1_{d(y_k(x), b_k) < r}),
      f_tilde(x) = max_{1 <= r <= n//2} H_x(r) / r  (normalized by total H-cost M_1 = sum |sh_k|*2/n!).
  - Note: in continuous units, r_cont = r / n, cost_cont = 2*|sh|/n, so:
      (1/r_cont) * sum (|sh|/n)*(hit) = (1/r) * sum |sh|*(hit) = H_x(r) / r!
    And weak-(1,1) ratio is:
      W_1(f_tilde) := max_{Lambda > 0} Lambda * |{x : f_tilde(x) >= Lambda}| / M_1!
  - We ALSO test:
      1. Explicit candidate conveyors (stationary seam + sweeping V-shears, alternating H/V rotations,
         multi-scale nested H/V shears, Baker/Cat, concentric separable Hamiltonian orbits),
      2. Multi-start Simulated Annealing directly maximizing W_1(f_tilde) over arbitrary 1D H/V shear sequences
         of total cost M = 1, 2 on n = 16, 32, 64!
      3. Direct measurement of the hyperbolic product bad-set area |{f_tilde(x) * g_tilde(x) > 1/2}| / (M^2 log(1/M))!
"""
import math
import numpy as np


def eval_f_g_tilde(n, moves):
    idx_i, idx_j = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
    x = idx_i.ravel().copy()
    y = idx_j.ravel().copy()
    N = n * n
    rmax = n // 2
    # Accumulate hit counts at each distance d in {0, 1, ..., rmax - 1} for H-seams and V-seams!
    # Wait: d(y, seam) in {0, 1, ..., n//2 - 1}: seam at a-0.5 has dist_int = min((y - a)%n, (a - 1 - y)%n) in [0, rmax-1]!
    # Then a seam is within radius r (r = 1..rmax) iff dist_int < r!
    # So cumsum over d = 0..rmax-1 gives EXACT H_x(r) for ALL r = 1..rmax simultaneously!
    hist_H = np.zeros((N, rmax), dtype=np.float64)
    hist_V = np.zeros((N, rmax), dtype=np.float64)
    M1_int = 0.0
    M2_int = 0.0
    arange_N = np.arange(N)

    for ax, a, w, sh in moves:
        b = (a + w) % n
        ash = float(abs(sh))
        if ax == 0:
            M1_int += 2.0 * ash
            d1 = np.minimum((y - a) % n, (a - 1 - y) % n)
            d2 = np.minimum((y - b) % n, (b - 1 - y) % n)
            np.add.at(hist_H, (arange_N, np.minimum(d1, rmax - 1)), ash)
            np.add.at(hist_H, (arange_N, np.minimum(d2, rmax - 1)), ash)
            in_b = ((y - a) % n) < w
            x[in_b] = (x[in_b] + sh) % n
        else:
            M2_int += 2.0 * ash
            d1 = np.minimum((x - a) % n, (a - 1 - x) % n)
            d2 = np.minimum((x - b) % n, (b - 1 - x) % n)
            np.add.at(hist_V, (arange_N, np.minimum(d1, rmax - 1)), ash)
            np.add.at(hist_V, (arange_N, np.minimum(d2, rmax - 1)), ash)
            in_b = ((x - a) % n) < w
            y[in_b] = (y[in_b] + sh) % n

    radii = np.arange(1, rmax + 1, dtype=np.float64)[None, :]
    f_tilde = np.max(np.cumsum(hist_H, axis=1) / radii, axis=1)
    g_tilde = np.max(np.cumsum(hist_V, axis=1) / radii, axis=1)

    M1 = M1_int / n
    M2 = M2_int / n

    def weak_l1(vals, M_cost):
        if M_cost <= 1e-12:
            return 0.0, 0.0
        sv = np.sort(vals)[::-1]
        fracs = (np.arange(1, N + 1, dtype=np.float64)) / N
        prods = sv * fracs / M_cost
        best_idx = int(np.argmax(prods))
        return float(prods[best_idx]), float(sv[best_idx])

    w1_f, lam_f = weak_l1(f_tilde, M1)
    w1_g, lam_g = weak_l1(g_tilde, M2)
    bad_prod = float(np.mean((f_tilde * g_tilde) > 0.5))
    return w1_f, lam_f, w1_g, lam_g, bad_prod, M1, M2


def main():
    print("=== PART 1: WEAK-(1,1) OF MOVING-TRAJECTORY 1D MAXIMAL FUNCTION f_tilde ON T_n^2 ===")
    for n in [16, 32, 64]:
        K = n  # total cost M = 2 (e.g. M1 = 1, M2 = 1)
        flows = {}
        # 1. Stationary H at 0 + rigid V drift (sweep)
        flows["statH_Vsw"] = [(0, 0, n // 2, 1) if k % 2 == 0 else (1, 0, n, 1) for k in range(K)]
        # 2. Stationary H at 0 + V step shear
        flows["statH_Vstep"] = [(0, 0, n // 2, 1) if k % 2 == 0 else (1, 0, n // 2, 1) for k in range(K)]
        # 3. Rigid rotation approximation (alternating linear tent H and V shears!)
        rot = []
        for j in range(n // 2):
            rot.append((0, j, max(1, n - 2 * j), 1))
            rot.append((1, j, max(1, n - 2 * j), -1))
        flows["linear_rot"] = rot
        # 4. Separable cusp Hamiltonian (H step at 0, V linear shear)
        cusp = []
        for j in range(n // 2):
            cusp.append((0, 0, n // 2, 1))
            cusp.append((1, j, max(1, n - 2 * j), 1))
        flows["cusp_ham"] = cusp
        # 5. Multi-scale nested H at 0 + V steps of dyadic widths (trying to build eccentric conveyor!)
        ecc = []
        for k in range(n // 2):
            ecc.append((0, 0, n // 2, 1))
            w_v = max(1, n // (2 ** ((k % int(math.log2(n))) + 1)))
            ecc.append((1, 0, w_v, 1))
        flows["nested_HV"] = ecc
        # 6. Expanding diagonal wave
        flows["diag_wave"] = [(k % 2, (k // 2) % n, n // 2, 1) for k in range(K)]

        print(f"\n--- n = {n} (K = {K}, M = 2) ---")
        for name, mv in flows.items():
            w1f, lf, w1g, lg, bp, M1, M2 = eval_f_g_tilde(n, mv)
            print(f"  {name:12s}: W1(f)={w1f:5.3f} (at Lam={lf:5.2f}, M1={M1:.2f}) | W1(g)={w1g:5.3f} (M2={M2:.2f}) | |fg>0.5|={bp:.4f}")

    print("\n=== PART 2: ADVERSARIAL SA DIRECTLY MAXIMIZING W1(f_tilde) (M = 2, n = 16, 32, 48) ===")
    rng = np.random.default_rng(999)
    for n in [16, 32, 48]:
        K = n  # cost M = 2
        best_w1 = 0.0
        best_info = ""
        for restart in range(3):
            if restart == 0:
                # Half H steps at 0, half arbitrary V moves
                cur = [(0, 0, n // 2, 1) if k % 2 == 0 else (1, int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1]))) for k in range(K)]
            elif restart == 1:
                cur = [(int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1]))) for _ in range(K)]
            else:
                # 1/4 H steps, 3/4 V steps (small M1, big M2 to allow huge V transport!)
                cur = [(0, 0, n // 2, 1) if k % 4 == 0 else (1, int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1]))) for k in range(K)]
            cur_val, cur_lam, _, _, _, cM1, cM2 = eval_f_g_tilde(n, cur)
            if cur_val > best_w1:
                best_w1, best_info = cur_val, f"r{restart} Lam={cur_lam:.2f} M1={cM1:.2f} M2={cM2:.2f}"
            iters = 500 if n <= 32 else 250
            for it in range(iters):
                cand = list(cur)
                idx = int(rng.integers(0, K))
                # allow shift in {-2, -1, 1, 2} or wait: keep |sh| = 1 so total M = 2 fixed!
                cand[idx] = (int(rng.integers(0, 2)), int(rng.integers(0, n)), int(rng.integers(1, n)), int(rng.choice([-1, 1])))
                val, lam, _, _, _, m1, m2 = eval_f_g_tilde(n, cand)
                T = 0.25 * (1.0 - it / iters) + 1e-4
                if val >= cur_val or rng.random() < math.exp((val - cur_val) / T):
                    cur, cur_val = cand, val
                    if val > best_w1:
                        best_w1, best_info = val, f"r{restart}@{it} Lam={lam:.2f} M1={m1:.2f} M2={m2:.2f}"
        print(f"  n={n:2d}: SA_max W1(f_tilde) = {best_w1:.4f} ({best_info})")


if __name__ == "__main__":
    main()

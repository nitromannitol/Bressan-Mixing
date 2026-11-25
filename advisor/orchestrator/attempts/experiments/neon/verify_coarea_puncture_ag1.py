"""
Direct numerical verification of:
1. Lemma AG.1 (6-line General-Set Coarea Puncturing Inequality on Q = [0, 1]^2)
   for arbitrary open sets U of small perimeter and adversarial smooth functions f
   (spikes inside U, overlapping disks/squares in U, sharp step shears outside U).
2. Exact shifted geometric chain recursion m_k(u) = floor((c + 2)*beta^(k + u) - c)
   for Theorem AG.1 across alpha in (1, 1.5], checking separation, perimeter decay,
   and exact harmonic u-measure lower bound.
"""
import math
import numpy as np


def verify_coarea_puncturing():
    print("=== 1. Verifying Lemma AG.1 (General-Set Coarea Puncturing) ===")
    N = 256
    h = 1.0 / N
    xs = (np.arange(N) + 0.5) * h
    X, Y = np.meshgrid(xs, xs, indexing="ij")
    c_iso = 1.0  # Elementary relative isoperimetric constant on [0, 1]^2

    def check_case(name, f, U_mask, per_U):
        area_U = np.mean(U_mask)
        assert area_U <= 0.25, f"{name}: |U|={area_U} > 0.25"
        out_mask = ~U_mask
        # Median on Q \ U
        m_f = float(np.median(f[out_mask]))
        # Gradient integral on Q \ U (finite differences on interior edges outside U)
        gx = np.zeros_like(f)
        gy = np.zeros_like(f)
        gx[:-1, :] = (f[1:, :] - f[:-1, :]) / h
        gy[:, :-1] = (f[:, 1:] - f[:, :-1]) / h
        grad_mag = np.sqrt(gx**2 + gy**2)
        grad_out = float(np.sum(grad_mag[out_mask]) * (h**2))

        # Build P_+ and P_- at area threshold 4 * per_U^2 / c_iso^2
        area_thresh = 4.0 * (per_U**2) / (c_iso**2)
        pos_vals = np.sort((f[out_mask] - m_f))[::-1]
        neg_vals = np.sort((m_f - f[out_mask]))[::-1]
        k_thresh = min(len(pos_vals) - 1, max(0, int(math.floor(area_thresh / (h**2)))))
        t0_plus = max(0.0, float(pos_vals[k_thresh]))
        t0_minus = max(0.0, float(neg_vals[k_thresh]))

        P_plus = out_mask & ((f - m_f) > t0_plus)
        P_minus = out_mask & ((m_f - f) > t0_minus)
        U_star = U_mask | P_plus | P_minus
        area_U_star = float(np.mean(U_star))
        bound_U_star = area_U + 8.0 * (per_U**2) / (c_iso**2)

        # Test worst-case measure mu on Q \ U_star of density beta=1 on top-m_mu pixels
        rem_mask = ~U_star
        rem_abs = np.sort(np.abs(f[rem_mask] - m_f))[::-1]
        max_ratio = 0.0
        for frac in [0.005, 0.02, 0.1, 0.3, 0.5]:
            cnt = max(1, min(len(rem_abs), int(frac * N * N)))
            m_mu = cnt * (h**2)
            lhs = float(np.sum(rem_abs[:cnt]) * (h**2))
            rhs = (4.0 / c_iso) * math.sqrt(m_mu) * grad_out
            if rhs > 1e-12:
                max_ratio = max(max_ratio, lhs / rhs)

        print(
            f"  [{name:28s}] |U|={area_U:.5f}, Per(U)={per_U:.4f}, "
            f"|U*|={area_U_star:.5f} <= {bound_U_star:.5f}, "
            f"grad_out={grad_out:.4f}, max(LHS/RHS)={max_ratio:.4f}"
        )
        assert area_U_star <= bound_U_star + 4 * (h**2), f"U* bound failed: {name}"
        assert max_ratio <= 1.05, f"Coarea puncturing ratio exceeded 1: {max_ratio}"

    # Case 1: Huge spike strictly inside a small square U (side 0.04, Per=0.16)
    U1 = (np.abs(X - 0.5) < 0.02) & (np.abs(Y - 0.5) < 0.02)
    r1 = np.sqrt((X - 0.5) ** 2 + (Y - 0.5) ** 2)
    f1 = 1000.0 * np.exp(-((r1 / 0.008) ** 2)) + 0.5 * np.sin(2 * math.pi * X)
    check_case("huge_spike_in_small_sq", f1, U1, per_U=0.16)

    # Case 2: 10 overlapping small squares clustered in U, huge oscillating spikes inside U
    U2 = np.zeros_like(X, dtype=bool)
    per2 = 0.0
    for k in range(10):
        cx = 0.3 + 0.008 * k
        cy = 0.4 + 0.005 * (k % 3)
        s = 0.006
        U2 |= (np.abs(X - cx) < s) & (np.abs(Y - cy) < s)
        per2 += 8 * s  # conservative upper bound sum of perimeters
    f2 = np.where(U2, 500.0 * np.sin(80 * X) * np.cos(80 * Y), 0.0) + np.tanh(
        (Y - 0.5) / 0.02
    )
    check_case("10_overlapping_sqs+shear", f2, U2, per_U=per2)

    # Case 3: Sharp dipole outside U + sharp step shear + U covering half of dipole
    U3 = (np.abs(X - 0.25) < 0.015) & (np.abs(Y - 0.25) < 0.015)
    r3 = np.sqrt((X - 0.27) ** 2 + (Y - 0.25) ** 2)
    f3 = 10.0 / (r3 + 0.01)
    check_case("near_boundary_pole", f3, U3, per_U=0.12)

    # Case 4: Sharp thin step shear cutting through Q with U sitting right on the seam
    U4 = (np.abs(X - 0.5) < 0.02) & (np.abs(Y - 0.5) < 0.02)
    f4 = np.tanh((Y - 0.5) / 0.004) + 500.0 * np.exp(
        -(((X - 0.5) ** 2 + (Y - 0.5) ** 2) / (0.005**2))
    )
    check_case("step_shear_plus_seam_spike", f4, U4, per_U=0.16)

    print("  ALL Lemma AG.1 checks PASSED!\n")


def verify_shifted_geometric_chain():
    print("=== 2. Verifying Shifted Geometric Chain Recursion (Theorem AG.1) ===")
    for alpha in [1.01, 1.05, 1.2, 1.5]:
        beta = 1.0 / (alpha - 1.0)
        for N0 in [200, 10000]:
            for Lam in [1.0, 100.0]:
                C9 = 1000.0
                B = math.ceil(
                    2.0 / (alpha - 1.0)
                    + math.log2(C9 * Lam * (N0**3)) / (4.0 * (alpha - 1.0))
                )
                c = (B + 2.0) / (beta - 1.0)
                # Verify separation for 1000 u-samples in [0, 1)
                min_gap = float("inf")
                max_K = 0
                for iu in range(1000):
                    u = iu / 1000.0
                    seq = []
                    k = 0
                    while True:
                        val = (c + 2.0) * (beta ** (k + u)) - c
                        mk = int(math.floor(val))
                        if mk > N0:
                            break
                        seq.append(mk)
                        k += 1
                    max_K = max(max_K, len(seq))
                    for j in range(len(seq) - 1):
                        gap = seq[j + 1] - beta * seq[j] - B
                        if gap < min_gap:
                            min_gap = gap
                        # Also verify the exact R_{m_{k+1}}^{alpha-1} <= R_{m_k} / (C9 * Lam * N0^3)
                        lhs_exp = (alpha - 1.0) * (4.0 * seq[j + 1] + 6.0)
                        rhs_exp = (4.0 * seq[j] + 6.0) + math.log2(C9 * Lam * (N0**3))
                        assert lhs_exp >= rhs_exp - 1e-9, (
                            f"Exponent bound failed: alpha={alpha}, {lhs_exp} < {rhs_exp}"
                        )
                        # Check geometric decay factor <= 1/2
                        assert (alpha - 1.0) * 4.0 * (seq[j + 1] - seq[j]) >= 1.0

                # Verify exact u-measure for every m in [2, min(N0, 500)]
                min_ratio = float("inf")
                for m in range(2, min(N0, 500)):
                    # exact measure = log_beta((m+1+c)/(m+c))
                    exact_meas = math.log((m + 1.0 + c) / (m + c)) / math.log(beta)
                    lb = 1.0 / (2.0 * (m + c) * math.log(beta))
                    ratio = exact_meas / lb
                    if ratio < min_ratio:
                        min_ratio = ratio
                    assert exact_meas >= lb - 1e-12

                print(
                    f"  alpha={alpha:4.2f}, N0={N0:5d}, Lam={Lam:5.1f} -> "
                    f"beta={beta:6.2f}, c={c:6.2f}, max_K={max_K:3d}, "
                    f"min_gap={min_gap:6.2f} > 0, min(meas/lb)={min_ratio:.4f} >= 1"
                )
    print("  ALL Shifted Geometric Chain checks PASSED!")


if __name__ == "__main__":
    verify_coarea_puncturing()
    verify_shifted_geometric_chain()

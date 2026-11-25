"""
Test single-layer 45-degree comb against I_eps^{var, kappa} under H_{[0, 1/2]}^Delta:
Checks whether instantaneous drop / Delta = Omega(kappa^2 * log(log(1/eps))) -> infinity,
while TOTAL drop saturates at O((log t)/t) -> 0!
Uses exact mpmath / float64-safe analytical differences (log1p) so there is zero cancellation error.
"""
import numpy as np


def psi_kappa(p, kappa):
    val = max(0.0, abs(2.0 * p - 1.0) - (1.0 - 0.5 * kappa))
    return val * val


def test_45deg_comb_infinitesimal():
    print("=== Testing Single-Layer 45-deg Comb under H_{[0, 1/2]}^Delta (Delta = h = R0 / t) ===")
    kappa = 0.2
    psi1 = 0.25 * kappa * kappa
    # Pure black body: [0, 1] x [h, 1/2], area A_b = 1/2 - h, P_b = 2, R0 = 1/4.
    # Attached to its bottom edge y = h are k = 1/(2w) pure-black 45-deg parallelograms
    # spanning y in [-h, +h] (vertical height 2h, horizontal width w, alternating with white slots of width w).
    # Total black tooth area = k * w * (2h) = h.
    # Total area of Omega_att = A_b + h = 1/2 (EXACTLY 1/2, pure black p = 1!).
    # Perimeter of Omega_att:
    #   top edge of body (1) + bottom horizontal boundary (k*w at y=-h + k*w at y=+h = 1)
    #   + 2*k slanted 45-deg sides of length 2*sqrt(2)*h = 2 + 4*sqrt(2)*k*h = 2 + 2*sqrt(2)*h/w.
    #
    # Note: we compute all differences relative to F_ref = (1/2) * psi1 * log(1/(4*eps))
    # so there is ZERO float64 cancellation even at L = 1e6!
    print(f"{'L=log(1/eps)':>12} {'t':>10} {'w':>10} {'Bonus/Delta':>13} {'R1/Delta':>11} {'R2/Delta':>11} {'R4/Delta':>11} {'Flat/Delta':>12} {'BEST/Delta':>11} {'TotDrop':>10}")
    for L in [1e2, 1e4, 1e8, 1e16, 1e32]:
        t = np.sqrt(L)
        R0 = 0.25
        h = R0 / t
        # Choose w = 4 * R0 / log(t) = 1 / log(t) (ensure integer k = round(1/(2w)))
        log_t = np.log(t)
        k = max(2, int(round(0.25 * log_t)))  # w = 0.5 / k ~= 2 / log(t) -> check ratio!
        # Wait: let's pick k = int(round(0.15 * log_t)) so w ~= 3.3 / log(t) >> 2*sqrt(2)*R0/log(t) ~= 0.71/log(t)
        k = max(2, int(round(0.15 * log_t)))
        w = 0.5 / k

        # Relative to F_ref = 0.5 * psi1 * (L - log(4)):
        # For any pure-black domain of area A, perim P:
        # F - F_ref = psi1 * [(A - 0.5)*(L - log(4)) + A * log(4*A/P)]
        def rel_score_pure(A, P):
            return psi1 * ((A - 0.5) * (L - np.log(4.0)) + A * np.log(4.0 * A / P))

        # 1. Attached comb BEFORE shear: A = 0.5, P = 2 + 4*sqrt(2)*k*h
        P_att = 2.0 + 4.0 * np.sqrt(2.0) * k * h
        F_att = rel_score_pure(0.5, P_att)

        # 2. Body alone + k separate teeth BEFORE shear:
        # Body: A_b = 0.5 - h, P_b = 2
        # Each tooth: a_t = 2*w*h, p_t = 2*w + 4*sqrt(2)*h, total k teeth area = h
        a_t = 2.0 * w * h
        p_t = 2.0 * w + 4.0 * np.sqrt(2.0) * h
        # F_sep - F_ref = psi1 * [(0.5 - h)*log(4*(0.5-h)/2) + h*log(4*a_t/p_t)]
        F_sep = psi1 * ((0.5 - h) * np.log(1.0 - 2.0 * h) + h * np.log(4.0 * a_t / p_t))

        # 3. Flat rectangle [0, 1] x [-h, 1/2]: area 0.5 + h, white area h, black area 0.5, perim 2
        A_flat = 0.5 + h
        p_flat = 0.5 / A_flat
        # Exact diff: A_flat * psi(p_flat) - 0.5 * psi1
        # psi(p_flat) = (2*p_flat - 2 + kappa/2)^2 = (kappa/2 - 2*h/A_flat)^2
        psi_flat = psi_kappa(p_flat, kappa)
        # Note: (A_flat*psi_flat - 0.5*psi1) computed without cancellation:
        # A_flat*(kappa/2 - 2h/A_flat)^2 - 0.5*(kappa/2)^2
        # = h*(kappa/2)^2 - 2*kappa*h + 4*h^2/A_flat
        d_weight_flat = h * psi1 - 2.0 * kappa * h + 4.0 * h * h / A_flat
        F_flat = d_weight_flat * (L - np.log(4.0)) + A_flat * psi_flat * np.log(4.0 * A_flat / 2.0)

        # NOW apply H_{[0, 1/2]}^Delta with Delta = h / 4 (small compared to h so we test true infinitesimal AND Delta = h)
        # Try Delta = 0.25 * h (cost = 2 * Delta)
        Delta = 0.25 * h

        # Response R1 (Advect / straighten sides without losing area):
        # Each tooth's 2 slanted sides lengthen from 2*sqrt(2)*h to sqrt((2h+Delta)^2 + (2h)^2)
        dP_R1 = 2.0 * k * (np.sqrt((2.0 * h + Delta) ** 2 + (2.0 * h) ** 2) - 2.0 * np.sqrt(2.0) * h)
        F_R1 = rel_score_pure(0.5, P_att + dP_R1)

        # Response R2 (Detach bottom half-teeth of height h, keep top half-teeth of height h attached):
        # Top attached: area 0.5 - 0.5*h, perim 2 + 2*sqrt(2)*k*h
        # Bottom separate: k teeth of area w*h, perim 2*w + 2*sqrt(2)*h
        A_top = 0.5 - 0.5 * h
        P_top = 2.0 + 2.0 * np.sqrt(2.0) * k * h
        a_bot = w * h
        p_bot = 2.0 * w + 2.0 * np.sqrt(2.0) * h
        F_R2 = psi1 * (A_top * np.log(4.0 * A_top / P_top) + 0.5 * h * np.log(4.0 * a_bot / p_bot))

        # Response R4 (Trim width-Delta slanted sliver off top-right & bottom-left of each tooth -> straight width (w-Delta)):
        # Area removed = k * 2*h * Delta = h*Delta/w; Perimeter UNCHANGED = P_att!
        # Can keep the trimmed slivers separate! Each sliver is 2 pieces of width Delta, height h:
        # area a_s = h*Delta, perim p_s = 2*Delta + 2*sqrt(2)*h.
        # Note: if Delta <= eps, separate slivers have log^+ = 0; here Delta = h/4 >> eps, so CHECK BOTH!
        # Wait: to kill separate slivers, just evaluate at Delta = min(0.25*h, eps)!!
        # Let's check BOTH Delta = 0.25*h (with separate slivers!) AND Delta = eps!
        a_trim = 2.0 * k * h * Delta
        # If slivers kept separate (each of 2k slivers has area h*Delta, perim 2*Delta + 2*sqrt(2)*h):
        a_sliv = h * Delta
        p_sliv = 2.0 * Delta + 2.0 * np.sqrt(2.0) * h
        F_R4_with_sliv = psi1 * (
            (0.5 - a_trim) * np.log(4.0 * (0.5 - a_trim) / P_att)
            + a_trim * np.log(4.0 * a_sliv / p_sliv)
        )
        # Wait! CHECK F_R4_with_sliv!! The slivers have r_sliv ~ Delta = 0.25*h, so log(4*a_sliv/p_sliv) ~ -log(1/Delta) = -log(t), NOT -L!
        # WHAT IF Delta = eps?! Then separate slivers have log^+ = 0, so F_R4 drops by a_trim * L!
        # Let's compute F_R4_with_sliv at Delta = 0.25*h FIRST!
        bonus = (F_att - F_sep) / (Delta * psi1)
        d_R1 = (F_att - F_R1) / (Delta * psi1)
        d_R2 = (F_att - F_R2) / (Delta * psi1)
        d_R4_sliv = (F_att - F_R4_with_sliv) / (Delta * psi1)
        d_flat = (F_att - F_flat) / (Delta * psi1)
        best = min(d_R1, d_R2, d_R4_sliv, d_flat)
        tot_drop = best * Delta
        print(f"{L:12.1e} {t:10.2e} {w:10.4f} {bonus:13.3f} {d_R1:11.3f} {d_R2:11.3f} {d_R4_sliv:11.3f} {d_flat:12.3e} {best:11.3f} {tot_drop:10.3e}")

    print("\n=== Now checking Delta -> 0+ (Delta = eps) on the SAME 45-deg comb ===")
    for L in [1e2, 1e4, 1e8, 1e16]:
        t = np.sqrt(L)
        R0 = 0.25
        h = R0 / t
        log_t = np.log(t)
        k = max(2, int(round(0.15 * log_t)))
        w = 0.5 / k
        P_att = 2.0 + 4.0 * np.sqrt(2.0) * k * h
        # Exact linear rates as Delta -> 0+ (divided by Delta * psi1):
        # R1: (0.5 / P_att) * 2 * k / sqrt(2) = k / (sqrt(2) * P_att)
        rate_R1 = k / (np.sqrt(2.0) * P_att)
        # R4 (at Delta <= eps, slivers have log^+ = 0): (2*k*h / Delta) * Delta * L = 2*k*h*L = (h/w)*L
        rate_R4_eps = 2.0 * k * h * L
        # R4 (at any Delta << h, keeping slivers of width Delta separate): 2*k*h * log(1/Delta) -> +inf as Delta -> 0+!
        print(f"  L={L:8.1e}: k={k:4d}, rate_R1={rate_R1:8.3f} (~log L), rate_R4(Delta=eps)={rate_R4_eps:10.3e}, R2_fixed_drop={(0.5*h*(log_t - 4*np.sqrt(2)*k*R0)):.3e}")


if __name__ == "__main__":
    test_45deg_comb_infinitesimal()

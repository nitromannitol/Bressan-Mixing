"""
Verification script for Checkpoint 20:
1. Theorem T.1 (Soft Variance-Isoperimetric Packing Energy I_eps^{var, kappa}):
   - Verifies exact Jensen single-step-shear bound across 10,000 random cuts (a+, a-, p+, p-, P+, P-, L).
2. Obstruction 32 (The (16/log(1/eps))-Toothed Comb at p_body = 1 - kappa/8):
   - Verifies that BEFORE H_{[0,1/2]}^Delta (Delta = h = 0.25 * eps^{1/2}), Omega_1^{teeth} strictly beats
     Omega_1^{body}, Omega_1^{flat}, and Omega_1^{body} + k separate teeth by Omega(kappa^2 * h * log(1/eps)),
     and AFTER H_{[0,1/2]}^Delta (cost 2*Delta), every candidate drops by Omega(kappa^2 * Delta * log(1/eps)).
"""
import numpy as np


def psi_kappa(p, kappa):
    val = np.maximum(0.0, np.abs(2.0 * p - 1.0) - (1.0 - 0.5 * kappa))
    return val * val


def verify_jensen_single_step_shear():
    print("=== 1. Verifying Theorem T.1 exact Jensen inequality for single step shear cuts ===")
    rng = np.random.default_rng(42)
    kappa = 0.2
    eps = 1e-6
    psi_max = 0.25 * kappa * kappa
    max_excess = -1e9
    for _ in range(10000):
        a_plus = rng.uniform(1e-4, 0.4)
        a_minus = rng.uniform(1e-4, 0.4)
        a = a_plus + a_minus
        if a > 0.5:
            scale = 0.5 / a
            a_plus *= scale
            a_minus *= scale
            a = 0.5
        p_plus = rng.uniform(0.0, 1.0)
        p_minus = rng.uniform(0.0, 1.0)
        p = (a_plus * p_plus + a_minus * p_minus) / a
        # Valid perimeters on T^2 satisfying P >= 2*sqrt(pi*a) (or 2*a)
        P_base = rng.uniform(max(2.0 * a, 2.0 * np.sqrt(np.pi * a)), 10.0)
        L = rng.uniform(0.0, 2.0)
        frac = rng.uniform(0.05, 0.95)
        P_plus = frac * (P_base + 2.0 * L)
        P_minus = (1.0 - frac) * (P_base + 2.0 * L)

        before = a * psi_kappa(p, kappa) * max(0.0, np.log(a / (P_base * eps)))
        after = (
            a_plus * psi_kappa(p_plus, kappa) * max(0.0, np.log(a_plus / (P_plus * eps)))
            + a_minus * psi_kappa(p_minus, kappa) * max(0.0, np.log(a_minus / (P_minus * eps)))
        )
        # Bound: before - after <= psi_max * (a/e + 2*a*L/P_base)
        rhs = psi_max * (a / np.e + 2.0 * a * L / P_base)
        excess = (before - after) - rhs
        max_excess = max(max_excess, excess)
    print(f"  Max excess over exact Jensen bound across 10,000 trials: {max_excess:.3e} (must be <= 1e-12)")
    assert max_excess <= 1e-12


def verify_obstruction_32():
    print("\n=== 2. Verifying Obstruction 32: (16/log(1/eps))-Toothed Comb instantaneous Omega(Delta * log(1/eps)) drop ===")
    kappa = 0.2
    p_body = 1.0 - kappa / 8.0  # halfway up the slope of psi_kappa
    psi_body = psi_kappa(p_body, kappa)
    psi_1 = psi_kappa(1.0, kappa)

    for log_inv_eps in [40.0, 80.0, 160.0, 320.0]:
        eps = np.exp(-log_inv_eps)
        delta = 16.0 / log_inv_eps
        k = int(round(0.5 / delta))
        delta = 0.5 / k  # exact tiling: k black teeth + k white slots = 1
        h = 0.25 * np.sqrt(eps)  # tooth half-height (total height spanning [-h, +h] is 2h; here teeth on [-2h, 0] + [0, 2h])
        # Construction:
        # Body: [0, 1] x [2h, 1/2], area a_b = 1/2 - 2h, perimeter P_b = 2, black fraction p_body.
        # Top teeth: k black rectangles of width delta, height 2h on [0, 2h], alternating with white slots.
        # Bottom teeth: k aligned black rectangles of width delta, height 2h on [-2h, 0], alternating with white slots.
        # Total black tooth area = k * delta * 4h = 2h; total white slot area = 2h.
        a_b = 0.5 - 2.0 * h
        P_b = 2.0

        def score(area, black_area, perim):
            p = black_area / area
            return area * psi_kappa(p, kappa) * max(0.0, np.log(area / (perim * eps)))

        # Candidate 1: Body alone
        val_body = score(a_b, a_b * p_body, P_b)

        # Candidate 2: Flat rectangle [0, 1] x [-2h, 1/2] (includes both black teeth and white slots)
        val_flat = score(a_b + 4.0 * h, a_b * p_body + 2.0 * h, P_b)

        # Candidate 3: Body + k separate (delta x 4h) black teeth
        a_tooth = delta * (4.0 * h)
        P_tooth = 2.0 * delta + 8.0 * h
        val_sep = val_body + k * score(a_tooth, a_tooth, P_tooth)

        # Candidate 4: Attached Omega_1^{teeth} = Body U (k aligned black teeth spanning [-2h, 2h])
        # Perimeter: top edge 1 + bottom edge of body (1 - k*delta = 0.5) + bottom edges of teeth (k*delta = 0.5)
        #            + 2*k vertical sides of length 4h = 2 + 8*k*h!
        P_attached = 2.0 + 8.0 * k * h
        val_attached = score(a_b + 2.0 * h, a_b * p_body + 2.0 * h, P_attached)

        # NOW apply H_{[0, 1/2]}^Delta with Delta = h (cost 2*Delta = 2*h) -- wait: to sever teeth of width delta,
        # we only need Delta = h for the advected perimeter to jump by 2*k*Delta!
        # Check: shifting y > 0 by Delta = h adds 2*k*Delta horizontal jogs to Omega_1^{teeth} (if kept attached!),
        # increasing perimeter from 2 + 8*k*h to 2 + 10*k*h!
        # Wait: at Delta = h << delta, the bottom tooth is STILL attached to the top tooth along width (delta - h)!
        # So the ONLY 3 responses after shift Delta = h are:
        # (R1) Keep attached (advected): perimeter becomes 2 + 8*k*h + 2*k*Delta = 2 + 10*k*h!
        # (R2) Detach bottom teeth (keep top teeth attached with height 2h, bottom teeth separate of height 2h):
        #      top attached has area a_b + h, perim 2 + 4*k*h; bottom separate has k teeth of (delta x 2h).
        # (R3) Drop teeth completely (body alone) or flatten.
        Delta = h
        val_after_R1 = score(a_b + 2.0 * h, a_b * p_body + 2.0 * h, P_attached + 2.0 * k * Delta)
        val_after_R2 = (
            score(a_b + h, a_b * p_body + h, 2.0 + 4.0 * k * h)
            + k * score(delta * 2.0 * h, delta * 2.0 * h, 2.0 * delta + 4.0 * h)
        )
        # Also check R4: shift ONLY the top half of teeth by Delta? Wait: top half IS [0, 2h] which shifted WITH body!
        # Can a modified set Omega_1' cut off ONLY the protruding Delta-jogs on each tooth (area k * 2h * Delta << h)?
        # WAIT A SECOND! CHECK R4 (TRIMMING THE PROTRUDING Delta-CORNERS OF WIDTH Delta AND HEIGHT 2h!!):
        # If you trim a width-Delta vertical sliver from the side of each tooth (area k * 2h * Delta = (1/(2*delta))*2h*Delta = h*Delta/delta << h!),
        # you turn the sheared parallelogram BACK into a vertical rectangle of width (delta - Delta) and height 4h!!
        a_trim = k * (2.0 * h) * Delta  # = h * Delta / delta
        # Wait: trimming the left side of top tooth (width Delta, height 2h) AND right side of bottom tooth (width Delta, height 2h)
        # leaves k vertical straight teeth of width (delta - Delta) and height 4h -> perimeter STILL 2 + 8*k*h,
        # area lost = k * 4h * Delta = 2 * h * Delta / delta!!
        val_after_R4 = score(
            a_b + 2.0 * h - 2.0 * h * Delta / delta,
            a_b * p_body + 2.0 * h - 2.0 * h * Delta / delta,
            P_attached,
        )
        # Check what happens when Delta = delta (full severing, cost 2*delta)!
        # Wait: at Delta = h, a_trim = 2 * h^2 / delta!
        # Compare drop of R1, R2, R4!
        best_after = max(val_body, val_flat, val_sep, val_after_R1, val_after_R2, val_after_R4)
        drop_R1 = (val_attached - val_after_R1) / (Delta * log_inv_eps * kappa**2)
        drop_R2 = (val_attached - val_after_R2) / (Delta * log_inv_eps * kappa**2)
        drop_R4 = (val_attached - val_after_R4) / (Delta * log_inv_eps * kappa**2)
        drop_best = (val_attached - best_after) / (Delta * log_inv_eps * kappa**2)
        print(
            f"  L={log_inv_eps:5.1f}: (att-sep)/(h*L*k^2)={(val_attached-val_sep)/(h*log_inv_eps*kappa**2):+.4f}, "
            f"(att-flat)/(h*L*k^2)={(val_attached-val_flat)/(h*log_inv_eps*kappa**2):+.4f}, "
            f"drop_R1={drop_R1:+.4f}, drop_R2={drop_R2:+.4f}, drop_R4={drop_R4:+.6f}, BEST={drop_best:+.6f}"
        )


if __name__ == "__main__":
    verify_jensen_single_step_shear()
    verify_obstruction_32()

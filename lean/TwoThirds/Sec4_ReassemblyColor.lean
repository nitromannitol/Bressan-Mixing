import TwoThirds.Sec4_PrepareAll
import TwoThirds.Sec4_SwapProfile

/-!
# Checker colors of the exchange slots

An exchange within one side of a center preserves the ordinary color. Across
consecutive centers, opposite sides also have the same ordinary color.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus stripes)

theorem Sec4_recutChecker_left {k t : ℕ} {D : Segment} {j : ℕ} (flip : Bool)
    {z : TwoTorus} (hl : Sec4_recutLeft k t D j ≤ rep z.1)
    (hr : rep z.1 < Sec4_recutCenter k t D j) :
    z ∈ Sec4_recutColor k t D flip ↔
      z ∈ Sec4_orient (Sec4_reserveFlip flip j) (stripes (Par.H k t / 2)) := by
  have hρ : 0 < Par.rho k t / 2 := div_pos (Sec4_rho_pos k t) (by norm_num)
  have h₀ : (j : ℝ) ≤ (rep z.1 - D.left) / (Par.rho k t / 2) + 1 / 2 := by
    unfold Sec4_recutLeft at hl
    have hh : (j : ℝ) ≤ (rep z.1 - D.left) / (Par.rho k t / 2) :=
      (le_div_iff₀ hρ).mpr (by linarith)
    linarith
  have h₁ : (rep z.1 - D.left) / (Par.rho k t / 2) + 1 / 2 < (j : ℝ) + 1 := by
    have hh := (div_lt_iff₀ hρ).mpr (show rep z.1 - D.left <
        ((j : ℝ) + 1 / 2) * (Par.rho k t / 2) by unfold Sec4_recutCenter at hr; linarith)
    linarith
  simpa only [Sec4_recutColor, if_true, eq_self] using
    (Sec4_checker_reserve (H := Par.H k t / 2) (r := Par.rho k t / 2) (α := D.left)
      (j := j) (i := j) flip (Or.inl rfl) h₀ h₁)

theorem Sec4_recutChecker_right {k t : ℕ} {D : Segment} {j : ℕ} (flip : Bool)
    {z : TwoTorus} (hl : Sec4_recutCenter k t D j ≤ rep z.1)
    (hr : rep z.1 < Sec4_recutLeft k t D (j + 1)) :
    z ∈ Sec4_recutColor k t D flip ↔
      z ∈ Sec4_orient (!Sec4_reserveFlip flip j) (stripes (Par.H k t / 2)) := by
  have hρ : 0 < Par.rho k t / 2 := div_pos (Sec4_rho_pos k t) (by norm_num)
  have h₀ : ((j + 1 : ℕ) : ℝ) ≤ (rep z.1 - D.left) / (Par.rho k t / 2) + 1 / 2 := by
    have h := (le_div_iff₀ hρ).mpr (show ((j : ℝ) + 1 / 2) * (Par.rho k t / 2) ≤ rep z.1 - D.left
      by unfold Sec4_recutCenter at hl; linarith)
    push_cast
    linarith
  have h₁ : (rep z.1 - D.left) / (Par.rho k t / 2) + 1 / 2 < ((j + 1 : ℕ) : ℝ) + 1 := by
    unfold Sec4_recutLeft at hr
    have h := (div_lt_iff₀ hρ).mpr (show rep z.1 - D.left <
        ((j + 1 : ℕ) : ℝ) * (Par.rho k t / 2) by linarith)
    linarith
  simpa only [Sec4_recutColor, if_neg (show j + 1 ≠ j by omega)] using
    (Sec4_checker_reserve (H := Par.H k t / 2) (r := Par.rho k t / 2) (α := D.left)
      (j := j) (i := j + 1) flip (Or.inr rfl) h₀ h₁)

theorem Sec4_reserveFlip_succ (flip : Bool) (j : ℕ) :
    Sec4_reserveFlip flip (j + 1) = !Sec4_reserveFlip flip j := by
  by_cases h : Even j <;> simp [Sec4_reserveFlip, Nat.even_add_one, h]

theorem Sec4_orient_rows_snd (H : ℝ) (flip : Bool) (z w : TwoTorus) (h : z.2 = w.2) :
    z ∈ Sec4_orient flip (stripes H) ↔ w ∈ Sec4_orient flip (stripes H) := by
  cases flip <;> simp [Sec4_orient, mem_stripes_iff, h]

theorem Sec4_F_snd (k J : ℕ) (z w : TwoTorus) (h : z.2 = w.2) :
    z ∈ Par.F k J ↔ w ∈ Par.F k J := by
  simp [Par.F, mem_stripes_iff, h]

theorem Sec4_rowsR_snd (H : ℝ) (z w : TwoTorus) (h : z.2 = w.2) :
    z ∈ rowsR H ↔ w ∈ rowsR H := by simp [rowsR, h]

end TwoThirds

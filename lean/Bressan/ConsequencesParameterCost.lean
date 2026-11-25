import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # A limitation of optimizing the proven finite-band price expression -/
noncomputable section
namespace Bressan.Consequences

/-- The budget parameter B+J necessarily has order at least L/log L at
mesh B^(-J). This concerns the particular budget expression, with no
assertion bounding below the action of an actual flow. -/
theorem parameter_price_lower {B J : ℕ} (base : 1 ≤ B) (large : Real.exp 1 ≤ Real.log ((B:ℝ)^J)) :
    Real.log ((B:ℝ)^J)/Real.log (Real.log ((B:ℝ)^J)) ≤ (B:ℝ) + J := by
  let L := Real.log ((B:ℝ)^J)
  let S := (B:ℝ)+J
  change L/Real.log L ≤ S
  have bp : (1:ℝ) ≤ B := by exact_mod_cast base
  have bpos : 0 < (B:ℝ) := by linarith
  have bj : (B:ℝ) ≤ S := by dsimp [S]; linarith [Nat.cast_nonneg (α := ℝ) J]
  have js : (J:ℝ) ≤ S := by dsimp [S]; linarith
  have lpos : 0 < L := (Real.exp_pos 1).trans_le large
  have one : 1 ≤ Real.log L := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) large
  have jn : 0 ≤ (J:ℝ) := by positivity
  have lbound : L ≤ S*Real.log S := by
    change Real.log ((B:ℝ)^J) ≤ _
    rw [Real.log_pow]
    exact mul_le_mul js (Real.log_le_log bpos bj) (Real.log_nonneg bp) (jn.trans js)
  by_cases s : S ≤ L
  · exact (div_le_iff₀ (show 0 < Real.log L by linarith)).mpr (lbound.trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (bpos.trans_le bj) s) (jn.trans js)))
  · exact (div_le_self lpos.le one).trans (le_of_not_ge s)

end Bressan.Consequences

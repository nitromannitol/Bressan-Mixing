import Mathlib

/-! # The one-sided maximal inequality on the real line -/
noncomputable section
open Set MeasureTheory

namespace Bressan

/-- The non-strict level set of the one-sided maximal function on the line.
A true Boolean selects forward intervals. -/
def oneSidedMaximalLevel (f : ℝ → ℝ) (level : ℝ) (forward : Bool) : Set ℝ :=
  {x | ∀ t < level, ∃ h > 0,
    t * h < if forward then ∫ y in x..x+h, f y else ∫ y in x-h..x, f y}

/-- The one-sided maximal function has weak type `(1,1)` with constant one. -/
theorem volume_oneSidedMaximalLevel_le {f : ℝ → ℝ} (hf : Integrable f)
    (hpos : 0 ≤ᵐ[volume] f) {level : ℝ} (hlevel : 0 < level) (forward : Bool) :
    volume (oneSidedMaximalLevel f level forward) ≤ ENNReal.ofReal ((∫ x, f x) / level) := by
  sorry

end Bressan

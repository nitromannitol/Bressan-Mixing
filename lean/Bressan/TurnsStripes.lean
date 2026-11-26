import Bressan.TurnsTheorem

/-! # Corollary 3 of the paper *Mixing by turns and shears*

By the estimate along vertical chords, every disk `K` of radius `2h < 1/4` satisfies
`||K ∩ A_h| - |K|/2| ≤ h² = |K|/(4π)`, so `A_h` is `1/4`-mixed at scale `2h`, and Theorem 1 with
`κ = 1/4`, `η = 1/32` and `ε = 2h` gives the lower bound. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Bressan.Turns

/-- The stripes of period `h` are `1/4`-mixed at scale `2h` when `h < 1/8192` and `1/h` is an
integer. -/
theorem stripes_mixed {h : ℝ} (h0 : 0 < h) (hsmall : h < 1/8192) (hn : ∃ n : ℕ, h = 1 / n) :
    Mixed (stripes h) (1/4) (2*h) := by
  sorry

/-- Corollary 3 of the paper *Mixing by turns and shears*. -/
theorem stripes_lower_bound : StripesLowerBound := by
  intro h h0 hsmall hn ms hv herr
  have hε : (0:ℝ) < 2*h := by positivity
  have key := lower_bound (1/4) (1/32) (2*h) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hε (by linarith) ms hv (stripes h) (measurableSet_stripes h)
    (stripes_mixed h0 hsmall hn) herr
  have hsq : 2*h < (1/4/16)^2 := by norm_num; linarith
  have e : ∀ L X : ℝ, 1/4 * L / (32 * X) = L / (128 * X) := by
    intro L X
    rw [one_div, inv_mul_eq_div, div_div, ← mul_assoc]
    norm_num
  have := key.2 hsq
  rw [e] at this
  exact this

end Bressan.Turns

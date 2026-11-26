import Bressan.Statement

/-! # Disks and stripes on the torus

A disk of radius `r ≤ 1/2` on the torus has area `π r²`; the stripes are measurable and the lower
half has area `1/2`; and, by the estimate along vertical chords, every disk `K` of radius
`2h < 1/4` satisfies `||K ∩ A_h| - |K|/2| ≤ h² = |K|/(4π)`, so `A_h` is `1/4`-mixed at scale `2h`. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Bressan.Turns

/-- A disk of radius `r ≤ 1/2` on the torus has area `π r²`. -/
theorem volume_disk (c : TwoTorus) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    volume (disk c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  sorry

/-- The stripes are measurable. -/
theorem measurableSet_stripes (h : ℝ) : MeasurableSet (stripes h) := by
  sorry

/-- The lower half of the torus has area `1/2`. -/
theorem volume_stripes_one : volume (stripes 1) = 1/2 := by
  sorry

/-- The stripes of period `h` are `1/4`-mixed at scale `2h` when `h < 1/8192` and `1/h` is an
integer. -/
theorem stripes_mixed {h : ℝ} (h0 : 0 < h) (hsmall : h < 1/8192) (hn : ∃ n : ℕ, h = 1 / n) :
    Mixed (stripes h) (1/4) (2*h) := by
  sorry

end Bressan.Turns

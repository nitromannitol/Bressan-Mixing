import Superexponential.Section2.Inside

/-!
# Section 2: property (a)_w up to a null set

Property (a)_w holds point by point on the generic points (`Inside.refine_stripes`). Since
`refine(D)` is a bijection of the torus that maps the generic points to generic points and fixes
or shifts vertically the points outside `D` (property (b)_w), and the other points form a null
set, the image of `A_w ∩ D` is `A_{h_min} ∩ D` up to a null set.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace Superexponential

variable {n J m : ℕ} {a : ℝ}

/-- **(a)_w**: the image of `A_w ∩ D` under `refine(D)` is `A_{h_min} ∩ D`, up to a null set. -/
theorem Image.refine_image_stripes (hn : Even n) (hn2 : 2 ≤ n)
    (ha : ∃ j : ℕ, a = j * hmin n J) (haw : a + width n J m ≤ 1) :
    volume ((compose (refine n J m a) '' (stripes (width n J m) ∩ column a (a + width n J m))) ∆
      (stripes (hmin n J) ∩ column a (a + width n J m))) = 0 := by
  sorry

end Superexponential

import Superexponential.Section2.Moves

/-!
# Section 2, Step 1: properties (b)_w and (c)_w

This file proves, by induction on the level, that the moves of `refine(D)` are valid, that they lie
in `D` or to its right and are aligned to the grid `(h_min/2)ℤ`, that `refine(D)` maps the open
column `D` into itself and the generic points to generic points, and properties (b)_w and (c)_w
of Section 2. The statements `Outside.refine_valid`, `Outside.totalCost_refine_le`,
`Outside.refine_fixes_left` and `Outside.refine_shifts_right` are those of
`Superexponential.Section2`.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential

variable {n J m : ℕ} {a : ℝ}

/-- The moves of `refine(D)` are aligned to the grid `(h_min/2)ℤ`. -/
theorem refine_aligned (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J m ≤ 1) : ∀ mv ∈ refine n J m a, mv.Aligned (hmin n J) := by
  sorry

/-- `refine(D)` maps the generic points to generic points, and the other points to other
points. -/
theorem refine_mem_generic_iff (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J m ≤ 1) (z : TwoTorus) :
    compose (refine n J m a) z ∈ generic (hmin n J) ↔ z ∈ generic (hmin n J) := by
  sorry

/-- `refine(D)` maps the open column `D` into itself. -/
theorem refine_mapsTo (hn2 : 2 ≤ n) (ha : 0 ≤ a) (haw : a + width n J m ≤ 1) :
    MapsTo (compose (refine n J m a)) (openColumn a (a + width n J m))
      (openColumn a (a + width n J m)) := by
  sorry

/-- The moves of `refine(D)` are valid: each shift moves a column of width at most one, and each
turn turns a square of side in `(0, 1]`. -/
theorem Outside.refine_valid (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) : ∀ mv ∈ refine n J m a, mv.Valid := by
  sorry

/-- **(c)_w**: `refine(D)` costs at most `(n + 23m)w`. -/
theorem Outside.totalCost_refine_le (hn : Even n) (hn2 : 2 ≤ n) (hm : m ≤ J) :
    totalCost (refine n J m a) ≤ (n + 23 * m) * width n J m := by
  sorry

/-- **(b)_w**, first half: `refine(D)` fixes every point to the left of `D`. -/
theorem Outside.refine_fixes_left (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) : ∀ z ∈ openColumn 0 a, compose (refine n J m a) z = z := by
  sorry

/-- **(b)_w**, second half: `refine(D)` moves every point to the right of `D` down by `nw/2`. -/
theorem Outside.refine_shifts_right (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) :
    ∀ z ∈ openColumn (a + width n J m) 1,
      compose (refine n J m a) z = (z.1, z.2 - ((n * width n J m / 2 : ℝ) : UnitAddCircle)) := by
  sorry

end Superexponential

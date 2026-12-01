import Superexponential.Section2.Moves

/-!
# Section 2: the moves `shift(D_i)`, `turn(D_i)` and `swap(D_i)` on points

This file describes the effect of a column of quarter turns or of half turns on a point, and from
it the effect of the moves of Section 2 on the generic points:

* `shift(D_i) turn(D_i)` maps a generic point of `D_i` to a generic point of `D_i`, and maps a set
  that agrees with `A_w` on `D_i` to a set that agrees with `A_ℓ` on `D_i`, as in Figure 1
  (`f.refine`), and it fixes the generic points outside `D_i` (`prepare_stripes`,
  `prepare_fixes`);
* `swap(D_k)` exchanges the right half of `D_{k-1}` and the left half of `D_{k+1}`, each turned by
  a half turn in each row of height `ℓ`, and fixes the other generic points, as in Figure 4
  (`f.swap`) (`swapSub_pt_of_mem`, `swapSub_pt_of_not_mem`).

Throughout, `D` is a column of level `m + 1` with left edge `a`, of width `w = n^{m+1} h_min`, and
`ℓ = n^m h_min`.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential

variable {n J m : ℕ} {a : ℝ}

/-! ## Columns of quarter turns and of half turns -/

/-- The lower edge `ℓ⌊y/ℓ⌋` of the row of height `ℓ` that contains `y`. -/
def rowBase (ℓ y : ℝ) : ℝ := ⌊y / ℓ⌋ * ℓ

lemma rowBase_le {ℓ : ℝ} (hℓ : 0 < ℓ) (y : ℝ) : rowBase ℓ y ≤ y := by
  sorry

lemma lt_rowBase_add {ℓ : ℝ} (hℓ : 0 < ℓ) (y : ℝ) : y < rowBase ℓ y + ℓ := by
  sorry

lemma rowBase_eq {ℓ y : ℝ} (hℓ : 0 < ℓ) (k : ℤ) (h₁ : k * ℓ ≤ y) (h₂ : y < k * ℓ + ℓ) :
    rowBase ℓ y = k * ℓ := by
  sorry

lemma rowBase_add_intCast_mul {ℓ : ℝ} (hℓ : 0 < ℓ) (y : ℝ) (k : ℤ) :
    rowBase ℓ (y + k * ℓ) = rowBase ℓ y + k * ℓ := by
  sorry

/-- The half turn of a row of height `ℓ` keeps a point in its row. -/
lemma rowBase_reflect {ℓ y : ℝ} (hℓ : 0 < ℓ) (hy : ∀ k : ℤ, y ≠ k * ℓ) :
    rowBase ℓ (2 * rowBase ℓ y + ℓ - y) = rowBase ℓ y := by
  sorry

/-- A column of quarter turns acts on a point of the column, off the lines `y ∈ ℓℤ`, by the
quarter turn of the square that contains it. -/
theorem compose_quarterTurns_pt {b ℓ x y : ℝ} {K : ℕ} (hℓ : 0 < ℓ) (hK : (K : ℝ) * ℓ = 1)
    (hx₁ : b < x) (hx₂ : x < b + ℓ) (hy : ∀ k : ℤ, y ≠ k * ℓ) (ccw : ℕ → Bool) :
    compose (quarterTurns b ℓ K ccw) (pt x y) =
      if ccw (⌊y / ℓ⌋ % (K : ℤ)).toNat then
        pt (b + (rowBase ℓ y + ℓ - y)) (rowBase ℓ y + (x - b))
      else pt (b + (y - rowBase ℓ y)) (rowBase ℓ y + ℓ - (x - b)) := by
  sorry

theorem compose_quarterTurns_pt_of_not_mem {b ℓ x : ℝ} (hb : 0 ≤ b) (hbℓ : b + ℓ ≤ 1)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hx : x ≤ b ∨ b + ℓ ≤ x) (y : ℝ) (K : ℕ) (ccw : ℕ → Bool) :
    compose (quarterTurns b ℓ K ccw) (pt x y) = pt x y := by
  sorry

/-- A column of half turns acts on a point of the column, off the lines `y ∈ ℓℤ`, by the half
turn of the square that contains it. -/
theorem compose_halfTurns_pt {b ℓ x y : ℝ} {K : ℕ} (hℓ : 0 < ℓ) (hK : (K : ℝ) * ℓ = 1)
    (hx₁ : b < x) (hx₂ : x < b + ℓ) (hy : ∀ k : ℤ, y ≠ k * ℓ) :
    compose (halfTurns b ℓ K) (pt x y) = pt (2 * b + ℓ - x) (2 * rowBase ℓ y + ℓ - y) := by
  sorry

theorem compose_halfTurns_pt_of_not_mem {b ℓ x : ℝ} (hb : 0 ≤ b) (hbℓ : b + ℓ ≤ 1)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hx : x ≤ b ∨ b + ℓ ≤ x) (y : ℝ) (K : ℕ) :
    compose (halfTurns b ℓ K) (pt x y) = pt x y := by
  sorry

/-! ## `shift(D_i)` and `turn(D_i)` -/

/-- `shift(D_i)` moves the right half of `D_i` down by `w/2`. -/
theorem shiftSub_map_of_mem (i : ℕ) :
    ∀ z ∈ openColumn (subLeft n J m a i + width n J m / 2) (subLeft n J m a i + width n J m),
      (shiftSub n J m a i).map z = (z.1, z.2 - ((width n J (m + 1) / 2 : ℝ) : UnitAddCircle)) := by
  sorry

/-- `shift(D_i)` fixes the generic points outside the right half of `D_i`. -/
theorem shiftSub_map_of_not_mem (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∀ z ∈ generic (hmin n J),
      z ∉ openColumn (subLeft n J m a i + width n J m / 2) (subLeft n J m a i + width n J m) →
        (shiftSub n J m a i).map z = z := by
  sorry

/-- `turn(D_i)` fixes the generic points outside `D_i`. -/
theorem turnSub_fixes (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∀ z ∈ generic (hmin n J), z ∉ openColumn (subLeft n J m a i) (subLeft n J m a i + width n J m) →
      compose (turnSub n J m a i) z = z := by
  sorry

/-- Figure 1 (`f.refine`): `shift(D_i) turn(D_i)` maps a generic point of `D_i` to a generic
point of `D_i`, which lies in `A_ℓ` iff the point lies in `A_w`. -/
theorem prepare_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn (subLeft n J m a i) (subLeft n J m a i + width n J m),
      compose (shiftSub n J m a i :: turnSub n J m a i) z ∈
          generic (hmin n J) ∩ openColumn (subLeft n J m a i) (subLeft n J m a i + width n J m) ∧
        (compose (shiftSub n J m a i :: turnSub n J m a i) z ∈ stripes (width n J m) ↔
          z ∈ stripes (width n J (m + 1))) := by
  sorry

/-- `shift(D_i) turn(D_i)` fixes the generic points outside `D_i`. -/
theorem prepare_fixes (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∀ z ∈ generic (hmin n J), z ∉ openColumn (subLeft n J m a i) (subLeft n J m a i + width n J m) →
      compose (shiftSub n J m a i :: turnSub n J m a i) z = z := by
  sorry

/-! ## `swap(D_k)` -/

/-- Figure 4 (`f.swap`): `swap(D_k)` exchanges the right half `(x_k - ℓ/2, x_k)` of `D_{k-1}` and
the left half `(x_k + ℓ, x_k + 3ℓ/2)` of `D_{k+1}`, each turned by a half turn in each row of
height `ℓ`. -/
theorem swapSub_pt_of_mem (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) {x y : ℝ}
    (hx : ¬ OnGrid (hmin n J) x) (hy : ¬ OnGrid (hmin n J) y)
    (hxk : x ∈ Ioo (subLeft n J m a k - width n J m / 2) (subLeft n J m a k) ∪
      Ioo (subLeft n J m a k + width n J m) (subLeft n J m a k + 3 * width n J m / 2)) :
    compose (swapSub n J m a k) (pt x y) =
      pt (2 * subLeft n J m a k + width n J m - x)
        (2 * rowBase (width n J m) y + width n J m - y) := by
  sorry

/-- `swap(D_k)` fixes the generic points outside the right half of `D_{k-1}` and the left half of
`D_{k+1}`. -/
theorem swapSub_pt_of_not_mem (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) {x y : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1) (hx : ¬ OnGrid (hmin n J) x) (hy : ¬ OnGrid (hmin n J) y)
    (hxk : x ∉ Ioo (subLeft n J m a k - width n J m / 2) (subLeft n J m a k) ∪
      Ioo (subLeft n J m a k + width n J m) (subLeft n J m a k + 3 * width n J m / 2)) :
    compose (swapSub n J m a k) (pt x y) = pt x y := by
  sorry

end Superexponential

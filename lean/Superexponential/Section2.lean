import Superexponential.Section2.Image

/-!
# Section 2 (`s.stripes`): the proof of Proposition 1.3

This file states the results of Section 2 of the paper. The definitions are in
`Superexponential.Section2.Defs`: the finest scale `hmin n J = n^{-J}`, the widths
`width n J m = n^m h_min`, the subcolumns `D_i` with left edges `subLeft n J m a i`, the moves
`shiftSub` (`shift(D_i)`), `turnSub` (`turn(D_i)`) and `swapSub` (`swap(D_i)`), the sequence
`refine n J m a` (`refine(D)`, by the base case and the recursion (2.1)) and the direct order
`direct n J m a` (2.3).

Fix an even `n ≥ 2` and `J`. A column `D = ([a, a + w] × ℝ) mod ℤ²` of level `m` has width
`w = n^m h_min`; we assume that it lies in `[0, 1]`, that is `0 ≤ a` and `a + w ≤ 1`, and for (a)_w,
(2.2) and (2.3) that its left edge `a` is a multiple of `h_min`, as are those of all the columns
that `refine(𝕋²)` uses.

The paper's statements hold up to its conventions on boundaries. Here:

* (b)_w (`refine_fixes_left`, `refine_shifts_right`) and (c)_w (`totalCost_refine_le`) hold
  exactly, with "to the left of `D`" meaning `0 < x < a` and "to the right of `D`" meaning
  `a + w < x < 1`: the line `x = 0` lies in the columns `[a' + w'/2, 1]` of the base case;
* (a)_w, (2.2) and (2.3) hold exactly on the set `generic h_min` of the points with neither
  coordinate in `(h_min/2)ℤ` (`refine_stripes`, `exchange`, `direct_stripes`), which has full
  measure, and (a)_w holds as stated in the paper up to a null set (`refine_image_stripes`).

Step 3 is `refine_eq_direct_shift`: on the generic points of `D`, (2.1) and (2.3) differ by a
vertical shift by a multiple of `w/2`, which maps `A_{h_min}` to itself.

Proposition 1.3 (`Superexponential.discrete`) follows from (a)_1 and (c)_1 for `D = 𝕋²`, in
`Superexponential.Discrete`.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace Superexponential

variable {n J m : ℕ} {a : ℝ}

/-- The moves of `refine(D)` are valid: each shift moves a column of width at most one, and each
turn turns a square of side in `(0, 1]`. -/
theorem refine_valid (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a) (haw : a + width n J m ≤ 1) :
    ∀ mv ∈ refine n J m a, mv.Valid :=
  Outside.refine_valid hn hn2 ha haw

/-- **(c)_w**: `refine(D)` costs at most `(n + 23m)w`. -/
theorem totalCost_refine_le (hn : Even n) (hn2 : 2 ≤ n) (hm : m ≤ J) :
    totalCost (refine n J m a) ≤ (n + 23 * m) * width n J m :=
  Outside.totalCost_refine_le hn hn2 hm

/-- **(b)_w**, first half: `refine(D)` fixes every point to the left of `D`, that is every point
`(x, y)` with `0 < x < a`. -/
theorem refine_fixes_left (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) : ∀ z ∈ openColumn 0 a, compose (refine n J m a) z = z :=
  Outside.refine_fixes_left hn hn2 ha haw

/-- **(b)_w**, second half: `refine(D)` moves every point to the right of `D`, that is every point
`(x, y)` with `a + w < x < 1`, down by `nw/2`. -/
theorem refine_shifts_right (hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) :
    ∀ z ∈ openColumn (a + width n J m) 1,
      compose (refine n J m a) z = (z.1, z.2 - ((n * width n J m / 2 : ℝ) : UnitAddCircle)) :=
  Outside.refine_shifts_right hn hn2 ha haw

/-- **(2.2)** (`e.exchange`), on the generic points: for `2 ≤ k ≤ n - 1`,
`swap(D_k) refine(D_k) swap(D_k)` agrees with `shift(D_{k-1}) refine(D_k)` outside the left half
of `D_{k+1}`, and with the identity on the left half of `D_{k+1}`. Here `D` has level `m + 1`, its
subcolumns `D_i` have level `m`, and the left half of `D_{k+1}` is `(x_{k+1}, x_{k+1} + ℓ/2)`. -/
theorem exchange (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    (∀ z ∈ generic (hmin n J),
      z ∉ openColumn (subLeft n J m a (k + 1)) (subLeft n J m a (k + 1) + width n J m / 2) →
        compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k) z =
          compose (shiftSub n J m a (k - 1) :: refine n J m (subLeft n J m a k)) z) ∧
    (∀ z ∈ generic (hmin n J) ∩
        openColumn (subLeft n J m a (k + 1)) (subLeft n J m a (k + 1) + width n J m / 2),
      compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k) z =
        z) :=
  Inside.exchange hn hn2 ha haw hk hkn

/-- **(2.3)** (`e.direct`), on the generic points: the direct order
`shift(D_n) turn(D_n) refine(D_n) ⋯ shift(D_1) turn(D_1) refine(D_1)` maps a generic point of `D`
to a generic point of `D`, which lies in `A_{h_min}` iff the point lies in `A_w`. So it maps
`A_w ∩ D` to a set that agrees with `A_{h_min}` on `D`. Here `D` has level `m + 1`. -/
theorem direct_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)),
      compose (direct n J m a) z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)) ∧
        (compose (direct n J m a) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J (m + 1))) :=
  Inside.direct_stripes hn hn2 ha haw

/-- **Step 3**, on the generic points: the images of a generic point of `D` under (2.1) and
under (2.3) differ by a vertical shift by a multiple of `w/2`, which maps `A_{h_min}` to itself.
So the images of `A_w ∩ D` under (2.1) and (2.3) agree on `D`. Here `D` has level `m + 1`. -/
theorem refine_eq_direct_shift (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)), ∃ c : ℤ,
      compose (refine n J (m + 1) a) z =
        ((compose (direct n J m a) z).1,
          (compose (direct n J m a) z).2 + ((c * (width n J (m + 1) / 2) : ℝ) : UnitAddCircle)) :=
  Inside.refine_eq_direct_shift hn hn2 ha haw

/-- **(a)_w**, on the generic points: `refine(D)` maps a generic point of `D` to a generic point
of `D`, which lies in `A_{h_min}` iff the point lies in `A_w`. -/
theorem refine_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J m ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J m),
      compose (refine n J m a) z ∈ generic (hmin n J) ∩ openColumn a (a + width n J m) ∧
        (compose (refine n J m a) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J m)) :=
  Inside.refine_stripes hn hn2 ha haw

/-- **(a)_w**: the image of `A_w ∩ D` under `refine(D)` is `A_{h_min} ∩ D`, up to a null set. -/
theorem refine_image_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J m ≤ 1) :
    volume ((compose (refine n J m a) '' (stripes (width n J m) ∩ column a (a + width n J m))) ∆
      (stripes (hmin n J) ∩ column a (a + width n J m))) = 0 :=
  Image.refine_image_stripes hn hn2 ha haw

end Superexponential

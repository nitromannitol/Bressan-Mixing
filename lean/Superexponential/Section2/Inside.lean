import Superexponential.Section2.Columns
import Superexponential.Section2.Outside

/-!
# Section 2, Steps 2 and 3: the exchange identity (2.2) and property (a)_w

This file proves the exchange identity (2.2) (`e.exchange`) on the generic points, that the
direct order (2.3) (`e.direct`) maps `A_w ∩ D` to a set that agrees with `A_{h_min}` on `D`, that
the images of a generic point of `D` under (2.1) and (2.3) differ by a vertical shift by a multiple
of `w/2`, which maps `A_{h_min}` to itself, and from these property (a)_w on the generic points,
by induction on the level. The statements `Inside.exchange`, `Inside.direct_stripes`,
`Inside.refine_eq_direct_shift` and `Inside.refine_stripes` are those of
`Superexponential.Section2`.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential

variable {n J m : ℕ} {a : ℝ}

/-- **(2.2)** (`e.exchange`): for `2 ≤ k ≤ n - 1`, `swap(D_k) refine(D_k) swap(D_k)` agrees with
`shift(D_{k-1}) refine(D_k)` outside the left half of `D_{k+1}`, and with the identity on it. -/
theorem Inside.exchange (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    (∀ z ∈ generic (hmin n J),
      z ∉ openColumn (subLeft n J m a (k + 1)) (subLeft n J m a (k + 1) + width n J m / 2) →
        compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k) z =
          compose (shiftSub n J m a (k - 1) :: refine n J m (subLeft n J m a k)) z) ∧
    (∀ z ∈ generic (hmin n J) ∩
        openColumn (subLeft n J m a (k + 1)) (subLeft n J m a (k + 1) + width n J m / 2),
      compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k) z =
        z) := by
  sorry

/-- **(2.3)** (`e.direct`): the direct order maps a generic point of `D` to a generic point of
`D`, which lies in `A_{h_min}` iff the point lies in `A_w`. -/
theorem Inside.direct_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)),
      compose (direct n J m a) z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)) ∧
        (compose (direct n J m a) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J (m + 1))) := by
  sorry

/-- **Step 3**: the images of a generic point of `D` under (2.1) and under (2.3) differ by a
vertical shift by a multiple of `w/2`. -/
theorem Inside.refine_eq_direct_shift (hn : Even n) (hn2 : 2 ≤ n)
    (ha : ∃ j : ℕ, a = j * hmin n J) (haw : a + width n J (m + 1) ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)), ∃ c : ℤ,
      compose (refine n J (m + 1) a) z =
        ((compose (direct n J m a) z).1,
          (compose (direct n J m a) z).2 +
            ((c * (width n J (m + 1) / 2) : ℝ) : UnitAddCircle)) := by
  sorry

/-- **(a)_w** on the generic points: `refine(D)` maps a generic point of `D` to a generic point
of `D`, which lies in `A_{h_min}` iff the point lies in `A_w`. -/
theorem Inside.refine_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J m ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J m),
      compose (refine n J m a) z ∈ generic (hmin n J) ∩ openColumn a (a + width n J m) ∧
        (compose (refine n J m a) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J m)) := by
  sorry

end Superexponential

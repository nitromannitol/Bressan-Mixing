import Superexponential.ShiftFieldProfile
import Superexponential.ShiftFieldCell

/-!
# The horizontal derivative of a periodic function against the profile of a shift

If `u` is a smooth `ℤ²`-periodic function with `|u| ≤ 1`, then
`|∫₀¹ f(x) ∫₀¹ ∂₁u(x, y) dy dx| ≤ 2 |s|` for the profile `f` of a shift by `s`.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Interval

namespace Superexponential

theorem intervalIntegrable_profile_mul {K : ℝ → ℝ} (hK : Continuous K) (α β s a b : ℝ) :
    IntervalIntegrable (fun x => shiftProfile α β s x * K x) volume a b := by
  rw [intervalIntegrable_iff]
  exact ((hK.integrableOn_uIoc (a := a) (b := b)).bdd_mul
    (measurable_shiftProfile α β s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using abs_shiftProfile_le α β s x))

/-- The core estimate: the integral of the horizontal derivative of a periodic function `u` with
`|u| ≤ 1` against the profile of a shift is at most `2 |s|`. -/
theorem abs_integral_profile_mul_partial_le {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (hper : ∀ p k, u (p + lattice k) = u p) (hb : ∀ p, |u p| ≤ 1) {α β : ℝ} (s : ℝ)
    (hαβ : α ≤ β) (hβ : β ≤ α + 1) :
    |∫ x in (0 : ℝ)..1, shiftProfile α β s x * ∫ y in (0 : ℝ)..1, fderiv ℝ u (planePoint x y) (planePoint 1 0)|
      ≤ 2 * |s| := by
  set f := shiftProfile α β s with hf
  set K : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..1, fderiv ℝ u (planePoint x y) (planePoint 1 0) with hK
  have hKc : Continuous K :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => fderiv ℝ u (planePoint x y) (planePoint 1 0)) (continuous_partial hu _) 0 1
  have hKper : ∀ x, K (x + 1) = K x := fun x => by
    simp only [hK, partial_periodic_fst hper]
  have hHper : Function.Periodic (fun x => f x * K x) 1 := fun x => by
    simp only [hf, shiftProfile_add_one, hKper]
  have h1 : ∫ x in (0 : ℝ)..1, f x * K x = ∫ x in α..α + 1, f x * K x := by
    have := hHper.intervalIntegral_add_eq 0 α
    rwa [zero_add] at this
  have hint := intervalIntegrable_profile_mul hKc α β s
  have h2 : ∫ x in α..α + 1, f x * K x =
      (∫ x in α..β, f x * K x) + ∫ x in β..α + 1, f x * K x :=
    (intervalIntegral.integral_add_adjacent_intervals (hint α β) (hint β (α + 1))).symm
  have h3 : ∫ x in α..β, f x * K x = s * ∫ x in α..β, K x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hαβ] at hx
    simp only [hf, shiftProfile_of_mem hx]
  have h4 : ∫ x in β..α + 1, f x * K x = 0 := by
    have : ∀ᵐ x : ℝ, x ∈ Ι β (α + 1) → f x * K x = 0 := by
      filter_upwards [(Set.countable_singleton (α + 1)).ae_notMem volume] with x hx hxI
      rw [uIoc_of_le hβ] at hxI
      have hlt : x < α + 1 := lt_of_le_of_ne hxI.2 (by simpa using hx)
      rw [hf, shiftProfile_of_not_mem hβ ⟨by linarith [hxI.1], hlt⟩
        (fun h => absurd h.2 (not_le.mpr hxI.1)), zero_mul]
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) this]
    simp
  have h5 : ∫ x in α..β, K x = ∫ y in (0 : ℝ)..1, (u (planePoint β y) - u (planePoint α y)) := by
    simp only [hK]
    rw [intervalIntegral_intervalIntegral_swap]
    · exact intervalIntegral.integral_congr fun y _ => integral_partial_fst hu α β y
    · have hc : Continuous (Function.uncurry fun x y => fderiv ℝ u (planePoint x y) (planePoint 1 0)) :=
        continuous_partial hu _
      exact (hc.continuousOn.integrableOn_compact
        (isCompact_uIcc (a := α) (b := β) |>.prod (isCompact_uIcc (a := (0 : ℝ)) (b := 1)))).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have h6 : |∫ y in (0 : ℝ)..1, (u (planePoint β y) - u (planePoint α y))| ≤ 2 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 2)
      (f := fun y => u (planePoint β y) - u (planePoint α y)) fun y _ => by
        rw [Real.norm_eq_abs]
        calc |u (planePoint β y) - u (planePoint α y)| ≤ |u (planePoint β y)| + |u (planePoint α y)| := abs_sub _ _
          _ ≤ 2 := by linarith [hb (planePoint β y), hb (planePoint α y)]
    simpa using this
  rw [h1, h2, h3, h4, add_zero, h5, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h6 (abs_nonneg s)

end Superexponential

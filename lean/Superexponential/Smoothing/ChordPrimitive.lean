import Superexponential.Smoothing.StripeDisks

/-! # Oscillation of the primitive of a periodic stripe coloring

Adapted from `lean/Bressan/ChordPrimitive.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Interval Classical
namespace Superexponential.Smoothing.Chord

def signed (h y : ℝ) : ℝ := if Bands.stripe (h/2) y then 1/2 else -(1/2)

theorem measurable_stripe (h : ℝ) : MeasurableSet {y | Bands.stripe (h/2) y} :=
  (Int.measurable_floor.comp (measurable_id.div_const _)) (Set.to_countable {i : ℤ | Even i}).measurableSet

theorem signed_measurable (h : ℝ) : Measurable (signed h) :=
  measurable_const.ite (measurable_stripe h) measurable_const

theorem signed_integrable (h a b : ℝ) : IntervalIntegrable (signed h) volume a b := by
  apply intervalIntegrable_iff.mpr
  apply (integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne).mono' (signed_measurable h).aestronglyMeasurable
  filter_upwards [] with y
  unfold signed
  split <;> norm_num

theorem signed_periodic (h : ℝ) (hh : 0 < h) : Function.Periodic (signed h) h := by
  intro y
  have hper := Bands.band_periodic (y := y) (show 0 < h/2 by linarith) 1
  simp only [Int.cast_one,mul_one,show 2*(h/2)=h by ring] at hper
  simp [signed,hper]

private theorem first_constant {h y : ℝ} (hh : 0 < h) (hy : 0 ≤ y) (hy' : y < h/2) :
    signed h y = 1/2 := by
  have hp : 0 < h/2 := by linarith
  have row : ⌊y/(h/2)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using div_nonneg hy hp.le,
    by rw [Int.cast_zero,zero_add,div_lt_one hp]; exact hy'⟩
  simp [signed,Bands.stripe,row]

private theorem second_constant {h y : ℝ} (_hh : 0 < h) (hy : h/2 ≤ y) (hy' : y < h) :
    signed h y = -(1/2) := by
  have hp : 0 < h/2 := by linarith
  have row : ⌊y/(h/2)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by simpa using (one_le_div hp).mpr hy,
    by rw [div_lt_iff₀ hp]; push_cast; linarith⟩
  simp [signed,Bands.stripe,row]

private theorem first_integral {h u : ℝ} (hh : 0 < h) (hu : 0 ≤ u) (hu' : u ≤ h/2) :
    (∫ y in 0..u, signed h y) = u/2 := by
  trans ∫ _ : ℝ in 0..u, (1/2:ℝ)
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne u] with y neq hy
    rw [uIoc_of_le hu] at hy
    exact first_constant hh hy.1.le ((lt_of_le_of_ne hy.2 neq).trans_le hu')
  · rw [intervalIntegral.integral_const]; simp; ring

private theorem second_integral {h u : ℝ} (hh : 0 < h) (hu : h/2 ≤ u) (hu' : u ≤ h) :
    (∫ y in h/2..u, signed h y) = -(u-h/2)/2 := by
  trans ∫ _ : ℝ in h/2..u, (-(1/2):ℝ)
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne u] with y neq hy
    rw [uIoc_of_le hu] at hy
    exact second_constant hh hy.1.le ((lt_of_le_of_ne hy.2 neq).trans_le hu')
  · rw [intervalIntegral.integral_const]; simp; ring

theorem primitive_one_period {h : ℝ} (hh : 0 < h) (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ h) :
    (∫ y in 0..u, signed h y) = min u (h-u)/2 := by
  by_cases small : u ≤ h/2
  · rw [min_eq_left (by linarith),first_integral hh lo small]
  · have mid : h/2 ≤ u := le_of_not_ge small
    rw [min_eq_right (by linarith),← intervalIntegral.integral_add_adjacent_intervals
      (signed_integrable h 0 (h/2)) (signed_integrable h (h/2) u),
      first_integral hh (by linarith) le_rfl,second_integral hh mid hi]
    ring

theorem primitive_bounds {h : ℝ} (hh : 0 < h) (t : ℝ) :
    0 ≤ (∫ y in 0..t, signed h y) ∧ (∫ y in 0..t, signed h y) ≤ h/4 := by
  let u := Int.fract (t/h)*h
  have lo : 0 ≤ u := mul_nonneg (Int.fract_nonneg _) hh.le
  have hi : u ≤ h := by simpa [u] using mul_le_mul_of_nonneg_right (Int.fract_lt_one (t/h)).le hh.le
  have eq : u + ⌊t/h⌋ • h = t := Int.fract_div_mul_self_add_zsmul_eq h t hh.ne'
  have zero : (∫ y in 0..h, signed h y) = 0 := by
    rw [primitive_one_period hh _ hh.le le_rfl]; simp [hh.le]
  have periods := (signed_periodic h hh).intervalIntegral_add_zsmul_eq ⌊t/h⌋ u (signed_integrable h)
  rw [(signed_periodic h hh).intervalIntegral_add_eq u 0,zero_add,zero,smul_zero,eq] at periods
  have join := intervalIntegral.integral_add_adjacent_intervals (signed_integrable h 0 u) (signed_integrable h u t)
  rw [periods,add_zero] at join
  rw [← join,primitive_one_period hh u lo hi]
  constructor
  · exact div_nonneg (le_min lo (sub_nonneg.mpr hi)) (by norm_num)
  · rcases le_total u (h-u) with h₁|h₂
    · rw [min_eq_left h₁]; linarith
    · rw [min_eq_right h₂]; linarith

/-- Sharp bound for every oriented vertical chord, without endpoint assumptions. -/
theorem interval_discrepancy {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    |∫ y in a..b, signed h y| ≤ h/4 := by
  obtain ⟨alo,ahi⟩ := primitive_bounds hh a
  obtain ⟨blo,bhi⟩ := primitive_bounds hh b
  have join := intervalIntegral.integral_add_adjacent_intervals (signed_integrable h 0 a) (signed_integrable h a b)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Superexponential.Smoothing.Chord

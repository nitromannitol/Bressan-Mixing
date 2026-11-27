import Bressan.TwoDirectionsAreaDefs

/-! # Band masses of periodic step profiles -/

noncomputable section
open Set MeasureTheory
namespace Bressan.TwoDirections.StepProfile

private theorem floor_sub_cut (x : ℝ) {p : ℝ} (hp : p ∈ Ico 0 1) :
    ⌊x - p⌋ = if p ≤ Int.fract x then ⌊x⌋ else ⌊x⌋ - 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  simp only [Int.fract] at *
  split_ifs with h
  · exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hp.1]⟩
  · apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith [hp.2]

private theorem value_eq_sum_floor (g : StepProfile) (x : ℝ) :
    g.value x = g.base + ∑ p ∈ g.cuts, g.jump p * (⌊x - p⌋ : ℝ) := by
  unfold value
  congr 1
  calc (∑ p ∈ g.cuts, if p ≤ Int.fract x then g.jump p else 0) =
        ∑ p ∈ g.cuts, (g.jump p * (⌊x - p⌋ : ℝ) + g.jump p * (1 - (⌊x⌋ : ℝ))) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [floor_sub_cut x (g.cuts_mem p hp)]
          split_ifs <;> push_cast <;> ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, g.sum_jump, zero_mul, add_zero]

private theorem abs_sub_floor_le_card {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |(⌊y⌋ : ℝ) - (⌊x⌋ : ℝ)| ≤ (Finset.Icc ⌈a⌉ ⌊b⌋).card := by
  have hx₁ := (Int.ceil_le_floor_add_one a).trans (Int.add_le_add_right (Int.floor_mono hx.1) 1)
  have hy₁ := (Int.ceil_le_floor_add_one a).trans (Int.add_le_add_right (Int.floor_mono hy.1) 1)
  have hx₂ := Int.floor_mono hx.2
  have hy₂ := Int.floor_mono hy.2
  have hc := Int.card_Icc_of_le (a := ⌈a⌉) (b := ⌊b⌋) (by omega)
  have h : |⌊y⌋ - ⌊x⌋| ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℤ) := by
    rw [hc, abs_le]; omega
  exact_mod_cast h

/-- Every jump between two points belongs to the closed interval about the first point. -/
theorem abs_value_sub_le_bandMass (g : StepProfile) {x y r : ℝ} (h : |y - x| ≤ r) :
    |g.value y - g.value x| ≤ g.bandMass x r := by
  have hr := le_trans (abs_nonneg _) h
  rcases abs_le.mp h with ⟨hl,hu⟩
  rw [value_eq_sum_floor, value_eq_sum_floor, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun p hp => ?_))
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_sub_floor_le_card (a := x - r - p) (b := x + r - p)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) (abs_nonneg _)

/-- Counting the integer translates of each cut gives a measurable function of the center. -/
theorem measurable_bandMass (g : StepProfile) (r : ℝ) : Measurable (fun x => g.bandMass x r) := by
  simp only [bandMass, Int.card_Icc]
  fun_prop

private theorem count_eq_ae (p : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (fun x : ℝ => ((Finset.Icc ⌈x-r-p⌉ ⌊x+r-p⌋).card : ℝ)) =ᵐ[volume]
      fun x => 2*r - Int.fract (x+(r-p)) + Int.fract (x+(-r-p)) := by
  filter_upwards [(Set.countable_range (fun n : ℤ => (n : ℝ)+r+p)).ae_notMem volume] with x hx
  have hcut : x-r-p ∉ range (Int.cast : ℤ → ℝ) := by
    rintro ⟨n,hn⟩
    exact hx ⟨n, by linarith⟩
  have hle : ⌈x-r-p⌉ ≤ ⌊x+r-p⌋ + 1 :=
    (Int.ceil_le_floor_add_one _).trans (Int.add_le_add_right (Int.floor_mono (by linarith)) _)
  have hcard : ((Finset.Icc ⌈x-r-p⌉ ⌊x+r-p⌋).card : ℝ) =
      (⌊x+r-p⌋ : ℝ) + 1 - ⌈x-r-p⌉ := by exact_mod_cast Int.card_Icc_of_le _ _ hle
  change ((Finset.Icc _ _).card : ℝ) = _
  rw [hcard, (Int.ceil_eq_floor_add_one_iff_notMem _).mpr hcut]
  simp only [show x + (r-p) = x+r-p by ring, show x+(-r-p) = x-r-p by ring, Int.fract,
    Int.cast_add, Int.cast_one]
  ring

private theorem integrableOn_fract_shift (u : ℝ) :
    IntegrableOn (fun x : ℝ => Int.fract (x+u)) (Ico 0 1) := by
  apply IntegrableOn.of_bound (by rw [Real.volume_Ico]; finiteness)
    (Measurable.aestronglyMeasurable (by fun_prop)) 1
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le)

private theorem integral_fract_shift (u : ℝ) :
    ∫ x in Ico (0 : ℝ) 1, Int.fract (x+u) = ∫ x in Ico (0 : ℝ) 1, Int.fract x := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using (Int.fract_periodic ℝ).intervalIntegral_add_eq u 0

private theorem integrableOn_count (p : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun x : ℝ => ((Finset.Icc ⌈x-r-p⌉ ⌊x+r-p⌋).card : ℝ)) (Ico 0 1) :=
  ((integrableOn_const (hs := by rw [Real.volume_Ico]; finiteness)).sub
    (integrableOn_fract_shift (r-p)) |>.add (integrableOn_fract_shift (-r-p))).congr_fun_ae
    (ae_restrict_of_ae (count_eq_ae p hr).symm)

private theorem integral_count (p : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in Ico (0 : ℝ) 1, ((Finset.Icc ⌈x-r-p⌉ ⌊x+r-p⌋).card : ℝ) = 2*r := by
  rw [integral_congr_ae (ae_restrict_of_ae (count_eq_ae p hr))]
  have h₁ : IntegrableOn (fun _ : ℝ => 2*r) (Ico 0 1) := integrableOn_const (by
    rw [Real.volume_Ico]; finiteness)
  rw [integral_add (f := fun x => 2*r - Int.fract (x+(r-p))) (g := fun x => Int.fract (x+(-r-p)))
      (h₁.sub (integrableOn_fract_shift _)) (integrableOn_fract_shift _),
    integral_sub h₁ (integrableOn_fract_shift _), integral_fract_shift, integral_fract_shift,
    setIntegral_const]
  simp [Real.volume_real_Ico]

/-- Each cut in one period contributes its jump size times the length of the interval. -/
theorem integral_bandMass (g : StepProfile) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in Ico (0 : ℝ) 1, g.bandMass x r = 2 * r * g.variation := by
  unfold bandMass variation
  rw [integral_finsetSum g.cuts (fun p hp => (integrableOn_count p hr).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_const_mul, integral_count p hr, mul_comm]

end Bressan.TwoDirections.StepProfile

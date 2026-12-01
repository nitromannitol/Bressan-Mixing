import Superexponential.Ambrosio.TorusCell

/-!
# Moving the mollifier onto the test function

For a bounded measurable periodic field `u` and a continuous periodic function `Ψ`,
`∫_{cell} (u * ρ_δ)ᵢ Ψ = ∫ ρ_δ(y) ∫_{cell} uᵢ(x) Ψ(x + y) dx dy`.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Superexponential.Ambrosio.Mollify

private theorem coord_le {p : Plane} (i : Fin 2) : ‖p i‖ ≤ ‖p‖ := PiLp.norm_apply_le p i

private theorem meas_coord {u : Plane → Plane} (hm : Measurable u) (i : Fin 2) :
    Measurable fun z => u z i :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous.measurable.comp hm

private theorem integrable_rho_smul {u : Plane → Plane} (hm : Measurable u) {B : ℝ}
    (hB : ∀ p, ‖u p‖ ≤ B) (δ : ℝ) (x : Plane) :
    Integrable fun y => rho δ y • u (x - y) := by
  refine Integrable.mono' ((rho_integrable δ).const_mul B) ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact ((rho_continuous δ).measurable.smul
      (hm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (rho_nonneg δ y), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _) (rho_nonneg δ y)

private theorem mollify_coord {u : Plane → Plane} (hm : Measurable u) {B : ℝ}
    (hB : ∀ p, ‖u p‖ ≤ B) (δ : ℝ) (x : Plane) (i : Fin 2) :
    mollify δ u x i = ∫ y, rho δ y * u (x - y) i := by
  have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i)
    (integrable_rho_smul hm hB δ x)
  simpa [mollify] using h.symm

theorem mollify_pair_cell {u : Plane → Plane} (hm : Measurable u) {B : ℝ} (hB : ∀ p, ‖u p‖ ≤ B)
    (hper : IsPer u) {Ψ : Plane → ℝ} (hΨ : Continuous Ψ) (hΨp : IsPer Ψ) (δ : ℝ) (i : Fin 2) :
    ∫ x in unitCell, mollify δ u x i * Ψ x =
      ∫ y, rho δ y * ∫ x in unitCell, u x i * Ψ (x + y) := by
  obtain ⟨C, hC⟩ := periodic_bounded hΨp hΨ
  haveI : IsFiniteMeasure ((volume : Measure Plane).restrict unitCell) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_unitCell_ne_top.lt_top⟩
  have hint : Integrable (fun z : Plane × Plane => rho δ z.2 * u (z.1 - z.2) i * Ψ z.1)
      ((volume.restrict unitCell).prod volume) := by
    have hbd := ((integrable_const (μ := (volume : Measure Plane).restrict unitCell) (1 : ℝ)).mul_prod (rho_integrable δ)).const_mul (B * C)
    refine Integrable.mono' hbd ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (((rho_continuous δ).measurable.comp measurable_snd).mul
        ((meas_coord hm i).comp (measurable_fst.sub measurable_snd))
        |>.mul (hΨ.measurable.comp measurable_fst)).aestronglyMeasurable
    · simp only [norm_mul, Real.norm_of_nonneg (rho_nonneg δ _)]
      have h1 : ‖u (z.1 - z.2) i‖ ≤ B := (coord_le i).trans (hB _)
      have h2 := hC z.1
      have h3 : ‖u (z.1 - z.2) i‖ * ‖Ψ z.1‖ ≤ B * C :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      calc rho δ z.2 * ‖u (z.1 - z.2) i‖ * ‖Ψ z.1‖
          = rho δ z.2 * (‖u (z.1 - z.2) i‖ * ‖Ψ z.1‖) := by ring
        _ ≤ rho δ z.2 * (B * C) := mul_le_mul_of_nonneg_left h3 (rho_nonneg δ _)
        _ = B * C * (1 * rho δ z.2) := by ring
  have step1 : ∫ x in unitCell, mollify δ u x i * Ψ x =
      ∫ x in unitCell, ∫ y, rho δ y * u (x - y) i * Ψ x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [mollify_coord hm hB δ x i]
    rw [integral_mul_const]
  rw [step1, integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [mul_assoc]
  rw [integral_const_mul]
  congr 1
  have hF : IsPer fun z => u z i * Ψ (z + y) := by
    intro p k
    simp only [hper p k, add_right_comm p (lattice k) y, hΨp (p + y) k]
  have hFm : Measurable fun z => u z i * Ψ (z + y) :=
    (meas_coord hm i).mul (hΨ.measurable.comp (measurable_id.add_const y))
  have hFB : ∀ p, ‖u p i * Ψ (p + y)‖ ≤ B * C := fun p => by
    rw [norm_mul]
    exact mul_le_mul ((coord_le i).trans (hB p)) (hC _) (norm_nonneg _)
      ((norm_nonneg _).trans ((coord_le i).trans (hB p)))
  have := cell_shift hF hFm hFB (-y)
  simpa [sub_eq_add_neg] using this

theorem mollify_pair_cell_integrable {u : Plane → Plane} (hm : Measurable u) {B : ℝ}
    (hB : ∀ p, ‖u p‖ ≤ B) (_hper : IsPer u) {Ψ : Plane → ℝ} (hΨ : Continuous Ψ) (hΨp : IsPer Ψ)
    (δ : ℝ) (i : Fin 2) :
    Integrable (fun y => rho δ y * ∫ x in unitCell, u x i * Ψ (x + y)) := by
  obtain ⟨C, hC⟩ := periodic_bounded hΨp hΨ
  have hmeas : StronglyMeasurable fun y => ∫ x in unitCell, u x i * Ψ (x + y) := by
    have : Measurable fun z : Plane × Plane => u z.1 i * Ψ (z.1 + z.2) :=
      ((meas_coord hm i).comp measurable_fst).mul
        (hΨ.measurable.comp (measurable_fst.add measurable_snd))
    exact this.stronglyMeasurable.integral_prod_left'
  refine Integrable.mono' ((rho_integrable δ).const_mul (B * C * (volume unitCell).toReal)) ?_
    (Filter.Eventually.of_forall fun y => ?_)
  · exact ((rho_continuous δ).aestronglyMeasurable).mul hmeas.aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (rho_nonneg δ y), mul_comm (B * C * _)]
    refine mul_le_mul_of_nonneg_left ?_ (rho_nonneg δ y)
    refine (norm_setIntegral_le_of_norm_le_const (C := B * C) volume_unitCell_ne_top.lt_top
      fun x _ => ?_).trans_eq (by simp [Measure.real])
    rw [norm_mul]
    exact mul_le_mul ((coord_le i).trans (hB x)) (hC _) (norm_nonneg _)
      ((norm_nonneg _).trans ((coord_le i).trans (hB x)))

end Superexponential.Ambrosio.Mollify

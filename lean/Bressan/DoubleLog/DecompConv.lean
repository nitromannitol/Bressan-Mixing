import Bressan.DoubleLog.RankTwo

/-! # Convolution with the Cauchy kernel `K̄ = 1/(π z)`

For `Φ` smooth with compact support, `Cφ Φ = K̄ * Φ` is smooth, `∂ (K̄ * Φ) = K̄ * ∂ Φ` and
`∂̄ (K̄ * Φ) = Φ` (Cauchy–Pompeiu). If `Φ` is bounded and supported in `B_ρ(0)`, then on `B_{ρ'}(0)`
we have `|K̄ * Φ| ≤ 2 (ρ + ρ') sup |Φ|` and `∫_{B_{ρ'}} |K̄ * Φ| ≤ 2 (ρ + ρ') ∫ |Φ|`, because
`∫_{B_R} |K̄| = 2 R`. Used for the functions `W₁, W₂, W₃` of Step 3 of the proof of Proposition 8.
`K̄` is not continuous at `0`, so the lemmas `contDiff_convK` and `fderiv_convK_apply` of
`RankTwo.lean`, for a continuous kernel, do not apply.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal Convolution ContDiff

namespace Bressan.DoubleLog

/-- `K̄ * Φ`, as `z ↦ ∫ K̄(t) Φ(z − t) dt`. -/
def cauchyConv (Φ : Plane → ℂ) (z : Plane) : ℂ := ∫ t, cauchyKernel t * Φ (z - t)

theorem cauchyConv_eq (Φ : Plane → ℂ) (z : Plane) :
    cauchyConv Φ z = ∫ ζ, cauchyKernel (z - ζ) * Φ ζ := by
  rw [cauchyConv, ← integral_sub_left_eq_self (fun ζ => cauchyKernel (z - ζ) * Φ ζ) volume z]
  simp

theorem locallyIntegrable_cauchyKernel :
    LocallyIntegrable cauchyKernel (volume : Measure Plane) := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R, hR⟩ := hk.isBounded.subset_ball (0 : Plane)
  have h' : IntegrableOn cauchyKernel (Metric.ball (0 : Plane) R) :=
    (integrable_norm_iff measurable_cauchyKernel.aestronglyMeasurable).1
      (integrableOn_norm_cauchyKernel_ball R)
  exact h'.mono_set hR

theorem contDiff_cauchyConv {Φ : Plane → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    ContDiff ℝ ∞ (cauchyConv Φ) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) locallyIntegrable_cauchyKernel hΦ

theorem fderiv_cauchyConv_apply {Φ : Plane → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (z u : Plane) : fderiv ℝ (cauchyConv Φ) z u = cauchyConv (fun y => fderiv ℝ Φ y u) z := by
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by exact_mod_cast le_top)
  have h := (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    locallyIntegrable_cauchyKernel hΦ1 z).fderiv
  have hex := (hc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℂ).precompR Plane) locallyIntegrable_cauchyKernel
    (hΦ1.continuous_fderiv one_ne_zero) z
  have e : cauchyConv Φ = cauchyKernel ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] Φ := rfl
  rw [e, h, convolution_def, ContinuousLinearMap.integral_apply hex]
  rfl

theorem integrable_cauchyKernel_fderiv {Φ : Plane → ℂ} (hΦ : ContDiff ℝ 1 Φ)
    (hc : HasCompactSupport Φ) (z u : Plane) :
    Integrable fun ζ => cauchyKernel (z - ζ) * fderiv ℝ Φ ζ u :=
  integrable_cauchyKernel_mul ((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hc.fderiv_apply ℝ u) z

theorem dbar_cauchyConv {Φ : Plane → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (z : Plane) : dbar (cauchyConv Φ) z = Φ z := by
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by exact_mod_cast le_top)
  rw [← cauchy_pompeiu hΦ1 hc z]
  simp only [dbar, fderiv_cauchyConv_apply hΦ hc, cauchyConv_eq]
  rw [← integral_const_mul, ← integral_add (integrable_cauchyKernel_fderiv hΦ1 hc z e₁)
    ((integrable_cauchyKernel_fderiv hΦ1 hc z e₂).const_mul _), ← integral_div]
  congr 1; ext ζ
  ring

/-- The pointwise bound for `K̄ * Φ`, with `ρ ≥ 0` (needed: for `ρ + ρ' < 0` the bound is negative). -/
theorem norm_cauchyConv_le_of_nonneg {Φ : Plane → ℂ} {ρ ρ' B : ℝ} (hρ : 0 ≤ ρ)
    (hsupp : ∀ y, y ∉ Metric.ball (0 : Plane) ρ → Φ y = 0) (hB : ∀ y, ‖Φ y‖ ≤ B) {z : Plane}
    (hz : z ∈ Metric.ball (0 : Plane) ρ') : ‖cauchyConv Φ z‖ ≤ 2 * (ρ + ρ') * B := by
  have hρ' : 0 < ρ' := by
    by_contra h
    rw [Metric.ball_eq_empty.2 (not_lt.1 h)] at hz
    exact hz
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hR : 0 ≤ ρ + ρ' := by linarith
  have hsub : ∀ ζ, Φ ζ ≠ 0 → z - ζ ∈ Metric.ball (0 : Plane) (ρ + ρ') := by
    intro ζ hζ
    have h1 : ζ ∈ Metric.ball (0 : Plane) ρ := by
      by_contra h; exact hζ (hsupp ζ h)
    rw [mem_ball_zero_iff] at h1 hz ⊢
    calc ‖z - ζ‖ ≤ ‖z‖ + ‖ζ‖ := norm_sub_le _ _
      _ < ρ' + ρ := add_lt_add hz h1
      _ = ρ + ρ' := add_comm _ _
  rw [cauchyConv_eq]
  set g : Plane → ℝ := (Metric.ball (0 : Plane) (ρ + ρ')).indicator (fun x => ‖cauchyKernel x‖ * B)
    with hg
  have hgi : Integrable g :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
      ((integrableOn_norm_cauchyKernel_ball (ρ + ρ')).mul_const B)
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    rw [hg]; exact Set.indicator_nonneg (fun y _ => mul_nonneg (norm_nonneg _) hB0) x
  calc ‖∫ ζ, cauchyKernel (z - ζ) * Φ ζ‖ ≤ ∫ ζ, g (z - ζ) := by
        refine norm_integral_le_of_norm_le (hgi.comp_sub_left z) (Eventually.of_forall fun ζ => ?_)
        by_cases h0 : Φ ζ = 0
        · simp [h0, hg0]
        · rw [norm_mul]
          have := hsub ζ h0
          simp only [hg, Set.indicator_of_mem this]
          exact mul_le_mul_of_nonneg_left (hB ζ) (norm_nonneg _)
    _ = ∫ x, g x := integral_sub_left_eq_self g volume z
    _ = 2 * (ρ + ρ') * B := by
        rw [hg, integral_indicator Metric.isOpen_ball.measurableSet, integral_mul_const,
          integral_norm_cauchyKernel_ball hR]

theorem norm_cauchyConv_le {Φ : Plane → ℂ} (hΦ : Continuous Φ) {ρ : ℝ} (hρ : 0 ≤ ρ) {ρ' B : ℝ}
    (hsupp : ∀ y, y ∉ Metric.ball (0 : Plane) ρ → Φ y = 0) (hB : ∀ y, ‖Φ y‖ ≤ B) {z : Plane}
    (hz : z ∈ Metric.ball (0 : Plane) ρ') : ‖cauchyConv Φ z‖ ≤ 2 * (ρ + ρ') * B :=
  by
  have _ := hΦ
  exact norm_cauchyConv_le_of_nonneg hρ hsupp hB hz

theorem lintegral_cauchyKernel_sub_le {ρ ρ' : ℝ} {ζ : Plane}
    (hζ : ζ ∈ Metric.ball (0 : Plane) ρ) :
    ∫⁻ z in Metric.ball (0 : Plane) ρ', ‖cauchyKernel (z - ζ)‖ₑ ≤ ENNReal.ofReal (2 * (ρ + ρ')) := by
  rcases le_or_gt ρ' 0 with h | h
  · rw [Metric.ball_eq_empty.2 h]; simp
  have hR : 0 ≤ ρ + ρ' := by
    have := mem_ball_zero_iff.1 hζ
    have : 0 ≤ ‖ζ‖ := norm_nonneg _
    linarith [mem_ball_zero_iff.1 hζ]
  set F : Plane → ℝ≥0∞ := (Metric.ball (0 : Plane) (ρ + ρ')).indicator fun x => ‖cauchyKernel x‖ₑ
    with hF
  calc ∫⁻ z in Metric.ball (0 : Plane) ρ', ‖cauchyKernel (z - ζ)‖ₑ
      = ∫⁻ z, (Metric.ball (0 : Plane) ρ').indicator (fun z => ‖cauchyKernel (z - ζ)‖ₑ) z := by
        rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
    _ ≤ ∫⁻ z, F (z - ζ) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ Metric.ball (0 : Plane) ρ'
        · have : z - ζ ∈ Metric.ball (0 : Plane) (ρ + ρ') := by
            rw [mem_ball_zero_iff] at hz hζ ⊢
            calc ‖z - ζ‖ ≤ ‖z‖ + ‖ζ‖ := norm_sub_le _ _
              _ < ρ' + ρ := add_lt_add hz hζ
              _ = ρ + ρ' := add_comm _ _
          simp [hF, Set.indicator_of_mem hz, Set.indicator_of_mem this]
        · simp [Set.indicator_of_notMem hz]
    _ = ∫⁻ x, F x := lintegral_sub_right_eq_self F ζ
    _ = ∫⁻ x in Metric.ball (0 : Plane) (ρ + ρ'), ‖cauchyKernel x‖ₑ := by
        rw [hF, lintegral_indicator Metric.isOpen_ball.measurableSet]
    _ = ENNReal.ofReal (2 * (ρ + ρ')) := by
        rw [← integral_norm_cauchyKernel_ball hR,
          ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_cauchyKernel_ball _)
            (Eventually.of_forall fun x => norm_nonneg _)]
        simp only [ofReal_norm]

theorem lintegral_cauchyConv_le {Φ : Plane → ℂ} (hΦ : Continuous Φ) {ρ ρ' : ℝ}
    (hsupp : ∀ y, y ∉ Metric.ball (0 : Plane) ρ → Φ y = 0) :
    ∫⁻ z in Metric.ball (0 : Plane) ρ', ‖cauchyConv Φ z‖ₑ ≤
      ENNReal.ofReal (2 * (ρ + ρ')) * ∫⁻ y, ‖Φ y‖ₑ := by
  have hmeas : Measurable fun p : Plane × Plane => ‖cauchyKernel (p.1 - p.2)‖ₑ * ‖Φ p.2‖ₑ :=
    ((measurable_cauchyKernel.comp (measurable_fst.sub measurable_snd)).enorm).mul
      (hΦ.measurable.comp measurable_snd).enorm
  calc ∫⁻ z in Metric.ball (0 : Plane) ρ', ‖cauchyConv Φ z‖ₑ
      ≤ ∫⁻ z in Metric.ball (0 : Plane) ρ', ∫⁻ ζ, ‖cauchyKernel (z - ζ)‖ₑ * ‖Φ ζ‖ₑ := by
        refine lintegral_mono fun z => ?_
        rw [cauchyConv_eq]
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        simp only [enorm_mul]
    _ = ∫⁻ ζ, ∫⁻ z in Metric.ball (0 : Plane) ρ', ‖cauchyKernel (z - ζ)‖ₑ * ‖Φ ζ‖ₑ :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ ζ, ENNReal.ofReal (2 * (ρ + ρ')) * ‖Φ ζ‖ₑ := by
        refine lintegral_mono fun ζ => ?_
        by_cases h0 : Φ ζ = 0
        · simp [h0]
        · have hζ : ζ ∈ Metric.ball (0 : Plane) ρ := by
            by_contra h; exact h0 (hsupp ζ h)
          rw [lintegral_mul_const' _ _ (by simp)]
          exact mul_le_mul_left (lintegral_cauchyKernel_sub_le hζ) _
    _ = _ := lintegral_const_mul _ hΦ.measurable.enorm

end Bressan.DoubleLog

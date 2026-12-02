import Bressan.DoubleLog.Basic

/-! # The Poincaré inequality (2) of the paper, with the constant `2 d_B`

For a `C¹` function `q` with mean zero on a disk `B` of diameter `d_B = 2R`:

* `poincare_ball`: `∫_B |q| ≤ 2 d_B ∫_B |∇q|`;
* `poincare_ball_sup`: `|q| ≤ d_B sup_B |∇q|` on `B`.

The proof of the first inequality follows the segment argument: `|q x| ≤ |B|⁻¹ ∫_B |q x - q y| dy`,
`|q x - q y| ≤ d_B ∫₀¹ |∇q ((1-s) x + s y)| ds`, and, for `s ≤ 1/2` (resp. `s ≥ 1/2`), the change of
variable `x ↦ (1-s) x + s y` (resp. `y ↦ (1-s) x + s y`) of Jacobian `(1-s)²` (resp. `s²`), so that
`∫₀^{1/2} (1-s)⁻² ds = ∫_{1/2}^1 s⁻² ds = 1`.  All integrals of non-negative functions are lower
integrals in `ℝ≥0∞`, so no integrability side condition appears until the end.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Bressan.DoubleLog

/-- The affine map `x ↦ (1 - t) c + t x` scales Lebesgue measure by `t²` and maps a disk containing
`c` into itself when `t ∈ [0, 1]`. -/
theorem lintegral_ball_affine_le {G : Plane → ℝ≥0∞} (hG : Measurable G)
    {c y₀ : Plane} {R : ℝ} (hc : c ∈ Metric.ball y₀ R) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫⁻ x in Metric.ball y₀ R, G ((1 - t) • c + t • x) ≤
      ENNReal.ofReal (t ^ 2)⁻¹ * ∫⁻ x in Metric.ball y₀ R, G x := by
  set B := Metric.ball y₀ R with hB
  let ψ : Plane → Plane := fun x => (1 - t) • c + t • x
  have hψ : Measurable ψ := by fun_prop
  have hmap : Measure.map ψ (volume : Measure Plane) =
      ENNReal.ofReal (t ^ 2)⁻¹ • volume := by
    have h1 : ψ = (fun x => (1 - t) • c + x) ∘ (fun x => t • x) := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop)]
    rw [Measure.map_addHaar_smul volume ht0.ne']
    rw [Measure.map_smul, map_add_left_eq_self]
    simp [abs_of_pos ht0]
  have hsub : B ⊆ ψ ⁻¹' B := by
    intro x hx
    exact convex_ball y₀ R hc hx (by linarith) ht0.le (by ring)
  have hBm : MeasurableSet B := measurableSet_ball
  calc ∫⁻ x in B, G (ψ x) ≤ ∫⁻ x in ψ ⁻¹' B, G (ψ x) := lintegral_mono_set hsub
    _ = ∫⁻ y in B, G y ∂(Measure.map ψ volume) := (setLIntegral_map hBm hG hψ).symm
    _ = _ := by rw [hmap, Measure.restrict_smul, lintegral_smul_measure]; simp

/-- The point `(1 - s) x + s y` of the segment from `x` to `y`. -/
def segPt (x y : Plane) (s : ℝ) : Plane := (1 - s) • x + s • y

theorem continuous_segPt (x y : Plane) : Continuous (segPt x y) := by
  unfold segPt; fun_prop

theorem segPt_eq (x y : Plane) (s : ℝ) : segPt x y s = x + s • (y - x) := by
  unfold segPt; module

/-- The fundamental theorem of calculus along a segment contained in `U`:
`|q y - q x| ≤ |y - x| ∫₀¹ |∇q ((1-s) x + s y)| ds`. -/
theorem abs_sub_le_integral_segment {q : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hq : ContDiffOn ℝ 1 q U) {x y : Plane} (hseg : ∀ s ∈ Icc (0 : ℝ) 1, segPt x y s ∈ U) :
    |q y - q x| ≤ ‖y - x‖ * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ q (segPt x y s)‖ := by
  have hdiff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ q (segPt x y s) := fun s hs =>
    ((hq.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hseg s hs)))
  have hder : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => q (segPt x y s)) (fderiv ℝ q (segPt x y s) (y - x)) s := by
    intro s hs
    have h1 : HasDerivAt (segPt x y) (y - x) s := by
      have : segPt x y = fun s => x + s • (y - x) := funext (segPt_eq x y)
      rw [this]
      simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
    exact (hdiff s hs).hasFDerivAt.comp_hasDerivAt s h1
  have hcont : ContinuousOn (fun s => fderiv ℝ q (segPt x y s)) (Icc 0 1) := by
    refine ContinuousOn.comp (g := fderiv ℝ q) (hq.continuousOn_fderiv_of_isOpen hU le_rfl)
      (continuous_segPt x y).continuousOn hseg
  have hFTC : ∫ s in (0 : ℝ)..1, fderiv ℝ q (segPt x y s) (y - x) = q y - q x := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun s => q (segPt x y s)) (f' := fun s => fderiv ℝ q (segPt x y s) (y - x))
      (fun s hs => hder s (by simpa [uIcc_of_le zero_le_one] using hs)) ?_
    · simpa [segPt] using this
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact (ContinuousOn.clm_apply hcont continuousOn_const)
  have hnormint : IntervalIntegrable (fun s => ‖fderiv ℝ q (segPt x y s)‖) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hcont.norm
  rw [← hFTC, ← Real.norm_eq_abs, mul_comm, ← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  refine intervalIntegral.integral_mono_on zero_le_one ?_ (hnormint.mul_const _) ?_
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (ContinuousOn.clm_apply hcont continuousOn_const).norm
  · intro s _
    exact ContinuousLinearMap.le_opNorm _ _

/-- `∫₀^{1/2} (1-s)⁻² ds = 1`. -/
theorem lintegral_inv_sq_one_sub :
    ∫⁻ s in Ioc (0 : ℝ) (1/2), ENNReal.ofReal ((1 - s) ^ 2)⁻¹ = 1 := by
  have hcont : ContinuousOn (fun s : ℝ => ((1 - s) ^ 2)⁻¹) (Icc 0 (1/2)) := by
    refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro s hs; have := hs.2; nlinarith
  have hint : IntegrableOn (fun s : ℝ => ((1 - s) ^ 2)⁻¹) (Ioc 0 (1/2)) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1/2)
      (f := fun s : ℝ => (1 - s)⁻¹) (f' := fun s : ℝ => ((1 - s) ^ 2)⁻¹) ?_ ?_
    · rw [← intervalIntegral.integral_of_le (by norm_num), this]; norm_num
    · intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      have h1 : (1 - s) ≠ 0 := by have := hs.2; linarith
      have := ((hasDerivAt_id s).const_sub 1).fun_inv h1
      refine this.congr_deriv ?_
      try simp only [id]
      field_simp
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num)]; exact hcont
  · exact Filter.Eventually.of_forall fun s => by positivity

/-- `∫_{1/2}^1 s⁻² ds = 1`. -/
theorem lintegral_inv_sq :
    ∫⁻ s in Ioc (1/2 : ℝ) 1, ENNReal.ofReal (s ^ 2)⁻¹ = 1 := by
  have hcont : ContinuousOn (fun s : ℝ => (s ^ 2)⁻¹) (Icc (1/2) 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro s hs; have := hs.1; nlinarith
  have hint : IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹) (Ioc (1/2) 1) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1/2) (b := 1)
      (f := fun s : ℝ => -s⁻¹) (f' := fun s : ℝ => (s ^ 2)⁻¹) ?_ ?_
    · rw [← intervalIntegral.integral_of_le (by norm_num), this]; norm_num
    · intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      have h1 : s ≠ 0 := by have := hs.1; linarith
      have := (hasDerivAt_inv h1).neg
      refine this.congr_deriv ?_
      try simp only [id]
      field_simp
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num)]; exact hcont
  · exact Filter.Eventually.of_forall fun s => by positivity

/-- Three-fold Tonelli bound: the average of `G` over all segments of a disk `B` is at most twice
the integral of `G` over `B`. -/
theorem lintegral_segments_le {G : Plane → ℝ≥0∞} (hG : Measurable G) (y₀ : Plane) (R : ℝ) :
    ∫⁻ x in Metric.ball y₀ R, ∫⁻ y in Metric.ball y₀ R, ∫⁻ s in Ioc (0 : ℝ) 1, G (segPt x y s) ≤
      2 * volume (Metric.ball y₀ R) * ∫⁻ x in Metric.ball y₀ R, G x := by
  set B := Metric.ball y₀ R with hB
  have hBm : MeasurableSet B := measurableSet_ball
  have hF : Measurable (fun p : Plane × Plane × ℝ => G (segPt p.1 p.2.1 p.2.2)) := by
    refine hG.comp ?_
    unfold segPt; fun_prop
  -- reorder the integrals: `s` outermost
  have hswap1 : ∀ x : Plane, ∫⁻ y in B, ∫⁻ s in Ioc (0 : ℝ) 1, G (segPt x y s) =
      ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ y in B, G (segPt x y s) := by
    intro x
    have hm : Measurable (fun p : Plane × ℝ => G (segPt x p.1 p.2)) :=
      hF.comp (show Measurable (fun p : Plane × ℝ => (x, p.1, p.2)) by fun_prop)
    exact lintegral_lintegral_swap (f := fun y s => G (segPt x y s)) hm.aemeasurable
  have hswap2 : ∫⁻ x in B, ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ y in B, G (segPt x y s) =
      ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x in B, ∫⁻ y in B, G (segPt x y s) := by
    have : Measurable (fun p : Plane × ℝ => ∫⁻ y in B, G (segPt p.1 y p.2)) := by
      have h := (hF.comp (show Measurable (fun p : (Plane × ℝ) × Plane => (p.1.1, p.2, p.1.2)) by
        fun_prop)).lintegral_prod_right' (ν := volume.restrict B)
      simpa using h
    exact lintegral_lintegral_swap (f := fun x s => ∫⁻ y in B, G (segPt x y s)) this.aemeasurable
  rw [lintegral_congr (fun x => by rw [hswap1 x]), hswap2]
  -- bound the integrand in `s`
  set h : ℝ → ℝ≥0∞ := fun s => if s ≤ 1/2 then ENNReal.ofReal ((1 - s) ^ 2)⁻¹
    else ENNReal.ofReal (s ^ 2)⁻¹ with hh
  have hhm : Measurable h := by
    refine Measurable.ite measurableSet_Iic ?_ ?_
    · exact (by fun_prop : Measurable fun s : ℝ => ((1 - s) ^ 2)⁻¹).ennreal_ofReal
    · exact (by fun_prop : Measurable fun s : ℝ => (s ^ 2)⁻¹).ennreal_ofReal
  set V := volume B with hV
  set I := ∫⁻ x in B, G x with hI
  have hJ : ∀ s ∈ Ioc (0 : ℝ) 1,
      ∫⁻ x in B, ∫⁻ y in B, G (segPt x y s) ≤ V * I * h s := by
    intro s hs
    by_cases hs2 : s ≤ 1/2
    · simp only [hh, if_pos hs2]
      rw [lintegral_lintegral_swap (f := fun x y => G (segPt x y s))]
      · calc ∫⁻ y in B, ∫⁻ x in B, G (segPt x y s)
            ≤ ∫⁻ y in B, ENNReal.ofReal ((1 - s) ^ 2)⁻¹ * I := by
              refine setLIntegral_mono' hBm (fun y hy => ?_)
              have := lintegral_ball_affine_le hG hy (t := 1 - s) (by linarith [hs.2]) (by linarith [hs.1])
              have e : ∀ x, segPt x y s = (1 - (1 - s)) • y + (1 - s) • x := by
                intro x; unfold segPt; module
              simp_rw [e]
              exact this
          _ = V * I * ENNReal.ofReal ((1 - s) ^ 2)⁻¹ := by
              rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]; ring
      · have : Measurable (fun p : Plane × Plane => G (segPt p.1 p.2 s)) := by
          exact hF.comp (show Measurable (fun p : Plane × Plane => (p.1, p.2, s)) by fun_prop)
        exact this.aemeasurable
    · simp only [hh, if_neg hs2]
      calc ∫⁻ x in B, ∫⁻ y in B, G (segPt x y s)
          ≤ ∫⁻ x in B, ENNReal.ofReal (s ^ 2)⁻¹ * I := by
            refine setLIntegral_mono' hBm (fun x hx => ?_)
            have := lintegral_ball_affine_le hG hx (t := s) hs.1 hs.2
            exact this
        _ = V * I * ENNReal.ofReal (s ^ 2)⁻¹ := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]; ring
  calc ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x in B, ∫⁻ y in B, G (segPt x y s)
      ≤ ∫⁻ s in Ioc (0 : ℝ) 1, V * I * h s := setLIntegral_mono' measurableSet_Ioc hJ
    _ = V * I * ∫⁻ s in Ioc (0 : ℝ) 1, h s := by
        rw [lintegral_const_mul'' _ hhm.aemeasurable]
    _ = 2 * V * I := by
        have hsplit : ∫⁻ s in Ioc (0 : ℝ) 1, h s = 2 := by
          rw [← Ioc_union_Ioc_eq_Ioc (show (0 : ℝ) ≤ 1/2 by norm_num) (show (1/2 : ℝ) ≤ 1 by norm_num),
            lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
          have h1 : ∫⁻ s in Ioc (0 : ℝ) (1/2), h s = 1 := by
            rw [← lintegral_inv_sq_one_sub]
            refine setLIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
            have h' : s ≤ 1/2 := hs.2
            simp only [hh, if_pos h']
          have h2 : ∫⁻ s in Ioc (1/2 : ℝ) 1, h s = 1 := by
            rw [← lintegral_inv_sq]
            refine setLIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
            have h' : ¬ s ≤ 1/2 := not_le.2 hs.1
            simp only [hh, if_neg h']
          rw [h1, h2]; norm_num
        rw [hsplit]; ring

/-- The Poincaré inequality (2): `∫_B |q| ≤ 2 d_B ∫_B |∇q|` for `q` with mean zero on a disk `B` of
diameter `d_B = 2R`. -/
theorem poincare_ball {q : Plane → ℝ} {U : Set Plane} {y : Plane} {R : ℝ} (hR : 0 < R)
    (hU : IsOpen U) (hBU : Metric.closedBall y R ⊆ U) (hq : ContDiffOn ℝ 1 q U)
    (hmean : ∫ x in Metric.ball y R, q x = 0) :
    ∫ x in Metric.ball y R, |q x| ≤ 2 * (2 * R) * ∫ x in Metric.ball y R, ‖fderiv ℝ q x‖ := by
  set B := Metric.ball y R with hB
  have hBm : MeasurableSet B := measurableSet_ball
  have hBsub : B ⊆ Metric.closedBall y R := Metric.ball_subset_closedBall
  have hBU' : B ⊆ U := hBsub.trans hBU
  have hcomp : IsCompact (Metric.closedBall y R) := isCompact_closedBall y R
  have hqc : ContinuousOn q (Metric.closedBall y R) := hq.continuousOn.mono hBU
  have hgc : ContinuousOn (fun x => ‖fderiv ℝ q x‖) (Metric.closedBall y R) :=
    ((hq.continuousOn_fderiv_of_isOpen hU le_rfl).mono hBU).norm
  have hqint : IntegrableOn q B := (hqc.integrableOn_compact hcomp).mono_set hBsub
  have hgint : IntegrableOn (fun x => ‖fderiv ℝ q x‖) B :=
    (hgc.integrableOn_compact hcomp).mono_set hBsub
  have hVne : volume B ≠ 0 := (Metric.measure_ball_pos volume y hR).ne'
  have hVtop : volume B ≠ ∞ := measure_ball_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hVtop⟩
  set Gf : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal ‖fderiv ℝ q x‖ with hGf
  have hGm : Measurable Gf := (measurable_fderiv ℝ q).norm.ennreal_ofReal
  -- Step 1: mean zero
  have hstep1 : ∀ x ∈ B, volume B * ENNReal.ofReal |q x| ≤
      ∫⁻ z in B, ENNReal.ofReal |q z - q x| := by
    intro x hx
    have h1 : ∫ z in B, (q z - q x) = - (volume.real B * q x) := by
      rw [integral_sub hqint (integrable_const _), hmean, setIntegral_const]
      simp
    have h2 : volume.real B * |q x| ≤ ∫ z in B, |q z - q x| := by
      have := norm_integral_le_integral_norm (μ := volume.restrict B) (fun z => q z - q x)
      rw [h1, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg] at this
      simpa [Real.norm_eq_abs] using this
    have h3 : ENNReal.ofReal (∫ z in B, |q z - q x|) = ∫⁻ z in B, ENNReal.ofReal |q z - q x| :=
      ofReal_integral_eq_lintegral_ofReal ((hqint.sub (integrable_const _)).abs)
        (Filter.Eventually.of_forall fun z => abs_nonneg _)
    rw [← h3]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h2)
    rw [ENNReal.ofReal_mul measureReal_nonneg]
    simp [Measure.real, ENNReal.ofReal_toReal hVtop]
  -- Step 2: the segment
  have hstep2 : ∀ x ∈ B, ∀ z ∈ B, ENNReal.ofReal |q z - q x| ≤
      ENNReal.ofReal (2 * R) * ∫⁻ s in Ioc (0 : ℝ) 1, Gf (segPt x z s) := by
    intro x hx z hz
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, segPt x z s ∈ B := fun s hs =>
      convex_ball y R hx hz (by linarith [hs.2]) hs.1 (by ring)
    have h1 := abs_sub_le_integral_segment hU hq (x := x) (y := z) (fun s hs => hBU' (hseg s hs))
    have hnorm : ‖z - x‖ ≤ 2 * R := by
      rw [← dist_eq_norm]
      have := dist_triangle_right z x y
      have h1 := Metric.mem_ball.1 hx
      have h2 := Metric.mem_ball.1 hz
      linarith
    have hJ : 0 ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ q (segPt x z s)‖ :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)
    have h2 : |q z - q x| ≤ 2 * R * ∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ q (segPt x z s)‖ := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact h1.trans (mul_le_mul_of_nonneg_right hnorm hJ)
    have hcont : ContinuousOn (fun s => ‖fderiv ℝ q (segPt x z s)‖) (Icc 0 1) :=
      (hgc.mono hBsub).comp (continuous_segPt x z).continuousOn hseg
    have hint : Integrable (fun s => ‖fderiv ℝ q (segPt x z s)‖) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have h3 : ENNReal.ofReal (∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ q (segPt x z s)‖) =
        ∫⁻ s in Ioc (0 : ℝ) 1, Gf (segPt x z s) :=
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    rw [← h3, ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal h2
  -- Step 3: assemble
  have hA : volume B * ∫⁻ x in B, ENNReal.ofReal |q x| ≤
      volume B * (ENNReal.ofReal (2 * R) * 2 * ∫⁻ x in B, Gf x) := by
    calc volume B * ∫⁻ x in B, ENNReal.ofReal |q x|
        = ∫⁻ x in B, volume B * ENNReal.ofReal |q x| := (lintegral_const_mul' _ _ hVtop).symm
      _ ≤ ∫⁻ x in B, ∫⁻ z in B, ENNReal.ofReal |q z - q x| := setLIntegral_mono' hBm hstep1
      _ ≤ ∫⁻ x in B, ∫⁻ z in B, ENNReal.ofReal (2 * R) *
            ∫⁻ s in Ioc (0 : ℝ) 1, Gf (segPt x z s) :=
          setLIntegral_mono' hBm (fun x hx => setLIntegral_mono' hBm (fun z hz => hstep2 x hx z hz))
      _ = ENNReal.ofReal (2 * R) *
            ∫⁻ x in B, ∫⁻ z in B, ∫⁻ s in Ioc (0 : ℝ) 1, Gf (segPt x z s) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr (fun x => ?_)
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 * R) * (2 * volume B * ∫⁻ x in B, Gf x) :=
          by gcongr; exact lintegral_segments_le hGm y R
      _ = volume B * (ENNReal.ofReal (2 * R) * 2 * ∫⁻ x in B, Gf x) := by ring
  have hA' := (ENNReal.mul_le_mul_iff_right hVne hVtop).1 hA
  have hq' : ENNReal.ofReal (∫ x in B, |q x|) = ∫⁻ x in B, ENNReal.ofReal |q x| :=
    ofReal_integral_eq_lintegral_ofReal hqint.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  have hg' : ENNReal.ofReal (∫ x in B, ‖fderiv ℝ q x‖) = ∫⁻ x in B, Gf x :=
    ofReal_integral_eq_lintegral_ofReal hgint (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  have hR2 : (0 : ℝ) ≤ 2 * (2 * R) := by positivity
  have hnn : 0 ≤ ∫ x in B, ‖fderiv ℝ q x‖ := integral_nonneg fun _ => norm_nonneg _
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hR2 hnn)).1 ?_
  rw [hq', ENNReal.ofReal_mul hR2, hg', ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  calc _ ≤ _ := hA'
    _ = _ := by ring

/-- The second inequality of (2), with `d_B = 2R`: `|q| ≤ d_B sup_B |∇q|` on `B`. -/
theorem poincare_ball_sup {q : Plane → ℝ} {U : Set Plane} {y : Plane} {R : ℝ} (hR : 0 < R)
    (hU : IsOpen U) (hBU : Metric.closedBall y R ⊆ U) (hq : ContDiffOn ℝ 1 q U)
    (hmean : ∫ x in Metric.ball y R, q x = 0) {L : ℝ}
    (hL : ∀ x ∈ Metric.ball y R, ‖fderiv ℝ q x‖ ≤ L) :
    ∀ x ∈ Metric.ball y R, |q x| ≤ 2 * R * L := by
  set B := Metric.ball y R with hB
  have hBsub : B ⊆ Metric.closedBall y R := Metric.ball_subset_closedBall
  have hBU' : B ⊆ U := hBsub.trans hBU
  have hqc : ContinuousOn q (Metric.closedBall y R) := hq.continuousOn.mono hBU
  have hqint : IntegrableOn q B :=
    (hqc.integrableOn_compact (isCompact_closedBall y R)).mono_set hBsub
  have hVne : volume B ≠ 0 := (Metric.measure_ball_pos volume y hR).ne'
  have hVtop : volume B ≠ ∞ := measure_ball_lt_top.ne
  have havg : ⨍ x in B, q x = 0 := by rw [setAverage_eq, hmean]; simp
  obtain ⟨x₁, hx₁, h₁⟩ := exists_setAverage_le (μ := volume) (s := B) (f := q) hVne hVtop hqint
  obtain ⟨x₂, hx₂, h₂⟩ := exists_le_setAverage (μ := volume) (s := B) (f := q) hVne hVtop hqint
  rw [havg] at h₁ h₂
  have hz : (0 : ℝ) ∈ q '' B :=
    (convex_ball y R).isPreconnected.intermediate_value hx₂ hx₁ (hq.continuousOn.mono hBU')
      ⟨h₂, h₁⟩
  obtain ⟨z, hzB, hz0⟩ := hz
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL y (Metric.mem_ball_self hR))
  intro x hx
  have hder : ∀ w ∈ B, HasFDerivWithinAt q (fderiv ℝ q w) B w := fun w hw =>
    (((hq.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hBU' hw))).hasFDerivAt
      ).hasFDerivWithinAt
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hL (convex_ball y R) hzB hx
  have hnorm : ‖x - z‖ ≤ 2 * R := by
    rw [← dist_eq_norm]
    have := dist_triangle_right x z y
    have h1 := Metric.mem_ball.1 hx
    have h2 := Metric.mem_ball.1 hzB
    linarith
  rw [hz0, sub_zero, Real.norm_eq_abs] at key
  calc |q x| ≤ L * ‖x - z‖ := key
    _ ≤ L * (2 * R) := mul_le_mul_of_nonneg_left hnorm hL0
    _ = 2 * R * L := by ring

end Bressan.DoubleLog

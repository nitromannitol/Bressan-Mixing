import Bressan.DoubleLog.Basic

/-! # The Cauchy–Pompeiu formula in the plane

This file proves the identities (5) of Section 4 of the paper *A double logarithmic lower bound for
the cost of mixing*: for `g` of class `C¹` with compact support,
`K̄ * ∂_{z̄} g = g` (`cauchy_pompeiu`) and `K * ∂_z g = g` (`cauchy_pompeiu_conj`), where
`K̄(z) = 1/(πz)` is `cauchyKernel` and `K(z) = 1/(π z̄)` is `conjCauchyKernel`.

The proof is in polar coordinates about the point `z`. We write `ζ = z + r (cos θ, sin θ)` and use
`dbar_eq`: `∂_{z̄} g = ½ e^{iθ} (∂_r g + i r⁻¹ ∂_θ g)`. Then `r K̄(z - ζ) ∂_{z̄} g` is
`-(1/2π) (∂_r g + i r⁻¹ ∂_θ g)`, the integral of `∂_θ g` over a period vanishes, and
`∫_0^∞ ∂_r g dr = -g(z)`. The same computation with the weight `e^{2iθ}` gives the polar form of the
conjugate Beurling transform (`integral_polar_weighted`), which `Bressan.DoubleLog.Interp` uses.

Main results:
* `integral_eq_polar`: integration in polar coordinates about any point of the plane;
* `cauchy_pompeiu`, `cauchy_pompeiu_conj`;
* `integral_norm_cauchyKernel_ball`: `∫_{B_R} |K̄| = 2R`;
* `integrable_cauchyKernel_mul`, `integrable_conjCauchyKernel_mul`: the convolution integrals of the
  kernels with a continuous function of compact support converge absolutely.
-/

noncomputable section

open Set MeasureTheory

namespace Bressan.DoubleLog

/-- The unit vector `(cos θ, sin θ)`. -/
def dirVec (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

/-- The derivative `(-sin θ, cos θ)` of `dirVec`. -/
def dirVec' (θ : ℝ) : Plane := !₂[-Real.sin θ, Real.cos θ]

/-- The point `z + r (cos θ, sin θ)`. -/
def polarPt (z : Plane) (r θ : ℝ) : Plane := z + r • dirVec θ

/-- The linear embedding `ℝ × ℝ → Plane`. -/
def prodToPlane (q : ℝ × ℝ) : Plane := !₂[q.1, q.2]

theorem measurePreserving_prodToPlane :
    MeasurePreserving prodToPlane volume volume := by
  have h1 := (PiLp.volume_preserving_toLp (Fin 2))
  have h2 := (volume_preserving_finTwoArrow ℝ).symm
  have e : prodToPlane = WithLp.toLp 2 ∘ MeasurableEquiv.finTwoArrow.symm := by
    ext q i; fin_cases i <;> rfl
  rw [e]
  exact h1.comp h2

theorem measurableEmbedding_prodToPlane : MeasurableEmbedding prodToPlane := by
  have e : prodToPlane = ⇑(MeasurableEquiv.finTwoArrow.symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) := by
    ext q i; fin_cases i <;> rfl
  rw [e]
  exact MeasurableEquiv.measurableEmbedding _

theorem prodToPlane_polarCoord_symm (p : ℝ × ℝ) :
    prodToPlane (polarCoord.symm p) = p.1 • dirVec p.2 := by
  ext i; fin_cases i <;> simp [prodToPlane, dirVec, polarCoord]

/-- Integration in polar coordinates about `z`. -/
theorem integral_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Plane → E)
    (z : Plane) :
    ∫ ζ, F ζ = ∫ p in polarCoord.target, p.1 • F (polarPt z p.1 p.2) := by
  rw [← integral_add_left_eq_self (μ := (volume : Measure Plane)) F z,
    ← measurePreserving_prodToPlane.integral_comp measurableEmbedding_prodToPlane,
    ← integral_comp_polarCoord_symm]
  simp only [prodToPlane_polarCoord_symm, polarPt]

theorem norm_dirVec (θ : ℝ) : ‖dirVec θ‖ = 1 := by
  simp [dirVec, EuclideanSpace.norm_eq, Fin.sum_univ_two]


theorem dirVec_eq (θ : ℝ) : dirVec θ = Real.cos θ • e₁ + Real.sin θ • e₂ := by
  ext i; fin_cases i <;> simp [dirVec, e₁, e₂]

theorem dirVec'_eq (θ : ℝ) : dirVec' θ = (-Real.sin θ) • e₁ + Real.cos θ • e₂ := by
  ext i; fin_cases i <;> simp [dirVec', e₁, e₂]

theorem norm_dirVec' (θ : ℝ) : ‖dirVec' θ‖ = 1 := by
  simp [dirVec', EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem toC_dirVec (θ : ℝ) : toC (dirVec θ) = Complex.exp (θ * Complex.I) := by
  apply Complex.ext <;> simp [toC, dirVec, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem toC_polarPt (z : Plane) (r θ : ℝ) :
    toC (polarPt z r θ) = toC z + r * Complex.exp (θ * Complex.I) := by
  apply Complex.ext <;> simp [toC, polarPt, dirVec, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem toC_neg (x : Plane) : toC (-x) = - toC x := by
  apply Complex.ext <;> simp [toC]

theorem toC_smul (r : ℝ) (x : Plane) : toC (r • x) = r * toC x := by
  apply Complex.ext <;> simp [toC]

theorem toC_sub_polarPt (z : Plane) (r θ : ℝ) :
    toC (z - polarPt z r θ) = - (r * Complex.exp (θ * Complex.I)) := by
  have : z - polarPt z r θ = -(r • dirVec θ) := by simp [polarPt]
  rw [this, toC_neg, toC_smul, toC_dirVec]

theorem norm_toC (x : Plane) : ‖toC x‖ = ‖x‖ := by
  simp [toC, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply,
    Real.norm_eq_abs, sq]

theorem norm_cauchyKernel (x : Plane) : ‖cauchyKernel x‖ = 1 / (Real.pi * ‖x‖) := by
  simp [cauchyKernel, norm_toC, abs_of_pos Real.pi_pos]

theorem norm_conjCauchyKernel (x : Plane) : ‖conjCauchyKernel x‖ = 1 / (Real.pi * ‖x‖) := by
  simp [conjCauchyKernel, norm_toC, abs_of_pos Real.pi_pos]

theorem cauchyKernel_sub_polarPt (z : Plane) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    cauchyKernel (z - polarPt z r θ) = -(Complex.exp (θ * Complex.I))⁻¹ / (Real.pi * r) := by
  rw [cauchyKernel, toC_sub_polarPt]
  have : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp

theorem conjCauchyKernel_sub_polarPt (z : Plane) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    conjCauchyKernel (z - polarPt z r θ) = -Complex.exp (θ * Complex.I) / (Real.pi * r) := by
  have hc : (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) = (Complex.exp (θ * Complex.I))⁻¹ := by
    rw [← Complex.exp_conj, ← Complex.exp_neg]; simp
  rw [conjCauchyKernel, toC_sub_polarPt, map_neg, map_mul, Complex.conj_ofReal, hc]
  have : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp

/-- `∂_{z̄} g` in terms of the derivatives in the directions `(cos θ, sin θ)` and
`(-sin θ, cos θ)`. -/
theorem dbar_eq (g : Plane → ℂ) (x : Plane) (θ : ℝ) :
    dbar g x = Complex.exp (θ * Complex.I) / 2 *
      (fderiv ℝ g x (dirVec θ) + Complex.I * fderiv ℝ g x (dirVec' θ)) := by
  rw [dirVec_eq, dirVec'_eq, dbar]
  simp only [map_add, map_smul, Complex.real_smul]
  rw [Complex.exp_mul_I]
  have h := Real.sin_sq_add_cos_sq θ
  have h' : (Complex.sin θ)^2 + (Complex.cos θ)^2 = 1 := by exact_mod_cast h
  simp only [Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h' ⊢
  linear_combination (-(1/2) * (fderiv ℝ g x e₁ + Complex.I * fderiv ℝ g x e₂)) * h' +
    ((1/2) * ((Real.sin θ : ℂ) ^ 2 * fderiv ℝ g x e₁ -
      (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * fderiv ℝ g x e₂)) * Complex.I_sq


/-! ### The polar form of a function -/

/-- The radial derivative `∂_r g` at the point `z + r (cos θ, sin θ)`. -/
def radD (g : Plane → ℂ) (z : Plane) (r θ : ℝ) : ℂ := fderiv ℝ g (polarPt z r θ) (dirVec θ)

/-- The derivative of `g` in the direction `(-sin θ, cos θ)`, which is `r⁻¹ ∂_θ` of `g` in polar
coordinates, at the point `z + r (cos θ, sin θ)`. -/
def angD (g : Plane → ℂ) (z : Plane) (r θ : ℝ) : ℂ := fderiv ℝ g (polarPt z r θ) (dirVec' θ)

/-- The weight `e^{imθ}`. -/
def wt (m : ℤ) (θ : ℝ) : ℂ := Complex.exp (m * θ * Complex.I)

theorem norm_wt (m : ℤ) (θ : ℝ) : ‖wt m θ‖ = 1 := by
  have : (m : ℂ) * θ * Complex.I = ((m * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [wt, this, Complex.norm_exp_ofReal_mul_I]

theorem hasDerivAt_wt (m : ℤ) (θ : ℝ) :
    HasDerivAt (wt m) (m * Complex.I * wt m θ) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (m : ℂ) * θ * Complex.I) ((m : ℂ) * Complex.I) θ := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (m : ℂ)).mul_const Complex.I
    simpa using this
  refine (h1.cexp).congr_deriv ?_
  simp only [wt]; ring

theorem wt_pi (m : ℤ) : wt m Real.pi = wt m (-Real.pi) := by
  have : wt m Real.pi = wt m (-Real.pi) * Complex.exp (((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    rw [wt, wt, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]; ring

theorem hasDerivAt_dirVec (θ : ℝ) : HasDerivAt dirVec (dirVec' θ) θ := by
  have h := ((Real.hasDerivAt_cos θ).smul_const e₁).add ((Real.hasDerivAt_sin θ).smul_const e₂)
  have e : dirVec = fun θ => Real.cos θ • e₁ + Real.sin θ • e₂ := funext dirVec_eq
  rw [e, dirVec'_eq]
  exact h

theorem continuous_dirVec : Continuous dirVec := by
  have e : dirVec = fun θ => Real.cos θ • e₁ + Real.sin θ • e₂ := funext dirVec_eq
  rw [e]; fun_prop

theorem continuous_dirVec' : Continuous dirVec' := by
  have e : dirVec' = fun θ => (-Real.sin θ) • e₁ + Real.cos θ • e₂ := funext dirVec'_eq
  rw [e]; fun_prop

theorem continuous_polarPt (z : Plane) : Continuous fun p : ℝ × ℝ => polarPt z p.1 p.2 := by
  unfold polarPt
  have := continuous_dirVec
  fun_prop

section Calculus

variable {g : Plane → ℂ}

theorem hasDerivAt_polar_r (hg : Differentiable ℝ g) (z : Plane) (r θ : ℝ) :
    HasDerivAt (fun r => g (polarPt z r θ)) (radD g z r θ) r := by
  have h : HasDerivAt (fun r : ℝ => polarPt z r θ) (dirVec θ) r := by
    unfold polarPt
    simpa using ((hasDerivAt_id r).smul_const (dirVec θ)).const_add z
  exact (hg (polarPt z r θ)).hasFDerivAt.comp_hasDerivAt r h

theorem hasDerivAt_polar_θ (hg : Differentiable ℝ g) (z : Plane) (r θ : ℝ) :
    HasDerivAt (fun θ => g (polarPt z r θ)) (r * angD g z r θ) θ := by
  have h : HasDerivAt (fun θ : ℝ => polarPt z r θ) (r • dirVec' θ) θ := by
    unfold polarPt
    exact ((hasDerivAt_dirVec θ).const_smul r).const_add z
  have := (hg (polarPt z r θ)).hasFDerivAt.comp_hasDerivAt θ h
  exact this.congr_deriv (by simp [angD, Complex.real_smul])

theorem continuous_radD (hg : ContDiff ℝ 1 g) (z : Plane) :
    Continuous fun p : ℝ × ℝ => radD g z p.1 p.2 := by
  have h1 : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have h2 := continuous_polarPt z
  have h3 : Continuous fun p : ℝ × ℝ => dirVec p.2 := continuous_dirVec.comp continuous_snd
  exact (h1.comp h2).clm_apply h3

theorem continuous_angD (hg : ContDiff ℝ 1 g) (z : Plane) :
    Continuous fun p : ℝ × ℝ => angD g z p.1 p.2 := by
  have h1 : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have h2 := continuous_polarPt z
  have h3 : Continuous fun p : ℝ × ℝ => dirVec' p.2 := continuous_dirVec'.comp continuous_snd
  exact (h1.comp h2).clm_apply h3

theorem continuous_polar (hg : Continuous g) (z : Plane) :
    Continuous fun p : ℝ × ℝ => g (polarPt z p.1 p.2) := hg.comp (continuous_polarPt z)

theorem norm_radD_le (z : Plane) {γ : ℝ} (hγ : ∀ x, ‖fderiv ℝ g x‖ ≤ γ) (r θ : ℝ) :
    ‖radD g z r θ‖ ≤ γ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_dirVec, mul_one]; exact hγ _

theorem norm_angD_le (z : Plane) {γ : ℝ} (hγ : ∀ x, ‖fderiv ℝ g x‖ ≤ γ) (r θ : ℝ) :
    ‖angD g z r θ‖ ≤ γ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_dirVec', mul_one]; exact hγ _

/-- Outside a radius `ρ₀`, the function and its derivatives vanish on the circles about `z`. -/
theorem exists_radius (hc : HasCompactSupport g) (z : Plane) :
    ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ∀ r θ, ρ₀ < r →
      g (polarPt z r θ) = 0 ∧ radD g z r θ = 0 ∧ angD g z r θ = 0 := by
  obtain ⟨S, hS⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Plane)
  refine ⟨‖z‖ + max S 0, by positivity, fun r θ hr => ?_⟩
  have hnot : polarPt z r θ ∉ tsupport g := by
    intro h
    have h1 := hS h
    rw [mem_closedBall_zero_iff] at h1
    have h2 : r - ‖z‖ ≤ ‖polarPt z r θ‖ := by
      have : r • dirVec θ = polarPt z r θ - z := by simp [polarPt]
      have h3 : ‖r • dirVec θ‖ ≤ ‖polarPt z r θ‖ + ‖z‖ := by
        rw [this]; exact norm_sub_le _ _
      rw [norm_smul, norm_dirVec, mul_one, Real.norm_eq_abs, abs_of_pos (by
        have := norm_nonneg z; have : (0:ℝ) ≤ max S 0 := le_max_right _ _; linarith)] at h3
      linarith
    have := le_max_left S 0
    linarith
  refine ⟨image_eq_zero_of_notMem_tsupport hnot, ?_, ?_⟩ <;>
    simp [radD, angD, fderiv_of_notMem_tsupport ℝ hnot]


/-! ### Integrability and Fubini on the polar rectangle -/

/-- The polar rectangle `(S, ∞) × (-π, π)`. -/
def polarRect (S : ℝ) : Set (ℝ × ℝ) := Ioi S ×ˢ Ioo (-Real.pi) Real.pi

theorem measurableSet_polarRect (S : ℝ) : MeasurableSet (polarRect S) :=
  measurableSet_Ioi.prod measurableSet_Ioo

theorem polarCoord_target : polarCoord.target = polarRect 0 := rfl

theorem integrableOn_polarRect {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E} (hf : Continuous f) {ρ₀ : ℝ}
    (h0 : ∀ p : ℝ × ℝ, ρ₀ < p.1 → f p = 0) (S : ℝ) : IntegrableOn f (polarRect S) := by
  have h1 : IntegrableOn f (Icc S ρ₀ ×ˢ Icc (-Real.pi) Real.pi) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine h1.of_forall_sdiff_eq_zero (measurableSet_polarRect S) ?_
  rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hn⟩
  apply h0
  by_contra hle
  push Not at hle
  exact hn ⟨⟨le_of_lt hr, hle⟩, ⟨hθ.1.le, hθ.2.le⟩⟩

theorem integrableOn_Ioi_of_support {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) {ρ₀ : ℝ}
    (h0 : ∀ r, ρ₀ < r → f r = 0) (S : ℝ) : IntegrableOn f (Ioi S) := by
  have h1 : IntegrableOn f (Icc S ρ₀) := hf.integrableOn_Icc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi ?_
  intro r ⟨hr, hn⟩
  apply h0
  by_contra hle
  push Not at hle
  exact hn ⟨le_of_lt hr, hle⟩

theorem setIntegral_polarRect_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ × ℝ → E} (S : ℝ) (hf : IntegrableOn f (polarRect S)) :
    ∫ p in polarRect S, f p = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioi S, f (r, θ) := by
  unfold polarRect at *
  simp only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf ⊢
  rw [integral_prod_symm f hf]

theorem setIntegral_polarRect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ × ℝ → E} (S : ℝ) (hf : IntegrableOn f (polarRect S)) :
    ∫ p in polarRect S, f p = ∫ r in Ioi S, ∫ θ in Ioo (-Real.pi) Real.pi, f (r, θ) := by
  unfold polarRect at *
  rw [Measure.volume_eq_prod] at hf ⊢
  exact setIntegral_prod f hf

/-! ### The radial and angular integrations -/

/-- The radial integral of `∂_r g` over `(S, ∞)`. -/
theorem integral_radD (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (z : Plane) (S θ : ℝ) :
    ∫ r in Ioi S, radD g z r θ = - g (polarPt z S θ) := by
  obtain ⟨ρ₀, -, hρ⟩ := exists_radius hc z
  have hd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hint : IntegrableOn (fun r => radD g z r θ) (Ioi S) :=
    integrableOn_Ioi_of_support
      ((continuous_radD hg z).comp (Continuous.prodMk_left θ)) (fun r hr => (hρ r θ hr).2.1) S
  have ht : Filter.Tendsto (fun r => g (polarPt z r θ)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop ρ₀] with r hr
    exact (hρ r θ hr).1.symm
  have := integral_Ioi_of_hasDerivAt_of_tendsto
    ((hasDerivAt_polar_r hd z S θ).continuousAt.continuousWithinAt)
    (fun r _ => hasDerivAt_polar_r hd z r θ) hint ht
  rw [this]; ring

/-- The angular integration by parts: `∫ e^{imθ} ∂_θ g = -im ∫ e^{imθ} g`. -/
theorem integral_wt_angD (hg : ContDiff ℝ 1 g) (z : Plane) (m : ℤ) {r : ℝ} (hr : r ≠ 0) :
    ∫ θ in Ioo (-Real.pi) Real.pi, wt m θ * angD g z r θ =
      -(m * Complex.I / r) * ∫ θ in Ioo (-Real.pi) Real.pi, wt m θ * g (polarPt z r θ) := by
  have hd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have h1 : Continuous (wt m) :=
    continuous_iff_continuousAt.2 fun θ => (hasDerivAt_wt m θ).continuousAt
  have h2 : Continuous fun θ => g (polarPt z r θ) :=
    (continuous_polar hg.continuous z).comp (Continuous.prodMk_right r)
  have h3 : Continuous fun θ => angD g z r θ :=
    (continuous_angD hg z).comp (Continuous.prodMk_right r)
  have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt (fun θ => wt m θ * g (polarPt z r θ))
      ((m * Complex.I) * (wt m θ * g (polarPt z r θ)) + r * (wt m θ * angD g z r θ)) θ := fun θ _ =>
    ((hasDerivAt_wt m θ).mul (hasDerivAt_polar_θ hd z r θ)).congr_deriv (by ring)
  have hc1 : Continuous fun θ => wt m θ * g (polarPt z r θ) := h1.mul h2
  have hc2 : Continuous fun θ => wt m θ * angD g z r θ := h1.mul h3
  have hcont : Continuous fun θ => (m * Complex.I) * (wt m θ * g (polarPt z r θ)) +
      r * (wt m θ * angD g z r θ) :=
    (continuous_const.mul hc1).add (continuous_const.mul hc2)
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable _ _)
  have hper : polarPt z r Real.pi = polarPt z r (-Real.pi) := by
    simp [polarPt, dirVec]
  have h0 : wt m Real.pi * g (polarPt z r Real.pi) -
      wt m (-Real.pi) * g (polarPt z r (-Real.pi)) = 0 := by
    rw [wt_pi m, hper]; ring
  have hi1 : IntervalIntegrable (fun θ => (m * Complex.I) * (wt m θ * g (polarPt z r θ)))
      volume (-Real.pi) Real.pi := (continuous_const.mul hc1).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => (r : ℂ) * (wt m θ * angD g z r θ))
      volume (-Real.pi) Real.pi := (continuous_const.mul hc2).intervalIntegrable _ _
  rw [h0, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hft
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] at hft
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] at hft
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp
  linear_combination hft


theorem integrableOn_polarRect_wt_radD (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z : Plane) (m : ℤ) (S : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => wt m p.2 * radD g z p.1 p.2) (polarRect S) := by
  obtain ⟨ρ₀, -, hρ⟩ := exists_radius hc z
  have h1 : Continuous (wt m) :=
    continuous_iff_continuousAt.2 fun θ => (hasDerivAt_wt m θ).continuousAt
  exact integrableOn_polarRect (ρ₀ := ρ₀) ((h1.comp continuous_snd).mul (continuous_radD hg z))
    (fun p (hp : ρ₀ < p.1) => by simp [(hρ p.1 p.2 hp).2.1]) S

theorem integrableOn_polarRect_wt_angD (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z : Plane) (m : ℤ) (S : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => wt m p.2 * angD g z p.1 p.2) (polarRect S) := by
  obtain ⟨ρ₀, -, hρ⟩ := exists_radius hc z
  have h1 : Continuous (wt m) :=
    continuous_iff_continuousAt.2 fun θ => (hasDerivAt_wt m θ).continuousAt
  exact integrableOn_polarRect (ρ₀ := ρ₀) ((h1.comp continuous_snd).mul (continuous_angD hg z))
    (fun p (hp : ρ₀ < p.1) => by simp [(hρ p.1 p.2 hp).2.2]) S

theorem integral_polarRect_wt_radD (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z : Plane) (m : ℤ) (S : ℝ) :
    ∫ p in polarRect S, wt m p.2 * radD g z p.1 p.2 =
      -∫ θ in Ioo (-Real.pi) Real.pi, wt m θ * g (polarPt z S θ) := by
  rw [setIntegral_polarRect_swap S (integrableOn_polarRect_wt_radD hg hc z m S)]
  simp only [integral_const_mul, integral_radD hg hc]
  rw [← integral_neg]
  congr 1; ext θ; ring

theorem integral_polarRect_wt_angD (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z : Plane) (m : ℤ) {S : ℝ} (hS : 0 ≤ S) :
    ∫ p in polarRect S, wt m p.2 * angD g z p.1 p.2 =
      ∫ r in Ioi S, -(m * Complex.I / r) *
        ∫ θ in Ioo (-Real.pi) Real.pi, wt m θ * g (polarPt z r θ) := by
  rw [setIntegral_polarRect S (integrableOn_polarRect_wt_angD hg hc z m S)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  exact integral_wt_angD hg z m (ne_of_gt (lt_of_le_of_lt hS hr))

/-! ### The Cauchy kernels in polar coordinates -/

theorem wt_zero (θ : ℝ) : wt 0 θ = 1 := by simp [wt]

theorem wt_two (θ : ℝ) : wt 2 θ = Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) := by
  rw [wt, ← Complex.exp_add]; congr 1; push_cast; ring

theorem polar_cauchy_integrand (g : Plane → ℂ) (z : Plane) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    r • (cauchyKernel (z - polarPt z r θ) * dbar g (polarPt z r θ)) =
      -(1 / (2 * Real.pi) : ℂ) * (wt 0 θ * (radD g z r θ + Complex.I * angD g z r θ)) := by
  rw [cauchyKernel_sub_polarPt z hr.ne' θ, dbar_eq g _ θ, wt_zero, Complex.real_smul]
  have h1 : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold radD angD
  field_simp

theorem polar_conj_cauchy_integrand (g : Plane → ℂ) (z : Plane) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    r • (conjCauchyKernel (z - polarPt z r θ) * dbar g (polarPt z r θ)) =
      -(1 / (2 * Real.pi) : ℂ) * (wt 2 θ * (radD g z r θ + Complex.I * angD g z r θ)) := by
  rw [conjCauchyKernel_sub_polarPt z hr.ne' θ, dbar_eq g _ θ, wt_two, Complex.real_smul]
  have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold radD angD
  field_simp

/-- A kernel integral in polar coordinates: if the integrand times `r` is
`-(1/2π) wt m (∂_r g + i r⁻¹ ∂_θ g)`, the integral is `-(1/2π)` times the integral over
the polar rectangle of that function. -/
theorem integral_polar_weighted (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (z : Plane)
    (m : ℤ) (F : Plane → ℂ)
    (hF : ∀ r θ, 0 < r → r • F (polarPt z r θ) =
      -(1 / (2 * Real.pi) : ℂ) * (wt m θ * (radD g z r θ + Complex.I * angD g z r θ))) :
    ∫ ζ, F ζ = -(1 / (2 * Real.pi) : ℂ) *
      ((∫ p in polarRect 0, wt m p.2 * radD g z p.1 p.2) +
        Complex.I * ∫ p in polarRect 0, wt m p.2 * angD g z p.1 p.2) := by
  rw [integral_eq_polar F z, polarCoord_target]
  have : ∫ p in polarRect 0, p.1 • F (polarPt z p.1 p.2) =
      ∫ p in polarRect 0, -(1 / (2 * Real.pi) : ℂ) *
        (wt m p.2 * radD g z p.1 p.2 + Complex.I * (wt m p.2 * angD g z p.1 p.2)) := by
    refine setIntegral_congr_fun (measurableSet_polarRect 0) fun p hp => ?_
    rw [hF p.1 p.2 hp.1]; ring
  rw [this, integral_const_mul, integral_add (integrableOn_polarRect_wt_radD hg hc z m 0),
    integral_const_mul]
  exact (integrableOn_polarRect_wt_angD hg hc z m 0).const_mul _

/-- The Cauchy–Pompeiu formula, the first identity of (5) in the paper: `K̄ * ∂_{z̄} g = g`. -/
theorem cauchy_pompeiu {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z : Plane) : ∫ ζ, cauchyKernel (z - ζ) * dbar g ζ = g z := by
  rw [integral_polar_weighted hg hc z 0 (fun ζ => cauchyKernel (z - ζ) * dbar g ζ)
    (fun r θ hr => polar_cauchy_integrand g z hr θ),
    integral_polarRect_wt_radD hg hc z 0 0, integral_polarRect_wt_angD hg hc z 0 le_rfl]
  simp only [wt_zero, one_mul, Int.cast_zero, zero_mul, zero_div, neg_zero, integral_zero,
    mul_zero, add_zero, polarPt, zero_smul]
  simp
  have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [max_eq_left (by positivity)]
  push_cast
  field_simp
  ring


theorem dbar_conj (hg : ContDiff ℝ 1 g) (x : Plane) :
    dbar (fun y => (starRingEnd ℂ) (g y)) x = (starRingEnd ℂ) (dz g x) := by
  have hd : DifferentiableAt ℝ g x := (hg.differentiable one_ne_zero) x
  have h : fderiv ℝ (fun y => (starRingEnd ℂ) (g y)) x =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g x) :=
    (Complex.conjCLE.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have h' : ∀ v, fderiv ℝ (fun y => (starRingEnd ℂ) (g y)) x v =
      (starRingEnd ℂ) (fderiv ℝ g x v) := fun v => by rw [h]; rfl
  simp [dbar, dz, h', map_ofNat]

theorem cauchyKernel_eq_conj (x : Plane) :
    cauchyKernel x = (starRingEnd ℂ) (conjCauchyKernel x) := by
  simp [cauchyKernel, conjCauchyKernel]

/-- The second identity of (5): `K * ∂_z g = g`. -/
theorem cauchy_pompeiu_conj {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z : Plane) : ∫ ζ, conjCauchyKernel (z - ζ) * dz g ζ = g z := by
  have hg' : ContDiff ℝ 1 (fun y => (starRingEnd ℂ) (g y)) := Complex.conjCLE.contDiff.comp hg
  have hc' : HasCompactSupport (fun y => (starRingEnd ℂ) (g y)) :=
    hc.comp_left (g := (starRingEnd ℂ)) (map_zero _)
  have := cauchy_pompeiu hg' hc' z
  simp only [dbar_conj hg, cauchyKernel_eq_conj] at this
  simp only [← map_mul] at this
  rw [integral_conj] at this
  simpa using congrArg (starRingEnd ℂ) this

end Calculus

/-! ### Integrals of the kernels -/

theorem integrableOn_norm_cauchyKernel_ball (R : ℝ) :
    IntegrableOn (fun x : Plane => ‖cauchyKernel x‖) (Metric.ball (0 : Plane) R) := by
  simp only [norm_cauchyKernel]
  refine (integrableOn_fun_norm_addHaar (volume : Measure Plane) (f := fun y : ℝ =>
    1 / (Real.pi * y)) (r := R)).2 ?_
  · simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one]
    refine (integrableOn_const (C := 1 / Real.pi) (by simp)).congr_fun ?_ measurableSet_Ioo
    intro y hy
    have := hy.1
    simp only [smul_eq_mul]
    field_simp [Real.pi_pos.ne']

/-- `∫_{B_R} |K̄| = 2R`. -/
theorem integral_norm_cauchyKernel_ball {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Metric.ball (0 : Plane) R, ‖cauchyKernel x‖ = 2 * R := by
  have h1 : ∫ x in Metric.ball (0 : Plane) R, ‖cauchyKernel x‖ =
      ∫ x : Plane, ((Iio R).indicator (fun y : ℝ => 1 / (Real.pi * y))) ‖x‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    congr 1; ext x
    by_cases hx : ‖x‖ < R
    · simp [indicator, hx, norm_cauchyKernel]
    · simp [indicator, hx]
  rw [h1, integral_fun_norm_addHaar]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ Plane - 1) •
      (Iio R).indicator (fun y : ℝ => 1 / (Real.pi * y)) y =
      ∫ y in Ioi (0 : ℝ), (Iio R).indicator (fun _ => 1 / Real.pi) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have : 0 < y := hy
    by_cases hyR : y < R
    · simp [indicator, hyR, finrank_euclideanSpace]
      field_simp
    · simp [indicator, hyR]
  rw [h2, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const,
    Real.volume_real_Ioo_of_le hR]
  simp [finrank_euclideanSpace, Measure.real, EuclideanSpace.volume_ball_fin_two,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  field_simp [Real.pi_pos.ne']


theorem toC_eq (x : Plane) : toC x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [toC]

theorem continuous_toC : Continuous toC := by
  have : toC = fun x : Plane => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := funext toC_eq
  rw [this]; fun_prop

theorem measurable_cauchyKernel : Measurable cauchyKernel := by
  have : cauchyKernel = fun x => (Real.pi * toC x)⁻¹ := by
    ext x; simp [cauchyKernel]
  rw [this]
  exact (measurable_const.mul continuous_toC.measurable).inv

theorem measurable_conjCauchyKernel : Measurable conjCauchyKernel := by
  have : conjCauchyKernel = fun x => (Real.pi * (starRingEnd ℂ) (toC x))⁻¹ := by
    ext x; simp [conjCauchyKernel]
  rw [this]
  exact (measurable_const.mul (Complex.continuous_conj.comp continuous_toC).measurable).inv

/-- A kernel of modulus `1/(π|x|)` times a bounded function with compact support is integrable. -/
theorem integrable_kernel_mul {k : Plane → ℂ} (hk : Measurable k)
    (hn : ∀ x, ‖k x‖ = 1 / (Real.pi * ‖x‖)) {f : Plane → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (z : Plane) : Integrable (fun ζ => k (z - ζ) * f ζ) := by
  obtain ⟨S, hS⟩ := hc.isCompact.isBounded.subset_closedBall z
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hc
  have h0 : Integrable (fun x => (Metric.ball (0 : Plane) (max S 0 + 1)).indicator k x) := by
    rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    have h := integrableOn_norm_cauchyKernel_ball (max S 0 + 1)
    simp only [norm_cauchyKernel] at h
    have h' : IntegrableOn (fun x => ‖k x‖) (Metric.ball (0 : Plane) (max S 0 + 1)) := by
      simpa only [hn] using h
    exact (integrable_norm_iff hk.aestronglyMeasurable).1 h'
  have h1 := (h0.comp_sub_left z).bdd_mul hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  refine h1.congr (Filter.Eventually.of_forall fun ζ => ?_)
  simp only
  by_cases hζ : f ζ = 0
  · simp [hζ]
  · have : ζ ∈ tsupport f := subset_tsupport _ hζ
    have h2 := hS this
    rw [Metric.mem_closedBall] at h2
    have h3 : z - ζ ∈ Metric.ball (0 : Plane) (max S 0 + 1) := by
      rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
      linarith [le_max_left S 0]
    simp [indicator, h3, mul_comm]

theorem integrable_cauchyKernel_mul {f : Plane → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (z : Plane) : Integrable (fun ζ => cauchyKernel (z - ζ) * f ζ) :=
  integrable_kernel_mul measurable_cauchyKernel norm_cauchyKernel hf hc z

theorem integrable_conjCauchyKernel_mul {f : Plane → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (z : Plane) :
    Integrable (fun ζ => conjCauchyKernel (z - ζ) * f ζ) :=
  integrable_kernel_mul measurable_conjCauchyKernel norm_conjCauchyKernel hf hc z

end Bressan.DoubleLog

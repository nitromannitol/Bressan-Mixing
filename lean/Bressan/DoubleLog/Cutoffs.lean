import Bressan.DoubleLog.Basic

/-! # Cutoff functions of Lemma 7 and Proposition 8

This file builds the cutoff functions `χ` (beginning of Section 5 of the paper) and `ϑ` (Step 3 of
the proof of Proposition 8), rescaled to radius `r` about `y₀`, with the constants of the paper.

The functions have the form `x ↦ Ω(‖x − y₀‖² / r²)`, where `Ω : ℝ → ℝ` is a smooth profile of the
variable `t = ‖x − y₀‖²/r²`. The profile is built from a smooth step `P₁` (a transition function) by
averaging over the interval `[t - h, t + h]` once (for `χ`) or twice (for `ϑ`): this is the
construction `1_{(−∞, c]} * β_h * β_h * κ` of the paper. If `Ω = 1 − boxAvg h F` then
`Ω' (t) = −(F(t + h) − F(t − h)) / (2h)`, so `|Ω'| ≤ 1/(2h)` and, after a second averaging,
`|Ω''| ≤ 1/(4h²)`.

Main results:
* `exists_cutoff_two`: `χ = 1` on `B_{3r/2}`, `χ = 0` off `B_{2r}`, `‖Dχ‖ ≤ 3/r`;
* `exists_cutoff_half`: `ϑ = 1` on `B_{3r/8}`, `ϑ = 0` off `B_{r/2}`, `‖Dϑ‖ ≤ 40/r`,
  `‖D²ϑ‖ ≤ 1600/r²`.
-/

noncomputable section

open Set MeasureTheory intervalIntegral
open scoped ContDiff

namespace Bressan.DoubleLog

/-! ### Averages over an interval -/

/-- The average `(2h)⁻¹ ∫_{s-h}^{s+h} F` of a function `F` over the interval of radius `h`. -/
def boxAvg (h : ℝ) (F : ℝ → ℝ) (s : ℝ) : ℝ := (2 * h)⁻¹ * ∫ t in (s - h)..(s + h), F t

theorem boxAvg_eq {h : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (s : ℝ) :
    boxAvg h F s = (2 * h)⁻¹ * ((∫ t in (0 : ℝ)..(s + h), F t) - ∫ t in (0 : ℝ)..(s - h), F t) := by
  unfold boxAvg
  rw [integral_interval_sub_left (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]

theorem hasDerivAt_boxAvg {h : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (s : ℝ) :
    HasDerivAt (boxAvg h F) ((2 * h)⁻¹ * (F (s + h) - F (s - h))) s := by
  have h1 := ((hF.integral_hasStrictDerivAt 0 (s + h)).hasDerivAt).comp_add_const s h
  have h2 := ((hF.integral_hasStrictDerivAt 0 (s - h)).hasDerivAt).comp_sub_const s h
  have := (h1.sub h2).const_mul (2 * h)⁻¹
  have e : boxAvg h F = fun s => (2 * h)⁻¹ * ((∫ t in (0 : ℝ)..(s + h), F t) -
      ∫ t in (0 : ℝ)..(s - h), F t) := funext (boxAvg_eq hF)
  rw [e]
  exact this

theorem contDiff_primitive {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..x, F t) := by
  rw [contDiff_infty_iff_deriv]
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, F t) (F x) x := fun x =>
    (hF.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  have : deriv (fun x => ∫ t in (0 : ℝ)..x, F t) = F := funext fun x => (hd x).deriv
  rw [this]; exact hF

theorem contDiff_boxAvg {h : ℝ} {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (boxAvg h F) := by
  have e : boxAvg h F = fun s => (2 * h)⁻¹ * ((∫ t in (0 : ℝ)..(s + h), F t) -
      ∫ t in (0 : ℝ)..(s - h), F t) := funext (boxAvg_eq hF.continuous)
  rw [e]
  have hG := contDiff_primitive hF
  exact contDiff_const.mul ((hG.comp (contDiff_id.add contDiff_const)).sub
    (hG.comp (contDiff_id.sub contDiff_const)))

theorem boxAvg_nonneg {h : ℝ} (hh : 0 < h) {F : ℝ → ℝ} (h0 : ∀ t, 0 ≤ F t)
    (s : ℝ) : 0 ≤ boxAvg h F s :=
  mul_nonneg (by positivity) (integral_nonneg (by linarith) fun t _ => h0 t)

theorem boxAvg_le_one {h : ℝ} (hh : 0 < h) {F : ℝ → ℝ} (hF : Continuous F) (h1 : ∀ t, F t ≤ 1)
    (s : ℝ) : boxAvg h F s ≤ 1 := by
  unfold boxAvg
  have : ∫ t in (s - h)..(s + h), F t ≤ ∫ t in (s - h)..(s + h), (1 : ℝ) :=
    integral_mono_on (by linarith) (hF.intervalIntegrable _ _) intervalIntegrable_const
      fun t _ => h1 t
  rw [intervalIntegral.integral_const] at this
  simp only [smul_eq_mul, mul_one] at this
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

theorem boxAvg_eq_zero {h : ℝ} {F : ℝ → ℝ} {a s : ℝ} (hF : ∀ t, t ≤ a → F t = 0)
    (hs : s + h ≤ a) (hh : 0 < h) : boxAvg h F s = 0 := by
  unfold boxAvg
  rw [integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
  · simp
  · rw [uIcc_of_le (by linarith)] at ht
    exact hF t (by linarith [ht.2])

theorem boxAvg_eq_one {h : ℝ} {F : ℝ → ℝ} {b s : ℝ} (hF : ∀ t, b ≤ t → F t = 1)
    (hs : b ≤ s - h) (hh : 0 < h) : boxAvg h F s = 1 := by
  unfold boxAvg
  rw [integral_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_]
  · simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    field_simp
    ring
  · rw [uIcc_of_le (by linarith)] at ht
    exact hF t (by linarith [ht.1])

/-! ### Profiles -/

/-- A smooth step: `0` for `x ≤ a` and `1` for `x ≥ b`. -/
def stepFn (a b : ℝ) (x : ℝ) : ℝ := Real.smoothTransition ((x - a) / (b - a))

theorem contDiff_stepFn (a b : ℝ) : ContDiff ℝ ∞ (stepFn a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem stepFn_nonneg (a b x : ℝ) : 0 ≤ stepFn a b x := Real.smoothTransition.nonneg _

theorem stepFn_le_one (a b x : ℝ) : stepFn a b x ≤ 1 := Real.smoothTransition.le_one _

theorem stepFn_eq_zero {a b : ℝ} (hab : a < b) {x : ℝ} (hx : x ≤ a) : stepFn a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem stepFn_eq_one {a b : ℝ} (hab : a < b) {x : ℝ} (hx : b ≤ x) : stepFn a b x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))

theorem monotone_stepFn {a b : ℝ} (hab : a < b) : Monotone (stepFn a b) := fun x y hxy =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- The profile `1 - boxAvg h F`. -/
def prof (h : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ := 1 - boxAvg h F t

theorem contDiff_prof {h : ℝ} {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (prof h F) :=
  contDiff_const.sub (contDiff_boxAvg hF)

theorem hasDerivAt_prof {h : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (t : ℝ) :
    HasDerivAt (prof h F) (-((2 * h)⁻¹ * (F (t + h) - F (t - h)))) t :=
  (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_boxAvg hF t) |>.congr_deriv (by ring)

theorem deriv_prof {h : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (t : ℝ) :
    deriv (prof h F) t = -((2 * h)⁻¹ * (F (t + h) - F (t - h))) :=
  (hasDerivAt_prof hF t).deriv

theorem prof_mem {h : ℝ} (hh : 0 < h) {F : ℝ → ℝ} (hF : Continuous F) (h0 : ∀ t, 0 ≤ F t)
    (h1 : ∀ t, F t ≤ 1) (t : ℝ) : 0 ≤ prof h F t ∧ prof h F t ≤ 1 :=
  ⟨by unfold prof; linarith [boxAvg_le_one hh hF h1 t],
    by unfold prof; linarith [boxAvg_nonneg hh h0 t]⟩

theorem abs_deriv_prof_le {h : ℝ} (hh : 0 < h) {F : ℝ → ℝ} (hF : Continuous F)
    (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1) (t : ℝ) : |deriv (prof h F) t| ≤ (2 * h)⁻¹ := by
  rw [deriv_prof hF, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (2 * h)⁻¹)]
  have := h0 (t + h); have := h0 (t - h); have := h1 (t + h); have := h1 (t - h)
  exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- A profile with one averaging: used for `χ`. -/
theorem exists_profile_one {h a b : ℝ} (hh : 0 < h) (hab : a < b) :
    ∃ Ω : ℝ → ℝ, ContDiff ℝ ∞ Ω ∧ (∀ t, 0 ≤ Ω t ∧ Ω t ≤ 1) ∧ (∀ t, t ≤ a - h → Ω t = 1) ∧
      (∀ t, b + h ≤ t → Ω t = 0) ∧ (∀ t, |deriv Ω t| ≤ (2 * h)⁻¹) ∧
      ∀ t, b + h ≤ t → deriv Ω t = 0 := by
  have hc := (contDiff_stepFn a b).continuous
  refine ⟨prof h (stepFn a b), contDiff_prof (contDiff_stepFn a b),
    prof_mem hh hc (stepFn_nonneg a b) (stepFn_le_one a b), fun t ht => ?_, fun t ht => ?_,
    abs_deriv_prof_le hh hc (stepFn_nonneg a b) (stepFn_le_one a b), fun t ht => ?_⟩
  · simp [prof, boxAvg_eq_zero (fun x hx => stepFn_eq_zero hab hx) (by linarith) hh]
  · simp [prof, boxAvg_eq_one (fun x hx => stepFn_eq_one hab hx) (by linarith) hh]
  · rw [deriv_prof hc, stepFn_eq_one hab (by linarith), stepFn_eq_one hab (by linarith)]
    simp

/-- A profile with two averagings: used for `ϑ`. -/
theorem exists_profile_two {h a b : ℝ} (hh : 0 < h) (hab : a < b) :
    ∃ Ω : ℝ → ℝ, ContDiff ℝ ∞ Ω ∧ (∀ t, 0 ≤ Ω t ∧ Ω t ≤ 1) ∧ (∀ t, t ≤ a - 2 * h → Ω t = 1) ∧
      (∀ t, b + 2 * h ≤ t → Ω t = 0) ∧ (∀ t, |deriv Ω t| ≤ (2 * h)⁻¹) ∧
      (∀ t, |deriv (deriv Ω) t| ≤ (2 * h)⁻¹ * (2 * h)⁻¹) ∧
      ∀ t, b + 2 * h ≤ t → deriv Ω t = 0 ∧ deriv (deriv Ω) t = 0 := by
  set P₁ := stepFn a b with hP₁
  set P₂ := boxAvg h P₁ with hP₂
  have hc₁ : Continuous P₁ := (contDiff_stepFn a b).continuous
  have hs₂ : ContDiff ℝ ∞ P₂ := contDiff_boxAvg (contDiff_stepFn a b)
  have hc₂ : Continuous P₂ := hs₂.continuous
  have h₂0 : ∀ t, 0 ≤ P₂ t := boxAvg_nonneg hh (stepFn_nonneg a b)
  have h₂1 : ∀ t, P₂ t ≤ 1 := boxAvg_le_one hh hc₁ (stepFn_le_one a b)
  -- the derivative of `P₂`
  have hd₂ : ∀ s, HasDerivAt P₂ ((2 * h)⁻¹ * (P₁ (s + h) - P₁ (s - h))) s :=
    hasDerivAt_boxAvg hc₁
  have hd₂' : ∀ s, 0 ≤ (2 * h)⁻¹ * (P₁ (s + h) - P₁ (s - h)) ∧
      (2 * h)⁻¹ * (P₁ (s + h) - P₁ (s - h)) ≤ (2 * h)⁻¹ := by
    intro s
    have h1 : P₁ (s - h) ≤ P₁ (s + h) := monotone_stepFn hab (by linarith)
    have := stepFn_nonneg a b (s - h); have := stepFn_le_one a b (s + h)
    exact ⟨mul_nonneg (by positivity) (by linarith),
      mul_le_of_le_one_right (by positivity) (by linarith)⟩
  have hdd : ∀ t, deriv (deriv (prof h P₂)) t =
      -((2 * h)⁻¹ * ((2 * h)⁻¹ * (P₁ (t + h + h) - P₁ (t + h - h)) -
        (2 * h)⁻¹ * (P₁ (t - h + h) - P₁ (t - h - h)))) := by
    intro t
    have e : deriv (prof h P₂) = fun t => -((2 * h)⁻¹ * (P₂ (t + h) - P₂ (t - h))) :=
      funext (deriv_prof hc₂)
    rw [e]
    have h1 := (hd₂ (t + h)).comp_add_const t h
    have h2 := (hd₂ (t - h)).comp_sub_const t h
    have h3 := ((h1.sub h2).const_mul (2 * h)⁻¹).neg
    exact h3.deriv
  refine ⟨prof h P₂, contDiff_prof hs₂, prof_mem hh hc₂ h₂0 h₂1, fun t ht => ?_, fun t ht => ?_,
    abs_deriv_prof_le hh hc₂ h₂0 h₂1, fun t => ?_, fun t ht => ?_⟩
  · have hz : ∀ x, x ≤ a - h → P₂ x = 0 := fun x hx =>
      boxAvg_eq_zero (fun y hy => stepFn_eq_zero hab hy) (by linarith) hh
    simp [prof, boxAvg_eq_zero hz (by linarith) hh]
  · have ho : ∀ x, b + h ≤ x → P₂ x = 1 := fun x hx =>
      boxAvg_eq_one (fun y hy => stepFn_eq_one hab hy) (by linarith) hh
    simp [prof, boxAvg_eq_one ho (by linarith) hh]
  · rw [hdd]
    have a1 := hd₂' (t + h); have a2 := hd₂' (t - h)
    simp only [add_sub_cancel_right, sub_add_cancel] at a1 a2 ⊢
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (2 * h)⁻¹)]
    have key : |(2 * h)⁻¹ * (P₁ (t + h + h) - P₁ t) - (2 * h)⁻¹ * (P₁ t - P₁ (t - h - h))| ≤
        (2 * h)⁻¹ := abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
    exact mul_le_mul_of_nonneg_left key (by positivity)
  · refine ⟨?_, ?_⟩
    · rw [deriv_prof hc₂]
      have ho : ∀ x, b + h ≤ x → P₂ x = 1 := fun x hx =>
        boxAvg_eq_one (fun y hy => stepFn_eq_one hab hy) (by linarith) hh
      rw [ho (t + h) (by linarith), ho (t - h) (by linarith)]; simp
    · rw [hdd]
      have e1 : P₁ (t + h + h) = 1 := stepFn_eq_one hab (by linarith)
      have e2 : P₁ (t + h - h) = 1 := stepFn_eq_one hab (by linarith)
      have e3 : P₁ (t - h + h) = 1 := stepFn_eq_one hab (by linarith)
      have e4 : P₁ (t - h - h) = 1 := stepFn_eq_one hab (by linarith)
      rw [e1, e2, e3, e4]
      simp

/-! ### Radial functions of the squared distance -/

/-- The squared distance to `y₀`, divided by `r²`. -/
def sqDist (y₀ : Plane) (r : ℝ) (x : Plane) : ℝ := (r ^ 2)⁻¹ * ‖x - y₀‖ ^ 2

/-- The inner product, as a continuous bilinear map of the plane. -/
def ipCLM : Plane →L[ℝ] Plane →L[ℝ] ℝ := innerSL ℝ

@[simp] theorem ipCLM_apply (x y : Plane) : ipCLM x y = inner ℝ x y := rfl

theorem ipCLM_apply_norm (x : Plane) : ‖ipCLM x‖ = ‖x‖ := innerSL_apply_norm ℝ x

theorem norm_ipCLM_le : ‖ipCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [ipCLM_apply_norm]

/-- The derivative of `sqDist`. -/
def sqDist' (y₀ : Plane) (r : ℝ) (x : Plane) : Plane →L[ℝ] ℝ :=
  (2 * (r ^ 2)⁻¹) • ipCLM (x - y₀)

theorem hasFDerivAt_sqDist (y₀ : Plane) (r : ℝ) (x : Plane) :
    HasFDerivAt (sqDist y₀ r) (sqDist' y₀ r x) x := by
  have h := ((hasFDerivAt_id x).sub_const y₀).norm_sq
  have h2 := h.const_mul (r ^ 2)⁻¹
  refine h2.congr_fderiv ?_
  ext v
  simp [sqDist', mul_comm, mul_assoc, two_mul]

theorem contDiff_sqDist (y₀ : Plane) (r : ℝ) : ContDiff ℝ ∞ (sqDist y₀ r) :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)

theorem norm_sqDist' (y₀ : Plane) {r : ℝ} (x : Plane) :
    ‖sqDist' y₀ r x‖ = 2 * (r ^ 2)⁻¹ * ‖x - y₀‖ := by
  unfold sqDist'
  rw [norm_smul, ipCLM_apply_norm, Real.norm_of_nonneg (by positivity)]

theorem hasFDerivAt_sqDist' (y₀ : Plane) (r : ℝ) (x : Plane) :
    HasFDerivAt (sqDist' y₀ r) ((2 * (r ^ 2)⁻¹) • ipCLM) x := by
  have h : HasFDerivAt (fun x : Plane => ipCLM (x - y₀)) ipCLM x := by
    have := ipCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y₀)
    exact this.congr_fderiv (ContinuousLinearMap.comp_id _)
  exact h.const_smul (2 * (r ^ 2)⁻¹)

/-- First derivative of a radial function `x ↦ Ω (‖x - y₀‖² / r²)`. -/
theorem fderiv_radial {Ω : ℝ → ℝ} (hΩ : ContDiff ℝ ∞ Ω) (y₀ : Plane) (r : ℝ) (x : Plane) :
    HasFDerivAt (fun x => Ω (sqDist y₀ r x)) (deriv Ω (sqDist y₀ r x) • sqDist' y₀ r x) x := by
  have hd : HasDerivAt Ω (deriv Ω (sqDist y₀ r x)) (sqDist y₀ r x) :=
    ((hΩ.differentiable (by simp)) _).hasDerivAt
  exact hd.comp_hasFDerivAt x (hasFDerivAt_sqDist y₀ r x)

theorem norm_fderiv_radial {Ω : ℝ → ℝ} (hΩ : ContDiff ℝ ∞ Ω) (y₀ : Plane) {r : ℝ} (x : Plane) :
    ‖fderiv ℝ (fun x => Ω (sqDist y₀ r x)) x‖ =
      |deriv Ω (sqDist y₀ r x)| * (2 * (r ^ 2)⁻¹ * ‖x - y₀‖) := by
  rw [(fderiv_radial hΩ y₀ r x).fderiv, norm_smul, norm_sqDist', Real.norm_eq_abs]

/-- Second derivative of a radial function. -/
theorem norm_fderiv_fderiv_radial_le {Ω : ℝ → ℝ} (hΩ : ContDiff ℝ ∞ Ω) (y₀ : Plane) {r : ℝ}
    (x : Plane) :
    ‖fderiv ℝ (fderiv ℝ (fun x => Ω (sqDist y₀ r x))) x‖ ≤
      |deriv (deriv Ω) (sqDist y₀ r x)| * (2 * (r ^ 2)⁻¹ * ‖x - y₀‖) ^ 2 +
        |deriv Ω (sqDist y₀ r x)| * (2 * (r ^ 2)⁻¹) := by
  have hΩ' : ContDiff ℝ ∞ (deriv Ω) := (contDiff_infty_iff_deriv.1 hΩ).2
  have e : fderiv ℝ (fun x => Ω (sqDist y₀ r x)) =
      fun x => deriv Ω (sqDist y₀ r x) • sqDist' y₀ r x :=
    funext fun x => (fderiv_radial hΩ y₀ r x).fderiv
  rw [e]
  have hc : HasFDerivAt (fun x => deriv Ω (sqDist y₀ r x))
      (deriv (deriv Ω) (sqDist y₀ r x) • sqDist' y₀ r x) x := fderiv_radial hΩ' y₀ r x
  have h : HasFDerivAt (fun x => deriv Ω (sqDist y₀ r x) • sqDist' y₀ r x) _ x :=
    hc.smul (hasFDerivAt_sqDist' y₀ r x)
  rw [h.fderiv]
  have hn : ‖sqDist' y₀ r x‖ = 2 * (r ^ 2)⁻¹ * ‖x - y₀‖ := norm_sqDist' y₀ x
  have hB : 0 ≤ |deriv (deriv Ω) (sqDist y₀ r x)| * (2 * (r ^ 2)⁻¹ * ‖x - y₀‖) ^ 2 +
      |deriv Ω (sqDist y₀ r x)| * (2 * (r ^ 2)⁻¹) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ipCLM_apply, smul_eq_mul, Real.norm_eq_abs]
  set c := deriv Ω (sqDist y₀ r x)
  set c' := deriv (deriv Ω) (sqDist y₀ r x)
  have e1 : |inner ℝ v w| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
  have e2 : |sqDist' y₀ r x v| ≤ 2 * (r ^ 2)⁻¹ * ‖x - y₀‖ * ‖v‖ :=
    (Real.norm_eq_abs _ ▸ (sqDist' y₀ r x).le_opNorm v).trans (by rw [hn])
  have e3 : |sqDist' y₀ r x w| ≤ 2 * (r ^ 2)⁻¹ * ‖x - y₀‖ * ‖w‖ :=
    (Real.norm_eq_abs _ ▸ (sqDist' y₀ r x).le_opNorm w).trans (by rw [hn])
  have hk : 0 ≤ 2 * (r ^ 2)⁻¹ := by positivity
  calc |c * (2 * (r ^ 2)⁻¹ * inner ℝ v w) + c' * sqDist' y₀ r x v * sqDist' y₀ r x w|
      ≤ |c| * (2 * (r ^ 2)⁻¹ * (‖v‖ * ‖w‖)) +
        |c'| * ((2 * (r ^ 2)⁻¹ * ‖x - y₀‖ * ‖v‖) * (2 * (r ^ 2)⁻¹ * ‖x - y₀‖ * ‖w‖)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_nonneg hk]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 hk) (abs_nonneg _)
        · rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul e2 e3 (abs_nonneg _) (by positivity))
            (abs_nonneg _)
    _ = _ := by ring

/-! ### The cutoffs -/

theorem radial_factor_le {r k c : ℝ} (hr : 0 < r) (hk : k ≤ c * r) :
    2 * (r ^ 2)⁻¹ * k ≤ 2 * c / r := by
  have : 2 * (r ^ 2)⁻¹ * k ≤ 2 * (r ^ 2)⁻¹ * (c * r) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  refine this.trans (le_of_eq ?_)
  field_simp

theorem sqDist_lt {y₀ x : Plane} {r c : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.ball y₀ (c * r)) : sqDist y₀ r x < c ^ 2 := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  unfold sqDist
  have h0 := norm_nonneg (x - y₀)
  rw [inv_mul_lt_iff₀ (by positivity)]
  nlinarith

theorem le_sqDist {y₀ x : Plane} {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hx : x ∉ Metric.ball y₀ (c * r)) : c ^ 2 ≤ sqDist y₀ r x := by
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
  unfold sqDist
  rw [le_inv_mul_iff₀ (by positivity)]
  have : (c * r) ^ 2 ≤ ‖x - y₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
  nlinarith

theorem norm_sub_le_of_sqDist_lt {y₀ x : Plane} {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hx : sqDist y₀ r x < c ^ 2) : ‖x - y₀‖ ≤ c * r := by
  unfold sqDist at hx
  rw [inv_mul_lt_iff₀ (by positivity)] at hx
  have : ‖x - y₀‖ ^ 2 ≤ (c * r) ^ 2 := by nlinarith
  exact le_of_sq_le_sq this (by positivity)

/-- The cutoff `χ` of Lemma 7: `χ = 1` on `B_{3r/2}(y₀)`, `χ = 0` off `B_{2r}(y₀)`,
`‖Dχ‖ ≤ 3/r`. -/
theorem exists_cutoff_two (y₀ : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ χ : Plane → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ Metric.ball y₀ (3 / 2 * r), χ x = 1) ∧ (∀ x ∉ Metric.ball y₀ (2 * r), χ x = 0) ∧
      ∀ x, ‖fderiv ℝ χ x‖ ≤ 3 / r := by
  obtain ⟨Ω, hΩ, hΩ01, hΩ1, hΩ0, hΩd, hΩd0⟩ :=
    exists_profile_one (h := 2 / 3) (a := 35 / 12) (b := 10 / 3) (by norm_num) (by norm_num)
  refine ⟨fun x => Ω (sqDist y₀ r x), hΩ.comp (contDiff_sqDist y₀ r), fun x => hΩ01 _,
    fun x hx => hΩ1 _ ?_, fun x hx => hΩ0 _ ?_, fun x => ?_⟩
  · have := sqDist_lt hr hx
    norm_num at this ⊢; linarith
  · have := le_sqDist hr (by norm_num : (0 : ℝ) ≤ 2) hx
    norm_num at this ⊢; linarith
  · rw [norm_fderiv_radial hΩ y₀ x]
    by_cases hq : 4 ≤ sqDist y₀ r x
    · rw [hΩd0 _ (by norm_num; linarith)]; simp; positivity
    · have hq' : sqDist y₀ r x < 2 ^ 2 := lt_of_lt_of_eq (not_le.1 hq) (by norm_num)
      have hk := radial_factor_le hr (norm_sub_le_of_sqDist_lt hr (by norm_num) hq')
      have := hΩd (sqDist y₀ r x)
      calc |deriv Ω (sqDist y₀ r x)| * (2 * (r ^ 2)⁻¹ * ‖x - y₀‖)
          ≤ (2 * (2 / 3))⁻¹ * (2 * 2 / r) :=
            mul_le_mul this hk (by positivity) (by positivity)
        _ = 3 / r := by field_simp

/-- The cutoff `ϑ` of Proposition 8: `ϑ = 1` on `B_{3r/8}(y₀)`, `ϑ = 0` off `B_{r/2}(y₀)`,
`‖Dϑ‖ ≤ 40/r` and `‖D²ϑ‖ ≤ 1600/r²`. -/
theorem exists_cutoff_half (y₀ : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ ϑ : Plane → ℝ, ContDiff ℝ ∞ ϑ ∧ (∀ x, 0 ≤ ϑ x ∧ ϑ x ≤ 1) ∧
      (∀ x ∈ Metric.ball y₀ (3 / 8 * r), ϑ x = 1) ∧ (∀ x ∉ Metric.ball y₀ (r / 2), ϑ x = 0) ∧
      (∀ x, ‖fderiv ℝ ϑ x‖ ≤ 40 / r) ∧ ∀ x, ‖fderiv ℝ (fderiv ℝ ϑ) x‖ ≤ 1600 / r ^ 2 := by
  obtain ⟨Ω, hΩ, hΩ01, hΩ1, hΩ0, hΩd, hΩdd, hΩd0⟩ :=
    exists_profile_two (h := 1 / 40) (a := 61 / 320) (b := 1 / 5) (by norm_num) (by norm_num)
  refine ⟨fun x => Ω (sqDist y₀ r x), hΩ.comp (contDiff_sqDist y₀ r), fun x => hΩ01 _,
    fun x hx => hΩ1 _ ?_, fun x hx => hΩ0 _ ?_, fun x => ?_, fun x => ?_⟩
  · have := sqDist_lt hr hx
    norm_num at this ⊢; linarith
  · have := le_sqDist hr (by norm_num : (0 : ℝ) ≤ 1 / 2) (by simpa [div_eq_inv_mul] using hx)
    norm_num at this ⊢; linarith
  · rw [norm_fderiv_radial hΩ y₀ x]
    by_cases hq : 1 / 4 ≤ sqDist y₀ r x
    · rw [(hΩd0 (sqDist y₀ r x) (by norm_num; linarith)).1]; simp; positivity
    · have hq' : sqDist y₀ r x < (1 / 2) ^ 2 := lt_of_lt_of_eq (not_le.1 hq) (by norm_num)
      have hk := radial_factor_le hr (norm_sub_le_of_sqDist_lt hr (by norm_num) hq')
      have := hΩd (sqDist y₀ r x)
      calc |deriv Ω (sqDist y₀ r x)| * (2 * (r ^ 2)⁻¹ * ‖x - y₀‖)
          ≤ (2 * (1 / 40))⁻¹ * (2 * (1 / 2) / r) :=
            mul_le_mul this hk (by positivity) (by positivity)
        _ ≤ 40 / r := by
            rw [show (2 * (1 / 40 : ℝ))⁻¹ = 20 by norm_num, show (2 * (1 / 2 : ℝ)) = 1 by norm_num,
              mul_div_assoc']
            exact div_le_div_of_nonneg_right (by norm_num) hr.le
  · refine (norm_fderiv_fderiv_radial_le hΩ y₀ x).trans ?_
    by_cases hq : 1 / 4 ≤ sqDist y₀ r x
    · obtain ⟨h1, h2⟩ := hΩd0 (sqDist y₀ r x) (by norm_num; linarith)
      rw [h1, h2]; simp; positivity
    · have hq' : sqDist y₀ r x < (1 / 2) ^ 2 := lt_of_lt_of_eq (not_le.1 hq) (by norm_num)
      have hk := radial_factor_le hr (norm_sub_le_of_sqDist_lt hr (by norm_num) hq')
      have h1 := hΩd (sqDist y₀ r x)
      have h2 := hΩdd (sqDist y₀ r x)
      have hk0 : 0 ≤ 2 * (r ^ 2)⁻¹ * ‖x - y₀‖ := by positivity
      have hk2 : (2 * (r ^ 2)⁻¹ * ‖x - y₀‖) ^ 2 ≤ (2 * (1 / 2) / r) ^ 2 := pow_le_pow_left₀ hk0 hk 2
      calc |deriv (deriv Ω) (sqDist y₀ r x)| * (2 * (r ^ 2)⁻¹ * ‖x - y₀‖) ^ 2 +
            |deriv Ω (sqDist y₀ r x)| * (2 * (r ^ 2)⁻¹)
          ≤ (2 * (1 / 40))⁻¹ * (2 * (1 / 40))⁻¹ * (2 * (1 / 2) / r) ^ 2 +
            (2 * (1 / 40))⁻¹ * (2 * (r ^ 2)⁻¹) :=
            add_le_add (mul_le_mul h2 hk2 (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_right h1 (by positivity))
        _ ≤ 1600 / r ^ 2 := by
            have : (0 : ℝ) < (r ^ 2)⁻¹ := by positivity
            have e : (2 * (1 / 2) / r) ^ 2 = (r ^ 2)⁻¹ := by field_simp
            rw [e, show (2 * (1 / 40 : ℝ))⁻¹ = 20 by norm_num, div_eq_mul_inv]; nlinarith

end Bressan.DoubleLog

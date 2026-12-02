import Bressan.DoubleLog.ShearSplit
import Bressan.SeparationStream
import Bressan.ShearFlow

/-! # Proof of Step 4 of the proof of Proposition 8 (`ShearSplit`)

We prove `shear_split : ShearSplit`, following the paper: `V₁ᵇᵈ x = -∫₀^{x₀} ∂₂V₂ᵇᵈ(s, x₁) ds`
(written with the substitution `s = u x₀`, `u ∈ [0,1]`, so that it is a smooth parametric integral
over `[0,1]`, as in `Bressan.Separation.Localize.contDiff_integral_param`), the shear `g`, the
remainder `V₁ᵉʳʳ`, and the bounds in `L¹` and `L∞`.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff Interval

namespace Bressan.DoubleLog

/-! ## Coordinates -/

/-- The point `(s, t)` of the plane. -/
def sqPt (s t : ℝ) : Plane := s • e₁ + t • e₂

@[simp] lemma sqPt_apply_zero (s t : ℝ) : (sqPt s t) 0 = s := by simp [sqPt, e₁, e₂]
@[simp] lemma sqPt_apply_one (s t : ℝ) : (sqPt s t) 1 = t := by simp [sqPt, e₁, e₂]

lemma eq_sqPt (x : Plane) : x = sqPt (x 0) (x 1) := by
  ext i; fin_cases i <;> simp

lemma contDiff_sqPt : ContDiff ℝ ∞ (fun q : ℝ × ℝ => sqPt q.1 q.2) := by
  unfold sqPt
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

lemma contDiff_coord' (i : Fin 2) : ContDiff ℝ ∞ (fun p : Plane => p i) :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff

lemma hasDerivAt_sqPt_left (s t : ℝ) : HasDerivAt (fun s => sqPt s t) e₁ s := by
  have := ((hasDerivAt_id s).smul_const e₁).add_const (t • e₂)
  simpa [sqPt] using this

lemma hasDerivAt_sqPt_right (s t : ℝ) : HasDerivAt (fun t => sqPt s t) e₂ t := by
  have := ((hasDerivAt_id t).smul_const e₂).const_add (s • e₁)
  simpa [sqPt] using this

lemma openSquare_isOpen (a : ℝ) : IsOpen (openSquare a) := by
  have h0 : Continuous fun x : Plane => |x 0| := (contDiff_coord' 0).continuous.abs
  have h1 : Continuous fun x : Plane => |x 1| := (contDiff_coord' 1).continuous.abs
  exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)

lemma sqPt_mem_openSquare {a s t : ℝ} (hs : |s| < a) (ht : |t| < a) : sqPt s t ∈ openSquare a := by
  simp [openSquare, hs, ht]

/-! ## Partial derivatives -/

lemma pd_eq (i : Fin 2) (f : Plane → ℝ) (x : Plane) :
    pd i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

lemma contDiff_pd {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (pd i f) := by
  have := (hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := (EuclideanSpace.single i 1 : Plane)))
  exact this

lemma hasDerivAt_line_left {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
    HasDerivAt (fun s => f (sqPt s t)) (pd 0 f (sqPt s t)) s := by
  have h := ((hf.differentiable (by simp)) (sqPt s t)).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_sqPt_left s t)
  exact h

lemma hasDerivAt_line_right {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
    HasDerivAt (fun t => f (sqPt s t)) (pd 1 f (sqPt s t)) t := by
  have h := ((hf.differentiable (by simp)) (sqPt s t)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_sqPt_right s t)
  exact h


/-! ## The field `V₁ᵇᵈ` -/

/-- The linear map `y ↦ (u y₀, y₁)`. -/
def lin (u : ℝ) : Plane →L[ℝ] Plane :=
  u • (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight e₁ +
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).smulRight e₂

lemma lin_apply (u : ℝ) (y : Plane) : lin u y = sqPt (u * y 0) (y 1) := by
  simp [lin, sqPt, mul_smul]

lemma lin_e₁ (u : ℝ) : lin u e₁ = u • e₁ := by
  rw [lin_apply]; simp [sqPt, e₁]

lemma lin_e₂ (u : ℝ) : lin u e₂ = e₂ := by
  rw [lin_apply]; simp [sqPt, e₂]

/-- `∫₀¹ P(u x₀, x₁) du`. -/
def avgU (P : Plane → ℝ) (x : Plane) : ℝ := ∫ u in (0 : ℝ)..1, P (lin u x)

/-- The field `V₁ᵇᵈ x = -x₀ ∫₀¹ P(u x₀, x₁) du = -∫₀^{x₀} P(s, x₁) ds`, with `P = ∂₂V₂ᵇᵈ`. -/
def V1bd (P : Plane → ℝ) (x : Plane) : ℝ := -(x 0 * avgU P x)

lemma contDiff_avgU {P : Plane → ℝ} (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (avgU P) := by
  have : ContDiff ℝ ∞ (Function.uncurry fun (x : Plane) (u : ℝ) => P (lin u x)) := by
    have h : ContDiff ℝ ∞ (fun z : Plane × ℝ => lin z.2 z.1) := by
      have : (fun z : Plane × ℝ => lin z.2 z.1) =
          fun z => sqPt (z.2 * z.1 0) (z.1 1) := by funext z; exact lin_apply _ _
      rw [this]
      exact contDiff_sqPt.comp
        ((contDiff_snd.mul ((contDiff_coord' 0).comp contDiff_fst)).prodMk
          ((contDiff_coord' 1).comp contDiff_fst))
    exact hP.comp h
  exact Bressan.Separation.Localize.contDiff_integral_param this

lemma contDiff_V1bd {P : Plane → ℝ} (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (V1bd P) := by
  unfold V1bd
  exact ((contDiff_coord' 0).mul (contDiff_avgU hP)).neg


lemma continuous_lin : Continuous lin := by
  unfold lin
  exact (continuous_id.smul continuous_const).add continuous_const

lemma continuous_lin_apply (x : Plane) : Continuous fun u => lin u x := by
  have := (ContinuousLinearMap.apply ℝ Plane x).continuous.comp continuous_lin
  exact this

lemma hasFDerivAt_avgU {P : Plane → ℝ} (hP : ContDiff ℝ ∞ P) (x : Plane) :
    HasFDerivAt (avgU P) (∫ u in (0 : ℝ)..1, (fderiv ℝ P (lin u x)).comp (lin u)) x := by
  have hF : ContDiff ℝ 1 (Function.uncurry fun (x : Plane) (u : ℝ) => P (lin u x)) := by
    have h : ContDiff ℝ ∞ (fun z : Plane × ℝ => lin z.2 z.1) := by
      have : (fun z : Plane × ℝ => lin z.2 z.1) =
          fun z => sqPt (z.2 * z.1 0) (z.1 1) := by funext z; exact lin_apply _ _
      rw [this]
      exact contDiff_sqPt.comp
        ((contDiff_snd.mul ((contDiff_coord' 0).comp contDiff_fst)).prodMk
          ((contDiff_coord' 1).comp contDiff_fst))
    exact (hP.comp h).of_le (by simp)
  have := Bressan.Separation.Localize.hasFDerivAt_integral_param hF x
  have e : (∫ u in (0 : ℝ)..1, (fderiv ℝ P (lin u x)).comp (lin u)) =
      ∫ u in (0 : ℝ)..1, fderiv ℝ (fun y => P (lin u y)) x := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    have h1 : HasFDerivAt (fun y => P (lin u y)) ((fderiv ℝ P (lin u x)).comp (lin u)) x :=
      ((hP.differentiable (by simp)) (lin u x)).hasFDerivAt.comp x (lin u).hasFDerivAt
    exact h1.fderiv.symm
  rw [e]
  exact this

lemma fderiv_avgU_apply {P : Plane → ℝ} (hP : ContDiff ℝ ∞ P) (x v : Plane) :
    fderiv ℝ (avgU P) x v = ∫ u in (0 : ℝ)..1, fderiv ℝ P (lin u x) (lin u v) := by
  rw [(hasFDerivAt_avgU hP x).fderiv]
  have hc : Continuous fun u => (fderiv ℝ P (lin u x)).comp (lin u) :=
    ((hP.continuous_fderiv (by simp)).comp (continuous_lin_apply x)).clm_comp continuous_lin
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
  rfl


lemma lin_one (x : Plane) : lin 1 x = x := by
  rw [lin_apply, one_mul, ← eq_sqPt]

lemma lin_zero (x : Plane) : lin 0 x = sqPt 0 (x 1) := by
  rw [lin_apply, zero_mul]

lemma fderiv_V1bd_apply {P : Plane → ℝ} (hP : ContDiff ℝ ∞ P) (x v : Plane) :
    fderiv ℝ (V1bd P) x v = -(v 0 * avgU P x + x 0 * fderiv ℝ (avgU P) x v) := by
  have h0 : HasFDerivAt (fun x : Plane => x 0) (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt
  have hA := hasFDerivAt_avgU hP x
  have := (h0.mul hA).neg
  rw [← hA.fderiv] at this
  have h : HasFDerivAt (V1bd P) _ x := this
  rw [h.fderiv]
  simp
  ring

lemma continuous_pd {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) : Continuous (pd i f) :=
  (contDiff_pd hf i).continuous

lemma pd_one_V1bd {P : Plane → ℝ} (hP : ContDiff ℝ ∞ P) (x : Plane) :
    pd 1 (V1bd P) x = -(x 0 * ∫ u in (0 : ℝ)..1, pd 1 P (lin u x)) := by
  rw [pd_eq, fderiv_V1bd_apply hP, fderiv_avgU_apply hP]
  have : ∀ u : ℝ, fderiv ℝ P (lin u x) (lin u (EuclideanSpace.single 1 1)) = pd 1 P (lin u x) := by
    intro u
    have := lin_e₂ u
    simp only [e₂] at this
    rw [this]; rfl
  simp [this]

lemma pd_zero_V1bd {P : Plane → ℝ} (hP : ContDiff ℝ ∞ P) (x : Plane) :
    pd 0 (V1bd P) x = -(avgU P x + x 0 * ∫ u in (0 : ℝ)..1, u * pd 0 P (lin u x)) := by
  rw [pd_eq, fderiv_V1bd_apply hP, fderiv_avgU_apply hP]
  have : ∀ u : ℝ, fderiv ℝ P (lin u x) (lin u (EuclideanSpace.single 0 1)) = u * pd 0 P (lin u x) := by
    intro u
    have := lin_e₁ u
    simp only [e₁] at this
    rw [this, map_smul]; rfl
  simp [this]

/-- The identity `∂₁V₁ᵇᵈ = -P`, that is `∂₁V₁ᵇᵈ + ∂₂V₂ᵇᵈ = 0` for `P = ∂₂V₂ᵇᵈ`. -/
lemma pd_zero_V1bd_eq {P : Plane → ℝ} (hP : ContDiff ℝ ∞ P) (x : Plane) :
    pd 0 (V1bd P) x = -P x := by
  rw [pd_zero_V1bd hP]
  have hder : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u => u * P (lin u x))
      (P (lin u x) + u * (x 0 * pd 0 P (lin u x))) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => lin u x) (x 0 • e₁) u := by
      have := (hasDerivAt_sqPt_left (u * x 0) (x 1)).scomp u ((hasDerivAt_id u).mul_const (x 0))
      simpa [Function.comp_def, lin_apply] using this
    have h2 : HasDerivAt (fun u : ℝ => P (lin u x)) (fderiv ℝ P (lin u x) (x 0 • e₁)) u :=
      ((hP.differentiable (by simp)) (lin u x)).hasFDerivAt.comp_hasDerivAt u h1
    have h3 : HasDerivAt (fun u : ℝ => u * P (lin u x))
        (1 * P (lin u x) + u * fderiv ℝ P (lin u x) (x 0 • e₁)) u := (hasDerivAt_id' u).mul h2
    have e : fderiv ℝ P (lin u x) (x 0 • e₁) = x 0 * pd 0 P (lin u x) := by
      rw [map_smul]; rfl
    rw [e, one_mul] at h3
    exact h3
  have hc : Continuous fun u : ℝ => P (lin u x) + u * (x 0 * pd 0 P (lin u x)) :=
    (hP.continuous.comp (continuous_lin_apply x)).add (continuous_id.mul
      (continuous_const.mul ((continuous_pd hP 0).comp (continuous_lin_apply x))))
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (f := fun u => P (lin u x))
    (g := fun u => u * (x 0 * pd 0 P (lin u x)))
    ((hP.continuous.comp (continuous_lin_apply x)).intervalIntegrable _ _)
    ((continuous_id.mul (continuous_const.mul ((continuous_pd hP 0).comp
      (continuous_lin_apply x)))).intervalIntegrable _ _)] at key
  simp only [lin_one, one_mul, zero_mul, sub_zero] at key
  have e2 : (∫ u in (0 : ℝ)..1, u * (x 0 * pd 0 P (lin u x))) =
      x 0 * ∫ u in (0 : ℝ)..1, u * pd 0 P (lin u x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only; ring
  rw [e2] at key
  unfold avgU
  linarith

/-- The bound `|∂₂V₁ᵇᵈ| ≤ a A₂` on the square. -/
lemma abs_pd_one_V1bd_le {P : Plane → ℝ} (hP : ContDiff ℝ ∞ P) {a A : ℝ}
    (hA : ∀ y ∈ openSquare a, |pd 1 P y| ≤ A) {x : Plane} (hx : x ∈ openSquare a) :
    |pd 1 (V1bd P) x| ≤ a * A := by
  rw [pd_one_V1bd hP, abs_neg, abs_mul]
  have hI : |∫ u in (0 : ℝ)..1, pd 1 P (lin u x)| ≤ A := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun u => pd 1 P (lin u x)) (C := A) (by
        intro u hu
        rw [uIoc_of_le zero_le_one] at hu
        have hmem : lin u x ∈ openSquare a := by
          rw [lin_apply]
          refine sqPt_mem_openSquare ?_ hx.2
          rw [abs_mul, abs_of_nonneg hu.1.le]
          calc u * |x 0| ≤ 1 * |x 0| := mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)
            _ < a := by rw [one_mul]; exact hx.1
        exact hA _ hmem)
    simpa using this
  have h0 : |x 0| ≤ a := hx.1.le
  exact mul_le_mul h0 hI (abs_nonneg _) (by linarith [abs_nonneg (x 0)])


/-! ## The shear `g` -/

/-- `g t = ∫₀¹ K(2au - a, t) du = (2a)⁻¹ ∫_{-a}^a K(s, t) ds`. -/
def shearG (a : ℝ) (K : Plane → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, K (sqPt (2 * a * u - a) t)

lemma shearG_eq {a : ℝ} (ha : 0 < a) (K : Plane → ℝ) (t : ℝ) :
    shearG a K t = (2 * a)⁻¹ * ∫ s in (-a)..a, K (sqPt s t) := by
  have := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (fun s => K (sqPt s t)) (2 * a) (-a)
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at this
  have e : 2 * a + -a = a := by ring
  rw [e] at this
  rw [← this, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  unfold shearG
  simp [sub_eq_add_neg]

lemma contDiff_shearG {a : ℝ} {K : Plane → ℝ} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (shearG a K) := by
  have h : ContDiff ℝ ∞ (Function.uncurry fun (t u : ℝ) => K (sqPt (2 * a * u - a) t)) := by
    have : ContDiff ℝ ∞ (fun z : ℝ × ℝ => sqPt (2 * a * z.2 - a) z.1) :=
      contDiff_sqPt.comp (((contDiff_const.mul contDiff_snd).sub contDiff_const).prodMk contDiff_fst)
    exact hK.comp this
  exact Bressan.Separation.Localize.contDiff_integral_param h

lemma hasDerivAt_shearG {a : ℝ} {K : Plane → ℝ} (hK : ContDiff ℝ ∞ K) (t : ℝ) :
    HasDerivAt (shearG a K) (shearG a (pd 1 K) t) t := by
  have hF : ContDiff ℝ 1 (Function.uncurry fun (t u : ℝ) => K (sqPt (2 * a * u - a) t)) := by
    have : ContDiff ℝ ∞ (fun z : ℝ × ℝ => sqPt (2 * a * z.2 - a) z.1) :=
      contDiff_sqPt.comp (((contDiff_const.mul contDiff_snd).sub contDiff_const).prodMk contDiff_fst)
    exact (hK.comp this).of_le (by simp)
  have h := (Bressan.Separation.Localize.hasFDerivAt_integral_param hF t).hasDerivAt
  have hc : Continuous fun u : ℝ => fderiv ℝ (fun y : ℝ => K (sqPt (2 * a * u - a) y)) t := by
    have h2 : ∀ u : ℝ, fderiv ℝ (fun y : ℝ => K (sqPt (2 * a * u - a) y)) t =
        (pd 1 K (sqPt (2 * a * u - a) t)) • (1 : ℝ →L[ℝ] ℝ) := by
      intro u
      have := hasDerivAt_line_right hK (2 * a * u - a) t
      have h3 := this.hasFDerivAt.fderiv
      rw [h3]
      ext
      simp
    rw [show (fun u : ℝ => fderiv ℝ (fun y : ℝ => K (sqPt (2 * a * u - a) y)) t) =
      fun u => (pd 1 K (sqPt (2 * a * u - a) t)) • (1 : ℝ →L[ℝ] ℝ) from funext h2]
    exact ((continuous_pd hK 1).comp (contDiff_sqPt.continuous.comp
      (((continuous_const.mul continuous_id).sub continuous_const).prodMk continuous_const))).smul
        continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)] at h
  refine h.congr_deriv ?_
  unfold shearG
  refine intervalIntegral.integral_congr fun u _ => ?_
  have := (hasDerivAt_line_right hK (2 * a * u - a) t).deriv
  rw [← this]
  rfl


/-! ## The formula for `V₁ᵉʳʳ` -/

/-- One-dimensional core of the formula for `V₁ᵉʳʳ`: if `E' = -2k` on `(-a, a)` then `E(x₀)` is
the average of `E` minus `a⁻¹ ∫_{-a}^a ∫_s^{x₀} k`. -/
lemma avg_formula {a : ℝ} (ha : 0 < a) {E k : ℝ → ℝ} (hE : Continuous E) (hk : Continuous k)
    (hd : ∀ s, |s| < a → HasDerivAt E (-2 * k s) s) {x₀ : ℝ} (hx : |x₀| < a) :
    E x₀ = (2 * a)⁻¹ * (∫ s in (-a)..a, E s) -
      a⁻¹ * ∫ s in (-a)..a, ∫ t in s..x₀, k t := by
  have hx' := abs_lt.1 hx
  have hkint : ∀ u v : ℝ, IntervalIntegrable k volume u v := fun u v => hk.intervalIntegrable u v
  have step1 : ∀ s ∈ Icc (-a) a, E x₀ - E s = -2 * ∫ t in s..x₀, k t := by
    intro s hs
    rcases le_total s x₀ with h | h
    · have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hE.continuousOn
        (f' := fun t => -2 * k t) (fun t ht => hd t (abs_lt.2 ⟨by linarith [hs.1, ht.1],
          by linarith [ht.2]⟩)) ((continuous_const.mul hk).intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul] at this
      linarith
    · have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hE.continuousOn
        (f' := fun t => -2 * k t) (fun t ht => hd t (abs_lt.2 ⟨by linarith [ht.1],
          by linarith [hs.2, ht.2]⟩)) ((continuous_const.mul hk).intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul] at this
      rw [intervalIntegral.integral_symm x₀ s]
      linarith
  have step2 : ∫ s in (-a)..a, (E x₀ - E s) = ∫ s in (-a)..a, -2 * ∫ t in s..x₀, k t := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    exact step1 s hs
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hE.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at step2
  simp only [intervalIntegral.integral_const, smul_eq_mul] at step2
  have e1 : a - -a = 2 * a := by ring
  rw [e1] at step2
  field_simp
  linarith

/-- The formula for `V₁ᵉʳʳ` on the square, from `∂₁D = ∂₁ψ - 2k` there, for `D = V₁ - V₁ᵇᵈ`,
`ψ = Im W`, `k = Im h`. -/
lemma err_formula {a : ℝ} (ha : 0 < a) {D ψ k : Plane → ℝ} (hD : ContDiff ℝ ∞ D)
    (hψ : ContDiff ℝ ∞ ψ) (hk : Continuous k)
    (hrel : ∀ x ∈ openSquare a, pd 0 D x = pd 0 ψ x - 2 * k x) {x : Plane} (hx : x ∈ openSquare a) :
    D x - shearG a D (x 1) = ψ x - (2 * a)⁻¹ * (∫ s in (-a)..a, ψ (sqPt s (x 1))) -
      a⁻¹ * ∫ s in (-a)..a, ∫ t in s..(x 0), k (sqPt t (x 1)) := by
  have hcontD : Continuous fun s => D (sqPt s (x 1)) := hD.continuous.comp (by
    have := contDiff_sqPt.continuous.comp (continuous_id.prodMk (continuous_const (y := x 1)))
    exact this)
  have hcontψ : Continuous fun s => ψ (sqPt s (x 1)) := hψ.continuous.comp (by
    have := contDiff_sqPt.continuous.comp (continuous_id.prodMk (continuous_const (y := x 1)))
    exact this)
  have hcontk : Continuous fun s => k (sqPt s (x 1)) := hk.comp (by
    have := contDiff_sqPt.continuous.comp (continuous_id.prodMk (continuous_const (y := x 1)))
    exact this)
  have h := avg_formula ha (E := fun s => D (sqPt s (x 1)) - ψ (sqPt s (x 1)))
    (k := fun s => k (sqPt s (x 1))) (hcontD.sub hcontψ) hcontk (by
      intro s hs
      have h1 : HasDerivAt (fun s => D (sqPt s (x 1)) - ψ (sqPt s (x 1)))
          (pd 0 D (sqPt s (x 1)) - pd 0 ψ (sqPt s (x 1))) s :=
        (hasDerivAt_line_left hD s (x 1)).sub (hasDerivAt_line_left hψ s (x 1))
      have := hrel (sqPt s (x 1)) (sqPt_mem_openSquare hs hx.2)
      refine h1.congr_deriv ?_
      rw [this]; ring) (x₀ := x 0) hx.1
  rw [intervalIntegral.integral_sub (hcontD.intervalIntegrable _ _) (hcontψ.intervalIntegrable _ _)]
    at h
  simp only [← eq_sqPt] at h
  rw [shearG_eq ha]
  simp only [mul_sub] at h
  linarith


/-! ## Real and imaginary parts, and the relation `∂₁D = ∂₁ Im W - 2 Im h` -/

lemma pd_re {W : Plane → ℂ} (hW : ContDiff ℝ ∞ W) (i : Fin 2) (x : Plane) :
    pd i (fun x => (W x).re) x = (fderiv ℝ W x (EuclideanSpace.single i 1)).re := by
  have := Complex.reCLM.hasFDerivAt.comp x ((hW.differentiable (by simp)) x).hasFDerivAt
  rw [pd_eq]
  have h : HasFDerivAt (fun x => (W x).re) (Complex.reCLM.comp (fderiv ℝ W x)) x := this
  rw [h.fderiv]; rfl

lemma pd_im {W : Plane → ℂ} (hW : ContDiff ℝ ∞ W) (i : Fin 2) (x : Plane) :
    pd i (fun x => (W x).im) x = (fderiv ℝ W x (EuclideanSpace.single i 1)).im := by
  have := Complex.imCLM.hasFDerivAt.comp x ((hW.differentiable (by simp)) x).hasFDerivAt
  rw [pd_eq]
  have h : HasFDerivAt (fun x => (W x).im) (Complex.imCLM.comp (fderiv ℝ W x)) x := this
  rw [h.fderiv]; rfl

lemma contDiff_re {W : Plane → ℂ} (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (fun x => (W x).re) :=
  Complex.reCLM.contDiff.comp hW

lemma contDiff_im {W : Plane → ℂ} (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (fun x => (W x).im) :=
  Complex.imCLM.contDiff.comp hW

lemma rel_D {a : ℝ} {V₁ V₂ V₂bd : Plane → ℝ} {W h : Plane → ℂ}
    (hV₁ : ContDiff ℝ ∞ V₁) (hV₂bd : ContDiff ℝ ∞ V₂bd)
    (hW : ContDiff ℝ ∞ W)
    (hdiv : ∀ x ∈ openSquare a, pd 0 V₁ x + pd 1 V₂ x = 0)
    (hV2 : ∀ x ∈ openSquare a, V₂ x = V₂bd x + (W x).re)
    (hdb : ∀ x ∈ openSquare a, dbar W x = h x) {x : Plane} (hx : x ∈ openSquare a) :
    pd 0 (fun x => V₁ x - V1bd (pd 1 V₂bd) x) x =
      pd 0 (fun x => (W x).im) x - 2 * (h x).im := by
  have hP : ContDiff ℝ ∞ (pd 1 V₂bd) := contDiff_pd hV₂bd 1
  have hB := contDiff_V1bd hP
  have e1 : pd 0 (fun x => V₁ x - V1bd (pd 1 V₂bd) x) x =
      pd 0 V₁ x - pd 0 (V1bd (pd 1 V₂bd)) x := by
    rw [pd_eq, pd_eq, pd_eq,
      fderiv_fun_sub (hV₁.differentiable (by simp) x) (hB.differentiable (by simp) x)]
    rfl
  have e2 : pd 1 V₂ x = pd 1 V₂bd x + pd 1 (fun x => (W x).re) x := by
    have hev : V₂ =ᶠ[nhds x] fun y => V₂bd y + (W y).re :=
      Filter.eventually_of_mem ((openSquare_isOpen a).mem_nhds hx) hV2
    rw [pd_eq, pd_eq, pd_eq, hev.fderiv_eq,
      fderiv_fun_add (hV₂bd.differentiable (by simp) x)
        ((contDiff_re hW).differentiable (by simp) x)]
    rfl
  have e3 := hdb x hx
  have e4 := pd_zero_V1bd_eq hP x
  have e5 := hdiv x hx
  rw [e1, e4]
  rw [pd_im hW, ← e3]
  rw [e2, pd_re hW] at *
  unfold dbar
  simp only [Complex.div_ofNat_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  have e5' : pd 0 V₁ x + (pd 1 V₂bd x + ((fderiv ℝ W x) e₂).re) = 0 := e5
  change pd 0 V₁ x - -pd 1 V₂bd x =
    ((fderiv ℝ W x) e₁).im - 2 * ((((fderiv ℝ W x) e₁).im + ((fderiv ℝ W x) e₂).re) / 2)
  linarith


/-! ## The `L∞` bound -/

lemma abs_le_of_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a B : ℝ} (ha : 0 < a)
    (h : ∀ s ∈ Ioo (-a) a, |f s| ≤ B) : ∀ s ∈ Icc (-a) a, |f s| ≤ B := by
  have hcl : IsClosed {s | |f s| ≤ B} := isClosed_le hf.abs continuous_const
  have := closure_minimal (fun s hs => h s hs) hcl
  rw [closure_Ioo (by linarith)] at this
  exact fun s hs => this hs

lemma integral_abs_sub_le {a x₀ : ℝ} (hx : |x₀| ≤ a) :
    ∫ s in (-a)..a, |x₀ - s| ≤ 2 * a ^ 2 := by
  have hx' := abs_le.1 hx
  have h1 : ∫ s in (-a)..x₀, |x₀ - s| = (x₀ + a) ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun s => x₀ - s) (fun s hs => by
      rw [uIcc_of_le (by linarith)] at hs
      exact abs_of_nonneg (by linarith [hs.2]))]
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have h2 : ∫ s in x₀..a, |x₀ - s| = (a - x₀) ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun s => s - x₀) (fun s hs => by
      rw [uIcc_of_le (by linarith)] at hs
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith [hs.1]))]
    rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x₀)
    (by have : Continuous fun s : ℝ => |x₀ - s| := by fun_prop
        exact this.intervalIntegrable _ _)
    (by have : Continuous fun s : ℝ => |x₀ - s| := by fun_prop
        exact this.intervalIntegrable _ _), h1, h2]
  nlinarith [sq_nonneg x₀]

/-- The remainder in the formula for `V₁ᵉʳʳ` is bounded by `2 BW + 2 a Bh`. -/
lemma err_linfty {a BW Bh : ℝ} (ha : 0 < a) {ψ k : Plane → ℝ} (hψc : Continuous ψ)
    (hkc : Continuous k) (hψ : ∀ x ∈ openSquare a, |ψ x| ≤ BW)
    (hk : ∀ x ∈ openSquare a, |k x| ≤ Bh) {x : Plane} (hx : x ∈ openSquare a) :
    |ψ x - (2 * a)⁻¹ * (∫ s in (-a)..a, ψ (sqPt s (x 1))) -
      a⁻¹ * ∫ s in (-a)..a, ∫ t in s..(x 0), k (sqPt t (x 1))| ≤ 2 * BW + 2 * a * Bh := by
  have hc : Continuous fun s : ℝ => sqPt s (x 1) :=
    contDiff_sqPt.continuous.comp (continuous_id.prodMk continuous_const)
  have hBh : 0 ≤ Bh := (abs_nonneg _).trans (hk x hx)
  have hψI : ∀ s ∈ Icc (-a) a, |ψ (sqPt s (x 1))| ≤ BW := abs_le_of_Ioo (hψc.comp hc) ha
    (fun s hs => hψ _ (sqPt_mem_openSquare (abs_lt.2 ⟨hs.1, hs.2⟩) hx.2))
  have hkI : ∀ s ∈ Icc (-a) a, |k (sqPt s (x 1))| ≤ Bh := abs_le_of_Ioo (hkc.comp hc) ha
    (fun s hs => hk _ (sqPt_mem_openSquare (abs_lt.2 ⟨hs.1, hs.2⟩) hx.2))
  have hx0 := abs_lt.1 hx.1
  -- bound on the average of `ψ`
  have h1 : |∫ s in (-a)..a, ψ (sqPt s (x 1))| ≤ BW * (2 * a) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -a) (b := a)
      (f := fun s => ψ (sqPt s (x 1))) (C := BW) (fun s hs => by
        rw [uIoc_of_le (by linarith)] at hs
        exact hψI s ⟨hs.1.le, hs.2⟩)
    have e : |a - -a| = 2 * a := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [e] at this
    simpa using this
  -- bound on the double integral
  have h2 : |∫ s in (-a)..a, ∫ t in s..(x 0), k (sqPt t (x 1))| ≤ Bh * (2 * a ^ 2) := by
    have hint : IntervalIntegrable (fun s : ℝ => Bh * |x 0 - s|) volume (-a) a := by
      have : Continuous fun s : ℝ => Bh * |x 0 - s| := by fun_prop
      exact this.intervalIntegrable _ _
    have h3 := intervalIntegral.norm_integral_le_of_norm_le (a := -a) (b := a)
      (f := fun s => ∫ t in s..(x 0), k (sqPt t (x 1))) (g := fun s => Bh * |x 0 - s|)
      (by linarith) (Filter.Eventually.of_forall fun s hs => by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := x 0)
          (f := fun t => k (sqPt t (x 1))) (C := Bh) (fun t ht => by
            rw [Set.mem_uIoc] at ht
            rw [Real.norm_eq_abs]
            rcases ht with ht | ht
            · exact hkI t ⟨by linarith [hs.1, ht.1], by linarith [hx0.2, ht.2]⟩
            · exact hkI t ⟨by linarith [hx0.1, ht.1], by linarith [hs.2, ht.2]⟩)
        simpa [mul_comm] using this) hint
    rw [intervalIntegral.integral_const_mul] at h3
    have := integral_abs_sub_le (abs_le.2 ⟨hx0.1.le, hx0.2.le⟩)
    rw [Real.norm_eq_abs] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left this hBh)
  have hψx : |ψ x| ≤ BW := hψ x hx
  have hBW : 0 ≤ BW := (abs_nonneg _).trans hψx
  have e1 : |(2 * a)⁻¹ * ∫ s in (-a)..a, ψ (sqPt s (x 1))| ≤ BW := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * a)⁻¹)]
    calc (2 * a)⁻¹ * |∫ s in (-a)..a, ψ (sqPt s (x 1))| ≤ (2 * a)⁻¹ * (BW * (2 * a)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = BW := by field_simp
  have e2 : |a⁻¹ * ∫ s in (-a)..a, ∫ t in s..(x 0), k (sqPt t (x 1))| ≤ 2 * a * Bh := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < a⁻¹)]
    calc a⁻¹ * |∫ s in (-a)..a, ∫ t in s..(x 0), k (sqPt t (x 1))| ≤ a⁻¹ * (Bh * (2 * a ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * a * Bh := by field_simp
  calc _ ≤ |ψ x| + |(2 * a)⁻¹ * ∫ s in (-a)..a, ψ (sqPt s (x 1))| +
        |a⁻¹ * ∫ s in (-a)..a, ∫ t in s..(x 0), k (sqPt t (x 1))| :=
        (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := by linarith


/-! ## Integrals over the square -/

lemma coords_symm_apply (s t : ℝ) : Shear.coords.symm (s, t) = sqPt s t := by
  ext i; fin_cases i <;> simp [Shear.coords, MeasurableEquiv.finTwoArrow, sqPt, e₁, e₂]

lemma openSquare_eq (a : ℝ) :
    openSquare a = Shear.coords ⁻¹' (Ioo (-a) a ×ˢ Ioo (-a) a) := by
  ext x
  simp only [openSquare, mem_setOf_eq, mem_preimage, mem_prod, mem_Ioo, abs_lt]
  rfl

/-- Fubini on the square, as an iterated integral over `(-a, a)`. -/
lemma lintegral_openSquare (a : ℝ) {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in openSquare a, F x = ∫⁻ t in Ioo (-a) a, ∫⁻ s in Ioo (-a) a, F (sqPt s t) := by
  have h1 := Shear.coords_preserves.setLIntegral_comp_preimage_emb Shear.coords.measurableEmbedding
    (fun q => F (Shear.coords.symm q)) (Ioo (-a) a ×ˢ Ioo (-a) a)
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  rw [openSquare_eq, h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm (fun q => F (Shear.coords.symm q))
      ((hF.comp Shear.coords.symm.measurable).aemeasurable)]
  simp only [coords_symm_apply]

lemma volume_Ioo_ofReal (a : ℝ) : volume (Ioo (-a) a) = ENNReal.ofReal (2 * a) := by
  rw [Real.volume_Ioo]; congr 1; ring

lemma ofReal_intervalIntegral_eq {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ s, 0 ≤ f s) :
    ENNReal.ofReal (∫ s in (-a)..a, f s) = ∫⁻ s in Ioo (-a) a, ENNReal.ofReal (f s) := by
  rw [intervalIntegral.integral_of_le (by linarith),
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Ioc) (Filter.Eventually.of_forall hnn),
    setLIntegral_congr Ioo_ae_eq_Ioc]


/-! ## The `L¹` bound on `g'` -/

lemma continuous_line (t : ℝ) : Continuous fun s : ℝ => sqPt s t :=
  contDiff_sqPt.continuous.comp (continuous_id.prodMk continuous_const)

/-- Pointwise bound on `g'(t)` for `|t| < a`. -/
lemma abs_deriv_shearG_le {a A₂ : ℝ} (ha : 0 < a) {V₁ B : Plane → ℝ} (hV₁ : ContDiff ℝ ∞ V₁)
    (hB : ContDiff ℝ ∞ B) (hAB : ∀ x ∈ openSquare a, |pd 1 B x| ≤ a * A₂) {t : ℝ} (ht : |t| < a) :
    |deriv (shearG a (fun x => V₁ x - B x)) t| ≤
      (2 * a)⁻¹ * (∫ s in (-a)..a, |pd 1 V₁ (sqPt s t)|) + a * A₂ := by
  have hD : ContDiff ℝ ∞ (fun x => V₁ x - B x) := hV₁.sub hB
  rw [(hasDerivAt_shearG hD t).deriv, shearG_eq ha]
  have hpd : ∀ y, pd 1 (fun x => V₁ x - B x) y = pd 1 V₁ y - pd 1 B y := fun y => by
    rw [pd_eq, pd_eq, pd_eq, fderiv_fun_sub (hV₁.differentiable (by simp) y)
      (hB.differentiable (by simp) y)]
    rfl
  have hc1 : Continuous fun s => |pd 1 V₁ (sqPt s t)| :=
    ((continuous_pd hV₁ 1).comp (continuous_line t)).abs
  have hc2 : Continuous fun s => |pd 1 B (sqPt s t)| := ((continuous_pd hB 1).comp (continuous_line t)).abs
  have hBI : ∀ s ∈ Icc (-a) a, |pd 1 B (sqPt s t)| ≤ a * A₂ :=
    abs_le_of_Ioo ((continuous_pd hB 1).comp (continuous_line t)) ha
      (fun s hs => hAB _ (sqPt_mem_openSquare (abs_lt.2 ⟨hs.1, hs.2⟩) ht))
  have hle : ∫ s in (-a)..a, |pd 1 (fun x => V₁ x - B x) (sqPt s t)| ≤
      ∫ s in (-a)..a, (|pd 1 V₁ (sqPt s t)| + a * A₂) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (((continuous_pd hD 1).comp (continuous_line t)).abs.intervalIntegrable _ _)
      ((hc1.add continuous_const).intervalIntegrable _ _) fun s hs => ?_
    rw [hpd]
    calc |pd 1 V₁ (sqPt s t) - pd 1 B (sqPt s t)| ≤ |pd 1 V₁ (sqPt s t)| + |pd 1 B (sqPt s t)| := abs_sub _ _
      _ ≤ _ := by linarith [hBI s hs]
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) intervalIntegrable_const] at hle
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
  have e : a - -a = 2 * a := by ring
  rw [e] at hle
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * a)⁻¹)]
  calc (2 * a)⁻¹ * |∫ s in (-a)..a, pd 1 (fun x => V₁ x - B x) (sqPt s t)|
      ≤ (2 * a)⁻¹ * ∫ s in (-a)..a, |pd 1 (fun x => V₁ x - B x) (sqPt s t)| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (by linarith))
          (by positivity)
    _ ≤ (2 * a)⁻¹ * ((∫ s in (-a)..a, |pd 1 V₁ (sqPt s t)|) + 2 * a * (a * A₂)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by field_simp


lemma lintegral_deriv_shearG_le {a A₂ : ℝ} (ha : 0 < a) (hA : 0 ≤ A₂) {V₁ B : Plane → ℝ}
    (hV₁ : ContDiff ℝ ∞ V₁) (hB : ContDiff ℝ ∞ B)
    (hAB : ∀ x ∈ openSquare a, |pd 1 B x| ≤ a * A₂) :
    ∫⁻ x in openSquare a, ENNReal.ofReal |deriv (shearG a (fun x => V₁ x - B x)) (x 1)| ≤
      (∫⁻ x in openSquare a, ENNReal.ofReal |pd 1 V₁ x|) + ENNReal.ofReal (4 * a ^ 3 * A₂) := by
  have hD : ContDiff ℝ ∞ (fun x => V₁ x - B x) := hV₁.sub hB
  have hg : Continuous (deriv (shearG a (fun x => V₁ x - B x))) :=
    (contDiff_shearG hD).continuous_deriv (by simp)
  have hmeas1 : Measurable fun x : Plane =>
      ENNReal.ofReal |deriv (shearG a (fun x => V₁ x - B x)) (x 1)| :=
    ENNReal.measurable_ofReal.comp
      ((hg.comp (contDiff_coord' 1).continuous).abs.measurable)
  have hmeas2 : Measurable fun x : Plane => ENNReal.ofReal |pd 1 V₁ x| :=
    ENNReal.measurable_ofReal.comp ((continuous_pd hV₁ 1).abs.measurable)
  rw [lintegral_openSquare a hmeas1, lintegral_openSquare a hmeas2]
  simp only [sqPt_apply_one]
  have h2a : (0 : ℝ) < 2 * a := by positivity
  calc ∫⁻ t in Ioo (-a) a, ∫⁻ s in Ioo (-a) a, ENNReal.ofReal |deriv (shearG a fun x => V₁ x - B x) t|
      = ∫⁻ t in Ioo (-a) a, ENNReal.ofReal (2 * a) *
          ENNReal.ofReal |deriv (shearG a fun x => V₁ x - B x) t| := by
        refine lintegral_congr fun t => ?_
        rw [setLIntegral_const, volume_Ioo_ofReal, mul_comm]
    _ ≤ ∫⁻ t in Ioo (-a) a, ((∫⁻ s in Ioo (-a) a, ENNReal.ofReal |pd 1 V₁ (sqPt s t)|) +
          ENNReal.ofReal (2 * a) * ENNReal.ofReal (a * A₂)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        have hb := abs_deriv_shearG_le ha hV₁ hB hAB (abs_lt.2 ⟨ht.1, ht.2⟩)
        have hJ : ENNReal.ofReal (∫ s in (-a)..a, |pd 1 V₁ (sqPt s t)|) =
            ∫⁻ s in Ioo (-a) a, ENNReal.ofReal |pd 1 V₁ (sqPt s t)| :=
          ofReal_intervalIntegral_eq ha (((continuous_pd hV₁ 1).comp (continuous_line t)).abs)
            (fun _ => abs_nonneg _)
        have hJ0 : 0 ≤ ∫ s in (-a)..a, |pd 1 V₁ (sqPt s t)| :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
        calc ENNReal.ofReal (2 * a) * ENNReal.ofReal |deriv (shearG a fun x => V₁ x - B x) t|
            ≤ ENNReal.ofReal (2 * a) * ENNReal.ofReal
                ((2 * a)⁻¹ * (∫ s in (-a)..a, |pd 1 V₁ (sqPt s t)|) + a * A₂) :=
              mul_le_mul_right (ENNReal.ofReal_le_ofReal hb) _
          _ = ENNReal.ofReal (∫ s in (-a)..a, |pd 1 V₁ (sqPt s t)|) +
                ENNReal.ofReal (2 * a) * ENNReal.ofReal (a * A₂) := by
              rw [← ENNReal.ofReal_mul h2a.le, mul_add, ← ENNReal.ofReal_mul h2a.le,
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              rw [← mul_assoc, mul_inv_cancel₀ h2a.ne', one_mul]
          _ = _ := by rw [hJ]
    _ = (∫⁻ t in Ioo (-a) a, ∫⁻ s in Ioo (-a) a, ENNReal.ofReal |pd 1 V₁ (sqPt s t)|) +
          ENNReal.ofReal (4 * a ^ 3 * A₂) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, volume_Ioo_ofReal]
        congr 1
        rw [← ENNReal.ofReal_mul h2a.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = _ := by rfl


/-! ## The area estimate for the double integral of `h` -/

/-- The indicator of a half line, as a function to `ℝ≥0∞`. -/
def hl (S : Set ℝ) : ℝ → ℝ≥0∞ := S.indicator fun _ => 1

lemma measurable_hl {S : Set ℝ} (hS : MeasurableSet S) : Measurable (hl S) :=
  measurable_const.indicator hS

/-- The pairs `(x, s)` in `(-a, a)²` such that `u` lies between `s` and `x` have area at most
`2a²`; the set is covered by `[u, ∞) × (-∞, u) ∪ (-∞, u) × [u, ∞)`. -/
lemma area_bound {a u : ℝ} (hu : u ∈ Ioo (-a) a) :
    ∫⁻ x in Ioo (-a) a, ∫⁻ s in Ioo (-a) a,
        (hl (Ici u) x * hl (Iio u) s + hl (Iio u) x * hl (Ici u) s) ≤
      ENNReal.ofReal (2 * a ^ 2) := by
  have mI := measurable_hl (measurableSet_Ici (a := u))
  have mJ := measurable_hl (measurableSet_Iio (a := u))
  set μ : Measure ℝ := volume.restrict (Ioo (-a) a) with hμ
  have eq1 : ∀ x : ℝ, ∫⁻ s, (hl (Ici u) x * hl (Iio u) s + hl (Iio u) x * hl (Ici u) s) ∂μ
      = hl (Ici u) x * ∫⁻ s, hl (Iio u) s ∂μ + hl (Iio u) x * ∫⁻ s, hl (Ici u) s ∂μ := by
    intro x
    rw [lintegral_add_left (μ := μ) (f := fun s => hl (Ici u) x * hl (Iio u) s) (mJ.const_mul _),
      lintegral_const_mul _ mJ, lintegral_const_mul _ mI]
  simp_rw [eq1]
  rw [lintegral_add_left (μ := μ) (f := fun x => hl (Ici u) x * ∫⁻ s, hl (Iio u) s ∂μ)
    (mI.mul_const _), lintegral_mul_const _ mI, lintegral_mul_const _ mJ]
  have hA1 : ∫⁻ s, hl (Ici u) s ∂μ ≤ ENNReal.ofReal (a - u) := by
    unfold hl
    rw [lintegral_indicator_const measurableSet_Ici, one_mul, Measure.restrict_apply measurableSet_Ici]
    calc volume (Ici u ∩ Ioo (-a) a) ≤ volume (Ico u a) := measure_mono (fun z hz => ⟨hz.1, hz.2.2⟩)
      _ = _ := Real.volume_Ico
  have hA2 : ∫⁻ s, hl (Iio u) s ∂μ ≤ ENNReal.ofReal (u + a) := by
    unfold hl
    rw [lintegral_indicator_const measurableSet_Iio, one_mul, Measure.restrict_apply measurableSet_Iio]
    calc volume (Iio u ∩ Ioo (-a) a) ≤ volume (Ioo (-a) u) :=
          measure_mono (fun z hz => ⟨hz.2.1, hz.1⟩)
      _ = ENNReal.ofReal (u + a) := by rw [Real.volume_Ioo]; congr 1; ring
  have h1 : 0 ≤ a - u := by linarith [hu.2]
  have h2 : 0 ≤ u + a := by linarith [hu.1]
  calc _ ≤ ENNReal.ofReal (a - u) * ENNReal.ofReal (u + a) +
        ENNReal.ofReal (u + a) * ENNReal.ofReal (a - u) :=
        add_le_add (mul_le_mul hA1 hA2 zero_le zero_le)
          (mul_le_mul hA2 hA1 zero_le zero_le)
    _ = ENNReal.ofReal (2 * ((a - u) * (u + a))) := by
        rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg u])


lemma measurable_hl_Ici : Measurable fun p : ℝ × ℝ => hl (Ici p.2) p.1 := by
  have : (fun p : ℝ × ℝ => hl (Ici p.2) p.1) = fun p => if p.2 ≤ p.1 then 1 else 0 := by
    funext p; simp [hl, Set.indicator]
  rw [this]
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
    measurable_const

lemma measurable_hl_Iio : Measurable fun p : ℝ × ℝ => hl (Iio p.2) p.1 := by
  have : (fun p : ℝ × ℝ => hl (Iio p.2) p.1) = fun p => if p.1 < p.2 then 1 else 0 := by
    funext p; simp [hl, Set.indicator]
  rw [this]
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
    measurable_const

/-- The kernel `K(x, s, u)`, an upper bound for the indicator of `u ∈ Ι s x`. -/
def kern (q : ℝ → ℝ≥0∞) (z : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  q z.2.2 * (hl (Ici z.2.2) z.1 * hl (Iio z.2.2) z.2.1 + hl (Iio z.2.2) z.1 * hl (Ici z.2.2) z.2.1)

lemma measurable_kern {q : ℝ → ℝ≥0∞} (hq : Measurable q) : Measurable (kern q) := by
  unfold kern
  have h1 : Measurable fun z : ℝ × ℝ × ℝ => hl (Ici z.2.2) z.1 :=
    measurable_hl_Ici.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have h2 : Measurable fun z : ℝ × ℝ × ℝ => hl (Iio z.2.2) z.1 :=
    measurable_hl_Iio.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have h3 : Measurable fun z : ℝ × ℝ × ℝ => hl (Ici z.2.2) z.2.1 :=
    measurable_hl_Ici.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd))
  have h4 : Measurable fun z : ℝ × ℝ × ℝ => hl (Iio z.2.2) z.2.1 :=
    measurable_hl_Iio.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd))
  exact (hq.comp (measurable_snd.comp measurable_snd)).mul ((h1.mul h4).add (h2.mul h3))

lemma lintegral_uIoc_le_kern {a : ℝ} {q : ℝ → ℝ≥0∞} {x s : ℝ} (hx : x ∈ Ioo (-a) a)
    (hs : s ∈ Ioo (-a) a) :
    ∫⁻ u in Ι s x, q u ≤ ∫⁻ u in Ioo (-a) a, kern q (x, s, u) := by
  calc ∫⁻ u in Ι s x, q u ≤ ∫⁻ u in Ι s x, kern q (x, s, u) := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
        simp only [kern, hl]
        rw [Set.mem_uIoc] at hu
        rcases hu with hu | hu
        · have h1 : x ∈ Ici u := hu.2
          have h2 : s ∈ Iio u := hu.1
          simp only [Set.indicator, h1, h2, if_true, mul_one]
          exact (mul_one (q u)).symm.le.trans (mul_le_mul_right le_self_add _)
        · have h1 : x ∈ Iio u := hu.1
          have h2 : s ∈ Ici u := hu.2
          simp only [Set.indicator, h1, h2, if_true, mul_one]
          exact (mul_one (q u)).symm.le.trans (mul_le_mul_right le_add_self _)
    _ ≤ _ := lintegral_mono_set (fun u hu => by
        rw [Set.mem_uIoc] at hu
        rcases hu with hu | hu
        · exact ⟨by linarith [hs.1, hu.1], by linarith [hx.2, hu.2]⟩
        · exact ⟨by linarith [hx.1, hu.1], by linarith [hs.2, hu.2]⟩)

/-- The `L¹` estimate for the double integral of `h`: Fubini and the area bound. -/
lemma lintegral_triple_le {a : ℝ} {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    ∫⁻ x in Ioo (-a) a, ∫⁻ s in Ioo (-a) a, ∫⁻ u in Ι s x, q u ≤
      ENNReal.ofReal (2 * a ^ 2) * ∫⁻ u in Ioo (-a) a, q u := by
  set μ : Measure ℝ := volume.restrict (Ioo (-a) a) with hμ
  have hK := measurable_kern hq
  calc ∫⁻ x in Ioo (-a) a, ∫⁻ s in Ioo (-a) a, ∫⁻ u in Ι s x, q u
      ≤ ∫⁻ x, ∫⁻ s, ∫⁻ u, kern q (x, s, u) ∂μ ∂μ ∂μ := by
        refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        exact lintegral_uIoc_le_kern hx hs
    _ = ∫⁻ x, ∫⁻ u, ∫⁻ s, kern q (x, s, u) ∂μ ∂μ ∂μ := by
        refine lintegral_congr fun x => ?_
        refine lintegral_lintegral_swap (μ := μ) (ν := μ) (f := fun s u => kern q (x, s, u)) ?_
        exact (hK.comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∫⁻ u, ∫⁻ x, ∫⁻ s, kern q (x, s, u) ∂μ ∂μ ∂μ := by
        refine lintegral_lintegral_swap (μ := μ) (ν := μ)
          (f := fun x u => ∫⁻ s, kern q (x, s, u) ∂μ) ?_
        have : Measurable fun p : (ℝ × ℝ) × ℝ => kern q (p.1.1, p.2, p.1.2) :=
          hK.comp ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
        exact (Measurable.lintegral_prod_right' (ν := μ) this).aemeasurable
    _ ≤ ∫⁻ u, q u * ENNReal.ofReal (2 * a ^ 2) ∂μ := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hk : ∀ x s : ℝ, kern q (x, s, u) = q u * (hl (Ici u) x * hl (Iio u) s +
            hl (Iio u) x * hl (Ici u) s) := fun x s => rfl
        simp_rw [hk]
        have m1 : Measurable fun s : ℝ => hl (Ici u) s := measurable_hl (measurableSet_Ici)
        have m2 : Measurable fun s : ℝ => hl (Iio u) s := measurable_hl (measurableSet_Iio)
        have inner : ∀ x : ℝ, ∫⁻ s, q u * (hl (Ici u) x * hl (Iio u) s +
            hl (Iio u) x * hl (Ici u) s) ∂μ = q u * ∫⁻ s, (hl (Ici u) x * hl (Iio u) s +
            hl (Iio u) x * hl (Ici u) s) ∂μ := fun x =>
          lintegral_const_mul _ (((m2.const_mul _)).add (m1.const_mul _))
        simp_rw [inner]
        rw [lintegral_const_mul _ (by
          refine Measurable.lintegral_prod_right' (ν := μ) (f := fun p : ℝ × ℝ =>
            hl (Ici u) p.1 * hl (Iio u) p.2 + hl (Iio u) p.1 * hl (Ici u) p.2) ?_
          exact ((m1.comp measurable_fst).mul (m2.comp measurable_snd)).add
            ((m2.comp measurable_fst).mul (m1.comp measurable_snd)))]
        exact mul_le_mul_right (area_bound hu) _
    _ = _ := by
        rw [lintegral_mul_const _ hq, mul_comm]


/-! ## The `L¹` bound on `V₁ᵉʳʳ` -/

lemma ofReal_abs_intervalIntegral_le (f : ℝ → ℝ) (u v : ℝ) :
    ENNReal.ofReal |∫ x in u..v, f x| ≤ ∫⁻ x in Ι u v, ENNReal.ofReal |f x| := by
  rcases le_total u v with h | h
  · rw [intervalIntegral.integral_of_le h, uIoc_of_le h]
    have := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc u v)) f
    simpa [Real.enorm_eq_ofReal_abs] using this
  · rw [intervalIntegral.integral_symm, uIoc_of_ge h, intervalIntegral.integral_of_le h, abs_neg]
    have := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc v u)) f
    simpa [Real.enorm_eq_ofReal_abs] using this

lemma ofReal_abs_re_le (z : ℂ) : ENNReal.ofReal |z.re| ≤ ‖z‖ₑ := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm z)

lemma ofReal_abs_im_le (z : ℂ) : ENNReal.ofReal |z.im| ≤ ‖z‖ₑ := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm z)

/-- Pointwise bound on `|V₁ᵉʳʳ| + |Re W|` in `ℝ≥0∞`, in terms of `W` and `h`. -/
lemma err_pointwise {a : ℝ} (ha : 0 < a) {R : Plane → ℝ} {W h : Plane → ℂ}
    {x : Plane}
    (hR : R x = (W x).im - (2 * a)⁻¹ * (∫ s in (-a)..a, (W (sqPt s (x 1))).im) -
      a⁻¹ * ∫ s in (-a)..a, ∫ t in s..(x 0), (h (sqPt t (x 1))).im) :
    ENNReal.ofReal (|R x| + |(W x).re|) ≤
      2 * ‖W x‖ₑ + ENNReal.ofReal (2 * a)⁻¹ * (∫⁻ s in Ioo (-a) a, ‖W (sqPt s (x 1))‖ₑ) +
        ENNReal.ofReal a⁻¹ * ∫⁻ s in Ioo (-a) a, ∫⁻ u in Ι s (x 0), ‖h (sqPt u (x 1))‖ₑ := by
  set α := (2 * a)⁻¹ * |∫ s in (-a)..a, (W (sqPt s (x 1))).im| with hα
  set β := a⁻¹ * |∫ s in (-a)..a, ∫ t in s..(x 0), (h (sqPt t (x 1))).im| with hβ
  have h2a : (0 : ℝ) < (2 * a)⁻¹ := by positivity
  have ha' : (0 : ℝ) < a⁻¹ := by positivity
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hle : |R x| + |(W x).re| ≤ |(W x).im| + |(W x).re| + α + β := by
    rw [hR]
    have e1 := abs_sub ((W x).im - (2 * a)⁻¹ * ∫ s in (-a)..a, (W (sqPt s (x 1))).im)
      (a⁻¹ * ∫ s in (-a)..a, ∫ t in s..(x 0), (h (sqPt t (x 1))).im)
    have e2 := abs_sub ((W x).im) ((2 * a)⁻¹ * ∫ s in (-a)..a, (W (sqPt s (x 1))).im)
    rw [abs_mul, abs_of_pos h2a] at e2
    rw [abs_mul, abs_of_pos ha'] at e1
    linarith
  have hα' : ENNReal.ofReal α ≤ ENNReal.ofReal (2 * a)⁻¹ * (∫⁻ s in Ioo (-a) a, ‖W (sqPt s (x 1))‖ₑ) := by
    rw [hα, ENNReal.ofReal_mul h2a.le]
    refine mul_le_mul_right ?_ _
    refine (ofReal_abs_intervalIntegral_le _ _ _).trans ?_
    rw [uIoc_of_le (by linarith), ← setLIntegral_congr Ioo_ae_eq_Ioc]
    exact lintegral_mono fun s => ofReal_abs_im_le _
  have hβ' : ENNReal.ofReal β ≤ ENNReal.ofReal a⁻¹ *
      ∫⁻ s in Ioo (-a) a, ∫⁻ u in Ι s (x 0), ‖h (sqPt u (x 1))‖ₑ := by
    rw [hβ, ENNReal.ofReal_mul ha'.le]
    refine mul_le_mul_right ?_ _
    refine (ofReal_abs_intervalIntegral_le _ _ _).trans ?_
    rw [uIoc_of_le (by linarith), ← setLIntegral_congr Ioo_ae_eq_Ioc]
    refine lintegral_mono fun s => ?_
    refine (ofReal_abs_intervalIntegral_le _ _ _).trans ?_
    exact lintegral_mono fun u => ofReal_abs_im_le _
  calc ENNReal.ofReal (|R x| + |(W x).re|)
      ≤ ENNReal.ofReal (|(W x).im| + |(W x).re| + α + β) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal |(W x).im| + ENNReal.ofReal |(W x).re| + ENNReal.ofReal α +
          ENNReal.ofReal β := by
        rw [ENNReal.ofReal_add (by positivity) hβ0, ENNReal.ofReal_add (by positivity) hα0,
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    _ ≤ ‖W x‖ₑ + ‖W x‖ₑ + ENNReal.ofReal (2 * a)⁻¹ * (∫⁻ s in Ioo (-a) a, ‖W (sqPt s (x 1))‖ₑ) +
          ENNReal.ofReal a⁻¹ * ∫⁻ s in Ioo (-a) a, ∫⁻ u in Ι s (x 0), ‖h (sqPt u (x 1))‖ₑ :=
        add_le_add (add_le_add (add_le_add (ofReal_abs_im_le _) (ofReal_abs_re_le _)) hα') hβ'
    _ = _ := by rw [two_mul ‖W x‖ₑ]


lemma err_lintegral {a : ℝ} (ha : 0 < a) {R : Plane → ℝ} {W h : Plane → ℂ}
    (hRc : Continuous R) (hWc : Continuous W) (hhc : Continuous h)
    (hR : ∀ x ∈ openSquare a, R x = (W x).im - (2 * a)⁻¹ * (∫ s in (-a)..a, (W (sqPt s (x 1))).im) -
      a⁻¹ * ∫ s in (-a)..a, ∫ t in s..(x 0), (h (sqPt t (x 1))).im) :
    ∫⁻ x in openSquare a, ENNReal.ofReal (|R x| + |(W x).re|) ≤
      3 * (∫⁻ x in openSquare a, ‖W x‖ₑ) +
        ENNReal.ofReal (2 * a) * ∫⁻ x in openSquare a, ‖h x‖ₑ := by
  have h2a : (0 : ℝ) < 2 * a := by positivity
  have mΦ : Measurable fun x : Plane => ENNReal.ofReal (|R x| + |(W x).re|) :=
    ENNReal.measurable_ofReal.comp ((hRc.abs.add (Complex.continuous_re.comp hWc).abs).measurable)
  have mW : Measurable fun x : Plane => ‖W x‖ₑ := hWc.enorm.measurable
  have mh : Measurable fun x : Plane => ‖h x‖ₑ := hhc.enorm.measurable
  have hline : ∀ t : ℝ, Continuous fun s : ℝ => sqPt s t := continuous_line
  have mWs : ∀ t : ℝ, Measurable fun s : ℝ => ‖W (sqPt s t)‖ₑ := fun t =>
    (hWc.comp (hline t)).enorm.measurable
  have mhs : ∀ t : ℝ, Measurable fun s : ℝ => ‖h (sqPt s t)‖ₑ := fun t =>
    (hhc.comp (hline t)).enorm.measurable
  have cpt2 : Continuous fun p : ℝ × ℝ => sqPt p.2 p.1 :=
    contDiff_sqPt.continuous.comp (continuous_snd.prodMk continuous_fst)
  have mXt : Measurable fun t : ℝ => ∫⁻ s in Ioo (-a) a, ‖W (sqPt s t)‖ₑ :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioo (-a) a))
      (f := fun p : ℝ × ℝ => ‖W (sqPt p.2 p.1)‖ₑ) ((hWc.comp cpt2).enorm.measurable)
  rw [lintegral_openSquare a mΦ, lintegral_openSquare a mW, lintegral_openSquare a mh]
  -- the bound for fixed `t`
  have key : ∀ t ∈ Ioo (-a) a, ∫⁻ x in Ioo (-a) a, ENNReal.ofReal (|R (sqPt x t)| + |(W (sqPt x t)).re|) ≤
      3 * (∫⁻ s in Ioo (-a) a, ‖W (sqPt s t)‖ₑ) +
        ENNReal.ofReal (2 * a) * ∫⁻ u in Ioo (-a) a, ‖h (sqPt u t)‖ₑ := by
    intro t ht
    have hpt : ∀ x ∈ Ioo (-a) a, sqPt x t ∈ openSquare a := fun x hx =>
      sqPt_mem_openSquare (abs_lt.2 ⟨hx.1, hx.2⟩) (abs_lt.2 ⟨ht.1, ht.2⟩)
    set X := ∫⁻ s in Ioo (-a) a, ‖W (sqPt s t)‖ₑ with hX
    calc ∫⁻ x in Ioo (-a) a, ENNReal.ofReal (|R (sqPt x t)| + |(W (sqPt x t)).re|)
        ≤ ∫⁻ x in Ioo (-a) a, ((2 * ‖W (sqPt x t)‖ₑ + ENNReal.ofReal (2 * a)⁻¹ * X) +
            ENNReal.ofReal a⁻¹ *
              ∫⁻ s in Ioo (-a) a, ∫⁻ u in Ι s x, ‖h (sqPt u t)‖ₑ) := by
          refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
          have := err_pointwise (R := R) (W := W) (h := h) ha (x := sqPt x t)
            (by simpa using hR _ (hpt x hx))
          simpa using this
      _ = (2 * X + ENNReal.ofReal (2 * a) * (ENNReal.ofReal (2 * a)⁻¹ * X)) +
            ENNReal.ofReal a⁻¹ * ∫⁻ x in Ioo (-a) a, ∫⁻ s in Ioo (-a) a,
              ∫⁻ u in Ι s x, ‖h (sqPt u t)‖ₑ := by
          rw [lintegral_add_left (f := fun x => 2 * ‖W (sqPt x t)‖ₑ +
            ENNReal.ofReal (2 * a)⁻¹ * X) ((mWs t).const_mul _ |>.add measurable_const),
            lintegral_add_left ((mWs t).const_mul _), lintegral_const_mul _ (mWs t),
            setLIntegral_const, volume_Ioo_ofReal, mul_comm (ENNReal.ofReal (2 * a)⁻¹ * X),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ (2 * X + X) + ENNReal.ofReal a⁻¹ * (ENNReal.ofReal (2 * a ^ 2) *
            ∫⁻ u in Ioo (-a) a, ‖h (sqPt u t)‖ₑ) := by
          gcongr
          · rw [← mul_assoc, ← ENNReal.ofReal_mul h2a.le, mul_inv_cancel₀ h2a.ne']
            simp
          · exact lintegral_triple_le (mhs t)
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          have e1 : (2 : ℝ≥0∞) * X + X = 3 * X := by
            rw [show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul, one_mul]
          have e2 : a⁻¹ * (2 * a ^ 2) = 2 * a := by field_simp
          rw [e1, e2]
  calc ∫⁻ t in Ioo (-a) a, ∫⁻ x in Ioo (-a) a, ENNReal.ofReal (|R (sqPt x t)| + |(W (sqPt x t)).re|)
      ≤ ∫⁻ t in Ioo (-a) a, (3 * (∫⁻ s in Ioo (-a) a, ‖W (sqPt s t)‖ₑ) +
        ENNReal.ofReal (2 * a) * ∫⁻ u in Ioo (-a) a, ‖h (sqPt u t)‖ₑ) :=
        setLIntegral_mono' measurableSet_Ioo key
    _ = _ := by
        rw [lintegral_add_left (mXt.const_mul _), lintegral_const_mul _ mXt,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]


/-! ## Step 4 of the proof of Proposition 8 -/

/-- Step 4 of the proof of Proposition 8: `shear_split : ShearSplit`. The fields are
`V₁ᵇᵈ = V1bd (∂₂V₂ᵇᵈ)`, `g = shearG a (V₁ - V₁ᵇᵈ)` and `V₁ᵉʳʳ = V₁ - g - V₁ᵇᵈ`. -/
theorem shear_split : ShearSplit := by
  intro a A₂ BW Bh V₁ V₂ V₂bd W h ha hV₁ hV₂ hV₂bd hW hh hdiv hV2 hdb hA hBW hBh
  have hP : ContDiff ℝ ∞ (pd 1 V₂bd) := contDiff_pd hV₂bd 1
  set B : Plane → ℝ := V1bd (pd 1 V₂bd) with hBdef
  have hB : ContDiff ℝ ∞ B := contDiff_V1bd hP
  set D : Plane → ℝ := fun x => V₁ x - B x with hDdef
  have hD : ContDiff ℝ ∞ D := hV₁.sub hB
  set g : ℝ → ℝ := shearG a D with hgdef
  have hg : ContDiff ℝ ∞ g := contDiff_shearG hD
  have hA0 : 0 ≤ A₂ := (abs_nonneg _).trans (hA 0 (by simp [openSquare, ha]))
  have hAB : ∀ x ∈ openSquare a, |pd 1 B x| ≤ a * A₂ := fun x hx =>
    abs_pd_one_V1bd_le hP hA hx
  have hψ : ContDiff ℝ ∞ (fun x => (W x).im) := contDiff_im hW
  have hrel : ∀ x ∈ openSquare a, pd 0 D x = pd 0 (fun x => (W x).im) x - 2 * (h x).im :=
    fun x hx => rel_D hV₁ hV₂bd hW hdiv hV2 hdb hx
  have hform : ∀ x ∈ openSquare a, V₁ x - g (x 1) - B x = (W x).im -
      (2 * a)⁻¹ * (∫ s in (-a)..a, (W (sqPt s (x 1))).im) -
      a⁻¹ * ∫ s in (-a)..a, ∫ t in s..(x 0), (h (sqPt t (x 1))).im := by
    intro x hx
    have := err_formula ha hD hψ (k := fun x => (h x).im) (Complex.continuous_im.comp hh) hrel hx
    refine Eq.trans ?_ this
    simp only [hDdef]
    ring
  have hErrc : ContDiff ℝ ∞ (fun x => V₁ x - g (x 1) - B x) :=
    (hV₁.sub (hg.comp (contDiff_coord' 1))).sub hB
  refine ⟨g, B, fun x => V₁ x - g (x 1) - B x, hg, hB, hErrc, ?_, ?_, hAB, ?_, ?_, ?_⟩
  · intro x _
    ring
  · intro x _
    rw [hBdef, pd_zero_V1bd_eq hP]
    ring
  · exact lintegral_deriv_shearG_le ha hA0 hV₁ hB hAB
  · exact err_lintegral ha hErrc.continuous hW.continuous hh hform
  · intro x hx
    have hψB : ∀ y ∈ openSquare a, |(W y).im| ≤ BW := fun y hy =>
      (Complex.abs_im_le_norm _).trans (hBW y hy)
    have hkB : ∀ y ∈ openSquare a, |(h y).im| ≤ Bh := fun y hy =>
      (Complex.abs_im_le_norm _).trans (hBh y hy)
    have this : |V₁ x - g (x 1) - B x| ≤ 2 * BW + 2 * a * Bh := by
      rw [hform x hx]
      exact err_linfty ha (ψ := fun x => (W x).im) (k := fun x => (h x).im) hψ.continuous
        (Complex.continuous_im.comp hh) hψB hkB hx
    have h3 : |(W x).re| ≤ BW := (Complex.abs_re_le_norm _).trans (hBW x hx)
    linarith

end Bressan.DoubleLog

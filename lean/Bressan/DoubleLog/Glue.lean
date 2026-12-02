import Bressan.DoubleLog.Theta
import Bressan.DoubleLog.Perp
import Bressan.DoubleLog.ShearKernel
import Bressan.DoubleLog.Poincare
import Bressan.DoubleLog.Smoothing

/-! # Step 2 of Section 6: the local analysis around one grid point

This file contains the part of the proof of `frozenFieldStep_of` that concerns a single grid point
`y = y_ℓ` (the paper's Step 2 and the bound of the second term of (e:Ediff) in Step 3). With the
bump `θ(x) = β(x₀/2ρ) β(x₁/2ρ)`, the decomposition `v = g e + vbd + verr` on `B_{5ρ}(y)` of
Proposition 8, and a stream function `q` of `verr`, normalized to have mean zero on `B_{3ρ}(y)`,
let `u = g(⟨· - y, n⟩) e + vbd`, `h = q ∇^⊥θ` and
`T z p = θ(z)(u(z) - u(p)) - (θ(z) - θ(p)) verr(p) - (h(z) - h(p))`.
`glueDiff_bound` bounds `(p - z)·T z p / |p - z|²` by the sum of the shear term `A`, the bounded part and
the gluing term.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace Bressan.DoubleLog

/-- The data of Proposition 8 at one grid point, with the stream function `q` of `verr`. -/
structure GlueLocalData (ρ : ℝ) (y : Plane) (v : Plane → Plane) (e n : Plane) (g : ℝ → ℝ)
    (vbd verr : Plane → Plane) (q : Plane → ℝ) (Bd L : ℝ) : Prop where
  he : ‖e‖ = 1
  hn : ‖n‖ = 1
  hen : inner ℝ e n = 0
  hg : ContDiffOn ℝ ∞ g (Ioo (-(5 * ρ)) (5 * ρ))
  hvbd : ContDiffOn ℝ ∞ vbd (Metric.ball y (5 * ρ))
  hverr : ContDiffOn ℝ ∞ verr (Metric.ball y (5 * ρ))
  hdec : ∀ x ∈ Metric.ball y (5 * ρ), v x = g (inner ℝ (x - y) n) • e + vbd x + verr x
  hBd : ∀ x ∈ Metric.ball y (5 * ρ), gradientSize (fderiv ℝ vbd x) ≤ Bd
  hL : ∀ x ∈ Metric.ball y (5 * ρ), ‖verr x‖ ≤ L
  hq : ContDiffOn ℝ ∞ q (Metric.ball y (5 * ρ))
  hqv : ∀ x ∈ Metric.ball y (5 * ρ), verr x = perpv (fderiv ℝ q x)
  hmean : ∫ x in Metric.ball y (3 * ρ), q x = 0

variable (β : ℝ → ℝ) (ρ : ℝ) (y : Plane)

/-- The bump centred at `y`. -/
def glueBump (x : Plane) : ℝ := theta β ρ (x - y)

/-- The gluing field `h = q ∇^⊥θ`. -/
def glueRot (q : Plane → ℝ) (x : Plane) : Plane := q x • perpv (fderiv ℝ (glueBump β ρ y) x)

/-- The field `u = g(⟨x - y, n⟩) e + vbd` (shear plus bounded part). -/
def glueField (e n : Plane) (g : ℝ → ℝ) (vbd : Plane → Plane) (x : Plane) : Plane :=
  g (inner ℝ (x - y) n) • e + vbd x

/-- The local contribution `T z p` to `w z - w p`. -/
def glueDiff (e n : Plane) (g : ℝ → ℝ) (vbd verr : Plane → Plane) (q : Plane → ℝ) (z p : Plane) :
    Plane :=
  glueBump β ρ y z • (glueField y e n g vbd z - glueField y e n g vbd p) - (glueBump β ρ y z - glueBump β ρ y p) • verr p -
    (glueRot β ρ y q z - glueRot β ρ y q p)

variable {β ρ y}

theorem contDiff_glueBump (h : BumpSpec β) : ContDiff ℝ ∞ (glueBump β ρ y) :=
  (contDiff_theta h ρ).comp (contDiff_id.sub contDiff_const)

theorem glueBump_eq_zero (h : BumpSpec β) (hρ : 0 < ρ) {x : Plane} (hx : 5 / 2 * ρ ≤ ‖x - y‖) :
    glueBump β ρ y x = 0 :=
  theta_eq_zero h hρ hx

theorem glueBump_nonneg (h : BumpSpec β) (x : Plane) : 0 ≤ glueBump β ρ y x := theta_nonneg h ρ _
theorem glueBump_le_one (h : BumpSpec β) (x : Plane) : glueBump β ρ y x ≤ 1 := theta_le_one h ρ _

theorem fderiv_glueBump_bound (h : BumpSpec β) (hρ : 0 < ρ) (x : Plane) :
    ‖fderiv ℝ (glueBump β ρ y) x‖ ≤ 3 / ρ := by
  have : glueBump β ρ y = fun x => theta β ρ (x - y) := rfl
  rw [this, fderiv_comp_sub]
  exact norm_fderiv_theta_le h hρ _

theorem fderiv_fderiv_glueBump_bound (h : BumpSpec β) (hρ : 0 < ρ) (x : Plane) :
    ‖fderiv ℝ (fderiv ℝ (glueBump β ρ y)) x‖ ≤ 20 / ρ ^ 2 := by
  have : glueBump β ρ y = fun x => theta β ρ (x - y) := rfl
  have h2 : fderiv ℝ (glueBump β ρ y) = fun x => fderiv ℝ (theta β ρ) (x - y) := by
    ext1 x; rw [this, fderiv_comp_sub]
  rw [h2, fderiv_comp_sub]
  exact norm_fderiv_fderiv_theta_le h hρ _


theorem fderiv_glueBump_eq_zero (h : BumpSpec β) (hρ : 0 < ρ) {x : Plane} (hx : 5 / 2 * ρ < ‖x - y‖) :
    fderiv ℝ (glueBump β ρ y) x = 0 := by
  have hopen : IsOpen {x : Plane | 5 / 2 * ρ < ‖x - y‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have : glueBump β ρ y =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with z hz using glueBump_eq_zero h hρ (le_of_lt hz)
  rw [this.fderiv_eq]; simp

theorem glueRot_eventuallyEq_zero (h : BumpSpec β) (hρ : 0 < ρ) (q : Plane → ℝ) {x : Plane}
    (hx : 5 / 2 * ρ < ‖x - y‖) : glueRot β ρ y q =ᶠ[𝓝 x] fun _ => (0 : Plane) := by
  have hopen : IsOpen {x : Plane | 5 / 2 * ρ < ‖x - y‖} :=
    isOpen_lt continuous_const (by fun_prop)
  filter_upwards [hopen.mem_nhds hx] with z hz
  simp [glueRot, fderiv_glueBump_eq_zero h hρ hz, perpv_zero]

theorem hasFDerivAt_glueRot (h : BumpSpec β) {q : Plane → ℝ} {x : Plane} (hq : DifferentiableAt ℝ q x) :
    HasFDerivAt (glueRot β ρ y q)
      (q x • (perpL.comp (fderiv ℝ (fderiv ℝ (glueBump β ρ y)) x)) +
        (fderiv ℝ q x).smulRight (perpv (fderiv ℝ (glueBump β ρ y) x))) x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ (glueBump β ρ y)) x :=
    (((contDiff_glueBump h).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero) x
  have h1 : HasFDerivAt (fun x => perpL (fderiv ℝ (glueBump β ρ y) x))
      (perpL.comp (fderiv ℝ (fderiv ℝ (glueBump β ρ y)) x)) x :=
    perpL.hasFDerivAt.comp x hD.hasFDerivAt
  exact hq.hasFDerivAt.smul h1

theorem norm_perpL_comp_le (D : Plane →L[ℝ] (Plane →L[ℝ] ℝ)) : ‖perpL.comp D‖ ≤ ‖D‖ := by
  refine (perpL.comp D).opNorm_le_bound (norm_nonneg D) fun u => ?_
  simp only [ContinuousLinearMap.comp_apply, perpL_apply, norm_perpv]
  exact D.le_opNorm u

/-- `|q| ≤ 6ρ L` on `B_{3ρ}(y)`, from the Poincaré inequality, when `|∇q| ≤ L`. -/
theorem glue_abs_q_le {q : Plane → ℝ} {L : ℝ} (hρ : 0 < ρ)
    (hq : ContDiffOn ℝ ∞ q (Metric.ball y (5 * ρ)))
    (hmean : ∫ x in Metric.ball y (3 * ρ), q x = 0)
    (hL : ∀ x ∈ Metric.ball y (5 * ρ), ‖fderiv ℝ q x‖ ≤ L) :
    ∀ x ∈ Metric.ball y (3 * ρ), |q x| ≤ 6 * ρ * L := by
  have := poincare_ball_sup (q := q) (U := Metric.ball y (5 * ρ)) (y := y) (R := 3 * ρ)
    (by linarith) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by linarith)) (hq.of_le (by simp)) hmean
    (fun x hx => hL x (Metric.ball_subset_ball (by linarith) hx))
  intro x hx
  have := this x hx
  linarith

theorem norm_fderiv_glueRot_le (h : BumpSpec β) (hρ : 0 < ρ) {q : Plane → ℝ} {L : ℝ}
    (hq : ContDiffOn ℝ ∞ q (Metric.ball y (5 * ρ)))
    (hmean : ∫ x in Metric.ball y (3 * ρ), q x = 0)
    (hL : ∀ x ∈ Metric.ball y (5 * ρ), ‖fderiv ℝ q x‖ ≤ L) {x : Plane}
    (hx : x ∈ Metric.ball y (5 * ρ)) : ‖fderiv ℝ (glueRot β ρ y q) x‖ ≤ 123 * L / ρ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x hx)
  have hqd : DifferentiableAt ℝ q x :=
    ((hq.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hx))
  by_cases h3 : 3 * ρ ≤ ‖x - y‖
  · rw [(glueRot_eventuallyEq_zero h hρ q (by linarith)).fderiv_eq]
    simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]
    positivity
  · push Not at h3
    have hxB : x ∈ Metric.ball y (3 * ρ) := by rwa [Metric.mem_ball, dist_eq_norm]
    have hqx := glue_abs_q_le hρ hq hmean hL x hxB
    rw [(hasFDerivAt_glueRot h hqd).fderiv]
    have b1 : ‖q x • (perpL.comp (fderiv ℝ (fderiv ℝ (glueBump β ρ y)) x))‖ ≤ 6 * ρ * L * (20 / ρ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |q x| * ‖perpL.comp (fderiv ℝ (fderiv ℝ (glueBump β ρ y)) x)‖
          ≤ (6 * ρ * L) * (20 / ρ ^ 2) :=
            mul_le_mul hqx ((norm_perpL_comp_le _).trans (fderiv_fderiv_glueBump_bound h hρ x))
              (norm_nonneg _) (by positivity)
        _ = _ := rfl
    have b2 : ‖(fderiv ℝ q x).smulRight (perpv (fderiv ℝ (glueBump β ρ y) x))‖ ≤ L * (3 / ρ) := by
      refine (ContinuousLinearMap.norm_smulRight_apply _ _).trans_le ?_
      rw [norm_perpv]
      exact mul_le_mul (hL x hx) (fderiv_glueBump_bound h hρ x) (norm_nonneg _) hL0
    calc _ ≤ ‖q x • (perpL.comp (fderiv ℝ (fderiv ℝ (glueBump β ρ y)) x))‖ +
          ‖(fderiv ℝ q x).smulRight (perpv (fderiv ℝ (glueBump β ρ y) x))‖ := norm_add_le _ _
      _ ≤ 6 * ρ * L * (20 / ρ ^ 2) + L * (3 / ρ) := add_le_add b1 b2
      _ = 123 * L / ρ := by field_simp; ring

theorem norm_glueRot_sub_le (h : BumpSpec β) (hρ : 0 < ρ) {q : Plane → ℝ} {L : ℝ}
    (hq : ContDiffOn ℝ ∞ q (Metric.ball y (5 * ρ)))
    (hmean : ∫ x in Metric.ball y (3 * ρ), q x = 0)
    (hL : ∀ x ∈ Metric.ball y (5 * ρ), ‖fderiv ℝ q x‖ ≤ L) {z p : Plane}
    (hz : z ∈ Metric.ball y (5 * ρ)) (hp : p ∈ Metric.ball y (5 * ρ)) :
    ‖glueRot β ρ y q z - glueRot β ρ y q p‖ ≤ 123 * L / ρ * ‖z - p‖ := by
  refine (convex_ball y (5 * ρ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := glueRot β ρ y q) (f' := fun x => fderiv ℝ (glueRot β ρ y q) x) (s := Metric.ball y (5 * ρ))
    (fun x hx => ?_) (fun x hx => norm_fderiv_glueRot_le h hρ hq hmean hL hx) hp hz |>.trans_eq
    (by rw [norm_sub_rev])
  have hqd : DifferentiableAt ℝ q x :=
    ((hq.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hx))
  exact (hasFDerivAt_glueRot h hqd).differentiableAt.hasFDerivAt.hasFDerivWithinAt

theorem glueDiff_eq_zero (h : BumpSpec β) (hρ : 0 < ρ) (e n : Plane) (g : ℝ → ℝ)
    (vbd verr : Plane → Plane) (q : Plane → ℝ) {z p : Plane} (hz : 4 * ρ ≤ ‖z - y‖)
    (hzp : ‖z - p‖ ≤ ρ) : glueDiff β ρ y e n g vbd verr q z p = 0 := by
  have hp : 3 * ρ ≤ ‖p - y‖ := by
    have : ‖z - y‖ ≤ ‖z - p‖ + ‖p - y‖ := by
      calc ‖z - y‖ = ‖(z - p) + (p - y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have h1 : glueBump β ρ y z = 0 := glueBump_eq_zero h hρ (by linarith)
  have h2 : glueBump β ρ y p = 0 := glueBump_eq_zero h hρ (by linarith)
  have h3 : glueRot β ρ y q z = 0 := (glueRot_eventuallyEq_zero h hρ q (by linarith)).eq_of_nhds
  have h4 : glueRot β ρ y q p = 0 := (glueRot_eventuallyEq_zero h hρ q (by linarith)).eq_of_nhds
  simp [glueDiff, h1, h2, h3, h4]

/-- The shifted function `t ↦ g (t - ⟨y, n⟩)`, so that `glueShift ⟨x, n⟩ = g ⟨x - y, n⟩`. -/
def glueShift (y n : Plane) (g : ℝ → ℝ) (t : ℝ) : ℝ := g (t - inner ℝ y n)

theorem glueShift_apply (y n x : Plane) (g : ℝ → ℝ) : glueShift y n g (inner ℝ x n) = g (inner ℝ (x - y) n) := by
  simp [glueShift, inner_sub_left]

/-- The shear term `A`: `θ(z) ∫ ϖ(s, d(z + s n)) |g'| ds` over the slice through `z`. -/
def glueShear (β : ℝ → ℝ) (ρ : ℝ) (y n : Plane) (g : ℝ → ℝ) (d : Plane → ℝ) (z : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (glueBump β ρ y z) *
    ∫⁻ s, glueShearKernel d {x | x ∈ Metric.ball y (4 * ρ) ∧ 0 < d x} n (glueShift y n g) (z + s • n) s

/-- The local bound on the deformation term at `z`. -/
theorem glueDiff_bound (h : BumpSpec β) (hρ : 0 < ρ) {v : Plane → Plane} {e n : Plane} {g : ℝ → ℝ}
    {vbd verr : Plane → Plane} {q : Plane → ℝ} {Bd L : ℝ}
    (hl : GlueLocalData ρ y v e n g vbd verr q Bd L) {S : Set Plane} {z p : Plane}
    (hr : 0 < dist z p) (hrρ : dist z p ≤ ρ) (hd : dist z p = Metric.infDist z S)
    (hz : ‖z - y‖ < 4 * ρ) :
    ENNReal.ofReal (inner ℝ (p - z) (glueDiff β ρ y e n g vbd verr q z p) / dist z p ^ 2) ≤
      glueShear β ρ y n g (fun x => Metric.infDist x S) z + ENNReal.ofReal (glueBump β ρ y z * Bd) +
        ENNReal.ofReal (126 * L / ρ) := by
  set r := dist z p with hrdef
  have hzp : ‖z - p‖ = r := by rw [hrdef, dist_eq_norm]
  have hpz : ‖p - z‖ = r := by rw [← hzp, norm_sub_rev]
  have hyB : y ∈ Metric.ball y (5 * ρ) := Metric.mem_ball_self (by linarith)
  have hBd0 : 0 ≤ Bd := (gradientSize_nonneg _).trans (hl.hBd y hyB)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hl.hL y hyB)
  have hzB : z ∈ Metric.ball y (5 * ρ) := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hpB : p ∈ Metric.ball y (5 * ρ) := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖p - y‖ = ‖(p - z) + (z - y)‖ := by congr 1; abel
      _ ≤ ‖p - z‖ + ‖z - y‖ := norm_add_le _ _
      _ < 5 * ρ := by rw [hpz]; linarith
  have hr2 : 0 < r ^ 2 := by positivity
  -- the three real terms
  set gz := g (inner ℝ (z - y) n)
  set gp := g (inner ℝ (p - y) n)
  set a1 : ℝ := glueBump β ρ y z * ((gz - gp) * inner ℝ (p - z) e) with ha1
  set a2 : ℝ := glueBump β ρ y z * inner ℝ (p - z) (vbd z - vbd p) with ha2
  set a3 : ℝ := -((glueBump β ρ y z - glueBump β ρ y p) * inner ℝ (p - z) (verr p)) -
    inner ℝ (p - z) (glueRot β ρ y q z - glueRot β ρ y q p) with ha3
  have hsplit : inner ℝ (p - z) (glueDiff β ρ y e n g vbd verr q z p) = a1 + a2 + a3 := by
    simp only [glueDiff, glueField, ha1, ha2, ha3, gz, gp, inner_sub_right, inner_add_right, inner_smul_right]
    ring
  have hreal : inner ℝ (p - z) (glueDiff β ρ y e n g vbd verr q z p) / r ^ 2 ≤
      |a1| / r ^ 2 + |a2| / r ^ 2 + |a3| / r ^ 2 := by
    rw [hsplit, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [le_abs_self a1, le_abs_self a2, le_abs_self a3])
      hr2.le
  have step1 : ENNReal.ofReal (inner ℝ (p - z) (glueDiff β ρ y e n g vbd verr q z p) / r ^ 2) ≤
      ENNReal.ofReal (|a1| / r ^ 2) + ENNReal.ofReal (|a2| / r ^ 2) +
        ENNReal.ofReal (|a3| / r ^ 2) := by
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  refine step1.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · -- shear
    by_cases hθ : glueBump β ρ y z = 0
    · have : a1 = 0 := by simp [ha1, hθ]
      simp [this, glueShear, hθ]
    · have hθpos : 0 < glueBump β ρ y z := lt_of_le_of_ne (glueBump_nonneg h z) (Ne.symm hθ)
      have hz25 : ‖z - y‖ < 5 / 2 * ρ := by
        by_contra hcon
        exact hθ (glueBump_eq_zero h hρ (not_lt.1 hcon))
      have hrS : 0 < Metric.infDist z S := hd ▸ hr
      set c := inner ℝ y n with hc
      have hI : IsOpen (Ioo (-(5 * ρ) + c) (5 * ρ + c)) := isOpen_Ioo
      have hgI : ContDiffOn ℝ 1 (glueShift y n g) (Ioo (-(5 * ρ) + c) (5 * ρ + c)) := by
        have : ContDiffOn ℝ 1 g (Ioo (-(5 * ρ)) (5 * ρ)) := hl.hg.of_le (by simp)
        refine this.comp (contDiff_id.sub contDiff_const).contDiffOn ?_
        intro t ht
        simp only [mem_Ioo] at ht ⊢
        constructor <;> linarith [ht.1, ht.2]
      have hWI : ∀ x ∈ Metric.ball y (5 * ρ), inner ℝ x n ∈ Ioo (-(5 * ρ) + c) (5 * ρ + c) := by
        intro x hx
        have h1 : |inner ℝ (x - y) n| ≤ ‖x - y‖ := by
          have := abs_real_inner_le_norm (x - y) n
          rwa [hl.hn, mul_one] at this
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have h2 := abs_le.1 (h1.trans hx.le)
        have h3 : inner ℝ (x - y) n = inner ℝ x n - c := by rw [inner_sub_left]
        constructor <;> nlinarith [abs_lt.1 (h1.trans_lt hx), h3]
      have hW : Metric.closedBall z (Metric.infDist z S) ⊆ Metric.ball y (5 * ρ) := by
        intro x hx
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := by congr 1; abel
          _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
          _ < 5 * ρ := by
              rw [← hd] at hx; linarith
      have hU : Metric.ball z (Metric.infDist z S) ⊆
          {x | x ∈ Metric.ball y (4 * ρ) ∧ 0 < Metric.infDist x S} := by
        intro x hx
        rw [Metric.mem_ball, dist_eq_norm] at hx
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := by congr 1; abel
            _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
            _ < 4 * ρ := by rw [← hd] at hx; linarith
        · have := Metric.infDist_le_infDist_add_dist (x := z) (y := x) (s := S)
          rw [dist_eq_norm, norm_sub_rev] at this
          linarith
      have key := slice_pointwise hrS hd hW hU hl.he hl.hn hl.hen hI hgI hWI
      have e1 : |a1| / r ^ 2 = glueBump β ρ y z *
          (|glueShift y n g (inner ℝ p n) - glueShift y n g (inner ℝ z n)| * |inner ℝ (p - z) e| /
            Metric.infDist z S ^ 2) := by
        rw [← hd, glueShift_apply, glueShift_apply, ha1, abs_mul, abs_mul, abs_of_pos hθpos, abs_sub_comm gp gz]
        ring
      rw [e1, ENNReal.ofReal_mul hθpos.le]
      unfold glueShear
      exact mul_le_mul_right (by simpa [glueSliceKernel_eq] using key) _
  · -- bounded part
    have hmv : ‖vbd z - vbd p‖ ≤ Bd * ‖z - p‖ := by
      refine (convex_ball y (5 * ρ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := vbd) (C := Bd) (fun x hx => ?_) (fun x hx => ?_) hpB hzB
      · exact (hl.hvbd.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
      · exact (norm_le_gradientSize _).trans (hl.hBd x hx)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hr2]
    have h1 : |inner ℝ (p - z) (vbd z - vbd p)| ≤ r * (Bd * r) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hpz]
      rw [hzp] at hmv
      exact mul_le_mul_of_nonneg_left hmv hr.le
    have h2 : |a2| = glueBump β ρ y z * |inner ℝ (p - z) (vbd z - vbd p)| := by
      rw [ha2, abs_mul, abs_of_nonneg (glueBump_nonneg h z)]
    rw [h2]
    calc glueBump β ρ y z * |inner ℝ (p - z) (vbd z - vbd p)| ≤ glueBump β ρ y z * (r * (Bd * r)) :=
          mul_le_mul_of_nonneg_left h1 (glueBump_nonneg h z)
      _ = glueBump β ρ y z * Bd * r ^ 2 := by ring
  · -- gluing
    have hLq : ∀ x ∈ Metric.ball y (5 * ρ), ‖fderiv ℝ q x‖ ≤ L := fun x hx => by
      rw [← norm_perpv, ← hl.hqv x hx]; exact hl.hL x hx
    have hθ : |glueBump β ρ y z - glueBump β ρ y p| ≤ 3 / ρ * r := by
      have := abs_theta_sub_le h hρ (z - y) (p - y)
      rw [show z - y - (p - y) = z - p by abel, hzp] at this
      exact this
    have hhh := norm_glueRot_sub_le h hρ hl.hq hl.hmean hLq hzB hpB
    rw [hzp] at hhh
    have i1 : |inner ℝ (p - z) (verr p)| ≤ r * L := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hpz]; exact mul_le_mul_of_nonneg_left (hl.hL p hpB) hr.le
    have i2 : |inner ℝ (p - z) (glueRot β ρ y q z - glueRot β ρ y q p)| ≤ r * (123 * L / ρ * r) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hpz]; exact mul_le_mul_of_nonneg_left hhh hr.le
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hr2]
    have hab : |a3| ≤ |glueBump β ρ y z - glueBump β ρ y p| * |inner ℝ (p - z) (verr p)| +
        |inner ℝ (p - z) (glueRot β ρ y q z - glueRot β ρ y q p)| := by
      rw [ha3]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_mul]
    have i3 : |glueBump β ρ y z - glueBump β ρ y p| * |inner ℝ (p - z) (verr p)| ≤ 3 / ρ * r * (r * L) :=
      mul_le_mul hθ i1 (abs_nonneg _) (by positivity)
    calc |a3| ≤ 3 / ρ * r * (r * L) + r * (123 * L / ρ * r) := hab.trans (add_le_add i3 i2)
      _ = 126 * L / ρ * r ^ 2 := by field_simp; ring

end Bressan.DoubleLog

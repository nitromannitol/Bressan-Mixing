import Bressan.DoubleLog.DecompFrame
import Bressan.DoubleLog.DecompRot
import Bressan.DoubleLog.DecompStep3
import Bressan.DoubleLog.DecompH

/-! # Proposition 8 of the paper (local decomposition) from Lemma 7 and Step 4

`localDecomposition_of` proves `LocalDecomposition` (Proposition 8) from `ShearSplit` (Step 4 of its
proof).  Steps 1 to 3 are done here and in `DecompFrame`, `DecompRot`, `DecompStep3`, `DecompH`.
-/

set_option linter.unnecessarySeqFocus false

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Bressan.DoubleLog

/-! ## Wirtinger derivatives of `a + i b` -/

theorem dbar_add_I_mul {a b : Plane → ℝ} {x : Plane} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    dbar (fun y => (a y : ℂ) + Complex.I * (b y : ℂ)) x =
      (((pd 0 a x - pd 1 b x) / 2 : ℝ) : ℂ) + Complex.I * (((pd 0 b x + pd 1 a x) / 2 : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun y => (a y : ℂ) + Complex.I * (b y : ℂ)) _ x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp x hb.hasFDerivAt).const_mul Complex.I)
  simp only [dbar, h.fderiv, pd, e₁, e₂]
  simp
  ring_nf
  simp [Complex.I_sq]
  ring

theorem dz_add_I_mul {a b : Plane → ℝ} {x : Plane} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    dz (fun y => (a y : ℂ) + Complex.I * (b y : ℂ)) x =
      (((pd 0 a x + pd 1 b x) / 2 : ℝ) : ℂ) + Complex.I * (((pd 0 b x - pd 1 a x) / 2 : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun y => (a y : ℂ) + Complex.I * (b y : ℂ)) _ x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp x hb.hasFDerivAt).const_mul Complex.I)
  simp only [dz, h.fderiv, pd, e₁, e₂]
  simp
  ring_nf
  simp [Complex.I_sq]
  ring

/-! ## Step 2: pointwise algebra -/

theorem norm_ofReal_add_I_mul (x y : ℝ) :
    ‖(x : ℂ) + Complex.I * (y : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  have : (x : ℂ) + Complex.I * (y : ℂ) = ⟨x, y⟩ := by apply Complex.ext <;> simp
  rw [this, Complex.norm_def, Complex.normSq_mk]
  congr 1; ring

theorem norm_Etil_le (ι θ e11 e12 e21 e22 : ℝ) (hι : ι ^ 2 = 1) (hθ : θ ^ 2 ≤ 1) :
    ‖(((ι * e21 + θ * e12) / 2 : ℝ) : ℂ) + Complex.I * (((ι * e22 - θ * e11) / 2 : ℝ) : ℂ)‖ +
      ‖(((ι * e21 - θ * e12) / 2 : ℝ) : ℂ) + Complex.I * (((-(ι * e22 + θ * e11)) / 2 : ℝ) : ℂ)‖ ≤
      Real.sqrt (e11 ^ 2 + e12 ^ 2 + e21 ^ 2 + e22 ^ 2) := by
  rw [norm_ofReal_add_I_mul, norm_ofReal_add_I_mul]
  set S := e11 ^ 2 + e12 ^ 2 + e21 ^ 2 + e22 ^ 2 with hS
  set a := Real.sqrt (((ι * e21 + θ * e12) / 2) ^ 2 + ((ι * e22 - θ * e11) / 2) ^ 2) with ha
  set b := Real.sqrt (((ι * e21 - θ * e12) / 2) ^ 2 + ((-(ι * e22 + θ * e11)) / 2) ^ 2) with hb
  have ha2 : a ^ 2 = ((ι * e21 + θ * e12) / 2) ^ 2 + ((ι * e22 - θ * e11) / 2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = ((ι * e21 - θ * e12) / 2) ^ 2 + ((-(ι * e22 + θ * e11)) / 2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := by positivity
  have hsum : a ^ 2 + b ^ 2 ≤ S / 2 := by
    rw [ha2, hb2]
    have : ((ι * e21 + θ * e12) / 2) ^ 2 + ((ι * e22 - θ * e11) / 2) ^ 2 +
        (((ι * e21 - θ * e12) / 2) ^ 2 + ((-(ι * e22 + θ * e11)) / 2) ^ 2) =
        (ι ^ 2 * (e21 ^ 2 + e22 ^ 2) + θ ^ 2 * (e11 ^ 2 + e12 ^ 2)) / 2 := by ring
    rw [this, hι, hS]
    nlinarith [sq_nonneg e11, sq_nonneg e12, sq_nonneg e21, sq_nonneg e22]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a - b), Real.sqrt_nonneg (((ι * e21 + θ * e12) / 2) ^ 2 + ((ι * e22 - θ * e11) / 2) ^ 2)]

/-! ## Step 1: the entries of the gradient in the frame -/

/-- `f(x) = max(⟨Dv(R x), U⟩, 0)`. -/
def Fx (v : Plane → Plane) (U : Plane →L[ℝ] Plane) (y₀ e n x : Plane) : ℝ :=
  max (frobInner (fderiv ℝ v (frameMap y₀ e n x)) U) 0

/-- `|E(x)|`, where `E = Dv(R x) - f U`. -/
def Nx (v : Plane → Plane) (U : Plane →L[ℝ] Plane) (y₀ e n x : Plane) : ℝ :=
  gradientSize (offPart U (fderiv ℝ v (frameMap y₀ e n x)))

/-- The entries `E_{ij} = ⟨b_i, E b_j⟩` of the matrix `E = offPart U Dv` in the frame `(e, n)`. -/
def Ent (v : Plane → Plane) (U : Plane →L[ℝ] Plane) (y₀ e n x : Plane) (i j : Fin 2) : ℝ :=
  inner ℝ (![e, n] i) (offPart U (fderiv ℝ v (frameMap y₀ e n x)) (![e, n] j))

theorem pd_entries {y₀ e n : Plane} (hF : OrthoPair e n) {U : Plane →L[ℝ] Plane}
    (hee : inner ℝ e (U e) = 0) (hnn : inner ℝ n (U n) = 0) {v : Plane → Plane}
    (hv : ContDiff ℝ ∞ v) (x : Plane) :
    pd 0 (compV v y₀ e n e) x = Ent v U y₀ e n x 0 0 ∧
    pd 1 (compV v y₀ e n e) x =
      inner ℝ e (U n) * Fx v U y₀ e n x + Ent v U y₀ e n x 0 1 ∧
    pd 0 (compV v y₀ e n n) x =
      inner ℝ n (U e) * Fx v U y₀ e n x + Ent v U y₀ e n x 1 0 ∧
    pd 1 (compV v y₀ e n n) x = Ent v U y₀ e n x 1 1 := by
  set A := fderiv ℝ v (frameMap y₀ e n x) with hA
  have hAE : ∀ u, A u = offPart U A u + Fx v U y₀ e n x • U u := by
    intro u
    simp [offPart, Fx, hA]
  rw [pd_zero_compV hF hv, pd_one_compV hF hv, pd_zero_compV hF hv, pd_one_compV hF hv, ← hA]
  simp only [Ent, hA.symm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAE e, inner_add_left, inner_smul_left, real_inner_comm e (U e), hee, real_inner_comm]
    simp
  · rw [hAE n, inner_add_left, inner_smul_left, real_inner_comm e (U n), real_inner_comm]
    simp [add_comm, mul_comm]
  · rw [hAE e, inner_add_left, inner_smul_left, real_inner_comm n (U e), real_inner_comm]
    simp [add_comm, mul_comm]
  · rw [hAE n, inner_add_left, inner_smul_left, real_inner_comm n (U n), hnn, real_inner_comm]
    simp

/-! ## Step 2: the function `ψ` -/

/-- `ψ = ι V₂ - i θ V₁`. -/
def psiF (ι θ : ℝ) (V₁ V₂ : Plane → ℝ) (x : Plane) : ℂ :=
  ((ι * V₂ x : ℝ) : ℂ) + Complex.I * ((-(θ * V₁ x) : ℝ) : ℂ)

/-- `Ẽ₁ = (ι E₂₁ + θ E₁₂)/2 + i (ι E₂₂ - θ E₁₁)/2`. -/
def Et1 (ι θ : ℝ) (v : Plane → Plane) (U : Plane →L[ℝ] Plane) (y₀ e n x : Plane) : ℂ :=
  (((ι * Ent v U y₀ e n x 1 0 + θ * Ent v U y₀ e n x 0 1) / 2 : ℝ) : ℂ) +
    Complex.I * (((ι * Ent v U y₀ e n x 1 1 - θ * Ent v U y₀ e n x 0 0) / 2 : ℝ) : ℂ)

/-- `Ẽ₂ = (ι E₂₁ - θ E₁₂)/2 - i (ι E₂₂ + θ E₁₁)/2`. -/
def Et2 (ι θ : ℝ) (v : Plane → Plane) (U : Plane →L[ℝ] Plane) (y₀ e n x : Plane) : ℂ :=
  (((ι * Ent v U y₀ e n x 1 0 - θ * Ent v U y₀ e n x 0 1) / 2 : ℝ) : ℂ) +
    Complex.I * (((-(ι * Ent v U y₀ e n x 1 1 + θ * Ent v U y₀ e n x 0 0)) / 2 : ℝ) : ℂ)

theorem pd_const_mul {f : Plane → ℝ} {x : Plane} (hf : DifferentiableAt ℝ f x) (c : ℝ) (i : Fin 2) :
    pd i (fun y => c * f y) x = c * pd i f x := by
  simp [pd, fderiv_const_mul hf]

theorem pd_neg' {f : Plane → ℝ} {x : Plane} (i : Fin 2) :
    pd i (fun y => -f y) x = - pd i f x := by
  simp [pd]

theorem dbar_psiF {V₁ V₂ : Plane → ℝ} (h₁ : ContDiff ℝ ∞ V₁) (h₂ : ContDiff ℝ ∞ V₂) (ι θ : ℝ)
    (x : Plane) :
    dbar (psiF ι θ V₁ V₂) x = (((ι * pd 0 V₂ x + θ * pd 1 V₁ x) / 2 : ℝ) : ℂ) +
      Complex.I * (((ι * pd 1 V₂ x - θ * pd 0 V₁ x) / 2 : ℝ) : ℂ) := by
  have d1 : DifferentiableAt ℝ V₁ x := (h₁.differentiable (by simp)) x
  have d2 : DifferentiableAt ℝ V₂ x := (h₂.differentiable (by simp)) x
  have e : psiF ι θ V₁ V₂ = fun y => ((ι * V₂ y : ℝ) : ℂ) + Complex.I * ((-(θ * V₁ y) : ℝ) : ℂ) :=
    rfl
  have hd : DifferentiableAt ℝ (fun y => -(θ * V₁ y)) x := (d1.const_mul θ).neg
  rw [e, dbar_add_I_mul (a := fun y => ι * V₂ y) (b := fun y => -(θ * V₁ y)) (d2.const_mul ι) hd]
  have p1 : pd 0 (fun y => -(θ * V₁ y)) x = -(θ * pd 0 V₁ x) := by
    rw [pd_neg', pd_const_mul d1]
  have p2 : pd 1 (fun y => -(θ * V₁ y)) x = -(θ * pd 1 V₁ x) := by
    rw [pd_neg', pd_const_mul d1]
  rw [p1, p2, pd_const_mul d2, pd_const_mul d2]
  congr 2 <;> ring_nf

theorem dz_psiF {V₁ V₂ : Plane → ℝ} (h₁ : ContDiff ℝ ∞ V₁) (h₂ : ContDiff ℝ ∞ V₂) (ι θ : ℝ)
    (x : Plane) :
    dz (psiF ι θ V₁ V₂) x = (((ι * pd 0 V₂ x - θ * pd 1 V₁ x) / 2 : ℝ) : ℂ) +
      Complex.I * (((-(θ * pd 0 V₁ x + ι * pd 1 V₂ x)) / 2 : ℝ) : ℂ) := by
  have d1 : DifferentiableAt ℝ V₁ x := (h₁.differentiable (by simp)) x
  have d2 : DifferentiableAt ℝ V₂ x := (h₂.differentiable (by simp)) x
  have e : psiF ι θ V₁ V₂ = fun y => ((ι * V₂ y : ℝ) : ℂ) + Complex.I * ((-(θ * V₁ y) : ℝ) : ℂ) :=
    rfl
  have hd : DifferentiableAt ℝ (fun y => -(θ * V₁ y)) x := (d1.const_mul θ).neg
  rw [e, dz_add_I_mul (a := fun y => ι * V₂ y) (b := fun y => -(θ * V₁ y)) (d2.const_mul ι) hd]
  have p1 : pd 0 (fun y => -(θ * V₁ y)) x = -(θ * pd 0 V₁ x) := by
    rw [pd_neg', pd_const_mul d1]
  have p2 : pd 1 (fun y => -(θ * V₁ y)) x = -(θ * pd 1 V₁ x) := by
    rw [pd_neg', pd_const_mul d1]
  rw [p1, p2, pd_const_mul d2, pd_const_mul d2]
  congr 2 <;> ring_nf

theorem sqrt_Ent_eq {y₀ e n : Plane} (hF : OrthoPair e n) (v : Plane → Plane)
    (U : Plane →L[ℝ] Plane) (x : Plane) :
    Real.sqrt (Ent v U y₀ e n x 0 0 ^ 2 + Ent v U y₀ e n x 0 1 ^ 2 + Ent v U y₀ e n x 1 0 ^ 2 +
      Ent v U y₀ e n x 1 1 ^ 2) = Nx v U y₀ e n x := by
  have h := gradientSize_sq_entries hF (offPart U (fderiv ℝ v (frameMap y₀ e n x)))
  have h0 := gradientSize_nonneg (offPart U (fderiv ℝ v (frameMap y₀ e n x)))
  simp only [Ent, Nx, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← h]
  exact Real.sqrt_sq h0

theorem step2_pointwise {y₀ e n : Plane} (hF : OrthoPair e n) {U : Plane →L[ℝ] Plane}
    (hee : inner ℝ e (U e) = 0) (hnn : inner ℝ n (U n) = 0) {v : Plane → Plane}
    (hv : ContDiff ℝ ∞ v) {ι θ : ℝ} (hι : ι ^ 2 = 1) (hθ : θ ^ 2 ≤ 1)
    (hθα : θ * inner ℝ e (U n) = ι * inner ℝ n (U e)) (x : Plane) :
    dbar (psiF ι θ (compV v y₀ e n e) (compV v y₀ e n n)) x =
      ((ι * inner ℝ n (U e) * Fx v U y₀ e n x : ℝ) : ℂ) + Et1 ι θ v U y₀ e n x ∧
    dz (psiF ι θ (compV v y₀ e n e) (compV v y₀ e n n)) x = Et2 ι θ v U y₀ e n x ∧
    ‖Et1 ι θ v U y₀ e n x‖ + ‖Et2 ι θ v U y₀ e n x‖ ≤ Nx v U y₀ e n x := by
  obtain ⟨h1, h2, h3, h4⟩ := pd_entries hF hee hnn hv (y₀ := y₀) x
  have c1 := contDiff_compV hv (y₀ := y₀) (e := e) (n := n) e
  have c2 := contDiff_compV hv (y₀ := y₀) (e := e) (n := n) n
  refine ⟨?_, ?_, ?_⟩
  · rw [dbar_psiF c1 c2, h1, h2, h3, h4, Et1]
    apply Complex.ext <;> simp <;> first | ring1 | linear_combination (Fx v U y₀ e n x / 2) * hθα
  · rw [dz_psiF c1 c2, h1, h2, h3, h4, Et2]
    apply Complex.ext <;> simp <;> first | ring1 | linear_combination (-(Fx v U y₀ e n x)) * hθα
  · rw [← sqrt_Ent_eq hF v U x]
    exact norm_Etil_le ι θ _ _ _ _ hι hθ

theorem dbar_ofReal_eq {f : Plane → ℝ} {x : Plane} (hf : DifferentiableAt ℝ f x) :
    dbar (fun y => (f y : ℂ)) x =
      ((pd 0 f x / 2 : ℝ) : ℂ) + Complex.I * ((pd 1 f x / 2 : ℝ) : ℂ) := by
  simp only [dbar, fderiv_ofReal_apply hf, pd, e₁, e₂]
  push_cast
  ring

theorem norm_dbar_V2_sub_le {y₀ e n : Plane} (hF : OrthoPair e n) {U : Plane →L[ℝ] Plane}
    (hee : inner ℝ e (U e) = 0) (hnn : inner ℝ n (U n) = 0) {v : Plane → Plane}
    (hv : ContDiff ℝ ∞ v) {ι : ℝ} (hι : ι ^ 2 = 1) (φ : ℝ) (x : Plane) :
    ‖dbar (fun y => (compV v y₀ e n n y : ℂ)) x - ((ι / 2 : ℝ) : ℂ) * (φ : ℂ)‖ ≤
      |ι * inner ℝ n (U e) * Fx v U y₀ e n x - φ| / 2 + Nx v U y₀ e n x / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := pd_entries hF hee hnn hv (y₀ := y₀) x
  have c2 := contDiff_compV hv (y₀ := y₀) (e := e) (n := n) n
  have d2 : DifferentiableAt ℝ (compV v y₀ e n n) x := (c2.differentiable (by simp)) x
  rw [dbar_ofReal_eq d2, h3, h4]
  set β := inner ℝ n (U e)
  set F := Fx v U y₀ e n x
  set e21 := Ent v U y₀ e n x 1 0
  set e22 := Ent v U y₀ e n x 1 1
  have hι1 : |ι| = 1 := by
    have : |ι| ^ 2 = 1 := by rw [sq_abs]; exact hι
    nlinarith [abs_nonneg ι]
  have hsplit : (((β * F + e21) / 2 : ℝ) : ℂ) + Complex.I * ((e22 / 2 : ℝ) : ℂ) -
      ((ι / 2 : ℝ) : ℂ) * (φ : ℂ) =
      ((ι * (ι * β * F - φ) / 2 : ℝ) : ℂ) +
        ((((e21 / 2 : ℝ) : ℂ)) + Complex.I * ((e22 / 2 : ℝ) : ℂ)) := by
    apply Complex.ext <;> simp <;> first | ring1 | linear_combination (-(β * F) / 2) * hι
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, hι1, one_mul]
    simp
  · have hN := sqrt_Ent_eq hF v U x (y₀ := y₀)
    have hN0 : 0 ≤ Nx v U y₀ e n x := by rw [← hN]; exact Real.sqrt_nonneg _
    have hN2 : Nx v U y₀ e n x ^ 2 = Ent v U y₀ e n x 0 0 ^ 2 + Ent v U y₀ e n x 0 1 ^ 2 +
        Ent v U y₀ e n x 1 0 ^ 2 + Ent v U y₀ e n x 1 1 ^ 2 := by
      rw [← hN]; exact Real.sq_sqrt (by positivity)
    rw [norm_ofReal_add_I_mul, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have : (Nx v U y₀ e n x / 2) ^ 2 = Nx v U y₀ e n x ^ 2 / 4 := by ring
    rw [this, hN2]
    nlinarith [sq_nonneg (Ent v U y₀ e n x 0 0), sq_nonneg (Ent v U y₀ e n x 0 1)]

theorem norm_fderiv_ofReal_add_I_mul_le {a b : Plane → ℝ} {x : Plane} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    ‖fderiv ℝ (fun y => (a y : ℂ) + Complex.I * (b y : ℂ)) x‖ ≤
      ‖fderiv ℝ a x‖ + ‖fderiv ℝ b x‖ := by
  have h : HasFDerivAt (fun y => (a y : ℂ) + Complex.I * (b y : ℂ)) _ x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp x hb.hasFDerivAt).const_mul Complex.I)
  rw [h.fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    simp
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
      Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.norm_eq_abs _).symm.le.trans ((fderiv ℝ b x).le_opNorm u)

theorem norm_fderiv_lin2_le {P Q : Plane → ℝ} {x : Plane} (hP : DifferentiableAt ℝ P x)
    (hQ : DifferentiableAt ℝ Q x) (c d : ℝ) :
    ‖fderiv ℝ (fun y => c * P y + d * Q y) x‖ ≤ |c| * ‖fderiv ℝ P x‖ + |d| * ‖fderiv ℝ Q x‖ := by
  have h : HasFDerivAt (fun y => c * P y + d * Q y) (c • fderiv ℝ P x + d • fderiv ℝ Q x) x :=
    (hP.hasFDerivAt.const_mul c).add (hQ.hasFDerivAt.const_mul d)
  rw [h.fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
  · rw [norm_smul, Real.norm_eq_abs]

theorem norm_fderiv_Et2_le {y₀ e n : Plane} (hF : OrthoPair e n) {U : Plane →L[ℝ] Plane}
    (hee : inner ℝ e (U e) = 0) (hnn : inner ℝ n (U n) = 0) {v : Plane → Plane}
    (hv : ContDiff ℝ ∞ v) {ι θ : ℝ} (hι : ι ^ 2 = 1) (hθ : θ ^ 2 ≤ 1)
    (hθα : θ * inner ℝ e (U n) = ι * inner ℝ n (U e)) {α₁ : ℝ} (x : Plane)
    (hα : ‖fderiv ℝ (fderiv ℝ v) (frameMap y₀ e n x)‖ ≤ α₁) :
    ‖fderiv ℝ (Et2 ι θ v U y₀ e n) x‖ ≤ 2 * α₁ := by
  have c1 := contDiff_compV hv (y₀ := y₀) (e := e) (n := n) e
  have c2 := contDiff_compV hv (y₀ := y₀) (e := e) (n := n) n
  have hι1 : |ι| ≤ 1 := by
    have : |ι| ^ 2 = 1 := by rw [sq_abs]; exact hι
    nlinarith [abs_nonneg ι]
  have hθ1 : |θ| ≤ 1 := by
    have : |θ| ^ 2 ≤ 1 := by rw [sq_abs]; exact hθ
    nlinarith [abs_nonneg θ]
  have hEt : Et2 ι θ v U y₀ e n = fun y =>
      ((((ι / 2) * pd 0 (compV v y₀ e n n) y + (-(θ / 2)) * pd 1 (compV v y₀ e n e) y : ℝ)) : ℂ) +
      Complex.I * ((((-(θ / 2)) * pd 0 (compV v y₀ e n e) y +
        (-(ι / 2)) * pd 1 (compV v y₀ e n n) y : ℝ)) : ℂ) := by
    funext y
    rw [← (step2_pointwise hF hee hnn hv hι hθ hθα y).2.1, dz_psiF c1 c2]
    congr 2 <;> ring_nf
  have dpd : ∀ (f : Plane → ℝ), ContDiff ℝ ∞ f → ∀ i, DifferentiableAt ℝ (pd i f) x :=
    fun f hf i => ((contDiff_pd_dec hf i).differentiable (by simp)) x
  have b1 := norm_fderiv_pd_compV_le hF hv (y₀ := y₀) (c := n) hF.2.1 0 x
  have b2 := norm_fderiv_pd_compV_le hF hv (y₀ := y₀) (c := e) hF.1 1 x
  have b3 := norm_fderiv_pd_compV_le hF hv (y₀ := y₀) (c := e) hF.1 0 x
  have b4 := norm_fderiv_pd_compV_le hF hv (y₀ := y₀) (c := n) hF.2.1 1 x
  rw [hEt]
  refine (norm_fderiv_ofReal_add_I_mul_le ((dpd _ c2 0).const_mul _ |>.add ((dpd _ c1 1).const_mul _))
    (((dpd _ c1 0).const_mul _).add ((dpd _ c2 1).const_mul _))).trans ?_
  refine (add_le_add (norm_fderiv_lin2_le (dpd _ c2 0) (dpd _ c1 1) _ _)
    (norm_fderiv_lin2_le (dpd _ c1 0) (dpd _ c2 1) _ _)).trans ?_
  have hα0 : 0 ≤ α₁ := (norm_nonneg (fderiv ℝ (fderiv ℝ v) (frameMap y₀ e n x))).trans hα
  have e1 : |ι / 2| ≤ 1 / 2 := by rw [abs_div]; simp; linarith
  have e2 : |-(θ / 2)| ≤ 1 / 2 := by rw [abs_neg, abs_div]; simp; linarith
  have e3 : |-(ι / 2)| ≤ 1 / 2 := by rw [abs_neg, abs_div]; simp; linarith
  have f1 := mul_le_mul e1 (b1.trans hα) (norm_nonneg _) (by norm_num)
  have f2 := mul_le_mul e2 (b2.trans hα) (norm_nonneg _) (by norm_num)
  have f3 := mul_le_mul e2 (b3.trans hα) (norm_nonneg _) (by norm_num)
  have f4 := mul_le_mul e3 (b4.trans hα) (norm_nonneg _) (by norm_num)
  linarith

/-! ## The scalars `ι`, `θ` -/

theorem exists_scalars {α β : ℝ} (hle : β ^ 2 ≤ α ^ 2) (hsum : α ^ 2 + β ^ 2 = 1) :
    ∃ ι θ : ℝ, ι ^ 2 = 1 ∧ θ ^ 2 ≤ 1 ∧ θ * α = ι * β ∧ 0 ≤ ι * β ∧ ι * β ≤ 1 := by
  have hα : α ≠ 0 := by
    rintro rfl
    nlinarith
  by_cases hβ : 0 ≤ β
  · refine ⟨1, β / α, by norm_num, ?_, by field_simp, by simpa using hβ, by nlinarith [sq_nonneg α]⟩
    rw [div_pow, div_le_one (by positivity)]; exact hle
  · push Not at hβ
    refine ⟨-1, -β / α, by norm_num, ?_, by field_simp, by nlinarith, by nlinarith [sq_nonneg α]⟩
    rw [div_pow, div_le_one (by positivity)]; nlinarith

/-! ## Regularity and bounds of `f` and `N` -/

section FN

variable {y₀ e n : Plane} {v : Plane → Plane} {U : Plane →L[ℝ] Plane}

theorem continuous_fderivR (hv : ContDiff ℝ ∞ v) :
    Continuous (fun x => fderiv ℝ v (frameMap y₀ e n x)) :=
  (hv.continuous_fderiv (by simp)).comp continuous_frameMap

theorem continuous_Fx (hv : ContDiff ℝ ∞ v) : Continuous (Fx v U y₀ e n) :=
  ((continuous_frobInner_left U).comp (continuous_fderivR hv)).max continuous_const

theorem continuous_Nx (hv : ContDiff ℝ ∞ v) : Continuous (Nx v U y₀ e n) := by
  have : Continuous (fun x => offPart U (fderiv ℝ v (frameMap y₀ e n x))) :=
    (continuous_fderivR hv).sub (((continuous_frobInner_left U).comp (continuous_fderivR hv)).max
      continuous_const |>.smul continuous_const)
  exact continuous_gradientSize_dec.comp this

theorem Fx_nonneg (x : Plane) : 0 ≤ Fx v U y₀ e n x := le_max_right _ _

theorem Fx_le (hU : gradientSize U = 1) (x : Plane) :
    Fx v U y₀ e n x ≤ gradientSize (fderiv ℝ v (frameMap y₀ e n x)) :=
  max_frobInner_le hU _

theorem Nx_nonneg (x : Plane) : 0 ≤ Nx v U y₀ e n x := gradientSize_nonneg _

theorem Nx_le (hU : gradientSize U = 1) (x : Plane) :
    Nx v U y₀ e n x ≤ gradientSize (fderiv ℝ v (frameMap y₀ e n x)) :=
  gradientSize_offPart_le hU _

theorem Nx_lipschitz (hF : OrthoPair e n) (hv : ContDiff ℝ ∞ v) (hU : gradientSize U = 1) {r α₁ : ℝ}
    (hα₁ : ∀ x ∈ Metric.ball y₀ (2 * r), ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ α₁) {x x' : Plane}
    (hx : x ∈ Metric.ball (0 : Plane) (2 * r)) (hx' : x' ∈ Metric.ball (0 : Plane) (2 * r)) :
    |Nx v U y₀ e n x - Nx v U y₀ e n x'| ≤ 3 * α₁ * ‖x - x'‖ := by
  have hxm : frameMap y₀ e n x ∈ Metric.ball y₀ (2 * r) := by
    have : x ∈ frameMap y₀ e n ⁻¹' Metric.ball y₀ (2 * r) := by
      rw [frameMap_preimage_ball hF]; exact hx
    exact this
  have hxm' : frameMap y₀ e n x' ∈ Metric.ball y₀ (2 * r) := by
    have : x' ∈ frameMap y₀ e n ⁻¹' Metric.ball y₀ (2 * r) := by
      rw [frameMap_preimage_ball hF]; exact hx'
    exact this
  have hd : ∀ z ∈ Metric.ball y₀ (2 * r), DifferentiableAt ℝ (fderiv ℝ v) z := fun z _ =>
    ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) z
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le hd hα₁ (convex_ball y₀ (2 * r)) hxm' hxm
  have h2 := abs_gradientSize_offPart_sub_le hU (fderiv ℝ v (frameMap y₀ e n x))
    (fderiv ℝ v (frameMap y₀ e n x'))
  have h3 := gradientSize_le_sqrt_two_mul_norm
    (fderiv ℝ v (frameMap y₀ e n x) - fderiv ℝ v (frameMap y₀ e n x'))
  have h4 : ‖frameMap y₀ e n x - frameMap y₀ e n x'‖ = ‖x - x'‖ := by
    rw [← dist_eq_norm, dist_frameMap hF, dist_eq_norm]
  have hα0 : 0 ≤ α₁ := (norm_nonneg (fderiv ℝ (fderiv ℝ v) (frameMap y₀ e n x))).trans (hα₁ _ hxm)
  have h5 : ‖fderiv ℝ v (frameMap y₀ e n x) - fderiv ℝ v (frameMap y₀ e n x')‖ ≤
      α₁ * ‖x - x'‖ := by
    rw [← h4]; exact h1
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  show |gradientSize _ - gradientSize _| ≤ _
  calc _ ≤ 2 * gradientSize (fderiv ℝ v (frameMap y₀ e n x) - fderiv ℝ v (frameMap y₀ e n x')) := h2
    _ ≤ 2 * (Real.sqrt 2 * (α₁ * ‖x - x'‖)) := by
        gcongr; exact h3.trans (by gcongr)
    _ ≤ 3 * α₁ * ‖x - x'‖ := by
        have : 0 ≤ α₁ * ‖x - x'‖ := by positivity
        nlinarith

end FN

/-! ## Step 2: Lemma 7 in the frame -/

section StepTwo

variable {y₀ e n : Plane} {v : Plane → Plane} {U : Plane →L[ℝ] Plane}

theorem integral_gradientSize_frame (hF : OrthoPair e n) {r m : ℝ}
    (hm : ∫ x in Metric.ball y₀ (2 * r), gradientSize (fderiv ℝ v x) ≤ m) :
    ∫ x in Metric.ball (0 : Plane) (2 * r), gradientSize (fderiv ℝ v (frameMap y₀ e n x)) ≤ m := by
  rw [setIntegral_ball_frameMap hF (fun y => gradientSize (fderiv ℝ v y)) (2 * r)]
  exact hm

theorem integral_Nx_frame (hF : OrthoPair e n) {r ν : ℝ}
    (hν : ∫ x in Metric.ball y₀ (2 * r), gradientSize (offPart U (fderiv ℝ v x)) ≤ ν) :
    ∫ x in Metric.ball (0 : Plane) (2 * r), Nx v U y₀ e n x ≤ ν := by
  have := setIntegral_ball_frameMap hF (fun y => gradientSize (offPart U (fderiv ℝ v y))) (2 * r)
    (y₀ := y₀)
  exact (le_of_eq this).trans hν

theorem rank_two_frame {r m : ℝ} (hr : 0 < r) (hF : OrthoPair e n)
    (hee : inner ℝ e (U e) = 0) (hnn : inner ℝ n (U n) = 0) (hv : ContDiff ℝ ∞ v)
    (hU : gradientSize U = 1) {ι θ : ℝ} (hι : ι ^ 2 = 1) (hθ : θ ^ 2 ≤ 1)
    (hθα : θ * inner ℝ e (U n) = ι * inner ℝ n (U e)) (hl0 : 0 ≤ ι * inner ℝ n (U e))
    (hl1 : ι * inner ℝ n (U e) ≤ 1)
    (hm : ∫ x in Metric.ball y₀ (2 * r), gradientSize (fderiv ℝ v x) ≤ m)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ x ∈ Metric.ball (0 : Plane) (3 / 2 * r), χ x = 1)
    (hχ0 : ∀ x ∉ Metric.ball (0 : Plane) (2 * r), χ x = 0) (hχd : ∀ x, ‖fderiv ℝ χ x‖ ≤ 3 / r) :
    ∃ φ : Plane → ℝ, ContDiffOn ℝ ∞ φ (Metric.ball 0 r) ∧
      (∀ x ∈ Metric.ball (0 : Plane) r, |φ x| ≤ 2 * m / r ^ 2) ∧
      (∀ x ∈ Metric.ball (0 : Plane) r, ‖fderiv ℝ φ x‖ ≤ 4 * m / r ^ 3) ∧
      (∀ x ∈ Metric.ball (0 : Plane) r, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ 16 * m / r ^ 4) ∧
      ∀ x ∈ Metric.ball (0 : Plane) r,
        ι * inner ℝ n (U e) * Fx v U y₀ e n x - φ x =
          (beurling (fun y => (χ y : ℂ) * Et2 ι θ v U y₀ e n y) x).re -
            (Et1 ι θ v U y₀ e n x).re := by
  set c1 := contDiff_compV hv (y₀ := y₀) (e := e) (n := n) e with hc1
  set c2 := contDiff_compV hv (y₀ := y₀) (e := e) (n := n) n with hc2
  set ψ := psiF ι θ (compV v y₀ e n e) (compV v y₀ e n n) with hψ
  have hψs : ContDiff ℝ ∞ ψ := by
    refine ContDiff.add (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul c2)) ?_
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul c1).neg)
  have hpt := step2_pointwise hF hee hnn hv hι hθ hθα (y₀ := y₀)
  set f : Plane → ℝ := fun x => ι * inner ℝ n (U e) * Fx v U y₀ e n x with hf
  have hfc : Continuous f := continuous_const.mul (continuous_Fx hv)
  have hE₁c : Continuous (fun x => dbar ψ x - (f x : ℂ)) :=
    (contDiff_dbar hψs).continuous.sub (Complex.continuous_ofReal.comp hfc)
  have hint1 : IntegrableOn (fun x => gradientSize (fderiv ℝ v (frameMap y₀ e n x)))
      (Metric.ball (0 : Plane) (2 * r)) :=
    integrableOn_ball_of_continuous_real (continuous_gradientSize_dec.comp (continuous_fderivR hv)) _ _
  have hmm := integral_gradientSize_frame hF hm
  have hfle : ∀ x, f x ≤ gradientSize (fderiv ℝ v (frameMap y₀ e n x)) := fun x =>
    calc f x ≤ 1 * Fx v U y₀ e n x :=
          mul_le_mul_of_nonneg_right hl1 (Fx_nonneg x)
      _ ≤ _ := by rw [one_mul]; exact Fx_le hU x
  have hmI : ∫ x in Metric.ball (0 : Plane) (2 * r), f x ≤ m :=
     (setIntegral_mono (integrableOn_ball_of_continuous_real hfc _ _) hint1 hfle).trans hmm
  have hνI : (∫ x in Metric.ball (0 : Plane) (2 * r), ‖dbar ψ x - (f x : ℂ)‖) +
      ∫ x in Metric.ball (0 : Plane) (2 * r), ‖dz ψ x‖ ≤ m := by
    have ia : IntegrableOn (fun x => ‖dbar ψ x - (f x : ℂ)‖) (Metric.ball (0 : Plane) (2 * r)) :=
      integrableOn_ball_of_continuous_real hE₁c.norm _ _
    have ib : IntegrableOn (fun x => ‖dz ψ x‖) (Metric.ball (0 : Plane) (2 * r)) :=
      integrableOn_ball_of_continuous_real (continuous_dz (hψs.of_le (by simp))).norm _ _
    have hle : ∀ x, ‖dbar ψ x - (f x : ℂ)‖ + ‖dz ψ x‖ ≤
        gradientSize (fderiv ℝ v (frameMap y₀ e n x)) := fun x => by
      have e1 : dz ψ x = Et2 ι θ v U y₀ e n x := (hpt x).2.1
      have e2 : dbar ψ x - (f x : ℂ) = Et1 ι θ v U y₀ e n x := by
        rw [(hpt x).1]; simp only [hf]; ring
      rw [e1, e2]
      exact (hpt x).2.2.trans (Nx_le hU x)
    rw [← integral_add ia ib]
    exact (setIntegral_mono (ia.add ib) hint1 hle).trans hmm

  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := rank_two (ψ := ψ) hψs hfc hE₁c (y₀ := 0) (r := r) (m := m)
    (ν := m) hr hχ hχ1 hχ0 hχd
    (fun x _ => mul_nonneg hl0 (Fx_nonneg x))
    (fun x _ => by simp) hmI hνI
  refine ⟨φ, h1, ?_, ?_, ?_, ?_⟩
  · intro x hx; have := h2 x hx; rwa [show m + m = 2 * m by ring] at this
  · intro x hx; have := h3 x hx; rwa [show 2 * (m + m) = 4 * m by ring] at this
  · intro x hx; have := h4 x hx; rwa [show 8 * (m + m) = 16 * m by ring] at this
  · intro x hx
    have := h5 x hx
    have e1 : (dz ψ) = Et2 ι θ v U y₀ e n := funext fun y => (hpt y).2.1
    have e2 : dbar ψ x - (f x : ℂ) = Et1 ι θ v U y₀ e n x := by
      rw [(hpt x).1]; simp only [hf]; ring
    rw [e1] at this
    rw [← e2]
    exact this

end StepTwo

/-! ## The `L¹` norm of `h` -/

theorem lintegral_h_le {r ν α₀ : ℝ} {h T : Plane → ℂ} {N : Plane → ℝ}
    (hTm : Measurable fun x => ‖T x‖ₑ) (hN : Continuous N) (hN0 : ∀ x, 0 ≤ N x)
    (hh0 : ∀ x ∉ Metric.ball (0 : Plane) (r / 2), h x = 0)
    (hh : ∀ x ∈ Metric.ball (0 : Plane) (r / 2), ‖h x‖ ≤ ‖T x‖ / 2 + N x)
    (hT : ∫⁻ x in Metric.ball (0 : Plane) (r / 2), ‖T x‖ₑ ≤
      ENNReal.ofReal (Real.sqrt Real.pi * (r / 2) * Real.sqrt (α₀ * ν)))
    (hν : ∫ x in Metric.ball (0 : Plane) (2 * r), N x ≤ ν) (hr : 0 < r) :
    ∫⁻ y, ‖h y‖ₑ ≤ ENNReal.ofReal (ν + r * Real.sqrt (α₀ * ν)) := by
  set B := Metric.ball (0 : Plane) (r / 2) with hB
  have hsupp : Function.support (fun y => ‖h y‖ₑ) ⊆ B := by
    intro y hy
    by_contra hyB
    exact hy (by simp [hh0 y hyB])
  rw [← setLIntegral_eq_of_support_subset hsupp]
  have h1 : ∀ x ∈ B, ‖h x‖ₑ ≤ ENNReal.ofReal (1 / 2) * ‖T x‖ₑ + ENNReal.ofReal (N x) := by
    intro x hx
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hh x hx)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (hN0 x), show ‖T x‖ / 2 = 1 / 2 * ‖T x‖ by ring,
      ENNReal.ofReal_mul (by norm_num), ofReal_norm]
  have hNint : IntegrableOn N (Metric.ball (0 : Plane) (2 * r)) :=
    integrableOn_ball_of_continuous_real hN _ _
  have h2 : ∫⁻ x in B, ENNReal.ofReal (N x) ≤ ENNReal.ofReal ν := by
    calc ∫⁻ x in B, ENNReal.ofReal (N x) ≤ ∫⁻ x in Metric.ball (0 : Plane) (2 * r),
          ENNReal.ofReal (N x) :=
          lintegral_mono_set (Metric.ball_subset_ball (by linarith))
      _ = ENNReal.ofReal (∫ x in Metric.ball (0 : Plane) (2 * r), N x) :=
          (ofReal_integral_eq_lintegral_ofReal hNint (Filter.Eventually.of_forall hN0)).symm
      _ ≤ ENNReal.ofReal ν := ENNReal.ofReal_le_ofReal hν
  calc ∫⁻ x in B, ‖h x‖ₑ ≤ ∫⁻ x in B, (ENNReal.ofReal (1 / 2) * ‖T x‖ₑ + ENNReal.ofReal (N x)) :=
        setLIntegral_mono' measurableSet_ball h1
    _ = ENNReal.ofReal (1 / 2) * (∫⁻ x in B, ‖T x‖ₑ) + ∫⁻ x in B, ENNReal.ofReal (N x) := by
        rw [lintegral_add_left (hTm.const_mul _), lintegral_const_mul _ hTm]
    _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.sqrt Real.pi * (r / 2) *
          Real.sqrt (α₀ * ν)) + ENNReal.ofReal ν := add_le_add (mul_le_mul_right hT _) h2
    _ ≤ ENNReal.ofReal (r * Real.sqrt (α₀ * ν)) + ENNReal.ofReal ν := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have hs : Real.sqrt Real.pi ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_le_four]
        have := Real.sqrt_nonneg (α₀ * ν)
        have hs0 := Real.sqrt_nonneg Real.pi
        nlinarith [mul_nonneg this hr.le, mul_nonneg (mul_nonneg this hr.le) hs0]
    _ = ENNReal.ofReal (ν + r * Real.sqrt (α₀ * ν)) := by
        have hν0 : 0 ≤ ν := (integral_nonneg fun x => hN0 x).trans hν
        rw [← ENNReal.ofReal_add (by positivity) hν0, add_comm]

theorem stepH_norm_le {y₀ e n : Plane} (hF : OrthoPair e n) {U : Plane →L[ℝ] Plane}
    (hee : inner ℝ e (U e) = 0) (hnn : inner ℝ n (U n) = 0) {v : Plane → Plane}
    (hv : ContDiff ℝ ∞ v) {ι θ : ℝ} (hι : ι ^ 2 = 1) (hθ : θ ^ 2 ≤ 1)
    (hθα : θ * inner ℝ e (U n) = ι * inner ℝ n (U e)) {ϑ φ : Plane → ℝ}
    (hϑ01 : ∀ x, 0 ≤ ϑ x ∧ ϑ x ≤ 1) {T : Plane → ℂ} {x : Plane}
    (hrel : ι * inner ℝ n (U e) * Fx v U y₀ e n x - φ x =
      (T x).re - (Et1 ι θ v U y₀ e n x).re) :
    ‖stepH ϑ (compV v y₀ e n n) φ ι x‖ ≤ ‖T x‖ / 2 + Nx v U y₀ e n x := by
  have h1 := norm_dbar_V2_sub_le hF hee hnn hv hι (φ x) x (y₀ := y₀)
  have h2 := (step2_pointwise hF hee hnn hv hι hθ hθα (y₀ := y₀) x).2.2
  have h3 : |ι * inner ℝ n (U e) * Fx v U y₀ e n x - φ x| ≤ ‖T x‖ + Nx v U y₀ e n x := by
    rw [hrel]
    calc |(T x).re - (Et1 ι θ v U y₀ e n x).re| ≤ |(T x).re| + |(Et1 ι θ v U y₀ e n x).re| :=
          abs_sub _ _
      _ ≤ ‖T x‖ + ‖Et1 ι θ v U y₀ e n x‖ :=
          add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
      _ ≤ _ := by linarith [norm_nonneg (Et2 ι θ v U y₀ e n x)]
  unfold stepH
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hϑ01 x).1]
  calc ϑ x * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hϑ01 x).2 (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; linarith

/-! ## Steps 1 to 3 -/

theorem contDiff_psiF {V₁ V₂ : Plane → ℝ} (h₁ : ContDiff ℝ ∞ V₁) (h₂ : ContDiff ℝ ∞ V₂)
    (ι θ : ℝ) : ContDiff ℝ ∞ (psiF ι θ V₁ V₂) := by
  refine ContDiff.add (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h₂)) ?_
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h₁).neg)

theorem steps_one_to_three {r : ℝ} {y₀ e n : Plane} {v : Plane → Plane} {U : Plane →L[ℝ] Plane}
    {m ν α₀ α₁ : ℝ} (hr : 0 < r) (hF : OrthoPair e n) (hee : inner ℝ e (U e) = 0)
    (hnn : inner ℝ n (U n) = 0) (hle : (inner ℝ n (U e)) ^ 2 ≤ (inner ℝ e (U n)) ^ 2)
    (hsum : (inner ℝ e (U n)) ^ 2 + (inner ℝ n (U e)) ^ 2 = 1) (hv : ContDiff ℝ ∞ v)
    (hU : gradientSize U = 1)
    (hm : ∫ x in Metric.ball y₀ (2 * r), gradientSize (fderiv ℝ v x) ≤ m)
    (hν : ∫ x in Metric.ball y₀ (2 * r), gradientSize (offPart U (fderiv ℝ v x)) ≤ ν)
    (hα₀ : ∀ x ∈ Metric.ball y₀ (2 * r), gradientSize (fderiv ℝ v x) ≤ α₀)
    (hα₁ : ∀ x ∈ Metric.ball y₀ (2 * r), ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ α₁) :
    ∃ (V₂bd : Plane → ℝ) (W h : Plane → ℂ) (B : ℝ), ContDiff ℝ ∞ V₂bd ∧ ContDiff ℝ ∞ W ∧
      Continuous h ∧ (∀ x, dbar W x = h x) ∧
      (∀ x ∈ Metric.ball (0 : Plane) (3 / 8 * r), compV v y₀ e n n x = V₂bd x + (W x).re) ∧
      (∀ x ∈ Metric.ball (0 : Plane) (r / 4), ‖fderiv ℝ V₂bd x‖ ≤ 900 * m / r ^ 2 ∧
        ‖fderiv ℝ (fderiv ℝ V₂bd) x‖ ≤ 15800 * m / r ^ 3) ∧
      0 ≤ B ∧ (∀ y, ‖h y‖ ≤ B) ∧ (∀ x ∈ Metric.ball (0 : Plane) (r / 4), ‖W x‖ ≤ 3 / 2 * r * B) ∧
      B ≤ 21 * (α₀ / r + α₁) ^ (2 / 3 : ℝ) * ν ^ (1 / 3 : ℝ) ∧
      ∫⁻ x in Metric.ball (0 : Plane) (r / 4), ‖W x‖ₑ ≤
        ENNReal.ofReal (3 / 2 * r) * ∫⁻ y, ‖h y‖ₑ ∧
      ∫⁻ y, ‖h y‖ₑ ≤ ENNReal.ofReal (ν + r * Real.sqrt (α₀ * ν)) := by
  obtain ⟨ι, θ, hι, hθ, hθα, hl0, hl1⟩ := exists_scalars hle hsum
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0, hχd⟩ := exists_cutoff_two (0 : Plane) hr
  obtain ⟨ϑ, hϑ, hϑ01, hϑ1, hϑ0, hϑd, hϑdd⟩ := exists_cutoff_half (0 : Plane) hr
  have hm0 : 0 ≤ m := (setIntegral_nonneg measurableSet_ball fun x _ => gradientSize_nonneg _).trans hm
  have hι1 : |ι| = 1 := by
    have : |ι| ^ 2 = 1 := by rw [sq_abs]; exact hι
    nlinarith [abs_nonneg ι]
  obtain ⟨φ, hφ, hφ0, hφ1, hφ2, hφrel⟩ := rank_two_frame hr hF hee hnn hv hU hι hθ hθα hl0 hl1 hm
    hχ hχ1 hχ0 hχd (y₀ := y₀)
  have c1 := contDiff_compV hv (y₀ := y₀) (e := e) (n := n) e
  have c2 := contDiff_compV hv (y₀ := y₀) (e := e) (n := n) n
  -- the bound of `∫ |DV₂|`
  have hVm : ∫ x in Metric.ball (0 : Plane) (r / 2), ‖fderiv ℝ (compV v y₀ e n n) x‖ ≤ m := by
    have hint : IntegrableOn (fun x => gradientSize (fderiv ℝ v (frameMap y₀ e n x)))
        (Metric.ball (0 : Plane) (2 * r)) :=
      integrableOn_ball_of_continuous_real (continuous_gradientSize_dec.comp (continuous_fderivR hv)) _ _
    calc ∫ x in Metric.ball (0 : Plane) (r / 2), ‖fderiv ℝ (compV v y₀ e n n) x‖
        ≤ ∫ x in Metric.ball (0 : Plane) (r / 2),
            gradientSize (fderiv ℝ v (frameMap y₀ e n x)) :=
          setIntegral_mono_on (integrableOn_ball_of_continuous_real
              ((c2.continuous_fderiv (by simp)).norm) _ _)
            (hint.mono_set (Metric.ball_subset_ball (by linarith))) measurableSet_ball
            fun x _ => norm_fderiv_compV_le hF hv hF.2.1 x
      _ ≤ ∫ x in Metric.ball (0 : Plane) (2 * r),
            gradientSize (fderiv ℝ v (frameMap y₀ e n x)) :=
          setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => gradientSize_nonneg _)
            (Filter.Eventually.of_forall (Metric.ball_subset_ball (by linarith)))
      _ ≤ m := integral_gradientSize_frame hF hm
  obtain ⟨hcont, V₂bd, W, hVbd, hW, hrep, hdbarW, hbd, hWsup, hWint⟩ :=
    step3 hr hm0 hϑ hϑ01 hϑ1 hϑ0 hϑd hϑdd c2 hVm hφ hφ0 hφ1 hφ2 hι1
  -- the data of `h_estimates`
  set T : Plane → ℂ := fun y => (χ y : ℂ) * Et2 ι θ v U y₀ e n y with hT
  have hψs := contDiff_psiF c1 c2 ι θ
  have hE₂ : ContDiff ℝ ∞ (Et2 ι θ v U y₀ e n) := by
    have : Et2 ι θ v U y₀ e n = dz (psiF ι θ (compV v y₀ e n e) (compV v y₀ e n n)) :=
      funext fun y => ((step2_pointwise hF hee hnn hv hι hθ hθα (y₀ := y₀) y).2.1).symm
    rw [this]; exact contDiff_dz hψs
  have hballsub : ∀ x ∈ Metric.ball (0 : Plane) (2 * r),
      frameMap y₀ e n x ∈ Metric.ball y₀ (2 * r) := fun x hx => by
    have : x ∈ frameMap y₀ e n ⁻¹' Metric.ball y₀ (2 * r) := by
      rw [frameMap_preimage_ball hF]; exact hx
    exact this
  have hα₁0 : 0 ≤ α₁ := by
    have := hα₁ y₀ (Metric.mem_ball_self (by linarith))
    exact (norm_nonneg (fderiv ℝ (fderiv ℝ v) y₀)).trans this
  have hα₀0 : 0 ≤ α₀ :=
    (gradientSize_nonneg _).trans (hα₀ y₀ (Metric.mem_ball_self (by linarith)))
  have hν' := integral_Nx_frame hF hν
  have hν0 : 0 ≤ ν := (setIntegral_nonneg measurableSet_ball fun x _ => Nx_nonneg x).trans hν'
  obtain ⟨hT1, hT2, hT3⟩ := h_estimates hr hχ hχ01 hχ1 hχ0 hχd hE₂ (continuous_Nx hv)
    (fun x => Nx_nonneg x) (α₀ := α₀) (L := 3 * α₁) hν'
    (fun x hx => (Nx_le hU x).trans (hα₀ _ (hballsub x hx)))
    (fun x hx x' hx' => Nx_lipschitz hF hv hU hα₁ hx hx')
    (fun x _ => by
      have h := (step2_pointwise hF hee hnn hv hι hθ hθα (y₀ := y₀) x).2.2
      linarith [norm_nonneg (Et1 ι θ v U y₀ e n x)])
    (fun x hx => by
      have := norm_fderiv_Et2_le hF hee hnn hv hι hθ hθα x (hα₁ _ (hballsub x hx))
      linarith)
  have hhpt : ∀ x ∈ Metric.ball (0 : Plane) (r / 2),
      ‖stepH ϑ (compV v y₀ e n n) φ ι x‖ ≤ ‖beurling T x‖ / 2 + Nx v U y₀ e n x := by
    intro x hx
    refine stepH_norm_le hF hee hnn hv hι hθ hθα hϑ01 ?_
    exact hφrel x (Metric.ball_subset_ball (by linarith) hx)
  have hh0 : ∀ x ∉ Metric.ball (0 : Plane) (r / 2), stepH ϑ (compV v y₀ e n n) φ ι x = 0 := by
    intro x hx
    simp [stepH, hϑ0 x hx]
  set γ := 3 * α₀ / r + 3 * α₁ with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hγ' : γ ^ (2 / 3 : ℝ) ≤ 3 * (α₀ / r + α₁) ^ (2 / 3 : ℝ) := by
    have : γ = 3 * (α₀ / r + α₁) := by rw [hγ]; ring
    rw [this, Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
    calc (3 : ℝ) ^ (2 / 3 : ℝ) ≤ 3 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 3 := Real.rpow_one 3
  set B := 21 * (α₀ / r + α₁) ^ (2 / 3 : ℝ) * ν ^ (1 / 3 : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hsup : ∀ y, ‖stepH ϑ (compV v y₀ e n n) φ ι y‖ ≤ B := by
    intro y
    by_cases hy : y ∈ Metric.ball (0 : Plane) (r / 2)
    · refine (hhpt y hy).trans ?_
      have h1 := hT2 y
      have h2 := hT3 y hy
      have hν3 : 0 ≤ ν ^ (1 / 3 : ℝ) := by positivity
      have h3 : γ ^ (2 / 3 : ℝ) * ν ^ (1 / 3 : ℝ) ≤
          3 * (α₀ / r + α₁) ^ (2 / 3 : ℝ) * ν ^ (1 / 3 : ℝ) := by gcongr
      rw [hB]
      have : 3 * α₀ / r + 3 * α₁ = γ := rfl
      nlinarith
    · rw [hh0 y hy]; simpa using hB0
  refine ⟨V₂bd, W, stepH ϑ (compV v y₀ e n n) φ ι, B, hVbd, hW, hcont, hdbarW, hrep, hbd, hB0, hsup,
    fun x hx => hWsup B hsup x hx, le_rfl, hWint, ?_⟩
  have hTs : ContDiff ℝ 2 T := by
    refine (Complex.ofRealCLM.contDiff.comp hχ).mul hE₂ |>.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hTc : HasCompactSupport T := hasCompactSupport_of_notMem_ball (ρ := 2 * r) fun y hy => by
    simp [hT, hχ0 y hy]
  refine lintegral_h_le (continuous_beurling hTs hTc).measurable.enorm (continuous_Nx hv)
    (fun x => Nx_nonneg x) hh0 hhpt hT1 hν' hr

/-! ## Partial derivatives -/

theorem abs_pd_le (f : Plane → ℝ) (i : Fin 2) (x : Plane) : |pd i f x| ≤ ‖fderiv ℝ f x‖ := by
  have := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
  simpa [pd] using this

theorem abs_pd_pd_le {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 2) (x : Plane) :
    |pd i (pd j f) x| ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have h : fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ))) x
      (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h1 : pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) := h
  rw [h1]
  calc _ ≤ ‖fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ))‖ := (Real.norm_eq_abs _).symm.le
    _ ≤ ‖fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))‖ *
        ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) *
        ‖EuclideanSpace.single j (1 : ℝ)‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by simp

theorem isOpen_openSquare (a : ℝ) : IsOpen (openSquare a) := by
  have h0 : Continuous fun x : Plane => |x 0| := (EuclideanSpace.proj (0 : Fin 2)).continuous.abs
  have h1 : Continuous fun x : Plane => |x 1| := (EuclideanSpace.proj (1 : Fin 2)).continuous.abs
  exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)

theorem pd_congr {f g : Plane → ℝ} {x : Plane} (h : f =ᶠ[nhds x] g) (i : Fin 2) :
    pd i f x = pd i g x := by
  simp [pd, h.fderiv_eq]

theorem pd_zero_comp_coord {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : Plane) :
    pd 0 (fun y : Plane => g (y 1)) x = 0 := by
  have hd : DifferentiableAt ℝ g (x 1) := (hg.differentiable (by simp)) _
  have hp : HasFDerivAt (fun y : Plane => y 1) (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt
  have := hd.hasFDerivAt.comp x hp
  have e : (fun y : Plane => g (y 1)) = g ∘ fun y => y 1 := rfl
  simp only [pd, e, this.fderiv]
  simp

theorem pd_add' {f g : Plane → ℝ} {x : Plane} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 2) : pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  have h := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  unfold pd
  rw [show (fun y => f y + g y) = f + g from rfl, h]
  simp

/-! ## Proposition 8 -/

/-- Proposition 8 of the paper (on the disk `B_{r/8}(y₀)`) from Step 4 (`ShearSplit`). -/
theorem localDecomposition_of (hs : ShearSplit) : LocalDecomposition := by
  intro r y₀ v U m ν α₀ α₁ hr hv hdiv htr hU hm hν hα₀ hα₁
  obtain ⟨e, n, hF, hee, hnn, hle, hsum⟩ := exists_frame htr hU
  obtain ⟨V₂bd, W, h, B, hVbd, hW, hhc, hdbarW, hrep, hbd, hB0, hsup, hWsup, hBle, hWint, hhint⟩ :=
    steps_one_to_three hr hF hee hnn hle hsum hv hU hm hν hα₀ hα₁
  have hm0 : 0 ≤ m :=
    (setIntegral_nonneg measurableSet_ball fun x _ => gradientSize_nonneg _).trans hm
  have c1 := contDiff_compV hv (y₀ := y₀) (e := e) (n := n) e
  have c2 := contDiff_compV hv (y₀ := y₀) (e := e) (n := n) n
  have hsq4 : openSquare (r / 8) ⊆ Metric.ball (0 : Plane) (r / 4) := by
    have := openSquare_subset_ball (r / 8)
    rwa [show 2 * (r / 8) = r / 4 by ring] at this
  have hsq38 : openSquare (r / 8) ⊆ Metric.ball (0 : Plane) (3 / 8 * r) :=
    hsq4.trans (Metric.ball_subset_ball (by linarith))
  have hsq2 : openSquare (r / 8) ⊆ Metric.ball (0 : Plane) (2 * r) :=
    hsq4.trans (Metric.ball_subset_ball (by linarith))
  have hdivV : ∀ x ∈ openSquare (r / 8),
      pd 0 (compV v y₀ e n e) x + pd 1 (compV v y₀ e n n) x = 0 := fun x _ => by
    rw [← divergence_eq_compV hF hv]; exact hdiv _
  obtain ⟨g, V₁bd, V₁err, hg, hV1bd, hV1err, hdec, hdivbd, hpd1, hgint, hL1, hLinf⟩ :=
    hs (r / 8) (15800 * m / r ^ 3) (3 / 2 * r * B) B (compV v y₀ e n e) (compV v y₀ e n n) V₂bd W h
      (by positivity) c1 c2 hVbd hW hhc hdivV (fun x hx => hrep x (hsq38 hx))
      (fun x _ => hdbarW x)
      (fun x hx => (abs_pd_pd_le hVbd 1 1 x).trans (hbd x (hsq4 hx)).2)
      (fun x hx => hWsup x (hsq4 hx)) (fun x _ => hsup x)
  have hWre : ContDiff ℝ ∞ (fun x => (W x).re) := Complex.reCLM.contDiff.comp hW
  have hmem : ∀ x ∈ Metric.ball y₀ (r / 8), frameCoord y₀ e n x ∈ openSquare (r / 8) :=
    fun x hx => frameCoord_mem_openSquare hF hx
  refine ⟨e, n, g, compField y₀ e n V₁bd V₂bd, compField y₀ e n V₁err (fun x => (W x).re),
    hF.1, hF.2.1, hF.2.2, hg.contDiffOn, (contDiff_compField hV1bd hVbd).contDiffOn,
    (contDiff_compField hV1err hWre).contDiffOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the decomposition
    intro x hx
    have hs1 := hdec _ (hmem x hx)
    have hs2 := hrep _ (hsq38 (hmem x hx))
    have key := eq_inner_smul_add hF (v x)
    rw [← compV_frameCoord hF v e x, ← compV_frameCoord hF v n x, hs1, hs2] at key
    rw [← frameCoord_apply_one (y₀ := y₀) (e := e), key]
    simp only [compField]
    module
  · -- the shear
    have e1 : ∫⁻ x in Metric.ball y₀ (r / 8), ENNReal.ofReal |deriv g (inner ℝ (x - y₀) n)| =
        ∫⁻ z in Metric.ball (0 : Plane) (r / 8), ENNReal.ofReal |deriv g (z 1)| := by
      have := setLIntegral_ball_frameCoord hF (fun z => ENNReal.ofReal |deriv g (z 1)|) (r / 8)
        (y₀ := y₀)
      simpa [frameCoord_apply_one] using this
    have hint : IntegrableOn (fun x => gradientSize (fderiv ℝ v (frameMap y₀ e n x)))
        (Metric.ball (0 : Plane) (2 * r)) :=
      integrableOn_ball_of_continuous_real (continuous_gradientSize_dec.comp (continuous_fderivR hv)) _ _
    have e2 : ∫⁻ x in openSquare (r / 8), ENNReal.ofReal |pd 1 (compV v y₀ e n e) x| ≤
        ENNReal.ofReal m := by
      calc _ ≤ ∫⁻ x in Metric.ball (0 : Plane) (2 * r),
            ENNReal.ofReal (gradientSize (fderiv ℝ v (frameMap y₀ e n x))) := by
            refine (setLIntegral_mono' (isOpen_openSquare _).measurableSet fun x _ =>
              ENNReal.ofReal_le_ofReal ((abs_pd_le _ 1 x).trans
                (norm_fderiv_compV_le hF hv hF.1 x))).trans
              (lintegral_mono_set hsq2)
        _ = ENNReal.ofReal (∫ x in Metric.ball (0 : Plane) (2 * r),
            gradientSize (fderiv ℝ v (frameMap y₀ e n x))) :=
            (ofReal_integral_eq_lintegral_ofReal hint
              (Filter.Eventually.of_forall fun x => gradientSize_nonneg _)).symm
        _ ≤ ENNReal.ofReal m := ENNReal.ofReal_le_ofReal (integral_gradientSize_frame hF hm)
    rw [e1]
    calc _ ≤ ∫⁻ z in openSquare (r / 8), ENNReal.ofReal |deriv g (z 1)| :=
          lintegral_mono_set (ball_subset_openSquare _)
      _ ≤ _ := hgint
      _ ≤ ENNReal.ofReal m + ENNReal.ofReal (4 * (r / 8) ^ 3 * (15800 * m / r ^ 3)) :=
          add_le_add e2 le_rfl
      _ ≤ ENNReal.ofReal (126 * m) := by
          rw [← ENNReal.ofReal_add hm0 (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 4 * (r / 8) ^ 3 * (15800 * m / r ^ 3) = 15800 / 128 * m := by
            field_simp; ring
          rw [this]; linarith
  · -- the divergence of `vbd`
    intro x hx
    have := divergence_compField hF hV1bd hVbd (frameCoord y₀ e n x) (y₀ := y₀)
    rw [frameMap_frameCoord hF] at this
    rw [this]; exact hdivbd _ (hmem x hx)
  · -- the gradient of `vbd`
    intro x hx
    have hsm := hmem x hx
    have sq := gradientSize_fderiv_compField_sq hF hV1bd hVbd (frameCoord y₀ e n x) (y₀ := y₀)
    rw [frameMap_frameCoord hF] at sq
    set s := frameCoord y₀ e n x
    have b1 : |pd 1 V₂bd s| ≤ 900 * m / r ^ 2 := (abs_pd_le _ 1 s).trans (hbd s (hsq4 hsm)).1
    have b0 : |pd 0 V₂bd s| ≤ 900 * m / r ^ 2 := (abs_pd_le _ 0 s).trans (hbd s (hsq4 hsm)).1
    have hd : pd 0 V₁bd s = - pd 1 V₂bd s := by linarith [hdivbd s hsm]
    have b2 : |pd 1 V₁bd s| ≤ r / 8 * (15800 * m / r ^ 3) := hpd1 s hsm
    have hM : 0 ≤ m / r ^ 2 := by positivity
    have e900 : 900 * m / r ^ 2 = 900 * (m / r ^ 2) := by ring
    have e1975 : r / 8 * (15800 * m / r ^ 3) = 1975 * (m / r ^ 2) := by field_simp; ring
    have e2600 : 2600 * m / r ^ 2 = 2600 * (m / r ^ 2) := by ring
    rw [e900] at b1 b0
    rw [e1975] at b2
    rw [e2600]
    set M := m / r ^ 2
    have q0 : (pd 0 V₁bd s) ^ 2 ≤ (900 * M) ^ 2 := by
      rw [hd, neg_sq]; exact sq_le_sq' (by linarith [abs_le.1 b1]) (by linarith [abs_le.1 b1])
    have q1 : (pd 1 V₁bd s) ^ 2 ≤ (1975 * M) ^ 2 := sq_le_sq' (by linarith [abs_le.1 b2])
      (by linarith [abs_le.1 b2])
    have q2 : (pd 0 V₂bd s) ^ 2 ≤ (900 * M) ^ 2 := sq_le_sq' (by linarith [abs_le.1 b0])
      (by linarith [abs_le.1 b0])
    have q3 : (pd 1 V₂bd s) ^ 2 ≤ (900 * M) ^ 2 := sq_le_sq' (by linarith [abs_le.1 b1])
      (by linarith [abs_le.1 b1])
    have g0 := gradientSize_nonneg (fderiv ℝ (compField y₀ e n V₁bd V₂bd) x)
    by_contra hcon
    push Not at hcon
    have hlt : (2600 * M) ^ 2 < (gradientSize (fderiv ℝ (compField y₀ e n V₁bd V₂bd) x)) ^ 2 :=
      pow_lt_pow_left₀ hcon (by positivity) two_ne_zero
    nlinarith [sq_nonneg M]
  · -- the divergence of `verr`
    intro x hx
    have hsm := hmem x hx
    have := divergence_compField hF hV1err hWre (frameCoord y₀ e n x) (y₀ := y₀)
    rw [frameMap_frameCoord hF] at this
    rw [this]
    set s := frameCoord y₀ e n x
    have hnhd : openSquare (r / 8) ∈ nhds s := (isOpen_openSquare _).mem_nhds hsm
    have e1 : compV v y₀ e n e =ᶠ[nhds s] fun y => (g (y 1) + V₁bd y) + V₁err y :=
      Filter.eventually_of_mem hnhd fun y hy => by rw [hdec y hy]
    have e2 : compV v y₀ e n n =ᶠ[nhds s] fun y => V₂bd y + (W y).re :=
      Filter.eventually_of_mem hnhd fun y hy => hrep y (hsq38 hy)
    have dg : DifferentiableAt ℝ (fun y : Plane => g (y 1)) s :=
      (hg.comp ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff)).differentiable
        (by simp) s
    have d1 : DifferentiableAt ℝ V₁bd s := (hV1bd.differentiable (by simp)) s
    have d2 : DifferentiableAt ℝ V₂bd s := (hVbd.differentiable (by simp)) s
    have d3 : DifferentiableAt ℝ V₁err s := (hV1err.differentiable (by simp)) s
    have d4 : DifferentiableAt ℝ (fun y => (W y).re) s := (hWre.differentiable (by simp)) s
    have p1 : pd 0 (compV v y₀ e n e) s = pd 0 V₁bd s + pd 0 V₁err s := by
      have a1 : pd 0 (fun y => (g (y 1) + V₁bd y) + V₁err y) s =
          pd 0 (fun y => g (y 1) + V₁bd y) s + pd 0 V₁err s :=
        pd_add' (f := fun y => g (y 1) + V₁bd y) (dg.add d1) d3 0
      have a2 : pd 0 (fun y => g (y 1) + V₁bd y) s = pd 0 (fun y : Plane => g (y 1)) s + pd 0 V₁bd s :=
        pd_add' dg d1 0
      rw [pd_congr e1 0, a1, a2, pd_zero_comp_coord hg]; ring
    have p2 : pd 1 (compV v y₀ e n n) s = pd 1 V₂bd s + pd 1 (fun y => (W y).re) s := by
      rw [pd_congr e2 1, pd_add' d2 d4]
    linarith [hdivV s hsm, hdivbd s hsm]
  · -- the `L¹` norm of `verr`
    have e1 : ∫⁻ x in Metric.ball y₀ (r / 8),
        ‖compField y₀ e n V₁err (fun x => (W x).re) x‖ₑ =
        ∫⁻ z in Metric.ball (0 : Plane) (r / 8),
          ‖compField y₀ e n V₁err (fun x => (W x).re) (frameMap y₀ e n z)‖ₑ :=
      (setLIntegral_ball_frameMap hF
        (fun y => ‖compField y₀ e n V₁err (fun x => (W x).re) y‖ₑ) (r / 8)).symm
    have hpt : ∀ z, ‖compField y₀ e n V₁err (fun x => (W x).re) (frameMap y₀ e n z)‖ₑ ≤
        ENNReal.ofReal (|V₁err z| + |(W z).re|) := fun z => by
      rw [compField_frameMap hF, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_smul_add_smul_le hF _ _)
    set H := ∫⁻ y, ‖h y‖ₑ with hH
    have hWs : ∫⁻ x in openSquare (r / 8), ‖W x‖ₑ ≤ ENNReal.ofReal (3 / 2 * r) * H :=
      (lintegral_mono_set hsq4).trans hWint
    have hhs : ∫⁻ x in openSquare (r / 8), ‖h x‖ₑ ≤ H := setLIntegral_le_lintegral _ _
    rw [e1]
    calc _ ≤ ∫⁻ z in openSquare (r / 8), ENNReal.ofReal (|V₁err z| + |(W z).re|) :=
          (setLIntegral_mono' measurableSet_ball fun z _ => hpt z).trans
            (lintegral_mono_set (ball_subset_openSquare _))
      _ ≤ 3 * (∫⁻ x in openSquare (r / 8), ‖W x‖ₑ) +
          ENNReal.ofReal (2 * (r / 8)) * ∫⁻ x in openSquare (r / 8), ‖h x‖ₑ := hL1
      _ ≤ 3 * (ENNReal.ofReal (3 / 2 * r) * H) + ENNReal.ofReal (2 * (r / 8)) * H :=
          add_le_add (mul_le_mul_right hWs _) (mul_le_mul_right hhs _)
      _ ≤ ENNReal.ofReal (5 * r) * H := by
          have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
          rw [h3, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          gcongr
          linarith
      _ ≤ ENNReal.ofReal (5 * r) * ENNReal.ofReal (ν + r * Real.sqrt (α₀ * ν)) := by gcongr
      _ = ENNReal.ofReal (5 * r * (ν + r * Real.sqrt (α₀ * ν))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (1000 * r * (ν + r * Real.sqrt (ν * α₀))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hν0 : 0 ≤ ν := by
            have := integral_Nx_frame hF hν
            exact (setIntegral_nonneg measurableSet_ball fun x _ => Nx_nonneg x).trans this
          rw [mul_comm α₀ ν]
          have : 0 ≤ r * (ν + r * Real.sqrt (ν * α₀)) := by positivity
          nlinarith
  · -- the `L∞` norm of `verr`
    intro x hx
    have hsm := hmem x hx
    have hx' : ‖compField y₀ e n V₁err (fun x => (W x).re) x‖ ≤
        |V₁err (frameCoord y₀ e n x)| + |(W (frameCoord y₀ e n x)).re| := by
      conv_lhs => rw [← frameMap_frameCoord hF (y₀ := y₀) x]
      rw [compField_frameMap hF]
      exact norm_smul_add_smul_le hF _ _
    refine hx'.trans ((hLinf _ hsm).trans ?_)
    have hν0 : 0 ≤ ν := by
      have := integral_Nx_frame hF hν
      exact (setIntegral_nonneg measurableSet_ball fun x _ => Nx_nonneg x).trans this
    have hK : 0 ≤ (α₀ / r + α₁) ^ (2 / 3 : ℝ) * ν ^ (1 / 3 : ℝ) := by
      have hα₀0 : 0 ≤ α₀ :=
        (gradientSize_nonneg _).trans (hα₀ y₀ (Metric.mem_ball_self (by linarith)))
      have hα₁0 : 0 ≤ α₁ :=
        (norm_nonneg (fderiv ℝ (fderiv ℝ v) y₀)).trans (hα₁ y₀ (Metric.mem_ball_self (by linarith)))
      positivity
    have : 3 * (3 / 2 * r * B) + 2 * (r / 8) * B ≤ 5 * r * B := by nlinarith
    calc _ ≤ 5 * r * B := this
      _ ≤ 5 * r * (21 * (α₀ / r + α₁) ^ (2 / 3 : ℝ) * ν ^ (1 / 3 : ℝ)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hr.le hK]

end Bressan.DoubleLog

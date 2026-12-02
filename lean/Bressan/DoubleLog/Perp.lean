import Bressan.DoubleLog.Basic
import Bressan.SeparationStream

/-! # The rotated gradient

For a linear form `L` on the plane, `perpv L = (-L e₂, L e₁)` is the vector `∇^⊥` of its gradient.
This file proves the elementary facts used in Step 2 of Section 6: linearity, the norm
`‖perpv L‖ = ‖L‖`, and that the rotated gradient of a `C²` function is divergence-free.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Bressan.DoubleLog

/-- The rotated gradient `(-L e₂, L e₁)` of a linear form on the plane. -/
def perpv (L : Plane →L[ℝ] ℝ) : Plane :=
  WithLp.toLp 2 ![-(L (EuclideanSpace.single 1 1)), L (EuclideanSpace.single 0 1)]

@[simp] theorem perpv_apply_zero (L : Plane →L[ℝ] ℝ) :
    perpv L 0 = -(L (EuclideanSpace.single 1 1)) := rfl

@[simp] theorem perpv_apply_one (L : Plane →L[ℝ] ℝ) :
    perpv L 1 = L (EuclideanSpace.single 0 1) := rfl

theorem perpv_add (L M : Plane →L[ℝ] ℝ) : perpv (L + M) = perpv L + perpv M := by
  ext i; fin_cases i <;> simp
  ring

theorem perpv_smul (a : ℝ) (L : Plane →L[ℝ] ℝ) : perpv (a • L) = a • perpv L := by
  ext i; fin_cases i <;> simp

theorem perpv_sub (L M : Plane →L[ℝ] ℝ) : perpv (L - M) = perpv L - perpv M := by
  ext i; fin_cases i <;> simp
  ring

theorem perpv_zero : perpv (0 : Plane →L[ℝ] ℝ) = 0 := by
  ext i; fin_cases i <;> simp

theorem perpv_sum {ι : Type*} (s : Finset ι) (L : ι → Plane →L[ℝ] ℝ) :
    perpv (∑ i ∈ s, L i) = ∑ i ∈ s, perpv (L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [perpv_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, perpv_add, ih]

/-- The vector of the values of `L` on the basis. -/
private def coefVec (L : Plane →L[ℝ] ℝ) : Plane :=
  WithLp.toLp 2 ![L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1)]

private theorem apply_eq_inner (L : Plane →L[ℝ] ℝ) (v : Plane) : L v = inner ℝ v (coefVec L) := by
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp [coefVec, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private theorem norm_coefVec (L : Plane →L[ℝ] ℝ) : ‖perpv L‖ = ‖coefVec L‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, perpv, coefVec, add_comm]

/-- `‖∇^⊥ q‖ = ‖∇ q‖`. -/
theorem norm_perpv (L : Plane →L[ℝ] ℝ) : ‖perpv L‖ = ‖L‖ := by
  rw [norm_coefVec]
  apply le_antisymm
  · by_cases h : coefVec L = 0
    · simp [h]
    · have h1 := L.le_opNorm (coefVec L)
      rw [apply_eq_inner, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)] at h1
      have : 0 < ‖coefVec L‖ := norm_pos_iff.2 h
      nlinarith
  · refine L.opNorm_le_bound (norm_nonneg _) fun v => ?_
    rw [apply_eq_inner, Real.norm_eq_abs, mul_comm]
    exact abs_real_inner_le_norm _ _

/-- `perpv` as a continuous linear map. -/
def perpL : (Plane →L[ℝ] ℝ) →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := perpv, map_add' := perpv_add, map_smul' := fun a L => perpv_smul a L }

@[simp] theorem perpL_apply (L : Plane →L[ℝ] ℝ) : perpL L = perpv L := rfl

/-- The rotated gradient of a `C²` function is divergence-free. -/
theorem divergence_perpv_fderiv {Q : Plane → ℝ} (hQ : ContDiff ℝ 2 Q) (x : Plane) :
    Bressan.divergence (fun y => perpv (fderiv ℝ Q y)) x = 0 := by
  let P := perpL
  have hP : ∀ L, P L = perpv L := fun L => rfl
  have hD : DifferentiableAt ℝ (fderiv ℝ Q) x :=
    ((hQ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hG : HasFDerivAt (fun y => perpv (fderiv ℝ Q y)) (P.comp (fderiv ℝ (fderiv ℝ Q) x)) x :=
    P.hasFDerivAt.comp x hD.hasFDerivAt
  rw [Bressan.Separation.Localize.divergence_eq, hG.fderiv]
  simp only [ContinuousLinearMap.comp_apply, hP, perpv_apply_zero, perpv_apply_one]
  have symm := (hQ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have := symm.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  simp only [Bressan.Separation.Localize.e₀, Bressan.Separation.Localize.e₁]
  linarith

end Bressan.DoubleLog

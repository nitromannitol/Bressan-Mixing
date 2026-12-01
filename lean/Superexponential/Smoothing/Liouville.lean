import Mathlib

/-! # The planar Liouville formula for a smooth autonomous flow

Adapted from `lean/Bressan/Liouville.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open Set
open scoped ContDiff
namespace Superexponential.Smoothing.Liouville

abbrev Pt := ℝ × ℝ
abbrev TimeSpace := ℝ × Pt

private def timeDir : TimeSpace := (1, 0)
private def spaceDir (u : Pt) : TimeSpace := (0,u)

private theorem time_slice (f : TimeSpace → Pt) (df : Differentiable ℝ f)
    (t : ℝ) (z : Pt) : HasDerivAt (fun s => f (s,z)) (fderiv ℝ f (t,z) timeDir) t := by
  exact (df (t,z)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))

private theorem space_slice (f : TimeSpace → Pt) (df : Differentiable ℝ f)
    (t : ℝ) (z u : Pt) : fderiv ℝ (fun w => f (t,w)) z u = fderiv ℝ f (t,z) (spaceDir u) := by
  let incl := ((0 : Pt →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Pt))
  have h : HasFDerivAt (fun w : Pt => (t,w)) incl z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  exact congrArg (fun L : Pt →L[ℝ] Pt => L u) (((df (t,z)).hasFDerivAt.comp z h).fderiv)

private theorem eval_diff {f : TimeSpace → Pt} (hf : ContDiff ℝ ∞ f) (k : TimeSpace)
    (q : TimeSpace) : HasFDerivAt (fun z => fderiv ℝ f z k)
    ((ContinuousLinearMap.apply ℝ Pt k).comp (fderiv ℝ (fderiv ℝ f) q)) q := by
  have df : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable (by simp)
  exact (ContinuousLinearMap.apply ℝ Pt k).hasFDerivAt.comp q (df q).hasFDerivAt

/-- Differentiating the trajectory equation in its starting point gives the
variational equation for every spatial column. Mixed derivatives commute by
joint smoothness. -/
theorem column_variation {F : ℝ → Pt → Pt} {v : Pt → Pt}
    (smoothF : ContDiff ℝ ∞ (Function.uncurry F)) (smoothV : ContDiff ℝ ∞ v)
    (solves : ∀ t z, HasDerivAt (fun s => F s z) (v (F t z)) t) (t : ℝ) (z u : Pt) :
    HasDerivAt (fun s => fderiv ℝ (F s) z u)
      (fderiv ℝ v (F t z) (fderiv ℝ (F t) z u)) t := by
  let f := Function.uncurry F
  let q : TimeSpace := (t,z)
  have df : Differentiable ℝ f := smoothF.differentiable (by simp)
  have dv : Differentiable ℝ v := smoothV.differentiable (by simp)
  have slice (s : ℝ) : fderiv ℝ (F s) z u = fderiv ℝ f (s,z) (spaceDir u) :=
    space_slice f df s z u
  have ode : (fun w : TimeSpace => fderiv ℝ f w timeDir) = v ∘ f := by
    funext w
    exact (time_slice f df w.1 w.2).unique (solves w.1 w.2)
  have dode := (eval_diff smoothF timeDir q).fderiv
  rw [ode,(dv (f q)).hasFDerivAt.comp q (df q).hasFDerivAt |>.fderiv] at dode
  have identity := congrArg (fun L : TimeSpace →L[ℝ] Pt => L (spaceDir u)) dode
  change fderiv ℝ v (f q) (fderiv ℝ f q (spaceDir u)) =
    fderiv ℝ (fderiv ℝ f) q (spaceDir u) timeDir at identity
  have symm := (smoothF.contDiffAt (x := q)).isSymmSndFDerivAt (by simp; decide) |>.eq timeDir (spaceDir u)
  have d := (eval_diff smoothF (spaceDir u) q).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
  change HasDerivAt (fun s => fderiv ℝ f (s,z) (spaceDir u))
    (fderiv ℝ (fderiv ℝ f) q timeDir (spaceDir u)) t at d
  rw [symm,← identity] at d
  rw [show (fun s => fderiv ℝ (F s) z u) = (fun s => fderiv ℝ f (s,z) (spaceDir u)) from funext slice, slice t]
  exact d

theorem det_columns (A : Pt →L[ℝ] Pt) :
    A.toLinearMap.det = (A (1,0)).1*(A (0,1)).2-(A (0,1)).1*(A (1,0)).2 := by
  let b := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix b,Matrix.det_fin_two]
  simp [b,LinearMap.toMatrix_apply,Module.Basis.finTwoProd,LinearEquiv.finTwoArrow]

private theorem columns_apply (A : Pt →L[ℝ] Pt) (u : Pt) :
    A u = u.1 • A (1,0) + u.2 • A (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

/-- Liouville in two dimensions, in precisely the coordinates of the
rounded-square velocity. It applies to arbitrary real positive or negative
times and does not assume a prior inverse or an area-preservation result. -/
theorem determinant_one {F : ℝ → Pt → Pt} {v : Pt → Pt}
    (smoothF : ContDiff ℝ ∞ (Function.uncurry F)) (smoothV : ContDiff ℝ ∞ v)
    (solves : ∀ t z, HasDerivAt (fun s => F s z) (v (F t z)) t) (initial : F 0 = id)
    (divfree : ∀ w, (fderiv ℝ v w (1,0)).1+(fderiv ℝ v w (0,1)).2=0) (t : ℝ) (z : Pt) :
    (fderiv ℝ (F t) z).toLinearMap.det = 1 := by
  let det (s : ℝ) := (fderiv ℝ (F s) z).toLinearMap.det
  have zero (s : ℝ) : HasDerivAt det 0 s := by
    let A := fderiv ℝ v (F s z)
    let u := fderiv ℝ (F s) z (1,0)
    let w := fderiv ℝ (F s) z (0,1)
    have du := column_variation smoothF smoothV solves s z (1,0)
    have dw := column_variation smoothF smoothV solves s z (0,1)
    have ux := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s du
    have uy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s du
    have wx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s dw
    have wy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s dw
    have d := (ux.mul wy).sub (wx.mul uy)
    change HasDerivAt _ ((A u).1*w.2+u.1*(A w).2-((A w).1*u.2+w.1*(A u).2)) s at d
    have div : (A (1,0)).1+(A (0,1)).2=0 := divfree _
    have cancel : (A u).1*w.2+u.1*(A w).2-((A w).1*u.2+w.1*(A u).2) = 0 := by
      rw [columns_apply A u,columns_apply A w]
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      linear_combination (u.1*w.2-w.1*u.2)*div
    rw [cancel] at d
    rw [show det = fun s => (fderiv ℝ (F s) z (1,0)).1 * (fderiv ℝ (F s) z (0,1)).2 -
      (fderiv ℝ (F s) z (0,1)).1 * (fderiv ℝ (F s) z (1,0)).2 from funext (fun s => det_columns _)]
    exact d
  have const := is_const_of_deriv_eq_zero (fun s => (zero s).differentiableAt) (fun s => (zero s).deriv) t 0
  change det t = 1
  rw [const]
  simp [det,initial]

end Superexponential.Smoothing.Liouville

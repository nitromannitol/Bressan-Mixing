import Superexponential.Smoothing.FlowDivergence

/-!
# Liouville's formula for the smooth flow of an autonomous planar field

If `φ : ℝ → Plane → Plane` is smooth in time and space together, `φ 0 = id`, and `φ` solves
`∂ₜ φ = w ∘ φ` for a smooth divergence-free field `w`, then `det D(φ t) = 1` for all `t`; the
group law `φ (s + t) = φ s ∘ φ t` holds for flows of Lipschitz fields. Adapted from
`Superexponential.Smoothing.Liouville` (written for `ℝ × ℝ`) and `Superexponential.Smoothing.FlowDivergence`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Superexponential.Ambrosio

open Superexponential.Smoothing.FlowDivergence (e₀ e₁ columns_apply det_columns trace_columns)

private def timeDir : ℝ × Plane := (1, 0)
private def spaceDir (u : Plane) : ℝ × Plane := (0, u)

private theorem time_slice (f : ℝ × Plane → Plane) (df : Differentiable ℝ f) (t : ℝ) (z : Plane) :
    HasDerivAt (fun s => f (s, z)) (fderiv ℝ f (t, z) timeDir) t :=
  (df (t, z)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))

private theorem space_slice (f : ℝ × Plane → Plane) (df : Differentiable ℝ f) (t : ℝ)
    (z u : Plane) : fderiv ℝ (fun w => f (t, w)) z u = fderiv ℝ f (t, z) (spaceDir u) := by
  let incl := ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane))
  have h : HasFDerivAt (fun w : Plane => (t, w)) incl z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  exact congrArg (fun L : Plane →L[ℝ] Plane => L u) (((df (t, z)).hasFDerivAt.comp z h).fderiv)

private theorem eval_diff {f : ℝ × Plane → Plane} (hf : ContDiff ℝ ∞ f) (k : ℝ × Plane)
    (q : ℝ × Plane) : HasFDerivAt (fun z => fderiv ℝ f z k)
    ((ContinuousLinearMap.apply ℝ Plane k).comp (fderiv ℝ (fderiv ℝ f) q)) q := by
  have df : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable (by simp)
  exact (ContinuousLinearMap.apply ℝ Plane k).hasFDerivAt.comp q (df q).hasFDerivAt

/-- The variational equation for the flow of an autonomous field: differentiating the trajectory
equation in the starting point. -/
theorem flow_column_variation {φ : ℝ → Plane → Plane} {w : Plane → Plane}
    (smoothF : ContDiff ℝ ∞ (Function.uncurry φ)) (smoothW : ContDiff ℝ ∞ w)
    (solves : ∀ t z, HasDerivAt (fun s => φ s z) (w (φ t z)) t) (t : ℝ) (z u : Plane) :
    HasDerivAt (fun s => fderiv ℝ (φ s) z u)
      (fderiv ℝ w (φ t z) (fderiv ℝ (φ t) z u)) t := by
  let f := Function.uncurry φ
  let q : ℝ × Plane := (t, z)
  have df : Differentiable ℝ f := smoothF.differentiable (by simp)
  have dv : Differentiable ℝ w := smoothW.differentiable (by simp)
  have slice (s : ℝ) : fderiv ℝ (φ s) z u = fderiv ℝ f (s, z) (spaceDir u) :=
    space_slice f df s z u
  have ode : (fun x : ℝ × Plane => fderiv ℝ f x timeDir) = w ∘ f := by
    funext x
    exact (time_slice f df x.1 x.2).unique (solves x.1 x.2)
  have dode := (eval_diff smoothF timeDir q).fderiv
  rw [ode, (dv (f q)).hasFDerivAt.comp q (df q).hasFDerivAt |>.fderiv] at dode
  have identity := congrArg (fun L : ℝ × Plane →L[ℝ] Plane => L (spaceDir u)) dode
  change fderiv ℝ w (f q) (fderiv ℝ f q (spaceDir u)) =
    fderiv ℝ (fderiv ℝ f) q (spaceDir u) timeDir at identity
  have symm := (smoothF.contDiffAt (x := q)).isSymmSndFDerivAt (by simp; decide) |>.eq timeDir
    (spaceDir u)
  have d := (eval_diff smoothF (spaceDir u) q).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
  change HasDerivAt (fun s => fderiv ℝ f (s, z) (spaceDir u))
    (fderiv ℝ (fderiv ℝ f) q timeDir (spaceDir u)) t at d
  rw [symm, ← identity] at d
  rw [show (fun s => fderiv ℝ (φ s) z u) = (fun s => fderiv ℝ f (s, z) (spaceDir u))
    from funext slice, slice t]
  exact d

/-- **Liouville**: the flow of a smooth divergence-free field has Jacobian one at all times. -/
theorem flow_det_eq_one {φ : ℝ → Plane → Plane} {w : Plane → Plane}
    (smoothF : ContDiff ℝ ∞ (Function.uncurry φ)) (smoothW : ContDiff ℝ ∞ w)
    (solves : ∀ t z, HasDerivAt (fun s => φ s z) (w (φ t z)) t) (initial : ∀ z, φ 0 z = z)
    (divfree : ∀ p, divergence w p = 0) (t : ℝ) (z : Plane) :
    (fderiv ℝ (φ t) z).toLinearMap.det = 1 := by
  let det (s : ℝ) := (fderiv ℝ (φ s) z).toLinearMap.det
  have zero (s : ℝ) : HasDerivAt det 0 s := by
    let A := fderiv ℝ w (φ s z)
    let u := fderiv ℝ (φ s) z e₀
    let v := fderiv ℝ (φ s) z e₁
    have du := flow_column_variation smoothF smoothW solves s z e₀
    have dv := flow_column_variation smoothF smoothW solves s z e₁
    have ux := (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s du
    have uy := (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s du
    have vx := (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s dv
    have vy := (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s dv
    have d := (ux.mul vy).sub (vx.mul uy)
    change HasDerivAt _ ((A u) 0 * v 1 + u 0 * (A v) 1 - ((A v) 0 * u 1 + v 0 * (A u) 1)) s at d
    have div : (A e₀) 0 + (A e₁) 1 = 0 := by
      have := divfree (φ s z)
      rwa [divergence, trace_columns] at this
    have cancel : (A u) 0 * v 1 + u 0 * (A v) 1 - ((A v) 0 * u 1 + v 0 * (A u) 1) = 0 := by
      rw [columns_apply A u, columns_apply A v]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (u 0 * v 1 - v 0 * u 1) * div
    rw [cancel] at d
    rw [show det = fun s => (fderiv ℝ (φ s) z e₀) 0 * (fderiv ℝ (φ s) z e₁) 1 -
      (fderiv ℝ (φ s) z e₁) 0 * (fderiv ℝ (φ s) z e₀) 1 from funext (fun s => det_columns _)]
    exact d
  have const := is_const_of_deriv_eq_zero (fun s => (zero s).differentiableAt)
    (fun s => (zero s).deriv) t 0
  change det t = 1
  rw [const]
  have : φ 0 = id := funext initial
  simp [det, this]

end Superexponential.Ambrosio

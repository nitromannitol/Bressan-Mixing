import Superexponential.Ambrosio.SmoothFlow
import Superexponential.Ambrosio.FlowLiouville

/-!
# The flow of a smooth periodic divergence-free field is an incompressible flow

`flowsOfFields : FlowsOfFields`. Given a smooth `ℤ²`-periodic divergence-free field `w` and the
flow `φ` of `smoothFlows`, the time profile `χ = Real.smoothTransition` gives the
`IncompressibleFlow` with velocity `χ'(t) w` and trajectory `φ (χ t)`. Its cost is
`∫₀¹ χ' · ∫_{[0,1)²} |Dw| = ∫_{[0,1)²} |Dw|`.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Superexponential.Ambrosio

open ODE

section Group

variable {w : Plane → Plane} {K : NNReal} {φ : ℝ → Plane → Plane}

/-- The group law for the flow of a Lipschitz field. -/
theorem flow_comp (hK : LipschitzWith K w) (hφ : IsGlobalFlow w φ) (s r : ℝ) (p : Plane) :
    φ r (φ s p) = φ (r + s) p := by
  have := traj_unique hK (α := fun r => φ r (φ s p)) (β := fun r => φ (r + s) p)
    (fun r => hφ.2 r _) (fun r => (hφ.2 (r + s) p).comp_add_const r s)
    (by simp [hφ.1])
  exact congrFun this r

/-- Each map of the flow of a Lipschitz field is a bijection. -/
theorem flow_bijective (hK : LipschitzWith K w) (hφ : IsGlobalFlow w φ) (s : ℝ) :
    Function.Bijective (φ s) := by
  refine ⟨Function.LeftInverse.injective (g := φ (-s)) fun p => ?_,
    Function.RightInverse.surjective (g := φ (-s)) fun p => ?_⟩
  · rw [flow_comp hK hφ, neg_add_cancel, hφ.1]
  · rw [flow_comp hK hφ, add_neg_cancel, hφ.1]

/-- The flow of a periodic Lipschitz field commutes with integer translations. -/
theorem flow_equivariant (hK : LipschitzWith K w) (hper : ∀ p k, w (p + lattice k) = w p)
    (hφ : IsGlobalFlow w φ) (t : ℝ) (p : Plane) (k : Fin 2 → ℤ) :
    φ t (p + lattice k) = φ t p + lattice k := by
  have := traj_unique hK (α := fun r => φ r (p + lattice k)) (β := fun r => φ r p + lattice k)
    (fun r => hφ.2 r _)
    (fun r => by
      have := (hφ.2 r p).add_const (lattice k)
      rwa [← hper (φ r p) k] at this)
    (by simp [hφ.1])
  exact congrFun this t

/-- A bijective smooth map with Jacobian one preserves area. -/
theorem measurePreserving_of_det {f : Plane → Plane} (hd : Differentiable ℝ f)
    (bij : Function.Bijective f) (det : ∀ p, (fderiv ℝ f p).toLinearMap.det = 1) :
    MeasurePreserving f volume volume := by
  refine ⟨hd.continuous.measurable, Measure.ext (fun s ms => ?_)⟩
  rw [Measure.map_apply hd.continuous.measurable ms]
  have h := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure Plane)
    (hd.continuous.measurable ms) (fun p _ => (hd p).hasFDerivAt.hasFDerivWithinAt)
    bij.1.injOn
  simpa [det, Set.image_preimage_eq _ bij.2] using h

end Group

/-- The Frobenius size is homogeneous. -/
theorem gradientSize_smul (c : ℝ) (L : Plane →L[ℝ] Plane) :
    gradientSize (c • L) = |c| * gradientSize L := by
  unfold gradientSize
  simp only [smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- The time profile. -/
abbrev profile : ℝ → ℝ := Real.smoothTransition

theorem profile_smooth : ContDiff ℝ ∞ profile := Real.smoothTransition.contDiff

theorem profile_deriv_smooth : ContDiff ℝ ∞ (deriv profile) :=
  ContDiff.deriv' (n := ∞) (by simpa using profile_smooth)

theorem profile_hasDerivAt (t : ℝ) : HasDerivAt profile (deriv profile t) t :=
  (profile_smooth.differentiable (by simp) t).hasDerivAt

/-- **Flows of fields** (`FlowsOfFields`): a smooth `ℤ²`-periodic divergence-free field is the
velocity, up to a smooth time profile, of an incompressible flow whose time-one map is the
time-one map of a flow of the field, and whose cost is at most `∫_{[0,1)²} |Dw|`. -/
theorem flowsOfFields : FlowsOfFields := by
  intro w hw hper hdiv
  obtain ⟨φ, hφs, hφ0, hφd⟩ := smoothFlows w hw hper
  obtain ⟨-, K, hK⟩ := bounded_lipschitz_of_periodic hw hper
  have hφ : IsGlobalFlow w φ := ⟨hφ0, hφd⟩
  have hφt : ∀ s, ContDiff ℝ ∞ (φ s) := fun s =>
    hφs.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun p : Plane => (s, p)))
  have hdet : ∀ s p, (fderiv ℝ (φ s) p).toLinearMap.det = 1 := fun s p =>
    flow_det_eq_one hφs hw hφd hφ0 hdiv s p
  have hrange : ∀ t : ℝ, profile t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let X : IncompressibleFlow :=
    { velocity := fun t p => deriv profile t • w p
      trajectory := fun t p => φ (profile t) p
      smoothVelocity := (profile_deriv_smooth.comp contDiff_fst).smul (hw.comp contDiff_snd)
      smoothTrajectory :=
        hφs.comp ((profile_smooth.comp contDiff_fst).prodMk contDiff_snd)
      periodic := fun t p k => by simp [hper]
      equivariant := fun t p k => flow_equivariant hK hper hφ _ p k
      initial := by
        funext p
        simp [hφ0, Real.smoothTransition.zero]
      solves := fun t _ p => by
        have := (hφd (profile t) p).scomp t (profile_hasDerivAt t)
        exact this
      jacobian := fun t _ p => hdet _ p
      preservesArea := fun t _ =>
        measurePreserving_of_det ((hφt _).differentiable (by simp)) (flow_bijective hK hφ _)
          (hdet _) }
  refine ⟨X, ?_, φ, ⟨hφ0, fun x t _ => (hφd t x).hasDerivWithinAt⟩, ?_⟩
  · -- the cost
    set G := ∫ p in unitCell, gradientSize (fderiv ℝ w p) with hG
    have hcost : ∀ t : ℝ, (∫ p in unitCell, gradientSize (fderiv ℝ (X.velocity t) p)) =
        deriv profile t * G := by
      intro t
      have hnn : 0 ≤ deriv profile t := Real.smoothTransition.monotone.deriv_nonneg
      have : ∀ p, fderiv ℝ (X.velocity t) p = deriv profile t • fderiv ℝ w p := fun p =>
        (fderiv_fun_const_smul (hw.differentiable (by simp) p) _ :
          fderiv ℝ (fun q => deriv profile t • w q) p = _)
      simp only [this, gradientSize_smul, abs_of_nonneg hnn]
      exact integral_const_mul _ _
    have hint : ∫ t in (0 : ℝ)..1, deriv profile t = 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => profile_hasDerivAt t)
        ((profile_deriv_smooth.continuous).intervalIntegrable _ _)]
      simp [Real.smoothTransition.zero, Real.smoothTransition.one]
    show (∫ t in (0 : ℝ)..1, ∫ p in unitCell, gradientSize (fderiv ℝ (X.velocity t) p)) ≤ G
    simp only [hcost]
    rw [intervalIntegral.integral_mul_const, hint, one_mul]
  · funext p
    show φ (Real.smoothTransition 1) p = φ 1 p
    rw [Real.smoothTransition.one]

end Superexponential.Ambrosio

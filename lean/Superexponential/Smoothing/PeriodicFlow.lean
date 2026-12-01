import Superexponential.Smoothing.PeriodicMotion

/-! Periodic extension of a smooth incompressible flow supported in an
interior square. The action on one fundamental cell is its local action.

Adapted from `lean/Bressan/PeriodicFlow.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Superexponential.Smoothing.Periodization

structure LocalFlow where
  v : ℝ → Plane → Plane
  F : ℝ → Plane → Plane
  a : ℝ
  b : ℝ
  positive : 0 < a
  ordered : a ≤ b
  interior : b < 1
  velocitySupport : supported a b v
  motionSupport : supported a b (displacement F)
  smoothV : ContDiff ℝ ∞ (Function.uncurry v)
  smoothF : ContDiff ℝ ∞ (Function.uncurry F)
  initial : F 0 = id
  solves : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, HasDerivAt (fun s => F s p) (v t (F t p)) t
  bijective : ∀ t ∈ Icc (0:ℝ) 1, Function.Bijective (F t)
  jacobian : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, (fderiv ℝ (F t) p).toLinearMap.det = 1

namespace LocalFlow
variable (X : LocalFlow)

theorem differential (t : ℝ) (p : Plane) :
    fderiv ℝ (motion X.F t) p = fderiv ℝ (X.F t) (frac p) :=
  derivative_motion X.positive X.ordered X.interior X.motionSupport
    ((X.smoothF.comp (contDiff_const.prodMk contDiff_id :
       ContDiff ℝ ∞ (fun p : Plane => (t,p)))).differentiable (by decide)) p

def periodicFlow : IncompressibleFlow where
  velocity := extend X.v
  trajectory := motion X.F
  smoothVelocity := smooth_extend X.positive X.ordered X.interior X.velocitySupport X.smoothV
  smoothTrajectory := smooth_motion X.positive X.ordered X.interior X.motionSupport X.smoothF
  periodic := by simp [extend,frac_periodic]
  equivariant := motion_equivariant X.F
  initial := by funext p; simp [motion,extend,displacement,X.initial]
  solves := by
    intro t ht p
    have maps := maps_cell (fun _ h => fixes_off_cell X.positive X.interior X.motionSupport t h) (X.bijective t ht).1
    simp_rw [motion_eq]
    change HasDerivAt (fun s => X.F s (frac p)+lattice (cellIndex p))
      (X.v t (frac (X.F t (frac p)+lattice (cellIndex p)))) t
    rw [frac_periodic,frac_id (maps (frac_mem p))]
    exact (X.solves t ht (frac p)).add_const _
  jacobian := by intro t ht p; rw [X.differential]; exact X.jacobian t ht _
  preservesArea := by
    intro t ht
    apply preserving_of_det
    · exact ((smooth_motion X.positive X.ordered X.interior X.motionSupport X.smoothF).comp
        (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun p : Plane => (t,p)))).differentiable (by decide)
    · exact bijective_motion (fun _ h => fixes_off_cell X.positive X.interior X.motionSupport t h) (X.bijective t ht)
    · intro p; rw [X.differential]; exact X.jacobian t ht _

theorem local_gradient (t : ℝ) {p : Plane} (hp : p ∈ unitCell) :
    fderiv ℝ (extend X.v t) p = fderiv ℝ (X.v t) p := by
  have eq : lattice (cellIndex p) = 0 := by
    ext i
    change (⌊p i⌋ : ℝ) = 0
    rw [Int.floor_eq_zero_iff.mpr (hp i)]
    norm_num
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [chart X.positive X.ordered X.interior X.velocitySupport p] with q hq
  simpa [eq] using hq t

theorem action : cost X.periodicFlow = ∫ t in (0:ℝ)..1, ∫ p in unitCell, gradientSize (fderiv ℝ (X.v t) p) := by
  unfold cost
  apply intervalIntegral.integral_congr
  intro t _
  apply setIntegral_congr_fun
  · have eq : unitCell = ⋂ i : Fin 2, (fun p : Plane => p i) ⁻¹' Ico (0:ℝ) 1 := by
      ext p; simp [unitCell]
    rw [eq]
    exact MeasurableSet.iInter (fun i => measurableSet_Ico.preimage
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.measurable)
  · intro p hp; exact congrArg gradientSize (X.local_gradient t hp)

end LocalFlow
end Superexponential.Smoothing.Periodization

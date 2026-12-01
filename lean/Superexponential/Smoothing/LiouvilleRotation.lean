import Superexponential.Smoothing.Liouville
import Superexponential.Smoothing.RotationRegularity

/-! # Exact differential determinant of the rounded-square flow

Adapted from `lean/Bressan/LiouvilleRotation.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Superexponential.Smoothing.Smooth

theorem flow_jacobian {p : ℕ} (hp : 0 < p) (P : Profile) (t : ℝ) (z : ℝ × ℝ) :
    (fderiv ℝ (flow p P.g t) z).toLinearMap.det = 1 :=
  Superexponential.Smoothing.Liouville.determinant_one (smooth_flow hp P) (contDiff_rotField hp P)
    (fun s w => hasDerivAt_flow hp P w s) (funext (flow_zero hp P.g)) (divergence_rotField hp P) t z

/-- The concrete rounded-square trajectory preserves ordinary product
Lebesgue area for every real time, including the inverse trajectories. -/
theorem flow_preserving {p : ℕ} (hp : 0 < p) (P : Profile) (t : ℝ) :
    MeasurePreserving (flow p P.g t) volume volume := by
  let F := flow p P.g t
  have hd : Differentiable ℝ F := ((smooth_flow hp P).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (t,z)))).differentiable (by decide)
  have bij := flow_bijective hp P t
  refine ⟨hd.continuous.measurable,Measure.ext (fun S hS => ?_)⟩
  rw [Measure.map_apply hd.continuous.measurable hS]
  have h := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure (ℝ × ℝ))
    (hd.continuous.measurable hS) (fun z _ => (hd z).hasFDerivAt.hasFDerivWithinAt) bij.1.injOn
  simpa [F,flow_jacobian hp P t,Set.image_preimage_eq _ bij.2] using h

end Superexponential.Smoothing.Smooth

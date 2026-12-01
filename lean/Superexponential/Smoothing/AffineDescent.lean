import Superexponential.Smoothing.AffineChart
import Superexponential.Smoothing.PeriodicFlow
import Superexponential.Smoothing.RepairDescent
import Superexponential.Smoothing.ShearFlow

/-! The measurable quotient map of a pair of opposite local motions.

Adapted from `lean/Bressan/AffineDescent.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
namespace Superexponential.Smoothing.AffineRect
open Set MeasureTheory Superexponential.Smoothing.Periodization Superexponential.Smoothing.Repair
open scoped ContDiff

theorem coord_eq_shear (p : Plane) : coord p=Shear.coords p := rfl
theorem coord_symm_eq_shear (z : Pair) : coord.symm z=Shear.coords.symm z := rfl

def endpoint (X : LocalFlow) (z : Pair) : Pair := coord (X.F 1 (coord.symm z))

theorem local_differentiable (X : LocalFlow) (t : ℝ) : Differentiable ℝ (X.F t) :=
  (X.smoothF.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun p : Plane => (t,p)))).differentiable (by simp)

theorem local_preserving (X : LocalFlow) : MeasurePreserving (X.F 1) volume volume :=
  preserving_of_det (local_differentiable X 1) (X.bijective 1 (by simp)) (X.jacobian 1 (by simp))

theorem endpoint_preserving (X : LocalFlow) : MeasurePreserving (endpoint X) volume volume :=
  coord_preserving.comp ((local_preserving X).comp coord_symm_preserving)

theorem endpoint_fixed (X : LocalFlow) (z : Pair) (hz : z ∉ unitRoot.region) : endpoint X z=z := by
  by_contra moved
  have disp : displacement X.F 1 (coord.symm z) ≠ 0 := by
    intro zero
    have fix := sub_eq_zero.mp zero
    exact moved (by rw [endpoint,fix,coord.apply_symm_apply])
  have inner (i : Fin 2) : coord.symm z i ∈ Icc X.a X.b :=
    by_contra fun h => disp (X.motionSupport 1 (coord.symm z) i h)
  have hzero : coord.symm z 0=z.1 := congrArg Prod.fst (coord.apply_symm_apply z)
  have hone : coord.symm z 1=z.2 := congrArg Prod.snd (coord.apply_symm_apply z)
  apply hz
  change z.1 ∈ Ioc 0 (0+1) ∧ z.2 ∈ Ioc 0 (0+1)
  rw [zero_add,← hzero,← hone]
  exact ⟨⟨X.positive.trans_le (inner 0).1,(inner 0).2.trans X.interior.le⟩,
    X.positive.trans_le (inner 1).1,(inner 1).2.trans X.interior.le⟩

def pairedEndpoint (X Y : LocalFlow)
    (l : Function.LeftInverse (Y.F 1) (X.F 1)) (r : Function.RightInverse (Y.F 1) (X.F 1)) : BoxMap where
  toFun := endpoint X
  invFun := endpoint Y
  left_inv := by intro z; simp only [endpoint,coord.symm_apply_apply]; rw [l,coord.apply_symm_apply]
  right_inv := by intro z; simp only [endpoint,coord.symm_apply_apply]; rw [r,coord.apply_symm_apply]
  measurable_toFun := (endpoint_preserving X).measurable
  measurable_invFun := (endpoint_preserving Y).measurable

def quotientEndpoint (X Y : LocalFlow)
    (l : Function.LeftInverse (Y.F 1) (X.F 1)) (r : Function.RightInverse (Y.F 1) (X.F 1)) : Torus ≃ᵐ Torus :=
  descend (pairedEndpoint X Y l r) (endpoint_fixed X)

theorem quotientEndpoint_preserving (X Y : LocalFlow)
    (l : Function.LeftInverse (Y.F 1) (X.F 1)) (r : Function.RightInverse (Y.F 1) (X.F 1)) :
    MeasurePreserving (quotientEndpoint X Y l r) volume volume :=
  descend_preserving (e:=pairedEndpoint X Y l r) (endpoint_preserving X) (endpoint_fixed X)

def quotientException (D : Set Plane) : Set Torus := fun q => coord.symm (representative q) ∈ D

theorem quotientException_measurable {D : Set Plane} (hD : MeasurableSet D) : MeasurableSet (quotientException D) :=
  hD.preimage (coord.symm.continuous.measurable.comp representative_measurable)

theorem quotientException_volume {D : Set Plane} (hD : MeasurableSet D) : volume (quotientException D) ≤ volume D := by
  let S := coord.symm ⁻¹' D
  have hS : MeasurableSet S := hD.preimage coord.symm.continuous.measurable
  change volume (representative ⁻¹' S) ≤ _
  rw [representative_preserving.measure_preimage hS.nullMeasurableSet,Measure.restrict_apply hS]
  exact (measure_mono (inter_subset_left (s:=S) (t:=unitRoot.region))).trans_eq
    (coord_symm_preserving.measure_preimage hD.nullMeasurableSet)

end Superexponential.Smoothing.AffineRect

import Superexponential.Smoothing.Base
import Superexponential.Smoothing.Cutoff

/-! Concatenate two smooth lifted flows using overlapping intervals on which one
clock is constant. The globally defined trajectory is smooth at the junction.

Adapted from `lean/Bressan/Concatenation.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace Superexponential.Smoothing.Concatenation

def first (t : ℝ) := Real.smoothTransition (3*t)
def second (t : ℝ) := Real.smoothTransition (3*t-2)

theorem first_smooth : ContDiff ℝ ∞ first := by unfold first; fun_prop
theorem second_smooth : ContDiff ℝ ∞ second := by unfold second; fun_prop
theorem first_range (t : ℝ) : first t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem second_range (t : ℝ) : second t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem second_idle {t : ℝ} (h : t < 2/3) : second =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
  filter_upwards [gt_mem_nhds h] with x hx
  exact Real.smoothTransition.zero_of_nonpos (by linarith)
theorem first_done {t : ℝ} (h : 1/3 < t) : first =ᶠ[𝓝 t] (fun _ => (1:ℝ)) := by
  filter_upwards [lt_mem_nhds h] with x hx
  exact Real.smoothTransition.one_of_one_le (by linarith)

def motion (X Y : IncompressibleFlow) (t : ℝ) (p : Plane) :=
  Y.trajectory (second t) (X.trajectory (first t) p)

def field (X Y : IncompressibleFlow) (t : ℝ) (p : Plane) :=
  deriv first t • X.velocity (first t) p + deriv second t • Y.velocity (second t) p

theorem motion_smooth (X Y : IncompressibleFlow) : ContDiff ℝ ∞ (Function.uncurry (motion X Y)) :=
  Y.smoothTrajectory.comp ((second_smooth.comp contDiff_fst).prodMk
    (X.smoothTrajectory.comp ((first_smooth.comp contDiff_fst).prodMk contDiff_snd)))

theorem field_smooth (X Y : IncompressibleFlow) : ContDiff ℝ ∞ (Function.uncurry (field X Y)) := by
  have K (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (Z : IncompressibleFlow) :
      ContDiff ℝ ∞ (fun q : ℝ × Plane => deriv c q.1 • Z.velocity (c q.1) q.2) :=
    ((ContDiff.deriv' (n := ∞) (by simpa using hc)).comp contDiff_fst).smul
      (Z.smoothVelocity.comp ((hc.comp contDiff_fst).prodMk contDiff_snd))
  exact (K first first_smooth X).add (K second second_smooth Y)

theorem motion_deriv (X Y : IncompressibleFlow) (t : ℝ) (p : Plane) :
    HasDerivAt (fun s => motion X Y s p) (field X Y t (motion X Y t p)) t := by
  by_cases early : t < 2/3
  · have flat := second_idle early
    have agree : (fun s => motion X Y s p) =ᶠ[𝓝 t] (fun s => X.trajectory (first s) p) := by
      filter_upwards [flat] with s hs
      simp [motion,hs,Y.initial]
    have h := (X.solves _ (first_range t) p).scomp t
      ((first_smooth.differentiable (by decide)) t).hasDerivAt
    have dz : deriv second t = 0 := by rw [flat.deriv_eq]; simp
    simpa only [field,dz,zero_smul,add_zero,agree.eq_of_nhds] using h.congr_of_eventuallyEq agree
  · have flat := first_done (show (1:ℝ)/3 < t by linarith)
    have agree : (fun s => motion X Y s p) =ᶠ[𝓝 t]
        (fun s => Y.trajectory (second s) (X.trajectory 1 p)) := by
      filter_upwards [flat] with s hs
      simp [motion,hs]
    have h := (Y.solves _ (second_range t) (X.trajectory 1 p)).scomp t
      ((second_smooth.differentiable (by decide)) t).hasDerivAt
    have dz : deriv first t = 0 := by rw [flat.deriv_eq]; simp
    simpa only [field,dz,zero_smul,zero_add,agree.eq_of_nhds] using h.congr_of_eventuallyEq agree

theorem initial_motion (X Y : IncompressibleFlow) : motion X Y 0 = id := by
  funext p
  have h : second 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp [motion, first, h,X.initial,Y.initial, Real.smoothTransition.zero]

theorem endpoint_motion (X Y : IncompressibleFlow) (p : Plane) :
    motion X Y 1 p = Y.trajectory 1 (X.trajectory 1 p) := by
  have h1 : first 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have h2 : second 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  simp [motion,h1,h2]

theorem smooth_at_time (X : IncompressibleFlow) (t : ℝ) : ContDiff ℝ ∞ (X.trajectory t) :=
  X.smoothTrajectory.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun p : Plane => (t,p)))

theorem jacobian_motion (X Y : IncompressibleFlow) (t : ℝ) (p : Plane) :
    (fderiv ℝ (motion X Y t) p).toLinearMap.det = 1 := by
  have h := (((smooth_at_time Y (second t)).differentiable (by decide) (X.trajectory (first t) p)).hasFDerivAt.comp p
    ((smooth_at_time X (first t)).differentiable (by decide) p).hasFDerivAt).fderiv
  change (fderiv ℝ (Y.trajectory (second t) ∘ X.trajectory (first t)) p).toLinearMap.det = 1
  rw [h]
  change LinearMap.det ((fderiv ℝ (Y.trajectory (second t)) (X.trajectory (first t) p)).toLinearMap.comp (fderiv ℝ (X.trajectory (first t)) p).toLinearMap) = 1
  rw [LinearMap.det_comp,
    X.jacobian _ (first_range t),Y.jacobian _ (second_range t),one_mul]

def append (X Y : IncompressibleFlow) : IncompressibleFlow where
  velocity := field X Y
  trajectory := motion X Y
  smoothVelocity := field_smooth X Y
  smoothTrajectory := motion_smooth X Y
  periodic := by intro t p k; unfold field; rw [X.periodic,Y.periodic]
  equivariant := by intro t p k; unfold motion; rw [X.equivariant,Y.equivariant]
  initial := initial_motion X Y
  solves := fun t _ p => motion_deriv X Y t p
  jacobian := fun t _ p => jacobian_motion X Y t p
  preservesArea := fun t _ => (Y.preservesArea _ (second_range t)).comp (X.preservesArea _ (first_range t))

end Superexponential.Smoothing.Concatenation

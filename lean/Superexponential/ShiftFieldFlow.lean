import Superexponential.ShiftFieldStatic

/-!
# Lemma A.1 for shifts: the flow

The flow of the field of a shift is the measurable shear `X t x = x + t f(x₀) e₂`, with `f` the
profile of the shift. It moves only the second coordinate, so the field is constant along each
trajectory, the integral equation is immediate, and every `X t` preserves Lebesgue measure. Its
time-one map descends to the shift.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Superexponential

/-- The shear `X t x = x + t f(x₀) e₂`. -/
def shiftFlow (α β s : ℝ) (t : ℝ) (x : Plane) : Plane :=
  Smoothing.Shear.move (shiftProfile α β s) t x

theorem shiftFlow_apply (α β s t : ℝ) (x : Plane) :
    shiftFlow α β s t x = planePoint (x 0) (x 1 + t * shiftProfile α β s (x 0)) := by
  ext i; fin_cases i <;> simp [shiftFlow, Smoothing.Shear.move, Smoothing.Shear.velocity, planePoint,
    Smoothing.Shear.vertical, EuclideanSpace.single]

theorem shiftFlow_fst (α β s t : ℝ) (x : Plane) : shiftFlow α β s t x 0 = x 0 := by
  rw [shiftFlow_apply]; rfl

theorem project_shiftFlow_one (α β s : ℝ) (x : Plane) :
    project (shiftFlow α β s 1 x) = (Move.shift α β s).map (project x) := by
  classical
  rw [shiftFlow_apply]
  have h := project_mem_column_iff α β x
  simp only [Move.map]
  by_cases hc : project x ∈ column α β
  · rw [if_pos hc]
    have hf : shiftProfile α β s (x 0) = s := by
      unfold shiftProfile; rw [if_pos (h.mp hc)]
    rw [hf]
    simp [project, planePoint]
  · rw [if_neg hc]
    have hf : shiftProfile α β s (x 0) = 0 := by
      unfold shiftProfile; rw [if_neg (fun h' => hc (h.mpr h'))]
    rw [hf]
    simp [project, planePoint]

/-- Lemma A.1 for shifts, the flow: the shear is a regular Lagrangian flow of the field of the
shift, and its time-one map descends to the shift. -/
theorem shiftFieldFlow : ShiftFieldFlow := by
  intro α β s _ _
  have hmeas : Measurable (shiftProfile α β s) := measurable_shiftProfile α β s
  have hpres : ∀ t, MeasurePreserving (shiftFlow α β s t) volume volume := fun t =>
    Smoothing.Shear.preserves hmeas t
  refine ⟨shiftFlow α β s, ?_, Filter.Eventually.of_forall (project_shiftFlow_one α β s)⟩
  have hv : ∀ t x, (shiftField α β s ∘ project) (shiftFlow α β s t x) =
      shiftProfile α β s (x 0) • planePoint 0 1 := fun t x => by
    simp only [Function.comp, shiftField_project, shiftFlow_fst]
  refine ⟨fun t _ => (hpres t).measurable, fun x => ?_, Filter.Eventually.of_forall fun x t _ => ?_,
    ⟨fun _ => univ, fun _ => 1, monotone_const, fun _ => MeasurableSet.univ, iUnion_const _,
      fun _ => ENNReal.one_ne_top, fun _ t _ => ?_⟩⟩
  · refine Continuous.continuousOn ?_
    have : (fun t => shiftFlow α β s t x) =
        fun t => t • (shiftProfile α β s (x 0) • planePoint 0 1) + x := by
      funext t; ext i; fin_cases i <;> simp [shiftFlow_apply, planePoint]; ring
    rw [this]; fun_prop
  · simp only [hv]
    refine ⟨intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_const]
    ext i; fin_cases i <;> simp [shiftFlow_apply, planePoint]
  · rw [Measure.restrict_univ, (hpres t).map_eq, one_smul]

end Superexponential

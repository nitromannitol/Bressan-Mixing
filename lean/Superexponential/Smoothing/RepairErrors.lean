import Superexponential.Smoothing.Repair

/-! # Smooth endpoint approximation through a finite rearrangement schedule

Adapted from `lean/Bressan/RepairErrors.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
namespace Superexponential.Smoothing.Repair
open MeasureTheory Set
open scoped ENNReal symmDiff

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Each actual elementary endpoint agrees with its ideal endpoint outside
one measurable exceptional set. No control of the gradients of these maps
is required to compose their endpoint error budgets. -/
structure ApproxStage where
  ideal : X ≃ᵐ X
  actual : X ≃ᵐ X
  preservesIdeal : MeasurePreserving ideal μ μ
  preservesActual : MeasurePreserving actual μ μ
  exception : Set X
  measurableException : MeasurableSet exception
  agrees : ∀ x ∉ exception, actual x = ideal x

namespace ApproxStage
variable {μ}

def idealMap : List (ApproxStage μ) → X ≃ᵐ X
  | [] => MeasurableEquiv.refl X
  | s::ss => s.ideal.trans (idealMap ss)

def actualMap : List (ApproxStage μ) → X ≃ᵐ X
  | [] => MeasurableEquiv.refl X
  | s::ss => s.actual.trans (actualMap ss)

def missed : List (ApproxStage μ) → Set X
  | [] => ∅
  | s::ss => s.exception ∪ s.ideal ⁻¹' missed ss

def budget : List (ApproxStage μ) → ℝ≥0∞
  | [] => 0
  | s::ss => μ s.exception + budget ss

lemma measurable_missed (st : List (ApproxStage μ)) : MeasurableSet (missed st) := by
  induction st with
  | nil => exact MeasurableSet.empty
  | cons s ss ih => exact s.measurableException.union (s.ideal.measurable ih)

lemma preserves_idealMap (st : List (ApproxStage μ)) : MeasurePreserving (idealMap st) μ μ := by
  induction st with
  | nil => exact MeasurePreserving.id μ
  | cons s ss ih => exact ih.comp s.preservesIdeal

lemma preserves_actualMap (st : List (ApproxStage μ)) : MeasurePreserving (actualMap st) μ μ := by
  induction st with
  | nil => exact MeasurePreserving.id μ
  | cons s ss ih => exact ih.comp s.preservesActual

theorem missed_le (st : List (ApproxStage μ)) : μ (missed st) ≤ budget st := by
  induction st with
  | nil => simp [missed,budget]
  | cons s ss ih =>
    calc
      _ ≤ μ s.exception + μ (s.ideal ⁻¹' missed ss) := measure_union_le _ _
      _ = μ s.exception + μ (missed ss) := by rw [s.preservesIdeal.measure_preimage_equiv]
      _ ≤ _ := add_le_add le_rfl ih

theorem equal_off_missed (st : List (ApproxStage μ)) (x : X) (hx : x ∉ missed st) :
    actualMap st x = idealMap st x := by
  induction st generalizing x with
  | nil => rfl
  | cons s ss ih =>
    change actualMap ss (s.actual x) = idealMap ss (s.ideal x)
    rw [s.agrees x (fun h => hx (Or.inl h))]
    exact ih _ (fun h => hx (Or.inr h))

lemma measure_image_equiv {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) (D : Set X) :
    μ (e '' D) = μ D := by
  rw [← he.measure_preimage_equiv (e '' D)]
  congr 1
  exact e.injective.preimage_image D

/-- Twice the sum of the per-operation error areas controls the final
symmetric difference for every initial color, even without regularity of
its boundary. -/
theorem final_color_error (st : List (ApproxStage μ)) (C : Set X) :
    μ ((idealMap st '' C) ∆ (actualMap st '' C)) ≤ 2 * budget st := by
  let D := missed st
  have sub : (idealMap st '' C) ∆ (actualMap st '' C) ⊆
      (idealMap st '' D) ∪ (actualMap st '' D) := by
    intro z hz
    rcases Set.mem_symmDiff.mp hz with ⟨⟨x,hx,rfl⟩, hn⟩ | ⟨⟨x,hx,rfl⟩,hn⟩
    · left
      refine ⟨x,?_,rfl⟩
      by_contra h
      exact hn ⟨x,hx,equal_off_missed st x h⟩
    · right
      refine ⟨x,?_,rfl⟩
      by_contra h
      exact hn ⟨x,hx,(equal_off_missed st x h).symm⟩
  calc
    _ ≤ _ := measure_mono sub
    _ ≤ μ (idealMap st '' D) + μ (actualMap st '' D) := measure_union_le _ _
    _ = μ D + μ D := by rw [measure_image_equiv (preserves_idealMap st),
                              measure_image_equiv (preserves_actualMap st)]
    _ ≤ _ := by rw [two_mul]; exact add_le_add (missed_le st) (missed_le st)

end ApproxStage
end Superexponential.Smoothing.Repair

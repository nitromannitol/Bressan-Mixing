import TwoThirds.Statements
import Superexponential.AppendixProof
import Superexponential.Ambrosio.Shift

/-!
# Ambrosio's Theorems 6.4 and 6.6 for the shift

The shift `Move.shift α β s` of the paper moves the column `[α, β]` down by `s`; it is
`Superexponential.Move.shift α β (-s)` (`AmbrosioShift_map_eq`), and the field of its Lemma A.1
(`lemma_A_1_shift`, through `Superexponential.movesAreFlows_of_fields`) is
`Superexponential.shiftField α β (-s)`. From Superexponential's `shiftUniqueness` and
`shiftStability`:

* `shift_uniqueness`: every regular Lagrangian flow of this field has the shift as its time-one map,
  almost everywhere;
* `shift_stability`: the time-one maps of the flows of the mollified field converge in measure to
  the shift (`Superexponential.Ambrosio.MollifiedFlowsConverge`);
* `shift_stability_rlf`: they converge to the time-one map of any regular Lagrangian flow of it.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus Plane column project shiftField IsRegularLagrangianFlow)
open Superexponential.Ambrosio (MollifiedFlowsConverge)

/-- Our shift by `s` is Superexponential's shift by `-s`. -/
theorem AmbrosioShift_map_eq (α β s : ℝ) (z : TwoTorus) :
    Superexponential.Move.map (.shift α β (-s)) z = (Move.shift α β s).map z := by
  by_cases hc : z ∈ column α β
  · simp only [Superexponential.Move.map, Move.map, if_pos hc, down]
    rw [show (((-s : ℝ)) : UnitAddCircle) = -(s : UnitAddCircle) from rfl, ← sub_eq_add_neg]
  · simp only [Superexponential.Move.map, Move.map, if_neg hc]

/-- Lemma A.1 for the shift with the field named: `shiftField α β (-s)`, the field that
`lemma_A_1_shift` uses (`Superexponential.movesAreFlows_of_fields`). -/
theorem AmbrosioShift_flow (α β s : ℝ) (hv : (Move.shift α β s).Valid) :
    ∃ X : ℝ → Plane → Plane, IsRegularLagrangianFlow (shiftField α β (-s) ∘ project) X ∧
      ∀ᵐ x, project (X 1 x) = (Move.shift α β s).map (project x) := by
  obtain ⟨h₁, h₂⟩ := hv
  obtain ⟨X, hX, h1⟩ := Superexponential.shiftFieldFlow α β (-s) h₁ h₂
  refine ⟨X, hX, ?_⟩
  filter_upwards [h1] with x hx
  rw [hx, AmbrosioShift_map_eq]

/-- Ambrosio's Theorem 6.4 for a valid shift: every regular Lagrangian flow of its field has the
shift as its time-one map, almost everywhere. -/
theorem shift_uniqueness (α β s : ℝ) (hv : (Move.shift α β s).Valid) (X : ℝ → Plane → Plane)
    (hX : IsRegularLagrangianFlow (shiftField α β (-s) ∘ project) X) :
    ∀ᵐ x, project (X 1 x) = (Move.shift α β s).map (project x) := by
  obtain ⟨h₁, h₂⟩ := hv
  filter_upwards [Superexponential.Ambrosio.shiftUniqueness α β (-s) h₁ h₂ X hX] with x hx
  rw [hx, AmbrosioShift_map_eq]

/-- Ambrosio's Theorem 6.6 for a valid shift, under mollification: the time-one maps of the flows
of the mollified field converge in measure to the shift. -/
theorem shift_stability (α β s : ℝ) (hv : (Move.shift α β s).Valid) :
    MollifiedFlowsConverge (shiftField α β (-s) ∘ project)
      (fun x => (Move.shift α β s).map (project x)) := by
  obtain ⟨h₁, h₂⟩ := hv
  exact (Superexponential.Ambrosio.shiftStability α β (-s) h₁ h₂).congr_ae
    (Filter.Eventually.of_forall fun x => AmbrosioShift_map_eq α β s (project x))

/-- Stability in the form the paper uses: the time-one maps of the flows of the mollified field
converge in measure to the time-one map of any regular Lagrangian flow of the field. -/
theorem shift_stability_rlf (α β s : ℝ) (hv : (Move.shift α β s).Valid) {X : ℝ → Plane → Plane}
    (hX : IsRegularLagrangianFlow (shiftField α β (-s) ∘ project) X) :
    MollifiedFlowsConverge (shiftField α β (-s) ∘ project) (fun x => project (X 1 x)) :=
  (shift_stability α β s hv).congr_ae ((shift_uniqueness α β s hv X hX).mono fun _ hx => hx.symm)

end TwoThirds

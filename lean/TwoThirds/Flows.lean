import TwoThirds.Statements
import Superexponential.AppendixProof

/-!
# Lemma A.1 for the shift

The shift `Move.shift α β s` of the paper moves the column `[α, β]` down by `s`. It is the shift
`Superexponential.Move.shift α β (-s)` of `Superexponential`, which moves the column up by `-s`.
So Lemma A.1 for it follows from `Superexponential.movesAreFlows`, whose bound is
`8 · 2|s| ≤ 16 · 2|s|` (tex line 441).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus Plane column project)

/-- Lemma A.1 for a valid shift. -/
theorem lemma_A_1_shift (α β s : ℝ) (hμ : (Move.shift α β s).Valid) :
    ∃ v : TwoTorus → Plane,
      Measurable v ∧ (∃ B, ∀ z, ‖v z‖ ≤ B) ∧ Superexponential.DivergenceFree v ∧
        Superexponential.totalVariation v ≤ ENNReal.ofReal (16 * (Move.shift α β s).cost) ∧
        ∃ X : ℝ → Plane → Plane, Superexponential.IsRegularLagrangianFlow (v ∘ project) X ∧
          ∀ᵐ p, project (X 1 p) = (Move.shift α β s).map (project p) := by
  obtain ⟨v, hm, hb, hd, htv, X, hX, h1⟩ :=
    Superexponential.movesAreFlows (.shift α β (-s)) (by exact hμ)
  refine ⟨v, hm, hb, hd, htv.trans (ENNReal.ofReal_le_ofReal ?_), X, hX, ?_⟩
  · simp only [Superexponential.Move.cost, Move.cost, abs_neg]
    nlinarith [abs_nonneg s]
  · filter_upwards [h1] with p hp
    rw [hp]
    by_cases hc : project p ∈ column α β
    · simp only [Superexponential.Move.map, Move.map, if_pos hc, down]
      rw [show (((-s : ℝ)) : UnitAddCircle) = -(s : UnitAddCircle) from rfl, ← sub_eq_add_neg]
    · simp only [Superexponential.Move.map, Move.map, if_neg hc]

end TwoThirds

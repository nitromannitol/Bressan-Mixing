import TwoThirds.HalfFlowReg

/-!
# Lemma A.1 for the half turn

`lemma_A_1_half`: the conclusion of `lemma_A_1_statement` for a valid half turn
`Move.half x y w h`: the field `halfField` (tex 443) is measurable, bounded by `2 max(w, h)`,
divergence-free, of total variation at most `16 max(w, h)² = 16 · cost`, and the flow `halfFlow` is
a regular Lagrangian flow of it whose time-one map is the half turn (at every point).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus Plane project DivergenceFree totalVariation IsRegularLagrangianFlow)

/-- Lemma A.1 for the half turn. -/
theorem lemma_A_1_half (x y w h : ℝ) (hv : (Move.half x y w h).Valid) :
    ∃ v : TwoTorus → Plane, Measurable v ∧ (∃ B, ∀ z, ‖v z‖ ≤ B) ∧ DivergenceFree v ∧
      totalVariation v ≤ ENNReal.ofReal (16 * (Move.half x y w h).cost) ∧
      ∃ X : ℝ → Plane → Plane, IsRegularLagrangianFlow (v ∘ project) X ∧
        ∀ᵐ p, project (X 1 p) = (Move.half x y w h).map (project p) :=
  lemma_A_1_half_of_compression halfFlowCompression x y w h hv

end TwoThirds

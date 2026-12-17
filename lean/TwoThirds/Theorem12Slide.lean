import TwoThirds.MovesRealize
import TwoThirds.InjRepair

/-!
# Theorem 1.2 from Proposition 1.3 and the slide case of the realization

`theorem_1_2_of_slide` is conditional. It proves Theorem 1.2 from two hypotheses:
`proposition_1_3_statement`, and the approximate realization of every valid slide at a fixed
constant times its cost. Of the hypotheses of `theorem_1_2_of_realization`, `InjectiveRepair` is
proved (`injectiveRepair`), and `ApproxCompose` follows from the slide case (`approxCompose_of_slide`),
because the shift and the half turn are realizable (`shift_realizable`, `half_realizable`).
-/

namespace TwoThirds

/-- Theorem 1.2 from Proposition 1.3 and the realizability of every valid slide. -/
theorem theorem_1_2_of_slide (hP : proposition_1_3_statement)
    (hslide : ∃ C > (0 : ℝ), ∀ (x y W h a : ℝ) (cw : Bool), (Move.slide x y W h a cw).Valid →
      MoveRealizable C (Move.slide x y W h a cw)) :
    theorem_1_2_statement :=
  theorem_1_2_of_realization hP (approxCompose_of_slide hslide) injectiveRepair

end TwoThirds

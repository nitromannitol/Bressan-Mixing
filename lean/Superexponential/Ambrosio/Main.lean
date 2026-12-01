import Superexponential.Ambrosio.Assembly
import Superexponential.Ambrosio.Shift
import Superexponential.Ambrosio.Mollify
import Superexponential.Ambrosio.FlowOfField
import Superexponential.Ambrosio.Descend
import Superexponential.Ambrosio.MovesContinuous
import Superexponential.ShiftFieldStatic
import Superexponential.ShiftFieldFlow
import Superexponential.TurnField
import Superexponential.AppendixProof
import Superexponential.Discrete
import Superexponential.Ambrosio.TurnStabilityProof
import Superexponential.Ambrosio.TurnUniqueMain

/-!
# Theorem 1.2, proved the way Appendix A proves it

`main_of_ambrosio` (in `Assembly.lean`) deduces Theorem 1.2 from Proposition 1.3 and the
hypotheses collected in `AppendixA`. This file discharges them: Proposition 1.3 is General A's
`discrete`; Lemma A.1 is General B's `shiftFieldStatic`, `turnFieldStatic`, `shiftFieldFlow` and
`turnFieldFlow`; the special cases of Ambrosio's theorems and the facts about mollification, smooth
flows and the moves are proved in this directory.
-/

namespace Superexponential.Ambrosio

/-- Theorem 1.2 the way Appendix A proves it, from the two statements about the turn that are not
yet discharged in this file: the uniqueness and stability of regular Lagrangian flows for its field. -/
theorem main_of_turn (hTU : TurnUniqueness) (hTS : TurnStability) : Main :=
  main_of_ambrosio
    { shiftStatic := shiftFieldStatic
      turnStatic := turnFieldStatic
      shiftFlow := shiftFieldFlow
      turnFlow := turnFieldFlow
      shiftUnique := shiftUniqueness
      turnUnique := hTU
      shiftStable := shiftStability
      turnStable := hTS
      mollifySmooth := mollifySmooth
      mollifyDiv := mollifyDivergenceFree
      mollifyCost := mollifyCost
      flows := flowsOfFields
      descend := flowsDescend
      movesArea := movesPreserveArea
      movesCont := movesContinuousInMeasure }
    discrete

/-- **Theorem 1.2, proved the way Appendix A proves it**: from Proposition 1.3 (General A), Lemma
A.1 (General B), and the special cases of Ambrosio's existence, uniqueness and stability theorems
for the fields of the moves, by mollifying the fields in space and running the flows one after
another (the paper applies Ambrosio's theorems once to the time-dependent field; here they are
applied move by move and the flows are composed, see `main_of_ambrosio`). Compare General B's
`Superexponential.main`, which realizes each move by a smooth flow directly. -/
theorem main_ambrosio : Main := main_of_turn turnUniqueness turnStability

end Superexponential.Ambrosio

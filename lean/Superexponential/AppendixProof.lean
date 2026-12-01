import Superexponential.ShiftFieldStatic
import Superexponential.ShiftFieldFlow
import Superexponential.TurnField
import Superexponential.TurnFlow
import Superexponential.TurnFlowPlane
import Superexponential.TurnFlowRegular

/-!
# Lemma A.1

Lemma A.1 (`l.turn`), `movesAreFlows`: every valid shift and every valid turn is, almost
everywhere, the time-one map of a regular Lagrangian flow of a bounded divergence-free vector field
on the torus with `|Dv|(𝕋²)` at most `8` times the cost of the move. It combines the static
properties of the fields (`shiftFieldStatic`, `turnFieldStatic`) with their flows
(`shiftFieldFlow`, and `turnFieldFlow`, from the compression bound of the explicit turn flow).
-/

namespace Superexponential

/-- The field of a turn has a regular Lagrangian flow whose time-one map is the turn. -/
theorem turnFieldFlow : TurnFieldFlow :=
  turnFieldFlow_of_compression
    (TurnFlowPlane.turnFlowCompression_of_centered centeredTurnFlowRegular)

/-- Lemma A.1 (`l.turn`). -/
theorem movesAreFlows : MovesAreFlows :=
  movesAreFlows_of_fields shiftFieldStatic shiftFieldFlow turnFieldStatic turnFieldFlow

end Superexponential

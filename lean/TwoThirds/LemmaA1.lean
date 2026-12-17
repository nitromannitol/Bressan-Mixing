import TwoThirds.Flows
import TwoThirds.FlowHalf
import TwoThirds.FlowSlideFlow5

/-!
# Lemma A.1

Lemma A.1 for every valid move, from its three cases: the shift (`lemma_A_1_shift`), the half turn
(`lemma_A_1_half`) and the slide (`lemma_A_1_slide`).
-/

namespace TwoThirds

/-- **Lemma A.1** (`l.moves`). -/
theorem lemma_A_1 : lemma_A_1_statement := by
  intro μ hμ
  cases μ with
  | shift α β s => exact lemma_A_1_shift α β s hμ
  | half x y w h => exact lemma_A_1_half x y w h hμ
  | slide x y W h a cw => exact lemma_A_1_slide x y W h a cw hμ

end TwoThirds

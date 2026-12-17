import TwoThirds.PermuteBits3
import TwoThirds.CollectFinal

/-!
# Lemma 2.2(b)

Lemma 2.2(b) from Lemma 2.2(a) (`lemma_2_2_a`) and the reduction `lemma_2_2_b_of_a`.
-/

namespace TwoThirds

/-- **Lemma 2.2(b)** (`l.permute`). -/
theorem lemma_2_2_b : lemma_2_2_b_statement := lemma_2_2_b_of_a lemma_2_2_a

end TwoThirds

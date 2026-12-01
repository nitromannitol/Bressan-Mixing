import Superexponential.Section2

/-!
# Proposition 1.3 (`p.discrete`)

We may assume that `n` is even: for `n ≥ 1` we use the even aspect ratio `2n`. Properties (a)_1
and (c)_1 for `D = 𝕋²` (the column of level `J` with left edge `0`) show that `refine(𝕋²)` carries
`A = A_1` to `A_{h_min}` up to a null set, with `h_min = (2n)^{-J} ≤ n^{-J}`, at cost at most
`2n + 23J ≤ 23(n + J)`.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace Superexponential

/-- **Proposition 1.3** (`p.discrete`). -/
theorem discrete : Discrete := by
  sorry

end Superexponential

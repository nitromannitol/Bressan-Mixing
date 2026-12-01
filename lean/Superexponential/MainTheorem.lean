import Superexponential.Deduction
import Superexponential.SmoothMovesMain
import Superexponential.ComposeInjective
import Superexponential.Chord

/-!
# Theorem 1.2

Theorem 1.2 (`t.main`) follows from Proposition 1.3 (`p.discrete`): the proof of Appendix A,
`main_of_steps`, with its three steps `smoothRealization`, `composeInjective` and
`chordEstimate`.
-/

namespace Superexponential

/-- Theorem 1.2 (`t.main`) follows from Proposition 1.3 (`p.discrete`). -/
theorem main_of_discrete : Discrete → Main :=
  main_of_steps smoothRealization composeInjective chordEstimate

end Superexponential

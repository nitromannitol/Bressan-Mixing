import Superexponential.Discrete
import Superexponential.MainTheorem

/-!
# Theorem 1.2

Theorem 1.2 (`t.main`) of the paper: Proposition 1.3 (`discrete`, Section 2) and the deduction of
Appendix A (`main_of_discrete`).
-/

namespace Superexponential

/-- Theorem 1.2 (`t.main`). -/
theorem main : Main := main_of_discrete discrete

end Superexponential

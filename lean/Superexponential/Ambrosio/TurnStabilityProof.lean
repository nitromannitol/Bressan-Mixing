import Superexponential.Ambrosio.TurnStability
import Superexponential.Ambrosio.TurnHamiltonian

/-!
# Stability of the turn under mollification

Ambrosio's Theorem 6.6 for the field of a turn: the phase–action argument of `TurnStability.lean`
(C-w3), with the near-conservation of the Hamiltonian by the mollified flow from
`TurnHamiltonian.lean` (C-w2).
-/

namespace Superexponential.Ambrosio

/-- **Stability for the turn field**: the time-one maps of the flows of the mollified turn fields
converge in measure to the turn. -/
theorem turnStability : TurnStability :=
  Turn.turnStability_of_hamiltonian fun _ _ _ ccw h₀ h₁ => Turn.hamiltonianConserved ccw h₀ h₁

end Superexponential.Ambrosio

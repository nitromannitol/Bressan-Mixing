import SuperexponentialChallenge.Statement

-- A verbatim copy of `Superexponential/Torus.lean`, without its import, for the
-- comparator challenge `SuperexponentialChallenge.lean`. It depends only on Mathlib.

/-!
# The projection of the plane onto the torus

The flows of `Superexponential.Statement` live on the plane and are `ℤ²`-periodic; the moves live
on the torus. The projection `project : Plane → TwoTorus` relates the two.
-/

noncomputable section

namespace Superexponential

/-- The projection of the plane onto the torus, `p ↦ p mod ℤ²`. -/
def project (p : Plane) : TwoTorus := ((p 0 : UnitAddCircle), (p 1 : UnitAddCircle))

end Superexponential

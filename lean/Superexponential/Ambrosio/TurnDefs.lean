import Superexponential.Ambrosio.Statements
import Superexponential.Torus

/-!
# Stability of the turn under mollification: definitions

Notation of the proof of `TurnStability` (see `TurnStability.lean`). Everything lives in the
coordinates `y = x - c̃` centered at the lift `c̃ = (a₁ + ℓ/2, a₂ + ℓ/2)` of the center of the square.

* `sup y = max |y₀| |y₁|`, the action `R`.
* `squareField σ ℓ y`, the field of the turn in centered coordinates (`σ = ±1`).
* `rot σ y = (-σ y₁, σ y₀)`, the quarter turn.
* `phaseAngle y`, `phase y = exp (2πi Θ(y))`: the normalized arc length along the square `{R = R y}`.
* `liftCenter`, `hamiltonian`: the lift of the center and `H(x) = min (dist (project x) c, ℓ/2) ^ 2`.
* `HamiltonianConserved`: the statement of part B, the mollified flow nearly conserves `H`.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Superexponential.Ambrosio.Turn

/-- The sign `σ = ±1` of a turn. -/
def sgn (ccw : Bool) : ℝ := if ccw then 1 else -1

/-- The action `R(y) = max |y₀| |y₁|`. -/
def sup (y : Plane) : ℝ := max |y 0| |y 1|

/-- The lift `c̃ = (a₁ + ℓ/2, a₂ + ℓ/2)` of the center of the square. -/
def liftCenter (a₁ a₂ ℓ : ℝ) : Plane := WithLp.toLp 2 ![a₁ + ℓ / 2, a₂ + ℓ / 2]

/-- The point `(s, t)` of the plane. -/
def vec (s t : ℝ) : Plane := WithLp.toLp 2 ![s, t]

/-- The field of the turn in centered coordinates. -/
def squareField (σ ℓ : ℝ) (y : Plane) : Plane :=
  if max |y 0| |y 1| < ℓ / 2 then
    if |y 1| < |y 0| then vec 0 (σ * (2 * y 0)) else vec (σ * (-(2 * y 1))) 0
  else 0

/-- The quarter turn `(y₀, y₁) ↦ (-σ y₁, σ y₀)`. -/
def rot (σ : ℝ) (y : Plane) : Plane := vec (-(σ * y 1)) (σ * y 0)

/-- The normalized arc length `Θ(y)` along the square `{R = R y}`, counterclockwise from the point
`(R, 0)`, modulo `1`: `y₁/(8 y₀)` on the right, `1/4 - y₀/(8 y₁)` on the top,
`1/2 + y₁/(8 y₀)` on the left, `3/4 - y₀/(8 y₁)` on the bottom. -/
def phaseAngle (y : Plane) : ℝ :=
  if |y 1| ≤ |y 0| then (if 0 < y 0 then 0 else 1 / 2) + y 1 / (8 * y 0)
  else (if 0 < y 1 then 1 / 4 else 3 / 4) - y 0 / (8 * y 1)

/-- The phase `E(y) = exp (2πi Θ(y))`. -/
def phase (y : Plane) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (phaseAngle y : ℂ))

/-- The Hamiltonian `H(x) = min (dist (project x) c, ℓ/2) ^ 2`, periodic in `x`. -/
def hamiltonian (a₁ a₂ ℓ : ℝ) (x : Plane) : ℝ :=
  min (dist (project x) (turnCenter a₁ a₂ ℓ)) (ℓ / 2) ^ 2

/-- Part B: along every flow of a mollified turn field, `H` is conserved up to `2 ℓ δ` on `[0, 1]`. -/
def HamiltonianConserved (a₁ a₂ ℓ : ℝ) (ccw : Bool) : Prop :=
  ∀ δ > (0 : ℝ), ∀ φ : ℝ → Plane → Plane,
    IsFlow (mollify δ (turnField a₁ a₂ ℓ ccw ∘ project)) φ →
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
        |hamiltonian a₁ a₂ ℓ (φ t x) - hamiltonian a₁ a₂ ℓ x| ≤ 2 * ℓ * δ

end Superexponential.Ambrosio.Turn

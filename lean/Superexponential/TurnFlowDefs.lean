import Superexponential.AppendixFields

/-!
# The flow of the field of a turn

In the coordinates `y` centered at the center of the square, the field of a counterclockwise turn
moves a point with `r = max(|y₁|, |y₂|) < ℓ/2` counterclockwise along the boundary of the square
`{max(|·₁|, |·₂|) = r}` at speed `2r`. We parametrize the boundary of the square `[-1, 1]²` by arc
length, `squarePath w = (edge w, edge (w - 2))`, starting from `(1, 0)` at `w = 0`, where `edge` is
the `8`-periodic trapezoid wave `w ↦ max(-1, min(1, 2 - |w|))` near `0`; the formula below is valid
for `|w| ≤ 12`. A point `y ≠ 0` is `r • squarePath (squareAngle y)` with `squareAngle y ∈ [-1, 7)`,
and its position at time `t` is `r • squarePath (squareAngle y + 2σt)`, `σ = ±1`. Since
`squarePath (w + 2)` is the quarter turn of `squarePath w`, at time one the point has turned by a
quarter turn.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential

/-- The clamp of `x` to `[-1, 1]`. -/
def unitClamp (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- The first coordinate of the arclength parametrization of the boundary of `[-1, 1]²`, an
`8`-periodic trapezoid wave on `[-12, 12]`. -/
def edge (w : ℝ) : ℝ :=
  unitClamp (2 - |w + 8|) + unitClamp (2 - |w|) + unitClamp (2 - |w - 8|) + 2

/-- The arclength parametrization of the boundary of `[-1, 1]²`, counterclockwise, with
`squarePath 0 = (1, 0)`. -/
def squarePath (w : ℝ) : ℝ × ℝ := (edge w, edge (w - 2))

/-- The `∞`-norm `max(|y₁|, |y₂|)`. -/
def supNorm (y : ℝ × ℝ) : ℝ := max |y.1| |y.2|

/-- The parameter in `[-1, 7)` of the point `y / supNorm y` of the boundary of `[-1, 1]²`. -/
def squareAngle (y : ℝ × ℝ) : ℝ :=
  if |y.2| < |y.1| then (if 0 < y.1 then y.2 / supNorm y else 4 - y.2 / supNorm y)
  else (if 0 < y.2 then 2 - y.1 / supNorm y else 6 + y.1 / supNorm y)

/-- The flow at time `t` of the turn field, in centered coordinates: the points of the open square
of half-side `ℓ/2` move along the boundaries of the concentric squares at speed `2r`,
counterclockwise if `ccw`; the other points are fixed. -/
def centeredTurnFlow (ℓ : ℝ) (ccw : Bool) (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  if supNorm y < ℓ / 2 then
    supNorm y • squarePath (squareAngle y + (if ccw then 2 * t else -(2 * t)))
  else y

/-- The flow of the turn field on the plane: `x + (Y(t, y) - y)` with `y` the centered
coordinate of `x`. -/
def turnFlow (a₁ a₂ ℓ : ℝ) (ccw : Bool) (t : ℝ) (x : Plane) : Plane :=
  let y := centered (turnCenter a₁ a₂ ℓ) (project x)
  let Y := centeredTurnFlow ℓ ccw t y
  x + WithLp.toLp 2 ![Y.1 - y.1, Y.2 - y.2]

/-- The flow of the turn field at a time `t ∈ [0, 1]` compresses Lebesgue measure on the centered
cell `[-1/2, 1/2)²` by a factor at most nine: on each of nine measurable pieces of the cell (the
complement of the open square, and the parts of its four triangles before and after their corner)
it is an affine map of determinant one. -/
def CenteredTurnFlowRegular : Prop :=
  ∀ (ℓ : ℝ) (ccw : Bool), 0 < ℓ → ℓ ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ B : Set (ℝ × ℝ),
    MeasurableSet B →
      volume (centeredTurnFlow ℓ ccw t ⁻¹' B ∩ (Ico (-(1/2) : ℝ) (1/2) ×ˢ Ico (-(1/2) : ℝ) (1/2))) ≤
        9 * volume B

/-- The flow of the turn field on the plane at a time `t ∈ [0, 1]` compresses Lebesgue measure by a
factor at most nine. (Each cell `c + n + [-1/2, 1/2)²`, with `c` the center of the square, is mapped
into itself, by a translate of `centeredTurnFlow`.) -/
def TurnFlowCompression : Prop :=
  ∀ (a₁ a₂ ℓ : ℝ) (ccw : Bool), 0 < ℓ → ℓ ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ B : Set Plane,
    MeasurableSet B → volume (turnFlow a₁ a₂ ℓ ccw t ⁻¹' B) ≤ 9 * volume B

end Superexponential

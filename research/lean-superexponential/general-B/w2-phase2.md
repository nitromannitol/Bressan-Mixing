# Task B-w2, Phase 2: the turn field has a regular Lagrangian flow that turns the square

(Replaces the Phase 2 paragraph of `w2-task.md`; the rules of `common.md` still apply. Report in
`w2-report.md`.)

## Goal

In new files `lean/Superexponential/TurnFlow.lean` (and `TurnFlow*.lean` if needed) prove
```lean
theorem turnFieldFlow : TurnFieldFlow
```
(fixed statement in `lean/Superexponential/AppendixFields.lean`; read `lean/Superexponential/Appendix.lean` for
`IsRegularLagrangianFlow`). Use the fixed definitions of `lean/Superexponential/TurnFlowDefs.lean`
(do not edit it): `edge`, `squarePath w = (edge w, edge (w - 2))`, `supNorm`, `squareAngle`,
`centeredTurnFlow ℓ ccw t y = supNorm y • squarePath (squareAngle y ± 2t)` inside the open square
`supNorm y < ℓ/2` and `y` outside, and `turnFlow a₁ a₂ ℓ ccw t x = x + (Y - y)` with
`y = centered (turnCenter a₁ a₂ ℓ) (project x)` and `Y = centeredTurnFlow ℓ ccw t y`.
Take `X := turnFlow a₁ a₂ ℓ ccw`. (A numerical check confirms: `Y(0, y) = y`, `Y(1, y)` is the
quarter turn of `y` inside the square, and `∂ₜY = turnField` in centered coordinates for generic
`t`.)

## Route

1. `squarePath`. `edge` is continuous. For `|w| < 12` not an odd integer,
   `HasDerivAt squarePath (tangent (squarePath w)) w` where
   `tangent p = if |p.2| < |p.1| then (0, p.1) else (-p.2, 0)` (on the sides `x = ±1` the path moves
   vertically with velocity `(0, ±1)`, on `y = ±1` horizontally with velocity `(∓1, 0)`; prove it
   on each open interval `(2k-1, 2k+1)`, where `edge` is affine, via `HasDerivAt.congr_of_eventuallyEq`).
   `supNorm (squarePath w) = 1` for `|w| ≤ 12`, and `squarePath (w + 2) = (-(squarePath w).2, (squarePath w).1)`
   for `-10 ≤ w ≤ 10`.
2. `squareAngle`. For `y ≠ 0`, `squareAngle y ∈ [-1, 7)` and `supNorm y • squarePath (squareAngle y) = y`.
3. Centered flow. `supNorm (Y t y) = supNorm y` for `t ∈ [0,1]` (so trajectories stay in the
   square), `Y 0 y = y`, `Y 1 y` is the quarter turn `(-y₂, y₁)` (ccw) or `(y₂, -y₁)` (cw) inside the
   square. The field in centered coordinates at `r • squarePath w` (with `0 < r < ℓ/2`) is
   `±2 r • tangent (squarePath w)`: this is how `turnField` is defined.
4. `centered (turnCenter …) (project (turnFlow … t x)) = Y t y`, because `Y t y ∈ (-1/2, 1/2)²`
   (`|Yᵢ| ≤ supNorm Y < ℓ/2 ≤ 1/2`) and `project (x + (Y - y)) - c = (y + (Y - y) : torus)`. So the
   field along the trajectory is `turnField (project (X τ x)) = toPlane (∂ₜ Y τ y)` for all but
   finitely many `τ` (the corner times, where `squareAngle y ± 2τ` is an odd integer).
5. `solves`: for every `x` (not only almost every), the fundamental theorem of calculus with
   countably many exceptional points (`MeasureTheory.integral_eq_of_hasDerivWithinAt_off_countable_of_le`
   or `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`; search Mathlib for
   `off_countable`). `IntervalIntegrable`: the integrand is bounded and measurable.
6. `measurable`, `continuousOn`: compositions of measurable/continuous maps (`AddCircle.measurableEquivIco`
   for `centered`); for fixed `x`, `t ↦ turnFlow … t x` is continuous since `squarePath` is.
7. Time one: `project x ∈ square a₁ a₂ ℓ ↔ supNorm (centered (turnCenter a₁ a₂ ℓ) (project x)) < ℓ/2`
   (for `0 < ℓ ≤ 1`), and then `project (X 1 x) = (Move.turn a₁ a₂ ℓ ccw).map (project x)` for every `x`.
8. `regular`: take `A h` = the union of the cells `c + n + [-1/2, 1/2)²` with `|n₁|, |n₂| ≤ h`
   (`c = (a₁ + ℓ/2, a₂ + ℓ/2)`), `C h = 9 (2h+1)²`. On the cell `c + n + [-1/2,1/2)²`,
   `turnFlow t x = c + n + Y t (x - c - n)`, and `Y t` is, on each of 9 measurable pieces of the
   centered cell, an affine map of determinant one: outside the open square, the identity; in the
   triangle `|y₂| < y₁` before the corner (`squareAngle y + 2t < 1`), `(y₁, y₂ + 2t y₁)`; after it,
   `(2y₁ - y₂ - 2t y₁, y₁)`; similarly in the other three triangles (for cw, the mirror pieces). So
   `vol(X t ⁻¹' B ∩ A h) ≤ ∑_{cells, pieces} vol(L⁻¹' B) = C h · vol B` (affine maps of determinant
   one preserve Lebesgue measure: `MeasureTheory.Measure.addHaar_preimage_linearMap`,
   `measure_preimage_add`). If this is the last part left, report before spending long on it.

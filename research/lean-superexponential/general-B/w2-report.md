# w2 report

## Phase 1 — DONE (builds, no sorry/axiom; `#print axioms` = propext, Classical.choice, Quot.sound)

`theorem Superexponential.smoothRealization : SmoothRealization` in `lean/Superexponential/SmoothMovesMain.lean`.

Files (namespace `Superexponential.SmoothMoves`, all import only Mathlib + own files):
- `SmoothMoves.lean`: `Realizes f η price` (flow X, measure-preserving equivalence Φ, exceptional G with area ≤ η, Φ = f off G, cost ≤ price); `Realizes.comp` (concatenate flows), `.conj` (conjugate by translation of the torus, `translateFlow`, `translateFlow_cost`), `.mono`, `.congr`, `realizes_id`; turns: `realizes_cw`, `realizes_ccw` (three cw turns), `realizes_turn` (any new `Move.turn a₁ a₂ ℓ ccw`, cost ≤ 384π ℓ²).
- `SmoothMovesShift.lean`: `realizes_of_inverse`, `Realizes.congr_off`, `realizes_strip` (from `Speed.strip_speed`), `realizes_shift` (any `Move.shift α β s`, `α ≤ β ≤ α+1`, cost 2|s|; the column and open strip differ by two circles of area zero).
- `SmoothMovesMain.lean`: `realizes_move`, `realizes_compose` (induction on the list, η halved), `smoothRealization` with C = 384π.

## Phase 2 — started

Phase 2 (from `w2-phase2.md`, with `CenteredTurnFlowRegular` taken as hypothesis: target `turnFieldFlow_of_regular`).
Progress (files `lean/Superexponential/TurnFlowPath.lean`, `TurnFlowCentered.lean`, compile, a few cosmetic linter warnings to clean):
- `TurnFlowPath`: `edge` on the six affine pieces, `squarePath` pieces, `supNorm_squarePath` (w ∈ [-3,9]), `squarePath_add_two` (quarter turn), `hasDerivAt_squarePath` (off odd integers, velocity `tangent`), continuity.
- `TurnFlowCentered`: `squareAngle_spec`, `centeredTurnFlow_zero`, `supNorm_centeredTurnFlow`, `continuous_centeredTurnFlow`, `centeredTurnFlow_one` (quarter turn), `hasDerivAt_centeredTurnFlow` with `centeredField` (the field in centered coordinates).
- Next: `TurnFlowTorus.lean` (centered coordinates of `turnFlow`, `turnField = centeredField`, solves/FTC, measurable, continuous, time one, cells + hypothesis for `regular`).

## Phase 2 — DONE (conditional on `TurnFlowCompression`, as agreed)

`theorem Superexponential.turnFieldFlow_of_compression (H : TurnFlowCompression) : TurnFieldFlow`
in `lean/Superexponential/TurnFlow.lean`. Builds with no warnings and no sorry/axiom; axioms:
propext, Classical.choice, Quot.sound. It imports only Mathlib and its own files, and a test file
importing it together with `TurnFlowRegular` builds with no name clashes. All helpers are in the
namespace `Superexponential.TurnFlow`, and `toPlane`/`wrapCentered` are in the same namespace.

Files (new, uncommitted): `TurnFlowPath.lean` (237 lines), `TurnFlowCentered.lean` (246),
`TurnFlowTorus.lean` (103), `TurnFlow.lean` (358).
- `TurnFlowPath`: `edge` on its six affine pieces; `squarePath` explicit on [-3,9];
  `supNorm_squarePath`, `squarePath_add_two` (quarter turn), `hasDerivAt_squarePath` (off the odd
  integers, with velocity `tangent`), `continuous_squarePath`.
- `TurnFlowCentered`: `squareAngle_spec`, `centeredTurnFlow_zero`, `supNorm_centeredTurnFlow`
  (for t ∈ [0,1]), `continuous_centeredTurnFlow`, `centeredTurnFlow_one` (quarter turn, ccw and cw),
  `hasDerivAt_centeredTurnFlow` with the field `centeredField` in centered coordinates.
- `TurnFlowTorus`: `wrapCentered`, explicit `centered`, `centered_turnCenter_add` (moving x by d
  moves the centered coordinates by d while they stay in [-1/2,1/2)²).
- `TurnFlow`: `turnField_eq` (`turnField = toPlane ∘ centeredField ∘ centered`), `cen_turnFlow`
  (centered coordinates of the trajectory are `Y t y`), `solves_all` (the integral equation for
  EVERY x, via `integral_eq_of_hasDerivAt_off_countable_of_le`; integrand bounded and measurable),
  `measurable_turnFlow`, `continuous_turnFlow_time`, `mem_square_iff`, `project_turnFlow_one`
  (`project (X 1 x) = (Move.turn …).map (project x)` for EVERY x), and the final theorem, where
  `regular` takes `A h = univ`, `C h = 9` from `H` via `Measure.map_apply`.

Remaining: nothing on my side. `TurnFieldFlow` becomes unconditional once w1's proof of
`TurnFlowCompression` is combined with `turnFieldFlow_of_compression`.

# Task B-w2: smooth realization of sequences of moves (then: the flow of a turn field)

You are a Lean 4 worker. Read `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-B/common.md` first and follow it. Your report: `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-B/w2-report.md`.

## Context

The paper `~/bressan-lean-B/paper/bressan.tex` (Section 1.1 for the moves, Appendix A) proves Theorem 1.2 by realizing each move (shift or turn) as a flow and smoothing. In Lean we realize each move directly by a smooth flow, up to an exceptional set of small area. Read `lean/Superexponential/Statement.lean` (the moves `Move`, `Move.map`, `Move.cost`, `compose`, `totalCost`, `IncompressibleFlow`, `cost`, `divergence`), `lean/Superexponential/Torus.lean` (`project`) and `lean/Superexponential/Steps.lean`.

The directory `lean/Superexponential/Smoothing/` is a copy (namespace `Superexponential.Smoothing`) of the older formalization's files that already do almost all the work:
- `Smoothing/ShortPaperTurn.lean`: `Superexponential.Smoothing.ShortPaper.lemma_3_1`, a smooth realization of a turn of any square (old moves `Turns.Move.turn a₁ a₂ s s .ccw/.cw`, whose map is definitionally the same formula as the new `Move.turn a₁ a₂ ℓ true/false`), up to an exceptional set `G` of area `< η`, with cost `≤ 384π ℓ²`. Its proof goes through `SignedImplementation` (`Smoothing/BandsRealization.lean`), which carries a measure-preserving `forward : Torus ≃ᵐ Torus` with `project (backward.trajectory 1 p) = forward.symm (project p)`.
- `Smoothing/SpeedTiles.lean`: `Speed.strip_speed`, a `SignedImplementation` of the vertical translation by `k` of the open strip `a < x < b` (`0 ≤ a < b ≤ 1`), with price `2|k|`.
- `Smoothing/Concatenation.lean`, `Smoothing/FlowList.lean`: running flows one after another (`Concatenation.append`, `endpoint_motion`, `cost_append`, `FlowList.run`, `endpoint_run`, `cost_run`, `stationary`).
- `Smoothing/BandsRealization.lean`: composing `SignedImplementation`s of a word (`signedWordAux`, `SignedWord`).
- `Smoothing/FlowDivergence.lean`: `Superexponential.IncompressibleFlow.divergence_free` (every `IncompressibleFlow` is divergence-free on `[0,1]`).
- `Smoothing/ShortPaperTurn.lean` also has `translate` (conjugating a flow by a translation of the plane) and `translate_cost`, which you may copy into your files to place a shift at any `α`.

## Your files

`lean/Superexponential/SmoothMoves.lean` and, if needed, more files named `lean/Superexponential/SmoothMoves*.lean`.

## Phase 1 (main goal): prove

```lean
theorem smoothRealization : SmoothRealization
```
where `SmoothRealization` is the fixed statement in `lean/Superexponential/Steps.lean`:
```lean
def SmoothRealization : Prop :=
  ∃ C > (0 : ℝ), ∀ ms : List Move, (∀ m ∈ ms, m.Valid) → ∀ η > (0 : ℝ),
    ∃ (X : IncompressibleFlow) (Φ : TwoTorus ≃ᵐ TwoTorus) (G : Set TwoTorus),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (X.velocity t) p = 0) ∧
      MeasurePreserving Φ volume volume ∧ (∀ p, project (X.trajectory 1 p) = Φ (project p)) ∧
      volume.real G ≤ η ∧ (∀ z ∉ G, Φ z = compose ms z) ∧ cost X ≤ C * totalCost ms
```
Suggested route.
1. One move. Prove: there is `C₀ > 0` such that for every valid move `m` and `η > 0` there are `X, Φ, G` with the properties above for the single move (`Φ z = m.map z` off `G`, `cost X ≤ C₀ * m.cost`). 
   - Turn (`Move.turn a₁ a₂ ℓ ccw`, `0 < ℓ ≤ 1`): adapt `ShortPaperTurn.lean` (copy and modify its private lemmas into your file) so that the realization also exports the measure-preserving equivalence of the torus (it is `I.forward.symm` inside `realize_inverse`, composed three times in `origin_ccw`, conjugated by a translation in `translate_realization`, unchanged by appending `stationary`). Only `.ccw` and `.cw` kinds are needed (no half turns).
   - Shift (`Move.shift α β s`, `α ≤ β ≤ α + 1`, cost `2|s|`): if `α = β` the column is a circle of area zero: use the stationary flow, `Φ = id`, `G = column α α`. Otherwise use `Speed.strip_speed` with `a = 0`, `b = β - α`, `k = -s` (its backward flow realizes the inverse of the forward map), then translate horizontally by `α`. The closed column `[α, β]` and the open strip differ by two circles of area zero; put them in `G`.
2. Sequences: induct on the list (`compose (m :: ms) = compose ms ∘ m.map`, since `compose` is a `foldl`). Run the flow of `m` first and then the flow of `ms` (`Concatenation.append`); the equivalence is the composite; the exceptional set is `G_m ∪ Φ_m ⁻¹' G_ms` (measure preserving, so areas add); costs add. Use `η / (ms.length + 1)` or induct with an arbitrary `η` split in halves. The empty list: `stationary`, `Φ = MeasurableEquiv.refl`, `G = ∅`.
3. Divergence: `Superexponential.IncompressibleFlow.divergence_free X`.

## Phase 2 (after Phase 1 is complete and reported): the flow of the turn field

If Phase 1 is done, continue with `theorem turnFieldFlow : TurnFieldFlow` (fixed statement in `lean/Superexponential/AppendixFields.lean`; read `Appendix.lean` for `IsRegularLagrangianFlow`) in new files `lean/Superexponential/TurnFlow*.lean`. Write to your report when you start Phase 2. The flow: in the centered coordinates `y` (see `turnField`, `centered`), a point with `r = max(|y₁|,|y₂|) < ℓ/2` moves counterclockwise (for `ccw`) along the boundary of the square `{max(|·|) = r}` at speed `2r`; the boundary has length `8r`, so at time one the point has turned by a quarter turn. Suggested route: parametrize the boundary of the unit square by arclength, `P : ℝ → ℝ²`, 8-periodic and piecewise linear (`P u = (1, u)` for `u ∈ [-1,1]`, `(2-u, 1)` on `[1,3]`, `(-1, 4-u)` on `[3,5]`, `(u-6, -1)` on `[5,7]`), with `P (u+2) = R (P u)` for the quarter turn `R`; set `Y t y = r P (u(y) + 2 t)` inside the square (with `u(y)` the parameter of `y/r`) and `Y t y = y` outside; on the plane `X t x = x + (Y t y - y)` with `y` the centered coordinate of `x`. The integral equation follows from the fundamental theorem of calculus with finitely many exceptional times (Mathlib: search for `integral_eq_sub_of_hasDeriv_right_of_le` and the `off_countable` variants). For `regular`, take `A h` = a growing union of lattice cells and use that on each of finitely many measurable pieces of each cell `X t` is an affine map of determinant one (in a triangle `|y₂| < y₁`, before the corner `X t` is `(y₁, y₂ + 2 t y₁)`, after it `(2y₁ - y₂ - 2t y₁, y₁)`), so the image of Lebesgue measure on `A h` is at most (number of pieces) times Lebesgue measure. The clockwise case is the counterclockwise case run backwards (or reflect).

# Task C-w1, part 2: descent to the torus and the moves (`FlowsDescend`, `MovesPreserveArea`, `MovesContinuousInMeasure`)

Same setting and rules as your first task (`w1-task.md`): worktree `~/bressan-lean-C`, the library
imports only Mathlib, edit only your own files, check with `lake env lean` after `lake build` of the
imports, never commit or push, no `sorry`/`axiom`/`admit`, skills `lean-proof-patterns`,
`lean-search-discovery`, `lean-learnings`. Your first task is reviewed and committed (`9be6579`);
do not edit those files any more (import them).

## Files you own (new)

- `lean/Superexponential/Ambrosio/Descend.lean` — target 1.
- `lean/Superexponential/Ambrosio/Moves.lean` — targets 2 and 3 (split if long).

Namespace `Superexponential.Ambrosio`; put helpers in a sub-namespace or make them `private`.

## Targets

```lean
theorem flowsDescend : FlowsDescend                         -- in Ambrosio/Assembly.lean
theorem movesPreserveArea : MovesPreserveArea               -- in Ambrosio/Statements.lean
theorem movesContinuousInMeasure : MovesContinuousInMeasure -- in Ambrosio/Statements.lean
```
```lean
def FlowsDescend : Prop :=
  ∀ w : Plane → Plane, ContDiff ℝ ∞ w → (∀ p k, w (p + lattice k) = w p) →
    (∀ p, divergence w p = 0) → ∀ φ : ℝ → Plane → Plane, IsFlow w φ →
      ∃ Φ : TwoTorus ≃ᵐ TwoTorus, MeasurePreserving Φ volume volume ∧
        ∀ p, project (φ 1 p) = Φ (project p)

def MovesPreserveArea : Prop :=
  ∀ m : Move, m.Valid → MeasurePreserving m.map volume volume

def MovesContinuousInMeasure : Prop :=
  ∀ m : Move, m.Valid → ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
    volume {z : TwoTorus | ∃ w, dist z w < ρ ∧ η ≤ dist (m.map z) (m.map w)} ≤ ENNReal.ofReal η
```
(`FlowsDescend` imports `Superexponential.Ambrosio.Assembly`, which is committed.)

### 1. `FlowsDescend`

`φ 1` equals the time-one map `F` of your global flow of `w` (uniqueness on `[0, 1]`; `w` is
Lipschitz). `F` is a bijection (inverse: the flow at time `-1`), continuous, `ℤ²`-equivariant and
measure-preserving on the plane (your `FlowOfField.lean`). Define the torus map
`Φ z := project (F (lift z))` with `lift z` a representative in the unit cell (for example from
`AddCircle.equivIco 1 0` on each coordinate), and its inverse from `F⁻¹` likewise; equivariance
makes them inverse to each other and gives `project ∘ F = Φ ∘ project`. Measure preservation on the
torus: the torus measure is the image of Lebesgue measure on the unit cell
(`Superexponential.Smoothing.TorusArea.cell_volume`: `volume (project ⁻¹' T ∩ unitCell) = volume T`
for measurable `T`, and `Superexponential.volume_lift_inter_cellAt` in `ChordCells.lean` for the
translated cells). So it suffices that `volume (unitCell ∩ F ⁻¹' P) = volume (unitCell ∩ P)` for
every measurable `ℤ²`-periodic `P ⊆ ℝ²`: split `unitCell ∩ F ⁻¹' P` along the translated cells
`F ⁻¹' (cell + k)`, translate each piece by `-k` (equivariance and periodicity), reassemble, and use
that `F` preserves area. Look first for an existing construction in General B's copied files:
`Superexponential/Smoothing/ChordMixing.lean` (around line 150), `RepairDescent.lean`,
`AffineDescent.lean` (`quotientEndpoint_preserving`), `PeriodicQuotient.lean`,
`PeriodicMotion.lean`.

### 2. `MovesPreserveArea`

- Shift: `(z₁, z₂) ↦ (z₁, z₂ + s · 1[z₁ ∈ column])` is a skew product of the identity with
  translations of the circle: `MeasureTheory.MeasurePreserving.skew_product`, with
  `measurePreserving_add_right` on `UnitAddCircle`; the column is measurable.
- Turn: the identity off the open square and a quarter turn about the center on it. General B's
  `Superexponential/SmoothMoves.lean` has `turn_map_eq`, relating `(Move.turn …).map` to the turns
  of the copied old library, and the old library has `Turns.Move.measurePreserving` (used in
  `Smoothing/ShortPaperTurn.lean`); use them if they fit. Otherwise argue directly: the square is
  measurable, the map sends it onto itself and fixes its complement, and on it it is, in centered
  coordinates, the linear rotation `(u, v) ↦ (-v, u)` (or its inverse), which preserves Lebesgue
  measure.

### 3. `MovesContinuousInMeasure`

Each move is an isometry of the torus metric (the max of the two circle distances) on each of its
two pieces (column and its complement; open square and its complement): a translation of the
second coordinate on the column; on the square the quarter turn swaps the two coordinate
differences. So for `ρ ≤ η` the set in the statement lies in the `ρ`-neighbourhood of the boundary
of the piece: two vertical circles for a shift (area at most `4ρ`), the boundary of the square for a
turn (area at most `16ρ`, say: the square of half-side `ℓ/2 + ρ` minus the square of half-side
`ℓ/2 - ρ`, in torus-distance terms `{|dist z c - ℓ/2| < ρ}` with `dist z c` the torus max-distance
to the center `c`). Take `ρ := η / 16`.

## Report

Append to `research/lean-superexponential/general-C/w1-report.md` a section "Part 2" with the
theorem names, files, difficulties and `#print axioms` of the three targets. Then stop.

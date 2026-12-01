# Task B-w3, Phase 3: the turn flow compresses Lebesgue measure at most nine times

(Rules of `common.md` apply. Report in `w3-report.md` under a "Phase 3" heading.)

## Goal

In new files `lean/Superexponential/TurnFlowRegular.lean` (and `TurnFlowRegular*.lean` if needed),
in a namespace of your own (e.g. `Superexponential.TurnFlowRegular` for helpers), prove
```lean
theorem centeredTurnFlowRegular : CenteredTurnFlowRegular
```
with the fixed statement at the end of `lean/Superexponential/TurnFlowDefs.lean` (read the whole
file; do not edit it):
```lean
def CenteredTurnFlowRegular : Prop :=
  ∀ (ℓ : ℝ) (ccw : Bool), 0 < ℓ → ℓ ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ B : Set (ℝ × ℝ),
    MeasurableSet B →
      volume (centeredTurnFlow ℓ ccw t ⁻¹' B ∩ (Ico (-(1/2) : ℝ) (1/2) ×ˢ Ico (-(1/2) : ℝ) (1/2))) ≤
        9 * volume B
```
Another worker (B-w2) proves the other properties of this flow in `TurnFlow*.lean` files; do not
create files with that prefix other than `TurnFlowRegular*.lean`.

## Route

`centeredTurnFlow ℓ ccw t y = supNorm y • squarePath (squareAngle y ± 2t)` if `supNorm y < ℓ/2`,
and `y` otherwise. For `t ∈ [0, 1]`, cover the cell by nine measurable pieces `P₀, …, P₈`, with
an affine map `Lₖ` of determinant `±1` such that `centeredTurnFlow ℓ ccw t y = Lₖ y` for `y ∈ Pₖ`:
- `P₀ = {supNorm y ≥ ℓ/2}`, `L₀ = id` (also the center `y = 0` can go anywhere: there the flow is `0`);
- counterclockwise, in the right triangle `R = {|y₂| < |y₁|, 0 < y₁, supNorm y < ℓ/2}` (where
  `squareAngle y = y₂/y₁ ∈ (-1, 1)`): before the corner (`y₂/y₁ + 2t ≤ 1`, i.e. `y₂ + 2t y₁ ≤ y₁`) the
  flow is `(y₁, y₂ + 2t y₁)`; after it, `(2y₁ - y₂ - 2t y₁, y₁)`;
- similarly in the top triangle `{|y₁| ≤ |y₂|, 0 < y₂}` (angle `2 - y₁/y₂ ∈ [1, 3]`): `(y₁ - 2t y₂, y₂)`
  before the corner at angle 3, `(-y₂, y₁ + 2y₂ - 2t y₂)` after; in the left and bottom triangles by
  the same computation (angles in `(3, 5)` and `[5, 7)`);
- clockwise: the same with `-2t` (corners at angles `-1, 1, 3, 5`).
Each formula comes from `edge` being affine on the intervals `[2k-1, 2k+1]` for `|k| ≤ 5` (e.g.
`edge w = 1` on `[-1, 1]`, `2 - w` on `[1, 3]`, `-1` on `[3, 5]`, `w - 6` on `[5, 7]`, `1` on `[7, 9]`,
`w + 2` on `[-3, -1]`), so prove lemmas `edge w = …` on each interval first (unfold `edge`,
`unitClamp`, then `abs_of_nonneg`/`abs_of_nonpos`, `min_eq_left`/`max_eq_right`, `linarith`), then
`squarePath` on each interval, then the piece formulas.
Then `volume (Y⁻¹' B ∩ cell) ≤ ∑ₖ volume (Y⁻¹' B ∩ Pₖ) ≤ ∑ₖ volume (Lₖ⁻¹' B) = 9 volume B`
(`measure_union_le`, `measure_mono`; an affine map `y ↦ A y + b` with `|det A| = 1` preserves
Lebesgue measure on `ℝ × ℝ`: e.g. `MeasureTheory.Measure.addHaar_preimage_linearMap` after moving
to `EuclideanSpace`/`Fin 2 → ℝ`, or directly: each `Lₖ` here is a composition of shears
`(y₁, y₂) ↦ (y₁, y₂ + a y₁)`, `(y₁, y₂) ↦ (y₁ + a y₂, y₂)`, swaps/sign changes of coordinates and
translations, each measure preserving on `ℝ × ℝ` by `MeasureTheory.measurePreserving_prod_add`-type
lemmas or `Measure.prod` and Fubini; search Mathlib for `measurePreserving_add_prod` /
`MeasurePreserving.skew_product`). If `B`'s preimage is not obviously measurable, work with
outer measure (`measure_mono`, `measure_union_le` hold for all sets).

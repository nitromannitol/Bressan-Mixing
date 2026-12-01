# w3 report — final

Both phases are complete. Everything builds (`lake build Superexponential.Chord
Superexponential.ComposeInjective Superexponential.ShiftFieldFlow`), with no warnings, no `sorry`,
no `axiom`, no `native_decide`; `#print axioms` of the four theorems gives only
`propext, Classical.choice, Quot.sound`. All statements are the fixed ones, no hypothesis added.

## Phase 1
- `Chord.lean`: `theorem chordEstimate : ChordEstimate`. It proves the sharper bound
  `1/(2πrN) + 4η/(πr²)`, which implies the stated `8η`. Helpers there: `stripes_eq_quotientStripes`
  (`stripes h = Smoothing.Chord.quotientStripes h`), `volume_image_of_measurePreserving`,
  `volume_real_image_symmDiff_le` (`vol(Φ(S') ∆ stripes(1/N)) ≤ η`, using `F` injective),
  `abs_volume_real_ball_lift_sub_le`. It uses `finalColor_eq_project_ae`, `project_quotientStripes`,
  `ideal_disk_discrepancy`, `plane_ball_area`, `halfBand_stripes_null` of the Smoothing files.
- `ChordCells.lean`: `cellAt`, `volume_lift_inter_cellAt` (area of `project⁻¹' T` in every translate
  of the unit cell is `volume T`), `ball_subset_cells`, `volume_ball_inter_lift_le`
  (`vol(ball p r ∩ project⁻¹' T) ≤ 4 vol T` for `r ≤ 1`).
- `ComposeInjective.lean`: `theorem composeInjective : ComposeInjective`; `move_map_injective`
  holds for every move (validity not needed).

## Phase 2 (shifts)
- `ShiftFieldStatic.lean`: `theorem shiftFieldStatic : ShiftFieldStatic`.
- `ShiftFieldFlow.lean`: `theorem shiftFieldFlow : ShiftFieldFlow`; flow `shiftFlow α β s t x =
  Smoothing.Shear.move (shiftProfile α β s) t x` (measure preservation from `Shear.preserves`),
  `regular` with `A h = univ`, `C h = 1`; the identity `project (X 1 x) = (Move.shift α β s).map
  (project x)` holds for every `x`, not only a.e.
- Support files: `ShiftFieldBase.lean` (point `pt x y`, partial derivatives along the coordinate
  lines, FTC for periodic functions), `ShiftFieldCell.lean` (`∫_{unitCell} h(p₀) g(p) =
  ∫₀¹ h(x) ∫₀¹ g(x,y) dy dx`), `ShiftFieldProfile.lean` (`shiftProfile`,
  `shiftField_project : shiftField α β s (project p) = shiftProfile α β s (p 0) • pt 0 1`),
  `ShiftFieldIntegral.lean` (core estimate `|∫ f ∫ ∂₁u| ≤ 2|s|` by periodicity: shift the
  interval to `[α, α+1)`, then Fubini and FTC). `divergence_eq` (trace as `∂₁F₁ + ∂₂F₂`) is in
  `ShiftFieldStatic.lean`.

## Remaining / problems
Nothing remains for this task. The files are uncommitted/for review (I did not commit).

## Phase 3 — done
`theorem centeredTurnFlowRegular : CenteredTurnFlowRegular` in `lean/Superexponential/TurnFlowRegular.lean`
(namespace `Superexponential`; helpers in `Superexponential.TurnFlowRegular`). Builds with
`lake build Superexponential.TurnFlowRegular`, no warnings, no sorry/axiom; axioms only
`propext, Classical.choice, Quot.sound`. The hypotheses `0 < ℓ`, `ℓ ≤ 1` and the cell restriction
are not needed: the bound holds on the whole plane.

Proof (as planned, but with the four triangles reduced to one by quarter turns):
- `TurnFlowRegularEdge.lean`: `edge` on seven intervals (`edge_Ico₀`..`₆`), `squarePath` on six
  (`squarePath_m1`, `_0` .. `_4`), `squarePath_add_two : squarePath (w+2) = rot (squarePath w)` for
  `w ∈ [-3,7]`, and `squarePath_two_mul_add` (`squarePath (2j+w) = rot^[j] (squarePath w)`, `j ≤ 3`,
  `w ∈ [-3,3]`).
- `TurnFlowRegularMeasure.lean`: `Preserves L := ∀ B, volume (L⁻¹' B) ≤ volume B`, closed under
  composition and iteration; `preserves_linear` for `x ↦ (p x₁ + q x₂, r x₁ + s x₂)` with
  `|ps - qr| = 1` (via `Measure.addHaar_preimage_linearMap`), `preserves_rot`.
- `TurnFlowRegular.lean`: `exists_triangle` (a nonzero point is `rot^[j] (a, b)` with `|b| ≤ a`,
  `supNorm = a`, `squareAngle = 2j + b/a`), the three piece formulas `smul_squarePath_first/second/third`,
  the nine maps `family ccw τ : Option (Fin 4 × Bool) → …` (identity, and `rot^j ∘ L ∘ rot^(4-j)` for
  the first map and the second map, which is `lin (2-τ) (-1) 1 0` for ccw and `lin (τ+2) 1 (-1) 0`
  for cw), `flow_mem_family` (at every point the flow equals one of them) and the final covering
  argument with `measure_iUnion_fintype_le`.

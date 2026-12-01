# w1 report: Lemma A.1 for turns, static part — DONE

`theorem turnFieldStatic : TurnFieldStatic` is proved in `lean/Superexponential/TurnField.lean`
(statement unchanged). `lake build Superexponential.TurnField` succeeds with no warnings, no
`sorry`/`axiom`/`admit`/`native_decide`; `#print axioms Superexponential.turnFieldStatic` gives
`[propext, Classical.choice, Quot.sound]`. All files import only Mathlib and the library's own
files (`AppendixFields`, `Smoothing.FlowDivergence` for `e₀ e₁ trace_columns`, `Smoothing.ShearFlow`
for `coords`).

## Files (all new, all mine)
- `TurnFieldSlices.lean` (324 lines): triangles `LR L = {|y₂|<|y₁|<L}`, `TB L = {|y₁|≤|y₂|<L}`;
  `C1Fun Φ D1 D2`; by-parts on `(-L,L) \ T`; the four slicing formulas
  `integral_LR_D2`, `integral_TB_D1`, `integral_LR_D1`, `integral_TB_D2`.
- `TurnFieldCore.lean` (275): `divFree_core` (∫(-2y₂1_TB ∂₁Φ + 2y₁1_LR ∂₂Φ) = 0, by oddness of
  the boundary integrand), `tv_core_aux` (for a C¹ matrix field with Frobenius norm ≤ 1,
  |∫ v·div Φ| ≤ 32L² = 8ℓ², with the four diagonal terms combined corner by corner via
  `diag_pair`, side terms ≤ 16L², area terms ≤ 8L²).
- `TurnFieldTranslate.lean` (67): `cell_translate`: integral of a bounded measurable doubly
  periodic function over `[0,1)²` = over `c + [-1/2,1/2)²`.
- `TurnFieldTorus.lean` (303): `pl`, `uField` (centered field), `turnField_eq`, measurability,
  norm bound, `centered_pl`, `integral_unitCell_pl`, `c1fun_of_contDiff`, `periodic_bound`,
  `fderiv_periodic`, and `integral_pairing` (the torus integral of `u·Θ` equals σ times the
  centered-coordinate integral).
- `TurnField.lean` (130): `divergenceFree_turnField`, `totalVariation_turnField`, `turnFieldStatic`.

## Remains
Nothing for `TurnFieldStatic`. (Files `TurnFlow*.lean` in the same directory are not mine.)

# Part 2: `turnFlowCompression_of_centered` — DONE

`theorem Superexponential.TurnFlowPlane.turnFlowCompression_of_centered (H : CenteredTurnFlowRegular) : TurnFlowCompression`
in `lean/Superexponential/TurnFlowPlane.lean` (single file, ~215 lines; imports `TurnFlowDefs` and
`TurnFieldTorus`; does not depend on the other `TurnFlow*` files). Builds with no warnings, no
`sorry`; axioms `[propext, Classical.choice, Quot.sound]`.

Proof: cells `K n = E n ⁻¹' [-1/2,1/2)²` with `E n x = (x₀ - c₀ - n₁, x₁ - c₁ - n₂)` a
measure-preserving equivalence; `K n` is characterized by floors, hence disjoint and covering;
`centered (turnCenter ..) (project x) = E n x` on `K n`; `turnFlow t x = (E n).symm (Y (E n x))`
there; `Y` maps the centered cell into itself (`|edge w| ≤ 1`); then `H` per cell and a `tsum`
over `ℤ²` (`measure_iUnion_le` for the preimage, `measure_iUnion` for `B`).

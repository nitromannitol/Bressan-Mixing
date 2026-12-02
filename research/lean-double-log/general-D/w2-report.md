# Report of worker D-w2: Poincaré inequalities and the uniform lower bound on the cost

Status: **done**. Both files compile with no `sorry`, `admit`, `axiom` or `native_decide`, and no warnings
(`lake build Bressan.DoubleLog.UniformCost` succeeds). `#print axioms` of the four main theorems:
`propext, Classical.choice, Quot.sound` only. Nothing outside the two files was touched.

## Files
- `lean/Bressan/DoubleLog/Poincare.lean` (361 lines), imports `Bressan.DoubleLog.Basic`.
- `lean/Bressan/DoubleLog/UniformCost.lean` (≈ 820 lines), imports `Bressan.DoubleLog.Poincare`, `Bressan.Action`,
  `Bressan.SpeedRescale`, `Bressan.SpeedFlows`, `Bressan.PlaneODE`, `Bressan.PlaneODEVariation`,
  `Bressan.RepairFlowColor`, `Bressan.ChordMixing`.

## Statements proved (exactly as in the task)
```lean
theorem poincare_ball {q : Plane → ℝ} {U : Set Plane} {y : Plane} {R : ℝ} (hR : 0 < R)
    (hU : IsOpen U) (hBU : Metric.closedBall y R ⊆ U) (hq : ContDiffOn ℝ 1 q U)
    (hmean : ∫ x in Metric.ball y R, q x = 0) :
    ∫ x in Metric.ball y R, |q x| ≤ 2 * (2 * R) * ∫ x in Metric.ball y R, ‖fderiv ℝ q x‖

theorem poincare_ball_sup  -- same hypotheses plus (hL : ∀ x ∈ Metric.ball y R, ‖fderiv ℝ q x‖ ≤ L)
    : ∀ x ∈ Metric.ball y R, |q x| ≤ 2 * R * L

theorem torus_poincare {f : Plane → Plane} (hf : ContDiff ℝ 1 f)
    (_hper : ∀ p k, f (p + lattice k) = f p) :
    ∫ p in unitCell, ‖f p - ∫ q in unitCell, f q‖ ≤
      Real.sqrt 2 * ∫ p in unitCell, gradientSize (fderiv ℝ f p)

theorem uniform_cost : UniformCost
```
The only change: the hypothesis of `torus_poincare` is named `_hper`, because it is not used (the segments
of the horizontal-then-vertical path stay in `[0,1]²`, so periodicity is not needed). The type is unchanged.

## Proofs
- `poincare_ball` follows the route of the task, with the exact constant `2·(2R)`. Everything is in `ℝ≥0∞`
  (lower integrals), so the only place an integrability hypothesis is used is the final conversion.
  Pieces: `lintegral_ball_affine_le` (`x ↦ (1-t)c + t x` scales measure by `t²`, maps the disk into itself);
  `abs_sub_le_integral_segment` (FTC along a segment inside `U`); `lintegral_segments_le` (Tonelli; the
  measure of the disk `|B|` cancels, so `π R²` is never computed); `lintegral_inv_sq_one_sub` and
  `lintegral_inv_sq` (`∫₀^{1/2}(1-s)⁻² = ∫_{1/2}^1 s⁻² = 1`). For `s ≥ 1/2` I scale `y` instead of using the
  `(x,y,s) ↦ (y,x,1-s)` symmetry, which saves one swap.
- `poincare_ball_sup`: `exists_setAverage_le`/`exists_le_setAverage` give two points of opposite sign, the IVT on
  the (preconnected) ball gives a zero, then `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`.
- `torus_poincare`: coordinates `pt a b : Plane` (`= Shear.coords.symm (a,b)`), `integral_cell` (cell integral =
  integral over `[0,1]²`, for any Banach-valued function), `integral_box`/`integral_box'` (Fubini on `[0,1]²`),
  horizontal-then-vertical bound `norm_sub_le_hMean_add_vMean`, mean bound `norm_sub_mean_le`.
- `uniform_cost`: as in the task, with these steps.
  1. `recentered X z = X.trajectory 1 z - meanShift X`, `meanShift = ∫₀¹ v̄`, `v̄ = meanVelocity X`
     (continuous, `continuous_meanVelocity`). `norm_recentered_sub_le`: `‖F z - z‖ ≤ ∫₀¹ ‖b(t,X_t z) - v̄(t)‖ dt`.
  2. `lintegral_cell_comp`: for `F` equivariant and measure preserving (no bijectivity needed) and `φ` periodic
     measurable, `∫⁻_cell φ ∘ F = ∫⁻_cell φ` (through `project : Plane → Torus` and `Rescale.cell_invariant`).
     `integral_recentered_sub_le`: `∫_cell ‖F z - z‖ ≤ √2 * cost X`.
  3. `area_halfBand_diff_ge`: for a measurable `G` with `mixed G (1/4) ε`, `0<ε<1/16`:
     `ofReal (π/128) ≤ volume ((halfBand \ G) ∩ unitCell)` (disk packing; this one was written by a helper agent,
     checked by me; it uses only `Bressan.Chord.plane_ball_area`). `mixed_preimage_add` (translation invariance
     of `mixed`).
  4. `recentered_injective` (from `PlaneODE.flow_injective` and `Separation.boundedLipschitz_of_periodic`),
     `volume_diff_image_eq` (cell areas of `A \ F(A)` and `A \ F⁻¹A` agree, using `cell_invariant` on `F(A) ∩ A`),
     `mem_strip_or_far`, `volume_strip_le`, `mul_volume_far_le` (Markov). Final arithmetic with `δ = π/512`,
     `√2 < 1.4143`, `π > 3.14`: `cost ≥ π²/(2¹⁷√2) > 5.3·10⁻⁵ > 5·10⁻⁵`.
  The surjectivity of `F` is never needed.

## Reusable lemmas (namespace `Bressan.DoubleLog`)
- `integral_cell`: `∫ p in unitCell, G p = ∫ q in Icc 0 1 ×ˢ Icc 0 1, G (pt q.1 q.2)` (any `G` into a normed space);
  `integral_box`, `integral_box'`, `integrableOn_box`, `volume_box`.
- `integrableOn_cell` (continuous functions are integrable on `unitCell`), `unitCell_subset_closedBall`.
- `lintegral_cell_comp` (cell integral invariance for functions), `volume_diff_inter_cell`.
- `recentered`, `meanVelocity`, `meanShift`, `continuous_meanVelocity`, `recentered_equivariant`,
  `recentered_preserving`, `recentered_injective`, `mixed_preimage_add`.
- `measurableSet_halfBand`, `halfBand_periodic`.
- `lintegral_ball_affine_le`, `abs_sub_le_integral_segment`, `lintegral_segments_le` in `Poincare.lean`.

## Not done / remarks
- Nothing missing. The helper agent only wrote the disk packing lemma (`packCenter`, `packBall_subset`,
  `pack_card_ge`, `area_halfBand_diff_ge`); no code adapted from another project.
- Lean gotcha met (for `lean-learnings`): `(f).comp g` with `Continuous` and a lambda target can time out in
  `isDefEq`; state the composed function as a `have h := hf.comp hg` and finish with
  `simpa only [Function.comp_def] using h`. Also, theorems named `Foo.bar` inside `namespace Bressan.DoubleLog`
  are not reachable as `x.bar` fields of `x : Foo` (I use plain names such as `continuous_velocity X`).

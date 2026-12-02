# Report D-w3d: Step 4 of the proof of Proposition 8 (`ShearSplit`)

## Result
`theorem shear_split : ShearSplit` is proved, in the new file
`lean/Bressan/DoubleLog/ShearSplitProof.lean` (995 lines, namespace `Bressan.DoubleLog`).
Statement of `ShearSplit` unchanged (not edited). The file builds (`lake build Bressan.DoubleLog.ShearSplitProof`
succeeded), has no `sorry`/`admit`/`axiom`/`native_decide`, no warnings of its own.
`#print axioms shear_split`: `propext, Classical.choice, Quot.sound`.

Imports: `Bressan.DoubleLog.ShearSplit`, `Bressan.SeparationStream` (reused
`Bressan.Separation.Localize.contDiff_integral_param` and `hasFDerivAt_integral_param`: smooth
parametric integral over `[0,1]`), `Bressan.ShearFlow` (`Shear.coords`, measure preserving).

## Construction (as in the paper, with the substitution `s = u x₀`)
* `V₁bd = V1bd (pd 1 V₂bd)`, `V1bd P x = -(x 0 * ∫ u in 0..1, P (sqPt (u * x 0) (x 1)))`.
  `pd 0 (V1bd P) = -P` by FTC in `u` (`pd_zero_V1bd_eq`), bound `|pd 1 V1bd| ≤ a A₂` (`abs_pd_one_V1bd_le`).
* `g = shearG a (V₁ - V₁bd)`, `shearG a K t = ∫ u in 0..1, K (sqPt (2au - a) t) = (2a)⁻¹ ∫_{-a}^a K(s,t) ds`
  (`shearG_eq`, `contDiff_shearG`, `hasDerivAt_shearG`).
* `V₁err = V₁ - g(x 1) - V₁bd`. Formula on the square (`err_formula`, from `avg_formula`, `rel_D`):
  `V₁err = Im W - (2a)⁻¹ ∫ Im W(s,x₂) ds - a⁻¹ ∫_{-a}^a ∫_s^{x₁} Im h(t,x₂) dt ds`.
* `L∞`: `err_linfty` (uses `∫_{-a}^a |x₀ - s| ds ≤ 2a²`, `integral_abs_sub_le`).
* `L¹` for `g'`: `lintegral_deriv_shearG_le`. `L¹` for the remainder: `err_pointwise`, `err_lintegral`,
  and the area estimate `lintegral_triple_le` (via `area_bound`, `kern`).

## Reusable lemmas (not private)
* `sqPt s t : Plane` (the point `(s,t)`), `sqPt_apply_zero/one`, `eq_sqPt`, `contDiff_sqPt`, `openSquare_isOpen`,
  `sqPt_mem_openSquare`, `contDiff_pd`, `contDiff_re/im`, `pd_re/pd_im`.
* `lintegral_openSquare a hF : ∫⁻ x in openSquare a, F x = ∫⁻ t in Ioo (-a) a, ∫⁻ s in Ioo (-a) a, F (sqPt s t)`
  (Fubini on the square through `Shear.coords`), `volume_Ioo_ofReal`.
* `ofReal_intervalIntegral_eq`, `ofReal_abs_intervalIntegral_le`, `abs_le_of_Ioo` (bound extends to the closed interval).

## Notes
* All hypotheses of `ShearSplit` are used except smoothness of `V₂` (only `V₂ = V₂bd + Re W` on the open square is used).
* The `V₁bd` written as `-∫₀^{x₀} ∂₂V₂bd(s,x₂) ds` in the paper equals the `u`-form above (not proved, not needed).
* Nothing left undone.

## Rename
`pt` and its lemmas were renamed to avoid a clash with `Bressan.DoubleLog.pt` in `UniformCost.lean`: `sqPt`, `sqPt_apply_zero/one`, `eq_sqPt`, `contDiff_sqPt`, `sqPt_mem_openSquare`, `hasDerivAt_sqPt_left/right`. `import Bressan` + `import Bressan.DoubleLog.ShearSplitProof` now elaborates without error.

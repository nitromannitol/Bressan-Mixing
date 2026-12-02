# Report of worker D-w3 (task D-w3b): `frozen_flow` and `energy_growth`

Status: **both done, no `sorry`**. `lake build Bressan.DoubleLog.Frozen Bressan.DoubleLog.EnergyGrowth` succeeds, no warnings of
their own. `#print axioms` for both: `propext, Classical.choice, Quot.sound`. No other file touched, nothing committed.
`energy_growth` is proved for the corrected statement (the `+` outside the `∫⁻ z` binder, as in the current `Steps.lean`).

## Files
- `lean/Bressan/DoubleLog/Frozen.lean` (211 lines; imports Steps, Mixing, Theorem, PlaneODE, PlaneODEVariation).
- `lean/Bressan/DoubleLog/EnergyGrowth.lean` (1112 lines; imports Steps, Mixing, Theorem).

## Statements
```lean
theorem frozen_flow : FrozenFlow          -- Frozen.lean
theorem energy_growth : EnergyGrowth      -- EnergyGrowth.lean
```
(exactly the propositions of `Steps.lean`.)

## Part A (Frozen.lean)
Route: flow `Z` of `fun _ => w` (`Separation.flow_exists`); `Z τ` is an `AreaMap` (`flowAreaMap`): continuous, injective
(`PlaneODE.flow_injective`), equivariant (`flow_equivariant`, by `curve_unique`), area of measurable sets preserved
(`Separation.flow_area`). Surjectivity is done by area, not by the reversed flow: `surjective_of_volume_image`
(a continuous injective equivariant map preserving the area of measurable sets is onto: its range is closed,
`isClosed_range_of_equivariant`, and `range ∩ cell` has full area by `volume_perSet_inter_cell_eq`).
Reusable: `AreaMap.ofVolumeImage` (build an `AreaMap` from these four properties), `AreaMap.comp`,
`isClosed_range_of_equivariant`. Then `Ψ s = Z_{clamp(s-t₀)} ∘ Φ₀`.

## Part B (EnergyGrowth.lean)
Route as in the task (Step 3 of Section 6). Reusable lemmas (namespace `Bressan.DoubleLog`, not private):
- `AreaMap.toHomeomorph`, `AreaMap.isOpenMap`, `AreaMap.isClosedMap`, `AreaMap.exists_bound_sub`,
  `AreaMap.toHomeomorph_symm_equivariant`, `AreaMap.image_perSet`, `AreaMap.image_compl`.
- Cells: `lintegral_perSet_inter_cell` (∫⁻ over `A` with `NoTranslates A` of a periodic function equals the integral over
  `perSet A ∩ unitCell`), `lintegral_ball_le_cell`, `AreaMap.lintegral_comp_unitCell` (change of variables over the cell),
  `noTranslates_ball`, `noTranslates_unitCell`, `AreaMap.noTranslates_image`, `AreaMap.perSet_image_unitCell`.
- Area of centers: `AreaMap.volume_centers` (`{c ∈ unitCell | z ∈ Φ '' periodicBall c ρ}` has area `πρ²`),
  `volume_periodicBall_inter_cell`, `mem_periodicBall_iff`, `AreaMap.volume_image_periodicBall_inter_cell`.
- Inradius: `AreaMap.le_of_ball_subset` (a disk in `Φ(B_ρ(c))` has radius ≤ ρ, needs `ρ < 1/2`),
  `AreaMap.infDist_compl_le`, `AreaMap.compl_image_nonempty`, `AreaMap.exists_closest`, `AreaMap.isOpen_image_periodicBall`,
  `isOpen_periodicBall`, `ball_infDist_subset`.
- Measurability: `measurableSet_moving` (`{(t,z,c) | z ∈ Ψ t '' periodicBall c ρ}` is measurable, when `s ↦ Ψ s y` is
  continuous for each `y`; by Carathéodory + Lusin–Souslin, **no joint continuity or equicontinuity needed**),
  `measurable_uncurry_areaMap`, `measurableSet_centers`.
- Time regularity: `exists_bound_periodic_uncurry`, `lipschitzOnWith_Icc_of_hasDerivAt`, `dist_le_of_hasDerivAt`,
  `exists_lipschitz_flow`, `exists_lipschitz_frozen`, `gapT_le_add`, `gapT_lipschitzOn`, `phiT_lipschitzOn`,
  `abs_log_sub_log_le`, with `gapT`, `phiT` (the functions `r_s`, `φ(s)` along a curve `Z`).
- Derivative bound (19): `phiT_deriv_eq` (case `r > δ`: `φ' = ⟪p−z, b−w p⟫/r²`), `ofReal_phiT_deriv_le`.
- FTC: `ofReal_sub_le_lintegral` (Lipschitz `f` on `[a,b]`, `f' ≤ g` a.e. ⇒ `ofReal (f b − f a) ≤ ∫⁻ g`).
- Pointwise growth: `growthIntegrand`, `ofReal_log_gap_le`. Fixed-time cell integral: `trajectoryMap`, `stepIntegrand`,
  `lintegral_cell_swap_comp`, `lintegral_cell_stepIntegrand`. Exchange of integrals: `lintegral_swap_three`,
  `energy_le_of_pointwise` (generic: integrates a pointwise bound on `φ` against `energy`). Main: `energy_growth_aux`
  (assuming global continuity in time) and `energy_growth` (clamping the time).

## Notes for General D
- `energy_growth` does not need `S`-measurability beyond the stated hypothesis, and no continuity of `D(t,z,c)`.
- `hρ : ρ ≤ 1/8` is used only through `ρ < 1/2`.
- The lemma `AreaMap.le_of_ball_subset` is the "inradius" bound of step 1 and `AreaMap.volume_centers` the area `πρ²`.
- Earlier slow elaboration: `Measurable.comp` with a specialised section needs `(g := …)` spelled out (otherwise
  `whnf` timeouts); noted in case Section 6 hits the same.

# General D: status

Updated 2026-12-01 20:11 EST. Disk free: 2.8G.

## Done (commits on lean/double-log)
- 8832d11 statement (approved). b904831 assessment (accepted).
- 1eda263 shared definitions `DoubleLog/Basic.lean`; propositions `BandEstimate` (Prop 3), `MixingLemma` (Lemma 4),
  `UniformCost` (Step 3 of Theorem 1).
- db886c2 M1: `doubleLogBound_of` (Theorem 1 from the three propositions) and `scaleBound_of` (Corollary 2 from
  Theorem 1). No sorry. Main-term chain checked numerically first.
- 7dadae9, a4e8c8f `DoubleLog/Steps.lean`: statements of Proposition 8 (`LocalDecomposition`, on `B_{r/8}(y₀)`, remainder
  bound from the L² isometry), `FrozenFlow`, and Step 3 of Section 6 on one time interval (`EnergyGrowth`).
- 7f3ffce M4–M5 (D-w1): Cauchy–Pompeiu for both kernels; Lemma 6 (constant 10 instead of 5, free).
- bb0c067 M7–M8 (D-w3): Lemma 9 with constant 11; **`mixing_lemma : MixingLemma`** (Lemma 4).

## Workers
- D-w2 (since 19:46): Poincaré on disks (`Poincare.lean`, almost done), then torus Poincaré and `uniform_cost`.
- D-w1 (since 20:11): L² isometry of T, cutoffs χ and ϑ, Lemma 7 (i)–(ii) at radius r. Next: Proposition 8.
- D-w3 (since 20:11): `frozen_flow : FrozenFlow`, `energy_growth : EnergyGrowth`.

## Me, next
- Section 6 Steps 1, 2 and 4: interfaces for the smoothing (μᵢ, pigeonhole), the alignment bound (9), the grid and
  overlap counts, the frozen fields w_k and the bound on the deformation term; then the assembly of `bandEstimate`.

## Blockers
None.

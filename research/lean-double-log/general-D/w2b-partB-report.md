# w2b part B report: Grid.lean

File: `lean/Bressan/DoubleLog/Grid.lean` (556 lines). Imports Steps, Mixing, UniformCost.
Check: `cd lean && lake env lean Bressan/DoubleLog/Grid.lean` passes with no errors and no warnings.
No sorry/admit/axiom/native_decide; `#print axioms` for the three theorems: propext, Classical.choice, Quot.sound.

Proved, with the exact statements requested:
- `exists_grid_le`
- `sum_lintegral_ball_grid_le`
- `energy_id_le`

Remarks on the statements:
- `exists_grid_le` does not use `hper` (the squares tile the unit cell exactly); it is kept via `have _ := hper`.
- `sum_lintegral_ball_grid_le` uses `hN` only for `0 < N`, and not `hs` (the counting bound holds for any `s >= 0`:
  the map `(l,k) -> y_l - k` is injective into `xi + 2 rho Z^2` for all `s`). Both are in the statement as requested.
- `energy_id_le` uses `rho <= 1/8` only for nonemptiness of the complement of `periodicBall c rho`.

Reusable lemmas (namespace `Bressan.DoubleLog`):
- `sqIco a b h` (half-open square), `volume_sqIco`, `measurableSet_sqIco`, `unitCell_eq_sqIco`
- `gridIdx`, `gridPt_apply`, `gridSq`, `gridSq_disjoint`, `unitCell_eq_iUnion_gridSq`
- `lintegral_sum_gridPt`: `∫⁻ ξ in [0,2ρ)², Σ_ℓ f(gridPt ξ ρ ℓ) = ∫⁻ cell f`
- `lintegral_eq_tsum_cell`: `∫⁻ x in A, f = ∫⁻ x in unitCell, Σ'_k (shift k A).indicator f x` for periodic measurable `f`
- `count_le`, `card_le_of_near`: number of pairs `(ℓ,k)` with `x + lattice k ∈ ball (gridPt ξ ρ ℓ) s` is `≤ π(s+√2ρ)²/(4ρ²)`
- `exists_not_mem_periodicBall`, `sub_dist_le_gap` (`ρ - dist u c ≤ gap id id ρ u c`)
- `lintegral_log_ball_le`: `∫⁻_{B_ρ(c)} ofReal(log(ρ/(ρ-|u-c|))) ≤ ofReal(2πρ²)` (layer cake)

Not done: nothing omitted.

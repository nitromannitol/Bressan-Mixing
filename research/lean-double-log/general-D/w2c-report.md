# Report D-w2c: `frozenFieldStep_of`

## Statement proved

```lean
theorem Bressan.DoubleLog.frozenFieldStep_of (hd : LocalDecomposition) : FrozenFieldStep
```

The statement is exactly the one asked for, and `Steps.lean` is untouched. The proof is complete. There is no
`sorry`, `admit`, `axiom` or `native_decide` in any of my files.
`#print axioms Bressan.DoubleLog.frozenFieldStep_of` gives `[propext, Classical.choice, Quot.sound]`.

Every file compiles with no warning. A scratch file with `import Bressan` and `import Bressan.DoubleLog.Glue7`
(plus `ShearKernel`, `Perp`) gives no `already contains` error. All the generic names were prefixed:
`glueBump`, `glueRot`, `glueField`, `glueDiff`, `glueShift`, `glueShear`, `glueBounded`, `glueShearDens`,
`glueShearKernel`, `GlueLocalData`, `GlueData`, `GluePieceIdx`, `glue_*`.

## Files (all in `lean/Bressan/DoubleLog/`, imported by `Glue7.lean`)

| file | lines | content |
|---|---|---|
| `ShearKernel.lean` | 102 | `glueShearKernel`, measurability in parameters, Lemma 9: `lintegral_glueShearKernel_le` (constant 11) |
| `Perp.lean` | 102 | `perpv` (`∇^⊥`), `norm_perpv`, `perpL`, `divergence_perpv_fderiv` |
| `Glue.lean` | 349 | `GlueLocalData`; the local analysis at one grid point (`Tloc_bound`, the constant 126, norms of `q ∇^⊥ θ`) |
| `Glue2.lean` | 269 | `GlueData` (the data at all the grid points); the glued field `w = v - ∇^⊥ Q`; smooth, periodic, divergence free; the local formula `wf_sub_eq_sum` |
| `Glue3.lean` | 181 | `Sh`, its pointwise bound (clause A), measurability in parameters (B), periodicity (C) |
| `Glue4.lean` | 240 | average over the moving disks: cell unfolding, centre swap, Lemma 9 (`average_le`) |
| `Glue5.lean` | 234 | `∫θ = 4ρ²`; integral of the densities, the constants `1393` and `10¹⁰`; `average_bound` |
| `Glue6.lean` | 202 | `L¹` bound of `v - w` (Poincaré on `B_{3ρ}`, factor 37); `lintegral_sub_wf_le` |
| `Glue7.lean` | 155 | `glue_exists_stream_meanZero`; the main theorem |

Helper files, proved by the helpers and by General D, are used as they are:
`Bump.lean` (275), `LocalStream.lean` (230), `Theta.lean` (316), `Locfin.lean` (96),
`CellUnfold.lean` (49), `CenterSwap.lean` (66).

## Structure of the proof

1. The bump `β` (`exists_bump`) gives the partition of unity `θ_ℓ`.
2. At `r = 40ρ`, Proposition 8 gives `e n g vbd verr` at each grid point. The field `verr` is divergence free on
   `B_{5ρ}`, so it is `∇^⊥ q_ℓ` with `q_ℓ` of mean zero on `B_{3ρ}` (`exists_localStream`).
3. `w = v - ∇^⊥ Q` with `Q = Σ θ_ℓ q_ℓ`, summed over the lattice translates. The sum is locally finite.
4. Clause `L¹`: `|∇^⊥ P_ℓ| ≤ |verr| + (3/ρ)|q|` on `B_{3ρ}`. Poincaré gives `∫|q| ≤ 12ρ ∫|∇q|`, so the total is
   `37 ∫|verr|`, and `37 · 1000 · 40 · (1 + 40) ≤ 10⁸`.
5. Clause `Sh`: it is defined from the distance function only, and is a sum over `(ℓ, k)` of the shear term (Lemma 9)
   and the bounded part plus the gluing term. The pointwise bound comes from `Tloc_bound`.
6. Averaging clause: `11 · 126 + 6.5 = 1392.5 ≤ 1393` for the shears and the bounded part. The gluing term
   gives `126 · 40000 · 16π ≤ 10¹⁰` times the stated power. The factor `πρ²` of `lintegral_centers_eq` cancels
   `1/(πρ²)`.

## Limits and remarks

* The lines are not all within 100 characters (about 140 lines are longer, after the renaming).
* `Glue.lean` and `Glue2.lean` use a few `include h hρ0` variables; the lemmas that do not need them are `omit`ted.
* `ν, α₀, α₁, m ≥ 0` are derived from the hypotheses of `FrozenFieldStep` (they bound nonnegative quantities).
* `N ≥ 1000` is used only for `0 < N` and `ρ ≤ 1/8`.

## Reusable lemmas

* `lintegral_glueShearKernel_le`: Lemma 9, in `lintegral` form, for any open set `U` and any measurable `d ≥ 0`.
* `perpv`, `norm_perpv`, `divergence_perpv_fderiv`: `∇^⊥` and `div ∇^⊥ Q = 0`.
* `glue_exists_stream_meanZero`: stream function of mean zero for a divergence-free field on a disk.
* `lintegral_theta`: `∫ θ = 4ρ²`.
* `infDist_compl_add_lattice`, `isPer_image_periodicBall`, `measurable_infDist_centers`,
  `lintegral_inter_tsum_periodic`: periodic sets and distance functions.
* `GlueData.lintegral_Ktot_le`, `GlueData.average_le`: averaging of a lattice sum of local terms over `Φ(B_ρ(c))`.

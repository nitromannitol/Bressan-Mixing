# Worker C-w2 report: shift (uniqueness, stability) and mollification

All five targets are proved. Every file compiles with `lake env lean` with no errors and no warnings. None of them contains `sorry`, `axiom`, `admit` or a heartbeat override.

## Proved

| Target | Theorem | File |
|---|---|---|
| 1 | `shiftUniqueness` | `Superexponential/Ambrosio/Shift.lean` (committed by General C as aacc0f7) |
| 2 | `shiftStability` | `Superexponential/Ambrosio/Shift.lean` (committed by General C as aacc0f7) |
| 3 | `mollifySmooth` | `Superexponential/Ambrosio/MollifyBasic.lean` |
| 4 | `mollifyDivergenceFree` | `Superexponential/Ambrosio/MollifyDiv.lean` |
| 5 | `mollifyCost` | `Superexponential/Ambrosio/MollifyCost.lean` |

`Superexponential/Ambrosio/Mollify.lean` only imports `MollifyBasic`, `MollifyDiv` and `MollifyCost`. The three mollify theorems are stated in `Superexponential.Ambrosio`, with their `_root_` names. Every other lemma in the Mollify files sits in `Superexponential.Ambrosio.Mollify` or is private.

Supporting files:
- `TorusCell.lean` has the cell integral over `[0,1)²` as an iterated integral. It also has translation invariance of the cell integral of a periodic function (`cell_shift`), boundedness of continuous periodic functions (`periodic_bounded`) and integration by parts on the torus (`cell_ibp`).
- `MollifyFubini.lean` has `mollify_pair_cell` and `mollify_pair_cell_integrable`: `∫_cell (u*ρ_δ)ᵢ Ψ = ∫ ρ_δ(y) ∫_cell uᵢ(x) Ψ(x+y) dx dy`.

## Method

- **Targets 1 and 2.** Along any flow of `mollify δ u` the first coordinate is constant, so the velocity is constant and the time-one map is `x ↦ x + w x`. For `δ < η/4` the bad set lies in the strip `{x 0 within δ of α or β mod 1}`, which has area at most `4δ`.
- **Target 3.** `mollify δ u` is the convolution `ρ_δ ⋆ u`. Smoothness comes from `HasCompactSupport.contDiff_convolution_left`.
- **Target 4.** I avoided periodizing the bump. For a periodic test function `φ`, Fubini and `cell_shift` give `∫_cell Dφ·(u*ρ_δ) = ∫ ρ_δ(y) ∫_cell D(φ(·+y))·u dy = 0`. Integration by parts on the torus turns this into `∫_cell φ·div w = 0`, and `φ = div w` finishes. The pointwise conclusion uses `cell_shift` to move the cell so that a ball around `p` lies inside it.
- **Target 5.**
  - For `ψ = -Dw/√(|Dw|²+ε²)`, which is smooth periodic with Frobenius norm at most 1, integration by parts gives `∫_cell |Dw|²/S = Σᵢ ∫_cell wᵢ div ψᵢ`.
  - Fubini turns this into an average over `y` of `∫_cell u·div ψ(·+y)`. Each of these is at most `|Dv|(𝕋²)`, because the translate of `ψ` is admissible in `totalVariation`.
  - Since `|Dw|²/S ≥ |Dw| − ε`, letting `ε → 0` gives the bound.
  - No differentiation under the integral and no evenness of `ρ_δ` is needed.

## Not proved

Nothing is outstanding. Two helper files were written by a delegated worker: `TorusCell.lean` and `MollifyFubini.lean`. I read the output only through the build.

## Axioms

All five targets depend only on `[propext, Classical.choice, Quot.sound]`: `shiftUniqueness`, `shiftStability`, `mollifySmooth`, `mollifyDivergenceFree` and `mollifyCost`.

## Difficulties

- **Measurability in `cell_shift`.** `Measurable F` into a non-separable `E` does not give `AEStronglyMeasurable` on the cell. The worker handled this by splitting on whether `F` is a.e. strongly measurable on the cell. The statement is unchanged.
- **Instances on the plane.** Instance mismatches on `EuclideanSpace` derivatives (`HasDerivWithinAt`) were fixed by `exact` at default transparency instead of `simpa`.

## Part 2: `hamiltonianConserved`

`Superexponential.Ambrosio.Turn.hamiltonianConserved {a₁ a₂ ℓ : ℝ} (ccw : Bool) (h₀ : 0 < ℓ) (h₁ : ℓ ≤ 1) : HamiltonianConserved a₁ a₂ ℓ ccw` is proved.

It is in two files, both new. Neither has `sorry`, `axiom`, `admit` or a heartbeat override. Both compile with `lake env lean` with no warnings, and `lake build Superexponential.Ambrosio.TurnHamiltonian` succeeds. Helpers are in `Superexponential.Ambrosio.Turn.Ham`.

- `Superexponential/Ambrosio/TurnHamiltonianGeom.lean` is the geometry (289 lines).
- `Superexponential/Ambrosio/TurnHamiltonian.lean` is the analysis and the target (194 lines).

`#print axioms Superexponential.Ambrosio.Turn.hamiltonianConserved` gives `[propext, Classical.choice, Quot.sound]`.

Imports: `TurnCoords`, the untracked file by C-w3, which I did not edit; `MollifyBasic`, `MollifyDiv` and `Shift` from my own files. I used `rep`, `sup`, `liftCenter`, `dist_center`, `turnField_project`, `project_apply` and `rep_eq_self` from `TurnCoords`.

### Proof structure

- **Centered coordinates.** `Y p = rep (p - c̃)`. Then `hamiltonian p = hH (Y p)` and `turnField (project p) = squareField σ ℓ (Y p)`. `H` is periodic and `ℓ`-Lipschitz for the Euclidean distance of the plane.
- **Gradient of `H`.** I computed `lineDeriv H` in three regions, each by an eventual equality along the line:
  - inside the square with `|y₁| < |y₀|`: `2 y₀ v₀`;
  - inside the square with `|y₀| < |y₁|`: `2 y₁ v₁`;
  - outside the square: `0`.
- **Exceptional set.** It is `{sup (Y p) = ℓ/2} ∪ {|Y p 0| = |Y p 1|}`, so a countable union of translates of six lines, hence null. It is `volume_hyperplane` (via `Measure.addHaar_submodule`) plus `volume_exceptional` and `ae_not_exceptional`. This gives `ae_field_eq`: almost everywhere, `u = σ J ∇H` with `∇H` the line-derivative gradient.
- **Smoothness of `H_δ`.** `H_δ = H ⋆ ρ_δ` is smooth by `HasCompactSupport.contDiff_convolution_right`.
- **Derivative of `H_δ`.** `fderiv_Hδ` is `HasCompactSupport.hasFDerivAt_convolution_right` for `D(H ⋆ ρ_δ)`. `fderiv_Hδ_eq` is `LipschitzWith.integral_lineDeriv_mul_eq` against `z ↦ ρ_δ(x - z)`, giving `∂ᵥ H_δ(x) = ∫ ρ_δ(x-z) lineDeriv H z v dz`.
- **The mollified field.** `mollify_turn_eq` shows `(u * ρ_δ) = σ J ∇H_δ` at every point. It uses `mollify_apply`, a coordinate formula by change of variables `y = x - z`.
- **Conservation.** `H_δ ∘ φ(·, x)` has derivative `0` within `[0, 1]`, since `∇H_δ · σ J ∇H_δ = 0`, so it is constant (`constant_of_derivWithin_zero`). `Hδ_close` gives `|H_δ - H| ≤ ℓ δ`, so `|H(φ t x) - H x| ≤ 2ℓδ`.

### Difficulties

- The instance mismatches on `Plane` derivatives needed `exact`, or an explicit `rw` of the derivative, in place of `simpa` and `convert`.
- Cut locus: the exceptional set only needs `{sup Y = ℓ/2}` and `{|Y 0| = |Y 1|}`. The cut locus `|Y i| = 1/2` never enters, because inside the square `sup Y < ℓ/2 ≤ 1/2`, and outside I use the continuity of the torus distance.

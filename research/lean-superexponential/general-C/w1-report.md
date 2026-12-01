# Task C-w1 report: `smoothFlows` and `flowsOfFields`

Both targets are proved. No `sorry`, `axiom` or `admit`. Every file compiles with `lake env lean`
and no warnings. Nothing is committed (General C does that). The files below are untracked in
`~/bressan-lean-C/lean/Superexponential/Ambrosio/`.

## Theorems and files

| Theorem | File |
|---|---|
| `Superexponential.Ambrosio.smoothFlows : SmoothFlows` | `SmoothFlow.lean` |
| `Superexponential.Ambrosio.flowsOfFields : FlowsOfFields` | `FlowOfField.lean` |

Supporting files (namespace `Superexponential.Ambrosio.ODE` unless noted):

- `ODE.lean` (343 lines). Imports only Mathlib.
  - `IsGlobalFlow`: a flow of an autonomous field, defined for all real times.
  - `IsGlobalFlow.unique`, `traj_unique`, `traj_eqOn_Icc`, `solution_eqOn_Ioo`: uniqueness.
  - `exists_isGlobalFlow`: a bounded Lipschitz field has a global flow. This is Picard–Lindelöf
    on `[-n, n]`, glued by uniqueness.
  - `IsGlobalFlow.dist_le`, `continuous_one`, `norm_sub_le`: Grönwall, and the bound `‖Φ t x - x‖ ≤ M|t|` for all real `t`.
  - Linear ODE on `[0, 1]` with the radial retraction, copied from the old library.
- `SmoothFlowVariation.lean` (132 lines). Step 3 of the plan.
  - `uniform_taylor`.
  - `flow_hasFDerivAt`: `Φ t` is differentiable and its derivative solves the variational equation.
  - Generalized from the old plane version to any Banach space and an autonomous compactly supported `C¹` field.
- `SmoothFlowBoot.lean` (265 lines). Steps 2 and 4–7.
  - The class `IsK` (smooth, compact support).
  - `exists_augmented`: the augmented field `β·(f y, Df(y)∘A)` and its time-one map `Ψ 1 (x, id) = (Φ 1 x, DΦ₁ x)`.
  - Induction: `SmoothTimeOne n`, `smoothTimeOne_succ`, `smoothTimeOne`, `IsK.contDiff_one`.
  - `IsK.contDiff_uncurry`: time as a variable, using the field `(0, χ(τ) f(y))` on `ℝ × E`.
  - `contDiff_uncurry_of_bounded`: localization for a bounded smooth field.
- `SmoothFlow.lean` (68 lines; namespace `Superexponential.Ambrosio`).
  - `bounded_lipschitz_of_periodic`: a smooth periodic field on the plane is bounded and Lipschitz.
  - `smoothFlows`.
- `FlowLiouville.lean` (111 lines; namespace `Superexponential.Ambrosio`). Imports `Smoothing.FlowDivergence` for `e₀`, `e₁`, `columns_apply`, `det_columns` and `trace_columns`.
  - `flow_column_variation` and `flow_det_eq_one`.
  - The old `Smoothing/Liouville.lean` is written for `ℝ × ℝ`, so I adapted it to `Plane` and to autonomous flows.
- `FlowOfField.lean` (140 lines; namespace `Superexponential.Ambrosio`). Imports `SmoothFlow` and `FlowLiouville`.
  - The group law `flow_comp`, bijectivity of each map, and equivariance by uniqueness.
  - `measurePreserving_of_det`, copied from `PeriodicMotion`.
  - `gradientSize_smul`.
  - `flowsOfFields`.

## Main design points and difficulties

- No choice of flow is made. `P n` ("`Φ 1` is `C^n`") is stated for every `Φ` with `IsGlobalFlow f Φ`.
  Uniqueness of flows for Lipschitz fields makes this independent of the choice.
- Universes: `P n` is stated for `E : Type u`, and `E × (E →L[ℝ] E) : Type u`, so the induction closes. `FiniteDimensional ℝ (E × (E →L[ℝ] E))`, `CompleteSpace` and the `ContDiffBump` instance come for free from finite-dimensionality.
- Because the field is in `𝒦` (smooth, compact support), `uniform_taylor` is global and short. The old version needed a compact set around a curve.
- The bound `‖J t‖ ≤ e^K`, needed so the bump `β` equals 1 along `(Φ t x, J t)`, comes from `HasFDerivAt.le_of_lipschitz` applied to the Lipschitz bound on `Φ t`.
- Time as a variable: the global flow is used at negative times through `s ↦ Φ(sτ) x`.
- `FlowsOfFields` does not use `Superexponential.Smoothing.Liouville`, which is for `ℝ × ℝ`. I redid its mixed-derivative argument on `Plane` with the global smooth flow, so `det D(φ t) = 1` holds at all times and the localization is not needed.
- The profile is `Real.smoothTransition`. The cost is exactly `∫_cell |Dw|`, using `Monotone.deriv_nonneg` and `∫₀¹ χ' = χ 1 - χ 0 = 1`.
- The `Plane` instance paths (`PiLp` against `WithLp`) caused a few defeq mismatches. They were fixed with `exact`, a type ascription and `fderiv_fun_const_smul`.

## What is not proved

Nothing in the two targets is open. I did not touch `Statements.lean` or any file I do not own.

## Axioms

```
'Superexponential.Ambrosio.smoothFlows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.Ambrosio.flowsOfFields' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Part 2: `FlowsDescend`, `MovesPreserveArea`, `MovesContinuousInMeasure`

All three are proved. No `sorry`, `axiom` or `admit`. The three files compile with `lake env lean`
and no warnings, and nothing is committed. New files are in `lean/Superexponential/Ambrosio/`:

| Theorem | File |
|---|---|
| `Superexponential.Ambrosio.flowsDescend : FlowsDescend` | `Descend.lean` (194 lines) |
| `Superexponential.Ambrosio.movesPreserveArea : MovesPreserveArea` | `Moves.lean` (193 lines) |
| `Superexponential.Ambrosio.movesContinuousInMeasure : MovesContinuousInMeasure` | `MovesContinuous.lean` (195 lines, imports `Moves`) |

Helpers are in `Superexponential.Ambrosio.Descend` and `Superexponential.Ambrosio.Moves`.

### `FlowsDescend`

- `φ 1` equals the time-one map `F` of the global flow of `w` from `smoothFlows`. The proof is uniqueness on `[0,1]` (`traj_eqOn_Icc`), since `w` is Lipschitz.
- `F` is a measure-preserving, `ℤ²`-equivariant bijection with inverse `φ' (-1)`. These facts come from `FlowOfField.lean`: `flow_comp`, `flow_equivariant`, `measurePreserving_of_det`, `flow_det_eq_one`.
- `Descend.exists_descent` is the general lemma. A measure-preserving equivariant bijection of the plane with equivariant inverse gives `Φ : TwoTorus ≃ᵐ TwoTorus` with `project ∘ F = Φ ∘ project`.
- The torus map is `quotientMap F z = project (F (lift z))`. Here `lift z` is the point of the unit cell over `z`, built from `AddCircle.measurableEquivIco` through `Shear.coords.symm`.
- Area preservation does not use the cell-splitting argument suggested in the task. I used Mathlib's fundamental-domain API instead.
  - `ZSpan.isAddFundamentalDomain'` shows the unit cell is a fundamental domain for the lattice spanned by the standard basis.
  - `IsAddFundamentalDomain.preimage_of_equiv` shows `F ⁻¹' unitCell` is one too.
  - `IsAddFundamentalDomain.measure_set_eq` then gives `volume (F ⁻¹' A ∩ cell) = volume (F ⁻¹' A ∩ F ⁻¹' cell) = volume (A ∩ cell)` for every measurable periodic `A`.
  - `TorusArea.cell_volume` transfers this to the torus.
- Difficulties:
  - `Countable` for the lattice subgroup is not found by instance search on `.toAddSubgroup`; I added it with `inferInstanceAs`.
  - `Repair.project` and `project` are defeq but not syntactically equal; I used type ascriptions.

### `MovesPreserveArea`

- **Shift.** A shift is `MeasurePreserving.skew_product` of the identity with `y ↦ if x ∈ C then y + s else y`, where `C = ↑'' [α, β]` is closed, hence measurable.
- **Turn.** Two facts are used.
  - On the torus with the max metric, `square a₁ a₂ ℓ` is exactly `Metric.ball (center a₁ a₂ ℓ) (ℓ/2)`. This is `square_eq_ball`, true for all `ℓ > 0`.
  - The quarter turn `R` is an isometry of the whole torus fixing the center, so `R ⁻¹' S = S`. It is also measure-preserving on the torus: a swap composed with a reflection and a translation.
  - Then `volume (f ⁻¹' T) = volume (R ⁻¹'(T ∩ S)) + volume (T \ S) = volume T`.
  - I did not need `SmoothMoves.turn_map_eq` or the old `Turns.Move.measurePreserving`.
- A shift does not need validity; the turn needs none either.

### `MovesContinuousInMeasure`

- `ρ := η / 8`, and the bad set has area at most `8ρ = η`.
- Each move is an isometry of the torus metric on each piece, which is `shift_dist` and `turn_dist`. So a bad point `z` has a `w` within `ρ` on the other side of the piece. `subset_of_isometry_on_pieces` formalizes this for `ρ ≤ η`.
- Shift: `arc_boundary` shows `z.1` is within `ρ` of `↑α` or `↑β`. Area is at most `4ρ`.
- Turn: `r - ρ < dist z c < r + ρ` with `r = ℓ/2`. The set lies in two products (annulus × ball), each of area at most `4ρ`, by `volume_annulus_le` (from `AddCircle.volume_closedBall`). Area is at most `8ρ`.
- `dist_coe_lt_iff` is the one circle fact used everywhere: `dist x ↑t < r ↔ ∃ u, |u - t| < r ∧ x = ↑u`. It follows from `UnitAddCircle.norm_eq` and `round_le`.
- No validity hypothesis is used (the statement's `m.Valid` is ignored). The bound `8ρ` holds for every `α, β, ℓ`.

### Axioms

```
'Superexponential.Ambrosio.flowsDescend' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.Ambrosio.movesPreserveArea' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superexponential.Ambrosio.movesContinuousInMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Part 3: `TurnUniqueness`

`Superexponential.Ambrosio.turnUniqueness : TurnUniqueness` is proved, following the plan of
`TurnUnique.lean`. No `sorry`, `axiom` or `admit`. The three new files compile with `lake env lean`
and no warnings; nothing is committed. `TurnUnique.lean` is unchanged, and I did not edit
`TurnPhase.lean`, `TurnCoords.lean`, `TurnDefs.lean`, `RLF.lean` or `ActionAngle.lean`.

| File (namespace `Superexponential.Ambrosio.Turn`) | Contents |
|---|---|
| `TurnUniqueAction.lean` (141 lines) | `act` and `lipschitzWith_act`; `hasFDerivAt_act_zero` and `_one`; `exists_act_deriv` |
| `TurnUniquePhase.lean` (185 lines) | `phaseDeriv_squareField`; `norm_phaseDeriv_le`; `ctr_sub_eq`; `lipschitzOn_phase_ctr` |
| `TurnUniqueMain.lean` (166 lines) | `exists_phase_deriv`; `norm_turnField_le`; `lipschitz_of_solves`; `turnUniqueness` (in `Superexponential.Ambrosio`) |

### What each piece does

- **Action derivative (`exists_act_deriv`).** Off `diagSet`, `ctr` is locally a translation, so the action is `|q 0 - a|` or `|q 1 - b|` near `p`. Its derivative is `sign • coord i`, and the field has that coordinate equal to zero (`squareField_apply_zero` and `_one`). The action is 1-Lipschitz because `R = dist (project p) c` and `project` is 1-Lipschitz.
- **Phase speed (`phaseDeriv_squareField`).** For `0 < sup y < ℓ/2`, `DE(y)(squareField y) = (iπσ/2) E(y)` exactly. From `phase_speed` with `z = 0`, the error is at most `3πδ/r` for every small `δ > 0`, so it is zero.
- **Lipschitz phase along `γ` (`lipschitzOn_phase_ctr`).** I did not use the constancy of `nearest (γ t - c̃)`.
  - For `|t - s| < Δ = min (r/(2L)) ((1-2r)/(2L))` the integer lattice shift between `ctr (γ t)` and `ctr (γ s)` is zero. `ctr_sub_eq` shows this, since both centered points lie in `[-r, r]²` with `r < 1/2` and `‖γ t - γ s‖ < 1 - 2r`.
  - On that range the mean value inequality on the segment gives `‖ΔE‖ ≤ (π/r)‖Δγ‖`. Along the segment `sup ≥ r/2`, so `‖DE‖ ≤ π/(2 sup) ≤ π/r`.
  - For `|t - s| ≥ Δ` the bound is `‖ΔE‖ ≤ 2 ≤ (2/Δ)|t - s|`.
- **Assembly.** For almost every `x`: `hX.solves`, `ae_hasDerivAt_traj` and `ae_avoid_null (volume_diagSet)` hold, and `x ∉ diagSet ∪ boundarySet`.
  - `γ` is `ℓ`-Lipschitz (`lipschitz_of_solves`, from the integral equation and `‖u‖ ≤ ℓ`).
  - `action_const` gives `R (γ t) = R x`.
  - If `R x > ℓ/2`, then `u (γ τ) = 0` for all `τ`, so `γ 1 = x` and `turn_map_of_ge` applies.
  - If `R x < ℓ/2`, then `R x > 0` because `x ∉ diagSet`, and `angle_advance` gives `phase (ctr (γ 1)) = phase (rot σ (ctr x))` by `phase_rot`. `norm_sub_le` (the reconstruction) then gives `ctr (γ 1) = rot σ (ctr x)`, and `turn_map_of_lt` and `project_eq_center_add_rep` conclude.

### Difficulties

- The two names `turnField_eq` (`Superexponential` and `Turn`) clash in `Superexponential.Ambrosio` with `open Turn`; I wrote `Turn.turnField_eq` there.
- `rw [if_neg]` on `squareField` needed `sup` unfolded to `max`.
- `Turn.norm_sub_le` clashes with the root `norm_sub_le`; I used `_root_.norm_sub_le` for the triangle inequality.

### Axioms

```
'Superexponential.Ambrosio.turnUniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

# Task C-w1, part 3: uniqueness of the regular Lagrangian flow of the turn (`TurnUniqueness`)

Same setting and rules as before (`w1-task.md`). Part 2 is reviewed and committed (`7b2ffd2`).

## Files

- You now own `lean/Superexponential/Ambrosio/TurnUnique.lean` (started by General C; it compiles;
  extend it, split it into `TurnUnique*.lean` if long). Keep its existing lemmas.
- Read (do not edit): `Ambrosio/RLF.lean` and `Ambrosio/ActionAngle.lean` (General C, committed:
  `IsRegularLagrangianFlow.ae_avoid_null`, `IsRegularLagrangianFlow.ae_hasDerivAt_traj`,
  `action_const`, `angle_advance`, `eq_of_ae_hasDerivAt_zero_Icc`), and C-w3's committed
  `TurnDefs.lean`, `TurnCoords.lean`, `TurnPhase.lean` (`sup`, `rep`, `nearest`, `liftCenter`,
  `squareField`, `rot`, `phase`, `phaseDeriv`, `hasFDerivAt_phase`, `phase_speed`, `phase_rot`,
  `sup_rot`, `norm_phase`, `norm_sub_le` (reconstruction), `dist_center`, `turnField_project`,
  `project_eq_center_add_rep`, `turn_map_of_ge`, `turn_map_of_lt`, `sup_pos`). C-w3 is still
  working in its files (`TurnStability.lean` and maybe additions to `TurnPhase.lean`); do not edit
  them.

## Target

```lean
theorem turnUniqueness : TurnUniqueness   -- Superexponential.Ambrosio, Statements.lean
```
```lean
def TurnUniqueness : Prop :=
  ∀ (a₁ a₂ ℓ : ℝ) (ccw : Bool), 0 < ℓ → ℓ ≤ 1 → ∀ X : ℝ → Plane → Plane,
    IsRegularLagrangianFlow (turnField a₁ a₂ ℓ ccw ∘ project) X →
      ∀ᵐ x, project (X 1 x) = (Move.turn a₁ a₂ ℓ ccw).map (project x)
```

## What `TurnUnique.lean` already has

`ctr` (centered coordinates `rep (p - c̃)`), `turnField_eq` (`u p = squareField σ ℓ (ctr p)`),
`dist_eq_sup` (`dist (project p) c = sup (ctr p)`), `norm_squareField_le`, `ctr_eventuallyEq`
(off the jump lines `ctr` is locally `q ↦ q - c̃ - lattice k`), `volume_level_zero`,
`volume_null_of_levels`, `diagSet` (diagonals and jump lines of `ctr`) with `volume_diagSet = 0`,
`boundarySet` (`sup (ctr p) = ℓ/2`) with `volume_boundarySet = 0`.

## Plan (see the module docstring of `TurnUnique.lean`)

Fix the turn, `σ := sgn ccw`, `u := turnField a₁ a₂ ℓ ccw ∘ project`, `R p := dist (project p) c`
(`= sup (ctr p)`), `N := diagSet a₁ a₂ ℓ`.

1. *Action derivative.* For `p ∉ N` there is `L` with `HasFDerivAt R L p` and `L (u p) = 0`: near
   `p`, `ctr` is a translation (`ctr_eventuallyEq`; off the jump lines), and `|ctr q 1| < |ctr q 0|`
   (or the reverse) persists, so `R q = |q 0 - a|` (or `|q 1 - b|`) near `p`, with derivative
   `sign • coord 0` (`hasDerivAt_abs`, `HasDerivAt.comp_hasFDerivAt`); and `u p = squareField σ ℓ
   (ctr p)` has that coordinate zero (it is `vec 0 _`, `vec _ 0` or `0`). `R` is 1-Lipschitz
   (`dist_project_le_sup`, `sup ≤ ‖·‖`).
2. *Almost every `x`.* Combine: `hX.solves`, `hX.ae_hasDerivAt_traj`, `hX.ae_avoid_null
   (volume_diagSet …)`, and `x ∉ diagSet ∪ boundarySet` (null). For such `x`, `γ t := X t x` is
   `ℓ`-Lipschitz on `[0, 1]` (from the integral equation and `‖u‖ ≤ ℓ`,
   `intervalIntegral.norm_integral_le_of_norm_le_const`), so `action_const` gives
   `R (γ t) = R x` for `t ∈ [0, 1]`.
3. *Outside* (`R x > ℓ/2`): `u (γ τ) = 0` for all `τ ∈ [0, 1]`, so `γ 1 = x` by the integral
   equation, and `turn_map_of_ge`.
4. *Inside* (`0 < R x < ℓ/2`; `R x > 0` because `ctr x ≠ 0`, as `x ∉ diagSet`): the phase
   `E p := phase (ctr p)`.
   - `angle_advance` with `σ' := π σ / 2` and `N`. Its hypotheses:
   - `hEd`: at `γ t` (where `R = R x < ℓ/2 ≤ 1/2`, so off the jump lines and `ctr` is locally a
     translation), `E` has derivative `phaseDeriv (ctr (γ t))` (`hasFDerivAt_phase`, composed with
     the translation), and `phaseDeriv y (squareField σ ℓ y) = (iπσ/2) phase y` for
     `0 < sup y < ℓ/2`: apply `phase_speed` with `z = 0` and every small `δ > 0` (the bound
     `3πδ/r` then forces equality).
   - `hEγ` (Lipschitz along `γ`): with `r := R x`, for `|t - s| ≤ r/(2ℓ)` the segment between
     `ctr (γ s)` and `ctr (γ t)` lies in a ball where `sup ≥ r/2` and `ctr` is one translation, so
     `‖E (γ t) - E (γ s)‖ ≤ (π/r) ℓ |t - s|` (`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`,
     with `‖phaseDeriv y‖ ≤ (π/2)/sup y` from `phaseDeriv_apply`); for `|t - s| > r/(2ℓ)` use
     `‖ΔE‖ ≤ 2`. Note that `nearest (γ t - c̃)` is constant in `t` (continuity of `γ` and
     `sup (ctr (γ t)) < 1/2`), which simplifies this.
   - `hEb`: `norm_phase`.
   - Conclusion: `phase (ctr (γ 1)) = exp(iπσ/2) phase (ctr x) = phase (rot σ (ctr x))`
     (`phase_rot`), and `sup (ctr (γ 1)) = sup (ctr x) = sup (rot σ (ctr x))` (`sup_rot`); so
     `ctr (γ 1) = rot σ (ctr x)` (`norm_sub_le`), and `project (γ 1) = project (c̃ + ctr (γ 1))`
     (`project_eq_center_add_rep`) `= (Move.turn …).map (project x)` (`turn_map_of_lt`).

## Report

Append "Part 3" to `w1-report.md` (theorem, files, difficulties, `#print axioms turnUniqueness`).
Then stop.

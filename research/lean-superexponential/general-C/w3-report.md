# w3 report: stability of the turn under mollification (TurnStability)

Worktree `~/bressan-lean-C/lean`; all files below compile with `lake env lean`/`lake build`, no `sorry`, no new axioms, no linter warnings.

## What is proved

Files (all in `lean/Superexponential/Ambrosio/`, namespace `Superexponential.Ambrosio.Turn`):

* `TurnDefs.lean` (unchanged since General C's snapshot): `sgn`, `sup` (= R), `liftCenter`, `vec`, `squareField` (= V), `rot`, `phaseAngle`, `phase` (= E), `hamiltonian` (= H), `HamiltonianConserved` (statement of fact 4).
* `TurnCoords.lean` (**compiles**; imports `TurnDefs` and the library file `Superexponential.TurnFieldTorus`): basic `sup` facts (`abs_le_sup_zero/one`, `sup_sub_le`, `sup_pos`, ...), `nearest`, `rep` (representative in [-1/2,1/2)²), `dist_project_eq`, `dist_project_le_sup`, `dist_center` (torus distance to the center = `sup (rep p)`), `turnField_project` (the field of the turn in centered coordinates = `squareField σ ℓ (rep p)`), `project_mem_square_iff`, `turn_map_of_lt` (the move is `project (c̃ + rot σ (rep (x - c̃)))` inside the square), `turn_map_of_ge` (it fixes the point outside).
* `TurnPhase.lean` (part A, facts 1-3; imports `TurnCoords`):
  * fact 1: `hasFDerivAt_phase` (`phase` is differentiable off the origin, with derivative `phaseDeriv y h = (iπ/4) E(y) (y₀h₁ - y₁h₀)/R(y)²`, via `HasFDerivWithinAt.union` of the two half-sectors);
  * fact 2: `phase_speed` (`‖DE(y)(V(y - z)) - (iπσ/2)E(y)‖ ≤ 3π δ/r` for `r ≤ R y ≤ ℓ/2 - δ`, `4δ ≤ r`, `‖z‖ < δ`; reduced to the real inequality `key_real`);
  * fact 3: `norm_sub_le` (`‖y - y'‖ ≤ 2|R y - R y'| + 4 R(y) ‖E y - E y'‖`, through `norm_sub_le_of_sup_eq` and the explicit 16-Lipschitz inverse parametrisation `squareP`/`coord_eq` of the boundary of the square by the phase);
  * `phase_rot` (`E(rot y) = exp(iπσ/2) E(y)`), `phase_smul` (0-homogeneity), `sup_rot`, `norm_phase`.
* `TurnStability.lean` (part C):
  * mollification: `mollify_lattice` (periodicity of `ū`), `mollify_apply`, `normed_smul_uT_eq`, `phaseDeriv_mollify_bound` (fact 7's integral form);
  * `confine` (fact 5, pure real lemma), `good_point` (facts 5-8: for a point at distance in `[2r, ℓ/2 - δ - δ/r]` of the center, `dist (project (φ 1 x)) (move (project x)) ≤ 21 δ/r`), using `hH : HamiltonianConserved`;
  * `mollify_eq_zero_of_far`, `flow_const_of_far` (fact 9);
  * `badSet`, `volume_badSet_le` (fact 10, torus balls via `AddCircle.volume_closedBall`);
  * **`turnStability_of_hamiltonian : (∀ a₁ a₂ ℓ ccw, 0 < ℓ → ℓ ≤ 1 → HamiltonianConserved a₁ a₂ ℓ ccw) → TurnStability`** (fact 11, parameters `r = min (1/8) (η/16)`, `δ₀ = min (r²/2) (r/4) (rη/21) (rℓ/4) (ℓ/4)`).

`#print axioms turnStability_of_hamiltonian`: `[propext, Classical.choice, Quot.sound]` (same for `good_point`).

## What is not done

* `theorem turnStability : TurnStability` itself: it needs `hamiltonianConserved` (part B, reassigned to C-w2; I did not write `TurnHamiltonian.lean`). Once it exists:
  `theorem turnStability : TurnStability := turnStability_of_hamiltonian fun a₁ a₂ ℓ ccw h₁ h₂ => hamiltonianConserved a₁ a₂ ℓ ccw h₁ h₂`.
  The `HamiltonianConserved` statement in `TurnDefs.lean` (all `δ > 0`, all flows `φ` of `mollify δ (turnField .. ∘ project)`, all `x`, all `t ∈ [0,1]`: `|H(φ t x) - H x| ≤ 2 ℓ δ`) is exactly what `good_point` consumes.

## Notes / changes to committed files

* No theorem name or statement of `TurnDefs`/`TurnCoords`/`TurnPhase` changed; in `TurnPhase.lean` I only removed linter warnings inside the proofs of `exp_angle_eq` and `phase_rot` after your snapshot.
* The trajectory argument does not need the "continuity + dichotomy" of fact 6 in the form of the brief: `rep p = p` when `sup p < 1/2` gives the dichotomy directly, and an intermediate-value argument keeps `sup (ŷ t) < 1/2` (`good_point`).
* The area computation does not need `r ≤ √η/8`: `r = min (1/8) (η/16)` suffices; `δ₀` depends on `ℓ` (so that `ℓ/2 - δ - δ/r ≥ 0`), which the statement allows.

## Difficulties

None blocking. The fiddliest parts were the phase facts at the diagonal (`exp_angle_diag`, `phase_rot` by cases) and the reconstruction (`squareP`, `coord_eq`).

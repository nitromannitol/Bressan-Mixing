# Task C-w3: stability of the turn under mollification (`TurnStability`)

You are a worker of General C. You prove one fixed Lean statement, through intermediate lemmas
whose design is up to you within the plan below. You do not commit or push (General C does). Stop
when your report is written.

## Setting

- Worktree `~/bressan-lean-C`, Lean package `lean/`. Mathlib is prebuilt; never run
  `lake exe cache get`, never delete `.lake`, do not clone. About 6 GB of disk are free.
- The library `lean/Superexponential/` **imports only Mathlib** (and its own files). Never import
  `Bressan.*`.
- Read first: `lean/Superexponential/Statement.lean` (`square`, `quarterTurn`, `Move.map`, `Plane`,
  `lattice`, `unitCell`), `lean/Superexponential/Torus.lean` (`project`),
  `lean/Superexponential/AppendixFields.lean` (`turnField`, `centered`, `turnCenter`),
  `lean/Superexponential/ChordCells.lean` (`volume_lift_inter_cellAt`: the unit cell projects
  measure-preservingly onto the torus) and `lean/Superexponential/Ambrosio/Statements.lean` (your
  target `TurnStability`, `bump`, `mollify`, `IsFlow`, `MollifiedFlowsConverge`,
  `volume_unitCell_ne_top`). Do not edit any of these.
- Build what you import with `cd ~/bressan-lean-C/lean && lake build Superexponential.Ambrosio.Statements Superexponential.ChordCells`,
  then check your files with `lake env lean Superexponential/Ambrosio/<File>.lean`.
- Use the skills `lean-proof-patterns`, `lean-search-discovery` and `lean-learnings`.

## Files you own (create them; edit nothing else)

- `lean/Superexponential/Ambrosio/TurnDefs.lean` — definitions only (write it first, so that
  General C can hand a part of the work to another worker).
- `lean/Superexponential/Ambrosio/TurnPhase.lean` — part A (geometry of the phase).
- `lean/Superexponential/Ambrosio/TurnHamiltonian.lean` — part B (the mollified flow nearly
  conserves `‖y‖_∞`). General C may reassign this part to another worker; if so it will tell you.
- `lean/Superexponential/Ambrosio/TurnStability.lean` — part C and the target.

Namespace `Superexponential.Ambrosio.Turn` (or `Superexponential.Ambrosio`).

## Target

```lean
theorem turnStability : TurnStability
```
```lean
def TurnStability : Prop :=
  ∀ (a₁ a₂ ℓ : ℝ) (ccw : Bool), 0 < ℓ → ℓ ≤ 1 →
    MollifiedFlowsConverge (turnField a₁ a₂ ℓ ccw ∘ project)
      (fun x => (Move.turn a₁ a₂ ℓ ccw).map (project x))
```

## The mathematics

Fix the turn, `σ := if ccw then 1 else -1`, the center `c := turnCenter a₁ a₂ ℓ` on the torus and
its lift `c̃ := (a₁ + ℓ/2, a₂ + ℓ/2)` in the plane. Write `u := turnField a₁ a₂ ℓ ccw ∘ project`,
`ū := mollify δ u`. In centered coordinates `y = x - c̃`:

* `R(y) := max |y₀| |y₁|` (the action). On the torus, `R` of the centered representative is
  `dist z c` (the torus metric is the max of the two circle distances) — use this: it is
  continuous and 1-Lipschitz, and `project x ∈ square a₁ a₂ ℓ ↔ dist (project x) c < ℓ/2` (for
  `ℓ ≤ 1`).
* The square field `V(y) := if R y < ℓ/2 then (if |y₁| < |y₀| then (0, 2σ y₀) else (-2σ y₁, 0)) else 0`;
  `u (c̃ + y) = V y` when `R y < 1/2` (the centered representative of `y` is `y`).
* The quarter turn `rot y := (-σ y₁, σ y₀)`; `R (rot y) = R y`, and `(Move.turn …).map (project x)
  = project (c̃ + rot y)` when `R y < ℓ/2` (`quarterTurn`), while the move fixes `project x` when
  `R y ≥ ℓ/2`.
* The phase `E : Plane → ℂ`, `E(y) := exp(2πi Θ(y))`, where `Θ` is the normalized arc length along the
  square `{R = R(y)}`: `Θ = y₁/(8y₀)` on the right triangle `{y₀ > |y₁|}`, `1/4 - y₀/(8y₁)` on the
  top `{y₁ ≥ |y₀|}`, `1/2 + y₁/(8y₀)` on the left, `3/4 - y₀/(8y₁)` on the bottom (choose closed/open
  boundaries consistently). So `E = sign(y₀)·exp(iπ y₁/(4y₀))` on the left and right triangles and
  `E = i·sign(y₁)·exp(-iπ y₀/(4y₁))` on the top and bottom ones. `|E| = 1`, `E` is `0`-homogeneous,
  `E (rot y) = exp(iπσ/2) · E y`.

**Facts.**

1. *`E` is `C¹` off the origin.* On each closed triangle the formula is smooth near the triangle,
   and at a diagonal point `(a, a)` both formulas have the same value (`Θ = 1/8`) and the same
   derivative (`∇Θ = (-1, 1)/(8a)`). So `E` has a derivative at every `y ≠ 0`
   (`HasFDerivWithinAt.union` of the two closed half-sectors, then `hasFDerivWithinAt_univ` via a
   neighbourhood). On the right triangle `DE(y) h = (iπ/4) E(y) (y₀ h₁ - y₁ h₀)/y₀²`.
2. *Phase speed.* `DE(y) (V(y)) = (iπσ/2) E(y)` for `R y < ℓ/2` (off the origin), **and more**: if
   `R y ≥ r`, `R y ≤ ℓ/2 - δ`, `4δ ≤ r` and `‖z‖ ≤ δ`, then
   `‖DE(y) (V(y - z)) - (iπσ/2) E(y)‖ ≤ C δ / r` (say `C = 3π`). Proof by cases: `y` and `y - z` lie
   in the same triangle or in adjacent ones (not opposite ones, as `‖z‖ ≤ δ ≤ r/4`). Same triangle,
   e.g. the right one: `DE(y)(V(y - z)) = (iπσ/2) E(y) (1 - z₀/y₀)`. Adjacent, e.g. `y` right and
   `y - z` top: `DE(y)(V(y - z)) = (iπσ/2) E(y) · y₁ (y₁ - z₁)/y₀²`, and `y₁, y₁ - z₁` are within
   `3δ` of `y₀`. The four rotations of these cases are alike (you may prove equivariance under
   `rot` to reduce them, or do them directly). No Lipschitz bound on `DE` is needed.
3. *Reconstruction.* If `0 < R y ≤ 1/2` and `0 < R y'`, then
   `‖y - y'‖ ≤ 2 |R y - R y'| + 4 R(y) ‖E y - E y'‖`. (Scale `y'` to `y'' := (R y / R y') • y'`:
   same phase, `‖y' - y''‖ ≤ 2 |R y - R y'|`; two points on the same square of half-side `ρ` are at
   Euclidean distance at most the arc length `8ρ d(Θ, Θ'')`, with `d` the distance in `ℝ/ℤ`, and
   `4 d ≤ |e^{2πiΘ} - e^{2πiΘ''}|`.) Any correct variant with other constants is fine.
4. *Hamiltonian (part B).* Let `H(x) := min (dist (project x) c) (ℓ/2) ^ 2`, `ℓ`-Lipschitz and
   periodic, and `H_δ := H * ρ_δ` (convolution with `(bump δ).normed volume`). Then
   `ū = σ (-∂₁H_δ, ∂₀H_δ)`: `∇H_δ = H * ∇ρ_δ = (∇H) * ρ_δ` (integrate by parts: `H` is Lipschitz;
   `integral_lineDeriv_mul_eq` in `Mathlib/Analysis/Calculus/Rademacher.lean`, or Fubini and the
   one-dimensional `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`), and
   `u = σ (-∂₁H, ∂₀H)` almost everywhere (off the diagonals and the boundary of the square, where
   `H` is differentiable with explicit gradient). Hence along any flow `φ` of `ū`,
   `d/dt H_δ(φ t x) = ∇H_δ · σ∇^⊥H_δ = 0`, so `H_δ(φ t x) = H_δ(x)`, and since
   `|H_δ - H| ≤ ℓ δ`: `|H(φ t x) - H(x)| ≤ 2ℓδ` for `t ∈ [0, 1]`.
5. *Confinement.* With `R(x) := dist (project x) c`: if `2r ≤ R(x) ≤ ℓ/2 - δ - δ/r` and
   `δ ≤ r²/2`, then for `t ∈ [0, 1]`, `|R(φ t x)² - R(x)²| ≤ 2ℓδ`, hence
   `|R(φ t x) - R(x)| ≤ δ/r` and `r ≤ R(φ t x) ≤ ℓ/2 - δ`.
6. *The trajectory in centered coordinates.* For `x` in the unit cell write `x = c̃ + y_x + k` with
   `k ∈ ℤ²` and `R y_x < 1/2` (`y_x` the centered representative). Then `ŷ(t) := φ t x - c̃ - k`
   is continuous, solves `ŷ' = ū(c̃ + ŷ)` (`ū` is periodic: prove it directly from the definition
   of `mollify`, or wait for General C's `mollifySmooth`), and stays in `{R ŷ < 1/2}` by 5 and
   continuity, so `R(ŷ t) = R(φ t x)` and `ū(c̃ + ŷ) = ∫ ρ_δ(z) V(ŷ - z) dz`.
7. *Phase drift.* By 1, 2 and 6, `‖d/dt E(ŷ t) - (iπσ/2) E(ŷ t)‖ ≤ Cδ/r`, so
   `t ↦ E(ŷ t) · exp(-iπσt/2)` has derivative of norm `≤ Cδ/r` and
   `‖E(ŷ 1) - exp(iπσ/2) E(y_x)‖ ≤ Cδ/r` (mean value inequality,
   `norm_image_sub_le_of_norm_deriv_le_segment'`).
8. *Conclusion on the good set.* By 3, 5, 7 and `E (rot y_x) = exp(iπσ/2) E y_x`:
   `‖ŷ 1 - rot y_x‖ ≤ 2δ/r + 2Cδ/r`, so `dist (project (φ 1 x)) (move (project x)) ≤ C' δ/r`.
9. *Outside the square.* If `R(x) > ℓ/2 + δ` then `ū = 0` on a neighbourhood of `x` (the ball of
   radius `δ` around any point with `R > ℓ/2 + δ` misses the square), so `φ t x = x` (a solution
   that starts in an open set where the field vanishes stays put: the set of `t` with `φ t x = x`
   is open and closed in `[0, 1]`), and the move fixes `project x`.
10. *Exceptional set.* The rest of the unit cell is `{R(x) < 2r} ∪ {ℓ/2 - δ - δ/r < R(x) ≤ ℓ/2 + δ}`.
    Its area is computed on the torus (`volume_lift_inter_cellAt` with the cell at `0`): the torus
    ball of radius `a ≤ 1/2` in the max metric is a product of two circle balls, of area `(2a)²`
    (`AddCircle.volume_ball` or `AddCircle.volume_closedBall`). So the area is at most
    `16 r² + 4((ℓ/2 + δ)² - (ℓ/2 - δ - δ/r)²) ≤ 16 r² + 8 (2δ + δ/r)`.
11. *Choice of parameters.* Given `η`, take `r := min (1/8) (√η / 8)` and `δ₀` small enough that
    `δ ≤ r²/2`, `4δ ≤ r`, `C'δ/r < η` and `8(2δ + δ/r) ≤ η/2`; then the bad set has area `≤ η`.

## Order of work

1. `TurnDefs.lean`: `R`/`sup`, `V` (`squareField`), `rot`, `phase` (`E`), `H`, the lift `c̃`. Tell
   General C when it compiles (a line in your report file).
2. Part A (facts 1–3) in `TurnPhase.lean`.
3. Part C (facts 5–11) in `TurnStability.lean`, using fact 4 as a hypothesis
   (`(hH : <statement of fact 4>)`) until part B is done.
4. Part B (fact 4) in `TurnHamiltonian.lean`, unless General C has reassigned it.

If a step resists for more than about an hour, write what blocks you in the report and ask General C
(it reads your screen); do not weaken the target.

## Rules

- No `sorry`, no `axiom`, no `admit` in files you hand in. Every file must compile with
  `lake env lean`.
- Edit only your own files. Never commit or push.
- Keep files below about 1500 lines; split otherwise.

## Report

Write `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-C/w3-report.md`:
what is proved (theorem names, files), what is not, difficulties, and `#print axioms turnStability`.
Then stop.

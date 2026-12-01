# Task C-w2: the shift (uniqueness and stability), then mollification

You are a worker of General C. You prove fixed Lean statements. You do not commit or push
(General C does). Stop when your report is written.

## Setting

- Worktree `~/bressan-lean-C`, Lean package `lean/`. Mathlib is prebuilt; never run
  `lake exe cache get`, never delete `.lake`, do not clone. About 6 GB of disk are free.
- The library `lean/Superexponential/` **imports only Mathlib** (and its own files). Never import
  `Bressan.*`. You may read and copy code from the old library `lean/Bressan/`.
- Read first: `lean/Superexponential/Statement.lean` (moves, `column`, `Move.map`, `Plane`,
  `lattice`, `unitCell`, `gradientSize`, `divergence`), `lean/Superexponential/Torus.lean`
  (`project`), `lean/Superexponential/Appendix.lean` (`DivergenceFree`, `totalVariation`,
  `IsRegularLagrangianFlow`, `IsPeriodicTest`), `lean/Superexponential/AppendixFields.lean`
  (`shiftField`) and `lean/Superexponential/Ambrosio/Statements.lean` (your targets, `bump`,
  `mollify`, `IsFlow`, `MollifiedFlowsConverge`). Do not edit any of these.
- Build what you import with `cd ~/bressan-lean-C/lean && lake build Superexponential.Ambrosio.Statements`,
  then check your file with `lake env lean Superexponential/Ambrosio/<File>.lean`.
- Use the skills `lean-proof-patterns`, `lean-search-discovery` and `lean-learnings`.

## Files you own (create them; edit nothing else)

- `lean/Superexponential/Ambrosio/Shift.lean` — targets 1 and 2.
- `lean/Superexponential/Ambrosio/Mollify.lean` — targets 3–5 (split into `Mollify*.lean` if long).

Namespace `Superexponential.Ambrosio`.

## Targets

```lean
theorem shiftUniqueness : ShiftUniqueness          -- 1
theorem shiftStability : ShiftStability            -- 2
theorem mollifySmooth : MollifySmooth              -- 3
theorem mollifyDivergenceFree : MollifyDivergenceFree  -- 4
theorem mollifyCost : MollifyCost                  -- 5
```
(definitions in `Statements.lean`).

### 1. `ShiftUniqueness`

`u := shiftField α β s ∘ project` has first coordinate `0` everywhere and second coordinate
`s · 1[project p ∈ column α β]`, which depends only on `p 0`. For almost every `x`,
`X t x = x + ∫₀ᵗ u (X τ x) dτ`; taking the first coordinate, `(X t x) 0 = x 0` for `t ∈ [0, 1]`, so
`u (X τ x) = u x` and `X 1 x = x + u x`, whose projection is `(Move.shift α β s).map (project x)`.
(No regularity of the flow is needed.)

### 2. `ShiftStability`

`mollify δ u x = ∫ ρ_δ(y) • u(x - y) dy = (0, s · g_δ(x 0))` with
`g_δ(x 0) = ∫ ρ_δ(y) 1[project (x - y) ∈ column α β] dy`, which depends only on `x 0`; it is `1`
when `[x 0 - δ, x 0 + δ]` lies inside the column (mod 1) and `0` when it misses it (because
`ρ_δ` is supported in the ball of radius `δ` and has integral one: `ContDiffBump.support_normed_eq`,
`ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`). For any `φ` with
`IsFlow (mollify δ u) φ`: the first coordinate of `φ t x` has derivative `0` on `[0, 1]`, hence is
constant, so the velocity along the trajectory is the constant `mollify δ u x`, and
`φ 1 x = x + mollify δ u x` (no Lipschitz bound needed; use
`constant_of_derivWithin_zero` / `is_const_of_deriv` style lemmas or the mean value inequality
`norm_image_sub_le_of_norm_deriv_le_segment'`). So `project (φ 1 x) = (Move.shift α β s).map (project x)`
unless `x 0` is within `δ` of `α` or `β` modulo `1`. The points of the unit cell with `x 0` within
`δ` of `α` or `β` mod 1 have area at most `4δ`; take `δ₀ := η / 8` (any `δ₀` with `4 δ₀ ≤ η`). The
target set is then contained in this strip set; bound its `volume.real` (the unit cell has finite
volume: `volume_unitCell_ne_top` in `Statements.lean`). Mind the degenerate columns `α = β` and
`β = α + 1` (then the column is the whole torus); the argument above covers them if you state the
"1 inside / 0 outside" facts carefully.

### 3. `MollifySmooth`

`mollify δ u` is the convolution `(bump δ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u` (prove
this equality from `MeasureTheory.convolution_def`); smoothness from
`HasCompactSupport.contDiff_convolution_left` (the bump is smooth with compact support:
`ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`) and local integrability of
the bounded measurable `u = v ∘ project` (`project` is continuous, hence measurable). Periodicity:
`u (x + lattice k - y) = u (x - y)` because `project (lattice k) = 0`.

### 4. `MollifyDivergenceFree`

`divergence (mollify δ u) p = ∑ᵢ ∂ᵢ (mollify δ u)ᵢ p = ∫ ∇ρ_δ(p - q) · u(q) dq` (differentiate the
convolution in the bump; `HasCompactSupport.hasFDerivAt_convolution_left`). Write it as
`-∫_{cell} ∇φ · u` for the smooth periodic test function `φ(q) := ∑_{k ∈ ℤ²} ρ_δ(p - q - k)`
(the periodization of the bump; only finitely many terms are nonzero near any point when `δ < 1/2`;
for `δ ≥ 1/2` use a finite sum over `|k| ≤ ⌈δ⌉ + 1` or reduce to small `δ`) — or, equivalently,
split the integral over the plane into the translates of the unit cell
(`Superexponential/ChordCells.lean` and `Superexponential/Smoothing/` have cell decompositions).
Then `DivergenceFree v` gives `0`. Choose whichever is shorter; state helper lemmas cleanly.

### 5. `MollifyCost`

For each `p`, `fderiv (mollify δ u) p = ∫ ρ_δ(y) • D…` is not available (u is not differentiable),
so argue by duality: with `w := mollify δ u` smooth and periodic, `∫_{cell} |Dw|` (Frobenius) is
the limit as `ε → 0` of `∫_{cell} ∑ᵢⱼ ∂ⱼwᵢ · ψᵢⱼ` for the smooth periodic matrix field
`ψ := -Dw / sqrt(|Dw|² + ε²)` (Frobenius norm `< 1`), and `∫_{cell} ∑ᵢⱼ ∂ⱼwᵢ ψᵢⱼ =
-∫_{cell} w · div ψ` (integration by parts on the torus for smooth periodic functions) `=
-∫_{cell} u · div (ψ * ρ̌_δ)` (move the convolution onto `ψ`; `ρ_δ` is even:
`ContDiffBump.normed_neg`), and `ψ * ρ̌_δ` is again a smooth periodic matrix field with Frobenius
norm `≤ 1` (Jensen / triangle inequality for the integral), so this is `≤ totalVariation v`. Since
`∫ |Dw|²/sqrt(|Dw|²+ε²) ≥ ∫ |Dw| - ε`, the bound follows. Note the sign and index conventions of
`totalVariation` (rows `ψ i` are vector fields, `∑ᵢ vᵢ · divergence (ψ i)`); with `-ψ` in place of
`ψ` the sign works out. Integration by parts on the torus: for smooth periodic `f, g : Plane → ℝ`,
`∫_{cell} ∂ⱼf · g = -∫_{cell} f · ∂ⱼg` (Fubini and the fundamental theorem of calculus on each
segment, periodicity cancels the boundary terms).

## Order of work

1, 2 first (report to General C as soon as they compile: write a line in your report file), then
3, 4, 5. If a target resists for more than about an hour, write what blocks you in the report and
move to the next target; do not weaken statements.

## Rules

- No `sorry`, no `axiom`, no `admit` in files you hand in. Every file must compile with
  `lake env lean`.
- Edit only your own files. Never commit or push.

## Report

Write `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-C/w2-report.md`:
what is proved (theorem names and files), what is not, difficulties, and `#print axioms` of each
target theorem. Then stop.

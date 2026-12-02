# Task D-w3b: flows of frozen fields and the growth of the energy (Step 3 of Section 6)

You are worker D-w3 of General D, formalizing in Lean 4 the paper *A double logarithmic lower bound for the cost of
mixing* (`~/bressan-lean-D/proofs/double-logarithmic-lower-bound.tex`). Read the rules in
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/common.md` first and follow them.
Your previous work (committed, do not edit): `Slice.lean`, `Mixing.lean` (periodic sets, `perSet`,
`volume_perSet_inter_cell_le/_eq`, `AreaMap` lemmas, …). Reuse it freely.

The two statements are the propositions `FrozenFlow` and `EnergyGrowth` of `lean/Bressan/DoubleLog/Steps.lean`
(read their docstrings there). You prove:
```lean
theorem frozen_flow : FrozenFlow          -- in Frozen.lean
theorem energy_growth : EnergyGrowth      -- in EnergyGrowth.lean
```

## Files you own
- `lean/Bressan/DoubleLog/Frozen.lean` (part A), importing `Bressan.DoubleLog.Steps` and library modules
  (`Bressan.PlaneODE`, `Bressan.PlaneODEVariation`, `Bressan.PeriodicMotion`, …; they are built).
- `lean/Bressan/DoubleLog/EnergyGrowth.lean` (part B), importing `Bressan.DoubleLog.Steps`,
  `Bressan.DoubleLog.Mixing` and anything else you need.
Parts A and B are independent. Do B first if you like (it is the larger and more important one).

## Part A: `frozen_flow : FrozenFlow`
Given `w` smooth, periodic, divergence-free, an `AreaMap` `Φ₀` and `t₀ ≤ t₁ ≤ t₀ + 1`, produce `Ψ : ℝ → AreaMap` with
`Ψ t₀ = Φ₀`, `s ↦ Ψ s y` continuous on `[t₀, t₁]`, and `HasDerivAt (fun s => Ψ s y) (w (Ψ t y)) t` for `t₀ < t < t₁`.
**Route.** Let `f t p = w p`. `Bressan.Separation.boundedLipschitz_of_periodic` gives `BoundedLipschitz f`, and
`Bressan.Separation.flow_exists` a flow `Z` on `[0,1]` (`IsFlow`, in `lean/Bressan/PlaneODE.lean`). For `τ ∈ [0,1]`,
`Z τ` is an `AreaMap`:
- continuous: `Separation.flow_continuous`; injective: `PlaneODE.flow_injective` (`PlaneODEVariation.lean`);
- equivariant: `s ↦ Z s p + lattice k` and `s ↦ Z s (p + lattice k)` solve the same equation (periodicity of `w`),
  so they agree by `Separation.curve_unique`;
- measure preserving: `Periodization.preserving_of_det` (`PeriodicMotion.lean`), with the Jacobian `det = 1` from
  `PlaneODE.flow_hasFDerivAt` and `det_eq_of_trace_zero` (see how `flow_volume_image` does it), or from
  `Separation.flow_area` plus the fact that `Z τ` is a homeomorphism;
- surjective: e.g. `Z τ` is proper (its displacement `Z τ p − p` is periodic and continuous, hence bounded), so its range
  is closed (`isProperMap_iff_tendsto_cocompact`, `IsProperMap.isClosedMap`); and it is open or dense (the argument of
  `Bressan.FlowDivergence.range_dense` for an `IncompressibleFlow`, or invariance under the reversed flow of `−w`).
  `lean/Bressan/DoubleLog/Theorem.lean` (`trajectory_surjective`) does this for an `IncompressibleFlow`; adapt it.
Then `Ψ s = Z (clamp (s − t₀)) ∘ Φ₀` (with `clamp` into `[0,1]`), and the derivative at `t ∈ (t₀, t₁)` comes from the
`HasDerivWithinAt … (Icc 0 1)` of `IsFlow` at an interior point. Composition of `AreaMap`s is an `AreaMap`.

## Part B: `energy_growth : EnergyGrowth`
Read the statement in `Steps.lean` and Step 3 of Section 6 of the paper (from "We bound the growth of the energy"
to equation (20)). Notation: `Ω t c = Ψ t '' periodicBall c ρ`, `z = X.trajectory t u`,
`r t u c = gap (X.trajectory t) (Ψ t) ρ u c = infDist z (Ω t c)ᶜ`, `φ t = log (ρ / max δ (r t u c))`.
**Route.**
1. Each `Ψ t` (an `AreaMap`) is a homeomorphism: it is proper (bounded periodic displacement), hence a closed map,
   and bijective. So `Ω t c` is open, `(Ω t c)ᶜ = Ψ t '' (periodicBall c ρ)ᶜ` is closed and nonempty, and closest points
   exist (`IsClosed.exists_infDist_eq_dist`). Also, if `ball z s ⊆ Ω t c` then `s ≤ ρ`: compare cell areas (the cell
   area of `Ω t c` is `πρ²` because `Ψ t` is equivariant and preserves area; a disk of radius `min s (1/2)` injects into the
   torus). This is why the hypothesis on `S` only needs `dist z p ≤ ρ`.
2. Lipschitz in time: `|X_t u − X_s u| ≤ B|t − s|` and `|Ψ_t y − Ψ_s y| ≤ W|t − s|` on `[t₀, t₁]`, with `B`, `W` bounds on
   `|b|` and `|w|` (continuous periodic functions are bounded; mean value inequality). Since
   `r t u c = inf_{y ∉ periodicBall c ρ} dist z (Ψ t y)`, `t ↦ r t u c` is `(B + W)`-Lipschitz, and `φ` is
   `(B + W)/δ`-Lipschitz on `[t₀, t₁]`.
3. Derivative bound (19): at `t ∈ (t₀, t₁)` where `φ` is differentiable,
   `φ'(t) ≤ 1_{Ω t c}(z) ((1/δ) |b(t,z) − w z| + S t z c)`. If `r < δ`, `φ` is constant near `t`. If `r = δ`, `φ` has a
   maximum at `t`. If `r > δ`: take a closest point `p ∉ Ω t c` and `y₁` with `Ψ t y₁ = p`, `y₁ ∉ periodicBall c ρ`.
   Then `r s u c ≤ dist (X_s u) (Ψ_s y₁)` for all `s`, with equality at `t`; both sides are differentiable at `t`
   (`r` because `φ` is and `r > δ` near `t`; the distance because `z ≠ p`). So the derivatives agree (local minimum of
   the difference), and `φ'(t) = ⟪p − z, b(t,z) − w p⟫ / r² ≤ |b(t,z) − w z| / δ + ⟪p − z, w z − w p⟫ / r²`, and
   the hypothesis on `S` bounds the last term (note `δ < r ≤ ρ`, step 1).
4. `φ(t₁) − φ(t₀) = ∫_{t₀}^{t₁} φ'` (`LipschitzOnWith.absolutelyContinuousOnInterval`,
   `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`; Rademacher for `φ'` to exist a.e.). Remember that
   `energy` uses `ENNReal.ofReal` of `φ`; work with `ofReal (φ t₁) ≤ ofReal (φ t₀) + ∫⁻ t in Ioo t₀ t₁, …`.
5. Integrate over `u ∈ ball c ρ` and `c ∈ unitCell`, swap with `t` (Tonelli, `lintegral_lintegral_swap`). This needs
   the integrand to be measurable in `(t, u, c)`: `X` is jointly continuous, `b`, `w` continuous, `S` measurable by
   hypothesis, and for the indicator use that `D(t,z,c) = infDist z (Ω t c)ᶜ` is continuous in `(t, z, c)`
   (1-Lipschitz in `z`, `W`-Lipschitz in `t`, continuous in `c` because `Ψ t` is uniformly continuous), and
   `z ∈ Ω t c ↔ 0 < D(t,z,c)`.
6. For fixed `t` and `c`: drop the restriction `u ∈ ball c ρ` (the integrand is periodic in `u` and the ball injects
   into the torus: `∫ over ball ≤ ∫ over unitCell`), and change variables `z = X_t u` over the cell (`X_t` is equivariant
   and preserves area, so it preserves cell integrals of periodic functions). For the first term, swap `c` and `z`: for
   each `z`, the set of `c ∈ unitCell` with `z ∈ Ω t c` (that is, `Ψ_t⁻¹ z ∈ periodicBall c ρ`) has area `πρ²`, which
   cancels the factor `(πρ²)⁻¹` in `energy`.
Please put the reusable facts in separate lemmas, not `private`: `AreaMap` is a homeomorphism (`AreaMap.toHomeomorph`
or `AreaMap.isOpenMap`), the inradius bound of step 1, continuity/measurability of `D` and of `{(t,z,c) | z ∈ Ω t c}`,
the area `πρ²` of `{c ∈ unitCell | z ∈ Φ '' periodicBall c ρ}`, and the cell-integral invariance of step 6. Section 6
will reuse them.

## Report
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/w3b-report.md`.

## Rules (all workers)

- Repository: `~/bressan-lean-D` (git worktree, branch `lean/double-log`). The Lean package is `~/bressan-lean-D/lean`
  (Lean v4.32.0, Mathlib pinned in `lean/lake-manifest.json`; Mathlib sources for grep:
  `~/bressan-lean-D/lean/.lake/packages/mathlib/Mathlib`).
- Paper: `~/bressan-lean-D/proofs/double-logarithmic-lower-bound.tex`. Shared definitions (read them first):
  `lean/Bressan/DoubleLog/Basic.lean` (namespace `Bressan.DoubleLog`) and `lean/Bressan/Statement.lean`
  (`Plane`, `lattice`, `unitCell`, `halfBand`, `IncompressibleFlow`, `gradientSize`, `cost`, `mixed`, `finalColor`).
  General D's plan: `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/assessment.md`.
- Edit ONLY the files you own (listed in your task). Never edit `Basic.lean`, `Statement.lean`, `DoubleLogStatement.lean`,
  `Bressan.lean` or any other existing file. Never commit or push (General D does that).
- Check your file with `cd ~/bressan-lean-D/lean && lake env lean Bressan/DoubleLog/<YourFile>.lean`.
  If you own several files and one imports another, build the imported one with
  `cd ~/bressan-lean-D/lean && flock /tmp/bressan-lean-D-build.lock lake build Bressan.DoubleLog.<Module>`
  (the `flock` prefix is mandatory: never run two `lake build`s at once in this worktree; never build anything but your own
  modules; never run `lake exe cache get`, `lake update` or `lake clean`).
- Final files: no `sorry`, `admit`, `axiom`, `native_decide`; no new warnings if you can avoid them. Keep the exact
  statements given below (same names, same hypotheses, same conclusions). You may add any auxiliary lemmas (put them in your
  files, in namespace `Bressan.DoubleLog`, not `private` if another file might need them). If a statement given to you is
  false or unprovable as stated, stop and explain why in your report instead of changing it.
- Use the skills `lean-proof-patterns`, `lean-search-discovery` and `lean-learnings`. Search Mathlib (grep the sources,
  `exact?`, `apply?`) before proving a general fact yourself.
- Disk is scarce (about 3 GB free on the machine). Do not clone repositories, do not create large files. To read a file on
  GitHub use `gh api repos/OWNER/REPO/contents/PATH --jq .content | base64 -d`.
- Code you adapt from another project: say so in the module docstring (project, file, license). Only Apache-2.0 or MIT code.
- Style: Mathlib naming, a module docstring saying what the file proves with references to the paper's numbered results,
  a short docstring on each main theorem. Plain, short sentences.
- Report: when done (or blocked), write the report file named in your task: the statements proved (copy them), the files,
  the line counts, what you could not do and why, and anything General D should know (e.g. lemmas others can reuse).
  Then stop. General D reads your screen every ~15 minutes and may send you messages.

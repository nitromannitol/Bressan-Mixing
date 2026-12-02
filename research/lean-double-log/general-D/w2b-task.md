# Task D-w2b: Step 1 of Section 6 (smoothing and the alignment bound), the grid lemmas, the initial energy

You are worker D-w2 of General D, formalizing in Lean 4 the paper *A double logarithmic lower bound for the cost of
mixing* (`~/bressan-lean-D/proofs/double-logarithmic-lower-bound.tex`). Read the rules in
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/common.md` first and follow them.
Your previous work (committed, do not edit): `Poincare.lean`, `UniformCost.lean` (`integral_cell`,
`integrableOn_cell`, `lintegral_cell_comp`, …). Reuse it. Other committed files you may import and reuse:
`Mixing.lean` (D-w3: periodic sets `perSet`, `volume_perSet_inter_cell_le/_eq`, `volume_ball_plane`,
`volume_unitCell`, `AreaMap` lemmas), `Cauchy.lean`, `Theorem.lean` (scales: `scaleρ_pos`, `scaleδ_lt_scaleρ`, …).

## Files you own
- `lean/Bressan/DoubleLog/Smoothing.lean` (part A), importing `Bressan.DoubleLog.Steps` and what you need.
- `lean/Bressan/DoubleLog/Grid.lean` (part B), importing `Bressan.DoubleLog.Steps` and what you need.
Parts A and B are independent. A is on the critical path; do it first unless it blocks.

## Part A: `theorem smoothing_step : SmoothingStep`
Read the statement and its docstring in `lean/Bressan/DoubleLog/Steps.lean`, and the paper: Section 6 from "We fix two
auxiliary functions" to equation (9) included. Notation: `b = X.velocity`, `ρ_i = scaleρ Λ i`, `δ_i = scaleδ Λ i`,
`σ_i = 160 ρ_i`. Changes from the paper, all harmless (only error terms depend on these constants):
- **η.** Take `η₀ y = max 0 (min 1 (2 − 2‖y‖))`, `c_η = ∫ η₀` (between `π/4` and `π`, since `1_{B_{1/2}} ≤ η₀ ≤ 1_{B_1}`;
  do not compute it), `η = η₀ / c_η`, `η_s y = s⁻² η (s⁻¹ y)`. Then `η_s ≥ 0`, `∫ η_s = 1`, `η_s = 0` outside `B_s`,
  `η_s ≤ (4/π) s⁻²`, `η_s ≥ (1/π) s⁻²` on `closedBall 0 (s/2)`, and `η_s` is `(8/π) s⁻³`-Lipschitz.
- **μ.** `μ_J = η_{σ_J}`, `μ_i = η_{σ_i} ⋆ μ_{i+1}` for `i < J` (define by recursion on `J − i`). Each `μ_i` is a
  continuous probability density vanishing outside `B_{2σ_i}` (since `σ_{i+1} ≤ σ_i / 16000`).
- **Periodic convolution.** For a continuous periodic `f` with values in a normed space and a density `μ` as above,
  `f ⋆ μ` (`z ↦ ∫ y, μ y • f (z − y)`) is continuous and periodic, and `∫_cell ‖f ⋆ μ‖ ≤ ∫_cell ‖f‖` (Fubini and
  periodicity: `∫_cell ‖f (z − y)‖ dz = ∫_cell ‖f‖` for each `y`; `lintegral_cell_comp` or translation invariance on the
  torus). For `gradientSize` use that `gradientSize L` is the Euclidean norm of the pair `(L e₀, L e₁)` (a linear image
  of `L`), so `gradientSize (∫ …) ≤ ∫ gradientSize …`. `b₁ t = b t ⋆ μ_{j+1}` is smooth
  (`HasCompactSupport.contDiff_convolution_left` in `Mathlib/Analysis/Calculus/ContDiff/Convolution.lean`, or
  differentiation under the integral), `D (b t ⋆ μ) = (D b t) ⋆ μ`, divergence-free for `t ∈ [0,1]` because `b t` is
  (`Bressan.IncompressibleFlow.divergence_free` in `lean/Bressan/FlowDivergence.lean`). Joint continuity in `(t, z)` of
  `D b₁` and of `G` by dominated convergence or uniform continuity (`b` is smooth and periodic, hence `D b` is uniformly
  continuous on `[0,1] × ℝ²`; for `t ∉ [0,1]` it is still continuous).
- **Pigeonhole.** `𝓜_i = ∫₀¹ ∫_cell gradientSize ((D b t) ⋆ μ_i)`: nondecreasing in `i` (convolution with `η_{σ_i}` does
  not increase the cell `L¹` norm), `𝓜_J ≤ cost X ≤ M`, `𝓜_0 ≥ 0`; telescoping gives `j < J` with
  `𝓜_{j+1} − 𝓜_j ≤ M / J`.
- **`‖b − b₁‖`.** `b z − b₁ z = ∫ μ(y) (b z − b(z − y)) dy`, `‖b z − b(z − y)‖ ≤ ∫₀¹ ‖D b (z − s y)‖ ‖y‖ ds`
  (operator norm `≤ gradientSize`), integrate over the cell: `≤ 2σ_{j+1} ‖D b‖_{L¹}`, and `2σ_{j+1} ≤ δ_j / 50`
  (`σ_{j+1} = 160 ρ_j / ⌈16000 Λ⌉ ≤ ρ_j / (100 Λ) = δ_j / 100`).
- **U.** `F̄ t y = (D b t ⋆ μ_j) y = (F t ⋆ η_{σ_j}) y` with `F t = D b₁ t`. `U t y = F̄ / gradientSize F̄` if `F̄ ≠ 0`, else a
  fixed traceless unit matrix (e.g. `diag(1, −1)/√2`). Measurable, periodic, traceless for `t ∈ [0,1]`, and
  `frobInner (F̄ t y) (U t y) = gradientSize (F̄ t y)`.
- **Alignment (9).** For matrices `V`, `U₁` with `gradientSize U₁ = 1`:
  `gradientSize (offPart U₁ V) ^ 2 ≤ 2 gradientSize V (gradientSize V − frobInner V U₁)`. With `η_σ ≥ 1/(πσ²)` on
  `closedBall 0 (σ/2) ⊇ B_{80ρ}` (`σ = 160 ρ`), the left side of the alignment bound is at most
  `πσ² ∫₀¹ ∫∫ gradientSize (offPart (U t y) (F t z)) η_σ(y − z) dz dy dt`; Cauchy–Schwarz for the measure
  `η_σ(y − z) dz dy dt` bounds this by `πσ² (2𝓜_{j+1})^{1/2} (𝓜_{j+1} − 𝓜_j)^{1/2} ≤ π √2 σ² M / √J`, and
  `π √2 · 25600 < 10⁶`. Here `∫∫ (gradientSize F − frobInner F U) η_σ(y − z) = 𝓜_{j+1} − 𝓜_j` uses
  `∫ frobInner (F t z) (U t y) η_σ (y − z) dz = frobInner (F̄ t y) (U t y) = gradientSize (F̄ t y)` and
  `∫_cell gradientSize (F̄ t) = ` the integrand of `𝓜_j`. Integrals over `y ∈ unitCell` of functions periodic in `y`.
- **G.** `G t = D b t ⋆ μ_{j+2}` if `j + 1 < J`, `G t = D b t` if `j + 1 = J`; then `F t = G t ⋆ η_{σ_{j+1}}`
  (associativity and commutativity of convolution, `MeasureTheory.convolution_assoc`, or Fubini directly), so
  `gradientSize (F t z) ≤ (4/π)/σ'² ∫_{B_{σ'}(z)} gradientSize (G t)` and, from the Lipschitz bound of `η_{σ'}`,
  `‖D F t z‖ ≤ (8/π)/σ'³ ∫_{B_{2σ'}(z)} gradientSize (G t)`; and `‖fderiv ℝ (fderiv ℝ (b₁ t)) z‖ ≤ ‖D F t z‖` measured
  with `gradientSize` on the values (operator norm `≤ gradientSize`).
Work in `ℝ≥0∞` (`lintegral`) where it avoids integrability side conditions.

## Part B: `Grid.lean` — three lemmas used by the assembly of Section 6
`gridPt` is defined in `Steps.lean`: `gridPt ξ ρ ℓ = ξ + (2ρ) • lattice ![ℓ.1, ℓ.2]` for `ℓ : Fin N × Fin N`.
```lean
theorem exists_grid_le {f : Plane → ℝ≥0∞} (hf : Measurable f)
    (hper : ∀ y k, f (y + lattice k) = f y) {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 2 * ρ * N = 1) :
    ∃ ξ : Plane, ∑ ℓ : Fin N × Fin N, f (gridPt ξ ρ ℓ) ≤
      ENNReal.ofReal (1 / (4 * ρ ^ 2)) * ∫⁻ y in unitCell, f y

theorem sum_lintegral_ball_grid_le {f : Plane → ℝ≥0∞} (hf : Measurable f)
    (hper : ∀ y k, f (y + lattice k) = f y) {N : ℕ} (hN : 1000 ≤ N) {ρ : ℝ} (hρ : 2 * ρ * N = 1)
    (ξ : Plane) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 100 * ρ) :
    ∑ ℓ : Fin N × Fin N, ∫⁻ x in Metric.ball (gridPt ξ ρ ℓ) s, f x ≤
      ENNReal.ofReal (Real.pi * (s + Real.sqrt 2 * ρ) ^ 2 / (4 * ρ ^ 2)) * ∫⁻ x in unitCell, f x

theorem energy_id_le {ρ δ : ℝ} (hδ : 0 < δ) (hδρ : δ < ρ) (hρ : ρ ≤ 1/8) :
    energy ρ δ id id ≤ 2
```
- `exists_grid_le`: the squares `ξ + 2ρℓ + [0, 2ρ)²`, `ℓ ∈ {0..N−1}²`, tile a fundamental domain, so the integral over
  `ξ ∈ [0, 2ρ)²` of `Σ_ℓ f(ξ + 2ρℓ)` is `∫_cell f` (periodicity); some `ξ` is at most the average
  (`MeasureTheory.exists_setLAverage_le` or similar).
- `sum_lintegral_ball_grid_le` (the overlap counts 5300 and 5400 of the paper, `π(80 + √2)²/4 < 5300`): write the left
  side as `∫_cell f(x) · #{(ℓ, k) : x + lattice k ∈ B_s(y_ℓ)}`, and bound the count by the number of points of the
  shifted grid `ξ + 2ρℤ²` in `B_s(x)`: the open squares of side `2ρ` centred at them are disjoint and lie in
  `B_{s + √2ρ}(x)`, so there are at most `π(s + √2ρ)²/(4ρ²)` of them. The disks inject into the torus (`s ≤ 0.05`).
- `energy_id_le`: `gap id id ρ u c ≥ ρ − ‖u − c‖` for `u ∈ ball c ρ`, so the inner integral is at most
  `∫_{B_ρ(0)} log(ρ / (ρ − ‖x‖))`; by the layer-cake formula (`MeasureTheory.lintegral_eq_lintegral_meas_lt`)
  this is `∫₀^∞ |{x ∈ B_ρ : ‖x‖ > ρ(1 − e^{−λ})}| dλ ≤ ∫₀^∞ πρ² · 2e^{−λ} dλ = 2πρ²`, and `vol(unitCell) = 1`.
  (The exact value is `3/2`, not needed.)

## Report
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/w2b-report.md`.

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

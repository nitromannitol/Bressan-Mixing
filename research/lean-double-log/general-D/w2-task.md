# Task D-w2: Poincaré inequalities and the uniform lower bound on the cost

You are worker D-w2 of General D, formalizing in Lean 4 the paper *A double logarithmic lower bound for the cost of
mixing* (`~/bressan-lean-D/proofs/double-logarithmic-lower-bound.tex`). Read the rules in
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/common.md` first and follow them.

## Files you own
- `lean/Bressan/DoubleLog/Poincare.lean` (part A), importing `Bressan.DoubleLog.Basic`.
- `lean/Bressan/DoubleLog/UniformCost.lean` (part B), importing `Bressan.DoubleLog.Poincare` and any module of
  `lean/Bressan/` you need (build `Poincare` with `flock … lake build Bressan.DoubleLog.Poincare` once it compiles;
  the modules of `lean/Bressan/` are already built).

## Part A: `Poincare.lean` — inequality (2) of the paper, with exactly the paper's constants

```lean
namespace Bressan.DoubleLog

/-- The Poincaré inequality (2): `∫_B |q| ≤ 2 d_B ∫_B |∇q|` for `q` with mean zero on a disk `B` of diameter `2R`. -/
theorem poincare_ball {q : Plane → ℝ} {U : Set Plane} {y : Plane} {R : ℝ} (hR : 0 < R)
    (hU : IsOpen U) (hBU : Metric.closedBall y R ⊆ U) (hq : ContDiffOn ℝ 1 q U)
    (hmean : ∫ x in Metric.ball y R, q x = 0) :
    ∫ x in Metric.ball y R, |q x| ≤ 2 * (2 * R) * ∫ x in Metric.ball y R, ‖fderiv ℝ q x‖

/-- The second inequality of (2), with `d_B = 2R`. -/
theorem poincare_ball_sup {q : Plane → ℝ} {U : Set Plane} {y : Plane} {R : ℝ} (hR : 0 < R)
    (hU : IsOpen U) (hBU : Metric.closedBall y R ⊆ U) (hq : ContDiffOn ℝ 1 q U)
    (hmean : ∫ x in Metric.ball y R, q x = 0) {L : ℝ}
    (hL : ∀ x ∈ Metric.ball y R, ‖fderiv ℝ q x‖ ≤ L) :
    ∀ x ∈ Metric.ball y R, |q x| ≤ 2 * R * L
```
The constant `2 * (2R)` is essential (it enters the main term of the paper; a worse constant breaks the theorem).
Do not use the Gilbarg–Trudinger potential estimate. **Route (exact constant).** Let `B` be the ball, `|B| = πR²`,
`d = 2R`. Since `∫_B q = 0`, `|q(x)| = |B|⁻¹ |∫_B (q(x) − q(y)) dy| ≤ |B|⁻¹ ∫_B |q(x) − q(y)| dy`, and by the FTC on the
segment, `|q(x) − q(y)| ≤ |y − x| ∫_0^1 |∇q(x + s(y − x))| ds ≤ d ∫_0^1 |∇q((1−s)x + sy)| ds`. Hence
`∫_B |q| ≤ (d/|B|) ∫_0^1 ∫_B ∫_B |∇q((1−s)x + sy)| dx dy ds`. Split the `s`-integral at `1/2` and use the symmetry
`(x, y, s) ↦ (y, x, 1 − s)`, so that it is twice the integral over `s ∈ [0, 1/2]`. For fixed `y` and `s ≤ 1/2`, the map
`x ↦ (1−s)x + sy` maps `B` into `B` (convexity) with Jacobian `(1−s)²`, so
`∫_B |∇q((1−s)x+sy)| dx ≤ (1−s)⁻² ∫_B |∇q|`. Since `∫_0^{1/2} (1−s)⁻² ds = 1`, this gives `∫_B |q| ≤ 2d ∫_B |∇q|`.
Mathlib: `MeasureTheory.Measure.integral_comp_smul`, `Measure.addHaar_smul`, `MeasureTheory.integral_comp_add_right`,
`MeasureTheory.integral_prod` / `lintegral_prod` (Tonelli; working with `lintegral` avoids integrability side conditions),
`image_le_of_norm_deriv_right_le_deriv_boundary` or `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`, `convex_ball`.
For `poincare_ball_sup`: `q` vanishes somewhere on the ball (mean zero, continuity, connectedness), and every point of the
ball is joined to it by a segment of length `< 2R` inside the ball.

## Part B: `UniformCost.lean` — Step 3 of the proof of Theorem 1

```lean
/-- `‖f − f̄‖_{L¹(𝕋²)} ≤ √2 ‖Df‖_{L¹(𝕋²)}` for a smooth periodic field (`unitCell` has area one). -/
theorem torus_poincare {f : Plane → Plane} (hf : ContDiff ℝ 1 f)
    (hper : ∀ p k, f (p + lattice k) = f p) :
    ∫ p in unitCell, ‖f p - ∫ q in unitCell, f q‖ ≤
      Real.sqrt 2 * ∫ p in unitCell, gradientSize (fderiv ℝ f p)

theorem uniform_cost : UniformCost
```
`UniformCost` is defined in `Basic.lean`: if `0 < ε < 1/16` and `mixed (finalColor X) (1/4) ε`, then `5e-5 ≤ cost X`.

**Route for `torus_poincare`.** For `x, y ∈ [0,1)²`, go from `x` horizontally to `(y₁, x₂)`, then vertically to `y`:
`‖f x − f y‖ ≤ A(x₂) + B(y₁)` with `A(t) = ∫_0^1 ‖∂₁f(s, t)‖ ds` and `B(t) = ∫_0^1 ‖∂₂f(t, s)‖ ds` (each segment has length
`< 1`, so by periodicity it is covered by one period). Then `‖f x − f̄‖ ≤ ∫_y ‖f x − f y‖ dy ≤ A(x₂) + ∫B`, and
integrating in `x` gives `‖∂₁f‖₁ + ‖∂₂f‖₁ ≤ √2 ∫ gradientSize (Df)` (pointwise `a + b ≤ √2 (a² + b²)^{1/2}`).
This replaces the Acosta–Durán inequality of the paper (agreed with the supervisor).

**Route for `uniform_cost`** (the paper's Step 3, without the reduction to mean zero). Let `b = X.velocity`,
`v̄(t) = ∫_{unitCell} b(t, y) dy` (continuous in `t`), `a(t) = ∫_0^t v̄`, and `F z = X.trajectory 1 z − a(1)`.
1. FTC: `‖F z − z‖ ≤ ∫_0^1 ‖b(t, X_t z) − v̄(t)‖ dt`, since `t ↦ X_t z − a(t)` has derivative `b(t, X_t z) − v̄(t)` on
   `[0,1]` (`X.solves`).
2. Integrate over `z ∈ unitCell`; for each `t`, `X_t` preserves measure (`X.preservesArea`) and is equivariant, and
   `y ↦ ‖b(t,y) − v̄(t)‖` is periodic, so `∫_{cell} ‖b(t, X_t z) − v̄(t)‖ dz = ∫_{cell} ‖b(t, y) − v̄(t)‖ dy`
   (prove the general fact: for `F` equivariant and measure preserving and `φ` periodic, `∫_{cell} φ ∘ F = ∫_{cell} φ`;
   compare `Bressan.Speed.Rescale.cell_invariant` in `lean/Bressan/SpeedRescale.lean`, which does it for sets).
   With `torus_poincare`: `∫_{cell} ‖F z − z‖ dz ≤ √2 cost X`.
3. `F(halfBand)` is a translate of `finalColor X`, so it is `1/4`-mixed at scale `ε` (`mixed` is translation invariant).
   The disks of radius `ε` about `((2i+1)ε, (2k+1)ε)`, `0 ≤ i < ⌊1/(2ε)⌋`, `0 ≤ k < ⌊1/(4ε)⌋`, are disjoint subsets of
   `halfBand ∩ (0,1)²` of total area `≥ π/32` (uses `ε ≤ 1/8`); each loses a quarter of its area outside `F(halfBand)`,
   so the cell area of `halfBand \ F(halfBand)` is at least `π/128`.
4. `F` is injective (from `Bressan.PlaneODE.flow_injective` in `lean/Bressan/PlaneODEVariation.lean`, with
   `Bressan.Separation.boundedLipschitz_of_periodic` from `lean/Bressan/PlaneODE.lean`), equivariant and measure
   preserving, so the cell area of `halfBand \ F(halfBand)` equals that of `{z ∈ halfBand : F z ∉ halfBand}`.
   For such `z`, either `z` is within `π/512` of the complement of `halfBand` (cell area `≤ π/256`), or
   `‖F z − z‖ ≥ π/512` (cell area `≤ (512/π) √2 cost X`, Markov). Hence `π/128 ≤ π/256 + 512√2 cost/π`, so
   `cost X ≥ π²/(2¹⁷ √2) > 5.3·10⁻⁵`.
Useful library facts (all in `lean/Bressan/`): `Bressan.Speed.Rescale.cell_invariant`, `Bressan.TorusArea.cell_volume`,
`Bressan.Chord.plane_ball_area`, `Bressan.Repair.mixed_congr_ae`, `Bressan.Concatenation.density_continuous`,
`Bressan.cost_nonneg`. Grep `lean/Bressan` before reproving a fact about periodic sets, `unitCell` or flows.

## Report
Write `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/w2-report.md`, then stop.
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

# Task D-w1: the Cauchy–Pompeiu formula and the pointwise bound on the conjugate Beurling transform

You are worker D-w1 of General D, formalizing in Lean 4 the paper *A double logarithmic lower bound for the cost of
mixing* (`~/bressan-lean-D/proofs/double-logarithmic-lower-bound.tex`, Section 4 "A singular integral in the plane",
equation (5) and Lemma 6). Read the rules in
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/common.md` first and follow them.

## Files you own
- `lean/Bressan/DoubleLog/Cauchy.lean` (part A), importing `Bressan.DoubleLog.Basic`.
- `lean/Bressan/DoubleLog/Interp.lean` (part B), importing `Bressan.DoubleLog.Cauchy` (build `Cauchy` with the
  `flock … lake build Bressan.DoubleLog.Cauchy` command of the rules once part A compiles).

The definitions `toC`, `e₁`, `e₂`, `dbar`, `dz`, `cauchyKernel` (`1/(πz)`), `conjCauchyKernel` (`1/(π z̄)`) and
`beurling` (`T g = K * ∂_{z̄} g`) are in `lean/Bressan/DoubleLog/Basic.lean`.

## Part A: `Cauchy.lean` (do this first)

```lean
namespace Bressan.DoubleLog

theorem norm_cauchyKernel (x : Plane) : ‖cauchyKernel x‖ = 1 / (Real.pi * ‖x‖)
theorem norm_conjCauchyKernel (x : Plane) : ‖conjCauchyKernel x‖ = 1 / (Real.pi * ‖x‖)

/-- `∫_{B_R} |K̄| = 2R`. -/
theorem integral_norm_cauchyKernel_ball {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Metric.ball (0 : Plane) R, ‖cauchyKernel x‖ = 2 * R

theorem integrable_cauchyKernel_mul {f : Plane → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (z : Plane) : Integrable (fun ζ => cauchyKernel (z - ζ) * f ζ)

/-- The Cauchy–Pompeiu formula, the first identity of (5) in the paper: `K̄ * ∂_{z̄} g = g`. -/
theorem cauchy_pompeiu {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z : Plane) : ∫ ζ, cauchyKernel (z - ζ) * dbar g ζ = g z

/-- The second identity of (5): `K * ∂_z g = g`. -/
theorem cauchy_pompeiu_conj {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z : Plane) : ∫ ζ, conjCauchyKernel (z - ζ) * dz g ζ = g z
```
(also the analogue of `integrable_cauchyKernel_mul` for `conjCauchyKernel`, which part B needs).

**Route for `cauchy_pompeiu` (polar coordinates about `z`).** Write `ζ = z + r(cos θ, sin θ)` and
`G(r, θ) = g(z + r(cos θ, sin θ))`. Then `∂_r G = Dg·(cos θ, sin θ)`, `∂_θ G = Dg·(−r sin θ, r cos θ)`, and
`e^{iθ}(∂_r G + (i/r) ∂_θ G) = ∂₁g + i∂₂g = 2 ∂_{z̄} g`. Since `cauchyKernel (z − ζ) = −1/(π r e^{iθ})` and the area
element is `r dr dθ`, the integral equals `−(1/2π) ∫∫ (∂_r G + (i/r) ∂_θ G) dr dθ`. The `θ`-integral of `∂_θ G` vanishes
by periodicity (note `|(1/r) ∂_θ G| ≤ ‖Dg‖` is bounded, so everything is integrable), and `∫_0^∞ ∂_r G dr = −g(z)`
because `g` has compact support. Hence the integral is `g(z)`. Useful Mathlib: `integral_comp_polarCoord_symm`
(`Mathlib/Analysis/SpecialFunctions/PolarCoord.lean`, also a `Complex.` version), the measure-preserving equivalences
`EuclideanSpace.volume_preserving_measurableEquiv` and `MeasureTheory.volume_preserving_finTwoArrow` (from `Plane` to
`ℝ × ℝ`), `integral_Ioi_of_hasDerivAt_of_tendsto`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, Fubini
(`integral_prod`). `cauchy_pompeiu_conj` follows by complex conjugation applied to `ḡ`.

**Alternative route** (choose what is shorter): Scott Armstrong's repository `scottnarmstrong/TriangularMinimality`
(Apache-2.0, Mathlib-only, newer toolchain: strip `module`, `public import`, `@[expose]`) has
`SandierSerfaty/Analysis/PolarDivergence.lean` (413 lines) with `SandierSerfaty.Analysis.integral_exterior_div`, a
divergence theorem on the exterior of a small disk in polar form; applied to the real and imaginary parts of
`g(w)/(w − z)` it gives Cauchy–Pompeiu after letting the radius tend to zero. Read it with
`gh api repos/scottnarmstrong/TriangularMinimality/contents/SandierSerfaty/Analysis/PolarDivergence.lean --jq .content | base64 -d`.
If you copy from it, say so in the module docstring (project, file, Apache-2.0).

## Part B: `Interp.lean` (Lemma 6 of the paper)

```lean
/-- Lemma 6(i). -/
theorem norm_le_interp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Plane → E}
    {γ : ℝ≥0} (hg : LipschitzWith γ g) (hc : HasCompactSupport g) (x : Plane) :
    ‖g x‖ ≤ 3/2 * (γ : ℝ) ^ (2/3 : ℝ) * (∫ y, ‖g y‖) ^ (1/3 : ℝ)

/-- Lemma 6(ii), with the constant `10` in place of `5`. -/
theorem norm_beurling_le {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) {γ : ℝ}
    (hγ : ∀ x, ‖fderiv ℝ g x‖ ≤ γ) (z : Plane) :
    ‖beurling g z‖ ≤ 10 * γ ^ (2/3 : ℝ) * (∫ x, ‖g x‖) ^ (1/3 : ℝ)
```
(`open scoped NNReal` for `ℝ≥0`.)

**Route for (i)** (paper, first paragraph of the proof of Lemma 6): if `a = ‖g x₀‖`, then `‖g‖ ≥ a/2` on the disk of radius
`a/(2γ)` about `x₀`, so `∫‖g‖ ≥ (a/2) π a²/(4γ²)`, i.e. `a ≤ (8/π)^{1/3} γ^{2/3} (∫‖g‖)^{1/3} < 1.37 …`. Treat `γ = 0`
and `g = 0` separately.

**Route for (ii)** (a variant of the paper's proof that avoids principal values). In polar coordinates about `z`, as in
part A, `beurling g z = ∫ conjCauchyKernel (z − ζ) ∂_{z̄}g(ζ) dζ` becomes
`−(1/2π) ∫_0^{2π} ∫_0^∞ e^{2iθ} (∂_r G + (i/r) ∂_θ G) dr dθ` (check the sign and the factor: here
`conjCauchyKernel (z − ζ) = −e^{iθ}/(π r)`). Integrating `∂_θ` by parts in `θ` turns `(i/r) ∂_θ G` into
`(2/r) G`, and since `∫ e^{2iθ} dθ = 0` one may replace `G` by `G − g(z)`:
`beurling g z = −(1/2π) ∫∫ e^{2iθ} (∂_r G + (2/r)(G − g(z))) dr dθ`. Split at a radius `R > 0`. For `r < R` the integrand
is at most `3γ`, which gives `3Rγ`. For `r > R`, integrate `∂_r G` in `r` (boundary term at most `sup‖g‖`) and bound
`(2/r)|G|` by `∫_{|ζ−z|>R} |g|/(π|ζ−z|²) ≤ ‖g‖₁/(πR²)`. With `sup‖g‖ ≤ (3/2) γ^{2/3}‖g‖₁^{1/3}` from (i)
(`hγ` gives `LipschitzWith` via `lipschitzWith_of_nnnorm_fderiv_le` or the mean value theorem) and
`R = (‖g‖₁/γ)^{1/3}`, everything is at most `(3 + 3/2 + 1/π) γ^{2/3}‖g‖₁^{1/3} < 10 …`. Any correct route is fine;
only the constant `10` matters.

## Report
Write `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/w1-report.md`, then stop.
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

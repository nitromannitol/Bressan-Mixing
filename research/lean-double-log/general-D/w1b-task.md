# Task D-w1b: the L² isometry of T, Lemma 7 at radius r, and the cutoff functions

You are worker D-w1 of General D, formalizing in Lean 4 the paper *A double logarithmic lower bound for the cost of
mixing* (`~/bressan-lean-D/proofs/double-logarithmic-lower-bound.tex`). Read the rules in
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/common.md` first and follow them.
Your previous work (committed, do not edit): `lean/Bressan/DoubleLog/Cauchy.lean`, `lean/Bressan/DoubleLog/Interp.lean`
(Cauchy–Pompeiu `cauchy_pompeiu`, `cauchy_pompeiu_conj`, polar coordinates, Lemma 6). Reuse them.

These three parts prepare Proposition 8 (`LocalDecomposition` in `lean/Bressan/DoubleLog/Steps.lean`), which will be
your next task; read its statement and Section 5 of the paper now, so that what you build fits it.

## Files you own
- `lean/Bressan/DoubleLog/BeurlingL2.lean` (part A), importing `Bressan.DoubleLog.Interp` (or `Cauchy`).
- `lean/Bressan/DoubleLog/Cutoffs.lean` (part B), importing `Bressan.DoubleLog.Basic` (and Mathlib).
- `lean/Bressan/DoubleLog/RankTwo.lean` (part C), importing parts A and B.
Do A, then B, then C (B is independent of A; if A gets stuck for more than an hour, do B and C first).

## Part A: `BeurlingL2.lean` — `T` is an isometry of `L²` (Section 4 of the paper, used through Lemma 5(i) there)

```lean
namespace Bressan.DoubleLog

theorem lintegral_norm_beurling_sq {g : Plane → ℂ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    ∫⁻ z, ‖beurling g z‖ₑ ^ 2 = ∫⁻ z, ‖g z‖ₑ ^ 2

theorem lintegral_ball_norm_beurling_le {g : Plane → ℂ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (y : Plane) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ z in Metric.ball y R, ‖beurling g z‖ₑ ≤
      ENNReal.ofReal (Real.sqrt Real.pi * R) * (∫⁻ z, ‖g z‖ₑ ^ 2) ^ (1/2 : ℝ)
```
(`beurling g z = ∫ ζ, conjCauchyKernel (z - ζ) * dbar g ζ`, i.e. `T g = K * ∂_{z̄} g` with `K(z) = 1/(π z̄)`.)
The second statement is the first plus Cauchy–Schwarz on a disk of area `πR²`; it is the form Proposition 8 uses.
**Suggested route (no Fourier transform).** Let `u = K * g`, i.e. `u z = ∫ ζ, conjCauchyKernel (z - ζ) * g ζ`.
1. `u` is `C²` and its derivatives are `K` convolved with the derivatives of `g`
   (`HasCompactSupport.hasFDerivAt_convolution_right`, `HasCompactSupport.contDiff_convolution_right` in
   `Mathlib/Analysis/Calculus/ContDiff/Convolution.lean`; `K` is locally integrable, see `Cauchy.lean`). Hence
   `dz u = K * dz g = g` (`cauchy_pompeiu_conj`) and `dbar u = K * dbar g = beurling g`.
2. Write `u = u₁ + i u₂`. Pointwise, `|∂u|² − |∂̄u|² = det Du = ∂₁u₁ ∂₂u₂ − ∂₂u₁ ∂₁u₂`
   `= ∂₁(u₁ ∂₂u₂) − ∂₂(u₁ ∂₁u₂)` (symmetry of second derivatives).
3. Integrate over the square `[-L, L]²`: by Fubini and the fundamental theorem of calculus in each variable, the
   integral of `∂₁(u₁ ∂₂u₂) − ∂₂(u₁ ∂₁u₂)` is a sum of four boundary integrals, each at most `2L · sup_{∂Q} |u| |∇u|`.
4. Decay: if `supp g ⊆ B_{R₀}(0)` and `|z| ≥ 2R₀`, then `|u(z)| ≤ 2‖g‖₁/(π|z|)` and `|∇u(z)| ≤ 2‖∇g‖₁/(π|z|)`.
   So the boundary terms are `O(1/L)`, and `∫_{[-L,L]²} (|g|² − |T g|²) → 0`. Monotone convergence gives the identity
   (`|g|²` is integrable, so `|T g|²` is too).
Any other correct route is fine (for instance Plancherel, `MeasureTheory.Lp.fourierTransformₗᵢ`), but the one above
avoids computing a Fourier transform of `K`. Only the inequality `≤` is used later, so if the equality is much harder
than `≤`, prove `≤` under the same name and say so in the report.

## Part B: `Cutoffs.lean` — the cutoff functions of Lemma 7 and Proposition 8

```lean
theorem exists_cutoff_two (y₀ : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ χ : Plane → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ Metric.ball y₀ (3 / 2 * r), χ x = 1) ∧ (∀ x ∉ Metric.ball y₀ (2 * r), χ x = 0) ∧
      ∀ x, ‖fderiv ℝ χ x‖ ≤ 3 / r

theorem exists_cutoff_half (y₀ : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ ϑ : Plane → ℝ, ContDiff ℝ ∞ ϑ ∧ (∀ x, 0 ≤ ϑ x ∧ ϑ x ≤ 1) ∧
      (∀ x ∈ Metric.ball y₀ (3 / 8 * r), ϑ x = 1) ∧ (∀ x ∉ Metric.ball y₀ (r / 2), ϑ x = 0) ∧
      (∀ x, ‖fderiv ℝ ϑ x‖ ≤ 40 / r) ∧ ∀ x, ‖fderiv ℝ (fderiv ℝ ϑ) x‖ ≤ 1600 / r ^ 2
```
These are `χ` (beginning of Section 5) and `ϑ` (Step 3 of the proof of Proposition 8), rescaled to radius `r` about
`y₀`. **The constants 3, 40 and 1600 enter the main term of the paper; they cannot be enlarged.** Norms are operator
norms (`‖fderiv ℝ (fderiv ℝ ϑ) x‖` is the norm of the bilinear map).
**Route.** First a one-variable profile `ω : ℝ → ℝ`, then `χ x = ω (‖x − y₀‖ / r)` (smooth because `ω` is constant
near `0`, so `ω ∘ norm` is smooth also at the centre). The profile as in the paper: `ω = 1_{(−∞, c]} * β_h * β_h * κ`
where `β_h = (2h)⁻¹ 1_{[−h, h]}` and `κ` is any smooth probability density supported in `[−h₂, h₂]` (e.g. a normalized
`ContDiffBump`). Equivalently, `ω s = ∫ t in Ici (s − c), (β_h * β_h * κ) t`. Then `ω' = −(β_h * β_h * κ)(· − c)`,
so `|ω'| ≤ sup β_h = 1/(2h)` (convolution with a probability density does not increase the sup); and
`(β_h * F)' (s) = (F(s + h) − F(s − h))/(2h)` gives `|ω''| ≤ (1/(2h)) · sup (β_h * κ) ≤ 1/(4h²)`. Values in `[0,1]`,
`ω = 1` on `(−∞, c − 2h − h₂]` and `ω = 0` on `[c + 2h + h₂, ∞)`.
- For `χ` (only the first derivative matters): one `β_h` suffices; `h = 1/6` gives `|ω'| ≤ 3`; take `c = 7/4`,
  `h₂ = 1/12` (the transition lies in `[3/2, 2]`).
- For `ϑ`: the Hessian of `x ↦ ω(|x|)` is `ω''(|x|) x̂⊗x̂ + (ω'(|x|)/|x|)(I − x̂⊗x̂)`, with operator norm at most
  `max(|ω''|, |ω'|/|x|)` (the two projections are orthogonal and complementary); with the triangle inequality you get
  the sum instead. With `h = 1/80`: `|ω'| ≤ 40`, `|ω''| ≤ 1600`, and `ω'(s) ≠ 0` only for `s ≥ 2/5`, so
  `|ω'|/|x| ≤ 100`; this needs the `max` form. If you prefer the triangle inequality, take `h = 1/77`:
  `|ω'| ≤ 38.5`, `|ω''| ≤ 1482.25`, `|ω'|/|x| ≤ 38.5 · 8/3 < 103`, sum `< 1600`; centre `c = 7/16`, `h₂` small enough that
  `2h + h₂ ≤ 1/16`.
Search Mathlib first for smooth bumps with explicit derivative bounds; if there is none, build the profile as above.
A neater alternative for `ω` is welcome as long as the constants hold.

## Part C: `RankTwo.lean` — Lemma 7 (i)–(ii) of the paper at radius `r` and centre `y₀`

```lean
theorem rank_two {ψ : Plane → ℂ} (hψ : ContDiff ℝ ∞ ψ) {f : Plane → ℝ} (hfc : Continuous f)
    {E₁ : Plane → ℂ} (hE₁ : Continuous E₁) {χ : Plane → ℝ} {y₀ : Plane} {r m ν : ℝ} (hr : 0 < r)
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ x ∈ Metric.ball y₀ (3 / 2 * r), χ x = 1)
    (hχ0 : ∀ x ∉ Metric.ball y₀ (2 * r), χ x = 0) (hχd : ∀ x, ‖fderiv ℝ χ x‖ ≤ 3 / r)
    (hf : ∀ x ∈ Metric.ball y₀ (2 * r), 0 ≤ f x)
    (hdbar : ∀ x ∈ Metric.ball y₀ (2 * r), dbar ψ x = f x + E₁ x)
    (hm : ∫ x in Metric.ball y₀ (2 * r), f x ≤ m)
    (hν : ∫ x in Metric.ball y₀ (2 * r), ‖E₁ x‖ + ∫ x in Metric.ball y₀ (2 * r), ‖dz ψ x‖ ≤ ν) :
    ∃ φ : Plane → ℝ, ContDiffOn ℝ ∞ φ (Metric.ball y₀ r) ∧
      (∀ x ∈ Metric.ball y₀ r, |φ x| ≤ (m + ν) / r ^ 2) ∧
      (∀ x ∈ Metric.ball y₀ r, ‖fderiv ℝ φ x‖ ≤ 2 * (m + ν) / r ^ 3) ∧
      (∀ x ∈ Metric.ball y₀ r, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ 8 * (m + ν) / r ^ 4) ∧
      ∀ x ∈ Metric.ball y₀ r,
        f x - φ x = (beurling (fun y => (χ y : ℂ) * dz ψ y) x).re - (E₁ x).re
```
This is Lemma 7 (i)–(ii) for `x ↦ r⁻¹ ψ(y₀ + r x)` on `B₂`, rescaled back: the data `f`, `E₁`, `E₂ = ∂ψ` have
`L¹(B_{2r}(y₀))` norms at most `m` and `ν`; at unit scale they are `m/r²`, `ν/r²`. (Part (iii) of the paper's
Lemma 7 is **not** needed.) **The constants 1, 2, 8 enter the main term; they cannot be enlarged.**
**Route (the paper's proof, done directly at radius `r`).** On the plane,
`∂(χ ∂̄ψ) = ∂̄(χ ∂ψ) + (∂χ) ∂̄ψ − (∂̄χ) ∂ψ` (symmetry of second derivatives of `ψ`), all terms `C^∞` with compact support.
Apply `K *` and `cauchy_pompeiu_conj` (`K * ∂h = h` for `h = χ ∂̄ψ`): `χ ∂̄ψ = T(χ ∂ψ) + Ψ` on the plane, where
`Ψ = K * G₀` and `G₀ = (∂χ) ∂̄ψ − (∂̄χ) ∂ψ`. `G₀` vanishes outside the annulus `B_{2r} \ B_{3r/2}` (where
`∂̄ψ = f + E₁`), and `|∂χ|, |∂̄χ| ≤ ‖Dχ‖/2 ≤ 3/(2r)`, so `‖G₀‖_{L¹} ≤ (3/(2r))(m + ν)`. For `z ∈ B_r(y₀)` and
`ζ` in the annulus, `|z − ζ| ≥ r/2`, where `|K| ≤ 2/(πr)`, `‖DK‖ = 1/(π|w|²) ≤ 4/(πr²)` and
`‖D²K‖ = 2/(π|w|³) ≤ 16/(πr³)`. Hence on `B_r(y₀)`: `|Ψ| ≤ 3(m+ν)/(πr²)`, `‖DΨ‖ ≤ 6(m+ν)/(πr³)`,
`‖D²Ψ‖ ≤ 24(m+ν)/(πr⁴)`, and `3/π < 1`, `6/π < 2`, `24/π < 8`. Let `φ = Re Ψ`. On `B_r(y₀)`, `χ = 1`, so
`f + E₁ = T(χ∂ψ) + Ψ`, and taking real parts gives the identity (`f` is real). Differentiating `Ψ` on `B_r(y₀)`: the
kernel is smooth away from `0`, so differentiate under the integral (`hasFDerivAt_integral_of_dominated_of_fderiv_le`)
for `z` in a neighbourhood of a point of `B_r(y₀)`, with `ζ` restricted to the annulus.
Note `dbar`, `dz` and `beurling` are defined in `Basic.lean`; `T g = beurling g` for `g ∈ C¹_c`.

## Report
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/w1b-report.md`.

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

# Task D-w3: the shear slice estimate (Lemma 9) and the mixing lemma (Lemma 4)

You are worker D-w3 of General D, formalizing in Lean 4 the paper *A double logarithmic lower bound for the cost of
mixing* (`~/bressan-lean-D/proofs/double-logarithmic-lower-bound.tex`). Read the rules in
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/common.md` first and follow them.

## Files you own
- `lean/Bressan/DoubleLog/Slice.lean` (part A), importing `Bressan.DoubleLog.Basic`.
- `lean/Bressan/DoubleLog/Mixing.lean` (part B), importing `Bressan.DoubleLog.Basic` and any module of `lean/Bressan/`
  you need (they are already built).
Parts A and B are independent; do A first.

## Part A: `Slice.lean` — Lemma 9 of the paper (`\label{lem:slice}`, Section 6), with the constant 11

```lean
namespace Bressan.DoubleLog

theorem slice_bound {O O₁ W : Set Plane} (hO : IsOpen O) (hOc : Oᶜ.Nonempty)
    (hO₁ : MeasurableSet O₁) (hO₁O : O₁ ⊆ O) {p : Plane → Plane} (hp : Measurable p)
    (hpO : ∀ z ∈ O₁, p z ∉ O) (hpz : ∀ z ∈ O₁, dist z (p z) = Metric.infDist z Oᶜ)
    (hW : ∀ z ∈ O₁, Metric.closedBall z (Metric.infDist z Oᶜ) ⊆ W)
    {e n : Plane} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : inner ℝ e n = 0)
    {g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hg : ContDiffOn ℝ 1 g I)
    (hWI : ∀ x ∈ W, inner ℝ x n ∈ I) :
    ∫⁻ z in O₁, ENNReal.ofReal (|g (inner ℝ (p z) n) - g (inner ℝ z n)| *
        |inner ℝ (p z - z) e| / Metric.infDist z Oᶜ ^ 2) ≤
      11 * ∫⁻ x in O ∩ W, ENNReal.ofReal |deriv g (inner ℝ x n)|
```
This is Lemma 9 for the shear `w(x) = g(x·n) e`: `(w(p) − w(z))·(p − z) = (g(p·n) − g(z·n)) (p − z)·e`, and
`|Dw(x)| = |g'(x·n)|`. The constant 11 is essential (it enters the main term of the paper); the proof gives
`4 + 4√3 < 11`. **Route (the paper's proof).** Fix `z ∈ O₁`, `r = r(z) = infDist z Oᶜ > 0`, `p = p z`,
`λ = (p − z)·n`, `τ = (p − z)·e`, so `λ² + τ² = r²`. Then `|g(p·n) − g(z·n)| ≤ ∫ |g'(z·n + s)| ds` over `s` between `0`
and `λ`, and `z + s n ∈ B_r(z) ⊆ O ∩ W` for such `s`. Let `a = r(z + sn)`; since `infDist · Oᶜ` is 1-Lipschitz,
`|s| ≤ r ≤ |s| + a` and `a ≤ 2r`, and `τ² ≤ r² − s²`. If `|s| ≤ a` then `|τ|/r² ≤ 1/r ≤ 2/a`; if `|s| > a` then
`r² − s² ≤ 2|s|a + a² < 3|s|a`, so `|τ|/r² ≤ √(3a) |s|^{-3/2}`. With `ϖ(s, a) = 2/a` for `|s| ≤ a` and
`√(3a)|s|^{-3/2}` for `|s| > a`, the integrand is at most `∫_ℝ 1_{O∩W}(z + sn) ϖ(s, r(z + sn)) |g'((z + sn)·n)| ds`.
Integrate over `z ∈ O₁`, swap (Tonelli, `lintegral_lintegral_swap`), and for each fixed `s` substitute `x = z + sn`
(translation invariance, `lintegral_add_right_eq_self` / `MeasureTheory.measure_preserving_add_right`); since
`∫_ℝ ϖ(s, a) ds = 4 + 4√3 < 11` for every `a > 0`, the lemma follows. Work with `lintegral` throughout; you need
measurability of the integrands in `(z, s)`: `infDist · Oᶜ` is continuous, `p` is measurable, `g'` is measurable on `I`
(`measurable_deriv`), and indicators of open sets are measurable.

## Part B: `Mixing.lean` — Lemma 4 of the paper (`\label{lem:mixing}`, Section 3)

```lean
theorem mixing_lemma : MixingLemma
```
`MixingLemma`, `AreaMap`, `periodicBall`, `gap` and `energy` are defined in `Basic.lean`. In words: if
`0 < ε`, `2ε ≤ δ < ρ ≤ 1/8`, `X`, `Φ` are `AreaMap`s and `X '' halfBand` is `1/4`-mixed at scale `ε`, then
`ofReal (log (ρ/δ) / 260) ≤ energy ρ δ X Φ`. The torus is represented by `ℤ²`-periodic sets of the plane; the area of a
periodic set on the torus is its area in `unitCell`; disks of radius `≤ 1/4` are planar disks.
**Route (the paper's proof).** Let `P = X '' halfBand` (periodic, by equivariance).
1. For every `x`, `|B_δ(x) \ P| ≥ |B_δ(x)|/16`: average `|B_ε(y) \ P| ≥ πε²/4` over `y ∈ B_{δ−ε}(x)` (Fubini: each point
   lies in `B_ε(y)` for a set of `y` of area at most `πε²`), and `(δ − ε)² ≥ δ²/4`.
2. Fix `c ∈ unitCell` with `c 1 ∈ [ρ, 1/2 − ρ]`, so `B_ρ(c) ⊆ halfBand`. Let `Ω = Φ '' periodicBall c ρ` and
   `G = {u ∈ B_ρ(c) : gap X Φ ρ u c > δ}`. For `u ∈ G`, `B_δ(X u) ⊆ Ω` and `X u ∈ P`. Since `X`, `Φ` preserve area and are
   equivariant and injective, the torus area of `X(G)` is `|G|`, and `Ω` has torus area `πρ²`, so
   `|Ω \ P| ≤ πρ² − |G|` (torus areas).
3. A family of points of `X(G)` whose `δ`-disks are pairwise disjoint on the torus has at most `1/(πδ²)` members, so a
   maximal one `x_1,…,x_k` exists; by maximality `X(G)` is covered by the `2δ`-disks about them, so `|G| ≤ 4 Σ|B_δ(x_i)|`.
   The `B_δ(x_i)` are disjoint subsets of `Ω` (on the torus), so by step 1
   `|G|/64 ≤ Σ |B_δ(x_i) \ P| ≤ |Ω \ P| ≤ πρ² − |G|`, hence `|B_ρ(c) \ G| ≥ πρ²/65`.
4. On `B_ρ(c) \ G` the integrand of `energy` is `log(ρ/δ)`; elsewhere it is `≥ 0`. The admissible `c` have area
   `1/2 − 2ρ ≥ 1/4`. Hence `energy ≥ (πρ²)⁻¹ · (1/4) · (πρ²/65) · log(ρ/δ)`. (A lower bound by `lintegral_mono` and an
   indicator needs no measurability of the integrand in `c`; `u ↦ gap X Φ ρ u c` is continuous.)
Facts you may need: images of open sets under continuous injective maps are measurable
(`MeasurableSet.image_of_continuousOn_injOn`); `Bressan.Speed.Rescale.cell_invariant` (`lean/Bressan/SpeedRescale.lean`);
`Bressan.TorusArea.cell_volume`, `Bressan.TorusArea.project_preserving` (`lean/Bressan/TorusArea.lean`);
`Bressan.Repair.lift_disk_measure` (`lean/Bressan/RepairProjection.lean`), which relates planar disks and disks on the
torus `Bressan.Turns.TwoTorus`; `Bressan.Chord.plane_ball_area`. You may prefer to do steps 2–3 on the torus type
`Bressan.Turns.TwoTorus = UnitAddCircle × UnitAddCircle` via the projection `Bressan.Repair.project`; grep
`lean/Bressan` for `project` and `flatDisk`.

## Report
Write `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/w3-report.md`, then stop.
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

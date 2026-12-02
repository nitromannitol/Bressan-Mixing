# Task D-w3d: Step 4 of the proof of Proposition 8 (`ShearSplit`)

You are worker D-w3 of General D, formalizing in Lean 4 the paper *A double logarithmic lower bound for the cost of
mixing* (`~/bressan-lean-D/proofs/double-logarithmic-lower-bound.tex`). Read the rules in
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/common.md` (appended below) and follow them.

## Goal
In a new file `lean/Bressan/DoubleLog/ShearSplitProof.lean` (you own it), importing
`Bressan.DoubleLog.ShearSplit` and what you need, prove
```lean
theorem shear_split : ShearSplit
```
The proposition `ShearSplit` (and `openSquare`, `pd`) is stated in `lean/Bressan/DoubleLog/ShearSplit.lean`
(committed; do not edit it). Read its docstring. It is Step 4 of the proof of Proposition 8 in the paper (from
"Step 4. We construct the three fields" to "Since `3·(3/2)r + 2a < 5r`"), in the frame of the proof: coordinates
`x = (x 0, x 1)`, the square `(-a, a)²`. A worker proves the other steps of Proposition 8 at the same time, using
`ShearSplit` as a hypothesis.

## Route (the paper's)
- `V₁ᵇᵈ x = −∫₀^{x 0} pd 1 V₂bd (s, x 1) ds` (write the point `(s, x 1)` as `x + (s - x 0) • e₁`, or with
  `EuclideanSpace` coordinates), smooth as a parametric integral of a smooth function
  (`contDiff_parametric_integral_of_contDiff` or `intervalIntegral` versions; search Mathlib). Then
  `pd 0 V₁ᵇᵈ = −pd 1 V₂bd` (FTC, `intervalIntegral.integral_hasDerivAt_right`), and
  `pd 1 V₁ᵇᵈ x = −∫₀^{x 0} pd 1 (pd 1 V₂bd) (s, x 1) ds`, so `|pd 1 V₁ᵇᵈ| ≤ a A₂` on the square (the segment stays
  in the square).
- `g t = (2a)⁻¹ ∫_{-a}^{a} (V₁ − V₁ᵇᵈ)(s, t) ds`, smooth; `g' t` is the average of `pd 1 (V₁ − V₁ᵇᵈ)`, so
  `|g'(x 1)| ≤ (2a)⁻¹ ∫ |pd 1 V₁ (s, x 1)| ds + a A₂`; integrate over the square (Fubini on the product of two
  intervals; `openSquare a` is the preimage of `Ioo (-a) a ×ˢ Ioo (-a) a` under the coordinate map, which is
  measure preserving: see `EuclideanSpace.volume_preserving_measurableEquiv` or how
  `lean/Bressan/DoubleLog/Mixing.lean` computes `volume_coords_box` with `Shear.coords`).
- `V₁ᵉʳʳ = V₁ − g(x 1) − V₁ᵇᵈ`. From `∂₁V₁ + ∂₂V₂ = 0`, `V₂ = V₂ᵇᵈ + Re W` and `∂_{z̄} W = h`
  (`dbar W = (∂₁W + i ∂₂W)/2`, so `∂₂ W = i ∂₁ W − 2 i h`): `∂₁(V₁ − V₁ᵇᵈ) = ∂₁ Im W − 2 Im h` on the square. Hence
  `V₁ᵉʳʳ(x) = Im W(x) − (2a)⁻¹∫ Im W(s, x₂) ds − a⁻¹ ∫_{-a}^{a} ∫_s^{x₁} Im h(t, x₂) dt ds`.
- Bounds: pointwise `|V₁ᵉʳʳ| ≤ 2 sup|W| + 2a sup|h|` (since `∫_{-a}^a |x₁ − s| ds ≤ 2a²`), so with `|Re W| ≤ |W|`
  the `L∞` bound `3 BW + 2a Bh`; in `L¹`, integrate in `x₁` then `x₂` (for each `t`, the set of `(s, x₁)` with `t`
  between `s` and `x₁` has area `≤ 2a²`), giving `3 ∫|W| + 2a ∫|h|`.
Work in `ℝ≥0∞` (`lintegral`) for the integral bounds; it avoids integrability side conditions.

## Report
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/w3d-report.md`.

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

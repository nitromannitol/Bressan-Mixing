# Task D-w1c: Proposition 8 (`LocalDecomposition`) from Lemma 7 and Step 4

You are worker D-w1 of General D, formalizing in Lean 4 the paper *A double logarithmic lower bound for the cost of
mixing* (`~/bressan-lean-D/proofs/double-logarithmic-lower-bound.tex`). Read the rules in
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/common.md` (appended below) and follow them.
Your previous work is committed (do not edit): `Cauchy.lean`, `Interp.lean`, `BeurlingL2.lean`, `Cutoffs.lean`,
`RankTwo.lean`. Reuse it; read your reports `w1-report.md` and `w1b-report.md` in the folder above.

## Goal
In new files `lean/Bressan/DoubleLog/Decomp.lean` (and `Decomp2.lean`, … if you want to split), prove
```lean
theorem localDecomposition_of (hs : ShearSplit) : LocalDecomposition
```
`LocalDecomposition` (Proposition 8) is stated in `lean/Bressan/DoubleLog/Steps.lean`; `ShearSplit` (Step 4 of the
proof of Proposition 8 in the frame of the proof) in `lean/Bressan/DoubleLog/ShearSplit.lean`. Both are committed; do
not edit them. Worker D-w3 proves `shear_split : ShearSplit` at the same time; you use it only as the hypothesis `hs`.

## Differences from the paper (accepted by the supervisor)
- The conclusion is on the disk `B_{r/8}(y₀)` (inside the paper's square `Q`), with `g` on `(−r/8, r/8)`.
- The remainder bounds are `∫ |v_err| ≤ 1000 r (ν + r √(ν α₀))` and `sup |v_err| ≤ 1000 r (α₀/r + α₁)^{2/3} ν^{1/3}`.
  For the `L¹` bound, Lemma 7(iii) (Calderón–Zygmund) is replaced by the `L²` isometry of `T`
  (`lintegral_ball_norm_beurling_le`): `∫_{B_{r/2}} |T(χ_r Ẽ₂)| ≤ √π (r/2) ‖χ_r Ẽ₂‖₂` and
  `‖χ_r Ẽ₂‖₂² ≤ sup|Ẽ₂| ∫|Ẽ₂| ≤ α₀ ν`. So `∫ |h| ≤ C (ν + r √(ν α₀))`.
  For the sup bound: `sup |T(χ_r Ẽ₂)|` by Lemma 6 (`norm_beurling_le`, constant 10), with
  `‖∇(χ_r Ẽ₂)‖∞ ≤ 3α₀/r + α₁`, `‖χ_r Ẽ₂‖₁ ≤ ν`; and `sup |E|`, `sup |Ẽ₁|` on `B_{r/2}` by interpolation
  (`norm_le_interp`): `E` is `2α₁`-Lipschitz on `B_{2r}`, `|E| ≤ α₀`, `∫_{B_{2r}} |E| ≤ ν`.
  All these constants are free (only `126` and `2600` are main-term constants).
- Lemma 7 is applied directly at radius `r` and centre `0` (your `rank_two`), no dilation.

## Route (the paper's proof of Proposition 8)
1. **Frame.** An orthonormal basis `(e, n)` with `⟪e, U e⟫ = ⟪n, U n⟫ = 0`, `⟪e, U n⟫ = ι₁ λ₁`, `⟪n, U e⟫ = ι₂ λ₂`,
   `λ₁ ≥ λ₂ ≥ 0`, `λ₁² + λ₂² = 1` (intermediate value theorem on the circle; `tr U = 0`, `gradientSize U = 1`). Let
   `R x = y₀ + x 0 • e + x 1 • n` (an affine isometry; measure preserving), `V₁ x = ⟪v (R x), e⟫`, `V₂ x = ⟪v (R x), n⟫`.
   Relate `f = max(frobInner (Dv) U, 0)` (so that `offPart U (Dv) = Dv − f • U = E`) and the entries of `E` to
   the partial derivatives of `V₁, V₂`, as in Step 1.
2. **Lemma 7** (`rank_two`) for `ψ = ι₂ V₂ − i θ V₁`, `θ = ι₁ λ₂/λ₁`, with data `λ₂ f`, `Ẽ₁`, `Ẽ₂`
   (`|Ẽ₁| + |Ẽ₂| ≤ |E|`, `|Ẽ₂| ≤ |Dv|/√2`), giving `φ₂` with (e:phi2) and `λ₂ f − φ₂ = Re T(χ_r Ẽ₂) − Re Ẽ₁` on `B_r`.
   Remember: the hypothesis `hν` of `rank_two` is parenthesized `(∫ ‖E₁‖) + ∫ ‖dz ψ‖ ≤ ν`.
3. **Step 3.** `ϑ` from `exists_cutoff_half`; `h = ϑ (∂̄V₂ − (ι₂/2) φ₂)` (smooth, compact support in `B_{r/2}`);
   `W₁ = K̄ * ((∂̄ϑ)(V₂ − V̄₂))`, `W₂ = K̄ * ((ι₂/2) ϑ φ₂)`, `W₃ = K̄ * h`; Cauchy–Pompeiu (`cauchy_pompeiu`) for
   `ϑ (V₂ − V̄₂)` gives `V₂ = V̄₂ + Re (W₁ + W₂ + W₃)` on `B_{3r/8}`. `V₂ᵇᵈ = V̄₂ + Re W₁ + Re W₂`; the bounds (V2bd)
   `|∂ⱼ V₂ᵇᵈ| < 900 m/r²`, `|∂ⱼ∂ₖ V₂ᵇᵈ| < 15800 m/r³` on `B_{r/4}` (kernel derivative bounds of `RankTwo.lean`,
   `∫_{B_{3r/4}} |K̄| = 3r/2` from `Cauchy.lean`, the disk Poincaré inequality `poincare_ball` of `Poincare.lean`
   with constant `2r` on `B_{r/2}`). Also `∂̄ W₃ = h`, `∫_{(−a,a)²} |W₃| ≤ (3/2) r ∫|h|`, `sup |W₃| ≤ (3/2) r sup |h|`.
4. **Step 4** is `hs` with `a = r/8`, `A₂ = 15800 m/r³`, `W = W₃`, `BW = (3/2) r sup|h|`, `Bh = sup|h|`.
5. **Back to `v`.** `g` as given; `v_bd (R x) = V₁ᵇᵈ x • e + V₂ᵇᵈ x • n`; `v_err (R x) = V₁ᵉʳʳ x • e + Re W₃ x • n`.
   Divergence: `div v_bd = ∂₁V₁ᵇᵈ + ∂₂V₂ᵇᵈ = 0`, and `div v_err = div v − div v_sh − div v_bd = 0`. Constants:
   `|D v_bd| ≤ (3·900² + 2000²)^{1/2} m/r² < 2600 m/r²` (`a·15800 m/r³ < 2000 m/r²`), and
   `∫ |g'| ≤ ∫_Q |∂₂V₁| + 4a³A₂ ≤ m + 124 m ≤ 126 m`.
You may delegate a self-contained part (for example Step 1, or the bounds of Step 3) to a sub-agent if you write it a
precise Lean statement; you are responsible for checking its work.

## Report
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/w1c-report.md`.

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

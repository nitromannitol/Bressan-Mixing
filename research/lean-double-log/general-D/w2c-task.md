# Task D-w2c: Step 2 of Section 6 at one time (`FrozenFieldStep`) from Proposition 8

You are worker D-w2 of General D, formalizing in Lean 4 the paper *A double logarithmic lower bound for the cost of
mixing* (`~/bressan-lean-D/proofs/double-logarithmic-lower-bound.tex`). Read the rules in
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/common.md` (appended below) and follow them.

## Goal
In new files `lean/Bressan/DoubleLog/Glue.lean` (and `Glue2.lean`, `Deform.lean`, … as you like), prove
```lean
theorem frozenFieldStep_of (hd : LocalDecomposition) : FrozenFieldStep
```
Both propositions are in `lean/Bressan/DoubleLog/Steps.lean` (committed; do not edit). Read their docstrings and
`Band.lean` (how `FrozenFieldStep` is used). Proposition 8 (`LocalDecomposition`) is being proved by another
worker; you only use it as the hypothesis `hd`. The paper: Section 6, Step 2 from "Fix `k`. For each `ℓ`, we apply
Proposition 8" to (e:bw), and in Step 3 the bound of the second term of (e:Ediff) (shears, bounded parts, gluing).

## Committed tools to reuse (read their docstrings)
- `Slice.lean` (Lemma 9): `sliceKernel`, `slice_pointwise`, `measurable_sliceKernel`, and the proof of `slice_bound`
  (Tonelli and translation invariance: `∫_z ∫_s K(z + s n, s) = ∫_x ∫_s K(x, s) ≤ 11 ∫ |g'|`); extract what you need.
- `EnergyGrowth.lean`: `AreaMap.volume_centers` (for each `z`, `{c ∈ unitCell | z ∈ Φ '' periodicBall c ρ}` has area
  `πρ²`), `AreaMap.lintegral_comp_unitCell`, `lintegral_ball_le_cell`, `lintegral_perSet_inter_cell`, `measurableSet_moving`.
- `Grid.lean`: `gridPt`, `gridSq`, `unitCell_eq_iUnion_gridSq`, `lintegral_eq_tsum_cell`, `count_le`.
- `Poincare.lean`: `poincare_ball` (`∫_B |u − ū| ≤ 2·(2R) ∫_B |∇u|`) and `poincare_ball_sup` (sup form, `2RL`).
- `lean/Bressan/SeparationStream.lean`: `Separation.Localize.streamFunction` (radial stream function of a globally
  smooth divergence-free field). You need a version on a disk: for `u` smooth and divergence-free on `B_R(y)`, a smooth
  `q` on `B_R(y)` with `∇^⊥ q = u` there; the same formula works (it only uses values on segments from the centre).
- `Smoothing.lean`: `integrableOn_ball_of_continuous`, `norm_le_gradientSize`, `cv` (periodic convolution) if useful.

## Route
Fix the data of `FrozenFieldStep`. For each `ℓ`, apply `hd` with `r = 40ρ`, `y₀ = gridPt ξ ρ ℓ`, `U ℓ`, `m ℓ`, `ν ℓ`,
`α₀ ℓ`, `α₁ ℓ` (so `B_{2r} = B_{80ρ}` and `B_{r/8} = B_{5ρ}`): `v = g_ℓ(⟪x − y_ℓ, n_ℓ⟫) e_ℓ + vbd_ℓ + verr_ℓ` on
`B_{5ρ}(y_ℓ)`.
1. **Partition of unity.** `θ_ℓ(z) = Σ_k θ(z − y_ℓ − k)` with `θ(x) = β(x₁/2ρ) β(x₂/2ρ)`, `β` smooth, `0 ≤ β ≤ 1`,
   `β = 0` outside `(−3/4, 3/4)`, `Σ_{k∈ℤ} β(s − k) = 1` (e.g. `β = 1_{[−1/2,1/2)} ⋆ β₀` for a smooth bump `β₀` of
   integral 1 supported in `(−1/4, 1/4)`; Mathlib `ContDiffBump`, `HasCompactSupport.contDiff_convolution_left`).
   Since `1/(2ρ) = N`, `Σ_ℓ θ_ℓ = 1`; each `θ_ℓ` is periodic, smooth, in `[0,1]`, vanishes outside the periodic copies
   of `B_{3ρ}(y_ℓ)`, has cell integral `4ρ²` (all are translates and they sum to 1), and `|∇θ_ℓ| ≤ C/ρ`,
   `|D²θ_ℓ| ≤ C/ρ²` (any explicit `C`: these constants are free).
2. **Local stream functions.** `verr_ℓ` is smooth and divergence-free on `B_{5ρ}(y_ℓ)`: take `q_ℓ` on `B_{5ρ}(y_ℓ)` with
   `∇^⊥ q_ℓ = verr_ℓ`, normalized to have mean zero on `B_{3ρ}(y_ℓ)`. Poincaré: `∫_{B_{3ρ}} |q_ℓ| ≤ 12ρ ∫ |verr_ℓ|` and
   `sup_{B_{3ρ}} |q_ℓ| ≤ 6ρ sup |verr_ℓ|`.
3. **The field.** `w = v − Σ_ℓ Σ_k ∇^⊥(θ(· − y_ℓ − k) q_ℓ(· − k))` (each term extended by `0` outside the copy of
   `B_{3ρ}(y_ℓ)`; it is smooth since `θ` vanishes near the boundary). `w` is smooth, periodic, divergence-free, and
   `v − w = Σ (θ_ℓ verr_ℓ + q_ℓ ∇^⊥θ_ℓ)` gives `∫_cell |v − w| ≤ Σ_ℓ (1 + 12C) ∫_{B_{5ρ}} |verr_ℓ|
   ≤ 10⁸ ρ Σ_ℓ (ν_ℓ + ρ √(ν_ℓ α₀_ℓ))` (with the bound `1000·40ρ (ν + 40ρ √(να₀))` of `hd`; check the constant with
   your `C`; if `C` is large, use a smaller bump; the paper has `61·40000·40 < 10⁸`).
4. **Deformation bound.** Near `z`, with `h_ℓ = q_ℓ ∇^⊥θ_ℓ` and `v_ℓ = vsh_ℓ + vbd_ℓ`: `w = Σ θ_ℓ v_ℓ − Σ h_ℓ`, so for
   `|z − p| ≤ ρ`,
   `w z − w p = Σ θ_ℓ(z)(v_ℓ z − v_ℓ p) − Σ (θ_ℓ z − θ_ℓ p) verr_ℓ p − Σ (h_ℓ z − h_ℓ p)`
   (using `Σ_ℓ (θ_ℓ z − θ_ℓ p) = 0`; each term vanishes unless `z ∈ B_{4ρ}(y_ℓ)` up to periods). Define `Sh d z` as the
   sum over `ℓ` (and periods) of
   - shear: `θ_ℓ(z) ∫⁻ s, sliceKernel`-type kernel built from `d` (use `d x` in place of `infDist x S`, and
     `U = {x ∈ B_{4ρ}(y_ℓ) | 0 < d x}`), bounded by `slice_pointwise`;
   - bounded part: `θ_ℓ(z) · 2600 m_ℓ / (40ρ)²`;
   - gluing: `1_{B_{4ρ}(y_ℓ)}(z) · (C'/ρ) sup |verr_ℓ|` with `sup |verr_ℓ| ≤ 40000 ρ (α₀/ρ + α₁)^{2/3} ν^{1/3}`.
   `Sh` depends on the closed set only through `d`, as `FrozenFieldStep` requires; prove its measurability and
   periodicity clauses.
5. **Average over the disks.** For every `Φ : AreaMap`, average over `c ∈ unitCell` of the integral over
   `z ∈ unitCell ∩ Φ(B_ρ(c))`: swap `c` and `z` and use `AreaMap.volume_centers` (area `πρ²`). The shears give
   `11 ∫_{B_{5ρ}} |g_ℓ'| ≤ 11·126 m_ℓ` (Lemma 9 integrated: Tonelli in `(z, s)`, translation invariance, then the
   centers), the bounded parts `4ρ² · 2600 m_ℓ/(1600ρ²) = 6.5 m_ℓ`, the gluing terms `16πρ² · (C'/ρ) · 40000 ρ (…)`;
   `11·126 + 6.5 ≤ 1393` and the gluing constant must be `≤ 10¹⁰`.
You may delegate self-contained parts (the partition of unity, the local stream function) to sub-agents if you write
them precise Lean statements; you are responsible for checking their work.

## Report
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/w2c-report.md`.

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

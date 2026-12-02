# Report D-w1c (worker D-w1): Proposition 8 (`LocalDecomposition`) from `ShearSplit`

Status: **done**. `theorem localDecomposition_of (hs : ShearSplit) : LocalDecomposition` is proved, with the exact statement
of the task. `#print axioms`: `propext, Classical.choice, Quot.sound`. No `sorry`/`admit`/`axiom`/`native_decide`, no
warnings, all six modules built with `lake build` and importable together with `import Bressan` (checked with a scratch file).
Nothing committed, no existing file edited.

## Files (new, in `lean/Bressan/DoubleLog/`)
| file | lines | content |
|---|---|---|
| `Decomp.lean` | 945 | `localDecomposition_of` and Steps 1-3: entries of `Dv` in the frame, `psiF`, `Et1`, `Et2`, `rank_two_frame`, `steps_one_to_three`, `lintegral_h_le`, `stepH_norm_le`, back to `v` |
| `DecompFrame.lean` | 350 | linear algebra: `frobInner`, `gradientSize`, `offPart` (Lipschitz), `exists_frame` (IVT), trace in a frame |
| `DecompRot.lean` | 410 | `frameMap`, `frameCoord`, `compV`, `compField`: measure, balls, derivatives, divergence, `gradientSize` of fields from components |
| `DecompConv.lean` | 174 | `cauchyConv Φ = K̄ * Φ` (locally integrable kernel): smooth, `∂`, `∂̄ = Φ`, sup and `L¹` bounds |
| `DecompStep3.lean` | 565 | `step3`: Step 3 of the proof (`V₂ᵇᵈ`, `W₃`, bounds (V2bd), `L¹` and `L∞` of `W₃` through `h`) |
| `DecompH.lean` | 226 | `h_estimates`: `∫|T(χẼ₂)|` by the `L²` isometry, `sup|T(χẼ₂)|` by Lemma 6, `sup N` by McShane extension + cutoff + `norm_le_interp` |

Chain: `exists_frame` -> `rank_two_frame` (Lemma 7 at radius `r`, centre `0`, data `ι β f`, `Ẽ₁`, `Ẽ₂`, `ν_rank := m`)
-> `step3` -> `h_estimates` -> `steps_one_to_three` -> `hs` (with `a = r/8`, `A₂ = 15800 m/r³`, `BW = (3/2) r B`, `Bh = B`) -> transport back.
Constants: `B = 21 (α₀/r+α₁)^{2/3} ν^{1/3}`, `∫|h| ≤ ν + r√(α₀ν)`, `∫|v_err| ≤ 5r∫|h| ≤ 1000 r(ν+r√(να₀))`, `126` and `2600` as in the paper.

## Things General D should know
- `DecompConv.norm_cauchyConv_le` needs `0 ≤ ρ` (false otherwise); this is an internal lemma, no effect on the statements.
- To avoid clashes with `import Bressan`, I renamed `contDiff_pd`, `continuous_gradientSize`, `frobInner_eq`, `frobInner_self`,
  `gradientSize_add_le`, `gradientSize_eq_norm`, `gradientSize_smul`, `gradientSize_sub_le`, `norm_sq_eq_inner_sq` with the suffix `_dec`.
  Other names of mine are not prefixed (e.g. `frameMap`, `frameCoord`, `compV`, `compField`, `Fx`, `Nx`, `Ent`, `pd_add'`, `abs_pd_le`,
  `isOpen_openSquare`, `pd_congr`); if D-w3's `ShearSplitProof.lean` defines one of these, tell me. At the time of writing there is no clash with it.
- Reusable: `norm_le_interp`-style cutoff lemma `sup_le_cutoff` (DecompH), `cauchyConv` API (DecompConv), `frameMap` transport API (DecompRot),
  `gradientSize` algebra (DecompFrame: `abs_frobInner_le`, `norm_apply_le_gradientSize`, `gradientSize_offPart_sub_le`, ...).
- Sub-agents proved `DecompFrame`, `DecompRot`, `DecompConv`, `DecompStep3`, `DecompH` from statements that I wrote; I checked
  that all six files compile, contain no `sorry`, and that the final theorem depends only on the three standard axioms.

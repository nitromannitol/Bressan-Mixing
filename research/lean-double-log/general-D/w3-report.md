# Report of worker D-w3: Lemma 9 (`slice_bound`) and Lemma 4 (`mixing_lemma`)

Status: **both done, no `sorry`**. Both modules build (`lake build Bressan.DoubleLog.Slice Bressan.DoubleLog.Mixing`),
without warnings of their own. `#print axioms` for both main theorems: `propext, Classical.choice, Quot.sound`.
No file other than the two below was touched. Nothing committed.

## Files
- `lean/Bressan/DoubleLog/Slice.lean` (376 lines, imports `Bressan.DoubleLog.Basic`).
- `lean/Bressan/DoubleLog/Mixing.lean` (654 lines, imports `Bressan.DoubleLog.Basic`, `Bressan.SpeedRescale`).

## Part A: `slice_bound` (Lemma 9, constant 11)
The statement is exactly the one given:
```lean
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
Proof as in the paper (FTC along the slice, `|τ|/r² ≤ ϖ(s,a)`, Tonelli twice, translation invariance,
`∫ϖ = 4+4√3 ≤ 11`). Points worth knowing:
- `W` is an arbitrary (non-measurable) set. The proof therefore integrates over the open set
  `U = ⋃_{z∈O₁} ball z (r z) ⊆ O ∩ W` and uses `lintegral_mono_set` at the end.
- `hp` and `hpO` are **not needed** (the estimate is pointwise before integration, so no measurability
  of `p` is used; `p z ∉ O` is not used since `dist z (p z) = r z` suffices). They stay in the statement; the proof
  mentions them with `have _ := hp` to avoid the unused-variable warning.
- Reusable auxiliary lemmas (namespace `Bressan.DoubleLog`): `varpi`, `lintegral_varpi_le`
  (`∫⁻ ofReal (ϖ s a) ≤ ofReal (4+4√3)` for `a > 0`), `abs_div_sq_le_varpi`, `norm_sq_eq_inner_sq`
  (`‖v‖² = ⟪v,e⟫² + ⟪v,n⟫²` for orthonormal `e, n` in the plane), `sliceKernel`, `slice_pointwise`.

## Part B: `mixing_lemma` (Lemma 4)
```lean
theorem mixing_lemma : MixingLemma
```
The route is the paper's, done in the plane with periodic sets (no torus type): `perSet A = ⋃ₖ (A − k)`,
`IsPer`, `NoTranslates`, and the area on the torus of a periodic set is `volume (A ∩ unitCell)`.
Main lemmas (all in `Mixing.lean`, namespace `Bressan.DoubleLog`):
- `volume_perSet_inter_cell_le` / `_eq`: `vol(perSet A ∩ unitCell) ≤ vol A`, with equality if `A` injects into the
  torus (`NoTranslates A`). Proof by the tiling of the plane by `cellIndex ⁻¹' {k}` (no fundamental-domain API).
- `volume_ball_diff_ge` (step 1): Fubini via `Measure.prod_apply` and `prod_apply_symm` on the set
  `{(y,w) | y ∈ B_{δ−ε}(x), |w−y| < ε, w ∉ P}`.
- `sum_volume_le_of_separated`, `IsPacking`, `exists_max_packing`, `exists_near_of_max`,
  `volume_le_of_packing` (step 3): a packing of maximal cardinality (cardinality bounded by `1/(πδ²)`), covering by
  `2δ`-disks, `vol Y ≤ 64 · vol((Ω \ P) ∩ unitCell)`.
- `volume_diff_good_ge` (steps 2–3): for a disk `B_ρ(c) ⊆ halfBand`, `ofReal (πρ²/65) ≤ vol (B_ρ(c) \ {u | δ < gap X Φ ρ u c})`.
- `mixing_lemma` (step 4): centres `c` in the box `[0,1) × [1/8, 3/8]` of area `1/4`.
- Small reusable facts: `lattice_add/neg/sub/zero`, `one_le_norm_lattice`, `volume_ball_plane`
  (`volume (ball x r) = ofReal (π r²)`), `volume_unitCell`, `AreaMap.injective`, `AreaMap.measurableEmbedding`,
  `AreaMap.volume_image`, `AreaMap.isPer_image`, `measurableSet_halfBand`, `isPer_halfBand`,
  `periodicBall_eq_perSet`, `isPer_periodicBall`.
- Only `AreaMap.continuous`, `.bijective` (injectivity), `.equivariant`, `.preserving` are used. The hypothesis
  `ρ ≤ 1/8` is used for `δ ≤ 1/8` (disks of radius `δ`, `2δ` inject into the torus) and for the box of centres.

## Not done / caveats
Nothing missing. The lemma `volume_ball_diff_ge` is stated with an ENNReal hypothesis `ofReal (πε²/4) ≤ vol(ball p ε \ P)`;
`mixing_lemma` converts the `mixed` hypothesis (real volumes) to it with `Chord.plane_ball_area`.

# Report D-w1b (worker D-w1): L² isometry of T, Lemma 7 at radius r, cutoffs

Files (worktree `~/bressan-lean-D/lean`, branch `lean/double-log`, nothing committed):

| file | lines |
|---|---|
| `Bressan/DoubleLog/BeurlingL2.lean` | 595 |
| `Bressan/DoubleLog/Cutoffs.lean` | 422 |
| `Bressan/DoubleLog/RankTwo.lean` | 665 |

All three compile with no warnings, no `sorry`/`admit`/`axiom`/`native_decide`; all built as modules
(`lake build Bressan.DoubleLog.RankTwo`). `#print axioms` for every main theorem:
`[propext, Classical.choice, Quot.sound]`. No other file was edited.

## One deviation from the requested statement: `hν` in `rank_two`

As typed in the brief, `hν` reads
`∫ x in B, ‖E₁ x‖ + ∫ x in B, ‖dz ψ x‖ ≤ ν`.
Lean parses the binder of the first `∫` as extending over the sum, i.e. it means
`∫ x in B, (‖E₁ x‖ + ∫ y in B, ‖dz ψ y‖) = ‖E₁‖₁ + vol(B₂ᵣ)·‖∂ψ‖₁ ≤ ν`, with `vol(B₂ᵣ) = 4πr²`.
For `r` small this does not control `‖∂ψ‖₁`, so the conclusion is not provable from it
(the term `(∂̄χ)·∂ψ` of `G₀` is bounded by `‖∂ψ‖₁`). This is the same scoping slip that General D fixed
in `EnergyGrowth` (commit eaff01a). I proved the parenthesized, intended statement:
`hν : (∫ x in Metric.ball y₀ (2 * r), ‖E₁ x‖) + ∫ x in Metric.ball y₀ (2 * r), ‖dz ψ x‖ ≤ ν`.
Everything else is verbatim. I did not decide whether the literal parse is actually false.
Anyone who calls `rank_two` must supply the parenthesized hypothesis.

## Statements proved

Part A (`BeurlingL2.lean`) — full equality, stronger than the requested ≤:
```lean
theorem lintegral_norm_beurling_sq {g : Plane → ℂ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    ∫⁻ z, ‖beurling g z‖ₑ ^ 2 = ∫⁻ z, ‖g z‖ₑ ^ 2
theorem lintegral_ball_norm_beurling_le ... (y : Plane) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ z in Metric.ball y R, ‖beurling g z‖ₑ ≤
      ENNReal.ofReal (Real.sqrt Real.pi * R) * (∫⁻ z, ‖g z‖ₑ ^ 2) ^ (1 / 2 : ℝ)
```
(see the file for the full binders.) Proof: `u = K ⋆ g` is C², `∂u = g`, `∂̄u = Tg`;
`|∂u|² − |∂̄u|² = Im(conj uₓ · u_y)` is a divergence; cut off at scale L, integrate by parts, let L → ∞.

Part B (`Cutoffs.lean`): `exists_cutoff_two` (χ = 1 on B_{3r/2}, 0 off B_{2r}, ‖Dχ‖ ≤ 3/r) and
`exists_cutoff_half` (ϑ = 1 on B_{3r/8}, 0 off B_{r/2}, ‖Dϑ‖ ≤ 40/r, ‖D²ϑ‖ ≤ 1600/r²), exactly as requested.
Construction: profiles `1 − boxAvg h (stepFn …)` in the variable `‖x−y₀‖²/r²` (box average of a smoothed
step, so smooth, no max-form needed). Actual Hessian constant obtained is 440/r², far under 1600.

Part C (`RankTwo.lean`): `rank_two` (with the parenthesization above).
Route: `G₀ = (∂χ)∂̄ψ − (∂̄χ)∂ψ` lives in the annulus; `∂̄(χ∂ψ) = ∂(χ∂̄ψ) − G₀` (uses `∂∂̄ = ∂̄∂`);
Cauchy–Pompeiu gives `T(χ∂ψ) = χ∂̄ψ − K⋆G₀`; `φ = Re(K̃ ⋆ G₀)` with `K̃` smooth, compactly supported,
equal to K on `r/4 < |w| < 4r`; derivative bounds 2/(πr), 4/(πr²), 16/(πr³) times `‖G₀‖₁ ≤ (3/2r)(m+ν)`,
then `3/π ≤ 1`, `6/π ≤ 2`, `24/π ≤ 8`.

## Not done / caveats

Nothing missing, apart from the `hν` deviation above.

## Reusable lemmas

BeurlingL2: `potential`, `contDiff_potential`, `dbar_potential`, `dz_potential`, `continuous_beurling`,
`contDiff_fderiv_apply`, `hasFDerivAt_fderiv_apply`, `cutoffL` family, `bump1`.
Cutoffs: `boxAvg`, `stepFn`, `exists_profile_one/two`, `sqDist`, `norm_fderiv_radial`,
`norm_fderiv_fderiv_radial_le`.
RankTwo: `exists_potential_bounds` (`G` continuous, compactly supported in the annulus 3r/2 ≤ |t−y₀| < 2r,
`‖G‖₁ ≤ N` ⇒ smooth `φ` equal to `Re(K⋆G)` on B_r with the three bounds), `exists_smooth_kernel`, `convK`
and its derivative lemmas, `norm_fderiv_kernel_apply_le`, `norm_fderiv_fderiv_kernel_apply` (exact norms
`‖v‖/(π|w|²)`, `2‖u‖‖v‖/(π|w|³)`), `dz_mul`, `dbar_mul`, `dz_dbar_comm`, `contDiff_dz/dbar`,
`continuous_dz/dbar`, `HasCompactSupport.dz/dbar`, `norm_dz_ofReal_le`, `norm_dbar_ofReal_le`
(`‖∂χ‖, ‖∂̄χ‖ ≤ ‖Dχ‖/2`), `fderiv_cutoff_eq_zero_inner/outer`, `integrableOn_ball_of_continuous_real`.

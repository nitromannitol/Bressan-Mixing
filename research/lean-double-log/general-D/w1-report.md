# Report of worker D-w1: Cauchy–Pompeiu and Lemma 6

Status: **done**. Both files compile (`flock … lake build Bressan.DoubleLog.Cauchy Bressan.DoubleLog.Interp`), no `sorry`,
`admit`, `axiom`, `native_decide`; no warnings from these files; every theorem depends only on
`propext, Classical.choice, Quot.sound`. All statements are exactly as in the task (no change of names or hypotheses).

## Files
- `lean/Bressan/DoubleLog/Cauchy.lean` (589 lines), imports `Bressan.DoubleLog.Basic`.
- `lean/Bressan/DoubleLog/Interp.lean` (305 lines), imports `Bressan.DoubleLog.Cauchy`.
Nothing copied from other projects (own proof, polar coordinates with Mathlib's `polarCoord`).

## Part A, statements proved (`Cauchy.lean`)
```lean
theorem norm_cauchyKernel (x : Plane) : ‖cauchyKernel x‖ = 1 / (Real.pi * ‖x‖)
theorem norm_conjCauchyKernel (x : Plane) : ‖conjCauchyKernel x‖ = 1 / (Real.pi * ‖x‖)
theorem integral_norm_cauchyKernel_ball {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Metric.ball (0 : Plane) R, ‖cauchyKernel x‖ = 2 * R
theorem integrable_cauchyKernel_mul {f : Plane → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (z : Plane) : Integrable (fun ζ => cauchyKernel (z - ζ) * f ζ)
theorem integrable_conjCauchyKernel_mul {f : Plane → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (z : Plane) : Integrable (fun ζ => conjCauchyKernel (z - ζ) * f ζ)
theorem cauchy_pompeiu {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z : Plane) : ∫ ζ, cauchyKernel (z - ζ) * dbar g ζ = g z
theorem cauchy_pompeiu_conj {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z : Plane) : ∫ ζ, conjCauchyKernel (z - ζ) * dz g ζ = g z
```
## Part B, statements proved (`Interp.lean`)
```lean
theorem norm_le_interp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Plane → E}
    {γ : ℝ≥0} (hg : LipschitzWith γ g) (hc : HasCompactSupport g) (x : Plane) :
    ‖g x‖ ≤ 3/2 * (γ : ℝ) ^ (2/3 : ℝ) * (∫ y, ‖g y‖) ^ (1/3 : ℝ)
theorem norm_beurling_le {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) {γ : ℝ}
    (hγ : ∀ x, ‖fderiv ℝ g x‖ ≤ γ) (z : Plane) :
    ‖beurling g z‖ ≤ 10 * γ ^ (2/3 : ℝ) * (∫ x, ‖g x‖) ^ (1/3 : ℝ)
```
Constant: the proof actually gives `(3.5 + 1/π) γ^{2/3} ‖g‖₁^{1/3}`, so `5` of the paper would also be provable with a
sharper estimate of the interior (not needed).

## Route
- Polar coordinates about `z` via `integral_comp_polarCoord_symm` (a measure preserving `ℝ×ℝ → Plane`,
  `prodToPlane`, then a translation). `integral_eq_polar` holds for every `F` (no integrability needed).
- `dbar_eq`: `∂_{z̄} g = ½ e^{iθ}(∂_r g + i ∂_θ g/r)` with `radD`, `angD` defined by `fderiv`
  (so there is no `1/r` singularity in the integrands).
- `integral_polar_weighted`: for a kernel with `r·F = -(1/2π) e^{imθ}(radD + i angD)` the integral is
  `-(1/2π)(∫ e^{imθ} radD + i ∫ e^{imθ} angD)` over the polar rectangle `(0,∞)×(-π,π)`.
  Used with `m = 0` (Cauchy kernel) and `m = 2` (conjugate kernel, i.e. `beurling`).
- `integral_radD` (FTC in `r`), `integral_wt_angD` (integration by parts in `θ`, with `θ ∈ (-π,π)`).
- `cauchy_pompeiu_conj` is the conjugate of `cauchy_pompeiu` applied to `conj ∘ g` (`dbar_conj`).
- Lemma 6(ii) (avoids principal values, as suggested): `norm_beurling_le_aux` gives, for every `R > 0` and sup bound `s`,
  `‖beurling g z‖ ≤ 2γR + s + ‖g‖₁/(πR²)`. The interior `r < R` is bounded directly by `|∂_{z̄}g| ≤ γ`
  (no cancellation needed there, so the `G − g(z)` trick of the task is not used); the exterior uses the radial FTC
  and the angular integration by parts. Then `R = (‖g‖₁/γ)^{1/3}`, (i), and the cases `γ = 0`, `‖g‖₁ = 0`.

## Lemmas other workers may reuse (all in namespace `Bressan.DoubleLog`)
- `integral_eq_polar (F : Plane → E) (z) : ∫ ζ, F ζ = ∫ p in polarCoord.target, p.1 • F (polarPt z p.1 p.2)`, with
  `polarPt z r θ = z + r • dirVec θ`, `dirVec θ = (cos θ, sin θ)`; `polarRect S = Ioi S ×ˢ Ioo (-π) π`.
- `setIntegral_polarRect`, `setIntegral_polarRect_swap` (Fubini on the polar rectangle), `integrableOn_polarRect`
  (continuous, vanishing for large `r` ⇒ integrable), `integral_norm_eq_polar` (`‖g‖₁ = ∫_0^∞ r n(r) dr`).
- `norm_toC`, `toC_dirVec`, `toC_polarPt`, `toC_sub_polarPt`, `cauchyKernel_sub_polarPt`, `conjCauchyKernel_sub_polarPt`.
- `continuous_toC`, `measurable_cauchyKernel`, `measurable_conjCauchyKernel`, `integrableOn_norm_cauchyKernel_ball`,
  `integrable_kernel_mul` (any measurable kernel of modulus `1/(π|x|)`).
- `dbar_conj : dbar (conj ∘ g) x = conj (dz g x)`, `cauchyKernel_eq_conj`.
- `norm_beurling_le_aux` (free radius `R`), `norm_le_interp` for any normed space (also matrices).

## Not done / notes
- Nothing blocked. Part (ii) needs `ContDiff ℝ 1` and compact support, as stated; `hγ` is the operator-norm bound on
  `fderiv ℝ g` for the Euclidean norm on `Plane`.
- Not committed (per rules). `Cauchy.lean` and `Interp.lean` are untracked files in the worktree.

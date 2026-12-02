# Task D-w3c: measurability of the distance to the complement of a moving disk

Worker D-w3, follow-up of D-w3b (same rules as before, `common.md`). New file you own:
`lean/Bressan/DoubleLog/MovingDist.lean`, importing `Bressan.DoubleLog.EnergyGrowth` (and what you need).

General D's assembly of Section 6 (`Band.lean`) applies `FrozenFieldStep`, whose deformation bound `Sh` is measurable
when the distance function is jointly measurable. Prove:
```lean
theorem measurable_infDist_projIcc (Ψ : ℝ → AreaMap) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) {w : Plane → Plane}
    (hw : Continuous w) (hwper : ∀ p k, w (p + lattice k) = w p)
    (hc : ∀ y, ContinuousOn (fun s => Ψ s y) (Icc t₀ t₁))
    (hd : ∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => Ψ s y) (w (Ψ t y)) t)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/8) :
    Measurable (fun q : ℝ × Plane × Plane =>
      Metric.infDist q.2.1 (Ψ (Set.projIcc t₀ t₁ h q.1) '' periodicBall q.2.2 ρ)ᶜ)
```
(`(Ψ (projIcc …) : Plane → Plane)` with the subtype coerced to `ℝ`, as written.)

Two possible routes; choose.
1. **Countable infimum.** `(Ψ t '' periodicBall c ρ)ᶜ = Ψ t '' (periodicBall c ρ)ᶜ` (your `AreaMap.image_compl`), and
   `(periodicBall c ρ)ᶜ` is the closure of the countable set `c + Q`, `Q = {q with rational coordinates, at distance > ρ
   from ℤ²}` (for `ρ < 1/2` the set `{dist(·, ℤ²) ≥ ρ}` is the closure of `{dist(·, ℤ²) > ρ}`). Since `Ψ t` is continuous,
   `infDist z (Ψ t '' closure A) = infDist z (Ψ t '' A)`, so the function is `⨅ q ∈ Q, dist z (Ψ (projIcc t) (c + q))`,
   a countable infimum (`Measurable.iInf`) of functions that are measurable by your `measurable_uncurry_areaMap`.
2. **Continuity.** It is `W`-Lipschitz in `t` (your `exists_lipschitz_frozen`), 1-Lipschitz in `z`, and continuous in
   `c` for fixed `t` (`Ψ t` is uniformly continuous: its displacement is continuous and periodic); hence jointly
   continuous.

Report: `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-double-log/general-D/w3c-report.md`. Then stop.

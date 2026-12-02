# Report of worker D-w3 (task D-w3c): `measurable_infDist_projIcc`

Status: **done, no `sorry`**. `lake build Bressan.DoubleLog.MovingDist` succeeds without warnings of its own.
Axioms: `propext, Classical.choice, Quot.sound`. File: `lean/Bressan/DoubleLog/MovingDist.lean` (about 170 lines;
imports `Bressan.DoubleLog.EnergyGrowth`). Nothing else touched, nothing committed.

## Statement (exactly as in the task)
```lean
theorem measurable_infDist_projIcc (Ψ : ℝ → AreaMap) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) {w : Plane → Plane}
    (hw : Continuous w) (hwper : ∀ p k, w (p + lattice k) = w p)
    (hc : ∀ y, ContinuousOn (fun s => Ψ s y) (Icc t₀ t₁))
    (hd : ∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => Ψ s y) (w (Ψ t y)) t)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/8) :
    Measurable (fun q : ℝ × Plane × Plane =>
      Metric.infDist q.2.1 (Ψ (Set.projIcc t₀ t₁ h q.1) '' periodicBall q.2.2 ρ)ᶜ)
```

## Route
Route 2 (continuity): the function is jointly continuous on `Icc t₀ t₁ × Plane × Plane`, composed with `projIcc`.
It is `W`-Lipschitz in `t` (`abs_infDist_compl_time_le`, from `gapT_le_add` and `exists_lipschitz_frozen`), 1-Lipschitz in
`z`, and continuous in `c` for fixed `t` (`continuousAt_infDist_compl_center`).

## Reusable lemmas
- `AreaMap.uniformContinuity` (an `AreaMap` is uniformly continuous),
- `mem_periodicBall_add_iff` (`y ∈ periodicBall (c + h) ρ ↔ y - h ∈ periodicBall c ρ`),
- `infDist_compl_le_add`, `continuousAt_infDist_compl_center`, `abs_infDist_compl_time_le`.
The statement actually proves continuity of the clamped function, so `Continuous` could be exported if useful.

# Report D-w2b: Step 1 of Section 6 (smoothing, alignment bound) and the grid lemmas

Status: **all four statements proved**, no `sorry`/`admit`/`axiom`/`native_decide`, no warnings.
`#print axioms` of `smoothing_step`, `exists_grid_le`, `sum_lintegral_ball_grid_le`, `energy_id_le`:
`[propext, Classical.choice, Quot.sound]`. Both modules were built with
`flock /tmp/bressan-lean-D-build.lock lake build Bressan.DoubleLog.Smoothing Bressan.DoubleLog.Grid`
(Smoothing about 26 s, Grid about 9 s). I did not edit any existing file, and did not commit.

## Files
- `lean/Bressan/DoubleLog/Smoothing.lean` (about 1500 lines). Imports `Steps`, `Mixing`, `UniformCost`,
  `FlowDivergence` and **`Bressan.DoubleLog.Theorem`** (for `scaleρ_pos`; make sure `Theorem.lean`
  never imports `Smoothing`).
- `lean/Bressan/DoubleLog/Grid.lean` (556 lines; written by a sub-worker under my instructions and checked by me:
  statements identical to the task, compiles without warnings). Its own report:
  `w2b-partB-report.md`.

## Statements proved
```lean
theorem smoothing_step : SmoothingStep        -- Smoothing.lean, exact statement of Steps.lean
theorem exists_grid_le ...                    -- Grid.lean, as in the task
theorem sum_lintegral_ball_grid_le ...        -- Grid.lean, as in the task
theorem energy_id_le ...                      -- Grid.lean, as in the task
```
(Grid: the hypotheses `hper` of `exists_grid_le`, and `hs`, and `1000 ≤ N` beyond `0 < N` of
`sum_lintegral_ball_grid_le`, are not used by the proofs; they are kept as stated.)

## How `smoothing_step` is proved (differences from the paper, all harmless)
- `η₀ = max 0 (min 1 (2-2‖y‖))`, `c_η = ∫ η₀ ∈ [π/4, π]`, `etaS s y = (c_η s²)⁻¹ η₀(y/s)`, as in the task.
- `IsKernel μ r` (continuous, `≥ 0`, `∫ = 1`, vanishes for `‖y‖ ≥ r`); `cv μ f z = ∫ μ y • f (z - y)` for `f`
  with values in any complete normed space. `mu σ J i` is `μ_i` (recursion on `J - i`);
  `isKernel_mu : IsKernel (mu σ J i) (2 * σ i)` needs only `σ (i+1) ≤ σ i / 2`; `sigma Λ i = 160 * scaleρ Λ i`.
- Smoothness of `cv μ f` (`contDiff_cv`) and `fderiv (cv μ f) = cv μ (fderiv f)` (`fderiv_cv`) are proved
  directly by induction on the regularity (Mathlib's `contDiff_convolution_*` need a compactly supported smooth factor,
  which `b` is not).
- Pigeonhole: `calM μ D = ∫₀¹ ∫_cell |D(t) ⋆ μ|`; `calM_cv_le` (monotone), `calM_le_cost`, `exists_small_increment`.
- Alignment (9): `alignment_fixed` proves, for one time, `∫_cell ∫_{B_{σ/2}(y)} |E| ≤ π σ² (l I + (I - Ī)/(2l))`
  for any `l > 0` (`I = ∫|F|`, `Ī = ∫|F ⋆ η_σ|`) by the AM-GM inequality pointwise instead of Cauchy-Schwarz;
  with `l = 1/√J` it gives `(3/2) π σ² M/√J ≤ 10⁶ ρ² M/√J` (`σ² = 25600 ρ²`, `π < 3.15`). `offPart_sq_le` is the
  matrix inequality. The Frobenius norm/inner product are those of `PiLp 2 (fun _ : Fin 2 => Plane)` via `frobMap`.
- Bounds on `F = G ⋆ η_{σ'}`: `gradientSize_cv_etaS_le` (constant 10/s²) and `norm_fderiv_cv_etaS_le`
  (constant 10/s³ on `B_{2s}`; uses `HasFDerivAt.le_of_lip'` and `‖L‖ ≤ gradientSize L`).
- `U t y = unitDir U₀ (cv η_σ (cv μ_{j+1} (D t)) y)`; `U₀` = the matrix `x ↦ x₁ e₀` (traceless, norm one).
- `G t = cv μ_{j+2} (D t)` if `j+1 < J`, else `D t`; `F = G ⋆ η_{σ_{j+1}}` by `cv_cv` (associativity, from
  `MeasureTheory.convolution_assoc`).

## Reusable lemmas (namespace `Bressan.DoubleLog`)
`etaS` and its bounds; `IsKernel`, `cv`, `continuous_cv_param` (joint continuity of a parametric convolution),
`cv_periodic`, `cv_cv`, `map_cv`, `norm_cv_le`, `lintegral_cell_cv_le`, `integral_cell_cv_eq`,
`lintegral_cell_sub` (translation invariance of the cell lintegral of a periodic function),
`continuous_cellIntegral` (continuity in a parameter of `∫_cell`), `frobMap`, `gradientSize_eq_norm`, `frobInner_eq`,
`norm_le_gradientSize` (`‖L‖ ≤ gradientSize L`, constant 1), `gradientSize_smul'`, `gradientSize_sub_le`,
`traceCLM`, `continuous_fderiv_velocity`, `fderiv_velocity_periodic`, `integrableOn_ball_of_continuous`,
`sigma_succ_le_delta : sigma Λ (i+1) ≤ scaleδ Λ i / 100`.

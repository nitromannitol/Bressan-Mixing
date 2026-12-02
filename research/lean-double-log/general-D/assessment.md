# Assessment: formalizing *A double logarithmic lower bound for the cost of mixing*

General D, 2026-12-01. The statement is in `lean/Bressan/DoubleLogStatement.lean` (commit 8832d11, approved).
Paper numbering below: Theorem 1, Corollary 2, Proposition 3 (energy on one range of scales), Lemma 4
(mixing lemma), Lemmas 5 and 6 (the operator T), Lemma 7 (rank-two estimate), Proposition 8 (local
decomposition), Lemma 9 (shear slices), and the Poincaré inequality (2).

## 0. The main finding: which constants matter

Lean must prove Theorem 1 with the constants `2.6·10¹⁰` and `10⁻¹⁵`. I traced every constant of the
paper to the final comparison in Step 2 of the proof of Theorem 1. They fall into two classes.

- **Main-term constants**, which must be proved essentially as in the paper. The energy at time one
  is at least `(1/260) log Λ = 8.077·10⁶ M` (Lemma 4), and the paper bounds it by
  `2 + (1/50 + 1393·5300) M = 2 + 7.38·10⁶ M` plus errors. Since `Λ = e^{aM}` with `12a < 2.6·10¹⁰`,
  the margin is about 13% in total. The constants in this chain are: `1/260` of Lemma 4; `11` of
  Lemma 9; `126` and `2600` of Proposition 8; the overlap counts `5300` and `5400`; `1/50` of the
  first smoothing. The `126` is `1 + 125`, and the `125` comes from second derivatives of the
  bounded part, so it depends on the Poincaré constant `2 d_B` in (2), on the bounds `40` and `1600`
  of the cutoff, on the kernel bounds at distance `r/8`, and on the derivative bounds `1, 2, 8` of
  Lemma 7(i). A Poincaré constant 10% worse than `2 d_B` would already break the theorem.
- **Error-term constants**, which are free. Every other constant (`63`, `145`, `365`, `14600`,
  `890600`, `5`, `1400`, `8.5·10⁶`, `10¹⁵`, `2·10¹⁰`, and the `(2·10¹⁶)⁶` in `J`) multiplies a term
  of the form `Λᵃ M / Jᵇ` with `a/b ≤ 12`. The paper takes `J ≈ (2·10¹⁶)⁶ Λ¹²`. Since
  `log log (1/ε) ≈ log J`, and `12 · 2.1·10⁹ = 2.52·10¹⁰` leaves a margin of `8·10⁸ M` against
  `2.6·10¹⁰ M`, the constant in front of `Λ¹²` in `J` may be as large as `e^{10⁸}`. So every
  error-term constant may be replaced by any explicit number below, say, `10⁴⁰`.

This freedom changes what must be formalized: the parts of the paper that exist only to make the error
terms small with good constants can be proved by a cruder route, as long as the powers of `Λ` and `J`
stay in the ratio `a/b < 12.3`.

## 1. The ingredients, section by section

The torus is represented, as in `Bressan.Statement`, by `ℤ²`-periodic objects on
`Bressan.Plane = EuclideanSpace ℝ (Fin 2)`; areas on the torus are areas of the part in `unitCell`.
Disks of radius at most `1/4` are planar disks. The distance from a point to a periodic closed set in
the plane is the torus distance. I keep this picture throughout, so no torus quotient is needed.

### Notation and the Poincaré inequality (2)
- Mathlib: `MeasureTheory.Measure.integral_comp_smul` and `Measure.addHaar_smul` (homotheties),
  `MeasureTheory.integral_prod`/`lintegral_prod` (Fubini–Tonelli), `intervalIntegral.integral_eq_sub_of_hasDerivAt`
  (FTC along segments), `MeasureTheory.integral_fun_norm_addHaar` (radial integrals),
  `Real.integral_comp_polarCoord_symm`. Convexity of balls: `convex_ball`.
- `lean/Bressan/`: nothing (no Poincaré inequality, no polar coordinates).
- To build: `∫_B |q| ≤ 2 d_B ∫_B |∇q|` for mean-zero `q` on a disk, and `sup_B |q| ≤ d_B sup_B |∇q|`.
  Route (shorter than Gilbarg–Trudinger's potential estimate, same constant `2 d_B`): write
  `|q(x)| ≤ |B|⁻¹ ∫_B |q(x)−q(y)| dy ≤ |B|⁻¹ ∫_B ∫_0^1 |∇q(x+s(y−x))| |y−x| ds dy`, split at
  `s = 1/2`, use the symmetry `x ↔ y`, and for `s ≤ 1/2` change variables `x ↦ (1−s)x+sy`, of
  Jacobian `(1−s)²`, so that `∫_0^{1/2} (1−s)^{-2} ds = 1` gives exactly `2 d_B`. This is the proof of
  Lemma 4 of an earlier version of the paper (the referee report checks it).

### The energy of moving disks, Lemma 4, and the proof of Theorem 1 from Proposition 3
- Mathlib: `Metric.infDist` and its Lipschitz property (`Metric.lipschitz_infDist_pt`),
  `MeasureTheory.Measure.addHaar_ball`, `Real.log` inequalities, `Nat.ceil`, `norm_num` for the
  numerics.
- `lean/Bressan/`: the fields of `IncompressibleFlow`; `Speed.Rescale.cell_invariant` (an equivariant
  measure-preserving map keeps the cell area of a periodic set); `TorusArea.cell_volume`;
  `Repair.lift_disk_measure` and `Chord.plane_ball_area` (disk areas);
  `PlaneODEVariation.flow_injective`, `PlaneODE.flow_area` (Liouville); `Repair.mixed_congr_ae`.
  Time reparametrization of a flow: `Speed.time_change` (template for Corollary 2).
- To build: the energy (an `ℝ≥0∞`-valued lower integral, to avoid integrability side conditions);
  Lemma 4 (disk averaging, a maximal disjoint family of disks of radius `δ`, which is finite because
  each has area `πδ²`, and the doubled disks cover); the arithmetic of Step 2; Step 3 (a uniform lower
  bound on the cost); Corollary 2 by rescaling time.
- **Change of route (no reduction to mean zero).** Step 1 translates the flow so that the velocity has
  mean zero. In Lean this would require building a new smooth flow with a time-dependent translation.
  It is used only to write the smoothed velocity as `∇^⊥ψ₀` in Section 6, and in Step 3. In Section 6
  I subtract the constant mean inside the frozen field `w_k` (the formulas for `w_k(z) − w_k(p)` do
  not change), and the stream function is needed only locally. In Step 3 I bound
  `|X₁(z) − a − z|` directly, with `a = ∫₀¹ v̄`, by the integral of `|b(t,X_t z) − v̄(t)|`.
- **Change of route in Step 3.** Instead of the Acosta–Durán inequality on the square (constant `1`
  for `‖b‖₁ ≤ ‖Db‖₁`) I use the elementary torus inequality `‖f − f̄‖_{L¹(𝕋²)} ≤ ‖∂₁f‖₁ + ‖∂₂f‖₁ ≤ √2 ‖Df‖₁`
  (path horizontal then vertical, the argument of Lemma 3 of the paper `explicit`). It gives
  `cost ≥ π²/(2¹⁷√2) = 5.3·10⁻⁵`, which is more than the `2.6·10⁻⁵` Step 4 needs.

### The conjugate Beurling transform, Lemmas 5 and 6
- Mathlib: `Complex` analysis on `ℂ`, `Complex.polarCoord` and `Real.polarCoord` with
  `integral_comp_polarCoord_symm`; `MeasureTheory.convolution` and
  `HasCompactSupport.hasFDerivAt_convolution_right` (derivatives of convolutions with a locally
  integrable kernel); `hasFDerivAt_integral_of_dominated_of_fderiv_le` (differentiation under the
  integral); Plancherel on `L²` (`MeasureTheory.Lp.fourierTransformₗᵢ`, `norm_fourier_eq`) exists, but
  the Fourier transform of the kernel `1/(πz̄)` does not.
- `lean/Bressan/`: nothing (no Cauchy kernel, Fourier transform, singular integral or maximal
  function; only a one-dimensional weak (1,1) bound for a one-sided maximal function).
- External: the Carleson project has a Calderón–Zygmund decomposition and a weak (1,1) theorem for
  Calderón–Zygmund operators in doubling metric measure spaces, with constants like `2^{a³}`; a survey
  agent is still reading it and Scott Armstrong's repositories (results to be added here).
- **Change of route: no Calderón–Zygmund decomposition, no weak type (1,1), no duality bound.** They
  are used only for Lemma 7(iii), the `L¹` bound `∫_{B_{1/2}} |f − φ| ≤ 145 ν (1 + log⁺(m/ν))`,
  which enters only an error term. Lemma 7(ii) gives `f − φ = Re T(χE₂) − Re E₁`. Where the paper
  applies Proposition 8, the data `E₂` are bounded in `L∞` by `α₀ ≤ m̃/σ_{j+1}²`. Then
  `∫_{B_{r/2}} |T(χE₂)| ≤ |B_{r/2}|^{1/2} ‖χE₂‖₂ ≤ C r (ν α₀)^{1/2}`, by the `L²` isometry of `T`
  alone. In Section 6 this makes the error `(1/δ)‖b₁ − w_k‖₁` at most
  `C Λ Σ ν_ℓ + C Λ² Σ (ν_ℓ m̃_ℓ)^{1/2}`, whose time integral is at most `C Λ² M J^{-1/4}` by
  Cauchy–Schwarz (instead of Jensen with `Θ`). Since `2/(1/4) = 8 < 12`, the choice `J ≈ Λ¹²`
  still kills it. This removes Lemma 5 entirely except for the `L²` isometry, and removes `log⁺`
  and the Jensen step.
- What remains to build:
  1. **Cauchy–Pompeiu**: `K̄ * ∂̄g = g` and `K * ∂g = g` for `g` of class `C¹` with compact support,
     with `K̄(z) = 1/(πz)`. Proof in polar coordinates about `z`: `∂̄ = (e^{iθ}/2)(∂_r + (i/r)∂_θ)`,
     the `θ`-derivative integrates to zero, and `∫_0^∞ ∂_r g = −g(z)`.
  2. **`T`**: `Tg = K * ∂̄g`, the `L²` isometry `‖Tg‖₂ = ‖g‖₂` for `g ∈ C_c^∞`. Route: `u = K*g` is
     smooth, `∂u = g`, `∂̄u = Tg`, and `|∂u|² − |∂̄u|² = det Du = ∂₁(u₁∂₂u₂) − ∂₂(u₁∂₁u₂)` integrates to
     zero over large squares because `u` and `∇u` decay like `1/|z|`.
  3. **Lemma 6**: (i) `‖g‖∞ ≤ 1.37 γ^{2/3} ‖g‖₁^{1/3}` (elementary); (ii) `‖Tg‖∞ ≤ C ‖∇g‖∞^{2/3} ‖g‖₁^{1/3}`
     for some explicit `C`, from the polar form `Tg(z) = −(1/2π) ∫∫ e^{2iθ}(∂_r g + (2/r)(g − g(z))) dr dθ`
     split at a radius `R`. This bound enters the gluing term `Λ² M J^{-1/6}`, at the ratio `12` of
     the paper, so it is needed, but its constant is free.
  4. Kernel bounds `|∂^α K̄(w)| ≤ c_α/(π|w|^{1+|α|})` and derivatives of `K̄ * ψ` away from the
     support of `ψ` (main-term constants, elementary).

### The rank-two estimate (Lemma 7) and Proposition 8
- Mathlib: `ContDiff` calculus; `LinearMap.trace`; intermediate value theorem on the circle
  (`intermediate_value_univ` on a path); `LinearIsometryEquiv.measurePreserving` (rotations).
- `lean/Bressan/`: `Separation.Localize.streamFunction` (radial stream function of a divergence-free
  field, `streamFunction_hasFDerivAt`), which I will adapt to fields that are divergence-free only on a
  star-shaped set.
- To build: Lemma 7(i)–(ii) as in the paper (with `m + ν ≤ 2m`), stated directly at radius `r` and
  centre `y₀` (no dilation of `T`); Proposition 8 as in the paper (frame, Steps 1–4), with (iii)
  replaced by `∫ |v_err| ≤ C r (ν + r (ν α₀)^{1/2})` and the paper's sup bound (with a free constant).
  I state the conclusion on the disk `B_{r/8}(y₀)` instead of the rotated square `Q ⊇ B_{r/8}(y₀)`,
  since Section 6 uses only `B_{5ρ}(y_ℓ) ⊂ Q_ℓ`; and I reduce to `y₀ = 0` and `U` with zero diagonal by
  rotating the field.

### Section 6: the proof of Proposition 3
- Mathlib: `MeasureTheory.convolution` (`integral_convolution`, `convolution_mono_right_of_nonneg`),
  Young's inequality is not in Mathlib in the periodic form needed (Fubini gives it);
  `LipschitzWith.ae_differentiableAt` (Rademacher); `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`
  and `LipschitzOnWith.absolutelyContinuousOnInterval` (FTC for Lipschitz functions of time);
  `measurable_fderiv`, `measurableSet_of_differentiableAt` (to make the closest point
  `p = z − r ∇r(z)` Borel); `inner_mul_le_norm_mul_norm`, Hölder (`integral_mul_le_Lp_mul_Lq`).
- `lean/Bressan/`: flows of smooth bounded Lipschitz fields on `[0,1]`: `Separation.flow_exists`,
  `curve_unique`, `flow_continuous`, `flow_injective`, `flow_area` / `flow_volume_image` (Liouville),
  `boundedLipschitz_of_periodic`, `displacement_le`; `Periodization.preserving_of_det`;
  `Concatenation.density` (continuity of `t ↦ ‖D_x b(t)‖_{L¹}`); `Speed.gradientSize_add_le`.
  Missing: surjectivity of flow maps (extractable from `Separation.reversal`), equivariance of the
  flow of a periodic field, periodic convolution, partitions of unity.
  `lean/Superexponential/` has mollification lemmas (`mollifySmooth`, `mollifyCost`) that may be
  copied with attribution (not imported).
- To build, following the paper literally except as noted:
  - Step 1: the mollifiers `η` and `μ_i`, `𝓜_i` nondecreasing and bounded by the cost, pigeonhole,
    `‖b − b₁‖₁ ≤ (δ/50) ‖Db‖₁`.
  - Step 2: the alignment bound (9) (Cauchy–Schwarz), the grid and its average, the overlap counts
    `5300`, `5400` (disjoint squares in a disk), the bounds (12) on `F` and `∇F`, the choice of `K`
    and `s_k`, Proposition 8 at each grid point, local stream functions, the partition of unity
    `θ_ℓ` (any smooth one with `0 ≤ θ_ℓ ≤ 1`, support in `B_{3ρ}(y_ℓ)`, `Σθ_ℓ = 1`; its derivative
    bounds are error-term constants), the field `w_k = b₁(s_k) − Σ_ℓ ∇^⊥(θ_ℓ q_ℓ)`, and its flow `Y_t`
    on each `I_k`, concatenated.
  - Step 3: the derivative bound (19) at points of differentiability of the Lipschitz function
    `t ↦ log(ρ/max(δ, r_t))`, integrated by the FTC for Lipschitz functions; Rademacher for the
    distance to the complement of `Ω_t(c)`; the three contributions (Lemma 9 for the shears, constant
    `11`; the bounded parts, `6.5 m_ℓ`; the gluing terms).
  - Step 4: Cauchy–Schwarz and Hölder in `(t, ℓ)`.
- Lemma 9 (slices), constant `4 + 4√3 < 11`: Fubini along lines in direction `n`, translation
  invariance, the 1-Lipschitz distance function. Must be proved with this constant.

## 2. Simplifications, summarized

1. Error-term constants are free (Section 0); main-term constants follow the paper.
2. No Calderón–Zygmund decomposition, no weak (1,1), no duality bound, no `log⁺`, no Jensen: the
   `L²` isometry of `T` plus the `L∞` bound of the data give an error `Λ² M J^{-1/4}`.
   Consequently Proposition 3 is proved in the form
   `E ≤ 2 + 8·10⁶ M + C_err Λ² M J^{-1/6}` with an explicit `C_err` (say `10⁴⁰`), and Theorem 1 takes
   `Λ = e^{2.1·10⁹ M}` and `J = ⌈(20 C_err)⁶ Λ¹²⌉`. The double logarithm then gives
   `log log(1/ε) < 2.52·10¹⁰ M + O(log C_err) + log(2.2·10⁹ M) < 2.6·10¹⁰ M`. The external statement
   is unchanged.
3. No reduction to mean zero; no global stream function on the torus.
4. Poincaré on disks by homotheties (constant `2d_B` exactly); the torus inequality with `√2` in
   place of Acosta–Durán.
5. Cauchy–Pompeiu in polar coordinates instead of Stein's Fourier identities; `T` defined as
   `K * ∂̄g`; the `L²` isometry by integrating a null Lagrangian; every lemma stated at every radius,
   so no dilation of `T` is needed.
6. Proposition 8 stated on `B_{r/8}(y₀)`, after a rotation to the frame where `U` has zero diagonal.
7. The torus as periodic objects in the plane, as in `Bressan.Statement`.

Everything else follows the paper literally: Lemma 4, Lemma 9, Proposition 8 Steps 1–4 (main-term
constants), Section 6 Steps 1–4.

## 3. Plan and estimate

Files in `lean/Bressan/DoubleLog/`, namespace `Bressan.DoubleLog`, imported from `lean/Bressan.lean`.

| # | Milestone (Lean statement) | File | Who |
|---|---|---|---|
| M0 | Definitions: `energy ρ δ X Φ`, `AreaMap` (equivariant measure-preserving homeomorphism), scales `N j`, `ρ j`, `δ j`; the propositions `MixingLemma` and `BandEstimate` (Proposition 3 with `C_err`) | `Defs.lean` | D |
| M1 | `doubleLogBound_of : MixingLemma → BandEstimate → UniformCost → DoubleLogBound` (Step 2 and Step 4 arithmetic) and `scaleBound_of : DoubleLogBound → ScaleBound` (Corollary 2) | `Theorem.lean`, `Corollary.lean` | D |
| M2 | Poincaré on a disk, `∫_B |q| ≤ 2 d_B ∫_B ‖∇q‖`, and the sup version | `Poincare.lean` | W2 |
| M3 | Torus Poincaré (`√2`) and `UniformCost`: mixing at `ε < 1/16` forces `cost X ≥ 2.6·10⁻⁵` | `UniformCost.lean` | W2 |
| M4 | Cauchy–Pompeiu on `Plane` with complex values; kernel derivative bounds | `Cauchy.lean` | W1 |
| M5 | Lemma 6(i) and the pointwise bound on `T` | `Interp.lean` | W1 |
| M6 | `L²` isometry of `T` | `BeurlingL2.lean` | W1 |
| M7 | Lemma 9 (slices), constant `11` | `Slice.lean` | W3 |
| M8 | `mixingLemma : MixingLemma` (Lemma 4) | `Mixing.lean` | W3 |
| M9 | Lemma 7(i)–(ii) at radius `r` | `RankTwo.lean` | W1/D |
| M10 | Proposition 8 (frame, `V₂` representation, bounded part, shear, remainder) | `Decomp*.lean` | D + W1 |
| M11 | Periodic convolution, mollifiers `η`, `μ_i`, Step 1 of Section 6, alignment (9), overlap counts | `Smoothing.lean`, `Alignment.lean`, `Grid.lean` | W2 |
| M12 | Flows of the frozen field: surjectivity, equivariance, concatenation over `I_k`, Lipschitz in time | `Frozen.lean` | W3 |
| M13 | Step 2 assembly: `w_k`, local stream functions, partition of unity, bounds (16)–(17) | `Approx.lean` | D + W2 |
| M14 | Step 3: derivative bound (19), Rademacher, closest points, the three contributions | `EnergyGrowth*.lean` | D + W3 |
| M15 | Step 4 and `bandEstimate : BandEstimate`; then `doubleLogBound`, `scaleBound` | `Band.lean` | D |
| M16 | Comparator challenge, axiom script, README | — | D |

Order: M0–M1 first (by me, now), so that the top of the proof is fixed and checked; in parallel the
leaves M2–M8, which are independent; then M9–M12; then the three assemblies M13–M15.

**Estimate.** About 20,000 lines of Lean (for comparison, `lean/Superexponential/` has 27,000). By
part: infrastructure on periodic integrals and convolution 1,500; Poincaré inequalities and the
uniform cost bound 1,500; Cauchy–Pompeiu, `T`, its `L²` isometry and Lemma 6, 3,500; Lemma 7 and
Proposition 8, 4,000; Lemma 9 and Lemma 4, 2,000; flows of the frozen field 1,500; Section 6 Steps
1–4, 5,000; Theorem 1 and Corollary 2, 1,000. At 150–250 lines of hard analysis per agent-hour, this
is **80–150 agent-hours**, or 25–50 hours of wall time with three workers and me. The largest risks
are Step 3 of Section 6 (measurability and the a.e. derivative argument) and Proposition 8 (main-term
constants through several layers of estimates). If a main-term constant cannot be reached in Lean by
the paper's route, the fallback is to rebalance within the 13% margin (for example take `a` up to
`2.16·10⁹` in `Λ = e^{aM}`), never to change the statement.

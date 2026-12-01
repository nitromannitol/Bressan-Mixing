# General C: how much of Ambrosio (2004) Lean can have, and the plan

Written 2026-12-01, for the authors. "Agent-day" means a day of work of one agent of the kind used
here, with review; the estimates are honest but rough (factor 2 either way).

The paper's proof of Theorem 1.2 (Appendix A) uses three theorems of Ambrosio (2004):

* **Theorem 6.2 (existence)**: a bounded field `b` with `b_t ∈ BV_loc` and `div b_t ∈ L¹` has a
  regular Lagrangian flow (Definition 6.1: almost every trajectory solves the ODE, and the flow
  compresses volume by at most a constant).
* **Theorem 6.4 (uniqueness)**: two regular Lagrangian flows of such a field agree almost everywhere.
* **Theorem 6.6 (stability)**: the classical flows of smooth fields `b_h → b` in `L¹_loc`, bounded
  uniformly and compressing volume uniformly, converge to the regular Lagrangian flow of `b` in
  `L¹_loc`, uniformly in time.

The paper applies them to `b(t, x) = Σ_k χ_k(t) v_k(x)`, where `v_k` is the explicit field of
Lemma A.1 for the `k`-th move and the `χ_k` are smooth bumps with disjoint supports, and to its
spatial mollifications `b_δ`.

## 1. The full theorems

What Theorems 6.2, 6.4 and 6.6 rest on, in the order of Ambrosio's paper, with what Mathlib (the
version pinned in `lean/lake-manifest.json`) has and lacks.

| Ingredient (Ambrosio) | In Mathlib | Missing |
|---|---|---|
| **BV functions of several variables**: the distributional derivative `Dv` is a matrix-valued Radon measure; its decomposition `D^a v + D^j v + D^c v`; approximation by smooth functions; difference quotients of BV functions (Thm 2.4) | Only one-variable BV (`BoundedVariationOn`, `eVariationOn`). Test functions (`TestFunction`, 2025). Riesz–Markov–Kakutani (`RealRMK.rieszMeasure`), vector and signed measures (`VectorMeasure`, `SignedMeasure`), Lebesgue decomposition and Radon–Nikodym (`Measure.haveLebesgueDecomposition`, `Measure.rnDeriv`, `Measure.singularPart`), differentiation of measures (`VitaliFamily.ae_tendsto_rnDeriv`, `Besicovitch.ae_tendsto_rnDeriv`) | `BV(ℝ^d)` itself, the total variation measure `|Dv|`, its polar decomposition, the strict approximation theorem, Thm 2.4. General B is writing the *definition* of `|Dv|(𝕋²)` (as a supremum over test fields); that is the easy part. |
| **Alberti's rank-one theorem** (Thm 2.3): `D^s v = η ⊗ ξ |D^s v|` | Nothing | Everything. Even the "elementary" proof (Massaccesi–Vittone 2019) needs the coarea formula for BV, sets of finite perimeter and De Giorgi's structure theorem (reduced boundary, blow-ups). None of these is in Mathlib (no coarea formula, no perimeter). This is the single largest item. |
| **Commutator estimate** (Thm 3.2) and **anisotropic kernels** (Lemma 3.3) | Convolution and approximate identities (`MeasureTheory.convolution`, `ContDiffBump.normed`, `HasCompactSupport.contDiff_convolution_left`, `ContDiffBump.convolution_tendsto_right`, `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`) | The estimate itself (elementary given BV and the rank-one theorem, but technical: Lemma 3.3 is a small variational problem on kernels). |
| **Renormalization** (Thm 3.5) and **comparison principle / uniqueness of bounded solutions of the continuity equation** (Thm 4.1) | Grönwall (`norm_le_gronwallBound_of_norm_deriv_right_le`), FTC for absolutely continuous functions (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`), Lebesgue differentiation on the line (`LocallyIntegrable.ae_hasDerivAt_integral`) | Distributional solutions of transport equations, the Grönwall argument in the distributional sense. Moderate once the above exist. |
| **Lagrangian ↔ Eulerian** (Sec. 5): measure-valued maps into `P(C([0,T];ℝ^d))`, Thm 5.1 (a family of path measures with orthogonal time marginals is Dirac), Thm 5.3 (Lagrangian ⇒ Eulerian), Thm 5.4 (no splitting) | Probability measures and kernels (`ProbabilityMeasure`, `ProbabilityTheory.Kernel`), disintegration (`Measure.condKernel`), Lebesgue density points (`Besicovitch.ae_tendsto_measure_inter_div`), Polish spaces of continuous paths | The theorems themselves (about 8–12 agent-days given Sec. 4). |
| **Young measures** (Thm 6.5) | Prokhorov (`isCompact_closure_of_isTightMeasureSet`, `isCompact_setOf_finiteMeasure_le_of_compactSpace`), Banach–Alaoglu (`WeakDual.isCompact_polar`), disintegration (`Measure.condKernel`) | The fundamental theorem; best derived from Prokhorov on `A × C([0,T];ℝ^d)` plus disintegration (4–8 agent-days). |
| **Smooth approximations** (Remark 6.3, Thm 6.6): flows of the smooth fields `b_h`, their Jacobians, `L¹` convergence | Picard–Lindelöf (`IsPicardLindelof`, `IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith`), uniqueness (`ODE_solution_unique_of_mem_Icc`), change of variables (`lintegral_image_eq_lintegral_abs_det_fderiv_mul`), convergence in measure (`MeasureTheory.TendstoInMeasure`) | **Smooth dependence of the flow on the initial point** (only Lipschitz dependence is in Mathlib), and Liouville's formula `∂_t det DΦ = div b · det DΦ`. The old library `lean/Bressan/` has differentiability of the flow and `det DΦ = 1` for divergence-free fields on the plane (`PlaneODEVariation.flow_hasFDerivAt`, `flow_volume_image`), but not `C^∞` dependence. |

**Estimate for the full theorems, from Mathlib alone** (any dimension, `b ∈ L^∞`,
`b_t ∈ BV_loc`, `div b_t ∈ L¹`): BV calculus 15–25 agent-days, Alberti's rank-one theorem with
coarea and perimeters 20–40, commutator/renormalization/comparison 8–12, Section 5 8–12, Young
measures 4–8, Section 6 and smooth approximation 5–8: about 60–100 agent-days, dominated by
Alberti's theorem.

### Revision (2026-12-01, 14:23): Alberti's theorem exists in Lean

Scott Armstrong's public repository `scottnarmstrong/A-free-measures` (commit `353dcb6`, read from a
shallow clone of the sources only) formalizes De Philippis–Rindler (Annals 2016), including
Alberti's rank-one theorem, `AFree.polar_lebesgueSingularPart_eq_tensor`
(`AFreeStatements/Alberti.lean`), for `u ∈ BV(Ω; ℝ^ℓ)` on an open `Ω ⊆ ℝ^d`, with the
definitions `IsBVGradientOn` (the distributional gradient is a finite `ℝ^{ℓ×d}`-valued
`VectorMeasure`), `euclideanVariation`, `polar` and `lebesgueSingularPart` in `AFree/Defs.lean`,
and no `sorry`. It is on Lean `v4.35.0-rc2` with the module system and Mathlib `v4.35.0-rc2`, and
depends on `scottnarmstrong/EllipticRegularityLean` (pinned at `1e29da0`).

*Size of what Alberti's theorem needs.* Its import closure is 27 files (5 700 lines) of
`A-free-measures` and 141 files (20 300 lines) of `EllipticRegularityLean` (the coordinate model of
`ℝ^d`, Newtonian potentials and the weak type (1,1) estimate for the gradient of the Newtonian
potential, which De Philippis–Rindler's proof uses): about 26 000 lines. Our Mathlib (`81a5d25`,
July 2026) already has the measure-theoretic API these files use (`preVariation`,
`VectorMeasure.Variation`, the integral against a vector measure `∫ᵛ`, the Lebesgue decomposition
of vector measures), so a backport is plausible; the work is the module-system syntax (mechanical)
and some months of Mathlib API drift (compile-fixing).

*What it removes from the estimate.* The rank-one theorem (20–40 agent-days) and most of the BV
calculus (the derivative as a vector measure, its total variation, polar and singular part; say
10 of the 15–25). What is still missing for Ambrosio's theorems:

| Still missing | Estimate |
|---|---|
| Bridge from the torus to `IsBVGradientOn`: General B's `totalVariation` (a supremum over test fields) `< ∞` gives a vector measure `Du` for the periodic lift (Riesz representation, componentwise) | 3–5 |
| Difference quotients of BV functions (Thm 2.4), needed by the commutator estimate | 3–5 |
| Commutator estimate (Thm 3.2), anisotropic kernels (Lemma 3.3), renormalization (Thm 3.5) | 10–15 |
| Uniqueness of bounded solutions of the continuity equation (Thm 4.1, simpler for divergence-free fields) | 3–4 |
| Section 5 (Lagrangian ⇒ Eulerian, no splitting) and Young measures (Thm 6.5), stability (Thm 6.6). For divergence-free fields a DiPerna–Lions route avoids most of Section 5 and the Young measures: uniqueness of regular Lagrangian flows follows from Eulerian uniqueness by pushing forward `g dx`, and stability from weak compactness of the transported functions plus conservation of their `L²` norms | 8–15 |
| Backport of the Alberti closure to `v4.32.0` (below) | 4–8 |

**Revised estimate for the general theorems for bounded divergence-free BV fields on the torus:
about 30–50 agent-days**, against 60–100 from Mathlib alone. It does **not** make the general
route cheaper than the special case (10–15 agent-days, of which the plumbing, about half, is
needed by both routes): the special case needs neither Alberti's theorem nor the commutator
estimate, because for the two explicit fields uniqueness and stability have direct proofs.

### Decision on `A-free-measures` (requested by the authors)

**Neither a Lake dependency nor a copy now; option (2), copy with attribution and refactor, if and
when the general theorems are pursued.** Reasons:

1. *Appendix A does not need Alberti's theorem.* It needs Theorems 6.2, 6.4 and 6.6 only for the
   fields of Lemma A.1 (and their mollifications), and the special-case route proves exactly that
   (section 2), with no rank-one theorem and no commutator estimate. "Prove exactly what Appendix A
   needs and nothing more" excludes importing 26 000 lines whose only role would be a route we do not
   take.
2. *A dependency (option 1) is not possible now.* It would move the whole `lean/` package (the old
   `Bressan` library and the new one) to Lean `v4.35.0-rc2` and Mathlib `v4.35.0-rc2`, but
   `lean/.lake/packages` is shared with Generals A and B, who are building on it right now, and a
   second Mathlib does not fit in the 6 GB free.
3. *If the general theorems are wanted later, copying is the cheaper option.* Copy the closure of
   `AFree.Proofs.AlbertiProof` (pruned to what the rank-one theorem uses) into
   `lean/Superexponential/External/AFree/` with a header in each file naming the source repository,
   commit and file, a line in `lean/README.md`, the module-system syntax removed, and the API drift
   fixed: about 4–8 agent-days, mostly compile-fixing, plus the 25–40 agent-days of Ambrosio's
   argument above it.

## 2. What the paper needs

The paper's `b` is very special: on each of finitely many time intervals it is a smooth function
of time with integral one times one explicit field `v` of Lemma A.1 (General B defines them as
`shiftField` and `turnField` in `AppendixFields.lean`). Because the time profiles have disjoint
supports, the flow of `b_δ = b *ₓ ρ_δ` at time one is the composition of the time-one maps of the
autonomous mollified fields `v_k * ρ_δ`, and the regular Lagrangian flow of `b` at time one is
`ψ_N ∘ ⋯ ∘ ψ_1`. So the smallest statement is, for each valid move `m` with field `v_m`:

* **(6.4 for `v_m`) Uniqueness.** Every regular Lagrangian flow `X` of `v_m` (General B's
  `IsRegularLagrangianFlow`) satisfies `X_1 = m.map` almost everywhere.
* **(6.6 for `v_m`) Stability.** For every `η > 0` there is `δ₀ > 0` such that for `δ < δ₀` the
  time-one map of the flow of `v_m * ρ_δ` is within `η` of `m.map` outside a set of area `< η`.
* Existence (6.2) for `v_m` is General B's `ShiftFieldFlow` / `TurnFieldFlow`.

together with plumbing that has nothing to do with Ambrosio: mollified periodic fields are smooth,
periodic, divergence-free, with `∫_{cell} |D(v * ρ_δ)| ≤ |Dv|(𝕋²)`; flows of smooth periodic
divergence-free fields are smooth and preserve area; flows run one after another in time; convergence
in measure survives composition with measure-preserving maps; and the chord estimate with an error
term `|Φ(A) △ A_h|`.

**A direct proof for this class is much shorter than the general theory.** One correction to the
brief: the turn field `∇^⊥ G`, `G = min(‖x‖_∞, ℓ/2)²`, is *not* Lipschitz inside the square. It is
`(0, 2x₁)` on the left and right triangles and `(-2x₂, 0)` on the top and bottom ones, so it also
jumps across the two **diagonals** (a tangential jump of size `2√2|a|` at `(a, a)`; this is where
`2ℓ²` of the `8ℓ²` comes from). Every trajectory crosses a diagonal, so "Lipschitz away from the jump
set, and few points come near it" works for the shift and for the boundary of the square, but not
for the diagonals. What does work is a phase–action argument:

* **Shift.** `v * ρ_δ = (0, s g_δ(x₁))` depends on `x₁` only, so its flow is explicit,
  `x + t (0, s g_δ(x₁))`, and its time-one map equals the shift outside two strips of width `2δ`. No
  ODE theory at all. Uniqueness is also immediate: along any solution `x₁` is constant, so the
  velocity is constant. About 1–2 agent-days with the plumbing it needs.
* **Turn.** Let `R = ‖x‖_∞` (the action; `R²` is conserved by the exact flow) and `Θ` the
  normalized arc length along the square `{‖y‖_∞ = R}` (the angle; `Θ = x₂/(8x₁)` on the right
  triangle and its rotations). Two facts make everything work: `∇Θ · v = 1/4` on every triangle, and
  **`Θ` is `C^{1,1}` across the diagonals** (both formulas give `∇Θ = (-1, 1)/(8a)` at `(a, a)`),
  with `|D²Θ| ≲ 1/R²`. The mollified field is `∇^⊥ G_δ` with `G_δ = G * ρ_δ`, so its flow conserves
  `G_δ`, and `|G_δ - G| ≤ ℓδ`; hence `R` moves by at most `2ℓδ/R`. And `∇Θ(y) · (v * ρ_δ)(y)` is the
  average over `z ∈ B_δ` of `∇Θ(y) · v(y - z) = 1/4 + (∇Θ(y) - ∇Θ(y - z)) · v(y - z)`, so
  `dΘ/dt = 1/4 + O(ℓδ/R²)` *even near the corners*. For `R(x) ∈ [r₀, ℓ/2 - Cδ/r₀]` the trajectory stays
  where this holds, so `|Φ_δ(x) - Ψ(x)| = O(ℓδ/r₀)`; the rest has area `O(r₀² + δ/r₀)`; take
  `r₀ = δ^{1/3}`. (Working with `e^{2πiΘ}` avoids choosing a branch of `Θ`.) Uniqueness uses the same
  coordinates: by the compression bound of a regular Lagrangian flow and Fubini, almost every
  trajectory spends zero time on the diagonals and the boundary (Ambrosio's (6.2)), so `R ∘ γ` has
  derivative zero and `Θ ∘ γ` derivative `1/4` almost everywhere, and both are absolutely continuous
  (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`). About 4–6 agent-days for both.
* **Plumbing.** The one substantial piece is **smooth dependence of flows on initial data**:
  `IncompressibleFlow` requires the trajectory map of `b_δ` to be `C^∞`, the mollified turn field has
  no explicit flow, and Mathlib has only Lipschitz dependence. The classical proof (differentiate the
  flow, the derivative solves the variational equation, bootstrap with the augmented field
  `(x, A) ↦ (f(x), Df(x) A)` cut off to compact support) is about 3–5 agent-days on top of the old
  library's `flow_hasFDerivAt`. Mollification, cost, concatenation, composition and the chord variant
  are about 3–4 agent-days, partly copied from `lean/Bressan/`.

**Total for the special case: about 10–15 agent-days**, against 60–100 for the general theory. With
three workers in parallel this is a few days of wall time, not hours; the smooth-dependence theorem
is the longest single task.

## 3. The plan

All files under `lean/Superexponential/Ambrosio/`, namespace `Superexponential.Ambrosio`, importing
only Mathlib, `Superexponential.Statement` and (after merging General B's branch) General B's
`Appendix`/`AppendixFields`.

| # | Milestone (Lean statement) | File | Who |
|---|---|---|---|
| M0 | Statements of everything below, as `Prop`s, with the assembly `main_of_ambrosio` proved from them | `Ambrosio/Statements.lean`, `Ambrosio/Assembly.lean` | General C |
| M1 | ODE basics copied from `lean/Bressan/PlaneODE*.lean`: existence, uniqueness, Grönwall, differentiability of flows, `det = 1` and area for divergence-free fields | `Ambrosio/ODE.lean` | w1 |
| M2 | **Smooth dependence**: for `w : Plane → Plane` smooth with bounded derivative, `flowOf w : ℝ → Plane → Plane` is `C^∞` in `(t, x)`, solves the ODE, is a group, is `ℤ²`-equivariant if `w` is periodic and has Jacobian one and preserves area if `div w = 0` | `Ambrosio/SmoothFlow.lean` | w1 |
| M3 | **Mollification**: `mollify δ u` (convolution with the normalized `ContDiffBump` of radius `δ`) of a bounded measurable periodic `u` is smooth and periodic; divergence-free if `u` is (`DivergenceFree`); `∫_{cell} |D(mollify δ u)| ≤ totalVariation`; `mollify δ u → u` in `L¹(cell)` | `Ambrosio/Mollify.lean` | w2 |
| M4 | **Shift: stability and uniqueness** (`shift_stability`, `shift_rlf_unique`) | `Ambrosio/Shift.lean` | w2 |
| M5 | **Turn: stability** (`turn_stability`) by the phase–action argument | `Ambrosio/TurnPhase.lean`, `Ambrosio/TurnStability.lean` | w3 |
| M6 | **Turn: uniqueness** of regular Lagrangian flows (`turn_rlf_unique`) | `Ambrosio/TurnUnique.lean` | w2 after M3–M4 (or General C) |
| M7 | Composition of convergence in measure under measure-preserving maps; concatenation in time of the smooth flows of `mollify δ v_k` into one `IncompressibleFlow` whose time-one map is the composition and whose cost is the sum | `Ambrosio/Compose.lean`, `Ambrosio/Concatenate.lean` | w2 / w1 |
| M8 | Chord estimate with error `|Φ(A) △ A_h|` (from General B's `ChordEstimate` work or the old `Chord*` files), and **`main_of_ambrosio : Discrete → Main`** using General B's Lemma A.1 statements (`ShiftFieldStatic`, `TurnFieldStatic`, `ShiftFieldFlow`, `TurnFieldFlow`), M2–M7 | `Ambrosio/Assembly.lean` | General C |
| later | Generalizations as time allows: stability for any bounded divergence-free field that is Lipschitz off a closed null set crossed transversally, then toward Ambrosio's general statements (Young measures via Prokhorov, Section 5) | — | — |

The statements of M2–M7 are fixed by General C before the workers start, so that M8 can be
assembled from them while they are being proved. Order of value: M0, M4 and M5 first (they are the
"Ambrosio" content), M2 in parallel from the start (it is the longest), then M3, M6, M7, M8.

## 4. Outcome (2026-12-01, 15:20)

The special case is proved: `Superexponential.Ambrosio.main_ambrosio : Main` (commit `bfb2314` on
`lean/superexp-ambrosio`), Theorem 1.2 the way Appendix A proves it, with axioms `propext`,
`Classical.choice`, `Quot.sound`. Milestones M0–M8 are all done, in the files listed in `status.md`
(about 9 000 lines in `lean/Superexponential/Ambrosio/`). The estimate of section 2 (10–15
agent-days) was far too high for this setting: three workers and General C took about an hour and
a half of wall time. The two items flagged as the hardest went as planned: smooth dependence on
initial data by the bootstrap through the variational equation, and the turn by the phase–action
argument (the phase is `C¹` across the diagonals). Uniqueness for the turn uses the compression
bound of a regular Lagrangian flow exactly as Ambrosio's (6.2): almost every trajectory spends zero
time on the diagonals, so the action is conserved and the phase advances at a constant rate.

One difference from the paper's wording, recorded for the audit: the paper applies Ambrosio's
theorems once, to the time-dependent field `b`; the Lean proof applies their special cases to each
move's autonomous field and composes, which is the same argument because the time profiles have
disjoint supports.

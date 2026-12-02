# General D: status

Updated 2026-12-01 21:21 EST. Disk free: 2.5G.

## Done (commits on lean/double-log)
- 8832d11 statement (approved). b904831 assessment (accepted).
- 1eda263 shared definitions `DoubleLog/Basic.lean`; propositions `BandEstimate` (Prop 3), `MixingLemma` (Lemma 4),
  `UniformCost` (Step 3 of Theorem 1).
- db886c2 M1: `doubleLogBound_of` (Theorem 1 from the three propositions) and `scaleBound_of` (Corollary 2 from
  Theorem 1). No sorry. Main-term chain checked numerically first.
- 7dadae9, a4e8c8f `DoubleLog/Steps.lean`: statements of Proposition 8 (`LocalDecomposition`, on `B_{r/8}(y₀)`, remainder
  bound from the L² isometry), `FrozenFlow`, and Step 3 of Section 6 on one time interval (`EnergyGrowth`).
- 7f3ffce M4–M5 (D-w1): Cauchy–Pompeiu for both kernels; Lemma 6 (constant 10 instead of 5, free).
- bb0c067 M7–M8 (D-w3): Lemma 9 with constant 11; **`mixing_lemma : MixingLemma`** (Lemma 4).
- 3c62d7c M2–M3 (D-w2): Poincaré on disks (constant 2d), torus Poincaré with √2, **`uniform_cost : UniformCost`**.
- 27f2eb8, a1bf009, eaff01a `Steps.lean`: `SmoothingStep` (Step 1 of Section 6 and the alignment bound (9)),
  `FrozenFieldStep` (Step 2 at one time, from Prop 8), fixes (div-free only on [0,1]; a misplaced parenthesis in
  `EnergyGrowth`).

## Done since 20:30
- 097d1e2 (D-w3) `frozen_flow : FrozenFlow`, `energy_growth : EnergyGrowth`; (D-w2) grid choice, overlap counts,
  E(0) ≤ 2 (`Grid.lean`).
- 4b0f021 (D-w2) `smoothing_step : SmoothingStep`; (D-w3) measurability of the distance to a moving disk;
  (me) **`bandEstimate_of`**: Proposition 3 from `SmoothingStep`, `FrozenFieldStep`, `FrozenFlow`, `EnergyGrowth`.
  Step 4 by Young's inequality pointwise (no Jensen, no Hölder).
- bc32dd4 (D-w1) L² isometry of T, cutoffs, Lemma 7 (`rank_two`; hypothesis `hν` parenthesized as intended).
- b03c8f1 statement `ShearSplit` (Step 4 of the proof of Prop 8, in the frame), and the three tasks below.

## Workers (launched 21:03)
- D-w1: `localDecomposition_of (hs : ShearSplit) : LocalDecomposition` (Prop 8, Steps 1–3 and the assembly).
- D-w2: `frozenFieldStep_of (hd : LocalDecomposition) : FrozenFieldStep` (Step 2 of Section 6 at one time).
- D-w3: `shear_split : ShearSplit`.
- (me) for D-w2: `CellUnfold.lean` (`∫_cell Σ_k g(z+k) = ∫ g`) and `CenterSwap.lean` (average over the centres of
  the moving disks, `πρ² ∫ H`), committed.
- Progress 21:25: D-w1 has Decomp*.lean files with sub-agents (frame, h estimates, Step 3); D-w2 has Bump, Theta,
  LocalStream, Locfin, ShearKernel, Glue (sub-agents for the pieces, plan in `w2c-pieces.md`); D-w3 is writing
  `ShearSplitProof.lean`.
When these land: `doubleLogBound : DoubleLogBound` and `scaleBound : ScaleBound` are one line each.

## Me, now
- M16 preparation (not committed yet; committed with the final proofs): `DoubleLogChallenge.lean`,
  `DoubleLogChallenge/Statement.lean`, `DoubleLogSolution.lean`, `comparator-double-log.json`, two libraries in
  `lakefile.toml`, two lines in `scripts/Axioms.lean`. Checked: the `pp.all` forms of `DoubleLogBound`, `ScaleBound`,
  `IncompressibleFlowOn` (and its auxiliary lemmas) are identical in the challenge and in the library.

Supervisor agreed (21:12); CI updated as asked (comparator loop, sorry/axiom grep, default target). Background: the double log statements cannot be added to `Challenge.lean`.
Lean shares the auxiliary lemmas it generates for a definition (here the numerals `16 : ℝ` and `4 : ℝ`) with earlier
definitions of the same file, so in `Challenge.lean` the copy of `DoubleLogBound` used `Bressan.Turns.LowerBound._proof_2`
instead of the library's `Bressan.DoubleLog.DoubleLogBound._proof_1`, and comparator would reject it (general B hit the
same problem). So, as for the Superexponential paper, there is a separate challenge: `DoubleLogChallenge.lean` (the copy
of `DoubleLogStatement.lean` and the two theorems) imports `DoubleLogChallenge/Statement.lean` (a verbatim copy of
`Bressan/Statement.lean`); both depend only on Mathlib.

## Blockers
None.

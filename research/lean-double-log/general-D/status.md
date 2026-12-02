DONE 5c9e4cc (branch lean/double-log, pushed).

`Bressan.DoubleLog.doubleLogBound : DoubleLogBound` (Theorem 1) and `Bressan.DoubleLog.scaleBound : ScaleBound`
(Corollary 2) are proved with no sorry, in `lean/Bressan/DoubleLog/Final.lean` (43 files in `lean/Bressan/DoubleLog/`,
16701 lines, all imported by `lean/Bressan.lean`; the statement file `DoubleLogStatement.lean` is unchanged since 8832d11).

Axioms (`lake env lean scripts/Axioms.lean`, last two lines; the other 28 lines are unchanged and standard):
```
'Bressan.DoubleLog.doubleLogBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bressan.DoubleLog.scaleBound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Comparator, run locally with the tools of `~/.cache/bressan-ci` (`lake env comparator comparator-double-log.json`):
```
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
```
(I did not rerun `comparator.json`: `Challenge.lean`, `Solution.lean` and its theorems are unchanged; CI runs it.)
`lake build` (default targets) succeeds; the CI greps for sorry/admit/axiom over the listed files find nothing.

Not as instructed, for the record: running the comparator made it call `lake build` on the default targets, which
rebuilt 33 modules of `Superexponential` (22:05–22:06; the folder is 84 MB, the old files were replaced, so the
disk barely changed). The brief says not to build `Superexponential`; I did not expect the comparator to do it. Lowest
free space during the run: 1.73 GB; now 2.1 GB.

README: the top-level table of further results now lists the double logarithmic lower bound (with a link), and the
"not formalized" sentence is gone; `lean/README.md` has a section "A double logarithmic lower bound for the cost of
mixing" (how the two Lean statements read, the differences from the paper, a table paper → Lean → files, the changes of
route), and the comparator, build and CI paragraphs mention the new challenge. The branch has not been merged with
`main`; `main` has one newer commit (c575b25) that edits the same README sentence, so the merge has one small conflict
there (take the branch's version).

# General D: status

Updated 2026-12-01 22:07 EST. Disk free: 2.1G.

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
- D-w1: done, `localDecomposition_of (hs : ShearSplit) : LocalDecomposition` committed (0ca9713; six files `Decomp*.lean`,
  2670 lines, with sub-agents; axioms standard). Session closed.
- D-w2: done, `frozenFieldStep_of (hd : LocalDecomposition) : FrozenFieldStep` committed (ac74fa7). Session closed.
- D-w3: done, `shear_split : ShearSplit` committed (0d2bfa5, 995 lines; a name clash `pt` with `UniformCost.lean`
  fixed before the commit). Session closed.
- (me) for D-w2: `CellUnfold.lean` (`∫_cell Σ_k g(z+k) = ∫ g`) and `CenterSwap.lean` (average over the centres of
  the moving disks, `πρ² ∫ H`), committed.
- bc63b18 (me) `CellUnfold.lean`, `CenterSwap.lean`.
- Progress 21:25: D-w1 has Decomp*.lean files with sub-agents (frame, h estimates, Step 3); D-w2 has Bump, Theta,
  LocalStream, Locfin, ShearKernel, Glue (sub-agents for the pieces, plan in `w2c-pieces.md`); D-w3 is writing
  `ShearSplitProof.lean`.
When these land: `doubleLogBound : DoubleLogBound` and `scaleBound : ScaleBound` are one line each.

## Me, now
- ac74fa7 (D-w2 and its sub-agents) `frozenFieldStep_of`; 5c9e4cc (me) `Final.lean`, challenge, CI, README. All
  worker sessions closed.
- M16 (committed in 5c9e4cc): `DoubleLogChallenge.lean`,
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

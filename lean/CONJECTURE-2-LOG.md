# Log of the formalization of the paper on Conjecture 2

This log records the formalization of *Mixing at bounded speed and separating nearby sets in the plane* and of the failure of Bressan's Conjecture 2: what is frozen, what is proved, the results of the build, of the axiom check and of the comparator, and the open problems. Builds run on the Linux machine work-comp against the compiled Mathlib at commit `81a5d257c8e410db227a6665ed08f64fea08e997` with Lean 4.32.0.

## 26 November 2026: statements and skeleton

**Statements.** The following definitions were added at the end of [Statement.lean](Bressan/Statement.lean), which uses only Mathlib, and copied verbatim into [Challenge.lean](Challenge.lean).

- `Bressan.lowerStripes`, `Bressan.stripes` and `Bressan.divergence`.
- `Bressan.BandTheorem`, Theorem 1 of the paper *A counterexample to Bressan's mixing conjecture*, with the paper's strict bound $<\eta$ and its stripes $\{0\leq y\bmod d<d/2\}$.
- `Bressan.Separation.SeparationBound` and `Bressan.Separation.Conjecture2`, Bressan's Conjecture 2. The constant depends only on $m\geq2$ and $\kappa'>0$, and the bound is required for every $\varepsilon\in(0,1)$. The total variation is an element of $[0,\infty]$, so that a field with a divergent integral does not satisfy the bound vacuously.
- `Bressan.Separation.PlaneFlow`, `Bressan.Separation.box` and `Bressan.Separation.SeparationTheorem`, Theorem 1 of the paper on Conjecture 2.
- `Bressan.Separation.SpeedTheorem`, Theorem 2 of the paper on Conjecture 2.

While writing these statements a precedence error was found and corrected before the first commit: in Lean `f '' A ∆ B` means `f '' (A ∆ B)`, so every image is now parenthesized, as in `(X.trajectory 1 '' stripes 1) ∆ stripes d`.

**Compared theorems.** `Bressan.band_theorem`, `Bressan.Separation.speed_theorem`, `Bressan.Separation.separation_theorem`, `Bressan.Separation.separation_bound_fails` and `Bressan.Separation.not_conjecture2` were added to [Challenge.lean](Challenge.lean), [Solution.lean](Solution.lean), [comparator.json](comparator.json), [scripts/Axioms.lean](scripts/Axioms.lean) and the axiom step of the [Lean build workflow](../.github/workflows/lean.yml), which now expects ten lines.

**Skeleton.** The proofs of the ten compared theorems are complete except for 28 frozen inputs, each stated with its final statement and proved by `sorry`. They are listed in the [README](README.md#how-the-formal-proof-of-the-paper-on-conjecture-2-follows-the-paper). `band_theorem` depends on two of them (`divergence_free` and `cell_error`); the four theorems on Conjecture 2 depend on all of them.

**Build.** `lake build Bressan` and `lake build Challenge Solution` succeed. The only declarations that use `sorry` are the 28 frozen inputs.

**Axioms.** `Bressan.counterexample`, `Bressan.no_logarithmic_lower_bound`, `Bressan.all_small_radii`, `Bressan.Consequences.joint_accuracy` and `Bressan.Consequences.superpolynomial_accuracy` depend only on `propext`, `Classical.choice` and `Quot.sound`. The five new theorems also depend on `sorryAx`.

**Comparator.** On work-comp the comparator rejects the solution with `Illegal axiom detected: 'sorryAx'`. Run once with a scratch configuration that also permits `sorryAx` (not committed), it prints `Your solution is okay!`: every definition used in the ten statements is identical in `Challenge.lean` and in the library, and both kernels accept the proofs. Appending the new definitions to `Statement.lean`, rather than adding a second statement module, keeps the verbatim copy in `Challenge.lean` in one piece.

**Open problems.**

- Prove the 28 frozen inputs. The hardest are `band_speed`, which needs the flows of Theorem 1 of the paper on Conjecture 1 to run the quarter turns of a column, and the half-turns of an exchange, at the same time in all rows; `first_refinement`, which needs a new exact identity for the slow first refinement; and `flow_area`, which needs the differentiability of the flow of a field on the plane in its initial point (Mathlib has existence and uniqueness of solutions, but not this).

## 26 November 2026: every dimension

The module [SeparationDimension.lean](Bressan/SeparationDimension.lean) proves `Bressan.Separation.separation_bound_fails_dimension`: for every $m\geq2$, every $c>0$ and every $\varepsilon_0>0$ there is $\varepsilon\in(0,\varepsilon_0)$ at which `SeparationBound m 1 c ε` fails. It uses the products with the unit cube $[0,1]^{m-2}$ and two new frozen inputs, `volume_product` and `product_flow`, so there are now 30 frozen inputs. The theorem was added to the comparator check, which now compares eleven theorems, and the axiom step of the Lean build workflow now expects eleven lines. The library builds.

Six workers, each on its own branch and its own build directory on work-comp, are proving the 28 earlier inputs: the flows on the plane (`PlaneODE.lean`), the selection and localization (`SeparationSelection.lean`, `SeparationLocalization.lean`), the bookkeeping on the torus and the operations on flows (`FlowDivergence.lean`, `TorusArea.lean`, `SpeedFlows.lean`, `SpeedTimeChange.lean`, `SpeedRescale.lean`), the concurrency and the elementary flows (`SpeedConcurrent.lean`, `SpeedTiles.lean`), `band_speed` and `first_refinement`.

## 26 November 2026: concurrency and the elementary flows

Proved, with axioms `propext`, `Classical.choice` and `Quot.sound` only: `concurrent` (`SpeedConcurrent.lean`) and `half_turn_speed`, `quarter_turn_speed`, `strip_speed` (`SpeedTiles.lean`). The smooth rotations have speed at most $2\pi$ times the longest side, below the frozen bound $8$ times the longest side. The proofs also give `Localized.append`, `Localized.run` and `stationary_localized` (a flow localized in a set stays localized under concatenation, and the stationary flow is localized in every open set) and `localFlow_localized`, `localFlow_speed`. The frozen statement `strip_speed` gives no localization; this is enough for `band_speed` only if strip translations never run at the same time as other flows. The library builds with 26 frozen inputs left.

## 26 November 2026: flows on the plane

Proved, with axioms `propext`, `Classical.choice` and `Quot.sound` only, the seven inputs of `PlaneODE.lean`: `flow_exists`, `curve_unique`, `flow_continuous`, `flow_area`, `displacement_le`, `boundedLipschitz_of_support`, `boundedLipschitz_of_periodic`. The modules `PlaneODEBasic.lean` (existence by the Picard–Lindelöf theorem of Mathlib, uniqueness, Grönwall bounds) and `PlaneODEVariation.lean` (differentiability of the flow in its initial point through the variational equation, whose solution is obtained from Picard–Lindelöf after composing the linear field with the radial retraction onto a large ball; the determinant of the derivative is one when the field is divergence-free; injectivity; the change of variables formula) carry the proofs. The library builds with 19 frozen inputs left.

## 26 November 2026: the band construction with bounded speed, and most of the bookkeeping

Merged from the workers and proved, with axioms `propext`, `Classical.choice` and `Quot.sound` only: `band_speed` (modules `SpeedBandsFlows.lean`, `SpeedBandsRows.lean`, `SpeedBandsTickets.lean`); `divergence_free`, `cell_error`, `halfBand_stripes_null`, `transport_error`, `speed_append`, `rescale`; `selection`, `dilation`, `vertical_cut`, `parameters`, `odd_multiple`, `reversed_cost`, `reversed_divergence`; `volume_product`.

`band_speed` follows Step 2 of Section 2 of the paper on Conjecture 2 as written. Each ticket of the existing diary of tiles is realized by one flow: the quarter turns of a column run at the same time in all its rows, each row padded with stationary flows to a common speed bound, and so do the half-turns of the exchanges; strip translations run alone. The ideal word is unchanged, so the existing identity, area error and cost bound apply. The integral of the speed is at most $B+192J+2$.

`Bressan.band_theorem` now depends only on `propext`, `Classical.choice` and `Quot.sound`. The four frozen inputs left are `localization`, `time_change`, `first_refinement` and `product_flow`. The library builds.

## 26 November 2026: the first refinement, the change of time and the products

Merged and proved, with axioms `propext`, `Classical.choice` and `Quot.sound` only: `first_refinement` (modules `SpeedRefinementShear.lean`, `SpeedRefinementRounds.lean`, `SpeedRefinementIdentity.lean`), `time_change`, and `product_flow` (module `SeparationDimensionFlow.lean`).

`first_refinement` follows Step 1 of Section 2 of the paper on Conjecture 2. One smoothed shear of the torus, with profile $1/4-\frac12w(nx)$ for a periodic smoothed window $w$, translates the left halves of the columns by $1/4$ and the right halves by $-1/4$ outside a set of small area, with speed at most $1/4$ and cost at most $n$. Then three rounds of quarter turns of side $1/n$ run at the same time in all squares concerned: the library's backward flows realize clockwise turns, so the squares of the middle rows receive three clockwise turns, a counterclockwise turn. The colour identity is checked point by point off the grid lines. The integral of the speed is at most $1/4+24/n$ and the cost at most $n+384\pi$.

`time_change` follows Step 4: the majorant of the speed is $g=\sigma+\delta$, and the new clock is the smooth inverse of the normalized primitive of $g$. `rescale` uses that the time-one map of a realized flow is a bijection of the plane, which follows from the bijectivity of the induced map of the torus and the equivariance of the trajectories (`Bressan.Speed.Rescale.trajectory_bijective`); Step 3 of the paper uses this without comment.

`product_flow` indexes the planar flows by the value $c=\theta(w)$: the flows of $c\,f$ depend continuously on $(c,z)$ by Grönwall's inequality, are injective and preserve area, so the product map sends Borel sets to Borel sets and preserves volume by slicing.

The only frozen input left is `localization`. The library builds.

## 26 November 2026: all inputs proved

Merged and proved, with axioms `propext`, `Classical.choice` and `Quot.sound` only: `localization` (modules `SeparationStream.lean`, `SeparationCutoff.lean`). The localized field is $\chi u+\psi\nabla^\perp\chi$ with the stream function $\psi(t,z)=\int_0^1(u_2(t,sz)z_1-u_1(t,sz)z_2)\,ds$; it equals $\nabla^\perp(\chi\psi)$ for $0\leq t\leq1$, where $\nabla^\perp\psi=u$. The integral of a periodic function over $[-4,4]^2$ is at most 81 times its integral over the unit cell.

**Results on work-comp, at the merge of the last input.**

- `lake build` (the library and `Solution.lean`) succeeds. No declaration uses `sorry`; the library contains neither `sorry` nor `admit` and declares no axiom.
- `lake env lean scripts/Axioms.lean` prints eleven lines, each `depends on axioms: [propext, Classical.choice, Quot.sound]`.
- The pinned comparator on `comparator.json`, with the eleven theorems, prints `Your solution is okay!`; the nanoda kernel and the Lean kernel accept the solution.

**Gaps and differences found while proving the inputs.** None of the frozen statements was false or had to be changed, and no step of the papers was found wrong. Step 3 of Section 2 of the paper on Conjecture 2 uses without comment that the time-one map of the flow on the torus is a bijection of the plane; it follows from the bijectivity of the induced map of the torus and the equivariance of the trajectories (`Bressan.Speed.Rescale.trajectory_bijective`). The differences between the formal proof and the paper's proof are listed in the [README](README.md#how-the-formal-proof-of-the-paper-on-conjecture-2-follows-the-paper).

**Open problems.** The remark at the end of Section 3 of the paper on Conjecture 2 that $X$ can be taken compact is not formalized. The GitHub workflows on the pull request stay queued: the self-hosted runner did not pick them up while this work was done.

## 26 November 2026: the two papers named separately

The two papers are now treated as separate results. This log, the [README](README.md) and the docstrings of [Statement.lean](Bressan/Statement.lean), [Challenge.lean](Challenge.lean) and the modules of the proof name them *the paper on Conjecture 1* (*A counterexample to Bressan's mixing conjecture*) and *the paper on Conjecture 2* (*Mixing at bounded speed and separating nearby sets in the plane*), or by title. The docstrings that called the first of them the four-page paper were corrected as well. Only comments changed; no statement or proof changed, and `Challenge.lean` remains a verbatim copy of `Statement.lean` followed by the eleven statements.

## 26 November 2026: development notes kept in this log

The [README](README.md), the docstrings and the comments of [Challenge.lean](Challenge.lean) now state only the mathematics, the coverage and the differences between the formal statements and the papers. Removed from the README: the account of the skeleton and of the order of the proofs, the status column of the table of inputs (every entry was "proved"), the links to the review and to this log, the provenance of the fraction $1/(64\pi)$, and the description of the files of the first version as an attempt; those files are now described by what they prove. Three docstrings that referred to the manuscript, to Lean releases and to "the paper" without saying which were reworded. No statement or proof changed.

## 26 November 2026: compact sets

The remark at the end of Section 3 of the paper on Conjecture 2, that the set $X$ of Theorem 1 can be taken compact and that the products with a cube are then compact, is now formalized. [Statement.lean](Bressan/Statement.lean) defines `Bressan.Separation.CompactSeparationBound`, the inequality of Conjecture 2 with the additional hypotheses that $X$ and $Y$ are compact, and `Bressan.Separation.CompactSeparationTheorem`, Theorem 1 with $X$ compact. Two compared theorems were added, so the comparator now checks thirteen: `compact_separation_theorem` (in [SeparationTheorem.lean](Bressan/SeparationTheorem.lean)) and `compact_separation_bound_fails` (in [SeparationDimension.lean](Bressan/SeparationDimension.lean)). The axiom step of the Lean build workflow now expects thirteen lines.

The proof of Theorem 1 is now written once, as `separation_of_cut`, for a property of the subset of area $\lambda^{-2}$ of the selected open set that is preserved by the dilation: openness for `separation_theorem`, compactness for `compact_separation_theorem`. The new lemma `compact_cut` follows the paper: by inner regularity the open set contains a compact set of larger area, and a closed half-plane bounded by a vertical line, which has area zero (`volume_vertical_line`), cuts it to the exact area. `separation_bound_fails_dimension` is now derived from `compact_separation_bound_fails`, since the inequality for all sets implies the inequality for compact sets. No existing statement changed, and the paper's argument needed no correction.

## 26 November 2026: the paper *Mixing by turns and shears*: statements and skeleton

[Statement.lean](Bressan/Statement.lean) now defines, in `Bressan.Turns`, the model of the paper *Mixing by turns and shears* (`proofs/turns-and-shears.tex`): the torus `TwoTorus = UnitAddCircle × UnitAddCircle`, the distance `tdist`, the truncated distance `truncDist`, the disks, the stripes, mixing, the moves (`Move`, `Move.Valid`, `Move.map`), compositions and their costs, the measures with marginals at most Lebesgue measure, and the four results `LowerBound` (Theorem 1), `ConstructionCost` (Proposition 2), `StripesLowerBound` (Corollary 3) and `PairsBound` (Lemma 4). Each was checked against the paper. The comparator now checks seventeen theorems, and the axiom step of the Lean build workflow expects seventeen lines.

The skeleton has fifteen frozen inputs, each stated with its final statement and proved by `sorry`: in [TurnsBasic.lean](Bressan/TurnsBasic.lean) `Move.inv_valid`, `Move.shearCost_inv`, `Move.inv_map`, `Move.map_inv` and `Move.measurePreserving`; in [TurnsGeometry.lean](Bressan/TurnsGeometry.lean) `volume_disk`, `measurableSet_stripes`, `volume_stripes_one` and `stripes_mixed`; `turn_bound` (Step 1 of the proof of Lemma 4); `shear_steps_le` (Step 2); `bigOmega_integral` (Steps 3 and 4); `pairs_bound` (Lemma 4 from Steps 1 to 4); `lower_bound_of_pairs` (Theorem 1 from Lemma 4); and `construction_cost` (Proposition 2). The objects of the proof of Lemma 4 (`traj`, `turnSteps`, `nextStep`, `arcs`, `omega`, `omegaStar`, `bigOmega`) are defined in [TurnsPairsDefs.lean](Bressan/TurnsPairsDefs.lean). The variation of a shear function on an arc is taken on the corresponding interval of the real line, so that $|g(x_1)-g(x_2)|$ is bounded by it for all points of the arc; this replaces the variation measure and the exceptional null set of the paper. The inverse of a composition and its costs, Theorem 1 from `lower_bound_of_pairs`, and Corollary 3 from Theorem 1 and `stripes_mixed` are proved. The library, `Challenge.lean` and `Solution.lean` build.

## 26 November 2026: the paper *Mixing by turns and shears*: all inputs proved

Eight workers, each on its own branch and its own build directory on work-comp, proved the fifteen frozen inputs; their branches were merged without changes to any frozen statement. None of the frozen statements was false, and no step of the paper was found wrong.

- `Move.inv_valid`, `Move.shearCost_inv`, `Move.inv_map`, `Move.map_inv`, `Move.measurePreserving` ([TurnsBasic.lean](Bressan/TurnsBasic.lean)).
- `volume_disk`, `measurableSet_stripes`, `volume_stripes_one`, `stripes_mixed` ([TurnsGeometry.lean](Bressan/TurnsGeometry.lean)); `stripes h` equals the library's `quotientStripes h` for $h>0$.
- `turn_bound` ([TurnsStep1.lean](Bressan/TurnsStep1.lean)): the layer-cake computation is replaced by a bound by the distances to the two pairs of sides and exact one-dimensional integrals; the constant $10$ is kept.
- `shear_steps_le` ([TurnsPairsBlocks.lean](Bressan/TurnsPairsBlocks.lean)): as in the paper, without the null set $\mathcal N$.
- `bigOmega_integral` ([TurnsPairsWeak.lean](Bressan/TurnsPairsWeak.lean) and three modules `TurnsPairsWeak*`): the stopping steps of Step 3 are the steps at which the integer part of $\omega(0,k;\Gamma)/(\lambda|\Gamma|)$ increases.
- `pairs_bound` ([TurnsPairs.lean](Bressan/TurnsPairs.lean)): the sum over the steps is split into turn steps and shear steps.
- `lower_bound_of_pairs` ([TurnsTheorem.lean](Bressan/TurnsTheorem.lean), [TurnsTheoremMeasure.lean](Bressan/TurnsTheoremMeasure.lean)): the second inequality uses a direct estimate in place of the monotonicity of $\theta(1+\log(1+\theta_0/\theta))$.
- `construction_cost` ([TurnsConstruction.lean](Bressan/TurnsConstruction.lean) and three modules `TurnsConstruction*`): from the library's `tileDiary`, with each triple of quarter turns of a square replaced by one turn in the opposite direction.

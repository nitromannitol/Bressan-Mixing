# Lean short paper log

## 2026-11-29

- Read the short paper and checked the existing statements against all four numbered results. The existing construction-cost theorem gives Proposition 2.1 directly. The existing one-direction lower bound assumes a scale cutoff depending on the mixing fraction, so Theorem 1.2 uses the short paper's weighted distance.
- Proved the Sobolev bound by integrating the centered stripe primitive by parts on vertical lines and applying Cauchy–Schwarz to the symmetric difference. Theorem 1.1 uses the same band approximation for this bound and for the disk estimate. The existing band parameters applied to the squared radius supply the required mesh and cost.
- Reused the existing separated-pair coupling and dyadic variation estimates for Theorem 1.2. Reused local smooth turn realizations, torus translations and smooth time reparametrization for Lemma 3.1.
- The checkout's `.git` is mounted read-only. Even the Git add dry run fails when it tries to create `.git/index.lock`.
- `lake build` and `lake build Challenge` succeeded. The axiom audit reported exactly `propext`, `Classical.choice` and `Quot.sound` for each of the 28 comparator targets. The library source check found no admitted proofs or axiom declarations.
- Updated the manuscript's Formalization subsection. The manuscript builds from the repository root after correcting the figure paths and loading the color package before TikZ.
- The first comparator run exposed distinct names for elaborator-generated proof terms inside the otherwise identical Sobolev definitions. Placing those definitions in `Bressan/Statement.lean` and copying them into the matching position in `Challenge.lean` made their elaborated terms identical.
- The final rebuild and 28-target axiom audit passed. The pinned comparator accepted all declarations with both the Lean and nanoda kernels.
- Prepared the local commit on `lean/short-paper` in a temporary clone and exported it as a Git bundle because this checkout's `.git` is read-only.

# Log of the formalization of the companion paper

This log records the formalization of *Mixing at bounded speed and separating nearby sets in the plane* and of the failure of Bressan's Conjecture 2: what is frozen, what is proved, the results of the build, of the axiom check and of the comparator, and the open problems. Builds run on the Linux machine work-comp against the compiled Mathlib at commit `81a5d257c8e410db227a6665ed08f64fea08e997` with Lean 4.32.0.

## 26 November 2026: statements and skeleton

**Statements.** The following definitions were added at the end of [Statement.lean](Bressan/Statement.lean), which uses only Mathlib, and copied verbatim into [Challenge.lean](Challenge.lean).

- `Bressan.lowerStripes`, `Bressan.stripes` and `Bressan.divergence`.
- `Bressan.BandTheorem`, Theorem 1 of the paper *A counterexample to Bressan's mixing conjecture*, with the paper's strict bound $<\eta$ and its stripes $\{0\leq y\bmod d<d/2\}$.
- `Bressan.Separation.SeparationBound` and `Bressan.Separation.Conjecture2`, Bressan's Conjecture 2. The constant depends only on $m\geq2$ and $\kappa'>0$, and the bound is required for every $\varepsilon\in(0,1)$. The total variation is an element of $[0,\infty]$, so that a field with a divergent integral does not satisfy the bound vacuously.
- `Bressan.Separation.PlaneFlow`, `Bressan.Separation.box` and `Bressan.Separation.SeparationTheorem`, Theorem 1 of the companion paper.
- `Bressan.Separation.SpeedTheorem`, Theorem 2 of the companion paper.

While writing these statements a precedence error was found and corrected before the first commit: in Lean `f '' A ∆ B` means `f '' (A ∆ B)`, so every image is now parenthesized, as in `(X.trajectory 1 '' stripes 1) ∆ stripes d`.

**Compared theorems.** `Bressan.band_theorem`, `Bressan.Separation.speed_theorem`, `Bressan.Separation.separation_theorem`, `Bressan.Separation.separation_bound_fails` and `Bressan.Separation.not_conjecture2` were added to [Challenge.lean](Challenge.lean), [Solution.lean](Solution.lean), [comparator.json](comparator.json), [scripts/Axioms.lean](scripts/Axioms.lean) and the axiom step of the [Lean build workflow](../.github/workflows/lean.yml), which now expects ten lines.

**Skeleton.** The proofs of the ten compared theorems are complete except for 28 frozen inputs, each stated with its final statement and proved by `sorry`. They are listed in the [README](README.md#the-companion-paper). `band_theorem` depends on two of them (`divergence_free` and `cell_error`); the four theorems on the companion paper depend on all of them.

**Build.** `lake build Bressan` and `lake build Challenge Solution` succeed. The only declarations that use `sorry` are the 28 frozen inputs.

**Axioms.** `Bressan.counterexample`, `Bressan.no_logarithmic_lower_bound`, `Bressan.all_small_radii`, `Bressan.Consequences.joint_accuracy` and `Bressan.Consequences.superpolynomial_accuracy` depend only on `propext`, `Classical.choice` and `Quot.sound`. The five new theorems also depend on `sorryAx`.

**Comparator.** On work-comp the comparator rejects the solution with `Illegal axiom detected: 'sorryAx'`. Run once with a scratch configuration that also permits `sorryAx` (not committed), it prints `Your solution is okay!`: every definition used in the ten statements is identical in `Challenge.lean` and in the library, and both kernels accept the proofs. Appending the new definitions to `Statement.lean`, rather than adding a second statement module, keeps the verbatim copy in `Challenge.lean` in one piece.

**Open problems.**

- Prove the 28 frozen inputs. The hardest are `band_speed`, which needs the flows of Theorem 1 of the paper to run the quarter turns of a column, and the half-turns of an exchange, at the same time in all rows; `first_refinement`, which needs a new exact identity for the slow first refinement; and `flow_area`, which needs the differentiability of the flow of a field on the plane in its initial point (Mathlib has existence and uniqueness of solutions, but not this).
- Formalize the extension to dimensions $m>2$ by products with a cube.

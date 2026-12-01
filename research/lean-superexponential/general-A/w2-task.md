# Task w2 (General A): the moves on a column `Columns.lean`, then `Image.lean` and `Discrete.lean`

Your report file is
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-A/w2-report.md`.
The rules at the end of this file apply.

You own three files, in this order:

1. `lean/Superexponential/Section2/Columns.lean`
2. `lean/Superexponential/Section2/Image.lean`
3. `lean/Superexponential/Discrete.lean`

Replace every `sorry` in them by a proof, without changing any statement. Check with
`lake env lean Superexponential/Section2/Columns.lean` (and likewise for the others) from
`~/bressan-lean-A/lean`. The files you import (`Moves.lean`, `Outside.lean`, `Inside.lean`,
`Section2.lean`) are being proved by other workers; use their statements as black boxes.

## Notation

`h = hmin n J = n^{-J}`; the column `D` has level `m + 1`, left edge `a`, width
`w = width n J (m + 1)`; its subcolumns `D_i` have width `ℓ = width n J m = w/n` and left edges
`x_i = subLeft n J m a i = a + (i - 1)ℓ`; there are `K = rows n J m = n^(J - m)` rows of squares of
side `ℓ`, and `K ℓ = 1` (`width_mul_rows`). Points are written `pt x y` with `0 < x < 1`; a
generic point has `x, y` off the grid `(h/2)ℤ` (`pt_mem_generic_iff`, with `N = n^J` and
`hmin_mul_pow`). Every point is `pt x y` with `0 ≤ x < 1` (`exists_eq_pt`), and a generic one has
`x ≠ 0` since `0` is on the grid. `x_i`, `ℓ`, `ℓ/2`, `w/2` are on the grid (`onGrid_subLeft`,
`onGrid_width`, `onGrid_width_div_two`), and so is `rowBase ℓ y = ℓ⌊y/ℓ⌋`.

The standing hypotheses `ha : ∃ j : ℕ, a = j * hmin n J` and `haw : a + width n J (m + 1) ≤ 1` give
`0 ≤ a`, `m + 1 ≤ J` (`le_of_width_le_one`), so `n ∣ K`, and `0 ≤ x_i`, `x_i + ℓ ≤ 1` for
`1 ≤ i ≤ n`; for `2 ≤ k ≤ n - 1` also `0 ≤ x_k - ℓ/2` and `x_k + 3ℓ/2 ≤ 1`.

## Part 1: `Columns.lean`

- `rowBase` lemmas: `Int.floor` facts (`Int.floor_le`, `Int.lt_floor_add_one`, `Int.floor_eq_iff`,
  `Int.floor_add_int`).
- `compose_quarterTurns_pt`: the point lies in the square of row `j₀ = (⌊y/ℓ⌋ mod K)` (lower edge
  `j₀ℓ`, and `y ∈ (j₀ℓ + q, j₀ℓ + q + ℓ)` with `q = (⌊y/ℓ⌋ - j₀)ℓ = (⌊y/ℓ⌋ - j₀)/K ∈ ℤ`, since
  `Kℓ = 1`). The moves of the rows `j ≠ j₀` fix it, before and after the turn of row `j₀`, by
  `Move.map_turn_pt_of_not_mem_y` (the turned point is still in row `⌊y/ℓ⌋` modulo `1`), and the
  turn of row `j₀` is `Move.map_turn_pt_of_mem` with `k = q`. Write `List.range K` as
  `List.range j₀ ++ j₀ :: List.range' (j₀ + 1) (K - j₀ - 1)` (`List.range_eq_range'`,
  `List.range'_append`), or prove a general lemma: if one move of a list maps `z` to `z'` and all
  other moves fix both `z` and `z'`, then the list maps `z` to `z'`.
- `compose_halfTurns_pt`: the same, with the block of two quarter turns of row `j₀`: the first
  gives `(b + (r + ℓ - y), r + (x - b))` with `r = rowBase ℓ y`, still in row `r`, and the second
  gives `(2b + ℓ - x, 2r + ℓ - y)`.
- The `_of_not_mem` lemmas: `Move.map_turn_pt_of_not_mem_x` for each move.
- `shiftSub_map_of_mem`: unfold `Move.map`; the point is in the closed column.
- `shiftSub_map_of_not_mem`, `turnSub_fixes`, `prepare_fixes`: write `z = pt x y`; `x` is off the
  grid, so `x ≠ x_i, x_i + ℓ/2, x_i + ℓ`.
- `prepare_stripes` (Figure 1 of the paper): let `z = pt x y` with `x_i < x < x_i + ℓ`. If
  `x < x_i + ℓ/2`, `shift(D_i)` fixes it; if `x > x_i + ℓ/2` it moves it to `pt x (y - w/2)`, and
  `y - w/2 ∈ A_w` iff `y ∉ A_w`. Then `turn(D_i)` turns the square of the row `r = rowBase ℓ y'`
  of the new height `y'`, counterclockwise iff `Int.fract (j₀ ℓ / w) < 1/2` where
  `j₀ = (⌊y'/ℓ⌋ mod K)`; since `w = nℓ`, `n` is even and `n ∣ K`, this holds iff
  `Int.fract (y' / w) < 1/2`, that is iff `y'` lies in `A_w`. The counterclockwise turn gives the
  height `r + (x - x_i)`, in `A_ℓ` iff `x - x_i < ℓ/2`; the clockwise turn gives
  `r + ℓ - (x - x_i)`, in `A_ℓ` iff `x - x_i > ℓ/2`. In all four cases the result lies in `A_ℓ`
  iff `z` lies in `A_w` (`pt_mem_stripes_iff` with `N = rows n J m` for `ℓ` and
  `N = rows n J (m + 1)` for `w`). The new point has abscissa `x_i + (r + ℓ - y')` or
  `x_i + (y' - r)`, in `(x_i, x_i + ℓ)` and off the grid, and height off the grid. A clean way to
  do the parity argument: `Int.fract (u / w) < 1/2 ↔ (⌊u / ℓ⌋ % n) < n / 2` for `w = nℓ`, `n` even.
- `swapSub_pt_of_mem`, `swapSub_pt_of_not_mem` (Figure 4): `swap(D_k)` is five columns of half
  turns, with left edges `x_k - ℓ/2`, `x_k + ℓ/2`, `x_k`, `x_k - ℓ/2`, `x_k + ℓ/2`. Name the
  half columns `P = (x_k - ℓ/2, x_k)`, `Q = (x_k, x_k + ℓ/2)`, `R = (x_k + ℓ/2, x_k + ℓ)`,
  `S = (x_k + ℓ, x_k + 3ℓ/2)`. The half turn of a column with left edge `b` maps
  `(x, y) ↦ (2b + ℓ - x, 2r + ℓ - y)` with `r = rowBase ℓ y`, and `rowBase_reflect` says the new
  height has the same `rowBase`. Tracing the five columns: `S → R → Q → P` and
  `P → Q → R → S` with `x ↦ 2x_k + ℓ - x` and three height reflections, that is one;
  `Q → P → Q` and `R → S → R` come back to themselves (two reflections); points outside
  `[x_k - ℓ/2, x_k + 3ℓ/2]` are not touched. Unfold `swapSub` with `List.flatMap_cons`,
  `compose_append`, and apply `compose_halfTurns_pt` / `compose_halfTurns_pt_of_not_mem` five
  times, with `ring_nf`/`linarith` for the side conditions.

## Part 2: `Image.lean`

`Image.refine_image_stripes` ((a)_w up to a null set). Let `R = compose (refine n J m a)`,
`G = generic h`, `D = column a (a + w)`, `D° = openColumn a (a + w)`, `X = stripes w ∩ D`.
Show `R '' X ∆ (stripes h ∩ D) ⊆ Gᶜ` and conclude with `volume_compl_generic`
(`measure_mono_null`). Facts: `R z ∈ G ↔ z ∈ G` (`refine_mem_generic_iff`), `R` is surjective
(`compose_surjective`), `G ∩ D ⊆ D°` (the lines `x = a`, `x = a + w` are on the grid), `R` maps
`G ∩ D°` to `G ∩ D°` with `R z ∈ stripes h ↔ z ∈ stripes w` (`Inside.refine_stripes`), and a
generic point outside `D` is to the left or to the right of `D`, where `R` fixes it or moves it
vertically (`Outside.refine_fixes_left`, `Outside.refine_shifts_right`), so `R z ∉ D`.
* If `R z ∈ R '' X \ (stripes h ∩ D)` with `z ∈ X`, then `z ∉ G` (else `z ∈ G ∩ D°` and `R z` is in
  `stripes h ∩ D`), so `R z ∉ G`.
* If `y ∈ (stripes h ∩ D) \ R '' X` and `y ∈ G`, write `y = R z`; then `z ∈ G`; `z ∈ D` (else
  `R z ∉ D`); so `z ∈ G ∩ D°`, `z ∈ stripes w`, `z ∈ X`, a contradiction.

## Part 3: `Discrete.lean`

`theorem discrete : Discrete` (Proposition 1.3). Take `C = 23`. Given `n ≥ 1` and `J`, use the
even aspect ratio `n' = 2n` and `ms = refine n' J J 0` (the column `D = 𝕋²` of level `J`, left
edge `0`, width `width n' J J = 1`, `width_self`). Then: `refine_valid`; the cost is at most
`(2n + 23J) · 1 ≤ 23(n + J)` (`totalCost_refine_le`); take `N = n'^J`, so `n^J ≤ N` and
`hmin n' J = 1/N`; `column 0 1 = univ`, `stripes 1 = stripes (width n' J J)`, and
`refine_image_stripes` gives the null symmetric difference. Use the theorems of
`Superexponential/Section2.lean` (not the `Inside.`/`Outside.`/`Image.` versions).

## Declarations to prove

Every declaration with `sorry` in your files, at the time of this task:

- `lean/Superexponential/Section2/Columns.lean`: `compose_halfTurns_pt`, `compose_halfTurns_pt_of_not_mem`, `compose_quarterTurns_pt`, `compose_quarterTurns_pt_of_not_mem`, `lt_rowBase_add`, `prepare_fixes`, `prepare_stripes`, `rowBase_add_intCast_mul`, `rowBase_eq`, `rowBase_le`, `rowBase_reflect`, `shiftSub_map_of_mem`, `shiftSub_map_of_not_mem`, `swapSub_pt_of_mem`, `swapSub_pt_of_not_mem`, `turnSub_fixes`
- `lean/Superexponential/Section2/Image.lean`: `Image.refine_image_stripes`
- `lean/Superexponential/Discrete.lean`: `discrete`

## Rules

These rules apply to every task of General A (`w1-task.md`, `w2-task.md`, `w3-task.md`).

### Where

- Worktree: `~/bressan-lean-A` (branch `lean/superexp-section2`). The Lean package is
  `~/bressan-lean-A/lean`. Run every Lean command from `~/bressan-lean-A/lean` with
  `export PATH="$HOME/.elan/bin:$PATH"` first.
- The paper is `~/bressan-lean-A/paper/bressan.tex`; Section 2 is lines 163–240. Read it.
- The library `lean/Superexponential/` formalizes it. **It imports only Mathlib**: never import
  `Bressan.*`. The old library `lean/Bressan/` formalizes an earlier version of the paper; you may
  read it and copy or adapt code from it (for example `lean/Bressan/TorusArea.lean` has measure
  facts on the torus), but not import it.
- Read first: `lean/Superexponential/Statement.lean` (the torus, `stripes`, `column`, `square`,
  `quarterTurn`, `Move`, `Move.map`, `Move.cost`, `compose`, `totalCost`) and
  `lean/Superexponential/Section2/Defs.lean` (`hmin`, `width`, `rows`, `openColumn`, `generic`,
  `quarterTurns`, `halfTurns`, `subLeft`, `shiftSub`, `turnSub`, `swapSub`, `refine`, `direct`).
  Then `lean/Superexponential/Section2/Moves.lean` (the basic API: points `pt x y`, the grid
  `OnGrid`, single moves, `compose`, the scales) and the file(s) you own.

### What you may change

- Edit **only the files your task names**. Never edit `Statement.lean`, `Defs.lean`,
  `Section2.lean`, or another worker's file.
- **Do not change the statement (name, hypotheses, conclusion) of any declaration that is already
  in your files.** Replace each `sorry` by a proof. You may add helper lemmas (above the lemma that
  uses them) and helper definitions in your own files.
- Other files may still contain `sorry` while you work: use their statements as black boxes. They
  are being proved in parallel.
- If you believe a statement in your file is false or unprovable as stated, do not change it:
  write a line starting with `BLOCKED:` at the top of your report file with the statement, a
  counterexample or the reason, and the fix you propose, and continue with the other lemmas.
  General A reads the reports regularly and will answer in your terminal.

### How to check

- All modules are already built. **Do not run `lake build`** (other workers are editing other
  files of the same package, and a build of their half-edited files would fail or overwrite their
  build products). Check your file with

      cd ~/bressan-lean-A/lean && lake env lean Superexponential/Section2/<YourFile>.lean

  This uses the built versions of the files it imports. If it ever says an imported module is
  missing or out of date, write that in your report and tell General A; do not build it yourself.
- Never run `lake exe cache get`, never clone, never create worktrees, never delete `.lake`.
  The disk has about 6 GB free.
- **Never commit or push.** General A reviews, builds, commits and pushes.
- A finished file has no `sorry`, no `admit`, no new `axiom`, and no errors. Keep lines at most
  100 characters. Avoid `set_option maxHeartbeats` above 400000; if a proof is slow, split it.

### Skills

Use the skills `lean-proof-patterns`, `lean-search-discovery` and `lean-learnings` (invoke them
with the Skill tool). Search Mathlib (`grep -rn` in `~/bressan-lean-A/lean/.lake/packages/mathlib/Mathlib`,
`exact?`, `apply?`, `simp?`) before writing a long proof of a standard fact.

### Report

Write your report to the file your task names, and update it whenever you finish a lemma (so
General A can follow your progress): for each declaration, proved or not; the helper lemmas you
added; anything that was hard or that General A should know; and any `BLOCKED:` line. When every
`sorry` of your task is gone and `lake env lean` shows no errors, write `FINISHED` on the first
line of the report and stop.

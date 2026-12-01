# Task w1 (General A): the basic API `Moves.lean`, then Step 1 `Outside.lean`

Your report file is
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-A/w1-report.md`.
The rules at the end of this file apply.

You own two files, in this order:

1. `lean/Superexponential/Section2/Moves.lean`
2. `lean/Superexponential/Section2/Outside.lean`

Replace every `sorry` in them by a proof, without changing any statement. Check with
`lake env lean Superexponential/Section2/Moves.lean` and
`lake env lean Superexponential/Section2/Outside.lean` (from `~/bressan-lean-A/lean`).
Outside.lean uses the statements of Moves.lean through the built module, so you can start on it
before Moves.lean is finished; do Moves.lean first, since the other workers depend on it.

## Part 1: `Moves.lean`

These are basic facts about `UnitAddCircle = AddCircle (1 : ℝ)` and the moves of `Statement.lean`.

- Coercions: `((x : ℝ) : UnitAddCircle)` is `QuotientAddGroup.mk x`. Look for
  `AddCircle.coe_eq_coe_iff_of_mem_Ico`, `AddCircle.coe_add`, `AddCircle.coe_sub`,
  `AddCircle.coe_neg`, `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_period`, `AddCircle.equivIco`,
  `AddCircle.coe_equivIco_mk_apply` (or similar) in
  `Mathlib/Topology/Instances/AddCircle/Defs.lean`. Two reals have the same image iff they differ
  by an integer (`QuotientAddGroup.eq`, `AddSubgroup.mem_zmultiples_iff`).
- `pt_mem_generic_iff`: `↑x = ↑(k h/2)` iff `x - k h/2 ∈ ℤ`; since `h N = 1`, every integer is
  `(2Nj)(h/2)`, so this happens for some `k` iff `x ∈ (h/2)ℤ`.
- `volume_compl_generic`: `(generic h)ᶜ ⊆ (range f ×ˢ univ) ∪ (univ ×ˢ range f)` with
  `f k = ((k * (h/2) : ℝ) : UnitAddCircle)`, a countable set; the Haar measure on the circle has
  no atoms, and the volume on `TwoTorus` is the product measure (`Measure.prod_prod`,
  `Measure.volume_eq_prod`). See `lean/Bressan/TorusArea.lean` (`lines_null`) for a similar proof.
- `pt_mem_stripes_iff`: `AddCircle.equivIco 1 0 ↑y` is `Int.fract y`, and
  `Int.fract (Int.fract y / h) = Int.fract (y / h)` since `⌊y⌋ / h = ⌊y⌋ N` is an integer.
- `pt_mem_openColumn_iff`, `pt_mem_column_iff`: if `↑t = ↑x` with `t, x ∈ [0, 1)` or in `(0, 1]`
  appropriately, then `t - x` is an integer in `(-1, 1)`, so `t = x`.
- `Move.map_turn_pt_of_mem`: `pt x y ∈ square a₁ a₂ ℓ` via the representative `(x, y - k)`; then
  unfold `quarterTurn` and use that the coercion is additive and `↑(t + k) = ↑t` for `k : ℤ`.
- `Move.map_turn_mem_square`: if `z = (↑p₁, ↑p₂)` with `p` in the open square, the quarter turn is
  `(↑(a₁ + (a₂ + ℓ - p₂)), ↑(a₂ + (p₁ - a₁)))` (ccw) or `(↑(a₁ + (p₂ - a₂)), ↑(a₂ + ℓ - (p₁ - a₁)))`
  (cw), again in the open square.
- `compose_surjective`: every move has an inverse move, `shift α β (-s)` for `shift α β s` and
  `turn a₁ a₂ ℓ (!ccw)` for `turn a₁ a₂ ℓ ccw` (use `Move.map_turn_mem_square`, and
  `quarterTurn (!ccw) c (quarterTurn ccw c z) = z`, by `abel`/`ring` in the group). Then
  `compose ms` has the right inverse `compose (ms.reverse.map inverse)`.
- `Move.map_mem_generic_iff`: for a shift, `z.2 + ↑s` is on the grid iff `z.2` is, since `s` is on
  the grid. For a turn, the quarter turn about `c = (↑(a₁ + ℓ/2), ↑(a₂ + ℓ/2))` sends `z` to
  `(↑(a₁ + a₂ + ℓ) - z.2, ↑(a₂ - a₁) + z.1)` (ccw) or `(↑(a₁ - a₂) + z.2, ↑(a₁ + a₂ + ℓ) - z.1)`
  (cw), and `a₁ + a₂ + ℓ`, `a₂ - a₁` lie on the grid. A point of the circle is `↑(k h/2)` for some
  `k` iff it is in the image of the subgroup `(h/2)ℤ`, which is closed under `±`.
- The scales: `hmin n J = 1/n^J`, `width n J m = n^m h_min`, `rows n J m = n^(J - m)`,
  `subLeft n J m a i = a + (i - 1) width n J m`. These are `field_simp`/`ring`/`pow_add` facts.

## Part 2: `Outside.lean` (Step 1 of the paper: (b)_w and (c)_w)

Read the definition of `refine` (base case and recursion (2.1)) in `Defs.lean`, and Step 1 of the
paper. All proofs are by induction on the level `m` (generalizing `a`).

- A useful first lemma (add it yourself): every move of `refine n J m a` is either a shift
  `shift α β s` with `a ≤ α ≤ β ≤ 1`, `β ≤ α + 1`, `s` a multiple of `h_min/2` (and `α, β` on the
  grid if `a` is), or a turn `turn a₁ a₂ ℓ' ccw` with `a ≤ a₁`, `a₁ + ℓ' ≤ a + width n J m`,
  `0 < ℓ' ≤ 1` and `a₁, a₂, ℓ'` on the grid if `a` is. The shifts are the base-case shifts of
  `[a' + h_min/2, 1]` for subcolumns `a' ≥ a` and the moves `shift(D_i)` of
  `[x_i + ℓ/2, x_i + ℓ] ⊆ [a, a + w]`; the turns are those of `turn(D_i)`, in `[x_i, x_i + ℓ]`, and
  of `swap(D_k)` for `2 ≤ k ≤ n - 1`, in `[x_k - ℓ/2, x_k + 3ℓ/2] ⊆ [a + ℓ/2, a + w - ℓ/2]`. Use
  `List.mem_append`, `List.mem_cons`, `List.mem_flatMap`, `List.mem_reverse`, `List.mem_range`,
  `List.mem_map`. The case `n - 1`, `i + 2 ≤ n - 1`, needs `Nat.cast_sub`.
- From it: `refine_aligned`, `Outside.refine_valid`, `refine_mem_generic_iff`
  (`compose_mem_generic_iff`), `refine_mapsTo` (`compose_mapsTo`: a shift keeps `z.1`, a turn
  maps its square into itself, `Move.map_turn_mem_square`, and `square ⊆ openColumn a (a + w)`,
  `square_subset_openColumn`, and fixes the other points), and `Outside.refine_fixes_left` (no
  move touches a point `(x, y)` with `0 < x < a`; write the point as `pt x y` and use
  `Move.map_shift_pt_of_not_mem` and `Move.map_turn_pt_of_not_mem_x`).
- `Outside.refine_shifts_right`: the base case is one shift of a column that contains the point;
  in the recursion, the moves `shift(D_i)`, `turn(D_i)`, `swap(D_k)` fix a point with
  `a + w < x < 1`, and each of the `n` subsequences `refine(D_i)` moves it down by
  `n ℓ / 2` (induction hypothesis; the point stays to the right of `D_i`), for a total of
  `n · nℓ/2 = nw/2`. Note `width n J (m + 1) = n * width n J m` (`width_succ`).
- `Outside.totalCost_refine_le` ((c)_w): add `totalCost_append`, the costs
  `totalCost (quarterTurns b ℓ K ccw) = K ℓ²`, `totalCost (halfTurns b ℓ K) = 2Kℓ²`, so
  `turn(D_i)` costs `ℓ` and `swap(D_i)` costs `10ℓ` (as `rows * width = 1` for `m ≤ J`), and
  `shift(D_i)` costs `w`. The base case costs `n h_min`. In the recursion the moves other than the
  `refine(D_k)` cost `2w + nℓ + 20(n - 2)ℓ ≤ 23w`, and the `n` sequences `refine(D_k)` cost at most
  `n (n + 23m) ℓ = (n + 23m) w` by induction, so the total is at most `(n + 23(m + 1)) w`. The
  product over `k` is a `List.flatMap` over `(List.range (n - 2)).reverse`; its cost is the sum
  of the costs of its `n - 2` blocks (`List.sum_map_count_...`, or induction on `n - 2`).

When both files are finished (no `sorry`, `lake env lean` clean), write `FINISHED` on the first
line of `w1-report.md` and stop.

## Declarations to prove

Every declaration with `sorry` in your files, at the time of this task:

- `lean/Superexponential/Section2/Moves.lean`: `compose_eq_self`, `compose_mapsTo`, `compose_mem_generic_iff`, `compose_surjective`, `exists_eq_pt`, `hmin_mul_pow`, `hmin_pos`, `le_of_width_le_one`, `Move.map_mem_generic_iff`, `Move.map_shift_fst`, `Move.map_shift_pt_of_mem`, `Move.map_shift_pt_of_not_mem`, `Move.map_turn_mem_square`, `Move.map_turn_of_not_mem`, `Move.map_turn_pt_of_mem`, `Move.map_turn_pt_of_not_mem_x`, `Move.map_turn_pt_of_not_mem_y`, `OnGrid.add`, `onGrid_add_iff`, `onGrid_intCast`, `OnGrid.intCast_mul`, `OnGrid.neg`, `OnGrid.sub`, `onGrid_sub_iff`, `onGrid_subLeft`, `onGrid_sub_left_iff`, `onGrid_width`, `onGrid_width_div_two`, `onGrid_zero`, `openColumn_subset_column`, `pt_add_intCast_left`, `pt_add_intCast_right`, `pt_eq_pt_iff`, `pt_mem_column_iff`, `pt_mem_generic_iff`, `pt_mem_openColumn_iff`, `pt_mem_stripes_add_iff`, `pt_mem_stripes_iff`, `pt_snd_add`, `pt_snd_sub`, `square_subset_openColumn`, `subLeft_one`, `subLeft_self_add_width`, `subLeft_succ`, `volume_compl_generic`, `width_le_one`, `width_mul_rows`, `width_pos`, `width_self`, `width_succ`, `width_succ_div_two`, `width_zero`
- `lean/Superexponential/Section2/Outside.lean`: `Outside.refine_fixes_left`, `Outside.refine_shifts_right`, `Outside.refine_valid`, `Outside.totalCost_refine_le`, `refine_aligned`, `refine_mapsTo`, `refine_mem_generic_iff`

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

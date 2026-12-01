# Task w3 (General A): Steps 2 and 3, `Inside.lean`

Your report file is
`~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-A/w3-report.md`.
The rules at the end of this file apply.

You own one file: `lean/Superexponential/Section2/Inside.lean`. Replace each of its four
`sorry`s by a proof, without changing any statement:

- `Inside.exchange` — the exchange identity (2.2), Step 2 of the paper;
- `Inside.direct_stripes` — the direct order (2.3) maps `A_w ∩ D` to `A_{h_min}` on `D`;
- `Inside.refine_eq_direct_shift` — Step 3: (2.1) and (2.3) differ by vertical shifts by
  multiples of `w/2`;
- `Inside.refine_stripes` — property (a)_w, by induction on the level.

These four statements are frozen copies of statements of `Superexponential/Section2.lean`. Add as
many helper lemmas as you need in `Inside.lean`. Check with
`lake env lean Superexponential/Section2/Inside.lean` from `~/bressan-lean-A/lean`. You import
`Columns.lean` and `Outside.lean` (and `Moves.lean`), which other workers are proving now: use
their statements as black boxes. Read Section 2 of the paper (Steps 2 and 3) first.

## Notation and tools

`h = hmin n J = n^{-J}`; the column `D` has level `m + 1`, left edge `a`, width
`w = width n J (m + 1) = n ℓ` (`width_succ`); its subcolumns `D_i` have width `ℓ = width n J m`
and left edges `x_i = subLeft n J m a i = a + (i - 1)ℓ`, `i = 1, …, n`. Write `ρ_i` for
`refine n J m x_i` (`refine(D_i)`), `S_i = shiftSub n J m a i`, `T_i = turnSub n J m a i`,
`P_i = S_i :: T_i`, `σ_k = swapSub n J m a k`. Then by `Defs.lean`

    refine n J (m + 1) a = P_n ++ ρ_n ++ P_{n-1} ++ [σ_k ++ ρ_k ++ σ_k ++ T_{k-1} for k = n-1, …, 2] ++ ρ_1
    direct n J m a      = [P_i ++ ρ_i for i = n, …, 1]

(the brackets are `List.flatMap` over `(List.range _).reverse`; note
`(List.range (N + 1)).reverse = N :: (List.range N).reverse`, `List.range_succ`,
`List.reverse_append`, `List.flatMap_cons`, `compose_append`, so induction on the number of
blocks peels off the first block made).

Work with generic points: every `z ∈ generic h` is `pt x y` with `0 < x < 1` and `x, y` off the
grid `(h/2)ℤ` (`exists_eq_pt`, `pt_mem_generic_iff` with `N = n^J`, `hmin_mul_pow`; `x ≠ 0`
since `0` is on the grid). Since every `x_i`, `ℓ/2` is on the grid, a generic point is in exactly
one of the open half columns, and never on their edges. `pt_mem_openColumn_iff` converts
membership in `openColumn` into inequalities on `x`.

Black boxes (their statements are in the files):
- (b)_ℓ for the subcolumns: `Outside.refine_fixes_left` (`ρ_i` fixes the points with
  `0 < x < x_i`) and `Outside.refine_shifts_right` (`ρ_i` moves the points with
  `x_i + ℓ < x < 1` down by `nℓ/2 = w/2`), applied with `a := x_i`, level `m`.
- (d)_ℓ: `refine_mapsTo` (`ρ_i` maps `openColumn x_i (x_i + ℓ)` into itself) and
  `refine_mem_generic_iff` (it maps generic points to generic points).
- `prepare_stripes`, `prepare_fixes`, `turnSub_fixes`, `shiftSub_map_of_mem`,
  `shiftSub_map_of_not_mem` (Figure 1, `Columns.lean`).
- `swapSub_pt_of_mem`, `swapSub_pt_of_not_mem` (Figure 4, `Columns.lean`): `σ_k` maps
  `pt x y` with `x ∈ P ∪ S`, `P = (x_k - ℓ/2, x_k)` (right half of `D_{k-1}`),
  `S = (x_k + ℓ, x_k + 3ℓ/2)` (left half of `D_{k+1}`), to
  `pt (2x_k + ℓ - x) (2 rowBase ℓ y + ℓ - y)`, and fixes the other generic points; with
  `rowBase_reflect`, `rowBase_add_intCast_mul` (`w/2 = (n/2)ℓ`, `width_succ_div_two`).
- A vertical shift by a multiple of `w/2` maps `A_h` to itself, since `w/2 = (n/2) n^m h`:
  `pt_mem_stripes_add_iff` with `N = n^J`.

## `Inside.exchange` (Step 2)

Let `2 ≤ k ≤ n - 1` and `z = pt x y` generic.
- `x ∈ S`: `σ_k z ∈ P`, `ρ_k` fixes it (left of `D_k`), and `σ_k` brings it back to `z`
  (formula twice, `rowBase_reflect`). This is the second conjunct.
- `x ∈ P`: `σ_k z = pt x' y'` with `x' ∈ S`; `ρ_k` moves it to `pt x' (y' - w/2)`; `σ_k` gives
  `pt x (y - w/2)` (the shift by `w/2` is a multiple of `ℓ`, so it commutes with the row
  reflection). On the other side `S_{k-1}` moves `z` down by `w/2` (`P` is the right half of
  `D_{k-1}`) and `ρ_k` fixes it.
- Otherwise `σ_k` fixes `z`; `S_{k-1}` fixes `z`; and `ρ_k z` is not in `P ∪ S` (it is `z` if
  `x < x_k`, it is in `D_k` if `z ∈ D_k`, by `refine_mapsTo`, and it is `pt x (y - w/2)` if
  `x > x_k + ℓ`), and is generic, so `σ_k` fixes it.

## `Inside.refine_eq_direct_shift` (Step 3) and `Inside.direct_stripes` ((2.3))

Fix a generic `z ∈ D_j` (`x_j < x < x_j + ℓ`), and let `z₂ = ρ_j (P_j z)`, a generic point of
`D_j` (`prepare_stripes`, `refine_mapsTo`, `refine_mem_generic_iff`). Write `v c z` for the
vertical shift `(z.1, z.2 + ↑(c · w/2))`.

- Direct order (2.3): the blocks `P_i ++ ρ_i` with `i > j` fix `z` (it is outside `D_i` and to its
  left); the block `i = j` gives `z₂`; each block `i < j` moves the current point (in `D_j`, to
  the right of `D_i`) down by `w/2` (`P_i` fixes it, `ρ_i` shifts it). So
  `compose (direct n J m a) z = v (-(j - 1)) z₂`.
- Recursion (2.1): `P_n ++ ρ_n ++ P_{n-1}` then the blocks `B_k = σ_k ++ ρ_k ++ σ_k ++ T_{k-1}`
  for `k = n - 1, …, 2`, then `ρ_1`. By `Inside.exchange`, `B_k` acts on a generic point `u` as
  `T_{k-1} (ρ_k (S_{k-1} u))` if `u` is not in the left half of `D_{k+1}`, and as `T_{k-1} u` if it is.
  Tracing `z ∈ D_j`:
  * `j = n`: `P_n`, `ρ_n` give `z₂ ∈ D_n`; then `P_{n-1}` fixes it, and each later block and `ρ_1`
    fix it or move it down by `w/2` (it is to the right of `D_k` and `D_{k-1}`).
  * `j = n - 1`: `P_n`, `ρ_n` fix `z`; `P_{n-1}` maps it into `D_{n-1}`; block `k = n - 1` applies
    `ρ_{n-1}` (and `S_{n-2}`, `T_{n-2}` fix it), giving `z₂`; later blocks and `ρ_1` fix it or
    shift it by `w/2`. (When `n = 2`, `j = n - 1 = 1` and there are no blocks: `ρ_1` gives `z₂`.)
  * `1 ≤ j ≤ n - 2`: everything before block `k = j + 1` fixes `z`; block `k = j + 1` applies
    `S_j` (`z` is not in the left half of `D_{j+2}`) then `ρ_{j+1}` fixes it (left of `D_{j+1}`)
    and `T_j`: so it applies `P_j`. Block `k = j` (or `ρ_1` if `j = 1`) applies `ρ_j`, giving `z₂`.
    Later blocks and `ρ_1` fix it or move it down by `w/2`.
  So `compose (refine n J (m + 1) a) z = v c₁ z₂` for some integer `c₁`, and
  `refine_eq_direct_shift` follows with `c = c₁ + (j - 1)`.
  It is probably easiest to prove a general lemma: if every block of a list of blocks maps a
  point `u` of `D_j` (generic) to `v c u` for some integer `c`, then so does their concatenation;
  and to apply it to the blocks after `z₂` is reached.
- `Inside.direct_stripes`: from the trace of the direct order and (a)_ℓ for `D_j`:
  `z₂ ∈ A_h ↔ P_j z ∈ A_ℓ ↔ z ∈ A_w` (`prepare_stripes`), and the shift by multiples of `w/2`
  keeps `A_h`. (a)_ℓ is `Inside.refine_stripes` at level `m`: to avoid a circular proof, first
  prove a lemma `direct_stripes_of` that takes (a)_ℓ for all aligned columns of level `m` as a
  hypothesis; prove `Inside.refine_stripes` by induction on `m` using `direct_stripes_of` and
  `Inside.refine_eq_direct_shift`; then `Inside.direct_stripes` from both.
- `Inside.refine_stripes`, base case `m = 0` (`w = h`): `refine` is the shift of
  `[a + h/2, 1]` down by `nh/2`; a generic point of `D` with `x < a + h/2` is fixed, one with
  `x > a + h/2` moves down by `nh/2 = (n/2) h`, which keeps `A_h`. Induction step: as above,
  with `ha`/`haw` for the subcolumns (`x_i = a + (i - 1)ℓ` is a multiple of `h`, and
  `x_i + ℓ ≤ a + w ≤ 1`).

Write the traces as separate lemmas, one per range of `j`, and keep each proof short.

## Declarations to prove

Every declaration with `sorry` in your files, at the time of this task:

- `lean/Superexponential/Section2/Inside.lean`: `Inside.direct_stripes`, `Inside.exchange`, `Inside.refine_eq_direct_shift`, `Inside.refine_stripes`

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

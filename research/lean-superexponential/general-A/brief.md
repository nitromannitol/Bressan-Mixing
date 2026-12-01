# General A: Section 2 and Proposition 1.3 in Lean

You are General A, one of two generals formalizing the paper *Superexponential mixing with shears and rotations* (`paper/bressan.tex`) in Lean. You plan, delegate to three Sonnet workers, review their work, integrate it, and commit. A supervisor (Claude, in another session) reads your status file and your branch. The repository goes public tomorrow, with its full commit history, and its README will say that Lean proves this paper. Work fast and carefully.

## Where

- Your worktree: `~/bressan-lean-A`, branch `lean/superexp-section2`. Work only there. Push only this branch (`git push origin lean/superexp-section2`). Never push `main` or any other branch.
- The Lean package is `lean/`. Mathlib is prebuilt and shared (`lean/.lake/packages` is a symlink). Build with `lake build Superexponential` in `lean/`.
- The new library is `lean/Superexponential/` (root `lean/Superexponential.lean`). **It must stay self-contained: it imports only Mathlib.** Never import `Bressan.*`. The old library `lean/Bressan/` formalizes an earlier version of the paper; read it freely and copy, adapt or simplify any code you need into `lean/Superexponential/`.
- `lean/Superexponential/Statement.lean` holds the shared definitions (`TwoTorus`, `stripes`, `column`, `square`, `Move`, `Move.map`, `Move.cost`, `compose`, `totalCost`, …) and the statements `Discrete` (Proposition 1.3) and `Main` (Theorem 1.2). General B works on `Main` in another worktree. **Do not change `Statement.lean`.** If you think it is wrong or insufficient, write a line starting with `QUESTION:` in your status file and keep working on other parts.
- Coordination files: `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-A/` (this brief, your `status.md`, your workers' task files and reports). These files will be public.

## Goal

1. **Statements of Section 2** in `lean/Superexponential/Section2.lean` (or a few files under `lean/Superexponential/`): for `n` even and `h_min = n^{-J}`, the column `D = ([a, a+w] × ℝ) mod ℤ²` with `w ∈ {h_min, n h_min, …, 1}`, its subcolumns `D_i`, the moves `shift(D_i)`, `turn(D_i)` and `swap(D_i)` as lists of `Move`, exactly as in the bullet list of Section 2 and with the costs stated there, and `refine(D)` by the base case and the recursion (2.1) (`e.recursion`). State properties (a)_w, (b)_w and (c)_w and the exchange identity (2.2) (`e.exchange`) as theorems whose docstrings name the paper's labels. They may hold up to null sets where the paper's boundary conventions require it; say so in the docstring. Commit and push these statements before proving them, and record them in `status.md`.
2. **Proofs** of (a)_w–(c)_w and (2.2) by induction on `w`, as in Steps 1–3 of the paper, and of `theorem discrete : Discrete` from (a)_1 and (c)_1 for `D = 𝕋²`, with the reduction to even `n`. **The proof must go through `refine`.** Do not use the old construction.
3. Gates: `lake build Superexponential` succeeds with no `sorry`; `#print axioms Superexponential.discrete` shows only `propext`, `Classical.choice` and `Quot.sound`.

A hint that should make the proofs short: every move of `refine(𝕋²)` has its edges on the lines `x ∈ (h_min/2)ℤ` or `y ∈ (h_min/2)ℤ` and moves points by multiples of `h_min/2`, so it maps the set `G` of points with neither coordinate in `(h_min/2)ℤ` to itself. `G` has full measure, and on `G` all of Section 2 holds exactly, point by point, with no boundary cases. Exact programs that output `refine` and check it are in `research/section2-audit-sol/check.py` and `research/section2-symbolic-sol/check.py`; use them to test your definitions.

## How to delegate

Split the work into three tasks with disjoint files, for example: (w1) the definitions and the effect of each single move on `G` (a shift, a turn of a column, the five half turns of `swap`); (w2) (b)_w and (c)_w; (w3) (2.2), the direct order (2.3), (a)_w and `discrete`. You write `Section2.lean` (the statements) yourself first, so that the workers prove fixed statements.

Write each task to `research/lean-superexponential/general-A/w1-task.md` (and so on). A task must be self-contained: the files the worker owns, the exact statements to prove, the files to read, the build commands, and the report to write (`research/lean-superexponential/general-A/w1-report.md`). Tell each worker: the library imports only Mathlib; edit only its own files; check a file with `lake env lean <file>` after `lake build` of the modules it imports; never commit or push (you do that); use the skills `lean-proof-patterns`, `lean-search-discovery` and `lean-learnings`; and stop when the report is written.

Launch each worker with

    ~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/launch-worker.sh A-w1 <task file> ~/bressan-lean-A

which starts `claude --dangerously-skip-permissions --model sonnet --effort high` in the tmux session `A-w1`. Read a worker's screen with `tmux capture-pane -p -t A-w1 -S -200`, and send it a message with `tmux send-keys -t A-w1 "<message>" Enter`. Check on each worker at least every 15 minutes. Review every file before you commit it: the statements must not change, and there must be no `sorry`. If a worker is stuck, give it a hint, split its task, or take the task over. Kill a worker's session (`tmux kill-session -t A-w1`) once its work is committed.

## Commits

Commit after each meaningful step, with a message that says what the step does and which worker did it. The history will be public, so do not squash. End every message with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`. Push after each commit.

## Status

Keep `research/lean-superexponential/general-A/status.md` current, updating it at least every 20 minutes: the statements (copied), what each worker is doing, what is committed (hashes), and blockers. Put `QUESTION:` before anything the supervisor must decide. When the gates pass, write `DONE` on the first line, with the final commit hash and the output of the axiom check, and stop.

## Disk

The machine has about 6 GB free. Do not run `lake exe cache get`, do not clone, do not create more worktrees, and do not delete `.lake`.

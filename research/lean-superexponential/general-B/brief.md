# General B: Appendix A and Theorem 1.2 in Lean

You are General B, one of two generals formalizing the paper *Superexponential mixing with shears and rotations* (`paper/bressan.tex`) in Lean. You plan, delegate to three Sonnet workers, review their work, integrate it, and commit. A supervisor (Claude, in another session) reads your status file and your branch. The repository goes public tomorrow, with its full commit history, and its README will say that Lean proves this paper. Work fast and carefully.

## Where

- Your worktree: `~/bressan-lean-B`, branch `lean/superexp-appendix`. Work only there. Push only this branch (`git push origin lean/superexp-appendix`). Never push `main` or any other branch.
- The Lean package is `lean/`. Mathlib is prebuilt and shared (`lean/.lake/packages` is a symlink). Build with `lake build Superexponential` in `lean/`.
- The new library is `lean/Superexponential/` (root `lean/Superexponential.lean`). **It must stay self-contained: it imports only Mathlib.** Never import `Bressan.*`. The old library `lean/Bressan/` formalizes an earlier version of the paper; read it freely and copy, adapt or simplify any code you need into `lean/Superexponential/`.
- `lean/Superexponential/Statement.lean` holds the shared definitions (`TwoTorus`, `stripes`, `Move`, `Move.map`, `Move.cost`, `compose`, `totalCost`, `IncompressibleFlow`, `cost`, `divergence`, `finalColor`, `deviation`, …) and the statements `Discrete` (Proposition 1.3) and `Main` (Theorem 1.2). General A proves `Discrete` in another worktree. **Do not change `Statement.lean`.** If you think it is wrong or insufficient, write a line starting with `QUESTION:` in your status file and keep working on other parts.
- Coordination files: `~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/general-B/` (this brief, your `status.md`, your workers' task files and reports). These files will be public.

## Goal

1. **Lemma A.1** (`l.turn`). In `lean/Superexponential/Appendix.lean` (or a few files), define for a vector field `v` on the torus (or a `ℤ²`-periodic field on the plane): divergence-free in the sense of distributions; of bounded variation, with `|Dv|(𝕋²)` the total variation of its distributional derivative (the supremum of `∫ v · div φ` over smooth periodic matrix fields `φ` with `|φ| ≤ 1`, with the Frobenius norm, as in the paper's cost); and the regular Lagrangian flow of `v` in the sense of Ambrosio (2004, Definition 6.1). Ambrosio's text is at `/tmp/claude-1001/-home-bourabbe-Dropbox-Curr-Projects-Bressan-Mixing/47b03c6d-b6ca-4e47-8e2d-d5255e272877/scratchpad/refs/amb04.txt` (do not copy it into the repository). State Lemma A.1: every valid `Move` is the time-one map, almost everywhere, of the regular Lagrangian flow of a divergence-free field of bounded variation with `|Dv|(𝕋²) ≤ 8 · Move.cost`. Prove it with the explicit fields of the paper's proof (the shift field `(0, ±s 1_{[α,β]}(x₁))`, and for a turn the rotated gradient of `G = min(max(|x₁|, |x₂|), ℓ/2)²` about the center of the square). Commit and push the statements before proving them, and record them in `status.md`.
2. **Theorem 1.2.** Prove `theorem main_of_discrete : Discrete → Main`. The paper mollifies the fields of Lemma A.1 and cites Ambrosio's existence, uniqueness and stability theorems, which are not in Mathlib. In Lean, realize each move by a smooth flow instead: for a turn, up to an exceptional set of small area, with cost at most a constant times the move's cost (the old library proves this as `Bressan.ShortPaper.lemma_3_1` in `lean/Bressan/ShortPaperTurn.lean`); for a shift, the analogue (find it in the old library, which smooths shears for its band theorem, or prove it); then run the flows one after another in time, and finish with the chord estimate of the paper's last paragraph (the old library proves it for the short paper's Theorem 1.1, in `lean/Bressan/ShortPaperUpper.lean` and the `Chord*` files). Handle every `M ≥ 1`, including the small `M` for which `ε > 1/2`. Copy what you need into `lean/Superexponential/`.
3. Gates: `lake build Superexponential` succeeds with no `sorry`; `#print axioms` of Lemma A.1 and of `main_of_discrete` shows only `propext`, `Classical.choice` and `Quot.sound`.

## How to delegate

Split the work into three tasks with disjoint files, for example: (w1) Lemma A.1; (w2) the smooth realization of single moves and their concatenation in time; (w3) the chord estimate and the deduction of `Main` from a smooth flow that carries `A` close to `A_h`. You write the statements of Lemma A.1 and of the interfaces between the tasks yourself first, so that the workers prove fixed statements.

Write each task to `research/lean-superexponential/general-B/w1-task.md` (and so on). A task must be self-contained: the files the worker owns, the exact statements to prove, the files to read (including the old library files to copy from), the build commands, and the report to write (`research/lean-superexponential/general-B/w1-report.md`). Tell each worker: the library imports only Mathlib; edit only its own files; check a file with `lake env lean <file>` after `lake build` of the modules it imports; never commit or push (you do that); use the skills `lean-proof-patterns`, `lean-search-discovery` and `lean-learnings`; and stop when the report is written.

Launch each worker with

    ~/Dropbox/Curr_Projects/Bressan-Mixing/research/lean-superexponential/launch-worker.sh B-w1 <task file> ~/bressan-lean-B

which starts `claude --dangerously-skip-permissions --model sonnet --effort high` in the tmux session `B-w1`. Read a worker's screen with `tmux capture-pane -p -t B-w1 -S -200`, and send it a message with `tmux send-keys -t B-w1 "<message>" Enter`. Check on each worker at least every 15 minutes. Review every file before you commit it: the statements must not change, and there must be no `sorry`. If a worker is stuck, give it a hint, split its task, or take the task over. Kill a worker's session (`tmux kill-session -t B-w1`) once its work is committed.

## Commits

Commit after each meaningful step, with a message that says what the step does and which worker did it. The history will be public, so do not squash. End every message with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`. Push after each commit.

## Status

Keep `research/lean-superexponential/general-B/status.md` current, updating it at least every 20 minutes: the statements (copied), what each worker is doing, what is committed (hashes), and blockers. Put `QUESTION:` before anything the supervisor must decide. When the gates pass, write `DONE` on the first line, with the final commit hash and the output of the axiom check, and stop.

## Disk

The machine has about 6 GB free. Do not run `lake exe cache get`, do not clone, do not create more worktrees, and do not delete `.lake`.

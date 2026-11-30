# Task: Section 2 as a direct, bottom-up recursive algorithm

You are working in the folder `research/recursive-section2-sol/` of the repository `Bressan-Mixing`; the repository root is `../..`. Write only in this folder. Do not modify the paper or any other file. (Another agent works in `../recursive-section2/` on a related task; do not write there.)

Read first: `../../paper/bressan.tex` (Section 2 proves Proposition 1.2 with the multiscale construction, and Section 1.1 explains it), `../../paper/AGENT-GUIDE.md` (decisions and notation), and the author's style guide `~/Dropbox/writing-style.md`.

## What the author wants

Simplify Section 2 and make it more direct, as a computer-science, bottom-up recursion. In the author's words:

> If you have the algorithm that goes from scale ε to 1, the same algorithm, scaled down by a factor n, goes from ε/n to 1/n. Then you just interleave it with the top-level swaps and rotations.

The construction should read like a recursive procedure, built from level J − 1 to level J. Its correctness and its cost should follow by induction on J, in a few short sentences. It must be unambiguous, it must have no pedantic detail, and an advanced undergraduate must be able to write out every detail.

## A draft recursion to start from (check it; simplify it further if you can)

Let n ≥ 8 be a multiple of four and ε = n^{−J}. The shifts of the line are global: at each odd multiple t of ε/8 in (0,1), shift (t,1) × (R/Z) down by nε/4. The swaps and turns T_J are attached to positions of the line, with T_0 empty, and T_J consists of:

1. **Top level.** For each column C = [e − 1/n, e) × (R/Z) of width 1/n, with right half R and P = [e + 1/n, e + 3/(2n)) × (R/Z): at e + 3/(4n), swap R and P; at e + 1/(4n), swap them back, or shift R down by 1/2 if e > 1 − 2/n; then turn C.
2. **Copies.** In each column C of width 1/n, a copy of T_{J−1} scaled by 1/n in both directions and repeated with vertical period 1/n. A move of T_{J−1} at position t is made at position e − 1/n + t/n.

Ψ_J makes the shifts of the line and the moves of T_J in decreasing order of position. Why it should work:

- **Line shifts.** The global line shifts, restricted to the positions of the copy in C, are the scaled line shifts of Ψ_{J−1}, since 1/n is an even multiple of ε/8.
- **Order.** C's top level ends at e + 1/(4n) with A_{1/n} on C, before the copy's first move at e + 1/(4n²). By induction, the copy then carries A_{1/n} to A_ε on C.
- **Commuting.** While C_k is between its swaps, the line is in C_{k+1}, whose set and remaining moves are invariant under vertical translation by 1/n. So the swap's exchange of the halves of each square of side 2/n commutes with them.
- **R and P untouched.** Copies are confined to their columns, and P lies in C_{k+2}, whose copy has finished. So only the line shifts act on R and P between the swaps, and they move the right half down by 1/2.
- **Finished regions.** To the right of the line everything is A_ε except the strips P, and the line shifts move by multiples of ε.
- **Cost.** cost(T_J) = cost(T_{J−1}) + at most 19, so the total is at most 2n + 19J.

Questions to settle:
- Can the recursion be stated more simply? For example, can the line shifts become part of the recursion, or can the positions be avoided by stating the order of the moves directly?
- Is "repeated with vertical period 1/n" the cleanest way to place the copies?
- What is the shortest complete proof by induction?

## What to deliver

1. `section2.tex`: a complete draft of Section 2 in this form: the recursive algorithm, then the proof of correctness and of the cost by induction on J. Use the paper's notation and the author's style, and keep Figures 4 and 5 (`figures/swap.pdf`, `figures/scales.pdf`) if they still fit.
2. `check.py`: an exact grid computation for n = 4 and J = 1, 2, 3 that builds Ψ_J by the recursion and asserts that the result is A_ε (compare `_construction` in `../../paper/figures/make_figures.py`), with the costs printed.
3. `RESULT.md`: what you verified, what you changed and why, and any remaining doubt. Do not claim more than you verified.

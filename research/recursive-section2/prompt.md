# Task: Section 2 of the paper as a bottom-up recursion

You are working in the folder `research/recursive-section2/` of the repository `Bressan-Mixing`; the repository root is `../..`. Write only in this folder. Do not modify the paper or any other file.

Read first: `../../paper/bressan.tex` (the paper; Section 2 proves Proposition 1.2 with the multiscale construction), `../../paper/AGENT-GUIDE.md` (decisions and notation), and the author's style guide `~/Dropbox/writing-style.md`. The model for describing a construction and proving it is Section 5 of `~/Dropbox/Curr_Projects/Stationary harmonic functions/paper/stationary-harmonic.tex`.

## The author's idea

> It should be a bottom-up recursion. If you have the algorithm that goes from scale ε to 1, the same algorithm, scaled down by a factor n ≈ log(1/ε), goes from ε/n to 1/n. Then you just interleave it with the top-level swaps and rotations.

## A proposed recursion (check it; do not trust it)

Let n ≥ 8 be a multiple of four and ε = n^{−J}. Keep the shifts of the line global: at each odd multiple t of ε/8 in (0,1), shift (t,1) × (R/Z) down by nε/4. Define the swaps and turns T_J recursively, each attached to a position of the line, with T_0 empty. T_J consists of:

1. **Top level.** For each column C = [e − 1/n, e) × (R/Z) of width 1/n, with right half R and P = [e + 1/n, e + 3/(2n)) × (R/Z): at e + 3/(4n), swap R and P; at e + 1/(4n), swap them back, or shift R down by 1/2 if e > 1 − 2/n; then turn C.
2. **Copies.** In each column C of width 1/n, a copy of T_{J−1} scaled by 1/n in both directions, placed in C and repeated with vertical period 1/n. A move of T_{J−1} at position t is made at position e − 1/n + t/n.

Ψ_J makes the shifts of the line and the moves of T_J in decreasing order of position. The claims to verify:

- **Positions.** The global shifts of the line, restricted to the positions of the copy in C, are exactly the shifts of the line of Ψ_{J−1}, scaled. Also, 1/n is an even multiple of ε/8.
- **Order.** The top level of C is finished, with A_{1/n} on C, before the copy in C makes its first move. The copy in C_{k+2} is finished before the first swap of C_k.
- **Commuting.** While C_k is between its swaps, the line is in the gap C_{k+1}. Everything in C_{k+1}, its current set and its remaining moves, is invariant under vertical translation by 1/n. So the exchange of the two halves of each square of side 2/n in the gap commutes with the copy running in C_{k+1}. This should replace the old argument that "no narrower column is between its swaps".
- **Correctness by induction on J.** Ψ_{J−1} carries A to A_{n^{−(J−1)}}, so the scaled copy carries A_{1/n} on C to A_ε on C.
- **Cost by induction.** The turns and direct shifts of T_J cost those of T_{J−1} plus about 19, so the total is 2n + 19J. The copies are confined to their columns, so each copy's last two columns of each width shift directly. The current paper's construction lets inner columns use strips across column boundaries and costs 2n + 17J + 3; the recursive one is slightly different and slightly more expensive, which is fine for Proposition 1.2.

## What to deliver

1. `section2.tex`: a complete draft of Section 2 in this recursive form, in the paper's notation and in the author's style. It should contain the algorithm, described recursively and unambiguously, and a proof of correctness and of the cost by induction on J, crisp enough that an advanced undergraduate can write out every detail, and with no pedantic detail. Keep Figures 4 and 5 (`figures/swap.pdf`, `figures/scales.pdf`) if they still fit, and say if a different figure would help.
2. `check.py`: an exact grid computation of Ψ_J for n = 4 and J = 1, 2, 3 that asserts that the result is A_ε and checks the cost formula, in the style of `_construction` in `../../paper/figures/make_figures.py`. Note that n = 4 < 8: say what changes.
3. `RESULT.md`: what you verified, what you changed from the proposed recursion and why, and any remaining doubt. Do not claim more than you verified.

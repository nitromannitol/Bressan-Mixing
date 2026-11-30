# Task: audit Section 2 of the paper

You are working in the folder `research/section2-audit-sol/` of the repository `Bressan-Mixing`; the repository root is `../..`. Write only in this folder. Do not modify the paper or any other file.

Read `paper-snapshot.tex` and `paper-snapshot.pdf` in this folder: a snapshot of the paper *Superexponential mixing with shears and rotations* (the figures it includes are in `../../paper/figures/`). Section 1 states Proposition 1.3 and explains the construction; Section 2 proves Proposition 1.3; Appendix A deduces Theorem 1.2 from it.

Audit Section 2, the proof of Proposition 1.3, including Figures 4 and 5 and their captions, as a careful referee. Check in particular:

1. **Correctness.** Every claim, every step and every inequality, including the base case, the induction, the identity (2.2), the comparison with (2.3), and the cost bound. Check that the definitions of the moves (shift, turn, swap) and of refine(D) are exactly right: positions, directions, distances, the order of the product, and the edge cases (for example n = 2, the columns at the ends, the width h_min).
2. **Unambiguity.** Every statement and definition must have exactly one reading. Flag every symbol that is undefined, defined twice, or used with two meanings, in Section 2 or between Section 2 and the rest of the paper (Proposition 1.3, Section 1, Appendix A).
3. **Consistency with the figures.** Figures 4 and 5 and their captions must agree with the text, and Figure 1, which the text cites for shift and turn.
4. **Programmability.** The authors want a reader to be able to write, from Section 2 alone, a short program that outputs the construction. Write `check.py` from the text of Section 2 only, and run it on several n and J: it should check exactly, on grids, that refine(T^2) carries A to A_{h_min} and that the cost is at most n + 23J. Report anything you had to guess.

Do not report style preferences or pedantic details that a careful reader fills in at once; report errors, gaps, ambiguities and inconsistencies.

Write `AUDIT.md` in this folder. Its first line must be exactly `VERDICT: no errors` or `VERDICT: errors found`. Then list every issue, most serious first, each with its location (page, line or equation number) and the exact current text and the exact replacement text. End with what you checked and how (`check.py` and its output).

# Task: a symbolic Section 2

You are working in the folder `research/section2-symbolic-sol/` of the repository `Bressan-Mixing`; the repository root is `../..`. Write only in this folder. Do not modify the paper or any other file.

Read first: `paper-input.tex` in this folder, a snapshot of the paper *Superexponential mixing with shears and rotations* (Section 1 explains the multiscale construction, Section 2 proves Proposition 1.3, and the figures it includes are in `../../paper/figures/`), and the author's style guide `~/Dropbox/writing-style.md`.

## What the authors want

Rewrite Section 2, the proof of Proposition 1.3, in the vision of the second author, William Cooperman. In his words:

> the main idea is just
> we recursively construct sequences of moves S(n, J) with the property that (1) they mix down to scale n^{-J} (2) they do it at the fast rate we want (3) the action on the right half of the torus for the last half of steps is to do a shift of 1/2 vertically
> then you build S(n, J+1) by first mixing one column naively to get started, and then just take n copies of S(n, J) and interleave them with the column swaps
> sorry my point with all this is
> we should be able to write a not-too-big formula for S(n, J+1) in terms of S(n, J)
> no big paragraphs
> just formula

> if we get this right i think everything is just symbolic
> at least that's what i want
> it should be quick to read the paper and write a computer program by hand that outputs the construction
> if people can do that i will be happy

He also noted that every time the construction turns squares, it turns every square of a whole column, so its cost scales with the area of the column; moves of this kind may be defined in Section 2 (not in the introduction).

Treat his description as a guide, not as a specification: check every property you use, and change it where it is not exactly right. Proposition 1.3, Sections 1 and the appendix stay as they are.

## Deliverables (all in this folder)

1. `section2.tex`: the new Section 2, a drop-in replacement for the section `\section{Proof of Proposition~\ref{p.discrete}}` of `paper-input.tex`, in the paper's style: plain active English, no proof environment, steps of the form "Step k. We show that ...", figures only where they help (you may reuse or change the existing ones; say which). It must be unambiguous and complete, with no pedantic detail.
2. A short program, written only from your `section2.tex` as a reader would write it, that outputs the construction and checks exactly on grids, for several n and J, that it carries A to the stripes of period n^{-J} at the cost you claim.
3. `paper.tex`: `paper-input.tex` with your Section 2 in place, compiled without errors or warnings (build outside Dropbox and copy the PDF here).
4. `RESULT.md`: at most one page: the formula, what you checked, the page count of your Section 2 compared with the current one, and anything in the authors' description that you had to change.

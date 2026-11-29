# The arXiv paper: *Mixing with shears and rotations*

**This folder holds the paper we are writing for submission to arXiv.** It is a short paper by Ahmed Bou-Rabee and William Cooperman. The papers in [`../proofs/`](../proofs/) are the longer record of all the results.

| File | Contents |
| --- | --- |
| [`bressan.pdf`](bressan.pdf) | the paper (10 pages) |
| [`bressan.tex`](bressan.tex) | its LaTeX source |
| [`figures/`](figures/) | Figures 1–7 (`flow.pdf`, `refine.pdf`, `rows.pdf`, `parking.pdf`, `schedule.pdf`, `exchange.pdf`, `turn.pdf`) and the script `make_figures.py` that draws them. Figures 1–3 are computed exactly by [`../proofs/figures/construction.py`](../proofs/figures/construction.py). |

Build: `latexmk -pdf -outdir=/tmp/bressan-build bressan.tex && cp /tmp/bressan-build/bressan.pdf .`
Figures: `python3 figures/make_figures.py` (needs numpy and matplotlib).

## Contents

1. **Introduction.** Bressan's Conjecture 1, in his definitions. Theorem 1.1: a smooth incompressible flow of cost of order log(1/ε)/log log(1/ε) mixes the lower half of the torus up to scale ε, both in every ball of radius ε and in the H⁻¹ norm. Section 1.2, *Two moves and one sweep*, gives the construction as short lists with pictures: the two moves (shifts and turns) and their three effects on stripes, the trivial way and why it is too expensive, then the sweep. It states the discrete construction (Proposition 1.2). Theorem 1.3: among compositions of turns and vertical shears, this order is optimal.
2. **The sweep.** The algorithm, as a list of moves, and the proof of Proposition 1.2.
3. **Optimality for turns and vertical shears.** The proof of Theorem 1.3.
4. **Appendix A. Smooth flows.** Lemma A.1: each shift and each turn is made by a smooth flow of comparable cost, after the rotating fields of Yao and Zlatoš. Then the proof of Theorem 1.1 from Proposition 1.2.

## Before submission

- Every statement and proof will be checked by an independent referee session against this text.

The Lean formalization in [`../lean/`](../lean/README.md) is in `Bressan.ShortPaper` (`Challenge.lean`).

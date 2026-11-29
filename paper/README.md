# The arXiv paper: *Mixing with shears and rotations*

**This folder holds the paper we are writing for submission to arXiv.** It is a short paper by Ahmed Bou-Rabee and William Cooperman. The papers in [`../proofs/`](../proofs/) are the longer record of all the results.

| File | Contents |
| --- | --- |
| [`bressan.pdf`](bressan.pdf) | the paper (9 pages) |
| [`bressan.tex`](bressan.tex) | its LaTeX source |
| [`figures/`](figures/) | Figures 1–6 (`flow.pdf`, `moves.pdf`, `refine.pdf`, `scales.pdf`, `rows.pdf`, `sweep.pdf`) and the script `make_figures.py` that draws them. Figures 1 and 4 are computed exactly by [`../proofs/figures/construction.py`](../proofs/figures/construction.py). |

Build: `latexmk -pdf -outdir=/tmp/bressan-build bressan.tex && cp /tmp/bressan-build/bressan.pdf .`
Figures: `python3 figures/make_figures.py` (needs numpy and matplotlib).

## Contents

1. **Introduction.** Bressan's Conjecture 1, in his definitions. Theorem 1.1: a smooth incompressible flow of cost of order log(1/ε)/log log(1/ε) mixes the lower half of the torus up to scale ε, both in every ball of radius ε and in the H⁻¹ norm. Section 1.2 gives the construction as short lists with pictures: the two moves (shifts and turns) and their three effects on stripes, the trivial way and why it is too expensive, then the sweep. It states the discrete construction (Proposition 1.2). Theorem 1.3: carrying A to stripes of period h by shifts and turns costs at least c log(1/h)/log log(1/h), so Proposition 1.2 is sharp.
2. **Proof of Proposition 1.2.** The construction, forward in time, as a list of moves at given positions of the line, and its proof.
3. **Proof of Theorem 1.3.** Two points half a period apart, followed through the moves.
4. **Appendix A. Smooth flows and the mixing scale.** Lemma A.1, each move by a smooth flow of comparable cost (after Yao and Zlatoš); the proof of Theorem 1.1; Proposition A.2, the lower bound for mixing up to scale ε, which the Lean proves for turns and shears in both directions.

## Before submission

- Every statement and proof will be checked by an independent referee session against this text.

The Lean formalization in [`../lean/`](../lean/README.md) is in `Bressan.ShortPaper` (`Challenge.lean`).

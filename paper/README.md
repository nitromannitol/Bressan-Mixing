# The arXiv paper: *Superexponential mixing with shears and rotations*

**This folder holds the paper we are writing for submission to arXiv.** It is a short paper by Ahmed Bou-Rabee and William Cooperman. The papers in [`../proofs/`](../proofs/) are the longer record of all the results.

| File | Contents |
| --- | --- |
| [`bressan.pdf`](bressan.pdf) | the paper (8 pages) |
| [`bressan.tex`](bressan.tex) | its LaTeX source |
| [`AGENT-GUIDE.md`](AGENT-GUIDE.md) | how to edit the paper: its structure, notation, the authors' writing rules, and open items |
| [`figures/`](figures/) | Figures 1–5 (`refine.pdf`, `naive.pdf`, `shared.pdf`, `swap.pdf`, `scales.pdf`) and the script `make_figures.py` that draws them. Figures 2, 3 and 5 are computed exactly with [`../proofs/figures/construction.py`](../proofs/figures/construction.py); Figure 4 is a schematic of one swap. |

Build: `latexmk -pdf -outdir=/tmp/bressan-build bressan.tex && cp /tmp/bressan-build/bressan.pdf .`
Figures: `python3 figures/make_figures.py` (needs numpy and matplotlib).

## Contents

1. **Introduction.** Bressan's Conjecture 1, in his definitions. Theorem 1.1: a smooth incompressible flow of cost of order log(1/ε)/log log(1/ε) mixes the lower half of the torus up to scale ε, both in every ball of radius ε and in the H⁻¹ norm. Right after it: the two moves (shifts and turns), a direct but suboptimal attempt, the multiscale construction, in which one moving line makes the shifts of all the steps, and Proposition 1.2. Theorem 1.3: carrying A to stripes of period ε by shifts and turns costs at least c log(1/ε)/log log(1/ε), so Proposition 1.2 is sharp.
2. **Proof of Proposition 1.2.** The construction as an algorithm (moves made as a vertical line reaches given positions), a figure of one swap, a figure of one column, and a proof in three steps: cost, locality, and comparison with the direct attempt.
3. **Proof of Theorem 1.3.** Two points half a period apart, followed through the moves.
4. **Appendix A. Smooth flows and the mixing scale.** Lemma A.1, each move by a smooth flow of comparable cost (standard, sketched); the proof of Theorem 1.1; Proposition A.2, the lower bound for mixing up to scale ε.

## Before submission

- Every statement and proof will be checked by an independent referee session against this text.

The Lean formalization in [`../lean/`](../lean/README.md) is in `Bressan.ShortPaper` (`Challenge.lean`).

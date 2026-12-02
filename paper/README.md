# The paper: *Superexponential mixing with shears and rotations*

This folder holds the paper by Ahmed Bou-Rabee and William Cooperman, which will be posted to arXiv. The authors wrote it; the agent-generated papers in [`../proofs/`](../proofs/) are separate.

| File | Contents |
| --- | --- |
| [`bressan.pdf`](bressan.pdf) | the paper (7 pages) |
| [`bressan.tex`](bressan.tex) | its LaTeX source |
| [`figures/`](figures/) | the figures and the script `make_figures.py` that draws them |
| [`AGENT-GUIDE.md`](AGENT-GUIDE.md) | the notes that the agents who helped with typesetting and wording worked from |

The paper uses five figures: `refine.pdf` (Figure 1), `naive.pdf` (Figure 2), `shared.pdf` (Figure 3), `moves-exchange.pdf` (Figure 4) and `formula.pdf` (Figure 5). Figures 2, 3 and 5 are computed exactly on grids of cells, and the script checks them; Figures 1 and 4 are schematics. The other files in `figures/` belong to earlier drafts.

Build: `latexmk -pdf -outdir=/tmp/bressan-build bressan.tex && cp /tmp/bressan-build/bressan.pdf .`
Figures: `python3 figures/make_figures.py` (needs numpy and matplotlib).

## Contents

1. **Introduction.** Bressan's Conjecture 1.1. Theorem 1.2: for every $M\geq1$, a smooth divergence-free field of cost at most $CM$ mixes the lower half $A$ of the torus at scale $e^{-M\log M}$. The two moves (shifts and turns), a direct but suboptimal construction, and the multiscale construction, in which one moving line makes the shifts of all the steps. Proposition 1.3: shifts and turns of total cost $C(n+J)$ carry $A$ to stripes of period at most $n^{-J}$. Prior work, the formalization, and the use of artificial intelligence.
2. **Proof of Proposition 1.3.** The construction as a recursion (2.1) on the width of the columns, with the properties $(a)_w$–$(c)_w$, proved by induction on the width; the exchange (2.2) and the sequence (2.3).
3. **Appendix A. Mollification.** Lemma A.1: each shift and each turn is the time-one map of the regular Lagrangian flow of a divergence-free field of bounded variation. The proof of Theorem 1.2 from Proposition 1.3, by mollification and Ambrosio's theorems.

## Formalization

The library [`../lean/Superexponential`](../lean/Superexponential) proves every numbered result of the paper and the claims of Section 2 in Lean; [`../lean/README.md`](../lean/README.md) says how each Lean statement reads.

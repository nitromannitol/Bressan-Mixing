# Figures

The figures of the AI-generated paper *A counterexample to Bressan's mixing conjecture* ([LaTeX](../../history/proofs/sweeping-parallel-bands.tex)), an earlier version of the construction of [the paper](../../paper/bressan.pdf), now kept in `history/proofs`. Figures 1-3 use $B=8$ and $J=2$, and Figure 4 uses $p=4$.

| File | Contents |
| --- | --- |
| `flow.pdf` | Figure 1: the image of $A_1$ under the inverse of the composition of the maps of Section 3 with labels larger than $t$, for six values of $t$ |
| `refine.tex` | Figure 2, in TikZ: identity (1) in one period of a column, in the direction of the flow |
| `exchange.tex` | Figure 3, in TikZ: the exchange $E_I$ in the plane of positions $x$ and labels $t$, to scale |
| `turn.tex` | Figure 4, in TikZ: the level curves of $H$ in Lemma 4 |
| `flow.png`, `refine.png`, `exchange.png` | Figures 1-3 for the README of the repository |
| `construction.py` | Checks the statements behind the figures, then writes all the files above |

The files `crossings.py` and `crossings.tex` give Figure 1 of *Mixing by turns and shears in two directions* ([LaTeX](../turns-and-shears-two-directions.tex)): the graphs of the functions $F_i$ and $G_j$ of Section 4 and their common points $(u_{ij},v_{ij})$ for a composition of four translations of half-planes. From this folder, `python3 crossings.py` builds the graphs by the greedy construction of the paper with exact rational arithmetic, checks the equations (9), and writes `crossings.tex`.

The file `pairs.tex` is Figure 1 of *Mixing by turns and shears* ([LaTeX](../turns-and-shears.tex)), in TikZ: a turn moves one point of a pair, and vertical shears then move both points vertically. It is written by hand, not by `construction.py`.

The file `two_thirds.py` writes the four figures `two-thirds-slide.pdf`, `two-thirds-step.pdf`, `two-thirds-distribution.pdf` and `two-thirds-split.pdf` of the AI-generated paper *Mixing at cost $(\log 1/\varepsilon)^{2/3+o(1)}$* ([LaTeX](../two-thirds-upper-bound.tex)). From this folder, `python3 two_thirds.py` computes the slide of Figure 1 at every pixel and checks it against Lemma 2.4, computes the step of Figure 2 exactly on cells of side $1/64$ and checks that it ends at the checkerboard of the next index, and computes Figure 4 exactly on cells and checks it against (3.6). Figure 3 is a schematic. The script needs numpy and matplotlib, and uses the colours and the outline helper of `construction.py`.

## Regenerating

From this folder, run `python3 construction.py` (it needs numpy, scipy and matplotlib, and pdflatex and pdftoppm for the PNG files; it takes a few seconds). It prints each check and stops at the first failure, before writing any file; the files it writes do not depend on the date or the machine. Then compile the paper from `history/proofs/`, with the auxiliary files outside the repository:

```
latexmk -pdf -outdir=/tmp/bressan-build sweeping-parallel-bands.tex
cp /tmp/bressan-build/sweeping-parallel-bands.pdf .
rm -r /tmp/bressan-build
```

## How the sets are computed

For $B=8$ and $J=2$, every position, label and translation in Section 3 is a multiple of $1/512$, and the squares of the quarter turns are unions of cells of the grid of mesh $1/512$. Each map of the construction (the shears $S_t$, the quarter turns $Q_I$, the exchanges $E_I$ and the translations $T_{R_I}(\Delta)$) therefore sends each cell onto a cell, and the script stores each set exactly as a union of cells. Figures 1 and 2 draw the boundary of each union as polygons, so they are exact at every magnification. The coordinates of Figure 3 are computed from the definitions of $R_I$, $P_I$, $t_1$, $t_2$ and the labels of the shears, and the points of the curves of Figure 4 lie on the level sets of $H$ to rounding error.

The script checks:

- that each of the 468 maps permutes the cells, and that the labels of the columns are distinct multiples of $\tau$ that differ from the labels of the shears;
- identity (1) in every column of both widths;
- Lemma 3, as an identity between permutations of the cells: $W=F_{\ell_2}\circ F_{\ell_1}\circ V$, where $V(x,y)=(x,y+m(x)h)$; and identity (2), $W^{-1}(A_1)=A_h$;
- Step 1 of the proof of Lemma 3: for every column $I$ with an exchange, every map other than a shear whose label lies between $t_1$ and $t_2$ is supported in $[e,e+\ell]\times(\mathbb R/\mathbb Z)$ and commutes with $E_I$;
- that in every such column the maps with labels from $t_1$ to $t_2$ translate $R_I$ by $\Delta$ and fix $P_I$, while without the two exchanges they fix $R_I$ and translate $P_I$ by $\Delta$;
- for Figure 1, that each set shown is also the image of $A_h$ under the composition of the maps with labels at most $t$, its exact composition, strip by strip, of translates of $A_1$, $A_{1/8}$ and $A_{1/64}$, and the statements of its caption;
- for Figure 2, that the right panel is $A_\ell$, that $Q_I$ carries it onto the middle panel and $F_I$ onto the left panel, that each square of the middle panel is blue on its left half if it lies in $A_{B\ell}$ and on its right half otherwise, and the direction of each curved arrow, read off the map $Q_I^{-1}$;
- for Figure 3, that the finer column drawn has its labels between $t_1$ and $t_2$ and lies with its strips between $R_I$ and $P_I$, that its exchange and its quarter turns commute with $E_I$, and that the 16 shears with labels between $t_1$ and $t_2$ translate by $B(t_2-t_1)=\Delta$;
- for Figure 4, by integrating the flow of $\nabla^\perp H$ numerically from a point of each curve drawn, that its period on the curve is $2|G|$ and that a quarter of the period gives the counterclockwise quarter turn, both to within $10^{-8}$.

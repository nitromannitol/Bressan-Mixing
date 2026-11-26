# Figures

The figures of *A counterexample to Bressan's mixing conjecture* ([LaTeX](../sweeping-parallel-bands.tex)), all for $B=8$ and $J=2$.

| File | Contents |
| --- | --- |
| `stage.pdf` | Figure 1: the image of $A_1$ under the inverse of the composition of the maps of Section 3 with labels larger than $9/16$ |
| `refine.pdf` | Figure 2: identity (1) in a column of width $1/8$ |
| `exchange.tex` | Figure 3, in TikZ: the exchange $E_I$ and what the half-column gains in between, to scale |
| `construction.py` | Computes the three files above and checks them |

## Regenerating

From this folder, run `python3 construction.py` (it needs numpy and matplotlib and takes a few seconds). It prints each check, stops if one fails, and rewrites the three files; their content does not depend on the date or the machine. Then compile the paper from `proofs/`, with the auxiliary files outside the repository:

```
latexmk -pdf -outdir=/tmp/bressan-build sweeping-parallel-bands.tex
cp /tmp/bressan-build/sweeping-parallel-bands.pdf .
rm -r /tmp/bressan-build
```

## How the sets are computed

For $B=8$ and $J=2$, every position, label and translation in Section 3 is a multiple of $1/512$, and the squares of the quarter turns are unions of cells of the grid of mesh $1/512$. Each map of the construction (the shears $S_t$, the quarter turns $Q_I$, the exchanges $E_I$ and the translations $T_{R_I}(\Delta)$) therefore sends each cell onto a cell, and the script stores each set exactly as a union of cells. The PDFs draw the boundary of each union as polygons, so they are exact at every magnification.

The script checks:

- that each of the 468 maps permutes the cells, and that the labels of the columns are distinct multiples of $\tau$ that differ from the labels of the shears;
- identity (1) in every column of both widths;
- Lemma 3, as an identity between permutations of the cells: $W=F_{\ell_2}\circ F_{\ell_1}\circ V$, where $V(x,y)=(x,y+m(x)h)$; and identity (2), $W^{-1}(A_1)=A_h$;
- for Figure 1, that the set shown is also the image of $A_h$ under the maps with labels at most $9/16$, and every statement of its caption;
- for Figure 2, that the right panel is $A_\ell$, that $Q_I$ carries it onto the middle panel, and that $F_I$ carries it onto the left panel;
- for Figure 3, that in every column with an exchange, $E_I$ with label $t_1$ followed by the maps with labels up to $e+\ell/2$ carries $R_I$ onto $P_I$ translated upward by $\Delta/2$, and that followed by the maps with labels up to $t_2$ it translates $R_I$ upward by $\Delta$. The coordinates of the TikZ picture are computed from the definitions of $R_I$, $P_I$, $t_1$, $t_2$ and $\Delta$.

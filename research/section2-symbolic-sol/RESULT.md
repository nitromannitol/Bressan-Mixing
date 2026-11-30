# Symbolic Section 2

For a column $D=[a,a+w)\times[0,1)$, the base call $S_0(D)$ shifts from the midpoint of $D$ to the right edge of the torus down by $nw/2$. Number the subcolumns $D_1,\ldots,D_n$ from left to right. The recursion, read from left to right, is

$$
S_{j+1}(D)=M_n S_j(D_n) M_{n-1}
\left(\prod_{k=n-1,\ldots,2}E_k S_j(D_k) E_k Q_{k-1}\right) S_j(D_1).
$$

Here $M_k$ shifts the right half of $D_k$ down by $w/2$ and applies the quarter turns $Q_k$. The exchange $E_k$ swaps the right half of $D_{k-1}$ with the left half of $D_{k+1}$.

**Changes to the sketch.** Each complete call on a column of width $w$ shifts the region to its right down by $nw/2$ and fixes the region to its left. The two rightmost subcolumns use direct preparation because an exchange needs a subcolumn on each side of the current call. The quarter-turn direction depends on the row. For odd $n$, using $n+1$ gives the finer period allowed by the proposition.

**Exact checks.** `python3 check.py` passed 13 torus cases and two interior-column cases, with even $n$ from 2 through 8, depths up to 7, and odd inputs 3 and 5. It checks every grid cell and sums the primitive move costs exactly. The torus cost is $n+(23-40/n)J$ for the even $n$ used in the recursion. The interior tests also check both exterior actions pointwise. `python3 check.py 4 2` emits the moves and verifies period $1/16$ at cost $30$.

**Pages and figures.** Section 2 spans pages 4–5, down from pages 4–6. The paper goes from seven pages to six. The section reuses `exchange.pdf` with a new caption and refers to Figure 1 for the quarter turns. It drops the recursion, finest-column, and scale figures.

**Build.** Both versions compiled with XeLaTeX in `/tmp` with clean final logs. The build uses the repository figures and passes `dvipsnames` to `xcolor` before TikZ loads it.

# Section 2

[The proof](section2.tex) gives stripes of period $m^{-J}$ at cost at most $2m+23J$, where $m$ is $n$ rounded up to a multiple of four. Each exchange fixes the column between the two strips pointwise, so the smaller sequence produces exactly the same stripes there when it is used in the next stage.

**Figure 4.** The [TikZ drawing script](exchange.tikz) shows which squares to turn halfway to exchange the two outer strips and restore every point between them. It runs when the paper is compiled.

**Exact checks.** Run `python3 check_grid.py` with NumPy installed, or supply one pair of parameters as in `python3 check_grid.py 8 3`. The [checker](check_grid.py) orders the moves by the position of the line and applies each quarter turn and shift to whole cells of side $m^{-J}/8$. It checks the occupied half before every refining turn, the final stripe pattern on every cell, and the exact cost. A separate check with a distinct label on every cell verifies the exchange as a permutation.

All 12 default cases passed, including $n=4$, $J=4$ at cost 60. The additional case $n=8$, $J=3$ gave period $1/512$ at cost 70 on a $4096\times4096$ grid. For $n=4$, $J=2$, the grid also agreed with all five snapshots in Figure 3 of Section 1.

**Manuscript check.** `paper.tex` includes the new section. I moved its existing `xcolor` declaration before TikZ to resolve a package-option clash. The paper compiled with all references resolved and no overfull boxes. I inspected the rendered section and figure on page 4.

I found no remaining gap in the induction or the cost bound. Set equality disregards rectangle boundaries, which have area zero.

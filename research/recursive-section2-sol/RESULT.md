# Recursive Section 2

`section2.tex` replaces the list of positions at all scales with a single right-to-left pass. As the line crosses a column, it runs a scaled copy of the previous level. At the quarter points it interrupts the copy to make the two swaps for the column on the left. The two rightmost columns in each copy are refined directly at entry. This places each copy inside the crossing of its own column and specifies the order even when an interruption and a move of the copy occur at the same position.

The four shifts of the line are part of the base case. They act as the identity on the unit torus, and their scaled copies, extended to the right edge of the unit torus, give the full sequence of shifts at the finest scale. Square turns repeat vertically, and shifts move full vertical strips. Reading the vertical coordinate modulo the width of a column gives the input and output of the smaller construction. At a swap the set in the gap is periodic with that same width, so exchanging the halves of each block in the gap leaves it unchanged. The proof only needs that four divides $n$, so it also covers the requested checks with $n=4$.

The shifts of the line cost $2n$. All other moves in the $n$ scaled copies together cost the same as their counterparts one level down. The new moves cost at most $19$, giving $2n+19J$. The exact cost under the paper's move charges is $2n+(19-32/n)J$, since there are $n-2$ pairs of swaps at the top level. Each copy uses two direct refinements at its own right boundary, which changes the cost from that of the original schedule.

## Verification

`python3 check.py` uses NumPy to apply the recursion on integer grids, including the constituent half turns of each swap. It checks the line-shift positions, the coverage of each square before its prescribed turn, the final set, and the cost.

| $n$ | $J$ | Grid | Cost |
| --- | --- | --- | --- |
| 4 | 1 | $32\times32$ | 19 |
| 4 | 2 | $128\times128$ | 30 |
| 4 | 3 | $512\times512$ | 41 |

The final arrays also agree with `_construction` in `../../paper/figures/make_figures.py` in all three cases. Additional checks passed for $n=8$ at $J=0,1,2,3$ and for $n=12$ at $J=2$. The grid assertions concern cell interiors. The induction supplies the general argument.

Figure 4 shows the same swap used in the recursion. The highlighted strips in Figure 5 agree with the recursion at all five of the figure script's snapshots. The first panel differs in the gap because a direct refinement there now occurs at entry to its column. I kept the figure as an illustration of the two swaps and the turn and changed its caption accordingly.

I compiled and inspected the section in a temporary copy of the manuscript. The installed TeX Live needed the existing `xcolor` options passed before TikZ loads the package. With that preamble adjustment confined to the temporary copy, the build had no errors, unresolved references, or overfull boxes.

# Section 2 by recursion

For every multiple $n\geq4$ of four and every integer $J\geq1$, the recursion carries $A$ to $A_{n^{-J}}$ with cost

$$
2n+\left(19-\frac{32}{n}\right)J.
$$

The shifts of the line cost $2n$ once. Each additional scale costs $16(n-2)/n$ for the paired swaps, $2$ for the two direct shifts and $1$ for turning the columns. All copies of the preceding list together cost as much as that list. A direct shift in a scaled copy is one shift of a full-height strip.

## What the induction needs

- **Positions at the right edge.** I kept the proposed positions, including the shift and turn at $1+1/(4n)$. They precede the first shift of the line. With $\ell=1/n$, the moves of the copy in $[e-\ell,e)$ have positions in $(e-\ell,e+\ell^2/4]$. Thus the column turns before its copy starts, and the copy two columns to the right has finished before the first swap. At depth zero the prescribed line shifts are by the integer $n/4$, so the base map is the identity.
- **The gap.** Exchanging adjacent rows of height $\ell$ fixes every set with vertical period $\ell$. The active copy and the shifts of the line preserve this period. Commutation as point maps can fail. At $J=2$, take a point at height $\ell/8$ on the shifted side of the line in the gap. Exchanging before the downward shift of $\ell/4$ gives height $7\ell/8$. Exchanging after it gives $-9\ell/8$ modulo one.
- **The factor four.** The last two columns of every copy shift directly, so its moves stay inside its parent even for $n=4$. This removes the paper’s use of $2\ell/n\leq\ell/4$. Divisibility by four still ensures that $n/4$ is an integer and that a half-period shift moves whole blocks of height $2\ell$. The same moves and proof apply at $n=4$.
- **Comparison with the paper’s cost.** At an internal boundary, replacing two swaps in a column of width $s$ by a direct shift changes its cost by $ns-16s$. For $J>1$ the recursive construction costs more when $n>16$, the same when $n=16$, and less when $n<16$.

## Exact checks

Run `python3 check.py` with NumPy. The grid has $8n^J$ cells on each side. The script executes the large and small half turns of every swap. For the column turns, the draft prescribes the direction by height. The script checks the occupied half of every square before turning it, charges each move as it runs, and compares every final cell with the target stripes.

| $n$ | $J$ | Final period | Exact cost |
| ---: | ---: | ---: | ---: |
| 4 | 1 | 1/4 | 19 |
| 4 | 2 | 1/16 | 30 |
| 4 | 3 | 1/64 | 41 |

In the three runs at $n=4$, I also checked that both top-level swaps preserve the color of every cell in the gap, that the contents of $R$ return shifted down by $1/2$, and that the contents of $P$ are restored. The final-stripe and cost checks also passed for $(n,J)=(8,1),(8,2),(12,2)$, with costs $31,46,170/3$, respectively. The induction covers all depths, with set equality understood off the grid edges. I found no remaining gap in that argument.

## Figures and typesetting

I kept Figures 4 and 5. Figure 4 shows the half turns used in the recursion. The grid code for Figure 5 exchanges the strips horizontally, so I compared its output with the recursive half turns at all five displayed snapshots, cell by cell in the plotted window. They agree. The five snapshots of Figure 3 in the introduction also agree. Figure 5 already shows the active column between the two outlined strips, which is the view I would use for the recursion.

I compiled a temporary copy of the paper with the new section and inspected both pages of the proof. On the local TeX installation, the paper’s preamble needed the `dvipsnames` option passed to `xcolor` before TikZ loaded it. The temporary build used that option and had no undefined references or overfull boxes.

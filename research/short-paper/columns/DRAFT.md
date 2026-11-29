# Task A — Section 2 replacement

```latex
\section{Stripes from turns and one family of shears}\label{s.stripes}

\begin{proposition}\label{p.discrete}
Let $B\geq8$ be a multiple of four, let $J\geq1$ be an integer, and let $h\coloneqq B^{-J}$. Then there is a composition $\Phi$ of turns and vertical shears of cost at most $2B+15J+3$ such that $\Phi(A)=A_h$.
\end{proposition}

\begin{proof}
We go from $A_h$ to $A$ and then reverse the moves, which preserves their cost.
Between moves the torus is partitioned into vertical strips, or columns.
A column with period $p$ and phase $a$ contains the stripes
$0\leq (x_2-a)\bmod p<p/2$, so phase zero gives $A_p$ on that column.
We split columns at the edges of a move and join adjacent columns with the same period and phase as needed.

\smallskip
\noindent\textbf{The moves.}
A shear translating a strip up by $s$ adds $s$ to each phase in that strip, modulo the corresponding period.
It costs $2|s|$, from the two jumps, including the jump at the seam if the strip ends at $1$.

An exchange swaps two equal-width strips by horizontal translations, carrying their periods and phases with them.
For two strips of width $\ell/2$ separated by a gap of width $\ell$, cut their span into $1/\ell$ rows of height $\ell$.
In each row, half-turn the whole rectangle, then half-turn its two ends and the middle square (Figure~\ref{f.rows}).
This exchanges the ends and restores the middle, at cost $(4+1+1+1)\ell^2$ per row, or $7\ell$ per exchange.

\begin{figure}[t]
\centering
\includegraphics[width=0.75\textwidth]{figures/rows}
\caption{Exchanging the ends of a rectangle of width $2\ell$ and height $\ell$ by half turns: the rectangle (left), after the half turn of the whole rectangle (middle), and after the half turns of its three pieces (right). The dots mark the lower left corner of each piece.}
\label{f.rows}
\end{figure}

Quarter turns in the squares of a column of width $\ell$ turn period $\ell$ and phase zero into two half-columns of period $B\ell$, with phases $0$ on the left and $B\ell/2$ on the right.
Indeed, in the opposite direction these two phases put exactly one vertical half of each square in the set, since the stripe edges lie on the horizontal grid of spacing $\ell$.
Turn that half to the bottom of its square (Figure~\ref{f.refine}).
The turns cost $\ell$ per column.

\smallskip
\noindent\textbf{The sweep.}
Order the moves by the position $t$ of a line sweeping from left to right.
At the odd multiples of $h/8$ in $(0,1)$, shear everything to the right of the line up by $Bh/4$, a multiple of $h$.

For each width $\ell=h,Bh,\dots,1/B$, use the columns between consecutive multiples of $\ell$.
For a column ending at $e$, make its quarter turns at $e+\ell/4$ and exchange its right half $R$ with the strip $P$ of width $\ell/2$ starting at $e+\ell$.
Exchange them back at $e+3\ell/4$ (Figure~\ref{f.exchange}).
For the last two columns of each width, $P$ would lie outside the unit square. Use a direct shear of $R$ up by $B\ell/2$ after the turns at the first label. This label is past $1$ for the last column, so do those moves after the sweep in label order.

While a column waits for its second exchange, every other column that acts is narrower.
Labels of wider columns are multiples of $\ell$, since four divides $B$, and labels of other columns of the same width lie in other grid intervals.
A move of a narrower column lies within twice its width of the line, hence within $\ell/4$ of it. Throughout the wait this puts the move in the gap $(e,e+\ell)$ between $R$ and $P$.
The labels of different columns are distinct by the same grid argument, and they are even multiples of $h/8$, between shear labels or beyond the last shear.

\smallskip
\noindent\textbf{Periods and phases.}
First consider the schedule in which every column uses the direct translation at its first label and there are no sweep shears.
The grids are nested. A proper subcolumn of width $d<\ell$ ends at or before $e$ and finishes by $e+3d/4<e+\ell/4$, even with two exchanges.
Thus each width-$\ell$ column starts with period $\ell$ and phase zero, supplied by its subcolumns or by $A_h$.
Its turns and translation give period $B\ell$ and phase zero, so the schedule ends at $A_1=A$.

In the actual sweep the same stripe pattern holds at each label, with two exceptions for each column waiting for its second exchange.
The strip $R$ holds the fine stripes borrowed from $P$, and $P$ holds the turned stripes of period $B\ell$, with phase $B\ell/2$ plus the shear received so far.
To check this, ahead of the line the direct schedule still has $A_h$, so a shear changes only the phases of the waiting strips $P$.
Each new column acts away from the waiting strips by the gap argument, and its own $P$ starts ahead of the line with $A_h$.
During its wait $R$ stays behind the line and $P$ ahead. The $2\ell/h$ shears in that interval add $B\ell/2$ to the phase in $P$.
The second exchange returns phase zero to $R$ and restores $A_h$ in $P$.
This verifies the description at each move and gives $A$ when all moves are done.

\smallskip
\noindent\textbf{Cost.}
There are $4/h$ sweep shears, at cost $Bh/2$ each, for a total of $2B$.
At each width there are $1/\ell$ columns, so the turns cost $1$ in total and the exchanges cost at most $14$.
The two direct translations at each width cost $2B\ell$, and their sum over the widths is less than $2B/(B-1)<3$.
The total is at most $2B+15J+3$.
\end{proof}
```

**Optional figure.** Mark the two exchange labels on a horizontal axis through $R$ and $P$, and shade the gap in which all narrower column moves during the wait take place.

# Task B — Smoothness

**[PROVED] BV realization.** A shear is the time-one flow of $(0,g(x_1))$, whose spatial variation equals the discrete shear cost. For a turn of a square, use $H=\tfrac12\max(|x_1|,|x_2|)^2$ in centered coordinates. Subtract its boundary value and extend the resulting potential by zero. This continuous potential gives a rotated gradient with zero distributional divergence and with support in the closed square. On the square level of radius $r>0$, a side has length $2r$ and the speed is $r$, so the period is $8$. Doubling the field makes the time-one map a quarter turn. Use the negative field for the inverse quarter turn, or double the quarter-turn field for a time-one half turn. A diagonal affine change of coordinates carries the half-turn flow to a rectangle. These are the area-preserving flows of Bianchini and Zizza, *Properties of Mixing BV Vector Fields* (published 2023), equations (2.4)–(2.5) and Lemma 2.6 in the authors' arXiv version. The lemma bounds the spatial variation of the extended quarter-turn field by four times the sum of the squares of the rectangle's sides, including the boundary jump. This gives $Cs^2$ for each turn of longer side $s$. [Bianchini and Zizza, arXiv:2110.03581v1, pp. 11–12](https://arxiv.org/pdf/2110.03581v1#page=11)

**[PROVED] Smooth approximation at bounded cost.** Run each autonomous field in its own time interval, multiplied by a nonnegative smooth function supported inside the interval with integral one. Each interval runs one unit of the corresponding flow. The concatenated field $b$ is bounded for the fixed finite composition, its area-preserving flow ends at $\Phi$, and its cost is bounded by
$$
\int_0^1 |D_x b(t)|(\mathbb T^2)\,dt \le C(2B+15J+3).
$$

Convolve only in space with a nonnegative periodic mollifier. The fields $b_\delta$ are smooth in space and time, divergence-free, and converge to $b$ in space-time $L^1$. Their integrated gradient has the same upper bound. For these convolution facts use Evans, *Partial Differential Equations*, 2nd ed. (2010), §C.5, Theorem 7(i), (iv), and Ambrosio, Fusco and Pallara, *Functions of Bounded Variation and Free Discontinuity Problems* (2000), §3.1, the convolution estimate preceding Proposition 3.7, integrated over one period cell. [Evans, p. 714](https://djvu.online/file/0lRTzc2Jm2Ibe), [Ambrosio, Fusco and Pallara, p. 121](https://djvu.online/file/YKj4359XUuIAE)

**[PROVED] Flow stability.** Cite Ambrosio and Crippa (2014), Theorem 4.10 **with its BV extension at the end of §5**, which also extends the existence and uniqueness in Theorem 4.8. In the case used here, the fields are in $L^1_t BV_{\rm loc}$, the limit and approximants are uniformly bounded and divergence-free, and convergence is in space-time $L^1_{\rm loc}$. The regular Lagrangian flows converge locally in measure, uniformly in time. Apply the theorem to the periodic lifts with initial density the indicator of one fundamental cell. Boundedness gives the growth bound, and area preservation gives bounded densities for the transported cell. For the smooth approximants this follows from Liouville's formula. The concatenated trajectories solve the limiting ODE and preserve area, so uniqueness identifies them as the limiting flow. Projecting back to the torus gives $X_{1,\delta}\to\Phi$ in measure. [Ambrosio and Crippa, *Continuity equations and ODE flows with non-smooth velocity*, pp. 1215–16, 1221–22](https://edoc.unibas.ch/35498/2/Ambrosio_Crippa_2014.pdf), [Mischler (2023), *Ordinary Differential Equations*, Theorems 6.12 and 6.15](https://www.ceremade.dauphine.fr/~mischler/Enseignements/M2evol2023/ode.pdf#page=25)

**[PROVED] Mixing error.** Both images of $A$ have area $1/2$. The symmetric difference has twice the area of points of $A$ that land outside $A_h$ under $X_{1,\delta}$. For any $u>0$ these points either move by more than $u$ from their $\Phi$-endpoint or have their $\Phi$-endpoint within distance $u$ of $\partial A_h$. The first set has area tending to zero for fixed $u$ by stability. The second has area at most the area of that neighborhood by area preservation of $\Phi$. Choose $u$ small and then $\delta$ small to get $|X_{1,\delta}(A)\triangle A_h|<h^2$. Step 2 of the proof of Theorem 1.1 then gives both the ball and $H^{-1}$ bounds.

**[HEURISTIC] Recommendation.** Keep the current proof of Lemma 3.1 for advanced undergraduates. The BV argument is shorter on the page with the stability theorem as a black box. The current argument uses explicit streamlines and elementary calculus, so readers can follow why the turn works and how much it costs.

**[PROVED]** The BV argument can replace the smoothing step in the proof of Theorem 1.1. Lemma 3.1 itself makes stronger claims about the support of each smooth field and exact agreement with the turn outside a small set. The stability theorem gives convergence in measure, which suffices for the final area error.

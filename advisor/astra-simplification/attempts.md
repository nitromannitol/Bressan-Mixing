# Simplifying the half-band counterexample

## 2026-11-25 · Starting point

Bressan's Conjecture 1 requires a smooth time-dependent field on the unit torus, the prescribed horizontal half-band at time zero, an area bound for every intermediate time, and a fixed positive fraction of each color in every terminal disk of the specified radius. The action is the space-time integral of the spatial gradient. I used §2 of the local 2003 paper and the six-page Bou-Rabee–Cooperman proof as the starting point.

The reference construction spends order $B+J$ on a sweep of shears and on strip exchanges at $J$ scales. Its pair estimate loses order $J/B$ of the area. Redistributing colors in exceptional squares then costs order $(J/B)\log(1/\varepsilon)$. The first target is to remove the source of that loss.

## 2026-11-25 · Round 1. Transfer a binary digit between two particles

In a column of width $4R$, try swapping the horizontal and vertical half-square indicators. Two points whose heights differ by $2R$ have opposite vertical indicators. If they were in the same row, swapping the indicators could erase the height difference before the next displacement. The obstruction is a carry into the next row. For example, heights $3R$ and $5R$ are in adjacent rows. With the same incoming horizontal indicator and the same vertical remainder modulo $2R$, their heights after a literal digit swap differ by $4R$. Repeating the argument with exact equality of heights is invalid. Tracking colors instead of labeled particles leaves freedom to choose the map in each row.

## 2026-11-25 · Round 2. Choose the sign of each quarter-turn from the desired color

Work backwards from alternating horizontal bands of width $2BR$. A vertical translation by $2BR$ interchanges the colors. As $4R$ divides $2BR$, every square about to turn has a single background color. After pulling back the conditional translation on the right half of its column, the square has two vertical colors. Its two possible quarter-turns put opposite colors in its lower half. Choose the turn that puts blue there. The pullback is exactly the same horizontal band pattern of width $2R$ in every square. This suggests an exact induction through all the scales, with no exceptional pairs. The sweep still has a right-hand margin used for temporary strip exchanges. Uniform mixing there and all interactions in the sweep need separate checks.

## 2026-11-25 · Round 3. Eliminate the margin

One possibility is to sweep the left half, undo the resulting vertical displacement in the unused half, then repeat with the halves exchanged. In the logical description of a sweep, the unused half only sees ordinary shears and the debits from temporary exchange strips reaching across the boundary. Only a bounded number of strips per scale reach it. Their direct cancellation costs order $\sum B\ell$, where $\ell$ is the column width and the largest width is $1/B$.

The same observation gives a simpler single sweep on the whole torus. Whenever a column has no room for its exchange partner to the right, apply its required vertical translation directly. With the partner chosen to start one column width beyond the right edge, exactly the last two columns at each scale need this treatment. Their combined cost is bounded independently of the number of scales. Wrapping these partners around the torus without compensation would invalidate the commutations with earlier rotations.

## 2026-11-25 · Round 4. Use fixed dates and make the background translations invisible

For a column of width $\ell$ ending at $e$, reserve the time interval $[e+\ell/4,e+3\ell/4]$. At a finer width $r$, every coarser event date is on the $r$-grid when $4$ divides $B$. A fine exchange takes place strictly between consecutive grid points. Thus no coarse event splits it. During a coarse reservation, the fine columns and their exchange partners stay between the coarse working half-column and its partner. This removes the cumulative offsets in the original schedule.

Let $h=B^{-J}$ be the finest column width. One shear of size $Bh/4$ at the midpoint of every clock step of length $h/4$ gives the required total $B\ell/2$ during a reservation. Every one of these shears and every compensating translation in a partner strip moves height by an integer multiple of $h$. Each acts ahead of its date, hence commutes past all preceding turns into the beginning of the forward composition. Once the exact band induction is established, these early translations preserve the finest band pattern. No inverse background sweep is needed.

## 2026-11-25 · Round 5. Try to break the full sweep

Paying directly for *every* column also gives the exact color identity, but the direct step shears in that version cost $B$ per scale. Their total divided by $\log(1/h)$ is $B/\log B$. Saving the direct payment for the two end columns is essential to the present estimate.

I wrote an integer-grid check of the physical exchanges, ordinary shears and turns. It pulls the half-band back in reverse event order. It does not use the conjugated formula or the induction on colors. Every primitive permutes the open cells of the $h/8$ grid. Consequently the test checks the entire ideal coloring up to grid lines at the chosen parameters. At $(B,J)=(8,2)$ all 262,144 cells agreed with the predicted colors. At $(12,2)$ all 1,327,104 agreed, including for this non-dyadic radix.

Two changes serve as controls at $(8,2)$. Giving every row the counterclockwise turn produced 131,072 wrong cells, although every finest square still contained both colors in this test. Wrapping the two missing partners across the seam and using the ordinary exchange produced 32,768 wrong cells and 528 monochromatic finest squares. The unmodified sweep had zero of either. These checks concern the finite ideal word. Smoothness, all-time area preservation and the all-disk claim require the analytic argument in the manuscript.

At $(8,3)$ all 16,777,216 elementary cells agreed with the predicted pattern. I also checked the map identity separately at $(8,2)$. In each elementary cell I followed the point at offsets $(1/7,2/7)$ of its side lengths through the physical word. In the comparison map I first added the cumulative ordinary shear and subtracted $B\ell/2$ in each original partner strip containing the starting abscissa. I then applied the column maps in increasing order of width. Both coordinates agreed at all 262,144 points using integer arithmetic in units of $h/56$. This comparison tests particle positions even within regions of one color.

The three-level color check can be reproduced in this directory with Python and NumPy by running `python3 check_sweep.py 8 3`. For the two altered sweeps use `python3 check_sweep.py 8 2 --control one-direction` and `python3 check_sweep.py 8 2 --control wrap`.

## 2026-11-25 · Audit of the strongest claim

| Possible failure | Check |
| --- | --- |
| A larger event splits an exchange. | For width $\ell$ the entire exchange interval lies strictly between consecutive $\ell$-grid points. All larger dates are on that grid. An intervening finer event of width $r$ has support within $2r$ of its date. Since $2r\le\ell/4$, it stays in the gap between the exchanged strips. |
| The seam removes some of the shears due to an exchange. | The last regular endpoint is $e=1-2\ell$. Even there $v=e+3\ell/4<1$, and the entire partner fits. The remaining two columns receive direct shears. Their combined cost over all widths is at most $2B\sum\ell\le 2/(1-1/B)$. |
| Moving a compensating translation changes a rotation. | Each partner strip and each ordinary shear is strictly ahead of its date, whereas the right edge of each earlier rotating column is behind that date. These translations can all be moved to the beginning. Their displacements are integer multiples of $h$, so their product preserves $A_h$. |
| Exact refinement asks too much of a smooth map. | The ideal word pulls the half-band back to $A_h$ exactly up to grid lines. A smooth image of the open half-band is open and path-connected. For $h<1$, a path joining distinct blue bands must meet a white gap, where the openness of the image gives a discrepancy of positive area. The smooth theorem gives arbitrarily small symmetric difference. The action of each rounded-square turn is uniform as its exceptional area tends to zero. |
| The proof transports the wrong initial set or uses extra physical time. | Approximate the forward word by $Y$, with agreement off preimages of total area less than $\eta$. Starting with the prescribed $A_1$, reversing the smooth velocity gives $Y^{-1}(A_1)$, which differs from $A_h$ only on those preimages. Smooth flat time changes place the entire finite word in $[0,1]$. The ordering dates beyond one are indices. |
| Compression is checked only at the endpoint. | Each local field and every time reparametrization is divergence-free. The Jacobian equation gives determinant one for every $t$. Hence every measurable set has its area preserved throughout. The boundary circles in Bressan's definition have area zero and keep that property under a smooth flow. |
| A small exceptional set could fill an entire test disk. | Choose $\eta=h^2$ after fixing the grid. Every vertical interval has signed blue-area discrepancy at most $h/4$ per unit horizontal length. Integrating over a lifted disk and adding $\eta$ gives fractional discrepancy at most $h/(2\pi\varepsilon)+h^2/(\pi\varepsilon^2)$ for every center, including centers at a torus seam. |
| The mixing fraction or compression constant varies with the radius. | For each small $\varepsilon$, take $B=J=n$ to be the least multiple of four at least eight with $n^{1-n}\le\varepsilon$. Then $h/\varepsilon\le 1/n$. The discrepancy tends uniformly to zero, so the same $\kappa=1/4$ and $\kappa'=1$ work throughout. |
| The norm or cost misses a factor of scale. | The action uses the spatial Frobenius norm integrated in space and time. One width costs $O(1)$ for its turns and exchanges, the ordinary shears cost at most $2B$, and the direct boundary shears cost $O(1)$ altogether. For $L=\log(1/\varepsilon)$, minimality gives $L\sim n\log n$. Thus the action is $O(L/\log L)=o(L)$. |

## 2026-11-25 · Result and comparison

The exact row-by-row refinement replaces the separation-of-pairs induction. Fixed quarter-column dates replace the cumulative offsets. The two direct payments per width replace the omitted strip, its covering argument and all dyadic color redistribution. The local smooth turn estimate and the reuse of a common sequence of shears come from the six-page proof.

The original paper's displayed parameter choice gives an upper bound of order $L/\sqrt{\log L}$ along its sequence. The new upper bound is $O(L/\log L)$ for every sufficiently small radius. The smooth flow can approximate the *specified* horizontal bands to any requested area accuracy at the same cost. The approximation and the disk estimate are both proved in the manuscript. [Manuscript (PDF)](sweeping-parallel-bands.pdf) · [LaTeX source](sweeping-parallel-bands.tex) · [Finite-grid color check](check_sweep.py)

The external Sol xhigh review confirmed the sweep, cost and disk estimate. The published version states the sublevel-area identity for energies below $1/2$, the range used by the cutoff. [Edited proof and referee report](https://github.com/nitromannitol/Bressan-Mixing/blob/main/advisor/orchestrator/parallel-bands-review.md)

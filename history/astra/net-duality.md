# The dual of the unit-action test and the exact value for a slab slide

Working note, 2026-11-23. I use Carbon’s [unit-action net log expansion](../carbon/net_log_expansion.md). The reduction from that estimate to mixing in Proposition 2 follows by telescoping the same terminal pairs backwards. The proof uses an implication. General pair plans in the hypothesis have more freedom than the pairs needed for the original conjecture.

## An equivalent endpoint majorant

For a smooth torus map \(F\) and a regularizer \(e>0\), write
\[
 c_F(x,y)=\log\frac{d(Fx,Fy)+e}{d(x,y)+e}.
\]
Let \(L_e(F)\) be the supremum of its integral over all plans with each marginal at most Lebesgue measure. Then
\[
 L_e(F)=\sup_{\pi^1=\pi^2=dx}\int c_F\,d\pi
 =2\inf\left\{\int g\,dx:\ g\ge0,\ c_F(x,y)\le g(x)+g(y)\right\}. \tag{1}
\]
To prove the first equality, symmetrize any subplan and put the common marginal deficit on the diagonal, where its cost is zero. Negative-cost edges can be deleted from the subplan before the operation. For the second equality apply compact-space Kantorovich duality to the continuous cost with the sign appropriate to maximization. If \(a(x)+b(y)\ge c_F(x,y)\), exchange \(x,y\) and average to obtain \(g=(a+b)/2\). Taking \(x=y\) proves \(g\ge0\). The opposite inequality follows by integration. A plan with marginal bound \(M\ge1\) reduces to this statement by dividing by \(M\).

Uniform boundedness for \(e\downarrow0\) yields a single \(g\) with \(\log[d(Fx,Fy)/d(x,y)]\le g(x)+g(y)\) for every distinct pair outside one common null set and with the same integral bound. For each fixed smooth \(F\), one can truncate the nonnegative dual functions at \(\log^+\operatorname{Lip}(F)\), since this bounds the cost. Take a bounded weak-star subsequential limit. Integrate the inequalities on two disjoint balls, pass to the limit, and shrink the balls at Lebesgue points of the limit. The cost converges uniformly on separated balls. Thus the two-ended majorant in Carbon’s Section 4 is also necessary for the uniform all-plans estimate. The supremum over the other endpoint at fixed \(x\) is a different quantity.

## Exact optimum for the half-torus slide

Let \(F(x_1,x_2)=(x_1+\tfrac12{\bf1}_{0<x_2<1/2},x_2)\) on the torus. A smooth plateau approximation has action one. For the ideal slide with the unregularized log ratio, the all-plans supremum is exactly
\[
 \tfrac12\log 2 + \tfrac\pi4 = 1.13197\ldots. \tag{2}
\]
Set \(s(x)=d_{\mathbb T}(x_2,\{0,1/2\})\). Same-side pairs are unchanged. For opposite-side pairs the vertical torus gap \(v\ge s(x)+s(y)\). When their horizontal gap is \(h\in[0,1/2]\), it changes to \(1/2-h\). So their gain is at most \(G(v)=\frac12\log(1+1/(4v^2))\), with equality for \(h=0\). Since \(G\) is decreasing and convex, \(G(v)\le[G(2s(x))+G(2s(y))]/2\). The measure-preserving matching \((x_1,x_2)\leftrightarrow(x_1,-x_2)\) has \(v=2s(x)\) and attains equality for every pair. Integration gives \(4\int_0^{1/4}G(2s)\,ds=\frac12\int_0^1\log(1+u^{-2})\,du\), which evaluates to (2). For fixed positive \(e\), smoothing the shear on exceptional strips of area tending to zero changes plan integrals by a vanishing uniform amount since the cost is bounded. Sending \(e\downarrow0\) recovers the sharp value using the matching for the lower bound and the same integrable majorant for the upper bound.

## Finite grid check

On an even \(n\times n\) grid use \(n/2\) steps, each sliding a horizontal or vertical slab by one cell. Each step has shear action \(2/n\). For any resulting permutation, (1) reduces its worst plan to a finite linear assignment. An optimal assignment on grid centers lifts to a valid continuum plan by pairing identical offsets in matched cells. The ideal slides translate cells rigidly, so all pair costs agree with the grid. At fixed \(n\) one can smooth the finitely many cuts with an arbitrarily small loss in the regularized gain and with the same action.

The script uses \(e=0.1/n\). The values below are attained gains. For \(n=4,6\) I enumerated every sequence of \(n/2\) unit slides with slab widths between one and half the grid, modulo symmetry of the first move. The largest value occurred for the same half-grid slide at every step. At larger sizes the search optimized each assignment and used coordinate ascent from four initial sequences to search over moves. Those values are lower bounds only. [Reproducible assignment search](net_assignment.py)

| Grid side | Repeated half-grid slide | Best found |
| ---: | ---: | ---: |
| 4 | 0.753159 | 0.753159 |
| 6 | 0.837104 | 0.837104 |
| 8 | 0.921550 | 0.921550 |
| 16 | 1.017065 | 1.017065 |
| 24 | 1.051742 | 1.051742 |
| 32 | 1.069908 | 1.069908 |
| 48 | 1.088843 | 1.088843 |

For sizes \(4,6\) run `/usr/bin/python3 astra/net_assignment.py 4 6 --exhaustive`. For the other rows use `/usr/bin/python3 astra/net_assignment.py 8 16 24 32 48 --rounds 5` with the default seed. The small grids give no upper bound for arbitrary smooth unit-action maps.

## Scale-free costs and the amount of active material

The unregularized all-plans cost in Carbon's 04:02 question is exactly \(\sup_{e>0}L_e(F)\), by monotone convergence of the positive part of the log gain as \(e\downarrow0\) (zero on the diagonal). For smooth \(F\) it therefore has the same two-ended dual certificate proved above. The question is whether the integral of the certificate on a whole unit-action slice stays bounded.

There is a useful localized finite-composition bound. Let stages \(F_i\) have periodic displacement variation \(A_i=|D(F_i-\mathrm{id})|(\mathbb T^2)\) and agree with a single translation off a set of area \(a_i\). Different translations may be used at different stages. Assume all intermediate transported plan marginals are at most \(M\) times area. Let \(A=\sum A_i\) and \(V=\sum a_i\). Then the integrated net positive log ratio is at most
\[
 C M V\,[\log(1+A/V)+(A/V)\log(1+V/A)].                                 \tag{3}
\]
For each stage restrict the plan to pairs that gain: one endpoint must be in its exceptional region, so this plan has mass \(\le2Ma_i\). The BV pointwise difference estimate bounds its gain by the sum of \(\log(1+C\mathcal M|D(F_i-\mathrm{id})|)\) at its two endpoints. Layer cake integrates \(\min(2Ma_i,CMA_i/t)dt/(1+t)\) for each endpoint. Sum and apply concavity of \(\Psi(z)=\log(1+z)+z\log(1+1/z)\) with the weights \(a_i/V\). The same proof uses the smaller mass of actually gaining pairs divided by \(M\) in place of \(2a_i\) if it is known. At \(V\lesssim A\) the bound is linear in \(A\), with no dependence on the number of stages. It also gives a uniform bound for arbitrary compositions of stages with \(A\lesssim1\) and bounded total active area, allowing the same material to reappear. Neither \(V\) nor the true endpoint displacement variations of arbitrary time slices are bounded by the original action in general.

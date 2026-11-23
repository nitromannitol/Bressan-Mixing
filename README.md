# Bressan’s mixing conjecture

Color the bottom half of a square blue and the top half white. Identify opposite edges so that a particle leaving one side reenters on the other. Stir for one unit of time. How much stirring does it take for **every** disk of a given radius to contain at least a fixed proportion of each color?

Bressan measures cost by integrating the magnitude of the spatial velocity gradient over the square and over time. A uniform translation costs nothing. If the area of every moving patch can grow or shrink only by a fixed factor, he conjectured that the cost grows at least as fast as the logarithm of the reciprocal of the disk radius. **The general finite-time conjecture remains open.** [Bressan’s original paper, Conjecture 1](https://arxiv.org/abs/math/0302228)

The research record includes unsuccessful arguments, the counterexamples that ruled them out, the numerical programs, and independent reviews. [Index of attempts](advisor/research-attempts.md) · [Current research status](STATUS.md)

## What the proofs establish

| Which flows or maps? | What follows? | Proof |
| --- | --- | --- |
| All smooth flows satisfying Bressan’s area bounds | Mixing on arbitrarily fine scales forces the cost to tend to infinity. The proof gives no rate. It applies the renormalization theorem of Bianchini and Bonicatto to the densities of the two colors. | [2-page PDF](proofs/qualitative-cost.pdf) |
| Incompressible flows made from at most $K$ shear directions at any one time | The logarithmic lower bound holds with a constant proportional to $1/K$. A shear slides parallel lines past one another. Cooperman proved the one-direction-at-a-time case. Here several directions can act simultaneously and change with time. | [2-page PDF](proofs/shear-directions.pdf) |
| Steady flows with bounded compression whose velocities omit a fixed open interval of directions | The logarithmic lower bound holds. The constant may depend on the width of the omitted interval. This includes a flow whose velocities all point into the same closed half-plane. | [3-page PDF](proofs/steady-directions.pdf) |
| All steady incompressible flows of zero spatial mean | The logarithmic bound holds for every such flow on the flat two-dimensional torus. | [8-page PDF](proofs/steady-zero-mean.pdf) |
| A fixed number of successive steady incompressible flows of zero mean | Each interval may have its own stream function. For $N$ intervals the logarithmic bound holds with coefficient at least $c_\kappa/(N6^N)$, where $\kappa$ is the required fraction of each color. | [4-page PDF](proofs/successive-steady-flows.pdf) |
| Moving circular vortices and shears, with any number of switches | The logarithmic bound holds if the radii at which angular speed changes lie in a fixed number of ranges $[r,2r]$. It also holds when every radius occurs if the share of variation at small radii decays as a positive power of the radius. The bound measures the sum of the individual costs. This equals Bressan’s cost if one field acts at a time or their supports are disjoint. | [5-page PDF](proofs/mixing-by-moving-vortices.pdf) |
| A single shear that shifts parallel strips by one of two displacements | The calculation gives the exact maximum average logarithmic stretching of pairs of particles at each prescribed total variation. Sol checked the two-valued calculation. This measures particle separation under one map. | [2-page PDF](proofs/two-valued-shears.pdf) |

The first two papers use results from the literature. The first explains why bounded cost would force the two colors to stay separate in a limit in which every disk contains both. The second uses Cooperman’s estimate for the rate at which an interior particle approaches the boundary of its color. Each PDF contains the statement, hypotheses and proof. The LaTeX sources are alongside them. [Bianchini and Bonicatto](https://people.sissa.it/~bianchin/Papers/Linear_Transport/weak_Bressan_conj_master.pdf) · [Cooperman](https://arxiv.org/abs/2206.14239) · [All manuscripts and sources](proofs/) · [Annotated references](references/README.md)

## Steady and time-dependent flows

A steady incompressible velocity of spatial mean zero on the two-dimensional torus has a periodic stream function. Each particle stays on a level curve. Gemini Carbon proposed continuing interrupted level curves along the boundaries of regions excluded by speed cutoffs. Two nearby paths can make different numbers of circuits around the same saddle. Codex Sol xhigh found that the original count missed those returns and proposed averaging the paths’ positions over a short time. The Mac advisor wrote out the proof using a periodic observable, and a separate Sol xhigh referee checked all six sections. [Carbon’s construction](https://github.com/nitromannitol/Bressan-Mixing/blob/ae1eeb50b4fe3d94bf51aee177e70c09ca1a3582/carbon/unconditional_steady_incompressible_proof.md#L46) · [Sol’s repair](https://github.com/nitromannitol/Bressan-Mixing/blob/aa75160079a645f047be724010975ab61954c87b/astra/updates.md#L227) · [8-page proof](proofs/steady-zero-mean.pdf) · [Independent review](advisor/independent-sol-review-steady-zero-mean.md)

The Mac advisor’s four-page extension allows the stream function to change at every switch. It bounds how far a single interval can separate a close pair of particles outside a set of small area. Following the same pairs through all intervals gives the stated dependence on $N$. The proof also covers intervals on which the velocities commute pairwise in coordinates moving with the spatial mean. An independent Sol xhigh referee checked the proof and the final statement. The coefficient tends to zero as the number of intervals grows, which leaves the unrestricted time-dependent conjecture open. [4-page proof](proofs/successive-steady-flows.pdf) · [LaTeX source](proofs/successive-steady-flows.tex) · [Independent review](advisor/independent-sol-review-successive-steady-flows.md)

For moving circular vortices, imagine a disk that rotates rigidly in its interior and slows to rest near its edge. You can change its center or speed, replace it with another disk, and intersperse shears as often as you wish. If the angular speed changes only within $K$ fixed ranges of radii $[r,2r]$, the coefficient in the logarithmic bound is at least $c_\kappa/(K+1)$. The proof estimates how far the smaller rotations carry particles. It also gives a bound when all radii occur under the decay condition in section 5. The remaining difficulty is a flow that uses many scales with substantial variation at small radii. [5-page proof](proofs/mixing-by-moving-vortices.pdf) · [LaTeX source](proofs/mixing-by-moving-vortices.tex) · [Independent review](advisor/independent-sol-review-moving-vortices.md)

The earlier claim for steady flows of arbitrary mean failed. Sol gave a concrete example in which the original motion returns every particle to its starting point after one unit of time. Subtracting the mean horizontal velocity turns it into a vertical shear. The same audit found that counting distinct saddles misses repeated circuits near one saddle. For the general time-dependent problem, producing a logarithmic rate under Bressan’s original assumptions is still open. [Sol’s counterexamples and calculations](astra/boundary-detour-audit.md)

Two other checks narrow the search. The suggested extension of the exact stretching formula to arbitrary shear profiles uses Jensen’s inequality in the wrong direction. A construction that moves successively smaller disks has bounded total cost, but the disks occupy a vanishing fraction of the square. It therefore supplies no counterexample with a fixed proportion of both colors in every disk. [Shear calculation and audit](astra/boundary-detour-audit.md) · [Disk construction and corrected cost](advisor/cantor-disk-cost.md)

## The remaining time-dependent problem

Every smooth velocity in Bressan’s problem can be approximated by recording just the average normal velocity on each edge of a triangular grid. After smoothing, this reproduces the original motion as closely as desired. The stirring cost increases by at most a fixed factor, and incompressibility is preserved exactly when present. A logarithmic lower bound on these grids, with a constant independent of the grid spacing, would therefore prove the full conjecture. [Four-page proof, section 1](proofs/triangular-grid-reduction.pdf) · [LaTeX source](proofs/triangular-grid-reduction.tex)

On the grid we can bound how quickly a particle approaches a selected particle of the other color when the two are at most one grid spacing apart. The missing estimate concerns pairs farther apart. The grid may have to be much finer than the mixing scale. A velocity supported on a few triangles can move a single target toward many distant observers at very little cost. A proof using distances must therefore exploit which opposite-color particles are available through time. [Distance estimate and example, sections 2–3](proofs/triangular-grid-reduction.pdf) · [Independent review](advisor/independent-sol-review-triangular-grid-and-ellipse.md)

A second calculation explains a limitation of the result for circular vortices. Smoothing the velocity of a vortex supported on an ellipse gives a family of flows whose cost is at most a constant times $s$. To reproduce the final positions of the same particles with mean error at most $s^2$, circular vortices and straight shears must spend at least a constant times $s\log(1/s)$ in summed cost, however often they switch. This lower bound concerns reproducing particle positions. Whether those flows mix two colors on small scales is a separate question. [Four-page proof](proofs/elliptic-vortex-approximation.pdf) · [LaTeX source](proofs/elliptic-vortex-approximation.tex) · [Independent review](advisor/independent-sol-review-triangular-grid-and-ellipse.md)

Taking a positive amount of both colors into account still leaves a problem with following the same particles. There is a smooth example where every fixed choice of sufficiently many partners accumulates large decreases in average log distance while the two colors stay exactly in their original halves. All particles return to their starting points during that part of the motion. The example explains why summing the decreases can greatly overstate how much mixing took place. [Three-page proof](proofs/distances-between-opposite-colors.pdf) · [Independent review](advisor/independent-sol-review-color-boundaries.md)

There is an alternative that follows the colors themselves. Given the motion of the blue region and the total mass density, we can express the least possible stirring cost using one scalar function at each time. In an incompressible fluid the two moving boundary curves supply all the data. We can also bound how much area two boundary arcs sweep relative to each other when their endpoints lie in a common square. What remains is to prove that the prescribed final mixture forces the integrated cost to grow logarithmically. [Three-page proof](proofs/cost-of-moving-a-color-boundary.pdf) · [Independent review](advisor/independent-sol-review-color-boundaries.md) · [Related attempts](advisor/triangular-grid-and-boundary-attempts.md)

The grid estimates also quantify how much error is allowed when replacing a velocity by a coarser approximation. An elliptic-vortex example explains why charging every grid vertex separately can overestimate the cost of moving the particles by an unbounded factor. [Three-page proof](proofs/approximating-the-velocity-on-a-grid.pdf) · [LaTeX source](proofs/approximating-the-velocity-on-a-grid.tex) · [Manuscript review](advisor/independent-sol-review-grid-approximation.md)

## How long the work took

The project opened on **22 November 2026 at 7:25 p.m. New York time**. The times below are elapsed wall time to a dated argument or check. They include an overnight interruption. Both research workers on Suna stopped on 23 November at 9:52 a.m. The advisor and a separately assigned Sol xhigh referee subsequently worked on the steady and time-dependent proofs. [Opening commit](https://github.com/nitromannitol/Bressan-Mixing/commit/7f5c811f5adddc38595d1a10f6db2127a065cc98) · [Research log](astra/updates.md) · [Worker status](STATUS.md)

| Elapsed | Recorded result |
| --- | --- |
| 51 min | Astra wrote the compactness proof that the cost tends to infinity. |
| 1 h 21 min | Astra wrote the bound for simultaneous shear directions. |
| 2 h 45 min | Astra recorded the steady result for velocities omitting an interval of directions. |
| 4 h 01 min | The sharp stretching calculation included strips of unequal widths. [Dated calculation](https://github.com/nitromannitol/Bressan-Mixing/commit/a44aaca26ffb5a9b31e634225f4b50d28e8c2384) |
| 6 h 40 min to 14 h 18 min | Carbon proposed a proof for all steady incompressible flows. Sol subsequently recorded the counterexamples to that argument. [Carbon’s log](carbon/updates.md) · [Sol’s audit](astra/boundary-detour-audit.md) |
| 14 h 25 min | Sol wrote a revised argument for zero mean using a time average. [Sol’s draft](astra/averaged-steady-detours.md) |
| 15 h 01 min | The advisor posted the complete revised argument, about 35 minutes after Sol’s draft. [First complete revision](https://github.com/nitromannitol/Bressan-Mixing/commit/70a38e0f0a035334cc883b223755fd5e6c1a6073) |
| 15 h 44 min | An independent Sol xhigh referee completed the eight-page steady proof check. [Signed review](advisor/independent-sol-review-steady-zero-mean.md) |
| 16 h 00 min | The advisor’s four-page proof for successive flows passed independent review after the statement specified the coordinates for commutation. [Proof](proofs/successive-steady-flows.pdf) · [Final-version confirmation](advisor/independent-sol-review-successive-steady-flows.md#final-version-confirmation-23-november-2026) |
| 16 h 35 min | The advisor’s estimate for moving vortices in a fixed number of ranges passed independent review. The same referee subsequently checked section 5, which allows motion at every radius under a decay hypothesis. [Proof and hypotheses](proofs/mixing-by-moving-vortices.pdf) · [Signed review](advisor/independent-sol-review-moving-vortices.md) |
| 17 h 22 min | An independent Sol xhigh referee checked the advisor’s triangular-grid reduction, the estimate for nearby particles, and the elliptic-vortex example. [Signed review of both manuscripts](advisor/independent-sol-review-triangular-grid-and-ellipse.md) |
| 17 h 51 min | The referee checked the advisor’s example for all fixed selections of partners and the formula for the least cost of moving a color boundary under bounded compression. [Signed review of both manuscripts](advisor/independent-sol-review-color-boundaries.md) |

<details>
<summary>Precise statement of the open conjecture</summary>

On the unit flat torus fix a mixing fraction $0<\kappa<1/2$ and a compression constant $0<\lambda\le1$. Let a smooth velocity $b$ transport the initial blue half-square for one unit of time. At every time, the area of the image of each measurable set must lie between $\lambda$ and $1/\lambda$ times its initial area. At time one every disk of radius $0<\varepsilon<1/4$ must have blue area fraction between $\kappa$ and $1-\kappa$. The claimed bound is

$$
\int_0^1\int_{\mathbb T^2} |\nabla_x b(t,x)|\,dx\,dt
\ \ge\ c(\kappa,\lambda)\log(1/\varepsilon).
$$

The positive constant may depend only on the two fixed fractions. Crippa and De Lellis prove a lower bound for stronger spatial norms of the gradient, and Brué, Colombo and Johansson prove an asymptotic result for time-periodic incompressible flows. [Crippa and De Lellis, Theorem 6.2](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Estimates_ODEs.pdf) · [Brué, Colombo and Johansson](https://arxiv.org/abs/2510.02921)

</details>

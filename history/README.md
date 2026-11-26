# Research before the counterexample

This folder keeps the research on Bressan's mixing conjecture that preceded its disproof. The conjecture concerns the lower half $A=\{0\leq y<1/2\}$ of the torus $\mathbb T^2=\mathbb R^2/\mathbb Z^2$ and the flow $X_t$ of a smooth velocity field $b$ on $[0,1]\times\mathbb T^2$. Let $0<\kappa<1/2$ and $0<\kappa'\leq1$. Suppose the flow changes the area of every measurable set by at most a factor $1/\kappa'$ at every time, and every disk of radius $\varepsilon$ contains at least a fraction $\kappa$ of both $X_1(A)$ and its complement. Bressan (2003) conjectured that then

$$\int_0^1\int_{\mathbb T^2}|D_xb(t,x)|\,dx\,dt\geq c(\kappa,\kappa')\log(1/\varepsilon)\,.$$

From 22 to 23 November 2026, AI agents tried to prove this bound. They proved it for several restricted classes of flows, proved some reductions and examples, and recorded many arguments that failed. On 24 and 25 November other sessions found flows that disprove the conjecture, with cost $O(\log(1/\varepsilon)/\log\log(1/\varepsilon))$. That proof is described in the [repository README](../README.md) and does not depend on any result in this folder.

Where a separate AI session checked a manuscript, the last column of the table links its report. Manuscripts are in [proofs/](proofs/) unless another folder is given.

## Lower bounds under additional assumptions

Each result proves the logarithmic lower bound, or a weaker bound, under an additional assumption on the flow.

| Assumption on the flow | Result | Manuscript | Review |
| --- | --- | --- | --- |
| None beyond Bressan's area bounds | The cost tends to infinity as $\varepsilon\to0$, with no rate. The proof applies the renormalization theorem of Bianchini and Bonicatto (2020) to the densities of the two colors. | [qualitative-cost.pdf](proofs/qualitative-cost.pdf) | |
| Divergence-free, and at each time a sum of at most $K$ shears, whose directions may change in time | The logarithmic bound, with constant proportional to $1/K$. Cooperman (2023) proved the case of one shear at a time. | [shear-directions.pdf](proofs/shear-directions.pdf) | |
| Steady, with velocities that omit a fixed open interval of directions | The logarithmic bound, with constant depending on the width of the interval. | [steady-directions.pdf](proofs/steady-directions.pdf) | |
| Steady and divergence-free, with spatial mean zero | The logarithmic bound. | [steady-zero-mean.pdf](proofs/steady-zero-mean.pdf) | [report](advisor/independent-sol-review-steady-zero-mean.md) |
| $N$ successive steady divergence-free flows of mean zero, each with its own stream function | The logarithmic bound with coefficient at least $c(\kappa)/(N6^N)$. The same holds if the velocities in each time interval commute in coordinates moving with the spatial mean. | [successive-steady-flows.pdf](proofs/successive-steady-flows.pdf) | [report](advisor/independent-sol-review-successive-steady-flows.md) |
| Circular vortices and shears, switched arbitrarily often, with the radii at which the angular speed changes in $K$ fixed intervals $[r,2r]$ | The logarithmic bound with coefficient at least $c(\kappa)/(K+1)$, for the sum of the costs of the individual fields. A second bound allows all radii if the variation at radii below $s$ is at most a constant times a positive power of $s$. | [mixing-by-moving-vortices.pdf](proofs/mixing-by-moving-vortices.pdf) | [report](advisor/independent-sol-review-moving-vortices.md) |
| Divergence-free, with the Fourier frequencies of the vertical velocity in the vertical variable between $-N$ and $N$ | The cost plus a constant is at least $c\log(1/((N+1)\varepsilon))$. | [directional-derivatives-and-mixing.pdf](proofs/directional-derivatives-and-mixing.pdf) | [report](advisor/independent-sol-review-directional-derivatives.md) |
| Area-preserving, with every horizontal material line a vertical translate of one graph | The cost is at least $3\kappa/(4\varepsilon)-1$. | page 1 of [approximating-the-colors-by-sets-of-finite-perimeter.pdf](proofs/approximating-the-colors-by-sets-of-finite-perimeter.pdf) | [report](advisor/independent-sol-review-perimeter-and-mixing.md) |
| Bounded compression, with disjoint final disks of positive total area whose preimages at every time have convex lifts to the plane | The logarithmic bound. | [dispersion-of-material-disks.pdf](proofs/dispersion-of-material-disks.pdf) | [report](advisor/sol-max/progress.md#23-november-2026--independent-review-of-following-the-material-in-a-family-of-final-disks) |
| At each time, more than half of a selected family of pairs of points of opposite colors have distances within a fixed ratio of each other | The logarithmic bound, even if the majority changes in time. | [distances-of-a-majority-of-pairs.pdf](proofs/distances-of-a-majority-of-pairs.pdf) | [report](advisor/sol-max/progress.md#23-november-2026--independent-review-of-distances-of-a-majority-of-transported-pairs) |
| A single shear that translates parallel strips by one of two amounts | Not a mixing bound: the exact maximum, at given total variation, of the average logarithm of the factor by which the shear increases the distance between pairs of points. At total variation one it is $\frac52\log\frac{1+\sqrt5}2$. | [two-valued-shears.pdf](proofs/two-valued-shears.pdf) | |

## Reductions, constructions and examples

| Result | Manuscript | Review |
| --- | --- | --- |
| Every smooth velocity can be approximated by a velocity determined by its average normal components on the edges of a triangular grid. The approximation costs at most a fixed factor more and is divergence-free if the original velocity is. A logarithmic bound on such grids, uniform in the grid spacing, would have proved the conjecture. The manuscript also bounds how fast a particle approaches a particle of the other color within one grid spacing, and gives a velocity supported on a few triangles that moves one particle toward many distant particles at small cost. | [triangular-grid-reduction.pdf](proofs/triangular-grid-reduction.pdf) | [report](advisor/independent-sol-review-triangular-grid-and-ellipse.md) |
| Smoothing the velocity of a vortex supported on an ellipse gives flows of cost at most $Cs$. Circular vortices and shears that reproduce their final particle positions with mean error at most $s^2$ cost at least $cs\log(1/s)$ in total. | [elliptic-vortex-approximation.pdf](proofs/elliptic-vortex-approximation.pdf) | [report](advisor/independent-sol-review-triangular-grid-and-ellipse.md) |
| A small error in the velocity, in a norm over space and time, gives a bound on mixing below a coarser grid spacing. For the elliptic vortex, the total cost of the polygonal pieces of the approximation can exceed the original cost by a factor growing like the logarithm of a logarithm. | [approximating-the-velocity-on-a-grid.pdf](proofs/approximating-the-velocity-on-a-grid.pdf) | [report](advisor/independent-sol-review-grid-approximation.md) |
| A smooth flow under which every fixed choice of sufficiently many nearby pairs of opposite colors accumulates large decreases of the average logarithm of their distance, while the two colors return exactly to their original halves. Summing such decreases therefore cannot bound the cost. | [distances-between-opposite-colors.pdf](proofs/distances-between-opposite-colors.pdf) | [report](advisor/independent-sol-review-color-boundaries.md) |
| A formula for the least cost of a prescribed motion of the blue region and of the total density, in terms of one scalar function at each time, and a local bound on the area that two arcs of the boundary sweep relative to each other. | [cost-of-moving-a-color-boundary.pdf](proofs/cost-of-moving-a-color-boundary.pdf) | [report](advisor/independent-sol-review-color-boundaries.md) |
| If every disk of radius $\varepsilon$ meets both colors in a fraction $\kappa$, then every set within area $\delta$ of the blue set has long boundary. A small bend of the original interface, of cost of order $s^2$, increases this bound at every scale between $s$ and a fixed radius, so the increases over scales cannot be added. | [approximating-the-colors-by-sets-of-finite-perimeter.pdf](proofs/approximating-the-colors-by-sets-of-finite-perimeter.pdf) | [report](advisor/independent-sol-review-perimeter-and-mixing.md) |
| Integrating, over all scales, the speed that a coarser approximation discards gives a bound of order $\log\log(1/\varepsilon)$ for circular vortices at all radii. Two adjacent patches show that choosing coordinate axes separately near each point does not remove the concentration of the diagonal derivatives. | [adding-velocity-errors-over-scales.pdf](proofs/adding-velocity-errors-over-scales.pdf) | [report](advisor/independent-sol-review-adding-velocity-errors.md) |
| After an expensive preparation, a flow of vanishing cost can make the least perimeter of every set within a fixed area $\delta$ of the blue set arbitrarily large. | [fixed-error-perimeter.pdf](advisor/sol-max/fixed-error-perimeter.pdf) | [report](advisor/independent-sol-review-fixed-error-perimeter.md) |
| For a packing of equal disks of radius $r$, a flow of cost $O(r^2)$ increases by order $r^2\log(1/r)$ the average, over $\delta$ in a fixed interval, of the logarithm of that least perimeter. | [averaged-error-perimeter.pdf](advisor/sol-max/averaged-error-perimeter.pdf) | [report](advisor/orchestrator/review-averaged-error-perimeter.md) |
| Every set of area one half with perimeter $P$ can be approximated, to arbitrary area accuracy, by the image of the lower half under a smooth area-preserving flow of cost at most $C(1+\log(1+P))$. | [preparing-a-set-of-finite-perimeter.pdf](proofs/preparing-a-set-of-finite-perimeter.pdf) | [report](advisor/work-comp-astra/progress.md#23-november-2026--independent-review-of-preparing-a-set-of-finite-perimeter) |
| If every disk of radius $\varepsilon$ in a fixed square of side $s$ contains a fraction $\kappa$ of each color, then a construction on a four-sheeted covering of the torus mixes every disk of radius $4\varepsilon$ in the torus with fraction $\kappa/128$, at cost $C(s)(1+A)$, where $A$ is the original cost. If the original flow changes areas by at most the factor $1/\lambda$, the new flow changes them by at most $1/\lambda^2$. | [localizing-mixing-on-torus-covers.pdf](advisor/sol-max/localizing-mixing-on-torus-covers.pdf) | [report](advisor/work-comp-astra/progress.md#source-matched-verdict-on-the-torus-cover-manuscript) |
| Consider sequences of half-turns of axis-parallel rectangles, each charged the square of its longer side. Up to changing a fixed area allowance, the least total charge that reproduces a coloring is comparable to the logarithm of the least perimeter of a set within that area of the coloring. | [rectangle-rearrangements-and-mixing.pdf](proofs/rectangle-rearrangements-and-mixing.pdf) | [report](advisor/sol-max/progress.md#23-november-2026--independent-review-of-rectangle-rearrangements-and-the-cost-of-mixing) |
| Half-turns of rectangles of total charge $B$ that follow a fixed smooth sine shear to within distance $e$ on a set of area $\gamma>0$ satisfy $\log\log(1/e)\leq C(\gamma)(1+B)\log(2+B)$. | [rectangle-turns-and-particle-positions.pdf](proofs/rectangle-turns-and-particle-positions.pdf) | [report](advisor/sol-max/progress.md#23-november-2026--independent-review-of-what-rectangle-turns-can-reproduce-about-a-shear) |
| For each bound on the cost and on the compression, a finite search computes a positive distance below which no fixed mass of opposite colors can be paired. With only $k$ spatial moments tested at depth $k$, prepared vertical strips keep the test satisfied up to depths exponential in the cost bound. | [a-finite-test-for-bounded-action.pdf](proofs/a-finite-test-for-bounded-action.pdf) | [report](advisor/work-comp-astra/progress.md#source-matched-review-of-the-original-sparse-finite-test) |
| For each observation scale $H$, two terminating searches either exclude mixing at every radius up to $H/2$ under the given bounds, or produce a smooth flow that mixes at radius $2H$ under weaker bounds. | [a-finite-test-with-smooth-witnesses.pdf](proofs/a-finite-test-with-smooth-witnesses.pdf) | [report](advisor/work-comp-astra/progress.md#source-matched-review-of-the-smooth-witness-procedure) |

## Arguments that failed

- A proposed proof for all steady divergence-free flows missed particles that circle the same saddle point several times, and it used a change of coordinates that fails when the mean velocity is nonzero. The counterexample is a flow that returns every particle to its starting point at time one and becomes a vertical shear after the mean horizontal velocity is subtracted. [The proposal](carbon/unconditional_steady_incompressible_proof.md) · [the counterexamples](astra/boundary-detour-audit.md)
- A proposed extension of the exact formula for two-valued shears to all shear profiles applied Jensen's inequality in the wrong direction. [The calculation](astra/boundary-detour-audit.md) · [the two-valued formula](advisor/shear-log-stretch.md)
- A construction that moves smaller and smaller disks has bounded total cost, but its first stage costs at least $1.412$ rather than the computed $0.447$, and the disks occupy a vanishing fraction of the torus. It is therefore not a counterexample with a fixed fraction of each color in every disk. [The construction](carbon/cantor_bullet_braiding_and_record_coarea.md) · [the corrected cost](advisor/cantor-disk-cost.md)
- A shear can make the rate of decrease of the logarithmic optimal transport cost between the two colors arbitrarily large, and entropic regularization does not change this. For quadratic cost the bound is uniform only while the transport plan is held fixed. [Logarithmic cost](astra/optimal-shear.md) · [entropic regularization](astra/entropic-shear.md) · [quadratic cost](astra/circle-projections.md) · [partial transport](astra/partial-quadratic.md)
- For small cost the time-one map is close to the identity outside a small set. A maximal-function bound in which the radius may grow independently of the separation of particles fails even for a shear whose time-one map is a translation. [Small cost](astra/projected-strain.md) · [the failed bound](astra/monotone-scale-sweep.md)
- Heat-kernel and resolvent energies of the two colors at many scales give partial bounds. Prepared stripes produce large instantaneous changes, and many narrow shear layers defeat a cutoff based only on large distortion. [Scalar calculation](carbon/eulerian_and_conveyor.md) · [resolvent energy](astra/conformal-log-energy.md) · [the shear layers](astra/capacity-and-displacement.md)
- A smooth flow of arbitrarily small cost can make the boundary between the colors dense in the torus while moving very little area. [The example](astra/thin-fingers.md)

The tables above contain the remaining examples that ruled out a proposed estimate: the bend of the interface, the flows that defeat a fixed or averaged error allowance in the perimeter, and the flow under which fixed pairs of opposite colors approach each other without mixing.

## The folders

| Folder | Contents |
| --- | --- |
| [proofs/](proofs/) | The manuscripts in the tables above, with their LaTeX sources. |
| [astra/](astra/) | The log [updates.md](astra/updates.md) and notes of the Codex agent that worked on analytic approaches, first as GPT-6.2 Astra at maximum reasoning effort and later as GPT-6.2 Sol at xhigh effort. |
| [carbon/](carbon/) | The log [updates.md](carbon/updates.md), notes and numerical scripts of the Gemini 4 Carbon agent at high effort, which worked on geometric approaches. |
| [advisor/](advisor/) | The notes and scripts of the agent that coordinated the work, the referee reports `independent-sol-review-*.md`, and the first drafts of two manuscripts in [drafts-2026-11-23/](advisor/drafts-2026-11-23/). |
| [advisor/orchestrator/](advisor/orchestrator/) | The handoff and the log of the GPT-6.2 Astra agent that coordinated the work on the afternoon of 23 November. |
| [advisor/sol-max/](advisor/sol-max/) | The log and manuscripts of a GPT-6.2 Sol agent at maximum reasoning effort, 23 November. |
| [advisor/work-comp-astra/](advisor/work-comp-astra/) | The log of a GPT-6.2 Astra agent that worked on a second computer, 23 November. |
| [advisor/astra-strengthening/](advisor/astra-strengthening/) | The five-page first version of the planar paper, written on 25 November, with its attempts and recommendation. |
| [ops/](ops/) | The scripts that ran the agents, switched models at a usage threshold, relayed messages between computers, and checked the copy on GitHub. |

Three manuscripts link to a log at its address before this folder existed: [a-finite-test-for-bounded-action](proofs/a-finite-test-for-bounded-action.tex) and [preparing-a-set-of-finite-perimeter](proofs/preparing-a-set-of-finite-perimeter.tex) to [advisor/work-comp-astra/progress.md](advisor/work-comp-astra/progress.md), and [distances-of-a-majority-of-pairs](proofs/distances-of-a-majority-of-pairs.tex) to [astra/pair-scales.md](astra/pair-scales.md). These sources are left as the referees checked them.

## Timeline

All times are New York time.

| Time | Event |
| --- | --- |
| 22 November, 19:25 | The project opens with Bressan's Conjecture 1 as the goal. |
| 22 November, 20:16 | Proof that the cost tends to infinity. |
| 22 November, 20:46 | The bound for at most $K$ shear directions. |
| 23 November, 02:05 to 09:43 | A proposed proof for all steady flows, and the counterexamples to it. |
| 23 November, 09:52 | The two agents on the first computer are stopped. Work continues on two other computers. |
| 23 November, 11:09 | The proof for steady flows of mean zero passes review. |
| 23 November, 16:17 | The remaining agents are stopped. The conjecture is still open. |
| 24 November, 10:02 | Research restarts on the first computer with Gemini Neon and Gemini Carbon sessions. |
| 25 November, 14:25 | The six-page proof of the counterexample and its review are published. |
| 25 November, 15:15 | The four-page proof and its review are published. |
| 25 November, 15:49 | The Lean proof of the counterexample is complete. |

The drafts, referee correspondence and numerical checks from 24 and 25 November are on the branches [research/neon-xhigh](https://github.com/nitromannitol/Bressan-Mixing/tree/research/neon-xhigh), [research/astra-simplification](https://github.com/nitromannitol/Bressan-Mixing/tree/research/astra-simplification/advisor/astra-simplification) and [research/astra-strengthening](https://github.com/nitromannitol/Bressan-Mixing/tree/research/astra-strengthening/advisor/astra-strengthening).

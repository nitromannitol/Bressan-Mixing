# Working notes on the optimal rate of the cost of mixing

On the torus $\mathbb T^2$ let $A_1=\{0\le y<1/2\}$. For a smooth divergence-free field $b$ on $[0,1]\times\mathbb T^2$ with flow $X_t$, the cost is $\int_0^1\int|D_xb|\,dx\,dt$. Let $M(\varepsilon)$ be the least cost of a flow that makes $X_1(A_1)$ $\frac14$-mixed at scale $\varepsilon$, and write $L=\log(1/\varepsilon)$. These are working notes, not papers: each section marked [PROVED] was checked by a separate referee, whose verdicts are in the `referee.md` file next to each notebook.

## What is proved

| Result | Where | Status |
| --- | --- | --- |
| $M(\varepsilon)\le CL/\log L$ | [paper](../../history/proofs/sweeping-parallel-bands.pdf) | Refereed; formalized in Lean |
| $M(\varepsilon)\ge c\log L$, that is $c\log\log(1/\varepsilon)$, for all flows | [paper](../../proofs/double-logarithmic-lower-bound.pdf); first proof in [research.md](research.md), Section 8; a second proof in [carbon/research.md](carbon/research.md), Section 15 | Refereed three times ([report](second-referee-sec8.md), [paper report](../../history/reviews/double-logarithmic-lower-bound-referee.md)) |
| The rate $L/\log L$ is optimal among turns of rectangles and vertical shears | [paper](../../proofs/turns-and-shears.pdf) | Refereed; formalized in Lean |
| Shears in two directions: for every composition $P$ of half-plane unit shifts of $\mathbb Z^2$, the number of pairs (initial row, column) with no point of the row mapped to the column is at most $37L_VL_H$; for smooth flows that are at each time a vertical or a horizontal shear, the row and column pushforwards of area differ from area by at most $74A_VA_H$ in total variation, and the record integrals are at most $2200A_VA_H$ | [astra/PROOF.md](astra/PROOF.md) | Refereed correct, with five local fixes ([report](astra/PROOF-referee.md)) |
| The rate $L/\log L$ is optimal among turns of rectangles and shears in **both** coordinate directions (shears of bounded variation; this adds the local turns of Section 7 of Hadžić, Seeger, Smart and Street, 2018, to the unit slides in both directions of their Section 6.3): every such composition that mixes at scale $\varepsilon\le e^{-16}$ costs at least $\frac{\kappa}{6400}\frac{L}{\log L}$ | [paper](../../proofs/turns-and-shears-two-directions.pdf); notebook proof in [turns-and-shears-two-directions/PROOF.md](turns-and-shears-two-directions/PROOF.md) | Refereed; formalized in Lean. The notebook proof was refereed correct, with three local fixes ([report](turns-and-shears-two-directions/referee.md)) |

## Toward the sharp rate for all flows

The target is $M(\varepsilon)\ge cL/\log L$ for every smooth flow, or flows that mix more cheaply. [SHARP-TARGET.md](SHARP-TARGET.md) states the pair-stretching inequality (S1), which implies the sharp bound.

- [research.md](research.md), Sections 11 to 31: reduction of (S1) to a bound on the number of times a pair of points must "restart" its doubling, a chain of refereed reductions, and Theorem 24.2: a core statement (CORE-FLAT) about flows driven by flat parallel shear sheets implies the sharp bound.
- [carbon/research.md](carbon/research.md), Sections 7 to 27: reductions through the concentration of the time-one displacement, obstructions to several routes, and the transfer of the discrete shear estimates to the torus (Section 27).
- [construction/research.md](construction/research.md): attempts at cheaper flows (Sections 1 to 14; every mechanism tried stalls at order $L/\log L$), and the combinatorics of compositions of vertical and horizontal shifts (Sections 17 to 20), including counterexamples to the exact constants.
- [astra/SHARP.md](astra/SHARP.md): an audit of the whole chain. The two-direction theorem settles the case of two shear families at any angle, but the reduction from general flows to two families fails: three smooth shear pulses of total cost $3/(2k)$ fold a set of area at least $7/32$ for every $k$ ([astra/RATE-PROOF.md](astra/RATE-PROOF.md), Section 3). That example does not mix faster.

## The open problem

The sharp rate for all flows is open. The remaining estimate has several equivalent forms in [astra/SHARP.md](astra/SHARP.md). One of them: for every smooth divergence-free flow of cost at most one, started from $A_1$, a uniform point and a uniform neighbor within distance $\rho$ of it at time one have opposite colors with probability at most $C(1+\log\ell)/\ell$, where $\ell=\log(1/\rho)$. The argument that this implies $M(\varepsilon)\ge cL/\log L$ has not been refereed. Another form: (S1) with a constant independent of the number of shear directions. No flow mixing more cheaply than order $L/\log L$ has been found.

## Files

- [research.md](research.md), [referee.md](referee.md), [second-referee-thm25.md](second-referee-thm25.md), [second-referee-sec8.md](second-referee-sec8.md), [scripts/](scripts/), [referee-scripts/](referee-scripts/): the main notebook, its referee reports and checks.
- [carbon/](carbon/research.md) and [construction/](construction/research.md): two further notebooks, each with its brief, referee report and scripts.
- [astra/](astra/README.md): the two-direction shear theorem and the audit of the reductions.
- [turns-and-shears-two-directions/](turns-and-shears-two-directions/PROOF.md): the sharp rate for turns and shears in both coordinate directions, its referee report and scripts.
- [SHARP-TARGET.md](SHARP-TARGET.md), [GLIMM-HINT.md](GLIMM-HINT.md), [brief.md](brief.md): the statements of the problems the notebooks address.

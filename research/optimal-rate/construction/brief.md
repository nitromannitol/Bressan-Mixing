# Can mixing be cheaper than L/log L?

## Setting

On the torus $\mathbb T^2=(\mathbb R/\mathbb Z)^2$ let $A_1=\{(x,y):0\le y<1/2\}$. For a smooth velocity field $b$ on $[0,1]\times\mathbb T^2$ let $X_t$ be its flow, and call
$$\operatorname{cost}(b)=\int_0^1\int_{\mathbb T^2}|D_xb(t,z)|\,dz\,dt$$
its cost, where $|D_xb|$ is the Frobenius norm. For $0<\kappa<1/2$, a set $E$ is $\kappa$-mixed at scale $\varepsilon$ if every disk $K$ of radius $\varepsilon$ satisfies $\kappa|K|\le|K\cap E|\le(1-\kappa)|K|$. Fix $\kappa=1/4$. Write $L=\log(1/\varepsilon)$ and let
$$M(\varepsilon)=\inf\{\operatorname{cost}(b):\ b\text{ smooth and divergence-free},\ X_1(A_1)\text{ is }\kappa\text{-mixed at scale }\varepsilon\}.$$

## Your goal

Two other agents are trying to prove the lower bound $M(\varepsilon)\ge cL/\log L$ for all smooth divergence-free flows. **Your job is the other direction: construct smooth divergence-free flows that mix $A_1$ at scale $\varepsilon$ at cost $o(L/\log L)$.** If you come to believe this is impossible, the next most valuable result is a precise theorem saying why: a lower bound of order $L/\log L$ for a class of flows that contains the mechanism you were trying to use.

## What is known

1. **The construction** (`refs/sweeping-parallel-bands.tex`, Theorem 1; exact grid implementation in `refs/construction.py`). It carries $A_1$ to the stripes $A_h$ of period $h=B^{-J}$ at cost $O(B+J)$. At each of $J$ widths it refines the stripes by a factor $B$ using quarter turns of squares, which cost $O(1)$ per width. The refinement needs vertical translations of half-columns; made separately they would cost about $B$ per width, but one family of vertical shears, swept across the torus with strip exchanges, supplies them at all widths at once, for a total cost $O(B)$. With $B=J=n$ this gives $L\approx n\log n$ at cost $O(n)$, so $O(L/\log L)$.
2. **It is optimal among turns and vertical shears** (`refs/turns-and-shears.tex`, Theorem 1, refereed and formalized in Lean). The proof follows $\log\max(d,\varepsilon)$ for pairs of points. A turn of cost $c$ raises its average by at most $10c$. Between two turns that move a point of the pair, vertical shears raise it only by the logarithm of the variation of their profiles over an arc of length comparable to the horizontal distance. A weak-type estimate over the $O(L)$ dyadic scales then gives $L\lesssim\rho+(1+\rho)\log(1+L\sigma)$ for turns of cost $\rho$ and shears of cost $\sigma$. **A cheaper flow must defeat one of these two steps:** raise the average log distance by more than a constant per unit of cost without turns, or make shears count more than logarithmically by repeatedly "resetting" pairs at a cost below that of a turn.
3. **What a cheaper flow cannot do** (from `refs/neon-notes.md`, refereed in `refs/neon-referee.md`). Read these before building anything.
   - Proposition 4.1 and Corollary 4.2: for every smooth divergence-free flow, passing successively through sets close to the stripes $A_{\ell_J},A_{\ell_{J-1}},\dots,A_{\ell_1}$ costs at least $J/512$. So a cheaper flow must interleave the widths, as the construction's shears already do; it cannot refine one width after another.
   - Section 4.2 and Section 5.4, item 6, record mechanisms that were tried and failed, each with the reason: alternating horizontal and vertical sweeps without turns, conjugating a sweep by a horizontal shear, baker-map and cat-map conjugation, funnelling columns through a narrow zone, curved or fractal sweeping fronts (a flux identity caps the gain), and commutators of horizontal and vertical staircase shears (one level refines by $B^2$ at cost $4B$, but the commutator cannot be reused across widths). Do not repeat these without addressing the stated obstruction.
   - Section 5 (Theorem 5.8 and its corollaries): for turns together with shears in both coordinate directions, the problem of Hadžić, Seeger, Smart and Street (`refs/hadzic-seeger-smart-street.pdf`, Section 6.3), every mixing composition costs at least of order $\sqrt L$, and beating $L/\log L$ requires both the shear cost and the total area turned to be $\omega(\log L)$, with product $\Omega(L)$. Corollary 3.6b: beating order $L$ with shears in many directions requires about $\varepsilon^{-2}$ tiny turns. So in this model the truth lies between $\sqrt L$ and $L/\log L$, and a cheaper composition, if one exists, has a definite shape.
4. **A hint that general flows can be cheaper than turns and shears.** `refs/elliptic-vortex-approximation.pdf`: reproducing a smooth elliptic vortex of cost $s$ by circular vortices and straight shears costs about $s\log(1/s)$. So smooth vortices, with angular velocity depending on the radius, do some motions more cheaply than the moves of item 2 can. Item 2 says nothing about them. `refs/carbon-notes.md`, Sections 2 to 4, proves logarithmic lower bounds when vortices are applied side by side over few steps; read what those hypotheses exclude.
5. **Background.** `refs/explicit-lower-bound.tex` proves the only explicit lower bound for all flows, a power of the iterated logarithm; its Section 1.2 explains which motions its argument handles badly (gradients of rank one, that is, shears in a direction that varies). `refs/earlier-attempts.md` lists earlier lower bounds for restricted classes and failed arguments. `refs/cooperman-shears.pdf` proves the logarithmic bound for one shear direction at each time; `refs/crippa-de-lellis.pdf` proves it for the $L^p$ norm of $D_xb$ with $p>1$, so a cheaper flow must have $|D_xb|$ concentrated (on curves or at points).

## Leads

These are suggestions; choose your own route.
- **The turns of the HSSS problem.** Look for a composition of turns and shears in both coordinate directions of cost $o(L/\log L)$, in the regime that item 3 leaves open. Horizontal shears could supply the horizontal motions that the quarter turns now provide, and could themselves be shared across widths.
- **Vortices in place of turns.** Can differential rotation do the work of a quarter turn, or reset pairs between shear sweeps, at a cost below a constant per width? Start by computing the cost of refining $A_{B\ell}$ to $A_\ell$ in one column with smooth vortices, and compare with item 2.
- **A second level of sharing.** The construction shares translations across widths but pays $O(1)$ per width for the turns. Look for a scheme in which the refinement steps are also shared, so that the cost is $o(J)$ for $J$ widths, while remaining interleaved as item 3 requires.
- **Lower bounds in the model you use.** If a mechanism keeps failing, prove the failure: extend the proof of item 2 to that mechanism.

## How to work

Record in `research.md` in this directory, as you go, every precise claim, every complete construction and every unresolved step, with the date and time. Give enough detail for an independent reader to check each step. Mark each section [PROVED], [HEURISTIC] or [NUMERICAL], and keep these apart.

A construction is a claim like any other. For each one, state the maps exactly, prove the cost bound, and prove the mixing. Where possible, check it numerically first: represent the maps exactly on a grid as permutations of cells, in the way `refs/construction.py` does, verify the final set, and compute the cost of every map. Compare the cost with $L/\log L$ over a range of parameters. Keep computations small: this Mac has little free disk, so delete large intermediate files.

If an idea fails, record the counterexample or the obstruction and move on. Continue after intermediate results.

## The referee

An independent referee checks every section of `research.md` marked [PROVED] and writes its verdicts to `referee.md` in this directory. Read `referee.md` whenever it changes. If it reports a gap or an error in one of your claims, fix the argument or withdraw the claim, and record the correction in `research.md` with the date. Do not edit `referee.md`.

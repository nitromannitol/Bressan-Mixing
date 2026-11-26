# A sharp lower bound for the cost of mixing in Bressan's problem

## Setting

On the torus $\mathbb T^2=(\mathbb R/\mathbb Z)^2$ let $A_1=\{(x,y):0\le y<1/2\}$. For a smooth velocity field $b$ on $[0,1]\times\mathbb T^2$ let $X_t$ be its flow, and call
$$\operatorname{cost}(b)=\int_0^1\int_{\mathbb T^2}|D_xb(t,z)|\,dz\,dt$$
its cost, where $|D_xb|$ is the Frobenius norm. For $0<\kappa<1/2$, a set $E$ is $\kappa$-mixed at scale $\varepsilon$ if every disk $K$ of radius $\varepsilon$ satisfies $\kappa|K|\le|K\cap E|\le(1-\kappa)|K|$. Fix $\kappa=1/4$. Write $L=\log(1/\varepsilon)$ and let
$$M(\varepsilon)=\inf\{\operatorname{cost}(b):\ b\text{ smooth and divergence-free},\ X_1(A_1)\text{ is }\kappa\text{-mixed at scale }\varepsilon\}.$$

## Main goal

Prove the sharp lower bound
$$M(\varepsilon)\ \ge\ c\,\frac{L}{\log L}$$
for all smooth divergence-free flows, with an absolute constant $c>0$ and all small $\varepsilon$. It would match the upper bound below and determine $M(\varepsilon)$ up to constants.

Partial results, in order of value:
- any lower bound that grows like a power of $L$, such as $cL^\alpha$;
- any lower bound of order $\log L$ or $\log\log L$;
- a proof for a substantially larger class of flows than those listed below, for instance flows whose velocity is at each time a sum of shears in arbitrarily many directions, or any class that contains smooth vortices.

If you come to believe the bound is false, construct flows of cost $o(L/\log L)$ instead.

## What is known

1. **Upper bound.** $M(\varepsilon)\le CL/\log L$ (`refs/sweeping-parallel-bands.tex`). The flows are compositions of three moves, each realized by a smooth divergence-free field: half and quarter turns of axis-parallel rectangles, at cost of order the square of the longer side, and vertical shears, at cost the total variation of the displacement profile. One family of shears supplies the vertical translations needed at about $\log L$ scales at once.
2. **Sharpness among turns and shears.** Every composition of turns of axis-parallel rectangles and vertical shears that mixes at scale $\varepsilon$ costs at least $c_\kappa L/\log L$. The statement and proof are Theorem 2.1 in `refs/discrete-model-notes.md`, Section 2.2; an independent referee checked them (`refs/discrete-model-referee.md`). The proof follows pairs of points, splits each trajectory into turns and pure-shear segments, and bounds the number of dyadic scales at which shears stretch a pair by a weak-type estimate. The loss of $\log L$ comes from summing over about $L$ dyadic scales.
3. **Extensions and a first explicit bound for all flows** (`refs/neon-notes.md`, refereed in `refs/neon-referee.md`; another agent is working on these notes, so treat them as a snapshot):
   - Section 3: the bound of item 2 extends to tilted rectangles, small disks, non-interleaved shears in rational directions, and general area-preserving maps in small disks charged at the cost of the cheapest flow that realizes them.
   - Section 2, Theorem 2.5: $M(\varepsilon)\ge10^{-7}(\log^*(1/\varepsilon))^{1/48}-1$ for all smooth divergence-free flows, where $\log^*$ is the iterated logarithm. It makes the compactness argument of `refs/qualitative-cost.pdf` quantitative. The referee marks it correct after fixes, and a second check is under way.
4. **Earlier results and obstructions.**
   - Crippa and De Lellis (2008, `refs/crippa-de-lellis.pdf`) proved the logarithmic bound for $L^p$ norms with $p>1$. Hadžić, Seeger, Smart and Street (2018, `refs/hadzic-seeger-smart-street.pdf`) proved it for the local Hardy space $h^1$.
   - Section 6 of the 2018 paper shows that their singular-integral estimate fails for $L^1$, because of a shear concentrated on a line. Its Theorem 7.1 proves the logarithmic bound for quarter turns of squares alone. Cooperman (2023, `refs/cooperman-shears.pdf`) proved it for one shear direction at each time.
   - `refs/earlier-attempts.md` lists lower bounds for restricted classes, reductions, and arguments that failed, each with the reason. Do not repeat a failed argument without addressing its stated obstruction.
   - A key obstruction (`refs/elliptic-vortex-approximation.pdf`): a smooth vortex of cost $s$ cannot be reproduced by turns and shears at cost below about $s\log(1/s)$. So item 2 does not transfer to general flows by approximation alone.

## Suggested directions

These are suggestions; choose your own route.
- **Pairs of points for smooth flows.** Find an inequality for smooth flows, in the spirit of the pair-stretching inequality behind item 2: the logarithm of the distance between two points of a pairing, in which shears count once per dyadic scale rather than once per unit of total variation.
- **A decomposition** of a general smooth field into a bounded number of pieces, each a shear or a field supported in small regions, whose costs add up to at most a constant times the original cost.
- **A multiscale potential** that increases by at most a constant times the cost per unit of $\log L$, tested first on shears, vortices, saddles and the construction of item 1.

## How to work

Develop ideas and proofs independently. Record in `research.md` in this directory, as you go, every precise claim, every complete argument and every unresolved step, with the date and time. Give enough detail for an independent reader to check each step. Mark each section [PROVED], [HEURISTIC] or [NUMERICAL], and keep these apart. Test proposed inequalities on explicit examples, starting with the construction in `refs/sweeping-parallel-bands.tex`, shears, vortices and rotations. If an idea fails, record the counterexample and move on. Continue after intermediate results. Keep computations small: this Mac has little free disk.

## The referee

An independent referee checks every section of `research.md` marked [PROVED] and writes its verdicts to `referee.md` in this directory. Read `referee.md` whenever it changes. If it reports a gap or an error in one of your claims, fix the argument or withdraw the claim, and record the correction in `research.md` with the date. Do not edit `referee.md`.

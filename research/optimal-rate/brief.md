# The optimal cost of mixing in Bressan's problem

## Setting

On the torus $\mathbb T^2=(\mathbb R/\mathbb Z)^2$ let $A_1=\{(x,y):0\le y<1/2\}$. For a smooth velocity field $b$ on $[0,1]\times\mathbb T^2$ let $X_t$ be its flow, and call
$$\operatorname{cost}(b)=\int_0^1\int_{\mathbb T^2}|D_xb(t,z)|\,dz\,dt$$
its cost, where $|D_xb|$ is the Frobenius norm. For $0<\kappa<1/2$, a set $E$ is $\kappa$-mixed at scale $\varepsilon$ if every disk $K$ of radius $\varepsilon$ satisfies $\kappa|K|\le|K\cap E|\le(1-\kappa)|K|$. Fix $\kappa=1/4$. Write $L=\log(1/\varepsilon)$ and let
$$M(\varepsilon)=\inf\{\operatorname{cost}(b):\ b\text{ smooth and divergence-free},\ X_1(A_1)\text{ is }\kappa\text{-mixed at scale }\varepsilon\}.$$
Bressan (2003, `refs/bressan-2003.pdf`) conjectured $M(\varepsilon)\ge cL$, also for flows that change areas by at most a bounded factor. That conjecture is false.

## What is known

1. **Upper bound.** $M(\varepsilon)\le CL/\log L$: `refs/sweeping-parallel-bands.tex` constructs the flows. They carry $A_1$ to horizontal stripes of period $h=B^{-J}$ at cost $C(B+J)$, using half turns and quarter turns of rectangles, each costing $O(\max(s_1,s_2)^2)$ for sides $s_1,s_2$, and vertical shears, each costing the total variation of its displacement profile.
2. **Qualitative lower bound.** $M(\varepsilon)\to\infty$ as $\varepsilon\to0$, with no rate: `refs/qualitative-cost.pdf`, by the renormalization theorem of Bianchini and Bonicatto (2020). No explicit lower bound that tends to infinity is known, not even one of order $\log\log L$.
3. **The discrete model.** `earlier/research.md`, Section 2.2 (Theorem 2.1) proves: every composition of half turns and quarter turns of rectangles and vertical shears that carries $A_1$ to within small area of a set $\kappa$-mixed at scale $\varepsilon$ costs at least $c_\kappa L/\log L$. Section 3.1 (Corollary 3.1) extends this to bi-Lipschitz maps supported in rectangles. An independent referee checked both (`earlier/referee.md`; Corollary 3.1 needs the local fix stated there). So the construction is optimal among these moves.
4. **Restricted classes and failed arguments.** `refs/earlier-attempts.md` lists earlier lower bounds for restricted classes of flows (shears in at most $K$ directions at each time, steady flows, vortices and shears, and others), reductions, and arguments that failed, with the reason each failed. Its links point to a repository you do not have; the summaries are what matters. Do not repeat a failed argument without addressing the stated obstruction. `refs/shear-directions.pdf`, `refs/elliptic-vortex-approximation.pdf` and `refs/rectangle-turns-and-particle-positions.pdf` are three of those manuscripts. `refs/cooperman-shears.pdf` proves the logarithmic bound for one shear direction at each time. `refs/hadzic-seeger-smart-street.pdf` (Hadžić, Seeger, Smart and Street 2018) proves the logarithmic bound for the local Hardy space $h^1$ in place of $L^1$ (Corollary 1.2), shows in Section 6 that their singular-integral estimate fails for $L^1$ because of a shear concentrated on a line, proposes in Section 6.3 a discrete problem with slides of strips and quarter turns of the torus, and proves in Theorem 7.1 the logarithmic bound for compositions of quarter turns of squares alone. Read Sections 6 and 7.
5. `earlier/` also contains work on a different question, about $L^p$ norms with $p>1$. Ignore it except where it helps here.

## Main goal: the order of $M(\varepsilon)$

Determine the order of growth of $M(\varepsilon)$ as $\varepsilon\to0$. Either of the following settles it.

- **Show $L/\log L$ is optimal:** prove $M(\varepsilon)\ge cL/\log L$ for all smooth divergence-free flows.
- **Show it is not:** construct smooth divergence-free flows that mix $A_1$ at scale $\varepsilon$ with cost $o(L/\log L)$.

Partial results in either direction are valuable. In order of priority:

- **Q1. An explicit rate.** Any explicit lower bound $M(\varepsilon)\ge\omega(\varepsilon)$ with $\omega(\varepsilon)\to\infty$, for all smooth divergence-free flows, would be new: for example $c\log\log L$, $c\log L$ or $cL^\alpha$. One route is to make the compactness argument of item 2 quantitative. Another is to bound the cost of approximating a general flow by the moves of item 3.
- **Q2. Larger discrete models.** Extend Theorem 2.1 to richer classes of moves, for example:
  - shears in both coordinate directions together with rectangle turns;
  - shears in any finite set of directions, or in arbitrary directions;
  - turns of rectangles that are not axis-parallel;
  - general area-preserving maps supported in small disks, with cost given by the cost of the cheapest flow realizing them.

  Find where each extension of the proof breaks, and whether the extra moves allow a cheaper construction.
- **Q3. Cheaper flows.** Identify which step of the proof of Theorem 2.1 a cheaper construction would have to defeat, and look for a mechanism outside the discrete model that does so.

## How to work

Start `research.md` with a short self-contained statement of Theorem 2.1 of `earlier/research.md`, with its proof or a precise reference to it, since the new work builds on it. Then develop ideas and proofs independently. Record in `research.md`, as you go, every precise claim, every complete argument and every unresolved step, with the date and time. Give enough detail for an independent reader to check each step. Keep three things clearly apart, and mark each section accordingly: [PROVED], [HEURISTIC] and [NUMERICAL]. Test proposed inequalities on explicit examples, starting with the construction of `refs/sweeping-parallel-bands.tex`, shears and rotations. If an idea fails, record the counterexample and move on. Continue after intermediate results. Keep computations small: this Mac has little free disk.

## The referee

An independent referee checks every section of `research.md` marked [PROVED] and writes its verdicts to `referee.md` in this directory. Read `referee.md` whenever it changes. If it reports a gap or an error in one of your claims, fix the argument or withdraw the claim, and record the correction in `research.md` with the date. Do not edit `referee.md`.

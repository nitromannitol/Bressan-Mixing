# Counterexamples to Bressan's mixing conjectures

[![Lean build](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml) [![Comparator](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml)

Ahmed Bou-Rabee and William Cooperman

> **The paper we are writing now, for arXiv:** *Superexponential mixing with shears and rotations* — [PDF](paper/bressan.pdf) · [LaTeX](paper/bressan.tex) · [notes on the draft](paper/README.md)

Bressan (2003) stated two conjectures on the cost of rearranging a fluid by a smooth, nearly incompressible flow, where the cost is the integral over space and time of the spatial gradient of the velocity. The first asserts that mixing the lower and upper halves of the torus to scale $\varepsilon$ in unit time costs at least a constant times $\log(1/\varepsilon)$. The second asserts the same lower bound for separating, to distance one, two sets of unit area that are $\varepsilon$-close, that is, matched by a measure-preserving map that moves each point by at most $\varepsilon$. We show that both conjectures are false: for every sufficiently small $\varepsilon$, each rearrangement can be done by a smooth area-preserving flow of cost $O(\log(1/\varepsilon)/\log\log(1/\varepsilon))$.

| | Conjecture 1: mixing | Conjecture 2: separation |
| --- | --- | --- |
| Disproof | [paper](proofs/sweeping-parallel-bands.pdf) · [LaTeX](proofs/sweeping-parallel-bands.tex) | [paper](proofs/separating-close-sets-in-the-plane.pdf) · [LaTeX](proofs/separating-close-sets-in-the-plane.tex) |
| Lean proof | [Theorem 1 and Corollaries 2 and 5](lean/README.md) | [Theorems 1 and 2](lean/README.md) |

Both disproofs rest on one construction: a smooth area-preserving flow that carries the lower half of the torus to horizontal stripes of period $B^{-J}$, up to a set of small area, at cost $O(B+J)$. It refines the stripes by a factor $B$ at each of $J$ widths by quarter turns of squares. The vertical translations that each refinement needs would cost about $B$ at each width if made separately; a single family of vertical shears, shared by all widths, supplies them at total cost $O(B)$.

Three further papers prove lower bounds. Every smooth area-preserving flow that mixes at scale $\varepsilon$ costs at least a constant times $\log\log(1/\varepsilon)$. Among compositions of turns of rectangles and shears, the rate $\log(1/\varepsilon)/\log\log(1/\varepsilon)$ of the construction is optimal, both when the shears are vertical and when they act in both coordinate directions. The optimal rate for all smooth flows is open ([Open question](#open-question)).

| Lower bound | Paper | Lean proof |
| --- | --- | --- |
| All smooth area-preserving flows: order $\log\log(1/\varepsilon)$ | [paper](proofs/double-logarithmic-lower-bound.pdf) · [LaTeX](proofs/double-logarithmic-lower-bound.tex) | Not formalized |
| Turns of rectangles and vertical shears: order $\log(1/\varepsilon)/\log\log(1/\varepsilon)$, which is optimal | [paper](proofs/turns-and-shears.pdf) · [LaTeX](proofs/turns-and-shears.tex) | [Theorem 1, Proposition 2, Corollary 3 and Lemma 4](lean/README.md#how-the-formal-proof-of-the-paper-mixing-by-turns-and-shears-follows-the-paper) |
| Turns of rectangles and shears in both coordinate directions: the same optimal order | [paper](proofs/turns-and-shears-two-directions.pdf) · [LaTeX](proofs/turns-and-shears-two-directions.tex) | [Theorem 1, Proposition 2 and Lemmas 3 and 4](lean/README.md#mixing-by-turns-and-shears-in-two-directions) |

## Conjecture 1: mixing on the torus

Let $\mathbb T^2=\mathbb R^2/\mathbb Z^2$, and color the lower half $A_1=\{(x,y)\in\mathbb T^2:0\leq y<1/2\}$ blue and its complement white. For a smooth velocity field $b$ on $[0,1]\times\mathbb T^2$, let $X_t$ be its flow, so that $\partial_tX_t(z)=b(t,X_t(z))$ and $X_0(z)=z$, and call $\int_0^1\int_{\mathbb T^2}|D_xb(t,z)|\,dz\,dt$ its cost, where $|D_xb|$ is the Frobenius norm. For $0<\kappa<1/2$, a set $E\subset\mathbb T^2$ is **$\kappa$-mixed at scale $\varepsilon$** if every disk $K$ of radius $\varepsilon$ satisfies $\kappa|K|\leq|K\cap E|\leq(1-\kappa)|K|$, where $|\cdot|$ denotes area.

Bressan's Conjecture 1 is the following. Let $0<\kappa<1/2$ and $0<\kappa'\leq1$. There is $c(\kappa,\kappa')>0$ with the following property. Let $b$ be a smooth velocity field on $[0,1]\times\mathbb T^2$ whose flow satisfies $\kappa'|\Omega|\leq|X_t(\Omega)|\leq|\Omega|/\kappa'$ for every measurable set $\Omega$ and every $t\in[0,1]$. If $0<\varepsilon<1/4$ and $X_1(A_1)$ is $\kappa$-mixed at scale $\varepsilon$, then the cost of $b$ is at least $c(\kappa,\kappa')\log(1/\varepsilon)$.

Write $L=\log(1/\varepsilon)$. Corollary 2 of the paper [*A counterexample to Bressan's mixing conjecture*](proofs/sweeping-parallel-bands.pdf) states the following. There are an absolute constant $C$ and, for every sufficiently small $\varepsilon>0$, a smooth divergence-free velocity field $b_\varepsilon$ on $[0,1]\times\mathbb T^2$ with flow $X^\varepsilon_t$, such that the cost of $b_\varepsilon$ is at most $CL/\log L$ and

$$\lim_{\varepsilon\to0}\,\sup_K\left|\frac{|K\cap X^\varepsilon_1(A_1)|}{|K|}-\frac12\right|=0\,,$$

where the supremum is over all disks $K$ of radius $\varepsilon$. The flow of a divergence-free field preserves area, so Bressan's hypothesis holds with $\kappa'=1$, and $X^\varepsilon_1(A_1)$ is $\kappa$-mixed at scale $\varepsilon$ for each fixed $\kappa<1/2$ once $\varepsilon$ is small. The cost divided by $\log(1/\varepsilon)$ tends to zero, so no constant $c(\kappa,\kappa')$ exists.

Corollary 5 of the paper gives one field that is accurate at all radii: for $0<\varepsilon<1/4$ and $0<\delta\leq1$, with $M=\log(1/(\varepsilon\delta))$ sufficiently large, there is a smooth divergence-free field of cost $O(M/\log M)$ whose flow makes the blue fraction $|K\cap X_1(A_1)|/|K|$ of every disk $K$ of every radius between $\varepsilon$ and $1/2$ lie within $\delta$ of one half. A [note](proofs/stronger-gradient-norms.md) modifies the smoothing in the proof of Theorem 1 so that the gradient of the velocity is also bounded pointwise by a power of $1/\varepsilon$. For the resulting fields, which mix as in Corollary 2, the integral in time of the Orlicz norm $\|D_xb(t,\cdot)\|_{L^\Phi}$ is $o(\log(1/\varepsilon))$ for every finite Young function $\Phi$ with $\Phi(s)=o(s\log\log s)$.

## Conjecture 2: separating nearby sets

Bressan's Conjecture 2 is the following. Let $m\geq2$ and $\kappa'>0$. There is $c(m,\kappa')>0$ with the following property. Let $X,Y\subset\mathbb R^m$ be sets of unit measure, and assume that there is a measure-preserving map $\phi:X\to Y$ with $|x-\phi(x)|\leq\varepsilon$ for every $x\in X$. If the flow $\Psi_t$ of a smooth velocity field $f$ on $[0,T]\times\mathbb R^m$ changes the measure of every set by at most a factor $1/\kappa'$ for $0\leq t\leq T$, and $|\Psi_T(x)-\Psi_T(y)|\geq1$ for all $x\in X$ and $y\in Y$, then

$$\int_0^T\int_{\mathbb R^m}|D_xf(t,z)|\,dz\,dt\geq c(m,\kappa')\,|\log\varepsilon|\,.$$

Bressan did not state on what the constant depends; here it may depend only on $m$ and $\kappa'$.

Theorem 1 of the paper [*Mixing at bounded speed and separating nearby sets in the plane*](proofs/separating-close-sets-in-the-plane.pdf) states the following. There is an absolute constant $C$ such that, for every sufficiently small $\varepsilon>0$, there are a bounded open set $X\subset\mathbb R^2$ of area one and a smooth divergence-free velocity field $f$ on $[0,1]\times\mathbb R^2$, supported in a fixed box, whose time-one map $P$ satisfies $P(X)\subset\{y<-1/2\}$ and $P(X+(0,\varepsilon))\subset\{y>1/2\}$, with $\sup|f|\leq C$ and cost at most $CL/\log L$. The translation by $(0,\varepsilon)$ is a measure-preserving map from $X$ to $Y=X+(0,\varepsilon)$, the flow preserves area, and the two images lie in half-planes at distance one, so the conjecture fails with $m=2$, $T=1$ and $\kappa'=1$. Taking products with a cube gives the same in every dimension $m>2$.

This flow is a localized and dilated copy of a flow on the torus. Theorem 2 of the same paper gives, for every multiple of four $n\geq8$, flows on the torus that carry $A_1$ to within small area of the stripes of period $n^{-n}$ at cost $O(n)$, as the construction for Conjecture 1 does with $B=J=n$, and whose maximum speed is at most $1/4+C/n$. They first refine the stripes twice by slow motions and then run that construction at a small spatial scale. Lifted to the plane, their trajectories therefore stay in a bounded region. The constant $1/4$ cannot be lowered: the time-one map must carry part of $A_1$ into the disk of radius $\varepsilon$ centered at height $3/4$, every point of which is at distance at least $1/4-\varepsilon$ from $A_1$.

## Idea of the proof

In the paper on Conjecture 1, Corollary 2 follows from Theorem 1, which states that there is an absolute constant $C$ such that, for every multiple of four $B\geq8$, every integer $J\geq1$ and every $\eta>0$, a smooth divergence-free field of cost at most $C(B+J)$ carries $A_1$ to within area $\eta$ of the horizontal stripes $A_h=\{(x,y):0\leq y\bmod h<h/2\}$ of period $h=B^{-J}$. On every vertical segment the integral of $\mathbf 1_{A_h}-1/2$ is at most $h/4$ in absolute value, so integrating along the vertical chords of a disk shows that every disk of radius $\varepsilon<1/4$ meets $A_h$ in a fraction within $h/(2\pi\varepsilon)$ of one half. Take $\eta=h^2$ and $B=J=n$, where $n$ is the least multiple of four such that $n\geq8$ and $n^{1-n}\leq\varepsilon$. Then $h\leq\varepsilon/n$ and $n=O(L/\log L)$.

![The blue set at six times of the flow, from A_1 to A_h](proofs/figures/flow.png)

*Figure 1 of the paper: the blue set at six times of the flow, from $A_1$ to $A_{1/64}$, for $B=8$ and $J=2$; the flow inverts the maps in decreasing order of their labels $t$, so the line $\{x=t\}$ moves to the left and refines the stripes as it passes.*

Theorem 1 rests on an exact identity at a single width $\ell$, with $1/(B\ell)$ an integer. Cut the torus into vertical columns of width $\ell$ and each column into squares of side $\ell$. If the blue set is $A_{B\ell}$, then each square has one color. Translating the right half of every column vertically by $B\ell/2$, half a period, makes exactly one vertical half of each square blue. A quarter turn of each square, in the direction that moves its blue half to the bottom, then gives $A_\ell$. Doing this at the widths $\ell=1/B,1/B^2,\dots,h$ in turn carries $A_1$ to $A_h$. The quarter turns cost $O(\ell^2)$ each, so $O(1)$ at each width. The translations at one width form a shear with jumps of size $B\ell/2$ at $2/\ell$ places, which costs $B$, so this construction costs about $BJ$, a constant times $\log(1/h)$ when $B$ is fixed.

![Identity (1) in one period of a column](proofs/figures/refine.png)

*Figure 2 of the paper: translating the right half $R_I$ by half a period, then turning each square so that its blue half moves to the bottom, carries $A_{B\ell}$ to $A_\ell$.*

The main step obtains the translations at all widths from one family of vertical shears. For $t$ in a mesh of $[0,1]$ of size $\tau=h/4$, the shear $S_t$ translates the points to the right of the vertical line $\{x=t\}$ upward by $B\tau$, and the shears are applied in increasing order of $t$. Together they translate by a total distance $B$, at cost $O(B)$. To translate the right half of a column, the construction exchanges it, just after the line $\{x=t\}$ passes the column, with a strip of the same width at distance $\ell$ to the right of the column, and it exchanges the two strips back after $t$ has increased by $\ell/2$. In between, the half-column lies to the right of the line and is translated by $B\ell/2$, while the other strip lies to the left of the line and misses this translation. This changes the result only by vertical translations through multiples of $h$, which leave $A_h$ unchanged. The maps at finer widths that come between an exchange and its reverse act between the two strips, so they commute with the exchange. Each exchange is a composition of half turns of rectangles of side at most $2\ell$, and the exchanges cost $O(1)$ at each width, so the total cost is $O(B+J)$.

![Space-time diagram of one exchange](proofs/figures/exchange.png)

*Figure 3 of the paper: position $x$ against label $t$; between $t_1$ and $t_2$ the content of $R_I$ (blue) lies in $P_I$, to the right of the line $x=t$, where the shears (white lines) translate it by $\Delta$, while the content of $P_I$ (gray) misses them.*

Lemma 4 of the paper makes each rotation smooth. For an integer $p\geq1$, the level curves of $H(z)=\frac12\|z\|_{2p}^2$ in the square $(-1,1)^2$ below the level $1/2$ all have the same period under the Hamiltonian flow of $H$. After a cutoff, this flow at a fixed time is the quarter turn of the square outside a set of small area, at a cost bounded independently of $p$. An affine change of variables gives the half turn of a rectangle with sides $s_1$ and $s_2$ at cost $C\max(s_1,s_2)^2$.

## Earlier results

Bressan (2003) proved the analogue of Conjecture 1 for sorting a row of black and white books that is mixed at scale $\varepsilon$, when a block of black books may be exchanged with an adjacent block of white books at a cost equal to their combined length. Crippa and De Lellis (2008, Theorem 6.2) proved Conjecture 1 with the $L^1$ norm of $D_xb$ in space replaced by the $L^p$ norm, for every $p>1$ and with a constant that also depends on $p$. Hadžić, Seeger, Smart and Street (2018, Corollary 1.2) proved it with the $L^1$ norm replaced by the norm of the local Hardy space $h^1$, which contains $L^p$ for every $p>1$, and (Theorem 7.1) proved the analogue of the conjecture for compositions of quarter turns of squares. Cooperman (2023, Theorem 1) proved a version of Conjecture 1 for velocities that are a shear at each time, that is, for which all the vectors $b(t,\cdot)$ are parallel at each time. Brué, Colombo and Johansson (2025, Theorem 1.5 and (1.16)) proved, for a fixed divergence-free velocity field that is periodic in time and lies in $W^{1,p}$ for some $p>1$, a lower bound on the mixing scale at large times. The flows above use rotations of squares and rectangles as well as shears, and they depend on $\varepsilon$.

## Open question

The optimal rate is open. The cost of mixing at scale $\varepsilon$ must tend to infinity as $\varepsilon\to0$ ([proof](history/proofs/qualitative-cost.pdf)), for area-preserving flows the best known lower bound is of order $\log\log(1/\varepsilon)=\log L$, and the flows above cost $O(L/\log L)$. The paper [*A double logarithmic lower bound for the cost of mixing*](proofs/double-logarithmic-lower-bound.pdf) proves that every smooth divergence-free field $b$ on $[0,1]\times\mathbb T^2$ whose flow makes $X_1(A_1)$ $\frac14$-mixed at scale $\varepsilon<1/16$ has cost at least $\log\log(1/\varepsilon)/(2.6\cdot10^{10})-1$, and at least $10^{-15}\log\log(1/\varepsilon)$. Consequently, a smooth divergence-free field with $\|D_xb(t,\cdot)\|_{L^1}\leq C$ for $0\leq t\leq T$ makes $X_T(A_1)$ $\frac14$-mixed at scale $\varepsilon$ only if $\varepsilon\geq\exp(-\exp(2.6\cdot10^{10}(CT+1)))$. This supersedes the bound $10^{-7}(\log^*(1/\varepsilon))^{1/48}-1$, where $\log^*$ is the iterated logarithm, of the earlier paper [*An explicit lower bound for the cost of mixing*](history/proofs/explicit-lower-bound.pdf). The paper [*Mixing by turns and shears*](proofs/turns-and-shears.pdf) proves that $L/\log L$ is optimal among compositions of half turns of rectangles, quarter turns of squares and vertical shears $(x,y)\mapsto(x,y+g(x))$, when a turn costs the square of the longer side of its rectangle and a shear costs the total variation of $g$. The paper [*Mixing by turns and shears in two directions*](proofs/turns-and-shears-two-directions.pdf) proves that the rate $L/\log L$ is also optimal when horizontal shears $(x,y)\mapsto(x+g(y),y)$ are allowed. [Working notes](research/optimal-rate/README.md) on this question state the remaining estimate in several equivalent forms.

## Formalization

Lean proves the two counterexamples and the optimality bounds for turns and shears in one or two coordinate directions.
The [Lean README](lean/README.md) gives the twenty-four comparator statements and records how the formal statements read relative to the papers.

## Files

| File | Contents |
| --- | --- |
| [paper/bressan.pdf](paper/bressan.pdf) | **The paper we are writing for submission to arXiv**: *Superexponential mixing with shears and rotations*, a short paper on the counterexample to Conjecture 1 and its optimality among turns and vertical shears ([folder](paper/README.md)) |
| [proofs/sweeping-parallel-bands.pdf](proofs/sweeping-parallel-bands.pdf) | The paper *A counterexample to Bressan's mixing conjecture*, on Conjecture 1 |
| [proofs/separating-close-sets-in-the-plane.pdf](proofs/separating-close-sets-in-the-plane.pdf) | The paper *Mixing at bounded speed and separating nearby sets in the plane*, on Conjecture 2 and on the speed of the mixing flow |
| [proofs/turns-and-shears.pdf](proofs/turns-and-shears.pdf) | The paper *Mixing by turns and shears*, on the optimal cost of mixing by compositions of half turns of rectangles, quarter turns of squares and vertical shears |
| [proofs/turns-and-shears-two-directions.pdf](proofs/turns-and-shears-two-directions.pdf) | The paper *Mixing by turns and shears in two directions*, which proves that the rate $L/\log L$ remains optimal when horizontal shears are allowed as well |
| [proofs/double-logarithmic-lower-bound.pdf](proofs/double-logarithmic-lower-bound.pdf) | The paper *A double logarithmic lower bound for the cost of mixing*, which proves that a smooth divergence-free flow that makes $X_1(A_1)$ $\frac14$-mixed at scale $\varepsilon<1/16$ costs at least $10^{-15}\log\log(1/\varepsilon)$ |
| [proofs/stronger-gradient-norms.md](proofs/stronger-gradient-norms.md) | A note on mixing at sublogarithmic cost when the $L^1$ norm of the gradient is replaced by an Orlicz norm |
| [site/index.html](site/index.html) | An illustrated encyclopedia-style article on Bressan's mixing conjecture and its disproof, with exact interactive animations of the construction |
| [lean/](lean/README.md) | The Lean proof, its coverage and how to check it |
| [references/](references/README.md) | Local copies of the cited papers, and a [comparison](references/formulations.md) of Bressan's two conjectures with Corollary 2 of the paper on Conjecture 1, Theorem 1 of the paper on Conjecture 2, and the formulations of Crippa and De Lellis (2008), Cooperman (2023), and Brué, Colombo and Johansson (2025) |
| [research/optimal-rate/](research/optimal-rate/README.md) | Working notes on the optimal rate of the cost of mixing: what is proved, the reductions, and the open problem |
| [history/](history/README.md) | Lower bounds for restricted classes of flows, arguments that failed, earlier drafts, and the superseded paper with a lower bound by a power of the iterated logarithm |

The LaTeX source of each paper is next to its PDF.

## Use of artificial intelligence

AI agents found, checked and wrote the mathematics in this repository, without human mathematical input. The authors set the goal, to prove Bressan's Conjecture 1 as stated, and ran the agents in a loop. Research agents, each in its own session, recorded every claim and its argument in a shared repository. A coordinating agent checked each claimed step, returned every error and gap to the agent that made the claim, and wrote out the results that survived. Separate sessions, without contact with the other agents, refereed each manuscript, and their objections went back through the same loop. The agents were Codex agents running GPT-6.2 Astra and GPT-6.2 Sol, Gemini agents running Gemini 4 Carbon and Gemini 4 Neon, and Claude Code agents running Claude Opus 5.5. A GPT-6.2 Astra agent found the constructions of the two counterexamples, GPT-6.2 Sol sessions refereed them, and Claude Opus 5.5 agents wrote the exposition. A Gemini 4 Neon agent found the double logarithmic lower bound, and a Gemini 4 Carbon agent independently found a bound of the same order. A Gemini 4 Neon agent found the lower bound for turns and vertical shears, and a GPT-6.2 Astra agent found the lower bound for turns and shears in two directions. Each paper names the agents that found, checked and wrote it. The authors take responsibility for the mathematical content and presentation of the papers.

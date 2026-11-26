# Counterexamples to Bressan's mixing conjectures

Ahmed Bou-Rabee and William Cooperman

[![Lean build](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml) [![Comparator](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml)

Bressan (2003) stated two conjectures on the cost of rearranging a fluid by a smooth, nearly incompressible flow, where the cost is the integral over space and time of the spatial gradient of the velocity. The first asserts that mixing the lower and upper halves of the torus to scale $\varepsilon$ in unit time costs at least a constant times $\log(1/\varepsilon)$. The second asserts the same lower bound for separating, to distance one, two sets of unit area that are $\varepsilon$-close, that is, matched by a measure-preserving map that moves each point by at most $\varepsilon$. We show that both conjectures are false: for every sufficiently small $\varepsilon$, each rearrangement can be done by a smooth area-preserving flow of cost $O(\log(1/\varepsilon)/\log\log(1/\varepsilon))$.

| | Conjecture 1: mixing | Conjecture 2: separation |
| --- | --- | --- |
| Disproof | [paper](proofs/sweeping-parallel-bands.pdf) · [LaTeX](proofs/sweeping-parallel-bands.tex) | [companion paper](proofs/separating-close-sets-in-the-plane.pdf) · [LaTeX](proofs/separating-close-sets-in-the-plane.tex) |
| Lean proof | [Theorem 1 and Corollaries 2 and 5](lean/README.md) | in progress |

Both disproofs rest on Theorem 1 of the paper, which carries the lower half of the torus to horizontal stripes of period $B^{-J}$, up to a set of small area, at cost $O(B+J)$. It refines the stripes by a factor $B$ at each of $J$ widths by quarter turns of squares. The vertical translations that each refinement needs would cost about $B$ at each width if made separately; a single family of vertical shears, shared by all widths, supplies them at total cost $O(B)$.

## Conjecture 1: mixing on the torus

Let $\mathbb T^2=\mathbb R^2/\mathbb Z^2$, and color the lower half $A_1=\{(x,y)\in\mathbb T^2:0\leq y<1/2\}$ blue and its complement white. For a smooth velocity field $b$ on $[0,1]\times\mathbb T^2$, let $X_t$ be its flow, so that $\partial_tX_t(z)=b(t,X_t(z))$ and $X_0(z)=z$, and call $\int_0^1\int_{\mathbb T^2}|D_xb(t,z)|\,dz\,dt$ its cost, where $|D_xb|$ is the Frobenius norm. For $0<\kappa<1/2$, a set $E\subset\mathbb T^2$ is **$\kappa$-mixed at scale $\varepsilon$** if every disk $K$ of radius $\varepsilon$ satisfies $\kappa|K|\leq|K\cap E|\leq(1-\kappa)|K|$, where $|\cdot|$ denotes area.

Bressan's Conjecture 1 is the following. Let $0<\kappa<1/2$ and $0<\kappa'\leq1$. There is $c(\kappa,\kappa')>0$ with the following property. Let $b$ be a smooth velocity field on $[0,1]\times\mathbb T^2$ whose flow satisfies $\kappa'|\Omega|\leq|X_t(\Omega)|\leq|\Omega|/\kappa'$ for every measurable set $\Omega$ and every $t\in[0,1]$. If $0<\varepsilon<1/4$ and $X_1(A_1)$ is $\kappa$-mixed at scale $\varepsilon$, then the cost of $b$ is at least $c(\kappa,\kappa')\log(1/\varepsilon)$.

Write $L=\log(1/\varepsilon)$. Corollary 2 of the [paper](proofs/sweeping-parallel-bands.pdf) states the following. There are an absolute constant $C$ and, for every sufficiently small $\varepsilon>0$, a smooth divergence-free velocity field $b_\varepsilon$ on $[0,1]\times\mathbb T^2$ with flow $X^\varepsilon_t$, such that the cost of $b_\varepsilon$ is at most $CL/\log L$ and

$$\lim_{\varepsilon\to0}\,\sup_K\left|\frac{|K\cap X^\varepsilon_1(A_1)|}{|K|}-\frac12\right|=0\,,$$

where the supremum is over all disks $K$ of radius $\varepsilon$. The flow of a divergence-free field preserves area, so Bressan's hypothesis holds with $\kappa'=1$, and $X^\varepsilon_1(A_1)$ is $\kappa$-mixed at scale $\varepsilon$ for each fixed $\kappa<1/2$ once $\varepsilon$ is small. The cost divided by $\log(1/\varepsilon)$ tends to zero, so no constant $c(\kappa,\kappa')$ exists.

Corollary 5 of the paper gives one field that is accurate at all radii: for $0<\varepsilon<1/4$ and $0<\delta\leq1$, with $M=\log(1/(\varepsilon\delta))$ sufficiently large, there is a smooth divergence-free field of cost $O(M/\log M)$ whose flow makes the blue fraction $|K\cap X_1(A_1)|/|K|$ of every disk $K$ of every radius between $\varepsilon$ and $1/2$ lie within $\delta$ of one half. A [note](proofs/stronger-gradient-norms.md) modifies the smoothing in the proof of Theorem 1 so that the gradient of the velocity is also bounded pointwise by a power of $1/\varepsilon$. For the resulting fields, which mix as in Corollary 2, the integral in time of the Orlicz norm $\|D_xb(t,\cdot)\|_{L^\Phi}$ is $o(\log(1/\varepsilon))$ for every finite Young function $\Phi$ with $\Phi(s)=o(s\log\log s)$.

## Conjecture 2: separating nearby sets

Bressan's Conjecture 2 is the following. Let $m\geq2$ and $\kappa'>0$. There is $c(m,\kappa')>0$ with the following property. Let $X,Y\subset\mathbb R^m$ be sets of unit measure, and assume that there is a measure-preserving map $\phi:X\to Y$ with $|x-\phi(x)|\leq\varepsilon$ for every $x\in X$. If the flow $\Psi_t$ of a smooth velocity field $f$ on $[0,T]\times\mathbb R^m$ changes the measure of every set by at most a factor $1/\kappa'$ for $0\leq t\leq T$, and $|\Psi_T(x)-\Psi_T(y)|\geq1$ for all $x\in X$ and $y\in Y$, then

$$\int_0^T\int_{\mathbb R^m}|D_xf(t,z)|\,dz\,dt\geq c(m,\kappa')\,|\log\varepsilon|\,.$$

Bressan did not state on what the constant depends; this form follows the companion paper.

Theorem 1 of the [companion paper](proofs/separating-close-sets-in-the-plane.pdf) states the following. There is an absolute constant $C$ such that, for every sufficiently small $\varepsilon>0$, there are a bounded open set $X\subset\mathbb R^2$ of area one and a smooth divergence-free velocity field $f$ on $[0,1]\times\mathbb R^2$, supported in a fixed box, whose time-one map $P$ satisfies $P(X)\subset\{y<-1/2\}$ and $P(X+(0,\varepsilon))\subset\{y>1/2\}$, with $\sup|f|\leq C$ and cost at most $CL/\log L$. The translation by $(0,\varepsilon)$ is a measure-preserving map from $X$ to $Y=X+(0,\varepsilon)$, the flow preserves area, and the two images lie in half-planes at distance one, so the conjecture fails with $m=2$, $T=1$ and $\kappa'=1$. Taking products with a cube gives the same in every dimension $m>2$.

The flow of Theorem 1 of the companion paper is a localized and dilated copy of a flow on the torus. Theorem 2 of the companion paper gives, for every multiple of four $n\geq8$, flows on the torus that carry $A_1$ to within small area of the stripes of period $n^{-n}$ at cost $O(n)$, as Theorem 1 of the paper does with $B=J=n$, and whose maximum speed is at most $1/4+C/n$. They first refine the stripes twice by slow motions and then run the flow of Theorem 1 at a small spatial scale. Lifted to the plane, their trajectories therefore stay in a bounded region. The constant $1/4$ cannot be lowered: the time-one map must carry part of $A_1$ into the disk of radius $\varepsilon$ centered at height $3/4$, every point of which is at distance at least $1/4-\varepsilon$ from $A_1$.

## Idea of the proof

Corollary 2 follows from Theorem 1 of the paper, which states that there is an absolute constant $C$ such that, for every multiple of four $B\geq8$, every integer $J\geq1$ and every $\eta>0$, a smooth divergence-free field of cost at most $C(B+J)$ carries $A_1$ to within area $\eta$ of the horizontal stripes $A_h=\{(x,y):0\leq y\bmod h<h/2\}$ of period $h=B^{-J}$. On every vertical segment the integral of $\mathbf 1_{A_h}-1/2$ is at most $h/4$ in absolute value, so integrating along the vertical chords of a disk shows that every disk of radius $\varepsilon<1/4$ meets $A_h$ in a fraction within $h/(2\pi\varepsilon)$ of one half. Take $\eta=h^2$ and $B=J=n$, where $n$ is the least multiple of four such that $n\geq8$ and $n^{1-n}\leq\varepsilon$. Then $h\leq\varepsilon/n$ and $n=O(L/\log L)$.

Theorem 1 rests on an exact identity at a single width $\ell$, with $1/(B\ell)$ an integer. Cut the torus into vertical columns of width $\ell$ and each column into squares of side $\ell$. If the blue set is $A_{B\ell}$, then each square has one color. Translating the right half of every column vertically by $B\ell/2$, half a period, makes exactly one vertical half of each square blue. A quarter turn of each square, in the direction that moves its blue half to the bottom, then gives $A_\ell$. Doing this at the widths $\ell=1/B,1/B^2,\dots,h$ in turn carries $A_1$ to $A_h$. The quarter turns cost $O(\ell^2)$ each, so $O(1)$ at each width. The translations at one width form a shear with jumps of size $B\ell/2$ at $2/\ell$ places, which costs $B$, so this construction costs about $BJ$, a constant times $\log(1/h)$ when $B$ is fixed.

The main step obtains the translations at all widths from one family of vertical shears. For $t$ in a mesh of $[0,1]$ of size $\tau=h/4$, the shear $S_t$ translates the points to the right of the vertical line $\{x=t\}$ upward by $B\tau$, and the shears are applied in increasing order of $t$. Together they translate by a total distance $B$, at cost $O(B)$. To translate the right half of a column, the construction exchanges it, just after the line $\{x=t\}$ passes the column, with a strip of the same width at distance $\ell$ to the right of the column, and it exchanges the two strips back after $t$ has increased by $\ell/2$. In between, the half-column lies to the right of the line and is translated by $B\ell/2$, while the other strip lies to the left of the line and misses this translation. This changes the result only by vertical translations through multiples of $h$, which leave $A_h$ unchanged. The maps at finer widths that come between an exchange and its reverse act between the two strips, so they commute with the exchange. Each exchange is a composition of half turns of rectangles of side at most $2\ell$, and the exchanges cost $O(1)$ at each width, so the total cost is $O(B+J)$.

Lemma 4 of the paper makes each rotation smooth. For an integer $p\geq1$, the level curves of $H(z)=\frac12\|z\|_{2p}^2$ in the square $(-1,1)^2$ below the level $1/2$ all have the same period under the Hamiltonian flow of $H$. After a cutoff, this flow at a fixed time is the quarter turn of the square outside a set of small area, at a cost bounded independently of $p$. An affine change of variables gives the half turn of a rectangle with sides $s_1$ and $s_2$ at cost $C\max(s_1,s_2)^2$.

The exchange of two strips while shears act between them, and the smooth rotations, appeared in the first version of the paper, which followed pairs of particles through all widths and then corrected the colors in a small set of squares. The new step of the present version is the choice of the direction of each quarter turn, which makes the refinement exact.

## Earlier results

Bressan (2003) proved the analogue of Conjecture 1 for sorting a row of black and white books that is mixed at scale $\varepsilon$, when a block of black books may be exchanged with an adjacent block of white books at a cost equal to their combined length. Crippa and De Lellis (2008, Theorem 6.2) proved Conjecture 1 with the $L^1$ norm of $D_xb$ in space replaced by the $L^p$ norm, for every $p>1$ and with a constant that also depends on $p$. Cooperman (2023, Theorem 1) proved a version of Conjecture 1 for velocities that are a shear at each time, that is, for which all the vectors $b(t,\cdot)$ are parallel at each time. Brué, Colombo and Johansson (2025, Theorem 1.5 and (1.16)) proved, for a fixed divergence-free velocity field that is periodic in time and lies in $W^{1,p}$ for some $p>1$, a lower bound on the mixing scale at large times. The flows above use rotations of squares and rectangles as well as shears, and they depend on $\varepsilon$.

## Formalization

The Lean 4 proof in [lean/](lean/README.md) proves Theorem 1 and Corollaries 2 and 5 of the paper for flows with Jacobian one at every time, and it derives that Conjecture 1 fails for such flows with the fraction $\kappa=1/(64\pi)$. The file [lean/Challenge.lean](lean/Challenge.lean), which imports only Mathlib, states Corollaries 2 and 5, the failure of Conjecture 1 in two forms, and a consequence of Corollary 5 that is not in the paper. The [comparator](https://github.com/leanprover/comparator) checks that the library proves exactly these five statements, using no axioms other than `propext`, `Classical.choice` and `Quot.sound`. Theorem 1 is proved in the library but is not yet among these statements. A formalization of the companion paper, and with it of the failure of Conjecture 2, is in progress. The [Lean README](lean/README.md) lists every difference between the formal statements and the paper.

## Files

| File | Contents |
| --- | --- |
| [proofs/sweeping-parallel-bands.pdf](proofs/sweeping-parallel-bands.pdf) | The paper *A counterexample to Bressan's mixing conjecture*, on Conjecture 1 |
| [proofs/separating-close-sets-in-the-plane.pdf](proofs/separating-close-sets-in-the-plane.pdf) | The companion paper *Mixing at bounded speed and separating nearby sets in the plane*, on Conjecture 2 and on the speed of the mixing flow |
| [proofs/stronger-gradient-norms.md](proofs/stronger-gradient-norms.md) | A note on mixing at sublogarithmic cost when the $L^1$ norm of the gradient is replaced by an Orlicz norm |
| [lean/](lean/README.md) | The Lean proof, its coverage and how to check it |
| [references/](references/README.md) | Local copies of the cited papers, and a [comparison](references/formulations.md) of Bressan's two conjectures with Corollary 2 of the paper, Theorem 1 of the companion paper, and the formulations of Crippa and De Lellis (2008), Cooperman (2023), and Brué, Colombo and Johansson (2025) |
| [history/](history/README.md) | The attempts of 22 and 23 November 2026 to prove Conjecture 1, which proved it for several restricted classes of flows, and the [first version](history/proofs/mixing-a-half-band-on-the-torus.pdf) of the paper |

The LaTeX source of each paper is next to its PDF.

## How the work was done

AI agents found, checked and wrote all of the mathematics in this repository; no person contributed mathematical ideas. Ahmed Bou-Rabee set the goal, which was to prove Bressan's Conjecture 1 as stated, chose the agents and their models, and started and stopped them. The agents ran in the following harness.

- Codex agents ran GPT-6.2 Astra or GPT-6.2 Sol, Gemini agents ran Gemini 4 Carbon or Gemini 4 Neon, and Claude Code agents ran Claude Opus 5.5. Each agent worked in its own terminal session, with a standing goal, on one of three computers: two Linux machines and a Mac.
- Each research agent kept a dated log of its claims, arguments and failed attempts in a shared folder. A coordinating Codex agent assigned problems, checked every claimed step, wrote out the results that survived, and recorded the refutations. A service copied these records to a private GitHub repository every few minutes. They are kept in [history/](history/README.md) and on the research branches.
- Services watched the usage meters of the shared accounts. At a set threshold they paused an agent, or switched it to another model in the same conversation and with the same goal.
- On 22 and 23 November, Codex agents and a Gemini Carbon agent, reading each other's logs, tried to prove the conjecture and proved it for several restricted classes of flows. On 24 November new Gemini Neon and Gemini Carbon sessions worked on it independently of each other under a Codex coordinator. On 25 November a Carbon session proposed using one advancing family of shears at many scales. Its own schedule failed, and the coordinator submitted a corrected schedule with a complete proof, the first version of the paper. A GPT-6.2 Astra agent at maximum reasoning effort then found the shorter construction of the present paper and the construction of the companion paper.
- The results of the paper on Conjecture 1 are proved in Lean, and the comparator checks the formal statements on every change; the companion paper is being formalized the same way. Before that, the coordinator audited each manuscript, the piecewise isometries of the construction were computed exactly on fine grids, and a separate AI session refereed each proof.
- A Claude Opus 5.5 agent wrote the exposition of the first version of the paper from the audited construction. On 26 November another rewrote both papers to follow the authors' style guide, and separate sessions compared each rewrite with the previous text, statement by statement. Codex agents and a Claude Opus agent wrote the Lean proof, and a Claude Opus agent is formalizing the companion paper.

The authors take responsibility for the mathematical content and presentation of the papers.

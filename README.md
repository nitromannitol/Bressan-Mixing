# A counterexample to Bressan's mixing conjecture

Ahmed Bou-Rabee and William Cooperman

[![Lean build](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml) [![Comparator](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml)

Color the lower half of the torus $\mathbb T^2=\mathbb R^2/\mathbb Z^2$ blue and the upper half white, and stir for unit time with a smooth velocity field $b(t,x)$. Bressan (2003) measured the cost of stirring by

$$\int_0^1\int_{\mathbb T^2}|D_xb(t,x)|\,dx\,dt$$

and conjectured that the cost is at least a constant times $\log(1/\varepsilon)$ whenever the flow changes areas by at most a bounded factor and, at time one, every disk of radius $\varepsilon$ contains at least a fixed fraction of each color. We show that the conjecture is false. For every sufficiently small $\varepsilon$, a smooth area-preserving flow mixes the two colors in every disk of radius $\varepsilon$ at cost $O(\log(1/\varepsilon)/\log\log(1/\varepsilon))$.

The proof takes four pages: [PDF](proofs/sweeping-parallel-bands.pdf) · [LaTeX source](proofs/sweeping-parallel-bands.tex). A Lean 4 proof of the theorem is in [lean/](lean/README.md).

## Where to find things

| File | Contents |
| --- | --- |
| [proofs/sweeping-parallel-bands.pdf](proofs/sweeping-parallel-bands.pdf) | The four-page proof of the counterexample, with its [LaTeX source](proofs/sweeping-parallel-bands.tex). |
| [reviews/sweeping-parallel-bands.md](reviews/sweeping-parallel-bands.md) | The referee report on the four-page proof and the exact computations that test the construction. |
| [lean/README.md](lean/README.md) | The Lean 4 formalization: what it proves, how its statements differ from the paper, and how to build it. |
| [lean/Challenge.lean](lean/Challenge.lean) | The five formal theorems, stated using only Mathlib. The comparator checks that the library proves exactly these statements. |
| [proofs/separating-close-sets-in-the-plane.pdf](proofs/separating-close-sets-in-the-plane.pdf) | A two-page proof that the same construction disproves Bressan's second conjecture, on separating two nearby sets in the plane, with its [LaTeX source](proofs/separating-close-sets-in-the-plane.tex). |
| [reviews/separating-close-sets-in-the-plane.md](reviews/separating-close-sets-in-the-plane.md) | The referee reports on the two-page proof. |
| [proofs/stronger-gradient-norms.md](proofs/stronger-gradient-norms.md) | A proof that the counterexample persists for some norms of $D_xb$ slightly stronger than the $L^1$ norm. |
| [proofs/mixing-a-half-band-on-the-torus.pdf](proofs/mixing-a-half-band-on-the-torus.pdf) | The first proof of the counterexample, six pages, for a sequence of radii tending to zero, with its [LaTeX source](proofs/mixing-a-half-band-on-the-torus.tex). |
| [reviews/mixing-a-half-band-on-the-torus.md](reviews/mixing-a-half-band-on-the-torus.md) | The referee report on the six-page proof. |
| [references/](references/README.md) | The cited papers, and a [comparison](references/formulations.md) of the theorem with each published statement of the conjecture. |
| [history/](history/README.md) | The research before the counterexample: lower bounds for restricted classes of flows, arguments that failed, and the logs of the AI agents. |

## The theorem

Let $A=\{(x,y)\in\mathbb T^2:0\leq y<1/2\}$ be the lower half of the torus. For a smooth velocity field $b$ on $[0,1]\times\mathbb T^2$, let $X_t$ be its flow, so that $\partial_tX_t(z)=b(t,X_t(z))$ and $X_0(z)=z$. Bressan conjectured the following. Let $0<\kappa<1/2$ and $0<\kappa'\leq1$. Assume that $\kappa'|\Omega|\leq|X_t(\Omega)|\leq|\Omega|/\kappa'$ for every measurable set $\Omega$ and every $t\in[0,1]$, and that every disk $K$ of radius $\varepsilon$ satisfies $\kappa|K|\leq|K\cap X_1(A)|\leq(1-\kappa)|K|$. Then the cost is at least $c(\kappa,\kappa')\log(1/\varepsilon)$ for a constant $c(\kappa,\kappa')>0$.

Write $L=\log(1/\varepsilon)$. Corollary 2 of the paper is the following. There is an absolute constant $C$ such that, for every sufficiently small $\varepsilon>0$, there is a smooth divergence-free field $b$ on $[0,1]\times\mathbb T^2$ with

$$\int_0^1\int_{\mathbb T^2}|D_xb(t,x)|\,dx\,dt\leq\frac{CL}{\log L}\,,$$

and the blue fraction tends to one half uniformly over disks:

$$\sup_K\left|\frac{|K\cap X_1(A)|}{|K|}-\frac12\right|\longrightarrow0\quad\text{as }\varepsilon\to0\,,$$

where the supremum is over all disks $K$ of radius $\varepsilon$. A divergence-free field has an area-preserving flow, so the area condition holds with $\kappa'=1$. Each fixed $\kappa<1/2$ is attained in every disk once $\varepsilon$ is small, while the cost divided by $\log(1/\varepsilon)$ tends to zero. No constant $c(\kappa,\kappa')>0$ therefore exists.

The paper also proves that one flow can be accurate at all radii at once (Corollary 5). For $0<\varepsilon<1/4$ and $0<\delta\leq1$ with $M=\log(1/(\varepsilon\delta))$ large enough, there is a smooth area-preserving flow of cost at most $CM/\log M$ whose blue fraction is within $\delta$ of one half in every disk of every radius between $\varepsilon$ and $1/2$. Taking $\delta=\varepsilon^q$ for a fixed $q>0$ gives this accuracy at cost $O_q(L/\log L)$.

## How the flow is built

Fix an integer $B\geq8$ divisible by four and an integer $J\geq1$, and put $h=B^{-J}$. Let $A_h=\{(x,y):0\leq y\bmod h<h/2\}$ be the horizontal stripes of period $h$. If the blue set is $A_h$, integrating along vertical chords shows that every disk of radius $\varepsilon$ is blue in a fraction within $h/(2\pi\varepsilon)$ of one half. Theorem 1 of the paper gives a smooth area-preserving flow that carries $A$ onto $A_h$, up to an arbitrarily small area, at cost $C(B+J)$. Take $B=J=n$, where $n$ is the least multiple of four with $n\geq8$ and $n^{1-n}\leq\varepsilon$. Then $h/\varepsilon\leq1/n$ and $n=O(L/\log L)$.

The flow is built from a simpler map that refines the stripes one width at a time. For a width $\ell$, cut the torus into vertical columns of width $\ell$ and cut each column into squares of side $\ell$. If the blue set consists of stripes of period $B\ell$, then each square has one color. Translating the right half of every column vertically by $B\ell/2$, half the period, makes exactly one vertical half of each square blue. Rotating each square by a quarter turn, in the direction that moves its blue half to the bottom, gives the stripes of period $\ell$. Doing this for $\ell=1/B,1/B^2,\dots,h$ in turn carries $A$ to $A_h$. At each width the quarter turns cost $O(\ell^2)$ per square and $O(1)$ in total. Translating the half-columns separately, however, costs about $B$ at each width, so $BJ$ in total.

A single family of vertical shears supplies the translations at all widths, and the operations at different widths are interleaved. As a vertical line moves a distance $s$, the shears translate every point on one side of the line vertically by $Bs$. The line crosses the torus once, and these shears cost $O(B)$ in total. To translate the right half of a column, the construction exchanges it with the strip of the same width at distance $\ell$ from the column on the side being translated. It exchanges the two strips back after the line has moved a distance $\ell/2$ inside the gap between them. In the meantime the material from the column is translated by $B\ell/2$. The material moved into the column misses the same translation. The composition therefore differs from the map that refines one width at a time only by vertical translations of vertical strips through multiples of $h$, which leave $A_h$ unchanged. The operations at finer widths that occur between an exchange and its reverse lie inside the gap, so they commute with the exchange. Each exchange is a composition of half-turns of rectangles of side at most $2\ell$, and all exchanges at one width cost $O(1)$. The two columns of each width that end at $x=1-\ell$ and $x=1$ have no room for an exchange and are translated directly, at total cost $O(1)$ over all widths. The total cost is $O(B+J)$.

Each elementary map is then replaced by a smooth flow. For a rectangle with sides $a$ and $b$, a smooth divergence-free field supported in the rectangle performs its half-turn, or the quarter turn of a square, outside a set of arbitrarily small area at cost at most $C\max(a,b)^2$ (Lemma 4). The field is a cutoff of the Hamiltonian flow of $\frac12\|z\|_{2p}^2$, whose level curves all have the same period. A vertical translation of a strip by $s$ is smoothed at cost $2|s|$. Every flow in the composition preserves area, so the composition of the smooth flows agrees with the composition of the elementary maps outside a set whose area is at most the sum of the exceptional areas.

## Earlier results

Bressan (2003) proved a discrete analogue of the conjecture. Suppose a row of black and white books is mixed at scale $\varepsilon$, meaning that every segment of length $\varepsilon$ contains at least a fraction $\kappa$ of each color, and that exchanging two adjacent blocks costs their combined length. Then sorting the row costs at least $C(\kappa)\log(1/\varepsilon)$. He conjectured the same bound for stirring a fluid, as stated above, and he also posed a second conjecture about separating two nearby sets. Crippa and De Lellis (2008, Theorem 6.2) proved the logarithmic lower bound when the $L^1$ norm of $D_xb$ in space is replaced by the $L^p$ norm for some $p>1$. Cooperman (2023, Theorem 1) proved the $L^1$ bound when the velocity is a shear at every time. Brué, Colombo and Johansson (2025) proved a bound at large times for a fixed time-periodic velocity. The flows above use rotations of squares and rectangles as well as shears, and they depend on $\varepsilon$.

## Bressan's second conjecture

Bressan's Conjecture 2 concerns two sets $X$ and $Y$ in $\mathbb R^n$ of unit measure for which there is a measure-preserving map $\phi:X\to Y$ with $|x-\phi(x)|\leq\varepsilon$ for all $x\in X$. If the flow of a smooth velocity field changes areas by at most a bounded factor and if, at some time $T$, the image of every point of $X$ is at distance at least one from the image of every point of $Y$, he conjectured that the cost up to time $T$ is at least $C\log(1/\varepsilon)$. The [two-page paper](proofs/separating-close-sets-in-the-plane.pdf) shows this is false. For every sufficiently small $\varepsilon$ there is a bounded open set $X\subset\mathbb R^2$ of area one, and a smooth divergence-free field supported in a fixed box, whose time-one map carries $X$ into $\{y<-1/2\}$ and $Y=X+(0,\varepsilon)$ into $\{y>1/2\}$, at cost $O(L/\log L)$. The same holds in every dimension at least two, by taking products with a cube. The proof first builds a flow on the torus that mixes as in the theorem above with maximum speed $1/4+o(1)$, and the constant $1/4$ cannot be lowered: some blue particle must reach the disk centered at height $3/4$.

The [note on stronger norms](proofs/stronger-gradient-norms.md) shows that the cost can be measured in the Orlicz norm $\|D_xb(t,\cdot)\|_{L^\Phi}$ for every Young function $\Phi$ with $\Phi(s)=o(s\log\log s)$ as $s\to\infty$, and the integral in time is still $o(\log(1/\varepsilon))$.

## Formalization

The Lean 4 package in [lean/](lean/README.md) proves the theorem on the torus. Its declaration `Bressan.no_logarithmic_lower_bound` states that no constants $c>0$ and $\varepsilon_0>0$ satisfy $c\log(1/\varepsilon)\leq\text{cost}$ for every smooth area-preserving flow that leaves at least a fraction $1/(64\pi)$ of each color in every disk of radius $\varepsilon<\varepsilon_0$. The declaration `Bressan.all_small_radii` gives, for every sufficiently small radius, a flow of cost $O(L/\log L)$ that leaves at least a fraction $1/4$ of each color in every disk of that radius, with the deviation from one half tending to zero uniformly. Corollary 5 is `Bressan.Consequences.joint_accuracy`. The formal flows are smooth flows on the plane, periodic under $\mathbb Z^2$, with Jacobian one at every time, and the cost uses the Frobenius norm of $D_xb$. The [lean/README.md](lean/README.md) file lists every difference from the paper. The planar theorem and the note on stronger norms are not formalized.

The file [lean/Challenge.lean](lean/Challenge.lean) imports only Mathlib and states these theorems, together with `Bressan.counterexample` and `Bressan.Consequences.superpolynomial_accuracy`, with `sorry` in place of the proofs. The [comparator](https://github.com/leanprover/comparator) checks that the library proves exactly these five statements, using only the axioms `propext`, `Classical.choice` and `Quot.sound`, and that both the Lean kernel and the nanoda kernel accept the proofs. The two badges above show the latest results, on the main branch, of the workflow that builds the package and checks its axioms and of the workflow that runs the comparator. Both run on a self-hosted Linux runner.

## Use of artificial intelligence

AI agents carried out the mathematical work and drafted the papers without human involvement. The six-page construction arose from independent Gemini Neon and Gemini Carbon sessions coordinated by Codex. A GPT-6.2 Astra agent at maximum reasoning effort developed the four-page construction, wrote the draft and tested the finite maps, and it also developed the planar construction and the speed bound. Codex coordinated the checks and edited the text. Separate GPT-6.2 Sol sessions reviewed each proof; their reports are in [reviews/](reviews/). Codex agents and an Opus agent produced the Lean 4 formalization.

## The research before the counterexample

From 22 to 23 November 2026, before the counterexample was found, the agents tried to prove the conjecture. They proved the logarithmic lower bound for several restricted classes of flows. These include flows built from a bounded number of shear directions, steady divergence-free flows of mean zero, and a bounded number of successive steady flows. They also recorded many arguments that failed. These results, the failed arguments and the agents' logs are indexed in [history/README.md](history/README.md). The drafts, referee correspondence and numerical checks from the search for the counterexample on 24 and 25 November are on the branches [research/neon-xhigh](https://github.com/nitromannitol/Bressan-Mixing/tree/research/neon-xhigh), [research/astra-simplification](https://github.com/nitromannitol/Bressan-Mixing/tree/research/astra-simplification/advisor/astra-simplification) and [research/astra-strengthening](https://github.com/nitromannitol/Bressan-Mixing/tree/research/astra-strengthening/advisor/astra-strengthening).

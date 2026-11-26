# A counterexample to Bressan's mixing conjecture

Ahmed Bou-Rabee and William Cooperman

[![Lean build](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml) [![Comparator](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml)

Bressan (2003) conjectured that a smooth, nearly incompressible flow that mixes two fluids on the torus down to scale $\varepsilon$ in unit time has cost at least a constant times $\log(1/\varepsilon)$, where the cost is the integral of $|D_xb|$ over space and time. We show that this is false. For every small $\varepsilon$, a smooth area-preserving flow mixes the lower and upper halves of the torus at scale $\varepsilon$ at cost $O(\log(1/\varepsilon)/\log\log(1/\varepsilon))$. The flow refines horizontal stripes by a factor $B$ at each of $J$ scales by rotating squares, and it takes the vertical translations that every refinement needs from a single family of shears. The cost is $O(B+J)$, and the stripes have period $B^{-J}$.

[Paper](proofs/sweeping-parallel-bands.pdf) · [LaTeX source](proofs/sweeping-parallel-bands.tex) · [Referee report](reviews/sweeping-parallel-bands.md) · [Lean proof](lean/README.md)

## The conjecture

Let $\mathbb T^2=\mathbb R^2/\mathbb Z^2$ and $A=\{(x,y)\in\mathbb T^2:0\leq y<1/2\}$. For a smooth velocity field $b$ on $[0,1]\times\mathbb T^2$, let $X_t$ be its flow, so that $\partial_tX_t(z)=b(t,X_t(z))$ and $X_0(z)=z$. For $0<\kappa<1/2$, a set $E\subset\mathbb T^2$ is **mixed at scale $\varepsilon$ with fraction $\kappa$** if every disk $K$ of radius $\varepsilon$ satisfies $\kappa|K|\leq|K\cap E|\leq(1-\kappa)|K|$.

Bressan's Conjecture 1 is the following. Let $0<\kappa<1/2$ and $0<\kappa'\leq1$, and assume that $\kappa'|\Omega|\leq|X_t(\Omega)|\leq|\Omega|/\kappa'$ for every measurable set $\Omega$ and every $t\in[0,1]$. If $X_1(A)$ is mixed at scale $\varepsilon$ with fraction $\kappa$, then

$$\int_0^1\int_{\mathbb T^2}|D_xb(t,x)|\,dx\,dt\geq c(\kappa,\kappa')\log(1/\varepsilon)$$

for a constant $c(\kappa,\kappa')>0$.

Bressan (2003) proved the analogous bound for sorting a row of black and white books that is mixed at scale $\varepsilon$, when exchanging two adjacent blocks costs their combined length. Crippa and De Lellis (2008, Theorem 6.2) proved the conjectured bound with the $L^1$ norm of $D_xb$ in space replaced by the $L^p$ norm for some $p>1$. Cooperman (2023, Theorem 1) proved a version of the conjecture for velocities that are a shear at each time. Brué, Colombo and Johansson (2025) proved a bound at large times for a fixed time-periodic velocity.

## The result

Write $L=\log(1/\varepsilon)$.

**Corollary 2** of the paper states the following. There is an absolute constant $C$ such that, for every sufficiently small $\varepsilon>0$, there is a smooth divergence-free velocity field $b$ on $[0,1]\times\mathbb T^2$ with

$$\int_0^1\int_{\mathbb T^2}|D_xb(t,x)|\,dx\,dt\leq\frac{CL}{\log L}$$

and such that $\sup_K\bigl||K\cap X_1(A)|/|K|-1/2\bigr|$ tends to zero as $\varepsilon\to0$, where the supremum is over all disks $K$ of radius $\varepsilon$.

The flow of a divergence-free field preserves area, so Bressan's hypothesis holds with $\kappa'=1$, and $X_1(A)$ is mixed at scale $\varepsilon$ with fraction $\kappa$ for each fixed $\kappa<1/2$ once $\varepsilon$ is small. The cost divided by $\log(1/\varepsilon)$ tends to zero, so no constant $c(\kappa,\kappa')$ exists. Choosing the parameters at the scale $\varepsilon\delta$ gives one flow of cost $O(M/\log M)$, with $M=\log(1/(\varepsilon\delta))$, whose blue fraction is within $\delta$ of one half in every disk of every radius between $\varepsilon$ and $1/2$ (Corollary 5 of the paper).

The same construction disproves Bressan's Conjecture 2, which concerns separating two sets of unit area that are $\varepsilon$-close by a measure-preserving map. For every small $\varepsilon$ there is a bounded open set $X\subset\mathbb R^2$ of area one, and a smooth divergence-free field supported in a fixed box, whose time-one map carries $X$ into $\{y<-1/2\}$ and $X+(0,\varepsilon)$ into $\{y>1/2\}$ at cost $O(L/\log L)$ ([companion paper](proofs/separating-close-sets-in-the-plane.pdf)). The cost remains $o(\log(1/\varepsilon))$ when the $L^1$ norm of $D_xb$ in space is replaced by the Orlicz norm $L^\Phi$ of a Young function with $\Phi(s)=o(s\log\log s)$ ([note](proofs/stronger-gradient-norms.md)).

## Idea of the proof

Fix an integer $B\geq8$ divisible by four and an integer $J\geq1$, and let $A_h=\{(x,y):0\leq y\bmod h<h/2\}$ be the horizontal stripes of period $h=B^{-J}$. Integrating along vertical chords, every disk of radius $\varepsilon$ meets $A_h$ in a fraction within $h/(2\pi\varepsilon)$ of one half. It therefore suffices to carry $A$ onto $A_h$, up to a set of small area, at cost $O(B+J)$. Taking $B=J=n$, with $n$ the least multiple of four such that $n\geq8$ and $n^{1-n}\leq\varepsilon$, gives $h\leq\varepsilon/n$ and $n=O(L/\log L)$.

Stripes of period $B\ell$ become stripes of period $\ell$ in two steps. Cut the torus into columns of width $\ell$ and the columns into squares of side $\ell$, so that each square has one color. Translating the right half of every column vertically by $B\ell/2$, half a period, leaves exactly one vertical half of each square blue. A quarter turn of each square, in the direction that moves its blue half to the bottom, then gives the stripes of period $\ell$. The quarter turns cost $O(\ell^2)$ each and $O(1)$ in total. The translations cost about $B$, since they form a shear with jumps of size $B\ell/2$ at $2/\ell$ places. Repeating both steps at the widths $\ell=1/B,1/B^2,\dots,h$ costs about $BJ$, which for fixed $B$ is a constant times $\log(1/h)$.

The new step obtains the translations at all widths from a single family of vertical shears. These shears translate the part of the torus on one side of a vertical line while the line crosses the torus once. They translate by a total distance $B$, at cost $O(B)$. To translate a half-column, we exchange it with a strip of the same width on the side where the shears act, and we exchange the two strips back once the half-column has moved by $B\ell/2$. The strip that spent this time in the column misses the same translation, which changes the result only by vertical translations through multiples of $h$, and these leave $A_h$ unchanged. Each exchange is a composition of half-turns of rectangles of side at most $2\ell$, and the exchanges cost $O(1)$ at each width. The operations at finer widths that occur between an exchange and its reverse take place between the two strips, so they commute with the exchange. The total cost is $O(B+J)$.

Finally, each rotation is made smooth. For an integer $p$, the level curves of $H(z)=\frac12\|z\|_{2p}^2$ below the level $1/2$ all have the same period under the Hamiltonian flow of $H$. After a cutoff, this flow at a fixed time is the quarter turn of the square outside a set of small area, at a cost bounded independently of $p$. An affine change of variables gives the half-turn of a rectangle with sides $a$ and $b$ at cost $C\max(a,b)^2$ (Lemma 4 of the paper).

## Files

| File | Contents |
| --- | --- |
| [proofs/sweeping-parallel-bands.pdf](proofs/sweeping-parallel-bands.pdf) | The paper |
| [proofs/separating-close-sets-in-the-plane.pdf](proofs/separating-close-sets-in-the-plane.pdf) | The companion paper on Bressan's Conjecture 2 and on the speed of the mixing flow |
| [proofs/stronger-gradient-norms.md](proofs/stronger-gradient-norms.md) | The extension to Orlicz norms |
| [history/proofs/mixing-a-half-band-on-the-torus.pdf](history/proofs/mixing-a-half-band-on-the-torus.pdf) | The first version of the paper, which gives the counterexample for a sequence of radii |
| [reviews/](reviews/) | The referee reports on the paper, its first version and the companion paper |
| [lean/](lean/README.md) | The Lean proof, its coverage and how to check it |
| [references/](references/README.md) | The cited papers, and a [comparison](references/formulations.md) of the results with each published form of the conjecture |
| [history/](history/README.md) | The research before the counterexample |

The LaTeX source of each paper is next to its PDF.

## Formalization

The Lean 4 proof in [lean/](lean/README.md) covers Theorem 1 and Corollaries 2 and 5 of the paper, and the negation of Bressan's Conjecture 1 for area-preserving flows. The companion paper is not yet formalized. The file [lean/Challenge.lean](lean/Challenge.lean) states these theorems using only Mathlib, and the comparator checks that the library proves exactly these statements using only the standard axioms. The [Lean README](lean/README.md) lists every difference between the formal statements and the paper.

## Use of artificial intelligence

AI agents developed the construction, carried out the mathematical work and drafted the papers without human involvement. Independent Gemini Neon and Gemini Carbon sessions, coordinated by Codex, found the construction of the first version of the paper. A GPT-6.2 Astra agent at maximum reasoning effort found the construction of the present version and the planar construction, wrote the drafts and tested the finite maps. Codex coordinated the checks and edited the text. Separate GPT-6.2 Sol sessions refereed each proof. Codex agents and an Opus agent wrote the Lean proof, and a Claude Opus agent rewrote the exposition of the papers. The authors take responsibility for the mathematical content and presentation.

## Earlier research

Before the counterexample was found, AI agents spent 22 and 23 November 2026 trying to prove the conjecture. They proved the logarithmic bound for several restricted classes of flows, including steady divergence-free flows of mean zero, and they recorded the arguments that failed. This work is indexed in [history/](history/README.md).

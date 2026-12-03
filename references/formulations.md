# Bressan's conjectures and the counterexamples

Bressan (2003) stated two conjectures on the cost of rearranging sets by smooth flows. Both bound the cost of a velocity field $b$, the space-time integral of the norm of its spatial gradient, from below by a constant times $|\log\varepsilon|$. This note quotes the two conjectures, states the theorems that contradict them, and compares their hypotheses and conclusions. Throughout, $L=\log(1/\varepsilon)$.

## Conjecture 1: mixing on the torus

Bressan worked on the torus $K=\mathbb R^2/\mathbb Z^2$ with coordinates $(x_1,x_2)\in[0,1)^2$ and the set $A=\{0\leq x_2\leq1/2\}$. A smooth vector field $f(t,x)$ on $[0,1]\times K$ has flow $\Psi_t$, and $\hat\Psi=\Psi_1$. Fix $0<\kappa<1/2$. The map $\hat\Psi$ **mixes the set $A$ up to scale $\varepsilon$** if every ball $B_x$ of radius $\varepsilon$ centered at a point $x\in K$ satisfies

$$
\kappa\,|B_x|\leq|B_x\cap\hat\Psi(A)|\leq(1-\kappa)\,|B_x|.
$$

> Conjecture 1 (Bressan 2003, §2). Let $f=f(t,x)$ be a smooth vector field on $K$, and assume that the associated flow $\Psi_t$ is nearly incompressible so that, for some $\kappa'>0$,
> $$\kappa'|\Omega|\leq|\Psi_t(\Omega)|\leq\frac{1}{\kappa'}|\Omega|\qquad(2.2)$$
> for all $\Omega\subset K$ and $t\in[0,1]$. Then there exists a constant $C$ depending only on $\kappa,\kappa'$ such that, if $f$ mixes the set $A$ up to scale $\varepsilon$, then
> $$\int_0^1\int_K|\nabla_xf|\,dx\,dt\geq C|\log\varepsilon|.\qquad(2.3)$$

The quotation writes $|\cdot|$ for Bressan's $\mathrm{meas}(\cdot)$, and the numbers (2.2) and (2.3) are his. Bressan did not specify the matrix norm in (2.3). All norms on $2\times2$ matrices are equivalent, so the choice changes only the constant.

Crippa and De Lellis (2008, Section 6) restated the conjecture as their Conjecture 6.1, with the same hypotheses, the integrand $|D_xb|$, and the range $0<\varepsilon<1/4$. Their Theorem 6.2 proved the bound with the $L^p$ norm of the spatial gradient in place of the $L^1$ norm: for every $p>1$, $\int_0^1\|D_xb(t,\cdot)\|_{L^p(K)}\,dt\geq C|\log\varepsilon|$ for $0<\varepsilon<1/4$, with $C$ depending only on $\kappa$, $\kappa'$ and $p$.

## The theorem on the torus

Let $\mathbb T^2=\mathbb R^2/\mathbb Z^2$, and color $A_1=\{0\leq x_2<1/2\}$ blue. For a flow $X_t$, the blue fraction of a disk $K$ at time one is $|K\cap X_1(A_1)|/|K|$. Corollary 2 of the paper *A counterexample to Bressan's mixing conjecture* is the following. There are an absolute constant $C$ and, for every sufficiently small $\varepsilon>0$, a smooth divergence-free field $b_\varepsilon$ on $[0,1]\times\mathbb T^2$ with flow $X^\varepsilon_t$, such that

$$
\int_0^1\int_{\mathbb T^2}|D_xb_\varepsilon(t,x)|\,dx\,dt\leq C\frac{L}{\log L}
$$

with the Frobenius norm, and

$$
\lim_{\varepsilon\to0}\ \sup_K\Bigl|\frac{|K\cap X^\varepsilon_1(A_1)|}{|K|}-\frac12\Bigr|=0,
$$

where the supremum is over all disks $K$ of radius $\varepsilon$. Corollary 5 of the paper gives one field for all radii: for $0<\varepsilon<1/4$ and $0<\delta\leq1$, with $M=\log(1/(\varepsilon\delta))$ sufficiently large, there is a field of cost at most $CM/\log M$ whose flow makes the blue fraction of every disk of every radius $r\in[\varepsilon,1/2]$ lie within $\delta$ of one half. [Paper](../history/proofs/sweeping-parallel-bands.pdf) · [Review](../history/reviews/sweeping-parallel-bands.md)

The table compares Conjecture 1 with Corollary 2.

| | Conjecture 1 | Corollary 2 |
| --- | --- | --- |
| Initial set | $A=\{0\leq x_2\leq1/2\}$ on the torus | $A_1=\{0\leq x_2<1/2\}$ on $\mathbb T^2$. The two sets differ by a circle of area zero, which an area-preserving flow carries to a set of area zero, so every area in the mixing condition is the same. |
| Velocity | smooth on $[0,1]\times\mathbb T^2$ | smooth and divergence-free on $[0,1]\times\mathbb T^2$ |
| Compression | (2.2) for some $\kappa'>0$ | The flow preserves area at every time, so (2.2) holds for every $\kappa'\in(0,1]$. |
| Mixing | Every ball of radius $\varepsilon$ is between a fraction $\kappa$ and $1-\kappa$ blue, for a fixed $\kappa\in(0,1/2)$. | The blue fraction tends to one half uniformly, so for each fixed $\kappa\in(0,1/2)$ the condition holds once $\varepsilon$ is small. |
| Cost | at least $C(\kappa,\kappa')|\log\varepsilon|$ | at most $CL/\log L$, which is $o(|\log\varepsilon|)$ |

Hence for every $\kappa\in(0,1/2)$, every $\kappa'\in(0,1]$ and every $C>0$, the inequality (2.3) fails for all sufficiently small $\varepsilon$. Conjecture 6.1 of Crippa and De Lellis fails in the same way, since its range $0<\varepsilon<1/4$ contains all small $\varepsilon$.

The first version of the paper gives a weaker form of the same conclusion. Its Theorem 1.1 constructs area-preserving flows and radii $\varepsilon_J\to0$ such that the image of the lower half of the torus is mixed at scale $\varepsilon_J$ with fraction $1/(64\pi)$ and the cost divided by $\log(1/\varepsilon_J)$ tends to zero. [First version](../history/proofs/mixing-a-half-band-on-the-torus.pdf) · [Review](../history/reviews/mixing-a-half-band-on-the-torus.md)

## What the Lean proof covers

The Lean package represents the torus by $\mathbb Z^2$-periodic flows on the plane whose Jacobian is one for $0\leq t\leq1$. The theorem `Bressan.no_logarithmic_lower_bound` states that there are no $C>0$ and $\varepsilon_0>0$ such that, for every such flow and every $\varepsilon<\varepsilon_0$ for which the image at time one of the open set $\{0<x_2<1/2\}$ is $1/(64\pi)$-mixed at scale $\varepsilon$, the cost is at least $C\log(1/\varepsilon)$. This open set differs from $A$ by a set of area zero. The theorem `Bressan.all_small_radii` is Corollary 2 for every radius $r$ with $\log(1/r)\geq4$, with the blue fraction of every disk of radius $r$ within $2/\sqrt{\log(1/r)}$ of one half and at least $1/4$ of each color. Other fixed fractions follow from this bound but are not stated as separate declarations. The theorem `Bressan.band_theorem` is Theorem 1, and `Bressan.Consequences.joint_accuracy` is Corollary 5. The theorems `Bressan.Separation.speed_theorem` and `Bressan.Separation.separation_theorem` are Theorems 2 and 1 of the paper on Conjecture 2, and `Bressan.Separation.separation_bound_fails_dimension` states that the inequality of Conjecture 2 fails with $\kappa'=1$ in every dimension $n\geq2$ for every constant at arbitrarily small $\varepsilon$. [Coverage and differences](../lean/README.md) · [Formal statement](../lean/Bressan/Statement.lean)

## Two related formulations

Cooperman (2023) worked on the torus $\mathbb R^2/(2\pi\mathbb Z)^2$ with initial density $u_0=2\cdot1_{\{x_1\leq\pi\}}-2\cdot1_{\{x_1>\pi\}}$, transported by a divergence-free field $b$. His Definition 1 sets the mixing scale $\mathrm{mix}(b)$ to be the supremum of the radii of balls $B$ on which $\bigl||B|^{-1}\int_Bu(1,x)\,dx\bigr|>1$. A ball satisfies this exactly when one color occupies less than a quarter of it. He wrote Bressan's conjecture as $\mathrm{mix}(b)\geq\exp(-C\|D_xb\|_{L^1})$, and his Theorem 1 proved it when $b$ is a shear at every time, that is, when all vectors $b(t,\cdot)$ are parallel at each time. The flows of the paper use rotations as well as shears. Rotate the torus by a quarter turn, so that the lower half becomes Cooperman's left half, and dilate it by the factor $2\pi$. The field of Corollary 5 with $\delta=1/4$ then leaves at least a quarter of each color in every ball of radius between $2\pi\varepsilon$ and $\pi$. Definition 1 also takes the supremum over larger balls, which the paper does not treat.

Brué, Colombo and Johansson (2025, Theorem 1.5 and (1.16)) proved a lower bound for a fixed divergence-free field that is periodic in time and lies in $W^{1,p}$ for some $p>1$. The $\dot H^{-1}$ norm of the transported density at time $t$ is at least $\exp\bigl(-Ct\int_0^1\int_{\mathbb T^d}|\nabla b(s,x)|\,dx\,ds\bigr)$ for all $t\geq T$. Here the initial density is bounded, of bounded variation and of mean zero, $C$ depends on the dimension and the initial density, and $T$ depends on the field and the initial density. Their Remark 1.6 gives the same bound for the geometric mixing scale. The counterexample uses a different field for each $\varepsilon$ and runs each for unit time, so it is consistent with their theorem.

## Conjecture 2: separating two nearby sets

> Conjecture 2 (Bressan 2003, §2). Consider two sets $X,Y\subset\mathbb R^n$ with unit measure. Assume that they are $\varepsilon$-close, in the sense that there exists a measure preserving transformation $\varphi:X\to Y$ such that $|x-\varphi(x)|\leq\varepsilon$ for all $x\in X$. Let $f=f(t,x)$ be a smooth vector field, whose flow $(t,x)\mapsto\Psi_t(x)$ is nearly incompressible and eventually separates $X$ from $Y$. More precisely we assume that (2.2) holds and that, at some time $T>0$, $|\Psi_T(x)-\Psi_T(y)|\geq1$ for all $x\in X$, $y\in Y$. Then the total variation of $f$ must be large:
> $$\int_0^T\int_{\mathbb R^n}|\nabla_xf|\,dx\,dt\geq C|\log\varepsilon|.\qquad(2.4)$$

Bressan did not say on which quantities $C$ may depend. We take it to depend only on $n$ and $\kappa'$, as in the statement of the paper on Conjecture 2.

Theorem 1 of the paper *Mixing at bounded speed and separating nearby sets in the plane* is the following. There is an absolute constant $C$ such that, for every sufficiently small $\varepsilon>0$, there are a bounded open set $X\subset\mathbb R^2$ of area one and a smooth divergence-free velocity $f$ on $[0,1]\times\mathbb R^2$, supported in a fixed box, such that, with $Y=X+(0,\varepsilon)$ and $P$ the time-one map of $f$,

$$
|Pz-Pw|\geq1\quad\text{for all }z\in X\text{ and }w\in Y,\qquad\int_0^1\int_{\mathbb R^2}|D_xf|\,dx\,dt\leq C\frac{L}{\log L}.
$$

Moreover $P(X)\subset\{y<-1/2\}$, $P(Y)\subset\{y>1/2\}$ and $|f|\leq C$. The paper also takes $X$ compact and, by taking products with a cube, extends the result to every dimension $n\geq3$. [Paper](../proofs/separating-close-sets-in-the-plane.pdf) · [Review](../history/reviews/separating-close-sets-in-the-plane.md)

| | Conjecture 2 | Theorem 1 |
| --- | --- | --- |
| Sets | $X,Y\subset\mathbb R^n$ of unit measure | $X\subset\mathbb R^2$ open and bounded with area one, $Y=X+(0,\varepsilon)$; products give every $n\geq3$ |
| Matching | measure-preserving $\varphi$ with $|x-\varphi(x)|\leq\varepsilon$ | the translation by $(0,\varepsilon)$, which preserves area and moves every point by exactly $\varepsilon$ |
| Flow | smooth, (2.2) for some $\kappa'>0$ | smooth, divergence-free and compactly supported, so (2.2) holds for every $\kappa'\in(0,1]$ |
| Separation | $|\Psi_T(x)-\Psi_T(y)|\geq1$ for all $x\in X$, $y\in Y$ at some $T>0$ | the same with $T=1$ |
| Cost | at least $C|\log\varepsilon|$ | at most $CL/\log L$ |

Hence, if $C$ depends only on $n$ and $\kappa'$, the inequality (2.4) fails for all sufficiently small $\varepsilon$. The Lean proof covers the planar theorem, the remark that $X$ can be taken compact, and the extension to every dimension, also for compact sets.

## Sources

- Alberto Bressan, *A lemma and a conjecture on the cost of rearrangements*, Rend. Sem. Mat. Univ. Padova 110 (2003), 97–102. Section 2, pp. 3–4 of the preprint. [Link](https://arxiv.org/abs/math/0302228)
- Gianluca Crippa and Camillo De Lellis, *Estimates and regularity results for the DiPerna–Lions flow*, J. Reine Angew. Math. 616 (2008), 15–46. Section 6, Conjecture 6.1 and Theorem 6.2. [Link](https://doi.org/10.1515/CRELLE.2008.016)
- William Cooperman, *Exponential mixing by shear flows*, SIAM J. Math. Anal. 55 (2023), no. 6, 7513–7528. Definition 1 and Theorem 1. [Link](https://arxiv.org/abs/2206.14239)
- Elia Brué, Maria Colombo and Carl Johan Peter Johansson, *Lyapunov exponents, entropy and mixing for DiPerna–Lions flows*, arXiv:2510.02921 (2025). Theorem 1.5, (1.16) and Remark 1.6. [Link](https://arxiv.org/abs/2510.02921)

# Independent review of *Directional derivatives and the cost of mixing*

**23 November 2026 · Sol, independent mathematical referee**

**Verdict.** All three sections hold. The localized directional estimate permits a separate measurable frame on each square, the Fourier estimate needs a cutoff in only the stated direction, and the residual estimate uses the flow of the full field. I found no consequential gap. The final opening sentence accurately describes the two initially colored halves.

I verified the final materials in /tmp/bressan-directions.9CMvu1lT/ and read the three-page PDF. Replacing the opening sentence at line 17 reproduces the earlier reviewed source SHA-256 bb5bf6b521bb603fd9baf9ea37560a4de03e476f1bb21f504ef34a0f31192f17. Line numbers below refer to the final TeX source.

| Staged file | SHA-256 |
| --- | --- |
| directional-derivatives-and-mixing.tex | 87c37acc7dab483177b01a01f146e433d5255bee44b3872f26d12d7fa0067e22 |
| directional-derivatives-and-mixing.pdf | 1db2ebf47584dd938b0d35c29acea0c69e3f611cb9e65e26072359f4d9249019 |

## 1. Localized frames and nearest boundary points, lines 25–57

The map between two times sends the same boundary to the transported boundary and distorts distance by at most $\exp(\int\|\nabla b\|_\infty)$ in either direction. Thus the capped log of boundary distance on each interior trajectory is Lipschitz in time. Where it is differentiable and uncapped, comparison with a fixed minimizing material boundary label from both time directions gives the derivative in line 39. This chord has length less than $H\le1/8$ and has a unique shortest lift. Capped values have derivative zero almost everywhere.

The longitudinal segment contribution to the decrease for component $i$ is at most $h_i^2g_H/r^2$, since the entire segment lies in the radius-$r$ ball. The two coefficients sum to one. For the transverse estimate, freeze the time, square and sign. Translation from the observer to the strain point $z$ at segment parameter $s$ preserves area. Since $s\le|h_j|\le r$, one has $|h_i|\le\sqrt{r^2-s^2}$, and $r\le s+d$ and $d\le2r$ follow by comparing distances to the same boundary. For $s\le d$ the factor is at most $1/r\le2/d$. For $s>d$ the numerator is at most $\sqrt{3sd}$, and $r^2\ge s^2$. These two bounds integrate to a numerical constant at every strain point that occurs off the boundary. The segment lies within $H$ of its square, and the enlarged squares overlap only a bounded number of times. The argument applies with a frame fixed on each square during its spatial calculation. It differentiates the material distance, so changes of frames in time introduce no extra derivative terms. [Cooperman, §2](https://arxiv.org/pdf/2206.14239)

The original blue area has current density bounded by $1/\lambda$. Its initial log deficit is $2H$ and its terminal log deficit is at least $\tfrac12\log(H/\varepsilon)$ when $\varepsilon<H$. Positive white area in every disk gives the terminal boundary distance condition. This proves (1), with the positive part covering the other radius range.

## 2. Fourier cutoff in one direction, lines 61–75

The rectangle fundamental-theorem estimate bounds the local supremum by the value at the base point plus integrals of the two first derivatives and one mixed derivative over fixed intervals and a rectangle. Translation invariance yields the factors $2H,4H^2$ in (3). The periodized smooth frequency multiplier gives the stated $L^1$ Bernstein inequalities. Crucially $\partial_1q=\partial_2(\partial_1b_2)$ and $\partial_1\partial_2q=\partial_2^2(\partial_1b_2)$. These have the required estimates using only the vertical bandwidth of $b_2$ and the ordinary $L^1$ norm of its first horizontal derivative. Incompressibility gives the two diagonal entries $q,-q$. Thus $\int g_H\le C(1+HN)^2\|\nabla b\|_1$ at each time. Using $H=1/[8(N+1)]$ proves the opening bound, with $N=0$ giving $q=0$. Interchanging axes separately at each time preserves the argument. Arbitrary horizontal shears can be added without changing the bandwidth condition.

## 3. Residual controlled by travel, lines 79–93

The terminal product pair measure has mass at least $m=\kappa\lambda/4$ and marginal densities at most $M=\lambda^{-2}$ along the actual flow. Pruning the white labels with cumulative remainder travel above $h_0$ loses at most $m/4$. Common finite lists tending to a set dense in the retained terminal positions give initial capped value $H$ and limiting final value at most $3h_0$. The cap case $H\le3h_0$ follows from $h_0\le C_{\kappa,\lambda}(\varepsilon+D_v)$.

On an active branch the accumulated target travel cancels the adverse target remainder speed, and the common floor gives the integrated observer error $MD_v/h_0$. The diagonal prefactors sum to $r/L\le1$. In the weighted transverse estimate fix a strain point and a ray. Restrict the lifted target list to the opposite half-plane. Any selected crossing target still attains the restricted minimum, whose weights here are in $[h_0,2h_0]$. The weighted angular estimate bounds the integral of $|h_i|/(rL)$ uniformly along the ray. Translations and overlap then give the localized cost for $u$. Applying these bounds to finite lists and taking the endpoint limit gives (4). [Weighted angular estimate](https://github.com/nitromannitol/Bressan-Mixing/blob/696a4aabf10263c55aa12d0b11333db79a411bc5/proofs/mixing-by-moving-vortices.pdf)

## Scope of the cutoff proposals

With a fixed cutoff one may put high-bandwidth times into the residual, where (4) measures their time-integrated $L^1$ speed. A time-dependent positive cap adds a term from the downward variation of $\log H$ whenever it is active. The field's cost by itself gives no bound on the variation of the raw Fourier cutoff. For example, a small-amplitude high-frequency term can have arbitrarily small cost while increasing the exact bandwidth.

The area bounds alone also give no direct control of the diagonal local supremum by the gradient cost. For a fixed smooth compactly supported planar $\psi$ with $\partial_{12}\psi(0)\ne0$, localize the divergence-free velocity $J\nabla[U\delta\psi((x-x_0)/\delta)]$ inside a torus chart. Its gradient has $L^1$ norm $O(U\delta)$, while the radius-$H$ local supremum of $|q|$ has $L^1$ norm at least $cUH^2/\delta$ for $\delta\ll H$. Its flow preserves area. This is an obstruction to removing the local supremum by a uniform instantaneous cost estimate. Controlling the remaining diagonal contribution in a net mixing estimate is open here.

**Signed — Sol, 23 November 2026.**

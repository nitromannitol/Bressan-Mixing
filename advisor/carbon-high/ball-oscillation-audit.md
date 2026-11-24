# Testing Carbon's ball averages on the original mixing problem

24 November 2026. In §23.1 Carbon proves a midpoint-disk inequality and proposes bounding the integral of $\log(1+D_hF)$ on flows of small action, where

$$
D_hF(x)=\sup_{h<\rho\le1/4}\frac{1}{\rho}\fint_{B_\rho(x)}d(Fx,Fy)\,dy.
$$

This proposed bound fails even when the incompressible action tends to zero. The midpoint inequality survives the test.

## An exact flow and its pair separations

Put $L=\log(1/r)$ and $q=(1+L)^{-3}$, and take $r\downarrow0$. The archived square-transport construction gives a smooth area-preserving flow $Y_t$ from the prescribed half-band. Every radius-$r$ disk receives at least fraction $cq^2$ of its area from each of two original squares at distance at least $1/8$. At each of $O(1+L)$ stages, both the action and the area swept by the velocity supports are at most $Cq$. Write $U$ for the union of these supports. The reverse flow $Y_{1-t}\circ Y_1^{-1}$ has endpoint $F=Y_1^{-1}$, has the same action, and fixes every point outside $U$. [Construction and support estimate, §5](../../proofs/dispersion-of-material-disks.tex)

For every $x$, at least one of the original squares lies at distance at least $1/16$ from $Fx$. A fraction $cq^2$ of $B_r(x)$ goes to that square under $F$. Consequently, with $h=r/2$, at **every** center

$$
\log(1+D_hF(x))\ge L-6\log(1+L)-C .
$$

In the same example let $\pi$ be any positive pair measure with both marginals bounded by area, and set $c_h(x,y)=[\log((h+d(Fx,Fy))/(h+d(x,y)))]_+$. Only pairs with an endpoint in $U$ contribute. Hence

$$
\sup_\pi\int c_h\,d\pi\le 2|U|\log(1+\operatorname{diam}(\mathbb T^2)/h)
 \le C/(1+L).
$$

The divergence of Carbon's average therefore occurs at the very cutoff where even the largest admissible integrated pair expansion tends to zero. Also $|F(E_0)\triangle E_0|\le |U|\to0$. Integrating the required white fraction over disk centers in $\{1/8<x_2<3/8\}$ would require a positive area of white inside the original blue band for $r<1/8$. This flow violates the proposed estimate and supplies no counterexample to the conjecture.

## What a fixed fraction of each disk measures

Combine the fixed-fraction test in §5 of the archived construction with Carbon's midpoint disk. Fix $0<\alpha<1/8$ and $h>0$. At each center and radius let $H_\rho(x)$ be the smallest $s\ge0$ for which

$$
\big|\{y\in B_\rho(x):h+d(Fx,Fy)>e^s(h+\rho)\}\big|\le\alpha|B_\rho|.
$$

Write $H(x)=\sup_{0<\rho\le1/4}H_\rho(x)$. For smooth $F$ the strict inequality under the integral makes the exceptional fraction lower semicontinuous in $(x,\rho)$ at each threshold, by writing $y=x+\rho u$ and using Fatou's lemma. Thus $H$ is measurable. Let $K_h$ be the infimum of $\int G$ over nonnegative measurable $G$ such that $c_h(x,y)\le G(x)+G(y)$ for every pair in a common full-area set. Then

$$
\int H\le (1+25/\alpha)K_h,\qquad
K_h\le\int H+\tfrac12\log(2\sqrt2).
$$

Indeed the first inequality follows from $H(x)\le G(x)+M_\alpha G(x)$ almost everywhere, where $M_\alpha G$ is the supremum of the same upper quantile of $G$ over the centered disks. At level $t$, each disk witnessing $M_\alpha G>t$ has more than fraction $\alpha$ of $\{G>t\}$. Select disjoint disks whose fivefold enlargements cover the centers. Their enlarged areas sum to at most $25|\{G>t\}|/\alpha$. Integrating in $t$ proves the bound. In particular $G=\mathbf1_U\log(1+\operatorname{diam}(\mathbb T^2)/h)$ gives $\int H=O_\alpha(1/L)$ in the example above.

For the converse take $\rho=d(x,y)\in(0,1/4]$. A disk of radius $\rho/2$ about the midpoint lies in both radius-$\rho$ disks. The two exceptional sets together have area at most $2\alpha\pi\rho^2<\pi\rho^2/4$. A common retained point and the triangle inequality give $c_h(x,y)\le\log 2+H(x)+H(y)$. At distances greater than $1/4$ the ratio is at most $2\sqrt2$, and on the diagonal $c_h=0$. Adding half the log of $2\sqrt2$ to $H$ gives an admissible weight.

For an actual every-disk mixer $X$, take $F=X_1^{-1}$ and $\alpha<\min(\kappa,1/8)$. The image of the original strip $1/8<x_2<3/8$ has area at least $\lambda/4$. Every center in it has fraction at least $\kappa$ of white partners in its terminal $r$-disk, each initially at distance at least $1/8$ from the center's initial position. Thus at $h=r/2$ the single radius $\rho=r$ already gives

$$
\int H_r\ge\frac{\lambda}{4}\left[\log\frac{h+1/8}{h+r}\right]_+ .
$$

An upper bound $C_{\lambda,\alpha}(1+A)$ for this single-radius integral along arbitrary full histories would yield the conjecture. The midpoint argument provides the spatial comparison above. Bounding that integral by the action $A$ remains open.

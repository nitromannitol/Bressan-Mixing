**Proposition.** Divide the unit flat torus into an even number of horizontal strips. Translate each strip horizontally, alternating between two displacements. The total variation $B>0$ of this shear profile is the number of interfaces times the shorter circle distance between the two displacements. For a pair of points, measure stretching by the positive part of the logarithm of final distance divided by initial distance. Among all such profiles of variation $B$ and all ways of pairing points for which each marginal is bounded by area, the greatest integral of this stretching is
$$
 \operatorname{arsinh}(B/2)+(B/2)\operatorname{arsinh}(2/B).
$$
Here area on the torus has total mass one. A pairing is a nonnegative measure on pairs of points. Its two marginals specify how much mass uses each point as a first or as a second endpoint. Pairs on the diagonal contribute zero. At $B=1$ the value is $\tfrac52\log((1+\sqrt5)/2)$.

This calculation concerns distances between particles under one shear map. Bressan's conjecture asks about the distribution of two colors in *every* disk after stirring. Transport of pairs with logarithmic costs also appears in the mixing estimates of Seis. The optimization and the class of maps considered here are specified in the proposition. [Bressan, *A lemma and a conjecture on the cost of rearrangements*](https://arxiv.org/abs/math/0302228) · [Seis, *Maximal mixing by incompressible fluid flows*](https://arxiv.org/abs/1309.0556)

## Bounding a pair of points

Write $D$ for the shorter distance between the two horizontal displacements, and $v$ for the vertical circle distance between two points in different strips. If the initial horizontal distance is $h$, the final horizontal distance is at most $h+D$. Hence the squared stretching factor is at most
$$
 \frac{(h+D)^2+v^2}{h^2+v^2}.
$$
For $v>0$, differentiation shows that the maximum over $h\ge0$ occurs at $h(h+D)=v^2$. The logarithm of the resulting stretching factor is $g(v)=\operatorname{arsinh}(D/(2v))$. Points with the same displacement have zero stretching. Points on interfaces may be discarded since each marginal is bounded by area.

The function $g$ is decreasing and convex on positive arguments. Indeed, the magnitude of its negative derivative is $D/(v\sqrt{4v^2+D^2})$, which decreases with $v$. For a point at height $y$ write $t(y)$ for its distance to the nearest interface. A shortest vertical arc joining points with different displacements must cross an interface, so its length is at least $t(y)+t(z)$, where $z$ is the second height. Monotonicity followed by convexity gives
$$
 g(v)\le g(t(y)+t(z))
       \le \tfrac12\big(g(2t(y))+g(2t(z))\big).
$$
The expression on the right also bounds zero for pairs with the same displacement. On integrating, the marginal bounds give a contribution of at most $\int_0^w g(v)\,dv$ for each strip of width $w$. Indeed, the distance to the nearer of its two edges runs from zero to $w/2$ and back. The logarithmic singularity is integrable.

If there are $J$ strips, their widths sum to one. Since $g$ decreases, its integral from zero to $w$ is concave in $w$. Jensen's inequality therefore bounds the sum of the contributions by
$$
 J\int_0^{1/J}g(v)\,dv
  =\int_0^1\operatorname{arsinh}\!\left(\frac{B}{2t}\right)dt,\qquad B=JD.
$$
For $c>0$ a primitive of $\operatorname{arsinh}(c/t)$ is $t\operatorname{arsinh}(c/t)+c\operatorname{arsinh}(t/c)$, which tends to zero as $t$ decreases to zero. Evaluation at one gives the stated upper bound.

## Attaining the bound

Take equally spaced interfaces and choose an even integer $J\ge B+\sqrt{B^2+4}$. Set the displacement difference equal to $D=B/J$. Reflect the height of each point across its nearest interface. Up to sets of measure zero, this map pairs opposite displacements, preserves the distribution of heights, and has vertical distance $v=2t(y)\le1/J$.

For each pair of heights choose the initial horizontal distance $h=(\sqrt{D^2+4v^2}-D)/2$, oriented so that applying the two shears increases the distance to $h+D$. This is feasible on the horizontal circle since
$$
 h+D\le \frac{B+\sqrt{B^2+4}}{2J}\le\frac12.
$$
Choose the first horizontal coordinate uniformly and obtain the second by the indicated translation. Each endpoint then has uniform area as its marginal. The upper bound for each pair and both integral inequalities are equalities. This proves sharpness in the stated class. The proposed extension to arbitrary displacement profiles remains open in the project. [Project calculation](https://github.com/nitromannitol/Bressan-Mixing/blob/71adc5272e2cde7b3762ac10a07306d1018f785a/advisor/shear-log-stretch.md) · [Check of the proposed extension](https://github.com/nitromannitol/Bressan-Mixing/blob/5386a2444fde0c88ea7f3fe10a82d7ac3617c3ba/astra/boundary-detour-audit.md)

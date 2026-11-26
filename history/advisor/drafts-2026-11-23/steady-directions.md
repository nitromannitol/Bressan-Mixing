**Proposition.** Suppose a smooth velocity on the unit flat torus is independent of time. Assume its flow changes the area of each material set by a factor between $\lambda$ and $1/\lambda$ up to time one. Suppose also that its nonzero velocities omit a fixed open arc of directions of angular width $2\delta>0$. Start with the lower and upper half of the square in two colors. If each disk of radius $\varepsilon<1/4$ contains at least a fraction $\kappa$ of each color at time one, then
$$
 B=\int_{\mathbb T^2}|\nabla b|\ \ge\ c_{\kappa,\lambda,\delta}\log(1/\varepsilon).
$$
An example is any such field whose velocities all lie in a closed half-plane through the origin. The possibility of compression is included in the statement.

The proof first estimates the flow of a steady field with speed bounded above and below. It then uses the omitted directions to modify the velocity where it is very small or very large. Enough pairs of particles follow the original velocity throughout the motion for the estimate to apply. The use of the velocity itself as a tangent vector is specific to a time-independent flow. For related regularity results on steady planar flows see [Bonicatto and Marconi, *Regularity estimates for the flow of BV autonomous divergence free vector fields in* $\mathbb R^2$](https://arxiv.org/abs/1910.03277).

## The derivative of a flow with nonvanishing velocity

Let $w$ be a smooth steady field with largest speed at most $K$ times its smallest speed, which is positive. Let $Y_t$ be its flow. A particle starting at $x$ satisfies $DY_t(x)w(x)=w(Y_t(x))$, by differentiation of the flow in its time parameter. Thus the initial unit vector in the velocity direction has length $q=|w(Y_t x)|/|w(x)|$ after transport, with $1/K\le q\le K$.

Use at time $t$ the orthonormal basis consisting of the current unit velocity $e$ and its counterclockwise normal $n$. Write the image of the initial unit normal as $\alpha e+(J/q)n$, where $J=\det DY_t$. The normal component follows by taking a determinant. Write $A=\nabla w(Y_t x)$. Differentiating the two images by the variational equation gives $\dot q/q=e\cdot Ae$ and $\dot e=(n\cdot Ae)n$. Hence
$$
 \frac{d}{dt}(\alpha/q)
   =\frac{J}{q^2}(e\cdot An+n\cdot Ae),\qquad \alpha(0)=0.
$$
The three entries of the triangular derivative matrix are therefore bounded by $K$, $KJ$ and $2K^3\int_0^1 J|\nabla w(Y_t x)|\,dt$ at time one, with $J$ evaluated at the corresponding time in each expression. Integration in $x$ and change of variables give
$$
 \int|DY_{\pm1}|\ \le\ C(K+K^3\|\nabla w\|_1).
$$
For the negative time apply the same calculation to $-w$. Only the original flow in the proposition needs the prescribed area bounds.

## Choosing two speed levels

Set $R=1/8$. For $\varepsilon\le R/4$, take pairs of final points less than $\varepsilon$ apart. Require the first to come from the initial strip of heights between $1/8$ and $3/8$, and the second from the initially white half. Give these pairs product area divided by the area of a radius-$\varepsilon$ disk. Their total mass is at least $m=\lambda\kappa/4$, by the area bound on the strip and the white fraction in every disk. Each marginal is bounded by area. All these particles started at least $R$ apart.

Write $s=|b|$, $F=\int s$, and $P_h$ for the length of a regular level $\{s=h\}$ with $h>0$. Coarea gives $\int P_h\,dh\le B$. The final area of particles visiting this level during the motion is at most $\lambda^{-2}hP_h$. Indeed, map a level point and a time to the final position of the particle crossing there. The area formula bounds the image by the integral of the normal speed times the Jacobian of transport from the crossing to the final time. The speed is $h$ and the two area bounds give the claimed Jacobian bound.

Poincaré's inequality gives $\int|s-F|\le C_P B$. If $F>128C_P B/m$, take $a=F/2$ and discard endpoints of speed at most $a$. They occupy area at most $m/64$. Otherwise take $a=R/8$. Set $d=3a+128F/m$ and $L=1+256\lambda^{-2}B/m$. The integral of $hP_h$ against $dh/h$ over either of the intervals $[ae^{-L},a]$, $[d,de^L]$ is at most $B$. We may therefore choose regular levels $\alpha,\beta$, one in each interval, with $hP_h\le2B/L$ for each. Also the final area with $s\ge\beta$ is at most $F/\beta\le m/128$.

Discard pairs if either trajectory visits one of these levels or either endpoint has speed at least $\beta$. Counting each endpoint and each visit by its area bound, including the earlier discard if applicable, leaves more than $3m/4$. Every remaining particle either stays below $\alpha$ or stays between $\alpha$ and $\beta$ throughout. In the case $a=F/2$ chosen for large $F$ all survivors stay between the levels. In the other case two particles staying below $\alpha\le R/8$ cannot have started $R$ apart and ended within $R/4$.

If one particle stays below the lower level and the other above it, their endpoint pair lies on opposite sides of $\{s>\alpha\}$. The mass of these pairs is at most $\varepsilon P_\alpha$. Indeed, integrate the absolute difference of the indicator and its translate over all translations shorter than $\varepsilon$, and use the translation inequality for sets of finite perimeter. If this mass is at least $m/4$, the choice of level gives $\varepsilon\ge m/(4P_\alpha)\ge c\alpha$. Since this case has $\alpha\ge(R/8)e^{-L}$, it already gives $\log(1/\varepsilon)\le C_{\kappa,\lambda}(1+B)$. Otherwise at least $m/2$ of the original mass has both speeds between $\alpha$ and $\beta$ for the whole motion.

\newpage

## Using the omitted directions

Choose a unit vector pointing away from the middle of the omitted arc. Every allowed velocity makes angle at most $\pi-\delta$ with this vector. Replace velocities of magnitude below $\alpha/2$ by the constant vector of magnitude $\alpha$ in that direction. Between $\alpha/2$ and $\alpha$, interpolate between this constant and the original velocity with a smooth radial cutoff. A convex combination of these two vectors has magnitude at least $(\alpha/2)\sin(\delta/2)$, by projection on the bisector of their directions. Above $\beta$ smoothly truncate the magnitude between $\beta$ and $2\beta$, keeping the direction. These changes are smooth with a uniformly bounded derivative as functions of the original velocity. Thus the resulting field $w$ satisfies $\|\nabla w\|_1\le CB$ and its speed ratio is at most $C_\delta\beta/\alpha$.

For the pairs retained above the modified and true backward motions agree until time one, by uniqueness. The integral of the distance between the two modified endpoints over these pairs is at least $mR/2$. For a fixed displacement $z$, integrate the derivative of the modified map along each segment from $x$ to $x+z$. Integrating over $x$, then averaging over $|z|<\varepsilon$, bounds the same integral by $\varepsilon\int |DY_{-1}|$. In both choices of $a$, $d/a\le C_{\kappa,\lambda}(1+B)$, so $\beta/\alpha\le C_{\kappa,\lambda}(1+B)e^{2L}$. The derivative estimate now gives $\log(1/\varepsilon)\le C_{\kappa,\lambda,\delta}(1+B)$.

To absorb the additive constant when the logarithm is large, move that constant to the left. For the remaining radii $\varepsilon\ge\varepsilon_0>0$, work in coordinates translating with the mean velocity. By Poincaré's inequality and the density bound, the sum of path lengths integrated over initial area is at most $C B/\lambda$. The final disk centered at height $3/4$ lies in the initially white half and contains at least $m'=\kappa\pi\varepsilon_0^2$ of blue area. At most $m'/2$ of that area lies within $m'/4$ of the initial blue half. At least $\lambda m'/2$ of initial area thus traveled distance at least $m'/4$. This gives the required positive cost for every remaining radius. [Bressan, *A lemma and a conjecture on the cost of rearrangements*, Conjecture 1](https://arxiv.org/abs/math/0302228)

**Proposition.** In the unit square with opposite edges identified, let a smooth, divergence-free velocity be a sum of at most $K$ periodic shears at each time. In each shear, particles move parallel to one line at a speed depending only on the perpendicular coordinate. Combine any terms in the same direction before counting them. The directions can change with time, and different shears may act simultaneously. A spatially constant velocity may also be present. Suppose that after one unit of time every disk of radius $\varepsilon<1/4$ contains at least a fraction $\kappa>0$ of each of the two colors initially occupying the lower and upper half of the square. Then the cost is at least
$$
 \frac{c_\kappa}{K}\log(1/\varepsilon).
$$
The cost is the integral over space and time of the magnitude of the velocity gradient. We take $K\ge1$. A horizontal shear and a vertical shear acting together give the case $K=2$.

William Cooperman proved the logarithmic bound for a velocity that is a shear at each time. His proof follows the distance from a particle to the boundary of its own color. The rate of change of that distance is linear in the velocity before one takes absolute values. This lets us apply the same estimate to each direction in the sum. [Cooperman, *Exponential mixing by shear flows*, Theorem 1 and §2](https://arxiv.org/abs/2206.14239)

## How quickly can a boundary get closer?

Write $D$ for the interior of the blue region at a fixed time. For $x$ in $D$, choose a closest boundary point $f$ and a shortest vector from $x$ to $f$ on the torus. Write $r$ for its length. Where the distance is differentiable, the material derivative of $\log r$ is
$$
 \frac{(b(f)-b(x))\cdot(f-x)}{r^2}.
$$
Indeed, following a fixed boundary particle gives the derivative of its distance to the moving point. Taking the minimum gives that derivative at differentiability points with a unique nearest vector. The distance is differentiable almost everywhere in space. Smoothness of the flow bounds the change of the logarithm along an interior trajectory by the time integral of $\|\nabla b\|_\infty$, in either time direction. These facts justify differentiation and integration along almost every particle.

Consider one shear with unit direction $e$ and unit normal $n$. Use the planar lift of the periodic velocity. Write $\alpha=(f-x)\cdot n$ and $\eta=(f-x)\cdot e$. The magnitude of the contribution to the numerator is at most $|\eta|$ times the integral of the magnitude of the shear gradient along the normal segment from $x$ to $x+\alpha n$. This follows from the fundamental theorem of calculus, because the shear is constant along $e$.

\newpage

Interchange the integral over $x$ with the integral along the segment. For a point $z=x+sn$ inside that segment let $d$ be its distance to the boundary. Since $|s|<r$, the point $z$ lies in $D$. The distance to a closed set is 1-Lipschitz. Consequently $|s|\le r\le |s|+d$, $d\le2r$, and $|\eta|\le\sqrt{r^2-s^2}$. If $|s|\le d$, the weight $|\eta|/r^2$ is at most $2/d$. If $|s|>d$, the bound $r^2-s^2\le2|s|d+d^2$ gives an upper bound $\sqrt{3d}/|s|^{3/2}$. Both bounds have an integral, over their respective ranges in $s$, bounded by an absolute constant independent of $d$. For each $s$, translating $x$ to $z$ preserves area on the torus. It follows that the integral over $D$ of the absolute contribution from one shear is at most a numerical constant times the spatial $L^1$ norm of its gradient.

## Adding the directions and comparing the initial and final states

For a nonconstant periodic shear, its Fourier frequencies lie on a single line through the origin with integer direction. The component of the full velocity gradient on that line is its average along the closed circles perpendicular to the frequency line. Indeed this average keeps precisely the Fourier modes on the line, and every derivative has mean zero. Averaging contracts the $L^1$ norm. Thus the estimate for each direction is at most a constant times the norm of the *full* velocity gradient. The constant velocity contributes zero. Summing gives a bound of $CK$ times that norm.

Initially the integral of $-\log r$ over the blue half-square is a finite numerical constant, since $\log s$ is integrable near zero. Finally $r\le\varepsilon$ throughout the blue region, since every disk of radius $\varepsilon$ also meets the white region. Blue area stays equal to one half. Integrating the rate estimate in time therefore gives
$$
 \tfrac12\log(1/\varepsilon)\le C_0+CK\int_0^1\!\int|\nabla b|.
$$
For sufficiently small radii the logarithm absorbs $C_0$.

For the remaining radii, fix a numerical $\varepsilon_0>0$ below that cutoff. Work in coordinates translating with the spatial mean velocity. The final colors are merely translated, and Poincaré's inequality bounds the average distance particles travel in these coordinates by a constant times the cost. The disk of radius $\varepsilon\ge\varepsilon_0$ centered at height $3/4$ lies in the initial white half and finally contains at least $m=\kappa\pi\varepsilon_0^2$ of blue area. The portion of that white half within distance $m/4$ of the initial blue half has area at most $m/2$. Thus at least $m/2$ of blue area traveled distance at least $m/4$. Area preservation gives a positive lower bound on the cost depending only on $\kappa$. This proves the assertion for the bounded range of logarithms as well. [Bressan, *A lemma and a conjecture on the cost of rearrangements*, Conjecture 1](https://arxiv.org/abs/math/0302228)

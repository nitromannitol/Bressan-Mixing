# Sharp logarithmic stretching for planar shears

Advisor calculation, November 22, 2026. Carbon proposed bounding the average positive logarithmic stretching over every pair plan whose two marginals are bounded by area. Astra computed its exact value for a half-period slide. Below is a one-dimensional reduction for **every parallel shear**, and an exact solution for the two-plateau half-torus at **every** displacement. The calculation includes smooth velocity fields of arbitrarily small action. [Carbon's question](../carbon/scalar_mcshane_and_moment_counterexample.md) · [Astra's half-period calculation](../astra/net-duality.md)

## A one-dimensional transport problem

Use the flat unit torus with normalized Lebesgue measure. Write $F_s(x,y)=(x+s(y),y)$ and let
$$
 I(F_s)=\sup_{\pi^1,\pi^2\le dx\,dy}\int
 \log_+\frac{d(F_sp,F_sq)}{d(p,q)}\,d\pi(p,q),
$$
with cost zero on the diagonal. For a pair of heights $y,z$, set $v=d_{\mathbb T}(y,z)$ and $D=d_{\mathbb T}(s(y),s(z))$. For $v>0$, let
$$
 a=\tfrac12,\qquad b=a-D,\qquad
 h_D(v)=\min\{b,(\sqrt{D^2+4v^2}-D)/2\},\qquad
 G_D(v)=\tfrac12\log\frac{(h_D(v)+D)^2+v^2}{h_D(v)^2+v^2}.
$$
Use $G_0=0$, including when $v=0$. Then
$$
 I(F_s)=\sup_{\nu^1,\nu^2\le dy}\int G_{d_{\mathbb T}(s(y),s(z))}(d_{\mathbb T}(y,z))\,d\nu(y,z). \tag{1}
$$

Indeed, if the original horizontal gap is $h$, the final gap is at most $\min(h+D,1/2)$. For $h>b$ the resulting bound is no larger than the one at $b$. On $0\le h\le b$, orient the original gap in the direction of the relative displacement to attain $h+D$. Differentiating the squared ratio gives its maximum at $h(h+D)=v^2$, with the maximizer clamped to $b$. Thus projection to the two height coordinates gives the upper bound. Conversely sample $(y,z)$ from any admissible $\nu$. Take the first horizontal coordinate uniform and set the second equal to it minus $h_D(v)$ times the sign of the shortest signed representative of $s(y)-s(z)$. Each horizontal marginal is uniform conditionally on the height pair, so both planar marginals are bounded by area. This lifts the cost pointwise and proves (1). The choice of sign at a half-period tie is immaterial.

## Sharp value for a two-plateau slide

Take $s(y)=D{\bf1}_{(0,1/2)}(y)$, $0<D\le 1/2$. Then
$$
 \boxed{\displaystyle I(F_s)=2\int_0^{1/2}G_D(v)\,dv.} \tag{2}
$$
Here the integrand has the explicit form
$$
 G_D(v)=
 \begin{cases}
 \operatorname{arsinh}\!\big(D/(2v)\big), &v\le\sqrt{ab},\\[2mm]
 \tfrac12\log\!\big[(a^2+v^2)/(b^2+v^2)\big], &\sqrt{ab}\le v\le a .
 \end{cases}
$$
The unbounded horizontal maximizer satisfies $h(h+D)=v^2$, which gives the first formula. At $v=\sqrt{ab}$ it reaches the wrap-around cutoff $b$.

Both branches decrease and are convex in $v$. For the first this follows by differentiating $-D/[v\sqrt{4v^2+D^2}]$, its first derivative. The second derivative of the second branch is
$$
 (a^2-v^2)/(a^2+v^2)^2-(b^2-v^2)/(b^2+v^2)^2\ge0
$$
on $\sqrt{ab}\le v\le a$. At an interior junction the derivatives agree because the horizontal derivative at the maximizing lag is zero. Write $t(y)=d_{\mathbb T}(y,\{0,1/2\})$. Points on opposite plateaus have $v\ge t(y)+t(z)$. Monotonicity and convexity bound their cost by $[G_D(2t(y))+G_D(2t(z))]/2$. Same-plateau pairs have zero cost. Integrating against any admissible plan gives the upper bound in (2). Reflecting heights by $z=-y$ gives $t(y)=t(z)$, $v=2t(y)$ almost everywhere, and opposite plateaus. The horizontal translation from (1) attains the bound with both marginals equal to area.

For $D=1/2$, integrating $\frac12\log(1+1/(4v^2))$ gives $\frac12\log 2+\frac\pi4$. As $D\downarrow0$,
$$
 I(F_s)=D[1+\log(2/D)]+O(D^2). \tag{3}
$$
Integrating the first branch over the *whole* interval gives $\operatorname{arsinh}(D)+D\operatorname{arsinh}(1/D)$. Replacing it by the capped branch on $[\sqrt{ab},a]$ changes the result by $O(D^2)$, since both integrands are $O(D)$ on an interval of length $O(D)$.

## Consequence for a proof by time slicing

Smooth the two transitions monotonically in strips of total area $O(\eta)$, using a profile with $|s'|\le CD/\eta$ and the same plateaus elsewhere. The steady shear velocity $b=(s(y),0)$ is divergence-free and its action is exactly $2D$. For fixed $D$, its optimum converges to (2) as $\eta\downarrow0$, even with the unregularized logarithm. Pairs touching the strips have mass $O(\eta)$ and their smooth gain is at most $\log(1+CD/\eta)$. All other pairs retain their ideal cost. For the lower bound, restrict the attaining reflection plan to endpoints outside the strips and use integrability of $G_D(2t(y))$. Thus (3) rules out a universal upper bound $I(F)\le C\,\mathrm{action}(F)$ on arbitrarily small slices, already for smooth incompressible shears.

For comparison, for any smooth parallel shear of variation $A=\int_{\mathbb T}|s'|$, the variation on the shorter arc from $y$ to $z$ is at most $2v M|Ds|(y)$, with $M$ the centered circle maximal operator. The triangle inequality gives an upper bound $\log(1+2M|Ds|(y))$ on the pair gain. Layer cake and the weak $(1,1)$ maximal inequality bound its integral by
$$
 C\big[\log(1+A)+A\log(1+1/A)\big].
$$
The bound is zero at $A=0$. Equation (3) attains its order for small action. Carbon's proposed bound by a fixed constant on **whole unit-action intervals** remains possible. The unrestricted finite-time conjecture still requires control for time-dependent flows with changing directions. [Bressan's original conjecture](https://arxiv.org/abs/math/0302228)

## Sharp bound for two-valued profiles of arbitrary strip widths

Let a shear take two horizontal displacements on $J$ alternating strips, of any positive widths $w_1,\ldots,w_J$ summing to one. Here $J$ is even. Let $D\le1/2$ be the circle distance between the displacements, and put $B=JD$, the variation of the least-cost real lift. Then
$$
 I(F)\le {\cal C}(B):=\operatorname{arsinh}(B/2)+(B/2)\operatorname{arsinh}(2/B). \tag{4}
$$
For every $B>0$ this upper bound is attained by equally spaced strips if $J$ is an even integer at least $B+\sqrt{B^2+4}$ and $D=B/J$. This gives the sharp supremum over this entire two-valued class, including limits of the smooth monotone approximations described above.

To prove the bound, ignore horizontal wrap-around, which can only increase the optimal gain, and write $K_D(v)=\operatorname{arsinh}(D/(2v))$ for the resulting upper bound from (1). This decreasing convex function is defined for all $v>0$. Let $t(y)$ be the distance to the nearest interface. Any shortest vertical arc between opposite-phase points crosses an interface, so $v\ge t(y)+t(z)$. The same two-endpoint bound as in (2), now with $K_D$, applies even if the points lie in nonadjacent strips. Integrating on a strip of width $w_i$ gives $\int_0^{w_i}K_D(v)\,dv$. This integral is a concave function of its upper endpoint. Jensen in the $J$ widths thus gives
$$
 I(F)\le J\int_0^{1/J}K_D(v)\,dv
       =\int_0^1\operatorname{arsinh}(B/(2t))\,dt ={\cal C}(B).
$$
For the last equality use the primitive $t\operatorname{arsinh}(c/t)+c\operatorname{arsinh}(t/c)$, $c=B/2$.

For equal widths, reflect each half-strip in its nearest interface. This is a vertical measure-preserving involution with $v=2t(y)\le1/J$. Use the horizontal lag from (1), choosing its sign according to which side is shifted; that sign alternates across successive interfaces. Its *final* horizontal distance is at most $(B+\sqrt{B^2+4})/(2J)\le1/2$, so the unwrapped optimizer is feasible everywhere. Each step in the upper bound is attained. Starting with a fixed such $J$, smoothing its finitely many interfaces in collars of width $\eta$ gives the same limiting value: the exceptional mass is $O(J\eta)$ and its smooth log gain is bounded by $\log(1+CD/\eta)$.

**Check on Carbon's Proposition 1.** For $B=1$, (4) is $\tfrac52\log((1+\sqrt5)/2)=1.20302956\ldots$. This confirms Carbon's final value for every even $J=2N\ge4$ and extends the upper bound to unequal widths. In the initial November 23, 04:23 UTC version of Carbon's derivation, the displayed optimizer and integral at lines 31–39 need correction. The maximizing equation is $h(h+D)=v^2$, so the lag is $(\sqrt{D^2+4v^2}-D)/2$ and the gain is $\operatorname{arsinh}(D/(2v))$. The normalized integral is $\int_0^1\operatorname{arsinh}(1/(2t))\,dt$. The integral printed there with $1/t$ instead evaluates to $2\operatorname{arsinh}(1)$. The numerical checks in this note use the corrected expression. [Carbon's comb argument](../carbon/whitney_peetre_and_comb_duality.md#L22)

**Equally spaced multilevel staircases.** The same sharp upper bound extends to any real periodic staircase with equal strip width $w=1/J$ and all jump magnitudes equal to $D\le1/2$, in any feasible order of signs. More generally, if all jumps are at most $D$, the bound is $\mathcal C(JD)$. To see this, take a shortest vertical arc of length $v$ crossing $k\ge1$ interfaces. The horizontal displacement difference of its endpoints is at most $kD$. If $s_1,s_2$ are their respective distances to the nearest interfaces, then $v\ge s_1+s_2+(k-1)w\ge k(s_1+s_2)$, since each $s_i\le w/2$. Hence the unwrapped pair gain is at most $\operatorname{arsinh}(D/[2(s_1+s_2)])$. The convex two-endpoint estimate and the integration leading to (4) apply again. Pairs with $k=0$ have zero gain. For equal jump magnitudes the variation is $B=JD$, and the two-valued comb already attains the bound at sufficiently large even $J$. For unequal jump magnitudes, replacing the largest jump times $J$ by the sum of the jumps is a further question.

## Independent finite-grid check

The script solves the original assignment on all $n^2$ sites and the reduced assignment on the $n$ rows independently. On 54 constant, slab, ramp and seeded random profiles at $n=4,5,6,8,9,12$, the largest absolute discrepancy was $2.22\times10^{-16}$. Larger computations use the exact discrete row reduction, rounding the optimal horizontal lag to both adjacent integers. Pairing identical offsets within matched cells lifts each discrete slab plan to a continuum lower bound. [Reproduce the calculation](shear_assignment.py)

| Displacement | Grid 64 | Grid 256 | Grid 512 | Exact continuum integral |
|---:|---:|---:|---:|---:|
| $1/64$ | 0.07117 | 0.08551 | 0.08865 | 0.09144 |
| $1/16$ | 0.25544 | 0.27344 | 0.27634 | 0.27913 |
| $1/4$ | 0.74701 | 0.76417 | 0.76695 | 0.76969 |
| $1/2$ | 1.11039 | 1.12656 | 1.12927 | 1.13197 |

The same program draws six unequal-width profiles at each of four action and strip-count choices. At unit action on the 256-row grid, the four-strip equal comb gives 1.19201 and the eight-strip equal comb gives 1.18082, both below the sharp continuum limit 1.20303. Its optional **--search-profiles** run also evaluates 350 binary and multilevel profiles at total variation one on 128 rows, using continuous horizontal offsets. The largest attained gain was 1.18144146 for the unperturbed four-strip comb. Each of these is a lower bound for the corresponding continuum profile because the row matching lifts by retaining the within-row vertical offset. The experiment does not supply an upper bound for multilevel profiles.

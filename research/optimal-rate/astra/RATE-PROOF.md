# From the shear estimate to the general mixing problem

**Status.** At arbitrarily small cost, a smooth word with three shear directions can have Whitney fold set of area at least $7/32$. This disproves the sufficient fold-set hypothesis following Neon (28.4). For two fixed rational directions the shear proof yields the required reset estimate, including simultaneous shears, arbitrary switches, and boxes meeting the fold set. Equation (R8) gives the sharp rate for the axis-aligned interleaving with localized turns. Equations (R9)–(R10) give an obstruction to a time-cell estimate for general fields and a positive gluing result with spatially normalized costs. The general mixing rate and (CORE-FLAT) remain unresolved here.

The internal references below are to [Neon](notes/full/neon-research.md), its [referee](notes/full/neon-referee.md), [Carbon](notes/full/carbon-research.md), [the discrete notes](notes/full/discrete-research.md), and the [shear proof](PROOF.md). Constants use probability total variation. All areas on a unit torus are normalized to one.

## 1. The input actually needed

Neon §24.2, (C1)–(C5), requires an absolute bound on $\int m_{\rm trans+weak}^{\rm core}(b;u,v)\,d\mu(u,v)$ for every smooth divergence-free $b$ of cost at most one, every $0<\varepsilon<1/16$, and every probability coupling with marginals dominated by area. This counts completed, pair-dependent time intervals. The conditions select fine, confined, subcritical resets with small strain and turning, large-sheet forcing, and a large flat contribution with small integrated non-flat error. No condition requires a global shear representation. In particular C5 estimates the non-flat velocity error **averaged over the moving rigid domain** up to the first $3r/2$ separation. Theorem 24.2 gives $\int(m_{\rm trans+weak}-m_{\rm trans+weak}^{\rm core})\,d\mu\le C_{\rm red} A$ in (24.8). Given a unit-cost bound $C_{\rm core}$, (24.9)–(24.11) give $\operatorname{cost}(b)\ge L/[6.7\cdot10^7(22+C_{\rm red}+C_{\rm core})(1+\log L)]$ if $X_1(A_1)$ is $1/4$-mixed and $0<\varepsilon<10^{-4}$. Here $L=\log(1/\varepsilon)$. The referee confirms the conditional implication in item 152.

The discrete budget in the shear proof is $37L_VL_H$ per coordinate. It sums over *all* vertical–horizontal step pairs. A chronological budget that counts only particular ordered sign pairs is a different claim. Discrete Theorem 20.1 gives $\#\mathrm{empty}_{\rm row}=5>C_{\rm row}=4$ on $P_2$, and its periodic example has summed empty count $19D>18D=2K_VK_H$. Neon referee items 175 and 178 distinguish these statements from the continuum filtered excess, the record integral, and the number of initial labels encountering both sorts of cuts. The estimates below need no sharp discrete causal-crossing constant. [Discrete referee, item 86](notes/full/discrete-referee.md)

For a pure axis-aligned shear flow and **a prescribed pair** $s,t$, the row law of the shear proof and Neon (29.1a) give

$$
 \mathcal E^{\rm row}_{[14/15,16/15]}(X_{t,s})\le(8/7)37 A_V(I)A_H(I),\qquad
 |\mathcal M_{\rm fold}^{(t,s)}|\le(15/7)37 A_V(I)A_H(I),
$$

with $I$ the interval between the two observations, in the row time ordering of that theorem. Interchange coordinates for its other ordering. Here $\mathcal E$ integrates excess *multiplicity* among preimages with slope in the indicated interval, and the fold set measures *labels* with excess multiplicity among pre-stopping points. In the periodic step model the output density is integer-valued and probability total variation equals the area of missed queries. Every smooth row projection is a continuous circle map of degree one and hits every query. Its density can still have positive total variation distance from area. The ordered-preimage estimate for step words bounds skipped record levels through (14) of the shear proof. Neither that query count nor the resulting record integral counts all folded labels with their multiplicities. The fixed-pair calculation gives no bound for a union over many observations. The following argument uses just one exceptional set in initial-label space.

## 2. Estimates along whole trajectories for two fixed directions

For a finite word of real half-plane jumps as in the shear proof, start a trajectory at $z=(p,r)$. Let $x_i(z)$ be its first coordinate at vertical cut $a_i$ of jump magnitude $s_i$, and $y_j(z)$ its second at horizontal cut $b_j$ of magnitude $t_j$. Define

$$
 V_z(d)=\sum_{|x_i(z)-a_i|\le d}s_i,\qquad
 H_z(e)=\sum_{|y_j(z)-b_j|\le e}t_j .
$$

For $c>0$ let $E_c$ be the set of starting points admitting $d,e>0$ such that $e\le cV_z(d)$ and $d\le cH_z(e)$. Write $V=\sum_i s_i,\ H=\sum_j t_j$. Then

$$
             |E_c|\le C(c)VH,\qquad
 C(c)=40+160k+32k^2,\quad k=6c.                                    \tag{R1}
$$

If either cost vanishes, $E_c$ is empty.

Use the graphs, proposed decisions $A_i,B_j$, their weighted sums $A,B$, and the exceptional sets of §§2–3 of the shear proof. Parametrize the **initial point** by

$$
 P_0(u,v)=(u+\widetilde B(u,v),\,v-A(u,v)),\qquad
 \widetilde B=\sum_j (1-\epsilon_j)t_j B_j .
$$

This follows by subtracting the signed horizontal increments from the final column in (4) of that proof. The map is onto by the same box fixed-point argument with displacements bounded by $2H,V$. We have $0\le-\widetilde B_u\le2(-B_u)$ and $0\le\widetilde B_v\le2B_v$. Consequently the area formula and (7) of that proof give, for measurable $D$,

$$
 |P_0(D)|\le |D|+2S_0+T+2I\le |D|+8VH.
$$

Here $S_0=\int(-B_u)\le2VH,\ T=\int A_v\le2VH,\ I=\int(A_uB_v-A_vB_u)=VH$. This estimate follows by expanding the determinant just as in (11), using $A_u,A_v\ge0$.

Off the exceptional sets, every represented trajectory is genuine and (10) holds at *every* cut. Temporarily restrict $d,e\ge s>0$ and choose the ramp width $\eta<s$. A vertical cut within $d$ of the trajectory has $|u-F_i(v)|\le2d$, so its entire ramp is captured between $u-3d$ and $u+3d$. Horizontal cuts satisfy the corresponding vertical inclusion. Therefore

$$
 V_z(d)\le A(u+3d,v)-A(u-3d,v),\qquad
 H_z(e)\le B(u,v+3e)-B(u,v-3e).
$$

In each difference take the half accounting for at least half its mass. Equations (12)–(13) of the shear proof apply in one of the four orientations with $l=3d,\ h=3e,\ k=6c$. Each orientation has area at most $(40k+8k^2)VH$, including the orientations interchanging $T,S_0$. Add the $32VH$ exceptional area of §3 and the $8VH$ image error above. On bounded target boxes the remaining strips have area tending to zero, since all parameter preimages stay in boxes independent of $\eta$. Taking $\eta\downarrow0$, exhausting the plane, then $s\downarrow0$ proves (R1).

**Periodic and smooth versions.** For a periodic step word on the unit torus, compute $V_z,H_z$ using all periodic copies of its jumps on the lift. $V,H$ in (R1) are now the sums of the variations per period. For a direct verification, first impose $d,e\le R_0<\infty$. Truncate all profiles outside $[-m,n+m)$ as in §5 of the shear proof, with an integer $m>3(1+D_x+D_y+R_0)$, where $D_x,D_y$ bound the sums of the sup norms of the profiles. Starting points in $[0,n)^2$ have identical trajectories and identical incident jumps in the indicated bands. During factorization of a step profile its tested coordinate stays fixed, and its completed displacement is the original profile. The truncated costs are at most $(n+2m)V+2D_y,(n+2m)H+2D_x$. Divide (R1) by $n^2$, let $n\to\infty$, then $R_0\to\infty$.

For smooth periodic $b(t,x,y)=(h(t,y),v(t,x))$ on a time interval $I=[a,b_0]$, use

$$
 V_z(d)=\int_I\int_{|s-X_{t,a}^1 z|\le d} |v_x(t,s)|\,ds\,dt,\qquad
 H_z(e)=\int_I\int_{|s-X_{t,a}^2 z|\le e} |h_y(t,s)|\,ds\,dt
$$

in lifted coordinates, with $V,H$ denoting the corresponding integrated one-period variations. Then (R1) holds unchanged. On each slab of length $\ell$ starting at $t_j$, take a vertical and a horizontal step of profiles $\ell v(t_j,\cdot),\ell h(t_j,\cdot)$, sampled on a spatial grid of mesh $m^{-1}$ and made constant on the left-closed grid intervals. With bounded derivatives of the smooth profiles, one slab differs from the true interval map by $O_b(\ell^2+\ell/m)$, uniformly in its starting point. The true maps propagate errors by factors at most $\exp(\ell\|D b\|_\infty)$. All sampled transverse coordinates converge uniformly to the true ones on their slabs as $\max\ell+m^{-1}\to0$, since within-slab motion is $O_b(\ell)$.

On each spatial grid cell the absolute jump of a sampled profile equals its mesh size times the modulus of its derivative at some point of the cell, before multiplication by $\ell$. On bands of radii bounded by $R_0$, the error in replacing the jump sum by the derivative integral is bounded by the derivative's modulus of continuity on the mesh times $2R_0+2$, plus $O_b(m^{-1})$ for boundary cells. Perturbing a center by $\xi$ changes a smooth band integral by at most $2|\xi|\|D b\|_\infty$. Time quadrature adds a vanishing error by uniform continuity. This proves convergence of both band masses on all bounded radii, and convergence of the costs. For a given smooth witness, replacing $c$ by $c'>c$ makes both inequalities strict, so they pass to the approximating words. Fatou's lemma and $c'\downarrow c$ give (R1). The existential sets in this argument are measurable. Restricting $d,e$ to compact positive intervals makes the smooth witness set a compact projection on the torus, and the step-word conditions can be checked on the finite translation partition for bounded radii. This also proves the result for simultaneous and alternating shears. A time-dependent constant drift is included in the profiles.

**Boundary hits on the lattice.** If an integer starting label hits a vertical cut and a horizontal cut in Neon §30.1, every point of its half-open unit square has $V_z(1)\ge1$ and $H_z(1)\ge1$. All translations preserve fractional parts. Consequently $|S_V\cap S_H|\le C(1)L_VL_H$, including either order of hits. On $\mathbb Z_N^2$, take bands of radius $1/N$ and jump amplitudes $1/N$ in the normalized torus. Each interval shift has variation $2/N$, giving $|S_V\cap S_H|\le4 C(1)K_VK_H$. With an inclusive upper endpoint the associated jump is at the following integer, still inside the same band. Also $E_{\rm row}^{\rm fresh}\le\#\mathrm{excess}_{\rm row}\le38 L_VL_H$ on the plane by discrete (19.5) and the shear theorem. These estimates use the full product budget. The ordered budget $\mathrm{VH}=\#\{i<j:S_i\text{ vertical},\,S_j\text{ horizontal}\}$ can be much smaller, and the sharp causal inequalities of §30 are not consequences of these constants.

**The union of folds.** Suppose two distinct initial phases $z,z'\in\mathbb T^2$ give the same first-coordinate observation at some time and the same second-coordinate observation at some possibly different time. Translate the lift of the second trajectory by the two integers making both corresponding coordinate differences zero at those times. Let $d$ be the total variation on $I$ of the horizontal difference and $e$ that of the vertical difference. Since each difference vanishes somewhere, $|\Delta x|\le d,\ |\Delta y|\le e$ everywhere. If $d=0$, the vertical velocities on the two trajectories agree, then the vertical difference is zero everywhere as well. The case $e=0$ is symmetric. Thus $d,e>0$. Integrating the velocity differences and applying the one-dimensional fundamental theorem of calculus gives $e\le V_z(d),\ d\le H_z(e)$. This proves that the union over **all choices of times and partners** is contained in the single set $E_1$. Restricting to pre-stopping labels or to epoch anchors preserves the bound. For jumps the identical argument uses the total sizes of steps on which the two decisions differ.

**Oblique phases and the reset count.** In the notation of Neon §§25.2–25.3, pass to the unit phase torus by

$$
 \pi(z)=(N_1\cdot z,N_2\cdot z)\pmod 1,\qquad
 D=|\det(N_1,N_2)|,\qquad \sigma=|\det(e_1,e_2)|.
$$

The normalized area pushes forward to normalized area, and every phase has $D$ lifts in the physical torus. Projected dynamics is well-defined. Family 1 shifts the second coordinate at fixed first phase, with profile $(N_2\cdot e_1)g_1(t,\xi/|N_1|)$. Family 2 gives the horizontal analogue. With $A_i$ the space-time integrals of $|g_i'|$ on the physical torus, the phase costs are respectively $\sigma |N_2| A_1/|N_1|$ and $\sigma |N_1| A_2/|N_2|$. Their product is $\sigma^2A_1A_2$. A phase band of radius $d=|N_1|h_1$ has vertical band mass $\sigma |N_2|\mathcal G_1(z;h_1)$. Likewise $e=|N_2|h_2$ gives horizontal band mass $\sigma |N_1|\mathcal G_2(z;h_2)$. The oblique inequalities (25.3) at constant 36 thus become exactly the defining inequalities of $E_{36}$.

More than $D$ physical labels with a given pair of phase observations entails two distinct initial phases. In fact, for *any* of the labels of this fiber there is another outside its own initial deck orbit, since that orbit has size $D$. This proves, on every time cell,

$$
 |\mathcal M_{\rm fold}^{(e_1,e_2)}|\le C(1)\sigma^2 A_1A_2,\qquad
 |\Omega_{\rm Lag,36}^{(e_1,e_2)}|\le C(36)\sigma^2 A_1A_2.          \tag{R2}
$$

The bound on $\Omega_{\rm Lag,36}$ includes both radii below drift, even if the tested box intersects the stopped or folded set in arbitrarily small positive density. In the residual identified after Neon (28.3), $\delta_I\in(L^{-2},1]$, $h_1,h_2<2\delta_I\exp(-\delta_I^{-1/3})$, and $0<|P_*\cap G_1^c|<10^{-3}|P_*|$. Estimate (R2) allows all these witnesses, with unrestricted switch count, since it uses no containment of $P_*$ in $G_1$. This resolves the tiny-box residual for these two fixed global directions.

On the plane, use $(x,y)=(z\cdot\nu_1,z\cdot\nu_2)$ for any nonparallel real directions. For smooth profiles with derivatives supported in fixed bounded transverse intervals, the one-dimensional costs in these coordinates are $\sigma A_i^{\rm line}$, where $A_i^{\rm line}=\int_I\int_{\mathbb R}|g_i'|$. The same step approximation proves (R1) on bounded sets of starts and bounded radii, then one exhausts both. A constant part of any step profile is an exact translation and is removed by translating all subsequent cuts and band centers. Outside the compact support of the derivative the approximations already have constant tails. Since $dx\,dy=\sigma\,dz$, the planar physical area bound becomes $C(c)\sigma A_1^{\rm line}A_2^{\rm line}$. A local rigidity estimate on a square does not by itself extend the physical field along its whole shear lines at these costs.

For completeness, let $\delta=\int |D b|$. Even with simultaneous shears $A_i(I)\le\delta(I)$, since conditional expectation of $D b$ given the $i$-th phase averages the other periodic derivative to zero under the product distribution of the two uniform phases. Jensen's inequality gives the claim. For $\delta>0$ use the strictly increasing clock that combines the accumulated cost and a linear clock of total mass $\delta$, normalized to $[0,1]$. Each level-$m$ dyadic cell has cost $\le 2\delta\,2^{-m}$. Assign each nondegenerate completed reset to the finest cell containing its time interval. Its interior contains that cell's midpoint, so at most one reset per pair is assigned to a cell. By Neon Theorem 25.2(1), the first marginal bound, area preservation, and (R2), its expected contribution is at most $C(36)\sigma^2\delta(I)^2$. Summing over cells gives $\int m_{\rm trans+\bullet}\,d\mu\le4C(36)\sigma^2\delta^2$ for the weak and end triggers in that theorem. At zero cost the flow is a translation. For these fields this supplies the unit-cost input for Carbon Theorem 20.1(2). The conclusion concerns expectations of the actual pair-dependent resets.

## 3. A counterexample to the all-angle fold-set hypothesis

The sufficient hypothesis following Neon (28.4) is

$$
 |\mathcal M_{\rm fold}^{\rm W}(b|_I)|\le C_{\rm fold}\,\delta_I^{1+\beta},\qquad \beta>0.
                                                                    \tag{R3}
$$

The definition in §28.2 takes the union over epoch pairs in the expanded Whitney sectors, counting labels whose fiber in the specified open two-sided stopping window has more than $D_{rq}$ members. No lower bound on either selected epoch's cost or either profile's derivative at the observed phase is part of this set.

Take $k\ge1$ an integer, $a>0$, and $\eta=ka\le1/8$. Use three ordered, smooth, nonzero shear pulses on $I=[0,1]$, each multiplied by its own nonnegative smooth time bump of integral one. Their spatial vector fields are

$$
 4a H(y)(1,0),\qquad (0,g(x)),\qquad
 \frac{4a}{1+k^2} H(x+ky)(k,-1).
                                                                    \tag{R4}
$$

Here $H$ is a nonzero smooth real periodic function supported in $(0,1/16)$, of mean zero and total variation one. Take $g$ equal to $a$ on $[\eta/4,1/2-\eta/4]$, equal to $-a$ on $[1/2+\eta/4,1-\eta/4]$, and joined smoothly and monotonically on the two gaps, with $g(x+1/2)=-g(x)$. Both profiles exist using compactly supported smooth bumps. Use pulse intervals strictly inside $I$, with the second containing its midpoint. The first and third observations below are independent of the choice of time in their respective epochs, whose nearest-to-midpoint anchors are interior to $I$. The velocities are divergence-free and mean zero. The Frobenius norm of the last rank-one gradient is $4a|H'(x+ky)|$. Each epoch has cost $4a$, giving

$$
                          \delta_I=12a.                         \tag{R5}
$$

The first and last primitive normals are $N_p=(0,1),N_q=(1,k)$, hence $D_{pq}=1$. Their distinct unoriented directions belong to a Whitney pair at some finite level, by the definition preceding (28.4). For the first initial label choose

$$
 1/2-3\eta/2<x<1/2-\eta/2,\qquad
 y\bmod1,\ (x+k(y+a))\bmod1\ \notin[0,1/16].
$$

Use $(x+2\eta,y)$ as the second label. Both are stationary in the first pulse since $H(y)=0$. Their respective second pulses give the vertical translations $+a,-a$. Their observed phases in the last epoch agree because

$$
             x+k(y+a)=x+2\eta+k(y-a).
$$

Both are stationary in that epoch as well. On both trajectories the spatial gradient of **each active velocity is identically zero**. Consequently every strain integral used in every ancestral stopping window is zero. The two midpoint labels are distinct and belong to the required open window for this pair. They give the same observations $(y,x+k(y+a))$, so the fiber restricted to the window has more than $D_{pq}$ members.

For each allowed $x$, the excluded $y$'s have measure at most $2/16$, since multiplication by the integer $k$ preserves normalized Lebesgue measure on the circle. The two initial $x$-intervals are disjoint and of length $\eta$. The map to midpoint labels preserves area. Therefore

$$
                  |\mathcal M_{\rm fold}^{\rm W}(b|_I)|\ge 7\eta/4.  \tag{R6}
$$

Already at $k=1$, fixed directions and $a\downarrow0$, (R6) is linear in cost and disproves (R3) for every $\beta>0$. At $a=1/(8k)$ the lower bound is $7/32$ and the cost tends to zero. This disproves even an angle-uniform bound tending to zero with the cost. The example respects the strict stopping windows and has equal costs in the three epochs, hence epoch entropy exactly $\ln 3$. Neon (22.1) independently bounds the probability of an actual reset in this three-epoch word by a quantity tending to zero faster than its cost.

In fact the supremum of the Whitney fold area at **any positive cost budget** is one, even with any prescribed minimum fiber multiplicity $m\ge2$ on the exhibited set. To see this, let the middle profile be the smooth periodic convolution, with a nonnegative unit-mass kernel supported in $(-\gamma,\gamma)$, of the staircase taking values $g_j=((m-1)/(2m)-j/m)/k$ on $[j/m,(j+1)/m)$ for $0\le j<m$. Take $0<\gamma<1/(2m)$. The profile has mean zero and variation $a_*=2(m-1)/(mk)$, since the monotone transitions have disjoint interiors. Use first and last pulses $a_*H(y)(1,0)$ and $a_*H(x+ky)(k,-1)/(1+k^2)$ with $H(s)=\sin(2\pi s)/4$. The three costs are each $a_*$.

For $\gamma<s<1/m-\gamma$ and arbitrary $y$, start $m$ trajectories at $(j/m+s-a_*H(y),y)$. Their horizontal coordinates after the first pulse are $j/m+s$. The middle pulse translates them by the respective $g_j$ vertically. In the last pulse their common phase is $j/m+s+k(y+g_j)=s+(m-1)/(2m)+ky$, which this pulse preserves. On each branch the integrated strain is at most $2a_*\|H'\|_\infty=\pi a_*$. Choose $k$ large enough that this is below the Whitney strain threshold. For the window of the sector containing the first direction, neither of the two observed directions occurs in its earlier ancestral Whitney pairs. The first direction pairs with the last for the first time at their own Whitney level. The middle epoch has zero strain on every branch. Thus every weighted stopping integral in this window vanishes. The two observation times belong to it for all $m$ labels, and the degree is still one. The initial labels of these branches have total area $1-2m\gamma$ by translation on each row. Apart from measure-zero phase levels, both observed shears now have nonzero derivative at the observations. Taking $k$ large and $\gamma$ small independently proves the assertion. Here too the vertical displacement is $O(1/k)$, so a ball of fixed radius remains inside the image of the lower half.

Neon Theorem 28.2 itself bounds the probability of a surviving reset by the fold area **plus** an entropy term. Its conclusion (28.4) is consistent with this example. The intermediate vertical shear in (R4) belongs to neither family measured by the selected phases, which prevents insertion of (R2) into (28.4). Moreover (28.4) contains $\delta_I^2(1+H(\mathbf p)+\ln^+\delta_I^{-2})^2$. The stated consequence imposes an epoch or entropy bound per cell. (CORE-FLAT) permits an unrestricted number of tiny epochs.

The family (R4) does not improve the mixing upper bound. The total vertical displacement is at most $a+4a\|H\|_\infty/(1+k^2)$. A disk of fixed small radius about $y=1/4$ remains entirely in the image of the lower half for all sufficiently small $a$, by the same displacement bound for preimages. Even the whole class of concatenations consisting of a single straight shear at each time obeys the geometric mixing obstruction of W. Cooperman, *Exponential mixing by shear flows*, SIAM J. Math. Anal. 55 (2023), Theorem 1. This geometric statement has a different quantifier from an estimate for every pair coupling or for the Whitney fold set. [Paper](https://arxiv.org/abs/2206.14239)

## 4. Exact curved coordinates and the spatial gluing question

There is a curvature-free cost transfer for the exact global foliations in Neon Theorem 20.2(3). Let $L=\Phi^{-1}$ be the inverse chart on the unit torus, and let $M=\|D L\|_\infty$ in operator norm. Use a lift $L(\xi+e_j)=L(\xi)+k_j$, where $k_1,k_2\in\mathbb Z^2$ are the columns of its homology matrix, of determinant one. On an epoch of transformed vertical velocity $(0,g(\xi_1))$, the exact conjugacy gives

$$
              b(t,L(\xi))=g(\xi_1)\,\partial_2 L(\xi).
$$

Integration in $\xi_2$ over a period gives $k_2g(\xi_1)$. Differentiating in $\xi_1$ yields the vector identity

$$
    k_2 g'(\xi_1)=\int_0^1 D b(t,L(\xi))\,\partial_1 L(\xi)\,d\xi_2 .
$$

Taking norms, integrating in $\xi_1$, and using $\det D L=1$ gives $|k_2|\|g'\|_1\le M\|D b(t)\|_1$. The horizontal epoch gives the same inequality with $k_1$. Thus the transformed cost is at most $M\operatorname{cost}(b)/\min_j|k_j|$. Combined with (20.14) and §2 this gives the pair-energy bound for this class with constants depending only on the bi-Lipschitz bound. It permits arbitrarily large curvature of the common chart. The cancellation uses a full period along a leaf with the same end-to-end displacement at every transverse parameter. A local arc in a corona can instead have variable endpoints.

A related projection works in a common graph chart even when only one component has a prescribed foliation. In a frame translating with the spatial mean, denote the smooth mean-zero velocity by $B$. Fix a smooth periodic graph $\phi$, write $L(X,Y)=(X,Y+\phi(X))$, and let $\tilde b=D L^{-1}(L)\,B(L)$. Define

$$
 g(Y)=\int_0^1 B_1(X,Y+\phi(X))\,dX,\qquad h(X)=\int_0^1 B_2(X,y)\,dy .
$$

The divergence equation gives $\partial_X\int B_1(X,y)\,dy=0$. Its spatial mean is zero, so $\int\tilde b_2(X,Y)\,dY=h(X)$, including the term $-\phi'(X) B_1(L)$ in $\tilde b_2$. We also have $\partial_Y\tilde b_2=-\partial_X\tilde b_1$. The one-dimensional periodic $L^1$ Poincaré inequality on each fiber, in the form $\|f-\bar f\|_1\le\|f'\|_1/2$ (Neon §20.2), consequently gives

$$
 \|\tilde b_1-g\|_1+\|\tilde b_2-h\|_1
 \ \le\ \|\partial_X\tilde b_1\|_1
 \ =\ \|\partial_x B_1+\phi'(x)\partial_y B_1\|_1,\qquad
 \|g'\|_1+\|h'\|_1\le\sqrt2\,\|D B\|_1 .                           \tag{R7}
$$

All norms are spatial on the relevant unit torus, at each time. In particular, if $B_1=g_0(t,y-\phi(x))$ for a single comoving graph and all times, the conjugated field is an exact simultaneous two-family shear. This closes that case without an assumption that the physical field is tangent to the graph. For an approximate foliation (R7) measures a spatial velocity residual. Applying (R2) to paths of the projected field does not bound the residual along paths of the original field.

* **Chart hypotheses.** Neon (20.13)–(20.14) assumes one time-independent smooth area-preserving diffeomorphism $\Phi$ common to both Hamiltonians $G_i(t,\phi_i(z))$, active on disjoint time sets. It transfers pair energy with additive $2\log\|D\Phi\|_\infty$. The straight sampling squares in the physical reset definition generally have curved images in this chart. The energy comparison provides no identification of the physical reset count with the one in chart coordinates. C1–C5 supply no common chart, and a time-dependent coordinate change adds $\partial_t\Phi_t$ to the velocity in coordinates.
* **Moving directions.** A rotation of the local frame has an extra angular velocity term (Neon §21.1, Theorem 21.1). Its endpoint is an isometry, but the intermediate field acquires a rotational component. Arbitrarily many alternations between two fixed directions already fall under §2. For genuinely changing directions the hypotheses in §21.2 include scale or angular restrictions. Formula (21.8) controls the error bucket at $R\ge48\delta_{\max}$ and leaves the averaged-field contribution. Neither that statement nor (28.4) transfers (R2) to every time-varying field.
* **General flat sheets.** Neon Lemma 26.2, (26.3)–(26.4), bounds the sum over spatial scales of direction changes and exceptional squares and gives a Lipschitz graph on the persistent pieces of individual level curves. Colours, times, and levels still vary. The fixed-scale $L^1$ error in Theorem 24.1 includes a term proportional to $R\|D b\|_{L^1(2Q)}$. Dividing by the observation scale can charge the same mass at every generation. For example the sum over all squares in each complete generation of $\int_Q|D b|$ is exactly $\int|D b|$, even in a region where the direction is constant. This diagnoses the attempted sum of the *bounds*. It makes no assertion that the actual approximation errors attain them.
* **Straightening a single graph.** Neon Lemma 27.2 proves the exact one-family case with a common translated graph and a velocity tangent to its leaves. For a general velocity, (27.4) retains the integral of $|\phi''(X)(b_1-c_1)|$. Bounds for a Lipschitz graph and its changes of direction do not control this integral or identify the true trajectories with those of the projected field. The referee distinguishes the two statements in items 159, 164 and 175. The conditional reduction of Theorem 24.2 survives the failure of (R3).

**Why the disjoint-time hypothesis matters for a general chart.** There are smooth mean-zero physical fields $b_k$ and area-preserving charts $L_k$ with uniformly bounded bi-Lipschitz constants such that $L_k^{-1}$ transforms $b_k$ to a simultaneous two-family shear of cost tending to infinity, while $\|D b_k\|_1$ stays bounded. Here and below a steady field runs for one unit of time.

To construct them, take a periodic function $U_k$ whose derivative is a mollification of the sign function equal to $+1$ on $(0,1/2)$ and $-1$ on $(1/2,1)$. Use a smooth even mollifier supported in $(-1/k,1/k)$, $k\ge32$ integral. Write $\chi_k=U_k'$, and set

$$
 G_k(X)=k^{-1}\sin(2\pi kX),\qquad F_k(X)=-(2\pi k^2)^{-1}\cos(2\pi kX).
$$

Let $L_k$ be the time-one map of the auxiliary Hamiltonian $\chi_k(Y)F_k(X)$. Its generating field is $(-\chi_k'F_k,\chi_k G_k)$. Its first derivative is bounded by an absolute constant and its second derivative by $Ck$, since $\|\chi_k^{(j)}\|_\infty\le C_j k^j$ for $1\le j\le3$. Differentiating the flow equation once and twice and applying Grönwall gives $\|D L_k^{\pm1}\|_\infty\le C,\ \|D^2 L_k^{\pm1}\|_\infty\le Ck$. The vertical displacement during the auxiliary flow is at most $1/k$.

Define the physical stream function by $\psi_k\circ L_k=U_k(Y)+G_k(X)$. Where $Y$ is more than $2/k$ from both $0,1/2\bmod1$, the auxiliary trajectory stays on one plateau $\chi_k=s=\pm1$, so $L_k(X,Y)=(X,Y+sG_k(X))$ and $U_k(Y+sG_k(X))=U_k(Y)+G_k(X)$. Hence $\psi_k(x,y)=U_k(y)$ on the image of these open strips, and $D^2\psi_k=0$ there. Their complement has area at most $8/k$ by area preservation. Everywhere $\|D^2\psi_k\|_\infty\le Ck$ by the chain rule and the chart bounds. Thus $b_k=\nabla^\perp\psi_k$ is mean zero and has cost at most $8C$. In the chart its velocity is $(-\chi_k(Y),G_k'(X))$, of cost at least $\int_0^1 |G_k''|=8\pi k$. The physical cost therefore gives no chart-uniform cost estimate of the preceding disjoint-time form for simultaneous shears in arbitrary bi-Lipschitz charts. This example has $b_k$ constant on the straight horizontal strips at distance $>3/k$ from the two transitions. These strips are invariant and a ball of fixed radius inside the lower half stays in its image for all large $k$.

## 5. Gluing when trajectories encounter localized turns

There is a case of Lagrangian gluing where no compatibility of the pair-dependent segment endpoints with a time partition is needed. Consider any finite interleaving on the torus of arbitrary smooth horizontal and vertical shears and the localized turns of [Bou-Rabee and Cooperman, *Mixing by turns and shears*](papers/turns-and-shears.tex). Write $A$ for the sum of the shear costs and turn costs. The integral of positive truncated logarithmic pair stretch against any coupling with marginals dominated by area is bounded by

$$
                     C(1+A)\big(1+\log(1+\log(1/\varepsilon))\big). \tag{R8}
$$

Consequently the sharp mixing lower bound holds for this interleaving, allowing both shear directions between turns. The corresponding lower bound with one shear direction between all turns is Theorem 1 of that paper. We prove the new gluing step here because replacing a spatial count of changes by a trajectory count would be needed for this argument to apply in (B).

Work first on a block containing shear cost $\delta\le1$ and turn cost $\rho\le1$. At an instantaneous turn, call a pair hit if at least one endpoint lies in the turned rectangle immediately before the turn. The expected number of hits is at most $2\rho$, by the two marginal bounds, invariance of area, and the bound of area by turn cost. The expected sum of positive log-increases on the turn steps is at most $10\rho$, by the pointwise positive majorant in Step 1 of the proof of the pair-stretching lemma of the same paper. Between consecutive hits the two actual endpoints follow precisely the smooth shear flow obtained by deleting **all** turns, started at their positions at the beginning of this segment. This holds even when a turn moves other labels inside the segment. Let $S_{t,s}$ denote this turn-deleted reference flow.

At the start of a segment use $r=d_\varepsilon(z,z')=\max(\varepsilon,d(z,z'))$. If $r\ge1/16$, the ratio up to the segment end is at most $16$. Otherwise use lifts of the difference starting at a shortest representative. Stop when both $|\Delta x|$ and $|\Delta y|$ have each reached $2r$, at possibly different times. Also stop at distance $1/8$ or at the segment end, whichever occurs first. Restart at an ordinary two-coordinate stop. At a distance stop the remaining ratio to segment end is at most $8$, so one can finish the segment with this extra bounded factor. The construction uses lifts only while the distance is at most $1/8$. Each ordinary stop increases $d_\varepsilon$ by a factor of at least two. The segment includes at most one final portion after its last ordinary stop, as well as the possible bounded factor.

For an ordinary stop on $[s,t]$, let $d=\max|\Delta x|,\ e=\max|\Delta y|$ there. Since the initial components were bounded by $r$, and $d,e\ge2r$, integration of the two shear equations gives $d\le2H(e),\ e\le2V(d)$ along the first trajectory on $[s,t]$, with band masses defined as in §2. Apply the dyadic shear-cost clock of §2 on the whole block (if $\delta=0$ there are no ordinary stops). Let $I=[a,b]$ be the finest cell containing $[s,t]$ and let $m$ be its midpoint in that clock. It lies strictly inside the stop interval. Use the reference orbit through the **actual first endpoint at time $m$**, extending it backwards to $a$ and forwards to $b$. Its band masses on $I$ dominate those on $[s,t]$, since it coincides there with the actual endpoint. Its reference initial label $S_{a,m}X_m u$ has marginal dominated by area. This is a single fixed, area-preserving change of variables for the cell, regardless of the individual stop times. If $m$ is a turn time use the post-turn label since no hit occurred strictly inside $[s,t]$. The probability assigned to the cell is at most $C(2)V(I)H(I)$ by (R1). Disjoint stop interiors give at most one assignment per pair and cell. Thus the expected number of ordinary stops is $\le 4C(2)\delta^2$, as in §2. Including final portions and distance-stop factors, the expected number of shear stretch terms is bounded by an absolute constant on this block.

For each portion up to the first stop, one coordinate stayed within $2r$ throughout (at an ordinary stop take the coordinate hitting last). If this coordinate is $x$, the vertical difference changes by at most

$$
 \int_{\rm portion}\int_{|\xi-X_\tau^1u|\le2r}|v_x(\tau,\xi)|\,d\xi\,d\tau .
$$

Use the horizontal analogue if the confined coordinate is $y$. Let $Q_\varepsilon f$ be the sum of centered averages of $|f|$ over intervals of radii $1,1/2,1/4,\ldots$ down to the smallest dyadic radius at least $\varepsilon$, using periodic extension. One of these radii lies in $[2r,4r]$. The portion's distance ratio is bounded by $4+8\int_{\rm portion} Z(\tau,X_\tau u)\,d\tau$, where $Z=Q_\varepsilon v_x+Q_\varepsilon h_y$ evaluated in the respective transverse coordinates. A final bounded factor can be represented by $16$ with zero integral. Summing the integrals over all portions and then over pairs charges at most $(1+\log_2(1/\varepsilon))\delta$, by disjoint time interiors, the first marginal bound, and the unit mass of every averaging kernel. Jensen's inequality on the measure counting portions against the coupling now bounds the total expected log-increase on the block by $C(1+\log(1+\log(1/\varepsilon)))$. More precisely, mass $n$ and integrated sum $z$ give $n\log(16+8z/n)$, increasing in $n$, with $n$ bounded as just proved. This sum of positive majorants also bounds the positive part of net stretch.

For arbitrary total cost, split shear times as needed and pack consecutive operations into blocks of cost at most one. Each turn has cost at most one and can be kept whole. Consecutive greedily packed blocks have combined cost at least one, so there are at most $2A+1$ blocks (an immaterial final empty block may be discarded). Area preservation allows the same estimate on each block, proving (R8). For mixing apply (R8) to the inverse word and the coupling constructed in the proof of Theorem 1 of the cited paper, which forces a positive constant times $\log(1/\varepsilon)$ stretch at fixed mixing fraction for sufficiently small $\varepsilon$.

**Stability of the witness under errors along the actual paths.** Let $B(t,x,y)=(h(t,y),v(t,x))$ be a fixed reference on a cell $I$. Let actual trajectories $Z_1,Z_2$ on a subinterval $J=[s,t]$ have initial separation at most $r$, and write

$$
 \dot Z_i=B(\tau,Z_i)+f_i(\tau),\qquad
 \int_J |f_i|\,d\tau\le r/12,\quad i=1,2 .
$$

Take lifts with initial difference at most $r$. Suppose each coordinate of $Z_1-Z_2$ achieves absolute value at least $2r$ on $J$. For *any* anchor $m\in J$, let $Y$ be the reference trajectory through $Z_1(m)$. Let $d,e$ be the suprema on $J$ of the horizontal and vertical diameters of the three points $Y,Z_1,Z_2$. They are at least $2r$. Compute reference band masses $H_Y(e),V_Y(d)$ along $Y$. Integration from the anchor bounds the first coordinate difference of $Z_1,Y$ uniformly by $r/12+H_Y(e)$. Integration from $s$ bounds that of $Z_1,Z_2$ by $r+2r/12+H_Y(e)$, since at each time the interval between their heights lies in the band about $Y$. The triangle inequality, and then the same argument in the second coordinate, give

$$
   d\le 5r/4+2H_Y(e),\qquad e\le5r/4+2V_Y(d).
$$

It follows that $d\le(16/3)H_Y(e)$ and $e\le(16/3)V_Y(d)$. Thus the extended reference label is in $E_{16/3}$ on the whole cell. This argument permits unbounded spatial derivatives of the reference velocities in families of examples. The constants do not involve a flow stability modulus.

For an actual weak transverse reset there is also a sufficient condition for the two coordinate hits just used. For each of the two coordinate test directions, assume the time integral on $J$ of the sum of the two endpoint-square averages of $|b-B|$ in Carbon (20.1) is strictly below $r/6$. The reference flux is identically zero in both directions because the horizontal test samples the two horizontal velocities at the same height, and the vertical test samples the two vertical velocities at the same horizontal coordinate. Since the ramp is at most one and the threshold is at least $r/6$, Trigger 3 cannot fire for either test direction. On a transverse reset with no common turn or cap trigger, Trigger 1 therefore supplies both required coordinate hits. These implications also follow for coordinate directions outside the chosen dense testing set by the continuity and all-direction formulation of Carbon Theorem 20.1(2a).

Suppose each assigned cell has a deterministic reference satisfying these two trajectory and two flux bounds for every reset being counted. Then the marginal at the cell midpoint and (R1) control their probability without an extra factor for spatial scale. Obtaining such cell models with summable costs and controlling the other resets are still substantive conditions. In particular C5 controls a spatially averaged non-flat error up to the **first** $3r/2$ separation. The two trajectory errors and the two sampled flux errors above concern the **entire** reset, a specified reference, and the actual sampling locations. Lemma 26.2's spatial change count does not give these estimates.

## 6. A spatial obstruction for actual core resets

Even for the actual resets satisfying **all five** conditions in §24.2, general-flow gluing cannot consist of a single superlinear estimate in the total cost of a time cell. For each sufficiently small dyadic $\lambda>0$ there is a smooth localized flow of cost $\delta_\lambda\to0$ and an admissible coupling for which

$$
  \mu_\lambda\{\text{a completed core reset contains time }1/2
                    \text{ in its interior}\}\ \ge c\,\delta_\lambda,       \tag{R9}
$$

where $c>0$ is fixed. This is compatible with the unit-cost bound required by (CORE-FLAT). Carbon (20.5) gives a linear obstruction for transverse resets by shrinking a smooth example. The straight level sets in the construction below let the same scaling argument pass the additional core filters of Neon §24.2. [Carbon, Theorem 20.2(2)](notes/full/carbon-research.md)

Here is the unscaled construction on the plane. Fix $r=2^{-30}$. Take a smooth nondecreasing step from zero to one across $(-r/4,r/4)$, constant on either side, with strictly positive derivative in the open transition. Multiply it by $8r$ to obtain $v(x)$. Translate the step to center $4r$ and multiply by $16r$ to obtain $h(y)$. Fix a smooth cutoff supported in $(-3,3)^2$ equal to one on $[-2,2]^2$. On the latter square use successively the fields $(0,v(x))$, then $(h(y),0)$. Globally take their stream functions to be the cutoff times the respective primitives $\int_0^xv(s)\,ds$, $-\int_0^yh(s)\,ds$, with $\nabla^\perp=(-\partial_y,\partial_x)$. Give the fields nonnegative smooth time factors of integral one supported in $(1/8,3/8)$ and $(5/8,7/8)$, respectively. Write $b_0$ for this field and $A_0\in(0,\infty)$ for its cost.

Center a copy at $z_c=(1/4,1/4)$ on the unit torus. Use $b_\lambda(t,z)=\lambda b_0(t,(z-z_c)/\lambda)$ in the copy, zero elsewhere, with $\lambda\le1/32$. Its cost is $\delta_\lambda=\lambda^2 A_0$. Couple Lebesgue area to its horizontal translate by $\lambda r$, and take $\varepsilon=\lambda r$. Work in unscaled coordinates for starts $-3r/4<x<-r/2,\ -r/4<y<r/4$ and their partners $(x+r,y)$. On these trajectories each encountered velocity has zero gradient. The first particle stays stationary. The separation vectors at the start and ends of the pulses are

$$
                       r(1,0),\quad r(1,8),\quad r(17,8).
$$

For every unit vector $n$, at least one of $|n\cdot(1,8)|,|n\cdot(17,8)|$ exceeds two. Otherwise subtraction gives $|n_x|\le1/4$ and the first inequality gives $|n_y|\le9/32$, incompatible with $|n|=1$. Thus every test direction fires Trigger 1 by $7/8$. For the vertical test direction, the transverse displacement is initially only $r$, and the vertical flux between the two vertically displaced sampling squares vanishes throughout the first pulse since $v$ depends only on $x$. All sampling squares in this check lie inside the unscaled square $[-2,2]^2$. Turning and cap triggers never fire on these paths. The first completed weak reset consequently extends from zero to a time after $1/2$, and it is transverse. Its first $3r/2$ separation occurs in the first pulse when the vertical separation reaches $\sqrt5\,r/2$.

We verify the remaining core filters with the definitions in Neon (19.3), §§20.1 and 24.1–24.2.

* C1 holds with physical $r_0=\lambda r$ and $R=64\lambda r$ using the centered shifted square in Theorem 24.2. C2 holds since the entire first pulse is in the reset and the cost of that pulse on the copy of $[-1,1]^2$ alone is $16\lambda^2 r>(\lambda r)^2$. C3 holds with zero trajectory strain and spatial streamline turning. The physical separation stays below $20\lambda r<1/8$.
* Up to the first $3r_0/2$ separation, every shifted $M Q$ for a square $Q$ containing the first label is strictly inside the copy of $[-1,1]^2$, since $M R/\lambda=4096\cdot64r<1/1000$. In this neighborhood component 1 is constant. A regular level of component 2 that meets $Q$ is one vertical line throughout this larger square. It extends in the copy well beyond length and diameter $4MR$ and $4MR_{\rm sp}$, where $R_{\rm sp}\le6\lambda r$. Each small-side component in (19.3) whose membership distinguishes the two endpoints has such a boundary line crossing their connecting segment, so its perimeter exceeds $4MR_{\rm sp}$. Hence the large-component velocity difference gives the full first-pulse difference. Its time integral up to the hitting time is $\lambda\sqrt5\,r/2>r_0/4$, giving C4.
* No short loop has boundary in any of these $Q$'s, so its disk indicator there is constant. No regular level meeting $Q$ is bent or returns to the same cap in $M Q$. Levels absent from $Q$ produce no such bad arcs. Consequently $\mathcal N_Q^*=0$ for each of the shifted squares in (24.5). The long flat difference for the centered square is the full velocity difference, with the same strictly positive integrated bound. This gives both inequalities in C5. At times with zero field the contributions vanish.

The starting region has physical area $\lambda^2r^2/8$, proving (R9) with $c=r^2/(8A_0)$. In particular the scale-normalized two-family estimate cannot be used with the *whole-torus* temporal cost of an arbitrary localized patch. The support lies inside the lower half, which the flow preserves. Disjoint copies add costs and add the areas of the displayed witnessing regions in the same proportion. This spatial rescaling alone gives no cheaper mixing scheme.

**A sufficient gluing estimate with spatially normalized costs.** Let a countable deterministic collection of moving squares be specified on time intervals $I_\alpha$. Each square is the image of $[0,1)^2$ by $y\mapsto c_\alpha(t)+\ell_\alpha O_\alpha y\bmod\mathbb Z^2$, injective on its interior, with fixed side $\ell_\alpha$ and fixed rotation $O_\alpha$. Directions, sides, translations, and time intervals can differ between squares. Give each square a reference shear $B_\alpha(t,y)=(h_\alpha(t,y_2),v_\alpha(t,y_1))$ periodic in the unit coordinates. Let $k_\alpha=\int_{I_\alpha}(\|h_\alpha'\|_1+\|v_\alpha'\|_1)\,dt$ in those coordinates. In physical coordinates the cost of its translated, rotated and rescaled field on the moving square is exactly $\ell_\alpha^2 k_\alpha$ for disjoint-time families, and is between $\ell_\alpha^2 k_\alpha/\sqrt2$ and $\ell_\alpha^2 k_\alpha$ for simultaneous families.

Count the actual weak transverse resets $J\subset I_\alpha$ for which the first trajectory has a continuous lift staying in the moving copy $c_\alpha(t)+\ell_\alpha O_\alpha[0,1]^2$ during $J$, and the two trajectory and two sampled-flux error bounds at the end of §5 hold there for this reference. Use the physical model $\dot c_\alpha+\ell_\alpha O_\alpha B_\alpha$ on this lift, periodically extended in the normalized coordinates to evaluate the model wherever the second endpoint or a sampling square lies. Choose the continuous lift of the second endpoint giving the usual shortest difference at the start of $J$. Use test directions $O_\alpha e_1,O_\alpha e_2$ and physical $r=r_r$ in the error hypotheses. Equivalently, divide velocities, errors, and lengths by $\ell_\alpha$ in the normalized coordinates after removing the frame translation. The waveforms outside the square need only serve as references. Boundary ambiguities at fixed anchor times form null sets for the first marginal.

If $m_{\rm matched}$ counts every actual reset meeting these conditions for at least one square, then

$$
        \int m_{\rm matched}\,d\mu
        \ \le C\sum_\alpha \ell_\alpha^2\min(k_\alpha^2,k_\alpha).
                                                                        \tag{R10}
$$

There is no restriction on overlaps, on the number of different spatial scales, or on the number of different $O_\alpha$. In particular, a cover with $\sum_\alpha \ell_\alpha^2 k_\alpha\le C_0 A$ pays for all its matched resets at cost $C C_0 A$.

For the proof, fix one square. On an interval of normalized reference cost $u\le1$, use a strictly increasing dyadic clock as in §2 and count the matched resets contained in the interval. Each assigned cell has a midpoint inside the reset. At that time the actual first endpoint, restricted to the moving square and transformed to the unit torus, has marginal dominated by $\ell_\alpha^2\,dy$. The same bound holds after extending this midpoint label backwards with the reference flow to the start of the cell. In the unit coordinates §5 puts this label in $E_{16/3}$ on the cell. Thus (R1) and the dyadic sum give $4C(16/3)\ell_\alpha^2 u^2$ for these resets. Zero-cost intervals contain no matched reset by the same trajectory inequalities.

If $k_\alpha>1$, subdivide $I_\alpha$ into at most $\lceil k_\alpha\rceil$ consecutive pieces of normalized cost at most one, using the continuous cumulative integral. The sum of the squares of the piece costs is at most $k_\alpha$. Each remaining reset contains an internal division time in its interior. At most one reset per pair contains a given such time, and the first endpoint must be in the moving square then, of marginal mass at most $\ell_\alpha^2$. There are fewer than $k_\alpha$ division times. This proves the asserted bound for one square. Summing it proves (R10), including countable covers by monotone convergence. One may assume measurable assignments or simply count the sum of the separate matches as a majorant. For smooth data these conditions are measurable by the continuous path and flux formulas and the measurable reset times.

For an exact two-family reference with any two rational directions on the *normalized* torus, the same proof works with $k_\alpha$ replaced by $|\sigma_\alpha|k_\alpha$, where $k_\alpha=A_{1,\alpha}+A_{2,\alpha}$. Here it suffices to require $r_r<\ell_\alpha/16,\ \max_J|\Delta|<\ell_\alpha/8$, agreement of the reference and actual velocities on the two trajectories, and agreement on the endpoint-square samples for the two family test directions throughout $J$. The two trajectories on the reset are then reference solutions on the lift. Both test directions fire by Trigger 1 or Trigger 3 in that reference segment with the scaled initial radius $r_r/\ell_\alpha$, by equality of the sampled fluxes and transverse separations. This is precisely the input to the proof of Neon Theorem 25.2(1), which yields its band witness along the reference on $J$. Extending through the same midpoint only increases the band masses. Equation (R2) bounds the cell contribution by $C(36)\ell_\alpha^2\sigma_\alpha^2A_{1,\alpha}(I)A_{2,\alpha}(I)$. Use the preceding dyadic and division-time arguments with the clock of mass $|\sigma_\alpha|k_\alpha$. This treats arbitrarily many different directions across squares provided each counted reset has one such model throughout its duration.

Condition (C1) places the endpoints in a small square up to $t_*$. The proof of (R10) uses a square and an independent reference through a deterministic cell midpoint anywhere in the *completed* reset, with a summable physical reference cost. Lemma 26.2 supplies neither these full-interval matches nor that cost bound for the patches retained through successive generations. This is the specific unproved step for using (R10) in (B).

## 7. Checks

Run `python3 -B scripts/check_rate.py` from this directory. The script uses integer and rational arithmetic. It evaluates the initial-point parametrization, band inclusions, and one-sided witnesses on the eighteen test words of the shear proof. It checks collisions with the two observations at independently chosen times on small lifted lattices. For (R4) it evaluates the two exact plateau branches on rational grids at seven angles and checks the fixed-angle family separately. For the staircase variant it checks 96 fibers containing 720 exhibited branches. The zero-gradient and measure calculations in §3 cover all smooth interpolations specified there.

The same script checks period integrals in curved shear charts and the divergence and averaging identities used in (R7). In the midpoint calculation it checks 1,612 growing intervals, of which 67 have containing cells extending past a hit outside the interval. For the perturbed witness it checks 196 anchors, including 28 for which the tiny forcing changes a cut decision and leads to a reference-position error exceeding one unit. For (R9) it checks 4,224 integer test directions, 225 plateau pairs and 21 spatial scales. It also tests the exact stream-function identity on the strips in the simultaneous-chart example and the restricted midpoint marginal for 2,304 anchors in moving, rotated squares.

The outstanding estimate is for the **actual reset count** of general flat-sheet flows. The Whitney fold bound (R3) cannot serve as an intermediate universal theorem. The spatial corona estimates supplied in the notes do not bound those resets along the trajectories across all scales. For the unrestricted smooth mixing cost, the supplied manuscripts give a lower bound of order $\log L$ and an upper bound of order $L/\log L$. [General lower bound, Theorem 1](papers/double-logarithmic-lower-bound.tex) · [Construction, mixing corollary](papers/sweeping-parallel-bands.tex)

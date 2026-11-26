**Proof draft, 23 November 2026. Independent mathematical review is pending.**

**Claim.** Let a smooth, time-independent, divergence-free velocity on the unit flat torus have spatial mean zero. Initially color the lower half of the square blue and the upper half white. Suppose that after one unit of time every disk of radius $\varepsilon<1/4$ contains at least a fraction $\kappa>0$ of each color. Then the stirring cost satisfies
$$
 B=\int_{\mathbb T^2}|\nabla b|\ \ge\ c_\kappa\log(1/\varepsilon).
$$

Follow two nearby particles of different colors backward. A positive proportion of these pairs must separate by a fixed distance. The zero-mean hypothesis gives a periodic stream function, so each particle travels on one of its level curves. We average the positions over a short interval near the final time of this backward motion. This matters near a saddle, where neighboring particles may complete a different number of circuits. The proof estimates the spatial variation of the averaged positions and compares it with the separation forced by mixing. Bonicatto and Marconi obtain long-time estimates for a fixed steady field, with constants depending on the field. The claim here requires constants uniform over fields with the same cost. [Bressan, *A lemma and a conjecture on the cost of rearrangements*, Conjecture 1](https://arxiv.org/abs/math/0302228) · [Bonicatto and Marconi, *Regularity estimates for the flow of BV autonomous divergence free vector fields in* $\mathbb R^2$, Theorem 1.3](https://arxiv.org/abs/1910.03277)

## 1. Which particles must separate?

Write $w=-b$ for the backward velocity and $Z_t$ for its flow. There is a periodic stream function $H$ with $w=J\nabla H$, where $J$ rotates a vector counterclockwise through a right angle. Indeed, the one-form $w_2\,dx_1-w_1\,dx_2$ is closed by incompressibility. Its integrals on parallel coordinate circles agree by Stokes' theorem. Averaging the circles shows that its two periods vanish by the mean-zero assumption. Poincaré's inequality gives $F=\int |w|\le CB$. Throughout the proof $C$ is numerical and $C_\kappa$ may also depend on the mixing fraction.

Choose the first particle from the final image of the strip of initial heights between $1/8$ and $3/8$. Choose the second from the final white region within $\varepsilon$ of the first. On these pairs take product area divided by the area of the radius-$\varepsilon$ disk. The strip has area $1/4$, preserved by the motion, and the final white fraction in every disk is at least $\kappa$. Thus the measure of pairs has mass at least $m=\kappa/4$ and each marginal is bounded by area. At backward time one the distance between each pair is at least $R=1/8$.

First suppose $\varepsilon\le R/4$. Write $s=|w|$ and $P_h$ for the length of the level set $\{s=h\}$ at a positive regular value. The area of particles reaching this level by time one is at most $hP_h$. Indeed, map a level point $z$ and a time $t$ to $Z_{-t}z$. Its absolute area Jacobian is the absolute normal velocity at $z$, because the flow preserves area and transports its own velocity. The area formula applies also to tangential contacts. Coarea gives $\int P_h\,dh\le B$.

Set $D=1+256B/m$, $a=R/8$ and $d=1+128F/m$. The integral of $hP_h$ against $dh/h$ is at most $B$ on each of $[ae^{-D},a]$ and $[d,de^D]$. Choose regular values $\alpha,\beta$, one in each interval, with $hP_h\le2B/D\le m/128$. The area of $\{s\ge\beta\}$ is at most $F/\beta\le m/128$. Discard pairs with either initial backward speed at least $\beta$ or either trajectory reaching one of the two levels. At most $6m/128$ of pair mass is lost. Each remaining trajectory either stays below $\alpha$ or stays between $\alpha$ and $\beta$. Two trajectories of the first kind cannot separate by $R$, since their initial separation is below $\varepsilon$ and each travels distance at most $\alpha$.

Pairs with one speed on each side of $\alpha$ have mass at most $\varepsilon P_\alpha$. For a separation vector $z$ their two starting points lie on opposite sides of $\{s>\alpha\}$. The integral of the absolute difference between this set's indicator and its translate by $z$ is at most $|z|P_\alpha$. Average this inequality over the disk. If the mass is at least $m/4$, it follows that $\varepsilon\ge m/(4P_\alpha)\ge32\alpha$, and hence $\log(1/\varepsilon)\le C_\kappa(1+B)$. Otherwise a measure of pairs of mass at least $m/2$ remains for which both speeds stay between $\alpha$ and $\beta$ up to time one. The choices and the bound on $F$ give
$$
 \alpha^{-1}+\beta\le C_\kappa\exp\big(C_\kappa(1+B)\big). \tag{1}
$$

## 2. Closing the regular level curves

Use coarea again to take regular levels $a_1\in(\alpha/2,3\alpha/4)$ and $d_1\in(2\beta,3\beta)$ such that $\alpha P_{a_1}+\beta P_{d_1}\le CB$. The region between them is a compact surface with boundary after taking its closure. Its boundary consists of finitely many smooth circles. We slightly perturb them, and denote the resulting open region by $P$. It still contains $\{\alpha\le s\le\beta\}$. Put $v=\alpha/4$ and $V=4\beta$, so $v\le |w|\le V$ on $\overline P$. For each boundary circle $\gamma$ assign $c_\gamma=\alpha$ or $\beta$ according to its original level. The speed on $\gamma$ lies between fixed multiples of $c_\gamma$, and the boundary lengths satisfy
$$
 \sum_\gamma c_\gamma\,\operatorname{length}(\gamma)\le CB. \tag{2}
$$

We may choose the perturbation so that the restrictions of $H$ to these circles are Morse functions with distinct critical values. Indeed, moving a boundary point for a small variable time along $\nabla H/|\nabla H|^2$ changes its value of $H$ by precisely that time. Sufficiently small $C^1$ changes preserve embeddedness, disjointness, the speed bounds and (2). In a periodic boundary parameter, add small multiples of sine and cosine. Simultaneous vanishing of the first two derivatives prescribes both coefficients as a smooth function of one parameter, whose image has planar measure zero. Small bumps constant near the resulting critical points then separate their values.

Attach a disk along each circle. Parameterize its boundary by arclength $\xi$ in the direction $T=Jn$, with $n$ the outward normal from $P$. Write $f(\xi)=H(\gamma(\xi))$. Give the disk the height $r f(\xi)+(1-r)M$, with radius $0\le r\le1$, where $M>\max_{\overline P}H$ is distinct for each disk. In $P$ keep the height $H$. The projection of a disk point other than its center is its boundary point $\gamma(\xi)$. In $P$ use the identity projection. At height $h<M$, the part in the disk projects onto the intervals $f(\xi)<h$. Travel along them in increasing $\xi$ with speed $c_\gamma$, and in $P$ follow $w$. Since $f'=\nabla H\cdot Jn=-w\cdot n$, a trajectory exiting $P$ transversely enters the left end of such an interval. Every connected regular level is now a circle with a finite positive travel time. Travel time modulo its period parametrizes the motion. Write $Y_t(x)$ for the projected position of a particle starting at $x$ in $P$. On the selected trajectories it agrees with $Z_t(x)$ up to time one. The finitely many exceptional heights in $P$ have zero area since $\nabla H$ never vanishes there.

Here are the local facts needed at those heights. Between critical values the level circles form cylinders. On the part in $P$ this follows by the implicit function theorem and compactness, continuing the arcs and their transverse boundary intersections. Across each attachment the same construction works in a coordinate transverse to the boundary. At a critical point of $f$ the height has nonzero normal derivative on each side of the boundary. Take the signed height difference from the boundary value as a normal coordinate on each side. In a smooth tangential parameter the boundary value is $h_*\pm x^2$. If height increases across the boundary, or decreases across it, the level is locally regular. Otherwise the normal term is $\pm|y|$, topologically equivalent to $\pm z^2$. This gives either an extremum or an ordinary saddle. The center of each disk is a maximum, using $M-h$ as radial coordinate.

At an ordinary saddle the critical level contains two circles meeting there. On one side the two curves are separate. On the other a single curve follows both with the same orientations. This follows by attaching one band to the boundary of an oriented surface, which either joins two circles or splits one circle in two. No other critical point occurs at that height. The periods of both limiting circles are positive. Away from a small neighborhood of the saddle the arcs and their travel times converge smoothly on each side. Within a neighborhood of tangential width $\delta$, the arcs in $P$ are graphs of bounded slope, because the normal derivative is nonzero. In the attached disk they project onto boundary intervals. Their projected lengths and travel times are $O(\delta)$ for fixed $v>0$. Thus the limiting motion follows the same curve on both sides until the first encounter with the saddle and then follows either one circle or both. At a regular tangency only an arc of vanishing travel time is added or lost. At an extremum a circle shrinks to a point.

Collapsing each connected component of a level set to a point gives the **Reeb graph** of the height function. Its edges represent cylinders and are oriented by increasing height. A connected closed oriented surface of genus $g$ contributes $g$ independent cycles to this graph. To check this here, each extremum contributes a disk and each saddle a sphere with three disks removed. If there are $n_1$ extrema and $n_3$ saddles, the Euler characteristic of the surface is $n_1-n_3$, and that of the graph is $(n_1-n_3)/2$ by counting edge ends. The sum of the genera of the capped components is at most one. Indeed, curves representing the handle pairs can be chosen away from the attached disks, and their algebraic intersections are preserved in the original torus. The resulting homology classes are independent in a space of dimension two. The entire graph therefore has at most one independent cycle. [Izosimov, Khesin and Mousavi, *Coadjoint orbits of symplectic diffeomorphisms of surfaces and ideal hydrodynamics*, §3](https://numdam.org/articles/10.5802/aif.3066/)

## 3. Differentiation on regular levels

To measure positions throughout the torus use its usual embedding as a product of circles,
$$
 \Phi(x)=\frac{1}{2\pi}
 (\cos 2\pi x_1,\sin 2\pi x_1,\cos 2\pi x_2,\sin 2\pi x_2).
$$
The chord formula bounds the distance of the images between $2/\pi$ times the torus distance and the distance itself. Thus this map detects separation even for a curve winding around the torus.

Use two tangent vectors. The first, $E$, is the velocity along the level. The second, $N$, increases height at unit rate. In $P$ take $E=w$ and $N=\nabla H/|w|^2$. In a disk use the coordinates $(\xi,h)$ and take $E=c_\gamma\partial_\xi$, $N=\partial_h$. The derivative of the motion takes $E$ to $E$, and the initial $N$ to $N+\sigma E$ by conservation of height. At time zero $\sigma=0$. In $P$ the variational equation gives
$$
 \dot\sigma\, w=Dw\,N-DN\,w,\qquad |\dot\sigma|\le C|Dw|/v^2.
$$
The bound follows from $|N|=1/|w|$ and $|DN|\le C|Dw|/|w|^2$. In a disk $\dot\sigma=0$ since its two coordinate vectors commute.

At a transverse boundary crossing, use height and signed time measured from the crossing as coordinates. At signed time zero, differentiation in height along the boundary gives $T/f'$ on the $P$ side. Its coefficient of $E$ is $(T\cdot w)/(|w|^2 f')$, since $N$ is orthogonal to $w$. On the disk side the same derivative is $\partial_h+(1/f')\partial_\xi$, whose coefficient of $E$ is $1/(c_\gamma f')$. These coordinates pass continuously through the crossing. The corresponding change of $\sigma$ is therefore at most $C/(c_\gamma|f'|)$, by (2) and the speed comparison on the boundary. This includes an entry into a disk even when the trajectory ends there.

After projection and application of $\Phi$, $E$ has norm at most $V$. The projection of $N$ has norm at most $1/v$ in $P$ and vanishes in the disk. The coefficients of a unit starting vector in $P$ along $E,N$ are at most $1/v,V$, respectively. Consequently the spatial derivative of $\Phi\circ Y_t$ has norm at most $C(V/v+V^2|\sigma|)$ wherever the motion is smooth.

Let $u$ be travel time on a level circle. On every regular cylinder the measure $|dh\,du|$ is invariant under motion. In $P$ this is ordinary area by coarea, because $du=d\ell/|w|$ along a level. In a disk the measure is $|dh\,d\xi|/c_\gamma$. To bound the integral of the accumulated $|\dot\sigma|$ over starts in $P$, enlarge the starts to the full circle and use invariance. This gives at most $CtB/v^2$. For each boundary crossing point at a fixed height, the number of visits up to time $t$, integrated over a period of starting times, is exactly $t$. This holds for arbitrarily many circuits by unfolding the intervals of one period on the real line. Now integrate over height. The factor $|f'|$ in $|dh|=|f'|\,d\xi$ cancels the denominator in the estimate at each crossing. Writing $P_{\rm reg}$ for the regular heights in $P$, for $0<t\le1$ we obtain
$$
 \int_{P_{\rm reg}} |D(\Phi\circ Y_t)|
 \le C\left(V/v+V^2B/v^2+V^2\sum_\gamma
                  \operatorname{length}(\gamma)/c_\gamma\right). \tag{3}
$$
On a compact interval of regular heights all crossings are transverse, the periods are bounded below and there are finitely many types of arcs. For fixed $t$ a change of the arc containing the endpoint occurs where the starting time on the circle equals a crossing time minus $t$ modulo the period. The projected endpoints match there. Thus the derivative just estimated is also the local weak derivative on the regular levels.

## 4. The jump at a saddle

Choose a smooth nonnegative function $\eta$ with integral one supported in $(1-L,1)$, with $L=\min(1/2,R/[10\pi(1+\beta)])$. Rescaling a fixed function gives $K=\|\eta'\|_1\le C/L$. On $P_{\rm reg}$ put
$$
 U(x)=\int_0^1\eta(t)\Phi(Y_t x)\,dt.
$$
Extend $U$ by zero outside $P$ and disregard values on sets of area zero. Its derivative on regular levels satisfies (3) by integration. It remains to estimate its jump across the limiting circles.

At one saddle denote the periods of the two circles by $a,b>0$ in this paragraph. For a point on the first circle let $\tau$ be the time until its next visit to the saddle. Both one-sided limits agree up to that visit. From the saddle let $P_1(s)$ be the observed position following the first circle repeatedly, and $P_{21}(s)$ the observed position following the second and then the first repeatedly. These paths have periods $a$ and $a+b$, have Lipschitz constant at most $V$, and start at the same point. For $\tau\ge1$ their contribution to the jump is zero. Otherwise the jump is the norm of the integral of $P_1-P_{21}$ against $g(s)=\eta(\tau+s)$ for $s\ge0$.

If $b\ge1$, their distance during this integral is at most $2V$ by travel time. If $a\le b<1$, every position is at distance at most $Vb$ from the saddle along one of the circles. Otherwise $0<b<\min(a,1)$. Put $q=1+b/a$. Then
$$
 |P_1(s)-P_{21}(qs)|\le 2Vb,\qquad s\ge0 .
$$
It suffices to check one period of the first curve. If $qs<b$, both positions are within $Vb$ of the saddle. Otherwise the second path is on the first circle at time $qs-b$, differing from $s$ by at most $b$.

Changing variables on the second path replaces $g(s)$ by $qg(qs)$, with the same integral. The $L^1$ norm of the difference is at most $(q-1)(1+K)$. To check this, integrate the derivative of $u g(us)$ for $1\le u\le q$ and use $\|g\|_1\le1$ and $\int s|g'(s)|ds\le K$, since $g$ vanishes above one. Subtract the common starting position before integrating the difference of weights against $P_1$. The first circle has diameter at most $Va$, giving an error at most $Va(q-1)(1+K)$. The remaining integral is bounded by $2Vb$ by the rescaled path estimate. Thus the jump is at most $CV(1+K)\min(b,1)$ in all cases.

The part of the first circle lying in $P$ within travel time one of its next visit has total length at most $V\min(a,1)$. This follows by integrating speed, also when the portion in $P$ is disconnected. Interchanging the circles gives the estimate on the other one. The total jump integrated against arclength at this saddle is at most
$$
 CV^2(1+K)\min(a,1)\min(b,1). \tag{4}
$$

## 5. Summing over the saddles

On a regular level circle let $W$ be its integral of speed against arclength. In $P$ use actual speed and arclength. In each attached disk use $c_\gamma$ and the arclength projected onto $\gamma$, counting the arcs of that particular circle. Its period is at most $W/v^2$, since each speed is at least $v$. We bound the total variation of these weights along all open edges of the Reeb graph.

For the part in $P$, take the region swept out between two heights on an edge. Apply Stokes' theorem to $w\cdot dx$. The orientations on the upper and lower level arcs give the difference of their integrals of speed, since $w=J\nabla H$. The absolute difference is bounded by the integral of $|\operatorname{curl}w|$ over the region plus the integral of $|w|$ along its part of $\partial P$. Regions from disjoint open graph intervals have disjoint interiors. Their boundary portions on $\partial P$ overlap only at partition heights, which have boundary arclength zero by the Morse restriction. Taking arbitrary finite partitions and using (2) bounds the total variation from $P$ by $CB$.

For an attached disk, follow the radial segment at boundary parameter $\xi$ from its boundary height to the maximum. As height increases this traces a continuous, height-increasing path in the graph. At each height it contributes $c_\gamma d\xi$ to precisely one level circle. Once inside an open edge it can leave only at the upper endpoint. It can join in the interior only if its starting height is there. The total increase along all open edges due to such starts is at most $\sum c_\gamma\operatorname{length}(\gamma)$. The disk contributions are nondecreasing within each edge. Together these facts bound the sum of the edge variations by $CB$, including one-sided endpoint limits.

At a saddle the weight on the single joined circle is the sum of the limiting weights $W_1,W_2$ on its two separate circles, by convergence outside a shrinking neighborhood and vanishing arclength inside. At an extremum on the attached boundary the weight tends to zero. At a disk center the limiting weight is $c_\gamma\operatorname{length}(\gamma)$. The sum of the endpoint weights at extrema is thus at most $CB$.

Insert a vertex inside each edge. Assign the lower limiting weight to its lower half, and the upper limiting weight to its upper half. Their difference at the new vertex is supplied or absorbed there. At the extrema supply or absorb the limiting weights. At the saddles the weights are conserved. The total supply $S$ is at most $CB$. The weights decompose into increasing paths of total weight $S$. Indeed, add a source and a sink for the supplies and demands, follow positive edges from source to sink, subtract the smallest weight along that path, and repeat. There are finitely many edges. Each step exhausts at least one, and an increasing path cannot cycle.

At a split or a merge, $W_1W_2$ counts pairs of paths using the two distinct arms, with their weights. For a fixed pair of paths, each vertex counted is an endpoint of a connected component of their intersection. If there are $k\ge1$ such components, their union is connected and has $k-1$ independent cycles, by addition of Euler characteristics of the two paths and subtraction of that of their intersection. The union is a subgraph of a graph with at most one independent cycle, so $k\le2$. Thus a pair is counted at most four times. Summation gives $\sum W_1W_2\le4S^2\le CB^2$. Using the period bound in (4), all saddle jumps together contribute at most $CV^2(1+K)B^2/v^4$.

## 6. Total variation and the cost of mixing

We justify that the regular derivatives and the jumps account for the entire distributional derivative. Within $\overline P$ an exceptional level consists of finitely many regular arcs and circles apart from its finitely many boundary contacts, by the implicit function theorem, compactness and the local description in §2. At any regular part of such an arc both one-sided traces of $U$ are the time averages of the limiting paths described there. Indeed, the arcs and travel times converge smoothly away from a small neighborhood of the contact. Each surviving circle has positive limiting period, so the number of full circuits before time one stays bounded as the level approaches that particular saddle. The travel time in the shrinking neighborhood tends to zero. Bounded convergence now identifies the traces. They coincide at a regular tangency or on an unrelated circle. A shrinking extremum supplies no interior arc of discontinuity.

Integrate by parts on the two sides of each arc in local height coordinates. One may first cut at neighboring regular heights, pass to the arc using the traces and boundedness of $U$, and pass in the bulk integral using (3). The boundary term is at most the trace difference integrated over arclength. Extension by zero across $\partial P$ contributes at most $\|\Phi\|_\infty\operatorname{Per}(P)$, since $|U|\le\|\Phi\|_\infty$. Around the finitely many endpoints or tangencies remove disks of radius tending to zero. Boundedness of $U$ makes the boundary terms there tend to zero with their circumferences. This proves the asserted total variation bound without any additional singular part. By (2), (3) and (4) and the preceding sum,
$$
 \begin{split}
 |DU|(\mathbb T^2)\le C\bigg(&V/v+V^2B/v^2+
     V^2\sum_\gamma\operatorname{length}(\gamma)/c_\gamma\\
   &+\operatorname{Per}(P)+V^2(1+K)B^2/v^4\bigg)
 \le C_\kappa\exp\big(C_\kappa(1+B)\big).
 \end{split}
$$
The last inequality uses (1), (2), $v=\alpha/4$, $V=4\beta$ and $K\le C/L$. None of the counts of individual curves enters this estimate.

\newpage

For a retained particle the observed position in the averaging interval is within $\beta L$ of $\Phi(Z_1 x)$. The chord bound and the original separation therefore give $|U(p)-U(q)|\ge (2/\pi)R-2\beta L\ge R/\pi$ for each retained pair of regular heights. On the other hand, its pair measure is dominated by product area divided by disk area on pairs of separation less than $\varepsilon$. Averaging the translation inequality for functions of bounded variation gives
$$
 \frac{mR}{2\pi}\le
 \frac1{|B_\varepsilon|}\int_{|z|<\varepsilon}\!
           \int_{\mathbb T^2}|U(x+z)-U(x)|\,dx\,dz
 \le \varepsilon |DU|(\mathbb T^2).
$$
This also shows why the embedding and time average still measure the separation needed at the start of the proof. We have obtained $\log(1/\varepsilon)\le C_\kappa(1+B)$ for $\varepsilon\le R/4$.

Finally the cost has a positive lower bound throughout the scale range. At the small radii the original pairs require $m(R-\varepsilon)\le2F$, by the triangle inequality and integration of path lengths with both marginals bounded by area. At larger radii the disk centered at height $3/4$ lies in the originally white region and finally contains at least $m'=\kappa\pi(R/4)^2$ of blue area. The part of the white region within $m'/4$ of blue initially has area at most $m'/2$. Area preservation implies $F\ge (m'/2)(m'/4)$. In either case $F\le CB$. This absorbs the additive constant above and covers the remaining bounded logarithms. This concludes the argument for the stated claim.

The checks still needed from an independent reader concern the one-sided motion where a level curve touches the boundary, the derivative when a trajectory ends inside an attached disk, and the sum of the jumps over all saddles. The earlier argument for steady velocities of arbitrary mean fails because subtracting a constant velocity can change the time-one map. [Earlier mathematical audit](https://github.com/nitromannitol/Bressan-Mixing/blob/5386a2444fde0c88ea7f3fe10a82d7ac3617c3ba/astra/boundary-detour-audit.md) · [First complete draft for zero mean](https://github.com/nitromannitol/Bressan-Mixing/blob/70a38e0f0a035334cc883b223755fd5e6c1a6073/advisor/steady-hamiltonian-mixing.md)

# The cost of mixing by turns and shears in two directions

Give $\mathbb T^2=\mathbb R^2/\mathbb Z^2$ its flat Euclidean distance $d$ and Lebesgue measure of mass one. Put $A_1=\mathbb T\times[0,1/2)$. A turn rotates an open axis-parallel rectangle by $\pi$ about its center, or a square by $\pm\pi/2$, and fixes its complement. The side lengths are at most one, and the cost is the square of the longer side. A vertical shear sends $(x,y)$ to $(x,y+g(x))$, and a horizontal shear sends it to $(x+g(y),y)$. Its cost is the total variation of the real periodic profile $g$ on the circle, including the jump across the period boundary. All words below are finite. Write $\rho$ for the sum of turn costs, $\sigma$ for the sum of shear costs, and $A=\rho+\sigma$. Each operation preserves area, by rigid motion on the rectangle or translation on each fiber (Fubini’s theorem). Its inverse is an operation of the same cost.

**Theorem.** Suppose $0<\kappa<1/2$, $0<\varepsilon\le e^{-16}$, and $L=\log(1/\varepsilon)$, with natural logarithms. Let $E$ be measurable and $\kappa$-mixed at scale $\varepsilon$, meaning that $\kappa|B|\le|B\cap E|\le(1-\kappa)|B|$ for every disk $B$ of that radius. If a word $\Phi$ of turns and BV shears in the two directions satisfies $|\Phi(A_1)\mathbin{\triangle}E|\le\kappa/8$, then
$$
                  A\ \ge\ \frac{\kappa}{6400}\,\frac{L}{\log L}.
\tag{1}
$$

The bound has the sharp order for each fixed $\kappa$. Bou-Rabee and Cooperman construct stripes of period $h=B^{-J}$ at cost at most $2B+15J+3$. Their disk discrepancy, divided by disk area, is at most $h/(2\pi\varepsilon)$. Taking $B=J=n$, the least multiple of four at least eight with $n^{1-n}\le\varepsilon$, gives cost at most $17n+3$ and discrepancy at most $1/(2\pi n)$. For $n>8$, minimality gives $(n-5)\log(n-4)<L\le(n-1)\log n$, so $n=O(L/\log L)$. Their lower bound with vertical shears is Theorem 1 of *Mixing by turns and shears*. Proposition 2 and the paragraph following it give the cost and disk discrepancy above. The construction of the word is in their *A counterexample to Bressan's mixing conjecture*, §§2–3.

Between turns that hit either endpoint of a pair, track the two coordinate differences. As long as one stays within twice the starting distance, a one-dimensional average of shear variation bounds the increase of the other. The main estimate controls the number of intervals on which *both* escape this bound. We first prove an area estimate for this event along a word of shears. We count the intervals using one deterministic dyadic partition at each level. The integrated count is linear in cost, so Jensen’s inequality turns the sum over $O(L)$ spatial radii into a factor of order $\log L$. We adapt the crossing graphs from *Missed columns of rows under half-plane shifts*, §§2–4, and the stopping rule for two shear directions from *From the shear estimate to the general mixing problem*, §§2 and 5.

## 1. Two increments of monotone functions

We use the one-sided maximal inequality on $\mathbb R$. For $f\ge0$ in $L^1$, the set where a forward interval average has supremum at least $\lambda>0$ has length at most $\|f\|_1/\lambda$, and likewise for backward averages. Lemma 1 of Grafakos and Montgomery-Smith gives the one-sided bounds at strict levels. Their identity (4) expresses the uncentered maximal function as the maximum of the two one-sided functions, so the union of their strict level sets has length at most $2\|f\|_1/\lambda$. Taking thresholds increasing to $\lambda$ gives the non-strict bounds. Write $M_u^+,M_v^+$ for the forward operators on lines, and $M_u,M_v$ for the uncentered ones. We use the inequalities on slices and integrate in the other variable. [*Best constants for uncentred maximal functions*, Lemma 1 and identity (4)](https://stephenmontgomerysmith.github.io/preprints/uncentered.pdf).

**Lemma 1.** Let $a,b$ be bounded Lipschitz functions of $(u,v)\in\mathbb R^2$, with $a_u,a_v,b_v\ge0$ and $b_u\le0$ almost everywhere. Assume finiteness of the three integrals over the plane
$$
 T=\int a_v,\qquad S=\int(-b_u),\qquad J=\int(a_u b_v-a_v b_u).
$$
For $k>0$, the set of points admitting $\ell,h>0$ with
$$
 h\le k[a(u+\ell,v)-a(u,v)],\qquad
 \ell\le k[b(u,v+h)-b(u,v)]
\tag{2}
$$
has area at most $2k(T+2kJ)+4kS$. One may choose a forward or a backward interval in either coordinate, taking the nonnegative increment on that interval. The same bound holds with $T,S$ interchanged if exactly one interval is backward.

*Proof.* Witness sets in (2) are Borel. Restrict the base point to a closed bounded box and the two lengths to $[1/n,n]$, project the resulting compact set, and exhaust. The derivative signs give the corresponding monotonicities on every line by absolute continuity on almost every line and continuity.

Set $K=2k$. Make the change of coordinates $w=u-Kb(u,v)$, keeping $v$ fixed, and write $u=U(w,v)$. Each horizontal map increases by at least the increase of $u$ and is onto since $b$ is bounded. The change is bi-Lipschitz, since differences in $v$ change $Kb$ by at most $K\operatorname{Lip}(b)|\Delta v|$, and inversion on a horizontal line is 1-Lipschitz. Increasing $v$ at fixed $u$ decreases $u-Kb(u,v)$ weakly. Hence $U(w,v)$ and $f_w(v)=a(U(w,v),v)$ are nondecreasing in $v$ at fixed $w$. The identity $U-Kb(U,v)=w$ gives $U_v=Kb_v/(1-Kb_u)$ with the derivatives of $b$ evaluated at $(U,v)$. Changing variables gives
$$
 \int f'_w(v)\,dw\,dv=\int[a_v(1-Kb_u)+K a_u b_v]\,du\,dv=T+KJ .
\tag{3}
$$
The Jacobian from $(u,v)$ to $(w,v)$ is $1-Kb_u\ge1$. Here and below we use the area and change-of-variables formulas for Lipschitz maps, Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §3.3, Theorems 3.8 and 3.9. Bi-Lipschitz changes preserve null sets in both directions, so the a.e. chain rule in (3) applies.

If $U(w,v+2h)\ge u+\ell$, then $f_w(v+2h)-f_w(v)\ge h/k$. The forward maximal estimate applied to $f'_w$ bounds the area of all such base points in $(w,v)$ by $2k(T+KJ)$. Their original area is at most this large.

If $U(w,v+2h)<u+\ell$, take any $s\in[v+h,v+2h]$. Monotonicity and the equation for $U$ give
$$
 b(U(w,s),s)-b(u,v)=(U(w,s)-u)/K<\ell/K,\qquad
 b(u,s)-b(u,v)\ge\ell/k .
$$
Since $U(w,s)<u+\ell$ and $b$ decreases in its first coordinate, $b(u,s)-b(u+\ell,s)\ge\ell/(2k)$. Thus along this entire interval, up to slice null sets, $(u,s)$ belongs to $Y=\{M_u^+(-b_u)\ge1/(2k)\}$. Averages on $[v,v+2h]$ now give $M_v^+\mathbf1_Y(u,v)\ge1/2$. These two maximal estimates charge area at most $2|Y|\le4kS$. Slice averages of derivatives may throughout be defined by differences of the Lipschitz primitives on the slice, which also makes the tests jointly measurable.

For orientations $\alpha,\beta\in\{-1,1\}$, reflect the coordinates to $(\alpha u,\beta v)$, multiplying $a$ by $\alpha$ and $b$ by $\beta$. The primary derivatives stay nonnegative and the increments become forward increments. If $\alpha\beta=-1$, exchange the coordinates and the two functions. This restores all the derivative signs, exchanges $T,S$ and exchanges $\ell,h$. The integral $J$ is invariant under these operations. This proves the lemma. $\square$

## 2. Variation seen along a trajectory of shears

For a periodic step profile take its right-continuous representative, with finitely many jumps in one period. Its variation measure on the line has an atom of the absolute jump size at each lifted cut, including all periodic copies. For a shear word and a starting point $z$, record the transverse coordinate of its lifted trajectory immediately before each shear. Write $V_z(d)$ for the sum, over vertical shears, of their variation measures on the closed radius-$d$ intervals about the recorded first coordinates. Define $H_z(e)$ from the horizontal shears and recorded second coordinates. These quantities are independent of the starting lift. Write $V,H$ for the respective sums of variations **per period**.

**Lemma 2.** Fix a finite word of vertical and horizontal shears with periodic step profiles. For $c>0$, let $E_c$ consist of starting points for which some $d,e>0$ satisfy
$$
                        e\le cV_z(d),\qquad d\le cH_z(e).
\tag{4}
$$
Then, with $k=6c$,
$$
 |E_c|\le (37+48k+16k^2)VH,\qquad |E_2|\le 2917 VH.
\tag{5}
$$

*Proof on the plane.* First take a finite chronological list of signed half-plane shifts. At a vertical cut $x=p_i$ translate the right half-plane by $\delta_i s_i$ vertically. At a horizontal cut $y=q_j$ translate the upper half-plane by $\gamma_j t_j$ horizontally. Boundaries belong to the moving side, $s_i,t_j>0$, and $\delta_i,\gamma_j\in\{-1,1\}$. Indices denote times. Set $V=\sum_i s_i,\ H=\sum_j t_j$. The band masses now count the cuts within the given radii with weights $s_i,t_j$. If $VH=0$, (4) is impossible.

Let the bit $a_i$ or $b_j$ indicate a proposed shift at the corresponding cut. Put $a=\sum_i s_i a_i,\ b=\sum_j t_j b_j$. Parametrize the proposed **initial** point by
$$
 P(u,v)=(u+b,v-a).
$$
If the proposed decisions are followed, the coordinates tested immediately before the cuts are
$$
 x_i=u+\sum_j C_{ij} b_j,\qquad y_j=v-\sum_i D_{ji} a_i,
\quad
 C_{ij}=t_j(1+\gamma_j\mathbf1_{j<i}),\qquad
 D_{ji}=s_i(1-\delta_i\mathbf1_{i<j}).
\tag{6}
$$
This adds the earlier signed displacements to $P$. In particular $0\le C_{ij}\le2t_j,\ 0\le D_{ji}\le2s_i$. If all proposed bits agree with their tests in (6), induction in time gives the actual trajectory from $P$.

Fix $\eta>0$. Let $R$ increase affinely from 0 to 1 on $[-\eta,\eta]$, extended constantly on either side. Construct bounded nonincreasing graphs $F_i(v)$ and nondecreasing graphs $G_j(u)$ with crossings $(U_{ij},W_{ij})$ satisfying
$$
 \begin{aligned}
 &F_i(v)=p_i-\sum_j C_{ij}R(v-W_{ij}),\qquad
 G_j(u)=q_j+\sum_i D_{ji}R(u-U_{ij}),\\
 &U_{ij}=F_i(W_{ij}),\qquad W_{ij}=G_j(U_{ij}).
 \end{aligned}
\tag{7}
$$
Indeed, take tentative centers in the product of intervals
$[p_i-\sum_j C_{ij},p_i]$ and $[q_j,q_j+\sum_i D_{ji}]$ for each pair. Construct the graphs from the first line and return their crossings as new centers. The function $v-G_j(F_i(v))$ increases by at least the increase in $v$ and has limits $\pm\infty$, hence each crossing exists and is unique. It lies in the indicated box. The graphs vary uniformly continuously with the tentative centers for fixed $\eta$. Every subsequential limit of returned centers for converging data solves the limiting crossing equations, which proves continuity. Brouwer's fixed point theorem gives (7). We use the box form, with singleton factors omitted. [Brouwer, *Über Abbildung von Mannigfaltigkeiten*, §3, Satz 4, p. 115](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/brouwer2.pdf).

Now set
$$
 a_i(u,v)=R(u-F_i(v)),\qquad b_j(u,v)=R(v-G_j(u)),\qquad
 a=\sum_i s_i a_i,\quad b=\sum_j t_j b_j .
$$
These bounded Lipschitz functions have the signs of Lemma 1. Its three integrals satisfy
$$
 T=\sum_{ij}s_i C_{ij}\le2VH,\qquad
 S=\sum_{ij}t_j D_{ji}\le2VH,\qquad J=VH.
\tag{8}
$$
For $T$, integrate $R'(u-F_i(v))$ first in $u$, then integrate $-F_i'(v)$ in $v$. For $S$ integrate first in $v$, then integrate $G'_j(u)$ in $u$. For $J$, the map $(u,v)\mapsto (u-F_i(v),v-G_j(u))$ is a Lipschitz bijection. Given output $(\xi,\zeta)$, solve $v-G_j(\xi+F_i(v))=\zeta$ by strict increase and the limits at infinity. Its Jacobian determinant is $1-F_i'G_j'\ge1$ a.e. Changing variables shows that the integral of $(a_i)_u(b_j)_v-(a_i)_v(b_j)_u$ is $\int R'(\xi)R'(\zeta)\,d\xi\,d\zeta=1$. Summing with weights $s_it_j$ gives the identity.

Discard the set $D_0=\{M_u(-b_u)\ge1/4\}\cup\{M_v a_v\ge1/4\}$, of area at most $8(S+T)\le32VH$. Also discard the strips
$$
 |u-F_i(v)|\le\eta,\quad |v-G_j(u)|\le\eta,\quad
 |v-W_{ij}|\le\eta,\quad |u-U_{ij}|\le\eta .
\tag{9}
$$
Their total area on any fixed bounded box tends to zero with $\eta$, by sections of width $2\eta$. Outside these strips the decisions are binary. The difference $v-G_j(F_i(v))$ has the sign of $v-W_{ij}$ and at least its absolute value. Thus $b_j(F_i(v),v)=R(v-W_{ij})$ there. The same argument for $u-F_i(G_j(u))$ gives $a_i(u,G_j(u))=R(u-U_{ij})$. Equation (7) now identifies the tested coordinate on each graph with its cut.

In detail, $x_i-p_i-(u-F_i(v))$ equals $\sum_j C_{ij}[b_j(u,v)-b_j(F_i(v),v)]$. Its modulus is at most $2|b(u,v)-b(F_i(v),v)|$, by monotonicity of all summands. Outside $D_0$ this is at most $|u-F_i(v)|/2$, using the interval with those two endpoints. The vertical calculation bounds the error in $y_j-q_j-(v-G_j(u))$ by $|v-G_j(u)|/2$ using $D_{ji}\le2s_i$. Thus all signs agree with the proposed decisions and
$$
 |u-F_i(v)|\le2|x_i-p_i|,\qquad |v-G_j(u)|\le2|y_j-q_j|.
\tag{10}
$$
Consequently (10) holds along the genuine word from $P(u,v)$, simultaneously at every cut.

The continuous map $P=(u+b,v-a)$ is onto. For target $(p,q)$, apply Brouwer to $(u,v)\mapsto(p-b,q+a)$ on $[p-H,p]\times[q,q+V]$. All preimages lie in this box. The determinant of $DP$ is $1+b_u-a_v+(a_u b_v-a_v b_u)$. Since $a_u,a_v,b_v,-b_u\ge0$, the last term is nonnegative and
$$
 |\det DP|\le 1+(-b_u)+a_v+(a_u b_v-a_v b_u).
$$
The area formula and (8) give, for any measurable parameter set $D$,
$$
                         |P(D)|\le |D|+S+T+J\le |D|+5VH.
\tag{11}
$$

For the moment restrict both radii in (4) to $[s_0,R_0]$, $0<s_0<R_0<\infty$, and take $\eta<s_0$. At a parameter point outside the discarded sets, a vertical cut counted by $V_z(d)$ has $|u-F_i(v)|\le2d$. The whole transition of its ramp lies between $u-3d$ and $u+3d$. The corresponding horizontal statement uses $v-3e,v+3e$. Hence
$$
 V_z(d)\le a(u+3d,v)-a(u-3d,v),\qquad
 H_z(e)\le b(u,v+3e)-b(u,v-3e).
$$
Choose the half of each increment carrying at least half the mass. Equation (4) gives (2) in the chosen orientations with $\ell=3d,\ h=3e,\ k=6c$. Each of the four sets in Lemma 1 has area at most $(12k+4k^2)VH$ by (8). In a bounded target box every witness therefore belongs to the image of the union of these four sets, $D_0$, and the strips (9), restricted to a fixed bounded preimage box. Apply (11) **once** to that union. Sending $\eta$ to zero gives $(37+48k+16k^2)VH$. Exhaust the target plane. The bounds are uniform in the radii restrictions.

*Passage to periodic profiles.* For starts in $[0,n)^2$, truncate each periodic profile to zero outside $[-m,n+m)$ on its transverse line, with $m$ an integer larger than $2+R_0+\sum\|g\|_\infty$ over the word. Each truncated profile factors into half-plane shifts with displacements its successive signed jumps, since its tested coordinate is fixed during factorization. At the times of the original shear evaluations the two lifted trajectories coincide by induction. The displacement in either coordinate at those times is at most $\sum\|g\|_\infty$ from its initial value. All jumps in the tested bands agree with the periodic ones, including during factorization because the tested coordinate remains fixed. A boundary jump from truncation has size at most the profile sup norm at each end. Thus the planar costs are at most $(n+2m)V+2\sum_{\rm vert}\|g\|_\infty$ and $(n+2m)H+2\sum_{\rm horiz}\|g\|_\infty$. The restricted periodic witness set has $n^2$ times its unit area in the starting box. Divide the plane estimate by $n^2$, send integer $n$ to infinity, then exhaust $0<d,e<\infty$.

For measurability, on bounded radii each band sum is a sum from a finite list of possible weights, with bounded multiplicities even for the periodic copies. At fixed radius the sums are Borel functions of the start. A witness in $[s_0,R_0]^2$ can first have $d$ enlarged to $\min(R_0,cH_z(e))$, then $e$ enlarged to $\min(R_0,cV_z(d))$ using the new $d$. Monotonicity preserves (4), and the new lengths belong to finite lists. This describes the restricted witness set by finitely many Borel tests. Finally $37+48\cdot12+16\cdot12^2=2917$. $\square$

## 3. Stretch of pairs under turns and shears

Write $d_\varepsilon=\max(\varepsilon,d)$ and $\log^+ t=\max(0,\log t)$. Let $\mu$ be a finite positive Borel measure on pairs with both marginals dominated by area. Its mass $m$ is at most one. In particular its pushforward by applying any fixed area-preserving map to both endpoints has the same marginal bounds.

**Proposition 3.** For $0<\varepsilon<1$, every word in the theorem satisfies
$$
 \int \log^+\frac{d_\varepsilon(\Phi z,\Phi z')}{d_\varepsilon(z,z')}\,d\mu(z,z')
       \ \le\ 10\rho+(m+220 A)\log(5+2L).
\tag{12}
$$
In particular the left side is at most $400(1+A)(1+\log(1+L))$, since $m\le1$ and $5+2L\le5(1+L)$.

*The turn contribution.* For a turn of $Z$ with longer side $s$, call the pair hit if either endpoint lies in $Z$ just before the turn. Its mass of hit pairs is at most $2|Z|\le2s^2$. When both endpoints lie in $Z$ their distance is preserved, since the rotation on $Z$ extends to a torus isometry (its linear part preserves $\mathbb Z^2$). When both are outside, both are fixed. With exactly one endpoint inside, let $t$ be its Euclidean distance to the boundary of its lifted rectangle. Every lift of the other endpoint lies outside that rectangle, so the original distance is at least $t$. The moved endpoint travels by at most $\sqrt2s$. By the triangle inequality $d_\varepsilon$ increases by at most this amount, so the positive log ratio is bounded by $\log(1+\sqrt2s/t)$.

If the shorter side is $s'$, the area with boundary distance exceeding $t$ is $(s-2t)(s'-2t)$ for $0<t<s'/2$. Thus the distance has area density at most $4s$, supported on $[0,s/2]$. For $0<t\le s/2$, $t+\sqrt2s\le2s$, so $\log(1+\sqrt2s/t)\le\log(2s/t)$. The integral of the logarithmic majorant over $Z$ is therefore at most
$$
 4s\int_0^{s/2}\log(2s/t)\,dt=2s^2(1+\log4)<5s^2 .
$$
Allowing either endpoint and using its marginal proves that the summed positive log ratios at turns have integral at most $10\rho$. The integrated number of hits is at most $2\rho$.

*The times at which both coordinates reach twice the starting distance.* Work first with periodic step profiles. Give the $N$ operations consecutive time slots in $[0,1]$. The empty word satisfies (12) directly. If $\sigma>0$, give slot $i$ length $1/(2N)+\sigma_i/(2\sigma)$, where $\sigma_i$ is its shear cost, zero for a turn. If $\sigma=0$, use equal slots. Interpolate each shear linearly in its displacement on its slot, and execute each turn instantaneously at the middle of its slot. Let $X_t$ be the resulting trajectory map, taken just after a turn at its jump time. Write $S_{t,s}$ for the map from time $s$ to time $t$ with **all** turns deleted, using inverses for $t<s$. Each of these maps preserves area, including maps to interior times of shear slots. For every interval $I$, write $V(I),H(I)$ for the integrated vertical and horizontal shear costs. By the choice of lengths,
$$
                            V(I)+H(I)\le2\sigma |I|.
\tag{13}
$$
At a time $\tau$ of a vertical shear slot let $\nu^v_\tau$ be its lifted variation measure divided by the slot length, and set it to zero elsewhere. Define $\nu^h_\tau$ analogously. Along a reference trajectory on $I=[a,b]$ starting from $p$, the expression
$$
 V^I_p(d)=\int_I \nu^v_\tau\big([x_\tau-d,x_\tau+d]\big)\,d\tau,
 \qquad x_\tau=(S_{\tau,a}p)^1
\tag{14}
$$
uses any consistent lift. There is a corresponding $H^I_p(e)$ in the second coordinate. Each transverse coordinate is constant on its own shear slot. Consequently (14) is exactly the band sum of Lemma 2 for the word of full and partial shears on $I$, with each partial displacement scaled by the fraction of the slot. Idle times contribute zero.

For a pair split $[0,1]$ at its hit times. On each intervening segment use the post-hit starting and pre-hit ending positions. Both endpoints follow the shear motion $S$ from their positions at the segment start, even when other points are turned. At the start $s$ of a portion of this segment put $r=d_\varepsilon(X_s z,X_s z')$, with the corresponding one-sided convention. If $r\ge1/4$, finish the segment with one portion. Its distance ratio is at most 4 since $d_\varepsilon\le1$. If $r<1/4$, take lifts giving a shortest initial difference and follow them continuously until the first time $t$ that both $|\Delta x|$ and $|\Delta y|$ have each reached $2r$, possibly at different times. If this occurs by the end of the segment, call $[s,t]$ a completed interval and restart there if time remains. Otherwise finish at the segment end. On each portion begun at $r<1/4$, one coordinate difference stays within $2r$ throughout. On a completed interval choose a coordinate whose first hit occurs at $t$. At that time its absolute value is $2r<1/2$, so its circle distance is $2r$ even if the other coordinate has wound around the torus. Thus the ending $d_\varepsilon$ is at least $2r$. Every completion takes positive time, and doubling bounds their number on each segment by $1+\log_2(1/\varepsilon)$.

These rules are measurable in the initial pair. At fixed slot boundaries the maps and the hit tests are Borel. Choose shortest coordinate representatives with a fixed tie convention. On a segment the lifted differences are piecewise affine in time with Borel coefficients. A first hitting time of either level $\pm2r$ can be found on each remaining affine piece by solving a linear equation and testing the endpoints, with constant pieces tested directly. The time both coordinates have hit is the larger of their individual first hitting times. Taking finite minima and restarting preserves measurability, with the number of restarts bounded in terms of $N,\varepsilon$ by the doubling just proved.

For a completed interval let $d_*=\max_{[s,t]}|\Delta x|$, $e_*=\max_{[s,t]}|\Delta y|$. Both are at least $2r$. The vertical velocity difference on a shear slot is bounded by the variation measure of the closed interval between the two lifted first coordinates per unit time. This follows by summing the signed jumps between those coordinates, and holds also at cuts with the right-continuous convention. Integration gives $e_*\le r+\int_s^t \nu^v_\tau([x_\tau-d_*,x_\tau+d_*])\,d\tau$, where $x_\tau$ is the actual first endpoint's lifted first coordinate. Likewise $d_*$ is at most $r$ plus the horizontal band mass of radius $e_*$. Each maximum is therefore at most twice its corresponding band mass.

Assign $[s,t]$ to the finest closed dyadic interval $I=[a,b]\subset[0,1]$ containing it. Its midpoint $q$ lies **strictly** between $s$ and $t$, since otherwise one child would contain the interval. For each pair at most one completed interval can be assigned to a given $I$, by disjointness of interiors. For this fixed cell use the reference label
$$
                               p=S_{a,q}X_q z .
$$
On $[s,t]$ the reference trajectory from $p$ agrees with the actual first endpoint, using the specified endpoint limits. If $q$ is a turn time, a pair charged to this cell misses that turn. Integer changes of lift leave (14) unchanged. By positivity of the measures, the whole-cell bands of $p$ dominate the bands just used on $[s,t]$. Hence $p$ satisfies (4) with $c=2,\ d=d_*,\ e=e_*$. The map $z\mapsto S_{a,q}X_q z$ preserves area and is fixed for the cell. The first marginal bound and (5) bound its assigned mass by $\min(1,2917 V(I)H(I))$. This uses an area estimate at a deterministic time to count intervals whose endpoints depend on the pair.

For all level-$j$ cells together, (13) and $4V(I)H(I)\le(V(I)+H(I))^2$ bound this mass by $\min(2^j,3000\sigma^2 2^{-j})$. With $b_0=\sqrt{3000}\,\sigma$, summing these minima gives at most $4b_0$. Indeed for $b_0<1$ the sum is at most $2b_0^2$. For $b_0\ge1$, sum $2^j$ through $\lfloor\log_2 b_0\rfloor$ and $b_0^2 2^{-j}$ thereafter, each sum at most $2b_0$. Summing over the levels counts every completion once, so their integrated number is at most $220\sigma$. The integrated number $n$ of all portions satisfies
$$
                           n\le m+2\rho+220\sigma .
\tag{15}
$$
Each segment contributes at most one portion in addition to its completions, and the number of segments for a pair is at most one plus its number of hits.

*Stretch on the portions.* Put $D=1+\lfloor\log_2(1/\varepsilon)\rfloor$. For a lifted periodic positive measure $\nu$ use the sum of its $D$ centered averages
$$
 Q_\varepsilon\nu(x)=\sum_{j=0}^{D-1}
       \frac{\nu([x-2^{-j},x+2^{-j}])}{2\cdot2^{-j}} .
$$
Its integral over a unit period is $D$ times the mass per period, by Fubini, also when an interval includes more than one periodic copy. Write $Z(\tau,p)=Q_\varepsilon\nu^v_\tau(p^1)+Q_\varepsilon\nu^h_\tau(p^2)$.

For a portion $J_0$ starting at $r<1/4$, suppose the first difference is confined to $[-2r,2r]$. At the end the second has modulus at most $r$ plus the vertical band mass of radius $2r$ along the first endpoint. For a confined second difference use the horizontal band. Choose the smallest dyadic radius at least $2r$, lying in $[2r,4r)$ and among the radii in $Q_\varepsilon$. The band mass is at most $8r\int_{J_0}Z(\tau,X_\tau z)\,d\tau$. The Euclidean torus distance is at most the sum of the lifted coordinate moduli. Consequently the end-to-start truncated ratio is at most $3+8\int_{J_0}Z(\tau,X_\tau z)\,d\tau$. The bound with 4 in place of 3 covers all portions, including $r\ge1/4$.

Summing these integrals over portions uses each time at most once per pair up to endpoints. The first marginal bound at each deterministic time and the integral of $Q_\varepsilon$ give
$$
 \int \sum_{J_0}\int_{J_0}Z(\tau,X_\tau z)\,d\tau\,d\mu\le D\sigma .
$$
Positive log ratios at the turns plus the positive majorants on the portions bound the positive part of the telescoping sum. Apply Jensen's inequality to the logarithm on the measure counting portions against $\mu$, normalized by its mass $n$. Their total integrated contribution is at most $n\log(4+8D\sigma/n)$, with zero contribution at $n=0$. For $b\ge0$, $x\log(4+b/x)$ increases on $x>0$, as its derivative is at least $\log4-1>0$. Replace $n$ by $m+2\rho+220\sigma$ using (15). This quantity is at least $220\sigma$ and at most $m+220 A$. Since $4+D\le5+2L$, adding the turn bound proves (12) for step profiles. The integrations and Jensen inequality used here are, for example, Rudin, *Real and Complex Analysis*, 3rd ed., Theorems 8.8 and 3.3.

*BV profiles.* For a pointwise BV profile $g$, let $g_n$ take the value $g(j/n)$ on $[j/n,(j+1)/n)$, periodically. Its circular jump variation is at most $\operatorname{Var}(g)$ by the cyclic partition definition. At every continuity point $x$ of $g$, $g_n(x_n)\to g(x)$ whenever $x_n\to x$ on the circle. A one-dimensional BV function has at most countably many discontinuities (Folland, *Real Analysis*, 2nd ed., §3.5, Theorem 3.27). Under the distributional convention for BV one can take the right-continuous representative with this variation (Ambrosio, Fusco and Pallara, *Functions of Bounded Variation and Free Discontinuity Problems*, §3.2, Theorems 3.27–3.28). The choice on a null set is immaterial by the marginal bounds and area preservation.

Replace every shear by its sampled version and keep every turn. For almost every starting point the original trajectory at each of the finitely many tests avoids the discontinuity lines of the active shear or the boundary of the active turn. This is because every prefix preserves area. Induction at these starting points gives convergence of the sampled word to $\Phi$, using the preceding moving-input convergence for shears and continuity at the tested point for turns. The two marginals give joint convergence for $\mu$-almost every pair. The integrand in (12) is continuous in the final positions and bounded by $L$. Dominated convergence (Rudin, Theorem 1.34) and the cost bound on every sampled word prove (12) for all the stated profiles. $\square$

## 4. Mixing forces stretch under the inverse

Let $K=\mathbb T\times[1/8,3/8]$, of area $1/4$, and $F=\Phi(A_1)$. For $\varepsilon<1/8$ put on pairs the measure
$$
 d\mu(z,z')=\frac{\mathbf1_{\Phi(K)}(z)\,\mathbf1_{F^c}(z')\,
                         \mathbf1_{\{d(z,z')<\varepsilon\}}}{\pi\varepsilon^2}
                        \,dz\,dz'.
$$
Both marginals are dominated by area, since all the disks have area $\pi\varepsilon^2$. With $E^c$ in place of $F^c$ the mass is at least $\kappa|\Phi(K)|=\kappa/4$, by mixing at every center in $\Phi(K)$. Removing points with $z'\in F\setminus E$ loses at most $|F\setminus E|\le\kappa/8$ by the second marginal bound. Thus $m\ge\kappa/8$.

These pairs start at truncated distance $\varepsilon$. Under $\Phi^{-1}$ their first endpoint lies in $K$ and their second outside $A_1$, at distance at least $1/8$. Apply (12) to the inverse word, which has the same costs. This yields
$$
        m\,[L-\log8-\log(5+2L)]\ \le\ [10+220\log(5+2L)]A .
\tag{16}
$$
For $L\ge16$, $\log(8(5+2L))\le L/2$ by checking the value and derivatives at and above 16. Also $5+2L\le L^{3/2}$ there, so $10+220\log(5+2L)\le400\log L$. Equation (1) follows from $m\ge\kappa/8$. $\square$

## Exact examples

The following Python 3 scripts use integer and rational arithmetic. Run them from the directory containing this proof.

- Lemmas 1 and 2 are checked on all four orientations and both alternatives in Lemma 1, eight polygonal decompositions of the crossing graphs, a system of four coupled crossings, and the full witness areas of 364 planar words. A periodic example tests the seam, repeated copies and truncation. Its normalized $E_2$ area is $129/512$. [python3 scripts/check_shear_bands.py](scripts/check_shear_bands.py)
- Proposition 3 is checked on positive-area couplings with exact continuous trajectories. The examples include a completed interval whose dyadic midpoint is a missed turn, two completions between hit turns, and winding during a portion. The checks cover the cell bands, centered averages, integrated count and stretch bounds, the turn estimate, and BV sampling at moving inputs. [python3 scripts/check_pair_stretch.py](scripts/check_pair_stretch.py)
- The arguments of the paper [*Mixing by turns and shears in two directions*](../../../proofs/turns-and-shears-two-directions.pdf) that differ from this proof are checked exactly: the greedy construction of the crossing graphs with a one-sided ramp, the decisions and margins (10) with the band bounds, the surjectivity of $P$ by the intermediate value argument, and the subdivision of a word into $M$ steps with the stopping rule on step indices, the bound $4+8q$ for every portion, the middle index of the smallest dyadic block inside every complete portion and the test (4) at its reference point. [python3 scripts/check_paper.py](scripts/check_paper.py)
- The sweeping word and its factorization are checked using the individual rectangle half turns and square quarter turns. At $B=8,J=2$ the permutation on all $512^2$ cell interiors gives $W^{-1}(A_1)=A_{1/64}$ at cost $709/16$. The finite disk coupling has mass $409/3172$ at $\kappa=1/4$, including a check of the loss from an area error. A separate word with both shear directions at $\varepsilon=2^{-32}$ checks (1) using its exact periodic pattern and the disk chord bound. [python3 scripts/check_sweep.py](scripts/check_sweep.py)

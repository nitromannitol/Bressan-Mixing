# Four half turns mix the torus at bounded cost

Let $m_\kappa(\varepsilon)$ be the infimum of the costs in the brief. The rotation regions may depend on $\varepsilon$. Diameter means Euclidean diameter in the chosen lift. Write $A=\{0\le y<1/2\}$ and $L=\log(1/\varepsilon)$.

**Theorem 1.** For $0<\kappa<1/2$ and $0<\varepsilon<1/4$,

$$
\kappa(1-4\varepsilon)\ \le\ m_\kappa(\varepsilon)\ \le\ 2 .
$$

The upper bound uses four half turns and no shears. The four regions can even be translates of one smooth star-shaped domain. In particular the optimal order as $\varepsilon\downarrow0$ is $\Theta_\kappa(1)$ for every choice of allowed shear directions, including the empty set.

## The four turns

Up to their edges, tile the torus by the four squares $Q$ of side $1/2$ with centers in $\{1/4,3/4\}\times\{0,1/2\}$. Their half turns all agree on their respective squares with the same torus involution

$$
J(x,y)=(1/2-x,-y).
$$

It interchanges the two colors of $A$. Thus turning any $J$-invariant open subset $U$ of a tile changes the color at precisely the points of $U$, up to null sets.

Let $B_n=\{(x,y):\{ny\}<1/2\}$, where braces denote fractional part and $n$ is a positive integer. Its colors also interchange under $J$, so the set $S=A\triangle B_n$ of points whose color must change is $J$-invariant modulo its edges. In each tile its interior, up to horizontal edges, is a stack of full-width horizontal bands. Join these bands by a thin vertical strip through the center of the tile. The resulting open polygon is centrally symmetric. It is simply connected because horizontal contraction onto the center line stays inside it. Its half turn changes exactly the desired colors outside the added strip. The four strips have arbitrarily small total area. The polygon can first be shrunk slightly about its center and then have its corners rounded in opposite pairs inside disjoint small neighborhoods, giving a smooth Jordan domain in the tile with arbitrarily small further area error. Each squared diameter is at most $1/2$.

We have proved that for every $n$ and $\eta>0$ the resulting map $\Phi$ can satisfy $|\Phi(A)\triangle B_n|<\eta$. In every radius-$\varepsilon$ ball, the area of $B_n$ differs from half the ball area by at most $\varepsilon/(2n)$. Choose $n$ and then $\eta$ so that $\varepsilon/(2n)+\eta<(1/2-\kappa)\pi\varepsilon^2$. This proves the upper bound simultaneously for every center, including centers on tile seams. The chord estimate is equation (1) after Proposition 2 of [*Mixing by turns and shears*](../../proofs/turns-and-shears.tex).

**Star-shaped supports.** In polar coordinates about each tile center, mark the sectors $\cos(2N\theta)>0$. Flipping their colors mixes to arbitrarily high accuracy. Indeed, at fixed radius the intersection of a circle with a half-tile and a test ball consists of at most twelve arcs, by counting intersections with four lines and one circle. Since the tile has width $1/2$ and $2\varepsilon<1/2$, at most one lifted copy of the ball meets a given lifted tile. On each arc the integral of the marked indicator minus $1/2$ has absolute value at most $\pi/N$. Integrating $r\,dr$ up to $\sqrt2/4$ and adding the eight half-tiles gives an area discrepancy at most $C/N$, uniformly over balls. Let $R(\theta)$ be the square's radial function. The marked region has radial function $R(\theta)\mathbf1_{\{\cos(2N\theta)>0\}}$. Approximate $R$ uniformly from below by positive smooth $\pi$-periodic functions and the indicator in $L^1$ by smooth $\pi$-periodic functions with values in $(0,1)$. Their products are positive smooth radial functions inside the square. The polar area formula gives arbitrarily small symmetric-difference error. The same approximant works in all four tiles.

**Exact stripes.** For odd $n$, eight simply connected polygonal half turns of total cost at most $4$ give $B_n$ exactly modulo null sets. In the rows of a tile where the colors already agree, give two domains $U,V$ the full row. In the remaining rows above the center give $U$ the left half and $V$ the right half, reversing these choices below the center. Take interiors of the closures of the resulting unions of rectangles within the tile. Both domains are invariant under $J$. The agreement rows include a neighborhood of the center row because $n$ is odd. Each domain has a full half-column above this neighborhood, the opposite half-column below it, and horizontal rectangles attached to these columns. It is a simply connected polygon. Two partial half turns about the same center act as a half turn on $U\triangle V$ and as the identity elsewhere, since each preserves membership in both domains. Here $U\triangle V=S\cap Q$ up to edges.

**Which targets can four such turns approximate?** Allow one half turn on a smooth Jordan domain in each tile about its center. The closure in symmetric-difference area is exactly the class of measurable $B$ with $J(B)=B^c$ modulo null sets. Necessity follows because each move commutes with $J$, and the condition is closed in this metric. Conversely $S=A\triangle B$ is invariant. In each tile, approximate $S$ in area by a symmetric union of cells of a fine odd square grid, for example by majority on successive $3^j\times3^j$ grids. Convergence follows by area regularity, first for rectangles and then for measurable sets. Use the tree on the cell centers consisting of every horizontal row joined by the middle vertical column. In marked cells take concentric squares filling all but a thin margin, in unmarked cells take tiny concentric squares, and join neighboring squares along the tree edges by thinner open rectangles. This is invariant under the half turn. Only rectangles incident to a cell meet its square, and the corridors of distinct edges meet only inside their common vertex square. Attaching leaves successively gives a simply connected polygon. As the margins, tiny squares and corridor widths tend to zero its area difference from the marked union tends to zero. Symmetric rounding as above gives smooth Jordan domains.

## A lower bound for all the moves

**Lemma.** If the turns in a word $\Phi$ cost $\rho$ and its shears cost $\sigma$, there exist a translation vector $t$ and a set $D$ of area at most $\rho$ such that

$$
d(\Phi(x),x+t)\le \sigma/4\qquad\text{for almost every }x\notin D .
$$

Indeed, a periodic real BV profile has essential oscillation at most $\operatorname{TV}(g)/2$, by counting both arcs between a low and a high value. Subtract the midpoint of its essential range. The remaining displacement has magnitude at most $|v|\operatorname{TV}(g)/4$, at most one quarter of the shear cost. Sum the subtracted translation vectors. The initial points whose trajectories meet any turning region have total area at most $\sum_Q |Q|\le\rho$, by area preservation and the bounding box of each lift. Outside this set the displacements telescope as asserted.

Consequently $|\Phi(A)\triangle(A+t)|\le \rho+\sigma$. Outside $\Phi(D)$, a discrepancy must lie within $\sigma/4$ of one of the two boundary circles of $A+t$, a set of area at most $\sigma$. For any $\kappa$-mixed $E$, integrate the fraction of $E\triangle(A+t)$ in $B_\varepsilon(z)$ over centers farther than $\varepsilon$ from those circles. Each fraction is at least $\kappa$, and these centers have area $1-4\varepsilon$. Integration over all centers gives exactly $|E\triangle(A+t)|$ by Fubini. Taking $E=\Phi(A)$ proves the lower bound of Theorem 1.

If nonconstant shears in a prescribed finite list of directions are desired, append centered smooth profiles of total cost $\tau$. They move every point at most $\tau/4$, so the change in the area in a test ball is bounded by the area of its boundary annulus of width $\tau/4$ on each side. Taking $\tau$ small uses only the strict mixing margin in the construction, even when the primitive vectors are arbitrarily long.

## Convex rotations and two arbitrary shear directions

**Theorem 2.** Suppose the turning regions have convex lifts. The angles of rotation are arbitrary. Suppose the shears in a word use at most two rational lines, chosen freely for each word. For $0<\varepsilon\le e^{-16}$, if $\Phi(A)$ differs in area by at most $\kappa/8$ from a $\kappa$-mixed set at scale $\varepsilon$, then

$$
\rho+\sigma\ \ge\ c\,\kappa\,\frac{L}{\log L}
$$

for an absolute $c>0$. The constant is uniform in the angle between the two lines and in the lengths of their primitive vectors. The construction with vertical shears and square turns attains this order in the class. Charging squared Euclidean diameter doubles its square-turn costs. [*Mixing with shears and rotations*, Proposition 1.2](../../paper/bressan.tex)

We give the changes to Proposition 2 of Bou-Rabee and Cooperman's two-direction paper. Write $d_\varepsilon=\max(d,\varepsilon)$. Let $\mu$ be any measure on pairs with both marginals at most area, and write $m=|\mu|$. The pair estimate we will prove is

$$
\int\log\frac{d_\varepsilon(\Phi z,\Phi w)}{d_\varepsilon(z,w)}\,d\mu
\ \le\ 2\sum_U H(U)+C(m+\rho+\sigma)\log(2+L),\qquad
H(U)=\int_U\log\!\left(1+\frac{2s}{\operatorname{dist}(x,\partial U)}\right)dx ,
\tag{1}
$$

where $U$ is the planar lift of each turning region and $s=\operatorname{diam}U$. In fact (1) holds for arbitrary open turning regions with null boundary. [*Mixing by turns and shears in two directions*, Proposition 2 and Lemma 3](../../proofs/turns-and-shears-two-directions.tex)

**Turns.** Choose a moved endpoint in $U$ and lift a shortest segment to the other endpoint starting there. If the other end lies in the same lifted copy, rigidity gives no increase in torus distance. Otherwise the original distance is at least the first endpoint's distance to $\partial U$. Each endpoint moves by at most $s$. Thus the positive logarithmic increase integrates to at most $2H(U)$ by the two marginal bounds. The mass of pairs hit by this turn is at most $2|U|$. For convex $U$, the inner collar of width $a$ has area at most $\pi s a$. Together with $|U|\le s^2$, integration of the level sets of the logarithm gives $H(U)\le Cs^2$. This lift argument also covers angles that do not preserve the lattice. [Convex collar estimate, Theorem 3.1, proof](../optimal-rate/research.md)

**Shears between turns.** If $\sigma=0$, all shears are translations and the turn estimate suffices. Otherwise first use step profiles. Write $v_i$ for the primitive vectors of the two lines, $b_i=|v_i|$ and $n_i=v_i^\perp/b_i$. If only one line occurs, add an unused independent line. For a shear $k$ of family $i$, with transverse phase $u=v_i^\perp\cdot z$, set

$$
\chi_k(z)=\sigma_k+
 b_i\sum_{j=0}^{\lfloor\log_2(1/\varepsilon)\rfloor}
 2^j |Dg_k|([u-b_i2^{-j},u+b_i2^{-j}]).
$$

Here $\sigma_k=b_i^2\operatorname{TV}(g_k)$, and the variation measure is extended periodically on the real line. The phase is uniform under area, so $\int\chi_k\le C(1+L)\sigma_k$. If a lifted pair difference $\Delta$ satisfies $|n_i\cdot\Delta|\le h$ with $h\ge\varepsilon$, the magnitude of its relative displacement in this step is at most $2h\chi_k(z)$. For $h\le1$ use the dyadic radius in $[h,2h)$, and for $h>1$ use the total oscillation of the profile.

Use the subdivision by physical shear cost of Proposition 2, Step 2. Between consecutive turns hitting either endpoint, start an interval at a closest lifted pair with $r=d_\varepsilon(z_s,w_s)$. Stop the first time each projection $|n_i\cdot\Delta|$ has reached $2r$ at some time in the interval, and restart. An unfinished interval ends immediately before the next hit or at the end of the word. As in Step 3, if $r\ge1/4$ we take the whole remaining interval between hits, at logarithmic gain at most $\log4$.

On any other interval, one projection, say the first, stays below $2r$ before its last step. Put $q=\sum_k\chi_k(z_{k-1})$ on the interval, with the sum over its shears. The total relative displacement contributed by family 1, summed in absolute value, is at most $4rq$. Since family 2 preserves its own transverse projection, $|n_2\cdot\Delta|\le r+4rq$ throughout. The total relative displacement from family 2 is therefore at most $2r(1+4q)q$. The distance grows by a factor at most $C(1+q)^2$. This estimate in physical distance avoids division by the sine of the angle.

**Counting completed intervals.** Put $D=|\det(v_1,v_2)|$. The phase map $z\mapsto(v_1^\perp\cdot z,v_2^\perp\cdot z)\bmod1$ takes normalized area to normalized area. In these coordinates family $i$ changes the other phase by $\pm Dg_k$ and keeps phase $i$ fixed. For any shear block $I$, its coordinate costs $V,H$ therefore satisfy

$$
VH=\frac{D^2}{b_1^2b_2^2}\,\sigma_1(I)\sigma_2(I)
\ \le\ \sigma_1(I)\sigma_2(I),
$$

where $\sigma_i(I)$ denotes the physical cost of family $i$ in the block. [Oblique phase calculation, §2](../optimal-rate/astra/RATE-PROOF.md)

For clarity, the witnesses in the coordinate area lemma use the **lifted** maxima $R_i=\max |v_i^\perp\cdot\Delta|$. On a completed interval $R_i\ge2b_i r$, while the initial phase difference is at most $b_i r$. The changes in phase 2 from the vertical shears are bounded by their variations on bands of radius $R_1$ about the first trajectory. Thus $R_2/2$ is at most their accumulated variation, and $R_1/2$ is at most the horizontal variation in bands of radius $R_2$.

Assign the interval to the smallest dyadic time block containing its steps. It straddles the midpoint, since a single shear changes only one projection. At that midpoint take the actual first endpoint's phase and pull it back to the block start by the preceding shears of the block alone. This reference point has marginal at most area and follows the actual phases on the completed interval, forwards and backwards from the midpoint. Extending the variation sums to the whole block only increases them. The two inequalities just proved place the reference point in $E_2$ of Lemma 3. Hence the mass charged to the block is at most $\min(1,2917VH)$, with at most one charge per pair. The dyadic summation in Proposition 2, Step 4, using the displayed product bound and the subdivision by physical cost, gives at most $220\sigma$ completed intervals in the integral. [Area lemma and dyadic sum, §3, Step 4](../../proofs/turns-and-shears-two-directions.tex)

The integral of the total interval count is consequently at most $m+2\rho+220\sigma$. The intervals use disjoint shear steps, so $\int\sum q\,d\mu\le C(1+L)\sigma$. Sum the gains using $\log(1+q)\le\log(2+L)+q/(1+L)$ and add the turn contributions. This proves (1). Step 6 of the same proposition passes to BV profiles by step approximation, since the profiles are continuous almost everywhere and the turn boundaries are null. [BV approximation, Proposition 2, Step 6](../../proofs/turns-and-shears-two-directions.tex)

For the inverse word the mixing coupling has $m\ge\kappa/8$, initial distances at most $\varepsilon$, and final distances at least $1/8$. Thus the left side of (1) is at least $m(L-\log8)$. For convex lifts, absorb $Cm\log(2+L)$ for all sufficiently large $L$ to obtain Theorem 2. On the bounded remaining range $L\ge16$ use $\rho+\sigma\ge\kappa(1-4\varepsilon)-\kappa/8$ from Theorem 1's lower-bound proof. [Mixing coupling, proof of Theorem 1 in §2](../../proofs/turns-and-shears-two-directions.tex)

More generally, for a Jordan lift of rectifiable perimeter $P$, (1) charges at most $Cs^2[1+\log(1+P/s)]$ for $H(U)$. Indeed the boundary can be covered by $1+\lceil P/a\rceil$ disks of radius $a$ by subdividing an arclength parametrization. Its inner $a$-collar therefore has area at most $\min(s^2,Ca(P+a))$. Integrate this bound at $a=2s/(e^t-1)$ over levels $t\ge\log 3$, bounding the lower levels by $s^2$. In particular Theorem 2 still holds if all the ratios $P/s$ are at most $L^p$ for fixed $p$, with a constant depending on $p$. A bounded-cost sequence of two-direction mixers with rectifiable Jordan supports must have at least one such ratio growing as a positive power of $1/\varepsilon$ for fixed $\kappa$.

**Many nearby directions.** The same conclusion holds for arbitrarily many lines if all make an angle of sine at most $\log(2+L)/(1+L)$ with a common line. Let $e$ be its unit vector, $n=e^\perp$ and $\lambda=(1+L)/\log(2+L)$. Use the quotient metric induced by $N(z)=\max(|n\cdot z|,|e\cdot z|/\lambda)$, truncated below at $\varepsilon$. For a minimizing lift at truncated distance $r$, each shear sees $|n_i\cdot\Delta|\le2r$, and its unit direction has $N$-norm at most $1/\lambda$. The one-step bound above gives logarithmic gain at most $4\chi_k/\lambda$. Its integral summed over shears is at most $C\sigma\log(2+L)$. Since $|z|/(\sqrt2\lambda)\le N(z)\le |z|$, each turn adds to its Euclidean estimate at most $\log(\sqrt2\lambda)$ times the mass of hit pairs. The inverse coupling now gains at least $m(L-\log(8\sqrt2\lambda))$. These estimates give the claimed bound by the same absorption. This is the weighted-distance argument of the one-direction paper in a direction chosen for the word. [*Mixing with shears and rotations*, §3](../../paper/bressan.tex)

**Arbitrary directions with convex rotations.** If $\Phi(A)$ is $\kappa$-mixed, the repository's moving-disk estimate gives $L\le C_\kappa(1+\rho)(1+\sigma)$ for sufficiently small $\varepsilon$, hence $\rho+\sigma\ge c_\kappa\sqrt L$. In Theorem 5.8, equation (5.13), take one shear per instant, total shear cost $\sigma$, squared diameters $\rho$, and total turn area at most $\rho$. For a rotation in a lift, the interior estimate in Theorem 3.5, Case B, Region 1, uses isometry as follows. From the turned point $z$, lift a shortest segment to the nearest boundary point of the transported open set. If it ends in the same turning lift, applying the inverse rotation bounds the old distance by the new one. Otherwise the new distance is at least $\operatorname{dist}(\hat z,\partial U)$, exactly the collar term already present in Case B. This gives (5.13) with its interior logarithmic Lipschitz term zero even for large lifted regions and nonlattice angles. Corollary 5.3 there gives the BV passage. Without rotations this bound is of order $L$, consistent with Cooperman's shear-flow theorem. [Moving-disk estimates, Theorems 3.5 and 5.8](../optimal-rate/research.md) · [Cooperman, *Exponential mixing by shear flows*, Theorem 1](https://arxiv.org/pdf/2206.14239)

## Comparison with smooth flows

**Proposition 3.** There are smooth incompressible flows of cost $M_r=C_0 r^3$ such that approximating their time-one maps within distance $r^2/8$ outside an area of at most $r^2/32$ requires word cost at least $r^2/32$. In particular, even convergence in measure of endpoints cannot have a uniform budget $CM$ for every $M>0$. The same obstruction applies to $CM(1+|\log M|)^p$ for every fixed $p\ge0$.

Take a smooth divergence-free $u$ supported in the unit disk and equal to $e_1$ on the half-radius disk, for instance $(\partial_2,-\partial_1)(y_2\chi(y))$ with a smooth cutoff $\chi=1$ there. In a torus chart center it at $x_0$ and set $b_r(x)=r^2u((x-x_0)/r)$, where $0<r<1/8$. Its gradient integral is $r^3\int|Du|$. Its time-one map is translation by $r^2e_1$ on $B_{r/4}(x_0)$, since these trajectories stay in $B_{r/2}(x_0)$, and is the identity outside $B_r(x_0)$.

If a word cost less than $r^2/32$, discard its turn-hit set from the lemma and the allowed approximation exception. Their union has area less than $r^2/16$. Both the translating core and the stationary exterior contain a remaining point. Thus the same $t$ is within $r^2/8+\sigma/4$ of both $0$ and $r^2e_1$ in the torus. Twice this distance bound is strictly less than $r^2$, a contradiction.

Qualitatively, smooth flow endpoints do admit uniform approximations by shear words. Smooth Fourier truncation gives a finite sum of rational shear fields and a spatially constant drift. Freeze time on short intervals and apply Lie splitting to the summands, realizing the mean by free coordinate translations. The splitting costs approach the time integral of the **sum** of the component gradient norms. Smooth Fourier decay makes $\int_0^1\sum_{k\ne0}2\pi|k|\,|\widehat b(t,k)|\,dt$ finite for each fixed smooth field and bounds the limiting splitting costs. Proposition 3 shows why a bound linear in the original gradient cost cannot follow. [Fourier decomposition, Proposition 1.1, Steps 1–3](../optimal-rate/carbon/research.md) · [Time splitting and cost convergence, Proposition 3.2, proof](../optimal-rate/research.md)

In the reverse direction even a uniform finite smooth-flow budget for all words of cost at most $2$ is impossible. Take the four-turn construction with mixing fraction $3/8$ and $\varepsilon<1/16$. For fixed $\varepsilon$, area-preserving endpoint approximations converging in measure give convergence in area of the images of $A$. Indeed, approximate the indicator of $\Phi(A)$ in $L^1$ by a continuous function and compose with the approximating maps and with $\Phi$. Area preservation controls both approximation errors. An image error smaller than $\pi\varepsilon^2/8$ gives $1/4$-mixing for the smooth endpoint. The general smooth-flow lower bound then forces cost at least $10^{-15}\log\log(1/\varepsilon)$. [*A double logarithmic lower bound for the cost of mixing*, Theorem 1](../../proofs/double-logarithmic-lower-bound.tex)

In the star-shaped example all four moves are translates of one half turn. Translating and concatenating smooth approximants costs four times the single-move budget. Their compositions converge in measure because each limiting turn is continuous off a null boundary, and composing an approximation error with an area-preserving inner map preserves its distribution. Thus even a single smooth star-shaped half turn can require arbitrarily large smooth-flow cost to approximate, while its squared diameter stays at most $1/2$.

## Remaining questions

With convex rotation regions, the $L/\log L$ bound for three or more fixed, separated rational shear lines with unrestricted switching remains open here, as does the sharp rate with every rational direction. For approximation of smooth flows by words, Proposition 3 leaves open a bound restricted to $M\ge1$ or one with an additive constant. Such a forward simulation would transfer word lower bounds to smooth flows, giving only a scale-independent bound from Theorem 1. Transferring a word construction to smooth flows requires a simulation in the reverse direction.

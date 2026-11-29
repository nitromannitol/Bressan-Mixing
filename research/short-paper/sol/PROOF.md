# A counterexample to Bressan's mixing conjecture

**Summary.** A single sweep supplies the half-period translations for every stripe width. Together with square turns it takes the lower half of the unit torus to within arbitrarily small area of stripes of period $B^{-J}$ at cost $O(B+J)$. One calculus lemma smooths the turns with a cost independent of the error. The resulting smooth flow mixes the lower half in disks of radius $\varepsilon$ and in $H^{-1}$ at cost $O(L/\log L)$, where $L=\log(1/\varepsilon)$. This is the optimal cost order for compositions of turns and vertical shears. A single sweep and the composition of a vertical sweep with a horizontal one have explicit obstructions to uniform $H^1$-to-$H^{-1}$ mixing. A smooth construction using the baker's map gives the operator bound at cost $O(L)$. The sublogarithmic operator bound for other modifications remains open in this draft.

![A sweep in the mixing direction for $B=8$, $J=2$. As the line moves left, the columns to its right become finer stripes. The snapshots use the pulse mesh of the original construction.](../../../proofs/figures/flow.png){width=100%}

## 1. The mixing theorem

Write $\mathbb T=\mathbb R/\mathbb Z$ and use unit area on $\mathbb T^2$. For $1/h$ an integer, let $A_h=\{(x,y):0\le y\bmod h<h/2\}$. Thus $A_1$ is the lower half. For a smooth velocity $b$ with flow $X_t$, the cost is

$$
\mathcal A(b)=\int_0^1\int_{\mathbb T^2}|D_z b(t,z)|\,dz\,dt ,
$$

with the Frobenius norm on matrices. Write $\|f\|_{H^1}^2=\|f\|_2^2+\|\nabla f\|_2^2$, with $H^1$ the completion of the smooth periodic functions in this norm. The dual norm for a scalar $u$ is $\|u\|_{H^{-1}}=\sup_{\|g\|_{H^1}\le 1}|\int ug|$. Smooth divergence-free flows preserve area by the Jacobian identity $\partial_t\det DX_t=(\operatorname{div}b)\circ X_t\,\det DX_t$. [Hou and Yu, *Introduction to the Theory of Incompressible Inviscid Flows*, §2, pp. 3–4, following (2.3)](https://math.stanford.edu/~ryzhik/SCHOOL-13/hou_notes.pdf#page=3).

**Theorem 1 [PROVED].** For every sufficiently small $\varepsilon>0$ there is a smooth divergence-free flow of cost $O(L/\log L)$ with

$$
\sup_{K}\left|\frac{|K\cap X_1(A_1)|}{|K|}-\frac12\right|=o(1),
\qquad
\big\|\mathbf 1_{X_1(A_1)}-\tfrac12\big\|_{H^{-1}}\le C\varepsilon .
$$

Here $K$ ranges over disks of radius $\varepsilon$. In particular the flow is $\kappa$-mixed at scale $\varepsilon$ for every fixed $0<\kappa<1/2$ and all sufficiently small $\varepsilon$, meaning each such disk contains at least the fraction $\kappa$ of each color. This contradicts the lower bound $c(\kappa,\kappa')L$ in Bressan's conjecture with compression constant $\kappa'=1$. [Bressan (2003), Conjecture 1, (2.2)–(2.3)](../../../references/bressan-2003.pdf#page=4).

**Proposition 2 [PROVED].** Let $B\ge8$ be a multiple of four, $J\ge1$ an integer and $h=B^{-J}$. There is a composition of turns and vertical shears of cost at most $2B+15J+3$, in the sense of §2, taking $A_1$ to $A_h$ up to area zero. For every $\eta>0$, there is a smooth divergence-free flow of cost $C(B+J)$ such that $|X_1(A_1)\triangle A_h|<\eta$.

*Deduction of Theorem 1.* The function $\mathbf 1_{A_h}-1/2$ is the vertical derivative of a continuous periodic triangular function of oscillation $h/4$. Its integral along each vertical chord is bounded by $h/4$, and the centered primitive has supremum norm $h/8$. Integrating along the chords of a lifted disk and integrating by parts against a smooth $H^1$ test function give

$$
\sup_K\left|\frac{|K\cap X_1(A_1)|}{|K|}-\frac12\right|
 \le \frac{h}{2\pi\varepsilon}+\frac{\eta}{\pi\varepsilon^2},
\qquad
\big\|\mathbf 1_{X_1(A_1)}-\tfrac12\big\|_{H^{-1}}
 \le \frac h8+\sqrt\eta .
$$

The second error bound uses Cauchy–Schwarz and the $L^2$ norm of the difference of the indicators. The same order holds in homogeneous $H^{-1}$, by the square Poincaré inequality for mean-zero tests (see §4). Take $B=J=n$, where $n$ is the least multiple of four above $2L/\log L$ and at least $8$, and use $\eta=h^2$. For large $L$, $\log n\ge (3/4)\log L$, so $h=n^{-n}\le e^{-3L/2}=\varepsilon^{3/2}$. Both estimates and the cost give the claim. [Strengthening notes, §5, fifth bullet](../../../history/advisor/astra-strengthening/2026-11-25-attempts.md#5-checks-against-exact-or-uniform-claims).

## 2. Refinement with one family of shears

A turn is a half turn of an axis-parallel rectangle, or a signed quarter turn of a square, about its center, fixing the outside. The rectangles may cross a seam of the torus and have side lengths at most one. A turn costs the square of the longer side. A vertical shear is $(x,y)\mapsto(x,y+g(x))$ and costs $\operatorname{Var}_{\mathbb T}g$, the supremum of the sums of absolute increments of the real profile $g$ over partitions of a full period. We add costs along the list of operations. Both kinds of map preserve area and their inverses have the same costs. Boundaries of pieces and their preimages under these maps have area zero. For a strip $U$, write $T_U(a)$ for its vertical translation by $a$, fixing its complement. [Bou-Rabee and Cooperman, *A counterexample to Bressan's mixing conjecture*, §§2–3 and Figs. 1–3](../../../proofs/sweeping-parallel-bands.pdf).

### One width

Tile the torus by columns of width $\ell$, each divided into squares of side $\ell$. Take $\ell$ from $h,Bh,\ldots,1/B$. Each square has one color in $A_{B\ell}$, since $B\ell/2$ is a multiple of $\ell$. Translate the right half $R_I$ of each column $I$ by $\Delta=B\ell/2$, half the stripe period. Every square now has one blue vertical half. Turn that half to the bottom to obtain $A_\ell$ (Figure 2).

![One column over a coarse stripe period. The half-period translation produces one blue vertical half per square, then the quarter turns put blue at the bottom.](../../../proofs/figures/refine.png){width=32%}

We prove the identity in reverse, from fine to coarse. In a column $I$, let $Q_I$ denote the inverse quarter turns in Figure 2 and $F_I=T_{R_I}(\Delta)Q_I$, with the right-hand factor acting first. The product $F_\ell$ of the $F_I$ over this width sends $A_\ell$ to $A_{B\ell}$. The quarter turns cost $1$ per width. Separate shears for the translations would cost $B$ per width, since a strip shift by $\Delta$ has two jumps of magnitude $\Delta$.

### Sharing the translations [PROVED]

Sweep the line $x=t$ from left to right in the fine-to-coarse direction. At each midpoint $t$ of the mesh of size $h/B$ on $[0,1]$, the common pulse $S_t$ translates $x>t$ up by $h$. Thus an interval of labels of length $d$, with endpoints on the mesh, supplies a total shift $Bd$ to a strip that stays ahead of the line.

For a column $I$ ending at $x=e$, do $Q_I$ at $t_1=e+\ell/4$. Immediately exchange $R_I=[e-\ell/2,e)\times\mathbb T$ by horizontal translation with $P_I=[e+\ell,e+3\ell/2)\times\mathbb T$, then exchange them back at $t_2=e+3\ell/4$ (Figure 3). Both labels are on the mesh because $4\mid B$. The line stays between the strips for this whole interval. The contents of $R_I$ receive the shift $B(t_2-t_1)=\Delta$ while in $P_I$. In the last two columns of each width use the direct shift of $R_I$ just after $Q_I$. Their labels can extend past the end of the sweep.

![In the diagram of position $x$ and label $t$, the blue material spends $[t_1,t_2]$ in $P_I$, to the right of the line. A finer exchange with labels in this interval fits in the gap between the two strips. White lines depict the common pulses schematically.](../../../proofs/figures/exchange.png){width=70%}

Any other local operation strictly between $t_1$ and $t_2$ is finer. Labels at a coarser width are multiples of $\ell$, and the other columns at width $\ell$ use disjoint label intervals. An operation of width $r\le\ell/B$ with label $s$ lies within horizontal distance $2r$ of $s$, as is seen by using its column and parking strip in Figure 3. Since $2r\le\ell/4$, the operation lies in the gap $[e,e+\ell]$ and commutes with the exchange.

Move all common pulses to the beginning. Moving a pulse $S$ past an earlier operation $M$ replaces $M$ by $SMS^{-1}$, so each local operation is conjugated by its future pulses. Conjugation preserves its horizontal support. The turns $Q_I$ are behind all their future pulses and the direct strip shifts commute with the pulses, so both retain their original maps.

The two conjugated exchanges for $I$ can now be placed next to each other because the intervening operations lie in the gap. Write $E$ for the exchange, $D$ for the pulses from $t_1$ to $t_2$ and $U$ for those after $t_2$. The two conjugates multiply to $U E D E D^{-1} U^{-1}$. The window's shear $D$ shifts by zero on $R_I$ and by $\Delta$ on $P_I$. The exchange swaps these two values in $EDE$, leaving $EDE D^{-1}=T_{R_I}(\Delta)T_{P_I}(-\Delta)$, which commutes with $U$. Place this shift just after $Q_I$. Perform the cancellation from coarse to fine, since a coarser replacement keeps its original label and falls outside every finer window.

Finally each correction $T_{P_I}(-\Delta)$ lies ahead of the line at its label. It commutes with every earlier turn, which lies behind the line at its own label, and with every vertical shift. Move these corrections to the beginning as well. Together with the common pulses they shift every vertical line by a multiple of $h$, preserving $A_h$. The remaining operations are the $F_I$. Nested columns have their finer operation first because the finer right edge is at most the coarser right edge. Disjoint columns commute, so the $F_I$ can be grouped in increasing width. If $W$ denotes the full fine-to-coarse map and $V$ the initial vertical shear in this accounting, this proves

$$
W=F_{1/B}\cdots F_h V,\qquad W(A_h)=A_1 .
$$

### Cost [PROVED]

The common pulses cost $2B$ in total. To exchange the two strips, cut their $2\ell$-wide span into rows of height $\ell$. In a row, half-turn the whole rectangle, then half-turn the two ends and the gap separately. The gap returns pointwise and the ends have exchanged by translation. The cost is $(4+1+1+1)\ell^2$ per row. There are $1/\ell$ rows per column and at most $1/\ell$ columns requiring two exchanges each, for a cost at most $14$ at width $\ell$. The quarter turns add $1$ at that width. The two direct shifts per width cost at most $2B\sum_\ell\ell\le 2B/(B-1)<3$. Inverting $W$ proves the discrete part of Proposition 2 with the claimed cost.

## 3. Making the flow smooth

**Lemma 3 (turns) [PROVED].** On a rectangle of side lengths $s_1,s_2$, the half turn can be realized outside a set of arbitrarily small area by an area-preserving smooth flow supported in the rectangle, of cost at most $C\max(s_1,s_2)^2$. The same is true of a signed quarter turn on a square, or its affine image on a rectangle.

*Proof.* On $(-1,1)^2$, take $H(x,y)=\tfrac12(x^{2p}+y^{2p})^{1/p}$ for a positive integer $p$. In polar coordinates $H=r^2a(\theta)/2$, where $a(\theta)=2H(\cos\theta,\sin\theta)$ lies in $[1/2,1]$ and is $\pi/2$-periodic. The velocity $\nabla^\perp H=(-H_y,H_x)$ stays on each level. Its angular speed is $z\cdot\nabla H/r^2=a(\theta)$. Thus one quarter turn takes the same time on every level and from every starting angle, namely $\int_0^{\pi/2}a(\theta)^{-1}\,d\theta\le\pi$. On any given level, the radii at angles differing by $\pi/2$ agree.

Multiply by $\chi(H)$, where $\chi$ is smooth, supported in $(0,1/2)$, equals one on $[\alpha,\beta]\subset(0,1/2)$, and rises and falls monotonically so that $\int|\chi'|=2$. The result is smooth, supported inside the square and divergence-free since it is the rotated gradient of a primitive of $\chi$ composed with $H$. The balls $H<1/2$ contain the squares of half-side $2^{-1/(2p)}$, and sublevels scale in area linearly in their level by homogeneity. Taking $p$ large, $\alpha$ small and $\beta$ close to $1/2$ gives the desired agreement. Negate the velocity for the opposite turn and double the running time for a half turn.

For the cost, $H$ is the convex square of a norm divided by two, so $|D^2H|\le H_{xx}+H_{yy}$ away from the origin. Also $|H_x|\le |x|$ and $|H_y|\le |y|$ by differentiation. Integrating $H_{xx}$ along horizontal lines and $H_{yy}$ along vertical lines gives $\int|D^2H|\le8$. On the support of $\chi'$, the polar change of variable $r\,dr=dH/a(\theta)$ and $|\nabla H|^2\le 2$ show that $\int |\chi'(H)||\nabla H|^2\le 8\pi\int|\chi'|$. The product rule bounds the cost independently of $p,\alpha,\beta$. Rescaling by $D=\operatorname{diag}(s_1/2,s_2/2)$ transforms the velocity gradient to $D(\nabla b)D^{-1}$. The area factor times the matrix norm factor is at most $(s_1s_2/4)(\max(s_1,s_2)/\min(s_1,s_2))=\max(s_1,s_2)^2/4$, as claimed.

*Completion of Proposition 2 [PROVED].* Replace a strip profile by a smooth one that interpolates monotonically across arbitrarily thin edge collars. Its variation is at most twice the shift magnitude, and the time-one map of its vertical velocity agrees off the collars. Use Lemma 3 for the turns in $W^{-1}$. Allocate each operation an exceptional area with sum below $\eta$. A point follows the exact list unless its ideal trajectory meets an exceptional set. Each such set pulls back to one of the same area, so the smooth endpoint agrees with $W^{-1}$ outside an area less than $\eta$. For any input set, the two images agree on the image of the common part of the domain. Its complement has area less than $\eta$. Run the fields in successive subintervals of $[0,1]$, multiplying each autonomous field by a smooth nonnegative time function of the required integral supported in its subinterval. This realizes the composition by a smooth unit-time field of cost $C(B+J)$.

## 4. The $H^1$-to-$H^{-1}$ operator

The indicator estimate is part of Theorem 1. The uniform question is whether a single map $X$ at each $\varepsilon$ can satisfy

$$
\|f\circ X^{-1}\|_{H^{-1}}\le \varepsilon\|f\|_{H^1}
\quad\text{for every mean-zero }f\in H^1.
$$

The corresponding bilinear test is $\int f(z)g(X(z))\,dz$, by change of variables. The functional notion of universal mixing and its exponential versions are defined by Elgindi and Zlatoš in §1 of [*Universal Mixers in All Dimensions*, pp. 2–4](https://mathweb.ucsd.edu/~zlatos/Papers/universal_mixer_6.pdf#page=2).

**Proposition 4 (obstructions) [PROVED].** For all sufficiently large $B$, the sweep in Proposition 2 and its smooth realizations with sufficiently small exceptional area have $H^1$-to-$H^{-1}$ operator norm on mean-zero inputs bounded below by an absolute constant. For a vertical sweep of radix $B$ followed by a horizontal sweep of radix $B'$, the analogous lower bound is $c/(1+B')$ when both radices are sufficiently large.

*Proof.* Every $F_\ell$ acts within the coarsest columns of width $1/B$, and $V$ fixes the horizontal coordinate. Thus $W^{-1}$ changes $x$ by at most $1/B$. Taking $f=g=\cos(2\pi x)$, the correlation after a sweep is $1/2+O(B^{-1}+\eta)$ when the smooth map agrees with it except on area $\eta$.

For the two sweeps, let $|a|_{1/2}$ be the distance from $a$ to $(1/2)\mathbb Z$. The common pulses before the other operations in the formula for $W$ shift by $h\#\{t<x\}$, within $h/2$ of $Bx$. The coarsest parking correction has size $1/2$. At any one width, the parking strips are disjoint, so the contributions of the finer parking corrections sum in absolute value to at most $\sum_{\ell<1/B} B\ell/2$. In $F_\ell$, a turn changes $y$ by at most $\ell$, and the added shift is at most $B\ell/2$ and is invisible modulo $1/2$ at the coarsest width. Hence

$$
|W_y(x,y)-y-Bx|_{1/2}
\le h/2+\sum_\ell \ell+B\sum_{\ell<1/B}\ell\le 3/B .
$$

For the horizontal sweep, interchange the coordinates in $W^{-1}$. If this sweep sends $(x,y)$ to $(u,v)$, the inequality just proved gives $|x-u-B'v|_{1/2}\le 3/B'$. Thus if $X$ first applies the vertical sweep and then the horizontal one, $f(x,y)=\cos(4\pi x)$ and $g(u,v)=\cos(4\pi(u+B'v))$ satisfy $\int f(g\circ X)=1/2+O(B^{-1}+{B'}^{-1}+\eta)$, where $\eta$ is the sum of the area exceptions. Indeed $f$ changes by at most $4\pi/B$ during the first sweep and the second changes the comparison by at most $12\pi/B'$ off the exceptions. The norm of $f$ is constant and that of $g$ is $O(1+B')$. In the sublogarithmic parameter range this lower bound is much larger than $\varepsilon$.

**More than two colors [PROVED].** If the coarse period $B\ell$ carries $B$ distinct colors in bands of height $\ell$, one uniform shift through a multiple of $\ell$ on the right half of each column supplies at most one new color per square. A quarter turn of that square can distribute only the colors present. A refinement of all $B$ colors would require more than the two shifts available within a square.

**Proposition 5 (logarithmic universal mixing) [PROVED].** For every sufficiently small $\varepsilon>0$ there is a smooth divergence-free flow of cost $O(L)$ satisfying the operator bound above.

*Proof.* Use the classical baker's map with the coordinates interchanged,

$$
K(x,y)=\left(\frac{x+\lfloor 2y\rfloor}{2},\,2y\bmod 1\right).
$$

To obtain $K$, turn the unit square clockwise to get $(y,1-x)$, then turn each vertical half counterclockwise after rescaling it to a square. On the half with left edge $i/2$, the second turn is $(u,v)\mapsto((i+1-v)/2,\,2u-i)$. Substitution gives $K$. Lemma 3 and the composition argument in §3 realize $K^{2m}$ outside arbitrarily small area at cost $O(m)$.

For $N=2^m$, each square of the $N$-by-$N$ grid puts a fraction $N^{-2}$ of its area in each output square under $K^{2m}$. In binary, one step takes the first digit of $y$ and prepends it to $x$. After $2m$ steps the first $m$ output $x$-digits are the digits $m+1,\ldots,2m$ of $y$, in reverse order, and the first $m$ output $y$-digits are $2m+1,\ldots,3m$ of $y$. These two lists and the input square fix disjoint groups of binary digits. The intersection of a prescribed input square with the preimage of a prescribed output square therefore has area $N^{-4}$. [Elgindi and Zlatoš, §2.1, Remark 2 after Lemma 2.2 and (2.2)](https://mathweb.ucsd.edu/~zlatos/Papers/universal_mixer_6.pdf#page=8).

Let $f_0,g_0$ be the grid-square averages of $f,g$. The grid identity gives $\int f_0(g_0\circ K^{2m})=\int f_0\int g_0=0$. The usual Poincaré inequality on a square gives $\|f-f_0\|_2\le C N^{-1}\|\nabla f\|_2$ upon summing the squares of the cell estimates. Also $\|f_0\|_2\le\|f\|_2$ and $\|f_0\|_\infty\le N\|f\|_2$ by Cauchy–Schwarz, with the same bounds for $g_0$. [Klartag, *Optimal Transport Lecture Notes*, Theorem 2.0.1, p. 21](https://www.weizmann.ac.il/math/klartag/sites/math.klartag/files/uploads/Optimal_Transport_Lecture_Notes-3.pdf).

Let $X$ be the smooth endpoint, agreeing with $K^{2m}$ except on area at most $\eta$. Replacing $f,g$ by their averages costs at most $C N^{-1}\|f\|_{H^1}\|g\|_{H^1}$ in the correlation by area preservation and Cauchy–Schwarz. On the exceptional area the change from $K^{2m}$ to $X$ in the averaged correlation costs at most $2\eta N^2\|f\|_2\|g\|_2$. Take $\eta\le N^{-3}$ and the smallest dyadic $N$ with $C/N\le\varepsilon$, absorbing the two bounds into $C$. The result holds for every $H^1$ input and test by completion, and $m=O(L)$. The same map mixes $A_1$ in disks of radius $\varepsilon$ at this cost. The first binary digit of the input $y$ becomes the $2m$-th digit of the output $x$, so the ideal image of $A_1$ consists of vertical stripes of period $2/N^2$. The chord estimate and the exceptional area bound apply with the coordinates interchanged.

## 5. Optimality among turns and vertical shears

**Theorem 6 [PROVED].** Fix $0<\kappa<1/2$. If a composition $\Phi$ of the turns and vertical shears from §2 takes $A_1$ within area $\eta\le\kappa/8$ of a set $\kappa$-mixed at scale $\varepsilon$, its cost is at least $c_\kappa L/\log L$ for all sufficiently small $\varepsilon$. Proposition 2 attains this order. [Bou-Rabee and Cooperman, *Mixing by turns and shears*, Theorem 1 and Lemma 4](../../../proofs/turns-and-shears.pdf).

*Proof.* Let $z$ be uniform on the torus and let $w=z+v$, where $v$ is independently uniform in the disk of radius $\varepsilon$ about zero. All expectations below are ordinary area averages in $z$ and $v$. Both points are uniform separately, and stay so under any common list of area-preserving maps. Set $d_\varepsilon(z,w)=\max\{\varepsilon,d(z,w)\}$, where $d$ is the torus distance, and follow

$$
\mathbb E\log\frac{d_\varepsilon(\Phi^{-1}z,\Phi^{-1}w)}
                         {d_\varepsilon(z,w)} .
$$

At the start $d_\varepsilon(z,w)=\varepsilon$. With probability $1/4$, $z$ lies in the image of $\mathbb T\times[1/8,3/8]$, and conditional on any such $z$, at least the fraction $\kappa$ of its disk lies outside the mixed comparison set. Discard the event that $w$ lies outside that set but in $\Phi(A_1)$, of probability at most $\eta$ since $w$ is uniform. On the remaining event the final distance is at least $1/8$. The logarithm is nonnegative everywhere, so the expectation is at least $(\kappa/4-\eta)\log(1/(8\varepsilon))$.

We now bound this expectation from above for a list of inverse operations. Their total turn cost is $\rho$ and total shear cost is $\sigma$, the same as in the forward list. A turn changes the distance only if precisely one point is in its rectangle, since on the rectangle it is the restriction of a torus isometry. If the longer side is $s$ and the inside point is at distance $a$ from the boundary in the lifted rectangle, separation can grow by at most $\sqrt 2\,s$ from a distance at least $a$. The increase in the truncated logarithm is at most $\log(1+\sqrt 2\,s/a)$. Its integral over the rectangle is $O(s^2)$. Indeed $a$ is the minimum of the distances to the nearer side in each coordinate, so we can bound the log by the sum of the two corresponding logs and integrate using

$$
4s\int_0^{s/2}\log(1+\sqrt 2\,s/t)\,dt=O(s^2).
$$

Both points are uniform before each turn, so all turns contribute at most $C\rho$.

For a shear profile $g$, use radii $r_j=2^{-j}$ for $1\le j\le\lfloor\log_2(1/\varepsilon)\rfloor$ and set

$$
D_g(x)=2\sum_j\frac{\operatorname{Var}_{[x-r_j,x+r_j]}g}{r_j}.
$$

If $r=\max\{\varepsilon,d_{\mathbb T}(x,x')\}$, some $r_j$ belongs to $[r,2r)$. The interval centered at $x$ with that radius contains a lift of $x'$, so $|g(x)-g(x')|\le rD_g(x)$. Also

$$
\int_{\mathbb T}D_g(x)\,dx\le C L\operatorname{Var}_{\mathbb T}g .
$$

To see this, write $v(x)$ for the cumulative variation of the lifted profile, based at zero. Joining partitions at their endpoints gives $\operatorname{Var}_{[a,b]}g=v(b)-v(a)$ and $v(x+1)=v(x)+\operatorname{Var}_{\mathbb T}g$. The integral over one period of $v(x+r_j)-v(x-r_j)$ is $2r_j\operatorname{Var}_{\mathbb T}g$, by subtracting the linear part of $v$ and integrating the periodic remainder.

Mark a turn on a point's trajectory whenever the point lies in its rectangle. The turns marked on either trajectory split the list into intervals, including the initial and final intervals. On each interval both horizontal coordinates stay fixed, and the triangle inequality bounds the distance increase by the sum of the differences $|g(x)-g(x')|$ for its shears. The starting truncated distance is at least $r$. Charge the logarithmic increase to the point whose mark began the interval, choosing either point for the first interval or a tie. Using that point's horizontal coordinate $x$, the log increase is at most $\log(1+\sum D_g(x))$, and we may extend the sum to that point's full interval up to its own next mark. Distinct pair intervals use distinct marked starts, so each single-point interval is charged at most once.

For one point the expected number of intervals is $1+\sum|\text{turn rectangle}|\le 1+\rho$. In the sum over all its intervals, each shear contributes $D_g$ evaluated at the point's position during that shear, which is uniform. The expected sum of these contributions is therefore at most $CL\sigma$. Applying $\log(1+u)\le\log L+u/L$ for $L\ge1$, $u\ge0$, and adding the two points and the turns, bounds the expectation by

$$
C\rho+2(1+\rho)\log L+C\sigma .
$$

Comparison with the lower bound proves $\rho+\sigma\ge c_\kappa L/\log L$ for small $\varepsilon$. The discrete part of Proposition 2 and the chord estimate give the opposite inequality for the least possible cost.

**Both shear directions [PROVED].** The same order holds when horizontal shears are allowed, by [Bou-Rabee and Cooperman, *Mixing by turns and shears in two directions*, Theorem 1](../../../proofs/turns-and-shears-two-directions.pdf).

**Estimated paper length.** Eight pages with the three figures, in 12-point $\texttt{amsart}$ on US letter with one-inch margins.

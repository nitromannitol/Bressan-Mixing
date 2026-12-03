---
fontsize: 12pt
papersize: letter
geometry:
  - hmargin=1.25in
  - vmargin=1in
---

# The cost of mixing a half-torus

**[PROVED]** Write $L=\log(1/\varepsilon)$. A smooth incompressible flow of cost $O(L/\log L)$ mixes the lower half of the torus in every disk of radius $\varepsilon$ and makes its centered indicator small in $H^{-1}$. The construction uses the same vertical shears at every stripe width. A half-column waits across a moving line for just long enough to receive its translation. Tracking the two colors suffices to prove that all the waiting half-columns receive the right amounts. The rate is optimal for compositions of turns and vertical shears. Requiring the same flow to mix **every** mean-zero $H^1$ function changes the optimal cost to order $L$, even among all smooth incompressible flows.

![Two refinements with $B=8$. Each large column first acquires stripes of period $1/8$, then stripes of period $1/64$. The vertical line shows the position of the common shear.](../../../proofs/figures/flow.png){width=100%}

## 1. Stripes, disks and one scalar

Work on the unit torus $\mathbb T^2=(\mathbb R/\mathbb Z)^2$, with area $|E|$. The flow $X_t$ solves $\dot X_t(z)=b(t,X_t(z))$, $X_0(z)=z$. Its cost is
$$
\mathcal A(b)=\int_0^1\int_{\mathbb T^2}|D_x b(t,z)|\,dz\,dt
$$
with the Frobenius matrix norm. A divergence-free field preserves area, by the Jacobian identity $\partial_t\det DX_t=(\operatorname{div}b)(t,X_t)\det DX_t$. Let $A_d=\{0\le y\bmod d<d/2\}$ for $1/d$ integral. Color $A_d$ blue and its complement white. Thus $A_1$ is the lower half.

**Stripe theorem [PROVED].** For every multiple of four $B\ge8$, integer $J\ge1$ and $\eta>0$, put $h=B^{-J}$. There is a smooth divergence-free $b$ with
$$
|X_1(A_1)\triangle A_h|<\eta,\qquad \mathcal A(b)\le C(B+J).
$$
Before smoothing, a finite composition of turns and vertical shears carries $A_1$ to $A_h$ up to edges of area zero and costs at most $2B+15J+3$. A turn rotates an axis-parallel rectangle of side lengths at most one by $180^\circ$, or a square by $\pm90^\circ$, fixes the exterior and costs the square of the longer side. A vertical shear $(x,y)\mapsto(x,y+g(x))$ costs the total variation of its real periodic profile $g$, the supremum of sums of absolute successive changes around the circle. Costs add. [Bou-Rabee and Cooperman, *A counterexample to Bressan's mixing conjecture*, Theorem 1 and Figure 1](../../../history/proofs/sweeping-parallel-bands.pdf) and [*Mixing by turns and shears*, Proposition 2](../../../proofs/turns-and-shears.pdf).

**Disk and $H^{-1}$ conclusions [PROVED].** For small $\varepsilon$, a single such field of cost $O(L/\log L)$ satisfies, with $E=X_1(A_1)$,
$$
\sup_{K\text{ disk of radius }\varepsilon}
\left|\frac{|E\cap K|}{|K|}-\frac12\right|\le C\varepsilon,
\qquad
\left\|\mathbf1_E-\tfrac12\right\|_{H^{-1}}\le C\varepsilon^2 .
$$
In particular, for each fixed $0<\kappa<1/2$ every disk contains at least a fraction $\kappa$ of each color. With area preserved at all times and $L/\log L=o(L)$, this contradicts the conjectured lower bound. [Bressan, §2, Conjecture 1, (2.2)–(2.3)](https://arxiv.org/abs/math/0302228).

Use $\|f\|_{H^1}^2=\|f\|_2^2+\|\nabla f\|_2^2$. The $H^{-1}$ norm of a density is the supremum of its absolute integral against smooth tests with $H^1$ norm at most one. The mean-zero primitive $P(y)$ of $\mathbf1_{A_h}-1/2$ is a triangular wave between $-h/8$ and $h/8$. The integral of the centered color along a vertical chord is the difference of the two endpoint values of $P$, hence at most $h/4$ in absolute value. The chords of a lifted disk occupy horizontal width $2\varepsilon$, so its area discrepancy for $E$ is at most $\varepsilon h/2+\eta$. For every smooth test function $\phi$, integration by parts and Cauchy–Schwarz also give
$$
\left|\int(\mathbf1_E-\tfrac12)\phi\right|
\le \frac{h}{8}\|\partial_y\phi\|_2+\sqrt{\eta}\,\|\phi\|_2.
$$
Take $B=4\lceil\sqrt L\rceil$, $J=\lceil2L/\log B\rceil$ and $\eta=h^2$. Then $B+J=O(L/\log L)$, $h\le\varepsilon^2$, and division of the disk estimate by $\pi\varepsilon^2$ gives the assertion. The same orders hold with the homogeneous norms on mean-zero functions, by the Poincaré inequality on the unit square. [Esposito, Nitsch and Trombetti, §1, (2)–(4), $p=2$](https://www.heldermann-verlag.de/jca/jca20/jca1206_b.pdf).

## 2. One family of shears for every stripe width

**One refinement [PROVED].** Take a column $I$ of width $\ell$ and divide it into squares of side $\ell$, aligned at $y=0$. In the coarse picture $A_{B\ell}$ each square is a single color. Slide the right half of the column down by $\Delta=B\ell/2$. This interchanges the colors on that half. Each square now has one blue vertical half. Turn each square through a right angle in the direction that puts blue at the bottom. The result in the column is $A_\ell$.

![One column for $B=8$. Read from left to right to refine, or from right to left to assemble the coarse stripe.](../../../proofs/figures/refine.png){width=32%}

Doing this separately at every width would cost $B$ in slides per width. To see how to share them, run the picture **backward**, starting with $A_h$. A column needs its turns first and then an **upward** slide of $\Delta$ on its right half. Ahead of the columns being assembled, the picture is still $A_h$. Any slide by a multiple of $h$ leaves that picture unchanged.

**The sweep [PROVED].** Use widths $h,Bh,\ldots,1/B$ and columns with endpoints on the grid of their width. Move a line $x=t$ from left to right. On each mesh interval of length $\tau=h/4$ in $[0,1]$, at its midpoint $t$, slide everything with $x>t$ up by $B\tau$. This is a multiple of $h$. Between any two mesh endpoints in $[0,1]$ separated by $s$, material kept to the right of the line receives a total slide of $Bs$.

Here is the entire schedule for a column $I=[e-\ell,e)$, with the vertical coordinate suppressed. Make its turns at $a=e+\ell/4$. Exchange its right half $R=[e-\ell/2,e)$ by horizontal translation with $P=[e+\ell,e+3\ell/2)$. Exchange them back at $b=e+3\ell/4$. Throughout the wait, $R$ lies behind the line and $P$ lies ahead of it. The material from $R$ thus receives exactly $B(b-a)=\Delta$. In the last two columns of each width use the direct slide immediately after the turns at $a$ and omit both exchanges. This also specifies the operations whose labels exceed $1$.

![Position is horizontal and the scheduling parameter $t$ is vertical. Between the two exchanges the dark strip from $R$ receives every pulse. The smaller exchange fits in the gap.](../../../proofs/figures/exchange.png){width=76%}

Two geometric checks justify reading the picture simultaneously at all widths.

1. **The gap protects a waiting column.** Its waiting interval $[a,b]$ lies strictly between consecutive multiples $e,e+\ell$ of $\ell$. A coarser event occurs at a multiple of $\ell$, since $4\mid B$. Other columns of the same width have disjoint waiting intervals. A column event at $s\in(a,b)$ must therefore have width $r\le\ell/B$. Its turns, slides and exchanges are supported horizontally in $[s-2r,s+2r]\subset[e,e+\ell]$, since $2r\le\ell/4$. This misses both waiting strips. Events of distinct columns have distinct labels by the same grid observation. Pulse times are half-mesh points and all column events are mesh endpoints.
2. **Only the waiting strips change ahead of the line.** Compare with the coloring that performs each column's turns and entire slide immediately at $a$. Each such operation ends spatially at $e<a$, so this comparison picture is $A_h$ on $x>t$ at every label $t$. In the actual picture the only discrepancies are the two strips of each open exchange. At opening, $P$ contains fresh $A_h$ and takes the turned right half, leaving fresh $A_h$ at $R$. Each pulse preserves the background and advances every waiting right half. The gap check keeps all intervening column operations off these two strips. At closing the returned half has the full slide and $P$ again has $A_h$. This proves the comparison by induction over events, including simultaneous waits at different widths.

In the comparison picture every finer column contained in $I$ has an earlier opening, since its right edge is at most $e$ and its width is smaller. Disjoint columns do not affect one another. Thus each width assembles $A_\ell$ into $A_{B\ell}$ before the enclosing column is assembled. The final color is $A_1$. Reversing the schedule proves the desired exact discrete statement. The two drawings come from the original construction. [Bou-Rabee and Cooperman, §§2–3, Figures 2–3 and Lemma 3](../../../history/proofs/sweeping-parallel-bands.pdf).

**Cost [PROVED].** The common pulses cost $2B$ altogether. The square turns cost $1$ per width. In each row of height $\ell$, an exchange has two end pieces of width $\ell/2$ separated by a gap of width $\ell$. Half-turn the whole $2\ell$-wide rectangle, then half-turn the two ends and the gap in their new positions. This exchanges the ends by translations and restores the gap pointwise. The four turns cost $(4+1+1+1)\ell^2$. Two exchanges in at most $\ell^{-2}$ column-row pairs cost at most $14$ per width. The direct slides cost $2B\sum_\ell\ell<2B/(B-1)<3$. This gives the claimed bound.

## 3. A calculus lemma for smooth turns

**Turn lemma [PROVED].** Off an arbitrarily small area, a right-angle rotation of a square is the time-one map of a smooth divergence-free field supported in its interior. On a rectangle of sides $u,v$ the same holds for the rotation conjugated by the linear rescaling from a square, and for the ordinary half turn. The cost is at most $C\max(u,v)^2$.

On $(-1,1)^2$ let $H(z)=\tfrac12\|z\|_{2p}^2$ with integer $p\ge1$. Its level curves approach squares. Write $e_\theta=(\cos\theta,\sin\theta)$ and $q(\theta)=\|e_\theta\|_{2p}^2$, so $1/2\le q\le1$ and $H(re_\theta)=r^2q(\theta)/2$. The Hamiltonian velocity $\nabla^\perp H=(-H_y,H_x)$ stays on these curves. Its angular speed is
$$
\dot\theta=\frac{z\cdot\nabla H}{r^2}=q(\theta).
$$
Because $q$ is $\pi/2$-periodic, the time for a quarter turn is always $T=\int_0^{\pi/2}d\theta/q(\theta)\le\pi$. The final radius is the initial radius by the same symmetry.

Choose a smooth cutoff $0\le\chi\le1$ supported in $(0,1/2)$, equal to one on $[\alpha,\beta]$, with one rise and one fall. The field $w=\chi(H)\nabla^\perp H$ is smooth, vanishes near the origin and the edges, and is divergence-free. On that middle range of levels it gives the exact turn at time $T$. The ball $\{\|z\|_{2p}<1\}$ contains the open square of half-side $2^{-1/(2p)}$. Taking $p$ large, then $\alpha\downarrow0$ and $\beta\uparrow1/2$, leaves arbitrarily little area outside the middle levels (in polar coordinates $r\,dr=dH/q$).

The cost is uniform in all three choices. The convexity of $H$ gives $|D^2H|\le\Delta H$ off zero. The norm $\|\cdot\|_{2p}$ is $1$-Lipschitz in Euclidean distance, so $|\nabla H|\le1$ on the support. By the product rule and integration by parts,
$$
\int |Dw|\le\int \chi(H)\Delta H+\int|\chi'(H)|\,|\nabla H|^2
\le 2\int|\chi'(H)|\,|\nabla H|^2
\le 8\pi\int |\chi'(s)|\,ds .
$$
The last step uses $r\,dr=dH/q$ and $\int|\chi'|=2$. Run $Tw$, $-Tw$ or $2Tw$ for unit time. Under the linear change $M=\operatorname{diag}(u/2,v/2)$ the velocity becomes $Mw(M^{-1}z)$, up to the time factor and centering. The area factor times $\|M\|\|M^{-1}\|$ is $\max(u,v)^2/4$. This proves the lemma. [Bou-Rabee and Cooperman, §4, Lemma 4, for the Hamiltonian and its affine scaling](../../../history/proofs/sweeping-parallel-bands.pdf).

**Completion of the stripe theorem [PROVED].** A strip slide by $s$ is realized by a field $(0,g(x))$ with $g=s$ inside the strip and $g=0$ outside, except in arbitrarily narrow transition intervals. Smooth monotone transitions have total variation $2|s|$. Use these fields and the lemma in the reversed schedule. For the finitely many operations choose exceptional areas whose sum is less than $\eta$. A point at which the compositions first disagree must reach that operation's exceptional set under the preceding ideal maps. These preserve area, so the total area of such points is less than $\eta$. The common images of the good points have common inverse images as well, by bijectivity. The two final colorings therefore differ on area less than $\eta$. Run the fields on successive time intervals using smooth nonnegative time speeds of the required integrals, flat at the endpoints. This preserves the cost and gives a smooth field on $[0,1]$.

## 4. The cost of mixing every $H^1$ function

**Universal estimate [PROVED].** The infimum of the costs of smooth divergence-free flows on the unit torus satisfying
$$
\|f\circ X_1^{-1}\|_{H^{-1}}\le\varepsilon\|f\|_{H^1}
\qquad\text{for every mean-zero } f\in H^1
$$
is between $cL$ and $CL$ for all sufficiently small $\varepsilon$. This is a single-time operator estimate with $X$ allowed to depend on $\varepsilon$. Elgindi and Zlatoš define universal mixing for one flow over unbounded time. [*Universal Mixers in All Dimensions*, Definitions 1.1–1.2](https://mathweb.ucsd.edu/~zlatos/Papers/universal_mixer_6.pdf).

For the original sweep there is a visible obstruction. Give each initial column of width $1/B$ its own label. The comparison of §2 works for these labels too. Pulses preserve untouched labels, the exchanges return the borrowed labels, and each intended column operation stays inside one initial column. Thus the ideal endpoint preserves every column of width $1/B$. The function $f=\cos(2\pi x)$ changes by at most $2\pi/B$ off the smoothing error, and its correlation with its initial value is at least $1/2-2\pi/B-2\eta$. [Bou-Rabee and Cooperman, §3, Lemma 3](../../../history/proofs/sweeping-parallel-bands.pdf).

**Lower bound.** Mark the particles initially near a point $a$ and observe their density at resolution $r$. The operator estimate makes this density almost uniform for **every** $a$. A unit mass spread evenly over area $r^2$ has density $r^{-2}$ and log density $2\log(1/r)$. This suggests averaging the log density against the mark itself. Taking all initial centers together lets us bound how fast that average changes.

Use a positive smooth averaging kernel $K=K_r$ of integral one. For an explicit choice, on the torus normalize $(1+(\sin^2\pi x+\sin^2\pi y)/r^2)^{-2}$ to have integral one, where $0<r<1/8$. On the centered unit square, $2|x|\le|\sin\pi x|\le\pi|x|$. Thus $K(u)$ is bounded above and below by constant multiples of $r^{-2}(1+|u|^2/r^2)^{-2}$, by radial integration. In particular,
$$
K\ge c r^{-2}\ \text{on } |u|\le2r,\quad
\int |u|K(u)\,du\le Cr,\quad
|\nabla K|\le CK/r,\quad \|K-1\|_{H^1}\le Cr^{-2}.
$$
The derivative bound follows by differentiating the displayed kernel, using $|\nabla(\sin^2\pi x+\sin^2\pi y)|\le2\pi(\sin^2\pi x+\sin^2\pi y)^{1/2}$. For the last bound use $\|K\|_2^2\le\|K\|_\infty\int K\le Cr^{-2}$.

Let $\rho_a(t,z)=K(X_t^{-1}(z)-a)$ be the transported mark. Its observed density is $p_a(t,x)=\int K(x-z)\rho_a(t,z)\,dz$. Each has integral one in space, and $\int\rho_a(t,z)\,da=\int p_a(t,x)\,da=1$. Positivity gives $|\nabla\log p_a|\le C/r$. Put $H(t)=\iint p_a\log p_a\,dx\,da$. Transport and integration by parts give
$$
H'(t)=\iiint \nabla\log p_a(t,x)\cdot
  [b(t,z)-b(t,x)]K(x-z)\rho_a(t,z)\,dz\,dx\,da .
$$
Indeed $\partial_t p_a=-\operatorname{div}_x\int K(x-z)b(t,z)\rho_a(t,z)\,dz$. The subtracted term integrates to zero since $\int p_a\nabla\log p_a\,da=\nabla\int p_a\,da=0$. Integrate first in $a$ after taking absolute values. With $u$ the centered representative of $x-z$, the fundamental theorem of calculus on each segment gives
$$
|H'(t)|\le \frac C r\int K(u)\int|b(t,x-u)-b(t,x)|\,dx\,du
\le \frac C r\int |u|K(u)\,du\int|D_xb(t,x)|\,dx .
$$
Consequently $|H(1)-H(0)|\le C\mathcal A(b)$.

Initially $p_a(0,x)\ge c/r^2$ for $|x-a|\le r$, by integrating over $|z-a|\le r$. These disks give $H(0)\ge c\log(1/r)-C$, since $s\log s\ge-1/e$ everywhere. At time one, test the operator estimate with $K(\cdot-a)-1$ and $K(x-\cdot)-1$. Their correlation is exactly $p_a(1,x)-1$. Hence $|p_a(1,x)-1|\le C\varepsilon r^{-4}$. With $r=\varepsilon^{1/5}$, every $p_a(1,x)\le2$ for small $\varepsilon$, giving $H(1)\le\log 2$. The entropy lost between these two times costs at least $cL-C$.

**Matching upper bound.** The baker's map
$$
D(x,y)=\big(2x-i,(i+y)/2\big),\qquad i=\lfloor2x\rfloor ,
$$
doubles width, halves height and stacks the two halves. It costs $O(1)$ to realize it smoothly off an arbitrarily small area. Indeed, first turn the unit square by $(x,y)\mapsto(1-y,x)$, then turn each horizontal half-rectangle clockwise in its rescaled square coordinates. The second map sends $(u,i/2+v)$ to $(2v,i/2+(1-u)/2)$, giving exactly $D$. Section 3 applies to all three turns.

Set $r=2^{-m}$ and divide the torus into squares of side $r$. For any two such squares $P,Q$, $D^m(P)$ is a full horizontal strip of height $r^2$, and $D^{-m}(Q)$ is a full vertical strip of width $r^2$. At each step the dyadic rectangle lies in one branch until its expanding side reaches length one. Thus
$$
|D^{2m}(P)\cap Q|=|D^m(P)\cap D^{-m}(Q)|=r^4=|P||Q|.
$$
This is the dyadic rectangle identity for the baker's map. [Elgindi and Zlatoš, Lemma 2.2, Remark 2, and (2.2)](https://mathweb.ucsd.edu/~zlatos/Papers/universal_mixer_6.pdf).

Write $f_r,g_r$ for the square averages of $f,g$. Cauchy–Schwarz gives $\|f_r\|_\infty\le r^{-1}\|f\|_2$ and $\|f_r\|_2\le\|f\|_2$. The square Poincaré estimate used here takes the form
$$
\|f-f_r\|_2^2\le r^{-2}\int_{[-r,r]^2}\|f(\cdot+u)-f\|_2^2\,du
\le Cr^2\|\nabla f\|_2^2 .
$$
The first inequality averages pairs of points in the same square. The second uses the segment bound $\|f(\cdot+u)-f\|_2\le |u|\|\nabla f\|_2$. All these estimates extend from smooth functions by completion in $H^1$. [Square Poincaré inequality, §1, (2)–(4)](https://www.heldermann-verlag.de/jca/jca20/jca1206_b.pdf).

Smooth the $2m$ steps with total exceptional area $\eta=r^3$, obtaining an area-preserving $Y$ of cost $O(m)$. In $\int f(g\circ Y)$ replacing $f,g$ by their averages costs at most $Cr\|f\|_{H^1}\|g\|_{H^1}$ by area preservation. Replacing $Y$ by $D^{2m}$ in the averaged correlation costs at most $2\eta r^{-2}\|f\|_2\|g\|_2$. The resulting correlation is $(\int f)(\int g)=0$ by the rectangle identity. Choose $m=\lceil\log_2(C'/\varepsilon)\rceil$ with $C'$ large enough. This proves the claimed estimate for all data with one smooth $Y$.

## 5. A lower bound for turns and vertical shears

**Optimality [PROVED].** Fix $0<\kappa<1/2$. Suppose a finite composition $\Phi$ of the turns and vertical shears of §1 sends $A_1$ to within area $\kappa/8$ in symmetric difference of a set that has at least a fraction $\kappa$ of each color in every $\varepsilon$-disk. If the turns cost $\rho$ and the shears cost $\sigma$, then
$$
c\kappa L\le \sigma+(1+\log L)\rho
$$
for all sufficiently large $L$. The discrete construction in §2 meets the disk condition by the chord estimate of §1 with $\eta=0$. Thus the optimal total cost has order $L/\log L$ for fixed $\kappa$. [Bou-Rabee and Cooperman, *Mixing by turns and shears*, Theorem 1, for the original bound](../../../proofs/turns-and-shears.pdf).

Choose $z$ uniformly on the torus and $w$ uniformly in the disk of radius $\varepsilon$ about $z$. Each point is uniform and stays uniform as we run the composition backward. With probability at least $\kappa/4-\kappa/8=\kappa/8$, the inverse image of $z$ lies at height in $[1/8,3/8]$ and that of $w$ lies outside $A_1$. Indeed the first condition has probability $1/4$, and at least a fraction $\kappa$ of each disk is outside the comparison set. The probability that $w$ is in the symmetric difference is at most $\kappa/8$.

For the moving pair let $d_x,d_y$ be their two circle distances. Weight the horizontal distance by $\lambda=1+L$ and follow
$$
D=\max(\varepsilon,\lambda d_x,d_y).
$$
On the event just found, $D$ starts at most $\lambda\varepsilon$ and ends at least $1/8$. The sum of the positive increases of $\log D$, averaged over all pairs, is therefore at least $(\kappa/8)\log(1/(8\lambda\varepsilon))$.

**A shear.** Write $V=\operatorname{Var}(g)$ and $V_x(t)=\operatorname{Var}_{[x-t,x+t]}g$ on the periodic lift. Since $x$ is uniform, $\mathbb E V_x(t)=2tV$. Indeed the accumulated variation $F$ satisfies $V_x(t)=F(x+t)-F(x-t)$ and $F(x)-xV$ is periodic. A shear fixes the horizontal coordinates $x,x'$. The positive increase of $\log D$ is at most $|g(x)-g(x')|/D$. Put $a=\varepsilon/\lambda$ and $m=\max(a,d_x)$, so $D\ge\lambda m$. Using $1/m=2+\int_m^{1/2}dt/t^2$ and $|g(x)-g(x')|\le V_x(t)$ for $t\ge d_x$ gives
$$
\mathbb E\frac{|g(x)-g(x')|}{D}
\le\frac1\lambda\left(2V+\int_a^{1/2}\frac{\mathbb E V_x(t)}{t^2}\,dt\right)
=\frac{2V}{\lambda}\left(1+\log\frac{\lambda}{2\varepsilon}\right)\le CV .
$$

**A turn.** Let $s$ be the longer side of the rectangle $Z$. If both points are outside, nothing moves. If both are inside, their maximum coordinate distance is preserved, so $D$ increases by a factor at most $\lambda$. If just $u$ is inside, its distance $\delta$ to the nearest edge in the lifted rectangle bounds the initial maximum coordinate distance from below. Its own displacement in that distance is at most $s$. The factor of increase is therefore at most $\lambda(1+s/\delta)$. Since either point is uniform, the average positive increase of $\log D$ is at most
$$
2|Z|\log\lambda+2\int_Z\log(1+s/\delta(u))\,du
\le Cs^2(1+\log\lambda).
$$
For the integral, bound the logarithm by the sum of the four logarithms formed with the individual edge distances. Each contributes at most $s\int_0^s\log(1+s/t)\,dt=2s^2\log 2$.

Inverses have the same costs. Summing the two estimates and using $\log(1/(8\lambda\varepsilon))\ge L/2$ for large $L$ proves the lower bound. Allowing horizontal shears also gives the same optimal order. [Bou-Rabee and Cooperman, *Mixing by turns and shears in two directions*, Theorem 1](../../../proofs/turns-and-shears-two-directions.pdf).

*The typeset draft occupies eight US-letter pages, including the three figures, in 12-point type.*

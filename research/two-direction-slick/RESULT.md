# A lower bound when the horizontal strips have controlled motion

I did not find a one-page proof for unrestricted horizontal and vertical shifts. The argument below gives the sharp rate with arbitrarily many changes of direction under either of two hypotheses on the horizontal strips. The missing estimate concerns crossings at different times. The unrestricted theorem has a longer proof. [Two-direction paper, Theorem 1](../../proofs/turns-and-shears-two-directions.tex)

**Partial theorem.** On the unit torus let $A=\{0\le x_2<1/2\}$, let $L=\log(1/\varepsilon)\ge16$, and let $M$ be the total cost of a finite word $\Phi$ of square quarter turns and horizontal and vertical strip shifts, at costs $s^2$ and $2s$, respectively. Use either hypothesis below.

- $1/\varepsilon$ is an integer and $\Phi(A)=\{0\le x_2\bmod\varepsilon<\varepsilon/2\}$. Set $p=1/4$.
- $0<\kappa<1/2$ and $|\Phi(A)\triangle E|\le\kappa/8$, where $\kappa|B|\le|E\cap B|\le(1-\kappa)|B|$ for every ball of radius $\varepsilon$. Set $p=\kappa/8$.

List the height intervals $I_1,\ldots,I_n$ of the horizontal shifts in order. Put $T=\sum_{j<n}\min(t_j,1-t_j)$, where $t_j=|I_j\triangle I_{j+1}|$ and $|\cdot|$ here denotes circle length. Let $m$ be the number of distinct endpoints of these intervals. For an absolute $c>0$,

$$
M+T\ \ge\ c p\frac{L}{\log L},
\qquad
(1+m)M\ \ge\ c p\frac{L}{\log L}.
$$

In particular the requested bound holds if $T\le KM$ or $m\le K$, with constant $cp/(1+K)$. A monotone sweep of a strip edge can use arbitrarily many distinct positions at bounded $T$.

**Proof.** *We show that a close pair must separate.* Take $y$ uniform and take $z=y+(0,\varepsilon/2)$ for stripes, or $z$ uniform in $B_\varepsilon(y)$ for mixing. Both points remain uniform during the inverse word. With probability at least $p$, $\Phi^{-1}y$ has height in $[1/8,3/8]$ and $\Phi^{-1}z\notin A$. For stripes the two points have opposite colors. For mixing, the core has area $1/4$, the conditional probability of $z\notin E$ is at least $\kappa$, and the **unconditional** probability of $z\in\Phi(A)\setminus E$ is at most $\kappa/8$.

*We show that horizontal shifts are cheap with a weight chosen using the current strip.* Write $d_i$ for the coordinate circle distances and $b=1+L$. Use $d_H=\max(\varepsilon,d_2,d_1/b)$ when the heights have different labels, and $d_V=\max(\varepsilon,d_1,d_2/b)$ otherwise. Start with the first horizontal interval of the inverse word (empty if none). Label heights by membership and change the interval just before each subsequent horizontal shift. For the second inequality use the fixed partition cut out by all $m$ endpoints. A strip splits a pair if it contains exactly one point. A horizontal shift by $s$ splits only pairs using $d_H$. Then $d_2$ is at least the distance $u$ from $y_2$ to the nearer strip edge, so the log gain is at most $s/[b\max(\varepsilon,u)]$. The density of $u$ is at most four, giving expected gain $O(s)$. The same estimate holds for a vertical shift on pairs using $d_V$ before the shift, with this choice held fixed.

*We show that a vertical shift is cheap also on pairs using $d_H$.* Let $k$ be the number of current label boundaries, at most two for a moving interval. If the shift splits such a pair, $d_1\ge u$ for the distance from $y_1$ to its nearer strip edge, and $d_2\ge v$ for the distance from $y_2$ to the nearest label boundary. The two distances are independent because they use different coordinates of **one uniform point at the same time**. Their densities are at most $4$ and $2k$. The expected log gain with the old choice is thus at most

$$
8ks\int_0^{1/2}\!\int_0^{1/2}\frac{dv\,du}{\max(v,u/b)}
=4ks(2+\log b).
$$

A label can change during the shift only if an endpoint passes a label boundary, an event of probability at most $2ks$ for the pair. Switching distances costs at most $\log b$. Changing the reference interval from $I_j$ to $I_{j+1}$ costs at most $2\min(t_j,1-t_j)\log b$ in expectation, since complementing all labels preserves the choice. With no label boundaries the $d_H$ case is empty.

*We show that the gains give both bounds.* Put $D=\max(\varepsilon,d_1,d_2)$, so both choices lie in $[D/b,D]$. A turn preserves $D$ if both points turn. If only one turns, its depth $a$ in the square is at most its Euclidean distance to the other point, and $D$ grows by a factor at most $1+3s/a$. The hit probability is at most $2s^2$ and the depth term integrates to at most $8s\int_0^s\log(1+3s/a)\,da=O(s^2)$. Thus the expected log gain, including any change of weight, is $O(s^2\log b)$. The starting separation is $\varepsilon$, the final separation is always at least $\varepsilon$ and is at least $1/(8b)$ on the event above. Summing gives $p(L-\log(8b))\le C(M+T)\log b$, or $C(1+m)M\log b$ with fixed labels. Reversing the word preserves $T$, and $L-\log(8b)\ge L/2$. $\square$

## Where the restriction enters

**Changing the reference strip.** The proof pays for changing a label even when the next shift has tiny amplitude. For example, alternate $n$ horizontal shifts on disjoint quarter-circle intervals near heights $0$ and $1/2$, interleaving vertical shifts. Give every shift amplitude $1/n$. The cost is bounded by $4$ and $T=(n-1)/2$. Small distinct perturbations of the intervals within each of the two clusters also make $m$ grow. The fixed-partition estimate loses $m$ when a vertical displacement can cross any of its boundaries.

**Trying to multiply edge-crossing probabilities.** Here is an exact example with actual strip shifts. Choose $n\ge4$ and $nr<1/4$. Start with a uniform point $u$ and its partner $u+(r,0)$. Shift the column $[r,2r)$ up by $r$. Next translate row $[kr,(k+1)r)$ right by $kr$ for $0\le k<n$, then translate column $[kr,(k+1)r)$ down by $kr$ for the same $k$. Each of these last two maps takes $n-1$ shifts of amplitude $r$ on nested intervals $[ir,nr)$, $1\le i<n$. Finally shift row $[0,r)$ right by $r$.

Take $u=(a,jr+b)$ with $0\le a,b<r$ and $0\le j\le n-3$. The first shift separates the pair across its edge and leaves it in rows $j,j+1$. The row translations put it in columns $j,j+2$. The column translations give heights $b,b-r$ modulo one, so the last shift also separates it across its edge. Each transverse separation at the corresponding test is exactly $r$. The joint crossing probability is at least $(n-2)r^2$, although each single crossing event **with transverse separation $r$** has probability at most $4r$. The total cost is $4nr$, which tends to zero for $r=n^{-2}$ as $n\to\infty$. Thus the same-time calculation in the proof cannot be applied to two prescribed times. The area lemma uses the total vertical and horizontal costs of the intervening block. [Two-direction paper, Lemma 3 and its application](../../proofs/turns-and-shears-two-directions.tex)

More generally, any step profile with $g(0)=0$ is a sum $\sum_i\Delta_i\mathbf 1_{[a_i,1)}$ over its jumps in $(0,1)$. Those nested strip shifts cost $2\sum_i|\Delta_i|\le2\operatorname{TV}(g)$.

## Other approaches

**Combining consecutive parallel shifts.** Let $\rho,\sigma$ be total turn and shift costs. Group consecutive parallel shifts with no intervening turn into runs of costs $v_i>0$. A second partial bound is

$$
p(L-\log 8)\le C\left[\rho+\sum_i v_i\bigl(1+\log^+(1/v_i)\bigr)\right].
$$

Indeed a run has a single step profile with absolute jump measure $\nu$ of total mass at most $v_i$. Its unweighted log gain is at most $\log(1+U(x))$, where $x$ is the transverse coordinate of the first point and $U(x)=\sup_{0<t\le1/2}\nu([x-t,x+t])/t$. Take $t$ equal to the transverse separation whenever it is positive. The set $U>h$ has length at most $Cv_i/h$ because disjoint witnessing intervals cover it after tripling (select longest first in a finite cover), and their radii sum to at most $v_i/h$. Integrating $\min(1,Cv_i/(e^t-1))$ over $t>0$ gives the stated run cost. Use the turn estimate for $D$ alone and the same close pairs. If there are $R$ runs, the sum is at most $\sigma[1+\log(1+R/\sigma)]$ by Jensen's inequality. This gives the sharp rate when $R/\sigma\le L^a$ for fixed $a$ and $\sigma>0$. Alternating $2n$ shifts of cost $1/n$ makes the sum $2(1+\log n)$ at cost $2$.

The logarithm for a small shift occurs even with uniform marginals. On the torus take $y=(t,u)$ uniform and $z=(-t,u-2t)$. This linear map preserves area. Shift $[0,1/2)$ vertically by $s=\varepsilon$. For $\varepsilon\le t\le1/8$ the unweighted distance grows from $2t$ to $2t+s$. Its expected positive log gain is at least $\int_\varepsilon^{1/8}s/(4t)\,dt$.

**Simulating a horizontal shift.** In a word of vertical shifts and turns, every point whose first coordinate changes must visit a turning square. The area of all such points is at most the sum of the turn areas. Translating a horizontal strip of width $1/2$ by any $0<s<1/2$ therefore requires turn cost at least $1/2$ to reproduce the map. This rules out an $O(s)$ simulation of each move.

**Keeping monochromatic rectangles.** A vertical shift crossing a rectangle of width $w$ can shorten its full-width inscribed rectangle by the amplitude. Shift each strip $[i/n,1)$ up by $1/n$, $1\le i<n$. Every square of width $k/n$ with horizontal projection inside $[1/4,3/4]$ and endpoints off the grid meets $k$ cuts. Retaining its whole width at each cut uses up its entire height. This happens at all dyadic $k\le n/4$ at total cost less than two.

**Distance to the color boundary.** A square of side $s$ centered at the origin gives an explicit loss for this approach. Turn it once in $A$. For a point $(x,h)$ with $1/8<h<3/16$ and $|x|<\sqrt{s}/8$, the old boundary distance was $h$. The new boundary contains $(0,s/2)$, so the new distance is at most $\sqrt{x^2+(h-s/2)^2}\le h-s/4$ for small $s$. The log inverse distance gains at least $cs$ on area $c\sqrt{s}$. A decrease is possible only in $|x|\le s/2$ for particles whose old nearest boundary was at height zero. At heights $h\ge s$ an unchanged point of that boundary is within distance $\sqrt{h^2+s^2}$, so the integrated loss is at most $Cs\int_s^{1/4}s^2/h^2\,dh$. At $h<s$ it is at most $s\int_0^s\log(1/h)\,dh$, including the particles that turn. Thus even the signed gain over the transported lower half is at least $cs^{3/2}-Cs^2(1+|\log s|)$. Taking $\varepsilon=s^2$ rules out a per-turn bound $Cs^2\log L$ for this energy.

**Charging turns to the nearest point of the opposite color.** This gives a weaker unconditional bound

$$
pL\le C\bigl(1+\rho+\sigma+\rho\sigma/p\bigr).
$$

Here is the argument. Give each point a penalty starting at zero. At a turn add $q=\lceil\log(1+3s/a)\rceil$ to each point inside the square at depth $a$, and zero elsewhere. The preceding square integral bounds the mean total penalty by $C_0\rho$. For Euclidean torus distance truncated below at $\varepsilon$, a turn's log **decrease** is at most the sum of the two charges, by applying the square estimate to the inverse turn. Depth is preserved inside the square.

Keep points of $A^c$ with total penalty at most $K=1+\lceil2C_0\rho/p\rceil$, discarding area at most $p/2$. At their final positions select one of them per occupied grid square of diameter at most $\varepsilon$. Follow these finitely many points through the forward word. At a point $x$ from the core of $A$, track the maximum of zero and

$$
\log\frac1{\max(\varepsilon,|x-z|)}-j(z)
$$

over the selected points $z$, with $x,z$ at their current positions and $j(z)$ the penalty incurred so far. A turn increases this maximum by at most $q(x)$, since $z$ pays its own charge. In a shift there are at most $K+1$ penalty values. For each value only the nearest point of that class matters.

For completeness, one class costs $Cs$ per shift in the integral of the positive log decrease of nearest distance. Slide a vertical strip at unit speed for time $s$. Only a nearest point across a strip edge contributes. Fix an edge, a side, and the height of the query. Let $t$ be its horizontal distance to the edge and $a$ the distance from the point on the edge at this height to the nearest class point lifted into the far half-plane. A nearest point across this edge, at distance $d$, has $t^2+a^2\le d^2\le(t+a)^2$ by horizontal projection and the triangle inequality. Its vertical offset is at most $\sqrt{a^2+2at}$. The positive log-decrease rate is therefore at most $\sqrt{a^2+2at}/(a^2+t^2)$. Its integral in $t$ is bounded by an absolute constant by substituting $t=au$ (at $a=0$ the offset vanishes). Integrate over heights and time, and sum over the two edges and sides. The query density is at most one throughout. Interchanging coordinates handles a horizontal strip. This is the nearest-point argument of [Cooperman, §2](https://arxiv.org/pdf/2206.14239).

The initial maximum on the core is at most $\log 8$. On the close-pair event of the theorem, discarding the expensive partners leaves probability at least $p/2$. There the final query lies within $2\varepsilon$ of a selected point and its maximum is at least $L-\log 2-K$. Hence $(p/2)(L-\log 2-K)\le C[1+\rho+(K+1)\sigma]$, as claimed. For fixed $p$ this gives the sharp rate if either $\rho$ or $\sigma$ is $O(\log L)$. Charging a shift once for every penalty class produces the product $\rho\sigma/p$, which permits both costs to be of order $\sqrt L$. A moving-disk proof of the bilinear bound appears in the [project notes, Theorem 5.8](../optimal-rate/research.md).

## Checks and remaining question

I reread the pair argument in the inverse order, checking the change of label during a vertical shift separately from the change of reference between horizontal shifts. The disk argument subtracts the area error only after averaging over both points. With no horizontal shifts it uses the vertical weighting throughout, as in [Section 3 of the paper](../../paper/bressan.tex). In the crossing example the row and column indices stay between $0$ and $n-1$, even at $j=n-3$, and the negative final height wraps to $[1-r,1)$.

As a check on the crossing count, on the grid of mesh $r=n^{-2}$ exact enumeration gives $3,6,14$ starting cells with both crossings and transverse separation $r$ for $n=5,8,16$. Each cell has area $r^2$. The calculation in cell indices is reproducible here.

```python
for n in (5, 8, 16):
    N = n * n

    def final_row(x, y):
        y = (y + (x == 1)) % N
        x = (x + (y if y < n else 0)) % N
        return (y - (x if x < n else 0)) % N

    count = sum(
        {final_row(x, y), final_row(x + 1, y)} in ({0, 1}, {0, N - 1})
        for x in (0, 1)
        for y in range(N)
    )
    print(n, count)
```

The missing step for the full result is to control the changes of weighting when both families use arbitrarily many moving edges, or to replace that charge by a cost estimate for crossings at different times.

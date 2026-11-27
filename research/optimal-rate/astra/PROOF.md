# Missed columns of rows under half-plane shifts

Let $P$ be a finite composition of the half-plane unit shifts on $\mathbb Z^2$, with $L_V$ vertical steps and $L_H$ horizontal steps of either sign. Write $P=(X^1,X^2)$. Then

$$
                   \#\mathrm{empty}_{\rm row}(P)\le 37 L_V L_H.       \tag{1}
$$

Here the count is the number of pairs $(q,r)\in\mathbb Z^2$ for which no $p\in\mathbb Z$ has $X^1(p,r)=q$. Interchanging coordinates gives the column estimate. We also prove the torus and smooth-flow bounds, including the record integral.

The proof parametrizes candidate orbits by two auxiliary coordinates. In that plane each vertical cut has a nonincreasing graph and each horizontal cut has a nondecreasing graph. Their crossing locations are chosen simultaneously for the whole word. This makes the total Jacobian contribution from the crossings exactly the product of the two costs.

Work first on $\mathbb R^2$. Allow vertical shifts of size $\delta_i s_i$ on $x\ge a_i$ and horizontal shifts of size $\epsilon_j t_j$ on $y\ge b_j$, fixing the complementary half-plane in each case, where $s_i,t_j>0$ and $\delta_i,\epsilon_j\in\{-1,1\}$. Indices are times, so $i<j$ means that the vertical step precedes the horizontal one. Put $V=\sum_i s_i$, $H=\sum_j t_j$. If either is zero, every row projects by a translation and so does every column. Assume both are positive.

Write $f_r(p)=X^1(p,r)$. Call $p$ an **ordered preimage** of $q$ if $f_r(p)=q$, $f_r(p')<q$ for all $p'<p$, and $f_r(p')>q$ for all $p'>p$. We will prove

$$
\begin{aligned}
 |\{(q,r):q\notin f_r(\mathbb R)\}|&\le 37 VH,\\
 |\{(q,r):q\text{ has no ordered preimage in row }r\}|&\le 2200 VH .
\end{aligned}                                                       \tag{2}
$$

Bars denote Lebesgue measure. A finite word acts by translations on a finite partition into axis-parallel rectangles. The sets in (2) are measurable by checking the defining inequalities on the finitely many intervals of translation in each row strip.

## 1. Equations with an initial row and a final column prescribed

Let $A_i,B_j$ be the decisions to shift at the cuts. For prescribed mixed coordinates $q,r$ the equations are

$$
 A_i={\bf1}\!\left[q-\sum_{j>i}\epsilon_j t_j B_j\ge a_i\right],
 \qquad B_j={\bf1}\!\left[r+\sum_{i<j}\delta_i s_i A_i\ge b_j\right]. \tag{3}
$$

The first coordinate before a vertical step is obtained by subtracting future horizontal increments from $q$. The second coordinate before a horizontal step is obtained by adding past vertical increments to $r$. Conversely any binary solution gives an orbit starting at $(q-\sum_j\epsilon_j t_j B_j,r)$, by checking the steps in time order.

Introduce parameters $u,v$ and write

$$
 q=u+\sum_j t_jB_j,\quad r=v-\sum_i s_iA_i,\quad
 c_{ij}=t_j(1-\epsilon_j{\bf1}_{i<j}),\quad d_{ji}=s_i(1-\delta_i{\bf1}_{i<j}).
 \tag{4}
$$

The tested coordinates in (3) become

$$
 x_i=u+\sum_j c_{ij}B_j,\qquad y_j=v-\sum_i d_{ji}A_i .             \tag{5}
$$

In particular $0\le c_{ij}\le 2t_j$ and $0\le d_{ji}\le2s_i$. We construct decisions in the parameter plane and bound the area where they fail.

## 2. Graphs representing the cuts

Fix $\eta>0$. Let $S(z)$ be zero for $z\le-\eta$, one for $z\ge\eta$, and affine between these points. There exist bounded piecewise affine functions $F_i(v)$, nonincreasing, and $G_j(u)$, nondecreasing, with unique mutual crossings $(U_{ij},W_{ij})$ satisfying

$$
\begin{aligned}
 F_i(v)&=a_i-\sum_j c_{ij}S(v-W_{ij}),&
 G_j(u)&=b_j+\sum_i d_{ji}S(u-U_{ij}),\\
 U_{ij}&=F_i(W_{ij}),& W_{ij}&=G_j(U_{ij}).
\end{aligned}                                                       \tag{6}
$$

To obtain them, use tentative centers in the compact box with factors $[a_i-\sum_j c_{ij},a_i]$ for $U_{ij}$ and $[b_j,b_j+\sum_i d_{ji}]$ for $W_{ij}$. Form the graphs from the first line of (6), then replace all centers by the crossings. Each crossing is unique because $v-G_j(F_i(v))$ increases by at least the increase in $v$ and tends to opposite infinities at the two ends. The new centers lie in the box. The operation is continuous. Indeed converging tentative centers give uniformly converging graphs, and every subsequential limit of the new centers solves the limiting crossing equations, which have unique solutions. Brouwer's fixed point theorem on a compact convex box gives (6), omitting singleton factors if necessary. We also use this theorem below for surjectivity. [Brouwer, *Über Abbildung von Mannigfaltigkeiten*, Math. Ann. **71** (1911), Satz 4](https://doi.org/10.1007/BF01456931).

Define the proposed decisions and their weighted sums by

$$
 A_i(u,v)=S(u-F_i(v)),\qquad B_j(u,v)=S(v-G_j(u)),\qquad
 A=\sum_i s_iA_i,\quad B=\sum_j t_j B_j .
$$

These functions have $A_u,A_v,B_v\ge0$ and $B_u\le0$ almost everywhere. Integrating over $\mathbb R^2$ gives

$$
 T=\int A_v=\sum_{ij}s_i c_{ij}\le2VH,\quad
 S_0=\int(-B_u)=\sum_{ij}t_j d_{ji}\le2VH,\quad
 I=\int(A_u B_v-A_v B_u)=VH .                                      \tag{7}
$$

For the first identity integrate $S'(u-F_i(v))$ in $u$ and then integrate $-F_i'$ in $v$. For the second integrate first in $v$. For the third, for each $i,j$ the map $(u,v)\mapsto (u-F_i(v),v-G_j(u))$ is bijective. For any prescribed right sides the same strictly increasing scalar equation as for a crossing, with shifted graphs, gives its inverse. Its determinant $1-F_i'G_j'$ is at least one. The change-of-variables formula for this injective Lipschitz map (Evans and Gariepy, revised ed., §3.3, Theorem 3.9) gives

$$
 \int\big((A_i)_u(B_j)_v-(A_i)_v(B_j)_u\big)=\left(\int S'\right)^2=1 .
$$

All these maps are Lipschitz for fixed word and $\eta$. We use the area formula, including $|D(E)|\le\int_E|\det D'|$ for a Lipschitz map $D$ of the plane, as in Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed., §3.3, Theorem 3.8.

## 3. The exceptional sets for existence

Let $\mathcal M_u,\mathcal M_v$ be the one-dimensional uncentered Hardy–Littlewood maximal operators in the indicated coordinate. We use $|\{\mathcal M g\ge\lambda\}|\le 2\|g\|_1/\lambda$ on the line for $g\ge0$. The uncentered operator satisfies $\mathcal M g=\max(\mathcal M^+g,\mathcal M^-g)$ because each two-sided interval average is a convex combination of the one-sided averages at the point. Apply the one-sided weak inequalities from Riesz's rising sun lemma, taking thresholds increasing to $\lambda$ for the non-strict superlevel set. We integrate line estimates in the other variable. [Riesz, *Sur un théorème de maximum de MM. Hardy et Littlewood*, J. London Math. Soc. **7** (1932), 10–13](https://doi.org/10.1112/jlms/s1-7.1.10).

Remove the set

$$
 D_0=\{\mathcal M_u(-B_u)\ge1/4\}\ \cup\ \{\mathcal M_v A_v\ge1/4\}.
$$

Its area is at most $8(T+S_0)\le32VH$. For all applicable indices also remove the strips

$$
 |u-F_i(v)|\le\eta,\quad |v-G_j(u)|\le\eta,\quad
 |v-W_{ij}|\le\eta,\quad |u-U_{ij}|\le\eta .                        \tag{8}
$$

Their combined area in any fixed bounded box tends to zero with $\eta$, uniformly in the centers, since each strip has section width $2\eta$ in the displayed coordinate. Derivative and slice identities may discard null sets throughout.

Outside (8) all proposed decisions are binary. Further, at the vertical front we have

$$
 F_i(v)+\sum_j c_{ij}B_j(F_i(v),v)=a_i.                              \tag{9}
$$

In fact $v-G_j(F_i(v))$ has the sign of $v-W_{ij}$ and absolute value at least $|v-W_{ij}|$. Both ramps give the same endpoint value there. The identical comparison of $u-F_i(G_j(u))$ to $u-U_{ij}$ gives

$$
 G_j(u)-\sum_i d_{ji} A_i(u,G_j(u))=b_j .
$$

Only the corresponding straight strips in (8) are needed for these two identities.

Use (5) at $(u,v)$ to compute $x_i,y_j$. The difference between $x_i-a_i$ and $u-F_i(v)$ has absolute value at most twice the integral of $-B_u$ over the horizontal segment from the front to $u$, by (9) and $c_{ij}\le2t_j$. Outside $D_0$ this is at most $|u-F_i(v)|/2$. The vertical comparison gives the same statement for $y_j-b_j$ and $v-G_j(u)$. Thus all signs are correct, with margins

$$
 |x_i-a_i|\ge\tfrac12|u-F_i(v)|,\qquad
 |y_j-b_j|\ge\tfrac12|v-G_j(u)|.                                    \tag{10}
$$

Equations (3)–(5) now give a true orbit with mixed data

$$
                         D(u,v)=(u+B(u,v),v-A(u,v)).
$$

The map $D$ is onto. For target $(q,r)$ the map $(u,v)\mapsto(q-B(u,v),r+A(u,v))$ sends $[q-H,q]\times[r,r+V]$ into itself and has a fixed point. These displacement bounds put all preimages of a bounded target box in a bounded parameter box independent of $\eta$. Since $-B_u,A_v,A_uB_v-A_vB_u\ge0$, the determinant satisfies

$$
 |\det D'|=|1+B_u-A_v+(A_uB_v-A_vB_u)|
 \le 1+(-B_u)+A_v+(A_uB_v-A_vB_u).
$$

The area formula and (7) give

$$
 |D(E)|\le |E|+S_0+T+I\le |E|+5VH .                                \tag{11}
$$

Every missing query in a bounded target box belongs to the image of the exceptional parameter set in the corresponding bounded parameter box. Applying (11) to this set gives a bound of $32VH+5VH$ plus the area of (8) in the parameter box. Send $\eta$ to zero and exhaust the target plane to prove the first inequality of (2).

For integer cuts and unit shifts the fractional parts of both coordinates are preserved. A unit square $[q,q+1)\times[r,r+1)$ in mixed coordinates is missed precisely when lattice row $r$ misses integer column $q$. Its area is one. This proves (1). The conservation identity of Theorem 19.2(1) in the supplied discrete notes further gives $\|M^{\rm row}-1\|_1\le75 L_V L_H$, since the absolute signed defect is at most $L_V L_H$.

## 4. Control of reversed order

We first prove an area estimate for the two functions $A,B$. Fix $k>0$. Consider points with some $l,h>0$ such that

$$
 h\le k[A(u+l,v)-A(u,v)],\qquad l\le k[B(u,v+h)-B(u,v)].            \tag{12}
$$

The witness set is Borel. Intersect its defining inequalities with $|u|,|v|\le n$ and $1/n\le l,h\le n$. Continuity of $A,B$ makes this a compact set in four variables, and the countable union of its projections is the witness set. Its area is at most

$$
                    4k(T+2kI)+16k S_0 .                             \tag{13}
$$

Put $K=2k$ and change variables to $(w,v)=(u-KB(u,v),v)$. Each horizontal map is strictly increasing, onto, with derivative at least one. Write $u=U(w,v)$. The change of variables is Lipschitz in both directions for fixed $\eta$ since $B$ is Lipschitz and $1-KB_u\ge1$. At fixed $w$, $U(w,s)$ is nondecreasing in $s$, as is $L_w(s)=A(U(w,s),s)$. The chain rule and change of variables give

$$
 \int L_w'(s)\,dw\,ds
 =\int\big[A_v(1-KB_u)+K A_u B_v\big]\,du\,dv=T+KI .
$$

If $U(w,v+2h)\ge u+l$, monotonicity of $A$ and (12) give $L_w(v+2h)-L_w(v)\ge h/k$. In $(w,v)$ coordinates the maximal inequality bounds the area of these points by $4k(T+KI)$. The original area is no larger.

Otherwise $U(w,s)<u+l$ for $v+h\le s\le v+2h$. On this interval

$$
 B(U(w,s),s)-B(u,v)=(U(w,s)-u)/K<l/K,\qquad B(u,s)-B(u,v)\ge l/k .
$$

Since $B$ decreases in $u$, $B(u,s)-B(u+l,s)\ge l/(2k)$. Thus the whole interval of $s$ lies over $u$ in the set $Y=\{\mathcal M_u(-B_u)\ge1/(2k)\}$. At $(u,v)$ the vertical maximal function of $\mathbf1_Y$ is at least $1/2$. The two maximal estimates give an area at most $4|Y|\le16k S_0$. This proves (13).

One may use either one-sided interval in each coordinate of (12), measuring the nonnegative increments in the primary coordinates of $A$ and $B$. To verify this, reflect any chosen axes to put the intervals in the positive directions. Change the sign of $A$ if $u$ was reflected and of $B$ if $v$ was reflected. The primary derivatives remain nonnegative. If exactly one axis was reflected, the cross derivatives switch signs. In that case interchange the axes and interchange the functions to restore $A_v\ge0$, $B_u\le0$. These operations preserve $I$ and preserve $T,S_0$ up to interchange. Boundedness suffices for the change of variables. For $k=6$, each choice costs at most $528 VH$ by (7).

Take $\eta$ smaller than every step size. At a parameter point already giving a true orbit by Section 3, let $p$ be its initial horizontal coordinate. Suppose some $p'<p$ in the same row has $f_r(p')\ge q$, or some $p'>p$ has $f_r(p')\le q$. Compare the actual binary decisions on the two orbits. Let $d$ be the sum of the sizes of the horizontal steps at which they differ and $e$ the analogous sum for vertical steps. At every time their horizontal coordinates differ by at most $d$ in absolute value. Indeed the horizontal difference starts and ends on opposite weak sides of zero and its total variation is at most $d$. Their vertical difference starts at zero and has total variation at most $e$. Both $d,e$ are positive. With $d=0$ horizontal order would be preserved, and $e=0$ gives equality of the horizontal decisions on the common vertical history.

Every differing vertical decision has $|x_i-a_i|\le d$ and every differing horizontal decision has $|y_j-b_j|\le e$. By (10) their fronts are within $2d$ horizontally and $2e$ vertically, respectively. Since $d,e>\eta$, the two-sided increments satisfy

$$
 e\le A(u+3d,v)-A(u-3d,v),\qquad d\le B(u,v+3e)-B(u,v-3e).
$$

In each increment choose a half accounting for at least half of its mass. This gives (12) in one of the four orientations with $l=3d$, $h=3e$, $k=6$. Off these four sets the preimage is ordered. Repeating the surjectivity and area argument (11), the area of queries having no ordered preimage is at most $(4\cdot528+32+5)VH<2200VH$. This completes (2).

## 5. Periodic words and the continuum bounds

Take the torus of period one in each spatial coordinate and use the lifts supplied by the shear word. First consider a finite word of shears with periodic step profiles, each with finitely many jumps and using its right-continuous representative. Let $V_{\rm per},H_{\rm per}$ be the sums of the variations per period of the corresponding profiles. Both estimates (2) hold **per unit square** with these costs. For the ordered-preimage test we compare all real inputs on the lifted row.

For an integer $n$ truncate each profile to zero outside $[-m,n+m)$, keeping its periodic extension inside. Choose an integer $m>3(1+D_x+D_y)$, where $D_x,D_y$ are the sums of the horizontal and vertical profile sup norms over the word. A truncated shear factors into successive half-plane shifts at its jumps, of sizes given by the signed jumps. Indeed its transverse coordinate is constant throughout this factorization. Its variation on the line is at most $(n+2m)$ times its per-period variation plus twice its sup norm. In particular the planar costs are bounded by $(n+2m)V_{\rm per}+2D_y$ and $(n+2m)H_{\rm per}+2D_x$.

In $[0,n)^2$ of mixed data the two words have exactly the same tests for absence of a preimage and absence of an ordered preimage. Any candidate input $p$ is within $D_x$ of $q$. Any input witnessing reversed order for such a candidate must also be in this interval, since horizontal displacement is bounded by $D_x$ for both words. All these orbits agree at the successive profile evaluations, by the choice of $m$ and the bounds $D_x,D_y$. The bad sets for the lifted periodic word are periodic in both query coordinates, so dividing (2) by $n^2$ and sending $n$ to infinity gives the assertion.

In particular, a unit interval shift on $\mathbb Z_N^2$ becomes a periodic step profile of jump variation at most $2/N$ after rescaling both coordinates by $N$. Empty area is the number of empty cells divided by $N^2$. Thus the sum of row and column empty counts is at most $296K_VK_H$ for $K_V,K_H$ unit interval shifts.

For the step word on the unit torus, the image measure under $(p,r)\mapsto(f_r(p),r)\bmod1$ has integer density, given almost everywhere by counting translated rectangles covering the target. It has mass one. Its negative discrepancy from Lebesgue measure is therefore exactly the missing area. With the probability convention $\|\mu-\lambda\|_{\rm TV}=\sup_E|\mu(E)-\lambda(E)|$ for equal-mass measures, the row bound is $37V_{\rm per}H_{\rm per}$.

For the record estimate take the lifted running maximum

$$
                         M_r(p)=\sup_{\xi\le p} f_r(\xi).
$$

It is nondecreasing, right-continuous, and $M_r(p+1)=M_r(p)+1$. On each row interval of translation its graph is the maximum of the earlier supremum and a line of slope one. Its a.e. slope is zero or one and its remaining derivative measure consists of positive jumps. Every open interval of levels skipped by a jump lacks an ordered preimage. Earlier points have values at most the lower endpoint, and at the jump a value at least the upper endpoint is already attained. The skipped intervals are disjoint on the lift and disjoint modulo one as the jumps range over one period, up to endpoints. Since $D_p(M_r-p)$ has total mass zero per period, half its total variation equals its positive mass, the sum of the jumps. It follows from the second bound in (2) per period that

$$
                  \frac12\int_{\mathbb T}|D_p(M_r-p)|(\mathbb T)\,dr
                         \le 2200 V_{\rm per}H_{\rm per}.             \tag{14}
$$

Finally let $b$ be the smooth shear flow in the question. Write its two components as $g_H(t,y)$ and $g_V(t,x)$, taking the inactive component to be zero. Its costs are $A_V=\int_0^1\int_{\mathbb T}|\partial_x g_V(t,x)|\,dx\,dt$ and $A_H=\int_0^1\int_{\mathbb T}|\partial_y g_H(t,y)|\,dy\,dt$. There are finite periodic step words whose lifted endpoint maps converge uniformly to its lifted time-one map, with $V_{\rm per}\le A_V$ and $H_{\rm per}\le A_H$ for every approximant. To see this, divide time into intervals of length at most $\tau$. On each interval apply a vertical and then a horizontal shear whose profiles are the respective time integrals. Their variations obey the claimed cost bounds by the triangle inequality. For an interval of length $s$, both the true map and this two-shear map differ from the starting point plus the time integral of the velocity at the starting point by at most $C_b s^2$. Indeed every evaluation point moves by at most $2s\sup|b|$ and the spatial Lipschitz constant of $b$ is bounded. The true interval maps have Lipschitz constants at most $\exp(s\sup\|D b\|)$. Telescoping the local errors yields uniform error $O_b(\tau)$, irrespective of switching within the intervals. For each finite word sample its smooth profiles on an increasingly fine periodic grid and use the values on left-closed cells. Their variation is at most the original variation. Their uniform approximation errors tend to zero, and comparison with the finite composition of the Lipschitz smooth shears gives uniform convergence of lifts. Choose the spatial mesh in each time approximation to make this last error tend to zero as well.

The row image measures converge weakly by uniform convergence. Total variation of a signed measure is lower semicontinuous for weak convergence on the compact torus, by its dual characterization against continuous functions (Rudin, *Real and Complex Analysis*, 3rd ed., Theorem 6.19). The row and column conclusions are

$$
           \|\nu_{\rm row}-{\rm Leb}\|_{\rm TV}+
           \|\nu_{\rm col}-{\rm Leb}\|_{\rm TV}\le 74 A_VA_H .        \tag{15}
$$

With the full variation norm the constant in (15) is $148$.

Uniform convergence of the lifted row maps implies uniform convergence of their running maxima, since taking the supremum is a contraction for the uniform norm. Variation on each row is lower semicontinuous under this convergence by the partition definition of variation. For the smooth flow $r\mapsto M_r-p$ is continuous in the uniform norm, so its variation is lower semicontinuous and measurable in $r$. For each approximating step word the row map and its running maximum are piecewise constant in the row parameter. Fatou's lemma in (14) therefore bounds the same expression for the smooth flow. For a smooth degree-one lift the running maximum is Lipschitz, with derivative zero off the contact set and equal to the row derivative almost everywhere on the contact set. These are the one-dimensional running-maximum identities in the supplied continuum notes, §24.1 immediately before Theorem 24.1. Hence half the variation in (14) is exactly $\int_{\{f_r=M_r\}\cap[0,1)}(f_r'-1)_+\,dp$ on each row, since $M_r-p$ is periodic. We obtain

$$
 \mathcal J_{\rm rec}^{\rm row}(X)\le2200A_VA_H,\qquad
 \mathcal J_{\rm rec}^{\rm col}(X)\le2200A_VA_H .                    \tag{16}
$$

## A preliminary approach

A subdivision of mixed query space also permits exact elimination of forced decisions in (3). For instance on a column interval of width $K L_H$, only vertical cuts within horizontal reach of the interval need be retained. Cuts near the boundary can occur in both adjacent restricted words. A randomly shifted grid incurs expected multiplicity $1+O(1/K)$ per level, which accumulates over repeated subdivisions. The crossings in (6) account for each vertical–horizontal pair once on the entire parameter plane.

## Reproducing the small-case checks

Run the following from the directory containing this proof. The scripts use the Python standard library and integer or rational arithmetic.

```sh
python3 -B scripts/check_core.py
python3 -B scripts/check_graphs.py
python3 -B scripts/check_area.py
python3 -B scripts/check_transfer.py
```

- The direct lattice computation recovers the $5$ empty and $2$ excess row cells of $P_2$, the counts for $P_R$ at $R=2,\ldots,7$, the single-step increases in (20.5) of the discrete notes for $2\le W,R\le4$, and the row/column counts $(11D,8D)$ of the periodic examples for $1\le D\le5$. It also checks the rectangle-restriction calculation from the preliminary approach.
- The graph check solves (6) over the rationals for 18 words, including unequal rational jump sizes. It substitutes every center into both crossing equations. It then tests (9), the slice comparisons giving (10), agreement with forward evaluation, and the two-sided increments for sampled reversed pairs.
- The area check subdivides a box containing the supports of the three integrands in (7) into polygons of affinity. Across five words and 441 polygons it integrates every pair determinant, checks the determinant and area budget in (11), and checks signed coverage at 25 targets per word. For three words it tests (13) in all four orientations, exercising the first alternative 2191 times and the second 260 times.
- The transfer check exhausts all 4681 words of length at most four with cuts in $\{0,2\}$, comparing (3) against forward evaluation on mixed words and checking the conservation law. In 80 further periodic words it compares the periodic and truncated maps and checks the inclusion of skipped record levels among levels without ordered preimages. It checks running maxima and variation on rational piecewise linear profiles and tests the time approximation on slabs straddling epoch boundaries.

The uniform estimates follow from the arguments in Sections 1–5.

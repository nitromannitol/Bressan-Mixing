# The sharp mixing-cost bound

**SHARP OPEN.** For the all-couplings assertion (S1), the missing uniform signed stretching estimate is (11). For mixing alone, (37) isolates the remaining term in a quadratic transport argument. At each time and matched mass, a fraction at most $1/(1+\log L)$ of the optimal pairs enters this term. Equations (33)–(36) bound every other contribution by $C A(1+\log L)$ for arbitrary smooth divergence-free flows. A different sufficient estimate is (28), on the probability of opposite colors at a single radius after unit cost. The sweeping construction attains the order proposed in (28) along a sequence. [Quadratic transport argument](#10-partial-quadratic-transport-of-opposite-colors) · [Single-radius argument](#9-a-unit-cost-flow-from-the-prescribed-initial-half) · [Dependencies and referee status](#11-dependencies-and-referee-status)

## 1. The quantity to be bounded

Give $\mathbb T^2=\mathbb R^2/\mathbb Z^2$ its quotient Euclidean distance $d$ and area measure $dz$ of mass one. Let $X_t$ be the flow from time zero of a smooth divergence-free velocity $b$ on $[0,1]\times\mathbb T^2$. Write

$$
A=\operatorname{cost}(b)=\int_0^1\int_{\mathbb T^2}|D_xb(t,z)|_F\,dz\,dt,\qquad
L=\log(1/\varepsilon),\qquad d_\varepsilon=\max(d,\varepsilon).
$$

The initial set is $A_1=\{(x,y):0\le y<1/2\}$. Mixing means that $|B_\varepsilon(z)\cap X_1(A_1)|/|B_\varepsilon(z)|\in[1/4,3/4]$ for every $z$. The target is an absolute $c>0$ such that $A\ge c L/\log L$ for all sufficiently small $\varepsilon$. For the reduction one takes $0<\varepsilon<1/16$ and a Borel probability $\mu$ on pairs $(u,v)$ with each marginal dominated by $dz$. Each marginal then equals $dz$. A positive measure of mass $m<1$ with the same domination can be extended to such a probability by adding $(dz-\mu_1)\otimes(dz-\mu_2)/(1-m)$. Thus every uniform upper bound below for a nonnegative pair integral also holds for these subprobabilities. At every time each pushed-forward marginal is still dominated by area, by the Jacobian formula for the flow of a divergence-free field. [Neon, §§11.1 and 24.2](notes/full/neon-research.md)

Use Carbon's **weak signed-flux** reset partition. At the start $s$ of a fine segment put $Z_1(\tau)=X_\tau u$, $Z_2(\tau)=X_\tau v$, $r=d_\varepsilon(Z_1(s),Z_2(s))<1/16$. Lift the separation $\Delta=Z_2-Z_1$ continuously from a shortest initial difference. In direction $\omega$ write $\Delta_\parallel=\Delta\cdot\omega$, $\Delta_\perp=\Delta\cdot\omega^\perp$. Let $F_\omega$ be the average of $b\cdot\omega$ on the square of side $r/2$ centered at $Z_1+\Delta_\parallel\omega$ minus its average on the congruent square centered at $Z_1$. Both squares have axes $\omega,\omega^\perp$. The signed-flux trigger at $\tau$ is

$$
\left|\int_s^\tau \phi(|\Delta_\parallel|/r)\,F_\omega\,dt\right|
\ \ge\ \frac{\max_{[s,\tau]}|\Delta_\parallel|+r/2}{3},\qquad
\phi(x)=\min(1,\max(0,2x-3)).
$$

Each direction has a first firing time among transverse escape $|\Delta_\perp|\ge2r$, integrated spatial streamline turning of the two particles reaching $1/10$, the displayed flux trigger, and the distance cap $d\ge1/8$. The turning integral sums $\mathbf 1_{b\ne0}|(b\cdot\nabla)(b/|b|)|$ along both paths from $s$. The next reset is the supremum of the first firing times over the prescribed dense set of directions, equal to the supremum over all directions. A missing firing time is set to $1$. A supremum of $1$, or a start radius at least $1/16$, leaves a terminal segment ending at $1$. A completed reset counted in $m_{\rm trans+weak}$ has neither the turning nor the cap trigger at priority. Its end radius is at least $3r/2$. Write $J=[s,t]$ for this reset and $t_*$ for the **first** time the distance reaches $3r/2$. A terminal segment contributes to the stretching estimate even when it contributes no reset. [Carbon, §§19.2–20.1, equations (20.1)–(20.2)](notes/full/carbon-research.md)

For the core fix $c_0=1$, $c_1=1/100$, $M=4096$, $K=1024$, $q_0=64$, $\varepsilon_0=1/K+9.1/M=13.1/4096$, and $\theta_{\rm nf}=\varepsilon_0^{9/8}/13900$. A completed weak transverse reset contributes to $m_{\rm core}$ precisely when all five conditions in Neon §24.2 hold.

| Condition | Quantity and time interval |
|---|---|
| C1 | $r<1/(960M)$. The unique dyadic $R$ with $R/120\le r<R/60$ satisfies $R\le1/(16M)$. On $[s,t_*]$ choose the shifted square $Q(\tau)$ of side $R$ with $\lVert Z_1-z_Q\rVert_\infty\le R/128$ from the $q_0^2$ grids. Both particles are in $B_{R/20}(z_Q)\subset\Omega_Q$, the local rigidity domain. |
| C2 | $r^2<\int_J\int_{\mathbb T^2}\lvert D_xb\rvert_F\,dz\,d\tau$, with cost over all space on the completed interval. |
| C3 | $\int_J(\lvert D_xb(\tau,Z_1)\rvert_F+\lvert D_xb(\tau,Z_2)\rvert_F)\,d\tau<1/100$. The corresponding spatial rotation integral is $<1/100$, the streamline turning is $<1/10$, and $\max_J d(Z_1,Z_2)<1/8$. |
| C4 | With dyadic $3r<R_{\rm sp}\le6r$, the integral on $[s,t_*]$ of $\lvert b_{>4MR_{\rm sp}}(\tau,Z_2)-b_{>4MR_{\rm sp}}(\tau,Z_1)\rvert_2$ is at least $r/4$. Here $b_{>4MR_{\rm sp}}$ is the large-perimeter component field of Neon (19.3). |
| C5 | On $[s,t_*]$, the integral of $\sum_{\iota=1}^2\lvert b^{\rm flat}_{\iota,Q(\tau)}(\tau,Z_2)-b^{\rm flat}_{\iota,Q(\tau)}(\tau,Z_1)\rvert$ exceeds $r/4$, and that of $\widetilde{\mathcal N}^{*,(q_0)}_R(\tau,Z_1)$ is $<\theta_{\rm nf}r$. These are the flat long-level contribution and the sum of square-averaged non-flat majorants in (24.5). The resulting integrated non-flat velocity error averaged over $\Omega_{Q(\tau)}$ is $<r/100$. |

Ties between eligible squares can be broken by their grid order as in the measurable partition. The question in (CORE-FLAT) is whether $\int m_{\rm core}\,d\mu\le C_{\rm core}$ for every $A\le1$, uniformly in $b,\varepsilon,\mu$. It counts repeated events for a pair. A measure of initial labels with two coincident observations is a different quantity. [Neon, §24.2, definition before Theorem 24.2](notes/full/neon-research.md)

## 2. Proof from (CORE-FLAT) to the rate

**First, count all resets.** Neon Theorem 24.2(1), unconditionally, gives

$$
\int(m_{\rm trans+weak}-m_{\rm core})\,d\mu\le C_{\rm red} A,\qquad
C_{\rm red}=1.2\cdot10^{19}+8.1\cdot10^{30}C_{\rm PJ}.                 \tag{1}
$$

Here $C_{\rm PJ}$ is the universal constant in the necessary direction of Jones's traveling-salesman theorem. The six contributions in the proof of (24.8), in units of $A$, are $7364$ for coarse shells, $1+1.2\cdot10^7$ for $r^2\ge\operatorname{cost}(b|_J)$, $200$ for strain, $2176M$ for small-perimeter forcing, $20\cdot3072\sqrt2 M$ for short loops, and $120K_{\rm nf}/\theta_{\rm nf}$ for non-flat contamination, with $K_{\rm nf}$ as in (5) below. Outside these six classes the hitting-time inequalities give C1–C5. Suppose now that (CORE-FLAT) holds. At $A\le1$, (1) gives $\int m_{\rm trans+weak}\,d\mu\le C_{\rm red}+C_{\rm core}$. Carbon Theorem 20.1(2a) bounds the expected sum of the turning and cap counts by $1+20A$. Thus, including the terminal segment, the mean number of segments is

$$
M_{\rm pair}=\int(1+m_{\rm hyb}^{\rm weak})\,d\mu\le M_0,\qquad
M_0=22+C_{\rm red}+C_{\rm core}.                                      \tag{2}
$$

**Next, bound stretching on a unit-cost interval.** Put $E_\varepsilon(\mu,T)=\int\log^+(d_\varepsilon(Tu,Tv)/d_\varepsilon(u,v))\,d\mu$. On every segment Carbon (20.2) bounds the ratio of end to start distance by $768(1+\mathcal R_*)$ using the truncated distances. For that segment, $\mathcal R_*$ is the maximum, over $a=2^{-k}$ with $4\le k\le\lceil\log_2(1/\varepsilon)\rceil$, of the integral of $R_a(\tau,Z_1)+R_a(\tau,Z_2)$ over the segment, where $R_a(\tau,z)=a^{-1}\int_{B_{4a}(z)} |D_xb(\tau,w)|_F/d(z,w)\,dw$. The number of scales is $N_\varepsilon=\lceil\log_2(1/\varepsilon)\rceil-3<2L$. The partition is Borel and finite for smooth $b$, as required by Neon Theorem 11.1(1). Telescoping and (11.1) give

$$
E_\varepsilon(\mu,X_1)\le M_{\rm pair}
\left(\log768+1+\log\left(1+\frac{16\pi N_\varepsilon A}{M_{\rm pair}}\right)\right)
\le 13M_0(1+\log L).
$$

For probabilities $M_{\rm pair}\ge1$. Use $A\le1$, $L>1$ and $\log768+1+\log(1+32\pi)<13$ in the last inequality. Keeping $A$ inside the logarithm also gives $E_\varepsilon\le13M_0(1+\log(1+LA))$ on this block, since $1+32\pi LA\le(1+32\pi)(1+LA)$. Extension of subprobabilities, as in §1, applies directly to $E_\varepsilon$.

**Then concatenate.** Partition $[0,1]$ into at most $\max(1,\lceil A\rceil)\le1+A$ intervals of cost at most one. Affine reparametrization on each interval preserves its cost and the integrals defining its own resets. Push the coupling forward to the start of each interval. The distance ratios multiply, so their positive logarithms are subadditive. The unit-cost conclusion gives

$$
E_\varepsilon(\mu,X_1)\le C_*(1+A)(1+\log L),\qquad C_*=13M_0.        \tag{3}
$$

This is the dependence stated in (24.10). It implies the version with $1+\log(1+LA)$ when $A\ge1$. For $A<1$ the preceding one-block calculation gives that dependence directly. Thus the same core assumption also suffices for the full (S1) in the brief. [Neon, Theorems 11.1(1),(3) and 24.2(2)](notes/full/neon-research.md) · [Neon referee, item 152 on the stated (24.10)](notes/full/neon-referee.md)

**Finally, apply mixing to the inverse.** The reverse velocity $-b(1-t,\cdot)$ has cost $A$ and time-one map $Y_1=X_1^{-1}$. For $\varepsilon<10^{-4}$ the packing in Neon Theorem 11.1(3) supplies a subcoupling $\nu$ with dominated marginals. A mass at least $1/42$ of its pairs start within $4\sqrt2\,\varepsilon$ and have inverse images at distance at least $1/168$. In particular $E_\varepsilon(\nu,Y_1)>L/200$. The same theorem gives $A>1/25000$ by applying torus Poincaré in the frame translating with the spatial mean. For a velocity $v$ the field in that frame is $v(t,z+h(t))-\dot h(t)$ with $\dot h=\int v(t,z)\,dz$. Equations (2)–(3) now imply

$$
A\ge\frac{L}{5.1\cdot10^6 C_*(1+\log L)}
\ge\frac{L}{6.7\cdot10^7 M_0(1+\log L)}
\ge\frac{1}{1.34\cdot10^8 M_0}\frac{L}{\log L}.                       \tag{4}
$$

The last step uses $\log L\ge1$. This proves the claimed rate **conditional on a finite universal $C_{\rm core}$**. The referee accepted each implication, including the mixing endpoint. [Neon, proof of Theorem 11.1(3) and (24.11)](notes/full/neon-research.md) · [Neon referee, items 5, 100 and 152](notes/full/neon-referee.md)

## 3. Removing the non-flat and corona-change terms on the completed reset

The following estimate uses the two marginals and the actual geometry of Carbon's flux samples. It strengthens the prefix and spatial-average error bound in C5. The proof in this section is new in this file. Its inputs are the refereed estimates (24.5) and (26.3).

**Local fields.** Fix a dyadic $R=2^{-n}$, $n\ge16$. Use the $q_0^2$ shifted grids of (24.5). On a square $Q$ of any of these grids define $P_Q=c_Q+b_Q^{\rm flat}$ componentwise, with the spatial constants $c_{\iota,Q}$ of Neon §24.1. That decomposition gives $\int_Q|b-P_Q|\le\mathcal N_Q^*$ at each time. Indeed the other components are the centered short-loop field and the bent and hair level integrals bounded in the definition of $\mathcal N_Q^*$. Define

$$
K_{\rm nf}=\frac{q_0^2}{4}\left(1766\sqrt2 M+
                  72\sqrt2 C_{\rm PJ}K^2 M^3\right).                   \tag{5}
$$

For the corona estimate take $\theta_0=1/8$, in the allowed interval $[32\varepsilon_0,1/4]$. Use the nine nested trees of Neon §26.2 and their translates by $\gamma\in\{0,1/9,2/9\}^2$. This is nine translated copies of the nine-tree system. In each copy define the corona of each component by translation of the original construction. On a square $Q$ of such a tree, write $T_{\iota,Q}$ for the regular levels $\lambda$ marked by $Q\in\mathcal G_{\rm chg}$ for that component in (26.3). Define, at each time,

$$
G_{\iota,Q}=c_{\iota,Q}
+\int_{\Lambda_{\rm flat}(Q)\setminus T_{\iota,Q}}
              {\bf1}_{\widetilde E_{\iota,\lambda,>4MR}}\,d\lambda .
$$

Here the constants, long-level indicators and flat levels come from §24.1 on this same square. Bent, hair, backtrack and new corona-root levels are all charged in $T_{\iota,Q}$. Consequently

$$
\int_Q |b-G_Q|
\le\sum_{\iota=1}^2
\left(\|b_{\iota,Q}^{\rm short}\|_{L^1(Q)}+R^2|T_{\iota,Q}|\right).
$$

This follows by leaving the constant levels in $c_{\iota,Q}$ and using that each discarded long-level indicator is at most one. On the middle third of $Q$, a retained level whose boundary misses that third is constant there. A retained flat level that meets it and has a varying indicator there belongs to the middle-third forest in Lemma 26.2(2). Its relevant arcs have strictly coarser roots and the direction bound (26.4). The graph conclusion of Lemma 26.2(3) applies to subarcs satisfying its same-corona and containment conditions. All these statements refer to a fixed time, level and tree. [Neon, definitions before Theorem 24.1 and Lemma 26.2](notes/full/neon-research.md)

At $(\tau,z)$ let $H_R$ be the sum of $|b-P_Q|$ for the containing square in **each** of the $q_0^2$ grids, plus the sum of $|b-G_Q|$ for the containing square in each of the $81$ trees. Use half-open squares and the measurable level sets of the cited decompositions. Summing the last two $L^1$ estimates over the squares of each grid, (24.5), (26.3), and translation invariance give

$$
D:=\sum_{n\ge16}\frac1{2^{-n}}\int_0^1\!\|H_{2^{-n}}(\tau)\|_1\,d\tau
\ \le\ (K_{\rm nf}+9 C_{\rm chg})A.                                   \tag{6}
$$

$C_{\rm chg}=C_{\rm chg}(M,K,1/8)$ is the explicit constant of (26.3) for **one** nine-tree system. Translation applies that theorem to the translated velocity of the same cost. Taking a sum in $H_R$ permits a square to be selected after the location of a particle or flux sample is known. The quantities $P_Q,G_Q$ are local velocity values used on the trajectories of $b$.

**Estimate on paths and squares.** For a fine completed weak transverse reset $J$ with radius $r$ and associated scale $R$ from C1, put

$$
a_R(\tau,z)=H_R(\tau,z)+\frac{4\cdot120^2}{R^2}
                   \int_{B_{R/20}(z)} H_R(\tau,w)\,dw,\qquad
\mathcal B(J)=\sum_{i=1}^2\int_J a_R(\tau,Z_i(\tau))\,d\tau .
$$

Then, for every admissible coupling,

$$
\int\sum_{J\ {\rm fine}}\frac{\mathcal B(J)}{r_J}\,d\mu
\ \le\ 240(1+144\pi)D.                                                 \tag{7}
$$

For a fixed $R$ the interiors of the intervals in this sum are disjoint for each pair, and $1/r_J\le120/R$. Each of the two endpoint marginals at time $\tau$ is dominated by $dz$. Also $\int a_R(\tau,z)\,dz=(1+144\pi)\|H_R(\tau)\|_1$ by Fubini–Tonelli, since the ball has area $\pi R^2/400$. Summation over $R$ gives (7). These same marginal estimates make the conclusion independent of modifications of the local fields on space-time null sets. The expected number with $\mathcal B(J)\ge\theta r_J$ is bounded by the right side of (7) divided by $\theta$, by Markov's inequality. [Fubini–Tonelli, Folland, *Real Analysis*, 2nd ed., Theorem 2.37](https://www.wiley.com/en-us/Real%2BAnalysis%253A%2BModern%2BTechniques%2Band%2BTheir%2BApplications%252C%2B2nd%2BEdition-p-9780471317166) · [Same disjoint-interval and marginal estimate in the proof of Neon (24.8), class 6](notes/full/neon-research.md)

For the flux test, fix **any** $\omega$ and consider its own first firing time on $J$. Up to and including this time, $|\Delta_\perp|\le2r$. Its first sampling square is within distance $\sqrt2\,r/4$ of $Z_1$. The second square is within $(2+\sqrt2/4)r$ of $Z_2$, since its center differs from $Z_2$ by $-\Delta_\perp\omega^\perp$ on the lift. Both radii are $<R/20$. The multiplier in $a_R$ dominates the inverse square area $4/r^2$. Hence the sum of the two square-averaged absolute errors, integrated up to the first firing time, is at most $\mathcal B(J)$. The sum of the two pointwise trajectory errors integrated over **all** of $J$ is also at most $\mathcal B(J)$. These assertions hold simultaneously in every direction and for either choice of family of local fields. There is no marginal assumption on $Z_1+\Delta_\parallel\omega$.

One may use one square about each endpoint for its entire spatial sample at a given time. For the $64$ shifts per axis, put the square center within $R/128$ in each coordinate of the endpoint. The samples then lie within $(\sqrt2/128+(2+\sqrt2/4)/60)R<0.052R$ of their respective centers, inside the inscribed disk of Theorem 24.1(3). For the translated nested trees, the centers modulo $R$ are $R/9$ apart in each coordinate, since $2^n$ is coprime to $9$. Choose a square center within $R/18$ in each coordinate of the endpoint. Its sample is in the middle third, since $R/18+R/20<R/6$. These selections may change with time or endpoint. Thus the errors charged in (7) concern the same sampling squares that appear in the physical trigger, even for nearly perpendicular projection displacements or highly concentrated couplings.

In particular, if $\mathcal B(J)<r/48$ and a direction fires first by signed flux at $\tau$, the flux computed with the local retained values on the **original** trajectories has magnitude, after ramp weighting and time integration, at least

$$
\left(\frac13-\frac2{48}\right)
     \left(\max_{[s,\tau]}|\Delta_\parallel|+\frac r2\right)
=\frac7{24}\left(\max_{[s,\tau]}|\Delta_\parallel|+\frac r2\right).
$$

This uses $0\le\phi\le1$ and the lower bound $r/2$ on the normalization. Escape in the transverse trigger is already a statement about the actual positions.

**Exact remaining inequality.** With $\mathcal B$ specified above, the missing assertion for the reduction is

$$
\boxed{\displaystyle
\sup_{\substack{b\ {\rm smooth},\ \operatorname{div} b=0,\ A\le1\\
                 0<\varepsilon<1/16,\ \mu_1=\mu_2=dz}}
\int \#\{J\text{ counted by }m_{\rm core}:\ \mathcal B(J)<r_J/48\}\,d\mu
<\infty .}                                                            \tag{8}
$$

Indeed the integrand is bounded by $m_{\rm core}$. Conversely (6)–(7) bound the mean number of all omitted core resets by $48\cdot240(1+144\pi)(K_{\rm nf}+9C_{\rm chg})A$. If (8) holds with value $S$, one can use $C_{\rm core}=\max(1,S+48\cdot240(1+144\pi)(K_{\rm nf}+9C_{\rm chg}))$ in (2)–(4). This proves the equivalence to (CORE-FLAT) and identifies exactly what this proof needs.

## 4. Which shear results apply

**Missed queries, records and stopped folds.** A missed row query $(q,y)$ is an output for which the starting row $y$ has no preimage of $q$. In a periodic step word the density of the row law is integer-valued and its probability total variation from area equals the area of missed queries. A smooth row projection of degree one hits every $q$ and can still have a nonuniform row law. An unordered query, in the order estimate of the shear proof, lacks a preimage whose order with every other point on the row is correct. It controls skipped record levels. A fold measures the area of **labels** at which a mixed-time observation has more preimages in its stopping window than the degree. For two fixed observation times $s\le t$ and pure axis shears, the precise transfer is Neon (29.1a). With $I=[s,t]$, probability total variation at most $37A_V(I)A_H(I)$ gives

$$
\mathcal E^{\rm row}_{[14/15,16/15]}(X_{t,s})\le (8/7)37A_V(I)A_H(I),\qquad
|\mathcal M_{\rm fold}^{(t,s)}|\le (15/7)37A_V(I)A_H(I).
$$

The first integral counts excess query multiplicity filtered by slope. The second inequality is the direct total variation bound in that theorem. Reverse the observation order and interchange rows and columns for the other case. The record integral has its own bound $2200 A_V A_H$. Taking a union over observation times requires a further argument. The discrete constant $37$ multiplies the full product of the two step lengths. The sharper chronological conjecture in some §31 summaries fails already at four epochs, where the word $P_2$ gives five missed row queries and chronological budget four. [Shear proof, (1), (14)–(16)](PROOF.md) · [Neon, Theorem 29.1](notes/full/neon-research.md) · [Discrete, Theorem 20.1](notes/full/discrete-research.md)

**Two fixed straight families, including (A1) and the two-family part of (A2).** Here the *whole field* on a cell $I$ is $\bar b(t)+g_1(t,z\cdot\nu_1)e_1+g_2(t,z\cdot\nu_2)e_2$, where $\nu_i=e_i^\perp$. For two nonparallel nonconstant periodic families the normals are proportional to primitive integer vectors $N_i$. The phase map $\pi(z)=(N_1\cdot z,N_2\cdot z)\bmod1$ pushes normalized area to normalized area and has degree of absolute value $D_{12}=|\det(N_1,N_2)|$. It turns the two families into axis shears. If $A_i$ is the integral of $|g_i'|$ in time and physical area and $\sigma=|\det(e_1,e_2)|$, the two phase variations have product $\sigma^2 A_1 A_2$. This accounts for the physical periods even when $D_{12}>1$. A parallel pair is a single shear.

In phase variables let $V_z(d)$ and $H_z(e)$ be the integrated variation of the vertical and horizontal profiles in bands of radii $d,e$ around the corresponding coordinate of the trajectory from $z$. Estimate (R1), proved using the cut graphs in the shear proof, bounds the area of initial labels for which **some** $d,e>0$ satisfy $e\le cV_z(d)$ and $d\le cH_z(e)$ by $C(c)$ times the product of the phase variations, with $C(c)=40+160(6c)+32(6c)^2$. It includes simultaneous shears, arbitrary profile signs and all observation times. Here are the two uses of that estimate.

1. If a mixed observation fiber has more than $D_{12}$ physical labels, each of its labels has a partner with different initial phase. Lift the two phase trajectories so that their first-coordinate difference vanishes at the first observation and their second-coordinate difference vanishes at the second. The total variations $d,e$ of these differences on $I$ bound their absolute values. The two shear equations then give $d\le H_z(e)$ and $e\le V_z(d)$. Both variations are positive since otherwise the phases coincide throughout. This bounds the union of all two-family stopped folds by $C(1)\sigma^2A_1 A_2$ on the cell.
2. Neon (25.3) puts the first label of each completed transverse reset in $\Omega_{\rm Lag,36}$ on every containing cell. Under $\pi$ its physical witness radii $h_1,h_2$ become $d=|N_1|h_1$ and $e=|N_2|h_2$. Its two physical band masses become $\sigma |N_2|\mathcal G_1$ and $\sigma |N_1|\mathcal G_2$. Thus (R1) bounds the **full** witness set by $C(36)\sigma^2 A_1 A_2$. In particular this covers $L^{-2}<\delta_I\le1$, $0<h_i<2\delta_I\exp(-\delta_I^{-1/3})$, and $0<|P_*\cap G_1^c|<10^{-3}|P_*|$. Those are the tiny boxes with sparse intersections with the stopped or folded set that escape the containment assumption $P_*\subset G_1$ in (28.3).

For a cell of physical cost $\delta_I$, each $A_i(I)\le\delta_I$ even for simultaneous shears, by taking the conditional expectation of $D_xb$ in the $i$-th phase and using the zero average derivative in the other phase. On a positive-cost interval of cost $\delta$, use the strictly increasing normalized clock with density proportional to cost density plus a constant of integral $\delta$. Assign each completed reset to the finest dyadic cell containing it. Its interior contains that cell's midpoint, so each pair contributes at most once per cell. In generation $m$, $\sum_I\delta_I=\delta$ and $\max_I\delta_I\le2\delta\,2^{-m}$. Summing the two-family witness bound gives $\int m_{\rm trans+weak}\,d\mu\le4C(36)\sigma^2\delta^2$. A zero-cost interval is a translation. This supplies the required expected count for this class, with no factor for the angle, number of switches, number of tiny boxes or number of possible partners. [Trajectory estimate and proof of (R1)–(R2)](RATE-PROOF.md#2-estimates-along-whole-trajectories-for-two-fixed-directions) · [Neon, Theorems 25.2(1), 25.3 and 28.1](notes/full/neon-research.md)

**Many angles and the Whitney fold hypothesis in (A2).** In Neon (28.4) the left side is the probability of a *surviving completed reset* in a temporal cell $I$ whose interior contains the cell midpoint. The right side is

$$
|\mathcal M_{\rm fold}^{\rm W}(b|_I)|
+C_{\rm W}\delta_I^2
  (1+H(\mathbf p)+\ln^+(\delta_I^{-2}))^2 .
$$

Here $\mathbf p$ is the distribution of costs over the straight-shear epochs. The fold set takes mixed observations at epochs $p,q$ in expanded Whitney sectors, with excess multiplicity above $D_{pq}$ in the specified open, two-sided, ancestral stopping window. Other directions may act *between* the observations. Even assuming a superlinear bound on this fold area, the stated reset corollary has a switch or entropy hypothesis, for instance $m_{\rm sw}(I)\le\exp(C_s\delta_I^{-1/3})$ per cell. [Neon, Theorem 28.2 and its amended proof](notes/full/neon-research.md) · [Neon referee, item 169 and 09:06 addendum](notes/full/neon-referee.md)

The proposed uniform bound $|\mathcal M_{\rm fold}^{\rm W}|\le C\delta_I^{1+\beta}$ for $\beta>0$ fails as follows. Fix $k\ge1$, $0<a\le1/(8k)$ and $\eta=ka$. On three successive interior intervals use nonnegative smooth temporal pulses of integral one with respective spatial fields

$$
4a H(y)(1,0),\qquad (0,g(x)),\qquad
\frac{4a}{1+k^2}H(x+ky)(k,-1).
$$

Choose smooth periodic $H$ of mean zero, supported in $(0,1/16)$, of total variation one. Take $g=a$ on $[\eta/4,1/2-\eta/4]$, $g=-a$ on $[1/2+\eta/4,1-\eta/4]$, with smooth monotone transitions and $g(x+1/2)=-g(x)$. Each epoch costs $4a$, so $\delta_I=12a$ and $H(\mathbf p)=\log3$. For $1/2-3\eta/2<x<1/2-\eta/2$, take partners $(x,y),(x+2\eta,y)$, excluding $y$ for which $y$ or $x+k(y+a)$ lies in $[0,1/16]\bmod1$. Both partners stay fixed in the first pulse, acquire respective vertical shifts $a,-a$ in the second, and stay fixed in the last since $x+k(y+a)=x+2\eta+k(y-a)$. Their two observations therefore agree, at any chosen epoch anchors. The normals $(0,1),(1,k)$ give $D_{pq}=1$. Every active velocity gradient vanishes on both paths during every pulse, so both labels meet all the stopping windows for their Whitney pair, however narrow its sectors.

The excluded $y$'s cost at most $1/8$ of each slice. The two disjoint $x$-intervals both have length $\eta$, and transport to the midpoint preserves area. The fold area is therefore at least $7\eta/4$. At $k=1$ this is linear in $\delta_I$. At $a=1/(8k)$ it is $7/32$ as $\delta_I=3/(2k)\to0$. For a three-epoch word Theorem 22.1 bounds the probability of an actual reset by $248400\delta_I^2(1+\log(1/\delta_I))+750\delta_I^{4/3}$ at small cost. Thus the example disproves the intermediate hypothesis, while (28.4), (8) and the proposed sharp lower bound are consistent with it. The absolute vertical displacement is at most $a+4a\|H\|_\infty/(1+k^2)$, including for inverse displacements. The image of the lower half contains a disk of fixed radius for large $k$. [Construction, including the stopping-window check](RATE-PROOF.md#3-a-counterexample-to-the-all-angle-fold-set-hypothesis) · [Neon, (22.1) and (28.4)](notes/full/neon-research.md)

**Time-varying directions and curvilinear coordinates.** Switching between two fixed axes preserves the phase map used above. For a moving angle the rotating frame incurs angular velocity. The total-variation hypothesis $\operatorname{TV}(\theta)\le\Lambda A$ in the rotating-frame consequence of (21.2) pays for this term in its stated straight-shear setting. The block averaging estimate (21.8) charges averaging errors at $R\ge48\delta_{\max}$ and still leaves the averaged field. Theorems 22.1 and 23.2 give uniform reset bounds for three and four global epochs, respectively. Independently, Cooperman's geometric mixing theorem gives $A\gtrsim L$ when the velocity is a single global straight shear at each time, allowing the direction to vary. Its conclusion concerns mixing of a set. Inequality (8) asks for the physical reset counts of every coupling in flows with spatially varying sheets. [Neon, §§21–23](notes/full/neon-research.md) · [Cooperman, *Exponential mixing by shear flows*, Theorem 1](https://arxiv.org/abs/2206.14239)

Neon (20.13)–(20.14) assumes a **single time-independent area-preserving chart** $\Phi$ for both Hamiltonians. For disjoint family times, with $U=\Phi^{-1}$, write $b(t,U)=g(t,\xi_1)\partial_2U$ on a vertical epoch. If $k_2$ is the second winding vector of $U$, differentiation of the period integral gives $k_2 g'=\int_0^1 Db(t,U)\partial_1U\,d\xi_2$. Thus $|k_2|\|g'\|_1\le\|DU\|_\infty\|Db\|_1$. The horizontal epoch uses $k_1$. Equation (20.14) transfers pair energy with additive $2\log\|D\Phi\|_\infty$ (operator norm). These hypotheses yield the rate for exact alternating curvilinear families with a uniform bi-Lipschitz bound. For simultaneous families, §4 of the rate proof exhibits common charts with uniformly bounded bi-Lipschitz constant and physical cost but unbounded conjugated cost. It also gives the special positive case (R7) of a common periodic graph chart with one prescribed component. A nonlinear chart sends the physical flux squares to curved regions, and a moving chart contributes $\partial_t\Phi_t$. The exact one-family graph straightening in Lemma 27.2 and its curvature term $\|\phi''(b_1-c_1)\|_1$ in (27.4) specify where an extension to general persistent sheets would need an estimate. [Neon, §§20.2 and 27.2](notes/full/neon-research.md) · [Curved-chart proofs and counterexample](RATE-PROOF.md#4-exact-curved-coordinates-and-the-spatial-gluing-question)

**Gluing across space and scale in (B).** Theorem 24.1 supplies four models on a single rigidity domain at a single time. They are an aligned shear, an axis two-family shear, a one-axis shear, and a divergence-free affine field. Even after (6), the error for replacing the retained sheets by these models contains a term of order $\varepsilon_0^{1/8}R\|Db(t)\|_{L^1(2Q)}$ in the general estimate. Dividing by $R$ and summing its available upper bound gives a multiple of $A$ **per scale**. Direction coherence on adjacent squares and (26.4) on a fixed corona do not sum this error over scales or over changing time slices.

For finite interleavings of global smooth axis shears and the localized rectangle turns of the turns-and-shears manuscript, (R8) proves $E_\varepsilon\le C(1+A)(1+\log(1+L))$ with $A$ the sum of the specified turn and shear costs. Between turn hits the endpoint paths follow one common shear flow. [Proof of (R8)](RATE-PROOF.md#5-gluing-when-trajectories-encounter-localized-turns) · [Turn costs and the one-direction result, Theorem 1](papers/turns-and-shears.tex)

A sufficient gluing statement is (R10). For deterministic moving squares of sides $\ell_\alpha$ and fixed orientations with periodic two-family references of normalized cost $k_\alpha$, it bounds the mean number of matched resets by $C\sum_\alpha\ell_\alpha^2\min(k_\alpha,k_\alpha^2)$. A matched reset uses one such reference through its completed interval, confines the first path to the moving square, and has integrated velocity error at each endpoint at most $r/12$ and sum of the two sampled absolute errors below $r/6$ for each of the two axis tests (the extension to oblique references stated in (R10) uses exact agreement). The two thresholds follow from the trajectory inequalities and the minimum signed-flux threshold in Carbon (20.1). For excluding signed flux it suffices to check each direction up to its first firing, by the definition of that time. A deterministic midpoint in the reset gives a first marginal bounded by $\ell_\alpha^2\,dz$ in normalized coordinates. Summable physical costs $\sum_\alpha\ell_\alpha^2 k_\alpha\lesssim A$ therefore suffice, even when the squares overlap or have different scales or orientations. On the resets in (8), (7) pays less than $r/48$ toward these errors. One still needs to match the retained fields on the actual paths and flux prefixes to a common reference and pay its cost, or bound the count directly. Neither C1's prefix confinement nor the static direction of each retained level yields this match. [Moving-square estimate and its proof](RATE-PROOF.md#6-a-spatial-obstruction-for-actual-core-resets)

Spatial normalization matters for the actual count. The smooth rescaling in (R9) has cost $\delta_\lambda=\lambda^2 A_0$ and a coupling for which at least $\lambda^2 r_0^2/8$ of the pairs have a completed C1–C5 reset straddling one fixed time, for fixed $r_0=2^{-30}$. Its plateau trajectories have zero gradient, its levels are straight near the first separation, and the two pulses force every direction to fire. This rules out estimating all such resets on an arbitrary cell by $O(\delta_\lambda^{1+\beta})$ in the whole-domain cell cost alone. It is compatible with (8), and its support is contained in the lower half. [Proof of (R9)](RATE-PROOF.md#6-a-spatial-obstruction-for-actual-core-resets) · [Carbon, Theorem 20.2(2) for the transverse-reset predecessor](notes/full/carbon-research.md)

## 5. Direct pair stretching for finite sums of rational shears

There is a second route to (4) that works with the final distance of the pair throughout. Write

$$
b(t,z)=\bar v(t)+\sum_{j=1}^K e_j G_j(t,k_j\cdot z),\qquad
e_j=k_j^\perp/|k_j|,\qquad
A=\int_0^1\!\int\left|\sum_{j=1}^K(e_j\otimes k_j)G'_j(t,k_j\cdot z)\right|_F .
$$

The $k_j$ are distinct primitive directions modulo sign. Carbon Proposition 1.1 approximates each smooth divergence-free $b$ by such simultaneous sums of cost $\le A$ using Fejér kernels. Its proof gives uniform convergence of the flows. For fixed $\varepsilon$, the difference of the two final positive-log kernels for maps $T,S$ is bounded uniformly by $2\sup_z d(Tz,Sz)/\varepsilon$, since $x\mapsto\log\max(\varepsilon,x)$ is $1/\varepsilon$-Lipschitz. Consequently any (S1) bound for these sums, in terms of the displayed **physical cost**, with an absolute constant independent of $K$, passes to all smooth flows and all admissible couplings. One can take this limit before any mixing test, with $\kappa=1/4$ unchanged. Even its unit-cost consequence $E_\varepsilon\le C(1+\log L)$ suffices by Neon Theorem 11.1(3), as in §2. [Carbon, Proposition 1.1, proof steps 1–4, and Proposition 1.3](notes/full/carbon-research.md) · [Carbon referee, Entry 1](notes/full/carbon-referee.md)

**What the unsigned crossing argument would charge.** Given $m\ge2$, take $K=2m$ directions with normals $(j,1)$ and $(1,j)$ for $m+1\le j\le2m$. On the unit time interval put

$$
b(z)=\frac1{\sqrt m}\sum_{j=1}^{2m}
         e_j\,\frac{\sin(2\pi k_j\cdot z)}{2\pi |k_j|}.
$$

Here $j$ in the sum enumerates the listed vectors. Fourier orthogonality gives $\|Db\|_2^2=(2m)/(2m)=1$, hence $A\le1$. Each individual variation is $a_j=2/(\pi\sqrt m)$. The sine of the angle between two normals from opposite groups is at least $4/5$ since both integer slopes used in their definitions are at least $3$. It follows that

$$
\sum_j a_j=4\sqrt m/\pi,\qquad
\sum_{i<j}|\det(e_i,e_j)|^2 a_i a_j
\ \ge\ \frac{64}{25\pi^2}\,m .                                       \tag{9}
$$

Thus both serializing these profiles at their separate costs and adding the two-family area estimates over all pairs lose an unbounded factor. Grouping identical Fourier lines is already accounted for. The nonconstant Fourier coefficients on a primitive line uniquely determine that line's profile modulo a constant. Splitting a line into multiple profiles can only increase its total variation budget. The example's **actual** stretching obeys $E_\varepsilon\le C\|Db\|_2=C$ for every coupling by the pointwise Sobolev and strong $L^2$ maximal estimates in Crippa–De Lellis, Appendix A, Lemmas A.2–A.3, integrated along the two area-preserving trajectories. The inverse obeys the same bound. Hence it cannot mix the half-torus at arbitrarily fine scales, by the inverse coupling in §2. [Crippa and De Lellis, *Estimates and regularity results for the DiPerna–Lions flow*, Appendix A](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Estimates_ODEs.pdf)

There is also a sign obstruction to copying the *tangential*, self-independent cut corrections of the parameter-plane proof. For three nonparallel normals $n_i$, each off-diagonal entry of $s_{ij}=\operatorname{sign}\det(n_i,n_j)$ is nonzero. To make all such projections of directed cut translations have one sign by row and column sign choices would require $s_{ij}=p_i q_j$ for $i\ne j$, with $p_i,q_j\in\{-1,1\}$. Skew symmetry would give $p_iq_i=-p_jq_j$ for every pair, impossible on three indices. This rules out imposing the two-family sign pattern in one plane by reorienting the tests and the tangent translations. Equation (9) separately rules out paying all crossings by positive pair budgets in terms of $A$. Both obstructions concern a specific extension of the area-formula proof.

**A signed estimate on the actual paths.** The following reduction uses no directional budget. It removes both very low and very high spatial frequencies at the cost allowed by (S1). In particular it gives (S1) for arbitrarily many rational directions when all active frequencies have size at most a fixed power of $L$. Here and below the normalization of the Fourier transform uses $e^{2\pi i k\cdot z}$.

Fix a real even smooth Fourier cutoff $\chi$ equal to one on $B_1(0)$ and zero outside $B_2(0)$, and let $P_j$ be the torus multiplier $\chi(k/j)$, $j\ge1$. Set $n=\lceil L\rceil$, $N=\lceil1/\varepsilon\rceil$ and $b_{\rm mid}=(P_N-P_n)b$. Thus $b_{\rm mid}$ involves only $n<|k|<2N$. Write $d_t=d(Z_1(t),Z_2(t))$ and take $h_t$ to be a shortest representative of $Z_2(t)-Z_1(t)$, resolving ties measurably. Let $S$ be the set of pairs with $d_\varepsilon(Z_1(1),Z_2(1))>d_\varepsilon(Z_1(0),Z_2(0))$. Define the signed integral

$$
\mathcal I_\varepsilon(b,\mu)=
\int_S\int_{\{\varepsilon<d_t<1/n\}}
\frac{h_t\cdot\big(b_{\rm mid}(t,Z_2(t))-b_{\rm mid}(t,Z_1(t))\big)}{d_t^2}\,dt\,d\mu .
$$

The trajectories and the selection of $S$ use the full velocity $b$. For every smooth $b$ and every admissible $\mu$,

$$
\left|E_\varepsilon(\mu,X_1)-\mathcal I_\varepsilon(b,\mu)\right|
\le C A(1+\log n).                                                      \tag{10}
$$

To prove (10), on each path differentiate $\log\max(\varepsilon,d_t)$. For almost every time with $d_t>\varepsilon$ its derivative is $h_t\cdot(b(t,Z_2)-b(t,Z_1))/d_t^2$. A minimum of the finitely many relevant lift distances has this derivative for any minimizing lift at times of differentiability. The truncated distance has derivative zero almost everywhere on $d_t\le\varepsilon$. Time integration on $S$ gives the positive-log energy exactly.

Put $w(t)=\|Db(t)\|_1$. The smooth Fourier cutoff has

$$
\|D P_jb(t)\|_1\le Cw(t),\qquad
\|D P_jb(t)\|_\infty\le Cj^2 w(t),\qquad
\|(1-P_j)b(t)\|_1\le Cw(t)/j .
$$

Indeed its convolution kernel is the periodization of $j^2\check\chi(jz)$ with integral one. Its absolute first moment in torus distance is at most $j^{-1}\int_{\mathbb R^2}|x|\,|\check\chi(x)|\,dx$. Apply the $L^1$ translation estimate $\|b(\cdot-y)-b\|_1\le d(y,0)w(t)$. The other two inequalities use the $L^1$ and supremum bounds on this periodized Schwartz kernel.

* On $d_t>\varepsilon$, the integrated absolute contribution of $(1-P_N)b$ is at most $2C A/(N\varepsilon)$ by the marginal bounds.
* The contribution of $P_nb$ in absolute value is bounded at time $t$ by $C\int_{\mathbb T^2}\mathcal M(|DP_n b|)$, by the pointwise Sobolev inequality on shortest lifts and both marginal bounds. Here $\mathcal M$ is the local maximal operator with radius at most two acting on periodic extensions. Its weak $(1,1)$ estimate applies with an absolute constant by periodicity. Integrating the distribution bound $\min(1,Cw(t)/s)$ up to the supremum $Cn^2w(t)$ gives $Cw(t)(1+\log n)$. If $w(t)=0$, the integrand vanishes. [Crippa–De Lellis, Appendix A, Lemmas A.2–A.3](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Estimates_ODEs.pdf)
* On $d_t\ge1/n$ the integrated absolute contribution of $b_{\rm mid}$ is at most $2n\int_0^1\|b_{\rm mid}(t)\|_1\,dt\le C A$, using the two first-moment bounds with $j=n,N$.

Together these prove (10), including for singular pair couplings. If $b$ has no active modes with $n<|k|<2N$, the signed integral vanishes. If all active modes lie below $L^p$ for a fixed $p>0$, apply the second bullet directly to $b=P_{\lceil L^p\rceil} b$. Both cases give the requested dependence on $A,L$ with no dependence on the number of directions. Indeed for $0\le A\le1$, concavity gives $A\log(1+L)\le\log(1+LA)$, and for $A\ge1$ the claimed budget dominates $A(1+\log L)$.

In particular the **exact open estimate for the direct (S1) route** is

$$
\sup_{\substack{b\ {\rm finite\ simultaneous\ rational\ shear\ sum}\\
  0<\varepsilon<1/16,\ \mu_1,\mu_2\le dz}}
\frac{\mathcal I_\varepsilon(b,\mu)}
 {(1+A)(1+\log(1+LA))}<\infty .                                       \tag{11}
$$

Equations (10) and Carbon Proposition 1.1 prove equivalence with general (S1). In the reverse implication apply (10) just to finite sums. For the mixing rate it would already suffice to bound $\mathcal I_\varepsilon$ by $C(1+\log L)$ on unit-cost sums. The direct approach needs the time integral along the pair. Carbon Proposition 7.5 exhibits even a single shear of unit instantaneous gradient cost whose logarithmic stretching derivative is of order $L$ for a dominated coupling. Likewise the weak $C/h$ bound for the probability of a log stretch larger than $h$ fails on the sweeping construction at $h=L/2$. The mass there is at least $c\log L/L$. Neither estimate supplies the time-integrated upper bound in (11). [Carbon, Proposition 7.5](notes/full/carbon-research.md) · [Neon, Proposition 11.2(4a)](notes/full/neon-research.md)

**Arbitrarily many directions in a small number of frequency annuli.** There is an estimate independent even of the radii of the occupied annuli. Let $U(t,\cdot)$ be a vector field supported in Fourier space in $\{q\le |k|\le4q\}$ for some $q\ge1$. For any two random points $Z_1,Z_2$ with marginals dominated by area,

$$
\int_{\{d(Z_1,Z_2)>0\}}
\frac{|U(t,Z_2)-U(t,Z_1)|}{d(Z_1,Z_2)}\,d\mu
\ \le\ C\|DU(t)\|_1 .                                                 \tag{12}
$$

For $0<d\le1/q$ the quotient is bounded by $\sup_{d(y,Z_1)\le1/q}|DU(t,y)|$. Reproduce $DU=P_{4q}DU$. For the kernel $K_{4q}$, the function $x\mapsto\sup_{d(y,x)\le 1/q}|K_{4q}(y)|$ has uniformly bounded $L^1$ norm. Indeed it is dominated by the periodization of $(4q)^2\sup_{|s|\le4}|\check\chi(4q x+s)|$, whose integral is independent of $q$. The first marginal therefore bounds the contribution by $C\|DU\|_1$. For $d>1/q$ both marginal bounds give $2q\|U\|_1$. Since $P_{q/2}U=0$, the first-moment inequality in the proof of (10) gives $\|U\|_1\le C\|DU\|_1/q$ (the kernel moment bound holds also at $q/2\ge1/2$). This proves (12) for every coupling, including those selected in the signed time integral.

Apply (12) to the dyadic differences $U_j=(P_{2^{j+1}}-P_{2^j})b$ for $j\ge0$, whose gradients have $L^1$ norm $\le Cw(t)$. The low component $P_1b$ contributes $\le Cw(t)$ by its gradient supremum. If at each time the nonconstant Fourier modes of $b$ occupy at most $s$ of the dyadic annuli $2^k\le|\xi|<2^{k+1}$, at most $3s$ differences $U_j$ are nonzero. Telescoping gives

$$
E_\varepsilon(\mu,X_1)\le C(1+s)A.                                   \tag{13}
$$

The active indices may vary with time. No hypothesis on the number of directions in any annulus, the largest wave number, or the number of temporal switches enters (13). In particular $s\le c_0(1+\log L)$ gives full (S1) at this scale, with constant depending only on $c_0$. The same conclusion follows if just the intermediate field $b_{\rm mid}$ in (10) has this property, since its gradient has $L^1$ norm $\le Cw(t)$. This estimate of an individual frequency contribution is on the actual paths of the full field. For $b$ itself supported in at most $s$ annuli at each time it also yields $\int m_{\rm trans+weak}\,d\mu\le C(1+s)A/\log(3/2)$. Each counted interval contains a rise of $\log d_\varepsilon$ by $\log(3/2)$, its absolute variation is bounded by the time integral in (12) summed over modes grouped by annulus, and the intervals are disjoint. Thus a fixed bound on $s$ also suffices for (CORE-FLAT), uniformly in the number of directions.

There is a sharp obstruction to bounding the sum of **absolute** annular gradient costs. For $M=2^J$ let $b=(G(y),0)$ with $G'=F_M-1$ and $F_M$ the circle Fejér kernel of order $M$ in Carbon Proposition 1.1. The derivative has zero mean, so $G$ is smooth and periodic, and $A\le2$. At frequency $(0,2^{j+1})$ the multiplier of $U_j$ equals one, so for $0\le j\le J-2$ the corresponding derivative coefficient has magnitude $1-2^{j+1}/(M+1)\ge1/2$. Hence $\sum_j\|DU_j\|_1\ge (J-1)/2$. Taking $\varepsilon=2^{-J}$ leaves order $L$ such indices even after restricting to annuli strictly inside $[2n,N]$. The actual shear satisfies the two-family result of §4. It preserves $A_1$ exactly. This rules out an $O(A\log L)$ estimate for the absolute annular sum on the unrestricted class and leaves the signs and trajectories in (11) essential to this route.

## 6. A fixed coupling and three edge directions

**A test for mixing.** Let $\lambda_\varepsilon$ choose $u$ uniformly on the torus and $v$ uniformly in $B_\varepsilon(u)$. For an area-preserving map $Y$ put

$$
H_\varepsilon(Y)=\int\log\frac{d_\varepsilon(Yu,Yv)}{\varepsilon}\,d\lambda_\varepsilon(u,v).
$$

If $X_1(A_1)$ is $1/4$-mixed, take $u$ in $X_1(\{1/8\le y\le3/8\})$ and $v$ outside $X_1(A_1)$. These events have joint probability at least $(1/4)(1/4)$. Their inverse images are at least $1/8$ apart. The integrand is nonnegative on all pairs, so

$$
H_\varepsilon(X_1^{-1})\ \ge\ (L-\log 8)/16.                         \tag{14}
$$

This uses the disk coupling in the proof of Theorem 1 of the turns-and-shears manuscript. An upper bound $H_\varepsilon(Y_1)\le C(1+A)(1+\log L)$ for all smooth flows would therefore suffice. It concerns one specified law at the start of the **whole** flow. At an intermediate time $s$ the pair law is $(Y_s,Y_s)_\#\lambda_\varepsilon$, so a unit-cost bound tested only on a fresh $\lambda_\varepsilon$ cannot be concatenated by the argument of §2. [Bou-Rabee–Cooperman, *Mixing by turns and shears*, proof of Theorem 1 assuming the pair lemma](papers/turns-and-shears.tex)

For a flow $Y_t$ let $p_t(x,w)=(\pi\varepsilon^2)^{-1}{\bf1}_{d(Y_t^{-1}x,Y_t^{-1}w)<\varepsilon}$, the density of the transported law. For $D=[-1/2,1/2)^2$ define a symmetric matrix field

$$
T_t(z)=\int_{D\cap\{|h|>\varepsilon\}}\frac{h\otimes h}{|h|^2}
       \int_0^1 p_t(z-a h,z+(1-a)h)\,da\,dh .
$$

The differentiation formula of (10) applies with no restriction on the final pair, since all pairs start within $\varepsilon$. In the endpoint integral write $w=x+h$, integrate $b(t,x+h)-b(t,x)$ along the segment and translate $z=x+a h$. Fubini gives the identity

$$
H_\varepsilon(Y_1)=\int_0^1\!\int D_xb:T_t\,dz\,dt .
$$

Here the colon is Frobenius contraction. $T_t$ is positive semidefinite and $\int\operatorname{tr}T_t\,dz=\Pr_{p_t}(d(x,w)>\varepsilon)\le1$. Only its trace-free part enters the identity. For fixed $\varepsilon$ the integrals are bounded, and the cut locus and the circle $|h|=\varepsilon$ have zero $p_t$-measure.

**The grid and its physical cost.** Write $R(x,y)=(-y,x)$. Fix $m\ge16$, $h=1/m$, and split every $h$-square of the periodic grid along its southwest-to-northeast diagonal. Give the vertices arbitrary smooth time-dependent scalar values $f_{ij}(t)$ and let $I_h f$ be their continuous affine interpolant on the triangles. Fix an even nonnegative smooth mollifier $\rho$ of integral one supported in the unit disk and use its periodization at radius $\delta=h/100$. The smooth velocities under consideration are

$$
b_h(t,z)=\bar b(t)+\rho_\delta*(R\nabla I_h f)(t,z).
$$

Across an edge $e$ take a unit normal $n_e$ from the minus triangle to the plus triangle. Continuity along the edge gives $\nabla I_h f|_+-\nabla I_h f|_-=c_e n_e$. In particular $c_e$ is unchanged by reversing the normal and interchanging the sides. The divergence theorem on the triangles gives the distributional gradient of $R\nabla I_h f$ as $\sum_e c_e(R n_e\otimes n_e)\,\mathcal H^1|_e$. Every summand has trace zero. Put $B_h=\int_0^1\sum_e |e|\,|c_e(t)|\,dt$, with each torus edge counted once. For every array,

$$
                     B_h/2\ \le\ A(b_h)\ \le\ B_h .                    \tag{15}
$$

The upper bound follows by convolution. The middle half of each edge has distance at least $h/(4\sqrt2)$ from every other edge, by the lengths and the $45^\circ$ minimum angle of the mesh. Its $\delta$-neighborhood is disjoint from the corresponding neighborhoods of the other edges and sees only that edge in the convolution. It contains all the mollified mass from the middle half. Positivity of $\rho$ gives at least $|e|\,|c_e|/2$ there, proving the lower bound.

Every smooth divergence-free $b$ is a uniform limit of these fields with $\limsup B_h\le\sqrt{10}\,A(b)$. Indeed take $b=\bar b+R\nabla\psi$ with periodic stream function and sample $\psi$ at the vertices. Set $U_{ij}=f_{i+1,j}-f_{ij}$, $V_{ij}=f_{i,j+1}-f_{ij}$ and $M_{ij}=U_{i,j+1}-U_{ij}$. On the lower and upper triangles the gradients are $(U_{ij},V_{i+1,j})/h$ and $(U_{i,j+1},V_{ij})/h$, respectively. Taking their differences across the diagonal, left and bottom edges gives the exact spatial sum

$$
\sum_{ij}\big(2|M_{ij}|+|U_{i,j+1}-U_{i-1,j}|+|V_{i+1,j}-V_{i,j-1}|\big).
$$

After time integration the Riemann sums converge to the integral of $2|\psi_{xy}|+|\psi_{xx}+\psi_{xy}|+|\psi_{yy}+\psi_{xy}|$. The integrand is at most $\sqrt{10}\,|D^2\psi|_F$ pointwise, by Cauchy–Schwarz applied to $|\psi_{xx}|+4|\psi_{xy}|+|\psi_{yy}|$. The two triangle gradient formulas also give uniform convergence to $\nabla\psi$ before and after convolution. The flows converge uniformly by smooth ODE stability, hence so do the final logarithmic kernels for fixed $\varepsilon$ by the estimate in §5. [Periodic stream function, Neon Proposition 3.2, proof](notes/full/neon-research.md) · [Flow stability, Carbon Proposition 1.1, proof step 3](notes/full/carbon-research.md)

**Remaining estimate.** For these arrays compute $T_t$ using the actual flow of $b_h$. With $ds$ denoting length on an edge, the missing bound on this route is

$$
\boxed{\displaystyle
\int_0^1\sum_e c_e(t)\int_e (R n_e)\cdot(\rho_\delta*T_t)(z)n_e\,ds\,dt
\ \le\ C(1+B_h)(1+\log L).}                                            \tag{16}
$$

The constant must work for every $m$, array, drift and $0<\varepsilon<1/16$. Evenness of the mollifier and the gradient formula identify the left side exactly with $H_\varepsilon(Y_1)$. Thus an upper bound on the single-law functional for all smooth flows implies (16) by (15). Conversely grid approximation gives $H_\varepsilon(Y_1)\le C(1+\sqrt{10}A)(1+\log L)$ for every smooth flow from (16). Apply this to the reverse flow and use (14). For $L$ sufficiently large it gives $A\ge L/(128\sqrt{10}\,C\log L)$, with the threshold allowed to depend on the absolute $C$. This implication uses neither (8) nor (11).

The three possible matrices $R n_e\otimes n_e$ are linearly independent (rotate back and examine the off-diagonal entry first). In a sum of three global shears with these directions, the coefficient of each matrix depends only on its normal coordinate. Give a single vertex value one and all others zero. Its incident diagonal has a nonzero jump, whereas a distant edge of the same diagonal line has zero jump. The distinction persists after mollification at the middle of the two edges if $\rho$ is positive near zero, as we may fix it to be. This explains why a bound for three global shear profiles cannot be used on this grid. Charging each vertex separately also fails. Each unit nodal basis function costs at least two in $B_h$ from a diagonal term alone. For samples of $\psi=\cos(2\pi(x+y))$, the coefficient at grid frequency $(1,1)$ has modulus $1/2$ in the normalized discrete Fourier transform. Even after subtracting any three periodic profiles of $x$, $y$, and $x-y$, this coefficient is unchanged, so the sum of absolute residual nodal values is at least $m^2/2$. The assembled $B_h$ stays bounded by the Riemann-sum calculation.

**Why an instantaneous estimate fails even for this fixed coupling.** There are smooth area-preserving maps $P$ reached with cost tending to zero, a smooth divergence-free test velocity $v$ with flow $\Phi_v^\tau$, and $\varepsilon_*\downarrow0$ such that

$$
\left.\frac{d}{d\tau}H_{\varepsilon_*}(\Phi_v^\tau\circ P)\right|_{\tau=0}
\ \ge\ c\log(1/\varepsilon_*)\,\|Dv\|_1.                               \tag{17}
$$

This example uses the same tilted separation as Carbon Proposition 7.5. The preparation of the fixed disk law, its cost and the localization are needed here because that proposition chooses its initial coupling. [Carbon, Proposition 7.5](notes/full/carbon-research.md)

Start in the lift $(-1/2,1/2)^2$. Take a small dyadic $r$, square mesh $s=r/64$ and cell centers $(a,b)=((i+1/2)s,(j+1/2)s)$. Select centers with $|a|<1/16$, $|b-a|<1/8$ and $i\bmod4\in\{0,3\}$. On the selected squares translate the center to $(-a,b-2a)$ and fix every other square. This is an involutive permutation $P_0$. The image indices are $(-i-1,j-2i-1)$, which preserve the residue test and $b-a$. All moved squares lie in $(-1/4,1/4)^2$.

Use a smooth probe $v_0=(0,g(x))$ on $[-1/4,1/4]^2$ where $g$ is nondecreasing, between $-1$ and $1$, and equals $\operatorname{sign}(x)$ for $|x|\ge r$. Multiply a stream function $\int_0^xg(\xi)\,d\xi$ by a fixed cutoff equal to one on that square and supported in $(-3/8,3/8)^2$. This gives $\|Dv_0\|_1+\|v_0\|_\infty\le C$ uniformly since $\int |g'|=2$.

For starting points $(u,w)$ with law $\lambda_r$, differentiate the final log distance under the probe at $(P_0u,P_0w)$. If neither cell is selected, the distance is below $r$. If both are selected and $|u_x|>4r$, the final horizontal coordinates are on the same plateau and the derivative is zero. With just one selected cell of center $(a,b)$, the directed final difference from the fixed endpoint to the moved endpoint is $(-2a,-2a)+\xi$ with $|\xi|<r$. Both final endpoints are inside the probe square. For $|u_x|>4r$ they are on opposite plateaus, the velocity difference is $(0,-2\operatorname{sign}a)$, and the log derivative is positive and at least $c/|u_x|$. These lifts are shortest since $|a|<1/16$. The strip $|u_x|\le4r$ can contribute at worst $-C$, using its area and the pointwise derivative bound $2\|v_0\|_\infty/r$.

For $4r<u_x<1/32$ and $|u_y-u_x|<1/16$, all potential partner centers in the square $u+[-r/2,r/2]^2$ meet the two geometric tests. Exactly half this square has stripe membership opposite to $u$, since $4s$ divides its side length. The square lies in $B_r(u)$. Thus a conditional probability at least $1/(2\pi)$ gives the positive derivative just computed. Integration in $u_x$ gives a lower bound $c\log(1/r)-C$.

To realize the permutation smoothly, implement the permutation of the $O(s^{-2})$ squares in $[-1/4,1/4]^2$ by adjacent swaps along the rows of a path that visits them all. Sorting along this path needs at most $O(s^{-4})$ adjacent swaps. Each swap is a half turn of the double square followed by half turns of its two single squares, giving exactly the two translations up to boundaries. Smooth each turn by Lemma 4 of the sweeping-bands manuscript and use smooth temporal pulses. By area preservation the composition agrees with $P_0$ outside area at most $r^2$, by choosing the sum of the per-turn errors that small. Its cost is $O(s^{-2})$, independent of the errors. Either marginal sees the exceptional set with probability at most $r^2$, so the derivative changes by at most $C r$. Differentiation under this law is legitimate even for $P_0$, since the joint law has a bounded density and the probe difference quotient of the truncated logarithm is bounded. [Bou-Rabee–Cooperman, *Sweeping parallel bands*, Lemma 4](papers/sweeping-parallel-bands.tex)

Finally place a copy of both velocities in the interior of $A_1$ at spatial scale $\ell=r^2$, multiplying velocities by $\ell$, and take $\varepsilon_*=\ell r=r^3$. Costs are multiplied by $\ell^2$, so the preparation costs $O(r^2)$. The disk probability conditional on the first point has the same normalization in rescaled coordinates. The integral over first points supplies $\ell^2$. Pairs whose images can contribute lie in the copy or within one initial disk of it, where the lifts used above agree. All other pairs stay at their initial distance when the derivative is taken. Thus the derivative is at least $\ell^2(c\log(1/r)-C)$, while $\|Dv\|_1\le C\ell^2$, proving (17). Both velocities preserve $A_1$ exactly. At the indicated cutoff even the full positive-log energy of the preparation is at most $C\ell^2\log(1/\varepsilon_*)$ for every dominated coupling, by the area of the support in either marginal.

The same obstruction applies to the grid in (16). For each fixed $\varepsilon_*$, sample the smooth preparation and the probe on increasingly fine grids as in (15). The prepared maps and probe velocities converge uniformly. In the formula for the right derivative the cut locus and $d=\varepsilon_*$ have zero measure under the prepared disk law. Dominated convergence therefore gives convergence of the derivative, while the instantaneous edge budget of the grid probe has limit at most $\sqrt{10}\|Dv\|_1$. Equivalently one can apply a new smooth pulse of the probe with total amplitude $\tau$ and take the right difference quotient at zero. Thus a bound by $C(1+\log L)$ times the instantaneous edge budget fails at arbitrarily small preparation cost. The remaining question in (16) is how much signed stretch can accumulate over the full flow.

## 7. Matching opposite colors after each unit of cost

There is a unit-cost test for the mixing theorem in which the two colors can be rematched after every interval. Its precise outstanding inequality is (20). It assigns an integer to each spatial point, with a minimum initial separation for points whose integers differ by two or more.

**The loss forced by mixing.** Give the torus the metric $c_\varepsilon(d)=\log(1+d/\varepsilon)$. For a real, mean-zero density $f$ write $W_\varepsilon(f)$ for the minimum integral of this cost over couplings of $f^+dz$ and $f^-dz$. Let $\mathcal K_\varepsilon$ be the real functions satisfying $|\phi(x)-\phi(y)|\le c_\varepsilon(d(x,y))$. Kantorovich–Rubinstein duality gives $W_\varepsilon(f)=\sup_{\phi\in\mathcal K_\varepsilon}\int f\phi$. Seis uses this regularized logarithmic cost in the proof of his mixing estimate for $p>1$. [Villani, *Optimal Transport: Old and New*, Particular Case 5.16](https://doi.org/10.1007/978-3-540-71050-9) · [Seis, *Maximal mixing by incompressible fluid flows*, §3, proof of Theorem 1](https://arxiv.org/pdf/1309.0556)

Write $f_D=2{\bf1}_D-1$ for $|D|=1/2$. Every point in $A_1$ must send its mass at least its distance to $\partial A_1$. Thus $W_\varepsilon(f_{A_1})\ge L/2+2\int_0^{1/4}\log y\,dy=L/2-(1+\log4)/2$. If $D$ is $1/4$-mixed, restricting the disk law of §6 to $D\times D^c$ matches mass at least $1/8$ at cost at most $\log2$ per unit mass. Couple the unused color marginals by their normalized product when their mass is positive. Since $\varepsilon+\operatorname{diam}(\mathbb T^2)<1$, each such pair costs at most $L$. Consequently

$$
W_\varepsilon(f_{A_1})-W_\varepsilon(f_D)
\ \ge\ L/8-C_0,\qquad C_0=(1+\log4)/2+(\log2)/8.                     \tag{18}
$$

**A scalar formulation on a time interval.** For an area-preserving homeomorphism $T$, write

$$
D_\varepsilon(T)=\sup_{|D|=1/2}
       [W_\varepsilon(f_D)-W_\varepsilon(f_{T(D)})]
 =\sup_{\phi\in\mathcal K_\varepsilon}
       \inf_{\psi\in\mathcal K_\varepsilon}
           \|\phi\circ T^{-1}-\psi\|_1 .                                \tag{19}
$$

For the equality, first allow all $|f|\le1$ of mean zero on the left. This gives the same supremum. On a fine square grid take a binary function with the same mean as $f$ in each square. Its positive set has area $1/2$. Against $\mathcal K_\varepsilon$ the error in the integral is at most twice $c_\varepsilon$ of the mesh diameter. After transport use instead the maximum of the image diameters, which tends to zero by uniform continuity. By duality the enlarged supremum is $\sup_\phi\sup_f\inf_\psi\int f(\phi-\psi\circ T)$. For each $\phi$, separation of the convex set $\{\psi\circ T:\psi\in\mathcal K_\varepsilon\}$ from an open $L^1$ ball about $\phi$ makes the last two operations the distance to that set (Rudin, *Functional Analysis*, 2nd ed., Theorem 3.4). Invariance of the set under addition of constants forces the separating functional to have mean zero. Area preservation yields (19).

Set $q=1+\log L$ and $N=\lceil L/q\rceil$. Write $\mathcal J_\varepsilon$ for the Borel functions $j:\mathbb T^2\to\{0,\ldots,N\}$ satisfying

$$
q\big(|j(x)-j(y)|-1\big)\le c_\varepsilon(d(x,y))\qquad(x,y\in\mathbb T^2).
$$

The sharp lower bound follows if the following supremum is finite.

$$
\boxed{\displaystyle
\sup_{\substack{0<\varepsilon<1/16,\ T=X_1\\ \operatorname{cost}(b)\le1}}
\ \sup_{j\in\mathcal J_\varepsilon}\inf_{i\in\mathcal J_\varepsilon}
                  \int_{\mathbb T^2}|j(T^{-1}z)-i(z)|\,dz <\infty .}    \tag{20}
$$

Indeed the inner supremum and infimum in (20) differ from $D_\varepsilon(T)/q$ by at most two. A potential in $\mathcal K_\varepsilon$, normalized to have minimum zero, takes values in $[0,L]$ and rounding it down in units of $q$ gives an admissible $j$ within $q$ after multiplication by $q$. Conversely, $\inf_y(qj(y)+c_\varepsilon(d(x,y)))$ belongs to $\mathcal K_\varepsilon$ and lies between $qj(x)-q$ and $qj(x)$. These approximations apply at both ends of (19). For an output potential approximating $qj\circ T^{-1}$, first clip it to $[0,qN]$, which preserves its modulus and can only improve the error. This accounts for normalization even when the optimum uses an additive constant.

If (20) has value $C_1$, every interval of cost at most one loses at most $(C_1+2)q$ in optimal color transport. The differences telescope for the actual successive color sets, using at most $1+A$ intervals. By (18),
$A\ge (L/8-C_0)/[(C_1+2)(1+\log L)]-1$, which gives $A\ge L/[64(C_1+2)\log L]$ for sufficiently large $L$. On the supplied sweeping construction, (18) and $A=O(L/\log L)$ in turn force at least one unit-cost interval to lose order $\log L$. This checks the required size of the bound on $D_\varepsilon$. The grid in §6 also suffices for (20): approximate a smooth unit-cost flow with $B_h<4$, subdivide into at most four pieces of edge cost at most one, and telescope the loss in (19). Uniform convergence of the inverse maps passes (19) to the limit, since the tests have a common modulus for fixed $\varepsilon$. [Sweeping construction, Corollary 2](papers/sweeping-parallel-bands.tex)

**The effect of optimizing the matches during a shear pulse.** Even with optimal rematching, a pulse of cost $4\tau$ can decrease $W_\varepsilon$ by at least $c\tau L$ when $0<\tau\le\varepsilon/8$. Here is an example with an explicit certificate for optimality across scales. Use $r_j=64^{-j}$, $1\le j\le J$, and $\varepsilon=r_J$. At level $j$ take positive squares of side $r_j/8$ with centers $(-r_j,16k r_j)$, and negative squares of the same side at $(r_j,16k r_j+r_j)$, for $0\le k<1/(16r_j)$ on the torus. Let $f$ be $+1$ or $-1$ in the indicated squares and zero elsewhere. Its positive mass at level $j$ is $r_j/1024$.

Initially one can match each positive square to its indicated negative square optimally within the pair and obtain a globally optimal plan. To check this, choose a pair of optimal local Kantorovich potentials with sum bounded by the cost on that product of squares. Shift the two potentials by opposite constants to equalize their suprema. Each supremum is then at most $\tfrac12\log(1+3r_j/\varepsilon)$, since the maximum distance within the product is below $3r_j$. Across different pairs of the same level the vertical distance is at least $(15-1/8)r_j$. Across distinct levels $i,j$ the horizontal distance is at least $(15/16)\max(r_i,r_j)$, whereas

$$
\sqrt{(1+3r_i/\varepsilon)(1+3r_j/\varepsilon)}
\le 4\sqrt{r_i r_j}/\varepsilon
\le \max(r_i,r_j)/(2\varepsilon).
$$

Thus the concatenated potentials satisfy every cross-pair constraint. Their dual value equals the cost of the local plans. This invokes compact-space Kantorovich duality for the continuous cost on each product. [Villani, Theorem 5.10](https://doi.org/10.1007/978-3-540-71050-9)

Choose a smooth periodic vertical shear $S_\tau(x,y)=(x,y+\tau g(x))$ with $g=+1$ on the positive squares and $g=-1$ on the negative squares. Two monotone transitions of $g$ suffice, of total variation four. In a matched pair of squares write $r=r_j$. The initial horizontal difference belongs to $[(2-1/8)r,(2+1/8)r]$ and the initial vertical difference to $[(1-1/8)r,(1+1/8)r]$, using the short lifts. At amplitude $a\in[0,\tau]$ the vertical difference $v$ has decreased by $2a$ and is still $\ge5r/8$. The length $d$ is at most $3r$. The rate of decrease of $c_\varepsilon(d)$ is $2v/[d(\varepsilon+d)]\ge1/(16r)$. Use the pushed-forward initial optimal plan as a competitor for the new minimum. It follows that

$$
W_\varepsilon(f)-W_\varepsilon(f\circ S_\tau^{-1})
           \ \ge\ \tau J/16384,\qquad 0<\tau\le r_J/8.                 \tag{21}
$$

Binary states realize at least half of (21), for every fixed $J,\tau$, by the cell-mean approximation in (19). Take a fine dyadic grid aligned with the squares. In the zero-density cells fill half the area with each color using a further dyadic subdivision. This choice keeps the positive squares fully blue. It can also be realized up to arbitrarily small area error by a smooth flow from $A_1$: permute equal fine squares and smooth adjacent swaps as in §6. An area error $\eta$ changes either transport value by at most $2L\eta$, by duality. Preparation here can require large cost. The largest blue square is carried by a rigid translation for every amplitude. For $J\ge3$ it contains a disk of radius $\varepsilon$ after every pulse, and preparation error less than $\pi\varepsilon^2/8$ leaves its blue fraction above $3/4$. Repeating the probe therefore gives no mixing counterexample.

One can also bound the **finite** change in (21) for the displayed signed density. For amplitude $a=|\tau|>0$, every matched pair starting in a positive square of level $j$ has horizontal separation from any negative square at least $(15/16)r_j$, throughout the motion. Its logarithmic cost changes by at most $\log(1+3a/r_j)$. Test with an optimal plan in either time direction to get

$$
|W_\varepsilon(f)-W_\varepsilon(f\circ S_\tau^{-1})|
  \le\frac1{1024}\sum_{j=1}^{J} r_j\log(1+3a/r_j)
  \le C a\,\min\{J,\,1+\log^+(1/a)\}\qquad(0<a\le1).                 \tag{22}
$$

The scales $r_j\ge a$ cost at most $3a$ each. For $r_j<a$, the geometric series weighted by $1+\log(a/r_j)$ costs $O(a)$ in total. The bound $3Ja$ holds at every scale cutoff. Successive pulses of this same shear have one net amplitude, so the large initial derivative in (21) does not persist for unit amplitude. Equations (21)–(22) rule out summing a bound $C\tau(1+\log L)$ for arbitrarily short pulses, even after optimizing over opposite-color matches. Equation (20) permits a bounded mean change of integer values on an entire unit-cost interval. Controlling that change for general flows remains open.

## 8. Square averages on separated scales

The unit-cost gap (20) can be expressed using ordinary square averages. For $0<r\le1$ let $K_r$ be the uniform probability density on the axis-parallel square of side $r$ centered at zero on the torus. Set

$$
n=\lceil L/\log2\rceil,\quad m=\lceil\log_2 L\rceil,\quad
B=2^m,\quad K=\lfloor n/m\rfloor,\qquad
F_\varepsilon(f)=\sum_{i=1}^{K}\|K_{B^{-i}}*f\|_1.
$$

For $|f|\le1$ of mean zero, one has

$$
\left|W_\varepsilon(f)-\frac{\log2}{2}
       \sum_{j=1}^n\|K_{2^{-j}}*f\|_1\right|\le2\|f\|_1,\qquad
\left|W_\varepsilon(f)-\frac{m\log2}{2}F_\varepsilon(f)\right|
       \le(2+m\log2)\|f\|_1 .                                          \tag{23}
$$

To see the first bound, translate a nested dyadic square grid on the torus by one uniform shift $\omega$. Write $Q_j(x)$ for the half-open cell of side $r_j=2^{-j}$ containing $x$. On the finest cells put the tree distance $\delta_\omega(x,y)=(\log2)\sum_{j=1}^n{\bf1}_{Q_j(x)\ne Q_j(y)}$. Each tree edge has length $(\log2)/2$. If the last common cell has level $k$ (including the root), then $d(x,y)\le\sqrt2\, r_k$ and $\delta_\omega=\log(r_k/r_n)$. Since $\varepsilon/2<r_n\le\varepsilon$, this gives $c_\varepsilon(d)\le\delta_\omega+\log(1+\sqrt2)$. Conversely, the probability of separation at level $j$ is at most $\min(1,\sqrt2\,d/r_j)$ by the two coordinate boundary probabilities. The sum over $r_j\ge d$ is at most $2\sqrt2$. The number with $r_j<d$ is at most $2+\log_2(1+d/\varepsilon)$. Thus $\mathbb E_\omega\delta_\omega\le c_\varepsilon(d)+4$.

For each shift the optimal tree transport cost is $(\log2)/2$ times $\sum_{j,Q}|\int_Q f|$, by the tree transport formula of Evans and Matsen, §2, equation (5), applied to the leaf marginals of $f^\pm$. Matching within the finest cell costs zero for this distance, so a transport between leaves lifts by using the conditional marginals in each cell. Averaging the sum at level $j$ over the common shift gives $\|K_{r_j}*f\|_1$. The pointwise comparison bounds $W_\varepsilon$ above by the optimal tree cost plus $\log(1+\sqrt2)\|f\|_1/2$. For the other direction test all trees with one fixed $c_\varepsilon$-optimal plan and apply the expected comparison. This proves the first inequality. For the second, the norms $a_j=\|K_{2^{-j}}*f\|_1$ increase from $a_0=0$ to at most $\|f\|_1$, since a square splits into four smaller squares. Replacing a full block of $m$ norms by $m a_{im}$ incurs error at most $m(a_{im}-a_{(i-1)m})$. Summing this variation and dropping the last incomplete block gives (23). [Evans–Matsen, tree transport formula, equation (5), p. 576](https://matsen.fhcrc.org/papers/evans2012phylogenetic.pdf)

For a half-area coloring $D$ and $T=X_1$, the remaining estimate takes the form

$$
\boxed{\displaystyle
\sup_{\substack{0<\varepsilon<1/16,\ |D|=1/2\\
           b\ {\rm smooth},\ \operatorname{div}b=0,\ A(b)\le1}}
      \big[F_\varepsilon(f_D)-F_\varepsilon(f_{T(D)})\big]<\infty .}    \tag{24}
$$

The square norms in this expression use the same velocity and the same coloring at every scale. Taking the supremum over $D$ in (23) at the two endpoints shows that finiteness in (24) is equivalent to $D_\varepsilon(T)\le C(1+\log L)$ on unit-cost intervals, hence to (20). This also permits the triangular grids of (15) as tests by the four-interval argument in §7.

**Direct proof conditional on (24).** Initially $\|K_R*f_{A_1}\|_1\ge1-2R$, since only squares centered within $R/2$ of the two interfaces can contain both colors. If $D$ is mixed, its disk average of $f_D$ at radius $\varepsilon$ is everywhere bounded in modulus by $1/2$. Translating an $R$-square by $h$ changes area at most $2R(|h_1|+|h_2|)$ in symmetric difference. Averaging that estimate over the disk gives $\|K_R*f_D\|_1\le1/2+2\sqrt2\,\varepsilon/R$, by comparing with the square average of the disk averages. Now $\sum_{i=1}^K B^{-i}\le1/(B-1)$ and $\sum_{i=1}^K\varepsilon B^i<2/(1-1/B)$ since $B^{-K}\ge r_n>\varepsilon/2$. Thus for $B\ge4$,

$$
F_\varepsilon(f_{A_1})-F_\varepsilon(f_{X_1(A_1)})
 \ \ge\ K/2-\frac{2}{B-1}-\frac{4\sqrt2}{1-1/B}
 \ \ge\ K/2-9 .
$$

If $C_2\ge1$ bounds (24), subdivide the flow into at most $1+A$ intervals of cost at most one. The signed losses of $F_\varepsilon$ telescope, giving $(1+A)C_2\ge K/2-9$. Since $K\ge L/(2\log L)-1$, this proves $A\ge L/(8C_2\log L)$ for all sufficiently large $L$. Only (24) is missing in this argument. The sweeping construction forces a loss bounded below by an absolute positive constant on at least one such interval.

At a single side $R$ the absolute loss is at most $2\sqrt2 A$. Indeed for transported $f_t$ with $|f_t|\le1$, the source term in the transport equation for $K_R*f_t$ is
$\int f_t(z-h)[b(t,z)-b(t,z-h)]\cdot DK_R(dh)$.
The $L^1$ translation estimate used in (10) and $\int |h|\,|DK_R|(dh)\le(R/\sqrt2)(4/R)$ bound its $L^1$ norm by $2\sqrt2\|D_x b(t)\|_1$. Integrate along the area-preserving flow. The computation for smooth initial densities extends by $L^1$ approximation to binary colors. Summing gives $2\sqrt2 K A$. The dependence on $K$ in this homogeneous bound can already be seen in one smooth shear.

**Testing the time dependence in (24).** Even the widely separated square sizes in $F_\varepsilon$ can all lose imbalance at once. Assume $B\ge64$ and use the square construction of §7 with scales $s_i=B^{-i}/4$ in place of $r_j$, retaining the side $s_i/8$, horizontal centers $\mp s_i$, vertical offset $s_i$, and period $16s_i$. Its duration now satisfies $0<\tau\le s_K/8$. The signed density $f$ and the smooth shear $S_\tau$ have

$$
F_\varepsilon(f)-F_\varepsilon(f\circ S_\tau^{-1})
          \ \ge\ K\tau/4096,\qquad A(S_\tau)=4\tau.                    \tag{25}
$$

Fix one measured square side $R=4s_i$ and write $s=s_i$. After convolution each coarser column is horizontally separated from every other column, so its integral of the absolute value is invariant under its vertical translation. Each finer level has vertical period $16s_\ell$ dividing $R$. Its square average at fixed horizontal coordinate $x$ is therefore constant in the vertical coordinate and independent of the shear. The two columns of level $i$ both have nonzero horizontal averages only when $|x|\le17s/16$ on the centered lift. At these $x$ the window of width $R$ contains both complete horizontal projections of every finer pair, so the finer contributions cancel. At an $x$ with only one active column of level $i$, adding its vertical translate to a constant leaves the integral of the absolute value unchanged.

Where both columns are present, their vertical profiles are two nonnegative multiples of the same symmetric trapezoid in each period. Their separation decreases from $s$ to $s-2\tau$. The overlap of any two superlevel intervals increases or stays constant as their centers approach, so the integral of the absolute difference can only decrease. The neighboring periods cannot overlap at these separations. For $|x|\le s/2$ both columns occur with full horizontal weight $s/(8R)=1/32$. The vertical trapezoid of the normalized interval average also has height $1/32$, with nonempty interior superlevel widths between $R-s/8$ and $R+s/8$. At separation $u\in[s-2\tau,s]$ each pair of equal such intervals has symmetric difference of length $2u$. Integrating in height, multiplying by the horizontal weight, by the $1/(16s)$ periods and by the horizontal length $s$, gives a decrease $\tau/4096$. Summing over the measured sides gives (25).

For an arbitrary net amplitude only the overlap of the two columns of the measured level can change its norm. Its change in either direction is bounded by that level's total unsigned mass $2s_i/1024$. Thus the loss in $F_\varepsilon$ over any number of repetitions is bounded by $\sum_i 2s_i/1024$. Binary colorings realize arbitrarily accurate approximations at both snapshots by the cell-mean construction in §7. Indeed the approximating signs converge weakly against every $L^1$ test, also after a fixed shear, and convolution with each of these finitely many square kernels then converges in $L^1$ by dominated convergence. The largest positive square stays monochromatic under the shear and contains a disk of radius $\varepsilon$ for all sufficiently large $L$. The construction rules out an upper bound proportional to the cost of each short pulse in (24). The absolute bound on the loss over an entire unit-cost interval is open.

## 9. A unit-cost flow from the prescribed initial half

Let $T$ range over time-one maps of smooth divergence-free fields of cost at most one on the unit torus. Write $u_T={\bf1}_{T(A_1)}$. For $0<\rho<1/16$ put

$$
U(\rho)=\sup_T\int_{\mathbb T^2}\fint_{B_\rho(0)}
                 |u_T(z+h)-u_T(z)|\,dh\,dz .
$$

Suppose a smooth flow of cost $A$ mixes $A_1$ at scale $\varepsilon<1/16$. There are an integer $M\le C(1+A)^{3/2}$ and a single admissible $T$ in this definition for which

$$
\int_{\mathbb T^2}\fint_{B_{\varepsilon/M}(0)}
       |u_T(z+h)-u_T(z)|\,dh\,dz\ \ge\ \frac{c}{1+A}.                 \tag{26}
$$

**Simulating the periodic field in a square.** Subtract the spatial mean in the translating frame of §2, with initial shift zero. This preserves the initial half, translates the final mixed set, and preserves cost. Denote the resulting field by $v=J\nabla\psi$, where $J(a,b)=(-b,a)$ and $\psi$ is periodic of mean zero. At each time $\|\psi\|_1+\|\nabla\psi\|_1\le C\|Dv\|_1$ and $\|v\|_1\le\sqrt2\|Dv\|_1$. Here and below the unmarked norms of periodic functions are on one torus. [Neon, Lemma 2.4 and proof of Proposition 3.2](notes/full/neon-research.md)

Fix $\theta\in C_c^\infty((-3,3)^2)$ equal to one on $[-2,2]^2$. For any integer $n\ge1$, on the plane set $v_n=J\nabla[\theta(\cdot/n)\psi]$, using the periodic lift of $\psi$. By the product rule its spatial gradient is bounded in integral by the integrals of $C(|D^2\psi|+n^{-1}|\nabla\psi|+n^{-2}|\psi|)$ over $[-3n,3n]^2$. This square consists of $(6n)^2$ period cells. Consequently the time-integrated planar cost is at most $C_\theta n^2 A$. For $z_0=(1/2,1/2)$ and $M\ge16n$ use $w(t,z)=v_n(t,M(z-z_0))/M$ in the torus chart about $z_0$, extended by zero. Its cost is at most $C_\theta n^2A/M^2$. A lifted original trajectory that stays in $[-2n,2n]^2$ agrees throughout with the simulated one after $x\mapsto z_0+x/M$, by uniqueness of smooth ODE solutions. This applies also when tracing trajectories backwards.

**Preparing the colors.** Choose $n$ to be the least power of two at least $512(1+A)$ and $M=\lceil C_*n\sqrt{1+A}\rceil$ with an absolute $C_*\ge16$ to be fixed below. In the square $Q=z_0+[-2n,2n)^2/M$ of side $S=4n/M$, the given $A_1$ starts as its lower half. We need the periodic pattern $\mathbf1_{A_1}(M(z-z_0)\bmod\mathbb Z^2)$ there. Suppose a square of side $S$ contains horizontal periods of height $H=S/2^j$, each colored on its lower half. Exchange the second and third quarters of every period. In columns of width $H/4$ this exchanges adjacent $H/4$-squares. A half turn of their union followed by a half turn of each square gives the two translations. Lemma 4 of the sweeping-bands manuscript realizes these turns smoothly outside arbitrarily small area, with cost $O(H^2)$ per pair. There are $4(S/H)^2$ pairs, and the resulting period is $H/2$. Composing $\log_2(4n)$ such refinements gives period $1/M$ with the required phase since the base coordinate of the bottom is $-2n$. The whole preparation is supported in $Q$, costs at most $C n^2\log(4n)/M^2$, and its erroneous colors occupy area at most any prescribed $\eta>0$. For the last assertion sum the errors of the finitely many turns, using preservation of area at every step. [*Sweeping parallel bands*, Lemma 4 and rectangle exchanges](papers/sweeping-parallel-bands.tex)

Concatenate this preparation with $w$. Smooth time changes constant to all orders at the joins preserve endpoints and cost. Since $n<1024(1+A)$, the combined cost is at most $C n^2[A+\log(4n)]/M^2\le1$ for an absolute choice of $C_*$. In particular $M\le C(1+A)^{3/2}$. The central square $Q_0=z_0+[-n,n)^2/M$ has area $p=4n^2/M^2\ge c/(1+A)$. Take $\eta=p/1024$.

**Counting pairs in the final image.** Condition the first point of the $\varepsilon/M$-disk law to lie in $Q_0$. In the unscaled coordinates it is uniform on $[-n,n)^2$ and the independent offset is uniform on $B_\varepsilon(0)$. Each endpoint modulo the integer lattice is uniform. In the original mixed set the probability of opposite colors is at least $1/4$, by conditioning on the first point. Under the original flow, the mean length of either backwards path is $\int_0^1\|v(t)\|_1\,dt\le\sqrt2 A$ by area preservation. The probability that either length reaches $n/2$ is at most $4\sqrt2 A/n<1/64$. All remaining paths stay in $[-2n,2n]^2$ since their final coordinates have sup norm at most $n+\varepsilon$. Their true initial colors are read from the desired stripes in $Q$. Each conditioned physical endpoint has density at most $1/p$, also after applying the inverse of the simulation. Thus the probability of an incorrect read at either endpoint is at most $2\eta/p$. The conditional probability of disagreement exceeds $1/8$. Multiplying by $p$ proves (26).

**The same scaling for lifted pairs.** For comparison, let $\omega_a(R)$ be the supremum, over cost at most $a$ and fixed shifts $0<|h|\le1/8$, of the area where $|\widehat X_1(x+h)-\widehat X_1(x)|>R|h|$, using equivariant lifts. Carbon calls $\omega_1$ the single-shift tail $\omega_*$. For this test omit the color preparation. Given a smooth field take the integer $n>2+\int_0^1\|v(t)\|_\infty\,dt$, so *every* prescribed pair starting at a point of the central square and at its translate stays inside the replicated region. Take $M=\lceil C_*n\sqrt{1+a}\rceil$. The simulated field has cost at most one. In $Q_0$ the ratio at the fixed shift $h/M$ is exactly the original lifted ratio at $h$. Periodicity gives precisely $p$ times the original bad area there, with $p\ge c/(1+a)$ independently of $n$. Hence

$$
\omega_a(R)\le C(1+a)\omega_*(R),\qquad
1+A\ \ge\ \frac{c}{\omega_*(1/(16\varepsilon))}
\quad\text{for an }\varepsilon\text{-mixer}.                            \tag{27}
$$

For the second inequality apply the inverse disk test of (14). On mass at least $1/16$ the end distance is at least $1/8$ and $|h|\le\varepsilon$. Integrating over $h$ therefore gives $\omega_A(1/(16\varepsilon))\ge1/16$. The translating frame preserves differences in the lift. This uses the same threshold throughout the original time interval. Carbon's square-root ceiling in Theorem 11.1(2) applies to the scheme that subdivides time and assigns successive thresholds to slabs. The upper bound $\omega_*(R)\le C(1+\log\log R)/\log R$ would now give the sharp mixing rate by (27). Carbon proves the matching lower tail and the weaker upper tail $3\cdot10^6/\log\log R$. [Carbon, Theorems 11.1(2) and 15.2(1)](notes/full/carbon-research.md)

The fixed-shift bound also controls the color probability directly. Trace the $\rho$-disk law backwards under any unit-cost $T$. Its first inverse endpoint is uniform, so it has probability $4s$ to be within $s$ of the two initial boundary circles, for $0<s<1/4$. Otherwise opposite colors require inverse distance at least $s$. For each fixed nonzero offset $h$ in the disk this gives a lifted stretch greater than $s/(2\rho)$ on all such pairs. Averaging and taking the supremum gives $U(\rho)\le4s+\omega_*(s/(2\rho))$. Taking $s=\sqrt\rho$ and using Carbon Theorem 15.2(1) gives $U(\rho)=O(1/\log\ell)$ as $\ell=\log(1/\rho)\to\infty$.

**The remaining one-radius estimate.** For (26) one needs only

$$
\boxed{\quad U(\rho)\le C\,\frac{1+\log\ell}{\ell},
       \qquad \ell=\log(1/\rho),\quad 0<\rho<\rho_0.\quad}              \tag{28}
$$

Indeed take $\rho=\varepsilon/M$. If $A\ge L$ the target already holds. Otherwise $L\le\ell=L+\log M\le L+C+\tfrac32\log(1+L)\le2L$ for large $L$. Equations (26) and (28) then give $1+A\ge c' L/(1+\log(2L))$, and hence $A\ge c'' L/\log L$ for sufficiently large $L$. Conversely, applying (26) to the supplied sweeping construction gives $U(\rho)\ge c\,\log\ell/\ell$ along radii tending to zero. This verifies the scale of (28) on the benchmark. The small simulation itself leaves disks in the upper and lower half-torus unchanged, so it supplies no cheaper global mixer. [*Sweeping parallel bands*, Corollary 2](papers/sweeping-parallel-bands.tex)

Equivalently, (28) asks for a Fourier energy bound for this **same prescribed initial half**. If $\eta_1$ is the normalized uniform density on the unit disk in the plane, then Parseval gives the disagreement for $T$ as $2\sum_k|\widehat u_T(k)|^2[1-\widehat\eta_1(\rho k)]$, since the difference of two binary values has equal absolute value and square. The bracket is at most $C\min(1,|\rho k|^2)$ by symmetry and the second moment. It is bounded below by a positive constant for $|\rho k|\ge1$, by continuity, strict inequality $|\widehat\eta_1(\xi)|<1$ for $\xi\ne0$, and the Riemann–Lebesgue lemma. Thus (28) is equivalent up to absolute constants to

$$
\sup_T\sum_{|k|\ge N}|\widehat u_T(k)|^2
       \le C\frac{1+\log\log N}{\log N}\qquad(N\ge N_0).                \tag{29}
$$

One direction tests $\rho=1/N$. In the other direction split at $N=\rho^{-1/2}$, using $\|u_T\|_2^2=1/2$ for an $O(\rho)$ low-frequency contribution. Neither (28) nor (29) has been established for general unit-cost flows.

**Transfer between comparable scalar frequencies.** Choose the cutoff of §5 to satisfy $0\le\chi\le1$. Write $u(t)={\bf1}_{X_t(A_1)}$, $E_r(t)=\|P_r u(t)\|_2^2$ and $\Psi_b(f,g)=\int f\,b\cdot\nabla g$. For $N$ sufficiently large let $B=\lceil\log N\rceil\ge16$. Take all thresholds $r_i=\sqrt N\, B^i\le N/2$, $i=0,\ldots,K-1$. Thus $K\asymp\log N/\log\log N$ and $K/B$ is bounded. Put $m_i=(P_{Br_i}-P_{r_i/B})u$. The error from retaining only the two scalar factors in the same frequency band satisfies

$$
\left|\frac12\sum_i[E_{r_i}(1)-E_{r_i}(0)]-
   \sum_i\int_0^1\Psi_{b(t)}(m_i,P_{r_i}^2m_i)\,dt\right|
 \le C(K/B)A.                                                           \tag{30}
$$

To verify this, fix $r=r_i$ and abbreviate $P=P_r$, $a=P_{r/B}u$, $m=m_i$, $h=(I-P_{Br})u$. The transport equation tested on the finitely many Fourier modes of $P$ gives $E'_r/2=\Psi_b(u,P^2u)$. Each coefficient is differentiable by the smooth flow representation, including for the initial indicator. Since $P^2 a=a$, $P^2 h=0$, and $\operatorname{div}b=0$, skew symmetry gives exactly

$$
\Psi_b(u,P^2u)-\Psi_b(m,P^2m)
       =\Psi_b((I-P^2)u,a)+\Psi_b(h,P^2m).
$$

In the first term use $b-P_{r/4}b$ in place of $b$. The omitted product $P_{r/4}b\cdot\nabla a$ has frequencies at most $r/2+2r/B<r$, disjoint from $(I-P^2)u$. The kernel moment bound of §5 gives $\|b-P_{r/4}b\|_1\le C\|Db\|_1/r$, and $\|\nabla a\|_\infty\le Cr/B$ by the derivative kernel's $L^1$ norm. In the second term use $b-P_{Br/4}b$, since $Br/2+2r<Br$. Here $\|\nabla P^2m\|_\infty\le Cr$ and the velocity remainder costs $C\|Db\|_1/(Br)$. All undifferentiated scalar factors have uniformly bounded supremum by the kernel $L^1$ norms and $|u|\le1$. Thus each error is at most $C\|Db\|_1/B$. Integration and summation prove (30).

For the actual transported half and its smooth velocity, (29) is equivalent to the bound

$$
\sup_{A\le1,\ N\ge N_0}
   \left[-\sum_{i=0}^{K-1}\int_0^1
     \Psi_{b(t)}(m_i,P_{r_i}^2m_i)\,dt\right]<\infty .                 \tag{31}
$$

Indeed $D_r(t)=1/2-E_r(t)$ lies between the scalar Fourier tails above $2r$ (inclusive) and above $r$. For the initial half $D_r(0)\le C/r$, since its nonconstant coefficients lie on the vertical axis and have magnitude at most $1/(\pi |k|)$. A tail of mass $q$ above $N$ at time one contributes at least $Kq$ to $\sum_i D_{r_i}(1)$. Using (30), (31) bounds this sum by $C(1+K/B+K/\sqrt N)$, giving (29). Conversely, (29) bounds every $D_{r_i}(1)$ by $C(1+\log\log N)/\log N$ since $r_i\ge\sqrt N$. Their sum is bounded, which gives (31) by (30).

The factors $m_i$ have bounded overlap in Fourier space, so $\sum_i\|m_i(t)\|_2^2\le C$ by Parseval. This global $L^2$ bound leaves open the signed interaction with gradients concentrated where the scalar oscillates. For example the commutator bound $|\Psi_b(m,P_r^2m)|\le C\|Db\|_\infty\|m\|_2^2$ follows by symmetrizing the kernel in its two variables and using $\int d(h,0)|\nabla K_r(h)|\,dh\le C$ for the kernel of $P_r^2$. The available cost integrates $\|Db\|_1$. The known propagation estimates of Brué and Nguyen require $p>1$ in their gradient norm. Huysmans and Rimah Said's BV estimate uses an iterated exponential and does not give (29). [Brué–Nguyen, Corollary 2.11 and Open Question 3.13](https://arxiv.org/pdf/1806.03466) · [Huysmans–Rimah Said, Theorem A and Corollary B](https://arxiv.org/pdf/2504.03023)

**One smooth initial Fourier mode suffices.** It would also suffice to bound one column of the transport operator by

$$
\boxed{\quad
\sup_{\operatorname{cost}(b)\le1}
\sum_{|k|\ge N}\left|\int_{\mathbb T^2}
       e^{2\pi i(x_1-k\cdot X_1(x))}\,dx\right|^2
 \le C\,\frac{1+\log\log N}{\log N},\qquad N\ge N_0.\quad}             \tag{32}
$$

The coefficients here are exactly those of $f\circ X_1^{-1}$, $f(x)=e^{2\pi i x_1}$, by area preservation. By the disk multiplier calculation for (29), (32) would bound the mean **squared** increment of that tracer on the $\rho$-disk law by $C(1+\log\ell)/\ell$. The calculation works for complex values by Parseval. It suffices to prove (32) for simultaneous finite sums of rational shears with one constant independent of the number of directions. Carbon's Fejér approximants have no greater cost, and their inverse maps converge uniformly. The transported $f$ therefore converges in $L^2$, which passes the whole Fourier tail to the limit by orthogonal projection. [Carbon, Proposition 1.1, proof steps 1–3](notes/full/carbon-research.md)

To use this for a mixer, increase $C_*$ in (26) so its constructed $T$ costs at most $1/2$. This changes only the absolute constants in (26). Set $s=1/4$. The horizontal shear $S(x,y)=(x+s{\bf1}_{A_1}(x,y),y)$ is the almost-everywhere limit of smooth shears of cost at most $2s=1/2$, by positive periodic convolution of its profile. If $f_V=f\circ V^{-1}$, then

$$
 f_{T\circ S}\,\overline{f_T}=e^{-2\pi i s u_T},\qquad
 |\delta_h e^{-2\pi i s u_T}|^2=4\sin^2(\pi s)|\delta_h u_T|.
$$

Here $\delta_h g(z)=g(z+h)-g(z)$. Since both factors have modulus one, the squared increment of their product is at most $2(|\delta_h f_{T\circ S}|^2+|\delta_h f_T|^2)$. The estimate from (32) applies to $T$ and to each smooth composition $T\circ S_j$. It passes to $T\circ S$ by dominated convergence for the disk law, since both marginals are uniform. Consequently (26) gives $c/(1+A)\le C(1+\log\ell)/\ell$ for the same $\rho=\varepsilon/M$, and the calculation after (28) proves the target. Applied to the sweeping construction, this argument forces mean squared increments of order at least $\log\ell/\ell$ along a sequence even for this smooth initial mode.

For the other direction of comparison, (28) implies (32) directly. On the circle a uniformly translated half-interval separates $a,b$ with probability $2d_{\mathbb T}(a,b)$, and $|e^{2\pi i a}-e^{2\pi i b}|^2\le 4\pi^2d_{\mathbb T}(a,b)$. Apply this to the first coordinates of two inverse endpoints. Every translated vertical half is an isometric image of $A_1$. Conjugating the flow by that isometry preserves cost, area and the disk law, so (28) bounds the resulting averaged color disagreement. This bounds the squared increment of $f_T$, which by taking $\rho=1/N$ gives (32). No uniform estimate of the size in (32) is known from the supplied results.

**Why the logarithmic bound on the derivative of the flow leaves (32) open.** The variational ODE and Gronwall give $\int\sup_t\log\|DX_t(x)\|_{\rm op}\,dx\le A$ by incompressibility. Even a bound tending to zero on this integral permits almost all of the energy of the initial mode to move above $N$. Take $T_t(x,y)=(x+t a_n(y),y)$, where $a_n$ alternates between $0$ and $1/2$ on the two halves of each period $1/n$. Smooth the $2n$ jumps by positive periodic convolution of radius $\delta=n^{-3}$, for $n\ge4$. The transitions are monotone, have total length at most $4n\delta$, and $|a_n'|\le C/\delta$. Thus $\int\sup_t\log\|DT_t\|_{\rm op}\le4n\delta\log(1+C/\delta)\to0$. The energy at time one is that of $e^{2\pi ix}e^{-2\pi i a_n(y)}$. The second factor has period $1/n$ and its mean has modulus at most $8n\delta$, by comparison with the alternating signs. Every nonconstant vertical frequency has magnitude at least $n$, so at least $1-(8n\delta)^2$ of the energy lies above threshold $N=n$ (inclusive). The physical cost is $\operatorname{TV}(a_n)=n$. Dividing the shear amplitude by $n$ gives cost one and Fourier tail at most $\pi^2/n^2$ by comparison with $e^{2\pi ix}$. Both amplitudes preserve $A_1$ exactly. The single-shear pair estimate also holds by isometric conjugation of a vertical shear. [*Mixing by turns and shears*, Lemma 4](papers/turns-and-shears.tex)

## 10. Partial quadratic transport of opposite colors

Take $p=1/16$, $\varepsilon<1/16$, $L=\log(1/\varepsilon)$ and $B=1+\log L$. In the final disk law of (14), restrict to $x\in X_1(\{1/8\le y_2\le3/8\})$ and $y\notin X_1(A_1)$, then multiply by a constant in $(0,1]$ to obtain mass exactly $p$. Denote the marginals by $\mu_1,\nu_1$. Transport them to time $t$ by $X_t\circ X_1^{-1}$ to get $\mu_t,\nu_t$. Every marginal has density at most one. The supports at time zero are at distance at least $d_0=1/8$. At time one the restricted disk law couples them at distance at most $\varepsilon$. These conclusions hold for every mixer in §1. [Disk test (14)](#6-a-fixed-coupling-and-three-edge-directions)

For $0\le q\le p$ let $c(q,t)$ be the infimum of $\int d(x,y)^2\,d\pi$ over positive measures of mass $q$ with $\pi_1\le\mu_t$, $\pi_2\le\nu_t$. Write $D(q,t)=\max(c(q,t),q\varepsilon^2)$ and $I=[p/2,p]$. Compactness gives a minimizer $\pi_{q,t}$. Mixing and the endpoint separation give

$$
 d_0^2q\le c(q,0)\le q,\qquad c(q,1)\le q\varepsilon^2,\qquad
 p(L-\log 8)\le
 J:=\int_I\log\frac{D(q,0)}{D(q,1)}\,dq\le p L .                    \tag{33}
$$

For fixed $t$, $c$ is increasing and convex in $q$ by restriction and convex combination of plans. Its slope is at most the squared diameter by coupling additional equal portions of the unused marginals. At a mass of differentiability put $\lambda=\partial_q c$. Every minimizing plan satisfies $r^2\le\lambda$ almost everywhere, where $r=d(x,y)$. Indeed, removing mass $\delta$ restricted to $r^2>\lambda+\eta$ would give $c(q-\delta,t)\le c(q,t)-\delta(\lambda+\eta)$ for arbitrarily small $\delta$. The same bound on chord lengths holds at every mass using the left derivative. At fixed $q$, testing the transported plan in both time directions shows that $c$ is Lipschitz in $t$, uniformly in $q$ for this smooth velocity. The optimizer sets have compact sections and closed graph by weak compactness, this continuity and continuity of the transported marginals. The compact-section measurable selection theorem gives a Borel choice in $(q,t)$.

Let $h$ be the representative of $y-x$ in $[-1/2,1/2)^2$, with $|h|=r$, and write $\delta b=b(t,y)-b(t,x)$ and $w(t)=\int|D_x b(t,z)|_F\,dz$. Each $\pi_{q,t}$ is also optimal between its own two marginals, since a cheaper coupling would be feasible in the partial problem. Those marginals have densities bounded by one. The compact-space duality theorem and Lemma 3.3(b) of Cordero-Erausquin, McCann and Schmuckenschläger put every such optimizer on the graph of the quadratic optimal map. Theorem 4.2(a) excludes the cut locus almost everywhere. Therefore $h$ agrees almost everywhere with the optimal geodesic displacement. The intermediate measures $(x+s h)_\#\pi_{q,t}$ have density bounded by one for every $0\le s\le1$, by the Jacobian inequality on the flat torus, applied after normalizing the mass by $q$ and then scaling back. At each $t$ of time differentiability the first identity below holds. The inequality holds wherever $\partial_q c$ exists.

$$
 \partial_t c(q,t)=2\int h\cdot\delta b\,d\pi_{q,t},\qquad
 \frac{2}{c}\int |h\cdot\delta b|\,d\pi_{q,t}
           \le 2 w(t)\frac{\partial_q c}{c}.                          \tag{34}
$$

For the identity, transport the chosen plan from $t$ in both directions along the smooth flow. Evaluating its squared lengths using the chosen lifts continued from time $t$ gives a differentiable upper bound on the optimal value, with equality at $t$. For the inequality integrate $|D_x b|_F r^2$ along the straight interpolation, use $r^2\le\lambda$, and apply its density bound. All logarithms of $D$ on $I$ are Lipschitz for fixed $\varepsilon$. In differentiating in time one can discard $c\le q\varepsilon^2$, since the time derivative of $D$ vanishes almost everywhere there. [Cordero-Erausquin, McCann and Schmuckenschläger, Theorems 3.2 and 4.2, Lemma 6.1 and (77)–(78)](https://www.math.toronto.edu/mccann/papers/cms.pdf)

**Contributions bounded directly by the cost.** Restrict first to times when $D(p,t)\le L D(p/2,t)$. Integrating (34) over the active masses $c>q\varepsilon^2$ costs at most $2w(t)\log L$, because on those masses $\partial_q c/c=\partial_q\log D$ and $D$ is nondecreasing outside them as well. At the other times, the contribution of all chords with $r^2\le Bc/q$ is bounded by $2B w(t)/q$ for each active $q$, by the same interpolation calculation with the new upper bound on $r^2$. Integrating on $I$ costs $2B(\log 2)w(t)$.

There is also the following estimate, for every $K\ge1$ and fixed time:

$$
 \int_I \frac{2}{c(q,t)}
       \int_{r\ge c(q,t)^{1/4}/\sqrt K}|h\cdot\delta b|\,d\pi_{q,t}\,dq
       \ \le\ C K w(t).                                               \tag{35}
$$

Here $c(q,t)>0$ on $I$ since inverse transport by a smooth diffeomorphism takes the supports back to separated sets. Write $v^*(s)$ for the decreasing rearrangement of $|b(t,\cdot)-\bar b(t)|$, extended by zero past area one, and $V(m)=\int_0^m v^*(s)\,ds$. In a bin $a/2<r\le a$, $a=2^{-j}$, $j\ge0$, the selected mass is at most $4c/a^2$. By domination of both marginals and Hardy–Littlewood rearrangement its integral of $|\delta b|$ is at most $2V(4c/a^2)$. A nonempty contribution requires both $\partial_q c\ge a^2/4$ and $c\le K^2 a^4$. Changing variables from $q$ to the increasing $c$ therefore bounds its contribution to (35) by

$$
 \frac{16}{a}\int_0^{4K^2a^2} V(m)\,\frac{dm}{m}.
$$

After Tonelli, the kernel multiplying $v^*(s)$ in this sum, up to the factor $16$, is
$\sum_{a\ge \sqrt{s}/(2K)}a^{-1}\log(4K^2a^2/s)$. Starting with the smallest allowed dyadic $a$, the successive terms are bounded by $C K(j+1)2^{-j}/\sqrt{s}$. Thus the sum is at most $CK/\sqrt{s}$. The endpoint Sobolev–Lorentz estimate $\int_0^1 v^*(s)\,ds/\sqrt{s}\le C w(t)$ proves (35). To use the planar theorem on the torus, multiply the periodic zero-mean velocity by a fixed smooth cutoff equal to one on a fundamental square. The gradient cost of the cutoff term is bounded by the torus $L^1$ Poincaré inequality. [Spector and Van Schaftingen, Theorem 1, §2 (2.1) and §3](https://arxiv.org/pdf/1811.02691) · [Neon, Lemma 2.4](notes/full/neon-research.md)

Use $K=B$ in (35). The only remaining time and mass parameters and chord lengths are

$$
 \begin{gathered}
 D(p,t)>L D(p/2,t),\qquad q\in I,\qquad c(q,t)>q\varepsilon^2,\\
 \mathcal H(q,t)=
 \left\{(x,y):\ \sqrt{B c(q,t)/q}<r<
                        c(q,t)^{1/4}/\sqrt B\right\}.
 \end{gathered}                                                       \tag{36}
$$

Define the **signed** contribution $\mathcal R$ by integrating
$-2c(q,t)^{-1}\int_{\mathcal H(q,t)} h\cdot\delta b\,d\pi_{q,t}$ in $dq\,dt$ over the parameters in (36). The fundamental theorem of calculus, (33), the two bounds following (34), and (35) give, with an absolute constant,

$$
 |J-\mathcal R|\le C A B .
 \qquad\boxed{\ \mathcal R\ \le\ C'(1+A)B\quad
        \text{for all smooth flows mixing at scale }\varepsilon\ ?\ }   \tag{37}
$$

For this partition, assign chords satisfying both discarded length tests to the short class. Both estimates bound absolute contributions and remain valid on any subplan. If the boxed estimate holds with an absolute $C'$, then $p(L-\log8)\le C A B+C'(1+A)B$ proves $A\ge c_* L/\log L$ for all sufficiently large $L$. Conversely, the claimed sharp bound for mixers would bound $J$ in (33) by $C(1+A)B$ and hence also $\mathcal R$ by (37). This equivalence holds for any Borel choice of the optimizing plans. The reduction uses the physical gradient cost at every time and allows arbitrary simultaneous shear directions.

The remaining chords have mass $\pi_{q,t}(\mathcal H)\le q/B$ by the definition of $c$, and their presence requires $c<q^2/B^4$. The endpoint loss in (33) concerns the entire mass interval. The exceptional sets in (36) can change both with mass and with time. Small mass at each parameter does not bound their normalized work, which is divided by $c(q,t)$. The missing estimate is the boxed inequality in (37).

On the supplied sweeping construction choose its refinement factor and number of refinements both equal to $n$, as in Corollary 2. It has $L\asymp n\log n$. Its $1/\tau$ separate sweeping shears translate by $n\tau$ each. Choose the smoothing radius smaller than half the distance between the two strip edges for every shear. The two mollified jumps have disjoint supports, so the variation is exactly $2n\tau$ per shear. Their time intervals are disjoint. The physical cost of this realization therefore satisfies $2n\le A\le Cn$. By (33) and the proved part of (37), $|\mathcal R|\le pL+CAB\le C'AB$ on these examples. [*Sweeping parallel bands*, Corollary 2, the shears $S_t$ and proof of Theorem 1](papers/sweeping-parallel-bands.tex)

**Test of an instantaneous absolute estimate for (36).** There are disjoint subpopulations of mass $p$, both with densities at most one, and a smooth vertical shear with $w=4$ for which the instantaneous integral over $q$ of the absolute work on (36) is at least $c_1 L$. This tests the proposed use of marginal domination and quadratic optimality at a single time. The subpopulations in this test can be chosen independently of the final disk law.

Use $N$ levels with $r_j=4096^{-j}$, $1\le j\le N$, and set $\varepsilon=\delta=r_N^2/4096$. As in §7 put positive squares of side $r_j/8$ at $(-r_j,16k r_j)$ and negative ones at $(r_j,16k r_j+r_j)$, giving each sign mass $m_j=r_j/1024$ at that level. Coordinates are taken modulo one, and $k$ runs over one complete period of centers on the torus. Put $p_0=3p/4$. In the vertical strip $1/8\le x_1<1/8+2p_0$, alternate horizontal bands of height $\delta$ between the two signs, giving each mass $p_0$ and a matching of length $\delta$ by translation. Complete each population to mass $p$ by a vertical strip of the remaining width, starting at $x_1=5/16$ for the positive sign and $x_1=-3/8$ for the negative sign. Give all the indicated sets density one. The completing strips are separated by more than $1/16$ from all opposite mass. Choose a smooth $b=(0,g(x_1))$ taking values $1$ on the positive squares, $-1$ on the negative squares and zero for $|x_1|\ge1/8$. Monotone transitions give total variation four. At $q=p$ every completing strip must participate. At $q=p/2$ the alternating bands suffice. Thus $D(p)>L D(p/2)$ for large $N$.

For $q\in I_j=[p_0+m_j/4,p_0+m_j/2]$, a competitor at $q_*=p_0+m_j$ uses the bands and the indicated pairs of level $j$. Hence $c(q_*)\le p_0\delta^2+9m_jr_j^2\le10m_jr_j^2$. Convexity gives $\partial_q^-c(q)\le c(q_*)/(q_*-q)\le20r_j^2$. Every optimal match then has length less than $5r_j$ by the removal argument for (34). This excludes all coarser squares, all completing strips, and every connection between the alternating bands and the squares. Two squares of level $j$ can be matched only at the same $k$. At least $m_j/4$ mass must be paired outside the bands, and at most $2\sum_{i>j}m_i\le2m_j/4095$ touches a finer square. Consequently at least $m_j/5$ joins indicated pairs of level $j$, with $r_j<|h|<3r_j$ and $-h\cdot\delta b\ge7r_j/4$. In particular

$$
 m_jr_j^2/5\ \le\ c(q)\ \le\ 10m_jr_j^2 .
$$

These mass parameters have $c(q)>q\varepsilon^2$. Whenever $r_j<1/(10^6 B^2)$, the displayed bounds put the whole interval $[r_j,3r_j]$ strictly inside the length window in (36). Even if the other square matches all contribute with the opposite sign, their total absolute work $\int|h\cdot\delta b|$ is at most $10r_j(2m_j/4095)$. The bands have zero velocity. Therefore $-2c(q)^{-1}\int_{\mathcal H}h\cdot\delta b\,d\pi$ is at least an absolute positive constant times $1/r_j$ on $I_j$, for every optimizer. The intervals $I_j$ are disjoint, with lengths $r_j/4096$. Only $O(1+\log B)$ levels fail the displayed length condition. Since $L=(2N+1)\log4096$, the positive part of the work integrated over these mass intervals grows at least as $c_1 L$ for large $N$. Even taking the absolute value *after* the chord integration at each $q$ costs this much. Thus a bound by $C B w(t)$ for arbitrary instantaneous data would lose the cancellations allowed in (37).

The pulse itself leaves the region $|x_1|\ge1/8$ fixed at every time. Starting from $A_1$, it leaves, for example, $B_{1/16}((1/4,1/4))$ entirely in the lower color, at every amplitude and after any number of repetitions. Its endpoint stretching obeys the single-shear pair lemma. A homogeneous absolute estimate at one time fails, while both the signed time integral for the prescribed marginals in (37) and (S1) for general flows remain undecided. [*Mixing by turns and shears*, Lemma 4](papers/turns-and-shears.tex)

### One matching for all masses on a cost interval

The plans in (34) can change at every mass and time. At the endpoints of whole cost intervals one can follow a single matching of material particles, with an error of the allowed order. Assume $L\ge8$ and $A\le L$, since the target follows at once for $A>L$. Fix a partition $0=t_0<\cdots<t_N=1$ into $N\le1+A$ intervals of cost $A_i\le1$. Set $a_i(q)=\max(\varepsilon,\sqrt{c(q,t_i)/q})$ for $0<q\le p$. We use the same translated dyadic grid on the torus at all checkpoints, with cell sides $1,1/2,\ldots,2^{-k}$, $k=\lceil L/\log2\rceil$.

At each right endpoint match the two populations inside finest cells first, then inside each parent, ending at the root. In each cell $Q$, let $\alpha,\beta$ be its two remaining measures, and $m_Q$ the smaller of their masses. If $m_Q>0$, take the product of the two proportional portions of mass $m_Q$, divided by $m_Q$, and call it $\pi_{i,Q}$. Remove those portions before processing the parent. The result $\pi_i=\sum_Q\pi_{i,Q}$ is a full plan of mass $p$. At every level the mass it matches in a common cell is $\sum_Q\min(\mu_{t_i}(Q),\nu_{t_i}(Q))$, because only one sign remains in each processed cell. Write $R_Q=\max(\varepsilon,\operatorname{side}(Q))$ and $H_i(q)$ for the lower $q$-quantile of $R_Q$ under this plan, counting a pair in the cell where it was matched.

Put $\delta=p/L$. A single grid shift can be chosen so that, simultaneously for $1\le i\le N$,

$$
 a_i(q)\le \sqrt2 H_i(q)\quad(0<q\le p),\qquad
 H_i(q-2\delta)\le C L^{7/2}a_i(q)\quad(2\delta<q\le p).             \tag{38}
$$

Indeed, for each $i$ and dyadic side $a$, choose a maximum-mass subcoupling supported on $d\le a$, which exists by compactness. With a uniform grid shift, an edge of length at most $a$ crosses a cell boundary at side $s=\min(1,\Lambda a)$ with probability at most $\sqrt2/\Lambda$ when $s<1$. At the root the probability is zero. Take $\Lambda$ the least power of two at least $4N(k+1)L$. The expected sum of the crossing masses over *all* the chosen subcouplings is at most $\delta$. Fix a shift attaining at most this bound. The tree plan matches at side $s$ at least the maximum mass at radius $a$ minus $\delta$, by the common-cell identity. At mass $q$, remove from a quadratic optimizer the chords longer than $\sqrt{c(q,t_i)/\delta}$, losing at most $\delta$ mass. Round the larger of this radius and $\varepsilon$ up to a dyadic side. This gives the second bound in (38) because $c(q,t_i)/\delta\le L a_i(q)^2$ and $\Lambda\le C L^3$. If the radius exceeds one the bound already holds at the root. The first inequality follows by restricting the tree plan to its cheapest $q$ mass in $R_Q$, since the Euclidean diameter of $Q$ is at most $\sqrt2 R_Q$.

In particular $\int_I\log H_i(q)\,dq\le\int_I\log a_i(q)\,dq+Cp(1+\log L)$. To integrate the second inequality, shift the mass argument by $2\delta$ and use $-L\le\log a_i,\log H_i\le0$ for the two end pieces, at a cost of at most $2\delta L$. Write $Y_i=X_{t_{i-1}}\circ X_{t_i}^{-1}$ and put

$$
 \sigma_{i,Q}(x,y)=\log^+\!\frac{d_\varepsilon(Y_i x,Y_i y)}{R_Q}.
$$

Transport $\pi_i$ backwards through the entire interval by $Y_i$. The $q$-quantile of its final $d_\varepsilon$ bounds $a_{i-1}(q)$ from above, by restriction to its shortest $q$ mass. The integral of the upper half of a quantile function is the maximum integral over submeasures of mass $p/2$. Use a maximizing submeasure for the final log lengths and compare its integral of $\log R_Q$ with the upper-half integral of $\log H_i$. This bounds $\int_I\log(a_{i-1}/a_i)\,dq$ by $Cp(1+\log L)+\sum_Q\int\sigma_{i,Q}\,d\pi_{i,Q}$. By (33), summation gives

$$
 \tfrac p2(L-\log8)\le Cp N(1+\log L)
                  +\sum_{i,Q}\int\sigma_{i,Q}\,d\pi_{i,Q}.            \tag{39}
$$

### Strain on the material labels of an interval

Let $G_i(x)=\int_{t_{i-1}}^{t_i}|D_x b(t,X_tX_{t_i}^{-1}x)|_F\,dt$. Area preservation gives $\int G_i=A_i$ and the variational ODE gives $\|DY_i(x)\|_{\rm op}\le e^{G_i(x)}$. Let $M$ be the uncentered maximal operator for periodic squares and let $m_\alpha G(x)$ be the supremum, over such squares containing $x$, of the upper $\alpha$-quantile of $G$ in that square. This quantile is the infimum of $s\ge0$ with $|\{G>s\}\cap Q|\le\alpha |Q|$. Use $B=1+\log L$, and put

$$
 F_i(x)=B[1+G_i(x)+\log(1+M G_i(x))]+3m_{1/B} G_i(x),
 \qquad \int F_i\le CB(1+A_i).                                       \tag{40}
$$

The weak $(1,1)$ maximal inequality gives $\int\log(1+MG)\le C(1+\|G\|_1)$ on the unit torus by layer cake. Also $\{m_\alpha G>s\}\subset\{M{\bf1}_{G>s}>\alpha\}$, so $\|m_\alpha G\|_1\le C\|G\|_1/\alpha$. Periodic squares can be lifted to a fixed finite set of period cells. [Crippa–De Lellis, Appendix A, Lemma A.2](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Estimates_ODEs.pdf) · [Neon, Theorem 12.3, median maximal estimate](notes/full/neon-research.md)

In (39) retain only pairs in $E_{i,Q}=\{\sigma_{i,Q}>F_i(x)+F_i(y)\}$. Also discard cells with $m_Q\le p|Q|/[L(k+1)]$ or with $\pi_{i,Q}(E_{i,Q})\le m_Q/L$. The first group of cells carries at most $p/L$ mass per checkpoint, since each level tiles the torus. The second group contributes at most $p$ work there, since $\sigma_{i,Q}\le L$. The pairs removed by the $F_i$ test cost at most $2\int F_i$ on the whole interval by the two marginal bounds. Thus a sufficient estimate is

$$
 \boxed{\displaystyle
 \sum_{i,Q\ {\rm retained}}\int_{E_{i,Q}}\sigma_{i,Q}\,d\pi_{i,Q}
                   \ \le\ C(1+A)(1+\log L)\ ?}                       \tag{41}
$$

Here all pairs in an integral have the same starting cell, their two labels are sampled independently from the indicated portions, and their partners are fixed until the other endpoint of the interval. The discarded work has the required order for every smooth flow. Since $\pi_{i,Q}$ has product density at most $1/m_Q$, each retained cell also has at least $p^2/[L^3(k+1)^2]$ probability of $E_{i,Q}$ under two **uniform** independent points in $Q$. Applying general (S1) to $\pi_i$ would give (41), since $d_\varepsilon(x,y)\le\sqrt2 R_Q$. The positive sum in (41) can include contractions which are later undone. Its bound is a sufficient input for (39).

For a retained pair write $\sigma=\sigma_{i,Q}(x,y)$. Both endpoint strains are $<\sigma/B$. In every square containing either endpoint, the mean of $G_i$ is at most $e^{\sigma/B}-1$ and the fraction with $G_i>\sigma/2$ is at most $1/B$. Yet every rectifiable arc between them of length at most $R_Q e^{\sigma/2}/2$ meets $\{\log\|DY_i\|_{\rm op}>\sigma/2\}$. Otherwise its image would have length at most $R_Q e^\sigma/2$, while the image endpoints are $R_Q e^\sigma$ apart. Thus the missing estimate concerns the mass separated during a whole time interval across sets of large deformation that can have small area near both endpoints. For the single shear used after (37), all its endpoint stretch is paid by (40), up to an absolute constant: the displacement difference across two normal coordinates is bounded by their distance times the one-dimensional maximal function of the accumulated absolute profile derivative. For this shear the profile is independent of the tangential coordinate, so its interval averages are square averages of $G_i$. This whole-interval estimate permits the instantaneous growth calculated after (37).

### A material disk can split while the mean strain stays bounded at every radius

There is no pointwise bound $\sigma_{i,Q}\le C(F_i(x)+F_i(y))$ with a universal $C$, even on two subsets of $Q$ of fixed relative area. The example below keeps $MG_i$ bounded at both endpoints through the **whole** interval. It tests whether one can pay for each separated pair using only material strain near its initial labels.

Use a chart centered at $(1/2,1/4)$, writing its coordinates as $(u,v)$. Fix an even smooth cutoff $\chi$ supported on $|u|<1/3$ and equal to one on $|u|\le1/4$. Choose smooth odd functions $\gamma,\eta$. Take $\gamma$ nondecreasing, equal to $3u$ on $|u|\le1/8$ and to $\operatorname{sign}(u)$ on $|u|\ge1/2$, with $\gamma(u)>u$ for $0<u\le1/2$. Take $\eta(v)=v$ on $|v|\le1$, zero on $|v|\ge2$, with $v\eta(v)\ge0$. For $0<r<S/10$ let $s(t)$ increase smoothly from $r$ to $S$ and use the stream function

$$
 \psi(t,u,v)=-\dot s(t)s(t)\chi(u)\gamma(u/s(t))\eta(v/s(t)),
 \qquad b=R\nabla\psi .                                                \tag{42}
$$

Extend by zero on the torus. The constant $S>0$ will be fixed sufficiently small, independently of $r$. The bounds $|b|\le C\dot s$ and $|Db|\le C\dot s/s$ hold, with gradient supported in $|v|<2s$. Thus $A\le CS$ and $\int_0^1\|Db\|_2\,dt\le C\sqrt S$. In particular we may take $A\le1$. Denote this forward time-one map by $Y$ and its forward material strain by $G$. It can serve as the backwards map and strain in (40) by time reversal of the velocity.

The disks of radius $r/16$ about $(\pm r,0)$ are carried by exact translations to the disks about $(\pm S,0)$. In fact their trajectories have $u=\pm s+O(r/16)$ and $|v|\le r/16$, where $b=\pm\dot s(1,0)$ and $Db=0$. Take $\varepsilon=r$ and a starting square of side $4r$ containing both disks. For every pair with one endpoint in each disk, $G$ vanishes at both endpoints and

$$
 \sigma\ge \log(S/(4r)),\qquad
 M G(x)+M G(y)\le C,\qquad F(x)+F(y)\le C(1+\log L).                 \tag{43}
$$

To verify the maximal bound, center a material ball of radius $d$ at a point of either disk. For $d<r/8$ the whole ball stays in the same translating plateau. For $d\ge1/32$ the total strain integral $\int G=A$ suffices. If $r/8\le d<1/32$, choose $S$ so small that all paths starting in the ball stay in $|u|<1/4$, using $|b|\le C\dot s$. There
$du/ds=\gamma(u/s)\eta'(v/s)$ and $dv/ds=-\gamma'(u/s)\eta(v/s)$. Hence $|v|$ never increases and $|u|\le C(d+s)$ on these paths. Up to $s_0=\min(16d,S)$ their image intersects the support of $Db$ in area at most $Cds$, by the two strip widths. By area preservation their integrated strain up to $s_0$ is at most $C d\int_r^{s_0}ds\le C d^2$.

If $s_0<S$, every such path has $|v|<s$ thereafter. For $\xi=\log(s/s_0)$ the coordinate $z=u/s$ solves $dz/d\xi=\gamma(z)-z$. Its total time with $|z|<1/2$ is at most $C(1+\log^+(1/|z(0)|))$, allowing infinity at zero. This follows from $\gamma(z)=3z$ near zero and $\gamma(z)-z>0$ on $[1/8,1/2]$, with the symmetric statement for $z<0$. Outside this interval in absolute value the positive and negative plateaus are invariant for the scalar ODE, and $Db=0$ there since $|v|<s$. The remaining strain on each path has the same logarithmic upper bound. At $s_0$ the normalized coordinates $(u/s_0,v/s_0)$ of the ball lie in a fixed rectangle and have density at most $s_0^2$ by area preservation. Integrating the logarithm on that rectangle gives at most $C d^2$ additional strain. The ball bounds imply the uncentered square maximal bound, by enclosure in centered balls of comparable area. Finally $m_{1/B}G\le BMG$ by Markov, proving (43).

This leaves the mass summation in (41) essential. Taking $r\downarrow0$ with fixed $S$, the two translating disks have mass of order $r^2$ each. Disjoint spatial copies with the same outer geometry and separation factor at least $K$ put at most $C/K^2$ total area in these particular disks, since this is their maximum fraction of each supporting square. The flow (42) itself is supported strictly inside $A_1$ and preserves $A_1$ at every time. Its $L^1_tL^2_x$ gradient bound gives bounded stretching for every coupling by the pointwise Sobolev and strong maximal inequalities as in (9). Thus (43) contradicts an endpoint-by-endpoint proof of (41), and supplies neither a violation of (S1) nor a cheaper mixer. [Crippa–De Lellis, Appendix A, Lemmas A.2–A.3](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Estimates_ODEs.pdf)

## 11. Dependencies and referee status

In the following tables, “Correct” records the verdict for the stated theorem and its adopted fixes. [Neon report](notes/full/neon-referee.md) · [Carbon report](notes/full/carbon-referee.md) · [Discrete report](notes/full/discrete-referee.md)

| Input to §10 | Use | Referee status |
|---|---|---|
| Disk test (14), Liouville's formula | The fixed marginals of mass $1/16$ and the endpoint inequalities (33) | The disk test uses the separately reviewed turns-and-shears manuscript. Liouville's formula is standard. There is no independent verdict on §10. |
| Weak compactness of positive measures on a compact metric space, convexity, measurable selection with compact sections, one-dimensional change of variables and absolute continuity | Existence and selection of a partial optimizer, its mass derivative bound, integration in $q,t$ | Standard facts. See Billingsley, *Convergence of Probability Measures*, 2nd ed., Theorem 5.1, and Kechris, *Classical Descriptive Set Theory*, Theorem 18.18 (Arsenin–Kunugui). The optimality and derivative arguments in (34) are given here. |
| Villani, Theorem 5.10, and Cordero-Erausquin–McCann–Schmuckenschläger, Theorems 3.2 and 4.2, Lemmas 3.3 and 6.1 and (77)–(78) | Shortest optimal displacements and the upper bound one on the interpolated density | Published transport theorems. Both marginals of each selected plan, after normalization, meet the interpolation theorem's hypotheses on the flat torus. |
| Rearrangement for a density bounded by one (Lieb–Loss, *Analysis*, Theorem 1.14), Tonelli (Folland, *Real Analysis*, Theorem 2.37), Spector–Van Schaftingen Theorem 1 and Neon Lemma 2.4 | The summation over long chords in (35) | The first two are standard, the Sobolev–Lorentz estimate is published, and the torus Poincaré input is covered by Neon item 5. The application to partial optimal transport and the estimates (33)–(37) have no independent verdict. |
| Lacunary square geometry of §7, mass derivative bound in (34), single-shear pair lemma | The instantaneous example after (37) and its mixing test | The example and the constants are checked here, with no independent verdict. The turns-and-shears manuscript reports separate agent review of its pair lemma. [Finite assignment, kernel and length-window checks](scripts/check_rate.py) |
| *Sweeping parallel bands*, Theorem 1 and Corollary 2 | Testing (37) on the exhibited smooth sweeping construction | The manuscript reports separate agent review. The cost of the disjoint mollified jumps and the application of (33) and (37) are checked here. |
| Bound on the signed integral in (36) | Last implication in (37) | **Open.** The absolute bounds on the discarded chords do not control this term. |
| Compactness as in (33), the translated-grid boundary probability of §8, successive matching inside nested cells, and the quantile variational formula (Lieb–Loss, *Analysis*, Theorem 1.14) | One matching per interval and the mass and distance tolerances (38)–(39) | Standard compactness and quantile formula. The simultaneous comparison, time summation, and constants have no independent verdict. |
| Liouville's formula, the variational ODE, the weak maximal inequality in Crippa–De Lellis Lemma A.2, and layer cake | Removing high strain and sparse products without changing the order in (39) | Standard facts. The use of the upper quantile with $\alpha=1/(1+\log L)$, the material-curve consequence, and (40)–(41) have no independent verdict. Estimate (41) is **open**. |
| The explicit stream function (42), scalar autonomous ODE, Liouville's formula and the $p=2$ estimates used in (9) | Whole-interval separation with bounded material maximal averages in (43), and audit against (S1) and mixing | Standard ODE and maximal estimates. The construction, its ball estimates, and its scope have no independent verdict. |

| Input to §9 | Use | Referee status |
|---|---|---|
| Neon Lemma 2.4 and proof of Proposition 3.2 | Uniform $L^1$ control of velocity and stream function in the translating frame | Correct, Neon items 5, 16 and 26, with the fix adopted. |
| *Sweeping parallel bands*, Lemma 4 and Corollary 2 | Cost and accuracy of each local exchange, and the construction testing (28) | The manuscript reports separate agent review. It supplies the local turns and benchmark. |
| Smooth ODE uniqueness and Liouville's formula, changes of variables, Fubini and Markov | Cutoff cost, scaling, and probability of retaining both paths for (26)–(27) | Standard facts. The rescaling and color preparation argument and their use for the unrestricted mixing rate have no independent verdict. |
| Inverse disk test (14), Carbon Theorems 11.1(2) and 15.2(1) | Lifted-pair test in (27) and the prior quantitative bounds for $\omega_*$ | Referee status of (14) appears in the §6 table. Both Carbon results are Correct, items 46 and 62. |
| Parseval, Riemann–Lebesgue and translation of Fourier coefficients | Equivalence of the disk and Fourier formulations | Standard facts. The application to (28)–(29) has no independent verdict. [Tao, *245C, Notes 2*, (3), Exercise 12 and Theorem 21](https://terrytao.wordpress.com/2009/04/06/the-fourier-transform/) |
| Smooth Fourier cutoff and its first-moment estimate from §5, weak transport identity, Fourier support of a product | The two discarded terms in (30) and the equivalence with (31) | Standard Fourier and transport identities. The flux reduction is proved here and has no independent verdict. [Finite checks](scripts/check_rate.py) |
| Equation (28), equivalently (29) or (31) | One unit of cost, one radius, a uniform disk neighbor and the transported initial half | **Open.** Equations (26) and (30) give the conditional implication. |
| Positive convolution of a periodic BV shear, the disk multiplier for (29), the explicit phase identity, and Carbon Proposition 1.1 | Reduction to a single smooth initial tracer in (32) and passage from finite rational shear sums | Convolution and Parseval are standard. Carbon item 1 accepts Proposition 1.1. The phase argument and its use with (26) have no independent verdict. The upper bound in (32) is **open**. |
| Gronwall for the variational ODE, Parseval and the single-shear case of the pair lemma in *Mixing by turns and shears* | Audit of the oscillating shear after (32) | The first two are standard. The manuscript reports separate agent review of the pair lemma. The derivative example and its cost calculation have no independent verdict. |

The direct reduction in §5 uses Carbon Propositions 1.1 and 1.3 (Correct, Carbon items 1 and 3), Carbon Proposition 7.5 (Correct with its citation fix, items 30 and 32), Neon Proposition 11.2(4a) (Correct, Neon item 101), and the published maximal and pointwise Sobolev estimates of Crippa–De Lellis, Appendix A, Lemmas A.2–A.3. The proofs of (9)–(10), the equivalence with (11), and the arbitrarily-many-direction estimates (12)–(13) are given here and have no independent verdict. Inequality (11) is open.

| Input to §6 | Use | Referee status |
|---|---|---|
| Disk coupling in *Mixing by turns and shears*, proof of Theorem 1 | (14), applied to the inverse | The supplied manuscript reports a separate referee for its proof. The constants in (14) are checked directly above. |
| Neon Proposition 3.2, proof, and Carbon Proposition 1.1, proof step 3 | Smooth periodic stream function after removing the mean, and convergence of the flow when velocities converge uniformly to smooth data | Correct, Neon item 16 after its fix, and Carbon item 1. The edge-cost formula and the specific interpolation in (15) are proved here. |
| Elementary change of variables, Fubini, Gauss–Green on triangles, smooth ODE stability | Transport of the disk-law density, the signed tensor identity and the edge formula | Standard facts. The tensor identity, (15), the equivalence for the single-law functional, and the implication from (16) to the mixing rate have no independent verdict. [Exact stencil and pair checks](scripts/check_rate.py) |
| Carbon Proposition 7.5 and Lemma 4 of *Sweeping parallel bands* | Tilted-pair precedent and smooth local turns used to prepare the disk law in (17) | Carbon items 30 and 32 accept Proposition 7.5 after its citation fix. The sweeping-bands manuscript reports independent review. The additional construction and estimate (17) have no independent verdict. |
| Inequality (16) | Uniform signed time integral on the three-direction grid | **Open.** The instantaneous counterexample (17) leaves this endpoint estimate undecided. |

| Input to §7 | Use | Referee status |
|---|---|---|
| Seis, §3, proof of Theorem 1 | Regularized logarithmic optimal transport as a mixing functional | Published result with $p>1$. The endpoint $p=1$ estimate proposed here is outside its hypotheses. |
| Villani, Theorem 5.10 and Particular Case 5.16. Rudin, Theorem 3.4 | Optimal plans and dual potentials, the metric dual formula, and separation in $L^1$ | Standard theorems. The compact metric space, continuous costs and convex sets used here are specified in the proof. |
| Disk coupling and smooth realization of turns in §6. Sweeping-bands Corollary 2 | Endpoint loss (18), binary realization for (21) and the unit-cost lower benchmark | The two supplied manuscripts report independent review. The applications, (18)–(19), the reduction to (20), and (21)–(22) have no independent verdict. |
| Inequality (20) | Uniform mean change of integer values on a full interval of cost at most one | **Open.** It is equivalent up to absolute constants to the bound on optimal color-transport loss in (19). Its implication for mixing follows from (18). |

| Input to §8 | Use | Referee status |
|---|---|---|
| Evans–Matsen, §2, equation (5) | Exact transport on a finite tree in (23) | Published theorem. The comparison with translated square grids, the grouping of scales and equivalence with (24) are proved here without an independent verdict. |
| Area preservation, the disk mixing definition, square symmetric difference, Fubini, geometric sums and the $L^1$ translation estimate | Direct implication from (24) to the unrestricted lower bound and the available one-scale bound | Standard facts. The conditional proof and its constants have no independent verdict. |
| Interval superlevel sets, periodic square averages and the construction of §7 | Short-pulse obstruction (25) and bound for repetitions | Proof here with finite checks in [check_rate.py](scripts/check_rate.py). No independent verdict. |
| Inequality (24) | Uniform bound on the total signed loss over the separated square sizes on each complete unit-cost interval | **Open.** Neither the direct mixing calculation nor (25) bounds this quantity for general flows. |

| Input to §§1–3 | Use | Referee status |
|---|---|---|
| Neon Lemma 2.4 and Theorem 11.1(1),(3) | Torus Poincaré, (11.1) on pair-dependent partitions, extension across time intervals, inverse mixing coupling and displacement | Correct, items 5 and 100. |
| Neon Theorem 12.1(2) | Spatial turning budget, used in Carbon's turn and cap count | Correct, item 103. |
| Neon Theorems 14.2, 15.2 and 16.2 | Original measurable hybrid partition, ramp gating, and segment machinery inherited by the weak trigger | Correct within their statements, items 115, 118 and 123. The local fix for 16.2 was adopted. The early conditional reduction in 14.2 uses its own trigger. |
| Carbon Theorems 19.2 and 20.1(2a,b) | Signed-flux predecessors and the actual weak trigger, the all-directions supremum, expansion, $768$ segment estimate and conditional coupling bound | Correct, items 80 and 86. Item 86 confirms both fixes requested in item 83. |
| Neon Theorems 18.1(2), 18.2(2) and 19.2(1a–c) | Critical cost-scale, strain, coarse shells and small coarea components in (1) | Correct, items 129, 130 and 134, with the two precision points for 19.2 closed. |
| Neon Theorems 20.1 and 20.2(1)–(2) | Short, bent and hairpin elimination, embeddedness, spatial rotation and local divergence-free rigidity | Correct, items 137, 138 and 140 after the §20 revision. The Jones estimate used here is P. Jones, *Rectifiable sets and the traveling salesman problem*, Theorem 1 (1990), in the form quoted in Neon §20.1. |
| Neon Theorem 24.1(1)–(3) | Square decomposition, (24.5), four local models and their inscribed disk | Correct, item 151. This supersedes “awaiting referee” in Table 24.1. |
| Neon Theorem 24.2(1),(2) | Unconditional (1) and the entire implication (2)–(4) | Correct **as a conditional reduction**, item 152. |
| Neon Lemmas 26.1 and 26.2(1)–(3) | Backtrack accounting, (26.3), and the direction and graph conclusions for the retained levels in §3 | Correct, items 158–159 after the 07:38 fix. The direction and graph conclusions have their own containment hypotheses. |
| §3 of this file | Translation of the nine trees, estimate (7) for completed intervals and flux prefixes, equivalence (8) | Proof given here. No independent verdict is recorded. It uses Fubini–Tonelli, Markov's inequality, and area preservation as in the cited proof of (24.8). |
| Inequality (8), equivalently (CORE-FLAT) | The unit-cost input needed in (2) | **Open for general flows.** No referee item asserts this input. |

| Input to the scope checks in §4 | Use | Referee status |
|---|---|---|
| The discrete and continuum shear CORE theorem | $37L_VL_H$ per coordinate, probability total variation, ordered queries and record integrals | **Correct, no gap**, Astra referee §§D1–D10. F1–F5 have been incorporated in [PROOF.md](PROOF.md). This verdict covers the discrete and continuum CORE results. [Independent report](notes/astra-referee.md) |
| Neon Theorem 20.2(3), Theorems 21.1–21.2, 22.1 and 23.2 | Common charts, rotating frames, block averaging, three and four oblique epochs | Correct in the stated settings, items 138/140, 141–142, 144 and 148, with the §21 fixes and Entry 38 addendum for §§22–23. Cooperman Theorem 1 is a published external geometric mixing result. |
| Neon Theorems 25.1–25.3 | Degree, two-family band inclusion, and excess-multiplicity fold estimate with its stated antecedent | Correct, items 154–156. Theorem 25.2(2) has a monotone plane model. Consequences (i)–(ii) of 25.3 are conditional. |
| Neon Lemmas 26.3–26.4 | Entropy, drift blocks, stopping and the pairwise many-direction estimate | Correct, items 160–161 after the 07:38 fix. Fold bounds are hypotheses of the corresponding consequences. |
| Neon Lemmas 27.1–27.4 | Single-square flux, graph straightening, unfolded two-family estimates, sector stopping | Correct within scope, items 163–166. Item 166 distinguishes bounds on sectors from reset inclusions. |
| Neon Theorems 28.1–28.2 | Two-family boxes contained in $G_1$, and the Whitney fold plus entropy bound | Correct after the 09:05 fixes, items 168–169. The sparse-box reduction following (28.3) is conditional. The many-angle estimate (28.4) includes the Whitney fold term. |
| Neon Theorems 29.1–29.3, 30.1–30.3, and §31 summary | Fixed-time transfer, distinctions among discrete counts, scope of finite-epoch estimates | Correct in the scopes in items 172–174 and 178–180. The 09:12 addendum marks item 175 adopted and keeps the general spatial residual open. Item 178 flags the obsolete sharp causal conjecture in §31. |
| Discrete Theorem 19.2(1) and Carbon §24.1, Theorem 24.1 | Conservation of the discrete row defect and the running-maximum identities in the shear proof | Correct, Discrete item 82 and Carbon item 100. Astra §§D6 and D10 check the applications. |
| Discrete Theorem 20.1 | Counterexample $P_2$ to the sharp chronological constant | Correct, Discrete item 86. |
| Carbon Theorem 20.2(2) | Spatial rescaling of a transverse reset, predecessor of the C1–C5 example | Correct, Carbon item 84. |
| (R1)–(R10) and the Whitney example | Two-family trajectory estimate, false Whitney hypothesis, curved-chart results, and sufficient spatial matching criterion | Proofs in [RATE-PROOF.md](RATE-PROOF.md), including their dependencies on the shear proof and the indicated Neon results. No independent verdict is recorded for these extensions. The [arithmetic checks](scripts/check_rate.py) exercise examples and constants, including the two grid systems and flux sample radii in §3, the Fourier costs in (9), and the Fejér coefficients in §5. |

For comparison, the supplied general lower-bound manuscript proves $A\ge10^{-15}\log L$ for $\varepsilon<1/16$. Neon Theorem 8.4 has a separate **Correct** verdict in the second referee's §B5. The supplied sweeping-band construction achieves $A=O(L/\log L)$ for every sufficiently small $\varepsilon$. Neon item 152 also checks that its unit-cost slices obey the required reset bound by Theorem 18.3. The unrestricted sharp lower bound remains unresolved. [General bound, Theorem 1](papers/double-logarithmic-lower-bound.tex) · [Second referee, §B5](notes/full/second-referee-sec8.md) · [Construction, Corollary 2](papers/sweeping-parallel-bands.tex)

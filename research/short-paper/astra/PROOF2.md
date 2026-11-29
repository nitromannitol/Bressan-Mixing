---
fontsize: 12pt
papersize: letter
geometry:
  - hmargin=1.25in
  - vmargin=1in
---

\newgeometry{hmargin=1in,vmargin=.95in}
\begingroup
\footnotesize

# Round 2 verdicts

**All of Sol’s stated theorems and propositions are correct.** The gap is the universal lower bound left open in the summary. For $L=\log(1/\varepsilon)$ the optimal order is $L/\log L$ for mixing the half-torus by turns and vertical shears, and $L$ for mixing every mean-zero $H^1$ input to $H^{-1}$ accuracy $\varepsilon$ by a smooth divergence-free flow. Line numbers refer to [Sol’s round 1 draft](../sol/PROOF.md).

- **Correct — Theorem 1, lines 9–35.** The vertical primitive has oscillation $h/4$ and centered maximum $h/8$. An exceptional area $\eta$ contributes at most $\eta$ to a disk integral and $\sqrt\eta$ to the dual norm. Sol’s choice of $n$ gives $n^{-n}\le\varepsilon^{3/2}$, which suffices for both conclusions.
- **Correct — Proposition 2, lines 39–75.** Fix the sign ambiguity at lines 47 and 51 by sliding downward in refinement and upward in assembly. The two signs give the same colors because $2\Delta=B\ell$ is a period. At line 55 require mesh endpoints in $[0,1]$, as holds for every waiting column. At lines 61–70 the gap contains every intervening local operation. Writing $D$ for the intervening pulses and $E$ for the exchange, $EDE D^{-1}$ shifts the home and borrowed strips by $+\Delta$ and $-\Delta$. Subsequent pulses commute with both shifts. Earlier turns miss the borrowed strip, so its correction moves to the start. The finer nested columns assemble first. The cost $2B+15J+3$ is an upper bound.
- **Correct — Lemma 3 and smoothing, lines 79–87.** The period and Hessian bound are uniform. In line 83 take the inscribed square open, since its four corners have $H=1/2$. The cutoff avoids the origin. Affine scaling gives the square of the longer side. Pulling back the exceptional sets gives pointwise agreement off area $\eta$, as required in Propositions 4 and 5.
- **Correct — Proposition 4 and the color observation, lines 89–113.** The single sweep preserves each coarsest column. For Sol’s mesh the pulse displacement is within $h/2$ of $Bx$. Coarsest parking and assembly shifts vanish modulo $1/2$, while the remaining corrections and turns contribute at most $B\sum_{\ell<1/B}\ell+\sum_\ell\ell$. This gives $3/B$ as claimed. For a vertical sweep followed by a horizontal one, the output test $\cos(4\pi(u+B'v))$ has $H^1$ norm $O(1+B')$ and correlation $1/2+O(B^{-1}+{B'}^{-1}+\eta)$ with $\cos(4\pi x)$. This verifies the order and orientation asserted. The bound uses Sol’s finer pulse mesh. The observation about $B$ distinct colors applies to the specified single shift on a half-square followed by one turn.
- **Correct — Proposition 5, lines 115–129.** Substituting the unit-square rotation into the two half-rectangle rotations gives the displayed baker map. The binary digits fixed by the output cell are disjoint from those fixed by the input cell. Every overlap has area $N^{-4}$. The cost of smoothing in the correlation is $2\eta N^2$ after taking cell averages, so $\eta=N^{-3}$ works for all inputs at once. The first input $y$-digit becomes output $x$-digit $2m$, giving stripe period $2/N^2$ as claimed.
- **Correct — Theorem 6 and its extension, lines 131–176.** The inverse pair has initial truncated distance $\varepsilon$ and each point stays uniform. The loss from exceptional colors is at most $\eta$. The dyadic radii cover every relevant horizontal distance within a factor of two. For clarity in lines 166–168, charge the shears *between* successive marked turns, keeping the turns’ own contributions in lines 144–150. Each pair interval starts at a distinct mark of the trajectory charged to it, or at its initial time. The enlarged intervals therefore count each shear at most once per trajectory. The cited two-direction theorem gives line 176. [Bou-Rabee and Cooperman, *Mixing by turns and shears in two directions*, Theorem 1](../../../proofs/turns-and-shears-two-directions.pdf).
- **Gap in coverage — line 3.** The two explicit obstructions do not decide the cost for an arbitrary modification. Section 5 below closes this gap by bounding the rate of change of the entropy of all smoothed marks together.

**Astra’s first-round proofs are correct.** In §2 the $h/4$ pulse mesh works. At each opening the current operation misses the waiting strips and borrows fresh fine stripes. In §3 the cutoff removes the boundary terms at both the center and the square edges. In §4 the subtracted flux integrates to zero over centers, the kernel’s first moment absorbs its $1/r$ logarithmic derivative, and both endpoint tests are centered translates of $K$. The baker calculation and smoothing error work in either orientation. In §5 the weighted distance can start above $\varepsilon$, so taking the **positive** increments, as that draft does, matters. [Astra’s round 1 proof, §§2–5](PROOF.md).

## What is already in the literature

I did not locate the single-time implication $\|f\circ X_1^{-1}\|_{H^{-1}}\le\varepsilon\|f\|_{H^1}$ for all mean-zero $f$ $\Longrightarrow$ $\int_0^1\!\int|Db|\ge cL$ in the sources below. Both the idea of observing localized densities through a second smoothing and a logarithmic cost lower bound involving the spatial $L^1$ gradient have precedents.

- **Finite-time entropy.** Froyland and Padberg-Gehle transport a uniform ball, average at the same radius, and compare the resulting entropy with the initial ball entropy. The small-radius limit for a fixed smooth map is determined by its derivative at the center. Section 5 uses a positive kernel with bounded logarithmic derivative, compares with the *initially observed* mark, and bounds the average change over centers at a prescribed radius uniformly over flows. Cocconi, Shi and Vilfan use mutual information of initial and final positions with molecular diffusion and optimize planar shear protocols. [Froyland and Padberg-Gehle, *Finite-time entropy*, p. 1614, Definitions 2.3–2.4, (3)–(4), Lemma 2.6 and Theorem 2.7](https://tu-dresden.de/mn/math/wir/ressourcen/dateien/forschung/publikationen/pdf2012/finite_time_entropy.pdf?lang=de) and [Cocconi, Shi and Vilfan, (1)–(5)](https://arxiv.org/pdf/2502.03567).
- **An asymptotic $L^1$ lower bound.** Brué, Colombo and Johansson prove a metric-entropy inequality for iterates. They also bound the long-time exponential mixing rate of a fixed bounded $BV$ tracer by the mean top Lyapunov exponent, hence by the $L^1$ gradient cost per period for a periodic $W^{1,p}$ field, $p>1$. Their lower bound starts at $T(b,\rho_{\rm in})$, which depends on the mixer. A single $H^1\to H^{-1}$ estimate gives no $H^1$ control of the input to the next iterate. Dolgopyat, Kanigowski and Rodriguez Hertz deduce positive entropy and a positive Lyapunov exponent from exponential correlation decay for iterates under their respective hypotheses. [Brué, Colombo and Johansson, Theorems 1.2 and 1.5, (1.7), (1.12), (1.15)–(1.16), Remark 1.6](../../../references/brue-colombo-johansson.pdf) and [Dolgopyat, Kanigowski and Rodriguez Hertz, preprint, Corollary 1.2 and Proposition 1.3](https://arxiv.org/pdf/2106.03147).
- **Logarithmic separation of trajectories.** Crippa and De Lellis bound averaged logarithmic distortion and prove a geometric mixing lower bound with spatial $L^p$ gradient, $p>1$. Their fixed-radius endpoint estimate assumes integrability of the maximal function of the gradient, quantified in §4 by $L\log L$. Kelliher’s Osgood estimate controls the distance of two trajectories from a prescribed pointwise modulus of velocity, which includes the log-Lipschitz case. These hypotheses demand more than a bound on $\int|Db|$. [Crippa and De Lellis, Theorems 2.1, 4.1 and 6.2, assumption (R3)](../../../references/crippa-de-lellis.pdf) and [Kelliher, Lemma 8.1, (8.2)](https://math.ucr.edu/~kelliher/papers/FlowPaper.pdf).
- **A prescribed tracer and negative norms.** Iyer, Kiselev and Xu bound $\dot H^{-1}$ decay in terms of the initial superlevel set and $\int\|\nabla b\|_p$, $p>1$. Seis obtains such a bound for binary tracers from logarithmic transport cost and initial variation. Léger obtains a $\dot H^{-s}$ lower bound from a logarithmic Fourier moment, again with $p>1$. Lin, Thiffeault and Doering optimize the instantaneous decay of a given scalar’s mix norm under kinetic-energy and power constraints, the latter fixing the $L^2$ norm of the gradient. [Iyer, Kiselev and Xu, Theorem 1.1, (1.2)](https://www.math.cmu.edu/CNA/Publications/publications2013/papers/13-CNA-021.pdf), [Seis, Theorems 1–2 and (3)](https://arxiv.org/pdf/1309.0556), [Léger, Theorem 1 and Proposition 1(a)–(b)](https://arxiv.org/pdf/1604.00907), and [Lin, Thiffeault and Doering, (2.8)–(2.9) and (4.3)–(4.4)](https://arxiv.org/pdf/1009.0834).
- **A bound near the spatial $L^1$ endpoint.** Hadžić, Seeger, Smart and Street control the change of the Bianchini seminorm of a transported set by the local Hardy-space $h^1$ norm of the velocity gradient. The stronger norm gives a logarithmic cost bound for mixing the half-torus. They also prove a bound for square turns alone. [Hadžić, Seeger, Smart and Street, Theorem 1.1, Corollary 1.2 and Theorem 7.1](../../../references/hadzic-seeger-smart-street.pdf).
- **Universal mixers.** Elgindi and Zlatoš construct a single flow mixing all bounded mean-zero data over time and giving exponential rates for suitably regular data. Their impossibility of a common rate in the unrestricted class has different quantifiers from a unit $H^1$ ball at one endpoint. Their dyadic baker calculation is a direct antecedent of the upper bound. Elgindi, Liss and Mattingly prove exponential correlation decay for a periodic Lipschitz flow and give a dyadic-square criterion. Bedrossian, Blumenthal and Punshon-Smith give an explicit $H^s\to H^{-s}$ upper bound with a random prefactor for stochastic fluid flows. Bianchini and Zizza study genericity and density for time-one maps of $BV$ fields under iteration. These are existence or long-time results. [Elgindi and Zlatoš, Definitions 1.1–1.2, Theorem 1(i)–(ii), Lemma 2.2 and (2.2)](https://mathweb.ucsd.edu/~zlatos/Papers/universal_mixer_6.pdf), [Elgindi, Liss and Mattingly, Definition 1.2, Remark 1.2, (7), Theorem 2](https://arxiv.org/pdf/2304.05374), [Bedrossian, Blumenthal and Punshon-Smith, Corollary 1.4, (1.8)](https://arxiv.org/pdf/1905.03869), and [Bianchini and Zizza, Definition 1.1 and Theorem 1.2(3)–(5)](https://arxiv.org/pdf/2110.03581).

\endgroup
\restoregeometry

# The cost of mixing a half-torus

**[PROVED]** Square turns and one family of vertical shears mix the lower half of the torus into stripes of period $B^{-J}$ at cost $O(B+J)$. Each stripe width needs a different translation, and each half-column receives it by waiting on the moving side of the shear for a different length of time. After smoothing, this gives mixing in disks of radius $\varepsilon$ and in $H^{-1}$ at cost $O(L/\log L)$, where $L=\log(1/\varepsilon)$. A lower bound for turns and vertical shears shows that this order is sharp in that class. Mixing every mean-zero $H^1$ function by the same map costs order $L$ even when all smooth incompressible flows are allowed.

## 1. The counterexample

On the unit torus $\mathbb T^2=(\mathbb R/\mathbb Z)^2$, the cost of the flow $\dot X_t=b(t,X_t)$, $X_0(z)=z$, is
$$
\mathcal A(b)=\int_0^1\int_{\mathbb T^2}|D_x b(t,x)|\,dx\,dt .
$$
Use the Frobenius matrix norm. A smooth divergence-free field preserves area, by $\partial_t\det DX_t=(\operatorname{div}b)(t,X_t)\det DX_t$. Write $A_d=\{0\le y\bmod d<d/2\}$ for the blue horizontal stripes of period $d$, with $1/d$ integral. Thus $A_1$ is the lower half. [Hou and Yu, §2.1, p. 3, following (2.3)](https://math.stanford.edu/~ryzhik/SCHOOL-13/hou_notes.pdf#page=3).

**Theorem 1 [PROVED].** For every sufficiently small $\varepsilon>0$ there is a smooth divergence-free $b$ of cost $O(L/\log L)$ such that $E=X_1(A_1)$ satisfies
$$
\sup_{K\text{ disk of radius }\varepsilon}
\left|\frac{|E\cap K|}{|K|}-\frac12\right|\le C\varepsilon,
\qquad
\left\|\mathbf1_E-\tfrac12\right\|_{H^{-1}}\le C\varepsilon^2 .
$$
In particular each such disk has at least a fraction $\kappa$ of each color for any fixed $0<\kappa<1/2$ and sufficiently small $\varepsilon$. Bressan’s Conjecture 1 would require cost at least $c(\kappa,1)L$ for this area-preserving flow. [Bressan, §2, Conjecture 1, (2.2)–(2.3)](../../../references/bressan-2003.pdf).

![The lower half becomes stripes of period $1/64$ in two refinements with $B=8$. The intermediate frames use the pulse spacing of the original construction.](../../../proofs/figures/flow.png){width=100%}

**Stripe theorem [PROVED].** For every multiple of four $B\ge8$, integer $J\ge1$ and $\eta>0$, put $h=B^{-J}$. A finite list of turns and vertical shears takes $A_1$ exactly to $A_h$ up to edges and costs at most $2B+15J+3$. A smooth divergence-free flow of cost $C(B+J)$ agrees with that map off an area less than $\eta$. In particular $|X_1(A_1)\triangle A_h|<\eta$. [Bou-Rabee and Cooperman, *A counterexample to Bressan’s mixing conjecture*, Theorem 1, Figures 1–3](../../../proofs/sweeping-parallel-bands.pdf) and [*Mixing by turns and shears*, Proposition 2](../../../proofs/turns-and-shears.pdf).

## 2. How one family of shears refines every width

A turn rotates an axis-parallel rectangle by $180^\circ$, or a square by $\pm90^\circ$, about its center and fixes the exterior. Its cost is the square of its longer side. Sides have length at most one. A vertical shear $(x,y)\mapsto(x,y+g(x))$ costs the total variation of its real periodic profile $g$, the supremum of the sums of absolute successive changes around a period. Thus translating one strip by $s$ costs $2|s|$. Add the costs along the list. These operations and their inverses preserve area. Edges may be ignored throughout.

**One width [PROVED].** Divide a column of width $\ell$ into squares of side $\ell$. Each square in $A_{B\ell}$ has one color. Slide the right half of the column down by $\Delta=B\ell/2$, half a stripe period. Each square now has one blue vertical half. Turn the square in the direction that puts blue at the bottom. This produces $A_\ell$ in the column.

![One column across a coarse stripe period. Read right to left to assemble coarse stripes from fine ones.](../../../proofs/figures/refine.png){width=32%}

Separate slides would cost $B$ at each width. Run the construction backward from $A_h$. A column now needs its turns first and an **upward** slide of $\Delta$ on its right half. The fine stripes ahead of the work can slide any multiple of $h$ without changing color.

**Sharing the slides [PROVED].** Use grid columns at each width $\ell=h,Bh,\ldots,1/B$. Sweep the line $x=t$ from left to right. A column ending at $e$ makes its turns at $a=e+\ell/4$. Exchange its right half $R=[e-\ell/2,e)$ with the strip $P=[e+\ell,e+3\ell/2)$ by horizontal translations. Exchange them back at $b=e+3\ell/4$. In the last two columns of each width, make the turns and the entire slide at $a$, including when $a>1$. This keeps borrowed strips inside the picture.

Mark all opening, closing and direct-operation labels in $[0,1]$, together with $0,1$. Between consecutive marks $u<v$, at their midpoint $t$, slide $(t,1)\times\mathbb T$ upward by $B(v-u)$. Every mark is a multiple of $h/4$, so every slide is a multiple of $h$. During a wait the home strip $R$ stays behind the line and the borrowed strip $P$ stays ahead. The material from $R$ receives exactly
$$
\sum_{[u,v]\subset[a,b]} B(v-u)=B(b-a)=B\ell/2 .
$$
This one sum supplies the required translation at every width.

![Horizontal position and the sweep label $t$. The dark material waits on the moving side of the shear. A smaller exchange fits in the gap.](../../../proofs/figures/exchange.png){width=72%}

To check that a waiting strip is undisturbed, observe that $[a,b]$ is strictly between the consecutive multiples $e,e+\ell$ of $\ell$. Coarser labels are multiples of $\ell$ because $4\mid B$, and waiting intervals of the same width are disjoint. At an intervening label $s$ any other local operation has width $r\le\ell/B$. Its column and borrowed strip are within $2r$ of $s$, hence inside $[e,e+\ell]$ since $2r\le\ell/4$. This is the gap between $R$ and $P$. The same grid observation excludes ties between labels of distinct columns. In particular, a new operation misses both strips of every exchange already open.

Compare the actual colors with a picture that gives each column its turns and its whole slide immediately at $a$. This comparison picture is always $A_h$ ahead of the line, since a completed column ends at $e<a$. At opening, $P$ is therefore fresh and the new exchange touches no other waiting strips. It puts the turned right half at $P$ and leaves fresh stripes at $R$. Each common shear preserves all fresh stripes and advances every waiting right half. At closing, $R$ receives precisely the shifted half in the comparison picture and $P$ is fresh again. Induction over the labels proves agreement with the comparison picture outside the currently exchanged strips. Finally, within any column all finer columns it contains have earlier opening labels, and disjoint columns commute. The comparison therefore assembles $A_h,A_{Bh},\ldots,A_1$ in order of width. Inverting the list proves the stripe identity.

**Cost [PROVED].** The common shears cost $\sum 2B(v-u)=2B$. The square turns cost $1$ at each width. For an exchange, cut the $2\ell$-wide span of the strips into rows of height $\ell$. Half-turn the whole row rectangle, then half-turn its two ends and its gap separately. The ends exchange by translation and the gap returns pointwise. These four turns cost $(4+1+1+1)\ell^2$ per row. Two exchanges in at most $\ell^{-2}$ column-row pairs cost at most $14$ per width. The direct slides cost $2B\sum_\ell\ell<2B/(B-1)<3$ altogether. Inversion preserves all the costs.

## 3. Smoothing and the two estimates for the half-torus

**Turn lemma [PROVED].** A smooth divergence-free field supported inside a square gives an exact quarter turn outside an arbitrarily small exceptional area in the square. The same holds for a half turn or for the affine image of either turn in a rectangle of sides $u,v$. The cost is at most $C\max(u,v)^2$.

Round the corners of $(-1,1)^2$ with the level curves of $H(z)=\tfrac12\|z\|_{2p}^2$, for an integer $p\ge1$. In polar coordinates $H(re_\theta)=r^2q(\theta)/2$, where $q(\theta)=\|(\cos\theta,\sin\theta)\|_{2p}^2$ lies in $[1/2,1]$ and has period $\pi/2$. The velocity $\nabla^\perp H=(-H_y,H_x)$ follows a level curve at angular speed
$$
\dot\theta=\frac{z\cdot\nabla H}{r^2}=q(\theta).
$$
Every point takes time $T=\int_0^{\pi/2}d\theta/q(\theta)\le\pi$ to gain a right angle. Its final radius equals its initial radius by the same symmetry.

Take a smooth cutoff $0\le\chi\le1$ supported in $(0,1/2)$, equal to one on $[\alpha,\beta]$, with one rise and one fall. The field $w=\chi(H)\nabla^\perp H$ is smooth, vanishes near the center and edges, and is divergence-free as the rotated gradient of a primitive of $\chi$ composed with $H$. The open square of half-side $2^{-1/(2p)}$ lies inside $\{H<1/2\}$. Take $p$ large, then $\alpha$ small and $\beta$ close to $1/2$. The exact turn on $\{\alpha\le H\le\beta\}$ then misses arbitrarily little of the square, since $r\,dr=dH/q(\theta)$.

For the cost, convexity gives $|D^2H|\le\Delta H$ off zero. Also $|\nabla H|\le1$ on $\{H<1/2\}$ since $\|\cdot\|_{2p}$ is $1$-Lipschitz in the Euclidean norm. The product rule, one integration by parts and the same polar substitution give
$$
\begin{aligned}
\int|Dw|
 &\le\int\chi(H)\Delta H+\int|\chi'(H)|\,|\nabla H|^2\\
 &\le 2\int|\chi'(H)|\,|\nabla H|^2
 \le 8\pi\int|\chi'(s)|\,ds=16\pi .
\end{aligned}
$$
Run $Tw$, $-Tw$ or $2Tw$ for unit time. Under the rescaling $M=\operatorname{diag}(u/2,v/2)$ the gradient becomes $M(Dw)M^{-1}$. Multiplying its norm factor by the area factor gives $\max(u,v)^2/4$. This proves the lemma, including its uniformity in the exceptional area. [Bou-Rabee and Cooperman, *A counterexample to Bressan’s mixing conjecture*, §4, Lemma 4](../../../proofs/sweeping-parallel-bands.pdf).

**Smooth realization [PROVED].** To slide a strip by $s$, smoothly interpolate its profile between $0$ and $s$ across arbitrarily thin edge intervals. The vertical velocity has cost $2|s|$ and its time-one map agrees with the slide away from those intervals. For each turn use the lemma. Choose exceptional areas with sum less than $\eta$. A point first departs from its ideal trajectory only if the preceding ideal composition takes it to the next exceptional set. The preimages have the same areas, so the two final maps agree off area less than $\eta$. Both are bijections there onto the same image, whose complement also has area less than $\eta$. This gives the asserted symmetric-difference estimate. Use successive time intervals with smooth nonnegative time speeds of the required integrals supported inside the intervals. This concatenates the fields smoothly at the same total cost and finishes the stripe theorem.

**Proof of Theorem 1 [PROVED].** Use $\|g\|_{H^1}^2=\|g\|_2^2+\|\nabla g\|_2^2$ and the dual norm $\|u\|_{H^{-1}}=\sup_{\|g\|_{H^1}\le1}|\int ug|$. Tests can first be taken smooth and then completed in $H^1$. The centered primitive in $y$ of $\mathbf1_{A_h}-1/2$ is a triangular wave between $-h/8$ and $h/8$. Its values at the two ends of a vertical chord differ by at most $h/4$. A lifted disk of radius $\varepsilon$ has horizontal width $2\varepsilon$. Integration over its chords, and separately integration by parts against a test $g$, give
$$
\left|\frac{|E\cap K|}{|K|}-\frac12\right|
\le\frac{h}{2\pi\varepsilon}+\frac{\eta}{\pi\varepsilon^2},
\qquad
\left|\int(\mathbf1_E-\tfrac12)g\right|
\le \frac h8\|\partial_y g\|_2+\sqrt\eta\,\|g\|_2 .
$$
The last error is Cauchy–Schwarz on the exceptional area. Take $B=4\lceil\sqrt L\rceil$, $J=\lceil2L/\log B\rceil$ and $\eta=h^2$. Then $h\le\varepsilon^2$ and $B+J=O(L/\log L)$, proving both estimates. For mean-zero tests the homogeneous norms give the same orders by the square Poincaré inequality. [Klartag, Theorem 2.0.1, p. 21](https://www.weizmann.ac.il/math/klartag/sites/math.klartag/files/uploads/Optimal_Transport_Lecture_Notes-3.pdf).

## 4. Optimality for turns and vertical shears

**Theorem 2 [PROVED].** Suppose a list $\Phi$ of the turns and vertical shears in §2 sends $A_1$ to within area $\eta\le\kappa/8$ in symmetric difference of a set having at least a fraction $\kappa$ of each color in every $\varepsilon$-disk. If the turns cost $\rho$ and the shears cost $\sigma$, then for sufficiently small $\varepsilon$
$$
c\kappa L\le \sigma+(1+\log L)\rho .
$$
The stripe theorem and the chord estimate give the matching order $L/\log L$ for the least total cost at fixed $\kappa$. [Bou-Rabee and Cooperman, *Mixing by turns and shears*, Theorem 1 and Proposition 2](../../../proofs/turns-and-shears.pdf).

Take $z$ uniformly in the torus and $w$ uniformly in the $\varepsilon$-disk about $z$. Both are uniform separately and stay so under the inverse operations. All expectations are area averages. With probability at least $\kappa/4-\eta$, $\Phi^{-1}z$ lies at height in $[1/8,3/8]$ and $\Phi^{-1}w$ lies outside $A_1$. Indeed the first condition has probability $1/4$. At least a fraction $\kappa$ of each disk is outside the mixed comparison set, and $w$ meets the symmetric difference with probability at most $\eta$.

For the moving pair let $d_x,d_y$ be the circle distances between coordinates. Set $\lambda=1+L$ and
$$
D=\max\{\varepsilon,d_x,d_y/\lambda\}.
$$
Every pair starts with $D=\varepsilon$. On the event just found the final $d_y$ is at least $1/8$. Thus the mean gain in $\log D$ is at least $(\kappa/4-\eta)\log(1/(8\lambda\varepsilon))$. Giving less weight to vertical distance makes the effect of a shear small enough to sum directly.

**One shear.** Write $V=\operatorname{Var}_{\mathbb T}g$ and $V_x(t)=\operatorname{Var}_{[x-t,x+t]}g$ on the periodic lift. The cumulative variation $F$ has $F(x+1)=F(x)+V$ and $V_x(t)=F(x+t)-F(x-t)$. Hence $\mathbb E V_x(t)=2tV$ for uniform $x$, by subtracting the periodic remainder $F(x)-xV$. A shear fixes $x,x'$ and increases $D$ by at most $|g(x)-g(x')|/\lambda$. Put $m=\max(\varepsilon,d_x)\le1/2$. Use $D\ge m$, $\log(1+s)\le s$, and $1/m=2+\int_m^{1/2}t^{-2}\,dt$. For $t\ge m$ a lift of $x'$ is in $[x-t,x+t]$. The mean positive increase of $\log D$ is therefore at most
$$
\frac1\lambda\mathbb E\frac{|g(x)-g(x')|}{m}
\le\frac1\lambda\left(2V+\int_\varepsilon^{1/2}\frac{\mathbb E V_x(t)}{t^2}\,dt\right)
=\frac{2V}{\lambda}\left(1+\log\frac1{2\varepsilon}\right)\le 2V .
$$

**One turn.** Write $M_0=\max(\varepsilon,d_x,d_y)$, so $M_0/\lambda\le D\le M_0$. If both points are inside the turn rectangle $Z$, $M_0$ is preserved, and $D$ increases by a factor at most $\lambda$. If both lie outside, $D$ stays fixed. If just $u$ lies inside, let $\delta$ be its distance to the nearest edge in the lifted rectangle, and $s$ the longer side. The initial maximum coordinate distance to the outside point is at least $\delta$, and the turn moves $u$ by at most $s$ in that distance. Thus $D$ increases by a factor at most $\lambda(1+s/\delta)$. Since either point is uniform, the expected positive increase of $\log D$ is at most
$$
2|Z|\log\lambda+2\int_Z\log(1+s/\delta(u))\,du
\le Cs^2(1+\log\lambda).
$$
Indeed the logarithm is bounded by the sum of the four logarithms for the individual edge distances. Each integral is at most $s\int_0^s\log(1+s/t)\,dt=2s^2\log2$.

The inverse list has the same costs as the forward list. Sum the two estimates and use $\log(1/(8\lambda\varepsilon))\ge L/2$ for large $L$ to get Theorem 2. The same optimal order holds if horizontal shears are also allowed. [Bou-Rabee and Cooperman, *Mixing by turns and shears in two directions*, Theorem 1](../../../proofs/turns-and-shears-two-directions.pdf).

## 5. The cost of mixing every initial function

**Theorem 3 [PROVED].** On the unit torus let $\mathcal C(\varepsilon)$ be the infimum of $\mathcal A(b)$ over smooth divergence-free fields for which
$$
\|f\circ X_1^{-1}\|_{H^{-1}}\le\varepsilon\|f\|_{H^1}
\quad\text{for every mean-zero }f\in H^1 .
$$
For all sufficiently small $\varepsilon$, $cL\le\mathcal C(\varepsilon)\le CL$. By change of variables the condition bounds $|\int f(z)g(X_1(z))\,dz|$ by $\varepsilon\|f\|_{H^1}\|g\|_{H^1}$. In particular any modification that achieves this estimate must spend order $L$ or more.

**One sweep [PROVED].** Give each initial column of width $1/B$ its own label. Every square turn stays within one such column, vertical slides preserve untouched labels, and each exchange returns both its labels by the waiting-strip argument in §2. Thus the ideal endpoint stays in its initial column. Taking $f=g=\cos(2\pi x)$ gives correlation at least $1/2-2\pi/B-2\eta$ after smoothing.

**Lower bound [PROVED].** Mark the particles initially near a point $a$. How much of the mark remains visible if we observe the final picture at resolution $r$? The operator estimate will make every such mark look nearly uniform. We average over its center to bound how fast the flow can erase this information.

For $0<r<1/8$, take the smooth positive kernel of integral one
$$
K(u)=c_r\left(1+\frac{\sin^2(\pi u_1)+\sin^2(\pi u_2)}{r^2}\right)^{-2}.
$$
Write $|u|$ for the length of the centered representative on the torus. Its sine terms satisfy $2|u_i|\le|\sin(\pi u_i)|\le\pi|u_i|$. Comparing the normalizing integral on $|u|\le r$ and on the whole plane in polar coordinates gives $c_r$ between constant multiples of $r^{-2}$. The same comparison and differentiation give
$$
\begin{aligned}
K(u)&\ge c/r^2\quad (|u|\le 2r), &\qquad \int |u|K(u)\,du&\le Cr,\\
|\nabla K|&\le CK/r, &\|K-1\|_{H^1}&\le Cr^{-2}.
\end{aligned}
$$
For the first moment the rescaled radial integral is bounded by $\int_0^\infty s^2(1+s^2)^{-2}\,ds$. For the derivative, the sum $S$ of the two squared sines satisfies $|\nabla S|\le2\pi\sqrt S$. For the last bound, $\|K\|_2^2\le\|K\|_\infty\int K\le Cr^{-2}$.

Write $\rho_a(t,z)=K(X_t^{-1}z-a)$ for the transported density and $p_a(t,x)=\int K(x-z)\rho_a(t,z)\,dz$ for what we observe. Each has spatial integral one. At each position $\int\rho_a\,da=\int p_a\,da=1$ as well. Since $K$ is positive, $|\nabla p_a|\le(C/r)p_a$. Set
$$
H(t)=\iint p_a(t,x)\log p_a(t,x)\,dx\,da .
$$
This is the average log density seen by a particle of each mark. Concentrating a unit mass uniformly on area $r^2$ gives log density $2\log(1/r)$, while spreading it uniformly on the torus gives zero.

The entropy change costs at most $C\mathcal A(b)$ at **every** resolution $r$. To see this, write $p_a(t,x)=\int K(x-X_tz)K(z-a)\,dz$ and differentiate. This gives $\partial_t p_a=-\operatorname{div}_x\int K(x-z)b(t,z)\rho_a(t,z)\,dz$. Integrate by parts in $x$ to compute $H'$. One may subtract $b(t,x)p_a$ from the flux since $\int p_a\nabla\log p_a\,da=\nabla\int p_a\,da=0$. Thus
$$
H'(t)=\iiint \nabla\log p_a(t,x)\cdot[b(t,z)-b(t,x)]
                 K(x-z)\rho_a(t,z)\,dz\,dx\,da .
$$
After taking absolute values, integrate first over $a$. For $u=x-z$, integration of $Db$ along the segment from $x-u$ to $x$ gives
$$
\begin{aligned}
|H'(t)|
 &\le \frac C r\int K(u)\int |b(t,x-u)-b(t,x)|\,dx\,du\\
 &\le \frac C r\int |u|K(u)\,du\int |D_xb(t,x)|\,dx
 \le C\int |D_xb(t,x)|\,dx .
\end{aligned}
$$

Initially $p_a(0,x)\ge c/r^2$ throughout $|x-a|\le r$, by integrating over $|z-a|\le r$. These disks contain a fixed fraction of each observed mark. Using $s\log s\ge-1/e$ elsewhere gives $H(0)\ge c\log(1/r)-C$. At time one, $p_a(1,x)-1$ is exactly the correlation of $K(\cdot-a)-1$ with $K(x-\cdot)-1$ under $X_1$. Both tests have mean zero, so $|p_a(1,x)-1|\le C\varepsilon r^{-4}$. Take $r=\varepsilon^{1/5}$. For small $\varepsilon$ we have $p_a(1,x)\le2$ everywhere, hence $H(1)\le\log2$. The time integral of the derivative bound now gives $\mathcal A(b)\ge cL-C$, proving the lower bound.

**Matching upper bound [PROVED].** Use the baker map
$$
D(x,y)=\big((x+i)/2,\,2y-i\big),\qquad i=\lfloor2y\rfloor .
$$
It squeezes each horizontal half into a vertical half. First turn the unit square clockwise to get $(u,v)=(y,1-x)$. Then turn each vertical half counterclockwise in rescaled square coordinates. On the half with left edge $i/2$ this sends $(u,v)$ to $((i+1-v)/2,\,2u-i)$, giving $D$. The turn lemma realizes a step smoothly off arbitrarily small area at bounded cost.

For $r=2^{-m}$ let $P,Q$ be any grid squares of side $r$. The first $m$ iterates of $P$ double its height and halve its width each time, staying in one dyadic branch until its height reaches one. Thus $D^m(P)$ is a full vertical strip of width $r^2$. In reverse, $D^{-m}(Q)$ is a full horizontal strip of height $r^2$. Consequently
$$
|D^{2m}(P)\cap Q|=|D^m(P)\cap D^{-m}(Q)|=r^4=|P||Q|.
$$
Every input square sends precisely its fair share to every output square. [Elgindi and Zlatoš, Lemma 2.2, Remark 2 and (2.2), for the dyadic rectangle formula](https://mathweb.ucsd.edu/~zlatos/Papers/universal_mixer_6.pdf).

Write $f_r,g_r$ for cell averages. By the square Poincaré inequality $\|f-f_r\|_2\le Cr\|\nabla f\|_2$. Cauchy–Schwarz gives $\|f_r\|_2\le\|f\|_2$ and $\|f_r\|_\infty\le r^{-1}\|f\|_2$. The same estimates hold for $g$. [Klartag, Theorem 2.0.1, p. 21, with uniform area on each cell](https://www.weizmann.ac.il/math/klartag/sites/math.klartag/files/uploads/Optimal_Transport_Lecture_Notes-3.pdf).

Smooth the $2m$ steps with total exceptional area $\eta=r^3$ as in §3, obtaining an endpoint $Y$ of cost $O(m)$. In $\int f(g\circ Y)$ replacing both functions by cell averages costs at most $Cr\|f\|_{H^1}\|g\|_{H^1}$ by area preservation. Replacing $Y$ by $D^{2m}$ in the averaged correlation costs at most $2\eta r^{-2}\|f\|_2\|g\|_2$. By the overlap identity the resulting correlation is $(\int f)(\int g)=0$. Choose $m=\lceil\log_2(C'/\varepsilon)\rceil$ with $C'$ larger than the combined constants. This proves the operator bound for all inputs with a single smooth flow of cost $O(L)$.

The same flow also mixes the half-torus in $\varepsilon$-disks. Each baker step takes the first binary digit of $y$ and puts it first in $x$. After $2m$ steps the original first digit is digit $2m$ of the output $x$, so $D^{2m}(A_1)$ consists of vertical stripes of period $2r^2$. The chord bound of §3 with coordinates exchanged gives disk discrepancy $O(r^2/\varepsilon+r^3/\varepsilon^2)=O(\varepsilon)$.

*The paper occupies eight US-letter pages in 12-point type with three figures. The review and literature findings occupy the preceding two pages.*

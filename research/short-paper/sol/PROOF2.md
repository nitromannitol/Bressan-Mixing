# Round 2 review

**Verdict.** Astra's finite-time universal lower bound is correct. Write $L=\log(1/\varepsilon)$. Mixing the lower-half indicator costs at most $CL/\log L$. An $H^1\to H^{-1}$ bound of $\varepsilon$ for every mean-zero input costs $\Theta(L)$, even among all smooth divergence-free flows. The sweep, smoothing, smoothed baker's map and vertical-shear lower bound also check out. [Astra draft](../astra/PROOF.md) · [Sol draft](PROOF.md).

| Result in Astra's draft | Verdict and check |
| --- | --- |
| §1, lines 17–43. Stripes imply the disk and scalar bounds. | **Correct.** The chord error is at most $\varepsilon h/2$ before smoothing. The indicator error has $L^2$ norm at most $\sqrt{\eta}$. With $h\le\varepsilon^2$ and $\eta=h^2$, the stated $O(\varepsilon)$ disk discrepancy and $O(\varepsilon^2)$ scalar bound follow. |
| §2, lines 47–66. One width, shared shears and their cost. | **Correct.** Both labels of a coarser exchange are multiples of the finer width. An event inside an open exchange therefore has its full support in the gap. In the color induction, apply this check against **every** open exchange at a new opening. This makes the new parking strip fresh and the new exchange disjoint from every discrepancy already present. The cost includes both exchanges for each column that uses them. |
| §3, lines 70–88. Smooth turns and the composed flow. | **Correct.** The angular velocity depends only on angle. The cutoff vanishes near $H=0$ and $H=1/2$, so integration by parts in the Hessian estimate has no boundary or origin term. The conjugation of the gradient costs one aspect-ratio factor, which gives the square of the longer side after the area rescaling. Preimages of the finitely many exceptional sets bound the area of disagreement. |
| §4, line 99. The sweep preserves the coarse column labels. | **Correct.** The comparison can transport each coarse column label as a function of $x$. A pulse fixes such a label, and a waiting exchange returns both labels to their original strips. The $O(1/B)$ transverse displacement gives the stated cosine correlation. |
| §4, lines 101–123. Universal logarithmic lower bound. | **Correct.** The positive kernel gives $\lvert\nabla\log p_a\rvert\lesssim r^{-1}$, and its first moment is $O(r)$. The identity $\int\rho_a(t,z)\,da=1$ holds at each $z$ and cancels the factor that would otherwise depend on the size of a single mark. The two centered kernel tests belong to $H^1$, with product of norms $O(r^{-4})$. Taking $r=\varepsilon^{1/5}$ gives a bounded final entropy and an initial entropy at least $c\log(1/r)-C$. |
| §4, lines 125–144. Smoothed baker upper bound. | **Correct.** The three affine turns give the stated baker step on each branch. In $m$ steps a dyadic square becomes a full horizontal strip, and in $m$ inverse steps it becomes a full vertical strip, each of thickness $2^{-2m}$. Their intersection has the required area. Approximating the two tests by cell averages makes the effect of exceptional area $O(\eta r^{-2})$ uniformly over the two $H^1$ unit balls. |
| §5, lines 148–176. Vertical-shear optimality and the citation for both directions. | **Correct.** Weighting the horizontal separation suppresses every shear increment by $1/\lambda$. A turn costs at most $\log\lambda$ plus the integrable edge-distance term. The positive log increments can be averaged over all pairs while the lower bound uses only those ending separated. The two-direction claim is Theorem 1 of the cited paper. |

Sol's round-one pulse-conjugation proof of sharing and polar/slice proof of smoothing are also correct. In the conjugation proof the two support strips remain fixed as sets until the exchanges are cancelled. The slice estimate integrates $H_{xx}$ and $H_{yy}$ on lines away from the origin. The turns-and-shears lower bound by grouping shears between marked turns is correct. Astra's color induction, cutoff integration by parts and weighted distance each remove a layer of bookkeeping, so the manuscript uses them. Sol's universal upper bound and two-sweep obstruction remain valid. The entropy estimate settles the sublogarithmic question left unresolved in Sol's draft.

## Literature

I found no prior statement in the checked sources of the same deterministic, one-time lower bound for the $H^1\to H^{-1}$ operator norm with only $\int_0^1\|D b(t)\|_1\,dt$ as cost. The nearest precedents are Froyland and Padberg-Gehle for the entropy of smoothed marks, Brué, Colombo and Johansson for the spatial $L^1$ cost at large times, and Cooperman and Rowan for the operator norm itself.

### A universal norm or universal decay

- **Elgindi and Zlatoš, *Universal Mixers in All Dimensions*.** Definitions 1.1–1.2 and Theorem 1 concern a single flow for arbitrarily large times. Part (i) gives a time-periodic universal mixer with exponential rates for positively regular data. Part (ii) concerns the absence of a common rate for all bounded mean-zero data. Remark 2 after Lemma 2.5 gives the analogous observation for $H^{-1}$. The positive input regularity in the one-time operator condition is essential to the difference in quantifiers. [Author PDF, pp. 2–5 and §2.2](https://mathweb.ucsd.edu/~zlatos/Papers/universal_mixer_6.pdf).
- **Cooperman and Rowan, *Exponential scalar mixing for the 2D Navier–Stokes equations with degenerate stochastic forcing*.** Corollary 1.3 and Proposition 2.12 give exponential decay in the same $H^1\to H^{-1}$ norm, with a random prefactor independent of the initial scalar. This is a stochastic upper bound for solutions of a specified evolution. [arXiv:2408.02459, Corollary 1.3 and Proposition 2.12](https://arxiv.org/html/2408.02459v1).
- **Elgindi, Liss and Mattingly, *Optimal enhanced dissipation and mixing for a time-periodic, Lipschitz velocity field on $\mathbb T^2$*.** Definition 1.2 and Theorem 2 give uniform exponential $C^1$ correlation decay for a fixed deterministic Lipschitz flow. Remark 1.2, (7), states the equivalent decay for pairs of small squares and is close to the dyadic argument for the upper bound here. [arXiv:2304.05374, pp. 3–4](https://arxiv.org/pdf/2304.05374#page=3).
- **Bianchini and Zizza, *Properties of Mixing BV vector fields*.** In Theorem 1.2(5), exponentially mixing fields are dense in the admissible space $\mathcal U$. Proposition 4.10 constructs exponential mixing by a perturbation whose extended flow is described by a Markov shift. These results concern existence and density for iterated time-one maps. [arXiv:2110.03581, Theorem 1.2 and Proposition 4.10](https://arxiv.org/pdf/2110.03581).

### Single-scalar bounds at stronger gradient costs

- **Crippa and De Lellis.** Theorem 2.1 and Proposition 2.3 give a logarithmic separation estimate and approximation by Lipschitz restrictions to large sets for $p>1$. Theorem 6.2 gives the geometric half-torus lower bound with $\int\|D b\|_p$. [*Estimates and regularity results for the DiPerna–Lions flow*, §§2 and 6](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Estimates_ODEs.pdf).
- **Iyer, Kiselev and Xu.** Theorem 1.1 and (1.2) give an exponential $H^{-1}$ lower bound for a fixed bounded scalar using $\int\|D b\|_p$, $p>1$. Applying it to any fixed nonzero smooth mean-zero input gives a logarithmic lower bound for the operator condition at that stronger cost. Their §5, especially Proposition 5.1, studies a different question about making the exponent in single-scalar bounds independent of the datum. [arXiv:1310.2986, Theorem 1.1 and §5](https://arxiv.org/pdf/1310.2986).
- **Lin, Thiffeault and Doering.** The estimate in (3.17)–(3.18) bounds the decay of one scalar's $H^{-1}$ norm using the uniform $L^\infty$ bound on the symmetric strain. Section 3 separates this from the fixed-energy and fixed-enstrophy estimates. [*Optimal stirring strategies for passive scalar mixing*, §3](https://arxiv.org/pdf/1009.0834#page=6).
- **Seis.** Theorems 1 and 2 give exponential lower bounds for the logarithmic transport mixing scale and for $\dot H^{-1}$, respectively, with $p>1$. The latter is stated for an initially two-valued scalar with a factor depending on its initial variation. [*Maximal mixing by incompressible fluid flows*, Theorems 1–2](https://arxiv.org/pdf/1309.0556#page=4).
- **Léger.** Theorem 1 controls growth of the Fourier functional $\int\log|\xi|\,|\widehat f(\xi)|^2d\xi$ using $\|D b\|_p$, $p>1$. Proposition 1(b) derives the lower bound for negative Sobolev norms of a single scalar. [*A new approach to bounds on mixing*, Theorem 1 and §4, Proposition 1](https://arxiv.org/pdf/1604.00907).
- **Hadžić, Seeger, Smart and Street.** Theorem 1.1 and Corollary 1.2 yield the geometric logarithmic bound using local Hardy $h^1$ for the gradient. Section 6, (47) and Proposition 6.1, exhibit the obstruction to using an $L^1$ bound in their signed integral estimate. Theorem 7.1 is a separate lower bound for quarter turns. [*Singular integrals and a problem on mixing flows*, Theorem 1.1, Corollary 1.2 and §§6–7](https://people.math.wisc.edu/~aseeger/papers/hsss-final.pdf).
- **Huysmans and Said, *A Unified Approach to Mixing and Regularity*.** Theorem 2.4 controls transfer between two scales, and Theorem 3.2 gives an exponential lower bound for $W^{-1,r}$ of a fixed scalar in the DiPerna–Lions class. The spatial gradient cost in both is $L^p$, $p>1$. [arXiv:2402.11642, §1.2 and Theorems 2.4 and 3.2](https://arxiv.org/html/2402.11642).

### Entropy and endpoint $L^1$ results

- **Froyland and Padberg-Gehle.** Definitions 2.3–2.4 and (3) measure the differential entropy of a localized mark after transport and averaging, the same observation used here with the opposite sign convention. Their definitions use uniform balls, compare with the unsmoothed initial mark and describe stretching for a map. Section 3, Definition 3.1, gives the partition version. The proof below uses a positive smooth kernel and bounds the time derivative of the entropy averaged over **all** centers by the instantaneous $L^1$ gradient. [*Finite-time entropy*, §§2–3](https://web.maths.unsw.edu.au/~froyland/froyland_padberg2011.pdf#page=3).
- **Brué, Colombo and Johansson.** Theorem 1.5 and (1.16) bound the decay of a fixed scalar by the period-integrated $L^1$ gradient for all sufficiently large times. Testing with one fixed smooth scalar gives the corresponding operator lower bound at those times. The velocity is fixed, time-periodic and belongs to $L^1_{\rm loc} W^{1,p}$ for $p>1$, and the starting time can depend on the field and the scalar. Remark 1.6 gives the geometric version. Their Ruelle inequality, Theorem 1.2, concerns metric entropy of the iterated map, and Question 1.3 asks about that entropy in the endpoint class. [arXiv:2510.02921, §§1.3–1.5](https://arxiv.org/pdf/2510.02921).
- **Dolgopyat, Kanigowski and Rodriguez Hertz.** In the checked arXiv version, Proposition 1.3 gives a positive Lyapunov exponent for an exponentially mixing diffeomorphism, and Lemma 3.1 obtains macroscopic spreading of images of exponentially small balls under iteration. Exponential correlation decay is assumed over iterates, and the conclusion concerns long-time stretching. [*Exponential mixing implies Bernoulli*, (1.1), Proposition 1.3 and §3](https://arxiv.org/pdf/2106.03147).
- **Cooperman and Bonicatto–Marconi.** Cooperman's Theorem 1 uses the spatial $L^1$ gradient cost for the half-torus problem under the restriction that the field is a shear at each time. Bonicatto and Marconi's Theorem 1.5 bounds geometric and functional mixing of a fixed coloring in the autonomous two-dimensional $BV$ setting. [*Exponential mixing by shear flows*, Definition 1 and Theorem 1](https://arxiv.org/pdf/2206.14239) · [*Regularity estimates for the flow of BV autonomous divergence-free vector fields*, Theorem 1.5](https://arxiv.org/pdf/1910.03277#page=3).
- **Huysmans and Said.** Theorem A and Corollary B give a tetration lower scale for $W^{-1,1}$ of one scalar in the autonomous $BV$ presentation. Huysmans's thesis, Theorem 2.22, gives time-dependent $BV$ weak stability with a tetration bound. The test here is an operator norm and the lower bound is exponential in the integrated variation. [arXiv:2504.03023, §1 and Corollary B](https://arxiv.org/html/2504.03023) · [Huysmans, *Passive Scalar Transport by Non-Smooth Incompressible Fluids*, Theorem 2.22](https://api.repository.cam.ac.uk/server/api/core/bitstreams/7cbcecc4-fc6e-40dc-b891-34f38269c8fb/content).
- **Borrin and Nariyoshi.** Theorem 1.1 gives Osgood trajectory estimates tied to gradient integrability. Proposition 4.2 shows failure of the stronger Lipschitz-type estimate at the $W^{1,1}$ endpoint. Theorems 6.1 and 6.2 give geometric and functional mixing bounds with additional Orlicz gradient control. [*Quantitative Osgood regularity for DiPerna–Lions flows*, Theorem 1.1, Proposition 4.2 and §6](https://arxiv.org/html/2608.08337v1).
- **Franchi and Johansson.** Theorem 1.3, (1.16)–(1.18), bounds the $\dot H^{-1}$ scale of a fixed scalar under an $L^p$ Osgood condition with $p>1$. It gives a double-exponential lower scale in the log-Lipschitz case, in terms of the integrated Osgood seminorm. [*Unbounded DiPerna–Lions commutators for Osgood–Sobolev vector fields*, §1.4, Theorem 1.3](https://arxiv.org/html/2611.34906v1).

## Manuscript

**Summary [PROVED].** A single family of vertical shears supplies the translations for stripes at every width. With square turns, it mixes the lower half of the torus in disks of radius $\varepsilon$ and in $H^{-1}$ at cost $O(L/\log L)$, where $L=\log(1/\varepsilon)$. The discrete cost is optimal for turns and vertical shears. If a single smooth flow must give the operator bound $\varepsilon$ from mean-zero $H^1$ to $H^{-1}$, the optimal cost is of order $L$.

![Two refinements in the mixing direction for $B=8$. The columns to the right of the moving line acquire finer stripes. The snapshots use the original pulse mesh.](../../../proofs/figures/flow.png){width=100%}

### 1. The half-torus

Use unit area on $\mathbb T^2=(\mathbb R/\mathbb Z)^2$. The flow of a smooth velocity field $b$ solves $\dot X_t=b(t,X_t)$ with $X_0(z)=z$. Its cost is

$$
\mathcal A(b)=\int_0^1\int_{\mathbb T^2}|D_z b(t,z)|\,dz\,dt ,
$$

where the matrix norm is Frobenius. Divergence zero gives area preservation by the Jacobian equation for $X_t$. Write $A_\ell=\{(x,y):0\le y\bmod\ell<\ell/2\}$ when $1/\ell$ is an integer. Thus $A_1$ is the lower half. [Hou and Yu, *Introduction to the Theory of Incompressible Inviscid Flows*, §2, equation after (2.3)](https://math.stanford.edu/~ryzhik/SCHOOL-13/hou_notes.pdf#page=3).

A turn fixes the outside of an axis-parallel rectangle with sides at most one and makes a half turn inside it, or a signed quarter turn when it is a square. Use the image of an open planar rectangle if it crosses a seam. Its cost is the square of its longer side. A vertical shear $(x,y)\mapsto(x,y+g(x))$ costs the total variation of its real periodic profile $g$, the supremum of sums of absolute successive changes around the circle. Both maps preserve area. Costs add along a list of operations and each inverse has the same cost.

**Stripe theorem [PROVED].** Let $B\ge8$ be a multiple of four, $J\ge1$ an integer and $h=B^{-J}$. A composition of turns and vertical shears takes $A_1$ to $A_h$ up to area zero at cost at most $2B+15J+3$. For any $\eta>0$, a smooth divergence-free field of cost $C(B+J)$ gives $|X_1(A_1)\triangle A_h|<\eta$. [Bou-Rabee and Cooperman, *A counterexample to Bressan's mixing conjecture*, Theorem 1](../../../history/proofs/sweeping-parallel-bands.pdf) · [*Mixing by turns and shears*, Proposition 2](../../../proofs/turns-and-shears.pdf).

**Disk and scalar mixing [PROVED].** For small $\varepsilon$, a single such field of cost $O(L/\log L)$ gives, for $E=X_1(A_1)$,

$$
\sup_{K}\left|\frac{|E\cap K|}{|K|}-\frac12\right|\le C\varepsilon,
\qquad
\|\mathbf 1_E-\tfrac12\|_{H^{-1}}\le C\varepsilon^2 ,
$$

where $K$ ranges over disks of radius $\varepsilon$. In particular every disk contains a fraction at least $\kappa$ of each color for each fixed $0<\kappa<1/2$ and all sufficiently small $\varepsilon$. The cost is $o(L)$, contradicting Conjecture 1 with compression constant one. [Bressan, §2, Conjecture 1, (2.2)–(2.3)](https://arxiv.org/abs/math/0302228).

*Deduction from the stripe theorem.* The centered stripe indicator has a triangular periodic primitive of supremum norm $h/8$, so its integral along any vertical chord has absolute value at most $h/4$. A disk's chords cover horizontal width $2\varepsilon$. Thus the discrepancy in area is at most $\varepsilon h/2+\eta$. Also, for every smooth test $g$, integration by parts and Cauchy–Schwarz give

$$
\left|\int(\mathbf 1_E-\tfrac12)g\right|
\le (h/8)\,\|\partial_y g\|_2+\sqrt\eta\,\|g\|_2.
$$

Take $H^1$ to be the completion of the smooth periodic functions in $\|g\|_{H^1}^2=\|g\|_2^2+\|\nabla g\|_2^2$. The dual norm $H^{-1}$ tests against smooth functions of $H^1$ norm at most one. Take $B=4\lceil\sqrt L\rceil$, $J=\lceil 2L/\log B\rceil$ and $\eta=h^2$. Then $h\le\varepsilon^2$ and $B+J=O(L/\log L)$, giving both estimates. The homogeneous estimate on mean-zero tests follows by Poincaré on the unit square. [Esposito, Nitsch and Trombetti, §1, (2)–(4)](https://www.heldermann-verlag.de/jca/jca20/jca1206_b.pdf).

### 2. One sweep supplies all widths

**One width [PROVED].** Divide each column of width $\ell$ into squares of side $\ell$ on the grid through $y=0$. In $A_{B\ell}$ each square is one color because $B/2$ is an integer. Slide the right half of each column down by $\Delta=B\ell/2$. Each square now has a blue vertical half. Turn that half to the bottom to get $A_\ell$ (Figure 2). Read the picture backward to assemble coarse stripes. First make the inverse turns and then slide the right half up by $\Delta$. Separate shears would pay $B$ at every width because a strip slide costs $2\Delta$ and there are $1/\ell$ columns.

![One coarse period in a column. The half-period slide and the quarter turns yield a blue lower half in every square.](../../../proofs/figures/refine.png){width=32%}

**Sharing the slides [PROVED].** Work fine to coarse at widths $h,Bh,\ldots,1/B$, with column edges on the grid of each width. Sweep a line $x=t$ from left to right. At every midpoint of the mesh of size $h/B$ on $[0,1]$, slide $x>t$ up by $h$. Material that stays ahead of the line between mesh endpoints separated by $s$ receives a total slide of $Bs$.

For a column ending at $e$, make its square turns at label $a=e+\ell/4$. Then exchange its right half $R=[e-\ell/2,e)$ with $P=[e+\ell,e+3\ell/2)$ by horizontal translations, and exchange them back at $b=e+3\ell/4$. Both labels lie on the mesh. The material from $R$ waits ahead of the line for $\ell/2$ and receives $\Delta$ (Figure 3). For the last two columns of each width, give the slide directly after the turns at $a$ and omit the exchanges. The last label at each width is greater than one.

![The dark material waits in $P$, ahead of the line. A finer event in the waiting interval acts in the gap between the two strips. The pulses are shown schematically.](../../../proofs/figures/exchange.png){width=74%}

The waiting interval lies between consecutive multiples $e,e+\ell$ of $\ell$. Coarser labels are multiples of $\ell$, since $4\mid B$, and the other columns at the same width use disjoint intervals. Thus an intervening column event at $s$ has width $r\le\ell/B$. Its support lies within $2r$ of $s$, by the displayed positions of the column and parking strip. Since $2r\le\ell/4$, this support fits in the gap $[e,e+\ell]$. This check applies to every open exchange.

Compare the colors with an ideal schedule that makes each column's turns and entire slide at $a$. The ideal colors ahead of the line are always $A_h$ because each finished operation lies behind its label. The actual colors agree with the ideal ones off the two strips of each open exchange. To check this by induction, at opening $P$ still contains $A_h$. The exchange parks the turned right half in $P$ and puts $A_h$ in $R$. The pulses preserve the fresh $A_h$ and advance every parked half by the required increments. The gap check protects both strips until they return. On return $R$ has the full slide and $P$ has its fresh $A_h$ back. Direct slides agree with the ideal schedule. This proves agreement when the schedule ends.

In the ideal schedule, a finer column contained in a coarser one has an earlier label because its right edge is no farther right and its width is smaller. Disjoint columns commute. The ideal operations therefore assemble the stripes successively, ending at $A_1$. Reverse the shared schedule to obtain $A_h$ from $A_1$. [Bou-Rabee and Cooperman, *A counterexample to Bressan's mixing conjecture*, §§2–3 and Figures 1–3](../../../history/proofs/sweeping-parallel-bands.pdf).

**Cost [PROVED].** The common pulses cost $2B$. The square turns cost one per width. To exchange $R$ and $P$, tile the $2\ell$-wide span by rows of height $\ell$. Half-turn the whole rectangle in each row, then half-turn its two end pieces and its gap separately. The ends exchange by translations and the gap returns pointwise. This costs $7\ell^2$ per row, or at most $14$ per width for all the exchanges and returns. The direct slides cost at most $2B\sum_\ell\ell<3$. This proves the discrete stripe theorem.

### 3. A calculus lemma for the turns

**Smoothing lemma [PROVED].** A signed quarter turn of a square, or its affine image on a rectangle of sides $u,v$, agrees off arbitrarily small area with the time-one map of a smooth divergence-free field supported inside the rectangle and of cost $C\max(u,v)^2$. The same statement holds for an ordinary half turn on a rectangle.

*Proof.* On $(-1,1)^2$ put $H(z)=\tfrac12\|z\|_{2p}^2$ with $p$ a positive integer. The velocity $\nabla^\perp H=(-H_y,H_x)$ follows the levels of $H$. In polar coordinates $H=r^2q(\theta)/2$, with $1/2\le q\le1$ and $q$ of period $\pi/2$. Its angular speed is $z\cdot\nabla H/r^2=q(\theta)$. Each orbit therefore takes time $T=\int_0^{\pi/2}q^{-1}d\theta\le\pi$ to turn through a right angle, and the radius returns to the same value by symmetry.

Use $w=\chi(H)\nabla^\perp H$, with $\chi$ smooth, supported strictly inside $(0,1/2)$, one on an interval $[\alpha,\beta]$ and with $\int|\chi'|=2$. This is a smooth rotated gradient. It gives the exact turn at time $T$ on the middle levels, which fill all but arbitrarily small area when $p$ grows, $\alpha$ decreases to zero and $\beta$ increases to $1/2$. Indeed $\{H<1/2\}$ contains the square of half-side $2^{-1/(2p)}$, and sublevel area is proportional to the level by homogeneity.

The convexity of $H$ gives $|D^2H|\le\Delta H$ and $|\nabla H|\le1$ where $\chi(H)$ is supported, since the $\ell^{2p}$ norm is Euclidean $1$-Lipschitz. Integrating by parts, with the cutoff zero near the origin and the boundary, gives

$$
\int|Dw|\le\int\chi(H)\Delta H+\int|\chi'(H)|\,|\nabla H|^2
\le 2\int|\chi'(H)|\,|\nabla H|^2\le 8\pi\int|\chi'|.
$$

The last bound uses $r\,dr=dH/q(\theta)$. Use $Tw$, $-Tw$ or $2Tw$ for the desired rotation in unit time. Under the affine rescaling the gradient is conjugated by $\operatorname{diag}(u/2,v/2)$, so the area factor times its norm distortion is at most $\max(u,v)^2/4$. A half turn is unchanged by the linear rescaling. [Bou-Rabee and Cooperman, §4, Lemma 4](../../../history/proofs/sweeping-parallel-bands.pdf).

**Smooth stripe theorem [PROVED].** A strip slide by $s$ has a smooth vertical velocity profile equal to $s$ inside and zero outside except in two arbitrarily thin edge collars. Monotone transitions cost $2|s|$. Smooth the turns by the lemma. A point follows the ideal schedule until it first enters an operation's exceptional set. Each such set pulls back under the preceding ideal maps to one of the same area. Choose their areas with sum below $\eta$. The endpoint maps coincide off the union of those preimages. By bijectivity the two images of any set can differ only in the complement of the common image, which has area less than $\eta$. Run the fields in successive intervals using smooth nonnegative time speeds of the required integrals that vanish near the interval ends. This realizes the list with its stated cost.

### 4. Optimality for turns and vertical shears

**Theorem [PROVED].** Fix $0<\kappa<1/2$. Suppose a list of turns of total cost $\rho$ and vertical shears of total cost $\sigma$ takes $A_1$ within area $\kappa/8$ of a set containing at least a fraction $\kappa$ of each color in every disk of radius $\varepsilon$. For all sufficiently large $L$,

$$
\sigma+(1+\log L)\rho\ \ge c\kappa L .
$$

The stripe construction and chord bound attain the order $L/\log L$ for total cost. [Bou-Rabee and Cooperman, *Mixing by turns and shears*, Theorem 1, for the original lower bound](../../../proofs/turns-and-shears.pdf).

*Proof.* Sample $z$ uniformly on the torus and set $w=z+v$ for an independent uniform point $v$ in the disk of radius $\varepsilon$ about zero. All expectations are iterated area averages. Translation makes $w$ uniform, and both points separately stay uniform as we run the list backward. With probability at least $\kappa/8$, the initial $z$ lies in the image of the band at heights $[1/8,3/8]$ and the initial $w$ lies outside the image of $A_1$. Indeed that band has area $1/4$, and each disk contributes at least a fraction $\kappa$ outside the mixed comparison set. The error event for $w$ has probability at most $\kappa/8$ by its uniform distribution.

Write $d_x,d_y$ for the two circle separations, take $\lambda=1+L$, and follow $\log D$ with $D=\max(\varepsilon,\lambda d_x,d_y)$. On the event above $D$ goes from at most $\lambda\varepsilon$ to at least $1/8$. The expected sum of positive increases of $\log D$ is therefore at least $(\kappa/8)\log(1/(8\lambda\varepsilon))$.

For a shear of profile $g$ and variation $V$, write $V_x(t)=\operatorname{Var}_{[x-t,x+t]}g$ on the periodic lift. Then $\mathbb E V_x(t)=2tV$. Indeed, cumulative variation $F$ is additive on intervals and $F(x)-xV$ is periodic, so averaging $F(x+t)-F(x-t)$ gives this identity. The positive log increase is at most $|g(x)-g(x')|/D$, with $D$ taken before the shear. Put $m=\max(\varepsilon/\lambda,d_x)$, so $D\ge\lambda m$. The identity $1/m=2+\int_m^{1/2}t^{-2}\,dt$ and the inequality $|g(x)-g(x')|\le V_x(t)$ for $t\ge d_x$ give

$$
\mathbb E\,\frac{|g(x)-g(x')|}{D}
\le \frac1\lambda\left(2V+\int_{\varepsilon/\lambda}^{1/2}
    \frac{2tV}{t^2}\,dt\right)\le C V .
$$

For a turn in a rectangle $Z$ with longer side $s$, both points outside give zero increase. If both are inside, their maximum coordinate distance is preserved, so $D$ grows by a factor at most $\lambda$. If only $u$ is inside, its distance $\delta(u)$ from the nearest edge in the lifted rectangle is a lower bound for the initial maximum coordinate separation. Its displacement is at most $s$ in the maximum norm, giving growth factor at most $\lambda(1+s/\delta(u))$. By uniformity the expected positive log increase is at most

$$
2|Z|\log\lambda+2\int_Z\log(1+s/\delta(u))\,du
\le Cs^2(1+\log\lambda).
$$

For the integral, bound the logarithm by the sum for the four edge distances. Each integral is bounded by $s\int_0^s\log(1+s/t)\,dt=2s^2\log 2$. Adding the estimates along the inverse list and using $\log(1/(8\lambda\varepsilon))\ge L/2$ gives the assertion.

The same optimal order holds when horizontal shears are allowed. [Bou-Rabee and Cooperman, *Mixing by turns and shears in two directions*, Theorem 1](../../../proofs/turns-and-shears-two-directions.pdf).

### 5. Mixing every scalar at one time

**Theorem [PROVED].** For small $\varepsilon$, the infimum of the costs of smooth divergence-free flows on the unit torus satisfying

$$
\|f\circ X_1^{-1}\|_{H^{-1}}\le\varepsilon\|f\|_{H^1}
\quad\text{for every mean-zero }f\in H^1
$$

lies between $cL$ and $CL$, where $c,C>0$ are absolute. The flow can depend on $\varepsilon$.

*Lower bound.* Mark the particles near each initial center $a$ with a unit-mass density, and observe their later density at the same resolution. This is the setup of finite-time entropy with a smooth positive kernel in place of ball averages. [Froyland and Padberg-Gehle, Definitions 2.3–2.4](https://web.maths.unsw.edu.au/~froyland/froyland_padberg2011.pdf#page=3).

Use a smooth positive kernel $K=K_r$ of integral one. For $0<r<1/8$, normalize
$(1+r^{-2}(\sin^2\pi x+\sin^2\pi y))^{-2}$ on the torus. On a centered unit square, comparison with $r^{-2}(1+|u|^2/r^2)^{-2}$ and radial integration give $K\ge c/r^2$ on $|u|\le2r$, $\|K\|_\infty\le C/r^2$ and $\int |u|K(u)\,du\le Cr$. Differentiating the formula gives $|\nabla K|\le CK/r$, since the gradient of $\sin^2\pi x+\sin^2\pi y$ is bounded by a constant times its square root. With $\|K\|_2^2\le\|K\|_\infty$, this also gives $\|K-1\|_{H^1}\le Cr^{-2}$.

Let $\rho_a(t,z)=K(X_t^{-1}(z)-a)$ and $p_a(t,x)=\int K(x-z)\rho_a(t,z)\,dz$. The two densities have integral one. Averaging all centers gives $\int \rho_a(t,z)\,da=1$ pointwise. The kernel bound gives $|\nabla\log p_a|\le C/r$. Consider the observed relative entropy

$$
H(t)=\iint p_a(t,x)\log p_a(t,x)\,dx\,da .
$$

Transport gives $\partial_t p_a=-\operatorname{div}_x\int K(x-z)b(t,z)\rho_a(t,z)\,dz$. Differentiate $H$ and integrate by parts. The term with $b(t,x)$ can be subtracted because $\int b(t,x)\cdot\nabla p_a(t,x)\,dx=0$. Thus, with time suppressed,

$$
H'(t)=\iiint \nabla\log p_a(x)\cdot(b(z)-b(x))K(x-z)\rho_a(z)\,dz\,dx\,da .
$$

Take absolute values and integrate first over $a$, using $\int\rho_a(t,z)\,da=1$. With $u$ the centered representative of $x-z$, the fundamental theorem of calculus on each segment gives

$$
|H'(t)|\le \frac Cr\int K(u)\int |b(t,x-u)-b(t,x)|\,dx\,du
\le \frac Cr\int |u|K(u)\,du\int |D_z b(t,x)|\,dx .
$$

Consequently $|H(1)-H(0)|\le C\mathcal A(b)$. Initially $p_a\ge c/r^2$ on the disk of radius $r$ about $a$, by integrating over the marked disk of radius $r$. These disks give $H(0)\ge c\log(1/r)-C$, since $s\log s\ge-1/e$ elsewhere. At time one, the correlation of the transported $K(\cdot-a)-1$ with $K(x-\cdot)-1$ is $p_a(1,x)-1$. The operator condition gives $|p_a(1,x)-1|\le C\varepsilon r^{-4}$. Taking $r=\varepsilon^{1/5}$ gives $p_a(1,x)\le2$ for small $\varepsilon$, hence $H(1)\le\log2$. The entropy difference forces cost at least $cL$.

*Upper bound.* The baker's map is

$$
D(x,y)=(2x-i,(i+y)/2),\qquad i=\lfloor 2x\rfloor .
$$

To realize it, turn the unit square counterclockwise to $(1-y,x)$, then turn each horizontal half-rectangle clockwise in rescaled square coordinates. The second turn sends $(u,i/2+v)$ to $(2v,i/2+(1-u)/2)$, giving $D$. The smoothing lemma therefore realizes each step off arbitrarily small area at cost $O(1)$.

Set $r=2^{-m}$ and use dyadic grid squares of side $r$. For any such squares $P,Q$, $D^m(P)$ is a full horizontal strip of height $r^2$, and $D^{-m}(Q)$ is a full vertical strip of width $r^2$. At each step the expanding side is dyadically aligned and doubles until it reaches one. Thus

$$
|D^{2m}(P)\cap Q|=|D^m(P)\cap D^{-m}(Q)|=r^4=|P||Q|.
$$

[Elgindi and Zlatoš, §2.1, Remark 2 after Lemma 2.2 and (2.2)](https://mathweb.ucsd.edu/~zlatos/Papers/universal_mixer_6.pdf#page=8).

Approximate $D^{2m}$ by a smooth endpoint $Y$ off area $\eta=r^3$ at cost $O(m)$. If $f_r,g_r$ are the square averages of $f,g$, Poincaré on the squares gives $\|f-f_r\|_2\le Cr\|\nabla f\|_2$, and Cauchy–Schwarz gives $\|f_r\|_2\le\|f\|_2$ and $\|f_r\|_\infty\le r^{-1}\|f\|_2$, with the same bounds for $g$. In $\int f(g\circ Y)$ replacing both tests by their averages costs at most $Cr\|f\|_{H^1}\|g\|_{H^1}$ by area preservation. Replacing $Y$ by $D^{2m}$ in the averaged correlation costs at most $2\eta r^{-2}\|f\|_2\|g\|_2$. The resulting correlation vanishes by the grid identity and $\int f_r=0$. Choose $m=\lceil\log_2(C'/\varepsilon)\rceil$ with $C'$ sufficiently large. This gives the required operator bound at cost $O(L)$.

The same endpoint mixes $A_1$ in $\varepsilon$-disks. After $2m$ baker steps the output height is $r^2y$ plus a multiple of $r^2$. Thus the ideal image of $A_1$ is $A_{r^2}$, and the chord estimate applies with exceptional area $r^3=o(\varepsilon^2)$.

**Estimated length.** The manuscript from its summary onward is eight US-letter pages with the three figures, in 12-point amsart with 1.25-inch margins.

# Astra research log

## 2026-11-29

- **[PROVED]** Read the brief, the sweep construction, the vertical-shear lower bound and the November 25 strengthening notes. Proposition 2 of *Mixing by turns and shears* gives $2B+15J+3$ as an upper bound. The smooth construction allows arbitrarily small exceptional area at fixed cost. [*A counterexample to Bressan's mixing conjecture*, §4, proof of Theorem 1](../../../proofs/sweeping-parallel-bands.pdf).
- **[HEURISTIC]** Average all translates of a localized probability density and observe them through a positive kernel of width $r$ with $|\nabla K_r|\le C K_r/r$. The proposed bound for the derivative of the averaged $\int p\log p$ is $C\int|Db|$ because the densities sum to one. The initial value should be of order $\log(1/r)$ and the operator estimate should make every observed density bounded if $\varepsilon r^{-4}$ is small. The kernel estimates and a matching logarithmic construction were the remaining checks at this stage.
- **[HEURISTIC]** For vertical shears, track $\max\{\varepsilon,(1+L)|x-x'|,|y-y'|\}$. This divides the shear estimate by $1+L$. A turn of longer side $s$ should then cost $O(s^2(1+\log(1+L)))$ after averaging over points near its edges.

### 07:56 EST

- **[PROVED]** The sweep comparison needs only colors. Ahead of the line the reference coloring is $A_h$. During a wait the only discrepancies are the two exchanged strips. All intervening column operations lie in the gap, and the opening and closing times differ by exactly the desired displacement divided by $B$. Section 2 of [the draft](PROOF.md) gives the induction.
- **[PROVED]** Polar coordinates give the common quarter-period directly. Integrating $\chi(H)\Delta H$ by parts bounds both derivative terms by the same radial integral.
- **[PROVED]** Using continuous radii in the weighted distance estimate bounds the mean positive log increment under each shear by $2V(1+\log(\lambda/(2\varepsilon)))/\lambda$. Here $V$ is its variation and $\lambda=1+L$. The turn bound follows by integrating the logarithm of the distance to each of four edges.
- **[PROVED]** For a unit-mass translated mark and a positive observation kernel, the mean of $p\log p$ over centers and positions changes by at most $C\mathcal A$. The universal operator bound flattens every mark at $r=\varepsilon^{1/5}$. This forces cost $cL$, including for modifications of the original construction. The three affine turns realizing a baker step and the intersection of one horizontal and one vertical dyadic strip give the matching $CL$ bound for smooth flows.
- I checked every intermediate coloring against the waiting-strip formula on grids of cell side $h/8$. The $(B,J)=(8,1),(8,2),(12,2)$ tests checked 46, 396 and 884 scheduling events, respectively. Their grid sides were 64, 512 and 1,152 cells. I used pixel rotations for the actual sweep and assembled coarse stripes at the opening events for the comparison picture.
- **[PROVED]** Counting the listed moves without discarding the last two columns in the exchange count gives $2B+15J+(2B-28)\sum_{j=1}^J B^{-j}$. At width $\ell$, the two exchanges in each of $\ell^{-1}-2$ columns cost $14(1-2\ell)$, the two direct slides cost $2B\ell$, and the square turns cost one. [*Mixing by turns and shears*, §3, proof of Proposition 2](../../../proofs/turns-and-shears.pdf).

### Failed routes

- **[PROVED]** Giving each width its own slides spends $B$ per width, hence $BJ$ overall, by the jump count in §2 of [the draft](PROOF.md).
- **[PROVED]** The unmodified sweep preserves the coarsest column labels, leaving $\cos(2\pi x)$ with a correlation bounded away from zero as $B\to\infty$ and $\eta\to0$. [Draft, §4](PROOF.md).
- **[PROVED]** Converting the binary stripe pattern into a horizontal shift by $1/2$ on alternate stripes fixes $\cos(4\pi x)$ pointwise, since this test has period $1/2$.
- **[PROVED]** A bounded number of rotated sweeps of cost $O(L/\log L)$ still has cost $o(L)$, which the universal lower bound excludes. [Draft, §4](PROOF.md).
- **[PROVED]** Using ordinary coordinate distances in the one-step shear estimate costs a factor $1+L$ per unit variation, as the integral in §5 gives with $\lambda=1$. [Draft, §5](PROOF.md).

### Final checks

- The geometric inequalities for intervening column events and the exact cost sum passed integer-grid checks for $(B,J)=(8,3),(8,4),(12,3),(16,2)$, including four simultaneous waits in the second case. The baker test found equal areas for all $2^{4m}$ pairs of dyadic squares at $m=1,2,3,4$.
- **[PROVED]** The historical single-scalar estimate uses the mean-zero triangular primitive, whose $L^2$ norm is $h/(8\sqrt3)$. Section 1 uses its simpler $L^\infty$ bound $h/8$. The choice $B=4\lceil\sqrt L\rceil$ and $J=\lceil2L/\log B\rceil$ avoids inverting $n\log n$. [November 25 strengthening log, §5, bullet beginning “The centered stripe function”](../../../history/advisor/astra-strengthening/2026-11-25-attempts.md).
- I checked Bressan's original §2, including (2.2)–(2.3), the construction's Theorem 1, Figures 1–3 and Lemmas 3–4, and the lower-bound papers' Theorems 1 and the vertical paper's Proposition 2. For the operator section I checked the distinction between a finite-time estimate and a universal mixer, the baker rectangle formula, and the square Poincaré estimate. [Elgindi and Zlatoš, Definitions 1.1–1.2, Lemma 2.2 and (2.2)](https://mathweb.ucsd.edu/~zlatos/Papers/universal_mixer_6.pdf) and [Esposito, Nitsch and Trombetti, §1, (2)–(4)](https://www.heldermann-verlag.de/jca/jca20/jca1206_b.pdf).
- I typeset the full Markdown draft with Pandoc and pdfLaTeX. Its 12-point US-letter layout with three figures runs to eight pages. All relative links and figure paths resolve from this folder.

## 2026-11-29 · Round 2

- Read Sol’s full 178-line first draft. I am checking its altered pulse spacing, the two-sweep trigonometric test, the baker map, and the accounting of intervals between turns against the stated estimates. I am also checking which published bounds apply to one prescribed endpoint with an $L^1$ spatial gradient cost.
- **[PROVED]** Sol's map factorization, the $3/B$ bound modulo $1/2$ for its pulse mesh, the baker grid overlaps and the marking proof for vertical shears all check out. Specify opposite translations in the two directions of refinement and use an open inscribed square in the smoothing lemma. The two-sweep estimate requires pointwise agreement of maps off the exceptional area. Sol's smoothing gives exactly that agreement.
- **[PROVED]** Put one common shear between successive column labels in $[0,1]$. Its shift is $B$ times the difference of the labels, a multiple of the finest stripe period. Every waiting column accumulates its exact translation by addition. This removes the auxiliary pulse mesh from the color proof.
- **[PROVED]** The distance $\max(\varepsilon,d_x,d_y/(1+L))$ starts exactly at $\varepsilon$ for Sol's disk-distributed pair. Astra's continuous-radius variation estimate then handles one shear at a time and avoids counting intervals between turns.
- Froyland and Padberg-Gehle already define the entropy of a transported local mark observed at a fixed spatial resolution. Their limit identifies the affine stretching of a fixed map. Brué, Colombo and Johansson derive an asymptotic $L^1$ cost bound for repeated periods. The finite-resolution entropy derivative in the proof below is uniform over maps, centers after averaging, and observation scales. [Froyland and Padberg-Gehle, Definitions 2.3–2.4 and Theorem 2.7](https://web.maths.unsw.edu.au/~froyland/froyland_padberg2011.pdf) and [Brué, Colombo and Johansson, Theorem 1.5 and (1.16)](../../../references/brue-colombo-johansson.pdf).

### 08:35 EST · Checks on the revised proof

- **[PROVED]** Differentiating $p_a(t,x)=\int K(z-a)K(x-X_t z)\,dz$ directly verifies the flux sign. The identity $\int p_a\nabla\log p_a\,da=0$ permits subtraction of $b(t,x)$. The endpoint correlation equals $p_a(1,x)-1$ because both positional marginals have mass one. These give $H(0)-H(1)\le C\mathcal A(b)$ uniformly in the chosen radius and $H(0)-H(1)\ge cL-C$ at $r=\varepsilon^{1/5}$. [Revised paper, §5](PROOF2.md).
- Reconstructed the common-shear schedule on exact grids, including each individual square rotation. The waiting-strip comparison agreed at every event on all $64^2$, $512^2$ and $1152^2$ cells for $(B,J)=(8,1),(8,2),(12,2)$. The three schedules had 28, 279 and 615 events.
- Traced cell centers separately through the actual exchanges and through Sol’s factorization for both pulse choices. They agreed on all 16,384 tested centers for $(8,1)$ and on 2,200 sampled centers each for $(8,2),(12,2)$. Sol’s modulo-$1/2$ residual stayed within $3/B$ in every test. The baker map in Sol’s orientation gave exactly equal overlap for all cell pairs at $m=1,2,3,4$ and gave the claimed vertical stripes.
- I checked the cited Jacobian and Poincaré identities, the mixing-scale hypotheses, and the distinction between a fixed-radius transported mark and a metric entropy of iterates. Two additional single-tracer estimates use a spatial gradient exponent $p>1$. [Brué and Nguyen, Theorem 1.1 and Proposition 3.10](https://cvgmt.sns.it/media/doc/paper/3894/SharpflowEstimates.pdf) and [Huysmans and Rimah Said, Theorem 3.2](https://arxiv.org/pdf/2402.11642).
- Typeset the final [PROOF2.md](PROOF2.md) twice. The review takes one page, the literature findings one page, and the 12-point paper eight pages with three figures. All local links resolve and the LaTeX run reports no overfull boxes or unresolved references.

### Failed routes in round 2

- Sol’s $h/2$ rounding error for the pulse displacement relies on his mesh $h/B$. On Astra’s original mesh $h/4$ the corresponding error bound is $Bh/8$.
- A one-time $H^1\to H^{-1}$ estimate cannot be multiplied along successive periods, since its output bound gives the wrong norm for the next input.
- Entropy of a transported mark before spatial averaging is constant under an area-preserving change of variables. The observation kernel is essential. [Froyland and Padberg-Gehle, p. 1614, Theorem 2.5](https://tu-dresden.de/mn/math/wir/ressourcen/dateien/forschung/publikationen/pdf2012/finite_time_entropy.pdf?lang=de).

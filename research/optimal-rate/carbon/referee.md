# Referee report on `research.md` (Gemini 4 Carbon, sharp lower bound)

Independent referee, same rules as in `~/bressan-neon-cp/REFEREE-BRIEF.md`. Line numbers refer to `research.md` as it stood when each entry was written; the snapshot time is given in each entry. Test scripts are in `~/bressan-neon-cp/referee-scripts/`. Verdicts: **Correct**; **Correct after a stated local fix**; **Has a gap**; **False**. Claimed lower bounds for general smooth flows are checked first.

Background results used without a new check:
- Theorem 2.1 of `refs/discrete-model-notes.md` (§2.2), and Corollary 3.1 with the torus-distance fix; checked in `refs/discrete-model-referee.md`.
- The results of `refs/neon-notes.md` that I checked in `~/bressan-neon-cp/referee.md`. In particular, Theorem 2.5 there, the bound in $\log^*$, is correct. Theorems 3.1, 3.3 and 3.5 (including the Case A and Case B estimates you cite), and Corollary 3.4, are also correct.
- `refs/neon-notes.md` is the 13:24 version. Later Neon results (its §5) are in `~/bressan-neon-cp/research.md` and are refereed there.

## Status table

Updated 2026-11-26 14:35 EST, against `research.md` as of 14:27 (464 lines). No claim of a lower bound for general smooth flows has been made yet. Proposition 1.3 is a reduction, and Theorem 1.2 concerns mollified flows only.

| Claim (location in `research.md`) | Verdict | One line |
|---|---|---|
| Proposition 1.1 (lines 28–45) | **Correct** | A divergence-free trigonometric polynomial is a finite sum of shears, and Fejér means do not increase the cost. Elementary; it is the same observation as Proposition 3.2 of the Neon notes in another form. |
| Theorem 1.2 (lines 57–124) | **Correct** | Every constant checked: $\|\widehat{K^{(1)}}\|_\infty\le2\pi$ via $F'(u)=I_2(u)/u$, the local bound $16\|\widehat K\|_\infty$, and $18\sqrt2<26$. It concerns only the flow of the mollified field $b*\phi_R$, on scales $[\varepsilon,R]$. |
| Proposition 1.3 (lines 132–151) | **Correct** | An elementary reduction to the constant $\Lambda^*(\varepsilon)$ of stretching per unit cost. The $L^1$ analogue of Proposition 3.4 of `refs/discrete-model-notes.md`. |
| Lemma 2.1 (lines 173–187) | **Correct** | One-sided covering, overlap $\le2$, weak type $(1,1)$ with constant $2$. |
| **Lemma 2.2** (lines 189–226) | **Correct** | Every case checked. Numerically, the ratio of the left side to the pointwise bound is at most $0.60$ over five vortex profiles. The bound $45c_0(1+\log^+\frac1{c_0})$ does not depend on the radius. New as far as I can tell. |
| Lemma 2.3 (lines 228–251) | **Correct** | $\operatorname{cost}\ge\frac\pi2\lambda^2\int r^2|\Theta'|$ via the $(1,2)$ entry, plus the reduction to Lemma 2.2. |
| Lemma 2.4 (lines 253–267) | **Correct** | One shear, controlled by a one-dimensional maximal function of $|k||DG|$. The constants do not depend on $k$. |
| Theorem 2.4 (lines 275–287) | **Correct** | Lemmas 2.2–2.3 replace Step 3 of Theorem 3.3 of the Neon notes. Each vortex is charged its radius squared plus its cost, and needs no Lipschitz charge. |
| **Theorem 2.5** (lines 289–316) | **Correct** | Telescoping and Jensen give $\frac\kappa{16}L\le48A(1+\log(1+N/A))$. So $N\le L$ steps of parallel circular vortices (any radii) and rational shears cost $\ge c_\kappa L$. New as far as I can tell. |
| Theorem 3.1 (lines 349–397) | **Correct** | Every case of $I_R(\rho)$ checked, with constants $\frac\pi4$, $36\pi$, $44\pi$ and $\frac{4\pi(\rho-R)_+}R$. The extra term $4\pi\int(\rho-R)\,d\sigma$ charges small-radius vortices. |
| Corollary 3.2 (lines 399–406) | **Correct** | Probably close in substance to `mixing-by-moving-vortices` (listed in `refs/earlier-attempts.md`), which I cannot compare in detail. |
| Proposition 3.3 (lines 417–425) | **Correct** | A standard decomposition with affine approximations of the stream function on a grid. |
| Theorem 3.4 (lines 427–454) | **Correct** | The Fourier coefficients of a radial bump do not vanish at $(1,r)$, and pieces of small support have small $L^1$ norm. The heading "Complete Resolution of Suggested Direction #2" overstates it; see Entry 1, item 12. |

## Entries

## Entry 1 — 2026-11-26 14:35 EST (snapshot of `research.md` as of 14:27, 464 lines)

### 1. Proposition 1.1 (lines 28–45): Correct

- *Cost.* Fejér means $F_N\ge0$ with $\int F_N=1$ do not increase $\|D_xb(t)\|_{L^1}$.
- *Finite sum of shears.* $\widehat{b_N}$ is supported in $[-N,N]^2$. Divergence-free means $\widehat{b_N}(mk)\parallel e_k$. Grouping the modes on each line $\mathbb Zk$ gives a finite sum of shears.
- *Flows.* Uniform convergence and Gronwall give the flows. The symmetric difference lies in $X_1(S_{\eta_N})$, which has area $4\eta_N$.
- *Mixing.* $\eta=(\kappa-\kappa')\pi\varepsilon^2$.
- *Remark.* This shows that the class "sums of shears in arbitrarily many directions", charged at the full cost, is as large as the class of general flows. A lower bound for that class is therefore the main goal itself. Elementary; compare Proposition 3.2 of the Neon notes.

### 2. Theorem 1.2 (lines 57–124): Correct

*Step 1.*
- The identity $\|f_A\|_{\mathcal B(\varepsilon,R)}=\log\frac R\varepsilon-\mathcal Q(f_A)$ holds, with $H_{\varepsilon,R}(u)=\int_{\max(u,\varepsilon)}^R\frac{dr}{\pi r^3}$.
- In the time derivative of $\mathcal Q(f_t)$, the transport term $v(x)\cdot\nabla_x(f(x)f(x+h))$ integrates to $0$.
- Integration by parts in $h$ is legitimate: $H$ is continuous, constant on $|h|<\varepsilon$, and zero at $|h|=R$. Also $\operatorname{div}_hv(x+h)=0$.
- This gives (1.1) with the factor $\frac1{2\pi}$. Approximating $f_A$ in $L^2$ is legitimate at fixed $\varepsilon>0$.

*Step 2.*
- **Remainder.** $\|D^2v\|_{L^1}\le\|D_xb\|_{L^1}\|\nabla\phi_R\|_{L^1}$ by Minkowski (the factor $\sqrt2$ is not even needed). $\|\nabla\phi\|_{L^1}\le\frac4\pi\cdot\pi=4$, and $\int_{|h|<R}|h|^{-1}dh=2\pi R$, so $|\mathrm{II}|\le4\sqrt2\pi\|D_xb\|_{L^1}$.
- **Linear term.** $\langle h,Dv\,h\rangle=\partial_1v_1(h_1^2-h_2^2)+(\partial_2v_1+\partial_1v_2)h_1h_2$.
- **Multipliers.** The polar formulas for $\widehat{K^{(1)}}$ and $\widehat{K^{(2)}}$ hold; the odd $\sin2\varphi$ part drops. I verified $F'(u)=I_2(u)/u$ by integrating $\int\cos\varphi\,e^{-iu\cos\varphi}d\varphi=-iu\int\sin^2\varphi\,e^{-iu\cos\varphi}d\varphi$ by parts. With $|F|\le\pi$, this gives $\|\widehat{K^{(1)}}\|_\infty\le2\pi$ and $\|\widehat{K^{(2)}}\|_\infty\le\pi$.
- **Localization.** For $x\in B_R(z)$, $K*f=K*(f\mathbf 1_{B_{2R}(z)})$. Cauchy–Schwarz and Plancherel give $|G*\phi_R|\le16\|\hat K\|_\infty$.
- **Totals.** $|\partial_1b_1|\le|D_xb|/\sqrt2$ (divergence-free), and $|\partial_2b_1+\partial_1b_2|\le\sqrt2|D_xb|$. Total $\frac{36\sqrt2\pi}{2\pi}=18\sqrt2<26$.

*Scope.* The bound concerns the flow $Y_t$ of $b*\phi_R$, not the flow of $b$. As your own §2.4 notes, comparing the two flows is exactly where the argument stops.

*Novelty.* A bound for the Bianchini semi-norm on scales below the scale of mollification, in the spirit of HSSS; new as stated.

### 3. Proposition 1.3 (lines 132–151): Correct

- *Matching.* The matching has mass $\ge\frac14(\frac14-\frac1{32})=\frac7{128}>\frac1{32}$.
- *Splitting.* The time interval splits into $M\le\operatorname{cost}+1$ pieces of cost $\le1$. Linear rescaling of each piece to $[0,1]$ keeps the field smooth, and the push-forwards of $\pi$ keep both marginals $\le\mathrm{Leb}$.
- *Two-sided bound.* The upper bound $\Lambda^*\le L$ is clear. The lower bound $\Lambda^*\ge c_0\log L$ follows from the upper bound of `refs/sweeping-parallel-bands.tex`.
- *Novelty.* Not new in substance; it is the $L^1$ analogue of Proposition 3.4 of `refs/discrete-model-notes.md`.

### 4. Lemma 2.1 (lines 173–187): Correct

- *Measurability.* $M_+\nu$ is measurable by right-continuity in $\delta$.
- *Enlargement.* Enlarging $[r,r+\delta_r]$ to an open interval keeps the strict inequality, because $\mu$ is finite.
- *Greedy selection.* Every interval between $i_p$ and $i_{p+1}$ is contained in $I'_{i_p}\cup I'_{i_{p+1}}$, because these two overlap. And $a'_{i_{p+2}}>b'_{i_p}$ in both branches of the selection. So the selected intervals overlap at most twice.

### 5. Lemma 2.2 (lines 189–226): Correct

*Cost.* $|D_xb_q|_F^2=(\Omega+r\Omega')^2+\Omega^2\ge\frac12(r\Omega')^2$, so $c_q^*\ge\sqrt2\pi\int r^2|\Theta_q'|$.

*Pointwise bound.*
- **Subcase A.** Rotating both points by $-\Theta(r_1)$ gives an error at most $\tilde r_2|\Theta(\tilde r_2)-\Theta(r_1)|$. With $\delta=\tilde r_2-r_1\le r_1$, one has $\mu([r_1,r_1+\delta])\le3\pi r_1\delta$, and $\frac{2}{r_1\delta}\int\rho^2|\Theta'|\le6\pi\,\nu/\mu$.
- **Endpoint case.** When $\tilde r_2=R$, the limit is handled correctly: $\Theta'\equiv0$ near $R$, so $M_+\nu(r_1)\ge\nu([r_1,R])/\mu([r_1,R])$.
- **Subcase B.** $d(u,v)>r_1$ and $\log(1+x)\le x$.
- **Different disks.** $|\hat c_q-\hat c_{q'}-n|\ge R_q+R_{q'}$ for every $n$. This gives $d(u,v)\ge(R_q-r_1)+(R_{q'}-r_1')$, and each term reduces to the case of one point outside the disk.

*Integration.*
- $2\int_{B_R}\int_r^R|\Theta'|=2\pi A_V$.
- Layer cake with Lemma 2.1, split at $\lambda_0$, gives $24\pi A_V+2\pi R^2$. Then $26\pi A_V\le13\sqrt2\,c^*<19c^*$.
- **Joint bound.** $2\log(1+u)+2u\log(1+\frac1u)+\frac u6<u(5+2\log^+\frac1u)$, with $u=12\pi A_V\le6\sqrt2c_0<9c_0$.

*Numerics* (`referee-scripts/carbon_lemma22_test.py`). Five profiles: a sharp half-turn layer, a tiny-amplitude layer, two opposite layers, a steep core, and a disk of radius $0.02$. $M_+\nu$ was computed on a grid, with $2\cdot10^5$ pairs at each of the separations $h\in\{10^{-5},\dots,5\cdot10^{-2}\}$.
- The pointwise inequality held in every case. The largest ratio of $\log^+(d(\Psi u,\Psi v)/d(u,v))$ to $g(u)+g(v)$ was $0.60$, so the test is not vacuous.
- The integrated bound held with ratio $\le0.007$.

*Novelty.* This seems to be the key new estimate. The pair stretching of circular vortices is bounded by $O(c_0\log(1/c_0))$ in total cost alone, with no charge for the radius or the area. This works because a smooth vortex must wind down to zero angular displacement at its edge, and that costs.

### 6. Lemma 2.3 (lines 228–251): Correct

- $D_zb=U\Lambda\,D\tilde b(\tilde w)\,\Lambda^{-1}U^T$, by $SO(2)$-equivariance of $\tilde b$. Its $(1,2)$ entry is $-\lambda^2(\Omega+r\Omega'\sin^2\theta)$.
- $\int_0^{2\pi}|A_0-B_0\cos2\theta|\ge\pi|B_0|$.
- *Interior pairs.* $\log\lambda^2$ times $|E|=\frac{\pi D^2}{4\lambda^2}$ is at most $\frac{\pi D^2}{4e}$. The push-forward by $P^{-1}$ keeps both marginals $\le\mathrm{Leb}$.
- *Crossing pairs.* $6D^2$ from Theorem 3.1 of the Neon notes.

### 7. Lemma 2.4 (lines 253–267): Correct

- $|G(s_1)-G(s_2)|\le|DG|(\gamma)\le\frac{2\delta}{|k|}M\nu(s_1)$, and $\delta\le|k|d(u,v)$. So the ratio is at most $1+2M\nu(k\cdot u)$.
- The weak type bound $\min(1,12c_0/\lambda)$ is conservative.
- The layer-cake arithmetic is correct. Only the first marginal is used.

### 8. Theorem 2.4 (lines 275–287): Correct

- Areas: $|B_R|<\frac12\cdot7R^2$, $|E|<\frac12\cdot9D^2$ and $|\Omega|<\frac12\cdot8D^2$, so $M_C\le m+\widetilde A_V/2$.
- Vortices fix the complement of their disk, so Steps 2, 4 and 5 of Theorem 3.3 of the Neon notes apply. The bounds of Lemmas 2.2–2.3 (over all pairs, crossing and interior) supply Step 3.
- Jensen over the phases is as in Corollary 3.4 of the Neon notes.

### 9. Theorem 2.5 (lines 289–316): Correct

- Each step contributes at most $48a_k(1+\log(1+1/a_k))$: by Lemma 2.2 for vortex families, using $45a(1+\log^+\frac1a)\le48a(1+\log(1+\frac1a))$, and by Lemma 2.4 for shears.
- Telescoping over the $N$ steps is legitimate: push-forwards keep both marginals $\le\mathrm{Leb}$, and steps of zero cost are discarded.
- Jensen gives $\sum a_k\log(1+1/a_k)\le A\log(1+N/A)$.
- *Inversion.* $1+N/x_0\le2ue^{u-1}$ and $\log2+\log u<u$ for $u\ge1$. Also $x\mapsto x(1+\log(1+N/x))$ is increasing.

*Significance.* For compositions of $N$ steps, each a family of parallel smooth circular vortices of arbitrary radii or one shear in any rational direction, charged only by the true cost: $N\le L$ gives the logarithmic bound $A\ge c_\kappa L$, $N\le L^K$ gives $A\ge c_{\kappa,K}L/\log L$, and $N\le e^{L^{1-\alpha}}$ gives $A\ge c_\kappa L^\alpha$.
- For shears alone this is weaker than Cooperman's theorem, which allows any number of switches.
- The new content is the vortices at all radii, with no restriction on the radii.
- Compare `refs/earlier-attempts.md`: the vortex results there need the radii to lie in $K$ fixed dyadic intervals, or a decay condition, but allow any number of switches.
- As far as I can tell the trade-off in $N$ is new.

### 10. Theorem 3.1 and Corollary 3.2 (lines 349–406): Correct

- *Decomposition.* $v=-\int_0^{R_0}R^2\Omega'(R)\,q_{c_0,R}\,dR$ is exact, because $\Omega(R_0)=0$.
- *Case 1.* $q(p)-q(z)=R^{-2}J(p-z)\perp(p-z)$.
- *Case 2a.* Bound $\frac1{R^2}$ on the disk of radius $R/2$.
- *Case 2b.* The radial projection $\hat w(\theta)$ is within $s<r$ of $z$, so it lies in $D_t(c)$, and $d=r(t,\hat w)$ does not depend on $s$. From $|\hat p|\ge R$ one gets $\alpha>s-\frac32d$, then $\eta^2<6sd$, and $\int_{8d}^\infty\sqrt{6d}\,s^{-3/2}ds=\sqrt3$. Together with $16$ this gives $18$, and $36\pi$ after the $\theta$-integral.
- *Case 3a.* $\alpha<-s$ gives $\eta^2<2sd+d^2$. With the weight $\le4$, this gives $16\pi(1+\sqrt3)\approx137.3<44\pi$.
- *Case 3b.* $r>|\hat z|/2$.
- *Constants.* $253/(\sqrt2\pi)<57$, and the $\sigma$-term is as stated.
- *Corollary 3.2.* Both parts follow from (3.1) with the matching of Theorem 1.1, pulled back by $X_1^{-1}$.

*Novelty.* This is the moving-disk inequality of Theorem 3.5 of the Neon notes, with moving circular vortices (which may overlap) added to the $K$-shears. Small-radius vortices still need the extra term. Part (1) of Corollary 3.2 (a cutoff in the radius) and part (2) (decay) look close in substance to `mixing-by-moving-vortices` in `refs/earlier-attempts.md`. That manuscript is not in `refs/`, so I cannot compare in detail.

### 11. Proposition 3.3 (lines 417–425): Correct

- *Poincaré.* Poincaré on squares of side $2\rho$ gives the bounds on $\psi-L_j$ and its gradient. $\psi-L_j$ has mean zero, because the linear part has mean zero on the symmetric square.
- *Coloring.* A proper coloring of the $N$-cycle in each coordinate makes the open squares of each class disjoint.
- *Overlap.* $\sum_j\mathbf 1_{Q_j^*}=4$ almost everywhere.
- *Pointwise bound for the skeleton.* It follows from comparing $L_j$ and $L_{j_0}$ on the overlap of their squares (side $\ge\rho$). An affine function's $L^1$ norm on a square of side $\rho$ controls its supremum on the surrounding square of side $6\rho$.
- *Novelty.* Standard.

### 12. Theorem 3.4 (lines 427–454): Correct, but the interpretation is overstated

*Proof.*
- $\hat\psi(\xi)=\alpha_*^2H(\alpha_*^2|\xi|^2)$ with $H$ entire and $H(0)>0$, so $\alpha_*$ can be chosen with $\hat b(1,r)\neq0$ for all $r$.
- *Pieces.* On $\partial\Omega_{\beta,j}$ one has $v^{(\beta)}=0$, since boundary points lie outside the union of the open sets. So $v^{(\beta)}\mathbf 1_{\Omega_{\beta,j}}$ is Lipschitz, and the chord bound gives $\|\cdot\|_{L^1}\le\rho\|D_xv^{(\beta)}\|_{L^1(\Omega_{\beta,j})}$.
- *Pigeonhole.* A line $\mathbb Zk_m$ contains at most one of the $K+1$ pairwise non-collinear vectors $(1,r)$.

*Interpretation.* The heading "Complete Resolution of Suggested Direction #2" and the phrase "completely settle what is true and what is false" (lines 410–415) go beyond the theorem. It excludes only decompositions in which every localized piece has support of diameter at most $\rho$, with $\rho\to0$ at fixed $K$ and $C_1$. It does not exclude:
- (a) pieces supported in regions of many different sizes, as in a decomposition over all scales;
- (b) a number $K$ of shears that grows slowly as $\rho\to0$, which your heuristic remark at line 456 already suggests.

Please restate the heading as a no-go result for decompositions at one scale.

### 13. Non-[PROVED] sections

§2.3 and §3.3 are numerical. I did not rerun `scripts/verify_vortex_shear_bianchini.c` or `scripts/verify_vortex_cooperman_and_nogo.c`; my test of Lemma 2.2 agrees with them. §2.4 and the remark at line 456 are heuristic.

# Referee report on PR 11: *A double logarithmic lower bound for the cost of mixing*

Checkout refereed: `~/bressan-pr11` at `43bcbbe` (commits `11416b7` and `43bcbbe`). Line numbers refer to `proofs/double-logarithmic-lower-bound.tex`. Result and equation numbers are those of the compiled paper, read from its `.aux` file:

- Theorem 1 and Corollary 2;
- Lemma 3 (Poincaré inequality on the torus) and Lemma 4 (Poincaré inequality on convex sets);
- Proposition 5 (energy on one range of scales) and Lemma 6 (mixing forces a large energy);
- Lemma 7 (bounds for the operator $T$) and Lemma 8 (scale-invariant $L^\infty$ bounds);
- Lemma 9 (rank-two estimate), Proposition 10 (local decomposition) and Lemma 11 (shear estimate);
- equations (1)–(20).

**Sources used.** I used only the paper, the cited papers in the repository (`references/*.pdf`, `history/proofs/explicit-lower-bound.tex`, `history/proofs/qualitative-cost.tex`, `proofs/sweeping-parallel-bands.tex`, `proofs/turns-and-shears.tex`), `~/Dropbox/writing-style.md`, the PR diff of `README.md`, `site/index.html` and `history/README.md`, five web searches and one fetch of an arXiv abstract page (for Léger, for bibliographic metadata, and for prior bounds). I read no working notes, referee reports or other sessions' files. The scripts are in `/tmp/pr11-referee/`.

## Verdict table

| # | Item | Location | Verdict |
|---|---|---|---|
| 1 | Statement of Theorem 1 (quantifiers, mixing, cost, smoothness) | l.39–57 | Correct. The hypothesis $\varepsilon<1/16$ is stronger than the proof needs (remark 1.1) |
| 2 | Step 1: reduction to spatial mean zero | l.176 | Correct |
| 3 | Step 2: choice of $\Lambda$ and $J$; the contradiction; $\log\log(1/\varepsilon)<2.6\cdot10^{10}M$ | l.178–185 | Correct. Every numerical inequality was verified with 50-digit arithmetic |
| 4 | Step 3 (uniform bound $\mathrm{cost}>5\cdot10^{-5}$) and Step 4 (second inequality) | l.187–193 | Correct |
| 5 | Corollary 2 and its proof | l.63–72 | Correct |
| 6 | Lemma 3: $\|v\|_{L^2}\leq\sqrt2\|Dv\|_{L^1}$ on $\mathbb T^2$ | l.104–114 | Correct |
| 7 | Lemma 4: Poincaré inequality on convex sets | l.118–131 | Correct |
| 8 | Energy (1) and the bound $r(u,c)\leq\rho$ | l.137–141 | Correct |
| 9 | Lemma 6: mixing gives $\mathcal E\geq\frac1{260}\log\frac\rho\delta$ (Vitali-type lower bound) | l.158–173 | Correct |
| 10 | Lemma 7(i)–(iii): Fourier symbol, $L^2$ isometry, duality, $\|T\chi\|_\infty\leq6\|\partial_{\bar z}\chi\|_\infty$, weak type with constant 63 | l.198–233 | Correct. The convention was checked numerically |
| 11 | Lemma 8(i)–(ii): $\|g\|_\infty\leq\frac32\gamma^{2/3}\|g\|_1^{1/3}$ and $\|Tg\|_\infty\leq5\|\nabla g\|_\infty^{2/3}\|g\|_1^{1/3}$ | l.237–256 | Correct |
| 12 | Lemma 9: rank-two estimate (i)–(iii) | l.262–299 | Correct. The attribution of (i) is slightly overstated (fix F1) |
| 13 | Proposition 10: local decomposition into a shear, a bounded-gradient part and a remainder | l.301–371 | Correct. All constants and the Step 2 algebra were checked, the algebra symbolically |
| 14 | Lemma 11: shear estimate with constant 11 | l.377–392 | Correct. Tested numerically |
| 15 | Proposition 5, Step 1: choice of the range of scales and (7)–(8) | l.396–407 | Correct |
| 16 | Proposition 5, Step 2: alignment (9), grid (10)–(12), decomposition (13)–(14), gluing (15)–(17) | l.409–466 | Correct |
| 17 | Proposition 5, Step 3: moving-disk energy inequality (18)–(20), with the shear, bounded and gluing terms | l.468–509 | Correct |
| 18 | Proposition 5, Step 4: Jensen and Hölder, giving (3) | l.511–519 | Correct |
| 19 | Introduction against the cited papers | l.32, 45, 59, 74, 77–86 | Accurate, with two precision fixes (F1, F2) and two wording fixes (F3, F4) |
| 20 | Sharpness discussion (Section 1.2) | l.91 | Consistent and labelled heuristic. The cellular-flow cost was checked |
| 21 | Style (`writing-style.md`) and self-containedness | whole paper | Self-contained. Minor style issues only (Section 4 below) |
| 22 | README, `site/index.html`, `history/README.md` and links | PR diff | All statements agree with the paper. Every link resolves. Two wording suggestions |

**Overall.** I found no mathematical error and no gap. Every constant, quantifier and direction of inequality checks out, as does every use of area preservation. Theorem 1 and Corollary 2 follow as stated. The paper compiles without warnings, and the committed PDF matches the source text exactly. My recommendation is to accept after the minor, optional revisions listed below; none of them affects the mathematics.

---

## 1. Theorem 1, the reduction and the corollary

**Statement (l.52–57).** The hypotheses are $b$ smooth on $[0,1]\times\mathbb T^2$, divergence-free, and $X_1(A_1)$ $1/4$-mixed at scale $\varepsilon<1/16$. Both conclusions are what the proof gives: the first is strict, and $M=\max(\mathrm{cost}(b),1)\leq\mathrm{cost}(b)+1$. Smoothness in $(t,z)$ jointly is used for $\sup|\partial_tb|<\infty$ in the choice of $K$ (l.445).

*Remark 1.1 (optional).* The restriction $\varepsilon<1/16$ is never used. Step 2 holds for every $\varepsilon$, since $2\varepsilon>\delta_J$ is automatic when $\varepsilon\geq1/16$. Step 3 needs only $\varepsilon\leq1/4$, for $m_2\geq1/(8\varepsilon)$. Both inequalities are trivial when $\log\log(1/\varepsilon)\leq0$. The theorem therefore holds for $0<\varepsilon<1/4$, as in [explicit, Theorem 1]. Harmless as written.

**Step 1 (l.176).** With $\bar c(t)=\int_0^t\bar v$, the field $\hat b$ has flow $X_t-\bar c(t)$, mean zero and the same cost. Mixing is invariant under translation. Correct.

**Step 2 (l.178–185).** I checked each step.

- $J\geq(2\cdot10^{16})^6\Lambda^{12}$ gives the last term of (3) $\leq M/20$.
- $1+\log(1+\sqrt J)\leq2+\frac12\log J$ holds because $(e-1)\sqrt J\geq1$.
- $\frac12\log J\geq3\log(2\cdot10^{16})+6\log\Lambda=112.60+6\log\Lambda$.
- $s\mapsto(2+s)e^{-s}$ is decreasing, so the third term is at most $10^{-4560092089}M$ for $M=1$, and it is smaller for larger $M$.
- The left side of (3) is therefore $<2+(8\cdot10^6+0.1)M<8.01\cdot10^6M$.
- Lemma 6 applies because $2\varepsilon\leq\delta_J\leq\delta_j<\rho_j\leq1/2000$. It gives $\frac{2.1\cdot10^9}{260}M=8.0769\cdot10^6M$. This is the contradiction.
- $\delta_J=(2000\Lambda\lceil16000\Lambda\rceil^J)^{-1}$, and $4000\Lambda\lceil16000\Lambda\rceil^J\leq(16001\Lambda)^{J+1}$ since $\Lambda>1$.
- $\log J\leq\log2+6\log(2\cdot10^{16})+12\log\Lambda=225.90+12\log\Lambda$.
- $\log\log(1/\varepsilon)<\log2+\log J+\log(9.6805+\log\Lambda)$, which is $2.52\cdot10^{10}+248.1$ at $M=1$.
- Hence $\log\log(1/\varepsilon)<2.6\cdot10^{10}M$ for all $M\geq1$ (script `constants.py`).

**Step 3 (l.187–191).** I checked each step.

- $\int d(\hat X_1(z),z)\,dz\leq\int_0^1\|\hat b\|_{L^1}\leq\int_0^1\|\hat b\|_{L^2}\leq\sqrt2\mathrm{cost}$, by area preservation, $|\mathbb T^2|=1$ and Lemma 3.
- The $m_1m_2$ disks are disjoint subsets of $A_1$: their $y$-ranges lie in $(0,2m_2\varepsilon)\subset(0,1/2)$, and their total area is $\geq\pi/32$.
- $|A_1\setminus\hat X_1(A_1)|=|\{z\in A_1:\hat X_1(z)\notin A_1\}|$ by area preservation.
- The strip within $\pi/512$ of $\partial A_1$ has area $\pi/256$.
- Markov's inequality gives $\mathrm{cost}\geq\pi^2/(2^{17}\sqrt2)=5.32\cdot10^{-5}$.

**Step 4 (l.193).** Correct. When $\mathrm{cost}<1$, $10^{-15}\cdot2.6\cdot10^{10}=2.6\cdot10^{-5}<3\cdot10^{-5}$.

**Corollary 2 (l.63–72).** The rescaled field $\tau b(s\tau,\cdot)$ has flow $X_{s\tau}$ and cost $\int_0^\tau\|D_xb\|_{L^1}\leq C\tau$. The case $\varepsilon\geq1/16$ is trivial. The first inequality of Theorem 1 then gives the double exponential. Correct.

The comparison after it (l.74) is also correct.

- [cdl, Theorem 6.2] gives $\int_0^1\|D_xb\|_{L^p}\geq C(\kappa,\kappa',p)|\log\varepsilon|$, hence a single exponential.
- Combining [bands, Corollary 2] with [explicit, Lemma 4] gives the opposite bound $\exp(-c\,C\tau\log(C\tau))$. Lemma 4 there gives a time change with $\|D_x\tilde b(t)\|_{L^1}\leq2(\mathrm{cost}+1)$, so $C\tau\approx2C_0L/\log L$, which inverts to $L\approx c\,C\tau\log(C\tau)$.

## 2. Lemmas and propositions

**Lemma 3 (l.104–114).** Correct.

- The horizontal-then-vertical path gives $|f(x)-f(y)|\leq f_1(x_2)+f_2(y_1)$.
- The product of the two averaged bounds integrates to $(a_1+a_2)^2$, where $a_k=\|\partial_kf\|_{L^1}$.
- $a_1+a_2\leq\sqrt2\|\nabla f\|_{L^1}$.
- Minkowski's inequality finishes the proof.
- Numerical test: the worst ratio was $0.11$ over 40 random fields, some of them shear-like.

**Lemma 4 (l.118–131).** Correct. The Jacobians give $\int_0^{1/2}(1-s)^{-2}\,ds=\int_{1/2}^1s^{-2}\,ds=1$, and the sup bound follows from connectedness and convexity.

**Energy (1) and $r\leq\rho$ (l.137–141).** Correct. If $r(u,c)>\rho$, then for $r'\in(\rho,\min(r,1/4)]$ the disk $B_{r'}(X(u))\subset\Phi(B_\rho(c))$ has area $\pi r'^2>\pi\rho^2$. This needs $\rho\leq1/8$, which is assumed.

**Lemma 6 (l.158–173).** Correct, and the constants are exact.

- First display: Fubini, the mixing inequality applied to each $B_\varepsilon(y)$, and $(\delta-\varepsilon)^2\geq\delta^2/4$.
- Second part: for $u\in G$, $B_\delta(X(u))\subset\Omega$ and $X(u)\in A$. The maximal disjoint family is finite, with at most $1/(\pi\delta^2)$ members. Maximality gives covering by the doubled disks.
- This gives $\frac1{64}|G|\leq|\Omega\setminus A|\leq\pi\rho^2-|G|$, hence $|B_\rho(c)\setminus G|\geq\frac1{65}\pi\rho^2$.
- The admissible centers $c$ have area $1/2-2\rho\geq1/4$, so $\mathcal E\geq\frac1{4\cdot65}\log\frac\rho\delta$.
- Area preservation is used for both $X$ (in $|X(G)|=|G|$) and $\Phi$ (in $|\Omega|=\pi\rho^2$), in the right directions.

**Lemma 7 (l.198–233).** Correct.

- (i): the boundary term in the divergence theorem is $-\frac1{2\pi r}\int_{|w|=r}\chi\,dS\to-\chi(0)$. The symbols are $\dz\mapsto\pi i(\xi_1-i\xi_2)$ and $\partial_{\bar z}\mapsto\pi i(\xi_1+i\xi_2)$, so $T$ has symbol $\xi/\bar\xi$.
- The identity $Tg=\overline{B\bar g}$ is right. I checked numerically that the multiplier $\xi/\bar\xi$ agrees with $-\frac1\pi\int g(\zeta)(\bar z-\bar\zeta)^{-2}\,d\zeta$ away from the support (`beurling_fft.py`).
- (ii): the symbol is even, so Parseval gives the duality. The constants are $\frac1\pi\int_{B_3}|y|^{-1}\,dy=6$, and $\leq1$ for $|z|\geq2$.
- (iii): Calderón–Zygmund decomposition with $t|S_j|<\int_{S_j}|g|\leq4t|S_j|$ and $\|Tg_1\|_2^2\leq4t\|g\|_1$, so the good part contributes $16\|g\|_1/t$.
- $|S_j^*|=2\pi|S_j|$.
- The kernel identity $(\bar z_0-\bar\zeta_0)^{-2}-\bar z_0^{-2}=\bar\zeta_0(2\bar z_0-\bar\zeta_0)/((\bar z_0-\bar\zeta_0)^2\bar z_0^2)$ was checked symbolically. It gives $\leq10r_j|z_0|^{-3}$ and $\int_{\mathbb C\setminus S_j^*}|Tb_j|\leq10\|b_j\|_1$.
- Fatou's lemma, then $16+2\pi+40=62.28<63$.
- Minor remark: $T$ is also the adjoint and the inverse of the Beurling–Ahlfors transform. Calling it the "conjugate" is correct as defined at l.198.

**Lemma 8 (l.237–256).** Correct.

- (i): $|g|\geq a/2$ on $B_{a/(2\gamma)}(z_0)$ gives $a\leq(8/\pi)^{1/3}B=1.366B$.
- (ii): the boundary term is $\frac1{2\pi}\int e^{2i\theta}g(z+se^{i\theta})\,d\theta\to0$.
- The three regions contribute $2a$, $3a\log^+(B/a)$ and $a/\pi$.
- $(2+\frac1\pi)\cdot1.37+\frac3e=4.28<5$.
- The scale invariance claimed at l.235 holds.
- FFT tests on a Gaussian, thin rectangles, a sector and a $\cos2\theta$ annulus gave ratios $\leq0.05$ to the stated bound.

**Lemma 9 (l.262–299).** Correct.

- The derivative bounds hold: $|\partial^k\mathcal K|\leq\frac2\pi,\frac4\pi,\frac{16}\pi$ at distance $\geq1/2$. With $\|g_0\|_1\leq\frac32(m+\nu)$ this gives $\frac3\pi,\frac6\pi,\frac{24}\pi\leq1,2,8$.
- The weak-type integral is $\pi\nu+63\nu\log(1+m/\nu)$. The constant 68 is generous: $1+\pi+63\log2=47.8$ suffices.
- Final count: $9+2\cdot68=145$ and $2\cdot63\leq145$.
- **F1 (attribution, l.277).** The text says (i) and (ii) "are given by its proof". The proof of [explicit, Proposition 2] (`explicit-lower-bound.tex` l.203) gives only $|\phi|\leq m+\nu$ and the identity (ii). It does not give the bounds on $\partial_j\phi$ and $\partial_j\partial_k\phi$. Suggest: "(ii) and the bound on $|\phi|$ in (i) are given by its proof, which we repeat; we add the bounds on the derivatives of $\phi$."

**Proposition 10 (l.301–371).** Correct.

- The scale invariance claimed at l.320 checks out term by term.
- **Step 1.** The frame with zero diagonal exists by the intermediate value theorem. $\lambda_1,\lambda_2$ are the singular values of $U$, with $\lambda_1\geq2^{-1/2}$.
- **Step 2.** The formulas for $\partial_{\bar z}\psi$, $\dz\psi$, $2\tilde E_1$ and $2\tilde E_2$ were verified symbolically for all four sign choices $(\iota_1,\iota_2)$ (`algebra.py`). So was the identity $|\tilde E_1|^2+|\tilde E_2|^2=\frac12(E_{21}^2+E_{22}^2+\kappa^2(E_{11}^2+E_{12}^2))$.
- Rescaled data: $m'\leq m/r^2$ and $\nu'\leq\nu/r^2$, and $x(1+\log^+(a/x))$ is nondecreasing in $x$ and $a$. This gives (4)–(5). $T$ commutes with dilations.
- **Step 3.** I reproduced the cutoff $\eta_0$ numerically: it equals 1 up to $0.401>2/5$ and vanishes from $0.4744<1/9{40}$, with $|\eta_0'|\leq40$ and $|\eta_0''|\leq1600$.
- The constants are $2560/\pi=814.9<815$, $40960/\pi=13038<13040$, $\frac32\cdot42=63$ and $\frac32\cdot1768=2652$, so (6) holds.
- The representation $V_2=\bar V_2+\operatorname{Re}W_1+\operatorname{Re}W_2+\operatorname{Re}u$ on $B_{3r/8}$ is right, as is the formula for $h$ (checked symbolically).
- **Step 4.** $\operatorname{div}v_{\rm bd}=0$ by construction. $a\cdot15800/r^3=1975/r^2<2000/r^2$ and $\sqrt{3\cdot900^2+2000^2}=2536<2600$. The shear bound is $m+(r/4)^2\cdot2000/r^2=126m$.
- The identity $-\operatorname{Re}\partial_2u=\partial_1\operatorname{Im}u-2\operatorname{Im}h$ was checked symbolically. The Fubini area is $2(a^2-t^2)$, and $3\cdot\frac32r+2a=4.75r<5r$.
- (iii): $5\cdot73=365$. For the sup bound, $E$ is the 1-Lipschitz half-space projection of $Dv$, $|\nabla(\chi_r\tilde E_2)|\leq3A_0/r+L_0$, and Lemma 8 gives $(\frac52+\frac32)\cdot5r=20r$.

**Lemma 11 (l.377–392).** Correct.

- The case split ($|s|\leq a$ versus $|s|>a$) rests on $|s|\leq r\leq|s|+a$, $a\leq2r$ and $\tau^2\leq r^2-s^2$.
- $\int_{\mathbb R}\omega(s,a)\,ds=4+4\sqrt3=10.93$, checked symbolically.
- Numerical test (`lemma10.py`): $O$ a disk, a square, or an annulus with the inner closest point. Shear lines at 7 angles and 8 offsets, including near-tangent ones, with widths $0.003$ and $0.03$. The worst ratio of the two sides was $0.063$.

**Proposition 5, Step 1 (l.394–407).** Correct.

- $\eta$: $\int\eta=\frac{12}{7\pi}(\frac\pi4+\frac\pi3)=1$, $\eta(0)=0.546\geq\frac12$, $|\nabla\eta|=1.09\leq2$.
- $\beta$: $|\beta_0'|\leq36$, $|\beta'|\leq6$, $|\beta''|\leq36$, and $\sum_k\beta(s-k)=1$, all reproduced numerically.
- The chain $\mathcal M_0\leq\dots\leq\mathcal M_J\leq M$ gives the pigeonhole step.
- (7): $160\Lambda/\lceil16000\Lambda\rceil\in[1/101,1/100]$ for $\Lambda>1$.
- (8) follows from the Section 2 fact with $s=2\sigma_{j+1}$.

**Proposition 5, Step 2 (l.409–466).** Correct.

- (9): the inequality $|A-\max(\langle A,U_1\rangle,0)U_1|^2\leq2|A|(|A|-\langle A,U_1\rangle)$ holds, $\eta_\sigma\geq1/(2\sigma^2)$ on $\bar B_{80\rho}$, and Cauchy–Schwarz gives $\mathcal M_{j+1}-\mathcal M_j$ exactly.
- (10): $2\sqrt2\cdot6400=18102<2\cdot10^4$.
- Overlap counts: $\pi(81.414)^2/4=5206<5300$ and $\pi(82.414)^2/4=5335<5400$.
- (12) uses $B_{\sigma_{j+1}}(z)\subset B_{81\rho}(y_\ell)$.
- Applying Proposition 10 with $r=40\rho$: $3/40+2<2.1$ and $800\cdot2.1^{2/3}=1312<1400$, giving (13)–(14).
- The stream functions exist: a mean-zero divergence-free field on $\mathbb T^2$ has one, and $Q_\ell$ is convex.
- (15) is Lemma 4 on $B_{3\rho}$, of diameter $6\rho$. The partition: $|\nabla\theta_\ell|\leq3\sqrt2/\rho$ and $|D^2\theta_\ell|\leq18/\rho^2$.
- (16) holds since $\sum_\ell\nabla^\perp\theta_\ell=0$. (17): $1+5\cdot12=61$ and $61\cdot14600=890600$.

**Proposition 5, Step 3 (l.468–509).** Correct.

- $\mathcal E(0)=2\int_0^1s\log\frac1{1-s}\,ds=\frac32$ (numerical).
- The Lipschitz property in $t$ follows from the infimum representation.
- (19): the cases $r<\delta$ and $r=\delta$ give $\varphi'=0$. For $r>\delta$, the touching argument works: $0<r\leq\rho<1/4$, so the torus distance is smooth at the pair. The sign of $\varphi'=(p-z)\cdot(b-w_k(p))/r^2$ was checked on a translating disk.
- Uniqueness of the closest point on $Z_t(c)$ follows from differentiability of the distance function.
- The change of variables $z=X_t(u)$ uses area preservation of $X_t$. The $c$-average uses $|\{c:z\in\Omega_t(c)\}|=\pi\rho^2$, which needs $Y_t$ bijective.
- First term of (20): $\|b(t)-b(s_k)\|_{L^1}\leq\sup|\partial_tb|/K\leq\delta/4$.
- Decomposition of $w_k(z)-w_k(p)$: valid because $\sum_\ell(\theta_\ell(z)-\theta_\ell(p))b_1(s_k,p)=0$. The localization to $B_{4\rho}(y_\ell)$ and $Q_\ell\supset B_{5\rho}$ is right.
- Shear term: Lemma 11 applies to $O=\Omega_t(c)\cap B_{5\rho}(y_\ell)$. For $z\in B_{3\rho}$ the distance to $\mathbb R^2\setminus O$ is $\min(\varrho,5\rho-|z-y_\ell|)=\varrho$, $p$ is a closest point, and $W=Q_\ell\supset\bar B_\rho(z)$.
- Bounded term: $\frac{2600}{1600}\cdot4=6.5$.
- Gluing term: on the support of $\theta_\ell$, $|Dh_\ell|\leq(5/\rho+108/\rho)\sup|v^{\rm err}_\ell|$, and outside it $Dh_\ell=0$. Then $16\pi\cdot118\cdot1400=8.30\cdot10^6<8.5\cdot10^6$.
- Total: $11\cdot126+6.5=1392.5<1393$.

**Proposition 5, Step 4 (l.511–519).** Correct.

- $\frac1{50}+1393\cdot5300=7.38\cdot10^6<8\cdot10^6$.
- $\Theta''=-1/(x(x+1)^2)$ and $A_m\Theta(A_\nu/A_m)=A_\nu(1+\log(1+A_m/A_\nu))$, checked symbolically. Monotonicity is used as stated.
- $890600\cdot2\cdot10^4=1.78\cdot10^{10}$.
- Hölder constant: $8.5\cdot10^6\cdot10201\cdot5400^{2/3}\cdot(2\cdot10^4)^{1/3}=7.24\cdot10^{14}<10^{15}$.
- $\frac74\leq2$.

## 3. Introduction and sharpness discussion against the cited papers

The following checked out.

- **Bressan (2003), Conjecture 1** (`bressan-2003.pdf`): the constant depends on $\kappa$ and on the compressibility constant $\kappa'$. Correct. Bressan's $A$ is closed, $0\leq x_2\leq1/2$; this changes nothing.
- **[bands, Corollary 2]** (`sweeping-parallel-bands.tex` l.69): absolute $C$, cost $\leq CL/\log L$, $\sup_K\bigl||K\cap X_1(A_1)|/|K|-1/2\bigr|\to0$. This matches l.45, including "sufficiently small depending on $\kappa$".
- **[turns, Theorem 1]**: $\rho+\sigma\geq\kappa L/(32(6+\log(1+32L)))-1$ for compositions of turns and vertical shears. Matches.
- **[cdl, Theorem 6.2]**: $\int_0^1\|D_xb\|_{L^p}\geq C(\kappa,\kappa',p)|\log\varepsilon|$ for $p>1$. The proof uses the Lipschitz estimate (Proposition 3.4), based on $\log(|X(x)-X(y)|/r+1)$ and maximal functions. Matches.
- **[leger]**: HSSS (p. 3–4) describe Léger's method as following "the square of a logarithmic $L^2$-Sobolev norm of an arbitrary passive scalar". The arXiv abstract (1604.00907) concerns the $p>1$ results. Matches. I could not confirm the journal reference (M3AS 28(5), 829–849) with my searches.
- **[hsss, Corollary 1.2]**: inequality (4) with $Y=h^1$ for divergence-free flows. Section 6 ("Failure of a singular integral estimate") shows that (47) fails for a regularized shear $b$ jumping across $\{x_1=0\}$. Matches.
- **[shears, Theorem 1]**: $|\log\operatorname{mix}(b)|\leq C\|D_xb\|_{L^1}$ for shears. The energy is $\int_L|\log\operatorname{dist}(\Phi(t,x),\partial\Phi(t,L))|\,dx$ and its derivative is bounded by $C\|D_xb(t)\|_{L^1}$. Cooperman calls it an energy. This matches l.77 and the description of Lemma 11 at l.392.
- **[bcj]**: (1.16) and Remark 1.6 give the bound $\exp(-C(d,\rho_{\rm in})t\int_0^1\int|\nabla b|)$ for $t\geq T(b,\rho_{\rm in})$, for 1-periodic $W^{1,p}$ fields with $p>1$, and also for the geometric mixing scale. Matches l.45. The paper's "constant" depends on the fixed initial datum, which is harmless.
- **[qualitative]**: a compactness argument without a rate, for nearly incompressible flows. Matches.
- **[explicit]**:
  - Theorem 1 gives $10^{-12}(\log^*)^{1/48}$ for $0<\varepsilon<1/4$, and its $\log^*$ is equivalent to the definition at l.45.
  - Lemma 3 is identical to Lemma 3 here.
  - Lemma 4 (time change with $\|D_x\tilde b(t)\|\leq2(\mathrm{cost}+1)$) matches l.74.
  - Lemma 6 gives the same constants as Lemma 7 here.
  - Lemma 7 has the factor $580\gamma^{-3/2}$ with $|\det U|\geq\gamma$, matching "$|\det U|^{-3/2}$" at l.301.
  - Section 6.2 is the alignment argument, and the "commutator method of DiPerna–Lions" matches.
  - The partition of unity with $|\nabla_x\tilde\zeta_\ell|\leq2/\sigma$ and "replace $\sigma$ by a scale smaller than $\sigma^{\sigma^{-4}}$" (its Section 1.2) match l.86.

Two precision fixes and two wording fixes:

- **F1** (l.277): see Lemma 9 in Section 2 above.
- **F2** (l.86): "a bounded function, of size $\gamma^{-5/2}\sigma^{-2}$ times the cost on a disk of radius comparable to the scale $\sigma$". In [explicit] (l.496) the bound is $80M\gamma^{-5/2}\sigma^{-2}$, where $M=2(\mathrm{cost}+1)$ bounds $\|D_xb(t,\cdot)\|_{L^1(\mathbb T^2)}$ at every time (Lemma 4 there). It is the global gradient norm at one time, not the cost on a disk. Suggest "times a bound on the $L^1$ norm of the gradient at each time".
- **F3** (abstract l.32, and the site): "follows the distance from each particle to the boundary of a disk moved by a smooth approximation of the flow". The energy (1) uses the distance to the *complement* of the moved disk, truncated at $\delta$. When $\Phi\neq X$ a particle may lie outside its disk, and the integrand is then maximal, not small. Replace "boundary" by "complement" (or "to the outside of"). Line 77 is accurate as written, because there the disks move by the flow itself.
- **F4** (l.81): "The rate of change of $r_t$ is then at most the speed $|b-w|$ at the particle, divided by $\delta$, plus the difference of $w$ …". The bound (19) is for the rate of change of $\log(\rho/\max(\delta,r_t))$. Its second term is the component of $w(z)-w(p)$ along $p-z$, divided by $r_t^2$. Suggest: "The rate of change of $\log(\rho/\max(\delta,r_t))$ is then at most $|b-w|/\delta$ at the particle, plus the component along $p-z$ of the difference of $w$ between the particle $z$ and the closest point $p$ outside its disk, divided by $r_t^2$."

Further points on the introduction and sharpness section:

- Line 86, "applies the rank-two estimate … only to the component of the nonnegative function along the smaller singular value of $U$": a singular value is a number, not a direction. Suggest "only to the product $\lambda_2f$ of the smaller singular value of $U$ and the nonnegative function".
- **Sharpness (l.91).** I checked the cellular flow. With $\psi=\frac{\rho^2}{16\pi^2J}\sin\frac{2\pi x_1}\rho\sin\frac{2\pi x_2}\rho$, $|D\nabla^\perp\psi|=\frac{\sqrt2}{4J}(c_1^2c_2^2+s_1^2s_2^2)^{1/2}\leq\frac{\sqrt2}{4J}<\frac1J$, and the speed is of order $\rho/(8\pi J)$.
- The heuristic is coherent. Its gradient oscillates at scale $\rho$, below the coarse smoothing scale $\sigma=160\rho$, so it enters $E$ rather than the bounded part of Proposition 10. It is labelled heuristic.
- Statements checked: the first inequality is positive only when $\log\log(1/\varepsilon)>2.6\cdot10^{10}$; $J$ of order $\Lambda^{12}$; $\Lambda=e^{2.1\cdot10^9M}$; each range shrinks by $\lceil16000\Lambda\rceil$.
- **Prior work.** Two web searches ("Bressan mixing conjecture lower bound log log …" and "cost of mixing double logarithmic …") found no earlier bound of order $\log\log(1/\varepsilon)$, or any bound between $(\log^*)^{c}$ and $\log L$, for the $L^1$ cost.

## 4. Style (`~/Dropbox/writing-style.md`) and self-containedness

**Self-contained: yes.** Every lemma used is proved in the paper; Lemmas 3 and 9 are repeated from [explicit] with credit. Beyond that, the paper uses only classical facts: Plancherel's theorem, Rademacher's theorem, stream functions on $\mathbb T^2$ and on convex sets, and the Poincaré lemma.

**No commentary on how the work was developed** appears outside the "Use of artificial intelligence" subsection (l.94). That subsection is required by §3.6 and ends with the required sentence.

There are no `\le`, `\ge` or `\[`, no "any", no "put", no sentence starting with a symbol, and no semicolon in a display. The abstract has 130 words. The compile is clean (no undefined references, no overfull boxes).

Minor issues:

1. **One letter, one meaning (§8).**
   - $c$ is a constant at l.45, 74 and 91, but the center of a disk at l.77 and in Sections 3 and 6. It is also the center $c_j$ of a square at l.224 and the translation $\bar c(t)$ at l.176. Section 1 uses both meanings, and §8 reserves $c$ and $C$ for constants.
   - $\rho$ is the radius and $\varrho_t$ the distance function in the same step (Section 6, l.472 on). The same object is called $r_t(u,c)$ at l.77, $r(u,c)$ at (1) and $\varrho_t(z,c)$ in Section 6.
   - $A_0=\sup|Dv|$ (l.306) reads as a member of a family with $A_1$, the lower half of the torus. $A$ is also $X(A_1)$ (l.163), a matrix variable (l.370, l.417), and the totals $A_m$, $A_\nu$ (l.511).
   - $B=\gamma^{2/3}I^{1/3}$ and the disks $B_{a/(2\gamma)}(z_0)$ appear in the same proof (Lemma 8, l.246).
   - $\kappa$ is the mixing parameter (l.43) and also $\iota_1\lambda_2/\lambda_1$ (l.329).
   - In the proof of Proposition 10, $u$ means both $\bar{\mathcal K}*h$ and the densities $u_1,u_2$ (l.341–349). The paper also uses $u$ for particles.
   - $\zeta$ is the integration variable in Sections 4–5 and the cutoff $\zeta,\zeta_0$ in Proposition 10 Step 3.
   - $I$ is an interval (l.385) and also $I_k$ (l.445), both in Section 6.
   - In the proof of Lemma 9, $g_0$ and $g=f-\phi$ are unrelated (l.284).
   - $C$ denotes the gradient bound in Corollary 2 and an unspecified constant in "$\Lambda=e^{CM}$" (l.156).
2. **Unexplained inherited term.** "Rank-two estimate" (l.86, 88, 260) is never explained here: nothing in the paper says what has rank two. One clause would fix this, for example "for a gradient close to a nonnegative function times a fixed matrix of rank two". The coined name "energy of moving disks" (l.88, 135) is fine, but per §9 it should be set in bold at its definition (l.137).
3. **Numbering (§3).** Results use one sequential counter (Theorem 1, …, Lemma 11) rather than numbering by section. The earlier papers in the repository do the same, so this may be a deliberate project convention.
4. **No page-1 figure (§3, §11)** in an 18-page paper. This is the author's call.
5. **Section titles (§3).** "Moving disks and the proof of Theorem 1" (l.133) and "Proof of Proposition 5" (l.373) name results by number. Suggest naming the operation, for example "Approximating the flow on one range of scales" for Section 6.
6. **Two formulas separated only by a comma (§9):** l.267 ("$|\phi|\leq m+\nu$, $|\partial_j\phi|\leq2(m+\nu)$ and …") and l.394 ("$\int\eta=1$, $\eta\geq1/2$ on $\bar B_{1/2$, $\eta\leq1$, …").
7. **Credit inside a proof (§6).** "Following [explicit, Section 6.2], we show that (9)" (l.413) is credit for a method inside the proof of Proposition 5. It could move to the section opening (l.375).
8. **Undefined notation.** $D^2\theta_\ell$ (l.458, 507) is not defined, though its meaning (Frobenius norm of the Hessian) is clear from Section 2.
9. **References (§12).**
   - `references/` has no local copies of Léger (2018), Calderón–Zygmund (1952) or DiPerna–Lions (1989).
   - The source of [qualitative] has no author line (its `pdfauthor` is "Bressan Mixing Project"), while the bibliography lists Bou-Rabee and Cooperman. Worth confirming.
   - My searches did not confirm the journal metadata for Cooperman (2023) or Léger (2018). The site gives the DOI 10.1137/22M1513861 for Cooperman, which is consistent.

## 5. README, `site/index.html`, `history/README.md` and links

**Agreement with the paper.** The README paragraph and table row agree with Theorem 1 and Corollary 2 ($\tau\leftrightarrow T$): $\varepsilon<1/16$, $\log\log(1/\varepsilon)/(2.6\cdot10^{10})-1$, $10^{-15}\log\log(1/\varepsilon)$ and $\varepsilon\geq\exp(-\exp(2.6\cdot10^{10}(CT+1)))$. So do the site's infobox row, lead paragraph, bounds table, Section 6 theorem box, corollary sentence, Section 7 sentence and reference [19]. The `history/README.md` entry states [explicit, Theorem 1] correctly ($\varepsilon<1/4$, $10^{-7}(\log^*)^{1/48}-1$), and its $A$ is defined at its l.3.

**Links: all resolve.** I checked mechanically:

- every relative link in `README.md` and `history/README.md`, including the moved paper (`history/proofs/explicit-lower-bound.pdf` from both) and `../proofs/double-logarithmic-lower-bound.pdf`;
- every in-page anchor of `site/index.html`, including `#ref-19`;
- every `github.com/…/blob/main/<path>` in the site and in the paper's `\url`s, against the checkout.

No file outside `research/` still links to `proofs/explicit-lower-bound.*`; `research/` was checked by file name only, without reading the notes. The GitHub `blob/main` links to `history/proofs/explicit-lower-bound.pdf` (paper bibliography, site [8]) work only after the PR is merged.

**Suggestions.**

- (a) The site's sentence "follows, for each particle, the logarithm of its distance to the boundary of the image of a disk that contained it at time 0" has the imprecision of F3: say "complement".
- (b) The site's last sentence of that paragraph says that ranges of exponential ratio suffice. It does not say that the number of ranges is also exponential in the cost ($J\sim\Lambda^{12}$), which is where the double logarithm comes from. Adding "and exponentially many such ranges" would make the mechanism complete.
- (c) Optional: "chosen so that the gradient of the velocity changes little across it" would be more precise as "so that the $L^1$ norm of the smoothed gradient changes little across it".

## Appendix: scripts in `/tmp/pr11-referee/`

- `constants.py`: 50-digit check of every numerical inequality in Step 2 of the proof of Theorem 1 (for $M=1,2,10,1000$), Step 3, $\mathcal E(0)$, and the constants of Lemmas 7, 8, 9 and 11, Proposition 10 and Section 6.
- `algebra.py` (sympy): Proposition 10 Step 2 for all $(\iota_1,\iota_2)$; the formula for $h$; the identity for $\partial_2u$; the kernel difference in Lemma 7; $\int\omega=4+4\sqrt3$; $\Theta''$ and Jensen's identity.
- `beurling_fft.py`: the $T$ convention against the kernel formula; Lemma 8(ii) ratios $\leq0.05$; Lemma 7(ii) ratios $\leq0.10$.
- `lemma10.py`: Lemma 11 on disks, squares and annuli, with worst ratio $0.063$.
- `misc.py`, plus an inline recheck of $\eta_0$: Lemma 3 (worst ratio $0.11$), $\beta$ and $\beta_0$, and the cutoff $\eta_0$ of Proposition 10.
- `build/`: compilation of the source (no warnings; text identical to the committed PDF).

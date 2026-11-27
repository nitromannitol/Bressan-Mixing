# Second referee report on Section 8 of `research.md` (Theorem 8.4: $\operatorname{cost}\ge c\log\log\frac1\varepsilon$)

**Date:** 2026-11-26, 21:10 EST.

**Snapshot.** I read §8 of `research.md` from the 20:35 version (2825 lines, §8 at lines 2402–2813). At 21:02 the file grew to 3013 lines with a new §9 (lines 2814 onward, outside my scope). §8 occupies the same lines in both versions. The only change I found inside §8 is line 2714, discussed under Theorem 8.4. All line numbers below are valid for both versions.

**Independence.** I reached a verdict on every step before opening `referee.md`. The comparison is in Part D. No disagreement had to be resolved.

**Scripts.** All in `referee-scripts/second-sec8/`. Each runs in seconds, except `t5`, which takes about 4 minutes.

---

## Part A. Verdict table

| # | Item (lines of `research.md`) | Verdict | Reason in one line |
|---|---|---|---|
| 1 | **Lemma 8.1** (2427–2459) | **Correct** | Elementary interpolation. Inner, middle and outer splitting of the principal-value integral. Constants $1.37$ and $4.28<5$ checked. |
| 2 | **Lemma 8.2** (2465–2570) | **Correct after a local fix** (justification only; constants unchanged) | The sentence at line 2564 justifies the $L^1$ bound by an $L^\infty$ estimate. The $L^1$ bound $2a\|h\|_{L^1}$ is true by Fubini (fix in B2.4). Everything else checked line by line, including the $\gamma$-free use of Proposition rank2 on $s_2f$. |
| 3 | Bump functions $\varphi$ and $\theta$ (2578–2580) | **Correct** | $\int\lvert\nabla\beta_0\rvert\le32$, $\lvert\nabla\varphi\rvert<20$, $\varphi=\frac{16}{9\pi}$ on $B_{1/2}$, $\lvert\theta'\rvert\le6$, $\lvert\theta''\rvert\le36$, $\sum_k\theta(\cdot-k)=1$. |
| 4 | **Proposition 8.3** (2582–2692) | **Correct** (one unneeded claim at line 2653) | Line 2653 asserts a *unique* closest boundary point, which is unjustified and not needed: any closest point gives the inequality. The decoupled energy inequality, the gluing, all four error terms, and the Jensen and Hölder steps are right. |
| 5 | **Theorem 8.4** (2698–2751) | **Correct** | The Vitali lower bound uses only that $\widetilde X_1$ is an area-preserving bijection. The choice of $R_b$ and $J$, the contradiction and the double logarithm are right. The cosmetic slip at line 2714 of the 20:35 version is fixed in the 21:02 version. |
| 6 | **Theorem 8.5** (2755–2788) | **Correct** | Integer rescaling, inverse flow, and two-disk disjointness. All scale relations and constants checked. |
| 7 | `refs/explicit-lower-bound.tex`, Proposition rank2 (statement 76–84, proof 190–208) | **Correct** | Rechecked. Lemma 8.2 uses its proof, not only its statement: the identity $f-\phi=\operatorname{Re}T(\chi E_2)-\operatorname{Re}E_1$ on $B_1$. |
| 8 | `refs/explicit-lower-bound.tex`, Lemma beurling(i) (151–160) | **Correct** | Its complex conjugate $\overline{\mathcal K}*\partial_{\bar z}w=w$ is used in Lemma 8.2, Step 3. |
| 9 | `refs/explicit-lower-bound.tex`: alignment bound (349–362), Lemma poincare (116–126), cost floor (292–296) | **Correct** | Used in Proposition 8.3, Step 2, and in Theorems 8.4 and 8.5. |
| 10 | `research.md` Theorem 3.5, Case A slice estimate (679–690) | **Correct** | It is a *static* estimate. It holds for any open $D$, and for a shear that is only defined on the balls $B_{r(z)}(z)$, as Proposition 8.3 needs. |
| 11 | `research.md` Proposition 7.7(1c) (statement 2178, proof 2211) | **Correct** | Integer rescaling preserves the cost and scales the lifted flow. |
| 12 | `refs/construct-notes.md` Theorem 8.2; `refs/carbon-notes.md` §§12–14; `research.md` Lemma 6.1, Proposition 7.1, Theorem 7.3 | **Not used by any proof in §8** | They are cited only as motivation (lines 2404, 2418–2421) or in the heuristic §8.6 (Theorem 7.3(3) at line 2808). No step of Lemmas 8.1–8.2, Proposition 8.3 or Theorems 8.4–8.5 depends on them. |

**Overall.** I find no gap. **Theorem 8.4 is correct:** every smooth divergence-free flow on $\mathbb T^2$ that $\frac14$-mixes $A_1$ at scale $\varepsilon<\frac1{16}$ has $\operatorname{cost}(b)\ge\frac{\log\log(1/\varepsilon)}{2.6\cdot10^{10}}-1$, that is, $M(\varepsilon)\gtrsim\log L$. Theorem 8.5 is also correct. This agrees with the first referee (Part D).

### Answers to the four points of the brief

**(a) Where scale invariance is claimed.**
- Lemma 8.1 is genuinely scale invariant. Both sides of (8.2) are invariant under $g\mapsto g(\lambda\cdot)$ and $g\mapsto cg$.
- Lemma 8.2 is dimensionally consistent at every step. Its constants do not depend on $r$, and they do not depend on $\det U$ or $s_2$.
- In Proposition 8.3, (8.11) contains no $\rho$. Each error term is a product of a quantity at tile scale $\rho$ and an area of order $\rho^2$:
  - the bounded-gradient part contributes $\frac{m_i}{r^2}\cdot4\rho^2$;
  - the gluing terms contribute $\frac1\rho\|v_i^{\rm err}\|_\infty\cdot16\pi\rho^2$, with $\|v_i^{\rm err}\|_\infty\lesssim\frac{\rho}{\sigma'^2}\widetilde m_i^{2/3}\nu_i^{1/3}$.
- The only scale ratios left are $\rho/\sigma'\le101R_b$ and $r/\delta=40R_b$. The claim at line 2420 ("only $(\rho/\sigma')^2\sim R_b^2$") is accurate.

**(b) Passage to the auxiliary flow $\widetilde X_t$ and the estimate (8.11).**
- The differential inequality (lines 2653–2663) is right. Points move by $b$, the boundary moves by $v_*^{(N)}$, and $r_s\le d(X_s(u),\widetilde X_s(y_0))$ with equality at $s=t$.
- The change of variables uses that $X_t$ preserves area. The average over $\hat c$ uses that $\widetilde X_t$ preserves area.
- The bounds on Pieces I–III are geometry-free, so freezing $v_*$ at $s_k$ while the domains $D_t(\hat c)$ keep moving causes no difficulty.
- I also tested the inequality along 4500 numerical trajectories (script `t5`): no violation.

**(c) The choice of $J$, $R_b$ and the scales.**
- $N_{g,j}$ are integers, so the grids are exact on $\mathbb T^2$.
- $\sigma_{j+1}/\delta_j=160R_b/\lceil16000R_b\rceil\in[\frac1{101},\frac1{100}]$, the kernels $K_j$ nest, and $\mathcal M_j$ is monotone.
- With $R_b=e^{2.1\cdot10^9M}$ and $J=\lceil(2\cdot10^{16})^6R_b^{12}\rceil$, the two $J$-dependent terms of (8.11) are $\le\frac M4$ each. The first holds with equality possible, which is how the text states it.
- Then $\frac{\log R_b}{260}=8.077\cdot10^6M>8.01\cdot10^6M\ge\mathcal E(1)$.

**(d) Does the contradiction force $\log\log\frac1\varepsilon\lesssim\operatorname{cost}$?** Yes.
- The contradiction shows $2\varepsilon>\delta_J=\big(2000R_b\lceil16000R_b\rceil^J\big)^{-1}$.
- Hence $\log\frac1\varepsilon<2J\log(16001R_b)$.
- Then $\log\log\frac1\varepsilon<\log2+\log J+\log\log(16001R_b)<250+12\log R_b+\log M<2.6\cdot10^{10}M$, with $M=\max(\operatorname{cost},1)$.
- The dependence is $\log J\approx12\log R_b\approx2.5\cdot10^{10}M$, so the bound is linear in the cost. This is exactly $\log\log(1/\varepsilon)\lesssim\operatorname{cost}+1$, and with the cost floor $5\cdot10^{-5}$ it gives (8.19).

### Is a $\log\log(1/\varepsilon)$ lower bound known in the literature?

As far as I can find, **no.**
- The only explicit rate I know for the $L^1$ cost of general flows is $(\log^*\frac1\varepsilon)^{1/48}$ in `refs/explicit-lower-bound.tex` (dated 2026-11-26). I could not find it online.
- Searches for explicit lower bounds on the $L^1$ (or $W^{1,1}$, BV) cost of mixing found only:
  - the open conjecture and the stronger-norm results: Hadžić–Seeger–Smart–Street, the $h^1$ bound ([arXiv:1612.03431](https://arxiv.org/pdf/1612.03431)); Crippa–De Lellis and the $W^{1,p}$, $p>1$, bounds;
  - Crippa's 2026 lecture notes ([arXiv:2511.03360](https://arxiv.org/html/2511.03360v2)). In §6 they say that "the endpoint case $p=1$ is not covered, and therefore not BV either". In their later sections, which I saw only through a summary, the exponential lower bound on the mixing scale for BV velocity fields is listed as open. The notes give no $L^1$-cost rate;
  - Q.-H. Nguyen's quantitative estimates for BV fields ([arXiv:1805.01182](https://arxiv.org/abs/1805.01182), CPAM 2021). Their main estimate contains an arbitrary $\kappa$, and the threshold $\delta_0$ depends on the BV data non-explicitly, so it gives no explicit rate.
- Theorem 8.4 therefore appears to be new.
- A consequence worth recording: a velocity field with $\|D_xu(t)\|_{L^1}\le C$ on $[0,T]$ mixes $A_1$ at time $T$ only at scales $\varepsilon\ge\exp(-\exp(2.6\cdot10^{10}(CT+1)))$. This is a double-exponential lower bound on the geometric mixing scale for $W^{1,1}$ velocities. It is weaker than the conjectured exponential bound, and I have not seen it in the literature.

---

## Part B. Details

### B1. Lemma 8.1 (lines 2427–2459): Correct

*Part 1 (8.1).* Let $A=|g(z_0)|$. On $B_{A/(2L)}(z_0)$ one has $|g|\ge A/2$, so $I\ge\frac{\pi A^3}{8L^2}$ and $A\le(8/\pi)^{1/3}B=1.3656\,B$. This works for vector-valued Lipschitz $g$ with the Euclidean or Frobenius norm.

*Part 2 (8.2).*
- **Principal-value formula.** On $\Omega_\epsilon$, $\partial_{\bar\zeta}(\bar z-\bar\zeta)^{-1}=(\bar z-\bar\zeta)^{-2}$. The outward normal is $-e^{i\theta}$ and $\bar z-\bar\zeta=-\epsilon e^{-i\theta}$, so the boundary term is $\frac1{2\pi}\int e^{2i\theta}g(z+\epsilon e^{i\theta})\,d\theta\to0$. There is no local (delta) term, consistent with the symbol $(\xi_1+i\xi_2)/(\xi_1-i\xi_2)$ having zero angular mean.
- **Inner disk.** The kernel has zero mean on annuli, and for complex $g$, $|g(\zeta)-g(z)|\le\|\nabla g\|_\infty|\zeta-z|$ by Cauchy–Schwarz on directional derivatives. This gives $\le2Lr_0=2A$.
- **Middle annulus.** $\le2A\log\frac{r_1}{r_0}$, with $\frac{r_1}{r_0}=\max(1,\sqrt{IL^2/A^3})=\max(1,(B/A)^{3/2})$.
- **Outer region.** $\le\frac{A}{\pi I}\cdot I=\frac A\pi$.
- **Total.** $(2+\frac1\pi)\cdot1.37B+\frac3eB=4.280B<5B$, using $t\log^+\frac1t\le e^{-1}$.

Numerical check (script `t2`). Over needles up to 1:128, smoothed sectors (where $T$ has a logarithmic singularity at the vertex), a square, a comb, random bumps and a complex-valued sector:
- $\max\|g\|_\infty/B=0.756\ (\le1.5)$;
- $\max\|Tg\|_\infty/B=0.322\ (\le5)$;
- $|Tg|$ stays below $0.24$ times the intermediate bound $(2+\frac1\pi)A+3A\log^+\frac BA$.

### B2. Lemma 8.2 (lines 2465–2570): Correct after a local fix to one justification

**B2.1. Step 1 (2484–2492).**
- $q(\theta)=a\cos2\theta+\frac{b+c}2\sin2\theta$ and $q(\theta+\frac\pi2)=-q(\theta)$, so a frame with zero diagonal exists.
- Conjugating by the quarter turn maps $(B,C)\mapsto(-C,-B)$; I recomputed it.
- $D_xV=O^TDv\,O$, which gives (8.5).

**B2.2. Step 2 (2494–2523).**
- **Cauchy–Riemann identities.** I recomputed $\partial_1\psi$ and $i\partial_2\psi$ for $\psi=\sigma_2V_2-i\kappa V_1$, with $\kappa=\sigma_1s_2/s_1$, $|\kappa|\le1$. The $s_2f$ terms add in $\partial_{\bar z}\psi$ and cancel in $\partial_z\psi$, because $\kappa\sigma_1s_1=s_2$.
- **Error norms.** $|2\widetilde E_1|^2+|2\widetilde E_2|^2=2(E_{21}^2+E_{22}^2+\kappa^2(E_{11}^2+E_{12}^2))$, so $|\widetilde E_1|^2+|\widetilde E_2|^2\le\frac12|E|^2$.
- **Smoothness of $\widetilde E_2$.** $\widetilde E_2=\Lambda(D_xV)$ for a fixed linear map $\Lambda$ with $|\Lambda(A)|\le2^{-1/2}|A|$; the $f$-terms cancel. So $\widetilde E_2$ is smooth even though $f=\langle Dv,U\rangle_+$ is only Lipschitz, and $|\nabla\widetilde E_2|\le2^{-1/2}(|\partial_1Dv|^2+|\partial_2Dv|^2)^{1/2}\le L_0$.
- **Use of Proposition rank2.** It applies to $\hat\psi(\xi)=r^{-1}\psi(r\xi)$, with nonnegative function $s_2f(r\cdot)$, and $\partial_{\bar\xi}\hat\psi$ is smooth as its proof requires.
- **The identity in (8.7).** The reference's proof (line 195) gives $\chi(f+E_1)=T(\chi E_2)+\Phi$ on $\mathbb C$. I rederived this: apply $\mathcal K*\partial_z$ to $\chi g$ with $g=\partial_{\bar z}\psi$, using $\partial_zg=\partial_{\bar z}\widetilde E_2$. Taking real parts on $\{\chi=1\}$ gives $s_2f-\phi_2=\operatorname{Re}T(\chi_r\widetilde E_2)-\operatorname{Re}\widetilde E_1$.
- **Rescaling.** $T$ has a 0-homogeneous symbol. The monotonicity of $x\mapsto x(1+\log^+\frac ax)$ in $x$ and in $a$ gives $145\nu(1+\log^+\frac m\nu)$.
- **(8.6).** The density has $L^1$ norm $\le\frac32\int_{B_2}(s_2f+|\widetilde E_1|+|\widetilde E_2|)(r\cdot)\le\frac32\cdot\frac{2m}{r^2}$, since $f\le|Dv|$ and $|E|\le|Dv|$. At distance $\ge\frac12$, $|\mathcal K|,|\nabla\mathcal K|,|\nabla^2\mathcal K|\le\frac2\pi,\frac4\pi,\frac{16}\pi$. This gives $1.91m/r^2$, $3.82m/r^3$ and $15.3m/r^4$, within the stated $2,4,16$.

This step is what removes $\gamma$. The reference conjugates $U$ to a normal form with $\|P\|\le2\gamma^{-1/2}$ (Lemma rank2vector). Here Proposition rank2 is applied only to $s_2f$, which needs no conjugation. The part $s_1f$ goes into the shear $V_1^{\rm sh}$, and the case $s_2=0$ is included. I checked that no constant degenerates as $s_2\to0$.

**B2.3. Step 3 (2525–2546).**
- **Cutoff.** $\eta_0=1$ on $(-\infty,\frac25]$ and $0$ on $[\frac{19}{40},\infty)$, with $|\eta_0'|\le40$ and $|\eta_0''|\le1600$. The Hessian eigenvalues of $\zeta_0$ are $\eta_0''$ and $\eta_0'/|x|\le100$.
- **Reconstruction.** $w=\zeta(V_2-\bar V_2)$ is real and in $C_c^\infty$, and $\partial_{\bar z}w=(\partial_{\bar z}\zeta)(V_2-\bar V_2)+\frac{\sigma_2}2\zeta\phi_2+h$. So on $B_{r/4}$, $V_2=\bar V_2+\operatorname{Re}W^{(1)}+\operatorname{Re}W^{(2)}+\operatorname{Re}u$.
- **Poincaré constant.** I rederived the convex $L^1$ Poincaré constant $4R$ (the two substitutions each contribute 1).
- **Kernel bounds.** $|x-w|\ge r/8$ for $W^{(1)}$, and $\int_{B_{3r/4}}|\overline{\mathcal K}|=\frac32r$ for $W^{(2)}$.
- **Constants.** $814.9+63<900$ and $13038+2652<15800$.

**B2.4. Step 4 (2548–2570).**
- **Divergence and the bounded part.** $\operatorname{div}v_{\rm bd}=0$ by construction, and $|\partial_2V_1^{\rm bd}|\le\frac r8\cdot\frac{15800m}{r^3}=1975\frac m{r^2}$. Also $\sqrt{3\cdot900^2+2000^2}=2536<2600$.
- **Shear part.** $\int_Q|Dv_{\rm sh}|\le m+\frac{r^2}{16}\cdot\frac{2000m}{r^2}=126m$.
- **(8.9).** From $\partial_{\bar z}u=h$ one gets $\partial_2u=i\partial_1u-2ih$, so $-\operatorname{Re}\partial_2u=\partial_1\operatorname{Im}u-2\operatorname{Im}h$. Integrating from $s$ to $x_1$ and averaging over $s$ gives (8.9).

**Local fix (line 2564).** The text derives $\|v_{\rm err}\|_{L^1(Q)}\le3\|u\|_{L^1(Q)}+2a\|h\|_{L^1(Q)}$ from "$\frac1a\int_{-a}^a|x_1-s|\,ds\le2a$". That bound controls the double-integral term in $L^\infty$, not in $L^1$. The $L^1$ bound is nevertheless true with the same constant, by Fubini:
$$
\int_{-a}^a\Big|\frac1a\int_{-a}^a\!\int_s^{x_1}\operatorname{Im}h(t,x_2)\,dt\,ds\Big|\,dx_1
\le\int_{-a}^a|h(t,x_2)|\,\frac{|\{(s,x_1)\in[-a,a]^2:\ t\text{ between }s\text{ and }x_1\}|}{a}\,dt
=\int_{-a}^a|h(t,x_2)|\,\frac{2(a^2-t^2)}{a}\,dt\le2a\int_{-a}^a|h(t,x_2)|\,dt .
$$
Replacing the sentence by this computation is the whole fix. The bounds (8.4) and (8.4b) then follow as written:
- Young's inequality with radius $\frac34r$ gives $3\cdot\frac32r+\frac r4<5r$.
- Pointwise, $|h|\le\frac12(|s_2f-\phi_2|+|E|)$, and $5\cdot73=365$.
- On $B_{r/2}$, $|h|\le\frac12|T(\chi_r\widetilde E_2)|+|\chi_rE|$.
- For $\chi_r\widetilde E_2$: $\|\cdot\|_1\le\nu$ and $\|\nabla(\cdot)\|_\infty\le\frac{3A_0}r+L_0$.
- For $\chi_rE$: $\operatorname{Lip}\le\frac{3A_0}r+2L_0$. The text calls $A\mapsto A-\langle A,U\rangle_+U$ 2-Lipschitz; it is in fact 1-Lipschitz, being the metric projection onto a half-space. The weaker constant does no harm.

Numerical check (script `t4`). I implemented the whole decomposition on a grid with $r=1$, $h=\frac1{80}$, for five fields:
- a steep shear layer with $s_2=0$;
- a rotation with a steep layer, $U$ a rotation;
- a strain with an oblique layer, $U$ a strain;
- random Gaussians with random $U$;
- a shear with $|\det U|\approx10^{-6}$.

Results:
- **Identities.** The Cauchy–Riemann identities hold to $10^{-16}$. The identity in (8.7), the reconstruction of $V_2$ on $Q$, and formula (8.9) hold to discretization accuracy: relative residuals $10^{-4}$ to $10^{-2}$.
- **Bounds.** (8.3), Claim 1, (8.4), (8.4b) and (8.6) all hold, with large slack.

### B3. Bump functions (lines 2578–2580): Correct

- **$\beta_0$.** It is radial, nonincreasing, and constant on $B_{1/8}$, so $\beta_0(0)\le64/\pi$ and $\int|\nabla\beta_0|=2\pi\int_0^{1/4}\beta_0\le32$.
- **$\varphi$.** $\varphi=\frac{16}{9\pi}\mathbf 1_{B_{3/4}}*\beta_0$ is $C_c^\infty(B_1)$, has integral 1, equals $\frac{16}{9\pi}=0.566$ on $B_{1/2}$, and has $|\nabla\varphi|\le18.1$.
- **$\theta$.** $\theta=\mathbf 1_{[-1/2,1/2]}*w_1*w_1*w_2$ is supported in $(-\frac34,\frac34)$, sums to 1 over integer translates, and has $|\theta'|\le6$ and $|\theta''|\le36$.
- **$\chi_i$.** $|\nabla\chi_i|\le\frac{6\sqrt2}{2\rho}<\frac5\rho$ and $|D^2\chi_i|_F\le\frac{18}{\rho^2}$.

### B4. Proposition 8.3 (lines 2582–2692): Correct

**B4.1. Step 1 (2594–2598).**
- $\operatorname{supp}K_k\subset B_{2\sigma_k}$, because the ratio $\lceil16000R_b\rceil^{-1}<\frac12$.
- $\mathcal M_k\le\mathcal M_{k+1}$, because $K_k=\varphi_{\sigma_k}*K_{k+1}$ and $\varphi_{\sigma_k}$ is a probability density. So some $j<J$ has $\mathcal M_{j+1}-\mathcal M_j\le M/J$.
- $\sigma'\in[\frac\delta{101},\frac\delta{100}]$, checked for several $R_b$, including non-integer $16000R_b$.
- (8.12) holds, because $\int|y|K_{j+1}\le2\sigma'$.

**B4.2. Step 2 (2600–2643).**
- **Alignment bound.** The pointwise inequality $|A-\langle A,U\rangle_+U|^2\le2|A|(|A|-\langle A,U\rangle)$ and Cauchy–Schwarz give $\iint|E_{t,y}(z)|\varphi_\sigma(y-z)\le\sqrt{2\mathcal M_{j+1}(\mathcal M_{j+1}-\mathcal M_j)}$. Here I used $\int_z\langle F(z),U(y)\rangle\varphi_\sigma(y-z)=|\bar F(y)|$.
- **From the weight to $\nu$.** $\varphi_\sigma\ge\frac1{2\sigma^2}$ on $B_{\sigma/2}=B_{2r}$.
- **Grid offsets.** The offset average equals $\frac1{4\rho^2}\int\nu$, giving $12800\sqrt2<2\cdot10^4$.
- **Multiplicities.** $5206<5300$ and $5335<5400$.
- **(8.14).** It follows from $\|\varphi\|_\infty<1$, $|\nabla\varphi|<20$ and $\sigma'<\rho$. The constant $36.86<37$, and $5\cdot37\le200$.
- **The case $\bar F(t,y_i)=0$.** Then $U=0$ and $\nu_i=m_i$. The Poincaré inequality on $Q_i$ (diameter $0.354r$) and Lemma 8.1(1) applied to $\chi_rF$ give all four bounds, with constants far smaller.
- **Gluing.** $\sum_i\nabla^\perp\chi_i=0$ gives (8.16) and $b'-v_*=\sum\chi_iv_i^{\rm err}-\sum(\nabla^\perp\chi_i)q_i$.
- **(8.15).** It holds with $q_i$ of mean zero on $B_{3\rho}$; $q_i$ has a zero there, and the diameter is $6\rho$.
- **Constant in (8.17).** $1+5\cdot12=61$.
- **Smoothness.** $v_*(s_k,\cdot)$ is $C^\infty$, because $W^{(1)}$ and $W^{(2)}$ are Cauchy transforms of $C_c^\infty$ densities.

Script `t6` checks the alignment inequality, the bound $\nu\le2\sigma^2\int|E|\varphi_\sigma$ and the offset identity on a random divergence-free field with a sharp layer.

**B4.3. Step 3 (2645–2676), the decoupled energy.** This is point (b) of the brief.
- **Lipschitz in time.** $r_t(u,\hat c)=\inf_{y_0\notin B_\rho(\hat c)}d(X_t(u),\widetilde X_t(y_0))$ is Lipschitz in $t$, since $\widetilde X_t$ is a homeomorphism and both fields are bounded. So $\mathcal E$ is Lipschitz and $\mathcal E(1)-\mathcal E(0)=\int_0^1\mathcal E'$, by dominated convergence.
- **The derivative.** At a.e. $(t,u)$ with $r>\delta$, take *any* closest point $p\in\partial D_t(\hat c)$ and $y_0=\widetilde X_t^{-1}(p)$. Then $r_s\le d_s$ with equality at $s=t$, so $r'_t=d'_t$ and
$$-\frac{r'}r=\frac{(p-z)\cdot(b(t,z)-v_*(s_k,p))}{r^2}\le\frac{|b(t,z)-v_*(s_k,z)|}\delta+\frac{|(v_*(z)-v_*(p))\cdot(p-z)|}{r^2}.$$
- **The point $r=\delta$.** At points of differentiability with $r_t=\delta$, the derivative of $\phi_\delta(r_t)$ is $0$, because $\phi_\delta$ has a kink there.
- **Remark on line 2653.** The claim that $z$ "has a unique closest boundary point" is not justified as stated, and it is not needed: the inequality holds for any closest point. For measurability in $(z,\hat c)$ one may note that the closest point is unique wherever the 1-Lipschitz function $\operatorname{dist}(\cdot,D^c)$ is differentiable, which holds a.e. Delete or reword the claim.
- **Change of variables.** The bracket is $\ge0$ and vanishes unless $z\in D_t(\hat c)$. So $\mathbf 1_{u\in B_\rho(\hat c)}$ can be replaced by $\mathbf 1_{z\in D_t(\hat c)}$, which is an upper bound. Then $z=X_t(u)$ uses that $X_t$ preserves area, and $\frac1{\pi\rho^2}\int\mathbf 1_{D_t(\hat c)}(z)\,d\hat c=1$ uses that $\widetilde X_t$ preserves area. All inequalities point the right way.
- **Freezing in time.** The first term is $\le\frac1{\delta N}\|\partial_tb\|_\infty+\frac1\delta\|b(s_k)-b'(s_k)\|_1+\frac1\delta\|b'(s_k)-v_*(s_k)\|_1$. The choice of $s_k$ with $\overline H(s_k)\le N\int_{I_k}\overline H$ gives $\mathcal E(1)\le\frac32+\frac14+\int_0^1\overline H$. Also $\mathcal E(0)=2\int_0^1x\log\frac1{1-x}\,dx=\frac32$.
- **Piece I, shear part.**
  - For $z\in\operatorname{supp}\chi_i\subset B_{2.13\rho}(y_i)$ and $r\le\rho$, the normal segment and $p$ lie in $B_{3.2\rho}(y_i)\subset Q_i$. There $v_i^{\rm sh}$ is a function of $(z-y_i)\cdot n_i$, so $v^{\rm sh}(p)=v^{\rm sh}(z+\alpha n_i)$.
  - Cooperman's slice bound (lines 679–690) uses only $B_{r}(z)\subset D$ and the 1-Lipschitz property of $r$. I rederived its kernel: $\int K(s,d)\,ds=4+4\sqrt3<11$.
  - It gives $11\int_{D_t(\hat c)\cap Q_i}|Dv_i^{\rm sh}|$, which after averaging in $\hat c$ is $\le11\cdot126m_i$.
- **Piece I, bounded part.** $\int\chi_i\cdot\frac{2600m_i}{1600\rho^2}=6.5m_i$.
- **Pieces II and III.** $\sum_i(\chi_i(z)-\chi_i(p))\,b'(p)=0$ gives Piece II $=-\sum_i(\chi_i(z)-\chi_i(p))v_i^{\rm err}(p)$. Then $|DB_i|\le(\frac{18}{\rho^2}6\rho+\frac5\rho)\|v_i^{\rm err}\|_\infty$. Only $z\in B_{4\rho}(y_i)$ contribute, which gives the stated $16\pi\cdot120\cdot8000\frac{\rho^2}{\sigma'^2}\sum\widetilde m_i^{2/3}\nu_i^{1/3}$.

Numerical check (script `t5`).
- Setup: a disk of radius $\rho=0.1$ with $\delta=0.004$. Points move by a time-dependent field $b$. The boundary (30000 points) moves by a different field $v_*$, frozen on 40 time intervals and perturbed by a vortex.
- For every trajectory I integrated the right-hand side above, with $p$ a nearest boundary point.
- Over 3000 trajectories with perturbation $0.15$ and 1500 trajectories with perturbation $1.5$, $\phi_\delta(r_1)-\phi_\delta(r_0)\le\int_0^1\text{bracket}$ held in every case. The maximal excess was $0$.

**B4.4. Step 4 (2678–2692).**
- **Main terms.** $\frac1{50}+1393\cdot5300=7{,}382{,}900.02<8\cdot10^6$.
- **Term 1b.**
  - $\widetilde\Phi(u)=u(1+\log(1+\frac1u))$ is concave and $\ge u(1+\log^+\frac1u)$.
  - Jensen with weights $m_i/A_m$ applies, and $\nu_i\le m_i$.
  - $x(1+\log(1+A/x))$ is increasing in $x$ and in $A$.
  - $A_m/A_\nu\le0.265\sqrt J\le\sqrt J$.
  - Constant: $890600\cdot2\cdot10^4=1.78\cdot10^{10}<2\cdot10^{10}$.
- **Hölder with exponents $(\frac32,3)$.** $4.113\cdot10^{15}<4.12\cdot10^{15}$.

Script `t1` checks every constant.

**Quantifiers.**
- The band $j$, the grid offset $\xi_0$, $N$ and the times $s_k$ are chosen in that order. Each depends only on $b$ and on the previous choices.
- Lemma 8.2 is applied for each fixed $(s_k,i)$, with its frame depending only on $U_i(s_k)$.
- $\widetilde X$ depends on everything chosen. This is harmless, because the lower bound in Theorem 8.4 holds for every area-preserving $\widetilde X_1$.

### B5. Theorem 8.4 (lines 2698–2751): Correct

- **Reduction to mean zero.** Subtracting $\int b(t,\cdot)$ translates $X_1(A_1)$ rigidly, and mixing is translation invariant.
- **Parameters.**
  - $J\ge(2\cdot10^{16})^6R_b^{12}$ gives $5\cdot10^{15}R_b^2J^{-1/6}\le\frac14$, possibly with equality.
  - $\log J\ge225.2+12\log R_b$, and the second term is smaller than $\frac14$ by a factor of order $e^{-100}$.
  - In the 20:35 version, line 2714 wrote $1+\frac12\log J$ in place of $1+\log(1+\sqrt J)$, a difference of at most $J^{-1/2}$. The 21:02 version reads "$1+\log(1+\sqrt J)<2+\frac12\log J$, with $e^{x/2}/(2+x/2)$ increasing", which is correct.
- **Coarse-scale mixing (item 1).** The disks $B_\varepsilon(y)$ with $y\in B_{\delta-\varepsilon}(x)$ cover each point of $B_\delta(x)$ with total weight $\le\pi\varepsilon^2$. Together with $|B_\varepsilon(y)\setminus E|\ge\frac14\pi\varepsilon^2$ and $\delta\ge2\varepsilon$, this gives $|B_\delta(x)\setminus E|\ge\frac1{16}|B_\delta|$.
- **Vitali step (item 2).**
  - For $\hat c\in\mathbb T\times[\rho,\frac12-\rho]$, $B_\rho(\hat c)\subset A_1$.
  - $X_1(G_{\hat c})\subset D_1(\hat c)\cap E$ has area $|G_{\hat c}|$, because $X_1$ preserves area.
  - $|D_1(\hat c)|=\pi\rho^2$, because $\widetilde X_1$ preserves area.
  - A maximal disjoint family of $\delta$-disks centred in $X_1(G_{\hat c})$ is finite, lies in $D_1(\hat c)$, and its doubles cover $X_1(G_{\hat c})$.
  - Hence $\frac{65}{64}|G_{\hat c}|\le\pi\rho^2$. Since $\phi_\delta\ge0$ (because $r_1\le\rho$), $\mathcal E(1)\ge\frac{1/2-2\rho}{65}\log R_b\ge\frac{\log R_b}{260}$.
  - The step uses nothing about $\widetilde X$ beyond area preservation and bijectivity. So the decoupling costs nothing on the lower-bound side.
- **Contradiction and double logarithm.** As in Part A(d). Checked numerically for $M\in\{1,2,10,100,10^6\}$ (script `t1`): $\log\log/M\to2.520\cdot10^{10}$.
- **(8.19).** The cost floor $\pi^2/(2^{17}\sqrt2)=5.32\cdot10^{-5}$ of the reference (lines 292–296) holds for every flow that $\frac14$-mixes at a scale $<\frac14$. Both cases follow.

### B6. Theorem 8.5 (lines 2755–2788): Correct

- **Far set.** $|B_{\rm far}|\le\frac{2\sqrt2}{L_0}=0.177\alpha<\frac\alpha4$, by Lemma poincare and the measure-preserving shift $u\mapsto u+h$.
- **Integer rescaling.** It keeps the cost and gives $\widehat X^{(M)}_1(\hat u)=M_{\rm int}^{-1}\widehat X_1(M_{\rm int}\hat u)$. The map $u\mapsto M_{\rm int}u$ preserves measure, so $|\Omega'|\ge\frac34\alpha$.
- **Distances.** On $\Omega'$ the lifted difference lies in $(R|h'|,\frac14)$, so it equals the torus distance.
- **Scales.**
  - $N_{g,0}=\lceil2/(R|h'|)\rceil\ge4000$, so $4\rho_0\le R|h'|$ and $\rho_0>R|h'|/8$.
  - $\log\log(8R_b\lceil16000R_b\rceil^J)<\frac{3.6\cdot10^8}\alpha+260+\log\frac1\alpha<\frac{4\cdot10^8}\alpha\le\log\log R$. Hence $\delta_j\ge\delta_J>|h'|$.
- **Two-disk disjointness.**
  - $d(\hat c_1,\hat c_2)>2\rho$, so $D_1(\hat c_1)\cap D_1(\hat c_2)=\emptyset$, because $\widetilde X_1$ is a bijection.
  - If both distances exceeded $|h'|/2$, the midpoint of $[u,u+h']$ would lie in both images. So one of the two values of $\phi_\delta$ equals $\log R_b$.
  - The change of variables uses only area preservation of $X^{(M)}_1$ and of the shift.
  - Hence $2\mathcal E(1)\ge\frac34\alpha\log R_b=2.25\cdot10^7$, which contradicts $\mathcal E(1)<8.01\cdot10^6$.
- **Consistency.**
  - (8.21) is compatible with the lower bound $\omega_*\gtrsim\frac{\log\log R}{\log R}$ of Proposition 7.5(2) (line 2106).
  - Through Theorem 7.3(2) it gives again $M\gtrsim\log L$.

### B7. Results used from elsewhere

- `refs/explicit-lower-bound.tex`:
  - Proposition rank2 (lines 76–84 and 190–208): rechecked, including the weak-type count $\pi+63(\log2+\log^+\frac m\nu)$ and $9+2\cdot68\le145$.
  - Lemma beurling(i): $\mathcal K*\partial_zg=g$, used through its conjugate.
  - Lemma poincare (116–126) and the cost floor (292–296).
  - The alignment argument (349–362), used with spatial smoothing only.
- `research.md`:
  - Theorem 3.5, Case A (679–690): rechecked as a static inequality.
  - Proposition 7.7(1c) (2178, 2211).

  Line numbers cited inside §8 for these results ("lines 190–210", "line 294", "line 296", "lines 355–360", "lines 681–689") point to the right places.

---

## Part C. Numerical scripts (`referee-scripts/second-sec8/`)

| Script | What it tests | Result |
|---|---|---|
| `t1_constants.py` | Every numerical constant in Lemmas 8.1–8.2, the bumps, Proposition 8.3, and Theorems 8.4–8.5 (huge $R_b$, $J$ handled through logarithms, 50 digits) | All pass. Term 3 of (8.11) attains $\frac14$ exactly at the least admissible $J$; the claim is non-strict. |
| `t2_lemma81.py` | (8.1), (8.2) and the intermediate bound, on 25 adversarial $g$ (FFT on a padded $1024^2$ grid) | max ratios $0.756\le1.5$, $0.322\le5$, $0.234\le1$ |
| `t3_cooperman_local.py` | Slice bound $\int_D\frac{\lvert(v(z)-v(p))\cdot(p-z)\rvert}{r^2}\le11\int_D\lvert Dv\rvert$ for shears with layers 2–3 pixels thick, on non-convex domains (swirled disks, cat-map images, unions of thin ellipses, random blobs) | worst ratio $0.60$ in the final run, and $1.30$ in an earlier run with differently placed layers; claim $11$ |
| `t4_lemma82.py` | Full grid implementation of Lemma 8.2 (five fields, including $s_2=0$ and $\lvert\det U\rvert\approx10^{-6}$): identities and bounds | Identities hold to discretization accuracy; all bounds hold with large slack. |
| `t5_decoupled_disk.py` | The decoupled differential inequality of Proposition 8.3, Step 3, integrated along trajectories (points by $b$, boundary by a frozen, perturbed $v_*$) | 0 violations in 4500 trajectories |
| `t6_alignment.py` | Alignment bound, the bound $\nu\le2\sigma^2\int\lvert E\rvert\varphi_\sigma$, and the grid-offset identity of Step 2 | All hold; the offset identity holds exactly. |

The numerics cannot reach the regime $J\approx R_b^{12}$. They test the inequalities that the proof combines, and in particular the signs and conventions of the complex-analytic identities, which is where an error would most likely hide.

---

## Part D. Comparison with the first referee (`referee.md`, Entry 18, items 79–85)

I read Entry 18 only after reaching the verdicts above.

**Verdicts.** The first referee finds Lemmas 8.1–8.2, Proposition 8.3 and Theorems 8.4–8.5 all **Correct**. **We agree on every item.** Their three load-bearing steps (item 85) are:
1. Proposition rank2 applied to $s_2f$;
2. the decoupled energy inequality, with a lower bound using only area preservation;
3. Cooperman's static slice estimate.

I checked these independently, and I add the numerical tests `t3`, `t4` and `t5` on exactly these three points.

**Minor differences, none affecting the verdicts.**
1. **Line 2564 (Lemma 8.2, $L^1$ bound).** In item 80 the first referee supplies the correct Fubini argument ("measure $\le2a^2$") without noting that the text's own justification is the $L^\infty$ one. I list it as a local fix to the justification. The constant is unchanged.
2. **Line 2653 (uniqueness of the closest point).** Not mentioned by the first referee. The claim is unjustified as written but unnecessary.
3. **Line 2714.** The first referee flagged it as cosmetic (item 82). It has since been corrected in `research.md`.
4. **Lipschitz constant.** The first referee repeats the text's "2-Lipschitz" for $A\mapsto A-\langle A,U\rangle_+U$. It is 1-Lipschitz. This is immaterial.

The first referee also notes (item 85, added 21:01) an independent proof of the same rate in another agent's notes (Carbon §15). I have not read it, and nothing above depends on it.

**Conclusion.** Section 8 is correct as written, up to the two local edits at lines 2564 and 2653, which change no statement or constant. Theorem 8.4 gives the first lower bound of order $\log\log(1/\varepsilon)$, that is $\log L$, for the $L^1$ cost of mixing by general smooth divergence-free flows on $\mathbb T^2$. As far as I can find, no such bound is in the literature. The gap for general flows is now $[c\log L,\ CL/\log L]$.

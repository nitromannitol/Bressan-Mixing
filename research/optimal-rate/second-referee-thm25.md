# Second referee report: Lemmas 2.1–2.4 and Theorem 2.5 of `research.md`

Written 2026-11-26, about 14:00–14:30 EST. Independent second check, as asked in `SECOND-REFEREE-BRIEF.md`.

**Version checked.** `research.md` changed while I worked.
- I first checked §2 in the 13:15 version, where §2.2 ran to line 481.
- The file was then revised at 13:25–14:02. The 14:02 version has 1099 lines, and §2.2 runs from line 213 to line 485.
- **All line numbers below are those of the current version.**
  - Lines 1–389 are unchanged from the version I first read.
  - From line 390 on, the old lines moved down by 4.
  - Only three passages of §2 changed: line 228 (Step 1), lines 390–399 (Step 6, time $t'=3/2$), and line 458 (Step 7, the Jensen step).
  - At 14:12 the file grew to 1240 lines, but only material after §2 was added. Lines 1–493, including all of §2, are identical to the 14:02 version, so the line numbers here hold for both.
- I reached my verdicts on the 13:15 text first, then checked the three revised passages. Only after that did I read `referee.md`.

**Verdicts used:** correct; correct after a stated local fix; has a gap; false.

## Verdict table

| Claim (lines of `research.md`) | Verdict on the current text | Verdict on the 13:15 text, and what I found |
|---|---|---|
| Lemma 2.1 (60–113), weak $(1,1)$ and duality for $T=K*\partial_{\bar z}$ | **Correct** | Same. Every constant checks: $6$ in (2), and $16+2\pi+40<63$ in (3). One wording slip at line 90: the Calderón–Zygmund procedure in general produces *countably many* stopping squares, not finitely many. This is harmless (item 1). |
| Lemma 2.2 (115–187), quantitative rank-2 Scheffé lemma | **Correct** | Same. Checked line by line: $64+\pi\le68$; $2\cdot68+9=145$; both conjugations; $\lvert E_1\rvert^2+\lvert E_2\rvert^2=\tfrac12\lvert\tilde E\rvert_F^2$ in both cases; the rescaling; and the final monotonicity step. |
| Lemma 2.3 (189–197), quantized rank-one approximation | **Correct** | Same. The proof actually gives $5\gamma+\pi/Q$. |
| Lemma 2.4 (199–211), $\lVert b\rVert_{L^2}\le\sqrt2\,\lVert Db\rVert_{L^1}$ | **Correct** | Same. Line 209 uses Minkowski's inequality $\lVert Db_1\rVert_1^2+\lVert Db_2\rVert_1^2\le\lVert Db\rVert_1^2$ without saying so. It is true. |
| **Theorem 2.5** (213–485) | **Correct** | **Correct after three local fixes**, which have since been made. Fix (a): Step 1, $t\mapsto\lVert D_x\hat b(t)\rVert_{L^1}$ is not smooth (line 228). Fix (b): Step 6, a tail of $10^{-6}$ is summed $Q+1\ge4\cdot10^{10}$ times (old lines 391–392, now 395–399). Fix (c): Step 7, $e(1+\log^+(m/e))$ is not jointly concave (old line 454, now 458). I checked the revised text of all three, and it is right. |
| — Step 1 (226–231) | Correct | Fix (a) was needed. Smoothness in $t$ is in fact never used later. |
| — Step 2 (233–285) | Correct | All heat-kernel facts, (2.1)–(2.4), and the constants in (2.3) check. |
| — Step 3 (287–316) | Correct | Both pigeonholes and all four bullets check. |
| — Step 4 (318–342) | Correct | (2.6) and (2.7) check. |
| — Step 5 (344–376) | Correct | The display for $H$ (354–356) is a bound uniform in $t$. Integrating it over $t\in\mathbb R$ needs $b(s)=0$ for $s\notin(0,1)$, which the text leaves implicit; the stated result is right. |
| — Step 6 (378–401) | Correct | Fix (b) was needed. |
| — Step 7 (403–467) | Correct | Fix (c) was needed. Every other constant checks. |
| — Step 8 (469–482) | Correct | Tower recursion, $\log^*(1/\varepsilon)\le3J+1$, and $2(4\cdot10^{280})^{1/48}\approx1.40\cdot10^6<10^7$. The "in particular" holds with $c_0=\min(5\cdot10^{-8},\,c_1/(2\cdot10^7))$. |

**Bottom line.** In the current text, Theorem 2.5 is correct:
$$\operatorname{cost}(b)\ \ge\ 10^{-7}\big(\log^*(1/\varepsilon)\big)^{1/48}-1$$
for every $\varepsilon\in(0,1/4)$ and every smooth divergence-free $b$ on $[0,1]\times\mathbb T^2$ such that $X_1(A_1)$ is $\tfrac14$-mixed at scale $\varepsilon$. I found no gap and no false step. My verdicts agree with `referee.md` on every lemma and every step (§6 below).

**Scripts.** All are in `referee-scripts/second/`; each runs in seconds, with no disk use beyond the scripts.
- `t1_lemmas_22_23_24.py`: Lemma 2.2(2), Lemma 2.3, Lemma 2.4, and the concavity question of Step 7.
- `t2_lemmas_21_22part1.py`: Lemma 2.1(1)–(3) and Lemma 2.2(1), by FFT on a $1024^2$ grid.
- `t3_thm25_constants.py`: 146 numerical checks of the constants of Theorem 2.5, for $M_1\in\{2,10,10^3,10^8\}$, including the revised text.
- `t4_cz_stopping_count.py`: the remark on line 90.

---

## 1. Lemma 2.1 (lines 60–113): Correct

**(1)** (lines 62–69, proof line 84).
- $\partial_z(1/(\pi\bar z))=\delta_0$. The computation at lines 79–81 checks: the boundary term on $\{|w|=r\}$ gives $-\varphi(0)$. So $K*\partial_zg=g$.
- The kernel formula off the support follows from $\partial_{\bar\zeta}(\bar z-\bar\zeta)^{-1}=(\bar z-\bar\zeta)^{-2}$ and an integration by parts. It gives decay $O(|z|^{-2})$, hence $Tg\in L^2$.
- The multipliers are $\partial_z\leftrightarrow\pi i(\xi_1-i\xi_2)$ and $\partial_{\bar z}\leftrightarrow\pi i(\xi_1+i\xi_2)$. Since $\widehat{Tg}\in L^2$ and $\xi_1-i\xi_2\neq0$ a.e., the division is legitimate.
- *Numerics* (t2): at three points off the support, the kernel formula agrees with the FFT value of $Tg$ to about $10^{-4}$, which is the grid accuracy.

**(2)** (line 85).
- The multiplier is even, and the pairing is bilinear, so $\int\eta\,Tg=\int(T\eta)g$. Numerically (t2) the two sides agree to machine precision.
- For $|z|<2$: $\frac1\pi\int_{B_3}|y|^{-1}dy=\frac1\pi\cdot6\pi=6$. For $|z|\ge2$ the bound is $1$.
- *Numerics* (t2): over eight bumps supported in $B_1$, including non-radial ones, the largest value of $\lVert T\eta\rVert_\infty/\lVert\partial_{\bar z}\eta\rVert_\infty$ is $0.42$.

**(3)** (lines 90–111).
- *Good part.* $|g_1|\le4\lambda$ and $\lVert g_1\rVert_2^2\le4\lambda\lVert g\rVert_1$, so Chebyshev at $\lambda/2$ gives $16/\lambda$.
- *Exceptional set.* The circumradius of a square of side $\ell$ is $\ell/\sqrt2$, so $|Q_j^*|=4\pi r_j^2=2\pi|Q_j|$.
- *Kernel difference.* $(z-c)^2-(z-\zeta)^2=(\zeta-c)(2(z-c)-(\zeta-c))$, with $|z-\zeta|\ge\frac12|z-c|$ and $|2(z-c)-(\zeta-c)|\le\frac52|z-c|$. This gives $10r_j/|z-c_j|^3$.
- *Bad part.* $\frac{10r}\pi\cdot2\pi\int_{2r}^\infty\rho^{-2}d\rho=10$, then $20\lVert g\rVert_1$, and $40/\lambda$ after Chebyshev.
- *Total.* $16+2\pi+40=62.28<63$.
- *Approximation of $Tb_j$.* For $\eta<r_j/2$ the support of $b_{j,\eta}$ stays inside $B_{3r_j/2}(c_j)$, at distance $\ge r_j/2$ from $z\notin Q_j^*$. So the passage to the limit is fine.
- *Wording slip (line 90).* "This terminates in finitely many pairwise disjoint dyadic squares" is not true in general. When the level set $\{|g|=\lambda\}$ is a curve, squares that straddle it with average $\le\lambda$ are subdivided at every depth, and new stopping squares keep appearing.
  - In `t4_cz_stopping_count.py`, for a smooth radial $g$ about an off-grid centre, the numbers of new stopping squares at depths $4,\dots,13$ are $1,3,4,6,10,5,14,19,23,33$.
  - Nothing breaks. The family $\{Q_j\}$ is countable, and $\sum_j|Q_j|<\lVert g\rVert_1/\lambda$ still holds. The $b_j$ have disjoint supports with $\sum_j\lVert b_j\rVert_2^2<\infty$, so $Tg_2=\sum_jTb_j$ in $L^2$. Along an a.e.-convergent subsequence of partial sums, Fatou gives $\int_{\mathbb C\setminus\Omega^*}|Tg_2|\le\sum_j\int_{\mathbb C\setminus Q_j^*}|Tb_j|$.
  - *Local fix:* replace "finitely many" by "countably many" and add this sentence.
- *Numerics* (t2): for a small disk, a square, four spikes with complex weights, and a dipole, the largest value of $\sup_\lambda\lambda|\{|Tg|>\lambda\}|/\lVert g\rVert_1$ is $1.18$, far below $63$.

## 2. Lemma 2.2 (lines 115–187): Correct

**Part 1** (lines 132–169).
- *Cutoffs.* Radial cutoffs with $|\nabla\chi|,|\nabla\eta|\le3$ exist, since each transition has length $\frac12$ and needs a slope larger than $2$. For real $\eta$, $|\partial_{\bar z}\eta|=\frac12|\nabla\eta|\le\frac32$.
- *The identity at line 135.* It holds. Each term is in $C_c^\infty$: $f+E_1=\partial_{\bar z}w$ is smooth even though $f$ alone need not be, and $E_2=\partial_zw$ is smooth. So Lemma 2.1(1) gives $\chi(f+E_1)=T(\chi E_2)+\Phi$ on $\mathbb C$.
  - *Numerics* (t2): with $\Phi$ computed by direct quadrature over the annulus and $T(\chi E_2)$ by FFT, the identity holds on $B_1$ to $\le3\cdot10^{-5}$ in four test cases.
- *Bound on $\Phi$ (line 143).* $\frac2\pi\cdot\frac32=\frac3\pi\le1$.
- *Line 147.* $g=f-\phi=\operatorname{Re}Z-\operatorname{Re}E_1$ on $B_1$, using $\chi\equiv1$ there and $f$ real.
- *Line 153.* $\lVert T\eta\rVert_\infty\le6\cdot\frac32=9$, and Lemma 2.1(2) applies because $\eta$ and $\chi E_2$ are both in $C_c^\infty$.
- *Line 155.* $f\ge0$ gives $g\ge-M_\Phi$, so $g_-\le\min(M_\Phi,|g|)\le|E_1|+\min(|Z|,M_\Phi)$.
- *Layer cake (157–160).* $\lambda_0=\min(M_\Phi,\epsilon)=\epsilon$, because $M_\Phi=m+\epsilon$. This gives $\pi\epsilon+63\epsilon\log(M_\Phi/\epsilon)$. Also $\log\frac{m+\epsilon}\epsilon\le\log2+\log^+\frac m\epsilon$ in both cases.
- *Line 164.* $\epsilon+\pi\epsilon+63\epsilon=(64+\pi)\epsilon\le68\epsilon$.
- *Line 168.* $2(68\epsilon+63\epsilon\log^+)+9\epsilon\le145\epsilon(1+\log^+)$.
- *Numerics* (t2): on four fields, $\lVert\phi\rVert_{L^\infty(B_1)}\le m+\epsilon$, and the $L^1$ error is at most $0.0018$ times the stated bound.

**Part 2** (lines 171–185).
- *Normalization.* $2\lambda^2\le1$.
- *Case A.* $S^{-1}\begin{pmatrix}\lambda&s\\0&-\lambda\end{pmatrix}S=\lambda\operatorname{diag}(1,-1)$, and $|S|_F^2=2+s^2/(4\lambda^2)\le4/\lambda^2$ because $2\lambda^2+s^2/4\le\frac54\le4$.
- *Case B.*
  - $M_0^2=-\lambda^2I$ by Cayley–Hamilton.
  - $\det[e_\theta,M_0e_\theta]=c\cos^2\theta-2a\cos\theta\sin\theta-b\sin^2\theta$, whose average is $\frac{c-b}2$, and $|c-b|\ge2\lambda$.
  - $D\ge1$. In the basis $(v_1,v_2)$, $M_0$ is $\sigma\lambda J$, and $\operatorname{diag}(1,\sigma)J\operatorname{diag}(1,\sigma)=\sigma J$ gives $\lambda J$.
  - $|P|_F\le\sqrt{1+\lambda^{-2}}\le\sqrt2/\lambda$.
- *Complexification.* In Case A, $E_1=\frac12[(\tilde E_{11}-\tilde E_{22})+i(\tilde E_{12}+\tilde E_{21})]$ and $E_2=\frac12[(\tilde E_{11}+\tilde E_{22})+i(\tilde E_{21}-\tilde E_{12})]$. Case B is the same up to relabelling. In both, $|E_1|^2+|E_2|^2=\frac12|\tilde E|_F^2$, hence $|E_1|+|E_2|\le|\tilde E|_F$. Here $E_2=\partial_\zeta\tilde w$ is smooth, as Part 1 needs.
- *Rescaling.* $\hat m=\lambda m/(4\rho^2)$ uses $|\det P|=1$, and $\hat\epsilon\le e/(\rho^2\gamma)$.
- *Final bounds.* They follow from $\lambda\ge\sqrt\gamma$, from the monotonicity of $u\mapsto u(1+\log^+(A/u))$, and from $\lambda\gamma/4\le1$.
- *Numerics* (t1): over $2\cdot10^4$ random traceless unit matrices, the conjugation error is $\le2.7\cdot10^{-14}$, $|\det P|=1$, and $\max\lVert P\rVert_{\rm op}\sqrt\gamma/2=0.378\le1$. The identity for $E_1,E_2$ is exact in both cases.

## 3. Lemma 2.3 (lines 189–197): Correct

- $\sigma_2<\sqrt2\gamma$, and $1-\sigma_1\le\sigma_2^2\le2\gamma^2\le\gamma/2$ because $\gamma\le\frac14$. So $|U-u_1\otimes v_1|<2\gamma$.
- $|u_1\cdot v_1|\le\sigma_2/\sigma_1<2\gamma$.
- $1-\sqrt{1-c^2}\le c^2$ gives $|v_1-n|\le2\gamma+4\gamma^2\le3\gamma$.
- The map $\theta\mapsto a(\theta)\otimes n(\theta)$ has Frobenius speed $\sqrt2$, so a nearest grid angle costs at most $\sqrt2\cdot\frac\pi{2Q}<\frac\pi Q$.
- The total is $5\gamma+\pi/Q$, below the stated $6\gamma+2\pi/Q$.
- *Numerics* (t1): over $2\cdot10^4$ cases, the largest value of the distance divided by $6\gamma+2\pi/Q$ is $0.353$.

## 4. Lemma 2.4 (lines 199–211): Correct

- $\int(g_1(x_2)+a_2)(g_2(x_1)+a_1)\,dx=(a_1+a_2)^2$, and pointwise $|\partial_1f|+|\partial_2f|\le\sqrt2|\nabla f|$.
- Line 209 needs $\lVert Db_1\rVert_1^2+\lVert Db_2\rVert_1^2\le\lVert Db\rVert_1^2$. This is Minkowski's integral inequality: the Euclidean norm of $\big(\int|\nabla b_1|,\int|\nabla b_2|\big)$ is at most $\int\big(|\nabla b_1|^2+|\nabla b_2|^2\big)^{1/2}$. It should be named.
- *Numerics* (t1): over 300 random mean-zero fields, the largest value of $\lVert b\rVert_2/(\sqrt2\lVert Db\rVert_1)$ is $0.16$.

## 5. Theorem 2.5 (lines 213–485)

### Step 1 (lines 226–231): Correct

**Mean removal (line 227).**
- $\partial_t\tilde X_t=b(t,X_t)-\bar v(t)=\hat b(t,\tilde X_t)$.
- $D_x\hat b(t,z)=D_xb(t,z+c(t))$, so the cost is unchanged.
- $\tilde X_1(A_1)$ is a translate of $X_1(A_1)$, so it is still mixed.

**Time change: what the 13:15 text said, and fix (a).** The 13:15 text used $s(t)=(t+\int_0^t\lVert D_x\hat b\rVert_{L^1})/(1+M_0)$ and an $\alpha$ "flat to all orders".
- $t\mapsto\lVert D_x\hat b(t)\rVert_{L^1}$ is Lipschitz but not $C^1$ in general. For example, $\hat b=t\,b_0$ gives $|t|\,\lVert Db_0\rVert_1$.
- So the reparametrized field was only Lipschitz in $t$, not $C^\infty$.
- Being flat at the endpoints does not give compact support in $(0,1)$.
- Nothing later uses more than: $b$ bounded and measurable in $t$, smooth in $x$, with $\sup_t\lVert D_xb(t)\rVert_1\le M_1$. Every function differentiated in $t$ ($w$, $\bar b$, $\tilde\zeta_q$) is first convolved in $t$ with a heat kernel. So this was a local issue.

**Current text (line 228).** I checked it and it is correct.
- $\rho(r)=\frac12+\int(|D_x\hat b|_F^2+\frac14)^{1/2}$ is smooth in $r$, because the square root is taken of a quantity $\ge\frac14$.
- $\max(a,\frac12)\le\sqrt{a^2+\frac14}\le a+\frac12$, so $\rho\ge1$, $\rho\ge\lVert D_x\hat b(r)\rVert_1$, and $D\in[1,1+M_0]$.
- $\lVert D_xb(\tilde s)\rVert_1=\alpha'D\,\lVert D_x\hat b\rVert_1/\rho\le2D\le2(1+M_0)$.
- $\alpha$ rises by $1$ over an interval of length $\frac34$, so $\alpha'\le2$ is attainable. Because $\alpha$ is constant near both ends, $b\in C_c^\infty((0,1)\times\mathbb T^2)$.
- The cost is still $\int_0^1\lVert D_x\hat b(t)\rVert_1dt=M_0$, by the monotone change of variables $t=t(\tilde s)$.

**Line 230.** Lemma 2.4 gives $\lVert b(t)\rVert_2\le\sqrt2M_1$.

**Line 231.** $u=\mathbf 1_{X_t(A_1)}$ solves the continuity equation because $\operatorname{div}b=0$.

### Step 2 (lines 233–285): Correct

**Heat-kernel facts (240–241).** All checked in t3:
- $\int|t|p_s=2\sqrt{s/\pi}$ and $\int|\partial_tp_s|=(\pi s)^{-1/2}$;
- the tail bound, which is $\operatorname{erfc}(x)\le e^{-x^2}$;
- $\int|y|G_s=\sqrt{\pi s}$ and $\lVert\nabla G_s\rVert_1=\sqrt\pi/(2\sqrt s)$;
- the two-dimensional tail $e^{-R^2/(4s)}$, which is exact.

The periodized tail is used only for $R\le\frac12$, where the translates $F-n$ ($n\neq0$) of the fundamental square $F=[-\frac12,\frac12)^2$ miss $B_R$.

**(2.1).** Semigroup property and Young's inequality, with $|h*k|_F\le|h|_F*k$ for $k\ge0$.

**(2.2).** On Fourier coefficients, $(a-b)^2\le a^2-b^2$ for $b=e^{-4\pi^2|k|^2s_1^2}\le a=e^{-4\pi^2|k|^2s_2^2}$.

**$\int u_s=\frac12$.** This is area preservation.

**Constants (259–273).** With $M_1\ge2$: $R_0\ge10$, $\gamma\le10^{-10}$, $K\le2\cdot10^4M_1$, $Q+1\le3\cdot10^{10}M_1^2$, $(R_0+2)^2\le1.44R_0^2$, and $C_{\rm step}^2\le10^{42}M_1^8$. All hold for $M_1\in\{2,10,10^3,10^8\}$ (t3).

**Mollifiers (276–284).**
- The suggested $\eta_1$ has $\int|\eta_1'|=4\le6$.
- $\operatorname{supp}\phi^{(q)}\subset B_1$, and $\lVert\nabla\phi^{(q)}\rVert_1\le6K+6\le12K$.
- (2.4): $(\iota a\otimes n)z=\iota a\,(n\cdot z)$. Since $a\perp n$, $a\cdot\nabla\phi^{(q)}=K\eta_1(Kz\cdot n)\eta_1'(z\cdot a)$, and the integral factors as $\big(\frac1K\int|u|\eta_1\big)\big(\int|\eta_1'|\big)\le\frac{1}{2K}\cdot6$.
- The step $a\perp n$ is where tracelessness, that is area preservation, enters through Lemma 2.3.

### Step 3 (lines 287–316): Correct

**Outer pigeonhole (303–305).**
- $\sum_k(\mathcal M_{k+1}-\mathcal M_k)=\mathcal M(\tau_J,\sigma_J)-\mathcal M(\tau_0,\sigma_0)\le M_0\le M_1$, so some term is $\le M_1/J$.
- No sign condition is needed. Each term is also $\ge0$ by (2.1), since $\tau_{k+1}<\tau_k$ and $\sigma_{k+1}<\sigma_k$.

**Inner pigeonhole (2.5).** It follows from (2.2) and $\int_{-1}^2\lVert u_s\rVert_2^2\le\frac32$, by telescoping.

**Bullets (313–316).**
- $\sigma'=s_{k^*,N}/C_{\rm step}<s_{k^*,N}\le R$.
- $\tau_{k^*+1}\le\tau_{\rm in}$, because $\delta R\ge s_{k^*,N}^2$.
- $\tau_{\rm in}\le\delta R/10^6\le\delta/10^6$.
- $B\ge10^4D\ge3\cdot10^4(Q+1)/\tau$, so $\delta<\tau/(3\cdot10^4)$.
- $B\ge10^{10}M_1(R_0+2)^2\gamma^{-5/2}/\sigma^2$, which is $\ge32/\gamma$ and $\ge10^{10}(R_0+2)^2$.
- $B\ge10^4\cdot100(Q+1)=10^6(Q+1)$; this is what the "$+100$" in $D_k$ is for.
- Monotonicity gives the last bullet.

All of these were checked numerically at the worst index $k=0$ (t3).

**Quantifiers.** $K,Q,\gamma,R_0,J,C_{\rm step}$ and the whole scale sequence $(\tau_k,\sigma_k,s_{k,j})$ depend only on $M_1$. Only $k^*$ and $j^*$ depend on $b$, and they lie in index sets whose size depends only on $M_1$. So "$32\varepsilon\le\sigma_J$ is impossible" is a statement about $\varepsilon$ and $M_1$ alone, as Step 8 needs.

### Step 4 (lines 318–342): Correct

**Pointwise inequality.** $|A-\langle A,U\rangle_+U|_F^2\le2|A|_F(|A|_F-\langle A,U\rangle)$ holds in all three cases.
- If $c=\langle A,U\rangle\ge0$: the left side is $|A|^2-c^2=(|A|-c)(|A|+c)$.
- If $c<0$: $|A|\le2|A|-2c$.
- If $U=0$: trivial.

**(2.6).**
- Cauchy–Schwarz for the measure $\Psi\,ds\,dy\,dt\,dx$ gives first factor $2\lVert A_{\rm fine}\rVert_1\lVert\Psi\rVert_1=2\mathcal M(\tau_{\rm in},\sigma')$.
- $\iint\langle A_{\rm fine}(t-s,x-y),U(t,x)\rangle\Psi(s,y)\,ds\,dy=\langle\bar A,U\rangle=|\bar A|$, so the second factor is exactly $\mathcal M(\tau_{\rm in},\sigma')-\mathcal M(\tau,\sigma)$.

**Tracelessness.** $\operatorname{tr}\bar A=\operatorname{div}b*\cdots=0$, which is area preservation. This makes Lemmas 2.2(2) and 2.3 applicable to $U$.

**(2.7).**
- $\tau^2-\tau_{\rm in}^2\ge\frac34\tau^2$, so $\lVert\partial_tp\rVert_1\le(\frac{3\pi}4)^{-1/2}/\tau<1/\tau$.
- $\lVert\nabla p\rVert_1\le\frac{\sqrt\pi}{2}(\frac34)^{-1/2}/\sigma<2/\sigma$.
- $\sum_q\tilde\zeta_q=1*\Psi=1$.

### Step 5 (lines 344–376): Correct

**Equations.**
- $\partial_tv+\operatorname{div}(bv)=\operatorname{div}(bv-(bu)*p)$.
- $\partial_tw+\operatorname{div}(\bar bw)=\operatorname{div}(E_R*p+\bar bw-(bv)*p)$.

**Bound on $E_R$.** $\lVert E_R(t)\rVert_1\le\int G_{R^2}(y)\,\lVert b-b(\cdot-y)\rVert_1\,dy\le\sqrt\pi R\,\lVert D_xb(t)\rVert_1$ (lift to $\mathbb R^2$).

**Bound on $H$ (354–356).**
- The double-integral form is right.
- The display bounds $\lVert H(t)\rVert_{L^1_x}$ uniformly in $t$. To get the space-time $L^1$ norm one must use $b(s)=0$ for $s\notin(0,1)$ and integrate $\int_{\mathbb R}p(t-s)\,dt=1$. This gives the stated $8M_1^2\tau_{\rm in}/(\sqrt\pi R)$.
- This step is implicit in the text, not an error.

**Commutator.**
- $\operatorname{div}((\bar bw)*\phi_\delta)-\bar b\cdot\nabla w_\delta=-r_{\phi,\delta}(\bar b,w)$, by the substitution $z'=z-\delta y$.
- Using $\operatorname{div}\bar b=0$, this gives $\partial_tw_\delta^2+\operatorname{div}(\bar bw_\delta^2)=2w_\delta(r+\operatorname{div}(G*\phi_\delta))$. The signs agree with (2.8).

**(2.8).** Integration by parts in $t'$ and $z$, plus $\sum_q(\partial_t\tilde\zeta_q+\bar b\cdot\nabla\tilde\zeta_q)=0$, which allows subtracting $w^2$.

### Step 6 (lines 378–401): Correct

**(2.9).**
- $\lVert\nabla u_s(t)\rVert_2\le\sup_kxe^{-x^2s^2}\cdot\lVert u-\frac12\rVert_2\le e^{-1/2}/(2\sqrt2s)<1/(\sqrt2s)$, with $x=2\pi|k|$.
- Young's inequality in time handles the term $2\lVert u_R-u_{s_{\rm hi}}\rVert$ on $[-1,2]$.
- The tail is $2e^{-1/(16\tau_{\rm in}^2)}\le32\tau_{\rm in}^2\le1/B$.
- The total is $(\sqrt3+\sqrt6+1)/B=5.18/B\le6/B$.

**Time $t'=-1/2$ (389).**
- $\lVert w(-\frac12)-u_R(0)\rVert_\infty<10^{-6}$.
- The set $\{z\in A_1:\operatorname{dist}(z,\partial A_1)>\frac1{100}\}$ has area $0.48$.
- The torus heat kernel puts mass $\le e^{-1/(160000R^2)}$ outside $B_{1/200}$.
- The bound is pointwise and is used only with $\sum_q\tilde\zeta_q=1$, so there is no sum over $q$. Result: $0.48(1-2\cdot10^{-6})^2>0.45$.

**Time $t'=3/2$: what the 13:15 text said, and fix (b).**
- The 13:15 text bounded each $\lVert w^{(q)}_\delta(\frac32)-w(\frac32)\rVert_{L^2}$ by $\frac6B+2\cdot10^{-6}$ and then summed over $q=0,\dots,Q$.
- The sum contains $(Q+1)\cdot2\cdot10^{-6}$. That is $8\cdot10^4$ for $M_1=2$ and $2\cdot10^{20}$ for $M_1=10^8$ (t3), not $\le0.01$. So "$0.5+0.01-a(1-a)$" did not follow.
- *Fix:* the error is really the Gaussian tail $e^{-1/(16\tau_{\rm in}^2)}\le16\tau_{\rm in}^2$, with $\tau_{\rm in}\le10^{-12}/(Q+1)$. Its sum over $q$ is $\le10^{-20}$.

**Current text (390–399).** I checked it and it is correct.
- The one-sided tail is $\le16\tau_{\rm in}^2\le\frac1{2B}$, because $\tau_{\rm in}<\delta\le\frac1{1000B}$.
- The three-term split gives $\big(\frac1{\sqrt2}+\sqrt6+1\big)/B=4.16/B\le5/B$.
- The sum over $q$ is $\le5(Q+1)/B\le5\cdot10^{-6}$.
- The $t'=3/2$ term is $\le0.5+5\cdot10^{-6}-a(1-a)=0.3291<0.34$.
- The pointwise range $w^{(q)}_\delta(\frac32)\in[a,1-a]$ still holds, since $\frac1{2B}<10^{-6}$.

**Other pieces.**
- Mixing gives $u(1)*(\mathbf 1_{B_\varepsilon}/|B_\varepsilon|)\in[\frac14,\frac34]$ everywhere.
- $\lVert p-p*\mathrm{avg}_\varepsilon\rVert_1\le\varepsilon\lVert\nabla p\rVert_1<\varepsilon/R\le\frac1{32}$, using $R>\sigma'\ge\sigma_J\ge32\varepsilon$ under the contradiction hypothesis.
- $x^2\le x-a(1-a)$ on $[a,1-a]$.
- $\int w(\frac32)=\frac12$ is area preservation.

**LHS $>0.11$** holds.

### Step 7 (lines 403–467): Correct

**Switching term (404–407).**
- The bound is $\sum_q\big[\frac1\tau\sqrt2\cdot2\cdot\frac6B+\frac2\sigma\cdot2M_1\cdot2\cdot\frac6B\big]$, which is $\le(Q+1)(\frac3\tau+\frac{8M_1}\sigma)\frac6B$.
- This uses $\lVert\bar b\rVert_{L^2([-1/2,3/2]\times\mathbb T^2)}\le2M_1$ and $L^1\le\sqrt2L^2$ on a set of measure $2$.
- Then $\le6/10^4$.

**$G$-term (408–411).** $24(Q+1)K\big(2M_1R/\delta+5M_1^2\tau_{\rm in}/(R\delta)\big)=48\cdot10^{-6}+120\cdot10^{-6}=168\cdot10^{-6}$ exactly, by the definitions of $R$ and $\tau_{\rm in}$ (t3).

**Regularization (412–415).**
- $r$ is linear in the field, and $\lVert r_{\phi,\delta}(h,w)\rVert_1\le2\lVert h\rVert_1\lVert\nabla\phi\rVert_1/\delta$.
- $\lVert\bar b-\bar b_{\sigma'}\rVert_1\le\sqrt\pi\sigma'M_0$.
- $\sigma'/\delta\le1/C_{\rm step}$.
- Result: $\le96\cdot10^{-6}$.

**Item 4, the remaining commutator (416–465).**
- *Tail.* $\int_{d>R_0\sigma}p_{t_0}\le e^{-R_0^2/4}$ uses $t_0\le\sigma^2$ and $R_0\sigma\le\frac12$. With $\iint|r_q|\le12KM_1$ this gives $24\cdot10^{-6}$.
- *Core comparison (426–429).*
  - For $|u|\le(R_0+2)\sigma\le10^{-3}$, $\sum_{n\neq0}G_{t_0}(u-n)\le G_{t_0}(u)$, because $1/(16t_0)\ge62500(R_0+2)^2\gg(R_0+2)^2/3+\log4$.
  - The shift ratio is $\exp\big((0.2+10^{-4})/3\big)=1.07\le2$.
  - The upper bound $2/(3\pi\sigma^2)$ and the lower bound $e^{-(R_0+2)^2/3}/(4\pi\sigma^2)$ both check.
- *Zero set (430–434).* After the shift with $z''=z-s\delta y$, the integrand is $(|A_{\rm fine}|*\Psi)(t,x)$, and $|\bar A|=0$ on $S_{\rm zero}$. So it is at most $96(\mathcal M(\tau_{\rm in},\sigma')-\mathcal M(\tau,\sigma))\le96M_1/J$.
- *Rank-one core (435–439).*
  - $A_{\rm fine}=f\,\iota a_q\otimes n_q+\tilde E$ with $|\tilde E|\le|E|+(6\gamma+2\pi/Q)f$, where $f\le|A_{\rm fine}|$.
  - (2.4) gives $3/K$.
  - $\sum_q\iint_{S_q}\iint f\Psi\le\mathcal M(\tau_{\rm in},\sigma')\le M_1$.
  - The value is $8[3M_1/K+12K(6\gamma+2\pi/Q)M_1]+\text{(tiny)}\le0.0036$ (t3).
- *Rank-two geometry (440–451).*
  - $\sigma_1=\sqrt\gamma\sigma/8$, and $|P^{-1}(s\delta y)|\le\frac2{\sqrt\gamma}\cdot\frac{\gamma\sigma}{32}=\sigma_1/2$.
  - The covering radius of the grid $(\frac{\sigma_1}2\mathbb Z)^2$ is $\sigma_1/(2\sqrt2)<\sigma_1/2$.
  - The enlarged ellipses lie in $B_{(R_0+9/8)\sigma}(x)$, which embeds isometrically in $\mathbb T^2$.
  - At most $100\pi<315$ grid balls overlap.
  - $m_i,e_i\le\lVert A_{\rm fine}(t')\rVert_{L^1}\le M_1$ for each $t'$, by the uniform bound of Step 1.
  - $\frac1{4\sigma_1^2}=\frac{16}{\gamma\sigma^2}$ gives $80M_1\gamma^{-5/2}\sigma^{-2}$.
  - Lemma 2.2(2) applies to $v=\bar b_{\sigma'}(t',\cdot)$ lifted to $\mathbb R^2$, with $f(\zeta)=f_{t,x}(t-t',x-\zeta)$. Only $f+E$ needs to be smooth.
- *Divergence trick (452).* $\int b(z-\delta y)\cdot\nabla\phi^{(0)}(y)\,dy=\delta\int(\operatorname{div}b)(z-\delta y)\phi^{(0)}(y)\,dy=0$, which is area preservation.
- *Bounded piece (453–457).*
  - The constant is $2\cdot\frac2{3\pi}\cdot315\cdot12\cdot80\cdot\pi\cdot\sqrt2=5.70\cdot10^5\le10^6$ (t3).
  - The $L^1$ norm of $w(\cdot-\delta y)-w$ over $[-\frac12,\frac32]\times\mathbb T^2$ is $\le\sqrt2\cdot6/B$ by (2.9).
  - $B\ge10^4D_{k^*}$ gives $6\cdot10^{-4}$.

**Scheffé error piece: what the 13:15 text said, and fix (c).**
- The 13:15 text applied Jensen's inequality, over $i$ and over $(t,x,t')$, to $F(m,e)=e(1+\log^+(m/e))$, calling it "jointly concave".
- It is not concave: on $e=1$ it is $1+\log^+m$, whose slope jumps from $0$ to $1$ at $m=1$.
- Counterexample (t1): $F(0.5,1)+F(1.5,1)=2.4055>F(2,2)=2$. So the needed superadditivity fails.
- *Fix:* use the perspective $\tilde F(e,m)=e(1+\log(1+m/e))$ of the concave increasing function $1+\log(1+r)$. It is jointly concave, positively $1$-homogeneous, nondecreasing in each variable, and satisfies $F\le\tilde F\le(1+\log2)F$.
  - Numerically (t1): the ratio $\tilde F/F$ lies in $[1,1.6931]$, and the midpoint concavity test passes.
- The final arithmetic is unchanged, because $\sqrt2(1+\log(1+\sqrt{J/2}))/\sqrt J\le10J^{-1/4}$ for all $J\ge1$.

**Current text (458–465).** It makes exactly this fix, and I checked it.
- Superadditivity over $i$, monotonicity in $(\sum_ie_i,\sum_im_i)\le(\tilde e,\tilde m)$, and Jensen's inequality on the finite measure $\mu$ are all right. By $1$-homogeneity, the mass of $\mu$ ($\le2$) drops out.
- The conversion $1\le4\pi\sigma^2e^{(R_0+2)^2/3}p_{t_0}(x-\zeta)$ on $B_{(R_0+2)\sigma}(x)$ gives $\int\tilde m\,d\mu\le\mathcal M(\tau_{\rm in},\sigma')\le M_1$ (after the stated prefactors), and $\int\tilde e\,d\mu\le\sqrt2M_1/\sqrt J$ by (2.6).
- The constant $2\cdot\frac23\cdot12\cdot315\cdot581\cdot4=1.17\cdot10^7\le10^8$.
- $\gamma^{-3/2}\le3\cdot10^{15}M_1^3$, and $e^{(R_0+2)^2/3}\le10^{42}M_1^8$.
- The result is $\log_{10}|\mathrm I_{\rm r2,err}|\le-11.4$ for every $M_1$ tested, against the required $-3$ (t3).

**Total (467).** $7\times0.001+0.006=0.013<0.11$. This contradicts the contradiction hypothesis, so $32\varepsilon>\sigma_J$.

### Step 8 (lines 469–482): Correct

**Monotonicity.** $\tau_{k+1}/\sigma_{k+1}=s_{k,N_k}/M_1<1$, so $y_k=\tau_k$ for $k\ge1$.

**Bounds at line 472.** Checked with $(R_0+2)^2\le330M_1$ and $\gamma^{-5/2}\le5.7\cdot10^{25}M_1^5$. In t3, $D_ky_k^2\le10^{36}M_1^7$ for $y\in\{\sigma_0,10^{-30},10^{-100}\}$.

**Recursion $W_{k+1}\le A_02^{5W_k}$.** Checked in the $\log_2$ domain for $W_k\in[10,10^8]$ and $M_1\in\{2,10,10^3,10^8\}$, with margin at least $2^{61}$ (t3).

**Tower induction.**
- $U_{k+1}\le2^{6U_k}+\log_2A_0+1$.
- $6U_0\le10^4M_1$, so $m_0\le J$.
- $6(2^T+T)\le2^{T+4}\le2^{2^T}$ for $T\ge16$.
- Hence $6U_J\le\operatorname{tow}_2(m_0+2J)\le\operatorname{tow}_2(3J)$ and $\log^*(1/\varepsilon)\le3J+1\le4\cdot10^{280}M_1^{48}$.

**Constant.** $2(4\cdot10^{280})^{1/48}=1.40\cdot10^6<10^7$ (t3), which gives the displayed bound.

**"In particular" (line 221).**
- Proposition 1.2 Step 1 of `earlier/research.md` (lines 94–105 there; checked in `earlier/referee.md`) gives $\operatorname{cost}(b)\ge c_1>0$ for all $\varepsilon\in(0,1/4)$. I re-read it, and it uses only the Poincaré inequality and area preservation (compression constant $1$).
- Combining, $\operatorname{cost}\ge\max(c_1,10^{-7}x-1)\ge c_0x$ with $x=(\log^*(1/\varepsilon))^{1/48}$ and $c_0=\min(5\cdot10^{-8},c_1/(2\cdot10^7))$.
- $c_1$ is explicit, for instance with $C_{\rm PW}=\sqrt2$ from Lemma 2.4 and $\lVert\cdot\rVert_1\le\lVert\cdot\rVert_2$, so $c_0$ is explicit as claimed.

### Every use of area preservation in the proof

1. Step 1: $u=\mathbf 1_{X_t(A_1)}$ solves the continuity equation, and $|X_t(A_1)|=\frac12$.
2. Step 2: $\int u_s(t)=\frac12$, which gives $\lVert u_s\rVert_2^2\le\frac12$ and the bound $\frac32$ used in (2.5).
3. Steps 2 and 4: $\operatorname{tr}\bar A=0$. Lemma 2.3 then gives a rank-one direction $a\otimes n$ with $a\perp n$, which (2.4) needs. Lemma 2.2(2) is stated for traceless $M_0$.
4. Step 5: $\operatorname{div}\bar b=0$ in the energy identity and in the commutator identity.
5. Step 6: $\int w(\frac32)=\frac12$.
6. Step 7: $\operatorname{div}\bar b_{\sigma'}=0$ in the divergence trick of the rank-two core.
7. Final step: Proposition 1.2 Step 1 of `earlier/research.md` uses compression constant $1$.

Each use is legitimate for a divergence-free $b$.

## 6. Comparison with `referee.md` (read only after the verdicts above)

I read `referee.md` (Entry 1, items 2–14, and Entry 3, item 25) after finishing every verdict above on the 13:15 text, and after checking the three revised passages.

**Agreement.**
- The verdicts agree on every lemma and every step.
- Both reports find the same three problems in the 13:15 text, with the same fixes:
  - (a) Step 1 smoothness. `referee.md` item 6 calls it "minor".
  - (b) The sum over $q$ of the $10^{-6}$ tail at $t'=3/2$ (item 10).
  - (c) The non-concavity of $e(1+\log^+(m/e))$ and its replacement by $\tilde F$ (item 12).
- The first referee proposed a second repair of (b): do not sum the tail over $q$ at all, using $\sum_q\tilde\zeta_q=1$. It also works.
- Both reports judge the current text correct (`referee.md` item 25).

**Small differences.** None changes a verdict.
1. *Lemma 2.1(3), line 90.* `referee.md` does not mention the claim that the Calderón–Zygmund procedure gives finitely many squares. In general it gives countably many (item 1 above; `t4_cz_stopping_count.py`). The proof works with countably many squares, by the $L^2$ argument stated in item 1. This is a wording correction only.
2. *Step 3, outer pigeonhole.* `referee.md` item 7 says the pigeonhole "uses that the terms … are nonnegative". It does not need that: any $J$ reals with sum $\le M_1$ include one that is $\le M_1/J$. The terms are nonnegative anyway, so this is a remark about the reasoning, not a disagreement.
3. *Step 5, bound on $H$.* Both reports note that the space-time $L^1$ bound uses $b(s)=0$ for $s\notin(0,1)$. `referee.md` treats this as part of the proof; I note that the display at lines 354–356 does not show it. Same conclusion.
4. *Numbers.* The constants differ slightly because of different test sets. The weak-type ratio is $1.18$ here against $1.12$ there. The constant of the rank-two error piece is $1.66\cdot10^7$ in the 13:15 form, where $\sqrt2$ appears outside $F$, and $1.17\cdot10^7$ in the current form; `referee.md` gives $\approx1.7\cdot10^7$ and $1.2\cdot10^7$. The margin in the Step 8 recursion is $\ge2^{61}$ here against $\ge2^{85}$ there; I tested a wider range, $W_k$ up to $10^8$. All are consistent.

So there is nothing to resolve: both independent checks reach the same verdicts.

## 7. Is an explicit lower bound for the $L^1$ cost that tends to infinity known?

To my knowledge, no. Apart from Theorem 2.5, I know of no explicit $\omega(\varepsilon)\to\infty$ with $M(\varepsilon)\ge\omega(\varepsilon)$ for all smooth divergence-free flows with the $L^1$ cost, in the literature or in this directory.

What I checked (a few targeted web searches, plus the files here):
- **$L^p$, $p>1$.**
  - Crippa–De Lellis (`refs/crippa-de-lellis.pdf`) give the logarithmic lower bound for the $L^p$ cost, $p>1$. Their constant degenerates as $p\downarrow1$, because it uses the boundedness of the maximal function on $L^p$.
  - Léger ([arXiv:1604.00907](https://arxiv.org/abs/1604.00907)) gives a new approach in the same $p>1$ setting.
  - Surveys and recent papers describe the $W^{1,1}$ case of Bressan's conjecture as open ([arXiv:1612.03431](https://arxiv.org/html/1612.03431); [arXiv:2403.02433](https://arxiv.org/html/2403.02433); [arXiv:2605.12883](https://arxiv.org/html/2605.12883v1)).
- **$h^1$ and discrete models.** Hadžić–Seeger–Smart–Street (`refs/hadzic-seeger-smart-street.pdf`; [arXiv:1612.03431](https://arxiv.org/pdf/1612.03431)) prove the logarithmic bound for the local Hardy space $h^1$ in place of $L^1$. They also prove a discrete toy model, and state that it gives no significant information about the general $L^1$ problem.
- **Qualitative.** `refs/qualitative-cost.pdf` gives $M(\varepsilon)\to\infty$ by compactness and the Bianchini–Bonicatto renormalization theorem, with no rate. My searches found no published version of this qualitative statement either, so the qualitative fact appears to rest on that manuscript.
- **BV flows.** Q.-H. Nguyen, *Quantitative estimates for regular Lagrangian flows with BV vector fields* ([arXiv:1805.01182](https://arxiv.org/abs/1805.01182), Comm. Pure Appl. Math.), is the closest quantitative BV result I found. `referee.md` notes that its constants depend on structural data of the particular field, not only on $\lVert Db\rVert_{L^1}$, so it does not give an explicit bound for $M(\varepsilon)$. I did not verify that point from the paper itself.
- **Searches.** None of my searches ("Bressan mixing conjecture $L^1$ lower bound quantitative", "Bianchini Bonicatto mixing cost", "Bressan conjecture $W^{1,1}$ 2025 2026 arXiv") found an explicit bound tending to infinity, not even of order $\log\log L$ or $\log^*$.

**Conclusion on novelty.** As far as I can determine, Theorem 2.5 is the first explicit lower bound for $M(\varepsilon)$ that tends to infinity. Its rate, $(\log^*(1/\varepsilon))^{1/48}$, is extremely weak against the upper bound $L/\log L$, and its constants are astronomical, but it is explicit and correct.

**Sources for §7:** [arXiv:1612.03431 (HSSS)](https://arxiv.org/pdf/1612.03431), [arXiv:1604.00907 (Léger)](https://arxiv.org/abs/1604.00907), [arXiv:2403.02433](https://arxiv.org/html/2403.02433), [arXiv:2605.12883](https://arxiv.org/html/2605.12883v1), [arXiv:1805.01182 (Nguyen)](https://arxiv.org/abs/1805.01182), plus `refs/crippa-de-lellis.pdf`, `refs/hadzic-seeger-smart-street.pdf` and `refs/qualitative-cost.pdf` in this directory.

## 8. Summary of requested local edits to `research.md` (none blocking)

1. Line 90: say "countably many" instead of "finitely many" squares, and add the one-line $L^2$ justification for $Tg_2=\sum_jTb_j$.
2. Line 209: name Minkowski's inequality for $\lVert Db_1\rVert_1^2+\lVert Db_2\rVert_1^2\le\lVert Db\rVert_1^2$.
3. Lines 354–356: say that the space-time $L^1$ norm of $H$ uses $b(s)=0$ for $s\notin(0,1)$ before integrating in $t$.

The three substantive fixes, (a), (b) and (c), are already in the current text, and I have checked them.

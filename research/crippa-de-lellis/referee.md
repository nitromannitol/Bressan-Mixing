# Referee report on `research.md`

Independent referee. Line numbers refer to `research.md` as it stood when each entry was written; the snapshot time is given in each entry. Test scripts are in `referee-scripts/`.

## Status table

Updated 2026-11-26 11:46 EST, against `research.md` as of 11:41 (883 lines). Line numbers in this table refer to that version. "Fixed" means the stated fix has been made in `research.md` and I have checked the revised text.

| Claim (location in `research.md`) | Verdict | One line |
|---|---|---|
| **Theorem 5.1**, §5.1 (lines 686–741), with Lemma 5.0 (lines 657–684) | **Correct** | Steps checked by hand. Lemma 5.0 was tested numerically. The bound is $L/\log(2/\theta)$ for rectangle moves charged in $L^1$ and vertical shears charged in $L^{1+\theta}$. It is sharp within this model, using the construction at $L\asymp1/\theta$ tiled periodically. It appears to be new. The "significance" claim (line 743) holds only within the model's charge (Entry 3, #22). |
| **Theorem 2.1**, §2.2 (lines 229–383), with the remark at line 384 | **Correct** | Steps checked by hand and tested numerically on $W$ and on random compositions. The stripes corollary (line 237) is fixed. It appears to be new. |
| Proposition 1.1, §1.2 (lines 16–74) | **Correct** | The notation clash and the $n=8$ clarification are fixed. |
| Remark after Prop. 1.1 (line 76) | Heuristic | Relabelled as a heuristic; fixed. |
| Observation on Crippa–De Lellis (line 82) | **Correct** | A literal reading gives $(p-1)^2$. |
| Proposition 1.2, §1.3 (lines 87–178) | **Correct** | The flow of the translated field $\hat b$ and the definition of $M_{\varepsilon,2}$ by Euclidean balls on the periodic lift are fixed. Not new in substance. |
| $L\log L$ remark (lines 180–188) | **Correct** | The Luxemburg conversion is added; fixed. Known: Crippa–De Lellis, Remark 2.4. |
| Lemma 2.2 (line 395) | **Correct** | Known (Coifman–Rochberg). |
| Theorem 2.3 (line 403) | **Correct** | The sharpness example was verified numerically. |
| Corollary 3.1 (line 441) | **Correct** | $\operatorname{Lip}_d$ is now taken in the torus distance, and the title is fixed. |
| Prop. 3.2, Barrier 1 (line 460) | **Correct** | The restriction $r\ge2\varepsilon$ is fixed. |
| Barrier 2 (line 487) | **Correct** | |
| Prop. 3.3, Barrier 3 (line 505) | **Correct** | The sign is fixed ($b=(0,-g)$). I rechecked the revised sign bookkeeping. |
| Barrier 4, [PROVED] part (line 548) | **Correct** | The two estimates of $W_{\varepsilon,a}$ are now written out. |
| Prop. 3.4 (line 577) | **Correct after a stated local fix** | Line 591 cites a "unit linear shear" for $\Phi^*\ge c_3$. A linear shear is not a flow on $\mathbb T^2$, so cite a smooth periodic shear instead (Entry 3, #25). The two-sided bound $c_2\log(2/\theta)\le\Phi^*\le C_2/\theta$ is correct. |
| Test suite for $\Phi^*$, item 2 (line 593 ff.) | **Correct** | It uses Lemma 5.0(2). |
| **Prop. 5.2, part 1** (log-damped maximal bound, lines 752–785) | **Correct** | Every constant checked. |
| **Prop. 5.2, part 2** (meta-barrier, lines 760–795) | **Correct after a stated local fix** | Line 795 uses an inequality in the wrong direction: $\psi(\log4)$ must be replaced by $\psi(\log(4\sqrt2))$. The conclusion is unchanged in substance. |
| Remark after Prop. 5.2 (line 797) | **Unproved** | "Yields the valid bound $\mathcal A_{1+\theta}\ge c\log L/\log(2/\theta)$": no proof is given. Label it a heuristic or write it out. |
| **Prop. 5.3**, Barrier 5 (lines 803–835) | **Correct** | Every geometric estimate checked: the points stay fixed at level $H\approx0.281$, and the gain, loss and ratio all hold. |
| Line 647 note ($c_\kappa L\le10A_R+A_\infty$) | **Correct** | This uses $\log$-Lipschitz bounds for the $L^\infty$ part and Step 3 for the rectangles. |
| Prop. 4.1, §4.1 (lines 612–626) | Withdrawn or downgraded as requested | The cat-map claim is withdrawn. The baker identity is correct, with total variation $2^B/5$. The realization cost and the strip-exchange bound are now labelled open. Fixed. |
| §1.4, §2.4, §3.3, §4.2, §5.4 | Heuristic or numerical, as labelled | §2.4 item 2 now states the grid and the discrete distance, and the script is in `scripts/`. I did not rerun it. |
| Summary §5.6 (lines 874–883) | Comment | See Entry 3, #22: "rules out all vertical-shear + bi-Lipschitz-rectangle schemes" holds only with the model's charge on rectangle moves. |

---

## Entry 1 — 2026-11-26 11:15 EST (snapshot of `research.md` with 423 lines, §§1–2)

### 1. Theorem 2.1 (lines 225–378): Correct

I checked every step independently. Below, $\pi$ is the restricted measure of Step 1, and $\pi_{i-1}$ is its push-forward under $(u,v)\mapsto(u_{i-1},v_{i-1})$.

**What the proof actually shows.** Steps 2–6 never use mixing; it enters only through the lower bound on the left side. They prove the following. Let $\Psi=\psi_N\circ\dots\circ\psi_1$ be any composition of Type R and Type S moves. Let $\pi$ be any measure on pairs, supported off the null set $\mathcal N$, with both marginals bounded by Lebesgue measure. Then
$$\int\log\frac{d_\varepsilon(u_N,v_N)}{d_\varepsilon(u_0,v_0)}\,d\pi\ \le\ 10A_R+2M_R\Big(1+\log\big(1+4(2+4K_\varepsilon)A_S/M_R\big)\Big),\qquad M_R=1+\sum_{i\in\mathcal R}|R_i|.$$
Mixing is used only to obtain the lower bound $\frac\kappa8\log\frac{r_0}{\varepsilon}$ on the left side. It may help to state this inequality separately, since it is the reusable part.

**Step 1 (lines 238–253).**
- Marginals of $\pi_0$: for fixed $u$, $\int\mathbf 1_{d(u,v)<\varepsilon}/|B_\varepsilon|\,dv=1$.
- Mass: $\pi_0\ge\kappa|E|$ holds because $|K\cap E^c|\ge\kappa|K|$.
- Discarded mass: at most $\delta+2r_0$.
- Arithmetic: $\kappa(\tfrac12-\delta)-\delta-\tfrac\kappa8\ge\kappa(\tfrac14-\tfrac\kappa8)>\tfrac\kappa8$, using $\delta\le\kappa/8$ and $\kappa<\tfrac12$.
- If $u_N\in S$ and $v_N\in A_1^c$, then $d(u_N,v_N)\ge r_0$.

All correct.

**Step 2, identity (2.1).** The telescoping over the times $0,t_1-1,t_1,\dots,t_M,N$ is exact. Between consecutive visit times of $u$, its $x$-coordinate is constant, because rectangles not containing $u$ fix it and shears preserve $x$. The script checks the identity numerically on every sampled pair (`assert` in `pair_test`).

**Step 3, bound (2.2).**
- *Isometry.* A half-turn $z\mapsto2c-z$ and a quarter-turn $z\mapsto c+J(z-c)$ with $J\in SO(2)\cap GL_2(\mathbb Z)$ are both isometries of $\mathbb T^2$. So pairs with both points inside $R_i$, or both outside, keep their distance.
- *Crossing pairs.* The torus geodesic from $z\in R_i$ to $w\notin R_i$ lifts to a segment that leaves the lifted rectangle. This uses injectivity of the embedding. Hence $d(z,w)\ge\ell(z)$.
- *Layer cake.* $\int_{R}f(\ell)=f(s_2/2)|R|+\int_0^{s_2/2}(-f')(t)\,|\{\ell<t\}|\,dt$ with $|\{\ell<t\}|\le2(s_1+s_2)t\le4Dt$.
- *Arithmetic.* The first term is at most $4\sqrt2D^2\log(1+s_2/(2\sqrt2D))\le2Ds_2$, doubled to $4Ds_2$. The second term is $2Ds_2\log(1+2\sqrt2D/s_2)$. Then $v\log(1+3/v)\le\log4$ on $(0,1]$. Total $\le(4+2\log4)D^2<10D^2$.
- *Reduction to all moves.* Replacing the first sum of (2.1) by $\sum_{i\in\mathcal R}\log^+$ is legitimate, because a rectangle that contains neither point contributes $0$.

All correct.

**Step 4, bound (2.3).**
- $|g_j(x_a)-g_j(x'_a)|\le|Dg_j|(\gamma_a)$ holds at continuity points of $g_j$, for either arc. This uses periodicity, $Dg_j(\mathbb T)=0$.
- $d_\varepsilon$ is $1$-Lipschitz under vertical shifts, and $d_\varepsilon(u_{t_a},v_{t_a})\ge r_a$.
- *Choice of $J$.* For $r_a<\frac14$ take $2^{-(k+2)}\le r_a<2^{-(k+1)}$. The closed arc has length $<2^{-(k+1)}$, so it lies in an interval of $\mathcal D_k$ or of $\mathcal D'_k$ according to $a_0\bmod2^{-k}$. Also $|J|=2^{-k}\le4r_a$, and $k<K_\varepsilon$ because $r_a\ge\varepsilon\ge2^{-K_\varepsilon}$.
- *Charging.* $T_0\subset I_0(u)$. If $t_a=\tau_r(u)$, then $T_a\subset I_r(u)$ because $t_{a+1}\le\tau_{r+1}(u)$. The $t_a$ are strictly increasing, so the charging map is injective on each of $u$ and $v$.

All correct. Numerically, on about $2\times10^4$ pairs per composition: no shear segment exceeds $\log(1+4\mu_{T_a}(J)/|J|)$ (maximal excess $6\cdot10^{-14}$), $J$ always contains the arc, and (2.3) holds for every pair.

**Step 5 (weak type on segments).**
- $\nu(\mathcal P)=1+\sum|R_i|$ holds because $u\mapsto u_{i-1}$ preserves area.
- *Checkpoints.* Take a segment $\{a+1,\dots,b-1\}$ that contains no checkpoint, and let $m$ be the last index with $s_m\le a$. It lies in $\{s_m+1,\dots,s_{m+1}-1\}$, or after $s_p$. By minimality its $W_J$-increment is then $\le\lambda|J|/2$.
- *Each checkpoint.* It contributes measure $\le|J|$, because $u\mapsto u_{s_m}$ preserves area and the condition forces $u_{s_m}\in J\times\mathbb T$.
- *Summation.* Each $\mathcal D_k$ and each $\mathcal D'_k$ is a partition of $\mathbb T$. This gives the factor $2+4K_\varepsilon$.

All correct. Numerically, $\nu(Y>\lambda)\le B_S/\lambda$ held for all $\lambda\in\{2^{-1},\dots,2^7\}$ in every test. The margin was a factor of 20–60, as expected from the union bound over scales.

**Step 6.**
- $\int_{\lambda_0}^\infty\frac{4B_S}{\lambda(1+4\lambda)}d\lambda=4B_S\log(1+\frac1{4\lambda_0})\le B_S/\lambda_0=M_R$.
- $x\mapsto x(1+\log(1+c/x))$ is increasing: its derivative is $1+\log(1+c/x)-\frac{c}{x+c}\ge0$.
- The final arithmetic $4(2+4K_\varepsilon)\le32L$ needs $L\ge2.7$. This holds since $\varepsilon<(\kappa/16)^2<2^{-10}$ gives $L>6.9$.
- $\log\frac{\kappa}{16\varepsilon}>L/2$ holds for $\varepsilon<(\kappa/16)^2$.

All correct.

**Imprecision at line 233 (stripes corollary).** With $\kappa=\tfrac14$ the hypotheses of the theorem need $\varepsilon=2h<\kappa/16=\tfrac1{64}$, that is $h<\tfrac1{128}$, not $h<\tfrac1{32}$. The displayed explicit form needs $2h<(\kappa/16)^2$. As stated, with an unspecified $c$ and the "$-1$", the claim is still true, because the constant from the theorem is tiny ($c\approx\kappa/(16\cdot20)$). But the condition should read $h<1/128$, or "for $h$ small".

That $A_h$ is $\tfrac14$-mixed at scale $2h$ is correct. The vertical-chord bound gives $|\,|K\cap A_h|/|K|-\tfrac12|\le h/(2\pi\cdot2h)=1/(4\pi)<\tfrac14$.

**Scope.** The model has only vertical shears, half-turns of rectangles and quarter-turns of squares. The proof uses in an essential way that between rectangle visits only the $y$-coordinate changes. It says nothing about horizontal shears, other rotations, or general flows. With both shear directions, Cooperman (2023) already gives $\gtrsim L$ for shear-at-each-time flows, so the two-direction model is a different question.

**Novelty.** As far as I can tell this is new. The model is the one posed as Q1 in `brief.md`, and with the construction of `sweeping-parallel-bands.tex` the bound is sharp up to constants within the model. It settles Q1 in the discrete model. It does not by itself say anything about $c^*(p)$ for flows.

**Numerical tests** (`referee-scripts/thm21_test.py`, about 70 s).
- My implementation of $W$ for $B=8$, $J=2$ (604 steps) reproduces $W^{-1}(A_1)=A_h$ exactly on $2\times10^4$ random points.
- On $W$ with $\varepsilon=2h$: $\mathbb E_\pi[\log(d_\varepsilon(u_N,v_N)/\varepsilon)]=1.84$, against the bound $447$. Also $\int\widetilde F_S=24.4\le93.4$ and $\mathbb E[\sum\log^+]=3.56\le10A_R=261$.
- Five random compositions (60–200 moves, $\varepsilon=2^{-9},2^{-10}$): all pointwise checks pass, and all integrated bounds hold.

### 2. Proposition 1.1 (lines 16–74): Correct

Checked:
- **Counts (lines 22–27).**
  - Quarter turns: $\sum_j(n^jh)^{-2}\le2h^{-2}$.
  - Half-turns: $8\ell^{-2}$ per width (4 half-turns per row, 2 exchanges per column, $1/\ell$ rows, $1/\ell$ columns), so at most $9h^{-2}$.
  - $4/h$ shears and $2n$ translations, so $N\le12h^{-2}$.
  - The strip widths of $S_t$ and their complements are at least $\tau/2=h/8$.
- **Hessian (lines 31–36).** On $\|z\|_{2q}=1$, $\partial_i^2H=(2q-1)z_i^{2q-2}-(2q-2)z_i^{4q-2}\in[0,2q-1]$ and $|\partial_1\partial_2H|\le2q-2$. Hence $|D^2H|\le4q$.
- **Gradient (line 37).** $|\nabla H|\le\|z\|_{2q}$ on $G$.
- **Exceptional area (lines 38–39).** It is $4(1-2^{-1/q})+4\mu|G|\le20\mu$, using $|\{H<s\}|=2s|G|$.
- **Pointwise bound (line 41).** $|D(\chi(H)\nabla^\perp H)|\le|\chi'||\nabla H|^2+|D^2H|\le2/\mu+4q\le10/\mu$.
- **Scaling (line 43).** Conjugation by $\mathrm{diag}(s_1/2,s_2/2)$ multiplies the pointwise norm by at most the aspect ratio. Here that is $\le2$, since quarter turns are used only on squares.
- **Translations (line 44).** Cost $2|s|$, gradient $\le2|s|/\mu$.
- **Exceptional areas and $M$ (lines 45–47).** The exceptional areas sum to $\le60h^6<h^2$. The time change contributes a factor $2N$, so $M\le C h^{-10}$.
- **Parameters (lines 57–61).** For $n\ge12$: $(n-4)\log(n-4)<2L$ by minimality. Also $n\log n\le\frac{15}8(n-4)\log(n-4)$, since $\log(n-4)/\log n$ increases and equals $0.837$ at $n=12$. And $n-4<4L/\log L$.
  - Clarification for $n=8$: there $h^{-1}\le\varepsilon^{-4}$ can fail (for $L\in[4,4.16)$). But $M\le C_3 8^{80}$ is then an absolute constant, so $M\le C_5\varepsilon^{-40}$ still holds.
- **Hölder and Jensen (lines 62–73).** These are correct. $M^\theta\le C_5^\theta e^{K}$ is bounded when $L=1/\theta$.

The argument is the one sketched in `brief.md`, item 1, and `refs/stronger-gradient-norms.md`. This entry verifies it rather than adding something new.

Notational point: line 43 uses $L=\operatorname{diag}(s_1/2,s_2/2)$, which clashes with $L=\log(1/\varepsilon)$.

### 3. Remark after Proposition 1.1 (line 76): heuristic

The computation is right for each shear smoothed separately with collar $\mu\le h/4$:
$$\|D_xS_t\|_{L^p}\ge(Bh/4)\,\mu^{1/p-1}\ge B(h/4)^{1/p},$$
and summing over the $4/h$ shears gives $B(4/h)^{\theta/(1+\theta)}$. Invariance under reparametrization of time is also right.

The phrase "regardless of time reparametrization or collar optimization" overstates what is shown, for two reasons.
1. Consecutive shears with no other map between them can be merged into one shear whose staircase profile is smoothed into a ramp. That lowers the $L^p$ cost. In $W$ at most a bounded number of shears lie between consecutive labels of the finest columns, so only a constant factor changes.
2. Nothing here bounds other smooth flows that approximate the same piecewise isometry.

This should be labelled a heuristic about this realization.

### 4. Observation on Crippa–De Lellis (line 83): Correct

In `refs/crippa-de-lellis.pdf`, display (14) (proof of Theorem 2.1) bounds the term (12) by $\|M_{2R}[(M_{\tilde R}Db)\circ X]\|_{L^p}\le c_{n,p}^2L^{1/p}\|Db\|_{L^p}$. Here $c_{n,p}\asymp(p-1)^{-1}$ is the $L^p$ bound of the maximal operator.

Proposition 2.3 converts $A_p$ into $\operatorname{Lip}\le\exp(c_nA_p/\varepsilon^{1/p})$. Theorem 6.2 then gives $M\ge\beta^{-1}\log\frac1{6\varepsilon}$ with $\beta\asymp(p-1)^{-2}$, up to the fixed $\eta$-dependence.

One further point: the compactness step at the end of the proof of Theorem 6.2 gives no explicit constant for $\varepsilon\in(\varepsilon_0,\frac14)$. Step 1 of Proposition 1.2 is what replaces it.

### 5. Proposition 1.2 (lines 87–178): Correct after a local fix

**Fix needed at line 95.** The text says that $\tilde X_t(x)=X_t(x)-c(t)$, with $c(t)=\int_0^t\bar v$, together with $\tilde b=b-\bar v$, is a flow, and then uses $|\tilde b(t,\tilde X_t(x))|$ at line 97. But
$$\tfrac{d}{dt}\tilde X_t(x)=b(t,X_t(x))-\bar v(t)=\hat b(t,\tilde X_t(x)),\qquad \hat b(t,z):=b(t,z+c(t))-\bar v(t),$$
which is not $\tilde b(t,\tilde X_t(x))$ unless $b(t,\cdot)$ is translation invariant. The fix is to replace $\tilde b$ by $\hat b$ at line 97. Then:
- $\|\hat b(t,\cdot)\|_{L^1}=\|\tilde b(t,\cdot)\|_{L^1}\le C_{\rm PW}\|D_xb(t,\cdot)\|_{L^1}$, by translation invariance of Lebesgue measure;
- $\tilde X_t=X_t-c(t)$ has compression constant $\kappa'$;
- the chain at line 97 holds verbatim.

**Notational fix at lines 133–134.** $M_{\varepsilon,2}$ uses radii up to $2$, so $B_s(x)$ must be the Euclidean ball in $\mathbb R^2$ applied to the $\mathbb Z^2$-periodic lift. Step 4, line 161, uses exactly this. Say so in the definition.

**Everything else checks.**
- *Step 1.* The near-boundary area is $\le4\varepsilon r$. The lower bounds $\kappa'\kappa^2\pi^2\varepsilon^3/16$ and $\kappa\kappa'/64$ hold. $\int f(\tilde X_1x)\,dx\ge\kappa'\int f$ holds because $|\tilde X_1^{-1}\Omega|\ge\kappa'|\Omega|$.
- *Step 2.* Marginals $\le1/\kappa'$. $J(1)=0$. $J(0)\ge\frac{\kappa\kappa'}4\log\frac1{8\varepsilon}$, and $8\varepsilon<\varepsilon^{1/4}$ exactly when $\varepsilon<8^{-4/3}=\frac1{16}$.
- *Step 3.*
  - $\phi'_\varepsilon\le2/(r+\varepsilon)$.
  - The ray estimate $|f(x)-\fint_Bf|\le\frac{r^2}{2|B|}\int_{B_r(x)}\frac{|Df(z)|}{|z-x|}dz=\frac2\pi\int\cdots$ holds, using $\int_{|z-x|/r}^1s^{-3}ds\le\frac{r^2}{2|z-x|^2}$.
  - The dyadic sum gives $\le8r\sup_s\fint_{B_s}$.
  - $\fint_{B_s}|D\tilde v|\le4\fint_{B_{2s}}|Dv|$ for $s>\varepsilon$, and $|D\tilde v|\le8\pi\fint_{B_{2\varepsilon}}|Dv|$.
  - So the constant in the claim (line 138) is $C=64\pi$.
  - $\|v-\tilde v\|_{L^1}\le\varepsilon\|Dv\|_{L^1}$.
- *Step 4.* The good-$\lambda$ splitting with the weak-type constant $9$ gives $18$, and the 25 cells of $[-2,3]^2$ give $450$. The $L^p\to L^1$ integration gives $1+450\cdot2^{p-1}/(p-1)$. The $p=1$ bound uses $M_{\varepsilon,2}g\le\frac{100}{\pi\varepsilon^2}\|g\|_{L^1}$.

**Novelty.** The method is that of Crippa and De Lellis, with a single-scale logarithmic functional and a maximal function restricted to scales in $[\varepsilon,2]$. `brief.md` (item 3) treats the dependence $p-1$ as known. I know of no reference that states the explicit form $\max(\min(p-1,1)L,1)$ with all constants, but it is a routine adaptation, not a new result.

### 6. Remark "$\int_0^1\|D_xb\|_{L\log L}\,dt\ge cL$" (lines 180–184): Correct after a local fix

The displayed inequality at line 182 is correct (I re-derived it). But "directly implies" skips the conversion to the Luxemburg norm, which the brief asks for. Here is the conversion.

Let $\Phi(s)=s\log^+s$, a finite Young function. Let $\lambda=\|g\|_{L^\Phi}$, so $\int\Phi(|g|/\lambda)\le1$, and let $A=\|g\|_{L^1}$.
1. $s\le e+\Phi(s)$ for all $s\ge0$, so $A\le(1+e)\lambda$.
2. $\log^+(ab)\le\log^+a+\log^+b$ and $x\log^+(1/x)\le1/e$ give
$$\int|g|\log^+\frac{2|g|}{A}\le\lambda\int\Phi(|g|/\lambda)+A\log^+\frac{2\lambda}{A}\le\lambda+\frac{2\lambda}e.$$
3. Hence, dropping the $\min$ at line 182, $\|M_{\varepsilon,2}g\|_{L^1}\le A+450(1+2/e)\lambda\le785\,\|g\|_{L^\Phi}$.
4. Insert this and $\|D_xb\|_{L^1}\le(1+e)\|D_xb\|_{L^\Phi}$ into the time integral of the bound at line 157:
$$\frac{\kappa\kappa'}{16}L\le\frac{C}{(\kappa')^2}(785+1+e)\int_0^1\|D_xb(t)\|_{L^\Phi}\,dt.$$

The same holds for any Young function $\Phi\ge s\log^+s$, for example $s\log(e+s)$.

**Novelty.** Not new. Crippa–De Lellis, Remark 2.4 and the introduction (credited to H. Koch), state that their Lipschitz estimates hold for $Db\in L\log L$. Léger's slides also note that "$L\log L$ is ok" for the mixing problem. The line-184 comment about an "exact parallel" between the two gaps is a heuristic.

### 7. Lemma 2.2 (lines 386–392): Correct

- *Upper bound on $I$.* $m_{B_2}\le2c_I$ on $I$: any window from $x\in I$ that meets $B_2$ has $r\ge|I|$. Then either $(x-r,x+r)\subset(y-2r,y+2r)$, or $r>\frac14$ and $m_{B_2}(y)\ge|B_2|$.
- *Lower bound.* $m_B\ge\lambda_I/4$ on $I$, with $r=\min(2|I|,\frac12)$.
- *Tail.* $|\{x\in I:m_B>t\lambda_I\}|\le12|I|/t$ for $t\ge4$, using three periodic copies and the 1D weak-type constant $2$.
- *Total.* $2(\log4+\log12+1)=9.74<10$.

Numerically (`referee-scripts/lemma22_thm23_test.py`, 512 cells, sets ranging from one cell to a Cantor-type set), the BMO norm of $\phi$ is $0.85$–$0.95$.

**Novelty.** Not new. Coifman and Rochberg (1980) show that $\log Mf\in\mathrm{BMO}$ with a dimensional bound, and $\phi=-\log M(\mathbf 1_B)$ is a truncated case.

Minor: $\phi$ is finite everywhere because $m_B\ge|B|>0$, using $r=\frac12$.

### 8. Theorem 2.3 (lines 394–409): Correct

- $V_N$ is the image of $V(B)$ under the composition, so $|V_N|=|V(B)|$.
- Shears preserve fibre measures.
- For a map supported in $I_k\times J_k$: $\int_{I_k}(\tilde\rho-\rho_{k-1})=0$ and $|\tilde\rho-\rho_{k-1}|\le|J_k|$. BMO duality then gives an increment $\le10|R_k|$.
- The union with $B\times\mathbb T$ changes $\rho$ only where $\phi=0$.
- The final weak-type step gives $\frac{3a}4\log^+\frac a{24w}\le10\sum|R_i|$, so the constant is $40/3\le14$.

Notational point: define $u_k:=f_k\circ\dots\circ f_1(u)$ in the statement. In §2.2 the trajectory was defined with the $\psi_k$.

**Sharpness remark checked.** The recursion is $T(k)=T(k-1)$, then the half-turn of the column $[0,2^kw)\times\mathbb T$ by squares of side $2^kw$, then $T(k-1)$. Its cost is $\sum D^2=\sum|R_i|=\log_2(1/w)$, and numerically every point visits $[0,w)$ for $K=6,8,10,12$.

Caution: the shorter "V-shaped" orders, up once and down once, do not visit all points. The recursion is needed.

**Novelty.** Probably new as a statement, but it is lemma-level and uses standard BMO duality. The parenthetical claim at line 384 ("yields $A\gtrsim\sqrt L$") is not proved in the text, and I did not check it.

### 9. Remarks on the non-[PROVED] parts of §§1.4 and 2.4

- **Lines 197–199.** By the argument of Step 3 of Thm 2.1, a crossing pair has $d(u,u')\ge\ell_x(u)$, the horizontal distance to an edge of $U$. Integrating over both marginals gives
$$\int\log^+\frac{d(Su,Su')}{d(u,u')}\,d\pi\le4\int_0^{w/2}\log(1+|s|/x)\,dx.$$
This can be up to twice the displayed $2\int_0^w\log(1+|s|/x)\,dx$, which is not derived. Also, the shears $S_t$ have strip widths $1-t\in(0,1)$, not about $\frac12$ (line 201). Neither point affects the order $|s|\log(1/|s|)$.
- **§2.4 item 1 (line 416).** This is consistent with the intermediate inequality of Theorem 2.1. With $A=O(1)$ and $K_\varepsilon\asymp\log(1/h)\asymp n\log n$, its right side is $\asymp\log n$, matching the left side $\asymp w\log(1/h)\asymp\log n$. So this example shows that the factor $\log K_\varepsilon$ in that inequality is necessary. That is worth saying explicitly.
- **§2.4 item 2 (lines 417–422).** The analytic sketch at line 418 is not a proof, and the script `/tmp/sim_spb2.c` is not in the repository, so please copy it in. I did not rerun it.
  - The reported increments for $B=12,J=2$ add up to $0.974+0.956+0.235=2.165$. The exact continuum value is $E(A_{1/144})-E(A_1)=\frac12\log144=2.485$, using $E(A_d)=\frac12(\log\frac4d+1)$.
  - The gap is presumably a grid effect: the script measures distance between pixel centres. State the grid size and the discrete definition of $\operatorname{dist}$.
  - The qualitative conclusion is plausible, because the total change $\frac12\log B$ for $J=1$ must come from moves of cost $O(1)$.

---

## Entry 2 — 2026-11-26 11:18 EST (snapshot of `research.md` with 650 lines, §§3–4)

### 10. Corollary 3.1 (lines 432–442): Correct after a stated local fix

Steps 1, 2, 4, 5 and 6 of Theorem 2.1 use only two facts: each map in $\mathcal R$ fixes $\mathbb T^2\setminus R_i$ and preserves area; and $\nu(\mathcal P)=1+\sum|R_i|$. Both still hold.

Step 3 holds as modified:
- *Crossing pairs.* $|\psi_iz-z|\le\operatorname{diam}R_i\le\sqrt2D_i$ for any map of $R_i$ into itself, so crossing pairs contribute $\le10D_i^2$.
- *Interior pairs.* They contribute $\le|R_i|\log^+\operatorname{Lip}(\psi_i|_{R_i})$ through the first marginal.
- *Totals.* $M_R\le1+\widetilde A_R/10$.

**Fix.** $\operatorname{Lip}(\psi_i|_{R_i})$ must be the Lipschitz constant with respect to the torus distance $d$ restricted to $R_i$. If one uses the Euclidean distance of the lifted rectangle and a side of $R_i$ exceeds $\tfrac12$, then two points of $R_i$ can be at torus distance much smaller than their lifted distance, and the bound fails. Example: $R_i$ of width $0.9$ and points at lifted $x$-coordinates $0.05$ and $0.85$; their torus distance is $0.2$, against a lifted distance of $0.8$. For half-turns and quarter-turns the global isometry avoided this issue.

**Title.** "Continuous-time extension" overstates the result. These are still finite compositions. A smooth flow supported in $R_i$ fits the corollary only through $\log\operatorname{Lip}\le\int\|D_xb\|_{L^\infty}dt$, which is an $L^\infty$-type cost, not the $L^1$ cost.

### 11. Proposition 3.2, Barrier 1 (lines 451–476): Correct after a stated local fix

The norm bound at line 465 holds, using $\varepsilon^{-\theta}=e$. The time-one map is a rigid vertical translation, as stated.

**Fix at lines 467–469.** The strip $\{|y_1-t|\le\varepsilon\}$ meets $B_{2r}(X_t(x))$ at horizontal offsets in $[r-\varepsilon,r+\varepsilon]$. At offset $d$ the vertical chord has length $2\sqrt{4r^2-d^2}$, which tends to $0$ as $d\to2r$, that is, when $r\to\varepsilon$. So the bound "chord $\ge2r$" needs $r+\varepsilon\le\sqrt3\,r$. It suffices to take $r\ge2\varepsilon$, where the chord is $\ge2\sqrt{1.75}\,r>2r$. Integrating over $d_{\mathbb T}(x_1,t)\in[2\varepsilon,\frac14]$ gives $\frac B\pi\log\frac1{8\varepsilon}\ge cBL$.

Also, the ball should be centred at $X_t(x)$, not at $x$ (line 469). They have the same $x_1$, so nothing changes.

**Consequence (line 476).** It is correct in this precise form: no inequality $\|\int_0^1M_{\varepsilon,2}D_xb(t,X_t(\cdot))\,dt\|\le C(\theta)\mathcal A_{1+\theta}(b)$ can hold with $C(\theta)\ll1/\theta$, for any norm with $\|1\|\asymp1$. This is the familiar failure of the maximal operator on $L^1$, placed in the Lagrangian setting. It is useful, but not new in substance.

### 12. Barrier 2 (lines 478–483): Correct

- $v(x)=(-x_1,x_2-2x_1)$ has Jacobian determinant $-1$ and maps $[\varepsilon,\frac18]\times\mathbb T$ onto $[-\frac18,-\varepsilon]\times\mathbb T$, so both marginals are $\le\mathrm{Leb}$.
- $\psi_\varepsilon=1$ on $[\varepsilon,\frac38]$ and $=0$ on $[-\frac38,-\varepsilon]$, so $b(x)-b(v)=(0,1)$.
- The integrand is $\frac{1}{\sqrt2(2\sqrt2x_1+\varepsilon)}$. Its integral is $\frac14\log\frac{\sqrt2/4+\varepsilon}{(2\sqrt2+1)\varepsilon}\ge\frac18\log\frac1{8\varepsilon}$ for small $\varepsilon$.
- All distances are below $\tfrac12$, so torus and Euclidean distances agree.

### 13. Proposition 3.3, Barrier 3 (lines 496–536): Correct after a sign fix

**What checks.**
- The derivative formula at line 492 holds: change variables $x=X_tx'$, using area preservation.
- The 2-adic orthogonality argument (lines 508–513) is correct. On $S_j^\pm$ the square waves of period $P_j=2^{5-j}$ have only odd multiples of $2^{j-5}$ as vertical frequencies; on $S_0$, only odd integers. So all cross-block correlations vanish.
- The $S_0\times S_0$ term vanishes, and so do the terms $S_j^\pm\times S_j^\pm$.
- The scaling at line 523 makes the powers of $2^j$ cancel.
- The monotonicity of $g_{u_1}$ for $u_2\ge4$, the alternating-series bound with an odd number of half-periods, and the bounds $0.00022$, $0.00029$, $0.00037$ all check.

**Sign error (lines 519–521).** Carrying the signs through:
- For $x_1\in S_j^+$, $y_1\in S_j^-$: the correlation is $C_0(h_2/P_j+\frac14)$. Its odd part in $h_2$ is $C_0^{\rm odd}(h_2/P_j)$, with $C_0^{\rm odd}(v)=-v$ on $[0,\frac14]$.
- The prefactor is $(-2f(x)f(y))\cdot(-2)\cdot(g(x_1)-g(y_1))=+4f(x)f(y)$.
- So this block gives $8\int\!\!\int\!\!\int_0^{1/2}\frac{h_2}{(|h|+\varepsilon)^3|h|}\,C_0^{\rm odd}(h_2/P_j)\,dh_2$. The symmetric block gives the same.

Hence the derivative is $16\int\cdots C_0^{\rm odd}$, which is $-\mathrm{Term}_j$, not $+\mathrm{Term}_j$.

Geometrically: $b$ moves $S_j^+$ upward, and the stripes on $S_j^-$ sit $P_j/4$ higher than those on $S_j^+$. So the motion aligns them and lowers $Q_\varepsilon$.

**Numerical confirmation** (`referee-scripts/prop33_prop41_test.py`). I computed $\frac{d}{dt}$ of the block functional by a centred finite difference, directly from $K_\varepsilon=(|h|+\varepsilon)^{-2}$ and without the odd-part algebra. It equals $-\mathrm{Term}_j$ to six digits, for $j=7,8,10,12$ and $\alpha=\varepsilon2^j\in\{0,\frac1{64},\frac1{16}\}$. The value is $\mathrm{Term}_j\approx0.084$–$0.087$, so the claimed lower bound $0.0022$ is very conservative.

**Fix.** Use $b=(0,-g(x_1))$, or offset the stripes on $S_j^-$ by $-P_j/4$. Then $\frac{d}{dt}Q_\varepsilon\ge c_0L-C_1$ with the same $\|D_xb\|_{L^{1+\theta}}\le25$. The barrier is unaffected.

The claim at line 490 that $Q_\varepsilon(\mathbf 1_E-\frac12)\ge c_\kappa L$ for mixed $E$ is stated without proof. It is true: mixing at scale $\varepsilon$ gives $\iint_{d<r}|f(x)-f(y)|^2\ge c_\kappa r^2$ for $r\in[\varepsilon,\frac12]$, and then a layer-cake integration against $2(r+\varepsilon)^{-3}$ gives the bound. Add the two lines.

The remark at line 538 is a heuristic. I did not check it.

### 14. Barrier 4 (lines 540–546)

**The [PROVED] bullet is correct.** For a near-optimal plan $\gamma$ for $E$, its push-forward under a rectangle turn $R$ is admissible for $R(E)$. Also $\log\frac{d'/\varepsilon+1}{d/\varepsilon+1}\le\log^+\frac{d'}{d}$. Step 3 of Thm 2.1 then gives $W(R(E))\le W(E)+10D^2$; the reverse inequality follows by applying the same to $R^{-1}$.

The averaging step also holds. $W_{\varepsilon,a}(A_1)\ge\frac a2\log(\frac a{4\varepsilon}+1)$, as in eq. (3) of `rectangle-rearrangements-and-mixing.tex`. $W_{\varepsilon,a}(A_h)\le a\log(Ch/\varepsilon+1)=O(a)$ for $\varepsilon\asymp h$, by vertical matching. The rectangle moves of $W$ account for $\le10A_R=O(n)$, and the shears have total variation $O(n)$. So some shear has ratio $\ge c\log n\asymp\log L$. Spell out these two estimates of $W$.

The heuristic bullet was not checked.

### 15. §3.3 (lines 550–561): not checkable

The ingredients at line 554 are standard Lipschitz-truncation facts:
- $|E_\Lambda|\le C\Lambda^{-(1+\theta)}$, uniformly in $\theta$, via the weak $(1,1)$ bound;
- $\|D_xr_\Lambda\|_{L^1}\le|E_\Lambda|^{\theta/(1+\theta)}\|D_xb\|_{L^{1+\theta}}+C\Lambda|E_\Lambda|$;
- $\|r_\Lambda\|_{L^1}\le|E_\Lambda|^{1/2}\|r_\Lambda\|_{L^2}$.

But the derivation of the "genuine estimate" at line 557, through band-pass kernels and Plancherel, is not written. The optimization at lines 560–561 is right: $\Lambda=L^{1/(1+2\theta)}$ and $T\ge cL^{\theta/(1+2\theta)}=O(1)$ at $L=1/\theta$. Since this section records a failed route, writing out the derivation matters only if the display is reused.

### 16. Proposition 3.4 (lines 569–582): Correct

- The partition into $M=\max(1,\lceil\mathcal A_{1+\theta}\rceil)$ pieces of cost $\le1$ exists by continuity.
- Each backward piece, reparametrized linearly to $[0,1]$, is a smooth area-preserving flow of cost $\le1$, because $\mathcal A_{1+\theta}$ is invariant under reparametrization and reversal.
- Push-forwards of $\pi$ keep marginals $\le\mathrm{Leb}$.
- With $\kappa=\frac14$, $\delta=0$: the mass is $\ge\kappa(\frac14-\frac\kappa8)=\frac7{128}>\frac1{32}$, and $r_0=\frac1{64}$.

Minor points:
1. The left side $\frac1{32}\log\frac1{64\varepsilon}$ is positive only for $\varepsilon<\frac1{64}$. For $\varepsilon\in[\frac1{64},\frac1{16})$, and more generally for bounded $L$, the conclusion $c^*\ge c_1/\Phi^*$ uses $\mathcal A\ge c_0$ (Step 1 of Prop. 1.2) together with a lower bound $\Phi^*\ge c$. Say so.
2. Combining Props. 1.1 and 3.4 gives a rigorous $\Phi^*(\theta)\ge c\log(1/\theta)$: $c_1/\Phi^*\le c^*(1+\theta)\le C/\log(1/\theta)$. This makes the sketch in test item 8 unnecessary for that direction.
3. Step 3 of Prop. 1.2, with $\log$ instead of $\phi_\varepsilon$ and the strong-type $L^{1+\theta}$ bound, gives $\Phi^*(\theta)\le C/\theta$. So the reduction is consistent with $c^*\gtrsim\theta$. The open problem is exactly whether $\Phi^*(\theta)\ll1/\theta$, as stated at line 595.

**Novelty.** The reduction is elementary subadditivity. It is a useful reformulation, but it is not a deep new result.

**Test suite (lines 584–593).** These are heuristic upper bounds for particular families. Item 2 can be made rigorous in two lines: a single shear of total variation $\le1$ gives $\int\log^+\le\int\log(1+CM|Dg|)\le C$, by the weak $(1,1)$ bound. Item 8 is a sketch and needs the pointwise-gradient smoothing of Prop. 1.1 redone in the strip. The sentence at line 595, "we have **proved** $\Phi^*(\theta)\ge c\log(2/\theta)$ (via $W_\Sigma$)", should cite Props. 1.1 and 3.4 instead. "Every tested flow satisfies $\Phi^*\le C\log(2/\theta)$" is evidence, not proof.

### 17. Proposition 4.1 (lines 605–611): False as stated (cat-map part); baker part has a gap

**Cat-map part: false.** Line 607 claims $C^B$ is the time-one map of a smooth divergence-free flow on $\mathbb T^2$ with $\|D_xb\|_{L^\infty}\le2$. This is impossible.
- The time-one map of any velocity field on $\mathbb T^2$ is isotopic to the identity, so it acts trivially on $H_1(\mathbb T^2)$.
- $C^B$ acts on $H_1(\mathbb T^2)=\mathbb Z^2$ by the matrix $C^B\neq I$.
- The fields $(0,x)$ and $(y,0)$ that generate the two linear shears are not periodic, so they are not fields on $\mathbb T^2$.

The conjugate $C^BS_gC^{-B}$ is the time-one map of the periodic field $(C^B)_*v(z)=C^Bv(C^{-B}z)$, where $v$ generates $S_g$. But its cost is $\int|C^BDv\,C^{-B}|$, which is in general of order $\phi^{4B}\int|Dv|$, not $O(B)$. So the first sentence of the proposition is false, and the assertion $\mathcal A_p\le CB$ for the conjugated shear is unsupported.

**Baker part: identity correct, cost not proved.**
- The identity $(T_B^{-1}\circ S\circ T_B)(x,y)=(x,y+\frac1{10}\{2^Bx\})$ for $y<\frac9{10}$ is correct. I checked it numerically to $10^{-14}$.
- The total variation of $\frac1{10}\{2^Bx\}$ is $2^B\cdot\frac2{10}=2^B/5$: each tooth rises by $\frac1{10}$ and then drops by $\frac1{10}$. It is not $2^B/10$.
- The statement that $T_B$ is realized at $L^1$ cost $O(B)$ outside a small set is asserted without proof or reference. $T_B$ is not a piecewise isometry. It needs a construction, for example one built on the self-similar flows of Alberti, Crippa and Mazzucato, with the cost per doubling step made explicit.

The dichotomy at lines 613–616 is a heuristic.

### 18. Strip-exchange lower bound (line 618): gap

The claim is that any smooth flow performing $E_I$ (moving a vertical strip of height $1$ horizontally by $d$) has cost $\ge2d$. The argument says that "on every horizontal line the horizontal velocity $b_1$ must traverse distance $d$ on $R_I$ and $0$ outside". It treats points as staying on their horizontal line, and it identifies the Lagrangian displacement of points with the Eulerian field on a fixed line. Neither holds for a general flow.

The rigorous argument available is weaker. The mean displacement is zero, so the Poincaré argument of Step 1 of Prop. 1.2 gives $\int_0^1\|D_xb\|_{L^1}\,dt\gtrsim\int d(X_1x,x)\,dx\gtrsim\ell\cdot d\asymp\ell^2$. That is much less than $d\asymp\ell$. Whether exchanges cost $\gtrsim\ell$ for general flows is not established. It looks like a question of the same kind as Bressan's conjecture itself, so it should be labelled a heuristic or an open question.

### 19. §4.2 (lines 622–638): heuristic or computation within a cost model

- **Item 1.** The arithmetic $\mu_0^{-\theta}=e^3$ at $L=e^{1/\theta}$ is right. But the "final cleanup flow" is not constructed. The exceptional set consists of thin collars of total area $L^{-2}\gg\varepsilon^2$, and it can fill whole $\varepsilon$-disks. A flow that mixes such collars at scale $\varepsilon$ with $\|D_xb\|_{L^\infty}\le C$ over time $\approx L$ needs a construction. This is the same difficulty that Prop. 1.1 avoids by taking $\eta=h^2\ll\varepsilon^2$.
- **Item 2.** The algebra is right: $m$ cancels, and with $X=K\log B$ the parameter inequality $X/\log X\le B+K$ of `stronger-gradient-norms.md` gives the minimum $\asymp1/\log(1/\theta)$. But this assumes $\|D_xb\|_{L^{1+\theta}}\approx\|D_xb\|_{L^1}a^{-\theta/(1+\theta)}$ with the stated active fraction $a$. It is a lower bound for this cost model, not for every realization of such schemes. The label "[PROVED FOR MULTI-STAGE PARALLEL SWEEPS]" should say "within the stated cost model".
- **Item 3.** Heuristic, as labelled.

### 20. §4.3 summary (lines 642–650)

- "Q1 COMPLETELY SOLVED" is accurate for the discrete model of §2.1. Theorem 2.1 is correct and sharp there. It is not a statement about general flows.
- The four barriers stand after the fixes above, notably the sign in Barrier 3.
- "Verified $\Phi^*(\theta)\asymp\log(1/\theta)$ on 9 test families" should read "the lower bound $\Phi^*\gtrsim\log(1/\theta)$ is proved (Props. 1.1 + 3.4); the upper bound is checked heuristically on 9 families".
- Prop. 4.1 should be withdrawn or restated without the cat map.

---

## Entry 3 — 2026-11-26 11:46 EST (snapshot of `research.md` with 883 lines, as of 11:41: revisions of §§1–4 and new §5)

### 21. Revisions responding to Entries 1–2

I checked the revised text of every item listed in §5.5. All fixes are made correctly. In particular:
- Prop. 1.2: the flow of the translated field $\hat b$ (line 95).
- The $L\log L$ conversion (lines 184–188).
- Prop. 3.2: $r\ge2\varepsilon$ and the chord $\sqrt7\,r$.
- Prop. 3.3: the sign. With $b=(0,-g)$ the integrand on $S_j^+\times S_j^-$ is $-4f(x)f(y)\,h_2/((|h|+\varepsilon)^3|h|)$, which gives $+\mathrm{Term}_j$. This agrees with my finite-difference computation.
- Barrier 4: the two estimates of $W_{\varepsilon,a}$.
- §4.1: the cat-map claim is withdrawn and the strip-exchange bound is downgraded.
- The two-line proof that $Q_\varepsilon(\mathbf 1_E-\frac12)\ge c_\kappa L$ (line 499).
- The rigorous proof of test-suite item 2 (line 595). The bound ratio $\le1+2M_{\mathbb T}(g')(u_1)$ is correct, because the arc from $u_1$ to $v_1$ lies in $(u_1-r,u_1+r)$ with $r=d_{\mathbb T}(u_1,v_1)\le\frac12$.

### 22. Lemma 5.0 and Theorem 5.1 (lines 657–743): Correct

**Lemma 5.0.**
- (1) For $k\ge2$, $J\subset[x-|J|,x+|J|]$ with $|J|\le\frac14$. The cases $k=0,1$ use $r=\frac12$.
- (2) This is Vitali in $(-\frac12,\frac32)$, which covers $\mathbb T$ twice: $3\cdot\frac2\lambda\cdot2=\frac{12}\lambda$.
- (3) $\int M_{\mathbb T}f\le\lambda_0+12\int|f|\log^+\frac{2|f|}{\lambda_0}$, and $\log^+u\le u^\theta/\theta$ gives $\frac{12\cdot2^\theta}{\theta}\lambda_0$.

All correct. Numerically (`referee-scripts/lemma50_test.py`, 4096 cells, power singularities near the critical exponent, spikes, random data), $\theta\int M_{\mathbb T}f/\|f\|_{L^{1+\theta}}\le1.14$ and the ratio in (1) is $\le1.29$.

**Theorem 5.1.** The new step is the pointwise bound
$$Y_\varepsilon(u,r)\le2\sum_{j\in I_r(u)\cap\mathcal S}M_{\mathbb T}(g_j')(x_r(u)).$$
It holds because the maximum over $J$ of a sum is at most the sum of the maxima, and each $J$ in the maximum contains $x_r(u)$.

The rest follows:
- Each $j\in\mathcal S$ lies in exactly one $I_r(u)$, and there $x(u_j)=x_r(u)$.
- $u\mapsto u_j$ preserves area, and $\int_{\mathbb T^2}\phi(x(z))\,dz=\int_{\mathbb T}\phi$.
- Jensen applies on $(\mathcal P,\nu/M_R)$ with $\nu(\mathcal P)=M_R$ exactly.
- $x\log(1+C/x)$ is increasing, and Bernoulli's inequality $(1+K)^t\ge1+Kt$ holds for $t\ge1$.

All correct. Nothing in part (a) depends on $\varepsilon$ any more. The truncation $d_\varepsilon$ is needed only for the left side in part (b).

**Sharpness within the model.** I checked this: the claim at line 743 that the rate is sharp holds in the following sense.
- At $L\asymp1/\theta$, the composition $W$ with shears smoothed at width $\mu\ge h^{C}$ has $\|g'\|_{L^{1+\theta}}\le|s|\mu^{-\theta/(1+\theta)}\cdot O(1)$, because $\mu^{-\theta}=e^{O(\theta L)}=O(1)$. So $A_R+A_{S,1+\theta}\lesssim L/\log L\asymp L/\log(1/\theta)$.
- For $L\gg1/\theta$, tile this composition periodically at the period of the stripes it produces and repeat. Periodic tiling at period $h_0$ preserves both $\|D_xb\|_{L^p}$ and $\|g'\|_{L^{1+\theta}(\mathbb T)}$, so the cost adds up to $\asymp L/\log(1/\theta)$.

Please record this upper bound for the model explicitly, since line 743 only cites Prop. 1.1, which is a statement about flows.

**Scope of the "significance" claims (lines 743, 848, 883).** "No modification … within the class … can ever beat $c^*(1+\theta)\ge c/\log(2/\theta)$" is correct for schemes whose rectangle moves are charged $10D_i^2+|R_i|\log^+\operatorname{Lip}_d$. It does not cover two kinds of scheme:
1. Schemes whose localized moves are realized by flows with small $L^{1+\theta}$ cost but large $\log\operatorname{Lip}$. A localized flow inside a rectangle may itself stretch exponentially at low $L^{1+\theta}$ cost.
2. Schemes using rigid turns whose smooth realization costs less than $D^2$.

So the statement is about the discrete model, not about smooth realizations of these schemes. Please qualify the summary at line 883 accordingly.

**Novelty.** As far as I can tell, Theorem 5.1 is new. With Theorem 2.1, it settles the model question for both the $L^1$ and the $L^{1+\theta}$ charge on shears.

### 23. Proposition 5.2 (lines 751–797)

**Part 1 (log-damped maximal bound): Correct.**
- *Pointwise inclusion.* Hölder applies because $B_r$ with $r\le\frac14$ embeds in $\mathbb T^2$. Then $r<\lambda^{-1/2}$, so $M_{1/4}g>\frac12\lambda\log\lambda$.
- *Weak-type bound.* $25\cdot4=100$.
- *Layer cake.* $\int_4^\infty e^{-\theta u}u^{-1}du\le\log(2/\theta)+1$ in both cases.
- *Final constant.* $e^4+400+400\log(2/\theta)<1100\log(2/\theta)$, which needs $\log(2/\theta)\ge0.65$.

**Part 2 (meta-barrier): Correct after a stated local fix.**
- The shear and its norm are fine: $\mu^{-\theta}\le4^\theta e$, so the norm is $<8e+16<40$.
- The pairing is fine: it maps $[\mu,\frac1{16}]\times\mathbb T$ onto $[-\frac1{16},-\mu]\times\mathbb T$ with Jacobian $-1$.
- The substitution gives exactly $\frac14[\psi(s(\mu))-\psi(s(\frac1{16}))]$, with $s(x_1)=\log\frac1{2\sqrt2x_1+\varepsilon}$.

**The error is at line 795.** To bound the difference from below we need an *upper* bound on $s(\frac1{16})$. The text instead shows $\frac{\sqrt2}8+\varepsilon<\frac14$, which gives the *lower* bound $s(\frac1{16})>\log4$. That is the wrong direction. The correct bound is $s(\frac1{16})\le\log\frac8{\sqrt2}=\log(4\sqrt2)\approx1.73$, since $\frac{\sqrt2}8+\varepsilon\ge\frac{\sqrt2}8$.

**Fix.** Replace $\psi(\log4)$ by $\psi(\log(4\sqrt2))$ in the statement (line 766), in the proof (line 795), and in the condition $\psi(L-\log2)\ge2\psi(\cdot)$ at line 768. Nothing else changes.

**Scope.** The hypothesis covers single-time-slice inequalities for the symmetric radial functional with the dot-product numerator, integrated against a fixed $\pi$. It does not cover functionals with Lagrangian weights, such as Jabin's damping, or time-integrated maximal functions. Barrier 1 covers the latter separately.

**Remark at line 797: unproved.** It asserts that Part 1 combined with Jabin's damping weight "yields the valid bound $\mathcal A_{1+\theta}(b)\ge c\frac{\log L}{\log(2/\theta)}$". No argument is given. Either write it out (the definition of the weighted functional, its derivative, and how $M^{\log}$ enters) or label it a heuristic.

### 24. Proposition 5.3, Barrier 5 (lines 803–835): Correct

I checked each step.
- **Exact rotation.** With $q=10$, $H(\frac14,\frac34)=\frac12\|(\frac14,\frac34)\|_{20}^2\approx0.281\in[\frac18,\frac38]$, where $\chi\equiv1$. All level curves have period $2|G|$, so these points turn exactly by a quarter turn at time $1$.
- **Rescaled points.** $p_w^{(k)}=(\frac12-\frac34\ell,(2k+1)\ell+\frac14\ell)$ and $p_b^{(k)}$ are correct.
- **Distance bound.** A segment from a point of a set to a point of its complement meets the boundary, so $\operatorname{dist}(x,\partial X_1(F_0))\le|x-p|$.
- **Gain.** The vertical offset is at most $\frac54\ell$, so the squared distance is $\le s^2-\frac32\ell s+\frac{34}{16}\ell^2\le s^2-\ell s$ for $s\ge4.25\ell$. The gain is $\ell\log\frac1{20\ell}$.
- **Loss.** On the central strip the loss is $10\ell(\log\frac75+1)<14\ell$, since every point there is within $5.9\ell<7\ell$ of both $p_w^{(k)}$ and $p_b^{(k)}$.
- **No loss elsewhere.** On $[0,\frac14)\cup(\frac34,1)$ there is no loss, because the line $x_1=0$ stays in the boundary.
- **Ratio.** $(2\ell)^{\theta/(1+\theta)}\ge e^{-1}$ and $\log(1/\ell)\ge1/\theta$.

The barrier is valid. Any bound "$\Delta E_{\rm sym}\le C(\theta)\mathcal A_{1+\theta}$" over unit-time flows needs $C(\theta)\ge c/\theta$. It is new, but elementary.

### 25. Proposition 3.4, revised (line 591): local fix

The bounded range $\varepsilon\in[64^{-2},\frac14)$ uses $\Phi^*(\theta)\ge c_3>0$ "from a unit linear shear". The linear shear $(x,y)\mapsto(x,y+x)$ is not the time-one map of a flow on $\mathbb T^2$. This is the same issue as the withdrawn cat-map claim.

**Fix.** Use any smooth periodic shear, for example $b=(0,\frac1{20}\sin(2\pi x_1))$ for unit time, which has $\mathcal A_{1+\theta}\le1$. Take $\pi$ to be the area-preserving pairing $u\mapsto u+(\eta,0)$ restricted to the set of $u_1$ where $|g(u_1+\eta)-g(u_1)|\ge c\eta$, with $\eta$ small. This gives $\Phi^*(\theta)\ge c_3>0$ with $c_3$ absolute.

The rest of the revised Prop. 3.4 is correct, including $c_2\log(2/\theta)\le\Phi^*(\theta)\le C_2/\theta$.

### 26. Note at line 647: Correct

A Lipschitz flow with $\int_0^1\|D_xb\|_{L^\infty}\,dt=A_\infty$ multiplies torus distances by at most $e^{A_\infty}$. The mass of $\pi$ is $\le1$, and Step 3 of Thm 2.1 handles the rectangles. Hence $\frac\kappa8\log\frac\kappa{16\varepsilon}\le10A_R+A_\infty$. Make the constant $c_\kappa$ explicit, for example $\kappa/16$ for $\varepsilon<(\kappa/16)^2$.

### 27. Not checked

§5.4 is a heuristic cost-model record, labelled as such. I did not rerun `scripts/sim_spb2.c`. Its revised description (grid $N=8/h$, pixel-centre distance) explains the gap between $2.165$ and $2.485$ that I noted in Entry 1.

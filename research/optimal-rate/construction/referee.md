# Referee report on `research.md` (Gemini 4 Neon, constructions cheaper than $L/\log L$)

Independent referee, same rules as in `~/bressan-neon-cp/REFEREE-BRIEF.md`. Line numbers refer to `research.md` as it stood when each entry was written; the snapshot time is given in each entry. Test scripts are in `~/bressan-neon-cp/referee-scripts/construct/`. Verdicts: **Correct**; **Correct after a stated local fix**; **Has a gap**; **False**.

Priority:
1. Any claimed lower bound for general smooth flows.
2. Any claimed construction of cost $o(L/\log L)$. For each construction I check the exact maps, the cost bound and the mixing, and I rerun its numerical checks.

Background results used without a new check:
- `refs/sweeping-parallel-bands.tex` (the construction, Theorem 1) and `refs/turns-and-shears.tex` (Theorem 1: the bound for turns and vertical shears).
- The results of `refs/neon-notes.md` and `refs/carbon-notes.md` that I checked in `~/bressan-neon-cp/referee.md` and `~/bressan-carbon-rate/referee.md`. These include Theorems 3.1, 3.5 (Case A), 5.5 and 5.10 and Lemmas 5.9a–5.9b of the Neon notes, and Lemma 2.2 of the Carbon notes.

## Status table

Updated 2026-11-26 17:12 EST, against `research.md` as of 17:05 (521 lines). No construction of cost $o(L/\log L)$ and no lower bound for general flows has been claimed yet.

| Claim (location in `research.md`) | Verdict | One line |
|---|---|---|
| Proposition 1.1 (lines 23–85) | **Correct** | The baker map $\beta$ equals three affinely conjugated quarter turns plus a translation, realized smoothly at cost $\le36$. The closed form (1.1) of $F_s=\beta^{-s}S_{2^{-s}}\beta^s$ holds, at cost $\le72s+2^{1-s}$. Checked exactly with rational arithmetic; the agent's checks reproduce. This closes the realization question left open in `earlier/referee.md` #17. |
| Theorem 1.2 (lines 91–155) | **Correct** | The trace bound $\int_{\mathbb T}|b_1(a,\cdot)|\le\frac{\sqrt3}4\|D_xb\|_{L^1}$, and the bound on the average number of crossings of a moving vertical front by area preservation and the Banach indicatrix. Any scheme in which a fixed fraction of the fluid crosses one sweeping front $J$ times pays $\Omega(J)$ outside the front. |
| Lemma 2.1 (lines 210–248) | **Correct** | Standard Hardy–Littlewood bounds with explicit constants. |
| Lemma 2.2 (lines 250–304) | **Correct** | Localized Crippa–De Lellis bound for arbitrary smooth flows in convex sets, charged in $L\log L$ or $W^{1,p}$ ($p>1$), plus $6D^2$ for crossing pairs. Known in substance; new as packaged. |
| Theorem 2.3 (lines 310–377) | **Correct** | $m$ phases of rational BV shears with arbitrary localized flows give $m+\widetilde A_{\rm loc}+A_S\gtrsim L/\log L$. It follows the proof of `refs/turns-and-shears.tex` with Lemma 2.2 at the localized steps. |
| Lemma 3.1 (lines 397–429) | **Correct** | Exact radial split of a circular vortex at radius $r_*$, with $\|v_{\rm in}\|_{L^1}\le\frac{2\pi}3\int_0^{r_*}s^3|\partial_s\Omega|$. |
| **Theorem 3.2** (lines 431–512) | **Correct** | A lower bound of order $\log L$ for $K$-shears plus arbitrary moving circular vortices plus $W^{1,p}$ fields ($p>2$). Every step checked: the moving disks of Neon's Theorem 5.5 relative to the reference field, the summation over bands, and the optimization over $Q$. For vortices alone the rate $\log\log(1/\varepsilon)$ was already known (`refs/earlier-attempts.md`, "adding velocity errors over scales"). The combination with shears and $W^{1,p}$ fields is new as far as I can tell. |

## Entries

## Entry 1 — 2026-11-26 17:12 EST (snapshot of `research.md` as of 17:05, 521 lines)

No section claims a construction of cost $o(L/\log L)$ or a lower bound for general flows. Proposition 1.1 is an exact construction of a single map, so I checked it as a construction: exact maps, cost, and a rerun of the numerical checks.

### 1. Proposition 1.1 (lines 23–85): Correct

*Exact maps* (Part 1).
- $T_1(x,y)=(y,1-x)$ is the clockwise quarter turn of $(0,1)^2$.
- For $x<\frac12$: $T_1(x,y)\in Z_{\rm top}$, $T_2$ gives $(2x,\frac{y+1}2)$, $T_3$ fixes it, and $T_4$ gives $(2x,\frac y2)=\beta(x,y)$.
- For $x>\frac12$: $T_1(x,y)\in Z_{\rm bot}$, $T_2$ fixes it, $T_3$ gives $(2x-1,\frac y2)$, and $T_4$ gives $(2x-1,\frac{y+1}2)=\beta(x,y)$.
- $T_2=A_{\rm top}^{-1}R_{\pi/2}A_{\rm top}$ with $A_{\rm top}(u,v)=(2u-1,4v-3)$: recomputed. Its Jacobian has determinant $1$.

*Cost.*
- The smooth quarter turn is that of `refs/sweeping-parallel-bands.tex` Lemma 4, with explicit constants.
- $|\nabla H|^2=\|\xi\|_{2p}^{4-4p}\|\xi\|_{4p-2}^{4p-2}\le\|\xi\|_{2p}^2<1$ on $G$, because $4p-2\ge2p$.
- The period is $2|G|$. $\int\chi(H)|D^2H|_F\le\int\Delta H\le8$, by convexity and the divergence theorem. $\int|\chi'(H)||\nabla H|^2\le16$, by coarea. $T_q=|G|/2\le2$. So $\int|Dv_0|\le48$.
- The affine push-forward costs $\frac{s_1s_2}4\cdot\frac{\max}{\min}\cdot48=12\max(s_1,s_2)^2$.
- Total: $12+12+12+0=36$.
- These turns are affine conjugates of rotations on $1\times\frac12$ rectangles, not isometric turns. That is exactly what the push-forward realizes; for a half turn it would be the half turn of the rectangle.

*Part 2.*
- $\beta^s(x,y)=(\{2^sx\},(\operatorname{rev}_s(k)+y)/2^s)$, by induction.
- The carry $c$ and $m=(\operatorname{rev}_s(k)+c)\bmod2^s$ are handled correctly, and $\operatorname{rev}_s$ is an involution, so $\beta^{-s}$ reads $k_{\rm new}=\operatorname{rev}_s(m)$.
- The sawtooth $u\mapsto2^{-s}(u\bmod1)$ has total variation $2^{1-s}$, so the cost is $\le72s+2^{1-s}$.
- The exceptional sets add up under composition, by area preservation.

*Numerics.*
- `referee-scripts/construct/prop11_baker_test.py` checks $\beta=T_4T_3T_2T_1$ exactly, with rational arithmetic, on $2\cdot10^4$ points: $0$ mismatches. It checks the closed form (1.1) exactly for $s=1,\dots,8$ on $2.4\cdot10^4$ points: $0$ mismatches.
- Quadrature of the turn for $p\in\{1,2,4,8\}$ gives $\int\chi|D^2H|\in[4.27,6.79]$ ($\le8$), $\int|\chi'||\nabla H|^2\in[6.28,7.55]$ ($\le16$), $T_q\le1.99$, and $T_q(\cdots)\le28.5$ ($\le48$).
- I recompiled and reran `scripts/verify_wave1.c` (in my scratchpad). Every printed line matches §§1.4, 2.3 and 3.2 exactly. For example: Test 1a error $1.944\cdot10^{-16}$; Test 2b ratio $0.2537$; Test 3 LHS $0.03019$; Test 4 ratios $0.6313,0.6236,0.5621,0.4091$; Test 4b weights as stated; Test 5 ratios $0.0538,0.0283,0.0145$.

*Novelty.* A smooth realization of the baker map at bounded cost. `earlier/referee.md` #17 noted that no such realization was on record, and `refs/neon-notes.md` §4.2 used it only heuristically. This settles that point: $\beta^B$ costs $\le36B$. Elementary, but as far as I can tell not recorded before in this project.

*The structural remark* (line 85, that $F_s$ cannot by itself beat $L/\log L$) is a heuristic, as written.

### 2. Theorem 1.2 (lines 91–155): Correct

*Part 1.*
- $f(a,y)-\bar f(y)=\int_0^1(s-\frac12)\partial_xf(a+s,y)\,ds$, by integration by parts, with the boundary term vanishing by periodicity. So this term is $\le\frac12\int|\partial_xf|$.
- For mean-zero $\bar f$ on $\mathbb T$: $\operatorname{TV}\ge2(M_++M_-)$, and $\frac12\int|\bar f|\le\frac{M_+M_-}{M_++M_-}\le\frac{M_++M_-}4$, so $\int|\bar f|\le\frac14\operatorname{TV}$.
- (1.3): $|D_xb|_F^2\ge2(\partial_xb_1)^2+(\partial_yb_1)^2$ (divergence-free), and Cauchy–Schwarz gives $\sqrt{\frac18+\frac1{16}}=\frac{\sqrt3}4$.

*Part 2.*
- If $k\le N_{\rm cross}(z)$, then $N(z;s)\ge k$ for $|s|<\delta_0$, by the intermediate value theorem on disjoint intervals.
- The Banach indicatrix with the periodized mollifier gives $N_{\rm cross}(z)\le\liminf_\eta\int_0^1\delta_\eta(h_z)|h_z'|$.
- Fatou's lemma, the change of variables $w=X_t(z)$ and uniform continuity give the trace integral. Then (1.3) is applied to $b-(\bar v_1,0)$.
- (1.5) holds because a vertical shear has $b_1\equiv0$.

*Remark on scope.* The consequence at line 155 is correct as stated: if a fraction $c_0$ of the fluid crosses one front, which sweeps once, $J$ times, then $\operatorname{cost}(b_{\rm rest})\ge\frac4{\sqrt3}(c_0J-1)$. It applies to schemes built on one sweeping front. A scheme with many fronts, or with fronts that do not sweep monotonically, is not covered, as your §1.3 item 2 notes.

*Novelty.* As far as I can tell this is a new and useful obstruction for designs of this kind.

### 3. Lemma 2.1 (lines 210–248): Correct

- Vitali with constant $9$.
- The truncated form $\frac{18}\lambda\int_{\{g>\lambda/2\}}g$.
- $\|Mg\|_p^p\le\frac{18p}{p-1}2^{p-1}\|g\|_p^p$, so the constant is $2(9p/(p-1))^{1/p}$.
- The localized $L\log L$ bound, with $\lambda_0=2\|g\|_1/|E|$.

Standard.

### 4. Lemma 2.2 (lines 250–304): Correct

- *Crossing pairs.* $\int_{\widehat\Omega}\log(1+D/\ell)\le\pi D^2(\frac12\log3+\log\frac32)=2.9996D^2<3D^2$. This is the computation of Neon's Theorem 3.1, with $r_{\rm in}\le D/2$. Both orders give $6D^2$.
- *Interior pairs.* $|v(x)-v(y)|\le8|x-y|(M|Dv|(x)+M|Dv|(y))$, with the dyadic sum $\sum_k\frac{\pi4^{-k}r^2}{2^{-k-1}r}=4\pi r$.
- $\log(r(1)/r(0))\le\int|r'|/r$. Area preservation of the zero-extended lifted flow on $\widehat\Omega$ gives $16\int_0^1\int_{\widehat\Omega}M|D\hat w|$.
- Then (2.2) or (2.3) with $E=\widehat\Omega$ give the constants $32$ and $288$.
- *Novelty.* The interior part is the Crippa–De Lellis estimate, localized. Known in substance.

### 5. Theorem 2.3 (lines 310–377): Correct

- *Step 1.* The matching.
- *Step 2.*
  - The number of shifted dyadic levels is $<\log_2(1/\varepsilon)$, giving $<3L$ partitions plus $\mathbb T$.
  - The choice of $\Gamma$ with $2^{-j}>2\varepsilon$, $j\ge1$ and $|\Gamma|\le4\tilde r$ is correct.
  - The factor $|k|$ cancels.
  - Each segment is charged once; the use of $\omega(a_1,a_3)\ge\omega(a_1,a_2)$ is legitimate.
  - The greedy checkpoint argument gives $(1+3L)A_{S,q}/\lambda$.
- *Step 3.* Jensen across the phases. $M\le S$ and $A_S\le S$. Monotonicity of $\theta(1+\log(1+\theta_0/\theta))$, and $5+12L<1+16L$ for $L>1$.
- *Scope.* The term $+m$ remains. For convex bi-Lipschitz maps, Neon's Theorem 5.11 (`~/bressan-neon-cp/research.md`, refereed there) removes it, using the centered maximal function on the first segment. The same device should apply here, since the localized maps enter only through Step 3.

### 6. Lemma 3.1 (lines 397–429): Correct

- $\partial_r\Omega_{\rm out}=\chi(r/r_*)\partial_r\Omega$.
- $\Omega_{\rm out}$ is constant for $r\le r_*/2$, so $v_{\rm out}$ is a rigid rotation near the centre and is smooth.
- $\Omega_{\rm out}=\Omega$ for $r\ge r_*$, because $\Omega(\cdot,\frac14)=0$.
- $|\Omega_{\rm in}(r)|\le\int_r^{r_*}|\partial_s\Omega|$, and $\int_0^{r_*}2\pi r^2|\Omega_{\rm in}|\le\frac{2\pi}3\int_0^{r_*}s^3|\partial_s\Omega|$.
- The agent's quadrature ratios $0.41$–$0.63$ reproduce.

### 7. Theorem 3.2 (lines 431–512): Correct

*Step 1.*
- The split $b=v_{\rm ref}+v_{\rm in}$, with the moving disks $D_t(c)=\widetilde X_t(B_\rho(c))$ of the reference flow, is the setting of Neon's Theorem 5.5, extended to a reference field that is a sum of pieces, each with its own static estimate.
- $-\partial_th\le|(v_{\rm ref}(p)-v_{\rm ref}(z))\cdot(p-z)|/r^2+|v_{\rm in}(z)|/\delta$.
- The pieces:
  - shears give $11K$, by Case A;
  - the outer vortices are bounded by Neon's Lemma 5.9a (5.15) with $\omega'=\chi\,\partial_r\Omega_i$, which vanishes for $d\le r_*/2$;
  - $w$ is bounded by Neon's Lemma 5.9b;
  - $v_{\rm in}$ contributes $\|v_{\rm in}(t)\|_{L^1}/\delta$, controlled by (3.3).
- $\mu_V((0,\frac14])\le\sqrt2A_V$, and $40\sqrt2<57$.
- The two-disk argument doubles the constants, which gives (3.6).

*Step 2.*
- $\rho_{q_{\max}}=\sqrt{R_b}\,r_{*,q_{\max}}<2\sqrt{R_b}\,s$, so $\sum6\rho_q/s<12\sqrt{R_b}\cdot\frac43=16\sqrt{R_b}$.
- $s/\delta_{q_{\min}}<\sqrt{R_b}$, so $\sum\frac23s/\delta_q<\frac89\sqrt{R_b}$.
- $\frac{152}9\sqrt2<24$. This gives (3.4).

*Step 3.*
- Case 2: $114/(384e^2)>1/26$.
- Case 3: $Q=\lceil L_0/(2Y)\rceil$ satisfies $L_0/Q>Y>2$ when $Q\ge2$, and $24e^{L_0/(2Q)}A_V\le\frac\kappa{16}L_0$.
- The unconditional bound: if $X\le\frac\kappa{32}\log L_0$, then $\frac{\kappa L_0}{4X}\ge8L_0/\log L_0>\sqrt{L_0}$, which contradicts $X>\frac\kappa{16}\log\frac{\kappa L_0}{4X}$. Here $384/114<4$ is used.

*Novelty.* The rate $\log\log(1/\varepsilon)$ for circular vortices at all radii was already known: `refs/earlier-attempts.md`, "Integrating over all scales the speed that a coarser approximation of the velocity discards gives a lower bound of order $\log\log(1/\varepsilon)$ for circular vortices at all radii". So the rate itself is not new for vortices alone. What is new, as far as I can tell, is that it holds for simultaneous sums with $K$-shears and $W^{1,p}$ fields ($p>2$), with the explicit interpolation (3.5), which gives order $L$ as $A_V\to0$. Please cite that earlier result. The phrase "previously known lower bounds … all required additional structural hypotheses" (lines 388–393) should mention it.

### 8. Non-[PROVED] sections

- §1.3 is heuristic.
- §1.4, §2.3 and §3.2 are numerical; I reran `verify_wave1.c` (item 1). I did not run `explore_mini_m.c`, which tests a conjecture.

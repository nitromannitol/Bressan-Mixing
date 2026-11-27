# Referee report on Section 6 (Proposition 6, Lemma 7) of the paper on Conjecture 1

**Scope.** The new material in `proofs/sweeping-parallel-bands.tex` at commit `cff9afa` of `~/bressan-pr4` (the PR adds it in `4fae448`):
- the paragraph after the proof of Corollary 2 (line 79);
- the added sentence of the AI statement (line 97);
- Section 6 (lines 197–303).

Line numbers refer to that file. Equation numbers are as compiled: (1) is `eq:refine` (lines 103–105), (2) is `eq:exact` (142–144), (3) is `eq:split` (253–255), and (4) is `eq:between` (279–281). Lemma 4 is `lem:turn`. I used only the paper and the five PDFs in `references/`. I did not read the research notes. I edited nothing in the repository.

**Overall verdict.** Section 6 is correct. I found no false statement and no gap:
- One justification in Step 2 of Lemma 7 (line 282) needs a one-phrase fix.
- Two sentences of the introduction paragraph (line 79) need local changes.
- One letter clash must be fixed: $J$ means both the number of widths and an arc of $\mathcal D$ in Section 6. The other style points are minor.

Every step that can be computed was also checked by computer (scripts in `/tmp/pr4-referee/`, outputs in the last section).

## Verdict table

| # | Item | Lines | Verdict |
|---|---|---|---|
| 1 | Prop. 6(i): the cost is at most $2B+15J+3$ | 208, 238 | **Correct.** The exact cost is $2B+15J+(2B-28)\frac{1-h}{B-1}$. Checked numerically for five pairs $(B,J)$. |
| 2 | Prop. 6(i): $\lvert\Phi(A_1)\triangle A_h\rvert=0$ | 203, 238 | **Correct.** |
| 3 | Definitions of turn, vertical shear and cost; inverses; area preservation | 201 | **Correct.** Optional clarification on the choice of $g$ (D3). |
| 4 | (ii): the measure $\mu$ and its marginals | 240 | **Correct.** |
| 5 | (ii): $\mu(\mathbb T^2\times\mathbb T^2)>\kappa/8$ | 240–242 | **Correct.** |
| 6 | (ii): first inequality, from Lemma 7 applied to $\Phi^{-1}$ | 244 | **Correct.** |
| 7 | (ii): second inequality | 246 | **Correct.** |
| 8 | (iii) | 248 | **Correct.** |
| 9 | Paragraph after Prop. 6 | 224 | **Correct after a local fix.** The construction's shears cost less than $2B+3$, not $2B$. The phrase "as in the construction" needs rewording (D9). |
| 10 | Outline before Lemma 7 | 226 | **Correct.** Nit: "more than" should be "at least" (D10). |
| 11 | Lemma 7: setup and identity (3) | 252–256 | **Correct.** |
| 12 | Lemma 7: BV facts and the null set $\mathcal N$ | 258 | **Correct** (see also D3). |
| 13 | Lemma 7, Step 1 | 260–272 | **Correct.** |
| 14 | Lemma 7, Step 2: inequality (4) | 278–289 | **Correct after a local fix.** The display at 283–285 needs translation invariance of $d_\varepsilon$, not only the Lipschitz property (D14). |
| 15 | Lemma 7, Step 2: the family $\mathcal D$ and the choice of the arc | 274, 286 | **Correct.** |
| 16 | Lemma 7, Step 2: the bound by $\Omega(z)+\Omega(w)$ | 290 | **Correct.** The phrase "distinct right sides" is ambiguous; rewrite it (D16). |
| 17 | Lemma 7, Step 3 (weak-type bound) | 292–296 | **Correct.** |
| 18 | Lemma 7, Step 4 | 298–302 | **Correct.** |
| 19 | Introduction: the model, the realization in Section 4, the content of Prop. 6 | 79 | **Correct.** |
| 20 | Introduction: Hadžić, Seeger, Smart and Street, Theorem 7.1 | 79 | **Correct** as a summary. |
| 21 | Introduction: Cooperman (2023) | 79 | **Correct.** |
| 22 | Introduction: "lowers the optimal rate to exactly $L/\log L$" | 79 | **Correct after a local fix.** Cite where the rate $L$ is attained, and say that Lemma 7 gives the logarithmic bound for turns alone. Replace "exactly" (D22). |
| 23 | Introduction: "increase it by an amount logarithmic in their cost" | 79 | **Imprecise.** It hides the factor $L$ inside the logarithm, which is what produces $\log L$ (D23). |
| 24 | Style: letters with two meanings | various | **Fix $J$.** Minor: $c$, $t$, $a_2$, $i$, $j$, $E$ (D24). |
| 25 | Style: coined terms | 79, 226, 252, 282, 296 | "charge" is a second name for cost. "times" is undefined as a name for the indices $k$ (D25). |
| 26 | Style: undefined notation | 226, 228 | **None.** One term is used before its definition (D26). |
| 27 | Style: commentary on how the work was developed | 97 | **None** outside the AI statement. One note on line 97 (D27). |
| 28 | Compilation and rendered pages | — | **Clean.** |

## Details

### Part (i) and the model (items 1–3)

**D1. Cost of the construction (lines 208, 238).** I checked the list of maps against Section 2 (line 102), Section 3 (lines 112–118) and Section 4 (line 171):
- **Shears $S_t$.** There are $1/\tau=4B^J$ of them. $S_t$ is the vertical shear by $B\tau\,\mathbf 1_{(t,1)}$, of total variation $2B\tau$, so together they cost $2B$.
- **Quarter turns $Q_I$.** Each $Q_I$ is $1/\ell$ quarter turns of squares of side $\ell$, so it costs $\ell$. There are $1/\ell$ columns of width $\ell$, so the quarter turns cost $1$ per width and $J$ in total.
- **Exchanges $E_I$.** In each row of height $\ell$, the exchange is four half turns:
  - the $2\ell\times\ell$ rectangle $[e-\ell/2,e+3\ell/2)$,
  - the two end pieces of size $\ell/2\times\ell$,
  - the gap $[e,e+\ell)$, a square of side $\ell$.

  I verified that this composition translates $R_I$ by $+3\ell/2$ onto $P_I=[e+\ell,e+3\ell/2)$, translates $P_I$ back, and restores the gap pointwise. Its cost per row is $(2\ell)^2+3\ell^2=7\ell^2$, so each exchange costs $7\ell$. Exactly $1/\ell-2$ columns have $e\le 1-2\ell$, and each has two exchanges. So the exchanges cost $14-28\ell$ per width.
- **Translations $T_{R_I}(\Delta)$** of the last two columns. Each is the shear by $\Delta\mathbf 1_{R_I}$, of variation $2\Delta=B\ell$, so they cost $2B\ell$ per width. Since $\sum_j\ell_j=(1-h)/(B-1)$, they cost $2B(1-h)/(B-1)<2B/(B-1)\le 16/7<3$ in total.

The total is $2B+15J+(2B-28)\frac{1-h}{B-1}$, which is less than $2B+15J+3$, as claimed. For $B=8$ it is even less than $2B+15J$.

`part_i.py` builds $W$ with exactly this list, sorted by label, with ties broken by order of introduction:
- It finds no clash of labels between distinct columns, or between columns and shears, as Step 1 of Lemma 3 asserts.
- It verifies $\mathbf 1_{A_1}(W(z))=\mathbf 1_{A_h}(z)$ on 100,000 random points, for each of $(B,J)=(8,1),(8,2),(12,2),(16,2),(8,3)$.
- Its sum of costs equals the formula above.

The negative controls in `part_i_control.py` all give thousands of mismatches:
- dropping one exchange;
- reversing the order within equal labels;
- changing one shear to $h/2$;
- flipping the directions of one coarse $Q_I$.

Dropping the first shear $S_{\tau/2}$ gives none. That is expected: it is a vertical translation by $B\tau=2h$ applied before every other map, so it only changes $V$ in Lemma 3.

**D2. The null sets in (i) (lines 203, 238).** The turns of the open squares and rectangles differ from the maps of the half-open tiles only on boundaries, which have measure zero. Each map preserves area, so the composition differs from $W$ only on a union of preimages of null sets, which is null. Then $\Phi(A_1)$ differs from $W^{-1}(A_1)=A_h$, given by (2), only on a null set. Correct.

**D3. The definitions (line 201).** These all hold:
- A turn is a bijection of $\mathbb T^2$ that maps $Z$ onto itself.
- Vertical shears preserve area, by Fubini's theorem.
- The inverses are turns or shears of the same cost: a half turn is its own inverse, $\pm\pi/2$ are exchanged, and $g$ becomes $-g$.
- The quotient map is injective on an open rectangle with sides at most $1$.

One optional clarification. The map $(x,y)\mapsto(x,y+g(x))$ determines $g$ only modulo $1$, but its cost depends on $g$. Since the lower bound holds for every choice of $g$, nothing is affected. Still, a shear is better "given with $g$", as the composition is "given with the list". Likewise, "total variation" should mean the pointwise variation. With the essential variation, the claim on line 258 that $g_k$ is continuous outside a countable set holds only for a good representative. The repair would be one clause: changing $g_k$ on a null set changes $\Phi$ on a null set, which $\mu$ does not see.

### Part (ii), part (iii) and the surrounding text (items 4–10)

**D4. The measure $\mu$ (line 240).** Since $\varepsilon<\kappa/16<1/2$, the disk of radius $\varepsilon$ on $\mathbb T^2$ has area $\pi\varepsilon^2$. So both marginals of the density $(\pi\varepsilon^2)^{-1}\mathbf 1_{d<\varepsilon}$ are Lebesgue measure, and those of the restriction $\mu$ are at most Lebesgue measure. The defining set is Borel, since $\Phi^{-1}$ is Borel. (The condition $z\in\Phi(A_1)$ is implied by "$\Phi^{-1}(z)$ lies in the band", which is harmless.)

**D5. The mass bound (lines 240–242).** I checked each subtraction:
- **Mixing.** For $z\in E$, mixing gives $\lvert B(z,\varepsilon)\setminus E\rvert\ge\kappa\pi\varepsilon^2$. The total is at least $\kappa\lvert E\rvert\ge\kappa(\tfrac12-\eta)$, since $\lvert\Phi(A_1)\rvert=\tfrac12$.
- **Symmetric difference.** The pairs with $z\notin\Phi(A_1)$ or $w\in\Phi(A_1)$ have $z\in E\setminus\Phi(A_1)$ or $w\in\Phi(A_1)\setminus E$. By the marginal bounds their mass is at most $\lvert E\triangle\Phi(A_1)\rvert\le\eta$.
- **Outside the band.** The pairs with $\Phi^{-1}(z)\in A_1\setminus\text{band}$ have mass at most $\lvert\Phi(A_1\setminus\text{band})\rvert=\kappa/8$, by area preservation.
- **Arithmetic.** $\kappa(\tfrac12-\eta)-\eta-\tfrac\kappa8=\tfrac{3\kappa}8-\eta(1+\kappa)\ge\tfrac\kappa4-\tfrac{\kappa^2}8$, and this exceeds $\tfrac\kappa8$ because $\kappa<1$.

The band is exactly the set of points of $A_1$ at distance at least $\kappa/16$ from $\mathbb T^2\setminus A_1$. Correct.

**D6. The first inequality (line 244).** Every pair charged by $\mu$ has $d_\varepsilon(z,w)=\varepsilon$, $\Phi^{-1}(z)$ in the band and $\Phi^{-1}(w)\notin A_1$, so $d_\varepsilon(\Phi^{-1}z,\Phi^{-1}w)\ge\kappa/16>\varepsilon$. The list $\phi_N^{-1},\dots,\phi_1^{-1}$ has the same $\rho$ and $\sigma$, and $L$ is unchanged. Lemma 7 then gives $\tfrac\kappa8\log\tfrac{\kappa}{16\varepsilon}<\mu(\mathbb T^2\times\mathbb T^2)\log\tfrac\kappa{16\varepsilon}\le{}$ the right side. Correct.

For the construction itself ($B=8$, $J=3$, $E=A_h$, $\kappa=1/4$, $\varepsilon=2h$), `constants.py` estimates the mass of $\mu$ at $0.238>\kappa/8$. It confirms that every sampled pair ends at distance at least $\kappa/16$.

**D7. The second inequality (line 246).** I checked each step:
- The derivative $1+\log(1+\theta_0/\theta)-\theta_0/(\theta+\theta_0)$ is positive, because $\theta_0/(\theta+\theta_0)<1$.
- Monotonicity in $\theta$ and $\sigma\le 1+\rho+\sigma$ give the bound $(1+\rho+\sigma)(12+2\log(9+24L))$.
- If $\varepsilon<(\kappa/16)^2$, then $\kappa/16>\varepsilon^{1/2}$, so the left side exceeds $\kappa L/16$. Also $L>\log1024>1$, so $9+24L<1+32L$.
- Rearranging gives the display at line 215.

A random test of the whole chain (200,000 samples, $L>1$) found no failure.

**D8. Part (iii) (line 248).** The chord estimate in the proof of Corollary 2 at radius $2h<\tfrac14$ gives deviation at most $\varepsilon h/2=h^2=\lvert K\rvert/(4\pi)<\lvert K\rvert/4$, so $A_h$ is $\tfrac14$-mixed at scale $2h$. The other hypotheses hold:
- $\eta=1/32=\kappa/8$;
- $2h<1/4096=(1/64)^2=(\kappa/16)^2$;
- $1/h$ is an integer.

The formula is the second inequality of (ii) with $\kappa=\tfrac14$. Numerically, over 5000 disks of radius $2h$ the largest deviation of the fraction is $0.0148\le1/(4\pi)=0.0796$.

**D9. The paragraph after Prop. 6 (line 224).**
- **First sentence.** $17n+3$ is correct. With $h=n^{-n}$, the bound of (iii) is of order $n/128$, so "at least $cn$ for large $n$" is correct. The constants are weak, though: the bound of (iii) at $h=n^{-n}$ is first positive at $n=372$, and the second inequality of (ii) with $\kappa=\tfrac14$ is positive only for $L>2197$. The paragraph says "for large $n$" and "small $\varepsilon$", so this is not an error. The authors may still want to know it.
- **Second sentence.** Correct. With $\lvert\Phi(A_1)\triangle A_h\rvert=0$, the fraction is within $1/(2\pi n)$ of $\tfrac12$.
- **Third sentence.** The implication is correct: it follows from $10\rho\le\kappa L/32$ and $1+\rho\ge1$, and a random test found no counterexample. Two local problems:
  1. "and shears $2B=2h^{-1/J}$". The construction's shears also include the translations $T_{R_I}(\Delta)$, so they cost less than $2B+3$ (line 238), not $2B$.
  2. "as in the construction". The construction does not satisfy the hypothesis $\rho\le\kappa L/320$ unless $B$ is huge: $\rho>J$ while $L<\log(1/h)=J\log B$, so it needs $\log B>320/\kappa$. The intended meaning is that the construction shows the same trade-off, $\log\sigma\approx L/\rho$ up to constants.

  **Fix:** "…; the construction, whose turns cost $O(J)$ and whose shears cost less than $2B+3$ with $\log B=\log(1/h)/J$, shows that this trade-off is attained up to constants."

**D10. The outline (line 226).** Each pair charged by $\mu$ has its $\log d_\varepsilon$ increased by at least $\log(\kappa/(16\varepsilon))$, with equality possible. So "by more than" should be "by at least". The paragraph also uses "marginals are at most Lebesgue measure" before its bold definition at line 228 (see D26).

### Lemma 7 (items 11–18)

**D11. Setup and identity (3) (lines 252–256).** The indices $1,\dots,N$ split into $\Lambda(z)\cup\Lambda(w)$ and the integers strictly between consecutive elements of $\{0\}\cup\Lambda(z)\cup\Lambda(w)\cup\{N+1\}$. On each such run the factors telescope. Turns $k\notin\Lambda(z)\cup\Lambda(w)$ fix both points, and shears keep $x$, so $x(z_k)=x(z_{a_1})$ for $a_1\le k<a_2$. Correct. `lemma7_random.py` checks (3) pointwise.

**D12. BV facts and null sets (line 258).** For a function of finite pointwise variation:
- the set of discontinuities is countable;
- $\lvert Dg\rvert(\mathbb R/\mathbb Z)$ is at most the pointwise variation;
- $g(x_2)-g(x_1)=Dg(\gamma)$ when the endpoints of the open arc $\gamma$ are points of continuity.

Each map $z\mapsto z_k$ preserves area, so $\{z: x(z_k)\in D_j\}$ is null for every $k$ and every countable set $D_j$. There are finitely many such sets, so $\mathcal N$ is null, and the marginal bounds remove it. Correct (see D3 on the representative of $g$). All integrands are bounded, since $\varepsilon\le d_\varepsilon\le\sqrt2/2$, and $\mu$ has mass at most $1$. So exchanging sums and integrals needs no comment.

**D13. Step 1 (lines 260–272).** Checked line by line:
- **Isometry.** On $Z$ the turn agrees with an isometry of $\mathbb T^2$; the rotation $z\mapsto c+R(z-c)$ is well defined because $R\mathbb Z^2=\mathbb Z^2$. So pairs with both points in $Z$, or both outside, contribute zero.
- **One point in $Z$.** $\lvert\phi(z)-z\rvert$ is at most the diagonal $\sqrt{s_1^2+s_2^2}\le\sqrt2 s_1$, and $d_\varepsilon(z,w)\ge d(z,w)\ge\operatorname{dist}(z,\mathbb T^2\setminus Z)$. This gives the bound at line 266.
- **Distance to the complement.** For a point $p$ of the boundary of the open rectangle $\tilde Z$, if $p-q\in\mathbb Z^2$ with $q\in\tilde Z$, then $\lvert p_i-q_i\rvert<s_i\le1$ forces $p=q$. So the boundary projects into $\mathbb T^2\setminus Z$, and the claimed equality of distances holds.
- **Layer cake.** With $f(t)=\log(1+a/t)$ and $a=\sqrt2s_1$,
  $$\int_Z f(\operatorname{dist})=s_1s_2f(s_2/2)+\int_0^{s_2/2}\frac{a}{t(t+a)}\,\lvert\{\operatorname{dist}<t\}\rvert\,dt.$$
  Then $\lvert\{\operatorname{dist}<t\}\rvert=2t(s_1+s_2)-4t^2\le4s_1t$, so the integral is at most $2\sqrt2s_1^2+2s_1s_2<5s_1^2$. The factor $2$ comes from the two marginals.
- **Pushforward.** Step 4 applies Step 1 to the image of $\mu$ under $(z,w)\mapsto(z_{k-1},w_{k-1})$. That image has marginals at most Lebesgue measure.

Numerically (`step1.py`), with $s_1=1$ and $s_2=a$, the integral is at most $2.65$, attained for the square. The intermediate bound holds for every tested $a\in[10^{-3},1]$. Monte Carlo couplings with marginals at most Lebesgue measure reach at most $0.16$ of $10s_1^2$:
- the mirror image across the nearest edge;
- uniform close pairs.

A quarter turn of the whole torus raises no distance at all.

**D14. Step 2, inequality (4) (lines 278–289). Local fix needed at line 282.** The display at lines 283–285 reads
$$d_\varepsilon(z_{a_2-1},w_{a_2-1})\le d_\varepsilon(z_{a_1},w_{a_1})+\Bigl\lvert\sum_k\bigl(g_k(x_1)-g_k(x_2)\bigr)\Bigr\rvert.$$
It does not follow from "$d_\varepsilon$ is $1$-Lipschitz in each variable" alone. Moving each point separately gives $\lvert G_1\rvert+\lvert G_2\rvert$ with $G_i=\sum_kg_k(x_i)$, not $\lvert G_1-G_2\rvert$. The display needs invariance under translations:
$$d_\varepsilon(z+(0,G_1),w+(0,G_2))=d_\varepsilon(z+(0,G_1-G_2),w)\le d_\varepsilon(z,w)+\lvert G_1-G_2\rvert.$$
**Fix:** "Since $d_\varepsilon$ is invariant under translations of $\mathbb T^2$ and $1$-Lipschitz in each variable,". The inequality itself is true, and the rest of Step 2 is unaffected. The values $g_k$ are real numbers and the displacement is taken modulo $1$; the torus distance of a vertical displacement $G$ is at most $\lvert G\rvert$.

The rest of the step also holds:
- **Case $x_1=x_2$.** Correct.
- **Lower bound on the distance.** $d_\varepsilon\ge\max(\varepsilon,\lvert\gamma\rvert)=r$, since the torus distance is at least the distance of the horizontal coordinates.
- **Continuity.** $x_1$ and $x_2$ are points of continuity of every $g_k$ because $z,w\notin\mathcal N$. So the sum is at most $\omega(a_1,a_2;\gamma)\le\omega(a_1,a_2;J)\le\omega(a_1,a_3;J)$, using $\gamma\subset J$ and $a_2\le a_3$.
- **Case $r\ge1/4$.** With $J=\mathbb R/\mathbb Z$, $1/r\le4=4/\lvert J\rvert$.

`lemma7_random.py` checks (4) pointwise on 12 random compositions of 40 to 80 maps, with turns at scales $2^{-1}$ to $2^{-7}$ and shears with jumps down to scale $\varepsilon=2^{-11}$. Each composition was tested on 3000 pairs with log-uniform separation. There were 0 violations. As a negative control, replacing the factor $4$ by $0.25$ gives 236–335 violations per composition.

**D15. The family $\mathcal D$ and the choice of the arc (lines 274, 286).** I checked the count and the containment:
- **Count.** The $j$ in question are the integers $j\ge1$ with $j<\log_2(1/\varepsilon)-1$. There are fewer than $\log_2(1/\varepsilon)=L/\log2\le 3L/2$ of them, and two partitions per $j$ give fewer than $3L$ partitions.
- **Choice of $j$.** $r<1/4$ forces $j\ge1$, and $2^{-j}=2\cdot2^{-j-1}>2r\ge2\varepsilon$.
- **Containment.** If $x_0<(i+\tfrac12)2^{-j}$, then $x_0+\lvert\gamma\rvert<(i+1)2^{-j}$. Otherwise $x_0+\lvert\gamma\rvert<(i+\tfrac32)2^{-j}$. Both endpoints lie in $J$, and $\lvert J\rvert=2^{-j}\le4r$.

`step2_cover.py` found 0 failures in 200,000 random trials over all scales. The ratio $2\#\{j\}/(3L)$ is at most $0.937$ for $\varepsilon\in[10^{-12},1)$.

**D16. The bound by $\Omega(z)+\Omega(w)$ (line 290).** The argument is correct:
- Each $a_1\ne N+1$ is the left end of exactly one consecutive pair.
- It is charged to the term of $\Omega(z)$ indexed by $a_1$ if $a_1\in\{0\}\cup\Lambda(z)$, and to the term of $\Omega(w)$ indexed by $a_1$ otherwise.
- This assignment is injective, and every term of $\Omega$ is nonnegative.

But "Distinct $a_1$ give distinct right sides" reads as a claim about values, and two right sides can be equal numbers. **Fix:** "Distinct $a_1$ are assigned distinct terms of $\Omega(z)+\Omega(w)$, defined below, and these terms are nonnegative, so the second sum in (3) is at most $\Omega(z)+\Omega(w)$, …". `lemma7_random.py` also checks this bound pointwise, with 0 violations.

**D17. Step 3 (lines 292–296).** The decisive point is correct: the stopping times $k_i$ depend only on $J$, $\lambda$ and the list, not on $z$. The rest also holds:
- **Count of stopping times.** The blocks $\{k_{i-1}+1,\dots,k_i\}$ are disjoint, and each has $\lvert Dg\rvert(J)$-mass greater than $\lambda\lvert J\rvert/2$. So there are at most $2\omega(0,N+1;J)/(\lambda\lvert J\rvert)$ stopping times.
- **The "otherwise" argument.** It covers both cases: $k_{i+1}\ge a_2$, and $k_i$ being the last stopping time.
- **Disjoint pairs.** Each $k_i$ lies inside at most one consecutive pair, and there $x(z_{k_i})=x(z_{a_1})$.
- **Area preservation.** It gives $\lvert\{x(z_{k_i})\in J\}\rvert=\lvert J\rvert$.
- **Sum over $\mathcal D$.** Summing over the at most $1+3L$ partitions, each contributing at most $\sigma$, gives the claim.

The Monte Carlo estimate holds with a large margin. For example, at $\lambda=100$ the left side is $0.2$ to $0.5$, against bounds of $11$ to $26$.

Optional: the threshold $\lambda\lvert J\rvert$ already gives a contradiction in the "otherwise" argument. Using it in place of $\lambda\lvert J\rvert/2$ halves the constant, so $8(1+3L)$ becomes $4(1+3L)$ in Lemma 7.

**D18. Step 4 (lines 298–302).** The steps hold:
- $\Omega(z)$ has $1+\#\Lambda(z)$ terms.
- $\int\#\Lambda=\sum_k\lvert Z_k\rvert\le\rho$, because $s_1s_2\le\max(s_1,s_2)^2$.
- If $\sigma=0$, then $\Omega=0$.

Both integrals were checked by quadrature:
- $\int_0^{\lambda_0}\frac{4(1+\rho)}{1+4\lambda}\,d\lambda=(1+\rho)\log(1+4\lambda_0)$;
- $\int_{\lambda_0}^\infty\frac{8(1+3L)\sigma}{\lambda(1+4\lambda)}\,d\lambda=8(1+3L)\sigma\log(1+\tfrac1{4\lambda_0})\le1+\rho$.

The constant in the statement follows. On the random compositions, $\int\Omega$ comes within a factor of about $2$ of its bound. The Lemma 7 average was at most $1.01$ against bounds of $25$ to $66$.

One remark the authors may want to use in the introduction (see D22). With $\sigma=0$ the proof gives the bound $10\rho$. So Lemma 7 already contains the logarithmic lower bound for turns alone, $\rho\ge\tfrac1{80}\kappa\log\tfrac\kappa{16\varepsilon}$. This includes half turns of rectangles and turns of squares of side up to $1$, in both directions.

### The introduction paragraph (items 19–23)

**D19. The model and its realization (line 79).** The first three sentences are correct:
- **Realization in Section 4.** Lemma 4 realizes a turn at cost $C\max(s_1,s_2)^2$. Line 171 realizes $T_U(s)$ at cost $2\lvert s\rvert$, which is the variation of $s\mathbf 1_U$.
- **Upper bound.** The construction costs $O(B+J)$ (Prop. 6(i)).
- **Lower bound.** The bound $c(\kappa)L/\log L$ for $\varepsilon<\varepsilon_0(\kappa)$ is Prop. 6(ii) with $\eta=0$ and $E=\Phi(A_1)$.

**D20. Hadžić, Seeger, Smart and Street (2018), Theorem 7.1** (local copy, Section 7, p. 23). The maps are $R_{x,r}$, the counterclockwise rotation by $90^\circ$ of the square $(x_1-r,x_1+r)\times(x_2-r,x_2+r)$ with $r\in(0,1/4)$, at cost $r^2$. The theorem states: if $R_{x_1,r_1}\circ\dots\circ R_{x_n,r_n}((0,1/2)^2)$ is mixed to scale $\varepsilon\in(0,1/2)$, then $\sum r_i^2\ge C^{-1}\log\varepsilon^{-1}$. So "proved the logarithmic lower bound for quarter turns of squares alone" is accurate.

The differences from the model of Section 6 are immaterial to that sentence:
- the initial set is $(0,1/2)^2$ rather than $A_1$;
- the squares have side less than $1/2$;
- only one direction of rotation is allowed;
- the cost is $r^2$ for side $2r$, a quarter of the cost in Section 6.

Line 46 already states the cost normalization.

**D21. Cooperman (2023), Theorem 1** (local preprint, p. 2). For $b\in L^1([0,1];W^{1,1})$, divergence-free and a shear at every time ($b(t,x)\parallel b(t,y)$), there is $C>0$ with $\lvert\log\operatorname{mix}(b)\rvert\le C\lVert D_xb\rVert_{L^1}$. Here mix is the geometric mixing scale of Definition 1, for the initial data $\pm2$ on the two vertical halves. "For flows that are a shear at each time" is accurate.

**D22. "combining turns with vertical shears lowers the optimal rate to exactly $L/\log L$" (line 79). Correct after a local fix.** "Lowers" presupposes two things the paragraph does not state.
1. The rate $L$ is attained for each kind of map alone. It is:
   - by the recursive division of squares in the paragraph after Theorem 7.1 of Hadžić, Seeger, Smart and Street ("we can mix to scale $2^{-n}$ at cost $Cnr^2$");
   - by the random shear flows of Cooperman (2023, Theorem 2).
2. Turns alone in the sense of Section 6 need cost of order $L$. These turns include half turns of rectangles, which Theorem 7.1 does not cover. The bound follows from Lemma 7 with $\sigma=0$ (D18).

"Exactly" also invites a reading with an exact constant. The rate is determined up to factors depending on $\kappa$.

**Suggested text:** "…\citet[Theorem~7.1]{hsss} proved the logarithmic lower bound for quarter turns of squares alone, and \citet{shears} for flows that are a shear at each time, and both bounds are attained; Lemma 7 extends the first to half turns of rectangles. Combining turns with vertical shears lowers the optimal rate to the order $L/\log L$."

**D23. "the shears between two turns increase it by an amount logarithmic in their cost" (line 79).** The proof bounds the increase over one interval by $\log(1+4\omega^*)$, where $\omega^*$ is a maximal function of the variation of the profiles near the pair, divided by the length of the arc. Over pairs this averages to $(1+\rho)\log(1+8(1+3L)\sigma/(1+\rho))$.

The factor $1+3L$, which counts the dyadic scales between $\varepsilon$ and $1$, is what produces the $\log L$ in the rate. The construction shows it cannot be dropped. There $\rho\approx15J$ and $\sigma\approx2B$, so with $B=J=n$ and without the factor $1+3L$, the right side of Lemma 7 would be $O(n)$. The left side of (ii) is of order $L\approx n\log n$.

"Logarithmic in their cost" hides this, and line 226 states it correctly. **Suggested text:** "…and the shears between two turns that move one of the points increase it, on average, by at most the logarithm of their cost times the number of scales between $\varepsilon$ and $1$." Alternatively, drop the mechanism sentence from line 79, since line 226 gives it. The style guide (§3) gives secondary results one or two sentences in the introduction and puts their outlines at the start of their own sections.

### Style (items 24–28), against `~/Dropbox/writing-style.md`

**D24. Letters with two meanings in Section 6** (§8, "One letter, one meaning").

**Must fix: $J$.** It is the number of widths in Prop. 6(i) (line 208), at line 224 ("$O(J)$", "$h^{-1/J}$") and at line 238 ($\sum_{j=1}^J\ell_j$). It is also an arc of $\mathcal D$ throughout Steps 2–3 (lines 274–296: "an arc $J$", "$J\in\mathcal D$", "Fix $J\in\mathcal D$"). $J$ cannot be renamed, because Theorem 1 uses it. Name the arcs $\Gamma$, which pairs with the arc $\gamma\subset\Gamma$. Note that $I$ and $U$ are taken by columns and strips.

**Minor:**
- **$c$.** An absolute constant at line 224, and the center of $Z$ at line 264 ("$z\mapsto 2c-z$"). The guide reserves $c$ for constants. Use another letter for the center. $z_0$ is taken at line 252.
- **$t$.** The label of $S_t$ at line 238, and a distance at lines 268–270. Use $\delta$ for the distance.
- **$a_2$.** In Step 2 it is the successor of $a_1$ in $\{0\}\cup\Lambda(z)\cup\Lambda(w)\cup\{N+1\}$, and $a_3$ is the successor in $\{0\}\cup\Lambda(z)\cup\{N+1\}$. In the claim of Step 3 (line 294), $a_2$ is the successor in $\{0\}\cup\Lambda(z)\cup\{N+1\}$, which Step 2 called $a_3$; $\Omega$ again uses $a_1<a_3$. Use $a_3$ in Step 3 as well.
- **$i$.** The index of the dyadic arcs (lines 274, 286) and of the stopping times $k_i$ (line 296).
- **$j$.** A map index in "some $g_j$" (line 258), the dyadic level (lines 274, 286), and the width index in $\ell_j$ (line 238). At line 258, "some $g_m$" avoids it.
- **$E$.** The mixed set in (ii) (lines 209, 240) and the exchanges $E_I$ in the proof of (i) (line 238).

**Acceptable, in different sections:**
- $g$: a shear profile in Section 6 and line 79, a velocity field at line 177;
- $d$: the distance in Section 6, the period in $A_d$ at line 48;
- $\gamma$: an arc in Section 6, an area in Lemma 4;
- $\lambda$: a threshold in Section 6, a level of $H$ in Lemma 4;
- $\Omega$: a sum in Section 6, a set in the Conjecture.

**D25. Coined terms** (§8, "Do not coin terminology"; "Give each notion one name").
- **"charge"** (line 79: "we charge … the square of the longer side", "this charge") is a second name for what Section 6 calls the cost. Write "In Section 6 a half turn … costs the square of the longer side …, and a vertical shear costs the total variation of $g$; Section 4 realizes each map of the construction at a constant times this cost."
- **"times"** is never defined as a name for the indices $k$ of the composition. It appears at line 226 ("Between two times at which a turn moves one of the points", "such time intervals"), line 252 ("the times $1,\dots,N$"), line 282 ("between the times $a_1$ and $a_2-1$") and line 296 ("times $k_i$", "these times"). In the rest of the paper, time is the variable of the flow. Write "indices" or "steps", or say once that the index $k$ is called a time.
- **Acceptable:**
  - "marginals at most Lebesgue measure" is coined, but bold-defined at line 228;
  - "turn" is bold-defined at line 201 and consistent with "quarter turn" in Sections 2–4;
  - "band" is given by its formula at line 240.
- **Line 226, minor:**
  - "these growths" is vague; "these ratios" is clearer.
  - "dyadic arcs" is loose, since $\mathcal D$ also contains the arcs shifted by half their length.

**D26. Undefined notation.** None found:
- $d_\varepsilon$ is defined in the prose before Lemma 7 (line 226).
- $x(z)$ and $d$ are defined at line 199.
- $\Lambda$, $Z_k$, $\mathcal N$, $\lvert Dg_k\rvert$, $\omega$, $\omega^*$, $\lvert J\rvert$ and $\Omega$ are each defined before use.

One use comes before its definition: "measure on pairs whose marginals are at most Lebesgue measure" (line 226) precedes the bold definition at line 228. Moving the definition, together with that of $d_\varepsilon$, ahead of the outline would fix it.

**D27. Commentary on how the work was developed.** There is none in Section 6 or at line 79. The added sentence at line 97 ("A Gemini 4 Neon agent found the lower bound of Section 6, and a Claude Opus 5.5 agent checked it and wrote it up") is in the designated subsection (§3.6).

One note for the authors. Line 97 says the refereeing session was "given only the manuscript and the paper of Bressan, without web access". If this report serves as the referee of Section 6, that sentence no longer describes the process: this session had the manuscript and all five local references.

**Other nits:**
- **"if" without "then"** (§9) at three places:
  - line 286, "If $x_1=x_2$, this gives (4)";
  - line 290, "If instead …, the same argument gives";
  - line 296, "If $\omega^*(\dots)>\lambda$, these conditions hold".
- **Mechanical scan of the new text, clean:**
  - no `\le` or `\ge`;
  - no "any";
  - no "clearly", "obvious" or "technical";
  - no sentence begins with a symbol;
  - no `\[` or `\(`;
  - displays end with `\,.` or `\,,`;
  - bold appears only at definitions;
  - the parts of Prop. 6 have underlined italic names.

**D28. Compilation.** A copy compiled in `/tmp/pr4-referee/build` (three runs) has no undefined references and no overfull boxes. The text of the committed PDF equals that of the compiled one. Pages 8 and 10 (the statements, Lemma 7 and Steps 1–2) look clean. The README sentence added in `cff9afa` agrees with Prop. 6.

## Numerical checks

All scripts are in `/tmp/pr4-referee/` and run with `python3 -I` in under a minute each. The whole directory takes less than 1 MB.

| Script | What it tests | Result |
|---|---|---|
| `part_i.py` | Builds $W$ (Section 3) with each exchange written as four half turns per row. Tests $W^{-1}(A_1)=A_h$ on 100,000 random points and adds up the costs. | 0 mismatches for $(B,J)=(8,1),(8,2),(12,2),(16,2),(8,3)$. Costs $29.50,\ 44.31,\ 53.64,\ 62.27,\ 59.29$ equal the exact formula and are below $34,\ 49,\ 57,\ 65,\ 64$. No label clashes. The exchange identity holds with deviation $0$. |
| `part_i_control.py` | Perturbations of $W$ | Dropping an exchange: 422 mismatches. Reversed ties: 23,797. One shear set to $h/2$: 24,908. One coarse $Q_I$ flipped: 6,290. Dropping $S_{\tau/2}$: 0, as explained in D1. |
| `step1.py` | Step 1: the exact one-dimensional integral, the intermediate bound, and Monte Carlo couplings | The integral is at most $2.65\,s_1^2<5s_1^2$. Coupling ratios are at most $0.16$ of $10s_1^2$. |
| `step2_cover.py` | Choice of the arc in $\mathcal D$; number of partitions | 0 failures in 200,000 trials. $2\#\{j\}/(3L)\le0.937$. |
| `lemma7_random.py [seed] [factor]` | Random compositions: pointwise (3), Step 1, (4), $\Omega(z)+\Omega(w)$; Monte Carlo Step 3, Step 4 and Lemma 7 | 0 violations over 3 seeds × 4 compositions. Step 3 and Lemma 7 hold with large margins. Factor $0.25$ in place of $4$ gives violations. |
| `constants.py` | Arithmetic of (ii), line 224, Step 4; mixing of $A_h$ at scale $2h$; thresholds; $\mu$ for the construction | No failures. The deviation is $0.0148\le1/(4\pi)$. The bound of (iii) is positive from $n=372$. The second bound of (ii) is positive from $L>2197$ ($\kappa=\tfrac14$). The mass of $\mu$ is $0.238>\kappa/8$. |

## Summary of requested changes

1. **Line 282.** "Since $d_\varepsilon$ is invariant under translations of $\mathbb T^2$ and $1$-Lipschitz in each variable," (D14).
2. **Line 79.** Cite where the rate $L$ is attained, and note that Lemma 7 with $\sigma=0$ covers turns of rectangles. Replace "exactly". Rephrase or drop "logarithmic in their cost". Replace "charge" by "cost" (D22, D23, D25).
3. **Line 224.** Shears cost "less than $2B+3$". Reword "as in the construction" (D9).
4. **Section 6.** Rename the arcs $J\in\mathcal D$, for example to $\Gamma$ (D24). Optionally also rename the center $c$, the distance $t$ in Step 1, and $a_2$ in Step 3.
5. **Line 290.** Rewrite "Distinct $a_1$ give distinct right sides" (D16).
6. **Optional:**
   - "at least" for "more than" at line 226;
   - define "times" or replace it;
   - move the definitions of $d_\varepsilon$ and of the marginals before the outline;
   - say that a shear is given with $g$ and that its cost is the pointwise variation (D3);
   - halve the constant in Step 3 (D17).

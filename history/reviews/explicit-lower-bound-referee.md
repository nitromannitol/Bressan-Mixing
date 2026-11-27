# Referee report on PR 8: *An explicit lower bound for the cost of mixing*

Independent referee, 2026-11-26. The PR is commit `7c7fe04` (the paper `proofs/explicit-lower-bound.tex` and its PDF) and commit `495d29c` (two README passages).

**What I used.** The paper itself. The cited papers in the repository: Bressan (2003), Crippa and De Lellis (2008), Cooperman (2023), Hadžić, Seeger, Smart and Street (2018), `history/proofs/qualitative-cost.pdf`, `proofs/sweeping-parallel-bands.pdf` and `proofs/turns-and-shears.pdf`. Three web searches about two citations that are not in the repository (Léger 2018, Bianchini and Bonicatto 2020).

**What I did not use.** Working notes, other referee reports and other sessions. I also did not read `references/brue-colombo-johansson.pdf`, because the paper does not cite it.

**Scripts.** All are in `/tmp/pr8-referee/`: `check_constants.py`, `check_lemmas.py` and `check_symbol.py`. A compiled copy of the paper is in `/tmp/pr8-referee/build/`.

**References.** "l.N" is line N of the `.tex` file. Equation numbers are those of the compiled PDF:

- (1)–(3): heat-kernel facts
- (4): parameters
- (5): Gaussian tail
- (6): $n_k$
- (7): anisotropic bound
- (8): monotonicity of $\mathcal M$
- (9): $L^2$ monotonicity
- (10): choice of $j$
- (11): order of the scales
- (12): bounds on $\delta$
- (13): $\mathcal M$-difference
- (14): alignment
- (15): bounds on the partition
- (16): $\Xi$
- (17): energy identity
- (18): translation bound
- (19): $w_\ell-w$
- (20)–(22): commutator bounds

## Summary

**Theorem 1 is proved correctly.**

- I checked every step of Sections 2–6: each constant, quantifier, use of area preservation and direction of an inequality. Nothing fails.
- Lemmas 3–7, Proposition 2, Lemma 9, Proposition 8 and the deduction of Theorem 1 are correct as written. A few compressed steps would read better with one more clause (items 4, 19 and 20 below), but none of them is a gap.
- The numerical constants pass exact or high-precision checks for $M$ from $2$ to $10^{30}$.

**Problems found, none of which touches the theorem:**

- One sentence of the proof overview states the conclusion backwards (l.65).
- Four descriptions of cited work in l.46 are inaccurate.
- The new README table row overstates the theorem.
- There are several departures from `writing-style.md`: letters with two meanings (some within one section), italic run-in headings, personal names in a section title, and coined labels.

**Is an explicit rate already known?** I know of no explicit lower bound tending to infinity for this cost. None appears in the cited papers. My search was limited by the brief (see Section 4).

## Verdict table

| # | Item | Location | Verdict |
|---|------|----------|---------|
| 1 | Statement of Theorem 1 (quantifiers, mixing, cost, smoothness) | l.40–58 | Correct. Remark: it covers every $\kappa\in[\frac14,\frac12)$, since $\kappa$-mixed implies $\frac14$-mixed, but not $\kappa<\frac14$. Saying so would help. |
| 2 | Lemma 4 (time change) | l.126–132 | Correct |
| 3 | Deduction of Theorem 1 from Proposition 8 and Lemma 9 | l.289–290 | Correct. The constant $10^{-7}$ could be $6.6\cdot10^{-7}$. |
| 4 | Second inequality (packing of disks, mean displacement) | l.292–298 | Correct after a stated local fix: add that $\tilde X_t$ preserves area, which the first inequality of the display at l.294 uses (§1.4). |
| 5 | Lemma 3 (Poincaré-type inequality) | l.116–122 | Correct |
| 6 | Lemma 5 (rank-one approximation) | l.136–145 | Correct |
| 7 | Lemma 6 (i) (kernel, $L^2$ isometry, symbol) | l.154, 161–165 | Correct. The sign of the symbol was confirmed numerically. |
| 8 | Lemma 6 (ii) (duality, $\|T\eta\|_\infty\le6\|\partial_{\bar z}\eta\|_\infty$) | l.155, 167–171 | Correct |
| 9 | Lemma 6 (iii) (weak type with constant 63, Calderón–Zygmund decomposition with countably many squares) | l.156, 173–183 | Correct |
| 10 | Proposition 2 (constant 145) | l.76–82, 190–210 | Correct |
| 11 | Lemma 7 (rank-two estimate for vector fields, constants 4 and 580) | l.214–238 | Correct |
| 12 | Parameters (4), (5) and scales (6) | l.243–259 | Correct |
| 13 | Lemma 9 ($\log_2(32/\sigma_J)\le\mathrm{tow}(3J-1)$) | l.277–287 | Correct |
| 14 | §6.1 Choice of scales, (8)–(13) | l.313–347 | Correct |
| 15 | §6.2 Alignment (14) and partition (15) | l.349–367 | Correct |
| 16 | §6.3 Energy identity (16), (17) | l.369–405 | Correct |
| 17 | §6.4 Effect of mixing (18), (19), $\mathcal S(-\frac12)>0.45$, $\mathcal S(\frac32)<0.34$ | l.407–423 | Correct |
| 18 | §6.5 Switching and smoothing errors | l.425–439 | Correct |
| 19 | §6.6 Tail, Gaussian comparison (a)–(c), (22), $Z_{\rm zero}$, $Z_\ell$ | l.441–478 | Correct |
| 20 | §6.6 $Z_{\rm two}$ (grid, cover, overlap 315, Lemma 7, superadditivity, Jensen) | l.480–509 | Correct. Optional clarification: the Jensen step uses that $\mu$ has finite mass (at most 2), not that it is a probability measure (§3.7). |
| 21 | §6.6 Conclusion (sum $<0.01$ against $>0.11$) | l.511 | Correct (sum $=0.0075$) |
| 22 | Uses of area preservation | see §3.8 | All correct, all in the right direction |
| 23 | Proof overview, l.65 ("hence $\varepsilon$ is small") | l.65 | False as written: the argument gives a lower bound on $\varepsilon$. Local fix in §4.1. |
| 24 | Introduction, attributions in l.46 | l.46 | Correct after four local fixes (Crippa–De Lellis "for every $p>1$"; Cooperman "a version"; quantifier order for the counterexample; $\varepsilon<\frac14$ is not in Bressan). See §4.2. |
| 25 | §1.2 How far the bound is from optimal | l.88–89 | Correct; the heuristic is labelled as one |
| 26 | Is an explicit rate tending to infinity already known? | — | None in the cited papers and none known to me. Caveats in §4.4. |
| 27 | Bibliography | l.513–583 | Correct as far as checked. Léger's volume and pages are unconfirmed. Suggest citing Brué, Colombo and Johansson (2025), as the counterexample paper does. |
| 28 | Style (`writing-style.md`) | see §5 | Several departures: letters with two meanings, italic run-in headings, personal names in a section title, coined subscripts |
| 29 | Self-containedness | — | Yes. Only standard facts are used without proof. |
| 30 | README, "Open question" passage | README l.58 | Correct. Optional local fix: "best known explicit rate" should say "for area-preserving flows". |
| 31 | README, table row | README l.71 | False as written: it says "at least a power of the iterated logarithm" and drops the constant $10^{-12}$. Local fix in §5.7. |
| 32 | PDF matches source; compilation | — | Yes. The recompiled PDF gives identical text and 17 pages, with no warnings or overfull boxes. |

## 1. Theorem 1 and its reduction

### 1.1 Statement (l.40–58)

- **Cost and mixing.** The cost (l.41–44) is $\int_0^1\int|D_xb|$ with the Frobenius norm. Bressan (2003, eq. (2.3)) writes $\int\int|\nabla_xf|$ without naming a matrix norm, so the choice only affects constants. Bressan's set is $\{0\le x_2\le\frac12\}$, which differs from $A_1$ by a null set.
- **Bressan's mixing definition.** It uses balls of radius $\varepsilon$ and $0<\kappa<\frac12$, the same as l.44.
- **Disks on the torus.** Disks of radius $\varepsilon<\frac14$ are identified with Euclidean disks, as l.96 requires ($r<\frac12$).
- **Constants and range.** The constants are absolute. Only $\kappa=\frac14$ is treated. Since $\kappa$-mixed implies $\frac14$-mixed when $\kappa\ge\frac14$, the theorem covers $\kappa\in[\frac14,\frac12)$; for $\kappa<\frac14$ the bound $\mathcal S(\frac32)<0.34$ of §6.4 must be redone. One sentence after the theorem (l.60) should say this, next to the existing remark on area preservation.
- **Smoothness.** Smoothness on $[0,1]\times\mathbb T^2$ is what Lemma 4 needs.

### 1.2 Lemma 4 (l.126–132): correct

- **Mean-zero field.** $\hat b$ has mean zero, and $\frac{d}{dt}(X_t-\xi)=b(t,X_t)-\bar v=\hat b(t,X_t-\xi)$.
- **Bounds on $g$.** From $\max(a,\frac12)\le(a^2+\frac14)^{1/2}\le a+\frac12$ we get $\max(1,\|D\hat b\|_1)\le g\le1+\|D\hat b\|_1$, and $g$ is smooth.
- **Choice of $\varphi$.** $\varphi$ must rise by 1 over $[\frac18,\frac78]$, an average slope of $\frac43$, so $\varphi'\le2$ is achievable.
- **Bound at each time.** $t'(s)=\varphi'(s)\bar g/g(t(s))$, so $\|D\tilde b(s)\|_1=t'(s)\|D\hat b(t(s))\|_1\le2\bar g\le2(1+\mathrm{cost} b)=M$.
- **Total cost.** The change of variables uses that $t(\cdot)$ is nondecreasing from $[0,1]$ onto $[0,1]$, which gives $\int\|D\tilde b\|=\mathrm{cost}(b)$.
- **Smoothness.** $t'$ vanishes on $[0,\frac18]\cup[\frac78,1]$, so $\tilde b$ extended by zero is smooth.
- **Mixing is preserved.** Mixing is invariant under translations of $\mathbb T^2$.

### 1.3 Deduction of the first inequality (l.289–290): correct

- From $32\varepsilon>\sigma_J$ and Lemma 9, $1/\varepsilon<2^{\mathrm{tow}(3J-1)}=\mathrm{tow}(3J)$. Hence $\log^*(1/\varepsilon)\le3J\le3\cdot10^{280}M^{48}+3\le4\cdot10^{280}M^{48}$.
- $2(4\cdot10^{280})^{1/48}=1.4025\cdot10^6<1.5\cdot10^6$ (`check_constants.py`). This gives $\mathrm{cost}(b)\ge s/(1.5\cdot10^6)-1\ge6.6\cdot10^{-7}s-1$. The stated $10^{-7}$ is correct and loose by a factor 6.6.

### 1.4 Second inequality (l.292–298): correct, with one clause to add

**Displacement bound (l.294).**

- The first inequality of the display, $\int d(\tilde X_1(z),z)\,dz\le\int\|\tilde b(t)\|_{L^1}\,dt$, uses $d(\tilde X_1(z),z)\le\int|\tilde b(t,\tilde X_t(z))|\,dt$. It also uses $\int|\tilde b(t,\tilde X_t(z))|\,dz=\|\tilde b(t)\|_1$, which is area preservation. **Local fix:** add "since $\tilde X_t$ preserves area".
- The second inequality is Cauchy–Schwarz on a set of area 1. The third is Lemma 3 applied to the mean-zero field $\tilde b(t)$, together with $\int\|D\tilde b\|=\mathrm{cost}(b)$.

**Packing (l.296).**

- The open disks of radius $\varepsilon$ centred at $((2i+1)\varepsilon,(2j+1)\varepsilon)$ lie in $0<y<2m_2\varepsilon\le\frac12$ and in $0<x<2m_1\varepsilon\le1$. So they lie in $A_1$, and they are pairwise disjoint, also modulo 1 in $x$.
- $m_1\ge\frac1{4\varepsilon}$ and $m_2\ge\frac1{8\varepsilon}$ follow from $\lfloor x\rfloor\ge x/2$ for $x\ge1$, since $\frac1{4\varepsilon}>1$. The total area is at least $\pi/32$.
- Mixing gives at least a quarter of each disk outside $E$, so $|A_1\setminus E|\ge\pi/128$.

**Uses of area preservation.**

- $|E|=|A_1|$ gives $|A_1\setminus E|=|E\setminus A_1|$.
- $E\setminus A_1=\tilde X_1(\{z\in A_1:\tilde X_1(z)\notin A_1\})$ has the same area as the set in parentheses.

**Final steps.**

- The strips of $A_1$ within $r_1$ of the complement have area $2r_1$. Chebyshev gives $\pi/128\le2r_1+\sqrt2\mathrm{cost}(b)/r_1$.
- With $r_1=\pi/512$ this gives $\mathrm{cost}(b)\ge\pi^2/(2^{17}\sqrt2)=5.32\cdot10^{-5}$.
- The case split at $s=2\cdot10^7$ is right. If $s\ge2\cdot10^7$, then $10^{-7}s-1\ge\frac12 10^{-7}s$. Otherwise $10^{-12}s<2\cdot10^{-5}$.

## 2. The analytic lemmas

### 2.1 Lemma 3 (l.116–122): correct

- **Pointwise bounds.** The path from $x$ horizontally to $(y_1,x_2)$ and then vertically to $y$ gives $|g(x)-g(y)|\le g_1(x_2)+g_2(y_1)$. Averaging in $y$ gives $|g(x)|\le g_1(x_2)+a_2$, and the other order gives $|g(x)|\le g_2(x_1)+a_1$.
- **Integration.** Since $\int g_1(x_2)g_2(x_1)\,dx=a_1a_2$, the product integrates to $(a_1+a_2)^2$.
- **Comparison with the gradient.** $(a_1+a_2)^2\le2\|\nabla g\|_1^2$ follows from $\sqrt{p^2+q^2}\ge(|p|+|q|)/\sqrt2$.
- **Last step.** This is Minkowski's inequality for $L^1(\ell^2)$.
- **Numerical test.** Random mean-zero trigonometric fields give a ratio of at most 0.05 (`check_lemmas.py`).

### 2.2 Lemma 5 (l.136–145): correct

- **Singular values.** $s_1\ge2^{-1/2}$, $s_2<\gamma/s_1\le\sqrt2\gamma$, and $1-s_1=s_2^2/(1+s_1)<2\gamma^2\le\gamma/2$ because $\gamma\le\frac14$. Hence $|U-u_1\otimes v_1|=((1-s_1)^2+s_2^2)^{1/2}<2\gamma$.
- **Trace condition.** $|\mu|\le s_2/s_1=s_1s_2/s_1^2<2\gamma$.
- **Correction of $v_1$.** $|v_1-n|\le|\mu|+\mu^2<2\gamma+4\gamma^2\le3\gamma$.
- **Discretising the angle.** The derivative of $\theta\mapsto e_\theta\otimes e_\theta^\perp$ is $e^\perp\otimes e^\perp-e\otimes e$, of Frobenius norm $\sqrt2$, and the map has period $\pi$. The grid $\pi\ell/Q$ is within $\pi/(2Q)$ of every angle modulo $\pi$.
- **Numerical test.** On random samples the distance divided by the bound $5\gamma+\pi/Q$ is at most 0.71.

### 2.3 Lemma 6 (l.151–184): correct

**(i).**

- **Divergence theorem.** On $\{|w|>r\}$ the outward normal is $-w/r$, so $\int_\Omega\partial_wF=\frac12\int_{\partial\Omega}F(n_1-in_2)$ gives the factor $-\bar w/r$. The limit $-\varphi(0)$ and the identity $\mathcal K*\partial_zg=g$ follow.
- **Formula off the support.** It follows from $\partial_{\bar\zeta}(\bar z-\bar\zeta)^{-1}=(\bar z-\bar\zeta)^{-2}$ and has the right sign. The decay $O(|z|^{-2})$ gives $Tg\in L^2$.
- **Symbol.** $\partial_zTg=\partial_{\bar z}g$ and the multipliers $\pi i(\xi_1\mp i\xi_2)$ give the symbol $(\xi_1+i\xi_2)/(\xi_1-i\xi_2)$.
- **Numerical test of the convention** (`check_symbol.py`). The kernel formula agrees with the paper's symbol to $5$–$7\cdot10^{-4}$, an error that shrinks as the periodic box grows. It disagrees with the conjugate symbol by $1.5$–$2.7\cdot10^{-2}$. $\|Tg\|_2/\|g\|_2=1$.

**(ii).** The symbol is even, which gives the duality. The bounds are $\frac1\pi\int_{B_3}|y|^{-1}dy=6$, and $|\mathcal K|\le\frac1\pi$ with $|B_1|=\pi$, which gives the constant 1.

**(iii).**

- **Decomposition.** With $4^m\lambda\ge\|g\|_1$, every square of side $2^m$ has average at most $\lambda$. Kept squares satisfy $\lambda|Q_j|<\int_{Q_j}|g|\le4\lambda|Q_j|$, since the parent was not kept. So $|\Omega|<\|g\|_1/\lambda$, $|g_1|\le4\lambda$, $\|g_1\|_1\le\|g\|_1$ and $\|b_j\|_1\le2\int_{Q_j}|g|$.
- **Countably many squares.** $\|b_j\|_2\le\|g\mathbf 1_{Q_j}\|_2$, since subtracting the mean is an orthogonal projection, and the supports are disjoint. So $\sum b_j$ converges in $L^2$ to $g-g_1$, and $\sum Tb_j\to T(g-g_1)$ in $L^2$ because $T$ is an isometry. A subsequence converges almost everywhere, and Fatou's lemma applies to $\sum_j\int_{\mathbb C\setminus Q_j^*}|Tb_j|\le20\|g\|_1$.
- **Formula for $Tb_j$ off $Q_j^*$.** The smooth approximants supported in $B_{3\rho_j/2}(c_j)$ have kernels bounded uniformly on $\{|z-c_j|\ge2\rho_j\}$. So pointwise and $L^2$ limits agree almost everywhere, and the mean-zero subtraction is legitimate in the limit.
- **Kernel bound.** $|a_0||2a-a_0||a-a_0|^{-2}|a|^{-2}\le\rho\cdot\frac52|a|\cdot4|a|^{-2}\cdot|a|^{-2}=10\rho|a|^{-3}$. Sampling gives a largest ratio of 0.58 to the bound.
- **Integral off $Q_j^*$.** $\frac{10\rho}{\pi}\int_{2\rho}^\infty2\pi s^{-2}ds=10$.
- **Total.** $|Q_j^*|=2\pi|Q_j|$, and the constant is $16+2\pi+40=62.28<63$.

### 2.4 Proposition 2 (l.190–210): correct

- **Cutoffs.** Radial cutoffs with $|\nabla\chi|,|\nabla\eta|\le3$ exist: they must change by 1 over intervals of length $\frac12$. They give $|\partial_z\chi|,|\partial_{\bar z}\chi|,|\partial_{\bar z}\eta|\le\frac32$.
- **Splitting.** The identity for $\partial_z(\chi(f+E_1))$ and the splitting $\chi(f+E_1)=Z+\Phi$ are correct. All terms are in $C_c^\infty$, because $f+E_1=\partial_{\bar z}\psi$ is smooth even though $f$ alone need not be.
- **Bound on $\Phi$.** On $B_1$, $|z-\zeta|\ge\frac12$ on the support of $\nabla\chi$, so $|\Phi|\le\frac2\pi\cdot\frac32(m+\nu)=\frac3\pi(m+\nu)$.
- **Duality.** Lemma 6(ii) applies to $\chi E_2\in C_c^\infty$: $\|T\eta\|_\infty\le6\cdot\frac32=9$ and $|\int\eta g|\le9\|E_2\|_1+\|E_1\|_1\le9\nu$.
- **Negative part.** $g\ge-\phi\ge-(m+\nu)$ because $f\ge0$. The level-set integral uses $|\{|Z|>h\}\cap B_1|\le\min(\pi,63\nu/h)$ and $\log(1+m/\nu)\le\log2+\log^+(m/\nu)$. So $\int_{B_1}g_-\le\nu(1+\pi+63\log2)+63\nu\log^+=47.8\nu+63\nu\log^+$; the paper's 68 is loose.
- **Conclusion.** $9+2\cdot68=145$ and $2\cdot63=126\le145$.
- **Case $\nu=0$.** This gives $f=\phi$ almost everywhere on $B_1$. The remark at l.84 (a real-valued antiholomorphic function is constant) is correct.

### 2.5 Lemma 7 (l.214–238): correct

- **Normalisation.** $|U|^2=2a^2+\beta^2+c^2=1$, and $2|\det U|\le2a^2+\beta^2+c^2$ gives $\lambda\le2^{-1/2}$.
- **Case $\det U<0$.** $O^{\mathsf T}UO$ is upper triangular with diagonal $(\lambda,-\lambda)$ and $2\lambda^2+\mu^2=1$. With $S=\begin{pmatrix}1&s\\0&1\end{pmatrix}$, $S^{-1}\begin{pmatrix}\lambda&\mu\\0&-\lambda\end{pmatrix}S=\begin{pmatrix}\lambda&2\lambda s+\mu\\0&-\lambda\end{pmatrix}$, so $s=-\mu/(2\lambda)$ works. $|S|^2=2+\mu^2/(4\lambda^2)\le\frac54\lambda^{-2}\le4\lambda^{-2}$.
- **Case $\det U>0$.** $U^2=-\lambda^2I$, $-\beta c=a^2+\lambda^2$, $|c-\beta|=|c|+|\beta|\ge2\lambda$, and the average of $\det(e_\theta,Ue_\theta)$ is $(c-\beta)/2$. Then $Up_1=\lambda p_2$ and $Up_2=-\lambda p_1$ for the columns $p_1,p_2$ of $P$, which is $\lambda N$ with $N=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$. $\|P^{-1}\|=\|P\|$ for a $2\times2$ matrix of determinant $\pm1$.
- **Numerical test.** Building $P$ as in the proof for 20000 random $U$ gives $\max|P^{-1}UP-\lambda N|=4\cdot10^{-14}$ and $\|P\|,\|P^{-1}\|\le2\gamma^{-1/2}$ in every case.
- **The functions $E_1,E_2$.** The formulas for $\partial_{\bar z}\psi$ and $\partial_z\psi$ were checked by hand in both cases, including $\psi=\tilde v_2+i\tilde v_1$. $|E_1|^2+|E_2|^2=\frac12|\tilde E|^2$ (also numerically), and $|\tilde E|\le\|P^{-1}\||E|\|P\|\le4|E|/\gamma$.
- **Rescaling.** $m'=\lambda m/(4r^2)$ and $\nu'\le\nu/(\gamma r^2)$ use $|\det P|=1$. The first bound follows from $\lambda\ge\gamma^{1/2}$. For the second, $s\mapsto s(1+\log^+(s_0/s))$ is nondecreasing (its derivative is $\log(s_0/s)>0$ for $s<s_0$), and $\lambda\gamma\le4$. The case $\nu'=0<\nu$ is harmless.

## 3. Proposition 8 (Section 6) and Lemma 9

### 3.1 Parameters and scales (l.243–259): correct

`check_constants.py` checks each bound stated after (4) for $M\in\{2,2.5,3,5,10,10^2,10^3,10^6,10^{12},10^{30}\}$:

- $K\le2\cdot10^4M$, $Q+1\le3\cdot10^{10}M^2$, $\Lambda\le6\cdot10^{20}M^4$, $\gamma\le10^{-10}$
- $\alpha\ge10$ ($\alpha=14.2$ at $M=2$)
- $(\alpha+2)^2\le330M$ and $(\alpha+2)^2\le\frac32\alpha^2$
- (5): $\Lambda^2\le10^{42}M^8$

The bound $3M/K\le3\cdot10^{-4}$ holds with equality whenever $10^4M$ is an integer, which is true of every tested $M$. The floating-point comparison therefore failed, so I checked it with exact rationals. The claim $\tau_{k+1}<r_{k,N_k}<\sigma_k/n_k<\tau_k$ (l.259) holds because $n_k\ge3\cdot10^4/\tau_k$ and $\sigma_k<1$.

### 3.2 Lemma 9 (l.277–287): correct

- **Bound on $n_k$.** It is very loose: the ratio $n_k/(10^{41}M^72^{2\Theta_k})$ is at most $1.3\cdot10^{-4}$ at $\Theta_k=13$, $M=2$. It uses $\gamma^{-5/2}\le6\cdot10^{25}M^5$ (checked) and $1/\tau_k,1/\sigma_k\le2^{\Theta_k}$.
- **Which scale is smaller.** $\tau_{k+1}/\sigma_{k+1}=r_{k,N_k}/M<1$, so $\Theta_{k+1}=\log_2(\Lambda M/r_{k,N_k}^2)$. The displayed expansion is exact up to $\log_2(1/\sigma_k)\le\Theta_k$, and $C_0=10^{100}M^{15}$ absorbs the terms.
- **Induction.** With $T=\mathrm{tow}(m_0+2k)\ge\log_2C_0\ge16$, $\Theta_{k+1}\le2^{6T}\le2^{2^T}=\mathrm{tow}(m_0+2k+2)$.
- **End of the proof.** $5+\Theta_J\le\mathrm{tow}(m_0+2J+1)$, and $m_0\le\lceil\log_2C_0\rceil\le400M\le J-2$ (checked).

### 3.3 §6.1 Choice of scales (l.313–347): correct

- **Monotonicity (8), (9).** (8) follows from the semigroup property and Young's inequality. For (9), $(\chi_1-\chi_2)^2\le\chi_1^2-\chi_2^2$ is equivalent to $\chi_2\le\chi_1$.
- **Choice of $k$.** The $J$ differences are nonnegative because $(\tau_k,\sigma_k)$ decrease, and they telescope to at most $M$.
- **Choice of $j$.** The $N$ $L^2$-differences telescope to at most $\int_{-1}^2\|u_{r_{k,N}}\|^2\le\frac32$.
- **Order of the scales (11).** $\sigma_{k+1}=r_{k,N}/\Lambda<r_{k,N}\le r_{k,j+1}=R$. $\tau_{k+1}\le\tau_*$ because $r_{k,N}^2\le R^2<\delta R$. $\tau_*\le\delta/\Lambda$ because $R\le M$.
- **Remaining bounds.** $\delta\le\sigma/n<\sigma\tau/(3\cdot10^4)$ gives $\tau_*<\tau/2$ and $\sigma_{k+1}<\sigma/2$. (12) follows from $n\ge10^{10}\gamma^{-5/2}$ and $n\ge10^{10}(\alpha+2)^2$, and both follow from (6) because $M(\alpha+2)^2/\sigma^2\ge1$. (13) follows from $\tau_*\ge\tau_{k+1}$.

### 3.4 §6.2 Alignment (l.349–367): correct

- **Basic properties.** $F*\Psi=\bar F$ by the semigroup property. $f_{t,x}\le|F|$ and $|E_{t,x}|\le|F|$.
- **Pointwise inequality.** If $c=\langle A,U_0\rangle\ge0$ and $|U_0|=1$, then $|A|^2-c^2=(|A|-c)(|A|+c)\le2|A|(|A|-c)$. Otherwise the left side is $|A|^2\le2|A|(|A|-c)$.
- **Cauchy–Schwarz.** It is applied for the (infinite) measure $\Psi(t-s,x-z)\,ds\,dz\,dt\,dx$ and is legitimate. The two factors are $2\mathcal M(\tau_*,\sigma_{k+1})\le2M$ and $\mathcal M(\tau_*,\sigma_{k+1})-\mathcal M(\tau,\sigma)\le M/J$, using $\langle\bar F,U\rangle=|\bar F|$. This gives (14).
- **Partition.** On $Z_\ell$ the hypotheses of Lemma 5 hold ($\operatorname{tr}U=0$, $|U|=1$, $\gamma\le\frac14$). The least minimiser has distance at most the bound of Lemma 5.
- **Bounds (15).** $\|\bar h'\|_1=(\pi(\tau^2-\tau_*^2))^{-1/2}\le0.66/\tau$ and $\|\nabla\bar p\|_1\le1.03/\sigma$.

### 3.5 §6.3 Energy identity (l.369–405): correct

- **Smoothness.** $w$, $w_\ell$ and $\Xi$ are smooth: time convolution with a Gaussian makes functions that are measurable in $t$ and smooth in $x$ jointly smooth. So (17) holds classically.
- **The fluxes.** $\Xi_1(t,x)=\int p_{R^2}(y)(b(x)-b(x-y))u(x-y)\,dy$ gives $\|\Xi_1\|_1\le\sqrt\pi RM\le2RM$.
- **Time increments of $u_R$.** $\|u_R(t_2)-u_R(t_1)\|_2\le\sqrt2M|t_2-t_1|/R$, from $\|bu\|_2\le\sqrt2M$ and $\|\nabla p_{R^2}\|_1<1/R$.
- **Bound on $\Xi_2$.** The double-integral formula for $\Xi_2$ is right. Integrating in $t_2$ first gives $\int\int\!\!\int\dots=4\tau_*/\sqrt\pi$, so $\|\Xi_2\|_1\le8M^2\tau_*/(\sqrt\pi R)=4.51M^2\tau_*/R$, which proves (16).
- **Commutator identity.** $\operatorname{div}((\bar bw)*\rho_{\ell,\delta})=\bar b\cdot\nabla w_\ell-\mathcal R_\ell[\bar b]$ holds after substituting $z_1=z-\delta y$ and $\nabla\rho_{\ell,\delta}(\delta y)=\delta^{-3}\nabla\rho_\ell(y)$.
- **Assembling (17).** The integration by parts, the subtraction of $w^2$ using $\sum_\ell\tilde\zeta_\ell=1$, and the split $\mathcal R_\ell[\bar b]=\mathcal R_\ell[\bar b-\bar b_{k+1}]+\mathcal R_\ell[\bar b_{k+1}]$ give (17) with the stated signs.

### 3.6 §6.4 Effect of mixing (l.407–423): correct

**Translation bound (18).**

- The pieces are $\frac1n$ (from $\|\nabla p_{r^2}\|_1<1/r$, $\|u\|_2=2^{-1/2}$ and length 2), then $2\sqrt{3/2}/n=2.45/n$ (Young in time and (10)), then $2\sqrt2/(100n)$.
- The tail uses $2\int_{1/2}^\infty h\le e^{-1/(16\tau_*^2)}\le16\tau_*^2$ ($e^{-x}\le1/x$) and $16\tau_*^2<1/(100n)$.
- The total is $3.48/n<6/n$. The second bound totals $3.18/n<5/n$; it uses $u(t)=u(1)$ on $[1,2]$ to extract time 1 from (10).
- (19) follows by Minkowski, since $\rho_\ell$ vanishes outside $B_1$: $\frac14+\frac1{4K^2}<1$.

**Initial time.** $\mathcal S(-\frac12)\ge0.48(1-2\cdot10^{-6})^2=0.479998>0.45$.

**Final time.**

- $\|p_{R^2}-p_{R^2}*\text{avg}_\varepsilon\|_1\le\varepsilon\|\nabla p_{R^2}\|_1<\varepsilon/R\le\frac1{32}$ by (11). So $u_R(1)\in(\frac7{32},\frac{25}{32})$.
- $q^2\le q-a(1-a)$ on $[a,1-a]$, and $\int w(\frac32)=\frac12$ (area preservation).
- The result is $\frac12+5(Q+1)/n-a(1-a)\le0.32911<0.34$, using $n\ge10^6(Q+1)$. So the left side of (17) exceeds $0.11$.

### 3.7 §6.5 and §6.6 (l.425–511): correct

**Switching.** $|w_\ell^2-w^2|\le2|w_\ell-w|$ and $\|\bar b\|_{L^2([-\frac12,\frac32]\times\mathbb T^2)}\le2M$ give $(Q+1)(2\sqrt2/\tau+8M/\sigma)(6/n)\le6\cdot10^{-4}$ by (6).

**$\mathcal I_\Xi$ and $\mathcal I_{\rm reg}$.**

- $\|\nabla\rho_\ell\|_1\le6K+6$: $\int|\partial_a\rho_\ell|\le6$ and $\int|\partial_b\rho_\ell|=K\int|\beta'|\le6K$.
- $2RM/\delta+5M^2\tau_*/(R\delta)=7M/\Lambda$, so the constant is $168\cdot10^{-6}$.
- $2\cdot24\sqrt\pi=85.1\le96$.
- The example $\beta$ has integral 1, total variation 4 and support in $|s|\le0.375$ (checked numerically).

**Anisotropic bound (7).** $(\iota e\otimes e^\perp)y\cdot\nabla\rho_\ell=\iota(y\cdot e^\perp)K\beta(Ky\cdot e^\perp)\beta'(y\cdot e)$, and $\int|s|K\beta(Ks)\,ds\le\frac1{2K}$.

**Tail.** $\alpha\sigma<10^{-3}$, so (3) gives $\Lambda^{-1}$. Using $\zeta_\ell\le1$ for each $\ell$ costs the factor $Q+1$, and the result is $24\cdot10^{-6}$.

**Gaussian comparison.**

- $1/(16s_0)\ge62500(\alpha+2)^2\ge9\cdot10^6$. So $\sum_{\eta\ne0}e^{-|\eta|^2/(16s_0)}\le5e^{-1/(16s_0)}$, which is far below $e^{-(\alpha+2)^2/3}$. "Summing the series" (l.454) is right; one display of this bound would help.
- (a): the exponent is $\le(0.2+10^{-4})/3$, so the ratio is at most 1.07, and $|y+y_1|\le(\alpha+2)\sigma$ keeps the comparison valid. (b) and (c) are correct.
- (22) follows by substituting $z\mapsto z-y_1$.

**$Z_{\rm zero}$.** The integral over $\vartheta,y$ is handled by applying (22) for each fixed $(\vartheta,y)$ with $y_1=\vartheta\delta y$. The bound $48(|F|*\Psi)(t,x)$ follows. $|F|*\Psi-|\bar F|\ge0$ everywhere, so restricting to $Z_{\rm zero}$ and then dropping the restriction is legitimate. The result is $96M/J<10^{-3}$.

**$Z_\ell$.**

- The integrand of (21) depends on $y$ through $F(s,z-\vartheta\delta y)$. Applying (22) for fixed $(\vartheta,y)$ before integrating in $y$ is what makes the displayed bound valid; the text does this implicitly.
- The three integrals are at most $M$, $\sqrt2M/\sqrt J$ (from (14) restricted to $\bigcup Z_\ell$) and $(5\gamma+\pi/Q)M$.
- The numbers are $3M/K\le3\cdot10^{-4}$, $60K\gamma M=6\cdot10^{-5}$, $12\pi KM/Q\le3.8\cdot10^{-5}$ and $12\sqrt2KM/\sqrt J<10^{-100}$. In total $8\cdot4.0\cdot10^{-4}\le4\cdot10^{-3}$.

**$Z_{\rm two}$.**

- **Subtracting $w(s,z)$.** It uses $\operatorname{div}\bar b_{k+1}=0$ and $\int\nabla\rho_0=0$: $\int\bar b(z-\delta y)\cdot\nabla\rho_0(y)\,dy=\delta\int(\operatorname{div}\bar b)(z-\delta y)\rho_0=0$.
- **Ellipses inside the disk.** $\|P\|\cdot\frac92\lambda\le\frac98\sigma$. If $B_{\lambda/2}(y_i)$ meets $P^{-1}(B_{\alpha\sigma})$, then $\mathcal E_{i,4\lambda}\subset B_{\alpha\sigma+9\sigma/8}(x)\subset B_{(\alpha+2)\sigma}(x)$.
- **(i), (ii), (iii).** (i) uses the half-diagonal $\lambda/(2\sqrt2)<\lambda/2$. (ii) uses $2\gamma^{-1/2}\cdot\gamma\sigma/32=\lambda/2$. (iii) uses $B_{4\lambda+\lambda/(2\sqrt2)}\subset B_{5\lambda}$ and $100\pi=314.2<315$.
- **Applying Lemma 7.** $m_i,\nu_i\le\|F(s)\|_1\le M$ uses the bound at every time. $\frac1{4\lambda^2}(M+4M\gamma^{-3/2})\le16\cdot5M\gamma^{-5/2}\sigma^{-2}$.
- **Pointwise bound on $\mathcal R_0$.** For $z\in\mathcal E_{i,\lambda/2}$, the points $z-\vartheta\delta y$ lie in $\mathcal E_{i,\lambda}$ by (ii), where $\phi_i$ is defined. The multline bound follows from $|U|=1$ and $|y|\le1$.
- **First term.** The constant is $2\cdot\frac23\cdot315\cdot80\cdot12\sqrt2=5.70\cdot10^5\le10^6$. Combined with (6) and (18) this gives $6\cdot10^{-4}$.
- **The function $\omega$.** It is concave and 1-homogeneous, being a perspective. It is nondecreasing in $\nu$, since $\partial_\nu\omega=1+\log(1+\varsigma)-\varsigma/(1+\varsigma)\ge1$, and continuous at $\nu=0$. It is superadditive, and the index set is finite.
- **Jensen step.** Jensen's inequality needs a probability measure. Here $\mu$ has total mass at most 2: integrate $\bar h(s-t)$ in $t$ and then $x$ over $\mathbb T^2$, then $s$ over an interval of length 2. Homogeneity of $\omega$ removes the normalisation. **Suggested clarification:** add "$\mu$ has finite total mass" before "By Jensen's inequality" (l.506).
- **Bound on $\omega$.** $\omega(\sqrt2M/\sqrt J,M)\le3\sqrt2M/J^{1/4}$ follows from $1+\sqrt{J/2}\le(1+J^{1/4})^2$ and $\log(1+x)\le x$.
- **Second term.** The constant is $\frac{16\cdot12\cdot581\cdot315}3=1.17\cdot10^7$. The final bound is $1.5\cdot10^{-4}<10^{-3}$ (also checked with exact constants for all tested $M$).

**Conclusion.** The sum is $6\cdot10^{-4}+168\cdot10^{-6}+96\cdot10^{-6}+24\cdot10^{-6}+10^{-3}+4\cdot10^{-3}+6\cdot10^{-4}+10^{-3}=0.0075<0.01$, and the left side of (17) exceeds $0.11$. The contradiction is genuine.

### 3.8 Uses of area preservation

Every use is valid and runs in the right direction:

1. l.131: the translated field $\hat b$ is divergence-free.
2. l.294 and l.296: mean displacement and $|A_1\setminus E|=|E\setminus A_1|$; see §1.4 for the clause to add.
3. l.303: $\int u(t)=\frac12$ and the weak form $\int u\varphi=\int_{A_1}\varphi\circ X_t$, giving the continuity equation.
4. l.350: $F$ and $\bar F$ are traceless, which Lemmas 5 and 7 need.
5. l.370 and l.390: $\operatorname{div}\bar b=0$ turns $\bar b\cdot\nabla w_\ell^2$ into a divergence.
6. l.419: $\int w(\frac32)=\frac12$.
7. l.480: $\operatorname{div}\bar b_{k+1}=0$ removes $w(s,z)$ from $\mathcal R_0$.

## 4. Introduction and §1.2 against the cited papers

### 4.1 The proof overview, l.65: false as written

"... and we show that this is less than $0.11$ in absolute value at some scale above $\varepsilon$; hence $\varepsilon$ is small."

The argument yields the opposite. If $\varepsilon$ were small ($32\varepsilon\le\sigma_J$), the commutator would be small at a scale above $\varepsilon$, contradicting the change of more than $0.11$. Hence $\varepsilon$ is bounded below. **Local fix:** "...at some scale above $\varepsilon$ whenever $\varepsilon$ is below an explicit scale depending only on the cost; this contradicts the change of at least $0.11$, so $\varepsilon$ cannot be that small."

Items 1–4 of the overview (l.67–70), l.72 and the description of Proposition 2 (l.84) agree with the proofs.

### 4.2 Attributions in l.46 (and the abstract)

**Bressan (2003, Conjecture 1).**

- Agrees with Bressan's definitions: the torus, the set $\{0\le x_2\le\frac12\}$, the ball definition of mixing with $0<\kappa<\frac12$, the cost $\int\int|\nabla_xf|$, and $C$ depending only on $\kappa,\kappa'$.
- However, Bressan states no restriction $\varepsilon<\frac14$. That restriction appears in Crippa and De Lellis's restatement (Conjecture 6.1), in the restatement by Hadžić, Seeger, Smart and Street (§1.2), and in the counterexample paper. **Local fix:** move "$\varepsilon<\frac14$" out of the attribution, or attribute that form to the restatement.

**Bou-Rabee and Cooperman 2026a, Corollary 2.** The corollary gives fields $b_\varepsilon$ of cost $\le CL/\log L$ with $\limsup_{\varepsilon\to0}\sup_K\bigl||K\cap X_1^\varepsilon(A_1)|/|K|-\frac12\bigr|=0$. So for each fixed $\kappa<\frac12$, the image is $\kappa$-mixed once $\varepsilon$ is small *depending on $\kappa$*. The sentence "for every sufficiently small $\varepsilon$, a smooth divergence-free field ... is $\kappa$-mixed at scale $\varepsilon$, for every fixed $\kappa<\frac12$" admits the reading of one threshold for all $\kappa$, which is false. **Local fix:** "for every $\kappa<\frac12$ and every sufficiently small $\varepsilon$, depending on $\kappa$, ...".

**Bou-Rabee and Cooperman 2026c, Theorem 1.** Correct.

**Crippa and De Lellis (2008, Theorem 6.2).** It holds for **every** $p>1$, with $C(\kappa,\kappa',p)$, and for nearly incompressible flows. "for some $p>1$" misstates it. **Local fix:** "for every $p>1$". The description of their method, the logarithm of the distance between trajectories bounded through maximal functions of $D_xb$ (their §3), is accurate.

**Léger (2018).** Accurate. Hadžić, Seeger, Smart and Street (2018, p. 3–4) describe Léger's method as following "the square of a logarithmic $L^2$-Sobolev norm" of the passive scalar. The arXiv abstract (1604.00907) confirms that it recovers the $L^p$, $p>1$, results and that the method is not effective for $L^1$.

**Hadžić, Seeger, Smart and Street (2018).**

- Corollary 1.2 (with $Y=h^1$) is accurate. Their §1.2 assumes divergence-free flows, which the paper could say.
- Their §6 (Proposition 6.1) shows that the singular-integral estimate (47) fails for $b=(0,\pm1)$ across $x_1=0$, whose $Db$ is concentrated on a line. This is exactly as described.

**Cooperman (2023, Theorem 1).** It proves $|\log\operatorname{mix}(b)|\le C\|D_xb\|_{L^1}$ for fields that are a divergence-free shear at each time. The mixing scale $\operatorname{mix}(b)$ is the largest ball on which the mean of $u(1)=\pm2$ exceeds 1, which is a different notion from $\kappa$-mixing at scale $\varepsilon$. "proved it" slightly upgrades the result. **Local fix:** "proved a version of it", as the counterexample paper does.

**Qualitative note.** The overview (l.63) is accurate: a mean-zero translation, a time change making the gradient bounded at each time, an $L^1_tBV_x$ limit, two transported densities, renormalisation of Bianchini–Bonicatto (2020, Theorems 9.6 and 11.6, Proposition 9.8), $pq=0$, and the contradiction with mixing. The note also covers nearly incompressible flows; the paper's "the least cost of mixing at scale $\varepsilon$ tends to infinity" is correct.

**Papers not in the repository (from metadata and my own knowledge).**

- Bianchini–Bonicatto, Invent. Math. 220(1):255–393 (2020): confirmed. It gives renormalisation for nearly incompressible $BV$ fields.
- Ambrosio (2004): renormalisation for $BV$ fields, proved with anisotropic convolution kernels chosen through Alberti's rank-one theorem.
- Alberti (1993): the rank-one theorem.
- DiPerna–Lions (1989): the commutator method.
- Calderón–Zygmund (1952): the decomposition.

All are described accurately. I could not confirm Léger's volume and pages (28(5):829–849) by search; please check them against the published version.

### 4.3 §1.2 How far the bound is from optimal (l.88–89): correct

- $\mathrm{tow}(4)=65536$ and $\mathrm{tow}(5)=2^{65536}$, so $\log^*(1/\varepsilon)\le5$ for $\varepsilon\ge2^{-65536}$.
- $10^{-7}s>1$ if and only if $\log^*>10^{336}$.
- $N=n^2\sim\sigma^{-4}$, and the ratio $n\Lambda\ge10^{10}M(\alpha+2)^2\gamma^{-5/2}\sigma^{-2}\Lambda>\sigma^{-2}$.
- The error of the $Z_{\rm two}$ second term is $\Lambda^2\gamma^{-3/2}M/J^{1/4}\sim M^{8+3+1}/J^{1/4}$, which forces $J\sim M^{48}$.
- The heuristic about a power of $L$ is labelled as a heuristic.

### 4.4 Is an explicit lower bound tending to infinity already known?

**In the cited papers: no.**

- Bressan (2003) poses the problem.
- Crippa–De Lellis, Léger, and Hadžić–Seeger–Smart–Street give logarithmic bounds for $L^p$, $p>1$, and for $h^1$.
- Cooperman gives a bound for shears.
- The turns-and-shears paper treats compositions of turns and shears.
- The qualitative note gives no rate and says so.
- Hadžić–Seeger–Smart–Street (§1.2) state that the conjecture is open, and Léger says his method does not reach $L^1$.

**Outside the cited papers.** I know of no explicit rate for general divergence-free flows with the $L^1$ cost.

**Caveats.**

1. The brief restricted my web searches to checking attributions, so I did not survey the 2025–2026 literature. A search for Léger's paper surfaced arXiv:2511.03360, which I did not open.
2. The counterexample paper cites Brué, Colombo and Johansson (arXiv:2510.02921, 2025) for "a lower bound on the mixing scale at large times for a fixed divergence-free velocity field that is periodic in time". That regime is different, but the present paper should cite it in l.46 and say why it does not give a rate in this problem. The README's `references/` row already mentions it.
3. A search result also listed Bonicatto–Marconi (arXiv:1910.03277) on regularity estimates for autonomous $BV$ divergence-free fields in $\mathbb R^2$, a restricted class. The authors may want to check whether it gives a mixing bound for autonomous fields.

**Recommendation.** Keep "As far as we know" (l.60) but run a literature search before submission.

## 5. Style, self-containedness and README

### 5.1 Letters with two meanings

Within one section (the style guide requires a fix):

- **Section 2.** The symbols $s_1,s_2$ are heat parameters in $h_{s_1}*h_{s_2}$ (l.100) and singular values (l.144). $v_1,v_2$ are components of $v$ (l.121) and right singular vectors (l.144). $\xi\in\mathbb Z^2$ is a Fourier index (l.100) and $\xi(t)=\int_0^t\bar v$ (l.131). $g$ is the function in Lemma 3 (l.121) and $g(t)$ in Lemma 4 (l.131). $g_1,g_2$ are the convolution factors (l.98) and line integrals (l.121).
- **Sections 4 and 6.** $\lambda$ is $|\det U|^{1/2}$ in the proof of Lemma 7 (l.223) and the grid size $\sqrt\gamma\sigma/8$ in §6.6 (l.480), where Lemma 7 is applied with $r=\lambda$ (l.486). A reader checking the first bound of Lemma 7 at $r=\lambda$ meets both meanings, and Lemma 6 uses $\lambda$ for the level (l.156). Use another letter for the grid size.
- **Section 6.** The bar marks four different operations: $\bar b$ is the time smoothing at $\tau_*$ (l.370), $\bar F$ the coarser smoothing (l.350), $\bar h,\bar p$ the difference kernels (l.350), and $\bar\tau,\bar\sigma,\bar r$ the comparison scales (l.318–322).

Across sections (recommended, since a reader can confuse them):

| Letter | Meanings |
|---|---|
| $C_0$ | a matrix (l.96); the constant of Lemma 9 (l.286) |
| $T$ | the operator; $\mathrm{tow}(m_0+2k)$ (l.286) |
| $Q$ | the number of directions; dyadic squares $Q,Q_j$ (l.173) |
| $\beta$ | the mollifier profile (l.261); a matrix entry (l.223) |
| $\Theta$ | the time change (l.131); $\Theta_k$ (l.282) |
| $\varphi$ / $\phi$ | the cutoff $\varphi$ in Lemma 4 (l.131); the test function $\varphi$ (l.161); the bounded function $\phi$ of Proposition 2 (similar glyphs) |
| $\eta$ | the cutoff (l.191); a lattice point $\eta\in\mathbb Z^2$ (l.454) |
| $\chi$ | the cutoff (l.191); the multipliers $\chi_1,\chi_2$ (l.322) |
| $\rho$ | the mollifiers; the circumradius $\rho_j$ (l.175) |
| $a$ | l.179; l.223; $a_+$ (l.352); $\frac7{32}-10^{-6}$ (l.419) |
| $\mu$ | l.144; l.225; the measure (l.506) |
| $N$ | the matrix $N$ (l.223); $N_k$ (l.253) |
| $h$ | the heat kernel; the level variable (l.203) |
| $Z$ | $T(\chi E_2)$ (l.195); $Z_{\rm zero}$, $Z_{\rm two}$, $Z_\ell$ |
| $E$ | the set (l.292); the error matrices |
| $s$ | $(\log^*)^{1/48}$ (l.298); time; $s_0$ (l.233 and l.454 with different meanings) |
| $r_1$ | $\pi/512$ (l.296); next to $r_{k,1}$ |
| $m$ | Lemma 6 Step 3; Proposition 2; $m_0,m_1,m_2,m_i$ |

### 5.2 Coined terms and internal labels

- **Word subscripts.** $Z_{\rm zero}$, $Z_{\rm two}$, $\mathcal I_{\rm sw}$, $\mathcal I_{\rm reg}$ (l.364, 402–403) are labels rather than mathematical names (style §8, "No internal names"). Suggest $Z_0$, $Z_*$ or $Z_{Q+1}$, and $\mathcal I_1,\dots,\mathcal I_4$.
- **Coined phrases.** "normalized velocity fields" and "normalized flow" (l.124, 242); "rank-two regions" and "near-rank-one threshold" (l.89); "Gluing" (l.70). Replace each by its description, for example "the threshold $\gamma$ on $|\det U|$".
- **Vivid words** (style §9, plainest word): "escape it" (l.84), "exponentiates the scale" (l.89), "the gain of the anisotropic mollifiers" (l.269) and "This is where the anisotropic mollifier pays" (l.474).
- **Repetition.** l.269 and l.474 make the same remark; keep one. Likewise "this is where mixing enters" (l.419) and "this is where the bound at every time is used" (l.486) are signposts that can go.

### 5.3 Headings, titles, numbering

- **Italic run-in headings.** l.67–70 (the overview list) and l.426, 431, 436, 452, 454, 465, 470, 480, 511 (§6.5–6.6) use italic labels. Style §4 and §6 allow only numbered steps (`\emph{Step 1.}` plus one sentence). Suggest "Step 1. We bound the switching term ..." through "Step 8"; in the overview list, drop the italic titles.
- **Section titles.** Section 3, "The conjugate Beurling–Ahlfors transform", has personal names in a section title (style §12). Something like "A singular integral in the plane" would avoid them. Section 6, "Proof of the proposition", does not name its object (style §3).
- **Numbering.** Results are numbered globally (Theorem 1, Proposition 2, ...) rather than by section (style §3). This matches the companion papers in the repository, so I leave it to the project overlay.
- **Abstract.** It has about 143 words against the target of 100–130 (style §3).
- **Figure.** There is no page-1 figure (style §3, for a longer paper); this is optional.

### 5.4 Undefined notation

- $e\otimes e^\perp$ appears in the overview (l.68) before $\otimes$ is defined (l.96).
- "nearly incompressible" (l.63) is undefined; l.60 says "flows that change areas by a bounded factor", which could be reused.
- "$\gtrsim$" (l.50) appears in an informal display, which is acceptable.

Otherwise every symbol is defined before use, including $\mathcal M$ (in words, l.67), $\log^+$ (l.74) and $\mathrm{tow}$ (l.48).

### 5.5 Commentary on how the work was developed

- The only such commentary is the "Use of artificial intelligence" subsection (l.91–92). `writing-style.md` §3 requires it, and it ends with the required sentence.
- It is longer and more procedural than "a short, candid statement". It also says that "two separate Claude Opus 5.5 sessions refereed it independently", which will need updating if this report leads to changes.
- l.60 ("As far as we know") and l.84 ("we have not found the quantitative form in the literature") are literature claims, which is acceptable.
- Possible related classical result (from memory, not checked against a source): Stein's theorem that a nonnegative function whose Riesz transforms are locally integrable lies locally in $L\log L$ (E. M. Stein, Studia Math. 32 (1969)). It is the same phenomenon of a sign condition upgrading a weak-type bound, and might be worth a sentence after Proposition 2.

### 5.6 Self-containedness

The paper is self-contained. The proofs use only standard facts: Plancherel, Lebesgue differentiation, Fatou, Gaussian integrals, Cayley–Hamilton and Jensen. Bianchini–Bonicatto, Ambrosio and Alberti appear only in the overview. The constants of the classical estimates are proved in Section 3.

### 5.7 README (commit 495d29c)

**"Open question" passage (README l.58).** The statement agrees exactly with the first inequality of Theorem 1: the hypotheses, the $\frac14$-mixing, $\varepsilon<\frac14$, the constant $10^{-7}$, the exponent $\frac1{48}$ and "$-1$". One minor point: the clause "the best known explicit rate of growth is a power of the iterated logarithm" follows a link to the qualitative note, which covers nearly incompressible flows, while the explicit rate is proved only for divergence-free flows. Suggest "for area-preserving flows, the best known explicit rate ...".

**Table row (README l.71).** "proves that mixing at scale $\varepsilon$ by a smooth divergence-free flow costs at least a power of the iterated logarithm of $1/\varepsilon$" overstates Theorem 1. The theorem gives at least $10^{-12}(\log^*(1/\varepsilon))^{1/48}$, a small constant times a power, and only for $\frac14$-mixing of $A_1$. **Local fix:** "costs at least a constant times the 48th root of the iterated logarithm of $1/\varepsilon$".

**Other.** The README's title for the paper and its file paths are correct.

## 6. Numerical checks run

| Script | Checks | Result |
|---|---|---|
| `check_constants.py` | Every bound after (4); (5); $\gamma^{-5/2}$, $\gamma^{-3/2}$; Lemma 9 ($n_k$ bound, $\Theta_0$, $m_0\le400M$, $3J$); all §6.4–6.6 constants; sum of errors; Theorem 1 constants; $16+2\pi+40$; $1+\pi+63\log2$; $100\pi$ | All pass. The apparent failures of $3M/K\le3\cdot10^{-4}$ are equality cases in floating point, confirmed with exact rationals. |
| `check_lemmas.py` | (1)–(3) by quadrature; Lemma 5 (20000 random $U$); kernel bound of Lemma 6(iii) ($2\cdot10^5$ samples); Lemma 7 construction of $P$ (20000 random $U$) and the $E_1,E_2$ identity; Lemma 3 on random trigonometric fields; the example $\beta$ | All pass. Largest ratios to the bounds: 0.71 (Lemma 5), 0.58 (kernel), 0.05 (Lemma 3). Lemma 7 holds to $4\cdot10^{-14}$. |
| `check_symbol.py` | Sign convention of the symbol of $T$ (Lemma 6(i)) | The paper's symbol matches the kernel formula; the conjugate symbol does not |
| `build/` | Recompiled PDF against the committed PDF | Identical text, 17 pages, no warnings |

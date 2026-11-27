# Referee report on `PROOF-TURNS-SHEARS-2D.md`: the cost of mixing by turns and shears in two directions

Independent referee report, 2026-11-27. Scope: I checked every step of `PROOF-TURNS-SHEARS-2D.md` (§§1–4 and the sharpness paragraph) line by line. I compared it with the proof of Lemma 4 of `turns-and-shears.tex` and with `PROOF.md` §§2–4. I checked the external citations, ran the three scripts, and tested the key inequalities with my own code on exact and high-precision examples. The examples include words that use both shear directions between turns.

**Overall verdict: correct.** I found no false step and no gap. Three places need a sentence or a sharper citation (L1–L3 below, "correct after local fix"). None changes a constant or the structure of the argument. With them, the document proves the Theorem: every word of turns and BV shears in the two directions with $|\Phi(A_1)\triangle E|\le\kappa/8$, $E$ $\kappa$-mixed at scale $\varepsilon\le e^{-16}$, has
$$A\ \ge\ \frac{\kappa}{6400}\,\frac{L}{\log L}.$$
Together with Proposition 2 of `turns-and-shears.tex`, whose word uses only turns and vertical shears and so belongs to this model, the optimal cost in this model is of order $L/\log L$ for each fixed $\kappa$.

The constants are very generous. On about 38,000 exact planar words the largest value of $|E_2|/(VH)$ I found was $56/3\approx18.7$, against the proved $2917$. In my Proposition 3 simulations, completions integrated to at most $0.05\,\sigma$, against the proved $220\,\sigma$.

---

## Verdict table

| # | Step | Verdict | Fix or comment |
|---|---|---|---|
| 1 | Set-up: turns and shears preserve area; inverses have the same cost | Correct | — |
| 2 | §1: one-sided and uncentred weak-type bounds; citation of Grafakos–Montgomery-Smith (GMS) Lemmas 1–2 | Correct after local fix (L2) | GMS Lemma 2 is a sharper inequality. The bound $2\|f\|_1/\lambda$ needs one more line (D1) |
| 3 | Lemma 1: Borel measurability of the witness set | Correct | Projection of $\sigma$-compact sets |
| 4 | Lemma 1: change of variables $w=u-Kb$; bi-Lipschitz; $U$, $f_w$ nondecreasing; identity (3) $=T+KJ$ | Correct | Chain rule a.e. through the bi-Lipschitz map (D2) |
| 5 | Lemma 1: case $U(w,v+2h)\ge u+\ell$; forward maximal bound $2k(T+KJ)$; Jacobian $\ge1$ | Correct | — |
| 6 | Lemma 1: case $U(w,v+2h)<u+\ell$; $b(u,s)-b(u+\ell,s)>\ell/(2k)$ on $[v+h,v+2h]$; area $\le2\lvert Y\rvert\le4kS$ | Correct | — |
| 7 | Lemma 1: forward and backward choices; $T,S$ swapped iff exactly one interval is backward; $J$ invariant | Correct | All three nontrivial reflections checked (D2) |
| 8 | Lemma 2, plane: $P(u,v)=(u+b,v-a)$ is the initial point; formula (6); $0\le C_{ij}\le2t_j$, $0\le D_{ji}\le2s_i$ | Correct | — |
| 9 | Graphs (7): box, uniqueness of crossings, continuity of the centre map, Brouwer | Correct | Identical to `PROOF.md` §2, with $c_{ij}$ replaced by $C_{ij}$ |
| 10 | Integrals (8): $T\le2VH$, $S\le2VH$, $J=VH$ | Correct | — |
| 11 | $D_0$ ($\le32VH$), strips (9), binary decisions, margins (10), genuine trajectory from $P$ | Correct | — |
| 12 | Surjectivity of $P$; area bound (11) | Correct after local fix (L1) | $\det DP$ can be negative. State $\lvert\det DP\rvert\le1+(-b_u)+a_v+(a_ub_v-a_vb_u)$ |
| 13 | Bands: $V_z(d)\le a(u+3d,v)-a(u-3d,v)$; halves; $k=6c$; four Lemma 1 sets of area $\le(12k+4k^2)VH$; total $37+48k+16k^2$; $2917$ | Correct | — |
| 14 | Periodic profiles: truncation, factorization into half-plane shifts, identical bands, cost bound, $n\to\infty$; measurability | Correct | — |
| 15 | Prop. 3, turns: hit mass $\le2s^2$; isometry on $Z$; boundary distance $t$; density $\le4s$; $2s^2(1+\log4)<5s^2$; $10\rho$; hits $\le2\rho$ | Correct | The step $\log(1+\sqrt2s/t)\le\log(2s/t)$ needs $t\le(2-\sqrt2)s$, which holds since $t\le s/2$. Say so |
| 16 | Time slots; (13) $V(I)+H(I)\le2\sigma\lvert I\rvert$; turn-free maps $S_{t,s}$; (14) is the Lemma 2 band sum of the full and partial shears on $I$ | Correct | — |
| 17 | Stopping rule: segments, portions, completed intervals, doubling of $d_\varepsilon$, finiteness, measurability | Correct | — |
| 18 | Completed interval: $e_*\le r+V^{[s,t]}(d_*)$, $d_*\le r+H^{[s,t]}(e_*)$, so each is at most twice its band | Correct | — |
| 19 | Dyadic assignment: $s<q<t$; at most one completion per pair per cell; reference label $p=S_{a,q}X_qz$; $p\in E_2(I)$; cell mass $\le\min(1,2917V(I)H(I))$ | Correct | The central new idea. Checked pointwise on every completion in my simulations (C3) |
| 20 | Level sums $\min(2^j,3000\sigma^22^{-j})$; total $\le4b_0$; $4\sqrt{3000}<220$; (15) | Correct | — |
| 21 | Stretch on portions: $Q_\varepsilon$, dyadic radius in $[2r,4r)$ is in the list, ratio $\le3+8\int_{J_0}Z$ ($\le4+\dots$ always) | Correct | — |
| 22 | $\int\sum_{J_0}\int_{J_0}Z\,d\mu\le D\sigma$; telescoping of $\log^+$; Jensen; monotonicity of $x\log(4+b/x)$; $4+D\le5+2L$; (12) | Correct | — |
| 23 | BV profiles: sampling, cyclic variation, a.e. avoidance of discontinuities, convergence, dominated convergence, cost bound | Correct | — |
| 24 | §4: measure $\mu$, marginals, $m\ge\kappa/8$, separation $\ge1/8$ | Correct | — |
| 25 | §4: (16), $L\ge16$ inequalities, deduction of (1) with $6400$ | Correct | — |
| 26 | Sharpness paragraph: cost $17n+3$, discrepancy $1/(2\pi n)$, $(n-5)\log(n-4)<L\le(n-1)\log n$ | Correct | Matches `turns-and-shears.tex` Prop. 2 and `sweeping-parallel-bands.tex` Cor. 2 |
| 27 | Comparison with Lemma 4 of `turns-and-shears.tex` | Consistent | See D8. Reduces correctly to one direction ($H=0\Rightarrow E_2=\varnothing$) |
| 28 | External citations | Say what is used | See "Cited results". L2 for GMS. AFP section number and Folland not checked against the books |
| 29 | Internal links (`papers/…`, `astra/PROOF.md`, `astra/RATE-PROOF.md`) | Editorial (L3) | Paths do not resolve here; `RATE-PROOF.md` was not supplied. The proof does not depend on it |
| 30 | Scripts in `scripts/` | All three pass with Python ≥ 3.8 | `check_pair_stretch.py` fails under the default `python3` here (3.7.6): `math.isqrt` (C1) |
| 31 | My own tests (Lemma 1, Lemma 2, Proposition 3) | No violation | C2–C4 |

---

## Local fixes

- **L1 (Lemma 2, (11)).** $\det DP=1+b_u-a_v+(a_ub_v-a_vb_u)$ has the negative terms $b_u$ and $-a_v$, so it can be negative. The area formula needs
  $$|\det DP|\le 1+(-b_u)+a_v+(a_ub_v-a_vb_u),$$
  a sum of four nonnegative terms (the bracket is $\ge0$ because $a_u,b_v\ge0$ and $-a_vb_u\ge0$). Add this line. This is the same fix as F3 in `PROOF-referee.md`.
- **L2 (§1, GMS citation).** GMS Lemma 1 is the rising-sun identity $\lambda|\{M_Rf>\lambda\}|=\int_{\{M_Rf>\lambda\}}f$ (and the same for $M_L$). That gives the one-sided bound $\|f\|_1/\lambda$. GMS Lemma 2 is $\lambda(|A_\lambda|+|B_\lambda|)\le\int_{A_\lambda}f+\int_{B_\lambda}f$. The bound $|\{M_1f>\lambda\}|\le2\|f\|_1/\lambda$ follows from it, or more simply from GMS (4), $\sup(M_L,M_R)=M_1$, together with Lemma 1. Cite "Lemma 1 and identity (4)", or add the one-line deduction. GMS state strict levels for $0\le f\in L^1$. The proof already passes to non-strict levels.
- **L3 (links).** The links `papers/turns-and-shears.tex`, `papers/sweeping-parallel-bands.tex`, `astra/PROOF.md` and `astra/RATE-PROOF.md` do not resolve in this directory. `RATE-PROOF.md` was not supplied. The proof is self-contained and uses that reference only as attribution for the stopping rule.

---

## Details

Notation is as in the proof. $R$ is the ramp of width $2\eta$ and $K=2k$ in Lemma 1.

### D1. §1: the maximal inequalities

For $0\le f\in L^1(\mathbb R)$, GMS Lemma 1 gives $|\{M^+f>\lambda\}|=\lambda^{-1}\int_{\{M^+f>\lambda\}}f\le\|f\|_1/\lambda$. Intersecting over thresholds $\lambda'\uparrow\lambda$ gives the non-strict level. Every two-sided average at $x$ is a convex combination of the two one-sided averages at $x$, so $M=\max(M^+,M^-)$, and $|\{Mf\ge\lambda\}|\le2\|f\|_1/\lambda$.

Every use in the proof is one of these. The forward bound appears in both cases of Lemma 1 and in the vertical average of $\mathbf 1_Y$. The uncentred bound appears in $D_0$. There, $u$ is an endpoint of the interval with endpoints $u$ and $F_i(v)$, so a one-sided bound would also do. Joint measurability holds because slice averages are differences of Lipschitz primitives, so the suprema can be taken over rational lengths and are lower semicontinuous.

### D2. Lemma 1

**Change of variables.** $\varphi_v(u)=u-Kb(u,v)$ has $\varphi_v'=1-Kb_u\ge1$ and is onto because $b$ is bounded. Its inverse $U(w,v)$ is Lipschitz. From $\varphi_v(u)-\varphi_v(u')=K(b(u',v)-b(u',v'))$ we get $|U(w,v)-U(w,v')|\le K\,\mathrm{Lip}(b)\,|v-v'|$, and inversion is 1-Lipschitz in $w$.

$U$ is nondecreasing in $v$: if $v<v'$, then $\varphi_{v'}(u)\le\varphi_v(u)=w=\varphi_{v'}(u')$, so $u\le u'$. Hence $f_w=a(U,v)$ is nondecreasing. Differentiating gives $U_v=Kb_v/(1-Kb_u)$. The a.e. chain rule applies because the inverse map sends null sets to null sets. Multiplying $f_w'=a_uU_v+a_v$ by the Jacobian $1-Kb_u$ gives $a_v+K(a_ub_v-a_vb_u)$. This proves (3).

**Case 1.** $U(w,v)=u$ and $U(w,v+2h)\ge u+\ell$. Monotonicity in both variables gives $f_w(v+2h)-f_w(v)\ge a(u+\ell,v)-a(u,v)\ge h/k$. So the forward average of $f_w'$ on $[v,v+2h]$ is at least $1/(2k)$. The area in $(w,v)$ is at most $2k(T+KJ)$. Since the Jacobian of $(u,v)\mapsto(w,v)$ is at least 1, the area in $(u,v)$ is no larger.

**Case 2.** For $s\in[v+h,v+2h]$ we have $u=U(w,v)\le U(w,s)\le U(w,v+2h)<u+\ell$. Then $b(U(w,s),s)-b(u,v)=(U(w,s)-u)/K<\ell/K$ and $b(u,s)-b(u,v)\ge\ell/k$. Hence $b(u,s)-b(u+\ell,s)\ge b(u,s)-b(U(w,s),s)>\ell/k-\ell/(2k)$. So $(u,s)\in Y=\{M^+_u(-b_u)\ge1/(2k)\}$ for every such $s$, without exceptions, since averages are differences of primitives. Then $M_v^+\mathbf 1_Y(u,v)\ge1/2$. With $|Y|\le2kS$ the area is at most $4kS$. The total is $2k(T+2kJ)+4kS$.

**Orientations.** Put $\tilde a(\tilde u,\tilde v)=\alpha a(\alpha\tilde u,\beta\tilde v)$ and $\tilde b=\beta b(\alpha\tilde u,\beta\tilde v)$. Then $\tilde a_{\tilde u}=a_u$, $\tilde b_{\tilde v}=b_v$, $\tilde a_{\tilde v}=\alpha\beta a_v$ and $\tilde b_{\tilde u}=\alpha\beta b_u$. The increment on the chosen interval becomes the forward increment.

If $\alpha\beta=1$, all signs and $T,S,J$ are unchanged. If $\alpha\beta=-1$, set $u'=\tilde v$, $v'=\tilde u$, $a'=\tilde b$, $b'=\tilde a$. This restores the four signs and gives $T'=S$, $S'=T$, $J'=J$. Condition (2) maps to (2) with $\ell,h$ exchanged. The bound becomes $2k(S+2kJ)+4kT$, as stated.

My numerical test (C4) found area/bound at most $0.15$ over all four orientations. Its functions are generic and do not come from the crossing construction.

### D3. Lemma 2: parametrization, graphs, integrals

With $x_0=u+b$ and $y_0=v-a$, the first coordinate before vertical step $i$ is $x_0+\sum_{j<i}\gamma_jt_jb_j$, so $C_{ij}=t_j(1+\gamma_j\mathbf 1_{j<i})\in\{0,t_j,2t_j\}$. The second coordinate before horizontal step $j$ is $y_0+\sum_{i<j}\delta_is_ia_i$, so $D_{ji}=s_i(1-\delta_i\mathbf 1_{i<j})\in\{0,s_i,2s_i\}$. If all bits agree with their tests, induction in time shows that $P(u,v)$ follows the proposed decisions.

This is exactly the structure of `PROOF.md` (5), with initial instead of mixed data. The graph construction, the Brouwer step, uniqueness of crossings ($v-G_j(F_i(v))$ has slope at least 1) and the box carry over verbatim. The centre map is in fact Lipschitz, as noted in `PROOF-referee.md` D2. For the integrals, $T=\sum_is_i(F_i(-\infty)-F_i(\infty))=\sum_{ij}s_iC_{ij}$ and symmetrically $S=\sum_{ij}t_jD_{ji}$. For $J$, the pair integrand is $R'(\xi)R'(\zeta)(1-F_i'G_j')$, which is $R'\otimes R'$ times the Jacobian of the bijection $(u,v)\mapsto(\xi,\zeta)$. Evans–Gariepy Thm 3.9 gives 1 for each pair, so $J=VH$.

**Margins.** Off the strips, $x_i-p_i=(u-F_i(v))+\sum_jC_{ij}[b_j(u,v)-b_j(F_i(v),v)]$. All brackets have the sign opposite to $u-F_i(v)$, and their weighted sum is at most $2|b(u,v)-b(F_i(v),v)|$ in modulus. Off $D_0$ that is less than $|u-F_i(v)|/2$. So the decision is correct, with $|x_i-p_i|>\tfrac12|u-F_i(v)|>\eta/2$. The vertical case is the same.

**Bands.** At a good point, a counted vertical cut has $|u-F_i(v)|\le2|x_i-p_i|\le2d$. Its ramp lies in $[F_i(v)-\eta,F_i(v)+\eta]\subset(u-3d,u+3d)$ because $\eta<s_0\le d$. So $V_z(d)\le a(u+3d,v)-a(u-3d,v)$.

One half of each increment carries at least half. Then $e\le cV_z(d)$ gives $3e\le6c\,[\text{half-increment of }a]$, and likewise $3d\le6c\,[\text{half-increment of }b]$. This is (2) with $\ell=3d$, $h=3e$, $k=6c$. Each of the four sets has area at most $2k(2VH+2kVH)+4k\cdot2VH=(12k+4k^2)VH$.

Adding $D_0$ ($32VH$) and the (11) surcharge ($S+T+J\le5VH$) gives $37+48k+16k^2$. For $c=2$ this is $37+576+2304=2917$.

For the length-2 word "$V^+$ then $H^+$" the witness set is $\{|x|\le2t,\ |y_1|\le2s\}$ with $y_1$ the post-shift height, of area $16VH=4c^2VH$. So the bound has the right form $C\,c^2VH$. The ratio $|E_2|/(VH)$ equals 16 for these words, and the largest value in my search was about 18.7 (C2).

### D4. Lemma 2: periodic profiles

For starts in $[0,n)^2$, both lifted coordinates stay within $\sum\|g\|_\infty$ of the start. Every band of radius at most $R_0$ about a recorded coordinate therefore lies in $(-m+2,n+m-2)$. There the truncated profile equals the periodic one, and both truncation jumps lie outside every band.

A truncated shear is the composition, in any order, of the half-plane shifts at its jumps, because its transverse coordinate does not move. All its half-plane shifts record the same coordinate, so the planar band sums equal the periodic ones. Interior jumps cost at most $(n+2m)$ per-period variations and each boundary jump at most $\|g\|_\infty$.

The periodic witness set is $\mathbb Z^2$-periodic, so its area in $[0,n)^2$ is $n^2$ times the unit area. Dividing by $n^2$ and letting $n\to\infty$ gives (5) per period. Measurability is fine. Witnesses can first have $d$ enlarged to $\min(R_0,cH_z(e))$, then $e$ to $\min(R_0,cV_z(d))$. This preserves (4) and puts both radii in finite lists of values.

### D5. Proposition 3: turns, slots and the stopping rule

**Turns.** Lifts of the outside endpoint avoid the open lifted rectangle, so $d\ge t$. The moved endpoint travels at most $\sqrt{s^2+s'^2}\le\sqrt2s$ for a half turn and at most $s$ for a quarter turn. With $t\le s'/2\le s/2\le(2-\sqrt2)s$ we have $1+\sqrt2s/t\le2s/t$. The boundary-distance density is $2(s-2t)+2(s'-2t)\le4s$. Then
$$4s\int_0^{s/2}\log\frac{2s}t\,dt=4s^2\big(\log2+\tfrac12\big)=2s^2(1+\log4)\approx4.77s^2<5s^2.$$
Using either marginal gives $10s^2$ per turn, so $10\rho$ in total. The hit mass is at most $2|Z|\le2s^2$, so the integrated number of hits is at most $2\rho$. This matches Step 1 of Lemma 4 of `turns-and-shears.tex`, which reaches $10s_1^2$ by a slightly different layer-cake computation.

**Slots.** Slot lengths $\ge\sigma_i/(2\sigma)$ give (13). On a vertical slot the transverse coordinate is constant. So $\int_{\text{slot}\cap I}\nu^v_\tau([x-d,x+d])\,d\tau$ is the variation of the partial shear $f\,g$, with $f$ the fraction of the slot in $I$, on $[x-d,x+d]$. Hence (14) is literally the Lemma 2 band sum of the turn-free word of full and partial shears on $I$.

**Stopping rule.** Inside a segment no turn moves either endpoint, so both follow $S$. Initially $|\Delta x|,|\Delta y|\le d\le r<2r$, the lifted differences are continuous in time, and the coordinate that reaches $2r$ last stays in $[-2r,2r]$ on the whole portion. At completion that coordinate equals $\pm2r<1/2$, so the next $d_\varepsilon$ is at least $2r$. That gives at most about $\log_2(1/(4\varepsilon))+1$ completions per segment and positive durations. For $r\ge1/4$ the ratio is at most $(\sqrt2/2)/(1/4)<4$.

### D6. Proposition 3: completions, cells and the count $220\sigma$

On a vertical slot, $d(\Delta y)/d\tau=(g(x')-g(x))/|\text{slot}|$. For a right-continuous step profile, $|g(x')-g(x)|$ is at most the lifted variation of $(x,x']\subset[x-d_*,x+d_*]$. Integrating gives $e_*\le r+V^{[s,t]}_z(d_*)$, and symmetrically $d_*\le r+H^{[s,t]}_z(e_*)$. With $e_*,d_*\ge2r$ each is at most twice its band.

**Dyadic cells.** At each level at most one closed dyadic interval contains $[s,t]$, since $s<t$. The containing intervals form a chain, so the finest one exists, and its midpoint satisfies $s<q<t$. Two completions of one pair have disjoint interiors, so they cannot share $q$.

$S$ is a cocycle, so $S_{\tau,a}S_{a,q}X_qz=S_{\tau,q}X_qz=X_\tau z$ for $\tau\in[s,t]$. By positivity, $V^I_p\ge V^{[s,t]}$ and $H^I_p\ge H^{[s,t]}$, so $p\in E_2(I)$ with $d=d_*$ and $e=e_*$. The event "a completion of $(z,z')$ is assigned to $I$" is therefore contained in $\{z:S_{a,q}X_qz\in E_2(I)\}$. That is a deterministic area-preserving preimage, so its $\mu$-mass is at most $|E_2(I)|\le2917V(I)H(I)$.

This "deterministic time" device is the time-domain analogue of the stopping steps $k_m$ in Step 3 of Lemma 4.

**Sum over levels.** $\sum_{|I|=2^{-j}}\min(1,2917V(I)H(I))\le\min(2^j,\tfrac{2917}4\sum(2\sigma|I|)^2)=\min(2^j,2917\sigma^22^{-j})$. For $b_0=\sqrt{3000}\,\sigma\ge1$ and $J_0=\lfloor\log_2b_0\rfloor$, the head sum is $2^{J_0+1}-1<2b_0$ and the tail sum is $b_0^22^{-J_0}<2b_0$. For $b_0<1$ the sum is at most $2b_0^2$. Since $4\sqrt{3000}=219.09<220$, completions integrate to at most $220\sigma$. Portions per segment are at most completions plus one, and segments at most one plus hits. This gives (15).

### D7. Proposition 3: stretch, Jensen, BV, and §4

**Radii.** The radii of $Q_\varepsilon$ are $2^{-j}$ for $0\le j\le D-1$. The smallest is $2^{-\lfloor\log_2(1/\varepsilon)\rfloor}\in[\varepsilon,2\varepsilon)$, so the least dyadic $R\ge2r$ lies in the list and in $[2r,4r)$. The confined coordinate gives that the other one ends at most at $r+2R\cdot\int_{J_0}Z\le r+8r\int_{J_0}Z$. Since $d\le|\Delta x|+|\Delta y|$ and $r\ge\varepsilon$, the truncated ratio is at most $3+8\int_{J_0}Z$.

**Fubini.** For periodic $\nu$, $\int_0^1\nu([x-R,x+R])\,dx=2R\,\nu(\text{period})$, so $\int_{\mathbb T}Q_\varepsilon\nu=D\,\nu(\text{period})$. Portions of a pair are disjoint in time. With the first marginal at each fixed $\tau$ and area preservation of $X_\tau$, this gives $\int\sum_{J_0}\int_{J_0}Z\,d\mu\le D\sigma$.

**Jensen.** $\log^+$ of the total ratio is at most the sum of $\log^+$ over the factors. Jensen on the portion-counting measure, of mass $n$, gives $n\log(4+8D\sigma/n)$. The derivative of $x\log(4+b/x)$ is $\log(4+y)-y/(4+y)$ with $y=b/x$, which exceeds $\log4-1>0$. With $N'=m+2\rho+220\sigma\in[220\sigma,m+220A]$ we have $8D\sigma/N'\le2D/55<D$. And $D\le1+L/\log2<1+2L$. This gives (12). The bound $400(1+A)(1+\log(1+L))$ also checks.

**BV profiles.** The sampled $g_n$ is a right-continuous step function. Its cyclic jump variation is at most $\operatorname{Var}g$, and $g_n(x_n)\to g(x)$ at continuity points. Each prefix of the original word preserves area. So for a.e. start, every tested transverse coordinate avoids the countable discontinuity set of the active profile, and every tested point avoids the null boundary of the active turn. Induction gives $\Phi_n\to\Phi$ a.e., hence $\mu$-a.e. on pairs. The integrand is continuous in the endpoints and at most $L$. With $\sigma_n\le\sigma$ and the right side of (12) increasing in $\sigma$, dominated convergence finishes. The choice of representative changes $\Phi$ only on a null set of starts, by the same area-preservation argument.

**§4.** The first marginal of $\mu$ is at most $\mathbf 1_{\Phi(K)}\,|B_\varepsilon|/(\pi\varepsilon^2)\le1$, and likewise the second. Mixing gives mass at least $\kappa|K|=\kappa/4$ with $E^c$. Switching to $F^c$ loses at most $\mu(z'\in F\setminus E)\le|F\setminus E|\le\kappa/8$, so $m\ge\kappa/8$. Turns and shears are bijections, so $\Phi^{-1}z\in K$ and $\Phi^{-1}z'\notin A_1$. The vertical circle distance between $[1/8,3/8]$ and $[1/2,1)$ is at least $1/8$. So every pair contributes at least $L-\log8$.

**Constants.** At $L=16$: $\log296=5.69\le8$ and $37\le64=16^{3/2}$. The derivatives are $2/(5+2L)<1/2$ and $2<\tfrac32L^{1/2}$. So $L-\log8-\log(5+2L)\ge L/2$ and $10+220\log(5+2L)\le10+330\log L\le400\log L$. Then $A\ge mL/(800\log L)\ge\kappa L/(6400\log L)$.

### D8. Comparison with Lemma 4 of `turns-and-shears.tex`

| | Lemma 4 (vertical shears only) | Proposition 3 (two directions) |
|---|---|---|
| Between hits | Horizontal coordinates are fixed, so one interval per hit, at most $1+\rho$ per point | Both coordinates move. Intervals are cut further into portions at completions (both $\lvert\Delta x\rvert,\lvert\Delta y\rvert$ reach $2r$) |
| Growth on an interval | $\log(1+4\omega^*)$, with $\omega^*$ a maximal function over dyadic arcs and their half-shifts ($<3L$ partitions) | $\log(3+8\int Z)$, with $Q_\varepsilon$ a sum of centred averages at $D\approx1.44L$ dyadic radii. Centred intervals remove the arc-covering step |
| Counting | Weak type via deterministic stopping steps $k_m$ and area preservation at $k_m$ | Completions counted by Lemma 2 at the deterministic dyadic midpoints. Same principle, new two-dimensional area estimate |
| Integration | Layer cake in $\lambda$ | Jensen on the portion measure |
| BV | Direct, with the null set $\mathcal N$ | Approximation by sampled step profiles and dominated convergence |
| Result | $(1+\rho)\big(1+\log(1+4(1+3L)\sigma/(1+\rho))\big)$, with $\sigma$ inside the log | $10\rho+(m+220A)\log(5+2L)$, with $\sigma$ also outside the log |

With only vertical shears, $H(I)=0$ so $E_2(I)=\varnothing$, there are no completions, and Proposition 3 reduces to a bound of the same form as Lemma 4. The two-direction bound has $\sigma$ outside the log, so unlike Theorem 1 of `turns-and-shears.tex` it does not give the trade-off "small $\rho$ forces exponentially large $\sigma$". The document does not claim that trade-off, and the $L/\log L$ conclusion does not need it.

---

## Computations

### C1. The scripts in `scripts/`

Under the default `python3` here (Anaconda 3.7.6), `check_pair_stretch.py` stops at `from math import isqrt` (ImportError), because `math.isqrt` needs Python 3.8 or later. Under `/usr/bin/python3` (3.9.6) all three scripts exit 0.

| Script | Time | Output | What it checks |
|---|---|---|---|
| `check_shear_bands.py` | 1.2 s | "Lemma 1: exact area 1 in four orientations, comparison branches [26, 26] / Lemma 2 charts: 8 exact polygon decompositions, 2588 margin checks / … one coupled four-cut word solved over the rationals / Lemma 2 plane: 364 words, … max area/(VH) {1: 4, 2: 16} / Lemma 2 periodic: all 1024 cells, full E_2 area 129/512" | **Lemma 1**: one explicit pair ($a=\mathrm{clip}(u)$, $b=\mathrm{clip}(v-\mathrm{slope}\cdot\mathrm{clip}(u))$, $k=1$) with exact witness polygon of area 1 against both bounds; witness tests in four orientations; both proof alternatives exercised 26 times. **Lemma 2**: for one crossing in all 8 sign/order cases, exact polygon integration of $T,S,J$, image area $=$ vol$\,\times\lvert\det\rvert$, covering of 121 targets, and decisions and margins (10) at 2588 good points; one coupled 4-cut fixed point solved exactly; exact $\lvert E_c\rvert$ for all words of length $\le4$ over 4 letters plus 24 random length-7 words (364 in total), with length-2 words equal to $4c^2VH$; one periodic word, checking truncation agreement, band lists, and $\lvert E_2\rvert/(VH)=16.1$ |
| `check_pair_stretch.py` | 0.3 s | "0 hits, 1 completions, 2 portions …; 2 hits, 2 completions, 5 portions … (twice) / Turn estimate … / BV sampling …" | **Prop. 3** on three exact continuous-time examples. The coupling is a small common-translation square of mass $(1/2048)^2$. One completion has its dyadic midpoint at a missed turn; two completions fall between hit turns; one example winds. Checks: stopping rule, ratio $\le4+8\int Z$, confinement, distinct cells with $s<q<t$, reference label agreeing at $s$ and $t$, local and cell bands, cell mass $\le\min(1,2917V(I)H(I))$, the Fubini identity for $Q_\varepsilon$, integrated $Z\le D\sigma$, portion count and Jensen. Also the turn estimate on cell centres and BV sampling at moving inputs |
| `check_sweep.py` | 0.5 s | "B=8,J=1 … cost 59/2; B=12,J=1 … cost 116/3; B=8,J=2: 262144 cells, W^(-1)(A_1)=A_h, cost 709/16 / inverse coupling: exact grid mass 409/3172 at kappa=1/4 / Theorem at epsilon=2^-32 …" | The sweeping word of `sweeping-parallel-bands.tex` §3 as exact cell permutations, with each exchange realized by four half turns per row. Checks $W^{-1}(A_1)=A_h$, the factorization through $F_{\ell_J}\circ\dots\circ F_{\ell_1}\circ V$ with column shifts in $h\mathbb Z$, and cost $<2B+15J+3$. A discrete disk-kernel analogue of the §4 coupling has mass $\ge1/32=\kappa/8$. The last check (`fine_scale`) is vacuous as a test of (1): the word costs $2+2^{36}+2^{-37}\approx6.9\times10^{10}$, while the right side of (1) is about $2.8\times10^{-4}$. It only verifies the chord arithmetic that makes the image $\tfrac14$-mixed |

No script can test the Theorem's lower bound itself: every concrete word satisfies it trivially. The scripts test the lemmas, which is the right target.

### C2. Lemma 2 by my own exact counter

I used integer data and doubled coordinates. For integer cuts, shifts and $c$, the witness test is constant on open unit squares, since witnesses enlarge to $e=cV(d)$, $d=cH(e)$. A witness exists iff some integer $1\le d\le cH$ has $d\le cH(cV(d))$. On 48 random words, each with $c=1$ and $c=2$ (96 cases), my counter agrees with the authors' `trace`/`has_witness` with no mismatches. It is written independently, vectorized over start cells.

- 600 random words (2–12 letters, shifts up to $\pm3$, cut spreads 0–6) plus 30 structured words: alternations $(V^+H^+)^m$, four-sign spirals, blocks, spread cuts. Then hill-climbing on $\lvert E_2\rvert/(VH)$: 12 starts of 150 steps, then three runs of 30 starts of 400 steps, with words up to 20 letters. In total about 38,000 exact words. **No violation of (5).**
- Largest ratios found: $\lvert E_1\rvert/(VH)=4.5$ (bound 901) and $\lvert E_2\rvert/(VH)=56/3\approx18.67$ (bound 2917). The $c=2$ maximum comes from the word $(H,0,-1),(V,-5,-1),(H,5,-1),(V,-1,-1),(V,3,+1)$.

```python
import numpy as np
def witness_area(word, c):          # word: [(axis, cut, shift)], axis 0 = vertical shear
    V = sum(abs(s) for a,_,s in word if a == 0); H = sum(abs(s) for a,_,s in word if a == 1)
    if V*H == 0: return 0
    vc = [p for a,p,_ in word if a == 0]; hc = [p for a,p,_ in word if a == 1]
    xs = np.arange(min(vc)-(c+1)*H-2, max(vc)+(c+1)*H+2); ys = np.arange(min(hc)-(c+1)*V-2, max(hc)+(c+1)*V+2)
    X, Y = np.meshgrid(2*xs+1, 2*ys+1, indexing='ij'); X = X.ravel(); Y = Y.ravel()
    dV, wV, dH, wH = [], [], [], []
    for a, p, s in word:
        if a == 0: off = X-2*p; dV.append(abs(off)); wV.append(abs(s)); Y = Y + 2*s*(off >= 0)
        else:      off = Y-2*p; dH.append(abs(off)); wH.append(abs(s)); X = X + 2*s*(off >= 0)
    dV, dH, wV, wH = np.stack(dV,1), np.stack(dH,1), np.array(wV), np.array(wH)
    found = np.zeros(len(X), bool)
    for d in range(1, c*H+1):
        e = c*((dV <= 2*d) @ wV)
        found |= (e > 0) & (d <= c*((dH <= 2*e[:,None]) @ wH))
    return int(found.sum())         # = |E_c| (unit cells)
```

### C3. Proposition 3 by my own simulator (both shear directions between turns)

**Design.** All cuts, shifts and turn rectangles lie on the grid $\frac1F\mathbb Z^2$. Every open grid cell then moves rigidly between slot boundaries, never straddles a cut or a rectangle edge, and is mapped onto a grid cell by every turn. Take $\mu=$ the average over a few offsets $\delta$ of the pairs $(z,z+\delta)$, $z$ uniform. Its marginals equal area and $m=1$. Every quantity of the stopping rule (hits, $r$, completion times, cells) is constant on grid cells, so all $\mu$-masses computed at cell centres are exact.

Distances involve square roots, so the arithmetic uses 50-digit decimals and the checks use tolerance $10^{-30}$. The slot lengths, linear interpolation, instantaneous turns at slot midpoints, the shortest-lift restart rule and the finest-dyadic-cell assignment follow the proof literally.

**Checks.** For every portion: one coordinate confined to $[-2r,2r]$; end/start ratio $\le3+8\int_{J_0}Z$ ($\le4$ if $r\ge1/4$); portions $\le1+$hits$+$completions. For every completion: $\min(d_*,e_*)=2r$; new $d_\varepsilon\ge2r$; $e_*\le r+V^{[s,t]}(d_*)$ and $d_*\le r+H^{[s,t]}(e_*)$, each at most twice the band; $s<q<t$; the reference label $p=S_{a,q}X_qz$ reproduces the first endpoint at $s$ and $t$; and $e_*\le2V^I_p(d_*)$, $d_*\le2H^I_p(e_*)$, i.e. $p\in E_2(I)$. Globally: cell mass $\le\min(1,2917V(I)H(I))$; hits $\le2\rho$; completions $\le220\sigma$; $n\le1+2\rho+220\sigma$; turn logs $\le10\rho$; $\mathrm{LHS}(12)\le$ turn logs $+\sum\log(4+8\int Z)\le\mathrm{RHS}(12)$.

**Words.** Eleven words in total:
- $F=32$, $\varepsilon=1/512$, 4 offsets: a baker-type alternation $VHV\,[\text{quarter turn}]\,HVH$; 12 small alternating shears around a rectangle half turn; six random words of 8–13 letters (75% shears of either direction, the rest squares or rectangles with quarter or half turns).
- $F=64$, $\varepsilon=1/2048$, 3 offsets: a 22-letter alternation with two quarter turns, and two random 16-letter words.

**Results.** All checks pass on all 11 words (69,632 pair cells: $8\cdot4096+3\cdot12288$).

| Measure | Observed | Proved |
|---|---|---|
| Integrated completions / $\sigma$ | 0.015–0.050 | 220 |
| Completions per pair | up to 3 | — |
| Cell mass / $(V(I)H(I))$ | at most 0.15 | 2917 |
| LHS of (12) | 0.31–0.67 | right side 1009–2130 |

My words did not produce a completion whose dyadic midpoint is a turn time. The authors' first example in `check_pair_stretch.py` covers that case.

### C4. Lemma 1 on generic monotone functions (numerical)

I set $a=\sum s_iR(u-F_i(v))$ and $b=\sum t_jR(v-G_j(u))$, with random piecewise-linear $F_i$ nonincreasing and $G_j$ nondecreasing. No crossing equations are imposed, so $T=\sum s_i\Delta F_i$, $S=\sum t_j\Delta G_j$ and $J=\sum s_i\sum t_j$. For each base point on a $260^2$ grid, the witness test uses the maximal admissible $h=k\cdot(\text{increment of }a)$ over 300 lengths $\ell$. This slightly underestimates the area.

Over 24 random pairs ($k\in\{1/4,1/2,1,2\}$, $\eta\in\{0.05,0.3\}$) and all four orientations, the largest area/bound was **0.152**. No violation.

(My scripts are in this session's scratchpad, which may be cleared and is not part of this directory: `/private/tmp/claude-501/-Users-ahmedbou-rabee-bressan-hsss-review/8312d0ae-4485-4dec-87a3-45360e8c6f30/scratchpad/ref/lemma2_plane.py`, `/private/tmp/claude-501/-Users-ahmedbou-rabee-bressan-hsss-review/8312d0ae-4485-4dec-87a3-45360e8c6f30/scratchpad/ref/lemma2_climb.py`, `/private/tmp/claude-501/-Users-ahmedbou-rabee-bressan-hsss-review/8312d0ae-4485-4dec-87a3-45360e8c6f30/scratchpad/ref/prop3_sim.py`, `/private/tmp/claude-501/-Users-ahmedbou-rabee-bressan-hsss-review/8312d0ae-4485-4dec-87a3-45360e8c6f30/scratchpad/ref/prop3_fine.py`, `/private/tmp/claude-501/-Users-ahmedbou-rabee-bressan-hsss-review/8312d0ae-4485-4dec-87a3-45360e8c6f30/scratchpad/ref/lemma1_num.py`.)

---

## Cited results

- **Grafakos and Montgomery-Smith**, *Best constants for uncentered maximal functions* (preprint at the given URL; I read the PDF). $M_L,M_R$ are the left and right one-sided maximal functions and $M_1$ the uncentred one over closed intervals containing $x$. Lemma 1: for $0\le f\in L^1(\mathbb R)$, $\lambda|C_\lambda|=\int_{C_\lambda}f$ and $\lambda|D_\lambda|=\int_{D_\lambda}f$, with $C_\lambda=\{M_Lf>\lambda\}$ and $D_\lambda=\{M_Rf>\lambda\}$. Lemma 2: $\lambda(|A_\lambda|+|B_\lambda|)\le\int_{A_\lambda}f+\int_{B_\lambda}f$, with $A_\lambda=\{M_1f>\lambda\}$ and $B_\lambda=\{f>\lambda\}$; its proof uses (4), $\sup(M_L,M_R)=M_1$. These give everything used, after the one line in L2.
- **Brouwer**, *Über Abbildung von Mannigfaltigkeiten*, Math. Ann. 71 (1911), 97–115. The linked PDF (`brouwer2.pdf`, 19 scanned pages) is this paper. §3 begins on p. 112. On p. 115: "Satz 4: *Eine eindeutige und stetige Transformation eines n-dimensionalen Elementes in sich besitzt sicher einen Fixpunkt.*" On p. 97 an $n$-dimensional element is defined as the one-to-one continuous image of a simplex, and a compact box is one. Both uses (the fixed point (7) and surjectivity of $P$) are covered.
- **Evans–Gariepy**, revised ed., §3.3, Thms 3.8 (area formula) and 3.9 (change of variables). Both are cited, as recommended in `PROOF-referee.md` F1. The numbering was confirmed there. I did not recheck it.
- **Ambrosio–Fusco–Pallara**, Thms 3.27–3.28. A paper citing AFP confirms that Theorem 3.27 is $eV(u,\Omega)=|Du|(\Omega)$ in one variable. Theorem 3.28 is, to my knowledge, the good-representatives theorem (right-continuous representative with pointwise variation equal to $|Du|$), which is what is used. I could not verify that these theorems lie in "§3.2".
- **Folland**, *Real Analysis*, 2nd ed., §3.5, Theorem 3.27(b): a BV function on $\mathbb R$ has countably many discontinuities. That is the standard numbering to my knowledge; I did not have the book to recheck.
- **Rudin**, *Real and Complex Analysis*, 3rd ed.: Theorem 8.8 is Fubini, 3.3 is Jensen, 1.34 is dominated convergence. These are standard numberings.
- **Internal.** `turns-and-shears.tex`: Theorem 1 (one-direction lower bound), Proposition 2 (cost $\le2B+15J+3$), and the chord estimate and choice of $n$ after it. `sweeping-parallel-bands.tex` §§2–3 (the word $W$, Lemma 3, (2)) and the proof of Corollary 2 (both inequalities for $n$). `PROOF.md` §§2–4 (graphs, $D_0$, surjectivity, (12)–(13)). All say what is used. `RATE-PROOF.md` was not supplied (L3).

---

## Editorial remarks (not errors)

- **Overlap with `PROOF.md`.** Lemma 1 is `PROOF.md` (12)–(13) with one-sided maximal functions, which turns $4k(T+2kI)+16kS_0$ into $2k(T+2kJ)+4kS$. The graph construction (7)–(11) is `PROOF.md` §§2–3 with $c_{ij}$ replaced by $C_{ij}$. Saying this explicitly, and citing those sections instead of re-deriving them, would shorten §2 and make the new content (the bands at radius $3d$, $3e$ and the constant $37+48k+16k^2$) stand out.
- **Notation.** Several letters are overloaded:
  - $p,q$ are a target point in (11), the cut positions $p_i,q_j$, the reference label $p$ and the dyadic midpoint $q$.
  - $S$ is an integral and the turn-free maps $S_{t,s}$.
  - $J$ is an integral, a portion $J_0$, and the parameter $J$ in the sharpness paragraph.
  - $D$ is the number of radii, as well as $D_0$ and $D_{ji}$.
  - $K$ is $2k$ and also the band $\mathbb T\times[1/8,3/8]$.

  Renaming would help readers.
- **Scripts.** State the Python ≥ 3.8 requirement (C1). Describe `fine_scale` as a check of the chord arithmetic only, since as a test of (1) it is vacuous.
- **Turn estimate.** Add the half-line "$t\le s/2\le(2-\sqrt2)s$, so $1+\sqrt2s/t\le2s/t$" (row 15).
- **Constants.** They are very generous (C2, C3). This is not an issue for the order $L/\log L$.

## What this means

With L1–L3 made, `PROOF-TURNS-SHEARS-2D.md` proves (1) for all finite words of turns and BV shears in both directions. The one-direction lower bound of `turns-and-shears.tex` therefore extends to two directions with the same order $L/\log L$. The sweeping construction shows that this order is attained, so it is optimal in this model for each fixed $\kappa$. The new ingredients are short and checkable:
- the two-direction area estimate $|E_2|\le2917\,VH$ for the joint band inequalities on a shear word, obtained by feeding the half-plane graph parametrization of `PROOF.md` into a one-sided version of its area lemma;
- the assignment of pair-dependent completed intervals to the midpoints of deterministic dyadic time cells, which turns that area estimate into the count of $220\sigma$ completions;
- Jensen over portions, with a centred multiscale average $Q_\varepsilon$ of $D=O(L)$ terms.

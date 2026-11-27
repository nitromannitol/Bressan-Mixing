# Referee report on `PROOF.md` (Astra): proof of Conjecture (CORE)

Independent referee report, 2026-11-27. Scope: I checked every step of `PROOF.md` §§1–5 line by line, ran the four scripts in `scripts/`, brute-forced inequality (1) with my own code, and checked the three cited results.

**Overall verdict: correct.** I found no false step and no gap. Five places need a sentence of justification or a sharper citation (fixes F1–F5, marked "correct after local fix" below). None of these changes a constant. With them, `PROOF.md` proves:

1. $\#\mathrm{empty}_{\rm row}(P)\le 37L_VL_H$ (and the same for columns) for every finite word of half-plane unit shifts on $\mathbb Z^2$, with all four signs and any number of blocks and switches. Also $\|M^{\rm row}-1\|_1\le 75L_VL_H$.
2. The planar bounds (2): missing area $\le 37VH$, and area of queries with no ordered preimage $\le 2149VH<2200VH$.
3. On $\mathbb Z_N^2$, $\#\mathrm{empty}_{\rm row}+\#\mathrm{empty}_{\rm col}\le 296K_VK_H$. For smooth pure vertical/horizontal shear flows on $\mathbb T^2$, (15) holds with constant $74$ in the probability convention ($148$ in full variation), and (16) holds with constant $2200$ for rows and for columns.

Brute force found no word with $\#\mathrm{empty}_{\rm row}/(L_VL_H)>1$. The largest ratio found is exactly $1.000$.

---

## Verdict table

| # | Step in `PROOF.md` | Verdict | Local fix or comment |
|---|---|---|---|
| 1 | §1: equations (3)–(5); binary solutions ↔ orbits | Correct | — |
| 2 | §2: box for the tentative centers | Correct | — |
| 3 | §2: uniqueness of each crossing | Correct | — |
| 4 | §2: continuity of the center map; Brouwer gives (6) | Correct | The center map is in fact Lipschitz (see D2) |
| 5 | (7): $T=\sum s_ic_{ij}\le2VH$, $S_0=\sum t_jd_{ji}\le2VH$ | Correct | — |
| 6 | (7): $I=VH$ by change of variables | Correct after local fix | The integral identity is the change-of-variables formula, Evans–Gariepy Thm 3.9, not the set version Thm 3.8 (F1) |
| 7 | §3: $D_0$, $\lvert D_0\rvert\le 8(T+S_0)\le32VH$; the maximal inequality | Correct after local fix | Add the line $\mathcal M=\max(\mathcal M^+,\mathcal M^-)$ (F2) |
| 8 | (8): strip area $\to0$ as $\eta\to0$ | Correct | — |
| 9 | (9) and its $G_j$ analogue | Correct | — |
| 10 | (10): margins; the factor 2 from $c_{ij}\le2t_j$; uncentered maximal function; all decisions at once | Correct | — |
| 11 | Surjectivity of $D$; bounded preimage box | Correct | — |
| 12 | (11): $\det D'$ bound; every missed query lies in $D(\text{exceptional set})$ | Correct after local fix | Not all terms of $\det D'$ are nonnegative; the bound needs $\lvert\det D'\rvert\le 1+(-B_u)+A_v+(A_uB_v-A_vB_u)$, stated explicitly (F3) |
| 13 | Integer cuts and unit shifts give (1); $\|M^{\rm row}-1\|_1\le75L_VL_H$ | Correct | — |
| 14 | §4: area estimate (12)–(13), change of variables, the two cases | Correct after local fix | Add a sentence on measurability of the set in (12) (F4) |
| 15 | §4: reduction of the four orientations to one | Correct | Checked all three nontrivial reflections (D9) |
| 16 | §4: comparing two orbits; $d,e>0$; fronts within $2d$, $2e$; (12) with $k=6$ | Correct | — |
| 17 | §4: total $(4\cdot528+32+5)VH=2149VH<2200VH$ | Correct | — |
| 18 | §5: truncation, cost bound, identical tests in $[0,n)^2$, $n\to\infty$ | Correct | — |
| 19 | §5: $\mathbb Z_N^2$ bound $296K_VK_H$ | Correct | — |
| 20 | §5: step-word image measure has integer density; TV equals missing area | Correct | — |
| 21 | §5: running maximum, skipped levels, (14) | Correct | — |
| 22 | §5: step-word approximation with $V_{\rm per}\le A_V$, $H_{\rm per}\le A_H$; uniform convergence of lifts | Correct | — |
| 23 | §5: weak convergence and lower semicontinuity of TV give (15) | Correct | — |
| 24 | §5: sup is a uniform contraction; lower semicontinuity of variation; Fatou; record identification; (16) | Correct after local fix | Add measurability in $r$ for Fatou (F5) |
| 25 | Brouwer 1911, Satz 4 | Says what is used; DOI correct | Checked on the scanned paper, p. 115 |
| 26 | F. Riesz 1932 | Says what is used, through the rising sun lemma | Bibliographic data confirmed; I could not read the paper itself (F2) |
| 27 | Evans–Gariepy, rev. ed., §3.3, Thm 3.8 | Area formula; gives $\lvert D(E)\rvert\le\int_E\lvert\det D'\rvert$ | Add Thm 3.9 for $I$ (F1) |
| 28 | Scripts in `scripts/` | All four pass | Section 4 is barely exercised by them (see C1) |
| 29 | Brute force on (1) | No violation; largest ratio $1.000$ | Hard examples all $\le0.556$ (see C2) |

---

## Details

Notation is as in `PROOF.md`. The ramp is $S$; its derivative is $S'=\frac1{2\eta}\mathbf 1_{(-\eta,\eta)}$, so $\int S'=1$.

### D1. Section 1: equations (3)–(5)

Horizontal coordinates change only at horizontal steps. So the first coordinate tested at vertical time $i$ is $q-\sum_{j>i}\epsilon_jt_jB_j$. Likewise the second coordinate tested at horizontal time $j$ is $r+\sum_{i<j}\delta_is_iA_i$. This gives (3).

Conversely, take a binary solution and start at $(q-\sum_j\epsilon_jt_jB_j,\,r)$. By induction over time, each tested coordinate equals the right-hand side of (3), so each actual decision equals the prescribed bit, and the orbit ends at first coordinate $q$.

Substituting (4) gives
$x_i=u+\sum_{j<i}t_jB_j+\sum_{j>i}(1-\epsilon_j)t_jB_j$, which is $c_{ij}=t_j(1-\epsilon_j\mathbf 1_{i<j})$. Similarly $d_{ji}=s_i(1-\delta_i\mathbf 1_{i<j})$. Hence $c_{ij}\in\{0,t_j,2t_j\}$ and $d_{ji}\in\{0,s_i,2s_i\}$.

The orbit determines its decisions, so distinct solutions give distinct preimages. `check_transfer.py` confirms the bijection between solutions and preimages by exhaustive enumeration on 4681 words. **Correct.**

### D2. Section 2: the graphs $F_i,G_j$ and Brouwer

- **Box.** For any centers, $F_i(v)\in[a_i-\sum_jc_{ij},\,a_i]$ and $G_j(u)\in[b_j,\,b_j+\sum_id_{ji}]$. So $U_{ij}=F_i(W_{ij})$ and $W_{ij}=G_j(U_{ij})$ lie in the box.
- **Unique crossings.** Put $h(v)=v-G_j(F_i(v))$. Here $G_j\circ F_i$ is nonincreasing, so $h(v)-h(v')\ge v-v'$ for $v>v'$. It follows that $h$ is a continuous bijection of $\mathbb R$ with a unique zero.
- **Continuity.** If the centers converge, $F_i$ and $G_j$ converge uniformly, because $S$ is $(2\eta)^{-1}$-Lipschitz. The $G_j$ are uniformly Lipschitz, so $G_j\circ F_i$ converges uniformly too. Since $h$ has slope at least 1, its zero moves by at most $\|h-\tilde h\|_\infty$. So the center map is Lipschitz, which is stronger than the subsequence argument in the text.
- **Brouwer.** The box is a product of compact intervals; degenerate factors are dropped. It is therefore a topological simplex, an "n-dimensionales Element" in Brouwer's sense, so Satz 4 applies.

**Correct.**

### D3. The integrals (7)

- **$T$.** $\int A_v=\sum_is_i\iint S'(u-F_i(v))(-F_i'(v))\,du\,dv=\sum_is_i\,(F_i(-\infty)-F_i(+\infty))=\sum_{ij}s_ic_{ij}\le2VH$.
- **$S_0$.** Symmetrically, $S_0=\sum_{ij}t_jd_{ji}\le 2VH$.
- **$I$.** For one pair $(i,j)$, write $\alpha=u-F_i(v)$ and $\beta=v-G_j(u)$. Then
  $(A_i)_u(B_j)_v-(A_i)_v(B_j)_u=S'(\alpha)S'(\beta)\,(1-F_i'G_j')$,
  and $1-F_i'G_j'=J\Phi_{ij}\ge1$ for $\Phi_{ij}(u,v)=(\alpha,\beta)$.
- **$\Phi_{ij}$ is a bijection.** Given $(\alpha,\beta)$, solve $v-G_j(\alpha+F_i(v))=\beta$. This is the same strictly increasing equation as for a crossing.
- So $\int S'(\alpha)S'(\beta)J\Phi_{ij}=\int S'\otimes S'=1$, and $I=\sum_{ij}s_it_j=VH$. Every pair counts, whatever its time order.

**F1 (local fix).** The identity $\int g\circ\Phi\,J\Phi=\int g$ for injective Lipschitz $\Phi$ is the change-of-variables formula. In the revised edition of Evans–Gariepy that is Theorem 3.9. Theorem 3.8 is the area formula for sets; it is what gives $|D(E)|\le\int_E|\det D'|$ in (11). Either cite Theorem 3.9 here, or say that the function version follows from Theorem 3.8 by simple-function approximation.

**Sanity example.** Take the word $V^+_0$ then $H^+_0$. There $c=d=0$, so $T=S_0=0$ and $D_0=\varnothing$. The row map is $f_r(p)=p+\mathbf 1[p\ge0]$ for $r\in[-1,0)$, so the missed set is $[0,1)\times[-1,0)$, of area $1=L_VL_H$. In the construction, the $D$-preimages of these queries lie in the $\eta$-square around $(0,0)$. There $\det D'=1+S'(u)S'(v)=1+(2\eta)^{-2}$, so the image has area $4\eta^2+1$. The $I$-term pays exactly for these corner misses, and the bound $|E|+T+S_0+I$ is attained in the limit.

### D4. Section 3: $D_0$, the strips, (9), and the margins (10)

**The maximal inequality.** Average over $[x-a,x+b]$ is a convex combination of the averages over $[x-a,x]$ and $[x,x+b]$. So the uncentered maximal function satisfies $\mathcal Mg=\max(\mathcal M^+g,\mathcal M^-g)$. The one-sided bound $|\{\mathcal M^\pm g>\lambda\}|\le\|g\|_1/\lambda$ follows from Riesz's rising sun lemma. Together these give the constant 2. The non-strict level follows by taking thresholds increasing to $\lambda$.

**F2.** The text says "in its two one-sided forms" but omits the line $\mathcal M=\max(\mathcal M^+,\mathcal M^-)$; add it. Measurability of $D_0$ is fine: $\int_a^b(-B_u)(s,v)\,ds=B(a,v)-B(b,v)$ is continuous in $(a,b,v)$, so $\mathcal M_u(-B_u)$ is jointly lower semicontinuous. Hence $|D_0|\le 8S_0+8T\le32VH$.

**Strips (8).** There are finitely many, each of section width $2\eta$, so their area in a fixed box tends to 0.

**Identity (9).** Since $|v-G_j(F_i(v))|\ge|v-W_{ij}|$ with the same sign (D2), off the strips $|v-W_{ij}|\le\eta$ both ramps take the same value in $\{0,1\}$. Then (9) follows from (6). The $G_j$ version is identical, using the strips $|u-U_{ij}|\le\eta$.

**Margins (10).** Off $D_0$ and the strips,
$$x_i-a_i=(u-F_i(v))+\sum_jc_{ij}\big[B_j(u,v)-B_j(F_i(v),v)\big].$$
Each $B_j$ is nonincreasing in $u$ and each $c_{ij}\ge0$. So the bracketed terms all have the sign opposite to $u-F_i(v)$. Using $c_{ij}\le 2t_j$, their sum has absolute value at most
$$2\,|B(F_i(v),v)-B(u,v)|=2\Big|\int_{F_i(v)}^u(-B_u)\Big|<\tfrac12|u-F_i(v)|,$$
since the segment contains $u$ and $\mathcal M_u(-B_u)(u,v)<1/4$. Therefore $x_i-a_i$ has the sign of $u-F_i(v)$ and $|x_i-a_i|>\frac12|u-F_i(v)|>\eta/2$. There is no tie, and $A_i(u,v)=\mathbf 1[x_i\ge a_i]$.

The $y_j$ case is the same, with $A_i$ nondecreasing in $v$ and $d_{ji}\le2s_i$. The condition "not in $D_0$" does not depend on $i$ or $j$, so all decisions are consistent at once. The binary $(A_i(u,v),B_j(u,v))$ then solve (5), hence (3), at $(q,r)=D(u,v)$. **Correct.**

### D5. Surjectivity and the area bound (11)

$\Psi(u,v)=(q-B,\,r+A)$ is continuous and maps $\mathbb R^2$ into $[q-H,q]\times[r,r+V]$, because $0\le B\le H$ and $0\le A\le V$. Brouwer gives a fixed point, which is a $D$-preimage of $(q,r)$. Every $D$-preimage lies in that rectangle, so preimages of a bounded target box $Q$ lie in a fixed box $P(Q)$ that does not depend on $\eta$.

$D'=\begin{pmatrix}1+B_u&B_v\\-A_u&1-A_v\end{pmatrix}$, so $\det D'=1+B_u-A_v+(A_uB_v-A_vB_u)$. Here $B_u\le0$ and $-A_v\le0$, so $\det D'$ can be negative. What holds is
$$|\det D'|\le 1+(-B_u)+A_v+(A_uB_v-A_vB_u),$$
a sum of four nonnegative terms; the bracket is nonnegative because $A_uB_v\ge0$ and $-A_vB_u\ge0$.

**F3.** `PROOF.md` writes (11) without this line; add it. The brief's phrase "all four terms of $\det D'$ nonnegative" is right only in this sense. With it, $|D(E)|\le|E|+S_0+T+I\le|E|+5VH$ by Evans–Gariepy Thm 3.8 (multiplicity $\ge1$ on $D(E)$). `check_area.py` verifies the nonnegativity of $A_u,A_v,-B_u,B_v$ and of the bracket exactly on 441 polygons.

A missed query in $Q$ has a $D$-preimage in $P(Q)$. That preimage is not a good point, or the query would be hit. So the missed set is contained in $D(E\cap P(Q))$, and
$$|\mathrm{missed}\cap Q|\le 32VH+|\mathrm{strips}\cap P(Q)|+5VH.$$
The missed set does not depend on $\eta$, so letting $\eta\to0$ and exhausting the plane gives $37VH$. **Correct.**

### D6. Integer cuts and unit shifts

With integer cuts, $\mathbf 1[x\ge a]=\mathbf 1[\lfloor x\rfloor\ge a]$. So $f_r(p)=X_1(\lfloor p\rfloor,\lfloor r\rfloor)+\{p\}$, and the planar missed set is the union of the unit squares of the lattice empties. This gives (1) with $C=37$.

For the $L^1$ bound, $\|M-1\|_1=2\#\mathrm{empty}-(C_{\rm row}-X_{\rm row})$ by Theorem 19.2(1). Since $C_{\rm row}+X_{\rm row}=\#\{V\text{ before }H\}\le L_VL_H$, we get $\|M-1\|_1\le74+1=75$ times $L_VL_H$. `check_transfer.py` confirms the conservation identity on all 4681 words of length $\le4$ in its alphabet. **Correct.**

### D7. Section 4: the area estimate (12)–(13)

Put $K=2k$ and $w=u-KB(u,v)$; this has $u$-derivative $1-KB_u\ge1$ and is onto. Its inverse $U(w,\cdot)$ satisfies $U_s=KB_v/(1-KB_u)\ge0$. Then $L_w'=A_uU_s+A_v\ge0$, and
$$\iint L_w'\,dw\,ds=\iint\big(KA_uB_v+A_v(1-KB_u)\big)\,du\,dv=T+KI.$$

**Case 1: $U(w,v+2h)\ge u+l$.** Then $L_w(v+2h)-L_w(v)\ge A(u+l,v)-A(u,v)\ge h/k$. So the forward average of $L_w'$ over $[v,v+2h]$ is at least $1/(2k)$, and these points have area at most $4k(T+KI)$ in $(w,v)$. The Jacobian of $(u,v)\mapsto(w,v)$ is at least 1, so the area in $(u,v)$ is no larger. Using the one-sided maximal function would halve this, which does not matter.

**Case 2: otherwise.** By monotonicity, $U(w,s)<u+l$ for all $s\le v+2h$. On $[v+h,v+2h]$:
- $B(U(w,s),s)-B(u,v)=(U(w,s)-u)/K<l/K$;
- $B(u,s)-B(u,v)\ge l/k$;
- hence $B(u,s)-B(u+l,s)\ge B(u,s)-B(U(w,s),s)>l/k-l/(2k)=l/(2k)$.

So $(u,s)\in Y=\{\mathcal M_u(-B_u)\ge1/(2k)\}$ for $s\in[v+h,v+2h]$, and $\mathcal M_v\mathbf 1_Y(u,v)\ge1/2$. That set has area at most $4|Y|\le 4\cdot4kS_0$.

The arithmetic for (13) and for $k=6$ checks: $24(2+12)VH+96\cdot2VH=528VH$. `check_area.py` exercises both cases exactly: 2191 Case-1 and 260 Case-2 instances in four orientations on three words.

**F4.** The set "∃ $l,h>0$ with (12)" is the projection of a relatively closed subset of $\mathbb R^2\times(0,\infty)^2$, hence $\sigma$-compact. In any case it lies inside the union of the two measurable superlevel sets above, and that union is all the argument uses; say so.

### D8. Section 4: comparing two orbits and the constant $k=6$

Take a good point $(u,v)$ (off $D_0$ and the strips) with $\eta<\min(s_i,t_j)$, and a witness $p'$ in the same row with reversed order.

- **Horizontal difference.** It starts strictly on one side of 0 and ends weakly on the other. It changes only at differing horizontal decisions, so its total variation is at most $d$, and hence $|\Delta x|\le d$ at all times.
- **Vertical difference.** It starts at 0 with total variation at most $e$.
- **$d,e>0$.** If $d=0$ the horizontal difference is constant and nonzero, which is impossible. If $e=0$ the $y$-histories coincide, so the horizontal decisions coincide, giving $d=0$.
- **Differing decisions.** At a differing vertical step the cut lies between the two tested coordinates, so $|x_i-a_i|\le d$. By (10), $|u-F_i(v)|\le2d$. Likewise $|v-G_j(u)|\le2e$ at a differing horizontal step.
- **Increments.** Since $d>\eta$, each differing $i$ has $A_i(u+3d,v)=1$ and $A_i(u-3d,v)=0$; other $i$ contribute $\ge0$. So $A(u+3d,v)-A(u-3d,v)\ge e$, and symmetrically for $B$.
- **Halves.** One of the two halves carries at least $e/2$, and one at least $d/2$. With $l=3d$ and $h=3e$: $h=3e\le6\cdot e/2$ and $l=3d\le 6\cdot d/2$. So (12) holds in one of the four orientations with $k=6$.

An ordered preimage, when it exists, is unique. So a query with no ordered preimage has all its $D$-preimages in $E'=D_0\cup(\text{strips})\cup Z_1\cup\dots\cup Z_4$, and the area is at most $(4\cdot528+32+5)VH=2149VH$.

I tested this orbit-comparison lemma directly by brute force on 3326 reversed pairs in random lattice words with up to 15 steps: $d,e>0$, $|\Delta x|\le d$, $|\Delta y|\le e$, and every differing decision within $d$ or $e$ of its cut. No failures. **Correct.**

### D9. The four orientations

I checked all three nontrivial reflections.

- **Reflect $u$** ($\tilde u=-u$, $\tilde A=-A(-\tilde u,v)$, $\tilde B=B(-\tilde u,v)$). The primary derivatives stay nonnegative and both cross derivatives change sign. Interchanging the axes and the functions ($u'=v$, $v'=\tilde u$, $A'=\tilde B$, $B'=\tilde A$) restores $A'_{u'},A'_{v'},B'_{v'}\ge0\ge B'_{u'}$. Condition (12) maps to (12) with $l,h$ swapped. $T'=S_0$, $S_0'=T$, $I'=I$, and the Jacobian is 1.
- **Reflect $v$.** Symmetric to the previous case.
- **Reflect both** ($\tilde A=-A(-\cdot,-\cdot)$, $\tilde B=-B(-\cdot,-\cdot)$). All derivative signs are kept and $T,S_0,I$ are unchanged.

The bound $4k(S_0+2kI)+16kT$ equals the same $528VH$. `check_area.py` (class `ReflectedSlices`) checks the orientations. **Correct.**

### D10. Section 5: from the plane to the torus

- **Truncation.** For a 1-periodic step profile truncated to $[-m,n+m)$, the interior jumps contribute at most $(n+2m)$ per-period variations. The two boundary jumps contribute at most $2\sup|g|$. A truncated shear is the composition of half-plane shifts at its jumps, since the transverse coordinate is fixed.
- **Same tests in $[0,n)^2$.** For queries in $[0,n)^2$, every preimage and every order witness lies within $D_x$ of $q$. Every orbit stays in $x\in[-2D_x,n+2D_x]$ and $y\in[-D_y,n+D_y]$, inside $[-m,n+m)$ because $m>3(1+D_x+D_y)$. So the truncated and periodic words agree on these orbits, and the tests coincide.
- **$n\to\infty$.** The bad sets of the periodic lift are $\mathbb Z^2$-periodic, because $f_r(p+1)=f_r(p)+1$ and $f_{r+1}=f_r$. Dividing by $n^2$ gives $37V_{\rm per}H_{\rm per}$ and $2200V_{\rm per}H_{\rm per}$ per unit square.
- **$\mathbb Z_N^2$.** An interval shift rescaled by $1/N$ has profile variation $2/N$. Cells have area $1/N^2$. So each direction is at most $37\cdot4K_VK_H$, and the two together $296K_VK_H$.
- **TV of step words.** The image density is the number of covering translated rectangles, an integer with mean 1. So the negative part of $\nu-\mathrm{Leb}$ is the missing area, which equals the TV in the probability convention.
- **(14).** $M_r$ is piecewise $\max(\text{const},\,p+\text{const})$, so $D_p(M_r-p)$ is (slope $-1$)$\,dp$ plus positive jumps, with zero mass per period. The levels skipped by a jump have no ordered preimage. Points before the jump are at most the lower end; at the jump a value at least the upper end is attained, so any preimage at or after the jump has a witness. Skipped intervals are disjoint mod 1 within one period. Integrating over $r$ gives (14). `check_transfer.py` checks this on 80 periodic words: every skipped level is unordered.
- **Approximating a smooth flow.** Split time into slabs of length $s\le\tau$, with one vertical then one horizontal shear by the time-integrated profiles. By the triangle inequality $V_{\rm per}\le A_V$ and $H_{\rm per}\le A_H$. The local error is $O(s^2)$ for both the true flow and the split map against $z+\int b(t,z)\,dt$; for the split map it is $|G_H(y+G_V(x))-G_H(y)|\le s\|\partial_yg_H\|_\infty\cdot s\|g_V\|_\infty$. Telescoping with the Lipschitz bounds of the true later maps gives $O(\tau)$. Grid sampling of each profile does not raise the variation and converges uniformly. Diagonalizing gives uniform convergence of lifts.
- **(15).** $\|\mu\|=\sup\{\int\varphi\,d\mu:\varphi\in C(\mathbb T^2),|\varphi|\le1\}$ is weakly lower semicontinuous, which gives (15).
- **(16).** $\sup_{\xi\le p}$ is a 1-Lipschitz map in the sup norm, so $M^n_r\to M_r$ uniformly. Variation on the circle is lower semicontinuous under pointwise convergence. Fatou then gives the bound for the smooth flow. For a $C^1$ degree-one lift, $\tfrac12\mathrm{Var}_{\mathbb T}(M_r-p)=\int(M_r'-1)_+=\int_{R\cap[0,1)}(f_r'-1)_+$.

The cited place in `notes/continuum-core-sections-23-26.md` exists: the paragraph opening §24.1, just before Theorem 24.1, states $\mathcal J_{\rm rec}(f)=\int_{R(f)\cap[0,1)}(f'-1)_+=\int_0^1(M_f'-1)_+=\frac12\int_0^1|M_f'-1|$ for $C^1$ degree-one lifts.

**F5.** For Fatou, note that $r\mapsto\mathrm{Var}_{\mathbb T}(M_r-p)$ is lower semicontinuous, hence measurable. For the smooth flow, $X^1$ is continuous, so $M_r$ depends continuously on $r$ uniformly in $p$. For step words it is piecewise constant in $r$.

All of Section 5 is **correct**. Section 5 contains no $\eta$; the limit $\eta\to0$ happens in §§3–4 and is uniform there.

### D11. Editorial remarks (not errors)

- Notation clashes: $S$ is the ramp and $S_0$ an integral; $D$ is the map, but $D_0$, $D_x$, $D_y$, $D_p$ are unrelated objects. Renaming would help readers.
- The closing paragraph "A preliminary approach" is not part of the proof. It is what `check_core.py`'s `check_restriction` and `check_tree` test. Delete it or label it as a remark.
- The constants are generous. For example, one-sided maximal functions halve Case 1 of (13). Brute force never exceeds ratio 1 (C2).

---

## Computations

### C1. The scripts in `scripts/` (Python 3.7.6 here; all exit 0)

| Script | Time | Output | What it checks |
|---|---|---|---|
| `check_core.py` | 4.7 s | "Integer lattice witness families passed. / Local word restriction passed … / Restriction-tree counts … Maximum depth 5 / Five periodic witness sizes passed." | Exact (empty, excess) for $P_2$ ((5,2); swapped (0,4)), the $P_R$ family ($R=2..7$: $(5(R-1),R)$), and the 3-block family. Torus `P2_mir(D)` counts $(11D,8D)$ for $D=1..5$. Also the "preliminary approach" (restriction of words, restriction tree), which is not used by the proof. |
| `check_graphs.py` | 9.3 s | "18 exact fixed points verified, tests off strips / with margins / reversed pairs [2673, 2511, 4]" | Solves (6) exactly over $\mathbb Q$ ($\eta=1/4$) for 18 words, including $P_2$ and a word with non-integer cuts and sizes. Verifies the crossings and the total masses of $F$, $G$. At sampled points off the strips: binary decisions, (9) and its analogue, the segment bound behind (10), "segment mass $<\frac14|u-F_i|$ ⇒ margins", true orbit at $D(u,v)$, and the increment inequalities of §4. Only 4 reversed pairs are exercised, so §4 coverage here is thin. |
| `check_area.py` | 14.6 s | "Exact integrals and signed coverage on 441 polygons across five words. / Two alternatives in (13), exact witnesses across 12 orientations: 2191 260" | Exact polygon integration. $T$, $S_0$, each pair integral equal to 1, $I=VH$. Nonnegativity of $A_u,A_v,-B_u,B_v$ and the bracket. $\det D'=1+B_u-A_v+\text{bracket}$. Image area $=$ area $\times\det$. Total volume error $\le T+S_0+I$. Covering degree 1 at 25 targets. Both cases of (13) in all orientations. |
| `check_transfer.py` | 2.4 s | "Mixed equations, conservation and lattice bounds: 4681 words. / 80 periodic words, total misses / unordered levels / record gaps: 757 1642 849 / … 8 continuous rows. / Time approximation passed, including 112 nonzero local splitting errors." | All words of length $\le4$ over $\{V,H\}\times\{0,2\}\times\{\pm1\}$: conservation identity, the 37 and 75 bounds, solutions of (3) ↔ preimages, fractional-part invariance. 80 periodic words: truncation agreement, cost bound, skipped ⇒ unordered, 37 and 2200 per period. Running-maximum variation identity on a continuous example. Time-splitting error $O(n^{-2})$ local and $O(n^{-1})$ global. |

On six further words with my own inputs, the exact construction of `check_graphs.Graphs` also passes all assertions. The words are $P_R$ with $R=3$, the `P2_mir` corner with $D=2$, the spiral with $r=2$, and three random 4-block four-sign words of length 12, with 700 points each. These samples also hit no reversed pair, so I tested the §4 orbit lemma separately (D8).

### C2. Brute force on inequality (1)

I wrote my own counter in C. It counts misses for $q\in[\min a-2L_H,\max a+2L_H]$, which is the full range: outside it each row map is a translation on the relevant half-line. It matches `check_core.counts` on 600 random words, and an independent naive large-box count on 150 words, with 0 mismatches.

**Known hard examples**, as $\#\mathrm{empty}_{\rm row}/(L_VL_H)$:

| Word | $L_V$ | $L_H$ | $\#\mathrm{empty}_{\rm row}$ | Ratio |
|---|---|---|---|---|
| $P_2$ | 3 | 3 | 5 | 0.556 |
| $P_2$, columns | 3 | 3 | 0 | 0 |
| $P_R$, $R=3,5,10,20,40$ | $2R-1$ | $2R-1$ | $5(R-1)$ | 0.400, 0.247, 0.125, 0.062, 0.031 |
| 3-block family, $(W,R)=(2,2),(4,4),(10,10)$ | | | | 0.267, 0.097, 0.030 |
| `P2_mir(D)` corner (stretched $P_2$), $D=1,2,4,8$ | 3 | $3D$ | $5D$ | 0.556 |
| Spirals $(V^-H^-V^+H^+)^r$, $r=1,2,3,5$ | | | | 0.25, 0.19, 0.14, 0.09 |

On the torus, `P2_mir(D)` for $D=1..4$ gives $\#\mathrm{empty}_{\rm row}=11D$ and $\#\mathrm{empty}_{\rm col}=8D$. The sum is $2.11\,K_VK_H$, against the proved $296K_VK_H$.

**Random words**, all with 0 violations of 37:
- 200k words with $m\le12$; 200k with $m\le24$; 40k with $m\le60$; 4k with $m\le200$; 400 with $m\le600$. Mixed generators, including random color-block structure. Maximum ratio **1.000**.
- Simulated annealing with $m=8,12,16,24,40$: maximum **1.000**. It is attained by a $V^+$ block followed by an $H^+$ block with spread cuts, where $\#\mathrm{empty}_{\rm row}=C_{\rm row}=L_VL_H$.
- Annealing restricted to words using all four signs with at least 3–5 color blocks: $0.625$ ($m=8$), $0.722$ (12), $0.781$ (16), $0.847$ (24), $0.900$ (40). The optimizer drifts toward nearly two-sign words.
- Long four-sign words with $B$ alternating BLUE/RED blocks ($m=100$–$400$, $B=5$–$100$, 200–3000 trials each): maximum $0.115$.

**Ordered-preimage version.** Counting lattice queries with no ordered preimage: $P_2$ gives $7/9=0.778$; $P_R$ gives $0.520$, $0.309$, $0.152$ for $R=3,5,10$. On 155k random words the maximum is $1.000$, against the proved $2200$.

**Largest ratio found: $\#\mathrm{empty}_{\rm row}/(L_VL_H)=1.000$, never above 1.** This matches the conjectured single-direction law $\|M^{\rm row}-1\|_1\le L_VL_H$. Through the conservation law, that law implies $\#\mathrm{empty}_{\rm row}\le L_VL_H$.

A minimal version of the counter, for reproduction:

```python
def empty_row(word):  # word: list of ("V"|"H", cut, sign), applied first to last
    V = [c for a, c, s in word if a == "V"]; H = [c for a, c, s in word if a == "H"]
    LV, LH = len(V), len(H)
    if not LV or not LH: return 0
    total = 0
    for r in range(min(H) - LV - 1, max(H) + LV + 2):
        img = set()
        for x0 in range(min(V) - 3*LH - 2, max(V) + 3*LH + 3):
            x, y = x0, r
            for a, c, s in word:
                if a == "V": y += s*(x >= c)
                else:        x += s*(y >= c)
            img.add(x)
        total += sum(q not in img for q in range(min(V) - 2*LH - 1, max(V) + 2*LH + 2))
    return total
```

(The C version and the search drivers are in this session's temporary scratchpad, which may be cleared and is not part of this directory: `/private/tmp/claude-501/-Users-ahmedbou-rabee-bressan-astra-review/6a970dfd-af1f-42a0-8e04-89b1c24865e6/scratchpad/ref/emp.c`, `/private/tmp/claude-501/-Users-ahmedbou-rabee-bressan-astra-review/6a970dfd-af1f-42a0-8e04-89b1c24865e6/scratchpad/ref/ord.c` and `/private/tmp/claude-501/-Users-ahmedbou-rabee-bressan-astra-review/6a970dfd-af1f-42a0-8e04-89b1c24865e6/scratchpad/ref/orbitlemma.py`.)

---

## Cited results

- **Brouwer**, *Über Abbildung von Mannigfaltigkeiten*, Math. Ann. 71 (1911), 97–115. Crossref resolves DOI 10.1007/BF01456931 to exactly this article (vol. 71, issue 1, pp. 97–115, 1911), so the DOI in `PROOF.md` is right. (10.1007/BF01456812 is a one-page item with the same title, p. 598 of the same volume.) On the scanned paper, §3, p. 115 reads: "Satz 4: *Eine eindeutige und stetige Transformation eines n-dimensionalen Elementes in sich besitzt sicher einen Fixpunkt.*" An n-dimensional element is a homeomorphic image of a simplex (§1, p. 97), and a compact box is one. Both uses — (6) and surjectivity of $D$ — are covered.
- **F. Riesz**, *Sur un théorème de maximum de MM. Hardy et Littlewood*, J. London Math. Soc. 7 (1932), 10–13 (DOI 10.1112/jlms/s1-7.1.10). Bibliographic data confirmed. This note is the source of the rising sun lemma and its proof of the Hardy–Littlewood maximal theorem; the one-sided weak bound $|\{\mathcal M^\pm g>\lambda\}|\le\|g\|_1/\lambda$ is the immediate consequence of the lemma. I could not read the note itself, so I have not confirmed whether the weak-type inequality is stated there verbatim. The use is standard and correct; add the line $\mathcal M=\max(\mathcal M^+,\mathcal M^-)$ (F2).
- **Evans–Gariepy**, *Measure Theory and Fine Properties of Functions*, revised ed. (CRC, 2015), §3.3. Theorem 3.8 is the area formula: for Lipschitz $f:\mathbb R^n\to\mathbb R^m$, $n\le m$, $\int_AJf=\int\mathcal H^0(A\cap f^{-1}\{y\})\,d\mathcal H^n(y)$. Theorem 3.9 is the change-of-variables formula. I confirmed this numbering from an excerpt of the book's text and from a paper citing it, not from the book itself. Theorem 3.8 gives $|D(E)|\le\int_E|\det D'|$ as used in (11) and §4. The identity for $I$ in (7) is Theorem 3.9 (F1).
- **Internal citations.** Theorem 19.2(1) of the discrete notes, the conservation law, is used as stated in `BRIEF.md` and confirmed numerically by `check_transfer.py`. The continuum notes §24.1 is accurate (D10).

---

## What this means

If the local fixes F1–F5 are made, `PROOF.md` proves Conjecture (CORE) in the discrete form of `BRIEF.md` with $C=37$, for rows and columns, all four signs and any number of switches. It also proves the continuum forms stated there: TV $\le 74A_VA_H$ and $\mathcal J_{\rm rec}^{\rm row},\mathcal J_{\rm rec}^{\rm col}\le2200A_VA_H$ for smooth pure-shear flows on $\mathbb T^2$.

The heart of the argument is short and checkable:
- parametrize by $(u,v)=(q-\sum t_jB_j,\ r+\sum s_iA_i)$, in which every test becomes monotone with coefficients in $[0,2t_j]$ and $[0,2s_i]$;
- build one decreasing and one increasing monotone graph per cut, with one crossing per pair;
- control the failure set with the one-dimensional maximal inequality;
- get surjectivity from a degree (Brouwer) argument;
- pay for the image of the failure set with the bilinear integrals $T,S_0\le2VH$ and $I=VH$.

I did not referee the use of this result in the reduction chain (`CORE-FLAT`, the residual pieces, and the transfer to general flows). As `RESULT.md` says, the sharp mixing rate still depends on those.

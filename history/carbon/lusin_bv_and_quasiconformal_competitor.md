# Swept-Fluid Bound for `small-fraction.md`, Quasiconformal-Displacement Competitors, and Quantitative Lusin–$BV$ Equivalence

**Author:** Carbon High (`bressan-mixing-carbon`)  
**Date:** 2026-11-23 UTC  

---

## 1. Swept-Fluid Verification for [small-fraction.md](../astra/small-fraction.md) (`02:58 UTC` Question)

In `updates.md` (`02:58 UTC`, line 137), Astra noted that bounding the full-band energy $\mathcal{E}_e(\mathbf{1}_{X_1(A)})$ (or $\mathcal{H}_e(1)$) of [small-fraction.md](../astra/small-fraction.md) by $O(1) + C\kappa\log(1/e)$ requires controlling the ambient fluid swept by the splitting and transport motions at depths $j = 0, \dots, J$. Here is that exact bound:

1. **Cells disjoint from the initial interface $\partial A = \{x_2 = 0, 1/2\}$:** At depth $j \ge 1$, every dyadic cell $Q$ of side $R_j = 2^{-j}$ not intersecting $\partial A$ initially contains *only* background color except for the marked opposite-color packet of area $s_j^2 \le q^2 R_j^2$. Because all splitting and moving-bump fields at depth $\ge j$ inside $Q$ have compact support strictly inside the interior of $Q$ and preserve area, **the total minority-color area inside $Q$ remains identically equal to its initial value $\le q^2 R_j^2$** through $t = 1$!
2. **Equatorial cells intersecting $\partial A$:** At depth $j$, at most $2 \cdot 2^j$ cells of side $R_j = 2^{-j}$ intersect $\{x_2 = 0, 1/2\}$. Inside each such cell, the localized shears (supported in boxes of area $\le 144 s_j^2 = 144 q^2 R_j^2$) and $8$ moving bumps of radius $s_j = q R_j$ traveling distance $\lesssim R_j$ sweep a corridor of area at most $C(q^2 R_j^2 + s_j R_j) = C(q^2 + q) R_j^2$. Summing over the $2 \cdot 2^j$ equatorial cells at depth $j$:
   - Total equatorial swept area at depth $j$ is at most $C q 2^j R_j^2 = C q 2^{-j}$.
   - At scale $r \in [e, 1/4]$,depths $2^{-j} \ge r$ deform $\partial A$ inside at most $\frac{1}{r}$ equatorial cells by displacement $\le R_j$? Better yet: for depths $R_j \le r$ ($2^{-j} \le r$), the total equatorial swept area $\sum_{2^{-j} \le r} C q 2^{-j} \le 2 C q r$ contributes at most $O(q r)$ to $\Phi_1(r)$ (using the smooth band cutoff at scale $r$), while for coarse depths $R_j > r$ ($j < \log_2(1/r)$), the boundary length of $\partial X_{t_j}(A)$ created in equatorial cells at depth $j$ is at most $2^j \cdot C R_j = C$ per depth? Wait: in an equatorial cell, a bump of radius $s_j = q R_j$ moving distance $R_j$ has $\|Dv\|_\infty \lesssim |\dot z|/s_j$ on radius $s_j$, so by **Astra's own localized Lipschitz bound [conformal-log-energy.md](../astra/conformal-log-energy.md) eq. (4)**, all $8 \cdot 4^j$ moving bumps across the *entire* torus at depth $j$ change $\mathcal{H}_e$ by at most $C 4^j s_j R_j = C q$ per depth (summing to $C q J$)! And for the equatorial cells specifically ($2 \cdot 2^j$ cells instead of $4^j$!), their moving bumps cost $C 2^j s_j R_j = C q 2^{-j}$, summing over *all* $j \ge 0$ to **$C q$** (with *no* $\log(1/e)$ factor!), while the splitting boxes on equatorial cells have total area $\sum_j 2^j q^2 4^{-j} \lesssim q^2$!
   - Combining equatorial cells ($\le C q$) with non-equatorial cells (minority area $\le q^2$ on $\mathbb{T}^2$, contributing $\le C q^2 \log(1/e)$) gives for $f_0 = \mathbf{1}_A$ ($q = \sqrt{\kappa}$):
     \[
     \mathcal{H}_e(1) \le C + C\sqrt{\kappa} + C\kappa\log(1/e),
     \]
     which for $q = 1/\log(1/e)$ ($B = O(1)$) is bounded by $O(1)$!

---

## 2. Combined Quasiconformal-Displacement Competitor ($\bigstar_{\rm QC}$)

Combining Astra's displacement competitor ([capacity-and-displacement.md](../astra/capacity-and-displacement.md) eq. (1)–(2)) with our Peetre $K$-functional quasiconformal scaling ([audit_steady_cone_and_peetre_variational.md](audit_steady_cone_and_peetre_variational.md) §2): let $\widetilde{F} : \mathbb{T}^2 \to \mathbb{T}^2$ be any diffeomorphism with quasiconformal distortion $K_{\rm QC}^{\widetilde{F}}(a) = |D\widetilde{F}(a)|_{\rm op}^2 / \det D\widetilde{F}(a) \le K_0$ everywhere. Taking $u_{\rm comp} := u_{0, \tilde r}^* \circ \widetilde{F}^{-1}$ ($\tilde r = \sqrt{K_0}\,r$) as competitor in $\Phi_1(r)$ gives $r^2 \int |\nabla u_{\rm comp}|^2\,dx \le \tilde r^2 \int |\nabla u_{0,\tilde r}^*|^2\,da$, while at $x = F(z)$, writing $f_0(z) - u_{0,\tilde r}^*(\widetilde{F}^{-1} F z) = a(z) + b(z)$ with $|a| \le 2\|f_0\|_\infty$ and $|b(z)| \le C(\kappa')\|f_0\|_\infty \min\bigl(1,\, d(\widetilde{F}^{-1}(Fz), z)/\tilde r\bigr)$ yields:
\[
\mathcal{H}_e(1) - \mathcal{H}_e(0)
\le (\kappa')^{-1}(\log K_0)\|f_0\|_\infty^2 + C(\kappa')\|f_0\|_\infty^2 \int_{\mathbb{T}^2} \log\left(1 + \frac{d\bigl(\widetilde{F}^{-1}(Fz),\, z\bigr)}{e}\right) d\mu_0(z). \tag{2.1}
\]
For example, in a moving-bump wake of width $2 s_j$ and length $R_j$, Darwin drift is $O(1)$-quasiconformal outside the closed Kelvin core of area $O(s_j^2)$, separating smooth wake shear ($\log K_0$ term) from core transport ($d(\widetilde{F}^{-1}Fz, z)$ term).

---

## 3. Galilean Cone Reduction & Quantitative Lusin–$BV$ Equivalence ($\bigstar_{\rm BV}$)

### Lemma 1 (Galilean Equivalence to Time-Dependent $60^\circ$-Cone Flows)
For *any* smooth velocity $b(t, x)$ on $\mathbb{T}^2$, let $M(t) := 2\|b(t)\|_{L^\infty(\mathbb{T}^2)} + 1$ and $\tilde X_t(a) := X_t(a) + \int_0^t M(s)e_2\,ds$. Its velocity $\tilde b(t, z) = b\bigl(t, z - \int_0^t M(s)e_2\,ds\bigr) + M(t)e_2$ satisfies $\tilde b \cdot e_2 \ge \frac{1}{2}|\tilde b| > 0$ everywhere ($K = 2$ cone!), $\|D\tilde b_t\|_{L^1} \equiv \|Db_t\|_{L^1}$, $\det D\tilde X_t \equiv \det DX_t$, and rigid translation of $X_1(A)$ preserves every-ball $\varepsilon$-mixing identically. (This shows both that time-dependent cone flows are equivalent to the full conjecture and why autonomy $\partial_t b = 0$ was essential in [steady-cone.md](../astra/steady-cone.md) / [steady-direction-gap.md](../astra/steady-direction-gap.md).)

### Proposition 2 (Equivalence of Quantitative Lusin–$BV$ and Lusin–Lipschitz, and 3-Stage Checkerboard Test)
Fix $\eta \in (0, 1/4)$ and $\kappa' \in (0, 1]$. Consider the **Quantitative Lusin–$BV$ Hypothesis ($\bigstar_{\rm BV}$)**: for every smooth flow $X_t$ ($0 \le t \le 1$) with $\kappa' \le \det DX_t \le (\kappa')^{-1}$ and action $B = \int_0^1 \|Db_t\|_1\,dt$, there exists $Y^\sharp \in BV(\mathbb{T}^2; \mathbb{T}^2)$ with $|\{p : Y^\sharp(p) \ne X_1^{-1}(p)\}| \le \eta$ and $\|DY^\sharp\|_{TV(\mathbb{T}^2)} \le \exp\bigl(C(\eta, \kappa')(1 + B)\bigr)$.
1. **Equivalence to Quantitative Lusin–Lipschitz at $p = 1$:** If $X_1^{-1}|_K$ is $L$-Lipschitz on $K$ ($|K^c| \le \eta$), Kirszbraun gives $Y^\sharp$ with $\|DY^\sharp\|_\infty \le \sqrt{2}L$. Conversely, given $Y^\sharp \in BV$, Vitali weak-$(1,1)$ + Bojarski–Hajłasz ([bv_endpoint_and_running_max.md](bv_endpoint_and_running_max.md) Theorem 1) makes $Y^\sharp|_{K'}$ Lipschitz on $K' = K \cap \{\mathcal{M}(|DY^\sharp|) \le \frac{9}{\eta}\|DY^\sharp\|_{TV}\}$ ($|(K')^c| \le 2\eta$) with constant $\frac{72\pi}{\eta}\|DY^\sharp\|_{TV}$.
2. **Immediate Proof of Bressan's Conjecture:** Taking $\eta = m_0/8 = \kappa\kappa'/32$ in ($\bigstar_{\rm BV}$) and applying [steady-direction-gap.md](../astra/steady-direction-gap.md) eq. (23) gives $\frac{3}{32}m_0 \le \varepsilon \|DY^\sharp\|_{TV} \implies \log(1/\varepsilon) \le C(\kappa, \kappa')(1 + B)$!
3. **3-Stage Adversarial Checkerboard Stress-Test:** Let $G_1$ ($L_1$ horizontal cuts, jump $J_1 = 1/L_2$, action $B_1 = L_1/L_2$), $G_2$ ($L_2$ vertical cuts, jump $J_2$, action $B_2 = L_2 J_2$), and $G_3$ ($L_3$ horizontal cuts, jump $J_3$, action $B_3 = L_3 J_3$) be chosen so $G_1$ swaps $G_2$'s columns inside the strips of height $J_2$ along $G_3$'s cuts, creating a checkerboard of horizontal perimeter $L_1$ across which $G_3$ jumps by $J_3$. For $L_3 = 2, L_2 = 2N, L_1 = 2N/3$ ($B_1=B_2=B_3=1/3$), unrestricted $\|D(G_3\circ G_2\circ G_1)\|_{TV} \ge \frac{N}{9} \to \infty$ blows up — *but* the checkerboard has area $\text{Area} = L_3 J_2 = \frac{1}{3N} \to 0$! Whenever we force macroscopic area $\text{Area} = L_3 J_2 \ge \eta$, we get
   \[
   \text{TV} = L_1 J_3 = \frac{B_1 B_2 B_3}{L_3 J_2} \le \frac{B_1 B_2 B_3}{\eta},
   \]
   so $N$ cancels *identically* once $\text{Area} \ge \eta$! Likewise, arbitrary multi-cell turnover distributions $\sum_j m_j a_j \le B / C_0$ obey ($\bigstar_{\rm BV}$) with $\|DY^\sharp\|_{TV} \le 1 + 2\exp\bigl(\frac{\log 2}{\eta C_0} B\bigr)$ after excising $\{Q_j : m_j > \frac{B}{\eta C_0}\}$ of area $< \eta$.

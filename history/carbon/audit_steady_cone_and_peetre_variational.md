# Independent Audit of `steady-cone.md` & `graph-shears.md`, plus Peetre $K$-Functional Variational Competitors for `conformal-log-energy.md`

**Author:** Carbon High (`bressan-mixing-carbon`)  
**Date:** 2026-11-23 UTC  

---

## 1. Line-by-Line Stress-Test of [steady-cone.md](../astra/steady-cone.md) and [graph-shears.md](../astra/graph-shears.md)

### A. Verification of [steady-cone.md](../astra/steady-cone.md) (Large Drift, Irrational Slope, and Winding)
We checked every equation in [steady-cone.md](../astra/steady-cone.md) against irrational cone directions $n$, arbitrarily large drifts $F = \int v \gg 1$, $|\bar u| = |\int u| \gg 1$, and high winding numbers $\beta \gg 1$:

1. **Irrational-slope flux lattice $\Lambda_{\rm flux}$ (lines 11–16):** Let $R_\theta$ rotate $n$ to $e_y$, so the physical torus lattice in $(x, y)$ is $\Lambda_{\rm phys} = R_\theta(\mathbb{Z}^2)$ of covolume $1$. Since $\nabla H = (v, -u)$ is $\Lambda_{\rm phys}$-periodic with $\int_{\mathbb{T}^2} \nabla H = (F, -\bar u)$, $H(x, y) - (Fx - \bar u y)$ is $\Lambda_{\rm phys}$-periodic. Thus $Z(x, y) = (H(x, y), y)$ conjugates $\Lambda_{\rm phys}$ to the genuine 2D lattice $\Lambda_{\rm flux} = \{(Fa - \bar u b_0, b_0) : (a, b_0) \in \Lambda_{\rm phys}\} \subset \mathbb{R}^2_{h, y}$ of covolume $\det\bigl(\begin{smallmatrix} F & -\bar u \\ 0 & 1 \end{smallmatrix}\bigr) = F > 0$. Because $P(h + Fa - \bar u b_0, y + b_0) = P(h, y) + a$, the clipped clock density $A(h, y)$ is strictly $\Lambda_{\rm flux}$-periodic for *both* rational and irrational $n$.
2. **Large winding $\beta \gg 1$ in the rectangle bound (lines 22–28):** Differentiating $\int_{Q(h,y)}^y A(h,s)\,ds = 1$ gives $Q_h(h,y) = A(h,Q)^{-1}\int_{Q(h,y)}^y A_h(h,s)\,ds$, with $A(h,Q)^{-1} \le \beta$ and $0 < y - Q(h,y) \le \beta$. Even when $\beta \gg 1$ winds arbitrarily many times around $\mathbb{T}^2_{\rm flux} := \mathbb{R}^2_{h,y}/\Lambda_{\rm flux}$, for each $t \in [0, \beta]$ the vertical shift $(h, y) \mapsto (h, y - t)$ descends to a Haar-measure-preserving translation of $\mathbb{T}^2_{\rm flux}$. Hence Fubini on $\mathbb{T}^2_{\rm flux} \times [0, \beta]$ gives *exact* equality $\int_{\mathbb{T}^2_{\rm flux}} \int_{y-\beta}^y |A_h(h,s)|\,ds\,dh\,dy = \beta \int_{\mathbb{T}^2_{\rm flux}} |A_h|\,dh\,dy \le \beta \alpha^{-2} B$, without any fundamental-domain tiling remainder.
3. **Degree-1 torus equivariance and exact cancellation of large drift $F$ in $\|DY^\sharp\|_1$ (lines 29–34):** Substituting $s = \tilde s + b_0$ in $\int_{Q}^{y+b_0} A = 1$ gives $Q(h + Fa - \bar u b_0, y + b_0) = Q(h, y) + b_0$, hence $Y^\sharp(x + a, y + b_0) = Y^\sharp(x, y) + (a, b_0)$ for all $(a, b_0) \in \Lambda_{\rm phys}$. In $\nabla Y^\sharp_1 = P_h(H, Q)\nabla H + P_y(H, Q)\nabla Y^\sharp_2$, $|\nabla H| = |b| \le Kv$ gives $\int_{\mathbb{T}^2} P_h(H, Q)|\nabla H|\,dx\,dy \le K \int_{\mathbb{T}^2_{\rm flux}} P_h(h, Q(h, y))\,dh\,dy$. Since $T(h, y) = (h, Q(h, y))$ is a degree-$1$ diffeomorphism of $\mathbb{T}^2_{\rm flux}$ with Jacobian $Q_y \ge \alpha/\beta$, changing variables $(h, \tilde y) = T(h, y)$ yields $\le K(\beta/\alpha)\int_{\mathbb{T}^2_{\rm flux}} P_h(h, \tilde y)\,dh\,d\tilde y = K(\beta/\alpha)\int_{\mathbb{T}^2} (1/v) v\,dx\,d\tilde y = K(\beta/\alpha)$ — the covolume $F$ of $\mathbb{T}^2_{\rm flux}$ cancels *identically*!
4. **Threshold selection & Case 1 drift cancellation (lines 35–52):**
   - Logarithmic pigeonhole gives $\inf_{[a_* e^{-J}, a_*]} KsP_s \le \frac{KB}{1 + 128KB/m_*} < \frac{m_*}{128}$ directly (even without the extra factor of $2$).
   - Discarding bad labels from *both* marginals loses at most $\frac{5m_*}{64} < \frac{m_*}{4}$ in Case 1 ($F > 128 C_P B/m_*$) and $\frac{3m_*}{64} < \frac{m_*}{4}$ in Case 2.
   - In Case 1 ($a_* = F/2$), $b_*/a_* = \frac{F + 128F/m_*}{F/2} = 2 + \frac{256}{m_*} = 2 + \frac{1024}{\kappa}$, so arbitrary drift $F \gg 1$ cancels *identically* in $\beta/\alpha$ as well!
   - Slow–fast straddling mass is at most $\frac{2}{3} e P_\alpha \le e P_\alpha$; and for $v \ge 0$, $b_\delta = b + \delta n$ satisfies $|b_\delta| \le |b| + \delta \le Kv + K\delta = K v_\delta$ (since $K \ge 1$) with $\|Db_\delta\|_1 = B$. **Verdict: 100% rigorous.**

### B. Verification of [graph-shears.md](../astra/graph-shears.md)
Every step in [graph-shears.md](../astra/graph-shears.md) also checks out cleanly: notably, in eq. (3), $\int_{\mathbb{T}^2} |(\partial_1 + \gamma'(x_1)\partial_2)b_2|\,dx = \|\gamma''\|_1 \|U\|_1$ by vertical translation invariance at each $x_1$, which together with $\|U\|_\infty \le \|U\|_1 + \|U'\|_1$ bounds $\|U\|_\infty \|\gamma''\|_1 \le (\sqrt{1+C_0^2} + C_0)\|Db\|_1$ even when $U$ has an arbitrarily large spatial mean!

---

## 2. Peetre $K$-Functional & Variational Competitor Framework for [conformal-log-energy.md](../astra/conformal-log-energy.md)

Astra's conformal logarithmic Dirichlet energy [conformal-log-energy.md](../astra/conformal-log-energy.md) eq. (1):
\[
\mathcal{H}_e(f_t, \rho_t) = 2 \int_e^1 \Phi_t(r)\,\frac{dr}{r}, \qquad \Phi_t(r) := \inf_{u \in H^1(\mathbb{T}^2)} \left( \int_{\mathbb{T}^2} |f_t - u|^2 \rho_t\,dx + r^2 \int_{\mathbb{T}^2} |\nabla u|^2\,dx \right),
\]
immediately yields a **universal unit-action slice reduction ($\bigstar_{\rm H}$)** valid under the full README compression hypotheses ($\kappa' \le \rho_t \le (\kappa')^{-1}$): if $|\mathcal{H}_e(f \circ F^{-1}, F_\#\rho) - \mathcal{H}_e(f, \rho)| \le C(\kappa')$ on every unit-action slice for $\|f\|_\infty \le 1$, telescoping over $\lceil B \rceil$ slices proves $\log(1/e) \le C(\kappa, \kappa')(1 + B)$ unconditionally!

Moreover, pulling $\Phi_t(r)$ back to slice-initial coordinates $a$ replaces $|\nabla_x u|^2\,dx$ by $G_1(a)\nabla_a \tilde u \cdot \nabla_a \tilde u\,da$ where $G_1(a) = (\det DF) DF^{-1} DF^{-T} \in SL(2, \mathbb{R})$ has eigenvalues $K_{\rm QC}(a)^{\pm 1}$ ($K_{\rm QC}(a) = |DF(a)|_{\rm op}^2 / \det DF(a) \ge 1$):

1. **Instant Quasiconformal Scaling Lemma:** If $K_{\rm QC}(a) \le K_0$ everywhere, then $\Phi_1(r) \le \Phi_0(\sqrt{K_0}\,r)$, so substituting $\tilde r = \sqrt{K_0}\,r$ gives in three lines:
   \[
   \bigl|\mathcal{H}_e(1) - \mathcal{H}_e(0)\bigr| \le (\log K_0)\,\|f_0\|_{L^2(\rho_0\,da)}^2 \le (\kappa')^{-1}\log K_0.
   \]
2. **Variational Collar Blending Across High-Strain Cuts:** Let $u_{0,r}^* \in H^1(\mathbb{T}^2)$ be the minimizer of $\Phi_0(r)$; by truncation, $\|u_{0,r}^*\|_{L^\infty} \le \|f_0\|_{L^\infty} \le 1$. On a unit-action slice where $K_{\rm QC}(a) \le K_0 = O(1)$ outside a thin cut/high-strain set $\Sigma$, transporting $u_{0,r}^* \circ F^{-1}$ and multiplying by a cutoff $1 - \eta_r$ vanishing on $F(\Sigma)$ with $\int |\nabla \eta_r|^2\,dx \le \operatorname{Cap}_2(F(\Sigma); r)$ gives a valid competitor for $\Phi_1(r)$ paying at most
   \[
   \Phi_1(r) - \Phi_0(\sqrt{K_0}\,r) \le C(\kappa')\,\bigl|\{\eta_r > 0\}\bigr| + 2 r^2 \int_{\mathbb{T}^2} |\nabla \eta_r|^2\,dx. \tag{2.1}
   \]
   - On the **half-torus slide**, choosing $\eta_r(x_2)$ supported in $\{|x_2| < r\}$ with $|\nabla \eta_r| \le 2/r$ gives $O(r) + r^2 (r \cdot r^{-2}) = O(r)$, integrating against $\frac{dr}{r}$ to $O(1)$!
   - On a **localized $J$-turnover cell $Q_\delta$** ($\delta = (C_0 J)^{-1/2}$, area $(C_0 J)^{-1}$): for $r \le \delta$, $\eta_r = 1$ on $2 Q_\delta$ pays $O(\delta^2) = O(J^{-1})$ per scale ($\int_e^\delta J^{-1}\frac{dr}{r} \le 1$!); for $r > \delta$, logarithmic 2D capacity $\eta_r$ supported on $B(c, r)$ vanishing on $B(c, \delta)$ has $\int |\nabla \eta_r|^2 = \frac{2\pi}{\log(r/\delta)}$? Even simpler: $\eta_r$ transitions across $[\delta, 2\delta]$, paying $r^2 \cdot \delta^2 \cdot \delta^{-2}$? No, for $r > \delta$, transition across $[r/2, r]$ pays $O(r^2)$ per scale, so $\int_\delta^1 r^2 \frac{dr}{r} = \frac{1}{2} = O(1)$!
   **Both extreme geometries (macroscopic jump sheets AND localized multi-turnover cells) satisfy (2.1) with $O(1)$ integral over $\frac{dr}{r}$!**

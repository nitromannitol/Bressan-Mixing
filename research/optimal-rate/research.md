# Research Log: The Optimal Cost of Mixing in Bressan's Problem

**Date started:** 2026-11-26 12:55 EST

---

## 1. Setting and Self-Contained Statement of the Discrete-Model Baseline (2026-11-26 12:55 EST)

### 1.1 Setting and Notation
On the flat unit torus $\mathbb T^2 = (\mathbb R/\mathbb Z)^2$ with torus distance $d(\cdot,\cdot)$, let $A_1 = \{(x,y)\in\mathbb T^2 : 0\le y < 1/2\}$. For a smooth velocity field $b$ on $[0,1]\times\mathbb T^2$ with flow $X_t$, its cost is
$$
\operatorname{cost}(b) := \int_0^1 \int_{\mathbb T^2} |D_x b(t,z)|\,dz\,dt,
$$
where $|M|_F = (\operatorname{tr}(M^T M))^{1/2}$ is the Frobenius norm. For $0<\kappa<1/2$, a measurable set $E\subset\mathbb T^2$ is **$\kappa$-mixed at scale $\varepsilon$** if every disk $K$ of radius $\varepsilon$ satisfies $\kappa|K|\le |K\cap E|\le (1-\kappa)|K|$. Fix $\kappa=1/4$, write $L=\log(1/\varepsilon)$, and set
$$
M(\varepsilon) := \inf\big\{\operatorname{cost}(b) : b\text{ smooth and divergence-free},\ X_1(A_1)\text{ is }\tfrac14\text{-mixed at scale }\varepsilon\big\}.
$$
By `refs/sweeping-parallel-bands.tex` (Theorem 1 and Corollary 2), $M(\varepsilon) \le C L/\log L$ for all sufficiently small $\varepsilon>0$. By `refs/qualitative-cost.pdf`, $M(\varepsilon)\to\infty$ as $\varepsilon\to 0$, with no explicit rate.

---

### 1.2 Baseline Discrete-Model Theorem (`earlier/research.md`, Theorem 2.1 & Corollary 3.1) [PROVED — PRIOR WORK]

We record Theorem 2.1 (and its reusable mixing-free inequality and bi-Lipschitz extension Corollary 3.1, incorporating the torus-metric fix of `earlier/referee.md` #10) from `earlier/research.md` §§2.2 and 3.1.

Consider finite compositions $F = f_N \circ \cdots \circ f_1$ of area-preserving bijections on $\mathbb T^2$ of two types:
1. **Type R ($i\in\mathcal R$):** Either a half-turn of an injectively embedded axis-parallel open rectangle $R_i = I_i\times J_i\subset\mathbb T^2$ (sides $w_i=|I_i|, h_i=|J_i|\in(0,1]$, $D_i = D(R_i) := \max(w_i,h_i)$) about its center, or a $\pm 90^\circ$ quarter-turn of an axis-parallel open square $R_i$ about its center, fixing $\mathbb T^2\setminus R_i$ pointwise, at cost $D_i^2$. Write $A_R := \sum_{i\in\mathcal R} D_i^2$ and $M_R := 1 + \sum_{i\in\mathcal R} |R_i|$.
2. **Type S ($j\in\mathcal S$):** A vertical shear $(x,y)\mapsto(x, y + g_j(x)\bmod 1)$ where $g_j : \mathbb T\to\mathbb R$ has bounded variation, at cost $\operatorname{TV}(g_j) = |Dg_j|(\mathbb T)$. Write $A_S := \sum_{j\in\mathcal S} \operatorname{TV}(g_j)$.

**Theorem 1.1 (= Theorem 2.1 of `earlier/research.md`).** *Let $\kappa\in(0,1/2)$, $0\le\delta\le\kappa/8$, and $0<\varepsilon<\kappa/16$, and set $K_\varepsilon := \lceil\log_2(1/\varepsilon)\rceil$ and $d_\varepsilon(z,w) := \max(d(z,w),\varepsilon)$.*
1. *(Mixing-free pair-stretching bound)* *For the reversed composition $\Psi := F^{-1} = \psi_N\circ\cdots\circ\psi_1$ and any positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ supported off the measure-zero union $\mathcal N$ of preimages of $\partial R_i$ and shear discontinuity lines, with both marginals $\le\mathrm{Leb}$,*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} \log\frac{d_\varepsilon(\Psi(u),\Psi(v))}{d_\varepsilon(u,v)}\,d\pi(u,v)
   \ \le\ 10 A_R + 2 M_R\left(1 + \log\!\left(1 + \frac{4(2+4K_\varepsilon)A_S}{M_R}\right)\right).
   $$
2. *(Mixing lower bound)* *If $|F(A_1)\triangle E|\le\delta$ for a set $E\subset\mathbb T^2$ that is $\kappa$-mixed at scale $\varepsilon$, then*
   $$
   \frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \ \le\ 10 A_R + 2(1+A_R)\left(1 + \log\!\left(1 + \frac{4(2+4K_\varepsilon)A_S}{1+A_R}\right)\right).
   $$
   *In particular, for $\varepsilon < (\kappa/16)^2$ ($L=\log(1/\varepsilon)$),*
   $$
   A_R + A_S \ \ge\ \frac{\kappa L}{16\big(12 + 2\log(1+32 L)\big)} - 1 \ =\ \Omega_\kappa\!\left(\frac{L}{\log L}\right).
   $$
3. *(Bi-Lipschitz extension, Corollary 3.1 of `earlier/research.md`)* *If the Type R moves are replaced by arbitrary area-preserving bi-Lipschitz maps $f_i$ fixing $\mathbb T^2\setminus R_i$ pointwise, charged $c(f_i) := 10 D_i^2 + |R_i|\log^+\operatorname{Lip}_d(f_i^{-1}|_{R_i})$ with respect to the torus distance $d$ restricted to $R_i$, then the same bounds hold with $10 A_R$ replaced by $\widetilde A_R := \sum_{i\in\mathcal R} c(f_i)$ (and $M_R \le 1 + \widetilde A_R/10$).*

*Proof summary and reference.* See `earlier/research.md` §§2.2 and 3.1 (verified in `earlier/referee.md` Entries 1–2, items #1 and #10). Briefly: (i) construct a bounded-marginal matching $\pi$ of mass $>\kappa/8$ pairing $u\in F(A_1)$ with $v\in F(A_1)^c$ at distance $<\varepsilon$ such that $d(F^{-1}u, F^{-1}v)\ge \kappa/16$; (ii) telescope $\log(d_\varepsilon(u_N,v_N)/d_\varepsilon(u_0,v_0))$ along the union of rectangle-visit times of $u$ and $v$; (iii) bound rectangle steps by $10 D_i^2$ (crossing pairs use $d(z,w)\ge\operatorname{dist}(z,\partial R_i)$) plus $|R_i|\log^+\operatorname{Lip}_d(\psi_i|_{R_i})$ for interior pairs; (iv) on each pure-shear segment, $x(u_k)$ is constant, so net vertical separation is controlled by a shifted-dyadic maximal function $Y_\varepsilon(u,r)$ charged injectively to segments $(u,r)$ or $(v,r')$; (v) greedy time checkpoints give the weak-$(1,1)$ bound $\nu(\{Y_\varepsilon > \lambda\}) \le (2+4K_\varepsilon)A_S/\lambda$ on the segment space $\mathcal P$ of measure $M_R$; (vi) layer-cake integration yields the bound. $\square$

---

## 2. Q1: An Explicit Lower Bound for All Smooth Divergence-Free Flows (2026-11-26 12:55 EST)

In this section we prove the first explicit lower bound $M(\varepsilon) \ge \omega(\varepsilon)$ with $\omega(\varepsilon)\to\infty$ as $\varepsilon\to 0$, valid for **all** smooth divergence-free velocity fields on $[0,1]\times\mathbb T^2$.

The proof makes the compactness + renormalization argument of Ambrosio (2004) / `refs/qualitative-cost.pdf` completely quantitative and self-contained — using neither Bianchini–Bonicatto nor Alberti's rank-one theorem as black boxes. The key new analytical ingredient is a **Quantitative Rank-2 Scheffé Lemma** (Lemma 2.2), which quantifies why a smooth 2D vector field whose Jacobian is $L^1$-close to $f(z) M_0$ ($f\ge 0$, $\det M_0\ne 0$) cannot concentrate $f$ into singular spikes: it splits $f$ into a uniformly bounded function plus an $L^1$ error controlled solely by $\|E\|_{L^1}(1 + \log^+(\|f\|_{L^1}/\|E\|_{L^1}))$, via the weak-$(1,1)$ bound and duality of the conjugate Beurling–Ahlfors operator. Combining this with joint space-time heat-kernel monotonicity for $D_x b$, anisotropic mollifiers in the near-rank-one directions, and nested scale pigeonholing produces an explicit iterated-logarithm lower bound.

---

### 2.1 Four Self-Contained Analytic Lemmas [PROVED]

#### Lemma 2.1 (Explicit weak-$(1,1)$ and duality bounds for the conjugate Beurling–Ahlfors operator)
*For $g \in C_c^\infty(\mathbb C)$ (identifying $\mathbb R^2 \cong \mathbb C$ via $z = x_1 + i x_2$, $\partial_z = \frac12(\partial_1 - i\partial_2)$, $\partial_{\bar z} = \frac12(\partial_1 + i\partial_2)$, and $\hat g(\xi) = \int_{\mathbb R^2} g(x) e^{-2\pi i x\cdot\xi}\,dx$), define $K(z) := \frac{1}{\pi\bar z}$ and $T g := K * (\partial_{\bar z} g)$.*
1. *(Identity and Fourier multiplier)* *For every $g \in C_c^\infty(\mathbb C)$, $K * (\partial_z g) = g$, $T g \in C^\infty(\mathbb C) \cap L^2(\mathbb C)$ satisfies $\partial_z(T g) = \partial_{\bar z} g$, and*
   $$
   \widehat{T g}(\xi) = \frac{\xi_1 + i\xi_2}{\xi_1 - i\xi_2}\,\hat g(\xi) \quad \text{for a.e. }\xi\in\mathbb R^2, \qquad \|T g\|_{L^2(\mathbb C)} = \|g\|_{L^2(\mathbb C)}.
   $$
   *Moreover, for $z \notin \operatorname{supp}(g)$,*
   $$
   (T g)(z) = -\frac{1}{\pi}\int_{\mathbb C}\frac{g(\zeta)}{(\bar z - \bar\zeta)^2}\,d\zeta.
   $$
2. *(Symmetry and $L^\infty$ test bound)* *For all $g, \eta \in C_c^\infty(\mathbb C)$, $\int_{\mathbb C} \eta(z)(T g)(z)\,dz = \int_{\mathbb C} (T\eta)(z) g(z)\,dz$. If $\operatorname{supp}(\eta)\subset B_1(0)$, then $\|T\eta\|_{L^\infty(\mathbb C)} \le 6\|\partial_{\bar z}\eta\|_{L^\infty(\mathbb C)}$.*
3. *(Explicit weak-$(1,1)$ bound)* *For every $g \in C_c^\infty(\mathbb C)$ and every $\lambda > 0$,*
   $$
   \big|\{z\in\mathbb C : |T g(z)| > \lambda\}\big| \ \le\ \frac{63}{\lambda}\|g\|_{L^1(\mathbb C)}.
   $$

*Proof.*
1. Since $K \in L^1_{\mathrm{loc}}(\mathbb C)$, for any $\varphi\in C_c^\infty(\mathbb C)$, dominated convergence and the divergence theorem on $\{|w| > r\}$ (outward normal to $\{|w|>r\}$ is $-w/|w|$) give
   $$
   \int_{\mathbb C} \frac{1}{\pi\bar w}\partial_w \varphi(w)\,dw
   = \lim_{r\downarrow 0} \frac{1}{2\pi}\int_{|w|>r}\left(\partial_1\!\left(\frac{\varphi}{\bar w}\right) - i\partial_2\!\left(\frac{\varphi}{\bar w}\right)\right)dw
   = -\lim_{r\downarrow 0}\frac{1}{2\pi}\int_0^{2\pi} \frac{\varphi(r e^{i\theta})}{r e^{-i\theta}} e^{-i\theta} r\,d\theta = -\varphi(0).
   $$
   Applying this to $\varphi(w) = g(z - w)$ (so $\partial_w\varphi(w) = -(\partial_z g)(z - w)$) gives $(K * \partial_z g)(z) = g(z)$.
   For $g \in C_c^\infty(\mathbb C)$, $T g = K * \partial_{\bar z} g$ is smooth since $\partial_{\bar z} g \in C_c^\infty(\mathbb C)$ and $K \in L^1_{\mathrm{loc}}$. For $z \notin \operatorname{supp}(g)$, integrating by parts in $\zeta$ (using $\partial_{\bar\zeta}\frac{1}{\bar z - \bar\zeta} = \frac{1}{(\bar z - \bar\zeta)^2}$) gives $(T g)(z) = -\frac{1}{\pi}\int \frac{g(\zeta)}{(\bar z - \bar\zeta)^2}\,d\zeta$, which decays as $O(|z|^{-2})$ as $|z|\to\infty$, so $T g \in L^2(\mathbb C)$. Differentiating $T g = K * \partial_{\bar z} g$ gives $\partial_z(T g) = K * \partial_z \partial_{\bar z} g = K * \partial_{\bar z}\partial_z g = \partial_{\bar z} g$ (since $K * \partial_z (\partial_{\bar z} g) = \partial_{\bar z} g$). Taking Fourier transforms in $\mathcal S'(\mathbb R^2)$ gives $\pi i(\xi_1 - i\xi_2)\widehat{T g}(\xi) = \pi i(\xi_1 + i\xi_2)\hat g(\xi)$; since both $T g$ and $g$ lie in $L^2(\mathbb C)$, $\widehat{T g}(\xi) = \frac{\xi_1 + i\xi_2}{\xi_1 - i\xi_2}\hat g(\xi)$ a.e., and Plancherel gives $\|T g\|_{L^2} = \|g\|_{L^2}$.
2. Since $\xi \mapsto \frac{\xi_1 + i\xi_2}{\xi_1 - i\xi_2}$ is even, Plancherel gives $\int \eta (T g) = \int \hat\eta(-\xi)\frac{\xi_1+i\xi_2}{\xi_1-i\xi_2}\hat g(\xi)\,d\xi = \int (T\eta) g$. If $\operatorname{supp}(\eta)\subset B_1(0)$, then for $|z| < 2$ we have $B_1(0)\subset B_3(z)$, so
   $$
   |T\eta(z)| = \left|\int_{B_1(0)}\frac{\partial_{\bar\zeta}\eta(\zeta)}{\pi(\bar z - \bar\zeta)}\,d\zeta\right| \le \frac{\|\partial_{\bar z}\eta\|_\infty}{\pi}\int_{B_3(0)}\frac{dy}{|y|} = 6\|\partial_{\bar z}\eta\|_\infty,
   $$
   while for $|z|\ge 2$, $|z-\zeta|\ge 1$ on $B_1(0)$ gives $|T\eta(z)| \le \frac{1}{\pi}\|\partial_{\bar z}\eta\|_\infty |B_1(0)| = \|\partial_{\bar z}\eta\|_\infty$.
3. Extend $T$ uniquely by $L^2$ isometry to all of $L^2(\mathbb C)$. Fix $g \in C_c^\infty(\mathbb C)$ and $\lambda > 0$. Perform the dyadic Calderón–Zygmund decomposition of $|g|$ on $\mathbb R^2$ at height $\lambda$: start from a dyadic grid of side $2^m$ large enough that $\fint_Q |g| \le \lambda$ on every square $Q$, and repeatedly quadrisect any square with $\fint_Q |g| \le \lambda$, stopping at any subsquare $Q_j$ with $\fint_{Q_j}|g| > \lambda$. This produces a countable family of pairwise disjoint dyadic squares $\{Q_j\}$ such that $\lambda < \fint_{Q_j}|g| \le 4\lambda$, $|g(z)|\le\lambda$ for a.e. $z\notin \Omega := \bigcup_j Q_j$, and $|\Omega| = \sum_j |Q_j| < \frac{1}{\lambda}\|g\|_{L^1}$.
   Write $g = g_1 + g_2$ with $g_1 := g\mathbf 1_{\mathbb C\setminus\Omega} + \sum_j (\fint_{Q_j} g)\mathbf 1_{Q_j}$ and $g_2 := \sum_j b_j$, where $b_j := (g - \fint_{Q_j} g)\mathbf 1_{Q_j}$.
   - *Good part:* $|g_1|\le 4\lambda$ a.e. and $\|g_1\|_{L^1}\le\|g\|_{L^1}$, so $\|T g_1\|_{L^2}^2 = \|g_1\|_{L^2}^2 \le 4\lambda\|g\|_{L^1}$, whence
     $$
     \big|\{|T g_1| > \lambda/2\}\big| \le \frac{4}{\lambda^2}\|T g_1\|_{L^2}^2 \le \frac{16}{\lambda}\|g\|_{L^1}.
     $$
   - *Bad part:* Let $c_j$ be the center of $Q_j$, $r_j := \frac{1}{\sqrt{2}}\operatorname{side}(Q_j)$ its circumradius ($Q_j\subset B_{r_j}(c_j)$), $Q_j^* := B_{2r_j}(c_j)$ (so $|Q_j^*| = 2\pi|Q_j|$), and $\Omega^* := \bigcup_j Q_j^*$, giving $|\Omega^*| \le \frac{2\pi}{\lambda}\|g\|_{L^1}$. For each $j$, mollifying $b_j$ by radial kernels $\rho_\eta$ ($\eta\downarrow 0$) yields $b_{j,\eta}\in C_c^\infty(\mathbb C)$ with $b_{j,\eta}\to b_j$ in $L^2$ (hence $T b_{j,\eta}\to T b_j$ in $L^2$) and, for every $z\notin Q_j^*$ and $\eta < r_j/2$, $(T b_{j,\eta})(z) = -\frac{1}{\pi}\int \frac{b_{j,\eta}(\zeta)}{(\bar z - \bar\zeta)^2}\,d\zeta \to -\frac{1}{\pi}\int_{Q_j}\frac{b_j(\zeta)}{(\bar z - \bar\zeta)^2}\,d\zeta$. Thus for a.e. $z\notin Q_j^*$, since $\int_{Q_j} b_j = 0$,
     $$
     (T b_j)(z) = -\frac{1}{\pi}\int_{Q_j}\left(\frac{1}{(\bar z - \bar\zeta)^2} - \frac{1}{(\bar z - \bar c_j)^2}\right)b_j(\zeta)\,d\zeta.
     $$
     For $z\notin Q_j^*$ and $\zeta\in Q_j$, we have $|\zeta - c_j|\le r_j$, $|z - c_j|\ge 2r_j$, $|z - \zeta|\ge \frac12|z - c_j|$, and $|2(z - c_j) - (\zeta - c_j)| \le \frac52|z - c_j|$, so
     $$
     \left|\frac{1}{(\bar z - \bar\zeta)^2} - \frac{1}{(\bar z - \bar c_j)^2}\right|
     = \frac{|\zeta - c_j|\,|2(z - c_j) - (\zeta - c_j)|}{|z - \zeta|^2 |z - c_j|^2}
     \le \frac{10 r_j}{|z - c_j|^3}.
     $$
     Integrating over $z\notin Q_j^*$ and using $\|b_j\|_{L^1}\le 2\int_{Q_j}|g|$ gives
     $$
     \int_{\mathbb C\setminus Q_j^*} |T b_j(z)|\,dz \le \frac{10 r_j}{\pi}\|b_j\|_{L^1}\int_{2r_j}^\infty \frac{2\pi\rho}{\rho^3}\,d\rho = 10\|b_j\|_{L^1} \le 20\int_{Q_j}|g|.
     $$
     Since the $b_j$ have pairwise disjoint supports and $\sum_j \|b_j\|_{L^2}^2 \le \|g\|_{L^2}^2 < \infty$, the series $\sum_j b_j$ converges to $g_2$ in $L^2(\mathbb C)$, so by the $L^2$-isometry of $T$, $\sum_{j=1}^M T b_j \to T g_2$ in $L^2(\mathbb C)$ as $M\to\infty$. Passing to an a.e.-convergent subsequence and applying Fatou's lemma gives $\int_{\mathbb C\setminus\Omega^*} |T g_2|\,dz \le \sum_j \int_{\mathbb C\setminus Q_j^*} |T b_j|\,dz \le 20\|g\|_{L^1}$, so $|\{z\notin\Omega^* : |T g_2(z)| > \lambda/2\}| \le \frac{40}{\lambda}\|g\|_{L^1}$.
   Combining the three estimates yields $|\{|T g| > \lambda\}| \le \frac{16 + 2\pi + 40}{\lambda}\|g\|_{L^1} < \frac{63}{\lambda}\|g\|_{L^1}$. $\square$

---

#### Lemma 2.2 (Quantitative Rank-2 Scheffé Lemma)
1. *(Complex form on $B_2(0)$)* *Let $w \in C^\infty(B_2(0);\mathbb C)$ satisfy $\partial_{\bar z} w = f + E_1$ and $\partial_z w = E_2$ on $B_2(0)$, where $f \ge 0$ is real-valued. Put $m := \|f\|_{L^1(B_2(0))}$ and $\epsilon := \|E_1\|_{L^1(B_2(0))} + \|E_2\|_{L^1(B_2(0))}$. Then there exists a smooth real-valued function $\phi$ on $B_1(0)$ such that*
   $$
   \|\phi\|_{L^\infty(B_1(0))} \ \le\ m + \epsilon, \qquad
   \int_{B_{1/2}(0)} |f(z) - \phi(z)|\,dz \ \le\ 145\,\epsilon\left(1 + \log^+\frac{m}{\epsilon}\right),
   $$
   *where the right-hand side is $0$ when $\epsilon = 0$.*
2. *(Vector-field form for any traceless rank-2 matrix)* *Let $M_0 \in \mathbb R^{2\times 2}$ satisfy $\operatorname{tr}(M_0) = 0$, $|M_0|_F = 1$, and $|\det M_0| = \lambda^2 \ge \gamma > 0$ (with $\gamma \le 1/2$). Then there exists $P \in GL_2(\mathbb R)$ with $|\det P| = 1$ and $\|P\|_{\mathrm{op}}, \|P^{-1}\|_{\mathrm{op}} \le \frac{2}{\sqrt{\gamma}}$ such that $P^{-1} M_0 P = \lambda N_0$ with $N_0 \in \left\{\begin{pmatrix}1&0\\0&-1\end{pmatrix},\ \begin{pmatrix}0&-1\\1&0\end{pmatrix}\right\}$. Moreover, if $v \in C^\infty(\Omega;\mathbb R^2)$ on an open neighborhood $\Omega \supset y_0 + P(B_{4\rho}(0))$ ($\rho > 0$) satisfies $Dv(z) = f(z) M_0 + E(z)$ with $f(z) \ge 0$ real-valued, and we put $m := \int_{y_0 + P(B_{4\rho}(0))} f(z)\,dz$ and $e := \int_{y_0 + P(B_{4\rho}(0))} |E(z)|_F\,dz$, then there exists a smooth real-valued function $\phi$ on $y_0 + P(B_{2\rho}(0))$ such that*
   $$
   \|\phi\|_{L^\infty(y_0 + P(B_{2\rho}(0)))} \ \le\ \frac{1}{4\rho^2}\left(m + \frac{4}{\gamma^{3/2}} e\right)
   $$
   *and*
   $$
   \int_{y_0 + P(B_\rho(0))} |f(z) - \phi(z)|\,dz \ \le\ \frac{580}{\gamma^{3/2}}\,e\left(1 + \log^+\frac{m}{e}\right).
   $$

*Proof.*
**Part 1.** Fix smooth radial cutoffs $\chi \in C_c^\infty(B_2(0))$ ($0\le\chi\le 1$, $\chi\equiv 1$ on $B_{3/2}(0)$, $|\nabla\chi|\le 3$, so $|\partial_z\chi| = |\partial_{\bar z}\chi| \le \frac32$) and $\eta \in C_c^\infty(B_1(0))$ ($0\le\eta\le 1$, $\eta\equiv 1$ on $B_{1/2}(0)$, $|\nabla\eta|\le 3$, so $|\partial_{\bar z}\eta|\le \frac32$).
Since $w \in C^\infty(B_2(0))$, $\partial_z(f + E_1) = \partial_z\partial_{\bar z} w = \partial_{\bar z}\partial_z w = \partial_{\bar z} E_2$ on $B_2(0)$. Multiplying by $\chi$ gives, on all of $\mathbb C$,
$$
\partial_z\big(\chi(f + E_1)\big) = \partial_{\bar z}(\chi E_2) + (\partial_z\chi)(f + E_1) - (\partial_{\bar z}\chi) E_2.
$$
Convolving with $K(z) = \frac{1}{\pi\bar z}$ and applying Lemma 2.1(1) yields, on all of $\mathbb C$,
$$
\chi(f + E_1) = Z + \Phi, \qquad Z := T(\chi E_2), \qquad \Phi := K * \big((\partial_z\chi)(f + E_1) - (\partial_{\bar z}\chi) E_2\big).
$$
For every $z\in B_1(0)$ and every $\zeta \in \operatorname{supp}(\nabla\chi) \subset B_2(0)\setminus B_{3/2}(0)$, we have $|z - \zeta| \ge \frac12$, so $|K(z - \zeta)| \le \frac{2}{\pi}$; hence $\Phi$ is smooth on $B_1(0)$ and satisfies
$$
\|\Phi\|_{L^\infty(B_1(0))} \le \frac{2}{\pi}\cdot\frac{3}{2}\big(\|f\|_{L^1(B_2)} + \|E_1\|_{L^1(B_2)} + \|E_2\|_{L^1(B_2)}\big) \le m + \epsilon =: M_\Phi.
$$
Set $\phi := \operatorname{Re}\Phi$ on $B_1(0)$, so $\|\phi\|_{L^\infty(B_1)}\le M_\Phi$. On $B_1(0)$, $\chi\equiv 1$ and $f$ is real, so
$$
g := f - \phi = \operatorname{Re} Z - \operatorname{Re} E_1.
$$
If $\epsilon = 0$, then $E_1 = E_2 = 0$ on $B_2(0)$, so $Z\equiv 0$ and $f\equiv\phi$ on $B_1(0)$. Assume now $\epsilon > 0$. By Lemma 2.1(2), $\|T\eta\|_{L^\infty(\mathbb C)} \le 6\|\partial_{\bar z}\eta\|_{L^\infty} \le 9$, so
$$
\left|\int_{B_1(0)} \eta(z) g(z)\,dz\right|
\le \left|\int_{\mathbb C} (T\eta)(\chi E_2)\right| + \int_{B_1(0)} |E_1|
\le 9\|E_2\|_{L^1(B_2)} + \|E_1\|_{L^1(B_2)} \le 9\epsilon.
$$
Write $g = g_+ - g_-$ with $g_\pm := \max(0, \pm g)$. Since $f \ge 0$, we have $g = f - \phi \ge -M_\Phi$ on $B_1(0)$, whence $0 \le g_- \le \min(M_\Phi, |E_1| + |Z|) \le |E_1| + \min(|Z|, M_\Phi)$ on $B_1(0)$. Using Lemma 2.1(3) (with $\| \chi E_2 \|_{L^1} \le \epsilon$) and splitting layer-cake integration at $\lambda_0 := \min(M_\Phi, \epsilon) > 0$,
$$
\int_{B_1(0)} \min(|Z(z)|, M_\Phi)\,dz
= \int_0^{M_\Phi} |\{z\in B_1(0) : |Z(z)| > \lambda\}|\,d\lambda
\le \pi\lambda_0 + \int_{\lambda_0}^{M_\Phi} \frac{63\epsilon}{\lambda}\,d\lambda
\le \pi\epsilon + 63\epsilon\log^+\frac{M_\Phi}{\epsilon}.
$$
Since $M_\Phi = m + \epsilon$, we have $\log^+\frac{m+\epsilon}{\epsilon} \le \log 2 + \log^+\frac{m}{\epsilon} \le 1 + \log^+\frac{m}{\epsilon}$ (whether $m\ge\epsilon$ or $m<\epsilon$). Therefore
$$
\int_{B_1(0)} g_-\,dz \le \|E_1\|_{L^1(B_2)} + \pi\epsilon + 63\epsilon\left(1 + \log^+\frac{m}{\epsilon}\right) \le 68\epsilon + 63\epsilon\log^+\frac{m}{\epsilon}.
$$
Finally, $\int_{B_1} \eta g_+ = \int_{B_1}\eta g_- + \int_{B_1}\eta g \le \int_{B_1} g_- + 9\epsilon$, so
$$
\int_{B_{1/2}(0)} |f - \phi|\,dz \le \int_{B_1(0)} \eta(g_+ + g_-)\,dz \le 2\int_{B_1(0)} g_-\,dz + 9\epsilon \le 145\epsilon\left(1 + \log^+\frac{m}{\epsilon}\right).
$$

**Part 2.** Write $M_0 = \begin{pmatrix} a & b \\ c & -a \end{pmatrix}$ with $2a^2 + b^2 + c^2 = 1$ and $\det M_0 = -(a^2 + bc)$. Note $2\lambda^2 = 2|a^2 + bc| \le 2a^2 + b^2 + c^2 = 1$, so $\sqrt{\gamma} \le \lambda \le 1/\sqrt{2}$.
- *Case A ($\det M_0 = -\lambda^2 < 0$):* $M_0$ has real eigenvalues $\pm\lambda$. Pick a unit eigenvector $v_1$ with $M_0 v_1 = \lambda v_1$, let $v_1^\perp$ complete an oriented orthonormal basis $R = [v_1, v_1^\perp] \in SO(2)$, so $R^T M_0 R = \begin{pmatrix}\lambda & s \\ 0 & -\lambda\end{pmatrix}$ with $2\lambda^2 + s^2 = 1$ ($|s|\le 1$). Setting $S := \begin{pmatrix}1 & -s/(2\lambda)\\ 0 & 1\end{pmatrix} \in SL_2(\mathbb R)$ and $P := R S \in SL_2(\mathbb R)$ gives $P^{-1} M_0 P = \lambda\begin{pmatrix}1&0\\0&-1\end{pmatrix}$ and $\|P\|_{\mathrm{op}} = \|P^{-1}\|_{\mathrm{op}} \le |S|_F = \sqrt{2 + s^2/(4\lambda^2)} \le \frac{2}{\lambda} \le \frac{2}{\sqrt{\gamma}}$.
- *Case B ($\det M_0 = +\lambda^2 > 0$):* By Cayley–Hamilton, $M_0^2 = -\lambda^2 I$. Since $-bc = a^2 + \lambda^2 \ge \lambda^2$, $b$ and $c$ have opposite signs and $|c - b| = |c| + |b| \ge 2\sqrt{|bc|} \ge 2\lambda$. For $e_\theta = (\cos\theta, \sin\theta)$, the average of $\det[e_\theta, M_0 e_\theta] = c\cos^2\theta - b\sin^2\theta - 2a\cos\theta\sin\theta$ over $[0,2\pi)$ is $\frac{c-b}{2}$, so there exists a unit vector $v_1$ with $|\det[v_1, M_0 v_1]| \ge \lambda$. Put $\sigma := \operatorname{sgn}(\det[v_1, M_0 v_1]) \in \{\pm 1\}$, $v_2 := \frac{\sigma}{\lambda} M_0 v_1$, and $D := \det[v_1, v_2] = \frac{|\det[v_1, M_0 v_1]|}{\lambda} \ge 1$. Then $M_0 v_1 = \sigma\lambda v_2$ and $M_0 v_2 = -\sigma\lambda v_1$. Setting $P_0 := D^{-1/2}[v_1, v_2] \in SL_2(\mathbb R)$ and $P := P_0 \operatorname{diag}(1, \sigma)$ gives $|\det P| = 1$, $P^{-1} M_0 P = \lambda\begin{pmatrix}0&-1\\1&0\end{pmatrix}$, and $\|P\|_{\mathrm{op}} = \|P^{-1}\|_{\mathrm{op}} \le |P|_F = D^{-1/2}\sqrt{|v_1|^2 + |v_2|^2} \le \sqrt{1 + 1/\lambda^2} \le \frac{\sqrt{2}}{\lambda} \le \frac{2}{\sqrt{\gamma}}$.

Now define $\tilde v(\tilde z) := P^{-1} v(y_0 + P\tilde z)$ on $B_{4\rho}(0)$, so $D_{\tilde z}\tilde v(\tilde z) = \tilde f(\tilde z) N_0 + \tilde E(\tilde z)$ with $\tilde f(\tilde z) := \lambda f(y_0 + P\tilde z) \ge 0$ and $\tilde E(\tilde z) := P^{-1} E(y_0 + P\tilde z) P$, satisfying $|\tilde E|_F \le \|P^{-1}\|_{\mathrm{op}}\|P\|_{\mathrm{op}}|E|_F \le \frac{4}{\gamma}|E|_F$. Define $\tilde w := \tilde v_1 + i\tilde v_2$ in Case A and $\tilde w := \tilde v_2 + i\tilde v_1$ in Case B; in both cases direct calculation gives $\partial_{\bar\zeta}\tilde w = \tilde f + E_1$ and $\partial_\zeta\tilde w = E_2$ with $|E_1|^2 + |E_2|^2 = \frac12|\tilde E|_F^2$, hence $|E_1| + |E_2| \le |\tilde E|_F \le \frac{4}{\gamma}|E|_F$.
Rescale via $\hat w(\zeta) := \frac{1}{2\rho}\tilde w(2\rho\zeta)$ on $B_2(0)$, so $\hat m = \frac{1}{4\rho^2}\int_{B_{4\rho}(0)}\tilde f = \frac{\lambda m}{4\rho^2}$ (since $|\det P| = 1$) and $\hat\epsilon = \frac{1}{4\rho^2}\int_{B_{4\rho}(0)}(|E_1|+|E_2|) \le \frac{e}{\rho^2\gamma}$. Applying Part 1 to $\hat w$ yields $\hat\phi$ on $B_1(0)$, and setting $\phi(z) := \frac{1}{\lambda}\hat\phi(\frac{P^{-1}(z - y_0)}{2\rho})$ on $y_0 + P(B_{2\rho}(0))$ gives
$$
\|\phi\|_{L^\infty} \le \frac{1}{\lambda}(\hat m + \hat\epsilon) \le \frac{1}{4\rho^2}\left(m + \frac{4}{\lambda\gamma}e\right) \le \frac{1}{4\rho^2}\left(m + \frac{4}{\gamma^{3/2}} e\right)
$$
and (using that $u \mapsto u(1 + \log^+(A/u))$ is increasing on $(0,\infty)$ and $\lambda\gamma/4 \le 1$)
$$
\int_{y_0 + P(B_\rho(0))} |f - \phi|\,dz = \frac{4\rho^2}{\lambda}\int_{B_{1/2}(0)}|\tilde f(2\rho\zeta) - \hat\phi(\zeta)|\,d\zeta
\le \frac{4\rho^2}{\lambda}\cdot 145\,\hat\epsilon\left(1 + \log^+\frac{\hat m}{\hat\epsilon}\right)
\le \frac{580}{\gamma^{3/2}}\,e\left(1 + \log^+\frac{m}{e}\right). \qquad \square
$$

---

#### Lemma 2.3 (Quantized rank-one approximation of near-degenerate traceless matrices)
*Let $U \in \mathbb R^{2\times 2}$ satisfy $\operatorname{tr}(U) = 0$, $|U|_F = 1$, and $|\det U| < \gamma \le 1/4$. Let $Q \ge 4$ be an integer, and for $q = 1, \dots, Q$ set $\theta_q := \frac{\pi q}{Q}$, $a_q := (\cos\theta_q, \sin\theta_q)$, and $n_q := (-\sin\theta_q, \cos\theta_q)$. Then there exist $q \in \{1,\dots,Q\}$ and $\iota \in \{-1,+1\}$ such that*
$$
\big|U - \iota\,a_q\otimes n_q\big|_F \ \le\ 6\gamma + \frac{2\pi}{Q}.
$$

*Proof.* Write the singular value decomposition $U = \sigma_1 u_1\otimes v_1 + \sigma_2 u_2\otimes v_2$ with $\sigma_1 \ge \sigma_2 \ge 0$, $\sigma_1^2 + \sigma_2^2 = 1$, and $\sigma_1\sigma_2 = |\det U| < \gamma$. Since $\sigma_1 \ge 1/\sqrt{2}$, we have $\sigma_2 < \sqrt{2}\,\gamma$ and $1 - \sigma_1 = \sigma_2^2/(1+\sigma_1) \le 2\gamma^2 \le \gamma/2$, so $|U - u_1\otimes v_1|_F \le (1-\sigma_1) + \sigma_2 < 2\gamma$. From $0 = \operatorname{tr}(U) = \sigma_1(u_1\cdot v_1) + \sigma_2(u_2\cdot v_2)$ we get $|u_1\cdot v_1| \le \sigma_2/\sigma_1 < 2\gamma \le 1/2$. Setting $\tilde v_1 := v_1 - (u_1\cdot v_1)u_1$ and $n := \tilde v_1/|\tilde v_1|$ gives $n\perp u_1$ and $|v_1 - n| \le |u_1\cdot v_1| + (1 - \sqrt{1 - (u_1\cdot v_1)^2}) \le 2\gamma + 4\gamma^2 \le 3\gamma$, whence $|U - u_1\otimes n|_F < 5\gamma$. Writing $u_1 = \iota_1(\cos\theta,\sin\theta)$ and $n = \iota_2(-\sin\theta,\cos\theta)$ with $\iota_1,\iota_2\in\{\pm 1\}$ and $\theta\in[0,\pi)$, pick $q\in\{1,\dots,Q\}$ minimizing the distance mod $\pi$ between $\theta$ and $\theta_q$ (at most $\frac{\pi}{2Q}$; note $a(\theta+\pi)\otimes n(\theta+\pi) = a(\theta)\otimes n(\theta)$). Setting $\iota = \iota_1\iota_2$ gives $|u_1\otimes n - \iota a_q\otimes n_q|_F \le \frac{\pi}{Q}$, and the triangle inequality completes the proof. $\square$

---

#### Lemma 2.4 (Explicit 2D Sobolev–Poincaré inequality on $\mathbb T^2$)
*For every smooth vector field $b : \mathbb T^2 \to \mathbb R^2$ with $\int_{\mathbb T^2} b(x)\,dx = 0$,*
$$
\|b\|_{L^2(\mathbb T^2)} \ \le\ \sqrt{2}\,\|D_x b\|_{L^1(\mathbb T^2)}.
$$

*Proof.* For any smooth scalar $f : \mathbb T^2 \to \mathbb R$ with $\int_{\mathbb T^2} f = 0$, define $g_1(x_2) := \int_{\mathbb T} |\partial_1 f(s, x_2)|\,ds$ and $g_2(x_1) := \int_{\mathbb T} |\partial_2 f(x_1, t)|\,dt$, so $\int_{\mathbb T} g_1 = \|\partial_1 f\|_{L^1}$ and $\int_{\mathbb T} g_2 = \|\partial_2 f\|_{L^1}$. For every $(x_1,x_2),(y_1,y_2)\in\mathbb T^2$, the fundamental theorem of calculus gives $|f(x_1,x_2) - f(y_1,x_2)| \le g_1(x_2)$ and $|f(y_1,x_2) - f(y_1,y_2)| \le g_2(y_1)$. Integrating over $(y_1,y_2)\in\mathbb T^2$ and using $\int f = 0$ yields $|f(x_1,x_2)| \le g_1(x_2) + \|\partial_2 f\|_{L^1}$, and symmetrically $|f(x_1,x_2)| \le g_2(x_1) + \|\partial_1 f\|_{L^1}$. Multiplying these two bounds and integrating over $(x_1,x_2)\in\mathbb T^2$ gives
$$
\|f\|_{L^2(\mathbb T^2)}^2 \le \big(\|\partial_1 f\|_{L^1} + \|\partial_2 f\|_{L^1}\big)^2 \le 2\|Df\|_{L^1(\mathbb T^2)}^2.
$$
Summing over the two components $f = b_1, b_2$ and applying Minkowski's integral inequality ($\big(\|Db_1\|_{L^1}^2 + \|Db_2\|_{L^1}^2\big)^{1/2} \le \int_{\mathbb T^2}\big(|\nabla b_1|^2 + |\nabla b_2|^2\big)^{1/2} = \|D_x b\|_{L^1}$) gives $\|b\|_{L^2}^2 \le 2(\|Db_1\|_{L^1}^2 + \|Db_2\|_{L^1}^2) \le 2\|D_x b\|_{L^1}^2$. $\square$

---

### 2.2 Explicit Lower Bound for All Smooth Divergence-Free Flows [PROVED]

Define the base-$2$ tower function $\operatorname{tow}_2(0) := 1$, $\operatorname{tow}_2(m+1) := 2^{\operatorname{tow}_2(m)}$ for integers $m \ge 0$, and the iterated logarithm $\log^*(x) := \min\{m \ge 0 : \operatorname{tow}_2(m) \ge x\}$ for $x \ge 1$.

**Theorem 2.5 (Explicit lower bound for all smooth divergence-free flows — Q1).** *For every $\varepsilon \in (0, 1/4)$ and every smooth divergence-free velocity field $b$ on $[0,1]\times\mathbb T^2$ whose flow $X_t$ makes $X_1(A_1)$ $\frac14$-mixed at scale $\varepsilon$,*
$$
\operatorname{cost}(b) \ =\ \int_0^1\int_{\mathbb T^2}|D_x b(t,z)|\,dz\,dt \ \ge\ 10^{-7}\,\big(\log^*(1/\varepsilon)\big)^{1/48} - 1.
$$
*In particular, $M(\varepsilon) \ge c_0 \big(\log^*(1/\varepsilon)\big)^{1/48}$ for an explicit absolute constant $c_0 > 0$ and all $\varepsilon \in (0, 1/4)$.*

*Proof.*
Let $b$ be a smooth divergence-free velocity field on $[0,1]\times\mathbb T^2$ with $\operatorname{cost}(b) = M_0$, such that $X_1(A_1)$ is $\frac14$-mixed at scale $\varepsilon \in (0, 1/4)$.

**Step 1 (Mean removal, time uniformization, and smooth extension to $\mathbb R$; updated 2026-11-26 13:25 EST after `referee.md` Entry 1, item 6).**
1. Subtract the spatial mean $\bar v(t) := \int_{\mathbb T^2} b(t,z)\,dz$: setting $c(t) := \int_0^t \bar v(s)\,ds$, the translated velocity $\hat b(t,z) := b(t, z + c(t)) - \bar v(t)$ is smooth, divergence-free, has spatial mean zero and identical cost $M_0$, and its flow $\tilde X_t(x) = X_t(x) - c(t)$ makes $\tilde X_1(A_1)$ $\frac14$-mixed at scale $\varepsilon$.
2. Define the smooth strictly positive density $\rho(r) := \frac12 + \int_{\mathbb T^2}\sqrt{|D_x\hat b(r,z)|_F^2 + \frac14}\,dz$, its total integral $D := \int_0^1 \rho(r)\,dr \in [1, M_0 + 1]$ (since $\sqrt{a^2 + \frac14} \le a + \frac12$ and $\sqrt{a^2 + \frac14} \ge \max(a, \frac12)$), and the smooth diffeomorphism $s(t) := D^{-1}\int_0^t \rho(r)\,dr$ of $[0,1]$. Fix a smooth nondecreasing function $\alpha : [0,1]\to[0,1]$ identically $0$ on $[0, 1/8]$, identically $1$ on $[7/8, 1]$, with $0\le \alpha'\le 2$. Reparametrizing time by $t(\tilde s) := s^{-1}(\alpha(\tilde s))$ and extending by $0$ outside $(0,1)$ produces a velocity field (still denoted $b$) in $C_c^\infty((0,1)\times\mathbb T^2;\mathbb R^2)$ (supported in $[1/8, 7/8]\times\mathbb T^2$) with flow $X_t$ such that:
   - $\operatorname{div} b(t,\cdot) \equiv 0$, $\int_{\mathbb T^2} b(t,x)\,dx \equiv 0$, and $\int_{\mathbb R} \|D_x b(t)\|_{L^1}\,dt = M_0$;
   - $\|D_x b(\tilde s,\cdot)\|_{L^1(\mathbb T^2)} = \frac{\alpha'(\tilde s)}{s'(t(\tilde s))}\|D_x\hat b(t(\tilde s))\|_{L^1} \le 2 D \le M_1 := 2(M_0 + 1)$ for **every** $\tilde s\in\mathbb R$, and hence $\|b(t,\cdot)\|_{L^2(\mathbb T^2)} \le \sqrt{2}\,M_1$ for every $t\in\mathbb R$ by Lemma 2.4;
   - $u(t,x) := \mathbf 1_{X_t(A_1)}(x) \in \{0,1\}$ solves $\partial_t u + \operatorname{div}(b u) = 0$ in $\mathcal D'(\mathbb R\times\mathbb T^2)$, with $u(t,\cdot) = \mathbf 1_{A_1}$ for $t \le 0$ and $u(t,\cdot) = \mathbf 1_{X_1(A_1)}$ for $t \ge 1$.

**Step 2 (Heat kernels, joint monotonicity, and explicit parameters).**
Denote the 1D heat kernel on $\mathbb R$ and the 2D periodic heat kernel on $\mathbb T^2$ by
$$
p_s^{(1D)}(t) := \frac{1}{\sqrt{4\pi s}} e^{-t^2/(4s)}, \qquad
p_s^{(2D)}(x) := \sum_{n\in\mathbb Z^2} G_s(x - n), \qquad G_s(y) := \frac{1}{4\pi s} e^{-|y|^2/(4s)} \quad (s > 0).
$$
Recall the exact integrals:
- $\int_{\mathbb R} |t|\,p_s^{(1D)}(t)\,dt = \frac{2}{\sqrt{\pi}}\sqrt{s}$, $\int_{\mathbb R} |\partial_t p_s^{(1D)}(t)|\,dt = \frac{1}{\sqrt{\pi s}}$, and $\int_{|t| > a} p_s^{(1D)}(t)\,dt \le e^{-a^2/(4s)}$;
- $\int_{\mathbb R^2} |y|\,G_s(y)\,dy = \sqrt{\pi s}$, $\|\nabla p_s^{(2D)}\|_{L^1(\mathbb T^2)} \le \|\nabla G_s\|_{L^1(\mathbb R^2)} = \frac{\sqrt{\pi}}{2\sqrt{s}} < \frac{1}{\sqrt{s}}$, and for any $R > 0$, $\int_{[-1/2,1/2)^2\setminus B_R(0)} p_s^{(2D)}(y)\,dy \le \int_{\mathbb R^2\setminus B_R(0)} G_s(y)\,dy = e^{-R^2/(4s)}$.

For any $\tau, \sigma > 0$, define the space-time mollified gradient norm
$$
\mathcal M(\tau, \sigma) := \int_{\mathbb R}\int_{\mathbb T^2} \big|\big(D_x b *_t p_{\tau^2}^{(1D)} *_x p_{\sigma^2}^{(2D)}\big)(t,x)\big|_F\,dx\,dt.
$$
By the semigroup property $p_{s_1} = p_{s_2} * p_{s_1 - s_2}$ ($s_1 \ge s_2 > 0$) and Young's inequality,
$$
0 \ \le\ \mathcal M(\tau_1, \sigma_1) \ \le\ \mathcal M(\tau_2, \sigma_2) \ \le\ M_0 \ \le\ M_1 \qquad \text{whenever }\tau_1 \ge \tau_2 > 0,\ \sigma_1 \ge \sigma_2 > 0.
\tag{2.1}
$$
Similarly, writing $u_s(t,\cdot) := u(t,\cdot) *_x p_{s^2}^{(2D)}$, Plancherel on $\mathbb T^2$ and $(a - b)^2 \le a^2 - b^2$ for $0 \le b \le a$ give, for any $0 < s_2 \le s_1$,
$$
\int_{-1}^2 \|u_{s_2}(t) - u_{s_1}(t)\|_{L^2(\mathbb T^2)}^2\,dt \ \le\ \int_{-1}^2 \big(\|u_{s_2}(t)\|_{L^2(\mathbb T^2)}^2 - \|u_{s_1}(t)\|_{L^2(\mathbb T^2)}^2\big)\,dt.
\tag{2.2}
$$
Moreover, for every $t\in[-1,2]$, $0 \le \|u_s(t)\|_{L^2}^2 \le \int u_s(t) = \frac12$, so $\int_{-1}^2 \|u_s(t)\|_{L^2}^2\,dt \in [0, 3/2]$.

Now fix the following $M_1$-dependent constants (note $M_1 \ge 2$):
$$
K := \lceil 10^4 M_1 \rceil, \qquad
Q := \lceil 10^6 K M_1 \rceil, \qquad
\gamma := \frac{1}{10^6 K M_1},
$$
$$
R_0 := 2\sqrt{\log\big(10^6 (Q+1) K M_1\big)}, \qquad
J := \lceil 10^{280} M_1^{48} \rceil.
$$
Note that $10 \le R_0$, $\gamma \le 10^{-10}$, $K \le 2\cdot 10^4 M_1$, $Q + 1 \le 3\cdot 10^{10} M_1^2$, $(R_0 + 2)^2 / 3 \le 0.48 R_0^2 < \frac12 R_0^2$, so
$$
e^{-R_0^2 / 4} = \frac{1}{10^6 (Q+1) K M_1}, \qquad
e^{(R_0 + 2)^2 / 3} \le e^{R_0^2 / 2} = \big(10^6 (Q+1) K M_1\big)^2 \le 10^{42} M_1^8.
\tag{2.3}
$$

Fix an even smooth bump $\eta_1 \in C_c^\infty((-1/2, 1/2))$ with $\eta_1 \ge 0$, $\int\eta_1 = 1$, and $\int|\eta'_1| \le 6$ (e.g. mollify $2\mathbf 1_{[-1/4,1/4]}$ at radius $1/8$). Define the isotropic mollifier $\phi^{(0)}(z) := \eta_1(z_1)\eta_1(z_2)$ and, for $q = 1,\dots,Q$ ($\theta_q = \pi q/Q$, $a_q = (\cos\theta_q,\sin\theta_q)$, $n_q = (-\sin\theta_q,\cos\theta_q)$), the anisotropic mollifiers
$$
\phi^{(q)}(z) := K\,\eta_1\big(K(z\cdot n_q)\big)\,\eta_1(z\cdot a_q), \qquad \phi_\delta^{(q)}(z) := \delta^{-2}\phi^{(q)}(z/\delta).
$$
Each $\phi^{(q)}$ ($0\le q\le Q$) is nonnegative, supported in $B_1(0)$, integrates to $1$, satisfies $\|\nabla\phi^{(q)}\|_{L^1} \le 12 K$ (and $\le 12$ for $q=0$), satisfies $\int |(Bz)\cdot\nabla\phi^{(q)}(z)|\,dz \le 12 K |B|_F$ for every $B\in\mathbb R^{2\times 2}$ (and $\le 12|B|_F$ for $q=0$), and for $q\ge 1$ and $\iota\in\{\pm 1\}$ satisfies
$$
\int_{\mathbb R^2} |((\iota a_q\otimes n_q)z)\cdot\nabla\phi^{(q)}(z)|\,dz
= \left(\int |u|\,K\eta_1(Ku)\,du\right)\left(\int |\eta'_1(v)|\,dv\right) \le \frac{1}{2K}\cdot 6 = \frac{3}{K}.
\tag{2.4}
$$

**Step 3 (Nested scale tower and pigeonhole selection).**
Define the outer scale sequence $\{(\tau_k, \sigma_k)\}_{k=0}^J$ inductively. Set
$$
\sigma_0 := \tau_0 := \frac{1}{1000(R_0 + 2)}, \qquad C_{\mathrm{step}} := 10^6 (Q+1) K M_1.
$$
Given $(\tau_k, \sigma_k)$ for $k \in \{0,\dots,J-1\}$, define
$$
D_k := (Q+1)\left(\frac{3}{\tau_k} + \frac{8 M_1}{\sigma_k} + 100\right) + \frac{10^6 M_1 (R_0+2)^2}{\gamma^{5/2} \sigma_k^2}, \qquad
B_k := \lceil 10^4 D_k \rceil, \qquad N_k := B_k^2,
$$
define the inner scale chain $s_{k,0} := \sigma_k$ and $s_{k,j+1} := \frac{s_{k,j}}{B_k C_{\mathrm{step}}}$ for $j = 0,\dots,N_k - 1$, and set
$$
\sigma_{k+1} := \frac{s_{k, N_k}}{10^6 (Q+1) K M_1}, \qquad \tau_{k+1} := \frac{s_{k, N_k}^2}{10^6 (Q+1) K M_1^2}.
$$
We claim that $32\varepsilon > \sigma_J$. Suppose for contradiction that $32\varepsilon \le \sigma_J$.

By (2.1), $\sum_{k=0}^{J-1}\big(\mathcal M(\tau_{k+1},\sigma_{k+1}) - \mathcal M(\tau_k,\sigma_k)\big) \le M_1$, so there exists $k^* \in \{0,\dots,J-1\}$ with
$$
\mathcal M(\tau_{k^*+1}, \sigma_{k^*+1}) - \mathcal M(\tau_{k^*}, \sigma_{k^*}) \ \le\ \frac{M_1}{J}.
$$
Fix this $k^*$ and write $\sigma := \sigma_{k^*}$, $\tau := \tau_{k^*}$, $\sigma' := \sigma_{k^*+1}$, $B := B_{k^*}$, $N := N_{k^*}$. By (2.2), $\sum_{j=0}^{N-1}\int_{-1}^2 \|u_{s_{k^*, j+1}} - u_{s_{k^*, j}}\|_{L^2}^2\,dt \le \frac32$, so there exists $j^* \in \{0,\dots,N-1\}$ with
$$
\int_{-1}^2 \|u_{s_{k^*, j^*+1}}(t) - u_{s_{k^*, j^*}}(t)\|_{L^2(\mathbb T^2)}^2\,dt \ \le\ \frac{3}{2 N}.
\tag{2.5}
$$
Set $s_{\mathrm{hi}} := s_{k^*, j^*}$, $\delta := s_{\mathrm{hi}} / B$, $R := s_{k^*, j^*+1} = \delta / C_{\mathrm{step}}$, and $\tau_{\mathrm{in}} := \frac{\delta R}{10^6 (Q+1) K M_1^2}$. Observe that:
- $32\varepsilon \le \sigma_J \le \sigma' < s_{k^*, N} \le R < \delta < s_{\mathrm{hi}} \le \sigma \le \sigma_0$;
- $\tau_{k^*+1} \le \tau_{\mathrm{in}} \le \frac{\delta}{10^6} < \frac{\tau}{2}$ (since $B \ge 3\cdot 10^4/\tau$ gives $\delta \le \sigma/B < \tau/30000$) and $\sigma' < \frac{\sigma}{2}$;
- $\delta \le \frac{\sigma}{B} \le \min\!\left(\frac{\gamma}{32}\sigma,\ \frac{\sigma}{10 R_0}\right)$ (since $B \ge 10^{10} \gamma^{-5/2}$ and $B \ge 10^{10} (R_0+2)^2$);
- by (2.1), $\mathcal M(\tau_{\mathrm{in}}, \sigma') - \mathcal M(\tau, \sigma) \le \mathcal M(\tau_{k^*+1}, \sigma') - \mathcal M(\tau, \sigma) \le \frac{M_1}{J}$.

**Step 4 (Space-time directional alignment and smoothed partition of unity).**
Put $A_{\mathrm{fine}} := D_x b *_t p_{\tau_{\mathrm{in}}^2}^{(1D)} *_x p_{\sigma'^2}^{(2D)}$ and $\bar A := D_x b *_t p_{\tau^2}^{(1D)} *_x p_{\sigma^2}^{(2D)}$, so $\bar A = A_{\mathrm{fine}} *_{t,x} \Psi$ where $\Psi(s, y) := p_{\tau^2 - \tau_{\mathrm{in}}^2}^{(1D)}(s)\,p_{\sigma^2 - \sigma'^2}^{(2D)}(y)$. Define $U(t,x) := \bar A(t,x)/|\bar A(t,x)|_F$ where $\bar A(t,x) \ne 0$, and $U(t,x) := 0$ where $\bar A(t,x) = 0$. For $(t,x),(s,y)\in\mathbb R\times\mathbb T^2$, set
$$
f_{t,x}(s,y) := \langle A_{\mathrm{fine}}(t-s, x-y), U(t,x)\rangle_+ \ge 0, \qquad
E_{t,x}(s,y) := A_{\mathrm{fine}}(t-s, x-y) - f_{t,x}(s,y) U(t,x).
$$
For any matrix $A$ and any matrix $U$ with $|U|_F \in \{0,1\}$, one has $|A - \langle A, U\rangle_+ U|_F \le |A|_F$ and $|A - \langle A, U\rangle_+ U|_F^2 \le 2|A|_F(|A|_F - \langle A, U\rangle)$ (splitting into $\langle A, U\rangle \ge 0$ and $\langle A, U\rangle < 0$). Applying Cauchy–Schwarz over $\mathbb R\times\mathbb T^2\times\mathbb R\times\mathbb T^2$ with measure $\Psi(s,y)\,ds\,dy\,dt\,dx$ and using $\iint \langle A_{\mathrm{fine}}(t-s,x-y), U(t,x)\rangle\Psi(s,y)\,ds\,dy = |\bar A(t,x)|_F$ gives
$$
\iiiint |E_{t,x}(s,y)|_F\,\Psi(s,y)\,ds\,dy\,dt\,dx
\le \sqrt{2\mathcal M(\tau_{\mathrm{in}},\sigma')\big(\mathcal M(\tau_{\mathrm{in}},\sigma') - \mathcal M(\tau,\sigma)\big)}
\le \frac{\sqrt{2}\,M_1}{\sqrt{J}}.
\tag{2.6}
$$

Partition $\mathbb R\times\mathbb T^2$ into disjoint Borel sets:
- $S_{\mathrm{zero}} := \{\bar A = 0\}$;
- $S_{\mathrm{r2}} := \{\bar A \ne 0 \text{ and } |\det U| \ge \gamma\}$;
- on $S_{\mathrm{r1}} := \{\bar A \ne 0 \text{ and } |\det U| < \gamma\}$, let $q^*(t,x) \in \{1,\dots,Q\}$ be the least index minimizing $\min_{\iota\in\{\pm 1\}} |U(t,x) - \iota a_q\otimes n_q|_F$ (at most $6\gamma + 2\pi/Q$ by Lemma 2.3), and put $S_q := \{(t,x)\in S_{\mathrm{r1}} : q^*(t,x) = q\}$.

Set $\zeta_0 := \mathbf 1_{S_{\mathrm{zero}}\cup S_{\mathrm{r2}}}$, $\zeta_q := \mathbf 1_{S_q}$ ($q=1,\dots,Q$), and define the smooth partition of unity $\tilde\zeta_q := \zeta_q *_{t,x} \Psi$ on $\mathbb R\times\mathbb T^2$. Then $\tilde\zeta_q \ge 0$, $\sum_{q=0}^Q \tilde\zeta_q \equiv 1$, and (since $\tau^2 - \tau_{\mathrm{in}}^2 \ge \frac34\tau^2$ and $\sigma^2 - \sigma'^2 \ge \frac34\sigma^2$)
$$
\|\partial_t\tilde\zeta_q\|_{L^\infty} \le \|\partial_t p_{\tau^2 - \tau_{\mathrm{in}}^2}^{(1D)}\|_{L^1} \le \frac{1}{\tau}, \qquad
\|\nabla_x\tilde\zeta_q\|_{L^\infty} \le \|\nabla_x p_{\sigma^2 - \sigma'^2}^{(2D)}\|_{L^1} \le \frac{2}{\sigma}.
\tag{2.7}
$$

**Step 5 (Smoothed continuity equation and energy identity).**
Put $v := u *_x p_{R^2}^{(2D)}$, $w := v *_t p_{\tau_{\mathrm{in}}^2}^{(1D)}$, $\bar b := b *_t p_{\tau_{\mathrm{in}}^2}^{(1D)}$, and $w_\delta^{(q)} := w *_x \phi_\delta^{(q)}$ ($0\le q\le Q$). Convolving $\partial_t u + \operatorname{div}(b u) = 0$ first with $p_{R^2}^{(2D)}$ in $x$ and then with $p_{\tau_{\mathrm{in}}^2}^{(1D)}$ in $t$ yields
$$
\partial_t v + \operatorname{div}(b v) = \operatorname{div} E_R, \qquad E_R := b (u *_x p_{R^2}^{(2D)}) - (b u)*_x p_{R^2}^{(2D)},
$$
$$
\partial_t w + \operatorname{div}(\bar b\, w) = \operatorname{div} G, \qquad G := E_R *_t p_{\tau_{\mathrm{in}}^2}^{(1D)} + H, \qquad H := \bar b\,w - (b v)*_t p_{\tau_{\mathrm{in}}^2}^{(1D)}.
$$
We bound $\|G\|_{L^1(\mathbb R\times\mathbb T^2)}$:
- $E_R(t,\cdot)\equiv 0$ outside $(0,1)$, and for $t\in(0,1)$, $\|E_R(t)\|_{L^1} \le (\int_{\mathbb R^2}|y|G_{R^2}(y)\,dy)\|D_x b(t)\|_{L^1} \le \sqrt{\pi} R M_1$, so $\|E_R *_t p_{\tau_{\mathrm{in}}^2}^{(1D)}\|_{L^1(\mathbb R\times\mathbb T^2)} \le 2 R M_1$.
- Since $\partial_t v = -(b u)*_x \nabla p_{R^2}^{(2D)}$, for all $\eta\in\mathbb R$ we have $\|\partial_t v(\eta)\|_{L^2} \le \|b(\eta)\|_{L^2}\|\nabla p_{R^2}^{(2D)}\|_{L^1} \le \frac{\sqrt{2}\,M_1}{R}$. Writing $H(t,x) = \iint_{\mathbb R^2} p_{\tau_{\mathrm{in}}^2}^{(1D)}(t-s)\,p_{\tau_{\mathrm{in}}^2}^{(1D)}(t-r)\,b(s,x)\big(v(r,x) - v(s,x)\big)\,dr\,ds$, using $b(s,\cdot)\equiv 0$ for $s\notin(0,1)$, applying Cauchy–Schwarz in $x$ ($\|b(s)\|_{L^2}\|v(r)-v(s)\|_{L^2} \le \frac{2 M_1^2}{R}|r-s|$) together with $|r - s| \le |r - t| + |t - s|$, and integrating over $t\in\mathbb R$, $s\in(0,1)$, and $r\in\mathbb R$ gives
  $$
  \|H\|_{L^1(\mathbb R\times\mathbb T^2)} \le \frac{2 M_1^2}{R}\cdot 2\int_{\mathbb R}|u|\,p_{\tau_{\mathrm{in}}^2}^{(1D)}(u)\,du = \frac{8 M_1^2 \tau_{\mathrm{in}}}{\sqrt{\pi} R} \le \frac{5 M_1^2 \tau_{\mathrm{in}}}{R}.
  $$
Thus $\|G\|_{L^1(\mathbb R\times\mathbb T^2)} \le 2 R M_1 + \frac{5 M_1^2 \tau_{\mathrm{in}}}{R}$.

Next, convolving $\partial_t w + \operatorname{div}(\bar b\,w) = \operatorname{div} G$ in $x$ with $\phi_\delta^{(q)}$ and multiplying by $2 w_\delta^{(q)}$ (using $\operatorname{div}\bar b = 0$) gives
$$
\partial_t\big(w_\delta^{(q)}\big)^2 + \operatorname{div}\big(\bar b\,(w_\delta^{(q)})^2\big) = 2 w_\delta^{(q)}\Big(r_{\phi^{(q)},\delta}(\bar b, w) + \operatorname{div}(G *_x \phi_\delta^{(q)})\Big),
$$
where
$$
r_{\phi^{(q)},\delta}(\tilde b, w)(t',z) := \int_{\mathbb R^2}\frac{\tilde b(t',z) - \tilde b(t', z - \delta y)}{\delta}\cdot\nabla\phi^{(q)}(y)\,w(t', z - \delta y)\,dy
$$
for any divergence-free $\tilde b$. Multiplying by $\tilde\zeta_q(t',z)$, summing over $q = 0,\dots,Q$, integrating over $(t',z) \in [-1/2, 3/2]\times\mathbb T^2$, and using $\sum_q \partial_{t'}\tilde\zeta_q \equiv 0$, $\sum_q \nabla_z\tilde\zeta_q \equiv 0$ to subtract $w^2$ inside the switching term yields
$$
\mathrm{LHS} := \sum_{q=0}^Q \int_{\mathbb T^2}\left[\tilde\zeta_q(-1/2,z)\big(w_\delta^{(q)}(-1/2,z)\big)^2 - \tilde\zeta_q(3/2,z)\big(w_\delta^{(q)}(3/2,z)\big)^2\right]dz
$$
$$
= -\sum_{q=0}^Q \int_{-1/2}^{3/2}\int_{\mathbb T^2} (\partial_{t'}\tilde\zeta_q + \bar b\cdot\nabla_z\tilde\zeta_q)\Big(\big(w_\delta^{(q)}\big)^2 - w^2\Big)\,dz\,dt'
- 2\sum_{q=0}^Q \int_{-1/2}^{3/2}\int_{\mathbb T^2} \tilde\zeta_q\,w_\delta^{(q)}\Big(r_{\phi^{(q)},\delta}(\bar b, w) + \operatorname{div}(G *_x \phi_\delta^{(q)})\Big)\,dz\,dt'.
\tag{2.8}
$$

**Step 6 (Lower bound on LHS and $L^2$-oscillation bound on $w$).**
First, for any $y \in B_\delta(0)$, splitting $s$ at $|s| \le 1/2$ vs. $|s| > 1/2$ (tail $\le e^{-1/(16\tau_{\mathrm{in}}^2)}$) and splitting $u_R = u_{s_{\mathrm{hi}}} + (u_R - u_{s_{\mathrm{hi}}})$ on $[-1,2]$ gives, via $\|\nabla_x u_{s_{\mathrm{hi}}}(t)\|_{L^2} \le \frac{1}{\sqrt{2}\,s_{\mathrm{hi}}}$ and (2.5),
$$
\|w(\cdot,\cdot - y) - w(\cdot,\cdot)\|_{L^2([-1/2,3/2]\times\mathbb T^2)}
\le \frac{\sqrt{3}\,\delta}{s_{\mathrm{hi}}} + 2\sqrt{\frac{3}{2N}} + 2 e^{-1/(16\tau_{\mathrm{in}}^2)}
\le \frac{6}{B}
\tag{2.9}
$$
(using $\delta/s_{\mathrm{hi}} = 1/B$, $N = B^2$, and $2 e^{-1/(16\tau_{\mathrm{in}}^2)} \le 32\tau_{\mathrm{in}}^2 \le 1/B$). By Minkowski's inequality, $\|w_\delta^{(q)} - w\|_{L^2([-1/2,3/2]\times\mathbb T^2)} \le 6/B$ for every $q = 0,\dots,Q$.

Now lower-bound $\mathrm{LHS}$ in (2.8):
- *At $t' = -1/2$:* Since $v(s) = u_R(0)$ for $s \le 0$ and $\int_0^\infty p_{\tau_{\mathrm{in}}^2}^{(1D)}(-1/2 - s)\,ds \le e^{-1/(16\tau_{\mathrm{in}}^2)} < 10^{-6}$, we have $\|w(-1/2) - u_R(0)\|_{L^\infty} < 10^{-6}$. For every $z \in A_1$ with $\operatorname{dist}(z, \partial A_1) > \frac{1}{100}$ (measure $0.48$) and every $y\in B_\delta(z)$, $\operatorname{dist}(y,\partial A_1) > \frac{1}{200}$ (since $\delta < 10^{-4}$), so $u_R(0, y) \ge 1 - e^{-1/(160000 R^2)} > 1 - 10^{-6}$, hence $w_\delta^{(q)}(-1/2, z) > 1 - 2\cdot 10^{-6}$ for every $q$. Thus the $t' = -1/2$ term is at least $0.48(1 - 2\cdot 10^{-6})^2 > 0.45$.
- *At $t' = 3/2$ (corrected 2026-11-26 13:25 EST after `referee.md` Entry 1, item 10):* Since $v(s) = u_R(1)$ for $s \ge 1$, the Gaussian tail bound gives $\|w(3/2) - u_R(1)\|_{L^\infty} \le e^{-1/(16\tau_{\mathrm{in}}^2)} \le 16\tau_{\mathrm{in}}^2 \le \frac{1}{2B}$ (since $\tau_{\mathrm{in}} < \delta = s_{\mathrm{hi}}/B \le \frac{1}{1000 B}$), which is also $< 10^{-6}$. Since $X_1(A_1)$ is $\frac14$-mixed at scale $\varepsilon$, $f_\varepsilon := u(1) * (\mathbf 1_{B_\varepsilon}/|B_\varepsilon|) \in [\frac14, \frac34]$ everywhere, and $\|p_{R^2}^{(2D)} - (\mathbf 1_{B_\varepsilon}/|B_\varepsilon|)*p_{R^2}^{(2D)}\|_{L^1} \le \varepsilon\|\nabla p_{R^2}^{(2D)}\|_{L^1} < \frac{\varepsilon}{R} \le \frac{1}{32}$ (as $R \ge 32\varepsilon$). Hence $u_R(1) \in [\frac{7}{32}, \frac{25}{32}]$ everywhere, so $w_\delta^{(q)}(3/2, z) \in [a, 1 - a]$ with $a := \frac{7}{32} - 10^{-6}$ for every $q$ and $z$. Using $x^2 \le x - a(1-a)$ on $[a, 1-a]$,
  $$
  \sum_{q=0}^Q \int_{\mathbb T^2}\tilde\zeta_q(3/2,z)\big(w_\delta^{(q)}(3/2,z)\big)^2\,dz
  \le \int_{\mathbb T^2} w(3/2,z)\,dz + \sum_{q=0}^Q \|w_\delta^{(q)}(3/2) - w(3/2)\|_{L^2(\mathbb T^2)} - a(1-a).
  $$
  Because $u(t) \equiv u(1)$ on $[1,2]$, (2.5) gives $\|u_R(1) - u_{s_{\mathrm{hi}}}(1)\|_{L^2(\mathbb T^2)} \le \sqrt{3/(2N)} = \frac{\sqrt{3/2}}{B}$. Splitting $w(3/2) = u_{s_{\mathrm{hi}}}(1) + (u_R(1) - u_{s_{\mathrm{hi}}}(1)) + (w(3/2) - u_R(1))$ gives, for every $y\in B_\delta(0)$,
  $$
  \|w(3/2,\cdot - y) - w(3/2,\cdot)\|_{L^2(\mathbb T^2)} \le \frac{\delta}{\sqrt{2}\,s_{\mathrm{hi}}} + 2\sqrt{\frac{3}{2N}} + 2\cdot\frac{1}{2B} \le \frac{5}{B},
  $$
  and hence $\|w_\delta^{(q)}(3/2) - w(3/2)\|_{L^2(\mathbb T^2)} \le \frac{5}{B}$ for every $q=0,\dots,Q$. Since $B \ge 10^4 D_{k^*} \ge 10^6(Q+1)$ and $\int w(3/2) = \frac12$, the $t' = 3/2$ term is at most $0.5 + \frac{5(Q+1)}{B} - a(1-a) \le 0.5 + 5\cdot 10^{-6} - a(1-a) < 0.34$.

Hence $\mathrm{LHS} > 0.45 - 0.34 = 0.11 > \frac{1}{10}$.

**Step 7 (Upper bounds on all error terms on the right-hand side of (2.8)).**
1. *Switching term:* By (2.7), (2.9), $\|(w_\delta^{(q)})^2 - w^2\|_{L^2} \le 2\|w_\delta^{(q)} - w\|_{L^2}$, and $\|\bar b\|_{L^2([-1/2,3/2]\times\mathbb T^2)} \le 2 M_1$,
   $$
   |\mathrm{I}_{\mathrm{sw}}| \le (Q+1)\left(\frac{3}{\tau} + \frac{8 M_1}{\sigma}\right)\frac{6}{B} \le D_{k^*}\cdot\frac{6}{10^4 D_{k^*}} < 0.001.
   $$
2. *$G$-term:* Since $|2 w_\delta^{(q)}| \le 2$ and $\|\nabla\phi_\delta^{(q)}\|_{L^1} \le 12 K/\delta$,
   $$
   |\mathrm{I}_G| \le \frac{24(Q+1)K}{\delta}\left(2 R M_1 + \frac{5 M_1^2 \tau_{\mathrm{in}}}{R}\right) = \frac{168}{10^6} < 0.001.
   $$
3. *Regularizing $\bar b$ to $\bar b_{\sigma'} := \bar b *_x p_{\sigma'^2}^{(2D)}$ inside $r_{\phi^{(q)},\delta}$:* Since $\|\bar b - \bar b_{\sigma'}\|_{L^1(\mathbb R\times\mathbb T^2)} \le 2\sigma' M_1$,
   $$
   |\mathrm{I}_{\mathrm{reg}}| \le 2\sum_{q=0}^Q \frac{2\|\nabla\phi^{(q)}\|_{L^1}}{\delta}\|\bar b - \bar b_{\sigma'}\|_{L^1} \le \frac{96(Q+1)K M_1 \sigma'}{\delta} \le \frac{96}{10^6} < 0.001.
   $$
4. *Remaining commutator $\sum_{q=0}^Q 2\iint \tilde\zeta_q w_\delta^{(q)} r_{\phi^{(q)},\delta}(\bar b_{\sigma'}, w)$:*
   Using $\tilde\zeta_q(t',z) = \iint \zeta_q(t,x) p_{\tau^2-\tau_{\mathrm{in}}^2}^{(1D)}(t-t') p_{\sigma^2-\sigma'^2}^{(2D)}(x-z)\,dt\,dx$, by Tonelli's theorem its magnitude is at most
   $$
   2\sum_{q=0}^Q \iint_{\mathbb R\times\mathbb T^2} \zeta_q(t,x)\int_{-1/2}^{3/2} p_{\tau^2-\tau_{\mathrm{in}}^2}^{(1D)}(t-t') \int_{\mathbb T^2} p_{\sigma^2-\sigma'^2}^{(2D)}(x-z)\,\big|r_{\phi^{(q)},\delta}(\bar b_{\sigma'}, w)(t',z)\big|\,dz\,dt'\,dt\,dx.
   $$
   Split the $z$-integral into the Gaussian tail $\{d(x,z) > R_0\sigma\}$ and the core $\{d(x,z) \le R_0\sigma\}$.
   - *Tail ($d(x,z) > R_0\sigma$):* Integrating $(t,x)$ first uses $\int p_{\tau^2-\tau_{\mathrm{in}}^2}^{(1D)} = 1$, $\int_{d(x,z)>R_0\sigma} p_{\sigma^2-\sigma'^2}^{(2D)}(x-z)\,dx \le e^{-R_0^2/4}$, and $\iint |r_{\phi^{(q)},\delta}(\bar b_{\sigma'},w)|\,dz\,dt' \le 12 K M_1$ (by $\frac{\bar b_{\sigma'}(z)-\bar b_{\sigma'}(z-\delta y)}{\delta} = \int_0^1 A_{\mathrm{fine}}(z-s\delta y)y\,ds$), giving
     $$
     |\mathrm{I}_{\mathrm{tail}}| \le 24(Q+1) K M_1 e^{-R_0^2/4} = 24\cdot 10^{-6} < 0.001.
     $$
   - *Core comparison for $p_{\sigma^2-\sigma'^2}^{(2D)}$:* Let $t_0 := \sigma^2 - \sigma'^2 \in [\frac34\sigma^2, \sigma^2]$. Since $(R_0+2)\sigma \le 10^{-3}$, for every $u\in B_{(R_0+2)\sigma}(0)$ and every $n\in\mathbb Z^2\setminus\{0\}$ we have $|u - n| \ge \frac12$, so $\sum_{n\ne 0} G_{t_0}(u-n) \le \frac{1}{4\pi t_0}\sum_{n\ne 0} e^{-|n|^2/(16 t_0)} \le G_{t_0}(u)$, hence $G_{t_0}(u) \le p_{t_0}^{(2D)}(u) \le 2 G_{t_0}(u)$. In particular:
     - for $|u| \le R_0\sigma$ and $|h| \le \delta \le \frac{\sigma}{10 R_0}$, $p_{t_0}^{(2D)}(u) \le 2 G_{t_0}(u) \le 4 G_{t_0}(u+h) \le 4 p_{t_0}^{(2D)}(u+h)$;
     - for $|u| \le R_0\sigma$, $p_{t_0}^{(2D)}(u) \le \frac{2}{4\pi t_0} \le \frac{2}{3\pi\sigma^2}$;
     - for $|u| \le (R_0+2)\sigma$, $p_{t_0}^{(2D)}(u) \ge G_{t_0}(u) \ge \frac{1}{4\pi\sigma^2} e^{-(R_0+2)^2/3}$.
   - *Zero-set core ($S_{\mathrm{zero}}$):* Using the shift bound $p_{t_0}^{(2D)}(x-z) \le 4 p_{t_0}^{(2D)}(x - (z - s\delta y))$ and $\int |y||\nabla\phi^{(0)}(y)|\,dy \le 12$,
     $$
     |\mathrm{I}_{\mathrm{zero}}| \le 2\cdot 4\cdot 12 \iint_{S_{\mathrm{zero}}} (|A_{\mathrm{fine}}|_F *_{t,x} \Psi)\,dt\,dx
     = 96\iint_{S_{\mathrm{zero}}} \big(|A_{\mathrm{fine}}|_F *_{t,x} \Psi - |\bar A|_F\big)\,dt\,dx \le \frac{96 M_1}{J} < 0.001.
     $$
   - *Rank-1 core ($\bigcup_{q=1}^Q S_q$):* For $(t,x)\in S_q$, pick $\iota\in\{\pm 1\}$ with $|U(t,x) - \iota a_q\otimes n_q|_F \le 6\gamma + 2\pi/Q$. Writing $A_{\mathrm{fine}}(t', \zeta) = f_{t,x}(t-t',x-\zeta)(\iota a_q\otimes n_q) + \tilde E$, where $|\tilde E|_F \le |E_{t,x}|_F + (6\gamma + 2\pi/Q)|A_{\mathrm{fine}}|_F$, and applying (2.4) together with the shift bound $4$,
     $$
     |\mathrm{I}_{\mathrm{r1}}| \le 8\left[\frac{3}{K} M_1 + 12 K\left(6\gamma + \frac{2\pi}{Q}\right)M_1 + 12 K \frac{\sqrt{2}\,M_1}{\sqrt{J}}\right]
     \le 0.0024 + 0.002 + 0.001 < 0.006.
     $$
   - *Rank-2 core ($S_{\mathrm{r2}}$):* Fix $(t,x)\in S_{\mathrm{r2}}$ and $t'\in[-1/2,3/2]$, and apply Lemma 2.2(2) to $M_0 := U(t,x)$ ($|\det M_0|\ge\gamma$), obtaining $P\in GL_2(\mathbb R)$ with $|\det P|=1$ and $\|P\|_{\mathrm{op}},\|P^{-1}\|_{\mathrm{op}}\le 2/\sqrt{\gamma}$. Set $\sigma_1 := \frac{\sqrt{\gamma}}{8}\sigma$. Since $(R_0+2)\sigma \le 10^{-3}$, the ball $B_{(R_0+2)\sigma}(x)$ embeds isometrically in $\mathbb T^2$. Take all grid points $\tilde y_i \in (\frac{\sigma_1}{2}\mathbb Z)^2$ such that $B_{\sigma_1/2}(\tilde y_i)$ intersects $P^{-1}(B_{R_0\sigma}(0))$. Then:
     - $\{x + P(B_{\sigma_1/2}(\tilde y_i))\}_i$ covers $B_{R_0\sigma}(x)$;
     - for every $z \in x + P(B_{\sigma_1/2}(\tilde y_i))$ and $|s\delta y| \le \delta \le \frac{\gamma}{32}\sigma$, $|P^{-1}(s\delta y)| \le \frac{2}{\sqrt{\gamma}}\delta \le \frac{\sigma_1}{2}$, so $z - s\delta y \in x + P(B_{\sigma_1}(\tilde y_i))$;
     - every enlarged ellipse $x + P(B_{4\sigma_1}(\tilde y_i))$ lies inside $B_{(R_0+2)\sigma}(x)$ (since $\|P\|_{\mathrm{op}}\cdot \frac{9}{2}\sigma_1 \le \frac{9}{8}\sigma < 2\sigma$), and every point of $\mathbb R^2$ lies in at most $315$ balls $B_{4\sigma_1}(\tilde y_i)$ (packing squares of area $\sigma_1^2/4$ inside $B_{5\sigma_1}$).

     On each ellipse $x + P(B_{\sigma_1}(\tilde y_i))$, Lemma 2.2(2) (with $\rho = \sigma_1$, $m_i := \int_{x+P(B_{4\sigma_1}(\tilde y_i))} f_{t,x} \le M_1$, $e_i := \int_{x+P(B_{4\sigma_1}(\tilde y_i))} |E_{t,x}|_F \le M_1$) yields $\phi_i$ with
     $$
     \|\phi_i\|_{L^\infty(x + P(B_{\sigma_1}(\tilde y_i)))} \le \frac{16}{\gamma\sigma^2}\left(M_1 + \frac{4}{\gamma^{3/2}} M_1\right) \le \frac{80 M_1}{\gamma^{5/2}\sigma^2},
     $$
     $$
     \int_{x+P(B_{\sigma_1}(\tilde y_i))} |f_{t,x} - \phi_i|\,d\zeta \le \frac{580}{\gamma^{3/2}}\,e_i\left(1 + \log^+\frac{m_i}{e_i}\right).
     $$
     Because $\operatorname{div}\bar b_{\sigma'} = 0$, we have $\int \frac{\bar b_{\sigma'}(z)-\bar b_{\sigma'}(z-\delta y)}{\delta}\cdot\nabla\phi^{(0)}(y)\,dy = 0$, so we may replace $w(t', z - \delta y)$ by $w(t', z - \delta y) - w(t', z)$ in $r_{\phi^{(0)},\delta}(\bar b_{\sigma'}, w)(t',z)$. Splitting $A_{\mathrm{fine}} = \phi_i M_0 + (f_{t,x} - \phi_i) M_0 + E_{t,x}$ on $x + P(B_{\sigma_1/2}(\tilde y_i))$ and using $p_{t_0}^{(2D)}(x-z) \le \frac{2}{3\pi\sigma^2}$:
     - *Bounded piece ($\phi_i M_0$):* Summing over $i$ (overlap $\le 315$) and integrating over $(t,x)\in S_{\mathrm{r2}}$ ($\int p_{\tau^2-\tau_{\mathrm{in}}^2}^{(1D)}\,dt = 1$ and $\int \mathbf 1_{d(x,z)\le(R_0+2)\sigma}\,dx = \pi(R_0+2)^2\sigma^2$) gives, using Cauchy–Schwarz in $(t',z)$ and (2.9),
       $$
       |\mathrm{I}_{\mathrm{r2,bdd}}| \le 2\cdot\frac{2}{3\pi\sigma^2}\cdot 315\cdot 12\cdot\frac{80 M_1}{\gamma^{5/2}\sigma^2}\cdot \pi(R_0+2)^2\sigma^2 \cdot \sqrt{2}\cdot\frac{6}{B}
       \le \frac{10^6 M_1(R_0+2)^2}{\gamma^{5/2}\sigma^2}\cdot\frac{6}{B} \le \frac{6}{10^4} < 0.001.
       $$
     - *Scheffé error piece ($(f_{t,x}-\phi_i)M_0 + E_{t,x}$; corrected 2026-11-26 13:25 EST after `referee.md` Entry 1, item 12):* Define $\tilde F(e, m) := e\big(1 + \log(1 + m/e)\big)$ for $e > 0, m \ge 0$, extended continuously by $\tilde F(0, m) := 0$. Since $\varphi(r) := 1 + \log(1 + r)$ is concave and increasing on $[0,\infty)$, its perspective $\tilde F(e,m) = e\,\varphi(m/e)$ is jointly concave, positively $1$-homogeneous, and nondecreasing in each variable on $[0,\infty)^2$, and dominates $e(1 + \log^+(m/e)) \le \tilde F(e,m)$ (so $\int_{x+P(B_{\sigma_1}(\tilde y_i))}(|f_{t,x}-\phi_i| + |E_{t,x}|_F)\,d\zeta \le \frac{581}{\gamma^{3/2}}\tilde F(e_i, m_i)$). Using $|w(t',z-\delta y)-w(t',z)|\le 1$, superadditivity $\sum_i \tilde F(e_i, m_i) \le \tilde F(\sum_i e_i, \sum_i m_i)$, overlap $\le 315$, the lower bound $1 \le 4\pi\sigma^2 e^{(R_0+2)^2/3} p_{t_0}^{(2D)}(x-\zeta)$ on $B_{(R_0+2)\sigma}(x)$, positive $1$-homogeneity, and Jensen's inequality on the finite measure $d\mu := p_{\tau^2-\tau_{\mathrm{in}}^2}^{(1D)}(t-t')\,dt'\,dt\,dx$ over $S_{\mathrm{r2}}\times[-1/2,3/2]$ (noting $\mu(S_{\mathrm{r2}}\times[-1/2,3/2]) \le 2$, $\int \tilde m\,d\mu \le M_1$, and $\int \tilde e\,d\mu \le \sqrt{2}\,M_1/\sqrt{J}$), together with (2.3), (2.6), $\gamma^{-3/2} \le 3\cdot 10^{15} M_1^3$, and $\frac{\sqrt{2}(1+\log(1+\sqrt{J}/\sqrt{2}))}{\sqrt{J}} \le \frac{10}{J^{1/4}}$ for all $J\ge 1$,
       $$
       |\mathrm{I}_{\mathrm{r2,err}}| \le 2\cdot\frac{2}{3\pi\sigma^2}\cdot 12\cdot 315\cdot \frac{581}{\gamma^{3/2}}\cdot 4\pi\sigma^2 e^{(R_0+2)^2/3}\cdot \tilde F\!\left(\frac{\sqrt{2}\,M_1}{\sqrt{J}},\ M_1\right)
       $$
       $$
       \le 10^8 \gamma^{-3/2} e^{(R_0+2)^2/3} M_1 \cdot \frac{10}{J^{1/4}}
       \le 3\cdot 10^{66} M_1^{12}\cdot\frac{1}{10^{70} M_1^{12}} < 0.001.
       $$

Summing all bounds on the right-hand side of (2.8) gives $|\mathrm{RHS}| < 0.001\times 7 + 0.006 = 0.013 < 0.10 < \mathrm{LHS}$, a contradiction. Hence $32\varepsilon > \sigma_J$.

**Step 8 (Explicit tower bound on $1/\sigma_J$).**
Put $y_k := \min(\tau_k, \sigma_k)$ and $W_k := \log_2(1/y_k) \ge 10$. From our definitions,
$$
D_k \le \frac{10^{36} M_1^7}{y_k^2}, \qquad B_k \le \frac{10^{41} M_1^7}{y_k^2}, \qquad N_k \le \frac{10^{82} M_1^{14}}{y_k^4}, \qquad B_k C_{\mathrm{step}} \le \frac{10^{62} M_1^{11}}{y_k^2},
$$
so $1/s_{k,N_k} \le y_k^{-1}(10^{62} M_1^{11}/y_k^2)^{10^{82} M_1^{14}/y_k^4}$ and $1/y_{k+1} \le 10^{21} M_1^5 / s_{k,N_k}^2$. Taking $\log_2$ and setting $A_0 := 10^{100} M_1^{15}$ gives $W_{k+1} \le A_0 \cdot 2^{5 W_k}$ for all $k\ge 0$. Set $U_k := \max(W_k, \log_2 A_0) + 1$, so $U_{k+1} \le 2^{6 U_k} + \log_2 A_0 + 1$. Since $W_0 = \log_2(1000(R_0+2)) \le \log_2 A_0$, we have $6 U_0 \le 6(\log_2 A_0 + 2) \le 10^4 M_1$, so $m_0 := \max(3, \log^*(6 U_0))$ satisfies $m_0 \le 10^4 M_1 \le J$ and $6 U_0 \le \operatorname{tow}_2(m_0)$. By induction, if $6 U_k \le \operatorname{tow}_2(m)$ with $m \ge 3$ (so $\operatorname{tow}_2(m) \ge 16$), then
$$
6 U_{k+1} \le 6\big(2^{\operatorname{tow}_2(m)} + \operatorname{tow}_2(m)\big) \le 12\cdot 2^{\operatorname{tow}_2(m)} \le 2^{\operatorname{tow}_2(m) + 4} \le 2^{2^{\operatorname{tow}_2(m)}} = \operatorname{tow}_2(m+2).
$$
Thus $\log_2(32/\sigma_J) \le 5 + W_J \le 6 U_J \le \operatorname{tow}_2(m_0 + 2J) \le \operatorname{tow}_2(3J)$. Since $1/\varepsilon < 32/\sigma_J \le 2^{\operatorname{tow}_2(3J)} = \operatorname{tow}_2(3J+1)$, we obtain
$$
\log^*(1/\varepsilon) \ \le\ 3 J + 1 \ \le\ 4\cdot 10^{280} M_1^{48}.
$$
Substituting $M_1 = 2(\operatorname{cost}(b) + 1)$ and noting $2\cdot (4\cdot 10^{280})^{1/48} < 2\cdot 10^6 < 10^7$ yields $\operatorname{cost}(b) + 1 \ge 10^{-7}(\log^*(1/\varepsilon))^{1/48}$. Finally, Proposition 1.2 Step 1 of `earlier/research.md` gives $\operatorname{cost}(b) \ge c_1 > 0$ uniformly for all $\varepsilon \in (0, 1/4)$, which absorbs the $-1$ offset into a smaller positive constant $c_0$. $\square$

---

### 2.3 Numerical Verification of Lemmas 2.2(1)–(2) [NUMERICAL]

We tested both parts of Lemma 2.2 numerically in `scripts/test_rank2_scheffe.c` (compiled and run with `clang -O2`, $256\times 256$ periodic FFT grid on $[-4,4]^2$):
1. **$SL_2$ conjugation (Lemma 2.2(2)):** Across $5000$ random unit traceless $2\times 2$ matrices (both hyperbolic and elliptic), the maximum conjugation error was $7.08\times 10^{-14}$ and $\max |P|_F\sqrt{|\det M_0|} = 1.0000 \le 2.0$.
2. **Quantitative Rank-2 Scheffé Lemma (Lemma 2.2(1)):** On five smooth test fields $w$ (affine + localized bump, vortex spike of radius $0.1$, rank-1 strip of width $0.08$, anti-holomorphic + oscillatory perturbation, and multi-spike perturbation), the $L^\infty$ bound $\|\Phi\|_{L^\infty(B_1)} \le m + \epsilon$ held in every case, and the ratio $\frac{\|f - \operatorname{Re}\Phi\|_{L^1(B_{1/2})}}{145\epsilon(1 + \log^+(m/\epsilon))}$ stayed in $[0.0000, 0.0017]$.

---

## 3. Q2: Extending the Discrete Model to Richer Classes of Moves (2026-11-26 12:55 EST)

We systematically examine the four extensions listed in Q2 of `brief.md`.

### 3.1 Non-Axis-Parallel Rectangle Turns, Rotated Squares, Small-Disk Rotations, and General Convex Bi-Lipschitz Domains + Vertical Shears [PROVED]

Theorem 1.1 does not depend on rectangles being axis-parallel. It extends cleanly to arbitrary orientations, arbitrary rotations of small disks, and arbitrary bi-Lipschitz maps supported in injectively embedded convex domains.

**Theorem 3.1 (Convex bi-Lipschitz domains + vertical shears).** *Let $\kappa\in(0,1/2)$, $0\le\delta\le\kappa/8$, and $0<\varepsilon<\kappa/16$, with $K_\varepsilon := \lceil\log_2(1/\varepsilon)\rceil$. Let $F = f_N\circ\cdots\circ f_1$ be a finite composition of area-preserving bijections on $\mathbb T^2$ of two types:*
1. ***Type C ($i\in\mathcal C$):*** *area-preserving bi-Lipschitz maps $f_i$ fixing $\mathbb T^2\setminus\Omega_i$ pointwise, where $\Omega_i\subset\mathbb T^2$ is the injective projection of an open bounded convex set $\widehat\Omega_i\subset\mathbb R^2$ of Euclidean diameter $D_i := \operatorname{diam}(\widehat\Omega_i)$ and perimeter $P_i := \mathcal H^1(\partial\widehat\Omega_i) \le \pi D_i$. Charge $f_i$ by*
   $$
   c(f_i) := 8 D_i^2 + |\Omega_i|\log^+\operatorname{Lip}_d(f_i^{-1}|_{\Omega_i}),
   $$
   *where $\operatorname{Lip}_d(f_i^{-1}|_{\Omega_i}) := \sup_{z,w\in\Omega_i,\,z\ne w}\frac{d(f_i^{-1}z,f_i^{-1}w)}{d(z,w)}$ is taken in the torus distance $d$. Put $\widetilde A_C := \sum_{i\in\mathcal C} c(f_i)$ and $M_C := 1 + \sum_{i\in\mathcal C}|\Omega_i| \le 1 + \frac{1}{8}\widetilde A_C$.*
2. ***Type S ($j\in\mathcal S$):*** *vertical shears $(x,y)\mapsto(x, y + g_j(x)\bmod 1)$ with $g_j\in BV(\mathbb T)$ and total cost $A_S := \sum_{j\in\mathcal S}\operatorname{TV}(g_j)$.*

*Then for $\Psi := F^{-1}$ and any bounded-marginal measure $\pi$ supported off the measure-zero union of preimages of $\partial\Omega_i$ and shear discontinuity lines,*
$$
\iint_{\mathbb T^2\times\mathbb T^2}\log\frac{d_\varepsilon(\Psi u,\Psi v)}{d_\varepsilon(u,v)}\,d\pi(u,v)
\ \le\ \widetilde A_C + 2 M_C\left(1 + \log\!\left(1 + \frac{4(2+4K_\varepsilon)A_S}{M_C}\right)\right).
$$
*In particular, if $|F(A_1)\triangle E|\le\delta$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon < (\kappa/16)^2$, then $\widetilde A_C + A_S \ge c_\kappa L/\log L - 1$.*

*Special cases with $\operatorname{Lip}_d(f_i^{-1}|_{\Omega_i}) = 1$ (so $c(f_i) = 8 D_i^2$, matching the smooth realization cost $O(D_i^2)$):*
- *half-turns of injectively embedded rectangles at arbitrary angles $\theta_i\in[0,\pi)$ (since $z\mapsto 2c-z$ is a global isometry of $\mathbb T^2$);*
- *$\pm 90^\circ$ quarter-turns of injectively embedded squares at arbitrary angles $\theta_i\in[0,\pi)$ (since $z\mapsto c \pm J(z-c)$ is a global isometry of $\mathbb T^2$);*
- *arbitrary-angle rotations of open disks $B_{r_i}(c_i)$ of radius $r_i \le 1/4$ (since on $B_{1/4}(c_i)$ Euclidean distance equals torus distance $d$, so every rotation about $c_i$ is an exact $d$-isometry of $B_{r_i}(c_i)$).*

*(Relation to Hadžić–Seeger–Smart–Street [2018], `refs/hadzic-seeger-smart-street.pdf` Theorem 7.1: When $A_S = 0$ — no shears — Theorem 3.1 gives $\frac{\kappa}{16}\log\frac{\kappa}{16\varepsilon} \le \widetilde A_C + 2 M_C \le \frac54\widetilde A_C + 2$, recovering and extending Theorem 7.1 of Hadžić–Seeger–Smart–Street [2018] from $90^\circ$ rotations of axis-parallel squares to arbitrary convex bi-Lipschitz domains; see also Theorem 5.7 below for a direct Bianchini semi-norm extension that additionally tolerates small-cost shears and smooth divergence-free flows.)*

*Proof.* Steps 1, 2, 4, 5, and 6 of Theorem 1.1 (`earlier/research.md` §2.2) use only that each move in $\mathcal C$ preserves area and fixes $\mathbb T^2\setminus\Omega_i$ pointwise (so $x(u_k)$ is constant between visits to $\{\Omega_i\}$, and $\nu(\mathcal P) = 1 + \sum_{i\in\mathcal C}|\Omega_i| = M_C$). It remains only to check Step 3 for a single reversed move $\psi_i = f_{N+1-i}^{-1}$ supported in $\Omega_i$.
- Pairs with both points outside $\Omega_i$ contribute $0$; pairs with both points inside $\Omega_i$ contribute at most $|\Omega_i|\log^+\operatorname{Lip}_d(\psi_i|_{\Omega_i})$ through the first marginal of $\pi_{i-1}$.
- For a crossing pair ($z\in\Omega_i, w\notin\Omega_i$), let $\ell(z) := \operatorname{dist}_{\mathbb R^2}(\hat z, \partial\widehat\Omega_i)$ for the unique lift $\hat z\in\widehat\Omega_i$. By injectivity of $\widehat\Omega_i \to \mathbb T^2$, any torus geodesic from $z$ to $w$ lifts to a segment leaving $\widehat\Omega_i$, so $d(z,w) \ge \ell(z)$. Since $\psi_i(\Omega_i) = \Omega_i$, we have $d(\psi_i z, z) \le D_i$, so $\log^+\frac{d(\psi_i z, w)}{d(z, w)} \le \log(1 + \frac{D_i}{\ell(z)})$.
- Let $r_{\mathrm{in}} := \sup_{z\in\Omega_i}\ell(z) \le D_i/2$ be the inradius of $\widehat\Omega_i$. For $0 < s < r_{\mathrm{in}}$, the inner parallel set $\widehat\Omega_{i,s} := \{\hat z\in\widehat\Omega_i : \ell(\hat z) > s\}$ is convex and contained in $\widehat\Omega_i$, so its perimeter satisfies $\mathcal H^1(\partial\widehat\Omega_{i,s}) \le P_i \le \pi D_i$ (by Cauchy's perimeter monotonicity for nested convex sets and Barbier/Crofton's bound $P_i \le \pi D_i$). By the coarea formula applied to the $1$-Lipschitz function $\ell$ ($|\nabla\ell|=1$ a.e. in $\widehat\Omega_i$), $|\{\ell < t\}| = \int_0^t \mathcal H^1(\partial\widehat\Omega_{i,s})\,ds \le \pi D_i t$ for all $t\in(0, r_{\mathrm{in}}]$.
- Integrating by parts over both crossing orderings ($z\in\Omega_i, w\notin\Omega_i$ and vice versa), since $|\Omega_i| \le \pi D_i r_{\mathrm{in}}$ and $r_{\mathrm{in}}/D_i \le 1/2$,
  $$
  2\int_{\Omega_i}\log\!\left(1 + \frac{D_i}{\ell(z)}\right)dz
  = 2|\Omega_i|\log\!\left(1 + \frac{D_i}{r_{\mathrm{in}}}\right) + 2\int_0^{r_{\mathrm{in}}}\frac{D_i}{t(t+D_i)}|\{\ell < t\}|\,dt
  $$
  $$
  \le 2\pi D_i^2 \left[\frac{r_{\mathrm{in}}}{D_i}\log\!\left(1 + \frac{D_i}{r_{\mathrm{in}}}\right) + \log\!\left(1 + \frac{r_{\mathrm{in}}}{D_i}\right)\right]
  \le 2\pi D_i^2\left(\frac12\log 3 + \log\frac32\right) < 6 D_i^2 < 8 D_i^2,
  $$
  using that $v\mapsto v\log(1 + 1/v)$ is increasing on $(0, 1/2]$. Note also $|\Omega_i| \le \frac{\pi}{4} D_i^2 < D_i^2 \le \frac18 c(f_i)$, so $M_C \le 1 + \frac18\widetilde A_C$. $\square$

---

### 3.2 Small-Disk General Area-Preserving Maps Charged by Flow Cost (Q2, Item 4) [PROVED]

*(Updated 2026-11-26 13:25 EST after `referee.md` Entry 1, item 16, and extended with Proposition 3.2b.)*

What happens in the fourth model of Q2 — arbitrary smooth divergence-free flows supported in disks, charged by the cost of the cheapest smooth flow realizing them? We prove two complementary facts: (a) at fixed disk radius $r = 1/4$, this model is **equivalent up to an absolute constant factor to the full continuous mixing problem $M(\varepsilon)$ in the tolerant form of Theorem 1.1(2)** (where a negligible symmetric-difference error $|Y(A_1)\triangle X_1(A_1)| \to 0$ is allowed, since uniform closeness $Y \to X_1$ implies $|Y(A_1)\triangle X_1(A_1)|\to 0$ by smoothness of $\partial X_1(A_1)$); and (b) when all disks have small radius $r_k \le r_{\max} \le 1/4$, the total flow cost is bounded below by $\Omega(\kappa / r_{\max})$.

**Proposition 3.2 (Equivalence of the radius-$1/4$ disk-flow model to general smooth flows in tolerant form).** *There is an absolute constant $C_0 > 0$ such that for every smooth divergence-free velocity field $b$ on $[0,1]\times\mathbb T^2$ with $\int_{\mathbb T^2} b(t,z)\,dz \equiv 0$ and flow $X_t$, and every $\eta > 0$, there exists a finite composition $Y = \Phi_K\circ\cdots\circ\Phi_1$ where each $\Phi_k$ is the time-one map of a smooth divergence-free velocity field $v_k$ compactly supported in an open disk $B_{1/4}(c_k)\subset\mathbb T^2$, such that*
$$
\sup_{z\in\mathbb T^2} d\big(Y(z), X_1(z)\big) < \eta \qquad \text{and} \qquad \sum_{k=1}^K \operatorname{cost}(v_k) \ \le\ C_0\,\operatorname{cost}(b) + \eta.
$$
*(If $b$ has nonzero spatial mean, subtracting the mean leaves the mixing property invariant up to a rigid translation. Because $\partial X_1(A_1)$ is smooth, $\sup_z d(Y(z), X_1(z)) < \eta$ implies $|Y(A_1)\triangle X_1(A_1)| \to 0$ as $\eta \to 0$.)*

*Proof.* Let $c_1,\dots,c_{16}$ be the $4\times 4$ grid $(\frac{a}{4},\frac{b}{4}) \in \mathbb T^2$ ($a,b\in\{0,1,2,3\}$). Every point of $\mathbb T^2$ lies within distance $\frac{\sqrt{2}}{8} < \frac14$ of some $c_\alpha$, so there exists a fixed smooth partition of unity $\{\chi_\alpha\}_{\alpha=1}^{16}$ on $\mathbb T^2$ with $\operatorname{supp}(\chi_\alpha)\subset B_{1/4}(c_\alpha)$ and $\sum_{\alpha=1}^{16}\chi_\alpha \equiv 1$.
Since $\operatorname{div} b(t,\cdot) = 0$ and $\int_{\mathbb T^2} b(t,z)\,dz = 0$, for each $t\in[0,1]$ there is a unique smooth stream function $\psi(t,\cdot)\in C^\infty(\mathbb T^2)$ with $\int_{\mathbb T^2}\psi(t,z)\,dz = 0$ and $b(t,\cdot) = \nabla^\perp\psi(t,\cdot) = (-\partial_2\psi, \partial_1\psi)$, smoothly varying in $t$. Define
$$
b_\alpha(t,z) := \nabla^\perp\big(\chi_\alpha(z)\psi(t,z)\big) \qquad (\alpha = 1,\dots,16).
$$
Each $b_\alpha$ is smooth, divergence-free, compactly supported in $B_{1/4}(c_\alpha)$, and $\sum_{\alpha=1}^{16} b_\alpha = \nabla^\perp\psi = b$. By the product rule, $|D_x b_\alpha|_F = |D^2(\chi_\alpha\psi)|_F \le |D^2\psi|_F + 2|\nabla\chi_\alpha||\nabla\psi| + |D^2\chi_\alpha||\psi|$. Applying the 1D fundamental theorem of calculus on horizontal and vertical circles to any mean-zero smooth $f$ on $\mathbb T^2$ gives $\|f\|_{L^1(\mathbb T^2)} \le \|\partial_1 f\|_{L^1} + \|\partial_2 f\|_{L^1} \le \sqrt{2}\|Df\|_{L^1}$; applying this to each component of $\nabla\psi$ gives $\|\nabla\psi(t)\|_{L^1} \le \|\partial_1\psi\|_{L^1} + \|\partial_2\psi\|_{L^1} \le \sqrt{2}(\|D\partial_1\psi\|_{L^1} + \|D\partial_2\psi\|_{L^1}) \le 2\|D^2\psi(t)\|_{L^1} = 2\|D_x b(t)\|_{L^1}$, and applying it once more to $\psi$ gives $\|\psi(t)\|_{L^1} \le \sqrt{2}\|\nabla\psi(t)\|_{L^1} \le 2\sqrt{2}\|D_x b(t)\|_{L^1}$. Hence there is an absolute constant $C_0$ (depending only on the fixed cutoffs $\chi_\alpha$) such that
$$
\sum_{\alpha=1}^{16} \|D_x b_\alpha(t,\cdot)\|_{L^1(\mathbb T^2)} \ \le\ C_0\,\|D_x b(t,\cdot)\|_{L^1(\mathbb T^2)} \qquad \forall\, t\in[0,1].
$$

Now let $N \ge 1$ be an integer, set $h := 1/N$ and $t_j := j h$ ($j = 0,\dots,N-1$). For each $j$ and $\alpha$, let $\Phi_{j,\alpha}$ be the time-one map of the rescaled steady field $v_{j,\alpha}(s,z) := h\,b_\alpha(t_j, z)$ ($s\in[0,1]$), which is compactly supported in $B_{1/4}(c_\alpha)$ with $\operatorname{cost}(v_{j,\alpha}) = h\|D_x b_\alpha(t_j,\cdot)\|_{L^1}$. Let $S_j := \Phi_{j,16}\circ\cdots\circ\Phi_{j,1}$ and $Y^{(N)} := S_{N-1}\circ\cdots\circ S_0$.
Because $b$ and all $b_\alpha$ are smooth on $[0,1]\times\mathbb T^2$, let $M_\infty := \sup_{t,z,\alpha}(|b_\alpha| + |D_x b_\alpha| + |\partial_t b_\alpha|) + \sup_{t,z}(|b| + |D_x b| + |\partial_t b|)$. Standard Taylor expansion of ODEs over one step $h$ gives, uniformly in $z\in\mathbb T^2$ and $j$,
$$
d\big(S_j(z),\, z + h b(t_j, z)\big) \le C_1 h^2, \qquad d\big(X_{t_{j+1}}\circ X_{t_j}^{-1}(z),\, z + h b(t_j, z)\big) \le C_1 h^2,
$$
where $C_1$ depends on $M_\infty$, while $X_{t_{j+1}}\circ X_{t_j}^{-1}$ is $e^{h M_\infty}$-Lipschitz. By discrete Gronwall induction, $\sup_{z\in\mathbb T^2} d(Y^{(N)}(z), X_1(z)) \le 2 C_1 h\,e^{M_\infty} \to 0$ as $N\to\infty$. Meanwhile, by Riemann-sum convergence for the continuous functions $t\mapsto \|D_x b_\alpha(t,\cdot)\|_{L^1}$,
$$
\sum_{j=0}^{N-1}\sum_{\alpha=1}^{16} \operatorname{cost}(v_{j,\alpha})
= h\sum_{j=0}^{N-1}\sum_{\alpha=1}^{16} \|D_x b_\alpha(t_j,\cdot)\|_{L^1}
\ \xrightarrow[N\to\infty]{}\ \sum_{\alpha=1}^{16}\operatorname{cost}(b_\alpha) \le C_0\,\operatorname{cost}(b).
$$
Choosing $N$ sufficiently large gives both inequalities. $\square$

**Proposition 3.2b (Small-disk radius lower bound for Q2, item 4) [PROVED — 2026-11-26 13:25 EST].** *Let $Y = \Phi_K\circ\cdots\circ\Phi_1$ where each $\Phi_k$ is the time-one map of a smooth divergence-free velocity field $v_k$ compactly supported in an open disk $B_{r_k}(c_k)\subset\mathbb T^2$ with $0 < r_k \le 1/4$. Suppose $|Y(A_1)\triangle E| \le \delta \le \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon < 1/16$ ($\kappa\in(0,1/2)$). Then*
$$
\sum_{k=1}^K r_k\,\operatorname{cost}(v_k) \ \ge\ \int_{\mathbb T^2} d\big(Y(z), z\big)\,dz \ \ge\ \frac{3\kappa}{128}.
$$
*In particular, if $r_k \le r_{\max}$ for all $k$, then $\sum_{k=1}^K \operatorname{cost}(v_k) \ge \frac{3\kappa}{128\,r_{\max}}$ (so disks of radius $r_{\max} \le (\log L)/L$ already force flow cost $\Omega(L/\log L)$).*

*Proof.* For any $v\in C_c^\infty(B_r(c);\mathbb R^2)$ ($r \le 1/4$), integrating $\partial_1 v$ from both endpoints of the horizontal chord through $z = (z_1, z_2)\in B_r(c)$ (of length $\le 2r$) gives $2|v(z)| \le \int_{\{s : (s, z_2)\in B_r(c)\}} |\partial_1 v(s, z_2)|\,ds$; integrating over $z_1$ and then $z_2$ yields $\int_{B_r(c)}|v(z)|\,dz \le r\int_{B_r(c)}|Dv(z)|_F\,dz$. For each $k$, denoting the flow of $v_k$ by $\Phi_k^t$ and using area preservation,
$$
\int_{\mathbb T^2} d\big(\Phi_k(z), z\big)\,dz \le \int_{\mathbb T^2}\int_0^1 |v_k(t, \Phi_k^t(z))|\,dt\,dz = \int_0^1\int_{B_{r_k}(c_k)} |v_k(t,w)|\,dw\,dt \le r_k\,\operatorname{cost}(v_k).
$$
By the triangle inequality and area preservation of $\Phi_{k-1}\circ\cdots\circ\Phi_1$, $\int_{\mathbb T^2} d(Y(z), z)\,dz \le \sum_{k=1}^K r_k\,\operatorname{cost}(v_k)$.

For the lower bound, set $S_0 := \mathbb T\times[\frac{1}{16}, \frac{7}{16}]$, $S'_0 := \mathbb T\times[\frac{1}{8}, \frac{3}{8}]$ (area $\frac14$), $S_1 := \mathbb T\times[\frac{9}{16}, \frac{15}{16}]$, and $S'_1 := \mathbb T\times[\frac{5}{8}, \frac{7}{8}]$ (area $\frac14$). Since $\varepsilon < \frac{1}{16}$, $B_\varepsilon(x)\subset S_0$ for all $x\in S'_0$, so averaging $|B_\varepsilon(x)\cap E^c|/(\pi\varepsilon^2) \ge \kappa$ over $x\in S'_0$ yields
$$
\frac{\kappa}{4} = \kappa|S'_0| \le \int_{\mathbb T^2}\mathbf 1_{E^c}(w)\frac{|B_\varepsilon(w)\cap S'_0|}{\pi\varepsilon^2}\,dw \le |S_0\cap E^c|.
$$
Symmetrically $|S_1\cap E| \ge \frac{\kappa}{4}$. Since $S_0\cap S_1 = \emptyset$, the sets $S_0\cap (Y(A_1)\setminus E)$ and $S_1\cap (E\setminus Y(A_1))$ are disjoint subsets of $Y(A_1)\triangle E$, giving
$$
|S_0\cap Y(A_1)^c| + |S_1\cap Y(A_1)| \ge |S_0\cap E^c| + |S_1\cap E| - |Y(A_1)\triangle E| \ge \frac{\kappa}{2} - \delta \ge \frac{3\kappa}{8}.
$$
Every $w\in S_0\cap Y(A_1)^c$ has $Y^{-1}(w)\in A_1^c$ while $\operatorname{dist}(w, A_1^c)\ge \frac{1}{16}$, and every $w\in S_1\cap Y(A_1)$ has $Y^{-1}(w)\in A_1$ while $\operatorname{dist}(w, A_1)\ge \frac{1}{16}$. Hence $d(w, Y^{-1}(w))\ge\frac{1}{16}$ on $(S_0\cap Y(A_1)^c)\cup(S_1\cap Y(A_1))$, and area preservation of $Y$ yields $\int_{\mathbb T^2} d(Y(z), z)\,dz = \int_{\mathbb T^2} d(w, Y^{-1}(w))\,dw \ge \frac{1}{16}\cdot\frac{3\kappa}{8} = \frac{3\kappa}{128}$. $\square$

*Remark (what breaks in Theorem 1.1 for Q2, item 4).* Proposition 3.2 explains why Theorem 1.1 cannot directly extend to disk-supported maps charged by flow cost: (1) Step 5 fails because $N$ tiny-angle rotations supported in $B_{1/4}$ have total flow cost $O(1)$ while $\sum |B_{1/4}| = \frac{\pi}{16} N \to \infty$ (the visit count $M_C$ blows up); and (2) `[HEURISTIC]` Step 3 fails because a rescaled copy of `sweeping-parallel-bands` inside $B_r(c)$ of flow cost $a_i = C r^2 n$ is expected to achieve interior pair-stretching $\gtrsim r^2 n\log n \asymp a_i\log(a_i/r^2) \gg a_i$.

---

### 3.3 Arbitrary Rational-Direction Shears and $m$-Phase Alternating Directions + Convex Bi-Lipschitz Maps (Q2, Items 1–3) (2026-11-26 13:15 EST) [PROVED]

Any nonconstant periodic shear on $\mathbb T^2$ has the form
$$
S(z) = z + e\, G(k\cdot z) \bmod \mathbb Z^2,
$$
where $k \in \mathbb Z^2 \setminus \{0\}$ is a primitive integer vector, $e := \frac{k^\perp}{|k|}$ is a unit vector perpendicular to $k$, and $G : \mathbb T \to \mathbb R$ has bounded variation. When $G$ is smooth, the shear velocity field $b(z) = e\, G(k\cdot z)$ has Jacobian $D_x b(z) = G'(k\cdot z)\,(e\otimes k)$, whose Frobenius norm is $|k|\,|G'(k\cdot z)|$. Since $z\mapsto k\cdot z \bmod 1$ pushes Lebesgue measure on $\mathbb T^2$ forward to Lebesgue measure on $\mathbb T$, the exact $L^1(\mathbb T^2)$ cost of $S$ is $|k|\,\operatorname{TV}(G) = |k|\,|DG|(\mathbb T)$.

**Theorem 3.3 (Single arbitrary rational shear direction + convex bi-Lipschitz maps).** *Let $k \in \mathbb Z^2\setminus\{0\}$ be primitive and $e := k^\perp/|k|$. Let $\kappa\in(0,1/2)$, $0\le\delta\le\kappa/8$, and $0<\varepsilon<\kappa/16$, with $K_\varepsilon := \lceil\log_2(1/\varepsilon)\rceil$. Let $F = f_N\circ\cdots\circ f_1$ be a finite composition of Type C convex bi-Lipschitz maps ($i\in\mathcal C$, cost $\widetilde A_C = \sum_{i\in\mathcal C} c(f_i)$, $M_C = 1 + \sum_{i\in\mathcal C}|\Omega_i|$ as in Theorem 3.1) and rational-direction shears $f_j(z) = z + e\,G_j(k\cdot z)\bmod\mathbb Z^2$ ($j\in\mathcal S$) with total $L^1(\mathbb T^2)$ cost $A_S := \sum_{j\in\mathcal S} |k|\,\operatorname{TV}(G_j)$. Then for $\Psi := F^{-1}$ and any positive Borel measure $\pi$ supported off the measure-zero union of preimages of $\partial\Omega_i$ and shear discontinuity lines $\{k\cdot z \equiv s \bmod 1\}$, with both marginals $\le\mathrm{Leb}$,*
$$
\iint_{\mathbb T^2\times\mathbb T^2}\log\frac{d_\varepsilon(\Psi u,\Psi v)}{d_\varepsilon(u,v)}\,d\pi(u,v)
\ \le\ \widetilde A_C + 2 M_C\left(1 + \log\!\left(1 + \frac{4(2 + 4 K_\varepsilon) A_S}{M_C}\right)\right),
$$
*with constants completely independent of $k$.*

*Proof.* Follow Theorem 3.1 with $x(z) := k\cdot z \bmod 1 \in \mathbb T$ in place of the first coordinate. Every shear $f_j$ preserves $k\cdot z \bmod 1$ because $k\cdot e = 0$; hence between visits to $\{\Omega_i\}$, $s_r(u) := k\cdot u_{\tau_r(u)}\bmod 1$ is constant on $I_r(u)$. Define $\mu_I(J) := \sum_{j\in I\cap\mathcal S} |k|\,|DG_j|(J)$ for Borel $J\subset\mathbb T$, so $\mu_{\mathrm{all}}(\mathbb T) = A_S$.
On a pure-shear segment $T_a = \{t_a+1,\dots,t_{a+1}-1\}$ with constant coordinates $s_a := k\cdot u_{t_a}\bmod 1$ and $s'_a := k\cdot v_{t_a}\bmod 1$:
- Let $\hat u, \hat v\in\mathbb R^2$ be lifts of $u_{t_a}, v_{t_a}$ with $|\hat u - \hat v| = d(u_{t_a}, v_{t_a})$. Then $\delta_a := d_{\mathbb T}(s_a, s'_a) \le |k\cdot(\hat u - \hat v)| \le |k|\,d(u_{t_a}, v_{t_a}) \le |k|\,d_\varepsilon(u_{t_a}, v_{t_a})$.
- The net relative displacement along $e$ satisfies $\Delta_a := \big|\sum_{j\in T_a\cap\mathcal S}(G_j(s_a) - G_j(s'_a))\big| \le \frac{1}{|k|}\mu_{T_a}(\gamma_a)$ (where $\gamma_a\subset\mathbb T$ is a shortest open arc between $s_a$ and $s'_a$, empty if $\delta_a = 0$).
- Put $\tilde r_a := \max(\delta_a, \min(|k|\varepsilon, 1/4))$. Since $|k| \ge 1$, we have $\tilde r_a \in [\min(\varepsilon, 1/4), 1/2]$ and $\tilde r_a \le |k|\,d_\varepsilon(u_{t_a}, v_{t_a})$ (both when $|k|\varepsilon \le 1/4$ and when $|k|\varepsilon > 1/4$, since $d_\varepsilon(u_{t_a},v_{t_a}) \ge \varepsilon$ so $|k|d_\varepsilon \ge |k|\varepsilon > 1/4$).
- If $\tilde r_a \ge 1/4$, take $J = \mathbb T \in \mathcal D_0$ ($|J| = 1 \le 4\tilde r_a$). If $\tilde r_a < 1/4$, then $|k|\varepsilon < 1/4$, so $\tilde r_a \ge |k|\varepsilon \ge \varepsilon \ge 2^{-K_\varepsilon}$; picking $k_0 \in \{1,\dots,K_\varepsilon-1\}$ with $2^{-(k_0+2)} \le \tilde r_a < 2^{-(k_0+1)}$ gives $J\in\mathcal D_{k_0}\cup\mathcal D'_{k_0}$ containing $\{s_a, s'_a\}\cup\gamma_a$ with $|J| = 2^{-k_0} \le 4\tilde r_a$.
- In every case,
  $$
  \frac{\Delta_a}{d_\varepsilon(u_{t_a}, v_{t_a})} \ \le\ \frac{\frac{1}{|k|}\mu_{T_a}(J)}{\tilde r_a / |k|} \ \le\ 4\,\frac{\mu_{T_a}(J)}{|J|},
  $$
  where the factor $|k|$ cancels identically.
In Step 5 (checkpoint weak-$(1,1)$ estimate), for each checkpoint $s_m$ and interval $J\subset\mathbb T$, since $z\mapsto k\cdot z\bmod 1$ pushes Lebesgue measure on $\mathbb T^2$ to Lebesgue measure on $\mathbb T$, we still have $|\{z\in\mathbb T^2 : k\cdot z\bmod 1 \in J\}| = |J|$. Hence Steps 4–6 of Theorem 1.1 carry over verbatim. $\square$

**Corollary 3.4 ($m$-phase arbitrary-direction shears + convex bi-Lipschitz maps).** *Let $\kappa\in(0,1/2)$, $0\le\delta\le\kappa/8$, and $0<\varepsilon<(\kappa/16)^2$ ($L = \log(1/\varepsilon)$). Suppose $F = F_m\circ\cdots\circ F_1$ consists of $m \ge 1$ phases, where each phase $F_q$ is a finite composition of Type C convex bi-Lipschitz maps (cost $\widetilde A_{C,q}$) and shears along a single primitive rational direction $e_q \perp k_q$ (which may vary arbitrarily from phase to phase, cost $A_{S,q}$). Set $\widetilde A_C := \sum_{q=1}^m \widetilde A_{C,q}$ and $A_S := \sum_{q=1}^m A_{S,q}$. If $|F(A_1)\triangle E|\le\delta$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon$, then*
$$
\frac{\kappa}{16} L \ \le\ \widetilde A_C + 2\left(m + \frac{\widetilde A_C}{8}\right)\left(1 + \log\!\left(1 + \frac{4(2 + 4 K_\varepsilon) A_S}{m + \widetilde A_C/8}\right)\right).
$$
*In particular, $m + \widetilde A_C + A_S \ge c_\kappa L/\log L$.*

*Proof.* Telescope $\log\frac{d_\varepsilon(\Psi u, \Psi v)}{d_\varepsilon(u,v)}$ across $\Psi = F^{-1} = F_1^{-1}\circ\cdots\circ F_m^{-1}$, apply Theorem 3.3 to each $F_q$ with the area-preserving pushforward of the scale-$\varepsilon$ matching $\pi$ from Step 1 of Theorem 1.1, and apply Jensen's inequality to the concave function $t\mapsto \log(1 + 4(2+4K_\varepsilon)t)$ with weights $M_{C,q}/M_C$, where $M_C := \sum_{q=1}^m M_{C,q} = m + \sum_{i\in\mathcal C}|\Omega_i| \le m + \widetilde A_C/8$. Using monotonicity in $M_C$ and $\log\frac{\kappa}{16\varepsilon} > \frac12 L$ completes the proof. $\square$

---

### 3.4 Arbitrary Interleaved $K$-Shear Flows + Convex Bi-Lipschitz Turns: Fixed-Scale Pair-Stretching and Turn-Count Lower Bound (Q2, Items 1–3) (2026-11-26 13:15 EST) [PROVED]

Corollary 3.4 handles arbitrary shear directions provided the number of direction-switching phases $m$ is charged. What if vertical and horizontal shears (or shears in arbitrary time-varying directions) are interleaved **arbitrarily often** ($m \gg L$), together with convex bi-Lipschitz turns?

By averaging Cooperman's distance-to-boundary energy (`refs/shear-directions.pdf`) over moving disks $B_\rho(c)$ of radius $\rho \in (0, 1/4]$, we obtain an exact fixed-scale pair-stretching inequality valid for arbitrary interleavings of $K$-shear flows and convex bi-Lipschitz maps. It yields sharp scale-cutoff and turn-count lower bounds showing that any scheme beating $\Omega(L)$ MUST use $N_R = \varepsilon^{-2+o(1)}$ tiny turns.

**Theorem 3.5 (Fixed-scale pair-stretching for $K$-shear flows + convex bi-Lipschitz maps).** *Let $K \ge 1$ be an integer, and let $F = f_N \circ \cdots \circ f_1$ be a finite composition of area-preserving bijections on $\mathbb T^2$ of two types:*
1. ***Type $S_K$ ($j\in\mathcal S$):*** *the time-one map of a smooth divergence-free velocity field $b_j$ on $[0,1]\times\mathbb T^2$ which at each time $t\in[0,1]$ is a spatially constant velocity plus a sum of at most $K$ smooth periodic shears (whose rational directions may change arbitrarily with $t$), with total cost $A_S := \sum_{j\in\mathcal S} \operatorname{cost}(b_j)$.*
2. ***Type C ($i\in\mathcal C$):*** *area-preserving bi-Lipschitz maps $f_i$ fixing $\mathbb T^2\setminus\Omega_i$ pointwise, where $\Omega_i\subset\mathbb T^2$ is the injective projection of a bounded open convex set $\widehat\Omega_i\subset\mathbb R^2$ of Euclidean diameter $D_i := \operatorname{diam}(\widehat\Omega_i)$. Write $A_{\mathrm{Lip}} := \sum_{i\in\mathcal C} |\Omega_i|\log^+\operatorname{Lip}_d(f_i^{-1}|_{\Omega_i})$.*

*Let $\mathcal N := \bigcup_{k=0}^N (f_k\circ\cdots\circ f_1)^{-1}(\bigcup_{i\in\mathcal C}\partial\Omega_i)$ (measure $0$). Then for every $\rho \in (0, 1/4]$ and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ supported off $\mathcal N\times\mathbb T^2 \cup \mathbb T^2\times\mathcal N$ with first marginal $\pi_1 \le \mathrm{Leb}$,*
$$
\iint_{\{d(u,v) \ge 2\rho\}} \log^+\frac{\rho}{d(F(u), F(v))}\,d\pi(u,v)
\ \le\ \frac32 + 11 K A_S + A_{\mathrm{Lip}} + 15\sum_{i\in\mathcal C} D_i\max(D_i, \rho).
\tag{3.1}
$$

*Proof.* Fix $\rho \in (0, 1/4]$. For each $c \in \mathbb T^2$, define a sequence of open sets $D_0(c), D_1(c), \dots, D_N(c) \subset \mathbb T^2$ inductively by $D_0(c) := B_\rho(c)$ (open torus ball of radius $\rho$, which embeds isometrically since $\rho \le 1/4$, so $|D_0(c)| = \pi\rho^2$) and, for $k = 1,\dots,N$:
- if $k\in\mathcal S$, $D_k(c) := f_k(D_{k-1}(c))$ (open since $f_k$ is a diffeomorphism);
- if $k\in\mathcal C$, $D_k(c) := \operatorname{int}(f_k(D_{k-1}(c)))$.

Since $|\partial\Omega_i| = 0$ and each $f_k$ is a homeomorphism on $\Omega_i$ and on $\mathbb T^2\setminus\overline{\Omega_i}$, we have $f_k(D_{k-1}(c)\cap\Omega_i) \cup (D_{k-1}(c)\setminus\overline{\Omega_i}) \subset D_k(c) \subset f_k(D_{k-1}(c))$, so $|D_k(c)| = \pi\rho^2$ for every $k$ and $c$. In particular, for every $k$ and $c$, no open ball of radius $>\rho$ can lie in $D_k(c)$, so
$$
\operatorname{dist}(z, \partial D_k(c)) \ \le\ \rho \qquad \forall\, z\in D_k(c).
\tag{3.2}
$$
Moreover, for every $u\notin\mathcal N$, $f_k\circ\cdots\circ f_1(u) \notin \partial\Omega_i$ for all $k, i$, so by induction on $k$: $u\in D_0(c) \implies F(u)\in D_N(c)$ and $v\notin D_0(c) \implies F(v)\notin D_N(c)$.

Define $E(D) := \int_D \log\frac{1}{\operatorname{dist}(z, \partial D)}\,dz$ for nonempty open $D\subset\mathbb T^2$. At $k = 0$, polar integration on $B_\rho(c)$ gives
$$
E(D_0(c)) = \int_0^\rho 2\pi r\log\frac{1}{\rho - r}\,dr = \pi\rho^2\left(\log\frac{1}{\rho} + \frac32\right).
$$
We bound the $c$-averaged increment $\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\big(E(D_k(c)) - E(D_{k-1}(c))\big)\,dc$ for each step $k = 1,\dots,N$.

**Case A ($k \in \mathcal S$, smooth $K$-shear flow $b_k$).**
Fix $c\in\mathbb T^2$ and let $X_t$ ($t\in[0,1]$) be the flow of $b_k$, $D_t := X_t(D_{k-1}(c))$, $K_t := D_t^c$, and $r(t, z) := \operatorname{dist}(z, K_t)$. Let $M_\infty := \sup_{t,z}\|D_x b_k(t,z)\|_{\mathrm{op}}$. For every $z_0\in D_{k-1}(c)$, $t\mapsto \log r(t, X_t(z_0))$ is $M_\infty$-Lipschitz on $[0,1]$ (since $e^{-M_\infty|t-s|} d(X_s p, X_s q) \le d(X_t p, X_t q) \le e^{M_\infty|t-s|} d(X_s p, X_s q)$). By Rademacher's theorem and Fubini, for a.e. $t\in[0,1]$ and a.e. $z = X_t(z_0)\in D_t$, both $\frac{d}{dt} r(t, X_t(z_0))$ and $\nabla_z r(t, z)$ exist; the latter implies a unique closest point $p = p(t,z) \in K_t$ with a unique shortest torus geodesic from $z$ to $p$. Letting $y_0 := X_t^{-1}(p) \in K_0$, the function $g(s) := d(X_s(z_0), X_s(y_0))$ satisfies $r(s, X_s(z_0)) \le g(s)$ with equality at $s = t$; since both are differentiable at $s = t$,
$$
\frac{d}{dt}\log r(t, X_t(z_0)) = \frac{g'(t)}{r(t,z)} = \frac{\big(b_k(t, p) - b_k(t, z)\big)\cdot(p - z)}{r(t, z)^2}.
$$
At each time $t$, write $b_k(t,z) = \bar v(t) + \sum_{m=1}^{K'} b_k^{(m)}(t,z)$ ($K'\le K$) where $b_k^{(m)}(t,z) = e_m G_m(t, k_m\cdot z)$ with pairwise non-collinear primitive $k_m\in\mathbb Z^2\setminus\{0\}$ and $e_m = k_m^\perp/|k_m|$, $n_m = k_m/|k_m|$. The constant velocity $\bar v(t)$ contributes $0$. For one shear $b_k^{(m)}$, writing $\alpha = (p - z)\cdot n_m$ and $\eta = (p - z)\cdot e_m$ (using the planar lift along the shortest geodesic from $z$ to $p$), the fundamental theorem of calculus along the normal segment $w(s) = z + s n_m$ ($s$ between $0$ and $\alpha$, staying inside $B_{r(t,z)}(z)\subset D_t$) yields
$$
\left|\frac{\big(b_k^{(m)}(t,p) - b_k^{(m)}(t,z)\big)\cdot(p - z)}{r(t,z)^2}\right|
\le \frac{|\eta|}{r^2}\int_{\min(0,\alpha)}^{\max(0,\alpha)} |D_x b_k^{(m)}(t, z + s n_m)|_F\,ds.
$$
Setting $w := z + s n_m \in D_t$ and $d := r(t, w) > 0$, $1$-Lipschitzness of $r(t,\cdot)$ gives $|s| \le r \le |s| + d$, $d \le 2r$, and $|\eta| \le \sqrt{r^2 - s^2}$. For $|s| \le d$, $|\eta|/r^2 \le 1/r \le 2/d$; for $|s| > d$, $r^2 - s^2 \le 2|s|d + d^2 < 3|s|d$, so $|\eta|/r^2 \le \sqrt{3d}/|s|^{3/2}$. Changing variables $z = w - s n_m$ (area-preserving) and integrating $s$ yields
$$
\int_{D_t}\left|\frac{\big(b_k^{(m)}(t,p) - b_k^{(m)}(t,z)\big)\cdot(p - z)}{r(t,z)^2}\right|dz
\le \left(\int_{-d}^d \frac{2}{d}\,ds + 2\int_d^\infty \frac{\sqrt{3d}}{s^{3/2}}\,ds\right)\int_{D_t}|D_x b_k^{(m)}(t,w)|_F\,dw
\le 11\int_{D_t}|D_x b_k^{(m)}(t,w)|_F\,dw,
$$
since $4 + 4\sqrt{3} < 11$. Integrating over $t\in[0,1]$ gives
$$
E(D_k(c)) - E(D_{k-1}(c)) \le 11\int_0^1 \sum_{m=1}^{K'} \int_{D_t(c)} |D_x b_k^{(m)}(t,w)|_F\,dw\,dt.
$$
Now average over $c\in\mathbb T^2$: for each fixed $t, w$, the set $\{c\in\mathbb T^2 : w \in D_t(c)\}$ has area $\pi\rho^2$ (since $D_t(c) = X_t\circ f_{k-1}\circ\cdots\circ f_1(B_\rho(c))$ up to null sets, and all maps preserve area). Furthermore, averaging $D_x b_k(t,\cdot)$ along the closed circles $\{s e_m \bmod \mathbb Z^2 : s\in[0,|k_m|)\}$ annihilates every Fourier mode $\xi\notin\mathbb Z k_m$ and preserves every mode $\xi\in\mathbb Z k_m$, yielding $D_x b_k^{(m)}(t,\cdot)$ with $\|D_x b_k^{(m)}(t)\|_{L^1(\mathbb T^2)} \le \|D_x b_k(t)\|_{L^1(\mathbb T^2)}$. Therefore
$$
\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\big(E(D_k(c)) - E(D_{k-1}(c))\big)\,dc \ \le\ 11 K\,\operatorname{cost}(b_k).
\tag{3.3}
$$

**Case B ($k \in \mathcal C$, convex bi-Lipschitz map $f_k$ supported in $\Omega_k$).**
Fix $c\in\mathbb T^2$, write $D := D_{k-1}(c)$, $D' := D_k(c) = \operatorname{int}(f_k(D))$, and $L_k := \operatorname{Lip}_d(f_k^{-1}|_{\Omega_k}) \ge 1$. Using the area-preserving change of variables $z = f_k(u)$ (away from $\partial\Omega_k$),
$$
E(D') - E(D) \le \int_{D\setminus\partial\Omega_k}\log^+\frac{\operatorname{dist}(u,\partial D)}{\operatorname{dist}(f_k(u),\partial D')}\,du.
$$
Split into two regions:
1. *$u \in D\cap\Omega_k$ (write $z = f_k(u)\in D'\cap\Omega_k$, $\ell(z) := \operatorname{dist}_{\mathbb R^2}(\hat z, \partial\widehat\Omega_k)$):* Let $p\in\partial D'$ minimize $d(z,p)$. If $p\in\Omega_k$, then $q := f_k^{-1}(p) \in \partial D\cap\Omega_k$ (since $f_k|_{\Omega_k}$ is a homeomorphism of $\Omega_k$ onto itself), so $\operatorname{dist}(u,\partial D) \le d(u,q) \le L_k d(z,p) = L_k\operatorname{dist}(z,\partial D')$. If $p\notin\Omega_k$, then $\operatorname{dist}(z,\partial D') \ge \ell(z)$ while $\operatorname{dist}(u,\partial D) \le \rho$ by (3.2). In either case,
   $$
   \log^+\frac{\operatorname{dist}(u,\partial D)}{\operatorname{dist}(z,\partial D')} \ \le\ \log^+ L_k + \log^+\frac{\rho}{\ell(z)}.
   $$
   Averaging over $c\in\mathbb T^2$ (for each $z\in\Omega_k$, $|\{c : z\in D'(c)\}| = \pi\rho^2$) and using $|\{\ell < t\}|\le\pi D_k t$, $|\Omega_k|\le\pi D_k r_{\mathrm{in}}$, and $r_{\mathrm{in}}\log^+(\rho/r_{\mathrm{in}}) \le \rho/e$ gives
   $$
   |\Omega_k|\log^+ L_k + \int_{\Omega_k}\log^+\frac{\rho}{\ell(z)}\,dz
   \le |\Omega_k|\log^+ L_k + \pi D_k\min(\rho, r_{\mathrm{in}}) + \pi D_k r_{\mathrm{in}}\log^+\frac{\rho}{r_{\mathrm{in}}}
   \le |\Omega_k|\log^+ L_k + 5 D_k\rho.
   $$
2. *$u \in D\setminus\overline{\Omega_k}$ (so $f_k(u) = u$):* If $\operatorname{dist}(u,\partial D') < \operatorname{dist}(u,\partial D)$, then $D'\ne D$, so neither $\overline{\Omega_k}\subset D$ nor $\Omega_k\cap D = \emptyset$ holds; by connectedness of $\overline{\Omega_k}$, there exists $p\in\overline{\Omega_k}\cap\partial D$. Writing $d_k(u) := \operatorname{dist}(u,\Omega_k) > 0$, we have $\operatorname{dist}(u,\partial D) \le d(u,p) \le d_k(u) + D_k$ and $\operatorname{dist}(u,\partial D) \le \rho$ by (3.2), while every point of $\partial D'\setminus\overline{\Omega_k}$ lies in $\partial D$, forcing $\operatorname{dist}(u,\partial D') \ge d_k(u)$ and $d_k(u) < \rho$. Thus
   $$
   \log^+\frac{\operatorname{dist}(u,\partial D)}{\operatorname{dist}(u,\partial D')} \ \le\ \log\!\left(1 + \frac{D_k}{d_k(u)}\right)\mathbf 1_{\{0 < d_k(u) < \rho\}}.
   $$
   Averaging over $c\in\mathbb T^2$ and using Steiner's outer-neighborhood bound $|\{u\notin\overline{\Omega_k} : d_k(u) < t\}| \le P_k t + \pi t^2 \le \pi D_k t + \pi t^2$ gives
   $$
   \int_{\{0 < d_k(u) < \rho\}}\log\!\left(1 + \frac{D_k}{d_k(u)}\right)du
   \le (\pi D_k\rho + \pi\rho^2)\log\!\left(1 + \frac{D_k}{\rho}\right) + \int_0^\rho \frac{D_k}{t(t+D_k)}(\pi D_k t + \pi t^2)\,dt
   $$
   $$
   = \pi\rho(D_k + \rho)\log\!\left(1 + \frac{D_k}{\rho}\right) + \pi D_k\rho \ \le\ 3\pi D_k\max(D_k,\rho) \ <\ 10 D_k\max(D_k,\rho)
   $$
   (using $v\log(1+1/v)\le 1$ when $D_k\ge\rho$ and $\log(1+D_k/\rho)\le D_k/\rho$ when $D_k<\rho$).

Combining (1) and (2) (noting $5 D_k\rho \le 5 D_k\max(D_k,\rho)$) yields
$$
\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\big(E(D_k(c)) - E(D_{k-1}(c))\big)\,dc \ \le\ |\Omega_k|\log^+ L_k + 15 D_k\max(D_k,\rho).
\tag{3.4}
$$

**Conclusion.** Summing (3.3) and (3.4) over $k = 1,\dots,N$ and subtracting $\log(1/\rho)$ from $\frac{1}{\pi\rho^2}\int_{\mathbb T^2} E(D_N(c))\,dc$ gives
$$
\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\int_{D_N(c)} \log\frac{\rho}{\operatorname{dist}(z, \partial D_N(c))}\,dz\,dc
\ \le\ \frac32 + 11 K A_S + A_{\mathrm{Lip}} + 15\sum_{i\in\mathcal C} D_i\max(D_i,\rho).
$$
By (3.2), the integrand on the left is everywhere nonnegative. For every $(u,v)\in\operatorname{supp}(\pi)$ with $d(u,v) \ge 2\rho$ and every $c\in B_\rho(u)$ (measure $\pi\rho^2$), we have $u\in D_0(c)$ and $v\notin D_0(c)$, hence $F(u)\in D_N(c)$ and $F(v)\notin D_N(c)$, so $\operatorname{dist}(F(u),\partial D_N(c)) \le d(F(u), F(v))$ and $\log\frac{\rho}{\operatorname{dist}(F(u),\partial D_N(c))} \ge \log^+\frac{\rho}{d(F(u),F(v))}$. Since $\pi_1\le\mathrm{Leb}$ and $F$ preserves area, changing variables $z = F(u)$ gives (3.1). $\square$

**Corollary 3.6 (Scale-cutoff and turn-count lower bounds for $K$-shears + convex turns).** *Under the hypotheses of Theorem 3.5, suppose $|F(A_1)\triangle E| \le \delta \le \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon < \kappa/16$, and set $A_C := \sum_{i\in\mathcal C} D_i^2$ and $N_C := |\mathcal C|$.*
1. *(Scale-cutoff bound)* *If every localized move has diameter $D_i \ge D_{\min} > 0$, then*
   $$
   \frac{\kappa}{8}\log^+\frac{\min(D_{\min}, \kappa/32)}{\varepsilon} \ \le\ \frac32 + 11 K A_S + A_{\mathrm{Lip}} + 15 A_C.
   $$
2. *(Perimeter and turn-count bounds; updated 2026-11-26 13:45 EST after `referee.md` Entry 2, item 21)* *For arbitrary diameters $D_i > 0$ (with $N_C \ge 1$) and $P_C := \sum_{i\in\mathcal C} D_i$,*
   $$
   \frac{\kappa}{8}\log^+\frac{\min(\kappa/32,\, P_C^{-1})}{\varepsilon} \ \le\ 17 + 11 K A_S + A_{\mathrm{Lip}} + 15 A_C,
   \qquad
   \frac{\kappa}{8}\log^+\frac{\min(\kappa/32,\, N_C^{-1/2})}{\varepsilon} \ \le\ 9 + 11 K A_S + A_{\mathrm{Lip}} + 23 A_C.
   $$
   *In particular, any composition of arbitrary time-varying $K$-shear flows and convex bi-Lipschitz maps mixing $A_1$ at scale $\varepsilon$ with $K A_S + A_C + A_{\mathrm{Lip}} = o(L)$ must satisfy both $P_C \ge \varepsilon^{-1+o(1)}$ and $N_C \ge \varepsilon^{-2+o(1)}$.*

*Proof.* Pull back the scale-$\varepsilon$ matching from Step 1 of Theorem 1.1 via $(u,v) = (F^{-1}z, F^{-1}w)$ to obtain a measure $\pi$ of mass $>\kappa/8$ with both marginals $\le\mathrm{Leb}$, supported off $\mathcal N\times\mathbb T^2 \cup \mathbb T^2\times\mathcal N$, such that $d(u,v)\ge\kappa/16$ and $d(F u, F v) < \varepsilon$ on $\operatorname{supp}(\pi)$. Apply Theorem 3.5 with $\rho := \min(D_{\min}, \kappa/32)$ for (1) (where $D_i\max(D_i,\rho) = D_i^2$); with $\rho := \min(\kappa/32, P_C^{-1})$ for the first inequality of (2) (where $\rho\sum_{D_i<\rho} D_i \le \rho P_C \le 1$, so $\frac32 + 15 < 17$); and with $\rho := \min(\kappa/32, N_C^{-1/2})$ for the second inequality of (2) (using Cauchy–Schwarz $\rho\sum_{D_i<\rho} D_i \le \rho\sqrt{N_C A_C} \le \sqrt{A_C} \le \frac12(1 + A_C)$ so $15 A_C + 15\sqrt{A_C} \le \frac{15}{2} + \frac{45}{2} A_C < 7.5 + 23 A_C$). $\square$

**Corollary 3.6b (Extension of Corollary 3.6 to arbitrary discrete BV shears in rational directions + convex bi-Lipschitz maps) [PROVED — 2026-11-26 13:25 EST].** *Let $F = f_N\circ\cdots\circ f_1$ be any finite composition of convex bi-Lipschitz maps ($k\in\mathcal C$, as in Theorem 3.5) and discrete BV shears ($k\in\mathcal S$) of the form $f_k(z) = z + G_k(z\cdot k_k)\,e_k \bmod \mathbb Z^2$, where $k_k\in\mathbb Z^2\setminus\{0\}$ is primitive, $e_k := k_k^\perp/|k_k|$, and $G_k\in BV(\mathbb T)$, with total shear cost $A_S := \sum_{k\in\mathcal S} |k_k|\operatorname{TV}(G_k)$. If $|F(A_1)\triangle E| \le \delta < \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon < \kappa/16$, then both inequalities (1) and (2) of Corollary 3.6 hold with $K = 1$.*

*Proof.* For $\mu > 0$ and each $k\in\mathcal S$, convolve $G_k$ on $\mathbb T$ with a standard smooth $1$-periodic mollifier $\rho_\mu$ to get $G_{k,\mu} := G_k * \rho_\mu \in C^\infty(\mathbb T)$ and the smooth steady $1$-shear flow $b_{k,\mu}(z) := G_{k,\mu}(z\cdot k_k)\,e_k$ with time-one map $f_{k,\mu}(z) = z + G_{k,\mu}(z\cdot k_k)\,e_k \bmod \mathbb Z^2$. Since $k_k$ is primitive, $z\mapsto z\cdot k_k\bmod 1$ pushes Lebesgue measure on $\mathbb T^2$ to Lebesgue measure on $\mathbb T$, so $\operatorname{cost}(b_{k,\mu}) = |k_k|\int_{\mathbb T}|G'_{k,\mu}(s)|\,ds \le |k_k|\operatorname{TV}(G_k)$. Put $f_{k,\mu} := f_k$ for $k\in\mathcal C$ and $F_\mu := f_{N,\mu}\circ\cdots\circ f_{1,\mu}$. Because $G_{k,\mu}\to G_k$ in $L^1(\mathbb T)$, we have $\int_{\mathbb T^2} d(f_{k,\mu}^{-1}(z), f_k^{-1}(z))\,dz \to 0$ as $\mu\to 0$ for every $k$. By induction on $N$, for every $h\in L^1(\mathbb T^2)$ we have $\|h\circ F_\mu^{-1} - h\circ F^{-1}\|_{L^1(\mathbb T^2)} \to 0$: writing $F = f_N\circ\widetilde F$, area preservation gives
$$
\|h\circ F_\mu^{-1} - h\circ F^{-1}\|_{L^1} \le \|h\circ\widetilde F_\mu^{-1} - h\circ\widetilde F^{-1}\|_{L^1} + \|\tilde h\circ f_{N,\mu}^{-1} - \tilde h\circ f_N^{-1}\|_{L^1}
$$
with $\tilde h := h\circ\widetilde F^{-1}\in L^1(\mathbb T^2)$, and approximating $\tilde h$ in $L^1$ by continuous functions shows the second term $\to 0$ as $\mu\to 0$. Taking $h = \mathbf 1_{A_1}$ yields $|F_\mu(A_1)\triangle F(A_1)| \to 0$. Since $\delta < \kappa/8$, choosing $\mu > 0$ small enough ensures $|F_\mu(A_1)\triangle E| \le \kappa/8$, and applying Corollary 3.6 ($K = 1$) to $F_\mu$ gives both bounds with $A_S(F_\mu) \le A_S$. $\square$

*(Relation to Hadžić–Seeger–Smart–Street [2018] §6.3 and Cooperman [2023], `refs/cooperman-shears.pdf`: Section 6.3 of `refs/hadzic-seeger-smart-street.pdf` proposes mixing $\mathbb Z^2/2n\mathbb Z^2$ from $A_0=[1,n]\times[1,2n]$ to the checkerboard using periodic strip slides of shift $1/(2n)$ composed with global $90^\circ$ rotations of the torus. As Cooperman [2023] (`refs/cooperman-shears.pdf`, p. 1) notes, this pure-shear discrete problem is settled with the sharp bound $\ge c n\log n$ slides by his Theorem 1 (and likewise by `refs/shear-directions.pdf` or the $N_C = 0$ case of Theorem 3.5 / Corollary 3.6b above, since global $90^\circ$ torus rotations merely conjugate horizontal slides to vertical slides). Combining the moves of §6.3 (horizontal and vertical slides) with the localized square quarter-turns of §7 produces precisely the $S_V + S_H + R$ model analyzed in Section 5 below.)*

---

## 4. Q3: Scale-Invariant Displacement Rigidity and Analysis of Mechanisms Beyond Theorem 1.1 (2026-11-26 13:15 EST)

### 4.1 Exact Scale-Invariant $L^1$ Displacement Rigidity [PROVED]

One potential route to beating $L/\log L$ (Path II below) is to perform the $J$ levels of stripe rotations/refinements $A_{B\ell} \to A_\ell$ (or $V_\ell \to A_\ell$) at cost $o(1)$ per level using global (non-localized) smooth flows whose average displacement is only $O(\ell)$. We prove a clean, scale-invariant $L^1$ rigidity estimate for **all** smooth divergence-free flows showing that every individual stripe-rotation or stripe-refinement step must cost $\Omega(1)$, completely independently of the scale $\ell$ and refinement factor $B$.

**Proposition 4.1 (Scale-invariant $L^1$ displacement rigidity).** *Let $b$ be any smooth divergence-free velocity field on $[0,1]\times\mathbb T^2$ with lifted flow $X_t : \mathbb R^2\to\mathbb R^2$ ($X_0(u)=u$, $X_t(u+n)=X_t(u)+n$ for $n\in\mathbb Z^2$). Then for every shift vector $h \in \mathbb R^2$ with $0 < |h| \le 1/8$,*
$$
\int_{\mathbb T^2}\min\!\left(\frac{\big|X_1(u+h) - X_1(u) - h\big|}{|h|},\ 1\right)du \ \le\ 16\,\operatorname{cost}(b).
\tag{4.1}
$$

*Proof.* Set $w(t,u) := X_t(u+h) - X_t(u) - h$, so $w(0,u) = 0$ and $\partial_t w(t,u) = b(t, X_t(u+h)) - b(t, X_t(u))$. Define the stopping time $\tau(u) := \inf\{t\in[0,1] : |w(t,u)| \ge |h|\}$ (with $\inf\emptyset := 1$). By continuity of $t\mapsto w(t,u)$:
- $\min(|w(1,u)|, |h|) \le |w(\tau(u), u)|$ for every $u\in\mathbb T^2$;
- for every $t\in[0,\tau(u)]$, $|w(t,u)| \le |h|$, hence $|X_t(u+h) - X_t(u)| = |h + w(t,u)| \le 2|h|$.

For any smooth $\mathbb Z^2$-periodic vector field $v$ on $\mathbb R^2$ and any $z, z'\in\mathbb R^2$ with $|z - z'| \le 2|h|$, let $B := B_{|h|}(\frac{z+z'}{2}) \subset B_{2|h|}(z)\cap B_{2|h|}(z')$. Integrating along rays from $z$ to $y\in B$ and changing variables $\zeta = z + s(y - z)$ ($d\zeta = s^2 dy$, $|y - z| = |\zeta - z|/s$, $s \in [|\zeta - z|/(2|h|), 1]$) yields
$$
\left|v(z) - \fint_B v(y)\,dy\right|
\le \frac{1}{\pi|h|^2}\int_{B_{2|h|}(z)} |Dv(\zeta)|\,|\zeta - z|\left(\int_{|\zeta-z|/(2|h|)}^1 \frac{ds}{s^3}\right)d\zeta
\le \frac{2}{\pi}\int_{B_{2|h|}(z)}\frac{|Dv(\zeta)|}{|\zeta - z|}\,d\zeta.
$$
Adding the symmetric bound for $z'$ gives $|v(z) - v(z')| \le \frac{2}{\pi}\int_{B_{2|h|}(z)}\frac{|Dv(\zeta)|}{|\zeta - z|}\,d\zeta + \frac{2}{\pi}\int_{B_{2|h|}(z')}\frac{|Dv(\zeta)|}{|\zeta - z'|}\,d\zeta$.
Applying this at $z = X_t(u)$, $z' = X_t(u+h)$ for $t\in[0,\tau(u)]$, dropping the indicator $\{t \le \tau(u)\}$, and using that both $u\mapsto X_t(u)$ and $u\mapsto X_t(u+h)$ preserve Lebesgue measure on $\mathbb T^2$ yields
$$
\int_{\mathbb T^2}\min\!\left(\frac{|w(1,u)|}{|h|}, 1\right)du
\le \frac{1}{|h|}\int_0^1\int_{\{t\le\tau(u)\}} \big|b(t, X_t(u+h)) - b(t, X_t(u))\big|\,du\,dt
$$
$$
\le \frac{4}{\pi|h|}\int_0^1\int_{\mathbb T^2}\int_{B_{2|h|}(z)} \frac{|D_x b(t,\zeta)|}{|\zeta - z|}\,d\zeta\,dz\,dt
= \frac{4}{\pi|h|}\int_0^1 \|D_x b(t)\|_{L^1(\mathbb T^2)}\left(\int_{B_{2|h|}(0)}\frac{dy}{|y|}\right)dt
= 16\,\operatorname{cost}(b). \qquad \square
$$

**Corollary 4.2 (Uniform $\Omega(1)$ cost of any single stripe rotation or period refinement).** *Let $\ell = 1/m \le 1/4$, let $A_\ell = \{(x,y)\in\mathbb T^2 : 0\le y\bmod\ell < \ell/2\}$, and let $V_\ell = \{(x,y)\in\mathbb T^2 : 0\le x\bmod\ell < \ell/2\}$. Let $b$ be any smooth divergence-free velocity field on $[0,1]\times\mathbb T^2$ with flow $X_t$.*
1. *(Stripe rotation)* *If $|X_1(V_\ell)\triangle A_\ell| \le 1/16$, then $\operatorname{cost}(b) \ge \frac{3}{512}$.*
2. *(Period refinement)* *For any integer $B \ge 8$ dividing $m$, if $|X_1(A_{B\ell})\triangle A_\ell| \le 1/16$, then $\operatorname{cost}(b) \ge \frac{1}{512}$.*

*Proof.* Let $S_\ell := \{z\in\mathbb T^2 : \operatorname{dist}(z, \partial A_\ell) \ge \ell/8\}$, which has area $|S_\ell| = 1/2$.
1. Take $h := (\ell/2, 0)$ ($|h| = \ell/2 \le 1/8$). Every $u\in\mathbb T^2$ has $\mathbf 1_{V_\ell}(u+h) = 1 - \mathbf 1_{V_\ell}(u)$. Let $G$ be the set of $u\in\mathbb T^2$ such that $X_1(u)\in S_\ell$, $\mathbf 1_{X_1(V_\ell)}(X_1(u)) = \mathbf 1_{A_\ell}(X_1(u))$, and $\mathbf 1_{X_1(V_\ell)}(X_1(u+h)) = \mathbf 1_{A_\ell}(X_1(u+h))$. By area preservation, $|G| \ge \frac12 - 2\cdot\frac{1}{16} = \frac38$. For $u\in G$, $X_1(u)$ and $X_1(u+h)$ have opposite colors in $A_\ell$, whereas $X_1(u) + h$ has the same color as $X_1(u)$ and lies in $S_\ell$ (by horizontal invariance of $A_\ell$); hence $|X_1(u+h) - (X_1(u)+h)| \ge \ell/8 = \frac14|h|$. Proposition 4.1 gives $16\,\operatorname{cost}(b) \ge \frac38\cdot\frac14 = \frac{3}{32}$.
2. Take $h := (0, \ell/2)$ ($|h| = \ell/2 \le 1/8$). The set $\{u : \mathbf 1_{A_{B\ell}}(u+h) = \mathbf 1_{A_{B\ell}}(u)\}$ has area $1 - 2/B \ge 3/4$. On the subset $G'$ where additionally $X_1(u)\in S_\ell$ and both $X_1(u), X_1(u+h)$ agree with $A_\ell$ (area $|G'| \ge \frac12 - \frac14 - \frac18 = \frac18$), $X_1(u)$ and $X_1(u+h)$ have the same color in $A_\ell$, whereas $X_1(u) + h$ has the opposite color and lies in $S_\ell$, forcing $|X_1(u+h) - (X_1(u)+h)| \ge \ell/8 = \frac14|h|$. Proposition 4.1 gives $16\,\operatorname{cost}(b) \ge \frac18\cdot\frac14 = \frac{1}{32}$. $\square$

---

### 4.2 Diagnostic Analysis of Mechanisms Outside Theorem 1.1 (Q3) [HEURISTIC]

Theorem 1.1 (`earlier/research.md` §2.2) proves $\Omega(L/\log L)$ from five pillars: (P1) a single shear direction, (P2) segment count $M_R = 1 + \sum |\Omega_i| \lesssim 1 + A_R$, (P3) interior Lipschitz charge $|\Omega_i|\log^+\operatorname{Lip}_d$, (P4) checkpoint weak-$(1,1)$ across $K_\varepsilon \asymp L$ dyadic scales, and (P5) the scale-$\varepsilon$ matching $\pi$.

In `sweeping-parallel-bands.tex`, cost $= O(B + J)$ achieves $L = J\log B$. Any multiscale refinement scheme beating $L/\log L$ must follow one of two paths:
- **Path I (Super-polynomial refinement $R = B^{\omega(1)}$ per level at sweep cost $O(B)$):**
  We tested four concrete mechanisms outside Theorem 1.1:
  1. *Alternating vertical + horizontal checkerboard sweeping ($C(w,h)\to C(w/B,h)\to C(w/B, h/B^2)$ without quarter turns):* Eliminates $Q_I$, but strip exchanges $E_I$ still cost $O(1)$ per level and slope remains $B$, giving cost $O(B+J)$ for $h = B^{-J}$.
  2. *Horizontal-shear conjugation of a vertical sweep ($H^{-1}\circ S_t^V\circ H$):* Produces localized strip shifts, but with $O(1)$ cost of $H$ the shift distance is bounded by the band height, giving no super-polynomial amplification.
  3. *Hyperbolic Baker-map conjugation ($T_B(x,y) = (\{2^B x\}, (y+\lfloor 2^B x\rfloor)/2^B)$, as a heuristic discrete proxy — note per `earlier/referee.md` #17 that no cost-$O(B)$ smooth realization of $T_B$ is proved) and smooth-collar Arnold cat-map conjugation ($C^B$, realized outside area $\eta$ by $2B$ smooth periodic shears of total cost $\approx 4B$):* Both realize vertical/rational shears of exponential TV ($\sim 2^B$ or $\lambda^{2B}$) at cost $O(B)$. However, applying $T_B$ or $C^B$ outside the $J$ levels pays $O(B)$ per level (cost $O(JB)$ for $L \sim JB$, no better than $O(L)$), while running the sweep inside $T_B$ compresses vertical stripe period $p' = 2^{-B}\ell_{j-1}$ and stretches column width $w' = 2^B\ell_j$ in lockstep ($\det DT_B = 1$), so that turning $w'\times w'$ squares inside $T_B$ refines only by the unconjugated slope $B' = p'/w'$, while realizing the conjugated quarter-turns $T_B\circ Q_I\circ T_B^{-1}$ on rectangles of aspect ratio $4^B$ forces Jacobian norm $4^B$ everywhere (hence smooth flow cost $\ge B\log 4$ per level by $\int\log|DX_1|\le\operatorname{cost}(b)$).
  4. *Funneling all columns through a narrow high-slope zone of width $w = B/R$:* Blocked in the rectangle + vertical-shear model by the Visit-Area Lemma (Theorem 2.3 of `earlier/research.md`), which forces rectangle cost $\Omega(\log(R/B))$ per level (matching the extra gain $J\log(R/B)$).
  5. *Curved, radial, or fractal sweeping fronts $\Gamma(t)$ of length $P(t)$:* Suppose a moving shear discontinuity $\Gamma(t)$ of length $P(t)$ sweeps across $\mathbb T^2$ at normal speed $v_\perp(t)$ (sweeping total area $\int_0^1 P(t) v_\perp(t)\,dt = 1$), carrying tangential velocity jump $U(t)$ (total $L^1$ gradient cost $\int_0^1 P(t) U(t)\,dt = B$). A strip of width $\ell$ parked at normal distance $\ell$ ahead of $\Gamma(t)$ stays ahead of the front for dwell time $\Delta t \approx \ell / v_\perp(t)$ and accumulates tangential shift $\Delta \approx \frac{U(t)}{v_\perp(t)}\ell$. Integrating the local refinement ratio $\Delta / \ell$ over the area element $dA = P(t) v_\perp(t)\,dt$ yields the exact flux conservation law $\int_{\mathbb T^2} (\Delta(z)/\ell)\,dz = \int_0^1 \frac{U(t)}{v_\perp(t)}\,P(t)v_\perp(t)\,dt = \int_0^1 P(t)U(t)\,dt = B$, so curvature or fractal length $P(t) \gg 1$ cancels out and cannot amplify the area-averaged slope beyond $B$.
- **Path II (Sub-unit cost $o(1)$ per refinement/rotation level across $J$ levels; clarified 2026-11-26 13:45 EST after `referee.md` Entry 2, item 23):**
  Corollary 4.2 rules out **uninterleaved** sequential Path II for **all** smooth divergence-free flows — i.e., any scheme that passes at successive times through sets within area $1/16$ of $A_{\ell_J}, A_{\ell_{J-1}}, \dots, A_{\ell_1}$ (or of $V_\ell$ followed by $A_\ell$) must pay cost $\ge J/512$. (It does not directly rule out interleaved schemes like `sweeping-parallel-bands.tex` whose intermediate states are not stripes.) Moreover, Corollary 3.6 proves that in the arbitrary-direction $K$-shear + convex-turn model, achieving $K A_S + A_C + A_{\mathrm{Lip}} = o(L)$ requires $P_C \ge \varepsilon^{-1+o(1)}$ and $N_C \ge \varepsilon^{-2+o(1)}$ tiny turns.

Thus, while $M(\varepsilon) = o(L/\log L)$ is not yet ruled out for general smooth flows (or for unboundedly interleaved vertical + horizontal shears + $\varepsilon^{-2}$ tiny rectangle turns), every natural mechanism outside Theorem 1.1 that we tested either reduces back to $O(L/\log L)$ or degrades to $O(L)$.

### 4.3 Numerical Verification of Proposition 4.1 and Theorem 3.5 [NUMERICAL — 2026-11-26 13:25 EST]

We tested Proposition 4.1 and Theorem 3.5 numerically in `scripts/test_q2_q3_bounds.c` (compiled and run with `clang -O2 -lm`):
1. **Proposition 4.1:** Tested across 9 strip shears ($s\in\{0.01, 0.05, 0.25\}$, $|h|\in\{0.005, 0.02, 0.1\}$), 3 oscillatory sinusoidal shears ($m\in\{1, 8, 32\}$, amplitude $A=0.05$, $|h|=\frac{1}{8m}$), and a localized smooth vortex ($R=0.15, \omega=1.0, |h|=0.04$). In every case the ratio $\mathrm{LHS}/(16\,\operatorname{cost}(b))$ lay in $[0.0013, 0.0625] \le 1$, confirming the exact scale invariance (for $m=8$ and $m=32$, $\mathrm{LHS}=0.04502$ and $\mathrm{cost}=0.05000$ were identical to 5 digits).
2. **Theorem 3.5:** Tested on 3 random compositions of $40, 60, 80$ interleaved vertical shears, horizontal shears, and axis-parallel rectangle half-turns with $\rho\in\{0.20, 0.10, 0.05\}$ ($10000$ deterministic pair samples per test). All 9 cases satisfied (3.1) by a wide margin ($\mathrm{LHS}\le 0.0127$ vs. $\mathrm{RHS}\in[38.77, 90.06]$).

---

### Changelog of Corrections Following `referee.md` Entries 1–2 (2026-11-26 13:25–13:55 EST)

All local issues reported in `referee.md` Entries 1–2 have been fixed in place above:
1. **Theorem 2.5, Step 1 (Entry 1, item 6):** Replaced $\|D_x\hat b(r)\|_{L^1}$ in $s(t)$ by the smooth majorant $\frac12 + \int_{\mathbb T^2}\sqrt{|D_x\hat b(r,z)|_F^2 + \frac14}\,dz$ and took $\alpha$ constant on $[0,1/8]$ and $[7/8,1]$, ensuring $b \in C_c^\infty((0,1)\times\mathbb T^2;\mathbb R^2)$ with $\sup_t\|D_x b(t)\|_{L^1}\le M_1 = 2(M_0+1)$.
2. **Theorem 2.5, Step 6 (Entry 1, item 10):** Replaced the crude $10^{-6}$ bound on $\|w(3/2)-u_R(1)\|_\infty$ by the actual Gaussian tail bound $e^{-1/(16\tau_{\mathrm{in}}^2)} \le 16\tau_{\mathrm{in}}^2 \le \frac{1}{2B}$, giving $\|w_\delta^{(q)}(3/2) - w(3/2)\|_{L^2} \le \frac{5}{B}$ and sum $\le 5\cdot 10^{-6}$.
3. **Theorem 2.5, Step 7 item 4 (Entry 1, item 12):** Replaced $e(1+\log^+(m/e))$ in the Jensen step by its genuinely jointly concave, positively $1$-homogeneous perspective majorant $\tilde F(e,m) := e(1+\log(1+m/e))$ ($\tilde F(0,m):=0$).
4. **Proposition 3.2 (Entry 1, item 16):** Corrected $\|\psi\|_{L^1}\le 2\sqrt{2}\|D_x b\|_{L^1}$, qualified the equivalence to $M(\varepsilon)$ as holding in the tolerant form of Theorem 1.1(2), and labeled point (2) of the closing remark as `[HEURISTIC]`.
5. **Corollary 3.6 (Entry 2, item 21):** Corrected the "in particular" hypothesis to $K A_S + A_C + A_{\mathrm{Lip}} = o(L)$ and added the sharper perimeter bound $\frac{\kappa}{8}\log^+\frac{\min(\kappa/32, P_C^{-1})}{\varepsilon} \le 17 + 11 K A_S + A_{\mathrm{Lip}} + 15 A_C$ ($P_C := \sum_{i\in\mathcal C} D_i$).
6. **§4.2 (Entry 2, items 23–24):** Clarified that Corollary 4.2 rules out uninterleaved sequential schemes passing through stripe sets $A_{\ell_J},\dots,A_{\ell_1}$ (not interleaved schemes like `sweeping-parallel-bands.tex`), and noted per `earlier/referee.md` #17 that $T_B$ is treated as a heuristic discrete proxy without a proved cost-$O(B)$ smooth realization.

---

## 5. Q2 Breakthrough: Unconditional $\Omega(\sqrt{L})$ Lower Bound for Arbitrarily Interleaved Shears and Convex Turns, and Flow-Cost Bound for Small Disks + Shears (2026-11-26 13:55 EST)

Section 3 left open the main gap in Q2 items 1–2: whether an arbitrary interleaving of vertical and horizontal shears (or arbitrary rational-direction shears) with arbitrary rectangle/convex turns can beat $\Omega(\sqrt{L})$ — or even grow faster than $\log^*$ — when **both** the number of direction switches $m$ and the number of turns $N_C$ (up to $\varepsilon^{-2}$) are completely unrestricted.

The obstruction in Theorem 3.5 was that applying a tiny turn $\Omega_i$ ($D_i < \rho$) to the moving disk $D_{k-1}(c)$ punctured its boundary and cost $15 D_i\rho$ instead of $D_i^2$. Here we eliminate the puncture term completely by **freezing** the reference disk $D_k(c) := D_{k-1}(c)$ on all fine turns $D_k < \rho$, tracking the **true** trajectory $F_k(u)$ inside the **coarse** moving disk $D_k(c)$ via a $\delta$-truncated distance-to-complement functional, and pairing two disjoint moving disks $D_N(c_1)\cap D_N(c_2)=\emptyset$ at the end. Summing across $Q$ disjoint scale bands $(\delta_q, \rho_q)$ yields an unconditional bilinear tradeoff $(1 + A_{\mathrm{area}})(1 + K A_S + A_{\mathrm{Lip}} + A_C) \gtrsim L$ and hence an **unconditional $\Omega(\sqrt{L})$ lower bound** with zero dependence on $m$, $N_C$, $P_C$, or $D_{\min}$. The same device gives a clean flow-cost lower bound for arbitrary $K$-shears combined with arbitrary small-disk smooth divergence-free flows (Q2, item 4).

### 5.1 Truncated Two-Scale Moving-Disk Bound and Unconditional $\Omega(\sqrt{L})$ Theorem [PROVED]

**Theorem 5.1 (Truncated two-scale moving-disk inequality for $K$-shears + convex bi-Lipschitz maps).** *Under the hypotheses of Theorem 3.5, let $F = f_N\circ\cdots\circ f_1$ be a finite composition of smooth $K$-shear flows ($k\in\mathcal S$, total cost $A_S := \sum_{k\in\mathcal S}\operatorname{cost}(b_k)$) and area-preserving bi-Lipschitz maps supported in injectively embedded convex domains $\Omega_k$ of diameter $D_k$ ($k\in\mathcal C$, $A_{\mathrm{Lip}} := \sum_{k\in\mathcal C}|\Omega_k|\log^+\operatorname{Lip}_d(f_k^{-1}|_{\Omega_k})$). Set $F_k := f_k\circ\cdots\circ f_1$ ($F_0 := \mathrm{id}$) and $\mathcal N := \bigcup_{k\in\mathcal C} F_{k-1}^{-1}(\partial\Omega_k)$ (measure zero). Then for every $\rho \in (0, 1/4]$, every $\delta \in (0, \rho]$, and every nonnegative Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\pi_1, \pi_2 \le \mathrm{Leb}$, supported off $\mathcal N\times\mathbb T^2 \cup \mathbb T^2\times\mathcal N$,*
$$
\iint_{\{d(u,v) \ge 4\rho\}} \log^+\frac{\rho}{\max\big(d(F u, F v),\ \delta\big)}\,d\pi(u,v)
\ \le\ 3 + 22 K A_S + 2 A_{\mathrm{Lip}} + 30\sum_{\substack{i\in\mathcal C \\ D_i \ge \rho}} D_i^2 + 2\sum_{\substack{i\in\mathcal C \\ D_i < \rho}} |\Omega_i|\log\!\left(1 + \frac{D_i}{\delta}\right).
\tag{5.1}
$$

*Proof.* Fix $\rho\in(0,1/4]$ and $\delta\in(0,\rho]$. For each center $c\in\mathbb T^2$, define a sequence of coarse moving open sets $\{D_k(c)\}_{k=0}^N$ by $D_0(c) := B_\rho(c)$ and
$$
D_k(c) := \begin{cases}
f_k(D_{k-1}(c)) & \text{if } k\in\mathcal S,\\
\operatorname{int}\big(f_k(D_{k-1}(c))\big) & \text{if } k\in\mathcal C \text{ and } D_k \ge \rho,\\
D_{k-1}(c) & \text{if } k\in\mathcal C \text{ and } D_k < \rho.
\end{cases}
$$
As in Theorem 3.5, every $D_k(c)$ is open with $|D_k(c)| = \pi\rho^2$, so $\operatorname{dist}(z, D_k(c)^c) \le \rho$ for every $z\in\mathbb T^2$, $k$, and $c$ (otherwise $B_{\rho'}(z)\subset D_k(c)$ for some $\rho'\in(\rho, 1/2)$, contradicting $|D_k(c)|=\pi\rho^2$). Since $\delta\le\rho$, we have $\max(\operatorname{dist}(z, D_k(c)^c), \delta) \le \rho$ everywhere. Define the nonnegative truncated energy along the **true** trajectories $F_k(u)$:
$$
\Phi_k(c) \ :=\ \int_{B_\rho(c)} \log\frac{\rho}{\max\big(\operatorname{dist}(F_k(u),\ D_k(c)^c),\ \delta\big)}\,du \ \ge\ 0 \qquad (0\le k\le N).
$$

- **Initial value ($k=0$):** For $u\in B_\rho(c)$, $\operatorname{dist}(u, B_\rho(c)^c) = \rho - d(u,c)$, so
  $$
  \Phi_0(c) \le \int_{B_\rho(c)}\log\frac{\rho}{\rho - d(u,c)}\,du = \frac32\pi\rho^2,
  \qquad \frac{1}{\pi\rho^2}\int_{\mathbb T^2}\Phi_0(c)\,dc \le \frac32.
  $$

- **Step $k\in\mathcal S$ (smooth $K$-shear flow $b_k$ with flow $X_t$, $f_k = X_1$):**
  Fix $c\in\mathbb T^2$ and set $D'_0 := D_{k-1}(c)$, $D'_t := X_t(D'_0)$ ($t\in[0,1]$). For $u\in B_\rho(c)$, write $z_0 := F_{k-1}(u)$ and $z_t := X_t(z_0)$.
  - If $z_0\notin D'_0$, then $z_t\notin D'_t$ for all $t\in[0,1]$ (as $X_t$ is a homeomorphism), so $\operatorname{dist}(z_t, (D'_t)^c) = 0$ and the integrand for $u$ equals $\log(\rho/\delta)$ at both $t=0$ and $t=1$ (increment $0$).
  - If $z_0\in D'_0$, then $z_t\in D'_t$ for all $t\in[0,1]$ and $r(t, z_t) := \operatorname{dist}(z_t, (D'_t)^c) = \operatorname{dist}(z_t, \partial D'_t) > 0$. Setting $M_\infty := \sup_{[0,1]\times\mathbb T^2}|D_x b_k|$, the maps $X_t\circ X_s^{-1}$ and their inverses are $e^{M_\infty|t-s|}$-Lipschitz, so $t\mapsto \log r(t, z_t)$ and hence $h(t) := \max(\log r(t, z_t), \log\delta)$ are $M_\infty$-Lipschitz on $[0,1]$. At any $t$ where both $h$ and $\log r(\cdot, z_\cdot)$ are differentiable, $h'(t) = (\log r)'(t)$ if $r(t, z_t) > \delta$ and $h'(t) = 0$ if $r(t, z_t) \le \delta$ (at $r=\delta$, $t$ is a local minimum of $h$). By Case A of Theorem 3.5, for a.e. $(t, z_0)\in[0,1]\times D'_0$ there is a unique closest point $p(t, z_t)\in\partial D'_t$, and
    $$
    -h'(t) \ \le\ \left|\frac{\big(b_k(t, p(t, z_t)) - b_k(t, z_t)\big)\cdot(p(t, z_t) - z_t)}{r(t, z_t)^2}\right|.
    $$
  Integrating over $t\in[0,1]$, changing variables $z_0 = F_{k-1}(u)$ (area-preserving), noting that $S := F_{k-1}(B_\rho(c))\cap D'_0$ satisfies $X_t(S) \subset D'_t$, and using nonnegativity of the integrand together with the exact shear bound of Theorem 3.5 Case A gives
  $$
  \Phi_k(c) - \Phi_{k-1}(c)
  \le \int_0^1\int_{D'_t(c)}\left|\frac{\big(b_k(t, p(t,z)) - b_k(t,z)\big)\cdot(p(t,z) - z)}{r(t,z)^2}\right|dz\,dt
  \le 11\int_0^1\sum_{m=1}^{K'}\int_{D'_t(c)}|D_x b_k^{(m)}(t,w)|_F\,dw\,dt.
  $$
  Since $|\{c\in\mathbb T^2 : w\in D'_t(c)\}| = \pi\rho^2$ for a.e. $w\in\mathbb T^2$ (as in Theorem 3.5, the coarse evolution $\widetilde F_{k-1}$ modifies membership only on a fixed null set independent of $c$), averaging over $c\in\mathbb T^2$ yields
  $$
  \frac{1}{\pi\rho^2}\int_{\mathbb T^2}\big(\Phi_k(c) - \Phi_{k-1}(c)\big)\,dc \ \le\ 11 K\,\operatorname{cost}(b_k).
  $$

- **Step $k\in\mathcal C$ with $D_k \ge \rho$ (coarse turn):**
  Fix $c\in\mathbb T^2$ and set $D := D_{k-1}(c)$, $D' := \operatorname{int}(f_k(D))$, $L_k := \operatorname{Lip}_d(f_k^{-1}|_{\Omega_k})$. For $u\in B_\rho(c)\setminus F_{k-1}^{-1}(\partial\Omega_k)$, put $z := F_{k-1}(u)$.
  - If $z\notin D$, then $\operatorname{dist}(z, D^c) = 0$, so the $k-1$ integrand equals its maximum $\log(\rho/\delta)$ and the increment is $\le 0$.
  - If $z\in D\setminus\partial\Omega_k$, then $f_k(z)\in D'$, so $a := \operatorname{dist}(z, \partial D) > 0$ and $b := \operatorname{dist}(f_k(z), \partial D') > 0$. Since $\frac{\max(a,\delta)}{\max(b,\delta)} \le \max(a/b, 1)$ for all $a,b,\delta > 0$, the increment is at most $\log^+(a/b) \ge 0$.
  Changing variables $z = F_{k-1}(u)$, dropping the restriction to $F_{k-1}(B_\rho(c))$, and applying Theorem 3.5 Case B (equation (3.4), with $D_k\max(D_k,\rho) = D_k^2$) gives
  $$
  \frac{1}{\pi\rho^2}\int_{\mathbb T^2}\big(\Phi_k(c) - \Phi_{k-1}(c)\big)\,dc
  \le \frac{1}{\pi\rho^2}\int_{\mathbb T^2}\int_{D\setminus\partial\Omega_k}\log^+\frac{\operatorname{dist}(z,\partial D)}{\operatorname{dist}(f_k(z),\partial D')}\,dz\,dc
  \le |\Omega_k|\log^+ L_k + 15 D_k^2.
  $$

- **Step $k\in\mathcal C$ with $D_k < \rho$ (fine turn, where $D_k(c) = D_{k-1}(c) =: D$):**
  For $u\in B_\rho(c)$ with $z := F_{k-1}(u)$:
  - If $z\notin\Omega_k$, then $F_k(u) = z$ and $D_k(c) = D_{k-1}(c)$, so the increment is $0$.
  - If $z\in\Omega_k$, then $f_k(z)\in\Omega_k$, so $d(f_k(z), z) \le D_k$. By $1$-Lipschitzness of $w\mapsto\operatorname{dist}(w, D^c)$, $\operatorname{dist}(z, D^c) \le \operatorname{dist}(f_k(z), D^c) + D_k$, hence $\max(\operatorname{dist}(z, D^c), \delta) \le \max(\operatorname{dist}(f_k(z), D^c), \delta) + D_k$, giving
    $$
    \log\frac{\max(\operatorname{dist}(z, D^c), \delta)}{\max(\operatorname{dist}(f_k(z), D^c), \delta)} \ \le\ \log\!\left(1 + \frac{D_k}{\delta}\right).
    $$
  Averaging over $c\in\mathbb T^2$ via Tonelli's theorem (using $|\{c : u\in B_\rho(c)\}| = \pi\rho^2$ and $|F_{k-1}^{-1}(\Omega_k)| = |\Omega_k|$) yields
  $$
  \frac{1}{\pi\rho^2}\int_{\mathbb T^2}\big(\Phi_k(c) - \Phi_{k-1}(c)\big)\,dc
  \ \le\ |\Omega_k|\log\!\left(1 + \frac{D_k}{\delta}\right).
  $$

- **Conclusion (two-disk disjointness):**
  Summing over $k = 1,\dots,N$ yields
  $$
  \frac{1}{\pi\rho^2}\int_{\mathbb T^2}\Phi_N(c)\,dc
  \ \le\ \frac32 + 11 K A_S + A_{\mathrm{Lip}} + 15\sum_{\substack{i\in\mathcal C \\ D_i \ge \rho}} D_i^2 + \sum_{\substack{i\in\mathcal C \\ D_i < \rho}} |\Omega_i|\log\!\left(1 + \frac{D_i}{\delta}\right).
  \tag{5.2}
  $$
  Now take any $(u,v)\in\operatorname{supp}(\pi)$ with $d(u,v) \ge 4\rho$, and any $c_1\in B_\rho(u)$, $c_2\in B_\rho(v)$. Then $d(c_1, c_2) \ge d(u,v) - d(u,c_1) - d(v,c_2) > 4\rho - 2\rho = 2\rho$, so $D_0(c_1)\cap D_0(c_2) = \emptyset$. Since every step defining $D_k(c)$ applies either a bijection, the interior of a bijection, or the identity, induction on $k$ gives $D_N(c_1)\cap D_N(c_2) = \emptyset$.
  Set $r_1 := \operatorname{dist}(F(u), D_N(c_1)^c) \ge 0$ and $r_2 := \operatorname{dist}(F(v), D_N(c_2)^c) \ge 0$. If $r_1 > 0$ and $r_2 > 0$, then $F(u)\in D_N(c_1)$ and $F(v)\in D_N(c_2) \subset D_N(c_1)^c$, forcing $r_1 \le d(Fu, Fv)$; otherwise $\min(r_1, r_2) = 0 \le d(Fu, Fv)$. Hence $\min(\max(r_1,\delta), \max(r_2,\delta)) \le \max(d(Fu, Fv), \delta)$. Because both $\log\frac{\rho}{\max(r_1,\delta)}$ and $\log\frac{\rho}{\max(r_2,\delta)}$ are nonnegative,
  $$
  \log^+\frac{\rho}{\max(d(Fu, Fv), \delta)}
  \ \le\ \log\frac{\rho}{\max(r_1,\delta)} + \log\frac{\rho}{\max(r_2,\delta)}.
  $$
  Averaging over $(c_1, c_2)\in B_\rho(u)\times B_\rho(v)$ and integrating against $\pi(du, dv)$ (using $\pi_1, \pi_2 \le \mathrm{Leb}$ and $c\in B_\rho(u) \iff u\in B_\rho(c)$) bounds the left-hand side of (5.1) by $\frac{2}{\pi\rho^2}\int_{\mathbb T^2}\Phi_N(c)\,dc$. Combining with (5.2) proves (5.1). $\square$

**Corollary 5.2 (Unconditional bilinear and $\Omega(\sqrt{L})$ lower bounds for $K$-shears + convex bi-Lipschitz maps).** *Under the hypotheses of Theorem 5.1, suppose $|F(A_1)\triangle E| \le \eta \le \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon < \kappa/64$ ($\kappa\in(0,1/2)$). Set $A_C := \sum_{i\in\mathcal C} D_i^2$ and $A_{\mathrm{area}} := \sum_{i\in\mathcal C} |\Omega_i| \le A_C$. Then*
$$
\frac{\kappa}{16}\log\frac{\kappa}{64\varepsilon}
\ \le\ \left(1 + \frac{32 A_{\mathrm{area}}}{\kappa}\right)\big(3 + 22 K A_S + 2 A_{\mathrm{Lip}} + 32 A_C\big) + 2 A_{\mathrm{area}}.
\tag{5.3}
$$
*In particular, with NO restriction on the number of shear direction switches or the number/sizes of localized turns,*
$$
K A_S + A_{\mathrm{Lip}} + A_C \ >\ \frac{\kappa}{129}\sqrt{\log\frac{\kappa}{64\varepsilon}} - 1.
\tag{5.4}
$$
*(Moreover, if $A_{\mathrm{area}} = O(1)$ then $K A_S + A_{\mathrm{Lip}} + A_C = \Omega(L)$, and if $A_{\mathrm{area}} = O(\log L)$ then $K A_S + A_{\mathrm{Lip}} + A_C = \Omega(L/\log L)$.)*

*Proof.* Pull back the scale-$\varepsilon$ matching from Theorem 1.1 Step 1 to obtain a measure $\pi$ of mass $>\kappa/8$ with both marginals $\le\mathrm{Leb}$, supported off $\mathcal N\times\mathbb T^2 \cup \mathbb T^2\times\mathcal N$, such that $d(u,v)\ge\kappa/16$ and $d(Fu, Fv) < \varepsilon$ on $\operatorname{supp}(\pi)$.
Set $L_0 := \log\frac{\kappa}{64\varepsilon} > 0$, $Q := \max\!\left(1, \left\lceil\frac{32 A_{\mathrm{area}}}{\kappa}\right\rceil\right)\in\mathbb N$, and $R := \exp(L_0 / Q) > 1$. Define $\delta_q := \varepsilon R^{q-1}$ and $\rho_q := \varepsilon R^q$ for $q = 1,\dots,Q$. For each $q$, we have $\varepsilon \le \delta_q < \rho_q \le \kappa/64$, so $d(u,v)\ge\kappa/16\ge 4\rho_q$ and $\max(d(Fu,Fv),\delta_q) = \delta_q$ on $\operatorname{supp}(\pi)$. Applying (5.1) with $(\rho_q, \delta_q)$ and splitting the fine sum at $D_i \le \delta_q$ (where $\log(1 + D_i/\delta_q)\le\log 2 < 1$) versus $\delta_q < D_i < \rho_q$ (where $\log(1 + D_i/\delta_q) < \log(1 + R) \le \log(2R) = \log 2 + \log R$ since $R > 1$) gives
$$
\frac{\kappa}{8}\log R
\ \le\ \big(3 + 22 K A_S + 2 A_{\mathrm{Lip}} + 32 A_C\big) + 2\left(\sum_{\delta_q < D_i < \rho_q} |\Omega_i|\right)(\log 2 + \log R).
$$
Since the open intervals $(\delta_q, \rho_q)$ ($q=1,\dots,Q$) are pairwise disjoint, summing over $q = 1,\dots,Q$ gives $\sum_{q=1}^Q \sum_{\delta_q < D_i < \rho_q} |\Omega_i| \le A_{\mathrm{area}}$, and hence
$$
\frac{\kappa}{8} L_0 \ \le\ Q\big(3 + 22 K A_S + 2 A_{\mathrm{Lip}} + 32 A_C\big) + 2(\log 2) A_{\mathrm{area}} + \frac{2 A_{\mathrm{area}}}{Q} L_0.
$$
By choice of $Q$, $\frac{2 A_{\mathrm{area}}}{Q} \le \frac{\kappa}{16}$ and $Q \le 1 + \frac{32 A_{\mathrm{area}}}{\kappa}$; subtracting $\frac{\kappa}{16} L_0$ and using $2\log 2 < 2$ yields (5.3).
For (5.4), set $X := K A_S + A_{\mathrm{Lip}} + A_C \ge A_{\mathrm{area}}$. Using $\kappa < 1/2$, we have $3 + 22 K A_S + 2 A_{\mathrm{Lip}} + 32 A_C \le 32(X + 1)$, $1 + \frac{32 A_{\mathrm{area}}}{\kappa} < \frac{32}{\kappa}(X + 1)$, and $2 A_{\mathrm{area}} < \frac{1}{\kappa}(X + 1)^2$, so (5.3) gives
$$
\frac{\kappa}{16} L_0 \ <\ \frac{1025}{\kappa}(X + 1)^2
\implies X + 1 \ >\ \frac{\kappa}{\sqrt{16400}}\sqrt{L_0} \ >\ \frac{\kappa}{129}\sqrt{L_0}. \qquad \square
$$

**Corollary 5.3 (Unconditional $\Omega(\sqrt{L})$ bound for arbitrary discrete BV shears in rational directions + convex bi-Lipschitz maps — Q2, items 1–3).** *Let $F = f_N\circ\cdots\circ f_1$ be any finite composition of convex bi-Lipschitz maps ($k\in\mathcal C$, as in Theorem 5.1) and discrete BV shears ($k\in\mathcal S$) of the form $f_k(z) = z + G_k(z\cdot k_k)\,e_k\bmod\mathbb Z^2$ ($k_k\in\mathbb Z^2\setminus\{0\}$ primitive, $e_k := k_k^\perp/|k_k|$, $G_k\in BV(\mathbb T)$, total cost $A_S := \sum_{k\in\mathcal S} |k_k|\operatorname{TV}(G_k)$). If $|F(A_1)\triangle E| \le \eta < \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon < \kappa/64$, then both (5.3) and (5.4) hold with $K = 1$. In particular, for arbitrary interleavings of vertical shears, horizontal shears, and rectangle/square turns ($S_V + S_H + R$, where $A_{\mathrm{Lip}} = 0$),*
$$
A_S + A_C \ >\ \frac{\kappa}{129}\sqrt{\log\frac{\kappa}{64\varepsilon}} - 1
$$
*with no dependence on the number of direction switches or the number of turns.*

*Proof.* Identical to Corollary 3.6b: mollify each $G_k$ ($k\in\mathcal S$) to $G_{k,\mu} := G_k * \rho_\mu$ to get smooth steady $1$-shear flows $b_{k,\mu}$ of cost $\le |k_k|\operatorname{TV}(G_k)$ and compositions $F_\mu$ with $|F_\mu(A_1)\triangle F(A_1)|\to 0$ as $\mu\to 0$. Since $\eta < \kappa/8$, choosing $\mu$ small ensures $|F_\mu(A_1)\triangle E| \le \kappa/8$, and applying Corollary 5.2 with $K=1$ to $F_\mu$ yields (5.3) and (5.4). $\square$

---

### 5.2 Flow-Cost Lower Bound for Arbitrary $K$-Shears + Small-Disk Smooth Flows (Q2, Item 4) [PROVED]

The same frozen-disk mechanism pairs naturally with the chord Poincaré inequality of Proposition 3.2b to handle **arbitrary smooth divergence-free flows supported in disks** (charged purely by their smooth flow cost, with no area or Lipschitz charge!) interleaved arbitrarily with $K$-shears.

**Proposition 5.4 (Arbitrary $K$-shears + small-disk smooth divergence-free flows).** *Let $F = f_N\circ\cdots\circ f_1$ be any finite composition where each $f_k$ is either:*
- *$k\in\mathcal S$: the time-one map of a smooth $K$-shear velocity field $b_k$ on $[0,1]\times\mathbb T^2$ ($A_S := \sum_{k\in\mathcal S}\operatorname{cost}(b_k)$); or*
- *$k\in\mathcal D$: the time-one map of a smooth divergence-free velocity field $v_k$ compactly supported in an open disk $B_{r_k}(c_k)\subset\mathbb T^2$ with $0 < r_k \le 1/4$ ($A_D := \sum_{k\in\mathcal D}\operatorname{cost}(v_k)$, $W_D := \sum_{k\in\mathcal D} r_k\,\operatorname{cost}(v_k)$).*

*Suppose $|F(A_1)\triangle E| \le \eta \le \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon < \kappa/64$ ($\kappa\in(0,1/2)$). Then*
$$
\frac{\kappa}{8}\log^+\frac{\kappa/64}{\max(\varepsilon,\ W_D)} \ \le\ 5 + 22 K A_S.
\tag{5.5}
$$
*In particular, if $r_k \le r_{\max}$ for all $k\in\mathcal D$, then*
$$
\frac{\kappa}{8}\log^+\frac{\kappa/64}{\max(\varepsilon,\ r_{\max})} \ \le\ 3 + 22 K A_S + 2 A_D.
\tag{5.6}
$$
*(By the mollification argument of Corollary 3.6b, (5.5)–(5.6) also hold with $K=1$ when $k\in\mathcal S$ are discrete BV shears in arbitrary rational directions and $\eta < \kappa/8$.)*

*Proof.* Set $\rho := \kappa/64 \in (0, 1/4]$ and let $\delta \in [\varepsilon, \rho]$ be arbitrary. Define $D_0(c) := B_\rho(c)$, $D_k(c) := f_k(D_{k-1}(c))$ for $k\in\mathcal S$, and $D_k(c) := D_{k-1}(c)$ for $k\in\mathcal D$ (so every $D_k(c)$ is a smooth diffeomorphic image of $B_\rho(c)$ of area $\pi\rho^2$). Define $\Phi_k(c) := \int_{B_\rho(c)}\log\frac{\rho}{\max(\operatorname{dist}(F_k(u), D_k(c)^c), \delta)}\,du$ as in Theorem 5.1.
- At $k = 0$: $\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\Phi_0(c)\,dc \le \frac32$.
- For $k\in\mathcal S$: exactly as in Theorem 5.1, $\frac{1}{\pi\rho^2}\int_{\mathbb T^2}(\Phi_k(c) - \Phi_{k-1}(c))\,dc \le 11 K\,\operatorname{cost}(b_k)$.
- For $k\in\mathcal D$: $D_k(c) = D_{k-1}(c) =: D$. For every $u\in B_\rho(c)$ with $z := F_{k-1}(u)$, $1$-Lipschitzness of $\operatorname{dist}(\cdot, D^c)$ gives $\max(\operatorname{dist}(z, D^c), \delta) \le \max(\operatorname{dist}(f_k(z), D^c), \delta) + d(f_k(z), z)$, so
  $$
  \log\frac{\max(\operatorname{dist}(z, D^c), \delta)}{\max(\operatorname{dist}(f_k(z), D^c), \delta)}
  \ \le\ \log\!\left(1 + \frac{d(f_k(z), z)}{\delta}\right)
  \ \le\ \frac{d(f_k(z), z)}{\delta}.
  $$
  Averaging over $c\in\mathbb T^2$ with weight $\frac{1}{\pi\rho^2}$ (using area preservation of $F_{k-1}$ and the chord Poincaré bound $\int_{\mathbb T^2} d(f_k(z), z)\,dz \le r_k\,\operatorname{cost}(v_k)$ proved in Proposition 3.2b) gives
  $$
  \frac{1}{\pi\rho^2}\int_{\mathbb T^2}\big(\Phi_k(c) - \Phi_{k-1}(c)\big)\,dc \ \le\ \frac{r_k}{\delta}\,\operatorname{cost}(v_k).
  $$
Summing over $k = 1,\dots,N$ and applying the exact two-disk disjointness argument of Theorem 5.1 to the scale-$\varepsilon$ matching $\pi$ (mass $>\kappa/8$, $d(u,v)\ge\kappa/16 = 4\rho$, $d(Fu, Fv) < \varepsilon \le \delta$) yields
$$
\frac{\kappa}{8}\log\frac{\kappa/64}{\delta} \ \le\ 3 + 22 K A_S + \frac{2 W_D}{\delta} \qquad \forall\,\delta\in[\varepsilon, \kappa/64].
\tag{5.7}
$$
If $W_D < \kappa/64$, choosing $\delta := \max(\varepsilon, W_D) \in [\varepsilon, \kappa/64]$ gives $W_D/\delta \le 1$ and (5.5) (while if $W_D \ge \kappa/64$, the left-hand side of (5.5) is $0$). Similarly, if $r_{\max} < \kappa/64$, choosing $\delta := \max(\varepsilon, r_{\max})$ gives $W_D/\delta \le (r_{\max}/\delta) A_D \le A_D$ and (5.6) (while if $r_{\max}\ge \kappa/64$, the left-hand side of (5.6) is $0$). $\square$

**Theorem 5.5 (Continuous $L^1$-velocity stability of $K$-shear mixing bounds — Q1/Q2) [PROVED — 2026-11-26 14:00 EST].** *Let $b$ be any smooth divergence-free velocity field on $[0,1]\times\mathbb T^2$ with flow $X_t$, and let $v$ be any smooth $K$-shear velocity field on $[0,1]\times\mathbb T^2$ (as in Theorem 3.5) with flow $\widetilde X_t$. Then for every $\rho\in(0, 1/4]$, every $\delta\in(0, \rho]$, and every nonnegative Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\pi_1, \pi_2 \le \mathrm{Leb}$,*
$$
\iint_{\{d(u,u')\ge 4\rho\}} \log^+\frac{\rho}{\max\big(d(X_1 u, X_1 u'),\ \delta\big)}\,d\pi(u, u')
\ \le\ 3 + 22 K\,\operatorname{cost}(v) + \frac{2}{\delta}\|b - v\|_{L^1([0,1]\times\mathbb T^2)}.
\tag{5.8}
$$
*In particular, if $|X_1(A_1)\triangle E| \le \eta \le \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon < \kappa/64$ ($\kappa\in(0,1/2)$), then*
$$
\frac{\kappa}{8}\log^+\frac{\kappa/64}{\max\big(\varepsilon,\ \|b - v\|_{L^1([0,1]\times\mathbb T^2)}\big)} \ \le\ 5 + 22 K\,\operatorname{cost}(v).
\tag{5.9}
$$

*Proof.* Set $D_t(c) := \widetilde X_t(B_\rho(c))$ ($t\in[0,1]$, $c\in\mathbb T^2$). Each $D_t(c)$ is open with $|D_t(c)| = \pi\rho^2$, so $r(t, c, u) := \operatorname{dist}(X_t(u), D_t(c)^c) \le \rho$ everywhere. Define $\Phi(t, c) := \int_{B_\rho(c)} \log\frac{\rho}{\max(r(t, c, u), \delta)}\,du \ge 0$, with $\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\Phi(0, c)\,dc \le \frac32$.

Put $M_0 := \|b\|_\infty + \|v\|_\infty$. For any $0 \le s < t \le 1$ and any $q \in D_s(c)^c$, we have $\widetilde X_t(\widetilde X_s^{-1}(q)) \in D_t(c)^c$ and
$$
d\big(X_t(u),\ \widetilde X_t(\widetilde X_s^{-1}(q))\big)
\le d(X_t(u), X_s(u)) + d(X_s(u), q) + d\big(q, \widetilde X_t(\widetilde X_s^{-1}(q))\big)
\le d(X_s(u), q) + M_0|t - s|.
$$
Taking the infimum over $q\in D_s(c)^c$ and interchanging $s, t$ shows $|r(t, c, u) - r(s, c, u)| \le M_0|t - s|$, so $t\mapsto h(t, c, u) := \log\max(r(t, c, u), \delta)$ is $(M_0/\delta)$-Lipschitz on $[0,1]$ uniformly in $(c, u)$.

Fix $(t, c)$ and $u\in B_\rho(c)$ such that $s\mapsto r(s, c, u)$ and $s\mapsto h(s, c, u)$ are differentiable at $t$, and such that $z\mapsto \operatorname{dist}(z, \partial D_t(c))$ is differentiable at $z(t) := X_t(u)$ whenever $z(t)\in D_t(c)$ (which holds for a.e. $(t, c, u)$ by area preservation of $X_t$).
- If $r(t, c, u) \le \delta$, then $\partial_t h(t, c, u) = 0$ (constant on $\{r < \delta\}$ and local minimum at $r = \delta$).
- If $r(t, c, u) > \delta$, then $z(t) \in D_t(c)$ and $r(t, c, u) \in (\delta, \rho]\subset(0, 1/4]$, so $z(t)$ has a unique closest boundary point $p \in \partial D_t(c)$ (measurable as $p = z(t) - r\nabla_z r$) joined to $z(t)$ by a unique shortest torus lift vector $p - z(t)\in[-1/4, 1/4]^2$. Setting $q_0 := \widetilde X_t^{-1}(p) \in \partial B_\rho(c)$ and $p(s) := \widetilde X_s(q_0) \in \partial D_s(c)$, the smooth function $g(s) := d(X_s(u), p(s))$ satisfies $g(s) \ge r(s, c, u)$ with equality at $s = t$, so $r'(t) = g'(t) = \frac{(v(t, p) - b(t, z(t)))\cdot(p - z(t))}{r(t)}$. Splitting $b(t, z) - v(t, p) = (v(t, z) - v(t, p)) + (b(t, z) - v(t, z))$ yields
  $$
  -\partial_t h(t, c, u)
  \ \le\ \left|\frac{\big(v(t, p) - v(t, z(t))\big)\cdot(p - z(t))}{r(t)^2}\right| + \frac{|b(t, z(t)) - v(t, z(t))|}{\delta}.
  $$

Integrating over $t\in[0,1]$, $u\in B_\rho(c)$, and averaging over $c\in\mathbb T^2$ with weight $\frac{1}{\pi\rho^2}$:
- For the first term, changing variables $z = X_t(u)$ maps $\{u\in B_\rho(c) : r(t,c,u) > \delta\}$ into $D_t(c)$, so dropping the restriction to $X_t(B_\rho(c))$ and applying Theorem 3.5 Case A (since $|\{c : w\in D_t(c)\}| = \pi\rho^2$) bounds it by $11 K\,\operatorname{cost}(v)$.
- For the second term, Tonelli's theorem ($|\{c : u\in B_\rho(c)\}| = \pi\rho^2$) and area preservation of $X_t$ give $\frac{1}{\delta}\int_0^1\int_{\mathbb T^2}|b(t,z) - v(t,z)|\,dz\,dt = \frac{1}{\delta}\|b - v\|_{L^1([0,1]\times\mathbb T^2)}$.

Thus $\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\Phi(1, c)\,dc \le \frac32 + 11 K\,\operatorname{cost}(v) + \frac{1}{\delta}\|b - v\|_{L^1([0,1]\times\mathbb T^2)}$. Since $D_1(c_1)\cap D_1(c_2) = \widetilde X_1(B_\rho(c_1)\cap B_\rho(c_2)) = \emptyset$ whenever $d(c_1, c_2) > 2\rho$, the two-disk disjointness argument of Theorem 5.1 gives (5.8). Taking $\rho := \kappa/64$ and $\delta := \max(\varepsilon, \min(\kappa/64, \|b - v\|_{L^1}))$ on the scale-$\varepsilon$ matching $\pi$ yields (5.9). $\square$

**Corollary 5.6 ($K$-shears + simultaneous high-frequency divergence-free perturbations) [PROVED — 2026-11-26 14:00 EST].** *Let $b = v + w$ on $[0,1]\times\mathbb T^2$, where $v$ is a smooth $K$-shear velocity field and $w$ is a smooth divergence-free velocity field with $\hat w(t, \xi) = 0$ for all $|\xi| < \Lambda$ (for some $\Lambda \ge 1$ and all $t\in[0,1]$). If $|X_1(A_1)\triangle E| \le \eta \le \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon < \kappa/64$, then*
$$
\frac{\kappa}{8}\log^+\frac{\kappa/64}{\max\!\left(\varepsilon,\ \frac{2\sqrt{\log(e+\Lambda)}}{\Lambda}\right)}
\ \le\ 3 + 22 K\,\operatorname{cost}(v) + 2\,\operatorname{cost}(w).
\tag{5.10}
$$

*Proof.* Fix $t\in[0,1]$ and put $s := \frac{\sqrt{\log(e+\Lambda)}}{2\pi\Lambda} > 0$. Writing $w(t) = (w(t) - w(t) *_x p_{s^2}^{(2D)}) + w(t) *_x p_{s^2}^{(2D)}$:
- $\|w(t) - w(t) *_x p_{s^2}^{(2D)}\|_{L^1(\mathbb T^2)} \le \sqrt{\pi}\,s\,\|D_x w(t)\|_{L^1(\mathbb T^2)} = \frac{\sqrt{\log(e+\Lambda)}}{2\sqrt{\pi}\,\Lambda}\|D_x w(t)\|_{L^1(\mathbb T^2)}$;
- since $\widehat{p_{s^2}^{(2D)}}(\xi) = e^{-4\pi^2 s^2 |\xi|^2}$ and $\hat w(t, \xi) = 0$ for $|\xi| < \Lambda$ (in particular $\int_{\mathbb T^2} w(t) = 0$), Plancherel and Lemma 2.4 give $\|w(t) *_x p_{s^2}^{(2D)}\|_{L^1} \le \|w(t) *_x p_{s^2}^{(2D)}\|_{L^2} \le e^{-4\pi^2 s^2\Lambda^2}\|w(t)\|_{L^2} \le \frac{\sqrt{2}}{e+\Lambda}\|D_x w(t)\|_{L^1}$.

Because $\log(e+\Lambda) > 1$ and $\frac{1}{2\sqrt{\pi}} + \sqrt{2} < 2$, summing and integrating over $t\in[0,1]$ gives $\|b - v\|_{L^1([0,1]\times\mathbb T^2)} = \|w\|_{L^1([0,1]\times\mathbb T^2)} \le \frac{2\sqrt{\log(e+\Lambda)}}{\Lambda}\operatorname{cost}(w)$. Applying (5.8) on the scale-$\varepsilon$ matching with $\rho := \kappa/64$ and $\delta := \max(\varepsilon, \frac{2\sqrt{\log(e+\Lambda)}}{\Lambda})$ (when $\delta \le \kappa/64$; trivial otherwise) yields (5.10). $\square$

---

### 5.3 Numerical Verification of Theorems 5.1, 5.5 and Corollary 5.6 [NUMERICAL — 2026-11-26 14:01 EST]

1. **Theorem 5.1 (`scripts/test_truncated_moving_disk.c`, `clang -O2 -lm`, $256\times 256$ periodic 2D Euclidean distance transform, $8\times 8$ center grid):**
   - *3 random interleaved compositions* of $80, 100, 120$ vertical shears, horizontal shears, big rectangle half-turns ($D_i\ge\rho$), and tiny square quarter-turns ($D_i < \rho$) at $(\rho,\delta) \in \{(0.15, 0.01), (0.10, 0.005)\}$: all 6 tests satisfied (5.2) with $\mathrm{LHS}/\mathrm{RHS} \in [0.0251, 0.0422]$.
   - *Adversarial local cat map on $[0, 0.25]^2$ + 8 repeated layers of $25$ tiny turns inside $[0, 0.25]^2$* ($200$ tiny turns concentrated inside the cat-map square): satisfied (5.2) at $(\rho,\delta)=(0.20, 0.005)$ ($\mathrm{LHS}=1.793 \le 19.359$, ratio $0.0926$) and $(0.15, 0.002)$ ($\mathrm{LHS}=1.780 \le 19.797$, ratio $0.0899$).
   - *Global 2-step tent cat map + full layer of $256$ tiny $1/16\times 1/16$ square turns*: satisfied (5.2) at $(\rho,\delta)=(0.20, 0.005)$ ($\mathrm{LHS}=2.251 \le 48.427$, ratio $0.0465$) and $(0.15, 0.002)$ ($\mathrm{LHS}=2.495 \le 49.311$, ratio $0.0506$).
2. **Theorem 5.5 and Corollary 5.6 (`scripts/test_continuous_stability.c`, `clang -O2 -lm`, RK4 flow integration on $192\times 192$ grid, $6\times 6$ center grid):**
   - Simultaneous smooth $K=2$ shear flow $v(t,z) = (A_{\mathrm{sh}}\sin(2\pi y)\cos(2\pi t),\, A_{\mathrm{sh}}\sin(2\pi x)\sin(2\pi t))$ ($A_{\mathrm{sh}}=0.25$) plus high-frequency cellular flow $w = \nabla^\perp(\frac{A_{\mathrm{cell}}}{2\pi\Lambda}\sin(2\pi\Lambda x)\sin(2\pi\Lambda y)(1+\frac12\cos(2\pi t)))$ at $(\Lambda, A_{\mathrm{cell}}) \in \{(4, 0.04), (8, 0.02)\}$ and $(\rho, \delta)\in\{(0.20, 0.02), (0.12, 0.01)\}$.
   - Both cases satisfied the high-frequency $L^1$ bound $\|w\|_{L^1} \le \frac{2\sqrt{\log(e+\Lambda)}}{\Lambda}\operatorname{cost}(w)$ ($0.0271 \le 0.6654$ and $0.0137 \le 0.3739$) and all 4 cases satisfied Theorem 5.5 with $\mathrm{LHS}/\mathrm{RHS} \in [0.0495, 0.0519]$.
3. **Theorem 5.7, Step 2 (`scripts/test_bianchini_iso.c`, `clang -O2 -lm`, Monte Carlo over 36 log-spaced radii $r\in[0.002, 0.25]$):**
   - Tested the Bianchini semi-norm increment bound $\int_{\delta_0}^{1/4}\frac{1}{r|B_r|}\int_{\mathbb T^2}|f_k(B_r(z))\triangle B_r(f_k(z))|\,dz\,dr \le 26 D_k^2$ on five convex isometries: rotated rectangle half-turns ($37^\circ$ and skinny aspect ratio $8:1$), a $25^\circ$-rotated square quarter-turn, and $60^\circ$ / $180^\circ$ disk rotations ($r = 0.10, 0.05$). All five satisfied the bound with $\mathrm{LHS}/(26 D_k^2) \in [0.0281, 0.1202]$.
4. **Lemmas 5.9a and 5.9b (`scripts/test_vortex_and_w1p.c`, `clang -O2 -lm`, $256\times 256$ exact periodic 2D EDT tracking argmin boundary pixels, averaged over $6\times 6$ centers at $\rho = 0.12$):**
   - *Radial vortex static bound (Lemma 5.9a):* Tested three radial vortices — sharp-collar rigid disk rotation ($R=0.20$, $\eta=0.04$), oscillatory annular circular shear ($5$ waves on $[R/2, R]$), and tiny-core vortex ($\varrho_0=0.03 < \rho=0.12$) — across four domains (round disk, $6:1$ sheared ellipse, slit disk with needle tip, cat-map deformed disk). All $12$ cases passed with $\mathrm{LHS}/\mathrm{RHS}_{\mathrm{rad}} \in [0.0028, 0.0095]$.
   - *Morrey $W^{1,p}$ ($p>2$) static bound (Lemma 5.9b):* Tested cellular flow ($k=4$) and sharp localized Gaussian vortex spike ($\sigma=0.03$) on the adversarial slit disk for $p\in\{2.2, 2.5, 3.0, 4.0\}$. All $8$ cases passed with $\mathrm{LHS}/\mathrm{RHS} \in [0.00007, 0.00382]$.

### 5.4 Obstructions to Improving $\Omega(\sqrt{L})$ to $\Omega(L/\log L)$ via Modified Cooperman/Bianchini Functionals [HEURISTIC — 2026-11-26 14:01 EST]

We record three concrete barriers encountered when attempting to upgrade Corollary 5.3 from $\Omega(\sqrt{L})$ to $\Omega(L/\log L)$ for arbitrary interleavings of $S_V + S_H + R$:
1. **Tightness of $\sqrt{L}$ inside (5.1):** If turn areas are distributed uniformly in $\log D$ across $[\varepsilon, \kappa/64]$ with total area $M$ (density $M/L$ per unit $\log D$, as in `sweeping-parallel-bands`), then $\sum_{\delta < D_i < \rho}|\Omega_i|\log(1 + D_i/\delta) \approx \frac{M}{2L}(\log\frac{\rho}{\delta})^2$. Substituting into (5.1) gives $\frac{\kappa}{8} x \le C M + \frac{M}{L} x^2$ for all $x = \log(\rho/\delta)\in[0, L]$, which holds for all $x$ precisely when $M \gtrsim \sqrt{L}$. Thus beating $\sqrt{L}$ requires avoiding the $Q$-fold overcounting of $A_S$ across the $Q$ scale bands.
2. **Failure of crosshair/rectilinear Cooperman distance $r_\times(z, D) := \min(r_x(z, D), r_y(z, D))$:** Replacing Euclidean distance by horizontal/vertical chord distance eliminates the $D_i\rho$ exterior puncture term on axis-parallel rectangles (reducing it to $O(D_i^2\log(1/D_i))$), **but fails catastrophically on shears**: placing two identical vertical combs of horizontal teeth at $x = 1/2$ and $x = 1/2 + \varepsilon$ (tooth/gap height $\varepsilon/2$) and applying a vertical strip shear of shift $\varepsilon/2$ (cost $\varepsilon$) blocks all gaps simultaneously, increasing $\int_D \log(1/r_\times)\,dz$ by $\Omega(1)$ ($\Delta E_\times/\operatorname{cost} = \Omega(1/\varepsilon)$).
3. **Failure of Lipschitz-threshold Bianchini–Cooperman interpolants $E_{\psi_\alpha}(A) := \int_0^{1/4}\frac{dr}{r}\int_A \min(\theta(x, r)/\alpha,\, 1)\,dx$ ($\theta(x,r) := \fint_{B_r(x)}\mathbf 1_{A^c}$):** At $\alpha = 1$ this is Bianchini's semi-norm (Hadžić–Seeger–Smart–Street [2018], `refs/hadzic-seeger-smart-street.pdf` §1.3 & §7, where turns cost $O(D_i^2)$ but shears lose $L$ via the singular-integral counterexample of §6.1–6.2); at $\alpha = 0$ it is Cooperman's energy (`refs/cooperman-shears.pdf`, where shears cost $O(1)$ but tiny turns puncture). For every $\alpha > 0$, turns cost $O(D_i^2/\alpha)$, **but shears still lose $\Omega(L)$ independently of $\alpha$**: placing $90^\circ$-phase-shifted periodic holes of density $\sim \alpha$ at scales $2^{-kM}$ ($k=1,\dots,L-1$) on the two sides of a sharp vertical shear $\{x_1 = 0\}$ causes $\theta_L$ to rise while $\theta_L + \theta_R < \alpha$ (inside the ramp $\psi'_\alpha = 1/\alpha$) and fall while $\theta_L + \theta_R > \alpha$ (on the plateau $\psi'_\alpha = 0$), yielding $|\frac{d}{dt} E_{\psi_\alpha}| \ge c L$ independent of $\alpha$.
4. **Failure of the soft $\alpha$-density radius $r_\alpha(z, D) := \inf\{r > 0 : \fint_{B_r(z)}\mathbf 1_{D^c} \ge \alpha\}$ ($\alpha\in(0, 1/4]$) on shears (Van der Corput Alignment Counterexample):** Although $r_\alpha$ satisfies the two-disk inequality $\min(r_{1/8}(z_1, D_1), r_{1/8}(z_2, D_2)) \le d(z_1, z_2)$ for disjoint sets, $\int_D \log(1/r_\alpha)\,dz$ is **not** controlled by shear cost: partition $\mathbb T^2$ into $N M$ thin vertical strips of width $1/(N M)$ ($N$ large fixed, $M\to\infty$), each containing white rectangles of height $0.1/M$ repeated vertically with period $1/M$ and equidistributed (van der Corput) vertical phases $\phi_j \in [0, 1/M)$. Before shearing, on area $\ge 1 - O(1/N)$ every ball $B_r(z)$ has white density $< 0.2$, so $r_{1/4}(z, D_0) \ge 1/4$. A single vertical shear of cost $\operatorname{TV}(G) \le N$ (independent of $M$) aligns all white rectangles into solid horizontal stripes $[0, 0.1/M]\pmod{1/M}$, dropping $r_{1/4}(z, D_1) \le 0.1/M$ on area $0.1$ and increasing $\int \log(1/r_{1/4})$ by $\Omega(\log M)$ at bounded cost $O(N)$.
5. **Failure of Cooperman's static bound for general $W^{1,p}$ flows at $p \le 2$ (Needle-Tip Spike Counterexample):** Lemma 5.9b below shows that Cooperman's moving-disk energy handles arbitrary $W^{1,p}$ velocity fields for every $p > 2$, and this threshold $p = 2$ is sharp for Cooperman's functional: if $D(c) = X(B_\rho(c))$ has a boundary needle of width $\delta$ poking to a tip $p_0$ (achieved on a set of centers $c$ of area $\sim\rho^2$ by pinching a $\rho\times(\delta^2/\rho)$ strip into $B_\delta(p_0)$), a radial velocity spike $w$ supported in $B_\delta(p_0)$ with $|w(p_0)| = 1$ has $\|D_x w\|_{L^p} \sim \delta^{2/p-1}\to 0$ (for $p < 2$) and $\|D_x w\|_{L^2} \sim (\log(\rho/\delta))^{-1/2}\to 0$ (logarithmic spike at $p = 2$), yet produces $-\frac{d}{dt}\frac{1}{\pi\rho^2}\int \Phi_t(c)\,dc \gtrsim \rho$ via the Voronoi cell of $p_0$ inside $D(c)$.
6. **Attempts to beat $O(L/\log L)$ in $S_V + S_H + R$ via 2D sweeping / shear commutators:** Any smooth stretching mechanism (including local Arnold cat maps swept across $\mathbb T^2$ through boxes $Q_k$ of area $a_k$ and cost $B_k a_k$) is capped at average log-stretch $\int\log|DX_1|_{\mathrm{op}}\,dz \le \sum B_k a_k = B$, regardless of how particles are teleported through the boxes. In cut-and-paste mode, the exact torus commutator $T_2 := S_{\mathrm{stair},\ell}^{-1}\circ H_\ell^{-1}\circ S_{\mathrm{stair},\ell}\circ H_\ell$ — where $H_\ell$ shifts top halves of $\ell$-rows horizontally by $\frac12 B\ell$ ($\operatorname{TV} = B$) and $S_{\mathrm{stair},\ell}(x,y) = (x, y + \ell\lfloor B x/\ell\rfloor)$ ($\operatorname{TV} = B$) — realizes an exact vertical shift of $\frac12 B^2\ell$ on top halves of $\ell$-rows at cost $4B$ with zero turns, refining $A_1 \to A_{B^{-2}}$ in 4 pure shears; however, reusing $S_{\mathrm{stair}}$ across $J$ scales fails because $S_{\mathrm{stair},h}$ shifts $y\bmod\ell_j$ in an $x$-dependent way that breaks commutation with $H_{\ell_j}^{-1}$, while the difference $S_{\mathrm{stair},\ell_{j-1}} - S_{\mathrm{stair},\ell_j}$ is a sawtooth of total variation $2B$ at every level. Likewise, iterating $K$-fold commutators multiplies cost by $2^K$. No $S_V + S_H + R$ mechanism improving on $O(L/\log L)$ was found.

### 5.5 Generalization of Hadžić–Seeger–Smart–Street (2018) Theorem 7.1 via the Bianchini Semi-Norm [PROVED — 2026-11-26 14:10 EST]

Theorem 7.1 of Hadžić–Seeger–Smart–Street (2018, `refs/hadzic-seeger-smart-street.pdf`) proves $\sum r_i^2 \ge C^{-1}\log(1/\varepsilon)$ for compositions of $90^\circ$ rotations of squares alone using the truncated Bianchini semi-norm
$$
\|\mathbf 1_A\|_{B(\delta_0)} \ :=\ \int_{\delta_0}^{1/4} \frac{dr}{r}\int_{\mathbb T^2}\left|\mathbf 1_A(x) - \fint_{B_r(x)} \mathbf 1_A(y)\,dy\right|dx \qquad (\delta_0 \in (0, 1/4)).
$$
We extend their Lemmas 7.2–7.3 and Proposition 2.1 to arbitrary **convex isometries** (including arbitrary-angle rectangle half-turns, rotated square quarter-turns, and disk rotations of radius $\le 1/4$) interleaved arbitrarily with rational BV shears and general smooth divergence-free flows, showing that the sharp $\Omega(L)$ lower bound on $A_C$ persists whenever the shear/smooth-flow cost is below a fixed threshold $\frac{\kappa}{16}$.

**Theorem 5.7 (Bianchini semi-norm bound for convex isometries + rational BV shears + smooth flows).** *Let $F = f_N\circ\cdots\circ f_1$ be any finite composition of area-preserving bijections on $\mathbb T^2$ of three types:*
1. ***Convex isometries ($k\in\mathcal C$):*** *$f_k$ fixes $\mathbb T^2\setminus\Omega_k$ pointwise and maps $\Omega_k$ onto itself isometrically in the torus metric $d$, where $\Omega_k$ is the injective projection of an open bounded convex set $\widehat\Omega_k\subset\mathbb R^2$ of Euclidean diameter $D_k$. Set $A_C := \sum_{k\in\mathcal C} D_k^2$.*
2. ***Discrete BV shears ($k\in\mathcal S$):*** *$f_k(z) = z + G_k(z\cdot k_k)\,e_k\bmod\mathbb Z^2$ with primitive $k_k\in\mathbb Z^2\setminus\{0\}$, $e_k := k_k^\perp/|k_k|$, $G_k\in BV(\mathbb T)$, and $A_S := \sum_{k\in\mathcal S}|k_k|\operatorname{TV}(G_k)$.*
3. ***Arbitrary smooth divergence-free flows ($k\in\mathcal F$):*** *$f_k$ is the time-one map of a smooth divergence-free velocity field $b_k$ on $[0,1]\times\mathbb T^2$, with $A_F := \sum_{k\in\mathcal F}\operatorname{cost}(b_k)$.*

*If $|F(A_1)\triangle E| \le \eta \le \kappa/16$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon \in (0, 1/8)$ ($\kappa\in(0, 1/2)$), then*
$$
\left(\frac{\kappa}{8} - \frac{1}{\pi} A_S - A_F\right)\log\frac{1}{8\varepsilon} \ \le\ 1 + 26\,A_C.
\tag{5.11}
$$
*In particular, whenever $\frac{1}{\pi} A_S + A_F \le \frac{\kappa}{16}$ (including the pure convex-isometry case $A_S = A_F = 0$),*
$$
A_C \ \ge\ \frac{\kappa}{416}\log\frac{1}{8\varepsilon} - \frac{1}{26}.
\tag{5.12}
$$

*Proof.* Set $\delta_0 := 2\varepsilon \in (0, 1/4)$, so $\log\frac{1}{4\delta_0} = \log\frac{1}{8\varepsilon}$.

**Step 1 (Endpoint and tolerance bounds).**
- *Initial set $A_1$:* For $r\in(0, 1/4)$, $\mathbf 1_{A_1}$ is constant on $B_r(x)$ outside the $r$-neighborhood of $\partial A_1 = \{y=0\}\cup\{y=1/2\}$ (area $4r$), so $\|\mathbf 1_{A_1}\|_{B(\delta_0)} \le \int_{\delta_0}^{1/4}\frac{4r}{r}\,dr \le 1$.
- *Tolerance:* For any measurable $E_1, E_2\subset\mathbb T^2$, by the triangle inequality and Tonelli's theorem,
  $$
  \big|\|\mathbf 1_{E_1}\|_{B(\delta_0)} - \|\mathbf 1_{E_2}\|_{B(\delta_0)}\big|
  \le \int_{\delta_0}^{1/4}\frac{dr}{r}\int_{\mathbb T^2}\left(|\mathbf 1_{E_1}(x)-\mathbf 1_{E_2}(x)| + \fint_{B_r(x)}|\mathbf 1_{E_1}(y)-\mathbf 1_{E_2}(y)|\,dy\right)dx
  = 2|E_1\triangle E_2|\log\frac{1}{4\delta_0}.
  $$
- *Mixed set $E$:* For every $r\in[2\varepsilon, 1/4]$ and $x\in\mathbb T^2$, every $z\in B_{r-\varepsilon}(x)$ satisfies $B_\varepsilon(z)\subset B_r(x)$ and $|B_\varepsilon(z)\cap E|\ge\kappa\pi\varepsilon^2$. Averaging over $z\in B_{r-\varepsilon}(x)$ and using $r-\varepsilon\ge r/2$ (so $|B_{r-\varepsilon}(x)| = \pi(r-\varepsilon)^2 \ge \frac14|B_r(x)|$) yields $|B_r(x)\cap E| \ge \frac{\kappa}{4}|B_r(x)|$, and symmetrically $|B_r(x)\cap E^c| \ge \frac{\kappa}{4}|B_r(x)|$. Hence $|\mathbf 1_E(x) - \fint_{B_r(x)}\mathbf 1_E| \ge \frac{\kappa}{4}$ everywhere, giving $\|\mathbf 1_E\|_{B(2\varepsilon)} \ge \frac{\kappa}{4}\log\frac{1}{8\varepsilon}$. Since $\eta \le \kappa/16$,
  $$
  \|\mathbf 1_{F(A_1)}\|_{B(2\varepsilon)} - \|\mathbf 1_{A_1}\|_{B(2\varepsilon)}
  \ \ge\ \left(\frac{\kappa}{4} - 2\eta\right)\log\frac{1}{8\varepsilon} - 1
  \ \ge\ \frac{\kappa}{8}\log\frac{1}{8\varepsilon} - 1.
  $$

**Step 2 (Convex isometry $k\in\mathcal C$; extending HSSS Lemmas 7.2–7.3).**
For any area-preserving bijection $u$ on $\mathbb T^2$ and measurable $A\subset\mathbb T^2$, changing variables $x = u(z)$ in $\|\mathbf 1_{u(A)}\|_{B(\delta_0)}$ gives the HSSS Lemma 7.2 bound
$$
\big|\|\mathbf 1_{u(A)}\|_{B(\delta_0)} - \|\mathbf 1_A\|_{B(\delta_0)}\big|
\ \le\ \int_{\delta_0}^{1/4}\frac{1}{r|B_r(0)|}\int_{\mathbb T^2}\big|u(B_r(z))\triangle B_r(u(z))\big|\,dz\,dr.
$$
Take $u = f_k$ and split $r\in(\delta_0, 1/4)$ into two ranges:
- *$r \le \min(D_k, 1/4)$:* If $B_r(z)\cap\Omega_k = \emptyset$, then $f_k(B_r(z)) = B_r(z) = B_r(f_k(z))$. If $B_r(z)\subset\Omega_k$, then $d$-isometry of $f_k|_{\Omega_k}$ gives $f_k(B_r(z))\subset B_r(f_k(z))$, and equality of areas ($\pi r^2$) forces $|f_k(B_r(z))\triangle B_r(f_k(z))| = 0$. Hence the symmetric difference is nonzero only when $\operatorname{dist}(z, \partial\Omega_k) < r$. Inside $\Omega_k$, $\operatorname{dist}(z, \partial\Omega_k) = \ell(z)$ has $|\{\ell < r\}|\le \pi D_k r$ (as in Theorem 3.1); outside $\Omega_k$, Steiner's formula gives $|\{z\notin\overline{\Omega_k} : \operatorname{dist}(z, \Omega_k) < r\}| \le \pi D_k r + \pi r^2 \le 2\pi D_k r$. Using $|f_k(B_r(z))\triangle B_r(f_k(z))|\le 2|B_r(0)|$, this range contributes at most $\int_0^{\min(D_k,1/4)}\frac{2\cdot 3\pi D_k r}{r}\,dr \le 6\pi D_k^2$.
- *$D_k < r < 1/4$ (when $D_k < 1/4$):* Because $f_k$ fixes $\Omega_k^c$ pointwise and maps $\Omega_k$ onto $\Omega_k$, we have $f_k(B_r(z))\triangle B_r(z) \subset \Omega_k$ for every $z\in\mathbb T^2$.
  - For $z\in\Omega_k$ (area $|\Omega_k|\le\frac{\pi}{4} D_k^2$), $d(f_k(z), z)\le D_k$ implies $B_r(z)\triangle B_r(f_k(z)) \subset B_{r+D_k}(z)\setminus B_{r-D_k}(z)$ (which embeds isometrically in $\mathbb T^2$ since $r + D_k < 1/2$, with area $4\pi r D_k$). Thus $|f_k(B_r(z))\triangle B_r(f_k(z))| \le |\Omega_k| + 4\pi r D_k \le \frac{17\pi}{4} r D_k$, contributing at most $\int_{D_k}^{1/4}\frac{1}{\pi r^3}\cdot\frac{\pi}{4} D_k^2\cdot\frac{17\pi}{4} r D_k\,dr \le \frac{17\pi}{16} D_k^2$.
  - For $z\notin\Omega_k$ ($f_k(z)=z$), $|f_k(B_r(z))\triangle B_r(z)| \le |\Omega_k|\le\frac{\pi}{4} D_k^2$, and the set is empty unless $B_r(z)$ meets $\Omega_k$ without containing $\Omega_k$. Fixing $x_0\in\Omega_k$, any such $z$ has $p_1, p_2\in\Omega_k$ with $d(z, p_1) < r \le d(z, p_2)$, so $r - D_k \le d(z, x_0) < r + D_k$ (annulus of area $4\pi r D_k$). This contributes at most $\int_{D_k}^{1/4}\frac{1}{\pi r^3}\cdot 4\pi r D_k\cdot\frac{\pi}{4} D_k^2\,dr \le \pi D_k^2$.

Summing both ranges yields $\big|\|\mathbf 1_{f_k(A)}\|_{B(\delta_0)} - \|\mathbf 1_A\|_{B(\delta_0)}\big| \le \frac{129\pi}{16} D_k^2 < 26 D_k^2$.

**Step 3 (Smooth divergence-free flows $k\in\mathcal F$ and rational BV shears $k\in\mathcal S$; HSSS Proposition 2.1).**
For any smooth divergence-free velocity field $b$ on $[0,1]\times\mathbb T^2$ with flow $X_t$ and any measurable $A\subset\mathbb T^2$ ($A_t := X_t(A)$, $f_A := \mathbf 1_A - \mathbf 1_{A^c}\in\{\pm 1\}$), note that $|\mathbf 1_{A_t}(z) - \fint_{B_r(z)}\mathbf 1_{A_t}| = \frac12(1 - f_{A_t}(z)\fint_{B_r(z)} f_{A_t})$ everywhere, so changing variables $z = X_t(x)$, $w = X_t(y)$ gives
$$
\|\mathbf 1_{A_t}\|_{B(\delta_0)} = \frac12\log\frac{1}{4\delta_0} - \frac12\iint_{\mathbb T^2\times\mathbb T^2} f_A(x) f_A(y)\,H_{\delta_0}\big(d(X_t x, X_t y)\big)\,dx\,dy,
$$
where $H_{\delta_0}(s) := \frac{1}{2\pi}(\max(s,\delta_0)^{-2} - 16)_+$ is Lipschitz on $[0,\infty)$ with $H'_{\delta_0}(s) = -\frac{1}{\pi s^3}\mathbf 1_{\{\delta_0 < s < 1/4\}}$ a.e. Differentiating in $t$ (noting that for each fixed $t$, $|\{(x,y): d(X_t x, X_t y)\in\{\delta_0, 1/4\}\}| = 0$) and changing back to $z = X_t(x)$, $w = X_t(y) = z + u$ gives
$$
\frac{d}{dt}\|\mathbf 1_{A_t}\|_{B(\delta_0)}
= \frac{1}{2\pi}\int_{\delta_0 < |u| < 1/4}\int_{\mathbb T^2} f_{A_t}(z) f_{A_t}(z+u)\,\frac{\big(b(t, z+u) - b(t, z)\big)\cdot u}{|u|^4}\,dz\,du.
$$
- *General smooth flow $b_k$ ($k\in\mathcal F$):* Using $|f_{A_t}| = 1$ and $\int_{\mathbb T^2}|b_k(t, z+u) - b_k(t, z)|\,dz \le |u|\,\|D_x b_k(t)\|_{L^1(\mathbb T^2)}$ yields
  $$
  \big|\|\mathbf 1_{f_k(A)}\|_{B(\delta_0)} - \|\mathbf 1_A\|_{B(\delta_0)}\big|
  \le \frac{1}{2\pi}\left(\int_{\delta_0 < |u| < 1/4}\frac{du}{|u|^2}\right)\operatorname{cost}(b_k)
  = \operatorname{cost}(b_k)\,\log\frac{1}{4\delta_0}.
  $$
- *Rational BV shear $f_k(z) = z + G_k(z\cdot k_k)\,e_k$ ($k\in\mathcal S$):* Mollify $G_{k,\mu} := G_k * \rho_\mu$ to get the smooth steady shear $b_{k,\mu}(z) = G_{k,\mu}(z\cdot k_k)\,e_k$ with time-one map $f_{k,\mu}$. Writing $u = \alpha n_k + \eta e_k$ ($n_k = k_k/|k_k|$), we have $|(b_{k,\mu}(z+u) - b_{k,\mu}(z))\cdot u| = |\eta|\,|G_{k,\mu}(z\cdot k_k + |k_k|\alpha) - G_{k,\mu}(z\cdot k_k)|$, whose integral over $z\in\mathbb T^2$ is at most $|\eta|\,|\alpha|\,|k_k|\operatorname{TV}(G_k)$. Integrating over $u = (r\cos\theta, r\sin\theta)$ ($\int_0^{2\pi}|\sin\theta\cos\theta|\,d\theta = 2$) gives
  $$
  \big|\|\mathbf 1_{f_{k,\mu}(A)}\|_{B(\delta_0)} - \|\mathbf 1_A\|_{B(\delta_0)}\big|
  \le \frac{2}{2\pi}|k_k|\operatorname{TV}(G_k)\log\frac{1}{4\delta_0}
  = \frac{1}{\pi}|k_k|\operatorname{TV}(G_k)\log\frac{1}{4\delta_0}.
  $$
  Since $|f_{k,\mu}(A)\triangle f_k(A)|\to 0$ as $\mu\to 0$ (as in Corollary 3.6b), Step 1's tolerance bound at fixed $\delta_0 > 0$ passes the same bound to $f_k$.

Summing Steps 2 and 3 over $k = 1,\dots,N$ and combining with Step 1 proves (5.11), and (5.12) follows immediately. $\square$

*(Remark: Together, Corollary 5.3 and Theorem 5.7 map the full $(A_S, A_C)$ parameter plane for the combined Hadžić–Seeger–Smart–Street §6.3 + §7 model $S_V + S_H + R$: small shear cost $A_S \le \frac{\pi\kappa}{16}$ forces $A_C = \Omega(L)$ by Theorem 5.7; bounded turn area $A_{\mathrm{area}} = O(1)$ forces $A_S + A_C = \Omega(L)$ by Corollary 5.3; and unrestricted $(A_S, A_C)$ still forces $A_S + A_C = \Omega(\sqrt{L})$ by Corollary 5.3. Moreover, Theorem 5.8 below eliminates the $Q$-fold overcounting of $A_C$ in Corollary 5.2 completely, extending the $A_C = \Omega(L)$ regime from $A_S \le \frac{\pi\kappa}{16}$ to ANY bounded shear budget $K A_S = O(1)$.)*

### 5.6 Sharpened Bilinear Bound: Eliminating the $Q$-Fold Overcounting of $A_C$ [PROVED — 2026-11-26 14:15 EST]

In Corollary 5.2, coarse turns ($D_i \ge \rho_q$) were charged $30 D_i^2$ on every band $q$ with $\rho_q \le D_i$, producing a quadratic $A_{\mathrm{area}} A_C$ term that only gave $A_C = \Omega(\sqrt{L})$ even when $A_S = O(1)$. Keeping the sharp scale-dependent factor $D_i \rho_q(1 + \log(D_i/\rho_q))$ from Theorem 3.5 Case B and $\log(1 + D_i/\delta_q) \le D_i/\delta_q$ for tiny turns sums both geometrically across all $Q$ bands, making the bound **linear in $A_C$**.

**Theorem 5.8 (Sharp $A_C$-linear bilinear lower bound for $K$-shears + convex bi-Lipschitz maps).** *Under the hypotheses of Corollary 5.2 (smooth $K$-shears + convex bi-Lipschitz maps, $|F(A_1)\triangle E| \le \eta \le \kappa/8$ with $E$ $\kappa$-mixed at scale $\varepsilon < \kappa/64$, $A_C := \sum_{i\in\mathcal C} D_i^2$, $A_{\mathrm{area}} := \sum_{i\in\mathcal C} |\Omega_i| \le A_C$),*
$$
\frac{\kappa}{16}\log\frac{\kappa}{64\varepsilon}
\ \le\ \left(1 + \frac{32 A_{\mathrm{area}}}{\kappa}\right)\big(3 + 22 K A_S + 2 A_{\mathrm{Lip}}\big) + 90\,A_C.
\tag{5.13}
$$
*By the mollification argument of Corollary 5.3, (5.13) also holds with $K = 1$ for arbitrary finite compositions of discrete BV shears in arbitrary rational directions and convex bi-Lipschitz maps when $\eta < \kappa/8$. In particular, for arbitrary interleavings of $K$-shears (or arbitrary rational BV shears, $K=1$) and convex isometries ($A_{\mathrm{Lip}} = 0$, including $S_V + S_H + R$):*
- *for **any** bounded shear budget $K A_S = O(1)$ (including $A_S = 0$, recovering HSSS Theorem 7.1), $A_C = \Omega(L)$ (more precisely, $A_C \ge \frac{\kappa^2}{11264(1 + K A_S)}\log\frac{\kappa}{64\varepsilon} - \frac{\kappa}{32}$);*
- *for $K A_S = O(\log L)$ or $A_{\mathrm{area}} = O(\log L)$, $K A_S + A_C = \Omega(L/\log L)$;*
- *any construction beating $o(L/\log L)$ must satisfy **both** $K A_S = \omega(\log L)$ and $A_{\mathrm{area}} = \omega(\log L)$, with $K A_S \cdot A_{\mathrm{area}} = \Omega(L)$.*

*Proof.* First sharpen Case B1 ($k\in\mathcal C$, $D_k \ge \rho$) in Theorem 5.1. By Theorem 3.5 Case B (`research.md` lines 682–696), Region 1 contributes at most $|\Omega_k|\log^+ L_k + \pi(1 + e^{-1}) D_k\rho$, and Region 2 contributes at most $\pi\rho(D_k+\rho)\log(1 + D_k/\rho) + \pi D_k\rho$. Since $D_k\ge\rho$, we have $D_k+\rho\le 2 D_k$ and $\log(1 + D_k/\rho)\le \log 2 + \log(D_k/\rho)$, so Region 1 + Region 2 is at most
$$
|\Omega_k|\log^+ L_k + \pi(2 + e^{-1} + 2\log 2) D_k\rho + 2\pi D_k\rho\log\frac{D_k}{\rho}
\ \le\ |\Omega_k|\log^+ L_k + 12\,D_k\rho\left(1 + \log\frac{D_k}{\rho}\right),
$$
using $\pi(2 + e^{-1} + 2\log 2) < 11.8 < 12$ and $2\pi < 12$. Substituting this into (5.2) and applying the two-disk disjointness step of Theorem 5.1 gives, for every $\rho\in(0, 1/4]$ and $\delta\in(0, \rho]$,
$$
\iint_{\{d(u,v)\ge 4\rho\}} \log^+\frac{\rho}{\max(d(Fu, Fv), \delta)}\,d\pi
\ \le\ 3 + 22 K A_S + 2 A_{\mathrm{Lip}} + 24\sum_{\substack{i\in\mathcal C \\ D_i \ge \rho}} D_i\rho\left(1 + \log\frac{D_i}{\rho}\right) + 2\sum_{\substack{i\in\mathcal C \\ D_i < \rho}} |\Omega_i|\log\!\left(1 + \frac{D_i}{\delta}\right).
\tag{5.14}
$$

Now let $\pi$ be the scale-$\varepsilon$ matching of Corollary 5.2 (mass $>\kappa/8$, $d(u,v)\ge\kappa/16$, $d(Fu,Fv)<\varepsilon$), and set $L_0 := \log\frac{\kappa}{64\varepsilon} > 0$, $Q := \max\!\left(1, \lceil 32 A_{\mathrm{area}}/\kappa\rceil\right)\in\mathbb N$, and $R := \exp(L_0 / Q) > 1$.
- If $R < 2$, then $L_0 < Q\log 2 \le (1 + \frac{32 A_{\mathrm{area}}}{\kappa})\log 2$, so $\frac{\kappa}{16} L_0 < \frac{\kappa\log 2}{16} + 2(\log 2) A_{\mathrm{area}} < 3 + 2 A_C$, which immediately implies (5.13).
- Assume now that $R \ge 2$, and set $t := R^{-1}\in(0, 1/2]$, $\delta_q := \varepsilon R^{q-1}$, $\rho_q := \varepsilon R^q$ ($q = 1,\dots,Q$). Apply (5.14) at $(\rho_q, \delta_q)$ and sum over $q = 1,\dots,Q$:
  1. *Coarse-turn sum ($\rho_q \le D_i$):* For each $i\in\mathcal C$ with $\{q : \rho_q \le D_i\}\ne\emptyset$, let $q_{\max} := \max\{q : \rho_q \le D_i\}$. For $q = q_{\max} - j$ ($j\ge 0$), $v_j := \rho_q / D_i \le t^j \le 1$. Because $v\mapsto v(1 + \log(1/v))$ is increasing on $(0, 1]$,
     $$
     24\sum_{\substack{1\le q\le Q \\ \rho_q \le D_i}} D_i\rho_q\left(1 + \log\frac{D_i}{\rho_q}\right)
     \le 24 D_i^2 \sum_{j=0}^\infty t^j\big(1 + j\log(1/t)\big)
     = 24 D_i^2\left(\frac{1}{1-t} + \frac{t\log(1/t)}{(1-t)^2}\right)
     \le 24\left(2 + \frac{4}{e}\right) D_i^2 < 84 D_i^2
     $$
     (using $t\le 1/2$ and $t\log(1/t)\le e^{-1}$). Summing over $i\in\mathcal C$ gives at most $84 A_C$.
  2. *Tiny-turn sum ($D_i \le \delta_q$):* For each $i\in\mathcal C$ with $\{q : \delta_q \ge D_i\}\ne\emptyset$, let $q_{\min} := \min\{q : \delta_q \ge D_i\}$. For $q = q_{\min} + j$ ($j\ge 0$), $D_i / \delta_q \le t^j$. Using $\log(1 + x) \le x$,
     $$
     2\sum_{\substack{1\le q\le Q \\ D_i \le \delta_q}} |\Omega_i|\log\!\left(1 + \frac{D_i}{\delta_q}\right)
     \le 2|\Omega_i|\sum_{j=0}^\infty t^j = \frac{2}{1-t}|\Omega_i| \le 4|\Omega_i|.
     $$
     Summing over $i\in\mathcal C$ gives at most $4 A_{\mathrm{area}}$.
  3. *In-band sum ($\delta_q < D_i < \rho_q$):* Since the open intervals $(\delta_q, \rho_q)$ are pairwise disjoint and $\log(1 + R) \le \log 2 + \log R$, this sum is at most $2(\log 2) A_{\mathrm{area}} + \frac{2 A_{\mathrm{area}}}{Q} L_0$.

Combining all terms (noting $84 A_C + (4 + 2\log 2) A_{\mathrm{area}} < 84 A_C + 6 A_C = 90 A_C$) yields
$$
\frac{\kappa}{8} L_0 \ \le\ Q\big(3 + 22 K A_S + 2 A_{\mathrm{Lip}}\big) + 90 A_C + \frac{2 A_{\mathrm{area}}}{Q} L_0.
$$
Since $\frac{2 A_{\mathrm{area}}}{Q}\le\frac{\kappa}{16}$ and $Q\le 1 + \frac{32 A_{\mathrm{area}}}{\kappa}$, subtracting $\frac{\kappa}{16} L_0$ proves (5.13). $\square$

---

### 5.7 Radial Vortices (Circular Shears) in Pure $L^1$, Simultaneous $K$-Shears + $W^{1,p}$ ($p>2$) Flows, and Multi-Scale Smooth Disk Flows (Q1 & Q2, Item 4) [PROVED — 2026-11-26 14:35 EST]

We prove two new static Cooperman estimates for the averaged moving-disk energy:
1. **Lemma 5.9a (Radial vortices / circular shears in pure $L^1$):** A smooth radial vortex $v(z) = \omega(d(z, c_0))\,(z - c_0)^\perp$ supported in $B_R(c_0)$ ($R\le 1/4$) has its rigid-rotation core cancelled identically by $(p - z)^\perp\cdot(p - z) = 0$, leaving a pure radial-shear integral bounded solely by $\|D_x v\|_{L^1}$ (with no $W^{1,p}$ norm, no collar-thickness penalty, and arbitrary winding number) once the shear zone lies outside radius $\varrho_0 \gtrsim \rho$.
2. **Lemma 5.9b (Morrey $W^{1,p}$ estimate, $p > 2$):** Any smooth velocity field $w$ has $|w(p) - w(z)|/r$ bounded pointwise in terms of $M_{\le 1/4}(|D_x w|_F^p)(z)^{1/p}$ alone — independent of where the boundary point $p\in\partial D$ lands — yielding a pure $L^p$ bound on all of $\mathbb T^2$ and a scale-invariant $|B_{r_0}|^{1-1/p}\|D_x w\|_{L^p(B_{r_0})}$ bound for flows localized to $B_{r_0}(c_0)$ ($r_0\ge\rho$).

Together, these yield an exact $\Omega(L)$ bound for simultaneous superpositions $b = v_{\mathrm{sh}} + \sum_m v_m + w$ (**Theorem 5.9**, simultaneously generalizing Cooperman's $K$-shear bound, Crippa–De Lellis for $p > 2$, and macroscopic-core blinking vortices in $L^1$) and an unconditional $\Omega(\sqrt{L})$ bound for arbitrary multi-scale interleavings of $K$-shears, smooth solid-core radial vortices (charged purely by their $L^1$ flow cost!), arbitrary $W^{1,p}$ ($p>2$) smooth disk flows, and convex bi-Lipschitz maps (**Theorem 5.10**, advancing Q2, Item 4).

**Lemma 5.9a (Static Cooperman estimate for radial vortices / circular shears).** *Let $D\subset\mathbb T^2$ be a nonempty open set with $\sup_{z\in D}\operatorname{dist}(z, \partial D) \le \rho \le 1/8$. Let $c_0\in\mathbb T^2$, $R\in(0, 1/4]$, and let $v(z) := \omega(d(z, c_0))\,(z - c_0)^\perp$ be a smooth divergence-free radial vortex supported in $B_R(c_0)$ (where $\omega\in C^\infty([0,\infty))$ satisfies $\omega(\varrho) = 0$ for $\varrho \ge R$, $(z - c_0)^\perp := (-(z_2 - c_{0,2}),\, z_1 - c_{0,1})$ using the unique shortest torus lift in $(-1/2, 1/2)^2$, and $v \equiv 0$ outside $B_R(c_0)$). For a.e. $z\in D$, let $r(z) := \operatorname{dist}(z, \partial D)$ and $p(z)\in\partial D$ be the unique closest boundary point (with shortest lift $p(z) - z\in[-1/8, 1/8]^2$). Then*
$$
\int_D \frac{\big|\big(v(p(z)) - v(z)\big)\cdot(p(z) - z)\big|}{r(z)^2}\,dz
\ \le\ \int_{D\cap B_R(c_0)} |\omega'(d(w, c_0))|\,\Big(40\,d(w, c_0) + 3\rho\,\mathbf 1_{\{d(w, c_0) < 2\rho\}}\Big)\,dw.
\tag{5.15}
$$
*Moreover, $\int_{B_R(c_0)} d(w, c_0)\,|\omega'(d(w, c_0))|\,dw \le \sqrt{2}\,\|D_x v\|_{L^1(\mathbb T^2)}$. In particular, if $\omega'(\varrho) = 0$ for all $\varrho\in(0, \varrho_0)$ ($\varrho_0 > 0$), then*
$$
\int_D \frac{\big|\big(v(p(z)) - v(z)\big)\cdot(p(z) - z)\big|}{r(z)^2}\,dz
\ \le\ \left(40 + 3\,\mathbf 1_{\{\varrho_0 < 2\rho\}}\frac{\rho}{\varrho_0}\right)\int_{D\cap B_R(c_0)} d(w, c_0)\,|\omega'(d(w, c_0))|\,dw.
\tag{5.16}
$$

*Proof.* Translate so $c_0 = 0$. If $v(p(z)) - v(z) \ne 0$, then at least one of $z, p(z)$ lies in $B_R(0)$; since $d(z, p(z)) = r(z) \le \rho \le 1/8$ and $R \le 1/4$, both $z$ and $p(z)$ lie in $B_{R+\rho}(0)\subset B_{3/8}(0)$. Lift $B_{3/8}(0)$ to the Euclidean disk $\{|x| < 3/8\}\subset\mathbb R^2$. For any $z, p\in B_{3/8}(0)$ and any $n\in\mathbb Z^2\setminus\{0\}$, $|p - z + n| \ge |n| - |p| - |z| > 1 - \frac34 = \frac14 > \frac18 \ge d(z, p)$, so the shortest torus lift of $p(z) - z$ is the Euclidean difference $p - z$ itself.

For $z, p \in B_{3/8}(0)$ with $z, p \ne 0$ and $|z|\ne |p|$ (note $\{z = 0\}$ has measure zero and $p = 0$ or $|z| = |p|$ gives zero integrand below), using $(p - z)^\perp\cdot(p - z) = 0$ and $p^\perp\cdot(p - z) = -p^\perp\cdot z = z_1 p_2 - z_2 p_1 = \det[z, p]$:
$$
\big(v(p) - v(z)\big)\cdot(p - z)
= \big(\omega(|p|) - \omega(|z|)\big)\,p^\perp\cdot(p - z) + \omega(|z|)\,(p - z)^\perp\cdot(p - z)
= \big(\omega(|p|) - \omega(|z|)\big)\,\det[z, p].
$$
Since $\omega'(\varrho) = 0$ for $\varrho\ge R$, the fundamental theorem of calculus gives $|\omega(|p|) - \omega(|z|)| \le \int_{(0, R)\cap(\min(|z|,|p|),\,\max(|z|,|p|))} |\omega'(\varrho)|\,d\varrho$. Write $z = \varrho_z e^{i\theta}$ ($\varrho_z > 0$, $\theta\in[0,2\pi)$) and $w := \varrho e^{i\theta}$ ($\varrho\in(0, R)$). Whenever $\varrho$ lies strictly between $\varrho_z = |z|$ and $|p(z)|$, setting $s := \varrho - \varrho_z$ gives $0 < |s| < ||p(z)| - |z|| \le |p(z) - z| = r(z) \le \rho$, so $|w - z| = |s| < r(z)$, which forces $w\in B_{r(z)}(z)\subset D$ (noting $B_{r(z)}(z)\subset B_{R+2\rho}(0)\subset B_{1/2}(0)$ embeds injectively in $\mathbb T^2$, with $d(w, z) = |w - z| < r(z)$). Applying Tonelli's theorem with $dz\,d\varrho = \varrho_z\,d\varrho_z\,d\theta\,d\varrho = \frac{\varrho_z}{\varrho}\,d\varrho_z\,dw$ yields
$$
\int_D \frac{\big|\big(v(p(z)) - v(z)\big)\cdot(p(z) - z)\big|}{r(z)^2}\,dz
\ \le\ \int_{D\cap B_R(0)} |\omega'(|w|)|\,|w|\,\widetilde J(w)\,dw,
$$
where, for $w = \varrho e^{i\theta}\in D\cap B_R(0)$ and $E(\varrho,\theta) := \{s\in(-\rho, \min(\rho,\varrho)) : z := (\varrho - s)e^{i\theta}\in D,\ \varrho\text{ strictly between }\varrho - s\text{ and }|p(z)|\}$,
$$
\widetilde J(w) \ :=\ \int_{E(\varrho,\theta)} \frac{|\det[z, p(z)]|}{r(z)^2}\,\frac{\varrho_z}{\varrho^2}\,ds \qquad (\varrho_z := \varrho - s).
$$

Fix $w = \varrho e^{i\theta}\in D\cap B_R(0)$ and set $d := \operatorname{dist}(w, \partial D) > 0$. For every $s\in E(\varrho,\theta)$, writing $r := r(z)$ and $p := p(z)$, we have $0 < |s| < r \le \rho$, $r \le d + |s|$, $d \le r + |s| < 2r$ (so $r > d/2$), and $r^2 - s^2 = (r - |s|)(r + |s|) < 3|s|d$ whenever $|s| > d$. Moreover, letting $\beta\in[0,\pi]$ be the angle between $z$ and $p$, the law of cosines gives $r^2 = (|p| - |z|)^2 + 4|z|\,|p|\sin^2(\beta/2) \ge s^2 + 4|z|\,|p|\sin^2(\beta/2)$, so
$$
|\det[z, p]|^2 = |z|^2 |p|^2 \sin^2\beta \le |z|\,|p|\cdot 4|z|\,|p|\sin^2(\beta/2) \le |z|\,|p|\,(r^2 - s^2).
$$
We also have $|\det[z, p]| = |\det[z, p - z]| \le |z|\,r$ and $|\det[z, p]| = |\det[p, z - p]| \le |p|\,r$. Split $E(\varrho, \theta)$ into four subregions:
- *Region 1a ($|s| \le \varrho/2$ and $r \le 2\varrho$):* Here $\varrho_z \in [\frac12\varrho, \frac32\varrho]$ and $|p| \le \varrho_z + r \le \frac72\varrho$, so $\frac{\varrho_z\sqrt{\varrho_z |p|}}{\varrho^2} \le \frac{3\sqrt{21}}{4} < 3.5$. Integrating $\frac{\sqrt{r^2 - s^2}}{r^2}$ exactly as in Theorem 3.5 Case A ($\le \frac{2}{d}$ for $|s|\le d$, $\le \frac{\sqrt{3d}}{|s|^{3/2}}$ for $|s| > d$) gives at most $3.5(4 + 4\sqrt{3}) < 38.25$.
- *Region 1b ($|s| \le \varrho/2$ and $r > 2\varrho$):* Using $|\det[z, p]|\le \varrho_z r$, the integrand is $\le \frac{\varrho_z^2}{\varrho^2 r} \le \frac{9}{8\varrho}$, integrating over $|s|\le\varrho/2$ (measure $\varrho$) to at most $\frac98 = 1.125$.
- *Region 2 ($s\in(\varrho/2, \varrho)$):* Here $0 < \varrho_z < \varrho/2$ and $r > s > \varrho/2$, so $\frac{\varrho_z^2}{\varrho^2 r} < \frac{1}{2\varrho}$, integrating over length $\varrho/2$ to at most $\frac14 = 0.25$.
- *Region 3 ($s\in(-\rho, -\varrho/2)$):* Empty if $\varrho \ge 2\rho$. When $\varrho < 2\rho$, we have $\varrho_z = \varrho + |s| > \varrho$, so $\varrho$ lying between $\varrho_z$ and $|p|$ forces $|p| < \varrho$. Using $|\det[z, p]|\le |p|\,r < \varrho\,r$ and $r > |s|$ gives
  $$
  \frac{|\det[z, p]|}{r^2}\frac{\varrho_z}{\varrho^2} < \frac{\varrho + |s|}{\varrho\,r} < \frac{1}{|s|} + \frac{1}{\varrho},
  $$
  whose integral over $|s|\in(\varrho/2, \rho)$ is $\log\frac{2\rho}{\varrho} + \frac{\rho}{\varrho} - \frac12 \le \left(\frac{2\rho}{\varrho} - 1\right) + \frac{\rho}{\varrho} - \frac12 < 3\frac{\rho}{\varrho}$.

Summing all regions (noting $38.25 + 1.125 + 0.25 = 39.625 < 40$) gives $\widetilde J(w) \le 40 + 3\frac{\rho}{\varrho}\mathbf 1_{\{\varrho < 2\rho\}}$, proving (5.15). Finally, in the orthonormal polar frame $\{e_\varrho, e_\theta\}$ on $B_R(0)\setminus\{0\}$, $v = \varrho\omega(\varrho) e_\theta$ has $(D_x v) e_\varrho = (\omega(\varrho) + \varrho\omega'(\varrho)) e_\theta$ and $(D_x v) e_\theta = -\omega(\varrho) e_\varrho$, so
$$
|D_x v|_F^2 = \big(\omega(\varrho) + \varrho\omega'(\varrho)\big)^2 + \omega(\varrho)^2 = 2\left(\omega(\varrho) + \frac12\varrho\omega'(\varrho)\right)^2 + \frac12\big(\varrho\omega'(\varrho)\big)^2 \ge \frac12\big(\varrho\omega'(\varrho)\big)^2.
$$
Hence $\varrho|\omega'(\varrho)| \le \sqrt{2}\,|D_x v|_F$ pointwise, giving $\int_{B_R(c_0)} d(w, c_0)|\omega'(d(w, c_0))|\,dw \le \sqrt{2}\|D_x v\|_{L^1(\mathbb T^2)}$ and (5.16). $\square$

**Lemma 5.9b (Morrey $W^{1,p}$ static Cooperman estimate for $p > 2$).** *Let $D\subset\mathbb T^2$ be a nonempty open set with $\sup_{z\in D}\operatorname{dist}(z, \partial D) \le \rho \le 1/8$, let $w : \mathbb T^2 \to \mathbb R^2$ be smooth, and let $p > 2$. Define the truncated maximal operator $M_{\le 1/4}(g)(z) := \sup_{0 < R \le 1/4} \fint_{B_R(z)} g(y)\,dy$. Then for a.e. $z\in D$, with $r(z) := \operatorname{dist}(z, \partial D)\in(0, \rho]$ and closest boundary point $p(z)\in\partial D$,*
$$
\frac{|w(p(z)) - w(z)|}{r(z)} \ \le\ 8\cdot 2^{1/p}\left(\frac{p - 1}{p - 2}\right)^{1 - 1/p}\Big(M_{\le 1/4}\big(|D_x w|_F^p\big)(z)\Big)^{1/p}.
\tag{5.17}
$$
*Moreover, for every measurable set $E\subset\mathbb T^2$ with $|E| > 0$,*
$$
\int_E 8\cdot 2^{1/p}\left(\frac{p - 1}{p - 2}\right)^{1 - 1/p}\Big(M_{\le 1/4}\big(|D_x w|_F^p\big)(z)\Big)^{1/p}\,dz
\ \le\ \frac{34 p}{p - 2}\,|E|^{1 - 1/p}\,\|D_x w\|_{L^p(\mathbb T^2)}.
\tag{5.18}
$$
*In particular, taking $E = \mathbb T^2$ gives $\le \frac{34 p}{p - 2}\|D_x w\|_{L^p(\mathbb T^2)}$; and if $\operatorname{supp}(w)\subset B_{r_0}(c_0)$ with $r_0\in[\rho, 1/4]$, then $w(p(z)) - w(z) = 0$ for all $z\in D\setminus B_{2 r_0}(c_0)$, and taking $E = B_{2 r_0}(c_0)$ ($|E|\le 4|B_{r_0}|$) yields*
$$
\int_{B_{2 r_0}(c_0)} 8\cdot 2^{1/p}\left(\frac{p - 1}{p - 2}\right)^{1 - 1/p}\Big(M_{\le 1/4}\big(|D_x w|_F^p\big)(z)\Big)^{1/p}\,dz
\ \le\ \frac{68 p}{p - 2}\,|B_{r_0}|^{1 - 1/p}\,\|D_x w\|_{L^p(B_{r_0}(c_0))}.
\tag{5.19}
$$

*Proof.* Fix $z\in D$ with $r := r(z)\in(0, \rho]\subset(0, 1/8]$ and closest boundary point $p(z)\in\partial D$. Lift $w$ to a $\mathbb Z^2$-periodic smooth field $\tilde w$ on $\mathbb R^2$, pick lifts $\tilde z, \tilde p\in\mathbb R^2$ with $|\tilde p - \tilde z| = r$, and set $m := \frac{\tilde z + \tilde p}{2}$. Then $B_{r/2}(m)\subset B_r(\tilde z)\cap B_r(\tilde p)$, and $B_r(\tilde z)\cup B_r(\tilde p)\subset B_{2r}(\tilde z)$ (which embeds isometrically in $\mathbb T^2$ since $2r \le 1/4$). Averaging $|\tilde w(\tilde p) - \tilde w(\tilde z)| \le |\tilde w(\tilde p) - \tilde w(\zeta)| + |\tilde w(\zeta) - \tilde w(\tilde z)|$ over $\zeta\in B_{r/2}(m)$ (area $\frac{\pi}{4} r^2$) and applying the fundamental theorem of calculus on the segment from $\tilde z$ to $\zeta$ with the substitution $y = \tilde z + s(\zeta - \tilde z)$ ($d\zeta = s^{-2}\,dy$, $|\zeta - \tilde z| = s^{-1}|y - \tilde z| < r \implies s > |y - \tilde z|/r$, $y\in B_r(\tilde z)$) gives
$$
\frac{4}{\pi r^2}\int_{B_{r/2}(m)}|\tilde w(\zeta) - \tilde w(\tilde z)|\,d\zeta
\le \frac{4}{\pi r^2}\int_{B_r(\tilde z)} |D\tilde w(y)|_F\,|y - \tilde z|\left(\int_{|y - \tilde z|/r}^1 s^{-3}\,ds\right)dy
\le \frac{2}{\pi}\int_{B_r(\tilde z)}\frac{|D\tilde w(y)|_F}{|y - \tilde z|}\,dy,
$$
and symmetrically $\frac{2}{\pi}\int_{B_r(\tilde p)}\frac{|D\tilde w(y)|_F}{|y - \tilde p|}\,dy$ for the $\tilde p$ term. Applying Hölder's inequality with $p > 2$ and $p' = \frac{p}{p-1}\in(1, 2)$, using $\left(\int_{B_r(0)}|y|^{-p'}\,dy\right)^{1/p'} = \left(\frac{2\pi(p-1)}{p-2}\right)^{1-1/p} r^{1 - 2/p}$ and $\int_{B_r(\tilde z)}|D\tilde w|_F^p, \int_{B_r(\tilde p)}|D\tilde w|_F^p \le \int_{B_{2r}(\tilde z)}|D\tilde w|_F^p = 4\pi r^2 \fint_{B_{2r}(z)}|D_x w|_F^p$, and dividing by $r$ yields
$$
\frac{|w(p(z)) - w(z)|}{r}
\le \frac{4}{\pi}(2\pi)^{1-1/p}(4\pi)^{1/p}\left(\frac{p-1}{p-2}\right)^{1-1/p}\left(\fint_{B_{2r}(z)}|D_x w|_F^p\right)^{1/p},
$$
which simplifies to (5.17) since $2r \le 1/4$ and $\frac{4}{\pi}(2\pi)^{1-1/p}(4\pi)^{1/p} = 8\cdot 2^{1/p}$.

For (5.18), put $g := |D_x w|_F^p \in L^1(\mathbb T^2)$. For any $\lambda > 0$, $U_\lambda := \{z\in\mathbb T^2 : M_{\le 1/4}(g)(z) > \lambda\}$ is open. Any compact $K\subset U_\lambda$ is covered by finitely many balls $B_{R_i}(x_i)$ ($R_i\le 1/4$) with $\int_{B_{R_i}(x_i)} g > \lambda\pi R_i^2$. Greedy Vitali selection by decreasing radius yields pairwise disjoint balls $B_{R_{i_k}}(x_{i_k})$ such that $K\subset \bigcup_k B_{3 R_{i_k}}(x_{i_k})$. Since every $B_R(x)$ ($R\le 1/4$) has $|B_R(x)| = \pi R^2$ and $|B_{3R}(x)| \le \pi(3R)^2 = 9|B_R(x)|$, we obtain $|K| \le \frac{9}{\lambda}\|g\|_{L^1(\mathbb T^2)}$, hence $|U_\lambda| \le \frac{9}{\lambda}\|g\|_{L^1(\mathbb T^2)}$. Setting $\lambda_0 := (9\|g\|_1 / |E|)^{1/p}$ (the case $\|g\|_1 = 0$ is trivial), layer-cake integration yields
$$
\int_E \big(M_{\le 1/4}(g)(z)\big)^{1/p}\,dz
= \int_0^\infty \big|E\cap U_{t^p}\big|\,dt
\le \lambda_0|E| + \int_{\lambda_0}^\infty \frac{9\|g\|_1}{t^p}\,dt
= \frac{p}{p-1}\,9^{1/p}\,|E|^{1-1/p}\,\|D_x w\|_{L^p(\mathbb T^2)}.
$$
Multiplying by $8\cdot 2^{1/p}\left(\frac{p-1}{p-2}\right)^{1-1/p}$ gives constant
$$
8\cdot 18^{1/p}\,\frac{p}{(p-1)^{1/p}(p-2)^{1-1/p}}
= 8\cdot 18^{1/p}\left(\frac{p-2}{p-1}\right)^{1/p}\frac{p}{p-2}
< 8\sqrt{18}\,\frac{p}{p-2}
< \frac{34 p}{p-2},
$$
proving (5.18). Finally, if $\operatorname{supp}(w)\subset B_{r_0}(c_0)$ with $r_0 \ge \rho$, then any $z\in D\setminus B_{2 r_0}(c_0)$ has $d(z, c_0) \ge 2 r_0 \ge r_0 + r(z)$ and hence $d(p(z), c_0) \ge d(z, c_0) - r(z) \ge r_0$, so $w(p(z)) = w(z) = 0$. Since $|B_{2 r_0}(c_0)| \le 4\pi r_0^2 = 4|B_{r_0}|$, the constant in (5.19) is bounded by $8\cdot 18^{1/p}\cdot 4^{1-1/p}\,\frac{p}{p-2} = 32\cdot (9/2)^{1/p}\frac{p}{p-2} < 32\sqrt{4.5}\,\frac{p}{p-2} < \frac{68 p}{p-2}$. $\square$

**Theorem 5.9 (Unified exact $\Omega(L)$ lower bound for simultaneous $K$-shears + macroscopic-core radial vortices + $W^{1,p}$ flows, $p > 2$).** *Let $b(t, z) = v_{\mathrm{sh}}(t, z) + \sum_{m=1}^M v_m(t, z) + w(t, z)$ on $[0, 1]\times\mathbb T^2$, where:*
- *$v_{\mathrm{sh}}$ is a smooth $K$-shear velocity field (as in Theorem 3.5);*
- *each $v_m(t, z) = \omega_m(t, d(z, c_m(t)))\,(z - c_m(t))^\perp$ ($1\le m\le M$) is a smooth divergence-free radial vortex supported in $B_{R_m(t)}(c_m(t))$ ($0 < R_m(t) \le 1/4$) whose shear zone stays outside radius $r_0\in(0, 1/4]$, i.e., $\partial_\varrho\omega_m(t, \varrho) = 0$ for all $\varrho\in(0, r_0)$ and $t\in[0, 1]$ (if $M = 0$, set $r_0 := 1/4$);*
- *$w$ is an arbitrary smooth divergence-free velocity field on $[0, 1]\times\mathbb T^2$, and $p > 2$.*

*Let $X_t$ be the flow of $b$. If $|X_1(A_1)\triangle E| \le \eta \le \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon < \min(\kappa/32, 2 r_0)$ ($\kappa\in(0, 1/2)$), then*
$$
\frac{\kappa}{8}\log\frac{\min(\kappa/32,\, 2 r_0)}{\varepsilon}
\ \le\ \frac32 + 11 K\,\operatorname{cost}(v_{\mathrm{sh}}) + 66\sum_{m=1}^M \operatorname{cost}(v_m) + \frac{34 p}{p - 2}\int_0^1 \|D_x w(t)\|_{L^p(\mathbb T^2)}\,dt.
\tag{5.20}
$$

*Proof.* Set $\rho := \min(\kappa/32,\, 2 r_0) \in (\varepsilon, 1/64]\subset(\varepsilon, 1/8]$, so $r_0 \ge \rho/2$, and define $D_t(c) := X_t(B_\rho(c))$ for $t\in[0, 1]$, $c\in\mathbb T^2$. Each $D_t(c)$ is open with $|D_t(c)| = \pi\rho^2$, so $\sup_{z\in D_t(c)}\operatorname{dist}(z, \partial D_t(c)) \le \rho \le 1/8$, and $|\{c : w\in D_t(c)\}| = \pi\rho^2$ for every $w\in\mathbb T^2$. Exactly as in Theorem 3.5 Case A, $t\mapsto E(D_t(c))$ is Lipschitz on $[0, 1]$, and for a.e. $(t, c, z_0)$ with $z = X_t(z_0)\in D_t(c)$ and closest boundary point $p = p(z)\in\partial D_t(c)$ ($r = d(z, p)$),
$$
-\frac{d}{dt}\log r(t, X_t z_0)
\le \left|\frac{\big(v_{\mathrm{sh}}(t, p) - v_{\mathrm{sh}}(t, z)\big)\cdot(p - z)}{r^2}\right|
+ \sum_{m=1}^M \left|\frac{\big(v_m(t, p) - v_m(t, z)\big)\cdot(p - z)}{r^2}\right|
+ \frac{|w(t, p) - w(t, z)|}{r}.
$$
Integrating over $z\in D_t(c)$ and averaging over $c\in\mathbb T^2$ with weight $\frac{1}{\pi\rho^2}$:
- the $v_{\mathrm{sh}}$ term is bounded by $11 K\|D_x v_{\mathrm{sh}}(t)\|_{L^1}$ by Theorem 3.5 Case A;
- each $v_m$ term is bounded by $\sqrt{2}(40 + 3\cdot\frac{\rho}{r_0})\|D_x v_m(t)\|_{L^1} \le 46\sqrt{2}\|D_x v_m(t)\|_{L^1} < 66\|D_x v_m(t)\|_{L^1}$ by Lemma 5.9a (5.16) (using $r_0 \ge \rho/2$ and $|\{c : w\in D_t(c)\}| = \pi\rho^2$);
- the $w$ term is bounded by $\frac{34 p}{p - 2}\|D_x w(t)\|_{L^p(\mathbb T^2)}$ by Lemma 5.9b (5.17)–(5.18) (again using $|\{c : z\in D_t(c)\}| = \pi\rho^2$).

Integrating over $t\in[0, 1]$, adding $\frac{1}{\pi\rho^2}\int E(D_0(c))\,dc - \log\frac{1}{\rho} = \frac32$, and applying the single-disk conclusion of Theorem 3.5 to the scale-$\varepsilon$ matching $\pi$ (mass $>\kappa/8$, $d(u, v) \ge \kappa/16 \ge 2\rho$, $d(X_1 u, X_1 v) < \varepsilon$) proves (5.20). $\square$

**Theorem 5.10 (Multi-scale smooth radial vortices + $W^{1,p}$ disk flows + $K$-shears + convex bi-Lipschitz maps — Q2, Item 4).** *Let $F = f_N\circ\cdots\circ f_1$ be any finite composition of area-preserving bijections on $\mathbb T^2$ of up to four types:*
1. ***Smooth $K$-shears ($k\in\mathcal S$):*** *$f_k$ is the time-one map of a smooth $K$-shear $b_k$ on $[0, 1]\times\mathbb T^2$, with $A_S := \sum_{k\in\mathcal S}\operatorname{cost}(b_k)$.*
2. ***Multi-scale smooth solid-core radial vortices ($k\in\mathcal V$):*** *$f_k$ is the time-one map of a smooth divergence-free radial vortex $v_k(t, z) = \omega_k(t, d(z, c_k))\,(z - c_k)^\perp$ supported in $B_{r_k}(c_k)$ ($0 < r_k \le 1/4$) with fixed inner core ratio $\alpha\in(0, 1]$ (meaning $\partial_\varrho\omega_k(t, \varrho) = 0$ for all $\varrho\in(0, \alpha r_k)$ and $t\in[0, 1]$; e.g. $\alpha = 1/2$ covers all smooth solid-body disk rotations with cutoff in $[r_k/2, r_k]$ of arbitrary sharpness and winding number). Charge purely by the exact $L^1$ flow cost $A_V := \sum_{k\in\mathcal V}\operatorname{cost}(v_k)$ and swept area $A_{\mathrm{area}}(\mathcal V) := \sum_{k\in\mathcal V}|B_{r_k}|$.*
3. ***Multi-scale smooth $W^{1,p}$ disk flows ($k\in\mathcal D$, $p > 2$):*** *$f_k$ is the time-one map of an arbitrary smooth divergence-free velocity field $w_k$ compactly supported in $B_{r_k}(c_k)$ ($0 < r_k \le 1/4$), with $A_D := \sum_{k\in\mathcal D}\operatorname{cost}(w_k)$, scale-invariant $W^{1,p}$ cost $A_{D, p} := \sum_{k\in\mathcal D}|B_{r_k}|^{1 - 1/p}\int_0^1\|D_x w_k(t)\|_{L^p(B_{r_k})}\,dt$, and $A_{\mathrm{area}}(\mathcal D) := \sum_{k\in\mathcal D}|B_{r_k}|$.*
4. ***Convex bi-Lipschitz maps ($k\in\mathcal C$):*** *as in Theorem 5.8, with $A_C := \sum_{k\in\mathcal C} D_k^2$, $A_{\mathrm{Lip}} := \sum_{k\in\mathcal C}|\Omega_k|\log^+\operatorname{Lip}_d(f_k^{-1}|_{\Omega_k})$, and $A_{\mathrm{area}}(\mathcal C) := \sum_{k\in\mathcal C}|\Omega_k|$.*

*Set $A_{\mathrm{area}} := A_{\mathrm{area}}(\mathcal V) + A_{\mathrm{area}}(\mathcal D) + A_{\mathrm{area}}(\mathcal C)$. If $|F(A_1)\triangle E| \le \eta \le \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon < \kappa/64$ ($\kappa\in(0, 1/2)$), then*
$$
\frac{\kappa}{16}\log\frac{\kappa}{64\varepsilon}
\ \le\ \left(1 + \frac{32 A_{\mathrm{area}}}{\kappa}\right)\!\left(3 + 22 K A_S + \left(114 + \frac{9}{\alpha}\right) A_V + \frac{136 p}{p - 2} A_{D, p} + 2 A_{\mathrm{Lip}}\right)
+ 90 A_C + 4(A_V + A_D) + 3\big(A_{\mathrm{area}}(\mathcal V) + A_{\mathrm{area}}(\mathcal D)\big).
\tag{5.21}
$$
*(By the mollification argument of Corollary 5.3, (5.21) also holds with $K = 1$ when $k\in\mathcal S$ are discrete BV shears in arbitrary rational directions and $\eta < \kappa/8$.) In particular, for arbitrary multi-scale interleavings of $K$-shears (or arbitrary rational BV shears, $K=1$) and smooth solid-core radial vortices / disk rotations with $\alpha = 1/2$ ($A_D = A_C = 0$), charged purely by their $L^1$ flow cost $A_V$ and swept area $A_{\mathrm{area}}$,*
$$
K A_S + A_V + A_{\mathrm{area}} \ >\ \frac{\kappa}{261}\sqrt{\log\frac{\kappa}{64\varepsilon}} - 1.
\tag{5.22}
$$

*Proof.* Fix any $\rho\in(0, \kappa/64]\subset(0, 1/8]$ and $\delta\in(0, \rho]$. Starting from $D_0(c) := B_\rho(c)$, define coarse moving sets $D_k(c)$ inductively by:
- pushing forward ($D_k(c) := f_k(D_{k-1}(c))$ for $k\in\mathcal S$, for $k\in\mathcal V\cup\mathcal D$ with $r_k \ge \rho$, and $D_k(c) := \operatorname{int}(f_k(D_{k-1}(c)))$ for $k\in\mathcal C$ with $D_k \ge \rho$);
- freezing ($D_k(c) := D_{k-1}(c)$ for $k\in\mathcal V\cup\mathcal D$ with $r_k < \rho$, and for $k\in\mathcal C$ with $D_k < \rho$).

As in Theorem 5.1, every $D_k(c)$ is open with $|D_k(c)| = \pi\rho^2$, $\sup_{z\in D_k(c)}\operatorname{dist}(z, \partial D_k(c)) \le \rho < 1/8$, and $|\{c : w\in D_k(c)\}| = \pi\rho^2$ for a.e. $w$; and for $c_1, c_2$ with $d(c_1, c_2) > 2\rho$, $D_N(c_1)\cap D_N(c_2) = \emptyset$. For $\Phi_k(c) := \int_{B_\rho(c)}\log\frac{\rho}{\max(\operatorname{dist}(F_k(u), D_k(c)^c), \delta)}\,du$, we bound $\Delta_k := \frac{1}{\pi\rho^2}\int_{\mathbb T^2}(\Phi_k(c) - \Phi_{k-1}(c))\,dc$:
- *$k\in\mathcal S$:* $\Delta_k \le 11 K\operatorname{cost}(b_k)$ (Theorem 5.1).
- *$k\in\mathcal V$ with $r_k \ge \rho$ (coarse vortex):* Following the truncated trajectory $h(t) = \log\max(\operatorname{dist}(\Phi_t^{(k)}(F_{k-1} u), \Phi_t^{(k)}(D_{k-1}(c))^c), \delta)$ exactly as in Theorem 5.1's shear step, dropping the restriction to $F_{k-1}(B_\rho(c))$, and applying Lemma 5.9a (5.16) at each $t\in[0, 1]$ with $\varrho_0 = \alpha r_k \ge \alpha\rho$ (so $40 + 3\frac{\rho}{\varrho_0} \le 40 + \frac{3}{\alpha}$, times $\sqrt{2}$ is $< 57 + \frac{4.5}{\alpha}$) gives $\Delta_k \le \left(57 + \frac{4.5}{\alpha}\right)\operatorname{cost}(v_k)$.
- *$k\in\mathcal D$ with $r_k \ge \rho$ (coarse $W^{1,p}$ disk flow):* By the same truncated trajectory argument and Lemma 5.9b (5.17), (5.19) (since $r_k \ge \rho$), $\Delta_k \le \frac{68 p}{p - 2}\,A_{D, p}(w_k)$.
- *$k\in\mathcal V\cup\mathcal D$ with $r_k < \rho$ (fine vortex or disk flow, $D_k = D_{k-1}$):* For $z = F_{k-1}(u)\notin B_{r_k}(c_k)$ the increment is $0$; for $z\in B_{r_k}(c_k)$ we have $f_k(z)\in B_{r_k}(c_k)$ and $d(f_k(z), z) \le 2 r_k$. Using $1$-Lipschitzness of $\operatorname{dist}(\cdot, D_{k-1}^c)$ gives **both**:
  1. $\Delta_k \le \int_{B_{r_k}(c_k)}\frac{d(f_k(z), z)}{\delta}\,dz \le \frac{r_k}{\delta}\operatorname{cost}(\text{field}_k)$ by the chord Poincaré inequality of Proposition 3.2b; and
  2. $\Delta_k \le |B_{r_k}|\log\!\left(1 + \frac{2 r_k}{\delta}\right)$.
- *$k\in\mathcal C$:* $\Delta_k \le |\Omega_k|\log^+ L_k + 12 D_k\rho\big(1 + \log(D_k/\rho)\big)$ if $D_k \ge \rho$, and $\Delta_k \le |\Omega_k|\log(1 + D_k/\delta)$ if $D_k < \rho$ (Theorem 5.8).

Applying two-disk disjointness (Theorem 5.1) to the scale-$\varepsilon$ matching $\pi$ gives, for every $(\rho, \delta)$ with $\varepsilon \le \delta \le \rho \le \kappa/64$,
$$
\frac{\kappa}{8}\log\frac{\rho}{\delta}
\ \le\ 3 + 22 K A_S + \left(114 + \frac{9}{\alpha}\right) A_V + \frac{136 p}{p - 2} A_{D, p} + 2 A_{\mathrm{Lip}}
+ 24\sum_{\substack{k\in\mathcal C\\ D_k\ge\rho}} D_k\rho\!\left(1 + \log\frac{D_k}{\rho}\right)
+ 2\sum_{\substack{k\in\mathcal C\\ D_k < \rho}} |\Omega_k|\log\!\left(1 + \frac{D_k}{\delta}\right)
+ 2\sum_{\substack{k\in\mathcal V\cup\mathcal D\\ r_k < \rho}} \min\!\left(\frac{r_k}{\delta}\operatorname{cost}_k,\ |B_{r_k}|\log\!\left(1 + \frac{2 r_k}{\delta}\right)\right).
$$
Now set $L_0 := \log\frac{\kappa}{64\varepsilon} > 0$, $Q := \max\!\left(1, \lceil 32 A_{\mathrm{area}}/\kappa\rceil\right)$, and $R := \exp(L_0 / Q) > 1$.
- If $R < 2$, then $\frac{\kappa}{16} L_0 < \frac{\kappa\log 2}{16} + 2(\log 2) A_{\mathrm{area}} < 3 + 2 A_C + 2\big(A_{\mathrm{area}}(\mathcal V) + A_{\mathrm{area}}(\mathcal D)\big)$, which immediately gives (5.21).
- If $R \ge 2$, set $t := R^{-1}\in(0, 1/2]$, $\delta_q := \varepsilon R^{q-1}$, $\rho_q := \varepsilon R^q$ ($q = 1,\dots,Q$) and sum over $q = 1,\dots,Q$:
  - The $\mathcal C$-terms sum to at most $90 A_C + \frac{2 A_{\mathrm{area}}(\mathcal C)}{Q} L_0$ (exactly as in Theorem 5.8).
  - For each $k\in\mathcal V\cup\mathcal D$, the tiny bands ($r_k \le \delta_q$) use $2\frac{r_k}{\delta_q}\operatorname{cost}_k$, which sums geometrically to at most $\frac{2}{1 - t}\operatorname{cost}_k \le 4\operatorname{cost}_k$, totalling at most $4(A_V + A_D)$.
  - For the in-band terms ($k\in\mathcal V\cup\mathcal D$ with $\delta_q < r_k < \rho_q$), $1 + \frac{2 r_k}{\delta_q} < 1 + 2R < 3R$ (since $R \ge 2$), so $\log(1 + 2 r_k/\delta_q) < \log 3 + \log R$. Disjointness of $(\delta_q, \rho_q)$ gives at most $2(\log 3)(A_{\mathrm{area}}(\mathcal V) + A_{\mathrm{area}}(\mathcal D)) + \frac{2(A_{\mathrm{area}}(\mathcal V) + A_{\mathrm{area}}(\mathcal D))}{Q} L_0$.

Using $2\log 3 < 3$, $\frac{2 A_{\mathrm{area}}}{Q} L_0 \le \frac{\kappa}{16} L_0$, and $Q \le 1 + \frac{32 A_{\mathrm{area}}}{\kappa}$ proves (5.21). For (5.22), set $\alpha = 1/2$, $A_D = A_C = 0$, and $X := K A_S + A_V + A_{\mathrm{area}}$: using $\kappa < 1/2$, (5.21) gives $\frac{\kappa}{16} L_0 \le \frac{32}{\kappa}(X + 1)\cdot 132(X + 1) + 4 X < \frac{4226}{\kappa}(X + 1)^2$, whence $X + 1 > \frac{\kappa}{\sqrt{67616}}\sqrt{L_0} > \frac{\kappa}{261}\sqrt{L_0}$. $\square$

---

### 5.8 Exponentially Stronger Multi-Phase Bound for $S_V + S_H + R$ and Arbitrary Rational Shear Directions (Q2, Items 1–3) (2026-11-26 16:40 EST) [PROVED]

In Corollary 3.4, summing Theorem 3.3 over $m$ phases with alternating shear directions lost a linear additive term $+m$ because each phase carried $M_{C,q} = 1 + A_{\mathrm{area}, q}$ (the "$+1$" coming from the initial pure-shear segment $r = 0$ prior to a trajectory's first turn visit). Consequently, Corollary 3.4 broke down once $m \gtrsim L/\log L$. Separating the single initial segment $a = 0$ from the post-turn segments $a \ge 1$ — bounding $a = 0$ directly by the 1D Hardy–Littlewood maximal function on $\mathbb T$ (which removes BOTH the "$+1$" and the dyadic factor $K_\varepsilon$) and restricting the checkpoint weak-$(1,1)$ argument of Step 5 to the post-turn segment space $\mathcal P_q^+$ of exact measure $A_{\mathrm{area}, q}$ — yields an **exponential** upgrade in $m$: exact $\Omega(L/\log L)$ persists up to **any polynomial number of direction-switching phases $m \le L^K$** (with arbitrarily many interleaved tiny shears and turns inside each phase), and bounds strictly stronger than $\Omega(\sqrt{L})$ hold up to $m \le \exp(o(\sqrt{L}))$.

Define the binary-entropy function $\Phi : [0,\infty)^2 \to [0,\infty)$ by
$$
\Phi(a, b) := a\log\!\left(1 + \frac{b}{a}\right) + b\log\!\left(1 + \frac{a}{b}\right) \qquad (a, b > 0),
\qquad \Phi(a, 0) := \Phi(0, b) := 0.
$$
Because $f(x) := \Phi(1, x) = \log(1 + x) + x\log(1 + 1/x)$ satisfies $f'(x) = \log(1 + 1/x) > 0$ and $f''(x) = -\frac{1}{x(x+1)} < 0$ on $(0, \infty)$ with $\lim_{x\to 0^+} f(x) = 0$, its perspective $\Phi(a, b) = a f(b/a)$ is continuous, symmetric, nondecreasing in each variable, positively $1$-homogeneous, and jointly concave — hence **superadditive** ($\sum_q \Phi(a_q, b_q) \le \Phi(\sum_q a_q, \sum_q b_q)$) — on $[0, \infty)^2$. Moreover, since $\log(1 + t) \le t$ for $t \ge 0$, we have $\Phi(a, b) \le a\big(1 + \log(1 + b/a)\big)$ for $a > 0$ and $\Phi(a, b) \le b\big(1 + \log(1 + a/b)\big)$ for $b > 0$.

**Theorem 5.11 (Exponentially sharpened $m$-phase bound for arbitrary rational shears + convex bi-Lipschitz maps).** *Let $\kappa\in(0, 1/2)$, $0\le\delta\le\kappa/8$, and $0<\varepsilon<\kappa/16$, with $K_\varepsilon := \lceil\log_2(1/\varepsilon)\rceil$. Suppose $F = F_m\circ\cdots\circ F_1$ consists of $m \ge 1$ phases, where each phase $F_q$ is a finite composition of Type C convex bi-Lipschitz maps ($i\in\mathcal C_q$, cost $\widetilde A_{C,q} = \sum_{i\in\mathcal C_q} c(f_i)$ and swept area $A_{\mathrm{area}, q} := \sum_{i\in\mathcal C_q}|\Omega_i| \le \frac18\widetilde A_{C,q}$ as in Theorem 3.1) and arbitrary BV shears along a single primitive rational direction $e_q = k_q^\perp/|k_q|$ ($j\in\mathcal S_q$, total $L^1$ cost $A_{S,q} := \sum_{j\in\mathcal S_q}|k_q|\operatorname{TV}(G_j)$ as in Theorem 3.3). Set $\widetilde A_C := \sum_{q=1}^m \widetilde A_{C,q}$, $A_{\mathrm{area}} := \sum_{q=1}^m A_{\mathrm{area}, q} \le \frac18\widetilde A_C$, and $A_S := \sum_{q=1}^m A_{S,q}$.*

1. *(Pair-stretching inequality.) For $\Psi := F^{-1}$ and any positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le\mathrm{Leb}$, supported off the measure-zero union of preimages of all $\partial\Omega_i$ and shear discontinuity lines,*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2}\log\frac{d_\varepsilon(\Psi u, \Psi v)}{d_\varepsilon(u, v)}\,d\pi(u, v)
   \ \le\ \widetilde A_C + 2\,\Phi\!\big(A_{\mathrm{area}},\, 4(2 + 4 K_\varepsilon) A_S\big) + \sum_{q=1}^m \Phi(1,\, 6 A_{S, q})
   $$
   $$
   \ \le\ \widetilde A_C + 2\,\Phi\!\big(A_{\mathrm{area}},\, 4(2 + 4 K_\varepsilon) A_S\big) + \Phi(m,\, 6 A_S).
   \tag{5.23}
   $$
2. *(Mixing cost lower bound.) If $|F(A_1)\triangle E| \le \delta$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon < (\kappa/16)^2$ ($L = \log(1/\varepsilon)$), then*
   $$
   \widetilde A_C + A_S \ \ge\ \frac{\kappa L}{16\big(9 + 2\log(1 + 28 L) + 6\log(1 + m/6)\big)} - 1.
   \tag{5.24}
   $$
   *In particular:*
   - *for any fixed $K > 0$ and $m \le L^K$ direction-switching phases (with arbitrarily many tiny shears and turns per phase), $\widetilde A_C + A_S = \Omega_{\kappa, K}(L/\log L)$;*
   - *for any $\alpha\in(1/2, 1)$ and $m \le \exp(L^{1-\alpha})$, $\widetilde A_C + A_S = \Omega_\kappa(L^\alpha) \gg \sqrt{L}$;*
   - *(per-phase threshold) for any $\theta > 0$, writing $m_{\mathrm{tiny}}(\theta) := |\{q : 0 < A_{S,q} < \theta\}|$ and $A_S^{\mathrm{tiny}}(\theta) := \sum_{q : A_{S,q} < \theta} A_{S,q}$,*
     $$
     \frac{\kappa}{16} L \ \le\ \widetilde A_C + 2\,\Phi(A_{\mathrm{area}}, 28 L A_S) + 6 A_S\!\left(1 + \log\!\left(1 + \frac{1}{6\theta}\right)\right) + \Phi\!\big(m_{\mathrm{tiny}}(\theta),\, 6 A_S^{\mathrm{tiny}}(\theta)\big),
     \tag{5.25}
     $$
     *so any composition in $S_V + S_H + R$ beating $\Omega(L/\log L)$ must place shear cost $\Omega_\kappa(L / \log(1 + m_{\mathrm{tiny}}))$ into $m_{\mathrm{tiny}} = L^{\omega(1)}$ phases of individual shear cost $< L^{-K}$ for every $K > 0$.*

*(Remark: Note that a smooth time-varying single-direction shear $b(t, z) = e_q G(t, k_q\cdot z)$ has time-one map equal to a single discrete shear along $e_q$ of cost $\le \operatorname{cost}(b)$, so Theorem 5.11 applies equally to smooth single-direction shears per phase. Note also that phases with $A_{S, q} = 0$ contribute $\Phi(1, 0) = 0$ and need not be counted in $m$. Unlike Carbon's Theorem 2.5 in `refs/carbon-notes.md`, which counts every individual shear and parallel vortex layer in $N$, Theorem 5.11 allows an arbitrary number of shears and convex turns inside each of the $m$ phases.)*

*Proof.* By telescoping $\log\frac{d_\varepsilon(\Psi u, \Psi v)}{d_\varepsilon(u, v)}$ across $\Psi = F_1^{-1}\circ\cdots\circ F_m^{-1}$ with the area-preserving pushforward measures $\pi_q$ (each still having both marginals $\le\mathrm{Leb}$ and supported off the null set of phase $q$), and using superadditivity of $\Phi$ on $[0, \infty)^2$ to combine the post-turn terms and (for the second inequality) $\sum_{q=1}^m \Phi(1, 6 A_{S,q}) \le \Phi(m, 6 A_S)$, it suffices to prove (5.23) for a single phase ($m = 1$, dropping the subscript $q$).

Follow the reversal and trajectory decomposition of Theorem 3.3 (Steps 2–5 of Theorem 1.1 with coordinate $s(z) := k\cdot z\bmod 1 \in \mathbb T$ and measure $\mu_I := \sum_{j\in I\cap\mathcal S}|k|\,|DG_j|$, $\mu_{\mathrm{all}}(\mathbb T) = A_S$). For $(u, v)\in\operatorname{supp}(\pi)$, separate the $a = 0$ pure-shear segment from $a \ge 1$:
$$
\log\frac{d_\varepsilon(\Psi u, \Psi v)}{d_\varepsilon(u, v)}
= \sum_{a=1}^M \log\frac{d_\varepsilon(u_{t_a}, v_{t_a})}{d_\varepsilon(u_{t_a-1}, v_{t_a-1})}
+ \log\frac{d_\varepsilon(u_{t_1-1}, v_{t_1-1})}{d_\varepsilon(u_0, v_0)}
+ \sum_{a=1}^M \log\frac{d_\varepsilon(u_{t_{a+1}-1}, v_{t_{a+1}-1})}{d_\varepsilon(u_{t_a}, v_{t_a})}.
$$
- *Type C sum:* By Theorem 3.1, the $\pi$-integral of the first sum is at most $\widetilde A_C$.
- *Initial pure-shear segment ($a = 0$):* Throughout $T_0 = \{1, \dots, t_1 - 1\}$, neither $u$ nor $v$ enters any $\Omega_i$, so $s_0 := k\cdot u_0\bmod 1$ and $s'_0 := k\cdot v_0\bmod 1$ are constant and neither is a discontinuity point of any $G_j$. Let $\delta_0 := d_{\mathbb T}(s_0, s'_0) \in [0, 1/2]$. If $\delta_0 = 0$, the relative shift is $0$ and the $a = 0$ term vanishes. If $\delta_0 > 0$, let $\gamma_0 \subset \mathbb T$ be a shortest open arc of length $\delta_0$ between $s_0$ and $s'_0$. Every point $s\in\gamma_0$ satisfies $d_{\mathbb T}(s, s_0) < \delta_0$, so $\gamma_0 \subset B_{\delta_0}(s_0) := \{s\in\mathbb T : d_{\mathbb T}(s, s_0) < \delta_0\}$ (which has length $|B_{\delta_0}(s_0)| = 2\delta_0$ for all $\delta_0\in(0, 1/2]$). Since $s_0, s'_0$ are continuity points of every $G_j$, the net relative shift along $e$ satisfies
  $$
  \Delta_0 := \left|\sum_{j\in T_0\cap\mathcal S}\big(G_j(s_0) - G_j(s'_0)\big)\right|
  \ \le\ \frac{1}{|k|}\mu_{\mathrm{all}}(\gamma_0)
  \ \le\ \frac{1}{|k|}\mu_{\mathrm{all}}\big(B_{\delta_0}(s_0)\big).
  $$
  Since $\delta_0 \le |k|\,d(u_0, v_0) \le |k|\,d_\varepsilon(u_0, v_0)$ and $d_\varepsilon(u_{t_1-1}, v_{t_1-1}) \le d_\varepsilon(u_0, v_0) + \Delta_0$, defining the centered 1D maximal function $(M_{\mathbb T}\mu_{\mathrm{all}})(s) := \sup_{0 < r \le 1/2}\frac{\mu_{\mathrm{all}}(B_r(s))}{2r}$ gives
  $$
  \log\frac{d_\varepsilon(u_{t_1-1}, v_{t_1-1})}{d_\varepsilon(u_0, v_0)}
  \ \le\ \log\!\left(1 + \frac{\Delta_0}{d_\varepsilon(u_0, v_0)}\right)
  \ \le\ \log\!\big(1 + 2\,(M_{\mathbb T}\mu_{\mathrm{all}})(s_0)\big).
  $$
  For every $\lambda > 0$, the set $E_\lambda := \{s\in\mathbb T : (M_{\mathbb T}\mu_{\mathrm{all}})(s) > \lambda\}$ is open (by inner regularity of $\mu_{\mathrm{all}}$ on $B_{1/2}(s)$ when $r = 1/2$). Any compact $K \subset E_\lambda$ is covered by finitely many open arcs $B_{r_1}(s_1), \dots, B_{r_\ell}(s_\ell)$ ($r_j\in(0, 1/2]$) with $\mu_{\mathrm{all}}(B_{r_j}(s_j)) > 2\lambda r_j$; greedily selecting a pairwise disjoint subcollection in nonincreasing order of radius, every $B_{r_i}(s_i)$ lies in the $3$-dilation $\{z\in\mathbb T : d_{\mathbb T}(z, s_{j_p}) < 3 r_{j_p}\}$ (of measure $\min(1, 6 r_{j_p}) \le 6 r_{j_p}$) of some selected $B_{r_{j_p}}(s_{j_p})$, so $|K| \le \sum_p 6 r_{j_p} < \frac{3}{\lambda}\sum_p \mu_{\mathrm{all}}(B_{r_{j_p}}(s_{j_p})) \le \frac{3 A_S}{\lambda}$. Hence $|E_\lambda| \le \min(1, 3 A_S/\lambda)$. Since $\pi_1 \le \mathrm{Leb}_{\mathbb T^2}$ and $u\mapsto k\cdot u\bmod 1$ pushes $\mathrm{Leb}_{\mathbb T^2}$ forward to $\mathrm{Leb}_{\mathbb T}$, integrating over $\lambda \in (0, \infty)$ (splitting at $\lambda = 3 A_S$ when $A_S > 0$) yields
  $$
  \iint \log\frac{d_\varepsilon(u_{t_1-1}, v_{t_1-1})}{d_\varepsilon(u_0, v_0)}\,d\pi(u, v)
  \ \le\ \int_0^\infty \frac{2}{1 + 2\lambda}\min\!\left(1,\, \frac{3 A_S}{\lambda}\right)d\lambda
  \ =\ \log(1 + 6 A_S) + 6 A_S\log\!\left(1 + \frac{1}{6 A_S}\right)
  \ =\ \Phi(1,\, 6 A_S).
  $$
- *Post-turn pure-shear segments ($a \ge 1$):* In Step 4 of Theorem 3.3, every $a \in \{1, \dots, M\}$ has $t_a \ge 1$, so $t_a = \tau_r(u)$ with $r \ge 1$ or $t_a = \tau_{r'}(v)$ with $r' \ge 1$. Charging each $a \ge 1$ to the corresponding post-turn segment $(u, r)$ ($1 \le r \le m(u)$) or $(v, r')$ ($1 \le r' \le m(v)$) bounds the third sum by $\widetilde F_S^+(u) + \widetilde F_S^+(v)$, where $\widetilde F_S^+(u) := \sum_{r=1}^{m(u)} \log(1 + 4 Y_\varepsilon(u, r))$. Restricting to $\mathcal P^+ := \{(u, r) : u\in\mathbb T^2\setminus\mathcal N,\ 1\le r\le m(u)\}$, which has measure $\nu(\mathcal P^+) = \int_{\mathbb T^2} m(u)\,du = \sum_{i\in\mathcal C}|\Omega_i| = A_{\mathrm{area}}$, Step 5 of Theorem 3.3 gives $\nu(\{(u, r)\in\mathcal P^+ : Y_\varepsilon(u, r) > \lambda\}) \le \min(A_{\mathrm{area}}, B_S/\lambda)$ where $B_S := (2 + 4 K_\varepsilon) A_S$. Splitting the layer-cake integral at $\lambda_0 = B_S/A_{\mathrm{area}}$ (trivial if $A_{\mathrm{area}} = 0$ or $A_S = 0$) gives
  $$
  \int_{\mathcal P^+} \log\big(1 + 4 Y_\varepsilon(u, r)\big)\,d\nu(u, r)
  \ \le\ \int_0^\infty \frac{4}{1 + 4\lambda}\min\!\left(A_{\mathrm{area}},\, \frac{B_S}{\lambda}\right)d\lambda
  \ =\ \Phi(A_{\mathrm{area}},\, 4 B_S).
  $$
  Since both marginals of $\pi$ are $\le\mathrm{Leb}$, $\iint (\widetilde F_S^+(u) + \widetilde F_S^+(v))\,d\pi \le 2\,\Phi(A_{\mathrm{area}}, 4(2 + 4 K_\varepsilon)A_S)$.

Summing the three parts proves (5.23). For (5.24), apply (5.23) to the scale-$\varepsilon$ matching $\pi$ from Step 1 of Theorem 1.1 ($\pi(\mathbb T^2\times\mathbb T^2) > \kappa/8$, $d_\varepsilon(u, v) = \varepsilon$, $d_\varepsilon(\Psi u, \Psi v) \ge \kappa/16$), noting that $\varepsilon < (\kappa/16)^2 < 1/1024$ implies $\log\frac{\kappa}{16\varepsilon} > \frac12 L$, $L > 6.93$, and $4(2 + 4 K_\varepsilon) < 24 + \frac{16}{\log 2} L < 28 L$. Writing $A := \widetilde A_C + A_S$ and using monotonicity and $1$-homogeneity of $\Phi$ with $A_{\mathrm{area}} \le A \le A + 1$, $A_S \le A + 1$, $m \le m(A + 1)$:
$$
\frac{\kappa}{16} L
\ \le\ A + 2(A + 1)\,\Phi(1, 28 L) + (A + 1)\,\Phi(m, 6)
\ \le\ (A + 1)\Big(9 + 2\log(1 + 28 L) + 6\log\!\big(1 + m/6\big)\Big),
$$
giving (5.24). Finally, for (5.25), split $\sum_{q=1}^m \Phi(1, 6 A_{S, q})$ at $A_{S, q} \ge \theta$ vs. $0 < A_{S, q} < \theta$: on $A_{S,q} \ge \theta$, $\Phi(1, 6 A_{S,q}) \le 6 A_{S,q}(1 + \log(1 + \frac{1}{6 A_{S,q}})) \le 6 A_{S,q}(1 + \log(1 + \frac{1}{6\theta}))$; on $0 < A_{S,q} < \theta$, superadditivity gives $\sum_{0 < A_{S,q} < \theta} \Phi(1, 6 A_{S,q}) \le \Phi(m_{\mathrm{tiny}}(\theta), 6 A_S^{\mathrm{tiny}}(\theta))$. $\square$

**Proposition 5.12 (Phase-count-free $\varepsilon$-scale pair-stretching for pure $K$-shears — 2026-11-26 17:10 EST) [PROVED].** *Let $G$ be a finite composition of smooth $K$-shear flows (or discrete BV shears in arbitrary rational directions, $K = 1$, via the mollification argument of Corollary 5.3) with total cost $A_S$ and **arbitrarily many** direction switches ($m$ unrestricted). For every $\varepsilon \in (0, 1/8)$ ($L = \log(1/\varepsilon)$) and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le\mathrm{Leb}$ supported on $\{d(u, v) \le \varepsilon\}$,*
$$
\iint_{\{d(u, v) \le \varepsilon\}} \log\frac{d_\varepsilon(G u, G v)}{\varepsilon}\,d\pi(u, v)
\ \le\ 2 + \left(\frac32 + 11 K A_S\right)\big(1 + \log(1 + L)\big),
\tag{5.26}
$$
*completely independent of the number of direction switches $m$. (In contrast, Theorem 5.11 (5.23) gives $\Phi(m, 6 A_S) \asymp A_S\log(1 + m)$ on arbitrary multiscale matchings, while `scripts/test_sv_sh_unit_cost.c` shows empirically that pure $S_V + S_H$ shears of unit cost $A_S = 1$ with $m \le 1000$ stayed below $0.32$ across all four multiscale test matchings.)*

*Proof.* Set $C_S := \frac32 + 11 K A_S \ge \frac32$. For every $t \in (\log 2,\, \log\frac{1}{2\varepsilon}]$, put $\rho := \frac12\varepsilon e^t \in (\varepsilon, 1/4]$ and apply Theorem 3.5 (with $\mathcal C = \emptyset$) to $G^{-1}$ and the area-preserving pushforward $\tilde\pi := (G\times G)_*\pi$ (which has both marginals $\le\mathrm{Leb}$; for discrete BV shears, approximate $G$ in $L^1$ by smooth $1$-shears as in Corollary 5.3). Since $d(u, v) \le \varepsilon$ on $\operatorname{supp}(\pi)$,
$$
(t - \log 2)\,\pi\big(\{d(G u, G v) \ge \varepsilon e^t\}\big)
\ \le\ \iint_{\{d(G u, G v) \ge 2\rho\}} \log^+\frac{\rho}{d(u, v)}\,d\pi
\ \le\ C_S.
$$
Because $\operatorname{diam}(\mathbb T^2) = 1/\sqrt{2}$, we have $X(u, v) := \log\frac{d_\varepsilon(G u, G v)}{\varepsilon} \le \log\frac{1}{\sqrt{2}\,\varepsilon} = \log\frac{1}{2\varepsilon} + \frac12\log 2$ everywhere. Using $\pi(\{X \ge t\}) \le 1$ on $[0, \log 2]\cup(\log\frac{1}{2\varepsilon}, \log\frac{1}{\sqrt{2}\,\varepsilon}]$ (total length $\frac32\log 2 < 2$) and $\pi(\{X \ge t\}) \le \min(1, C_S/(t - \log 2))$ on $(\log 2, \log\frac{1}{2\varepsilon}]$ (substituting $u = t - \log 2 \in (0, \log\frac{1}{4\varepsilon})\subset(0, L)$) gives
$$
\iint X\,d\pi
\ \le\ \frac32\log 2 + \int_0^L \min\!\left(1,\, \frac{C_S}{u}\right)du
\ \le\ 2 + C_S\!\left(1 + \log^+\frac{L}{C_S}\right)
\ \le\ 2 + C_S\big(1 + \log(1 + L)\big),
$$
proving (5.26). $\square$

---

## 6. Q1: Breaking the Rank-2 Localization Barrier via Weighted $L^2(W)$ Heat-Flow Telescoping (2026-11-26 16:40 EST)

In Theorem 2.5, our unconditional bound $M(\varepsilon) \ge c_0(\log^*(1/\varepsilon))^{1/48}$ lost a tower recursion $W_{k+1} \le A_0 \cdot 2^{5 W_k}$ for exactly two reasons (see `research.md` §2.2 Step 3, eq. (2.9) and `I_r2,bdd`, `I_sw`):
1. **Rank-2 localization blowup (`I_r2,bdd`):** The uniform bound $\|\phi_i\|_{L^\infty} \le \frac{80 M_1}{\gamma^{5/2}\sigma_k^2}$ carried an explicit factor $\sigma_k^{-2}$, forcing $N_k = B_k^2 \gtrsim \sigma_k^{-4}$ inner pigeonhole scales!
2. **Space-time direction switching (`I_sw`):** Bounding $\|\partial_{t'}\tilde\zeta_q + \bar b\cdot\nabla_z\tilde\zeta_q\|_{L^2}$ crudely by $\frac{1}{\tau_k} + \frac{M_1}{\sigma_k}$ forced $N_k \gtrsim \tau_k^{-2} + \sigma_k^{-2}$.

We now **completely eliminate obstruction (1)** — and simultaneously replace the crude $L^2$ switching penalty in (2) by the minimal **$L^1$ space-time switching flux** $\Sigma_{\mathrm{sw}}^*(\tau_k, \sigma_k)$ — via a scale-invariant weighted $L^2(W)$ heat-flow telescoping inequality (**Lemma 6.1**). As a consequence (**Theorem 6.2** and **Corollary 6.3**), $\Sigma_{\mathrm{sw}}^*$ is proved to be the **sole** remaining obstruction behind the tower $\log^*$ in Ambrosio's commutator framework: any smooth divergence-free flow with $\Sigma_{\mathrm{sw}}^*(\tau, \sigma) \le \mathrm{poly}(M_1)$ satisfies $\operatorname{cost}(b) \ge c(\log L)^{1/48}$ (bypassing the entire tower hierarchy), and any flow with $\Sigma_{\mathrm{sw}}^*(\tau, \sigma) \le \mathrm{poly}(M_1, \log(2/\min(\tau, \sigma)))$ satisfies $\operatorname{cost}(b) \ge c(\log\log L)^{1/48}$ — with no $W^{1,p}$, shear, or vortex hypothesis.

### 6.1 Scale-Invariant Weighted $L^2(W)$ Heat-Flow Telescoping [PROVED]

For any $\sigma > 0$, define the Poisson-type kernel on $\mathbb R^2$ and its $\mathbb Z^2$-periodization on $\mathbb T^2$:
$$
\Phi_\sigma(y) := \frac{1}{\pi\sigma^2\big(1 + |y|^2/\sigma^2\big)^2} \qquad (y\in\mathbb R^2),
\qquad
\Phi_\sigma^{\mathrm{per}}(y) := \sum_{n\in\mathbb Z^2} \Phi_\sigma(y - n) \qquad (y\in\mathbb T^2).
\tag{6.1}
$$
Recall the 2D periodic heat semigroup $(P_a f)(x) := (f *_x p_a^{(2D)})(x)$ ($a > 0$), solving $\partial_a(P_a f) = \Delta(P_a f)$ on $\mathbb T^2$, and write $u_s := P_{s^2} u$.

**Lemma 6.1 (Weighted $L^2(W)$ heat-flow telescoping).**
1. *(Kernel properties.) For every $\sigma > 0$, $\Phi_\sigma^{\mathrm{per}}\in C^\infty(\mathbb T^2)$ is strictly positive, satisfies $\int_{\mathbb T^2}\Phi_\sigma^{\mathrm{per}} = 1$,*
   $$
   |\nabla\Phi_\sigma^{\mathrm{per}}| \ \le\ \frac{2}{\sigma}\Phi_\sigma^{\mathrm{per}},
   \qquad
   |\Delta\Phi_\sigma^{\mathrm{per}}| \ \le\ \frac{8}{\sigma^2}\Phi_\sigma^{\mathrm{per}},
   \tag{6.2}
   $$
   *dominates the heat kernel $p_{t_0}^{(2D)} \le 3\,\Phi_\sigma^{\mathrm{per}}$ for every $t_0\in[\frac14\sigma^2, \sigma^2]$, and satisfies $\Phi_\sigma^{\mathrm{per}} \le (\tilde\sigma/\sigma)^2\Phi_{\tilde\sigma}^{\mathrm{per}}$ for every $\tilde\sigma \ge \sigma > 0$. Consequently, for any nonzero finite positive Borel measure $\mu$ on $\mathbb T^2$, the weight $W := \mu * \Phi_\sigma^{\mathrm{per}} \in C^\infty(\mathbb T^2)$ satisfies*
   $$
   W > 0, \qquad |\nabla W| \ \le\ \frac{2}{\sigma} W, \qquad |\Delta W| \ \le\ \frac{8}{\sigma^2} W \qquad \text{on } \mathbb T^2,
   \tag{6.3}
   $$
   *with $\int_{\mathbb T^2} W = \mu(\mathbb T^2)$.*
2. *(Harnack, heat preservation, commutator, and weighted telescoping.) Let $\sigma > 0$ and let $W\in C^\infty(\mathbb T^2)$ satisfy (6.3). Then:*
   - *(a) For every $x\in\mathbb T^2$ and $y\in\mathbb R^2$,*
     $$
     e^{-2|y|/\sigma} W(x) \ \le\ W(x - y) \ \le\ e^{2|y|/\sigma} W(x),
     \qquad
     |W(x - y) - W(x)| \ \le\ \frac{2|y|}{\sigma} e^{2|y|/\sigma} W(x).
     \tag{6.4}
     $$
   - *(b) For every $a > 0$, $e^{-8a/\sigma^2} W \le P_a W \le e^{8a/\sigma^2} W$ everywhere on $\mathbb T^2$.*
   - *(c) For every $0 < b \le \sigma^2/16$ and every $f\in L^\infty(\mathbb T^2)$ with $\|f\|_{L^\infty}\le 1$,*
     $$
     \big|P_b(W f)(x) - W(x)(P_b f)(x)\big| \ \le\ \frac{20\sqrt{b}}{\sigma}\,W(x) \qquad \forall\, x\in\mathbb T^2.
     \tag{6.5}
     $$
   - *(d) For every $u\in L^\infty(\mathbb T^2)$ with $0 \le u \le 1$ and every scale sequence $\frac{\sigma}{100} \ge s_0 > s_1 > \dots > s_N > 0$ with $s_{j+1} \le \frac12 s_j$ ($j = 0, \dots, N-1$),*
     $$
     \sum_{j=0}^{N-1} \int_{\mathbb T^2} W(x)\,\big(u_{s_{j+1}}(x) - u_{s_j}(x)\big)^2\,dx \ \le\ 2\int_{\mathbb T^2} W(x)\,dx,
     \tag{6.6}
     $$
     *and for every $s > 0$ and $h\in\mathbb R^2$, $\int_{\mathbb T^2} W(x)\big(u_s(x - h) - u_s(x)\big)^2\,dx \le \frac{|h|^2}{s^2}\int_{\mathbb T^2} W(x)\,dx$.*

*Proof.*
**Part 1.** Substituting $u = r^2/\sigma^2$ in polar coordinates gives $\int_{\mathbb R^2}\Phi_\sigma(y)\,dy = \int_0^\infty (1+u)^{-2}\,du = 1$. Writing $t := |y|/\sigma \ge 0$, direct differentiation gives
$$
\nabla\Phi_\sigma(y) = -\frac{4 y/\sigma^2}{1 + t^2}\,\Phi_\sigma(y),
\qquad
\Delta\Phi_\sigma(y) = \frac{8(2 t^2 - 1)}{\sigma^2(1 + t^2)^2}\,\Phi_\sigma(y).
$$
Since $\frac{4 t}{1 + t^2} \le 2$ and $-1 \le \frac{2 t^2 - 1}{(1 + t^2)^2} \le \frac13$ for all $t \ge 0$, we have $|\nabla\Phi_\sigma| \le \frac{2}{\sigma}\Phi_\sigma$ and $|\Delta\Phi_\sigma| \le \frac{8}{\sigma^2}\Phi_\sigma$ on $\mathbb R^2$. Because $\Phi_\sigma(y) = O(|y|^{-4})$, the periodized series $\Phi_\sigma^{\mathrm{per}}$ and its derivatives converge uniformly on $\mathbb T^2$, yielding $\int_{\mathbb T^2}\Phi_\sigma^{\mathrm{per}} = 1$ and (6.2) by the triangle inequality. For $t_0\in[\frac14\sigma^2, \sigma^2]$, put $r := 4 t_0/\sigma^2 \in [1, 4]$ and $x := |y|^2/(4 t_0) \ge 0$: the ratio $G_{t_0}(y)/\Phi_\sigma(y) = \frac{1}{r} e^{-x}(1 + r x)^2$ attains its maximum on $[0, \infty)$ at $x = 2 - 1/r$, with value $4 r e^{-2 + 1/r} \le 16 e^{-7/4} < 2.79 < 3$; summing over $\mathbb Z^2$ gives $p_{t_0}^{(2D)} \le 3\,\Phi_\sigma^{\mathrm{per}}$. For $\tilde\sigma \ge \sigma$, $\frac{\Phi_\sigma(y)}{\Phi_{\tilde\sigma}(y)} = \frac{\tilde\sigma^2}{\sigma^2}\big(\frac{1 + |y|^2/\tilde\sigma^2}{1 + |y|^2/\sigma^2}\big)^2 \le \frac{\tilde\sigma^2}{\sigma^2}$, which sums to $\Phi_\sigma^{\mathrm{per}} \le (\tilde\sigma/\sigma)^2\Phi_{\tilde\sigma}^{\mathrm{per}}$. Convolving a positive finite measure $\mu$ with $\Phi_\sigma^{\mathrm{per}}$ preserves (6.2) and gives (6.3).

**Part 2.**
- *(a)* Along $\gamma(\theta) = x - \theta y$ ($\theta\in[0, 1]$), $|\frac{d}{d\theta}\log W(\gamma(\theta))| \le \frac{2|y|}{\sigma}$, giving $e^{-2|y|/\sigma} W(x) \le W(x - y) \le e^{2|y|/\sigma} W(x)$. Using $1 - e^{-\xi} \le e^\xi - 1 \le \xi e^\xi$ for $\xi = 2|y|/\sigma \ge 0$ gives (6.4).
- *(b)* For any $\epsilon > 0$, set $v_\epsilon(t, x) := e^{8t/\sigma^2} W(x) - (P_t W)(x) + \epsilon t$ on $[0, a]\times\mathbb T^2$. Using (6.3), $\partial_t v_\epsilon - \Delta v_\epsilon = e^{8t/\sigma^2}(\frac{8}{\sigma^2} W - \Delta W) + \epsilon \ge \epsilon > 0$, while $v_\epsilon(0, \cdot) \equiv 0$. A minimum of $v_\epsilon$ on $[0, a]\times\mathbb T^2$ cannot occur at $t > 0$ (where $\partial_t v_\epsilon \le 0$ and $\Delta v_\epsilon \ge 0$), so $v_\epsilon \ge 0$ everywhere; sending $\epsilon\to 0^+$ yields $P_a W \le e^{8a/\sigma^2} W$. The same argument applied to $(P_t W)(x) - e^{-8t/\sigma^2} W(x) + \epsilon t$ gives $P_a W \ge e^{-8a/\sigma^2} W$.
- *(c)* By (6.4) and $\|f\|_{L^\infty}\le 1$, putting $\alpha := \frac{4\sqrt{b}}{\sigma} \in (0, 1]$ and substituting $\rho = 2\sqrt{b}\,r$ in polar coordinates,
  $$
  \big|P_b(W f)(x) - W(x)(P_b f)(x)\big|
  \le \int_{\mathbb R^2} G_b(y)\,\big|W(x - y) - W(x)\big|\,dy
  \le W(x)\,\alpha \int_0^\infty 2 r^2 e^{-r^2 + \alpha r}\,dr.
  $$
  Since $\alpha \le 1$, substituting $r = s + \frac12$ gives $\int_0^\infty 2 r^2 e^{-r^2 + r}\,dr = 2 e^{1/4}\int_{-1/2}^\infty (s^2 + s + \frac14)e^{-s^2}\,ds \le 2 e^{1/4}\big(\frac{3\sqrt{\pi}}{4} + \frac12 e^{-1/4}\big) = \frac{3\sqrt{\pi}}{2} e^{1/4} + 1 < 4.5 < 5$, whence the RHS is $\le 5\alpha W(x) = \frac{20\sqrt{b}}{\sigma} W(x)$.
- *(d)* Fix any $0 < s_2 < s_1 \le \frac{\sigma}{100}$, set $a := \frac{s_1^2 - s_2^2}{2} \in (0, \frac{s_1^2}{2}) \subset (0, \frac{\sigma^2}{16}]$, and put $v := P_a u_{s_2}$ so that $0 \le v \le 1$ and $u_{s_1} = P_a v$. By self-adjointness of $P_a$ on $L^2(\mathbb T^2)$ and (6.5) (with $b = a$, $f = u_{s_2}$, $20\sqrt{a}/\sigma \le \frac{20}{\sqrt{2}}\frac{s_1}{\sigma} < \frac{15 s_1}{\sigma}$),
  $$
  \int_{\mathbb T^2} W u_{s_2} u_{s_1}
  = \int_{\mathbb T^2} P_a(W u_{s_2})\,v
  = \int_{\mathbb T^2} W v^2 + \int_{\mathbb T^2}\big(P_a(W u_{s_2}) - W P_a u_{s_2}\big)\,v
  \ \ge\ \int_{\mathbb T^2} W v^2 - \frac{15 s_1}{\sigma}\int_{\mathbb T^2} W.
  $$
  By Jensen's inequality $(P_a v)^2 \le P_a(v^2)$, self-adjointness of $P_a$, and Part 2(b) (noting $8a/\sigma^2 \le 4 s_1^2/\sigma^2 \le 4\cdot 10^{-4}$, so $e^{8a/\sigma^2} - 1 \le \frac{5 s_1^2}{\sigma^2} \le \frac{s_1}{\sigma}$),
  $$
  \int_{\mathbb T^2} W u_{s_1}^2
  \le \int_{\mathbb T^2} (P_a W)\,v^2
  \le e^{8a/\sigma^2}\int_{\mathbb T^2} W v^2
  \le \int_{\mathbb T^2} W v^2 + \frac{s_1}{\sigma}\int_{\mathbb T^2} W.
  $$
  Combining the two inequalities in $\int W(u_{s_2} - u_{s_1})^2 = \int W u_{s_2}^2 + \int W u_{s_1}^2 - 2\int W u_{s_2} u_{s_1}$ yields
  $$
  \int_{\mathbb T^2} W(u_{s_2} - u_{s_1})^2 \ \le\ \int_{\mathbb T^2} W u_{s_2}^2 - \int_{\mathbb T^2} W u_{s_1}^2 + \frac{32 s_1}{\sigma}\int_{\mathbb T^2} W.
  $$
  Summing over $j = 0, \dots, N-1$ with $s_{j+1} \le \frac12 s_j$ (so $\sum_{j=0}^{N-1} s_j \le 2 s_0 \le \frac{\sigma}{50}$ and $\frac{32}{\sigma}\sum s_j \le \frac{32}{50} < 1$) and using $0 \le u_s \le 1$ proves (6.6). Finally, since $|\nabla u_s(x)| \le \|\nabla p_{s^2}^{(2D)}\|_{L^1(\mathbb T^2)} \le \frac{\sqrt{\pi}}{2s} < \frac{1}{s}$ everywhere, $|u_s(x - h) - u_s(x)| \le |h|/s$ pointwise, which immediately gives $\int W(u_s(\cdot - h) - u_s)^2 \le \frac{|h|^2}{s^2}\int W$. $\square$

---

### 6.2 Eliminating the Rank-2 Localization Blowup in Theorem 2.5: $\Sigma_{\mathrm{sw}}^*$ as the Sole Tower Obstruction [PROVED]

*(Updated 2026-11-26 17:10 EST after `referee.md` Entry 9, item 53: upgraded to admissible partitions $\Sigma_{\mathrm{sw}}^*$ with small misaligned mass tolerance $\le 10^{-6}/K$, clarified the Step 4 Part 1 bound on $\iint(1 + |\bar b|)$, and proved Corollary 6.3 replacing the previously unproved $M$-phase remark.)*

Let $b$ be any smooth divergence-free velocity field on $[0, 1]\times\mathbb T^2$ with $\operatorname{cost}(b) = M_0$, transformed as in Step 1 of Theorem 2.5 into a field (still denoted $b$) in $C_c^\infty((0, 1)\times\mathbb T^2; \mathbb R^2)$ supported in $[1/8, 7/8]\times\mathbb T^2$ with $\int_{\mathbb T^2} b(t, x)\,dx \equiv 0$, $\int_{\mathbb R}\|D_x b(t)\|_{L^1}\,dt = M_0$, and $\|D_x b(t)\|_{L^1} \le M_1 := 2(M_0 + 1)$ for all $t\in\mathbb R$. Keep the $M_1$-dependent constants $K, Q, \gamma, R_0, J, C_{\mathrm{step}}, \sigma_0$ of Theorem 2.5 Step 2–3. For any outer scales $(\tau, \sigma) \in (0, \sigma_0]^2$:
- let $\bar A := \bar A_{\tau,\sigma} := D_x b *_t p_{\tau^2}^{(1D)} *_x p_{\sigma^2}^{(2D)}$, $U := \bar A/|\bar A|_F$ on $\{\bar A\ne 0\}$, and let $S_{\mathrm{zero}}, S_{\mathrm{r2}}, S_{\mathrm{r1}}$ be the partition of $\mathbb R\times\mathbb T^2$ defined in Theorem 2.5 Step 4;
- call a measurable partition of unity $\zeta = (\zeta_0, \zeta_1, \dots, \zeta_Q)$ on $\mathbb R\times\mathbb T^2$ ($\zeta_q \ge 0$, $\sum_{q=0}^Q \zeta_q \equiv 1$) **admissible at $(\tau, \sigma)$** if its misaligned gradient mass satisfies
  $$
  \mathcal E(\zeta; \tau, \sigma)
  \ :=\ \iint_{S_{\mathrm{r1}}} \zeta_0 |\bar A|_F\,dx\,dt
  + \sum_{q=1}^Q \iint_{S_{\mathrm{r2}}} \zeta_q |\bar A|_F\,dx\,dt
  + \sum_{q=1}^Q \iint_{S_{\mathrm{r1}}\cap\{\min_{\iota\in\{\pm 1\}}|U - \iota a_q\otimes n_q|_F > 6\gamma + 2\pi/Q\}} \zeta_q |\bar A|_F\,dx\,dt
  \ \le\ \frac{10^{-6}}{K}.
  \tag{6.7a}
  $$
  *(Note that the canonical partition $\zeta^{\mathrm{can}}$ of Theorem 2.5 Step 4 satisfies $\mathcal E(\zeta^{\mathrm{can}}; \tau, \sigma) = 0$, so admissible partitions always exist; allowing $\zeta_q$ to remain $1$ across $S_{\mathrm{zero}}$ and tolerating misaligned mass $\le 10^{-6}/K$ avoids artificial switching at zero sets and phase boundaries.)*
- for any admissible $\zeta$, set $\hat\zeta_q := \zeta_q *_{t,x} p_{\tau^2}^{(1D)} p_{\sigma^2}^{(2D)}$ ($q = 0, \dots, Q$) and $b_\sigma := b *_x p_{\sigma^2}^{(2D)}$, and define the **minimal outer-scale space-time direction-switching flux** of $b$ at scales $(\tau, \sigma)$ by
  $$
  \Sigma_{\mathrm{sw}}^*(\tau, \sigma)
  \ :=\ \inf_{\zeta\text{ admissible at }(\tau,\sigma)}\ \sum_{q=0}^Q \int_{-1/2}^{3/2}\int_{\mathbb T^2} \Big|\partial_s\hat\zeta_q(s, z) + b_\sigma(s, z)\cdot\nabla_z\hat\zeta_q(s, z)\Big|\,dz\,ds.
  \tag{6.7}
  $$

**Theorem 6.2 (Scale-free rank-2 localization and flux-controlled collapse of the $\log^*$ tower — Q1).** *Let $\varepsilon \in (0, 1/64)$ ($L = \log(1/\varepsilon)$) and let $b$ be a smooth divergence-free velocity field on $[0, 1]\times\mathbb T^2$ with $\operatorname{cost}(b) = M_0$ ($M_1 = 2(M_0 + 1)$) whose flow makes $X_1(A_1)$ $\frac14$-mixed at scale $\varepsilon$. Fix any starting time scale $\tau_0 \in (0, \sigma_0]$ (e.g. $\tau_0 = \sigma_0 = \frac{1}{1000(R_0 + 2)}$), and define $\{(\tau_k, \sigma_k)\}_{k=0}^J$ inductively with $y_k := \min(\tau_k, \sigma_k)$ by*
$$
\rho_k := \frac{y_k^2}{10^5(Q + 1) M_1}, \qquad
B_k := \left\lceil 10^{12}(Q + 1)^2 (R_0 + 2)^4 M_1^2 + \frac{10^{10} M_1 (R_0 + 2)^2}{\gamma^{5/2}} + 10^6\big(2 + \Sigma_{\mathrm{sw}}^*(\tau_k, \sigma_k)\big)\right\rceil,
$$
$$
N_k := B_k^2, \qquad
s_{k, 0} := \frac{\rho_k}{100}, \qquad
s_{k, j+1} := \frac{s_{k, j}}{B_k C_{\mathrm{step}}} \quad (0\le j < N_k),
$$
$$
\sigma_{k+1} := \frac{s_{k, N_k}}{C_{\mathrm{step}}}, \qquad
\tau_{k+1} := \frac{y_k\, s_{k, N_k}^2}{10^6 (Q + 1) M_1^2 B_k}.
\tag{6.8}
$$
*Then $32\varepsilon > \sigma_J$, and $W_k := \log_2(1/y_k)$ satisfies the scale recursion*
$$
W_{k+1} \ \le\ 5 W_k + 3 B_k^2 \log_2(B_k C_{\mathrm{step}}) \qquad (0 \le k < J),
\tag{6.9}
$$
*where $B_k \le 10^{39} M_1^8 + 10^6\Sigma_{\mathrm{sw}}^*(\tau_k, \sigma_k)$ is **completely free of any $\sigma_k^{-2}$ rank-2 blowup**. In particular:*
1. *(Uniform / polynomial switching flux $\implies$ $(\log L)^{1/48}$.) If $\sup_{\tau\in(0,\tau_0],\,\sigma\in(0,\sigma_0]} \Sigma_{\mathrm{sw}}^*(\tau, \sigma) \le \Lambda$ for some $\Lambda \ge 0$ and $\log_2(1/\tau_0) \le 3\big(10^{39} M_1^8(1 + \Lambda)\big)^2$ (automatic when $\tau_0 = \sigma_0$), then*
   $$
   \log_2\log_2\frac{1}{32\varepsilon} \ \le\ 4\cdot 10^{280} M_1^{48} + 3\log_2(1 + \Lambda).
   \tag{6.10}
   $$
   *Hence for every smooth divergence-free flow with $\sup_{\tau,\sigma\in(0,\sigma_0]}\Sigma_{\mathrm{sw}}^*(\tau,\sigma) \le C_0 M_1^p$ (any fixed $C_0 \ge 1, p \ge 0$), $\operatorname{cost}(b) \ge c_{C_0, p}\,(\log L)^{1/48}$ for an explicit constant $c_{C_0, p} > 0$.*
2. *(Polylogarithmic switching flux $\implies$ $(\log\log L)^{1/48}$.) If $\Sigma_{\mathrm{sw}}^*(\tau, \sigma) \le C_0 M_1^p\big(\log_2\frac{2}{\min(\tau,\sigma)}\big)^q$ for all $(\tau,\sigma)\in(0,\sigma_0]^2$ (any fixed $C_0 \ge 1, p \ge 0, q > 0$, taking $\tau_0 = \sigma_0$), then $\operatorname{cost}(b) \ge c_{C_0, p, q}\,(\log\log L)^{1/48}$ for an explicit constant $c_{C_0, p, q} > 0$.*

*Proof.* Assume for contradiction that $32\varepsilon \le \sigma_J$. Exactly as in Theorem 2.5 Step 3, choose $k^* \in \{0, \dots, J - 1\}$ with $\mathcal M(\tau_{k^*+1}, \sigma_{k^*+1}) - \mathcal M(\tau_{k^*}, \sigma_{k^*}) \le M_1/J$, and drop the subscript $k^*$, writing $\tau = \tau_{k^*}$, $\sigma = \sigma_{k^*}$, $y = y_{k^*}$, $\rho = \rho_{k^*}$, $B = B_{k^*}$, $N = N_{k^*}$, $\sigma' = \sigma_{k^*+1}$, $\tilde\sigma := (R_0 + 2)\sigma \le 10^{-3}$. Choose an admissible partition $\zeta = (\zeta_0, \dots, \zeta_Q)$ at $(\tau, \sigma)$ whose switching flux $\Sigma(\zeta) := \sum_{q=0}^Q \int_{-1/2}^{3/2}\int_{\mathbb T^2}|\widehat H_q(s, z)|\,dz\,ds$ (where $\widehat H_q := \partial_s\hat\zeta_q + b_\sigma\cdot\nabla_z\hat\zeta_q$) satisfies $\Sigma(\zeta) \le \Sigma_{\mathrm{sw}}^*(\tau, \sigma) + 1$ (hence $1 + \Sigma(\zeta) \le 2 + \Sigma_{\mathrm{sw}}^*(\tau, \sigma)$).

**Step 1 (Combined normalized weight and weighted pigeonhole selection).**
Define on $[-1, 2]\times\mathbb T^2$:
$$
W_{\mathrm{raw}}(s, z) := \big(|D_x b(s, \cdot)|_F *_x \Phi_{\tilde\sigma}^{\mathrm{per}}\big)(z),
\qquad
W_{\mathrm{sw}}(s, z) := \mathbf 1_{[-1/2, 3/2]}(s)\sum_{q=0}^Q \big(|\widehat H_q(s, \cdot)| *_x \Phi_\rho^{\mathrm{per}}\big)(z),
$$
$$
\widetilde W(s, z) := 1 + \frac{1}{M_1} W_{\mathrm{raw}}(s, z) + \frac{1}{1 + \Sigma(\zeta)} W_{\mathrm{sw}}(s, z).
$$
Since $\rho < \sigma < \tilde\sigma$, Lemma 6.1(1) implies that for every fixed $s\in[-1, 2]$, $\widetilde W(s, \cdot)\in C^\infty(\mathbb T^2)$ satisfies (6.3) at scale $\rho$, with $\widetilde W \ge 1$ everywhere and
$$
\int_{-1}^2\int_{\mathbb T^2} \widetilde W(s, z)\,dz\,ds
\ =\ 3 + \frac{M_0}{M_1} + \frac{\Sigma(\zeta)}{1 + \Sigma(\zeta)}
\ \le\ 5.
$$
Applying Lemma 6.1(2d) at scale $\rho$ to $u(s, \cdot)$ on the chain $\frac{\rho}{100} = s_{k^*, 0} > s_{k^*, 1} > \dots > s_{k^*, N} > 0$ (which satisfies $s_{k^*, j+1} \le \frac12 s_{k^*, j}$) and integrating over $s\in[-1, 2]$ gives $\sum_{j=0}^{N-1}\int_{-1}^2\int_{\mathbb T^2}\widetilde W(s, z)(u_{s_{k^*, j+1}} - u_{s_{k^*, j}})^2\,dz\,ds \le 10$. Choose $j^* \in \{0, \dots, N-1\}$ attaining at most the average $10/N$, and set
$$
s_{\mathrm{hi}} := s_{k^*, j^*}, \qquad
\delta := \frac{s_{\mathrm{hi}}}{B}, \qquad
R := s_{k^*, j^*+1} = \frac{\delta}{C_{\mathrm{step}}}, \qquad
\tau_{\mathrm{in}} := \frac{y\, R^2}{10^6 (Q + 1) M_1^2 B}.
$$
Observe that $32\varepsilon \le \sigma_J \le \sigma' < R < \delta < s_{\mathrm{hi}} \le \frac{\rho}{100} < 10^{-7} y$, $\tau_{k^*+1} \le \tau_{\mathrm{in}} < \frac{\delta R}{10^6(Q+1)K M_1^2}$ (since $R = \delta/(10^6(Q+1)K M_1)$), $\delta \le \min(\frac{\gamma}{32}\sigma, \frac{\sigma}{10 R_0})$ (since $Q \ge 1/\gamma$ and $B \ge 10^{12}$), and $\mathcal M(\tau_{\mathrm{in}}, \sigma') - \mathcal M(\tau, \sigma) \le M_1/J$.

For every $h \in B_\delta(0)$ ($|h| < \frac{\rho}{100}$), splitting $u_R(\cdot, \cdot - h) - u_R = (u_{s_{\mathrm{hi}}}(\cdot, \cdot - h) - u_{s_{\mathrm{hi}}}) + (u_R - u_{s_{\mathrm{hi}}})(\cdot, \cdot - h) - (u_R - u_{s_{\mathrm{hi}}})$ and applying Lemma 6.1(2a, 2d) (using $e^{|h|/\rho} \le e^{1/100} < \sqrt{2}$ and $N = B^2$) yields
$$
\big\|u_R(\cdot, \cdot - h) - u_R\big\|_{L^2(\widetilde W;\, [-1,2]\times\mathbb T^2)}
\ \le\ \frac{\delta}{s_{\mathrm{hi}}}\sqrt{5} + (1 + \sqrt{2})\sqrt{\frac{10}{N}}
\ <\ \frac{10}{B}.
\tag{6.11}
$$
Moreover, since $\partial_t u_R = -(b u) *_x \nabla p_{R^2}^{(2D)}$ with $\|b(r)\|_{L^2}\le \sqrt{2}\,M_1$ and $\|\nabla p_{R^2}^{(2D)}\|_{L^2(\mathbb T^2)} \le \frac{1}{4\sqrt{\pi} R^2} + \sum_{n\ne 0}\|\nabla G_{R^2}(\cdot - n)\|_{L^\infty([-1/2,1/2]^2)} \le \frac{1}{2 R^2}$ (as $R < 10^{-7}$), we have
$$
\|\partial_t u_R\|_{L^\infty(\mathbb R\times\mathbb T^2)} \ \le\ \frac{\sqrt{2}\,M_1}{2 R^2} \ <\ \frac{M_1}{R^2},
\qquad
\|w - u_R\|_{L^\infty(\mathbb R\times\mathbb T^2)}
\ \le\ \frac{\sqrt{2}\,M_1}{2 R^2}\cdot\frac{2\tau_{\mathrm{in}}}{\sqrt{\pi}}
\ \le\ \frac{M_1 \tau_{\mathrm{in}}}{R^2}.
\tag{6.12}
$$

**Step 2 (Energy identity, LHS, unchanged errors, and misaligned mass).**
Form $v = u_R$, $w = v *_t p_{\tau_{\mathrm{in}}^2}^{(1D)}$, $\bar b = b *_t p_{\tau_{\mathrm{in}}^2}^{(1D)}$, $A_{\mathrm{fine}}$, $\tilde\zeta_q = \zeta_q *_{t,x} \Psi$, and identity (2.8) exactly as in Theorem 2.5 Steps 4–5. Since $\widetilde W \ge 1$ everywhere and $u(s) \equiv u(1)$ on $[1, 2]$, the pigeonhole bound gives $\|u_R(1) - u_{s_{\mathrm{hi}}}(1)\|_{L^2(\mathbb T^2)} \le \frac{\sqrt{10}}{B}$, so $\|w_\delta^{(q)}(3/2) - w(3/2)\|_{L^2(\mathbb T^2)} \le \frac{10}{B}$ and $\frac{10(Q+1)}{B} < 10^{-11}$, keeping $\mathrm{LHS} > 0.11 > 0.10$ as in Theorem 2.5 Step 6. By our scale inequalities, $|\mathrm{I}_G|, |\mathrm{I}_{\mathrm{reg}}|, |\mathrm{I}_{\mathrm{tail}}|, |\mathrm{I}_{\mathrm{r2,err}}| < 0.001$ and $|\mathrm{I}_{\mathrm{r1}}| < 0.006$ (on the aligned subset of $S_{\mathrm{r1}}$ where $\sum_{q=1}^Q \zeta_q \le 1$) hold verbatim from Theorem 2.5 Step 7. For the $S_{\mathrm{zero}}$ core (where $\zeta_q$ may be nonzero for any $q\in\{0,\dots,Q\}$) and the misaligned subset (indicator $\chi_{\mathrm{mis}, q}$, where $S_{\mathrm{r1}}$ is covered by $\zeta_0$, $S_{\mathrm{r2}}$ by $\zeta_q$ for $q\ge 1$, or $S_{\mathrm{r1}}\cap\{\min_\iota|U - \iota a_q\otimes n_q|_F > 6\gamma + 2\pi/Q\}$ by $\zeta_q$), using $\int_{B_1}|y||\nabla\phi^{(q)}(y)|\,dy \le 12 K$, shift bound $4$, $\sum_{q=0}^Q \zeta_q \equiv 1$, and (6.7a) gives
$$
|\mathrm{I}_{\mathrm{zero}}| + |\mathrm{I}_{\mathrm{mis}}|
\ \le\ 96 K \iint \big(|A_{\mathrm{fine}}|_F *_{t,x} \Psi - |\bar A|_F\big)\,dt\,dx + 96 K\,\mathcal E(\zeta; \tau, \sigma)
\ \le\ \frac{96 K M_1}{J} + 96\cdot 10^{-6}
\ <\ 0.0002.
$$
It remains only to bound the aligned Rank-2 bounded piece $\mathrm{I}_{\mathrm{r2, bdd}}$ (on $S_{\mathrm{r2}}$ with $q = 0$, where $0\le\zeta_0\le 1$) and $\mathrm{I}_{\mathrm{sw}}$.

**Step 3 (Scale-free bound on $\mathrm{I}_{\mathrm{r2, bdd}}$).**
In the Rank-2 core ($S_{\mathrm{r2}}$) of Theorem 2.5 Step 7, partition $B_{R_0\sigma}(x)$ into disjoint Borel subsets $E_i^* \subset x + P(B_{\sigma_1/2}(\tilde y_i))$. On each $x + P(B_{\sigma_1}(\tilde y_i))$, keeping the localized mass $m_i + \frac{4}{\gamma^{3/2}} e_i \le \frac{5}{\gamma^{3/2}}\int_{B_{(R_0+2)\sigma}(x)} |A_{\mathrm{fine}}(t', \zeta)|_F\,d\zeta$ in Lemma 2.2(2) gives
$$
\|\phi_i\|_{L^\infty(x + P(B_{\sigma_1}(\tilde y_i)))}
\ \le\ \frac{80}{\gamma^{5/2}\sigma^2}\int_{B_{(R_0+2)\sigma}(x)} |A_{\mathrm{fine}}(t', \zeta)|_F\,d\zeta.
$$
For every $z\in B_{R_0\sigma}(x)$ and $\zeta\in B_{(R_0+2)\sigma}(x)$, we have $d(z, \zeta) \le (2 R_0 + 2)\sigma < 2\tilde\sigma$, so $\Phi_{\tilde\sigma}^{\mathrm{per}}(z - \zeta) \ge \Phi_{\tilde\sigma}(z - \zeta) \ge \frac{1}{25\pi\tilde\sigma^2}$. Moreover, by Lemma 6.1(2b) applied to $\Phi_{\tilde\sigma}^{\mathrm{per}}$ at $a = \sigma'^2$ (noting $8\sigma'^2/\tilde\sigma^2 < \log 2$), $p_{\sigma'^2}^{(2D)} *_x \Phi_{\tilde\sigma}^{\mathrm{per}} \le 2\,\Phi_{\tilde\sigma}^{\mathrm{per}}$. Hence, uniformly for all $z\in B_{R_0\sigma}(x)$ and all $i$,
$$
\|\phi_i\|_{L^\infty(x + P(B_{\sigma_1}(\tilde y_i)))}
\ \le\ \frac{80}{\gamma^{5/2}}\cdot 25\pi(R_0 + 2)^2 \cdot 2\,\Big(\big(|D_x b| *_t p_{\tau_{\mathrm{in}}^2}^{(1D)}\big)(t', \cdot) *_x \Phi_{\tilde\sigma}^{\mathrm{per}}\Big)(z)
\ =\ \frac{4000\pi(R_0 + 2)^2}{\gamma^{5/2}}\,W_{\mathrm{fine}}(t', z),
$$
where $W_{\mathrm{fine}}(t', z) := \int_0^1 p_{\tau_{\mathrm{in}}^2}^{(1D)}(t' - s)\,W_{\mathrm{raw}}(s, z)\,ds$. Because this bound is independent of $(t, x)$ and $i$, integrating $(t, x)$ out first uses $\int_{\mathbb R} p_{\tau^2-\tau_{\mathrm{in}}^2}^{(1D)}(t-t')\,dt = 1$ and $\int_{B_{R_0\sigma}(z)} p_{t_0}^{(2D)}(x-z)\,dx \le 1$, yielding (with $\int_{B_1}|y||\nabla\phi^{(0)}(y)|\,dy \le 12$)
$$
|\mathrm{I}_{\mathrm{r2, bdd}}|
\ \le\ \frac{96000\pi(R_0 + 2)^2}{\gamma^{5/2}} \sup_{|h|\le\delta} \int_{-1/2}^{3/2}\int_{\mathbb T^2} W_{\mathrm{fine}}(t', z)\,\big|w(t', z - h) - w(t', z)\big|\,dz\,dt'.
$$
For any $|h| \le \delta$, replace $w(t', \cdot)$ by $u_R(t', \cdot)$ and then $u_R(t', \cdot)$ by $u_R(s, \cdot)$ inside $W_{\mathrm{fine}}(t', z) = \int_0^1 p_{\tau_{\mathrm{in}}^2}^{(1D)}(t' - s) W_{\mathrm{raw}}(s, z)\,ds$ using (6.12):
- the two time-shift errors total at most $\frac{2 M_1\tau_{\mathrm{in}}}{R^2} M_0 + \frac{2 M_1}{R^2}\cdot\frac{2\tau_{\mathrm{in}}}{\sqrt{\pi}} M_0 \le \frac{5 M_1^2\tau_{\mathrm{in}}}{R^2} < \frac{M_1}{B}$;
- the main term satisfies, via $W_{\mathrm{raw}} \le M_1 \widetilde W$, Cauchy–Schwarz, $\iint \widetilde W \le 5$, and (6.11),
  $$
  \int_0^1\int_{\mathbb T^2} W_{\mathrm{raw}}(s, z)\,\big|u_R(s, z - h) - u_R(s, z)\big|\,dz\,ds
  \ \le\ M_1 \sqrt{5}\,\big\|u_R(\cdot, \cdot - h) - u_R\big\|_{L^2(\widetilde W)}
  \ \le\ \frac{23 M_1}{B}.
  $$
Hence $|\mathrm{I}_{\mathrm{r2, bdd}}| \le \frac{96000\pi(R_0 + 2)^2}{\gamma^{5/2}}\cdot\frac{24 M_1}{B} < \frac{8\cdot 10^6 M_1(R_0 + 2)^2}{\gamma^{5/2} B} < 0.001$ (by definition of $B = B_{k^*}$).

**Step 4 (Flux-controlled bound on $\mathrm{I}_{\mathrm{sw}}$).**
Decompose $\mathrm{I}_{\mathrm{sw}} = -\sum_{q=0}^Q \int_{-1/2}^{3/2}\int_{\mathbb T^2} (\partial_{t'}\tilde\zeta_q + \bar b\cdot\nabla_z\tilde\zeta_q)\big((w_\delta^{(q)})^2 - w^2\big)\,dz\,dt'$ into four pieces:
1. *Replacing $\tilde\zeta_q$ by $\hat\zeta_q$:* For any $0 < a \le \frac14 T$ and $0 < b \le \frac14 S$, integrating $\partial_s p_s = \Delta p_s$ over $[T-a, T]$ and $[S-b, S]$ using $\|\partial_t^2 p_s^{(1D)}\|_{L^1} \le s^{-1}$, $\|\partial_t^3 p_s^{(1D)}\|_{L^1} < 2 s^{-3/2}$, $\|\Delta G_s\|_{L^1} \le 2 s^{-1}$, and $\|\nabla\Delta G_s\|_{L^1} < 4 s^{-3/2}$ gives
   $$
   \|\partial_{t'}\tilde\zeta_q - \partial_{t'}\hat\zeta_q\|_{L^\infty} \le \frac{4\tau_{\mathrm{in}}^2}{\tau^3} + \frac{3\sigma'^2}{\tau\sigma^2},
   \qquad
   \|\nabla_z\tilde\zeta_q - \nabla_z\hat\zeta_q\|_{L^\infty} \le \frac{7\sigma'^2}{\sigma^3} + \frac{4\tau_{\mathrm{in}}^2}{\tau^2\sigma}.
   $$
   Since $\tau_{\mathrm{in}}, \sigma' < \frac{\rho}{100} = \frac{y^2}{10^7(Q+1)M_1}$, each fraction is $\le \frac{1}{10^{14}(Q+1)^2 M_1^2}$. Since $\operatorname{supp}(b)\subset[1/8, 7/8]\times\mathbb T^2$, we have $\int_{-1/2}^{3/2}\int_{\mathbb T^2}(1 + |\bar b|)\,dz\,dt' \le 2 + \int_{1/8}^{7/8}\|b(s)\|_{L^2}\,ds \le 2 + \sqrt{2}\,M_1 < 3 M_1$ (as $M_1 \ge 2$); summing over $q$ contributes $< 10^{-10}$.
2. *Replacing $\bar b\cdot\nabla_z\hat\zeta_q$ by $\bar b_\sigma\cdot\nabla_z\hat\zeta_q$:* Writing $\bar b(t', z) - \bar b_\sigma(t', z) = \int_{\mathbb R^2} G_{\sigma^2}(y)\int_0^1 D_x\bar b(t', z - s y)y\,ds\,dy$ and substituting $h = s y$ yields pointwise $|\bar b(t', z) - \bar b_\sigma(t', z)| \le \int_{\mathbb R^2} K_\sigma(h)\,|D_x\bar b(t', z - h)|_F\,dh$, where $K_\sigma(h) := \int_0^1 \frac{|h|}{s^3} G_{\sigma^2}(h/s)\,ds = \frac{1}{2\pi|h|} e^{-|h|^2/(4\sigma^2)}$. Split $K_\sigma$ at $|h| \le r$ vs. $|h| > r$ with $r := \sigma/\sqrt{B}$, noting $\|\nabla_z\hat\zeta_q\|_{L^\infty} \le \|\nabla G_{\sigma^2}\|_{L^1} = \frac{\sqrt{\pi}}{2\sigma} < \frac{1}{\sigma}$:
   - *Near part ($|h| \le r$):* $\int_{|h|\le r} K_\sigma(h)\,dh \le r = \frac{\sigma}{\sqrt{B}}$; multiplying by $|\nabla_z\hat\zeta_q| \le \frac{1}{\sigma}$ and $|(w_\delta^{(q)})^2 - w^2| \le 1$ and summing over $q$ contributes at most $\frac{(Q + 1) M_1}{\sqrt{B}}$.
   - *Far part ($|h| > r$):* Using $e^{-x}(1 + 4x)^2 \le 16 e^{-7/4} < 4$ and Lemma 6.1(1), for $|h| > \sigma/\sqrt{B}$ we have $K_\sigma(h) \le \frac{\sqrt{B}}{2\pi\sigma} e^{-|h|^2/(4\sigma^2)} \le 2\sqrt{B}\,\sigma\,\Phi_\sigma(h) \le 2\sqrt{B}\,\sigma\,(R_0 + 2)^2\Phi_{\tilde\sigma}(h)$. Multiplying by $|\nabla_z\hat\zeta_q| \le \frac{1}{\sigma}$ cancels $\sigma$ and bounds the integrand by $4\sqrt{B}\,(R_0 + 2)^2 W_{\mathrm{fine}}(t', z)\,|w_\delta^{(q)} - w|$. By Step 3's bound $\sup_{|h|\le\delta}\iint W_{\mathrm{fine}}|w(\cdot - h) - w| \le \frac{24 M_1}{B}$, summing over $q$ contributes at most $\frac{96(Q + 1)(R_0 + 2)^2 M_1}{\sqrt{B}}$.
   By our choice $B \ge 10^{12}(Q + 1)^2(R_0 + 2)^4 M_1^2$, both parts together contribute $< 0.0001$.
3. *Removing $p_{\tau_{\mathrm{in}}^2}^{(1D)}$ to pass to $\widehat H_q(s, z)\big(((u_R)_\delta^{(q)}(s, z))^2 - u_R(s, z)^2\big)$:*
   - In the $\partial_{t'}\hat\zeta_q$ term, replacing $w$ by $u_R$ via (6.12) and $\|\partial_{t'}\hat\zeta_q\|_{L^\infty} < 1/\tau$ incurs at most $(Q+1)\cdot\frac{2}{\tau}\cdot\frac{4 M_1\tau_{\mathrm{in}}}{R^2} \le \frac{8}{10^6 M_1 B} < 10^{-5}$.
   - In the $\bar b_\sigma\cdot\nabla_z\hat\zeta_q$ term, write $\bar b_\sigma(t', z) = \int_{1/8}^{7/8} p_{\tau_{\mathrm{in}}^2}^{(1D)}(t' - s)\,b_\sigma(s, z)\,ds$ (since $\operatorname{supp}(b)\subset[1/8, 7/8]\times\mathbb T^2$). Replacing $\nabla_z\hat\zeta_q(t', z)$ by $\nabla_z\hat\zeta_q(s, z)$ (via $\|\partial_t\nabla_z\hat\zeta_q\|_{L^\infty} \le \frac{1}{2\tau\sigma}$), replacing $w(t', \cdot)$ by $u_R(s, \cdot)$ (via (6.12), error $\le \frac{4 M_1}{R^2}(\tau_{\mathrm{in}} + |t'-s|)$), and integrating $t'\in[-1/2, 3/2]$ (tail $1 - \int_{-1/2}^{3/2} p_{\tau_{\mathrm{in}}^2}^{(1D)}(t'-s)\,dt' \le 2 e^{-1/(16\tau_{\mathrm{in}}^2)} \le 32\tau_{\mathrm{in}}^2$ for $s\in[1/8, 7/8]$) incurs at most
     $$
     (Q + 1)\left(\frac{M_1\tau_{\mathrm{in}}}{\tau\sigma} + \frac{13 M_1^2\tau_{\mathrm{in}}}{\sigma R^2} + \frac{50 M_1\tau_{\mathrm{in}}^2}{\sigma}\right) \ <\ 0.0002
     $$
     by our choice $\tau_{\mathrm{in}} = \frac{y R^2}{10^6(Q + 1) M_1^2 B}$.
4. *Bounding $-\sum_{q=0}^Q \int_{-1/2}^{3/2}\int_{\mathbb T^2}\widehat H_q(s, z)\big(((u_R)_\delta^{(q)})^2 - u_R^2\big)\,dz\,ds$:*
   Split $\widehat H_q = (\widehat H_q - \widehat H_q *_x p_{\rho^2}^{(2D)}) + \widehat H_q *_x p_{\rho^2}^{(2D)}$.
   - *Smoothing error:* Using $\|\nabla_z\partial_s\hat\zeta_q\|_{L^\infty} \le \frac{1}{2\tau\sigma}$, $\|\nabla_z\hat\zeta_q\|_{L^\infty} \le \frac{1}{\sigma}$, and $\|D_z^2\hat\zeta_q\|_{L^\infty} \le \|D^2 G_{\sigma^2}\|_{L^1} \le \frac{2}{\sigma^2}$, we have $\sum_{q=0}^Q \|\nabla_z\widehat H_q\|_{L^1([-1/2,3/2]\times\mathbb T^2)} \le (Q+1)(\frac{1}{\tau\sigma} + \frac{M_1}{\sigma} + \frac{3 M_1}{\sigma^2}) \le \frac{5(Q+1) M_1}{y\sigma}$, so $\sum_{q=0}^Q \|\widehat H_q - \widehat H_q *_x p_{\rho^2}^{(2D)}\|_{L^1} \le \sqrt{\pi}\,\rho\,\frac{5(Q+1) M_1}{y\sigma} \le \frac{5\sqrt{\pi}}{10^5} < 0.0001$.
   - *Smoothed main term:* By Lemma 6.1(1), $|\widehat H_q *_x p_{\rho^2}^{(2D)}| \le 3(|\widehat H_q| *_x \Phi_\rho^{\mathrm{per}})$. Using $|((u_R)_\delta^{(q)})^2 - u_R^2| \le 2\int_{B_1}\phi^{(q)}(y)|u_R(\cdot - \delta y) - u_R|\,dy$, Cauchy–Schwarz in $(s, z)$ for each $q$, discrete Cauchy–Schwarz over $q = 0, \dots, Q$, $W_{\mathrm{sw}} \le (1 + \Sigma(\zeta))\,\widetilde W$, and (6.11), the smoothed main term is at most
     $$
     6\sup_{|h|\le\delta} \left(\sum_{q=0}^Q \iint |\widehat H_q| *_x \Phi_\rho^{\mathrm{per}}\right)^{1/2} \left(\iint W_{\mathrm{sw}}\,\big(u_R(\cdot - h) - u_R\big)^2\right)^{1/2}
     \ \le\ \frac{60\,\big(1 + \Sigma(\zeta)\big)}{B}
     \ <\ 0.0001.
     $$

Combining Parts 1–4 gives $|\mathrm{I}_{\mathrm{sw}}| < 0.0006 < 0.001$. Summing all bounds on the right-hand side of (2.8) yields $|\mathrm{RHS}| < 0.014 < 0.10 < \mathrm{LHS}$, a contradiction. Thus $32\varepsilon > \sigma_J$.

**Step 5 (Scale recursion (6.9) and corollaries).**
As in Theorem 2.5 Step 2, $Q + 1 \le 3\cdot 10^{10} M_1^2$, $R_0 + 2 \le 20 M_1^{1/2}$, $\gamma^{-5/2} \le 6\cdot 10^{25} M_1^5$, and $C_{\mathrm{step}} \le 10^{21} M_1^4$, giving $B_k \le 10^{39} M_1^8 + 10^6\Sigma_{\mathrm{sw}}^*(\tau_k, \sigma_k)$ and $\tau_{k+1} < \sigma_{k+1}$ (so $y_{k+1} = \tau_{k+1}$). Taking $\log_2$ of (6.8) gives $\log_2(1/s_{k,0}) \le 2 W_k + \log_2(10^{18} M_1^3)$, $\log_2(1/s_{k, N_k}) = \log_2(1/s_{k,0}) + B_k^2\log_2(B_k C_{\mathrm{step}})$, and
$$
W_{k+1} = W_k + 2\log_2(1/s_{k, N_k}) + \log_2\big(10^6(Q + 1) M_1^2 B_k\big)
\ \le\ 5 W_k + 3 B_k^2\log_2(B_k C_{\mathrm{step}})
$$
(using $B_k \ge 10^{32} M_1^6$), proving (6.9).
- *Claim 1:* Put $\bar B := 10^{39} M_1^8(1 + \Lambda) \ge B_k$ and $R_{\mathrm{rec}} := 3\bar B^2\log_2(\bar B C_{\mathrm{step}})$. By hypothesis, $W_0 = \log_2(1/\tau_0) \le R_{\mathrm{rec}}$, so iterating $W_{k+1} \le 5 W_k + R_{\mathrm{rec}}$ gives $\log_2\frac{1}{32\varepsilon} < W_J \le 5^J(W_0 + R_{\mathrm{rec}}) \le 5^J\cdot 2 R_{\mathrm{rec}} \le 5^J\cdot 6(\bar B C_{\mathrm{step}})^3$. Taking $\log_2$ (for $\varepsilon < 1/64$) yields $\log_2\log_2\frac{1}{32\varepsilon} \le J\log_2 5 + 3 + 3\log_2(10^{60} M_1^{12}(1 + \Lambda)) \le 4\cdot 10^{280} M_1^{48} + 3\log_2(1 + \Lambda)$, proving (6.10); setting $\Lambda = C_0 M_1^p$ and absorbing the $-1$ offset via Proposition 1.2 Step 1 of `earlier/research.md` gives $\operatorname{cost}(b) \ge c_{C_0, p}(\log L)^{1/48}$.
- *Claim 2:* Using $W_k \ge 10$, we have $\log_2(2/y_k) \le 2 W_k$, so $B_k \le A_2 W_k^q$ with $A_2 := 10^{39} M_1^8 + 10^6 C_0 2^q M_1^p$, and (6.9) yields $W_{k+1} \le A_3 W_k^\alpha$ with $\alpha := 2q + 1 > 1$ and $A_3 := 5 + 3 A_2^2(\log_2(A_2 C_{\mathrm{step}}) + q)$. Iterating $\log_2 W_{k+1} \le \alpha\log_2 W_k + \log_2 A_3$ gives $\log_2 W_J \le \alpha^J(\log_2 W_0 + \frac{\log_2 A_3}{2q})$; taking $\log_2$ twice on $\log_2\frac{1}{32\varepsilon} < W_J$ yields $\log_2\log_2\log_2\frac{1}{32\varepsilon} \le J\log_2(2q + 1) + O_{C_0, p, q}(\log M_1)$, whence $\operatorname{cost}(b) \ge c_{C_0, p, q}(\log\log L)^{1/48}$. $\square$

**Corollary 6.3 (Multi-phase interleavings of arbitrary smooth single-direction shears and scale-persistent Rank-2 $W^{1,1}$ flows — 2026-11-26 17:10 EST) [PROVED].** *Let $\varepsilon \in (0, 1/64)$ and let $b$ be a smooth divergence-free velocity field on $[0, 1]\times\mathbb T^2$ with $\operatorname{cost}(b) = M_0$ ($M_1 = 2(M_0 + 1)$) whose flow makes $X_1(A_1)$ $\frac14$-mixed at scale $\varepsilon$. Suppose that after the monotone Step 1 time-uniformization (mapping $[0, 1]$ onto $[1/8, 7/8]$ and extending by $0$), $\mathbb R$ is partitioned into $M \ge 1$ consecutive intervals $\tilde I_1, \dots, \tilde I_M$ (with $M - 1$ transition points) such that for each $r \in \{1, \dots, M\}$, either:*
1. *(Single-direction shear phase — arbitrarily vanishing / sign-changing / moving support):* *there is a fixed unit direction $e_r$ ($n_r = e_r^\perp$) such that $D_x b(s, x) = g_r(s, x)(e_r\otimes n_r)$ for all $(s, x) \in \tilde I_r\times\mathbb T^2$; or*
2. *(Scale-persistent Rank-2 $W^{1,1}$ phase — non-radial, non-$W^{1,p}$, arbitrary multiscale concentration):* *for all $\tau \in (0, \tau_0^*]$ and $\sigma \in (0, \sigma_0]$ (where $\tau_0^* := \min(\sigma_0,\, \frac{\gamma}{10^7 M K M_1})$), $\iint_{\tilde I_r\times\mathbb T^2} \mathbf 1_{\{|\det\bar A_{\tau,\sigma}| < \gamma|\bar A_{\tau,\sigma}|_F^2\}} |\bar A_{\tau,\sigma}|_F\,dx\,dt \le \frac{10^{-6}}{2 M K}$ (in particular, this holds automatically if $|\det\bar A_{\tau,\sigma}| \ge \gamma|\bar A_{\tau,\sigma}|_F^2$ on $\tilde I_r\times\mathbb T^2$, e.g. with no $W^{1,p}$ ($p>1$) or radial symmetry assumption).*

*Then $\Sigma_{\mathrm{sw}}^*(\tau, \sigma) \le 2 M$ for all $\tau \in (0, \tau_0^*]$ and $\sigma \in (0, \sigma_0]$, and consequently*
$$
\log_2\log_2\frac{1}{32\varepsilon} \ \le\ 4\cdot 10^{280} M_1^{48} + 3\log_2(1 + 2 M).
\tag{6.13}
$$
*In particular, for any fixed or $M_1$-polynomial number of phases $M \le C_0 M_1^p$ interleaving arbitrary single-direction shears and arbitrary scale-persistent Rank-2 $W^{1,1}$ flows, $\operatorname{cost}(b) \ge c_{C_0, p}\,(\log L)^{1/48}$.*

*Proof.* For each $r \in \{1, \dots, M\}$, assign a fixed index $q_r \in \{0, \dots, Q\}$: set $q_r := 0$ if $\tilde I_r$ is a Rank-2 phase, and if $\tilde I_r$ is a shear phase along $e_r$, pick $q_r \in \{1, \dots, Q\}$ such that the angle $\bmod\,\pi$ between $e_r$ and $a_{q_r}$ is $\le \frac{\pi}{2 Q}$ (whence $|e_r\otimes n_r - a_{q_r}\otimes n_{q_r}|_F \le \frac{\pi}{Q} < \frac{2\pi}{Q}$). Define the purely time-dependent partition of unity $\zeta_q(t, x) := \sum_{r : q_r = q} \mathbf 1_{\tilde I_r}(t)$. Because $\zeta_q$ is independent of $x$, $\nabla_z\hat\zeta_q \equiv 0$, and across the $M - 1$ transition points of $\{\tilde I_r\}$, $\sum_{q=0}^Q \int_{-1/2}^{3/2}\int_{\mathbb T^2}|\partial_s\hat\zeta_q|\,dz\,ds \le 2(M - 1) < 2 M$.

To verify admissibility (6.7a) for every $\tau \in (0, \tau_0^*]$ and $\sigma \in (0, \sigma_0]$:
- On each Rank-2 phase $\tilde I_r$ ($q_r = 0$), the misaligned mass in $S_{\mathrm{r1}}$ is by hypothesis $\le \frac{10^{-6}}{2 M K}$.
- On each shear phase $\tilde I_r$ ($q_r \ge 1$), split $\bar A = \bar A^{(r)} + \bar A^{(\mathrm{out})}$ where $\bar A^{(r)} := (\mathbf 1_{\tilde I_r} D_x b) *_{t,x} p_{\tau^2}^{(1D)} p_{\sigma^2}^{(2D)} = \lambda(t, x)(e_r\otimes n_r)$ and $\bar A^{(\mathrm{out})} := (\mathbf 1_{\tilde I_r^c} D_x b) *_{t,x} p_{\tau^2}^{(1D)} p_{\sigma^2}^{(2D)}$. At any $(t, x) \in \tilde I_r\times\mathbb T^2$ with $\bar A \ne 0$, putting $\iota := \operatorname{sgn}(\lambda)$ (taking $+1$ if $\lambda = 0$) gives $|U - \iota e_r\otimes n_r|_F \le \frac{||\lambda| - |\bar A|_F| + |\bar A^{(\mathrm{out})}|_F}{|\bar A|_F} \le \frac{2|\bar A^{(\mathrm{out})}|_F}{|\bar A|_F}$, hence $|U - \iota a_{q_r}\otimes n_{q_r}|_F \le \frac{2|\bar A^{(\mathrm{out})}|_F}{|\bar A|_F} + \frac{\pi}{Q}$ and $|\det U| = |\det U - \det(\iota e_r\otimes n_r)| \le \sqrt{2}\,|U - \iota e_r\otimes n_r|_F < \frac{4|\bar A^{(\mathrm{out})}|_F}{|\bar A|_F}$. Thus at every misaligned point $(t, x) \in \tilde I_r\times\mathbb T^2$ (either $|\det U| \ge \gamma$ or $\min_{\iota'}|U - \iota' a_{q_r}\otimes n_{q_r}|_F > 6\gamma + \frac{2\pi}{Q}$), we have $|\bar A|_F \le \frac{4}{\gamma}|\bar A^{(\mathrm{out})}|_F$. Integrating over $\tilde I_r\times\mathbb T^2$ using $\|D_x b(s)\|_{L^1} \le M_1$ and $\int_0^\infty\int_{-\infty}^0 p_{\tau^2}^{(1D)}(t - s)\,ds\,dt = \int_0^\infty u\,p_{\tau^2}^{(1D)}(u)\,du = \frac{\tau}{\sqrt{\pi}}$ (at most two endpoints of $\tilde I_r$) bounds the misaligned mass on $\tilde I_r$ by $\frac{4}{\gamma}\cdot\frac{2\tau}{\sqrt{\pi}} M_1 < \frac{5 M_1\tau}{\gamma} \le \frac{10^{-6}}{2 M K}$ (since $\tau \le \tau_0^*$).

Summing over all $M$ phases gives $\mathcal E(\zeta; \tau, \sigma) \le \frac{10^{-6}}{K}$, so $\zeta$ is admissible and $\Sigma_{\mathrm{sw}}^*(\tau, \sigma) \le 2 M$. Finally, $\log_2(1/\tau_0^*) \le \log_2(10^7 M K M_1/\gamma) \le \log_2(10^{22} M M_1^4) \le 3\big(10^{39} M_1^8(1 + 2 M)\big)^2$, so Theorem 6.2(1) with $\Lambda = 2 M$ yields (6.13). $\square$

---

### 6.3 Numerical Verification of Theorem 5.11 and Lemma 6.1 [NUMERICAL]

We verified Theorem 5.11 and Lemma 6.1 in `scripts/test_phase_and_weighted_l2.c` (`clang -O2 -lm`):
1. **Theorem 5.11 (1D maximal bound & multi-phase compositions):** Across 5 extreme BV measures on $\mathbb T$ ($A = 10^{-4}$ to $10^2$: single point masses, multiscale spikes, uniform + dense jumps), the exact discrete integral $\int_{\mathbb T}\log(1 + 2 M_{\mathbb T}\mu)\,ds$ satisfied $\mathrm{LHS}/\Phi(1, 6 A) \in [0.1568, 0.6737] \le 1.0$. On random interleaved multi-phase $S_V + S_H + R$ compositions ($m \in \{2, 10, 40\}$ phases, $6$ moves per phase, $50{,}000$ close pairs at $\varepsilon = 10^{-4}$), Monte-Carlo pair-stretching stayed at ratio $\le 0.0019$ of (5.23).
2. **Lemma 6.1 (pointwise kernel bounds, Riesz far-part bound, and 2D weighted $L^2(W)$ heat-flow telescoping):** Across $\sigma \in \{0.2, 0.05, 0.01\}$, we verified $\max(|\nabla\Phi_\sigma|\sigma/\Phi_\sigma) = 2.0000 \le 2$, $\max(|\Delta\Phi_\sigma|\sigma^2/\Phi_\sigma) = 8.0000 \le 8$, $\max(G_{t_0}/\Phi_\sigma) = 2.7804 \le 3$ ($t_0\in[\frac14\sigma^2, \sigma^2]$), and $\max(K_\sigma^{\mathrm{far}}/(2\sqrt{B}\sigma\Phi_\sigma)) = 0.2496 \le 1$. On a $256\times 256$ periodic FFT grid across $24$ combinations of $(\sigma, W, u)$ (point-mass spike, line measure, double-vortex weight; multiscale stripes, fine checkerboard, random $0/1$, spike-aligned disk), Claim 2(b) had zero violation ($0.000\times 10^0$), Claim 2(c) had max commutator ratio $0.0294 \le 1.0$, and Claim 2(d) had max telescoping ratio $0.0406 \le 1.0$.

### 6.4 Structural Obstructions to Breaking $\log^*$ Unconditionally Within Ambrosio's Framework and to Beating $O(L/\log L)$ [HEURISTIC — 2026-11-26 17:10 EST]

We record three sharp structural obstructions identified while attacking $\Sigma_{\mathrm{sw}}^*$ unconditionally and exploring potential $o(L/\log L)$ flows:
1. **Why $\Sigma_{\mathrm{sw}}^*(\tau_k, \sigma_k)$ genuinely forces a tower inside $L^2$-commutator renormalization:** Two explicit $O(1)$-cost smooth divergence-free adversaries make $\Sigma_{\mathrm{sw}}^*(\tau_k, \sigma_k) \gtrsim 1/(J y_k)$ across $J/2$ outer scales simultaneously:
   - *(Multiscale temporal switching):* Partition $[0, 1]$ into $J$ pieces $E_0, \dots, E_{J-1}$ of gradient mass $M_1/J$ each, with $b$ alternating sharp $V/H$ shears on $E_r$ at frequency $M_r \in (1/\tau_r, 1/\tau_{r+1})$. At outer scale $\tau_k$ ($k \approx J/2$), half the total mass ($E_0 \cup \dots \cup E_{k-1}$) already oscillates at frequencies up to $1/\tau_{k-1}$ — too much mass to mask into $\zeta_0$ via (6.7a), while on $E_{k-1}$ alone $\int |\partial_s\hat\zeta_q| \sim 1/(J\tau_{k-1})$.
   - *(Multiscale spatial checkerboard switching):* Superpose a steady background shear $(0, \sin 2\pi x_1)$ with an $M\times M$ checkerboard of localized stream-function patches $\psi_{i,j}(x) = \ell^2 \eta(x_1/\ell)\chi(x_2/\ell)$ ($\ell = 1/M = 100 J\sigma$) alternating pure $V$ and pure $H$ shear on $64\%$ of each cell (total $L^1$ cost $O(1)$). The background sweeps across $M \sim 1/(J\sigma)$ transitions per unit time, forcing $\int |b_\sigma\cdot\nabla_z\hat\zeta_q|\,dx \sim 1/(J\sigma)$.
   - *(Littlewood–Paley lock-in):* Even using the quadratic even-mollifier variance identity $(w^2)*\phi_\delta^{(q)} - (w_\delta^{(q)})^2 = \frac12\iint \phi^{(q)}(y)\phi^{(q)}(y')(w(\cdot-\delta y)-w(\cdot-\delta y'))^2$ and log-averaging over $\delta \in [s_{\mathrm{lo}}, s_{\mathrm{hi}}]$, $L^2$ Littlewood–Paley conservation $\int_0^1 \|\Delta_\delta u\|_{L^2}^2\frac{d\delta}{\delta} \asymp 1$ caps the averaged oscillation at $\Omega(1/\log(s_{\mathrm{hi}}/s_{\mathrm{lo}}))$, forcing $\log(s_{\mathrm{hi}}/s_{\mathrm{lo}}) \gtrsim \Sigma_{\mathrm{sw}}^* \sim 2^{W_{k-1}}$ and hence a tower recursion. Breaking $\log^*(1/\varepsilon)$ unconditionally therefore appears to require a mechanism outside Ambrosio's $b$-aligned $L^2$ mollifier framework (e.g., a $u$-aligned geometric energy immune to small-scale dipoles).
2. **Pure $S_V + S_H$ unit-cost pair-stretching (`scripts/test_sv_sh_unit_cost.c`):** On alternating vertical/horizontal strip shears of total cost $A_S = 1$ with $m \in \{2, 10, 50, 200, 1000\}$ switches (uniform, aligned, log-spaced, and random cuts at $\varepsilon = 10^{-6}$), Monte-Carlo pair-stretching $\iint\log\frac{d_\varepsilon(Gu,Gv)}{d_\varepsilon(u,v)}\,d\pi$ stayed $\le 0.317$ across all four test matchings (`fixed-eps`, `origin-refl`, `45deg-x0`, `dyadic-45`), even where Theorem 5.11's RHS reached $36.71$.
3. **Elevator-speed conservation against $o(L/\log L)$ sweeping in $S_V + S_H + R$:** In `refs/sweeping-parallel-bands.tex`, $J$ nested column widths share a single advancing vertical jump $\{x = t\}$ of speed $B$ (cost $2 B$), giving refinement factor $B$ per turn layer ($J\log B = L$, cost $B + J = O(L/\log L)$). Replacing the advancing jump by a smooth hyperbolic stretcher (e.g. $C^B$ of cost $2 B$, stretch $e^{0.96 B}$) cannot be shared across $J$ scales because bulk derivative is consumed per unit area ($\frac{1}{r^2}\cdot 2 B r^2 = 2 B$), while any rigid-elevator cut-and-paste mechanism has cut speed capped in $L^1$ by $\operatorname{cost}(b) = B$, never $e^B$.

---

## 7. Method Selection and Quantitative Lagrangian Framework (2026-11-26 17:58 EST)

### 7.1 Comparison of Candidate Methods: Lagrangian Untangling vs. $u$-Aligned Geometric Energies [HEURISTIC]

Section 6.4 item 1 established that inside Ambrosio's $b$-aligned $L^2$-commutator framework, the $\log^*$ tower is genuine: two explicit $O(1)$-cost smooth divergence-free flows (multiscale temporal $V/H$ switching and a steady $M\times M$ spatial $V/H$ checkerboard) force $\Sigma_{\mathrm{sw}}^*(\tau_k, \sigma_k) \gtrsim 1/(J y_k)$ across $J/2$ scales simultaneously without mixing at fine scales. Following the supervisor's directive to change method rather than refine Eulerian commutator bookkeeping, we compare the two candidate directions before committing:

1. **Candidate (b) — $u$-aligned geometric energies (REJECTED).** Every natural $u$-aligned geometric energy encounters an *opposite-horn trap* between localized dipoles and pure shears:
   - *Hard boundary-distance functionals* (such as Cooperman's $E_{\mathrm{Coop}}(t) = \int_{D_t}\log(1/\operatorname{dist}(z, \partial D_t))\,dz$): immune to Adversary 1 (rapid temporal $V/H$ switching), but **fail** on localized dipoles (even on a flat boundary $\{x_2 = 0\}$, a dipole of support $B_\eta$, speed $1$, and cost $\Theta(\eta)$ yields $|\dot E_{\mathrm{Coop}}| \sim \eta\log(\rho/\eta) \sim L\,\operatorname{cost}$, while on a needle tip it diverges as $\rho/\eta \to \infty$), **fail** on Adversary 2 (steady spatial checkerboard of localized dipoles/vortices), and lose $\sqrt{L}$ on `refs/sweeping-parallel-bands.tex` due to small-turn exterior punctures $D_i\rho$.
   - *Soft / averaged $u$-aligned energies* (Bianchini semi-norm, Lipschitz-threshold interpolants $E_{\psi_\alpha}$ of §5.4 item 3, soft $\alpha$-density radius $r_\alpha$ of §5.4 item 4, and crosshair distance $r_\times$ of §5.4 item 2): immune to zero-area dipoles, but **fail** on pure shears (the HSSS §6.2 singular integral, van der Corput alignment, and two-comb counterexamples).
2. **Candidate (a) — Quantifying Bianchini–Bonicatto's (2020) Lagrangian trajectory untangling / approximate-flow cylinders, aimed directly at Carbon's Theorem 7.2 / Theorem 8.1 oscillation tail $\eta_{\mathrm{conc}}^*(\Lambda)$ (CHOSEN).**
   - *Target reduction (`refs/carbon-notes.md`, Theorem 7.2 — verified `Correct` in `refs/carbon-referee.md` — and Theorem 8.1):* For any smooth divergence-free $b$ on $[0, 1]\times\mathbb T^2$ with lifted displacement $D(\hat u) = \widehat X_1(\hat u) - \hat u$, let $\mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u)}) := \inf\{R \ge 0 : \exists\, c\in\mathbb R^2,\ |\{\zeta\in\overline{B_\rho(\hat u)} : |D(\zeta)-c|\le R\}| \ge \frac78|B_\rho|\}$, $\mathcal M_{\mathrm{conc}}(D)(u) := \sup_{0<\rho\le 1/8}\mathcal R_{\mathrm{conc}}(D;\overline{B_\rho(\hat u)})/\rho$, and $\eta_{\mathrm{conc}}^*(\Lambda) := \sup_{\operatorname{cost}(b)\le 1} |\{u\in\mathbb T^2 : \mathcal M_{\mathrm{conc}}(D)(u) > \Lambda\}|$. (We note from `referee.md` Entry 11 item 62 that Carbon's Theorems 9.1–9.2 establish $\eta^*(\Lambda) \equiv 1$ for the $L^1$-oscillation tail $\mathcal M_{\mathrm{osc}}$ and $\eta_{\mathrm{conc}}^*(\Lambda) \ge c_0\frac{\log\log\Lambda}{\log\Lambda}$, confirming that $\mathcal M_{\mathrm{conc}}$ — or the even simpler single-shift tail $\omega_*(R)$ introduced in Theorem 7.3 below — is the sharp non-degenerate target.) By Carbon (8.2), $\Lambda^*(\varepsilon) \le 8 + 2\int_1^L \eta_{\mathrm{conc}}^*(e^x)\,dx$ (with **no** $\sqrt{L/\log L}$ cap in the layer-cake form), so **any** explicit decay $\eta_{\mathrm{conc}}^*(\Lambda) \le \omega(\Lambda) \to 0$ yields an unconditional lower bound for all smooth divergence-free flows:
     - $\omega(\Lambda) = C(\log\log\log\Lambda)^{-\gamma} \implies M(\varepsilon) \ge c(\log\log L)^\gamma$ (already beats $\log^*(1/\varepsilon)$ unconditionally);
     - $\omega(\Lambda) = C(\log\log\Lambda)^{-\gamma} \implies M(\varepsilon) \ge c(\log L)^\gamma$;
     - $\omega(\Lambda) = C(\log\Lambda)^{-\gamma}$ ($\gamma\in(0,1)$) $\implies M(\varepsilon) \ge c L^\gamma$;
     - $\omega(\Lambda) = C\frac{\log\log\Lambda}{\log\Lambda} \implies M(\varepsilon) \ge c\frac{L}{(\log L)^2}$, matching the unit-cost `sweeping-parallel-bands` example ($\alpha \asymp 1/B \asymp \frac{\log\log\Lambda}{\log\Lambda}$ at $\rho = B^{-B}$, $\Lambda \asymp B^{B-1}$).
   - *Complete immunity to both §6.4 adversaries, shears, and vortices:*
     - On **Adversary 1** ($M$ alternating $V/H$ step shears of shift $\frac{1}{2M}$ at $M$ lines, total cost $2$): $|E_\Lambda^{\mathrm{conc}}| \le C/\Lambda$ uniformly in $M$ (numerically $0$ for $\Lambda \ge 8$ at $M = 64, 256$; see §7.4).
     - On **Adversary 2** (steady background shear plus $M\times M$ spatial $V/H$ checkerboard, cost $O(1)$): $|D_x b|_F \le C$ uniformly in $M$, so $X_1$ is $e^C$-Lipschitz and $|E_\Lambda^{\mathrm{conc}}| = 0$ for all $\Lambda > e^C$, uniformly in $M$.
     - On pure shears and bounded-gradient radial vortices: $|E_\Lambda^{\mathrm{conc}}| \le C/\Lambda$.
   - *Structural advantage:* Following trajectories via Bianchini–Bonicatto's cylinders of approximate flow (Proposition 7.1 below) eliminates both the $\sigma^{-1}$ Eulerian partition-of-unity gluing loss and the $\sigma^{-2}$ rank-two localization loss of `refs/explicit-lower-bound.tex` §1.2. At the same time, Proposition 7.2 below proves that no decay bound on $\eta_{\mathrm{conc}}^*(\Lambda)$ can be extracted from a *single* low-budget Vitali ball $B_*$ in Carbon Theorem 8.1(3) in isolation: the proof must exploit the *collective* area $\sum_{j=1}^P |B_{\rho_j}(u_j)| \ge \frac{\alpha}{10}$ of all disjoint Vitali balls together.

We therefore commit to **Candidate (a)** and target quantitative decay bounds on $\eta_{\mathrm{conc}}^*(\Lambda)$ (via the collective Vitali separation problem and Lagrangian trajectory untangling).

---

### 7.2 Scale-Invariant Approximate-Flow Cylinder Lateral-Flux Lemma [PROVED]

The basic quantitative building block from Bianchini–Bonicatto (2020) is controlling the measure of trajectories that escape a smoothly moving approximate-flow cylinder $C(t)$ by the integrated velocity discrepancy across its lateral wall. We record the exact scale-invariant formulation for both affine-deforming ellipses and rigid translating disks.

**Proposition 7.1 (Approximate-flow cylinder lateral-flux bound — 2026-11-26 17:58 EST) [PROVED].** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$, with lifted flow $\widehat X_t : \mathbb R^2 \to \mathbb R^2$ and lifted displacement $D(\hat u) = \widehat X_1(\hat u) - \hat u$. Fix any $\rho > 0$ and $\hat u_0 \in \mathbb R^2$.*
1. *(General affine cylinder)* *Let $\bar\gamma : [0, 1] \to \mathbb R^2$ and $M : [0, 1] \to \mathrm{SL}(2, \mathbb R)$ be smooth with $\bar\gamma(0) = \hat u_0$ and $M(0) = I$, and set $A(t) := \dot M(t) M(t)^{-1}$ ($\operatorname{tr} A(t) \equiv 0$) and $C_{2\rho}(t) := \bar\gamma(t) + M(t) B_{2\rho}(0)$. Then*
   $$
   \frac{\big|B_\rho(\hat u_0) \setminus \widehat X_1^{-1}\big(C_{2\rho}(1)\big)\big|}{|B_\rho|}
   \ \le\ \frac{1}{\rho |B_\rho|} \int_0^1 \int_{B_{2\rho}(0)} \Big|M(t)^{-1}\Big(b\big(t, \bar\gamma(t) + M(t) y\big) - \dot{\bar\gamma}(t) - A(t) M(t) y\Big)\Big|\,dy\,dt.
   \tag{7.1}
   $$
2. *(Self-consistent affine average flow)* *If $(\bar\gamma, M)$ solves the globally defined smooth ODE system $\dot{\bar\gamma}(t) = \fint_{B_{2\rho}(0)} b(t, \bar\gamma(t) + M(t) y)\,dy$, $\dot M(t) = A(t) M(t)$ with $A(t) := \fint_{B_{2\rho}(0)} D_x b(t, \bar\gamma(t) + M(t) y)\,dy$ ($\bar\gamma(0) = \hat u_0$, $M(0) = I$), then $\det M(t) \equiv 1$ and*
   $$
   \frac{\big|B_\rho(\hat u_0) \setminus \widehat X_1^{-1}\big(C_{2\rho}(1)\big)\big|}{|B_\rho|}
   \ \le\ 32 \int_0^1 \fint_{B_{2\rho}(0)} \Big|M(t)^{-1}\Big(D_x b\big(t, \bar\gamma(t) + M(t) y\big) - A(t)\Big) M(t)\Big|_F\,dy\,dt.
   \tag{7.2}
   $$
3. *(Rigid translating cylinder and global $L^1$ average)* *Let $Y_t^{(2\rho)} : \mathbb R^2 \to \mathbb R^2$ be the area-preserving flow of the smoothed divergence-free field $b_{2\rho}(t, x) := \fint_{B_{2\rho}(x)} b(t, z)\,dz$. Taking $M(t) \equiv I$ and $\bar\gamma(t) = Y_t^{(2\rho)}(\hat u_0)$ gives, for every $\hat u_0 \in \mathbb R^2$,*
   $$
   \frac{\big|B_\rho(\hat u_0) \setminus \widehat X_1^{-1}\big(B_{2\rho}(Y_1^{(2\rho)}(\hat u_0))\big)\big|}{|B_\rho|}
   \ \le\ 32 \int_0^1 \fint_{B_{2\rho}(Y_t^{(2\rho)}(\hat u_0))} |D_x b(t, z)|_F\,dz\,dt,
   \tag{7.3a}
   $$
   *and integrating over $u_0 \in \mathbb T^2$ gives the scale-invariant bound*
   $$
   \int_{\mathbb T^2} \frac{\big|B_\rho(\hat u_0) \setminus \widehat X_1^{-1}\big(B_{2\rho}(Y_1^{(2\rho)}(\hat u_0))\big)\big|}{|B_\rho|}\,du_0
   \ \le\ 32\,\operatorname{cost}(b).
   \tag{7.3b}
   $$
   *In particular, for every individual radius $\rho \in (0, 1/8]$, $|\{u_0 \in \mathbb T^2 : \mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u_0)}) > 3\rho\}| \le 256\,\operatorname{cost}(b)$.*

*Proof.*
1. For any $\epsilon \in (0, 1/4)$, pick a smooth nonincreasing cutoff $\psi_\epsilon \in C^\infty([0, \infty); [0, 1])$ with $\psi_\epsilon(s) = 1$ for $s \le 1$, $\psi_\epsilon(s) = 0$ for $s \ge 2$, and $0 \le -\psi'_\epsilon(s) \le 1 + \epsilon$ on $[1, 2]$. Put $\phi_0(z) := \psi_\epsilon(|z - \hat u_0|/\rho)$ and transport $\phi_0$ by the affine flow $\widetilde Y_t(z) := \bar\gamma(t) + M(t)(z - \hat u_0)$ of $\tilde b(t, x) := \dot{\bar\gamma}(t) + A(t)(x - \bar\gamma(t))$:
   $$
   \phi_t(x) \ :=\ \phi_0\big(\widetilde Y_t^{-1}(x)\big) \ =\ \psi_\epsilon\!\left(\frac{|M(t)^{-1}(x - \bar\gamma(t))|}{\rho}\right),
   \qquad \partial_t\phi_t + \tilde b\cdot\nabla\phi_t \ \equiv\ 0.
   $$
   Since $\phi_0 \equiv 1$ on $B_\rho(\hat u_0)$, $\phi_1 \equiv 0$ outside $C_{2\rho}(1)$, and $0 \le \phi_1 \le 1$, we have $\mathbf 1_{B_\rho(\hat u_0)\setminus\widehat X_1^{-1}(C_{2\rho}(1))}(u) \le 1 - \phi_1(\widehat X_1(u)) = \phi_0(\widehat X_0(u)) - \phi_1(\widehat X_1(u))$ for every $u \in B_\rho(\hat u_0)$. Integrating over $u \in B_\rho(\hat u_0)$ and using the fundamental theorem of calculus and area preservation of $\widehat X_t$:
   $$
   \big|B_\rho(\hat u_0)\setminus\widehat X_1^{-1}(C_{2\rho}(1))\big|
   \ \le\ -\int_0^1\int_{\widehat X_t(B_\rho(\hat u_0))} \big(b(t, x) - \tilde b(t, x)\big)\cdot\nabla\phi_t(x)\,dx\,dt.
   $$
   Since $\mathbf 1_{\widehat X_t(B_\rho(\hat u_0))} \le 1$ and $\nabla\phi_t(x) = M(t)^{-T}(\nabla\phi_0)(\hat u_0 + M(t)^{-1}(x - \bar\gamma(t)))$ vanishes outside $C_{2\rho}(t)$ with $|\nabla\phi_0(\hat u_0 + y)| \le \frac{1+\epsilon}{\rho}\mathbf 1_{B_{2\rho}(0)}(y)$, changing variables $x = \bar\gamma(t) + M(t) y$ ($\det M(t) = 1$) gives
   $$
   \big|B_\rho(\hat u_0)\setminus\widehat X_1^{-1}(C_{2\rho}(1))\big|
   \ \le\ \frac{1+\epsilon}{\rho}\int_0^1\int_{B_{2\rho}(0)} \Big|M(t)^{-1}\Big(b\big(t, \bar\gamma(t) + M(t) y\big) - \dot{\bar\gamma}(t) - A(t) M(t) y\Big)\Big|\,dy\,dt.
   $$
   Letting $\epsilon \downarrow 0$ and dividing by $|B_\rho|$ yields (7.1).
2. Because $b$ and $D_x b$ are smooth and bounded on $[0, 1]\times\mathbb T^2$, the ODE for $(\bar\gamma, M)$ has smooth coefficients with $|\dot M|_F \le \|D_x b\|_{L^\infty}|M|_F$, hence a unique smooth solution on $[0, 1]$; since $\operatorname{tr} A(t) = \fint_{B_{2\rho}(0)} \operatorname{div}_x b(t, \bar\gamma(t) + M(t) y)\,dy = 0$, Liouville's formula gives $\det M(t) \equiv 1$.
   We next verify the disk Poincaré inequality: for any $R > 0$ and $g \in C^1(\overline{B_R(0)}; \mathbb R^2)$ with $\fint_{B_R(0)} g = 0$,
   $$
   \fint_{B_R(0)} |g(y)|\,dy \ \le\ \fint_{B_R(0)}\fint_{B_R(0)} |g(y) - g(w)|\,dw\,dy
   \ \le\ \frac{2 R}{|B_R|^2}\int_0^1 \iint_{B_R\times B_R} |D g(w + s(y - w))|_F\,dw\,dy\,ds.
   $$
   For $s \in [\frac12, 1]$, substituting $z = w + s(y - w) \in B_R(0)$ ($dz = s^2\,dy$) at fixed $w \in B_R(0)$ bounds the inner integral by $s^{-2}\int_{B_R}|D g|_F$; symmetrically for $s \in [0, \frac12]$, substituting $z = w + s(y - w)$ ($dz = (1 - s)^2\,dw$) at fixed $y \in B_R(0)$ yields $(1 - s)^{-2}\int_{B_R}|D g|_F$. Since $\int_0^1\min(s^{-2}, (1 - s)^{-2})\,ds = 2\int_{1/2}^1 s^{-2}\,ds = 2$, we get $\fint_{B_R(0)} |g(y)|\,dy \le 4 R\fint_{B_R(0)} |D g(z)|_F\,dz$.
   Apply this on $B_{2\rho}(0)$ ($R = 2\rho$) to $g(y) := M(t)^{-1}\big(b(t, \bar\gamma(t) + M(t) y) - \dot{\bar\gamma}(t) - A(t) M(t) y\big)$. By symmetry of $B_{2\rho}(0)$ ($\fint_{B_{2\rho}(0)} y\,dy = 0$) and the definition of $\dot{\bar\gamma}(t)$, $\fint_{B_{2\rho}(0)} g = 0$, while $D_y g(y) = M(t)^{-1}\big(D_x b(t, \bar\gamma(t) + M(t) y) - A(t)\big) M(t)$. Substituting into (7.1) and using $|B_{2\rho}|/|B_\rho| = 4$ gives $\frac{4}{\rho}\cdot(8\rho) = 32$, proving (7.2).
3. Setting $M(t) \equiv I$ ($A(t) \equiv 0$) and $\bar\gamma(t) = Y_t^{(2\rho)}(\hat u_0)$ in (7.1) and applying the same Poincaré inequality on $B_{2\rho}(0)$ to $g(y) := b(t, \bar\gamma(t) + y) - b_{2\rho}(t, \bar\gamma(t))$ ($D_y g(y) = D_x b(t, \bar\gamma(t) + y)$) gives (7.3a). Because $\operatorname{div}_x b_{2\rho} \equiv 0$, $Y_t^{(2\rho)}$ preserves Lebesgue measure on $\mathbb T^2$, so integrating (7.3a) over $u_0 \in \mathbb T^2$ and using Fubini yields (7.3b). Finally, if $|B_\rho(\hat u_0)\setminus\widehat X_1^{-1}(B_{2\rho}(Y_1^{(2\rho)}(\hat u_0)))| \le \frac18|B_\rho|$, then for every $\zeta \in B_\rho(\hat u_0)\cap\widehat X_1^{-1}(B_{2\rho}(Y_1^{(2\rho)}(\hat u_0)))$ (a subset of measure $\ge \frac78|B_\rho|$) we have $|D(\zeta) - (Y_1^{(2\rho)}(\hat u_0) - \hat u_0)| \le |\widehat X_1(\zeta) - Y_1^{(2\rho)}(\hat u_0)| + |\zeta - \hat u_0| \le 3\rho$, so $\mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u_0)}) \le 3\rho$; Markov's inequality on (7.3b) at threshold $\frac18$ gives $|\{\mathcal R_{\mathrm{conc}} > 3\rho\}| \le 256\,\operatorname{cost}(b)$. $\square$

---

### 7.3 Obstruction to Single-Ball Separation in Carbon Theorem 8.1(3) [PROVED]

In `refs/carbon-notes.md` Theorem 8.1(3), Vitali covering of $E_\Lambda^{\mathrm{conc}}(b)$ ($|E_\Lambda^{\mathrm{conc}}(b)| = \alpha > 0$) produces pairwise disjoint closed balls $B_{\rho_1}(u_1), \dots, B_{\rho_P}(u_P)$ of total area $\ge \frac{\alpha}{10}$ such that at least one ball $B_* = \overline{B_\rho(\hat u_0)}$ simultaneously satisfies the average Lagrangian gradient bound $\fint_{B_*} g_{\mathrm{Lag}}(u)\,du \le \frac{10}{\alpha}$ (where $g_{\mathrm{Lag}}(u) := \int_0^1 |D_x b(t, X_t u)|_F\,dt$) and macroscopic separation $\inf_{A_+}\widehat X_{1,i} - \sup_{A_-}\widehat X_{1,i} \ge \frac{\Lambda}{3}\rho$ of two subsets $A_+, A_- \subset B_*$ of measure $\ge \frac{1}{32}|B_*|$. Before building a Lagrangian proof on this dichotomy, we test whether the single-ball properties (8.4)–(8.5) alone can force any upper bound on $\Lambda$. The answer is **no**:

**Proposition 7.2 (Single-ball separation at $O(1)$ Lagrangian budget and unit cost — 2026-11-26 17:58 EST) [PROVED].** *For every $\rho \in (0, 1/16]$, there exists a smooth divergence-free velocity field $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with $\operatorname{cost}(b) \le 1$ such that on the ball $B_* := \overline{B_\rho(0)}$:*
1. $\fint_{B_*} \left(\int_0^1 |D_x b(t, \widehat X_t u)|_F\,dt\right) du \ \le\ \frac{10}{\pi} \ <\ 3.2$ *(independent of $\rho$);*
2. *there exist measurable subsets $A_+, A_- \subset B_*$ with $|A_+| = |A_-| > 0.46\,|B_*| > \frac{1}{32}|B_*|$ such that*
   $$
   \inf_{u\in A_+} \widehat X_{1, 2}(u) - \sup_{u\in A_-} \widehat X_{1, 2}(u) \ >\ \frac{1}{4} \ =\ \frac{\Lambda}{3}\,\rho, \qquad \Lambda := \frac{3}{4\rho} \ \xrightarrow{\rho\to 0}\ \infty.
   \tag{7.4}
   $$
*Consequently, no decay bound $\eta_{\mathrm{conc}}^*(\Lambda) \to 0$ can follow from Carbon Theorem 8.1(3) applied to a single Vitali ball $B_*$ in isolation; any proof must use the collective area $\sum_{j=1}^P |B_{\rho_j}(u_j)| \ge \frac{\alpha}{10}$ of the disjoint Vitali family.*

*Proof.* Fix $\rho \in (0, 1/16]$. Pick $\eta \in C^\infty([0, 1]; [0, \infty))$ supported in $(0, 1/2)$ with $\int_0^{1/2}\eta(t)\,dt = 1$, and set $\eta_1(t) := \eta(t)\mathbf 1_{[0,1/2]}(t)$ and $\eta_2(t) := \eta(t - 1/2)\mathbf 1_{[1/2,1]}(t)$. Choose smooth $1$-periodic functions $f, g \in C^\infty(\mathbb T)$ as follows:
- $f \in [0, 4\rho]$ satisfies $f \equiv 0$ on $[-1/4, -\rho^2]$, $f$ increases smoothly from $0$ to $4\rho$ on $[-\rho^2, \rho^2]$, $f \equiv 4\rho$ on $[\rho^2, 1/4]$, and $f$ decreases smoothly back to $0$ on $[1/4, 3/4]$; thus $\int_{\mathbb T}|f'| = 8\rho$.
- $g \in [0, 1/4]$ satisfies $g \equiv 0$ on $[-1/4, \frac32\rho]$, $g$ increases smoothly from $0$ to $\frac14$ on $[\frac32\rho, \frac52\rho]$ with $0 \le g' \le \frac{1}{2\rho}$ (possible since the average slope on $[\frac32\rho, \frac52\rho]$ is $\frac{1}{4\rho}$), $g \equiv \frac14$ on $[\frac52\rho, \frac12]$, and $g$ decreases smoothly back to $0$ on $[\frac12, \frac34]$; thus $\int_{\mathbb T}|g'| = \frac12$.

Define $b(t, x) := \eta_1(t)\,(f(x_2), 0) + \eta_2(t)\,(0, g(x_1))$. Then $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$, $\operatorname{div}_x b \equiv 0$, and $\operatorname{cost}(b) = \int_{\mathbb T}|f'| + \int_{\mathbb T}|g'| = 8\rho + \frac12 \le 1$. Because $b$ is a pure horizontal shear on $[0, 1/2]$ and a pure vertical shear on $[1/2, 1]$, its exact lifted flow is $\widehat X_t(u) = (u_1 + \Theta_1(t)f(u_2),\, u_2)$ on $[0, 1/2]$ and $\widehat X_t(u) = (u_1 + f(u_2),\, u_2 + \Theta_2(t)g(u_1 + f(u_2)))$ on $[1/2, 1]$ (where $\Theta_i(t) := \int_0^t \eta_i(s)\,ds$), so $\widehat X_1(u) = (u_1 + f(u_2),\, u_2 + g(u_1 + f(u_2)))$ and $g_{\mathrm{Lag}}(u) = |f'(u_2)| + |g'(u_1 + f(u_2))|$.

Put $A_+ := \{u\in B_* : u_2 \ge \rho^2\}$, $A_- := \{u\in B_* : u_2 \le -\rho^2\}$, and $S := \{u\in B_* : |u_2| < \rho^2\}$. Since $|S| \le 2\rho\cdot(2\rho^2) = 4\rho^3 \le \frac{1}{4\pi}|B_*| < 0.08|B_*|$, we have $|A_+| = |A_-| = \frac12(|B_*| - |S|) > 0.46|B_*| > \frac{1}{32}|B_*|$.
- For $u \in A_+$: $u_2 \in [\rho^2, \rho] \subset [\rho^2, 1/4]$, so $f(u_2) = 4\rho$, $u_1 + f(u_2) \in [3\rho, 5\rho] \subset [\frac52\rho, \frac12]$ (as $5\rho \le \frac{5}{16} < \frac12$), hence $g(u_1 + f(u_2)) = \frac14$, $g'(u_1 + f(u_2)) = 0$, and $\widehat X_{1,2}(u) = u_2 + \frac14 \ge \frac14 + \rho^2$.
- For $u \in A_-$: $u_2 \in [-\rho, -\rho^2] \subset [-1/4, -\rho^2]$, so $f(u_2) = 0$, $u_1 + f(u_2) = u_1 \in [-\rho, \rho] \subset [-1/4, \frac32\rho]$, hence $g(u_1 + f(u_2)) = 0$, $g'(u_1 + f(u_2)) = 0$, and $\widehat X_{1,2}(u) = u_2 \le -\rho^2$.

This gives $\inf_{A_+}\widehat X_{1,2} - \sup_{A_-}\widehat X_{1,2} \ge \frac14 + 2\rho^2 > \frac14$, proving (7.4). Moreover, $f'(u_2) = 0$ on $A_+\cup A_-$ and $g'(u_1 + f(u_2)) = 0$ on $A_+\cup A_-$, so
$$
\int_{B_*} g_{\mathrm{Lag}}(u)\,du
\ \le\ 2\rho \int_{-\rho^2}^{\rho^2} f'(u_2)\,du_2 + |S|\cdot\frac{1}{2\rho}
\ \le\ 8\rho^2 + 4\rho^3\cdot\frac{1}{2\rho}
\ =\ 10\rho^2,
$$
and dividing by $|B_*| = \pi\rho^2$ yields $\fint_{B_*} g_{\mathrm{Lag}}(u)\,du \le \frac{10}{\pi} < 3.2$. $\square$

*(Remark: In this two-shear example, the global oscillation superlevel set still satisfies $|E_\Lambda^{\mathrm{conc}}(b)| = O(1/\Lambda)$, because only balls within $O(\rho)$ of the vertical shear layer $x_1 \in [\frac32\rho, \frac52\rho]$ experience the $\frac14$ jump. Similarly, a smooth moving dipole of radius $0.4\rho$ translating at speed $\frac12$ separates two sub-balls of $B_\rho$ to distance $\frac12$ with global cost $O(\rho) \to 0$, though its thin wake makes $\fint_{B_\rho} g_{\mathrm{Lag}}$ grow mildly if $b$ is $C^\infty$ flat on the core boundary.)*

---

### 7.4 Numerical Tests of Candidate (a) on Adversaries, Cylinders, and Sweeping [NUMERICAL]

We tested the concentration-radius oscillation $\mathcal M_{\mathrm{conc}}(D)$ and Proposition 7.1 in `scripts/test_lagrangian_untangling.c` (`clang -O2 -Wall -Wextra -lm`):
1. **Adversary 1 ($M$ alternating smooth $V/H$ step shears of shift $\frac{1}{2M}$ at $M$ lines, total cost $2$):** Across $M \in \{4, 16, 64, 256\}$ (transition width $\delta = 0.05/M$, $64\times 64$ grid of centers), $|E_\Lambda^{\mathrm{conc}}|$ dropped to $0.0000$ for $\Lambda \ge 8$ at $M = 16, 64, 256$ (and $\le 0.0032$ at $\Lambda = 16$, $0.0000$ for $\Lambda \ge 32$ at $M = 4$), with $\Lambda |E_\Lambda^{\mathrm{conc}}| \le 3.16$ across all $M$ — completely immune to high-frequency temporal $V/H$ switching.
2. **Adversary 2 (steady background shear plus $M\times M$ spatial $V/H$ checkerboard, cost $\le 9.12$):** Across $M \in \{4, 8, 16, 32\}$, $\max \mathcal M_{\mathrm{conc}}(D) \in [5.85, 6.16]$ and $|E_{10}^{\mathrm{conc}}| = 0.0000$ uniformly in $M$ — completely immune to multiscale spatial $V/H$ switching.
3. **Rigid approximate-flow cylinder bound (7.3a):** On Adversary 2 ($M = 4$) across $\rho \in \{0.1, 0.05, 0.025\}$ ($200$ centers each), the script measures the radius-averaged escape $\frac{1}{|B_\rho|}\fint_\rho^{2\rho} |B_r(\hat u_0)\setminus\widehat X_1^{-1}(B_r(Y_1^{(2\rho)}(\hat u_0)))|\,dr$ (which dominates the left-hand side of (7.3a) pointwise since every point of $B_\rho(\hat u_0)$ ending outside $B_{2\rho}(Y_1^{(2\rho)}(\hat u_0))$ contributes $1$ to it, explaining why the printed `avg_esc` values exceed $1$); its pointwise ratio to $32\int_0^1 \fint_{B_{2\rho}(Y_t)} |D_x b|_F$ stayed $\le 0.0174 \le 1.0$, confirming (7.3a) a fortiori.
4. **Unit-cost slice of `sweeping-parallel-bands` ($B \in \{4, 5\}$):** At $\rho = B^{-B}$, $\Lambda \approx B^{B-1}/4$, the active area $\alpha = 1/B$ tracks $\frac{\log\log\Lambda}{\log\Lambda}$ with ratio $0.680$ ($B=4$) and $0.624$ ($B=5$).
5. **Moving dipole ($C^2$ quintic collar, $r_0 = 0.4\rho$, $v = 0.5$):** Across $\rho \in \{0.04, 0.02, 0.01\}$, global cost scaled strictly as $3.986\,\rho \to 0$ with separation $> 0.506$ ($\Lambda = 39.5, 77.0, 152.0$) on $|A_\pm|/|B_\rho| = 0.0411 > 1/32$.

---

### 7.5 Single-Shift Mixing Reduction (Eliminating $\sup_\rho$ and Vitali Coverings) [PROVED]

To remove both the uncountable supremum over radii $\rho \in (0, 1/8]$ and the Vitali covering from Carbon's concentration-radius tail $\eta_{\mathrm{conc}}^*(\Lambda)$, we define the **single-shift unit-cost tail** for $R \ge 1$:
$$
\omega_*(R) \ :=\ \sup\left\{\Big|\Big\{u \in \mathbb T^2 : \frac{\big|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)\big|}{|h|} > R\Big\}\Big| : b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2),\ \operatorname{div}_x b \equiv 0,\ \operatorname{cost}(b) \le 1,\ 0 < |h| \le \tfrac18\right\}.
\tag{7.5}
$$
Because $\widehat X_1(\hat u + n) = \widehat X_1(\hat u) + n$ for all $n \in \mathbb Z^2$, $\hat u \mapsto \widehat X_1(\hat u + h) - \widehat X_1(\hat u)$ is $\mathbb Z^2$-periodic and smooth. Note that $\omega_*(R)$ tests a *single* deterministic shift vector $h$ per flow — strictly simpler than $\eta_{\mathrm{conc}}^*(\Lambda)$ — yet disk-overlap averaging over $h \in B_{2 r_{m-1}}(0)$ suffices to propagate small separation through $N = \lceil\operatorname{cost}(b)\rceil$ unit-cost slabs:

**Theorem 7.3 (Single-shift reduction for general mixing lower bounds — 2026-11-26 18:22 EST) [PROVED].** *Let $A_1 \subset \mathbb T^2$ be $[0, 1/2)\times\mathbb T$ (or $\mathbb T\times[0, 1/2)$), let $\varepsilon \in (0, 1/64)$, and let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be divergence-free with $\operatorname{cost}(b) = M > 0$ such that $X_1(A_1)$ is $\frac14$-mixed at scale $\varepsilon$. Put $N := \lceil M \rceil \ge 1$. Then for every $R \ge 1$ satisfying $\omega_*(R) \le \frac{1}{200 N}$, one must have*
$$
(4 R)^N\,\varepsilon \ >\ \frac{1}{32}, \qquad \text{equivalently} \qquad N\log(4 R) \ >\ \log\frac{1}{32\varepsilon}.
\tag{7.6}
$$
*In particular, writing $L := \log(1/\varepsilon)$ and letting $c > 0$ depend only on $(C, \gamma, R_0)$ (for all sufficiently small $\varepsilon > 0$):*
1. *if $\omega_*(R) \le C(\log\log\log R)^{-\gamma}$ for $R \ge R_0$, then $M(\varepsilon) \ge c\,(\log\log L)^\gamma$ (unconditionally beating Theorem 2.5's $(\log^*(1/\varepsilon))^{1/48}$);*
2. *if $\omega_*(R) \le C(\log\log R)^{-\gamma}$ for $R \ge R_0$, then $M(\varepsilon) \ge c\,(\log L)^\gamma$;*
3. *if $\omega_*(R) \le C(\log R)^{-\gamma}$ ($\gamma > 0$) for $R \ge R_0$, then $M(\varepsilon) \ge c\,L^{\gamma/(1 + \gamma)}$;*
4. *if $\omega_*(R) \le C\frac{\log\log R}{\log R}$ for $R \ge R_0$, then $M(\varepsilon) \ge c\sqrt{L/\log L}$.*

*Proof.* Consider the time-reversed flow $\widetilde X_t := X_{1 - t}\circ X_1^{-1}$ generated by the smooth divergence-free field $\tilde b(t, x) := -b(1 - t, x)$, which has $\operatorname{cost}(\tilde b) = M \le N$, $\widetilde X_0 = \mathrm{Id}$, and $\widetilde X_1 = X_1^{-1}$. Because $t \mapsto \int_0^t \|D_x\tilde b(s)\|_{L^1}\,ds$ is continuous and nondecreasing from $0$ to $M \le N$, choose $0 = t_0 \le t_1 \le \dots \le t_N = 1$ with $\int_{t_{m-1}}^{t_m} \|D_x\tilde b(s)\|_{L^1}\,ds = M/N \le 1$ for every $m \in \{1, \dots, N\}$. Put $F_m := \widetilde X_{t_m}\circ \widetilde X_{t_{m-1}}^{-1}$ (with lift $\widehat F_m : \mathbb R^2 \to \mathbb R^2$): if $t_m > t_{m-1}$, $F_m$ is the time-one map of the smooth divergence-free field $(t_m - t_{m-1})\tilde b(t_{m-1} + (t_m - t_{m-1})s, x)$ of cost $M/N \le 1$; if $t_m = t_{m-1}$, $F_m = \mathrm{Id}$ has cost $0 \le 1$.

Suppose for contradiction that $(4 R)^N\varepsilon \le \frac{1}{32}$ for some $R \ge 1$ with $\omega_*(R) \le \frac{1}{200 N}$. Define the deterministic radii $r_m := 2(4 R)^m\varepsilon$ ($m = 0, 1, \dots, N$). Then $r_0 = 2\varepsilon$, $r_N = 2(4 R)^N\varepsilon \le \frac{1}{16}$, and for every $m \in \{1, \dots, N\}$,
$$
2 r_{m-1} \ =\ \frac{2 r_m}{4 R} \ \le\ \frac{r_N}{2} \ \le\ \frac{1}{32} \ <\ \frac{1}{8}.
$$
Hence every $h \in B_{2 r_{m-1}}(0)\setminus\{0\}$ satisfies $0 < |h| < \frac18$ and $|h| \le 2 r_{m-1}$, so $|\widehat F_m(\hat x + h) - \widehat F_m(\hat x)| > 2 R r_{m-1}$ implies $|\widehat F_m(\hat x + h) - \widehat F_m(\hat x)| > R|h|$. Averaging over $h \in B_{2 r_{m-1}}(0)$ and applying Fubini and (7.5) yields
$$
\int_{\mathbb T^2} \frac{\big|\{z \in B_{2 r_{m-1}}(\hat x) : |\widehat F_m(z) - \widehat F_m(\hat x)| > 2 R r_{m-1}\}\big|}{|B_{2 r_{m-1}}|}\,dx
\ \le\ \omega_*(R) \ \le\ \frac{1}{200 N}.
$$
Let $E_m := \big\{x \in \mathbb T^2 : |\{z \in B_{2 r_{m-1}}(\hat x) : |\widehat F_m(z) - \widehat F_m(\hat x)| > 2 R r_{m-1}\}| > \frac18|B_{2 r_{m-1}}|\big\}$. By Markov's inequality, $|E_m| \le 8\omega_*(R) \le \frac{1}{25 N}$. Put $G := \mathbb T^2 \setminus \bigcup_{m=1}^N \widetilde X_{t_{m-1}}^{-1}(E_m)$; since each $\widetilde X_{t_{m-1}}$ preserves area, $|G^c| \le \sum_{m=1}^N |E_m| \le 0.04$.

We prove by induction on $m \in \{0, \dots, N\}$ that for every $p, q \in G$ with $d(p, q) \le 2\varepsilon = r_0$, one has $d(\widetilde X_{t_m}(p), \widetilde X_{t_m}(q)) \le r_m$. The case $m = 0$ is immediate. For $m - 1 \to m$, let $x := \widetilde X_{t_{m-1}}(p) \notin E_m$ and $y := \widetilde X_{t_{m-1}}(q) \notin E_m$, so $d(x, y) \le r_{m-1}$. Pick lifts $\hat x, \hat y \in \mathbb R^2$ with $|\hat x - \hat y| = d(x, y) \le r_{m-1}$, and put $w := \frac12(\hat x + \hat y)$. Every $z \in B_{\frac32 r_{m-1}}(w)$ satisfies $|z - \hat x| < \frac32 r_{m-1} + \frac12 r_{m-1} = 2 r_{m-1}$ and $|z - \hat y| < 2 r_{m-1}$, so $U := B_{2 r_{m-1}}(\hat x) \cap B_{2 r_{m-1}}(\hat y)$ has area $|U| \ge \pi(\frac32 r_{m-1})^2 = \frac{9}{16}|B_{2 r_{m-1}}|$. Since $x, y \notin E_m$, the subset of $U$ failing either $|\widehat F_m(z) - \widehat F_m(\hat x)| \le 2 R r_{m-1}$ or $|\widehat F_m(z) - \widehat F_m(\hat y)| \le 2 R r_{m-1}$ has area at most $\frac18|B_{2 r_{m-1}}| + \frac18|B_{2 r_{m-1}}| = \frac14|B_{2 r_{m-1}}| < |U|$. Choosing $z \in U$ outside this exceptional set gives $d(\widetilde X_{t_m}(p), \widetilde X_{t_m}(q)) \le |\widehat F_m(\hat x) - \widehat F_m(\hat y)| \le 4 R r_{m-1} = r_m$, completing the induction.

At $m = N$, every $p, q \in G$ with $d(p, q) \le 2\varepsilon$ satisfies $d(X_1^{-1}(p), X_1^{-1}(q)) \le r_N \le \frac{1}{16}$. Set $A_1^{\mathrm{int}} := \{u \in A_1 : d(u, A_1^c) > \frac{1}{16}\}$ ($|A_1^{\mathrm{int}}| = \frac38 = 0.375$) and $S := X_1(A_1^{\mathrm{int}}) \cap G$, so $|S| \ge 0.375 - 0.04 = 0.335$. For every $p \in S$ and every $q \in \overline{B_\varepsilon(p)} \cap G$, we have $d(p, q) \le \varepsilon < 2\varepsilon$, whence $d(X_1^{-1}(p), X_1^{-1}(q)) \le \frac{1}{16}$ and therefore $X_1^{-1}(q) \in A_1$, i.e. $q \in X_1(A_1)$. Thus $\overline{B_\varepsilon(p)} \cap X_1(A_1^c) \subset \overline{B_\varepsilon(p)} \cap G^c$ for all $p \in S$. By Fubini (as $\varepsilon < 1/64 < 1/2$),
$$
\int_S \frac{|\overline{B_\varepsilon(p)} \cap G^c|}{|B_\varepsilon|}\,dp
\ \le\ \int_{\mathbb T^2} \frac{|\overline{B_\varepsilon(p)} \cap G^c|}{|B_\varepsilon|}\,dp
\ =\ |G^c| \ \le\ 0.04,
$$
so there exists $p_* \in S$ with $|\overline{B_\varepsilon(p_*)} \cap X_1(A_1^c)| / |B_\varepsilon| \le \frac{0.04}{0.335} < 0.12 < \frac14$, contradicting that $X_1(A_1)$ is $\frac14$-mixed at scale $\varepsilon$. This proves (7.6).

For Claims 1–4, note first that for any $\omega_*(R) \to 0$, choosing $R_1 \ge 1$ with $\omega_*(R_1) \le \frac{1}{200}$ ensures via (7.6) that $N \ge 2$ (hence $M > N - 1 \ge \frac12 N$) whenever $\varepsilon \le \frac{1}{128 R_1}$. Taking $R := \max(R_0, \exp(\exp(\exp((200 C N)^{1/\gamma}))))$, $\max(R_0, \exp(\exp((200 C N)^{1/\gamma})))$, $\max(R_0, \exp((200 C N)^{1/\gamma}))$, and $\max(R_0, \exp(2 A\log A))$ with $A := \max(400 C N, e^2)$ (using $2\log A < A$ for $A \ge e^2$, so $\frac{\log\log R}{\log R} = \frac{\log(2 A\log A)}{2 A\log A} \le \frac{1}{A} \le \frac{1}{400 C N}$) in Claims 1–4 respectively satisfies $\omega_*(R) \le \frac{1}{200 N}$, and substituting into (7.6) for $\varepsilon$ sufficiently small yields each lower bound. $\square$

---

### 7.6 Sharp $c^{3/2}$ $L^1$-Linearization, Coarse-Shift Tail Decay, and Comoving Blow-Up Identity [PROVED]

We next prove two structural tools for small-cost and unit-cost trajectory displacements: (i) an exact, sharp $O(c^{3/2})$ $L^1$-linearization of any smooth divergence-free flow of cost $c$ around its time-averaged Eulerian velocity $\bar b(u) = \int_0^1 b(t, u)\,dt$, which resolves the coarse-shift regime $|h| \ge \sqrt{c}$ (for flows of cost $c \le |h|^2$) at the optimal $O(c/R)$ rate; and (ii) an exact comoving blow-up identity removing macroscopic advection and $\|b\|_{L^\infty}$ from fine shifts.

**Theorem 7.4 (Sharp $c^{3/2}$ $L^1$-linearization, coarse-shift decay, and comoving blow-up — 2026-11-26 18:22 EST) [PROVED].** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$ and $\operatorname{cost}(b) = c > 0$, with lifted flow $\widehat X_t : \mathbb R^2 \to \mathbb R^2$, displacement $D(u) := \widehat X_1(\hat u) - \hat u$, and time-averaged velocity $\bar b(u) := \int_0^1 b(t, u)\,dt$.*
1. *(Universal $c^{3/2}$ $L^1$-linearization)* *If $\int_{\mathbb T^2} b(t, x)\,dx = 0$ for every $t \in [0, 1]$, then*
   $$
   \big\|D - \bar b\big\|_{L^1(\mathbb T^2)} \ \le\ 1012\,c^{3/2}.
   \tag{7.7}
   $$
2. *(Sharpness of the exponent $3/2$)* *There exists an absolute constant $C_2 > 0$ such that for every $c \in (0, 1/16]$, there is a steady smooth zero-mean divergence-free radial vortex $b \in C^\infty(\mathbb T^2; \mathbb R^2)$ with $\operatorname{cost}(b) = c$ and $\|D - \bar b\|_{L^1(\mathbb T^2)} = C_2\,c^{3/2}$.*
3. *(Coarse-shift single-shift tail decay — no zero-mean assumption)* *For every $h \in \mathbb R^2$ with $|h| \ge \sqrt{c}$ and every $R > 0$,*
   $$
   \Big|\Big\{u \in \mathbb T^2 : \frac{|D(\hat u + h) - D(\hat u)|}{|h|} > R\Big\}\Big| \ \le\ \frac{2025\,c}{R},
   \tag{7.8}
   $$
   *and hence for every $R \ge 2$, $|\{u \in \mathbb T^2 : |\widehat X_1(\hat u + h) - \widehat X_1(\hat u)| > R|h|\}| \le \frac{4050\,c}{R}$.*
4. *(Exact comoving blow-up identity)* *For any $s > 0$ and $\hat u_0 \in \mathbb R^2$, the comoving blown-up velocity field $\tilde b^{(\hat u_0)}(t, y) := s^{-1}\big(b(t, \widehat X_t(\hat u_0) + s y) - b(t, \widehat X_t(\hat u_0))\big)$ and flow $\widetilde X_t^{(\hat u_0)}(y) := s^{-1}\big(\widehat X_t(\hat u_0 + s y) - \widehat X_t(\hat u_0)\big)$ satisfy $\partial_t\widetilde X_t^{(\hat u_0)} = \tilde b^{(\hat u_0)}(t, \widetilde X_t^{(\hat u_0)})$, $\widetilde X_0^{(\hat u_0)}(y) = y$, $\widetilde X_t^{(\hat u_0)}(0) \equiv 0$, $\tilde b^{(\hat u_0)}(t, 0) \equiv 0$, $\operatorname{div}_y\tilde b^{(\hat u_0)} \equiv 0$, and for every $M > 0$:*
   $$
   \int_{\mathbb T^2}\!\left(\int_0^1\int_{B_M(0)} \big|D_y\tilde b^{(\hat u_0)}(t, y)\big|_F\,dy\,dt\right)\!du_0 = \pi M^2\,c,
   \qquad
   \int_{\mathbb T^2}\!\left(\int_0^1\int_{B_M(0)} \big|\tilde b^{(\hat u_0)}(t, y)\big|\,dy\,dt\right)\!du_0 \le \frac{2\pi}{3}\,M^3\,c.
   \tag{7.9}
   $$

*Proof.*
1. Put $a(t) := \|D_x b(t)\|_{L^1(\mathbb T^2)}$ ($\int_0^1 a(t)\,dt = c$) and $\Delta_t(u) := \widehat X_t(\hat u) - \hat u = \int_0^t b(s, X_s(u))\,ds$. By Lemma 2.4 ($\|b(s)\|_{L^2(\mathbb T^2)} \le \sqrt{2}\,a(s)$ for mean-zero $b(s)$), Minkowski's integral inequality, and area preservation of $X_s$,
   $$
   \|\Delta_t\|_{L^2(\mathbb T^2)} \ \le\ \int_0^t \|b(s, X_s(\cdot))\|_{L^2(\mathbb T^2)}\,ds \ =\ \int_0^t \|b(s)\|_{L^2(\mathbb T^2)}\,ds \ \le\ \sqrt{2}\,c.
   $$
   If $c > 1$, then $\|D - \bar b\|_{L^1} \le \|D\|_{L^1} + \|\bar b\|_{L^1} \le \|\Delta_1\|_{L^2} + \int_0^1\|b(s)\|_{L^2}\,ds \le 2\sqrt{2}\,c < 3 c^{3/2} < 1012\,c^{3/2}$. Assume now $c \in (0, 1]$ and set $\sigma := \sqrt{c} \in (0, 1]$. For each fixed $t \in [0, 1]$, put $v(x) := b(t, x)$ and $v_\sigma := v *_{\mathbb T^2} p_{\sigma^2}$, where $p_{\sigma^2}(z) = \sum_{n\in\mathbb Z^2} G_{\sigma^2}(z - n)$ and $G_{\sigma^2}(y) = (4\pi\sigma^2)^{-1} e^{-|y|^2/(4\sigma^2)}$. Then:
   - *High-frequency error:* Writing $v(x) - v_\sigma(x) = \int_{\mathbb R^2}\int_0^1 D_x v(x - \theta y)\,y\,G_{\sigma^2}(y)\,d\theta\,dy$ and integrating over $x \in \mathbb T^2$ gives $\|v - v_\sigma\|_{L^1(\mathbb T^2)} \le a(t)\int_{\mathbb R^2}|y|G_{\sigma^2}(y)\,dy = \sqrt{\pi}\,\sigma\,a(t)$ (since $\int_0^\infty \frac{r^2}{2\sigma^2}e^{-r^2/(4\sigma^2)}\,dr = 4\sigma\int_0^\infty u^2 e^{-u^2}\,du = \sqrt{\pi}\,\sigma$). By area preservation of $X_t$, $\|(v - v_\sigma)\circ X_t - (v - v_\sigma)\|_{L^1} \le 2\sqrt{\pi}\,\sigma\,a(t) < 4\sigma\,a(t)$.
   - *Smoothed $L^2$-gradient:* Since $D_x v_\sigma = (D_x v) *_{\mathbb T^2} p_{\sigma^2}$ and $\widehat{p_{\sigma^2}}(k) = e^{-4\pi^2\sigma^2|k|^2}$, Young's inequality and Parseval give $\|D_x v_\sigma\|_{L^2(\mathbb T^2)} \le \|p_{\sigma^2}\|_{L^2(\mathbb T^2)}\,a(t)$ with $\|p_{\sigma^2}\|_{L^2(\mathbb T^2)} = \sum_{n\in\mathbb Z} e^{-8\pi^2\sigma^2 n^2} \le 1 + 2\int_0^\infty e^{-8\pi^2\sigma^2 x^2}\,dx = 1 + (8\pi)^{-1/2}\sigma^{-1} \le 1.2\,\sigma^{-1}$ (for $\sigma \in (0, 1]$).
   - *Pointwise Hajłasz–Morrey bound and periodic $L^2$ maximal estimate:* For any $f \in C(\mathbb T^2)$, define the $\mathbb Z^2$-periodic truncated maximal function $M_{\mathrm{per}} f(x) := \sup_{0 < R \le 2}\fint_{B_R(x)} |f(\zeta)|\,d\zeta$. For $x \in [0, 1]^2$ and $R \in (0, 2]$, $B_R(x) \subset [-2, 3]^2$, so $M_{\mathrm{per}} f(x) \le M_{\mathbb R^2} g(x)$ where $g := |f|\mathbf 1_{[-2, 3]^2}$ satisfies $\|g\|_{L^2(\mathbb R^2)} = 5\|f\|_{L^2(\mathbb T^2)}$. Splitting $g = g\mathbf 1_{g \le \lambda/2} + g\mathbf 1_{g > \lambda/2}$, the finite Vitali covering lemma on $\mathbb R^2$ (every $3$-dilation multiplies area by $9$) gives $|\{M_{\mathbb R^2} g > \lambda\}| \le |\{M_{\mathbb R^2}(g\mathbf 1_{g > \lambda/2}) > \lambda/2\}| \le \frac{18}{\lambda}\int_{\{g > \lambda/2\}} g$, whence
     $$
     \|M_{\mathrm{per}} f\|_{L^2(\mathbb T^2)}^2 \ \le\ \|M_{\mathbb R^2} g\|_{L^2(\mathbb R^2)}^2
     \ =\ \int_0^\infty 2\lambda\,|\{M_{\mathbb R^2} g > \lambda\}|\,d\lambda
     \ \le\ 36\int_{\mathbb R^2} g(z)\cdot 2 g(z)\,dz \ =\ 72\,\|g\|_{L^2(\mathbb R^2)}^2,
     $$
     so $\|M_{\mathrm{per}} f\|_{L^2(\mathbb T^2)} \le 30\sqrt{2}\,\|f\|_{L^2(\mathbb T^2)}$. Now take any $u \in \mathbb T^2$ with $r := d(X_t(u), u) \in (0, 1/\sqrt{2}]$, pick lifts $\hat x, \hat y \in \mathbb R^2$ of $X_t(u), u$ with $|\hat x - \hat y| = r$, and set $m := \frac12(\hat x + \hat y)$. For $w := v_\sigma$, $|w(\hat x) - w(\hat y)| \le \fint_{B_r(m)} |w(z) - w(\hat x)|\,dz + \fint_{B_r(m)} |w(z) - w(\hat y)|\,dz$. Since $B_r(m) \subset B_{3r/2}(\hat x)$, writing $w(z) - w(\hat x) = \int_0^1 D w(\hat x + \theta(z - \hat x))(z - \hat x)\,d\theta$ and substituting $\zeta = \hat x + \theta(z - \hat x)$ ($dz = \theta^{-2}\,d\zeta$, $|z - \hat x| = \theta^{-1}|\zeta - \hat x|$) yields
     $$
     \fint_{B_r(m)} |w(z) - w(\hat x)|\,dz
     \ \le\ \frac{1}{\pi r^2}\int_{B_{3 r/2}(\hat x)} |D w(\zeta)|_F\,|\zeta - \hat x|\left(\int_{2|\zeta-\hat x|/(3r)}^1 \theta^{-3}\,d\theta\right) d\zeta
     \ \le\ \frac{9}{8\pi}\int_{B_{3 r/2}(\hat x)} \frac{|D w(\zeta)|_F}{|\zeta - \hat x|}\,d\zeta.
     $$
     Splitting into dyadic annuli $R_{k+1} < |\zeta - \hat x| \le R_k$ with $R_k := 2^{-k}\frac{3 r}{2} \le \frac{3}{2\sqrt{2}} < 2$ gives $\int_{B_{3r/2}(\hat x)} \frac{|D w(\zeta)|_F}{|\zeta-\hat x|}\,d\zeta \le \sum_{k=0}^\infty 2\pi R_k\,M_{\mathrm{per}}(|D w|_F)(X_t(u)) = 6\pi r\,M_{\mathrm{per}}(|D w|_F)(X_t(u))$, so $\fint_{B_r(m)} |w(z) - w(\hat x)|\,dz \le \frac{27}{4} r\,M_{\mathrm{per}}(|D w|_F)(X_t(u)) < 7 r\,M_{\mathrm{per}}(|D w|_F)(X_t(u))$, and symmetrically for $\hat y$. Since $r = d(X_t(u), u) \le |\Delta_t(u)|$, Cauchy–Schwarz and area preservation of $X_t$ yield
     $$
     \|v_\sigma\circ X_t - v_\sigma\|_{L^1(\mathbb T^2)}
     \ \le\ 7\,\|\Delta_t\|_{L^2}\cdot 2\,\|M_{\mathrm{per}}(|D_x v_\sigma|_F)\|_{L^2}
     \ \le\ 14\cdot(\sqrt{2}\,c)\cdot(30\sqrt{2})\cdot\frac{1.2}{\sigma}\,a(t)
     \ =\ \frac{1008}{\sigma}\,c\,a(t).
     $$
   Combining the two bounds with $\sigma = \sqrt{c}$ gives $\|b(t, X_t(\cdot)) - b(t, \cdot)\|_{L^1} \le 1012\sqrt{c}\,a(t)$. Integrating over $t \in [0, 1]$ via $D(u) - \bar b(u) = \int_0^1 (b(t, X_t(u)) - b(t, u))\,dt$ proves (7.7).
2. Fix the $C^\infty$ radial bump $\phi(s) := \exp(-1/(1 - s^2))\mathbf 1_{[0, 1)}(s)$ and put $B_0(y) := \nabla_y^\perp\phi(|y|) = \frac{\phi'(|y|)}{|y|}(-y_2, y_1) \in C_c^\infty(B_1(0); \mathbb R^2)$. Then $\operatorname{div}_y B_0 \equiv 0$, $\int_{B_1(0)} B_0 = 0$, and $C_1 := \int_{B_1(0)} |D_y B_0(y)|_F\,dy \in (0, \infty)$. Put $\lambda := C_1^{-1}$. The time-one flow $\Phi_1$ of $\lambda B_0$ rotates each circle $|y| = s \in (0, 1)$ by angle $\theta(s) := \lambda\phi'(s)/s < 0$, so $|\Phi_1(y) - y - \lambda B_0(y)| = s\sqrt{(1 - \cos\theta(s))^2 + (\theta(s) - \sin\theta(s))^2} > 0$ on $B_1(0)\setminus\{0\}$, giving $C_2 := \int_{B_1(0)} |\Phi_1(y) - y - \lambda B_0(y)|\,dy > 0$. For any $c \in (0, 1/16]$, set $r := \sqrt{c} \in (0, 1/4]$ and define the steady $\mathbb Z^2$-periodic field $b(x) := \lambda r\,B_0(x/r)$ on $[-1/2, 1/2)^2$ (supported in $B_r(0) \subset (-1/4, 1/4)^2$). Then $\operatorname{cost}(b) = \lambda r^2 C_1 = c$, $\widehat X_1(r y) = r\Phi_1(y)$ on $B_1(0)$ ($\widehat X_1(x) = x$ outside $B_r(0)$), $\bar b = b$, and $\|D - \bar b\|_{L^1(\mathbb T^2)} = r^3 C_2 = C_2\,c^{3/2}$.
3. Putting $m(t) := \int_{\mathbb T^2} b(t, z)\,dz$ and $V(t) := \int_0^t m(s)\,ds$, pass to the moving translating frame $\tilde b(t, x) := b(t, x + V(t)) - m(t)$, which is smooth, divergence-free, zero-mean, and has the same cost $c$, while its lifted flow $\widetilde X_t(\hat u) = \widehat X_t(\hat u) - V(t)$ changes $D$ only by the constant $-V(1)$ and leaves $D(\hat u + h) - D(\hat u)$ identically unchanged. Thus we may assume $\int_{\mathbb T^2} b(t, \cdot) = 0$. Since $\|D_u\bar b\|_{L^1(\mathbb T^2)} \le \int_0^1 \|D_x b(t)\|_{L^1}\,dt = c$, for every $h \in \mathbb R^2$ with $|h| \ge \sqrt{c}$, (7.7) yields
   $$
   \int_{\mathbb T^2} |D(\hat u + h) - D(\hat u)|\,du
   \ \le\ \int_{\mathbb T^2} |\bar b(\hat u + h) - \bar b(\hat u)|\,du + 2\|D - \bar b\|_{L^1(\mathbb T^2)}
   \ \le\ c|h| + 2024\,c^{3/2}
   \ \le\ 2025\,c|h|.
   $$
   Markov's inequality at threshold $R|h|$ gives (7.8); for $R \ge 2$, $|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)| > R|h|$ implies $|D(\hat u + h) - D(\hat u)| > (R - 1)|h| \ge \frac12 R|h|$, yielding $\frac{4050\,c}{R}$.
4. Differentiating $\widetilde X_t^{(\hat u_0)}(y) = s^{-1}(\widehat X_t(\hat u_0 + s y) - \widehat X_t(\hat u_0))$ in $t$ immediately gives $\partial_t\widetilde X_t^{(\hat u_0)} = \tilde b^{(\hat u_0)}(t, \widetilde X_t^{(\hat u_0)})$ with $\widetilde X_0^{(\hat u_0)}(y) = y$, $\widetilde X_t^{(\hat u_0)}(0) \equiv 0$, $\tilde b^{(\hat u_0)}(t, 0) \equiv 0$, and $\operatorname{div}_y\tilde b^{(\hat u_0)} \equiv 0$. Since $D_y\tilde b^{(\hat u_0)}(t, y) = D_x b(t, \widehat X_t(\hat u_0) + s y)$ and $u_0 \mapsto X_t(u_0) + s y \bmod\mathbb Z^2$ preserves Lebesgue measure on $\mathbb T^2$ for every $(t, y)$, Fubini gives the first identity in (7.9). Similarly, writing $|b(t, z + s y) - b(t, z)| \le s|y|\int_0^1 |D_x b(t, z + \theta s y)|_F\,d\theta$ and integrating over $u_0 \in \mathbb T^2$ (using area preservation of $X_t$) bounds the velocity integral by $\int_0^1\int_{B_M(0)} |y|\,\|D_x b(t)\|_{L^1}\,dy\,dt = \frac{2\pi}{3} M^3 c$, proving (7.9). $\square$

---

### 7.7 Exact Relation Between Single-Shift Tail $\omega_*$, Carbon's $\eta_{\mathrm{conc}}^*$, and Carbon §9.4's Fixed-Flow Integral $\mathcal J_{\mathrm{conc}}$ [PROVED]

To connect our trajectory-based single-shift route (Theorem 7.3) rigorously to Carbon's surviving concentration-radius targets (`refs/carbon-notes.md` Theorem 8.1, Theorem 9.2, and §9.4), let $\omega_*^{(1/16)}(R)$ be defined as in (7.5) with $0 < |h| \le \frac{1}{16}$ (note that Theorem 7.3 uses only $0 < |h| \le \frac{1}{32} < \frac{1}{16}$, so (7.6) and Claims 1–4 hold verbatim for $\omega_*^{(1/16)}$). For any smooth divergence-free $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with lifted displacement $D(\hat u) = \widehat X_1(\hat u) - \hat u$ and any $L > 0$, define Carbon §9.4's fixed-flow concentration integral and the corresponding single-shift log-integral:
$$
\mathcal J_{\mathrm{conc}}(b, L) \ :=\ \int_{\mathbb T^2} \min\Big(L,\ \log\big(1 + 12\max(1,\, \mathcal M_{\mathrm{conc}}(D)(u))\big)\Big)\,du,
\qquad
\mathcal I_{\mathrm{shift}}(b, L) \ :=\ \sup_{0 < |h| \le 1/16} \int_{\mathbb T^2} \min\!\left(L,\ \log^+\frac{|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)|}{|h|}\right) du.
$$

**Proposition 7.5 (Hierarchy, sharp $\Omega(\frac{\log\log R}{\log R})$ lower bound on $\omega_*^{(1/16)}$, and bounded-gradient control — 2026-11-26 18:35 EST) [PROVED].**
1. *(Exact dominance by Carbon's concentration-radius quantities)* *For every smooth divergence-free $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$, every $\Lambda \ge 1$, every $h \in \mathbb R^2$ with $0 < |h| \le \frac{1}{16}$, and every $L > 0$,*
   $$
   \Big|\Big\{u \in \mathbb T^2 : \frac{|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)|}{|h|} > 1 + 12\Lambda\Big\}\Big|
   \ \le\ 2\,\big|E_\Lambda^{\mathrm{conc}}(b)\big|,
   \qquad \text{whence}\qquad
   \omega_*^{(1/16)}(1 + 12\Lambda) \ \le\ 2\,\eta_{\mathrm{conc}}^*(\Lambda),
   \tag{7.10a}
   $$
   *and*
   $$
   \mathcal I_{\mathrm{shift}}(b, L) \ \le\ 2\,\mathcal J_{\mathrm{conc}}(b, L).
   \tag{7.10b}
   $$
2. *(Sharp matching $\Omega(\frac{\log\log R}{\log R})$ lower bound for $\omega_*^{(1/16)}(R)$ — resolving `referee.md` Entry 12 item 65)* *There exist absolute constants $c_1 > 0$ and $R_0 = e^e$ such that*
   $$
   \omega_*^{(1/16)}(R) \ \ge\ c_1\,\frac{\log\log R}{\log R} \qquad \forall\, R \ge e^e.
   \tag{7.11}
   $$
   *Consequently, Theorem 7.3's $\sqrt{L/\log L}$ ceiling for $\omega_*^{(1/16)}$ is sharp (mirroring Carbon Theorem 9.2's $L/(\log L)^2$ ceiling for $\eta_{\mathrm{conc}}^*$), while proving the fixed-flow inequality $\mathcal J_{\mathrm{conc}}(b, L) \le C(1 + \log L)$ of `refs/carbon-notes.md` §9.4 avoids the supremum floor and yields $M(\varepsilon) \ge c L/\log L$.*
3. *(Uniform $O(1)$ stability of $\mathcal J_{\mathrm{conc}}(b, L)$ on bounded-gradient flows, including Adversary 2)* *If $\|D_x b\|_{L^\infty([0, 1]\times\mathbb T^2)} \le K_0$, then $\mathcal M_{\mathrm{conc}}(D)(u) \le 1 + e^{K_0}$ everywhere on $\mathbb T^2$ and $\mathcal J_{\mathrm{conc}}(b, L) \le 4 + K_0$ for all $L > 0$.*

*Proof.*
1. Put $\tilde m(w) := \max(1, \mathcal M_{\mathrm{conc}}(D)(w)) \in [1, \infty)$ (finite because $D$ is smooth and periodic, so $\mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat w)}) \le \|D_u D\|_{L^\infty}\rho$). Fix $u \in \mathbb T^2$, $h \in \mathbb R^2$ with $r := |h| \in (0, 1/16]$, $\hat v := \hat u + h$, and $\lambda := \max(\tilde m(u), \tilde m(u + h)) \ge 1$. For every integer $m \ge 0$, $B_m := \overline{B_{2^{-m} r}(\hat u)}$ has radius $\le \frac{1}{16} < \frac18$; by compactness of near-optimal centers and continuity from above of measure, there exists $c_m \in \mathbb R^2$ with $|G_m| \ge \frac78|B_m|$ for $G_m := \{\zeta\in B_m : |D(\zeta) - c_m| \le \lambda 2^{-m} r\}$. Since $B_{m+1}\subset B_m$ with $|B_m| = 4|B_{m+1}|$, $|B_{m+1}\setminus G_m| \le \frac12|B_{m+1}|$ and $|B_{m+1}\setminus G_{m+1}| \le \frac18|B_{m+1}|$, so $G_m\cap G_{m+1} \ne \emptyset$ and $|c_{m+1} - c_m| \le \frac32\lambda 2^{-m} r$. By continuity of $D$ at $\hat u$, $c_m \to D(\hat u)$, giving $|D(\hat u) - c_0| \le \sum_{m=0}^\infty \frac32\lambda 2^{-m} r = 3\lambda r$, and symmetrically $|D(\hat v) - c'_0| \le 3\lambda r$ on $B'_0 := \overline{B_r(\hat v)}$. Comparing both $B_0$ and $B'_0$ inside $B_* := \overline{B_{2r}(\hat u)}$ ($2r \le \frac18$, $|B_*| = 4|B_0| = 4|B'_0|$) gives $|c_0 - c_*| \le 3\lambda r$ and $|c'_0 - c_*| \le 3\lambda r$. Hence $|D(\hat u + h) - D(\hat u)| \le 12\lambda r$ and
   $$
   \frac{|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)|}{|h|} \ \le\ 1 + 12\max\big(\tilde m(u),\, \tilde m(u + h)\big).
   $$
   If $u, u + h \notin E_\Lambda^{\mathrm{conc}}(b)$ ($\Lambda \ge 1$), then $\max(\tilde m(u), \tilde m(u + h)) \le \Lambda$, so the exceedance set lies in $E_\Lambda^{\mathrm{conc}}(b) \cup (E_\Lambda^{\mathrm{conc}}(b) - h)$, proving (7.10a). Taking $\min(L, \log^+(\cdot))$, applying $\min(L, \max(a, b)) \le \min(L, a) + \min(L, b)$ ($a, b \ge 0$), and integrating over $u \in \mathbb T^2$ by translation invariance yields (7.10b).
2. Let $B \ge 16$ be a multiple of $4$, set $h_B := B^{-B}$, $\tau := h_B/4$, and $I_* := [0, 1/B)\times\mathbb T$, and form the single-column sweeping-bands composition $W_*$ of `refs/sweeping-parallel-bands.tex` §3 (as in `refs/carbon-notes.md` Theorem 9.2): retain only the shears $S_t = T_{(t, 1)\times\mathbb T}(B\tau)$ with $t = (k + \frac12)\tau \in (0, \frac{2}{B})$, and for each width $\ell_j = B^{j-1} h_B$ ($1 \le j \le B$) and each column $I = [e - \ell_j, e)\times\mathbb T \subset I_*$ ($0 < e \le 1/B \le 1 - 2\ell_j$), retain $Q_I$ at label $t_1 = e + \frac{\ell_j}{4}$ and the two exchanges $E_I$ at labels $t_1$ and $t_2 = e + \frac{3\ell_j}{4} < \frac{2}{B}$. Because all shears with $t_1 < t < t_2$ are kept and all finer non-shear maps with labels in $(t_1, t_2)$ are supported in $[e, e + \ell_j]\times\mathbb T$ (disjoint from $R_I, P_I$), Steps 2–4 of Lemma 2 of `refs/sweeping-parallel-bands.tex` apply verbatim, giving $\mathbf 1_{A_1}(W_* z) = \mathbf 1_{A_{h_B}}(z)$ for a.e. $z \in I_*$ (where $A_d := \{(x, y)\in\mathbb T^2 : 0 \le y \bmod d < d/2\}$). Realizing $W_*$ smoothly via `refs/sweeping-parallel-bands.tex` §4 with time-one map $Y$ and $|E_{\mathrm{err}}| < \eta := \frac{h_B^2}{100 B}$ ($E_{\mathrm{err}} := \{Y \ne W_*\}$) costs at most $4$ for the $\frac{2}{B\tau}$ shears plus $\le \frac{C_1}{B}$ per width over $B$ widths, hence $\operatorname{cost}(g) \le C_* := 4 + C_1$ (independent of $B$). Set $M_* := \lceil C_* \rceil \ge 5$, and split $[0, 1]$ into $M_*$ subintervals of cost $\le 1$ each so $Y = \Phi_{M_*}\circ\dots\circ\Phi_1$.

   Fix any $R \ge 1$ with $512(4 R)^{M_*} < B^B$, and suppose for contradiction that $\omega_*^{(1/16)}(R) \le \frac{1}{512 M_* B}$. Put $\rho := 4 h_B$ and $r_m := 2(4 R)^m\rho = 8(4 R)^m h_B$ ($0 \le m \le M_*$). Then $r_0 = 2\rho$, $r_{M_*} < \frac{1}{64}$, and $2 r_{m-1} = \frac{2 r_m}{4 R} \le \frac{r_{M_*}}{2} < \frac{1}{128} < \frac{1}{16}$ for all $1 \le m \le M_*$. For each $m$, define $E_m := \{x\in\mathbb T^2 : |\{z\in B_{2 r_{m-1}}(\hat x) : |\widehat\Phi_m(z) - \widehat\Phi_m(\hat x)| > 2 R r_{m-1}\}| > \frac18|B_{2 r_{m-1}}|\}$. Averaging over $h \in B_{2 r_{m-1}}(0)$ via Fubini and Markov gives $|E_m| \le 8\,\omega_*^{(1/16)}(R) \le \frac{1}{64 M_* B}$, so $\mathcal E := \bigcup_{m=1}^{M_*} (\Phi_{m-1}\circ\dots\circ\Phi_1)^{-1}(E_m)$ satisfies $|\mathcal E| \le \frac{1}{64 B}$. By the disk-overlap induction of Theorem 7.3 ($|B_{2 r_{m-1}}(\hat x)\cap B_{2 r_{m-1}}(\hat y)| \ge \frac{9}{16}|B_{2 r_{m-1}}| > \frac14|B_{2 r_{m-1}}|$), every $\zeta_+, \zeta_- \in \mathbb T^2\setminus\mathcal E$ with $d(\zeta_+, \zeta_-) \le 2\rho = r_0$ satisfies $d(Y(\zeta_+), Y(\zeta_-)) \le r_{M_*} < \frac{1}{64}$.

   Set $S_{\mathrm{int}} := \mathbb T\times[\frac{1}{64}, \frac{31}{64}] \subset A_1$, $G_{\mathrm{blue}} := (A_{h_B}\cap I_*\setminus E_{\mathrm{err}})\cap Y^{-1}(S_{\mathrm{int}})$, $G_{\mathrm{white}} := A_{h_B}^c\cap I_*\setminus E_{\mathrm{err}}$, and $I_*^\circ := [\rho, \frac{1}{B} - \rho]\times\mathbb T$ ($|I_*^\circ| \ge \frac{3}{4 B}$). Area preservation gives $|(A_{h_B}\cap I_*)\setminus G_{\mathrm{blue}}| \le \frac{1}{32 B} + \eta$ and $|(A_{h_B}^c\cap I_*)\setminus G_{\mathrm{white}}| \le \eta$, so $\mathrm{Bad} := ((A_{h_B}\cap I_*)\setminus G_{\mathrm{blue}})\cup((A_{h_B}^c\cap I_*)\setminus G_{\mathrm{white}})\cup\mathcal E$ has $|\mathrm{Bad}| \le \frac{1}{32 B} + 2\eta + \frac{1}{64 B} < \frac{1}{16 B}$. By Fubini and Markov, $|\{u \in I_*^\circ : |B_\rho(u)\cap\mathrm{Bad}| \ge \frac{7}{16}|B_\rho|\}| \le \frac{16}{7}|\mathrm{Bad}| < \frac{1}{7 B} < |I_*^\circ|$; pick $u \in I_*^\circ$ with $|B_\rho(u)\cap\mathrm{Bad}| < \frac{7}{16}|B_\rho|$. Since $B_\rho(u) \subset I_*$, vertical-chord integration (`refs/sweeping-parallel-bands.tex` Corollary 2) gives $|B_\rho(u)\cap A_{h_B}|/|B_\rho| \ge \frac12 - \frac{h_B}{2\pi\rho} = \frac12 - \frac{1}{8\pi} > \frac{7}{16}$ and symmetrically $|B_\rho(u)\cap A_{h_B}^c|/|B_\rho| > \frac{7}{16}$. Hence both $B_\rho(u)\cap(G_{\mathrm{blue}}\setminus\mathcal E)$ and $B_\rho(u)\cap(G_{\mathrm{white}}\setminus\mathcal E)$ have positive measure; picking $\zeta_+, \zeta_-$ in these two sets yields $d(\zeta_+, \zeta_-) \le 2\rho$ and
   $$
   \frac{1}{64} \ \le\ d\big(Y(\zeta_+),\, Y(\zeta_-)\big) \ \le\ r_{M_*} \ <\ \frac{1}{64},
   $$
   a contradiction. Therefore $\omega_*^{(1/16)}(R) > \frac{1}{512 M_* B}$ whenever $512(4 R)^{M_*} < B^B$. Given any $R \ge e^e$, let $B \ge 16$ be the least multiple of $4$ with $B^B > 512(4 R)^{M_*}$. If $B = 16$, $\omega_*^{(1/16)}(R) > \frac{1}{8192 M_*} \ge \frac{1}{8192 M_*}\frac{\log\log R}{\log R}$. If $B \ge 20$, then $(B - 4)\log(B - 4) \le \log 512 + M_*\log(4 R) \le C_2 M_*\log R$ (with $C_2 := 4$ since $M_* \ge 5$ and $\log R \ge e$); using $B - 4 \ge \frac45 B$ and $\log(B - 4) \ge \frac{\log 16}{\log 20}\log B > \frac45\log B$ gives $B\log B \le 2 C_2 M_*\log R$. If $B \le \sqrt{2 C_2 M_*\log R}$ then $B \le 4 C_2 M_*\frac{\log R}{\log\log R}$ directly; if $B > \sqrt{2 C_2 M_*\log R}$ then $\log B > \frac12\log\log R$, again yielding $B \le 4 C_2 M_*\frac{\log R}{\log\log R}$. Thus (7.11) holds with $c_1 := \frac{1}{8192 M_*^2}$.
3. For any unit vector $v \in \mathbb S^1$, differentiating $Y(t) := D_u\widehat X_t(\hat u)$ gives $\frac{d}{dt}|Y(t) v| \le |D_x b(t, \widehat X_t(\hat u))|_{\mathrm{op}}|Y(t) v| \le K_0|Y(t) v|$, so $|D_u\widehat X_1|_{\mathrm{op}} \le e^{K_0}$ and $|D_u D|_{\mathrm{op}} \le 1 + e^{K_0}$ everywhere. Hence $|D(\zeta) - D(\hat u)| \le (1 + e^{K_0})\rho$ on $\overline{B_\rho(\hat u)}$ for every $\rho > 0$, giving $\mathcal M_{\mathrm{conc}}(D)(u) \le 1 + e^{K_0}$ and $\mathcal J_{\mathrm{conc}}(b, L) \le \log(13 + 12 e^{K_0}) \le \log(25 e^{K_0}) < 4 + K_0$. $\square$

---

### 7.8 Testing Carbon's Theorem 10.1 Favard/Coarea Dichotomy Against Fine-Shift Control of $\omega_*^{(1/16)}(R)$ [PROVED]

In `refs/carbon-notes.md` §10, Theorem 10.1 establishes a bulk-vs.-severing dichotomy inside every concentration-exceedance ball $B_* = \overline{B_\rho(\hat u_0)}$ ($\mathcal R_{\mathrm{conc}}(D; B_*) > \Lambda\rho$): either $g_{\mathrm{Lag}} \ge \log(\Lambda/8)$ on $\ge \frac{1}{64}|B_*|$ (giving $|E_\Lambda^{\mathrm{conc}}| \le \frac{640}{\log(\Lambda/8)}$ directly), or every level set $\{g_{\mathrm{Lag}} = \gamma\}\cap B_*$ ($\gamma \in (\log\frac{\Lambda}{8}, \log\frac{\Lambda}{7})$) has Favard $1$-content and $\mathcal H^1$-length $\ge \frac{\rho}{3500}$ and coarea band integral $\ge \frac{\rho}{27000}$. We test whether this dichotomy (or its single-shift and exact log-Jacobian counterparts) supplies the fine-shift control needed for $\omega_*^{(1/16)}(R)$. The answer is **no**: while the single-shift version holds with explicit constant $\frac12$ (Part 1; cf. Carbon's independent Theorem 11.2(1) in `refs/carbon-notes.md` §11.2), an explicit unit-cost $C^\infty$ periodic sawtooth shear satisfies all *conclusions* of Case 2 of both Theorem 10.1 and the strictly stronger exact log-Jacobian dichotomy across **100%** of all $\rho$-balls in $\mathbb T^2$, yet has $\mathcal R_{\mathrm{conc}} \le \rho/4$ and zero large-scale separation at scale $\rho$ (Part 2; the same obstruction found independently in Carbon's fine comb, Theorem 11.2(2) of `refs/carbon-notes.md` §11.2). Hence Case 2 cannot be ruled out from its level-set length or Favard/coarea conclusions alone.

**Proposition 7.6 (Single-shift Favard/coarea dichotomy and periodic-sawtooth obstruction to $g_{\mathrm{Lag}}$- and $\Lambda_{\mathrm{Jac}}$-level-set control — 2026-11-26 18:43 EST; cross-citations updated 19:55 EST) [PROVED].** *For $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with $\operatorname{div}_x b \equiv 0$, write $g_{\mathrm{Lag}}(\hat u) := \int_0^1 |D_x b(t, X_t u)|_F\,dt$ and $\Lambda_{\mathrm{Jac}}(\hat u) := \log\|D_u\widehat X_1(\hat u)\|_{\mathrm{op}} \in [0, g_{\mathrm{Lag}}(\hat u)]$.*
1. *(Exact single-shift dichotomy)* *Assume $\operatorname{cost}(b) \le 1$, fix $h \in \mathbb R^2$ with $0 < |h| = \rho \le \frac{1}{16}$ and $R \ge 4$, and put $E := \{u \in \mathbb T^2 : |\widehat X_1(\hat u + h) - \widehat X_1(\hat u)| > R\rho\}$ ($\alpha := |E|$) and $C_R^{\mathrm{Jac}} := \{\Lambda_{\mathrm{Jac}} \ge \log(R/2)\} \subset C_R := \{g_{\mathrm{Lag}} \ge \log(R/2)\}$. Then either $\alpha \le \frac{4}{\log(R/2)}$, or $|C_R^{\mathrm{Jac}}| \le |C_R| \le \frac{1}{\log(R/2)} < \frac{\alpha}{4}$ and for **every** $\gamma \in (\log\frac{R}{2}, \log R)$ both $L_\gamma^{\mathrm{Jac}} := \{\Lambda_{\mathrm{Jac}} = \gamma\}$ and $L_\gamma := \{g_{\mathrm{Lag}} = \gamma\}$ satisfy*
   $$
   \mathcal H^1(L_\gamma^{\mathrm{Jac}}) \ \ge\ \frac{\alpha}{2\rho}, \qquad \mathcal H^1(L_\gamma) \ \ge\ \frac{\alpha}{2\rho},
   \tag{7.12a}
   $$
   *and*
   $$
   \int_{\{\log(R/2) < \Lambda_{\mathrm{Jac}} < \log R\}} |\nabla_u\Lambda_{\mathrm{Jac}}|\,du \ \ge\ \frac{\alpha\log 2}{2\rho},
   \qquad
   \int_{\{\log(R/2) < g_{\mathrm{Lag}} < \log R\}} |\nabla_u g_{\mathrm{Lag}}|\,du \ \ge\ \frac{\alpha\log 2}{2\rho}.
   \tag{7.12b}
   $$
2. *(Unit-cost periodic-sawtooth obstruction to Case 2 of Carbon Theorem 10.1 and (7.12))* *For every $\rho \in (0, 1/16]$ and every $R \ge 64$, there exists a steady smooth divergence-free vertical shear $b(x) = (0, f(x_1)) \in C^\infty(\mathbb T^2; \mathbb R^2)$ with $\operatorname{cost}(b) = \|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)} = 1$ such that:*
   - *(a) Case 2 holds on **every** $\rho$-ball in $\mathbb T^2$ for both $g_{\mathrm{Lag}}$ and $\Lambda_{\mathrm{Jac}}$:* *for every closed disk $B_* = \overline{B_\rho(\hat u_0)} \subset \mathbb R^2$, putting $C_* := \{g_{\mathrm{Lag}} \ge \log(R/8)\}$, one has $|C_*^{\mathrm{Jac}}\cap B_*| \le |C_*\cap B_*| < \frac{1}{2 R}|B_*| < \frac{1}{64}|B_*|$, while for every $\gamma \in (\log\frac{R}{8}, \log R)$ both $L_\gamma^{\mathrm{Jac}}\cap B_*$ and $L_\gamma\cap B_*$ satisfy $\mathcal H^1 \ge 2\rho$, Favard $1$-content $\mathcal P_1 \ge \frac{2}{\pi}\rho > \frac{\rho}{3500}$, coarea band integral over $(\log\frac{R}{8}, \log\frac{R}{7})$ at least $2\rho\log\frac87 > \frac{\rho}{27000}$, and globally $\mathcal H^1(L_\gamma^{\mathrm{Jac}}), \mathcal H^1(L_\gamma) \ge \frac{4}{\rho}$ and coarea integral over $(\log\frac{R}{2}, \log R)$ at least $\frac{4\log 2}{\rho}$;*
   - *(b) Yet zero large-scale separation at scale $\rho$ and uniform $O(1)$ concentration integral:* *$|D(\hat u)| \le \frac{\rho}{2}$ everywhere, so $|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)| \le \frac32\rho < 2\rho$ everywhere for every $|h| = \rho$, $\mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u_0)}) \le \frac{\rho}{4}$ for every $\hat u_0 \in \mathbb R^2$, $|E_\Lambda^{\mathrm{conc}}(b)| \le \frac{6}{\Lambda}$ for all $\Lambda > 0$, and $\mathcal J_{\mathrm{conc}}(b, L) < 6$ for all $L > 0$.*

*Proof.*
1. Since $\det D_u\widehat X_1 \equiv 1$, $\|D_u\widehat X_1\|_{\mathrm{op}} \ge 1$, and Gronwall along $\partial_t D_u\widehat X_t = (D_x b) D_u\widehat X_t$ gives $0 \le \Lambda_{\mathrm{Jac}} \le g_{\mathrm{Lag}}$ everywhere. Because $A \mapsto \|A\|_{\mathrm{op}}$ is $1$-Lipschitz and $\|D_u\widehat X_1\|_{\mathrm{op}} \ge 1$, $\Lambda_{\mathrm{Jac}}$ and $g_{\mathrm{Lag}}$ are Lipschitz on $\mathbb T^2$. By Markov's inequality, $|C_R^{\mathrm{Jac}}| \le |C_R| \le \frac{1}{\log(R/2)}\int_{\mathbb T^2} g_{\mathrm{Lag}} \le \frac{1}{\log(R/2)}$. Assume $\alpha > \frac{4}{\log(R/2)}$, so $|C_R| < \frac{\alpha}{4}$ and $\widetilde E := E \setminus (C_R^{\mathrm{Jac}}\cup(C_R^{\mathrm{Jac}} - h))$ satisfies $|\widetilde E| \ge \alpha - \frac{2}{\log(R/2)} > \frac{\alpha}{2}$. Put $e := h/\rho \in \mathbb S^1$ and $e^\perp := J e$. For every $\hat u \in \widetilde E$, $\Lambda_{\mathrm{Jac}}(\hat u) < \log(R/2)$, while $\int_0^\rho \|D_u\widehat X_1(\hat u + s e)\|_{\mathrm{op}}\,ds \ge |\widehat X_1(\hat u + h) - \widehat X_1(\hat u)| > R\rho$ forces $\max_{s\in[0, \rho]}\Lambda_{\mathrm{Jac}}(\hat u + s e) > \log R$. Fix $\gamma \in (\log\frac{R}{2}, \log R)$; by the Intermediate Value Theorem, $[\hat u, \hat u + h]$ intersects the lifted level set $\widehat L_\gamma^{\mathrm{Jac}} := \{z\in\mathbb R^2 : \Lambda_{\mathrm{Jac}}(z) = \gamma\}$. For any integer $M \ge 1$, put $Q_M := [0, M)^2$ and $K_M := \widehat L_\gamma^{\mathrm{Jac}}\cap[-1, M + 1]^2$. For each $t \in \mathbb R$, set $S_t := \{s\in\mathbb R : t e^\perp + s e \in K_M\}$ and $N(t) := \# S_t$. Every $t e^\perp + s e \in \widetilde E\cap Q_M$ satisfies $s \in \bigcup_{s'\in S_t}[s' - \rho, s']$, so $\mathcal L^1(\{s : t e^\perp + s e \in \widetilde E\cap Q_M\}) \le \rho N(t)$. Integrating over $t \in \mathbb R$ and applying Federer's area bound $\int_{\mathbb R} \#(\pi_{e^\perp}^{-1}(t)\cap K_M)\,dt \le \mathcal H^1(K_M)$ for the $1$-Lipschitz projection $\pi_{e^\perp}(z) = z\cdot e^\perp$ gives
   $$
   M^2\frac{\alpha}{2} \ \le\ |\widetilde E\cap Q_M| \ \le\ \rho\int_{\mathbb R} N(t)\,dt \ \le\ \rho\,\mathcal H^1(K_M) \ \le\ \rho\,(M + 2)^2\,\mathcal H^1(L_\gamma^{\mathrm{Jac}}).
   $$
   Dividing by $M^2\rho$ and letting $M \to \infty$ gives $\mathcal H^1(L_\gamma^{\mathrm{Jac}}) \ge \frac{\alpha}{2\rho}$. Repeating verbatim with $g_{\mathrm{Lag}}$ (using $g_{\mathrm{Lag}} \ge \Lambda_{\mathrm{Jac}}$ so $\max_{[\hat u, \hat u+h]} g_{\mathrm{Lag}} > \log R$) gives $\mathcal H^1(L_\gamma) \ge \frac{\alpha}{2\rho}$, proving (7.12a); Federer's coarea formula over $\gamma \in (\log\frac{R}{2}, \log R)$ yields (7.12b).
2. Fix $\rho \in (0, 1/16]$ and $R \ge 64$, and put $N := \lceil 1/\rho \rceil \ge 16$ and $\mu := \frac{1}{8 N R} < \frac{1}{512 N}$. Pick a nondecreasing $\sigma \in C^\infty([0, 1]; [0, 1])$ with $\sigma \equiv 0$ on $[0, 1/8]$ and $\sigma \equiv 1$ on $[7/8, 1]$, and define the $1/N$-periodic $f \in C^\infty(\mathbb T; [0, \frac{1}{2 N}])$ on $[0, \frac{1}{N})$ by $f(s) := \frac{1}{2 N}\sigma(s/\mu)$ on $[0, \mu]$, $f(s) := \frac{1}{2 N}$ on $[\mu, \frac{1}{2 N}]$, $f(s) := \frac{1}{2 N}(1 - \sigma((s - \frac{1}{2 N})/\mu))$ on $[\frac{1}{2 N}, \frac{1}{2 N} + \mu]$, and $f(s) := 0$ on $[\frac{1}{2 N} + \mu, \frac{1}{N})$. Put $b(x) := (0, f(x_1))$. Then $\operatorname{div}_x b \equiv 0$, $\widehat X_1(u) = (u_1, u_2 + f(u_1))$, $g_{\mathrm{Lag}}(u) = |f'(u_1)|$, $\operatorname{cost}(b) = \|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)} = \int_0^1 |f'| = N(\frac{1}{2 N} + \frac{1}{2 N}) = 1$, and $\|D_u\widehat X_1(u)\|_{\mathrm{op}} \ge |f'(u_1)|$ (testing $e_1$). By the Mean Value Theorem, on every transition interval $[m/(2 N), m/(2 N) + \mu]$ ($m\in\mathbb Z$), $|f'|$ rises from $0$ to $\ge \frac{1/(2 N)}{\mu} = 4 R$ and returns to $0$, so both $g_{\mathrm{Lag}}$ and $\Lambda_{\mathrm{Jac}}$ rise from $0$ to $\ge \log(4 R) > \log R$ and return to $0$.

   Fix any closed disk $B_* = \overline{B_\rho(\hat u_0)} \subset \mathbb R^2$. Since $\frac{1}{N} \le \rho < \frac{1}{N - 1} \le \frac{16}{15 N}$, the interval $(u_{0,1} - \rho, u_{0,1} + \rho)$ has length $2\rho < \frac{32}{15 N} < 4.3\cdot\frac{1}{2 N}$ and meets at most $6$ transition strips of width $\mu$, so $|C_*^{\mathrm{Jac}}\cap B_*| \le |C_*\cap B_*| \le 6\cdot(2\rho)\cdot\mu = \frac{3\rho}{2 N R} \le \frac{3\rho^2}{2 R} < \frac{1}{2 R}|B_*| < \frac{1}{64}|B_*|$. Meanwhile, $[u_{0,1} - \frac{\sqrt{3}}{2}\rho, u_{0,1} + \frac{\sqrt{3}}{2}\rho]$ has length $\sqrt{3}\rho \ge \frac{\sqrt{3}}{N} > \frac{1}{2 N} + \mu$ and therefore contains at least one entire transition strip $[m/(2 N), m/(2 N) + \mu]$, on every vertical slice of which $B_*$ has chord length $2\sqrt{\rho^2 - (x_1 - u_{0,1})^2} \ge \rho$. By the Intermediate Value Theorem, for every $\gamma \in (\log\frac{R}{8}, \log R)$, both $L_\gamma^{\mathrm{Jac}}\cap B_*$ and $L_\gamma\cap B_*$ contain at least two vertical chords of length $\ge \rho$, giving $\mathcal H^1 \ge 2\rho$, Favard $1$-content $\mathcal P_1 \ge \frac{1}{2\pi}\int_0^{2\pi}\rho|\cos\theta|\,d\theta = \frac{2}{\pi}\rho > \frac{\rho}{3500}$, and coarea integral over $(\log\frac{R}{8}, \log\frac{R}{7})$ at least $2\rho\log\frac87 > \frac{\rho}{27000}$. Globally on $\mathbb T^2$, each of the $2 N$ transition strips contributes at least two vertical circles to $L_\gamma^{\mathrm{Jac}}$ and $L_\gamma$, giving $\mathcal H^1 \ge 4 N \ge \frac{4}{\rho}$ and coarea integral over $(\log\frac{R}{2}, \log R)$ at least $\frac{4\log 2}{\rho}$, proving (a).

   For (b), $0 \le f \le \frac{1}{2 N} \le \frac{\rho}{2}$ everywhere gives $|D(\hat u)| \le \frac{\rho}{2}$, $|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)| \le \rho + \frac{\rho}{2} = \frac32\rho$ for every $|h| = \rho$, and $|D(\zeta) - (0, \frac{1}{4 N})| \le \frac{\rho}{4}$ on every $B_* = \overline{B_\rho(\hat u_0)}$, so $\mathcal R_{\mathrm{conc}}(D; B_*) \le \frac{\rho}{4}$. Finally, for every $u \in \mathbb T^2$ and $r \in (0, 1/8]$, every $\zeta \in \overline{B_r(\hat u)}$ satisfies $|D(\zeta) - D(\hat u)| \le \int_{\hat u_1 - r}^{\hat u_1 + r} |f'(s)|\,ds \le 2 r\,M_{1\mathrm D}(|f'|)(u_1)$, where $M_{1\mathrm D}(|f'|)(x) := \sup_{0 < r \le 1/8}\fint_{x - r}^{x + r} |f'|$; hence $\mathcal M_{\mathrm{conc}}(D)(u) \le 2 M_{1\mathrm D}(|f'|)(u_1)$. Finite 1D Vitali covering on $\mathbb T$ ($3r \le \frac38 < \frac12$) gives $|\{M_{1\mathrm D}(|f'|) > \lambda\}| \le \frac{3}{\lambda}\int_{\mathbb T}|f'| = \frac{3}{\lambda}$, so $|E_\Lambda^{\mathrm{conc}}(b)| \le \frac{6}{\Lambda}$ for all $\Lambda > 0$, and layer-cake splitting at $\Lambda = 6$ yields $\mathcal J_{\mathrm{conc}}(b, L) \le \log(1 + 72) + \int_6^\infty \frac{6}{\Lambda^2}\,d\Lambda = \log 73 + 1 < 6$. $\square$

---

### 7.9 Scale-Invariant Small-Cost Tail, Two-Scale Crippa–De Lellis Inequality, and Exact $\Theta(\log R)$ Obstructions [PROVED]

Before attacking Carbon's Theorem 12.2 misaligned near-rank-1 term $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$, we establish three scale-invariant properties of the single-shift tail $\omega_*(R; c, \rho) := \sup\{|\Omega_{R, h}(b)| : b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2),\ \operatorname{div}_x b \equiv 0,\ \operatorname{cost}(b) \le c,\ |h| = \rho\}$ (where $\Omega_{R, h}(b) := \{u \in \mathbb T^2 : |\widehat X_1(\hat u + h) - \widehat X_1(\hat u)| > R|h|\}$ and $\omega_*^{(1/16)}(R; c) := \sup_{0 < \rho \le 1/16} \omega_*(R; c, \rho)$) together with a scale-invariant two-scale Crippa–De Lellis inequality that completely removes the $\log(1/\rho)$ divergence of global $W^{1,1}$ Crippa–De Lellis and pinpoints the exact $C\log R$ vs. $o(\log R)$ barrier.

**Proposition 7.7 (Small-cost single-shift bound, scale-invariant two-scale Crippa–De Lellis inequality, and single-time / maximal-function obstructions — 2026-11-26 19:55 EST) [PROVED].**
1. *(Exact small-cost bound, linear-$c$ sharpness, and integer scale-down monotonicity)*
   - *(a)* *For every $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with $\operatorname{div}_x b \equiv 0$ and $\operatorname{cost}(b) = c > 0$ and every $h \in \mathbb R^2\setminus\{0\}$,*
     $$
     \big|\Omega_{4, h}(b)\big| \ =\ \Big|\Big\{u \in \mathbb T^2 : \big|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)\big| > 4|h|\Big\}\Big| \ \le\ 256\,c.
     \tag{7.13a}
     $$
   - *(b)* *There exists an absolute constant $c_0 > 0$ such that $\omega_*^{(1/16)}(4; c) \ge c_0\,c$ for every $c \in (0, 1]$.*
   - *(c)* *For every $c > 0$, $R \ge 1$, $\rho > 0$, and integer $M \ge 1$, $\omega_*(R; c, \rho / M) \ge \omega_*(R; c, \rho)$.*
2. *(Scale-invariant two-scale Crippa–De Lellis inequality)* *For every $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with $\operatorname{div}_x b \equiv 0$ and $\operatorname{cost}(b) = c > 0$, every $h \in \mathbb R^2\setminus\{0\}$ ($\rho := |h|$), and every $R \ge 4$,*
   $$
   \Phi_{\rho, R}(b, h) \ :=\ \int_{\mathbb T^2} \log\!\left(\max\!\left(1,\ \frac{\min\big(R\rho,\, |\widehat X_1(\hat u + h) - \widehat X_1(\hat u)|\big)}{2\rho}\right)\right) du
   \ \le\ 12000\,c\,\big(1 + \log R\big),
   \tag{7.14}
   $$
   *independently of $\rho$. (Any improvement of the right-hand side to $c\,(\log R)/\psi(R)$ with $\psi(R) \gg (\log^* R)^a$ yields $\omega_*^{(1/16)}(R) \le C/\psi(R)$ and beats Theorem 2.5 via Theorem 7.3.)*
3. *(Exact $\Theta(\log R)$ obstructions to single-time and Lagrangian maximal-function improvements)*
   - *(a) Single-time signed dot-product obstruction:* *For every $R \ge 32$ and every $\rho \in (0, \frac{1}{16 R}]$, there exist a steady smooth divergence-free vertical shear $b(x) = (0, f(x_1))$ with $\operatorname{cost}(b) = 2$ and an exact Lebesgue-measure-preserving involution $T : \mathbb T^2 \to \mathbb T^2$ ($\widehat T(\hat x + n) = \widehat T(\hat x) + n$, $\det D\widehat T \equiv 1$ a.e.) such that*
     $$
     \int_{\{x\in\mathbb T^2 : 2\rho < |\widehat T\hat x - \hat x| < R\rho\}} \frac{(\widehat T\hat x - \hat x)\cdot\big(b(\widehat T\hat x) - b(\hat x)\big)}{|\widehat T\hat x - \hat x|^2}\,dx
     \ \ge\ \frac{1}{3}\log_2\!\left(\frac{R}{10}\right).
     \tag{7.15a}
     $$
   - *(b) Traveling-wave vertical shear obstruction to Lagrangian maximal functions:* *For every $R \ge 4$ and every $\rho \in (0, \frac{1}{8 R}]$, there exists a smooth divergence-free traveling-wave vertical shear $b(t, x) = (0, f(x_1 - t))$ with $\operatorname{cost}(b) = 1$ whose time-one map is an **exact rigid translation** ($\widehat X_1(\hat u) = \hat u + (0, \bar f)$, $D_u\widehat X_1 \equiv I$, $\Phi_{\rho, R}(b, h) \equiv 0$, $\Omega_{R, h}(b) = \emptyset$), yet for **every** $u \in \mathbb T^2$,*
     $$
     \int_0^1 \min\!\left(\frac{1}{\rho},\ M_{\le 2 R\rho}\big(|D_x b(t)|_F\big)(X_t u)\right) dt
     \ \ge\ \frac{1}{2\pi}\log R,
     \tag{7.15b}
     $$
     *where $M_{\le r}(g)(x) := \sup_{0 < s \le r} \fint_{B_s(\hat x)} |g(\zeta)|\,d\zeta$.*

*Proof.*
1. *(a)* Put $\rho := |h| > 0$, $G(\hat u_0) := B_\rho(\hat u_0)\cap\widehat X_1^{-1}(B_{2\rho}(Y_1^{(2\rho)}(\hat u_0)))$, and $f(\hat u_0, z) := \mathbf 1_{B_\rho(\hat u_0)\setminus G(\hat u_0)}(z)$, which satisfies $f(\hat u_0 + n, z + n) = f(\hat u_0, z)$ for all $n \in \mathbb Z^2$. For every $u \in \Omega_{4, h}(b)$ and every $w \in B_{\rho/2}(0)$, setting $\hat u_0 := \hat u + \frac12 h + w$ gives $|\hat u - \hat u_0| < \rho$ and $|\hat u + h - \hat u_0| < \rho$; if both $\hat u$ and $\hat u + h$ lay in $G(\hat u_0)$, the triangle inequality would give $|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)| < 4\rho$, contradiction. Hence $\mathbf 1_{\Omega_{4, h}(b)}(u) \le f(\hat u + \frac12 h + w, \hat u) + f(\hat u + \frac12 h + w, \hat u + h)$ for all $w \in B_{\rho/2}(0)$. Averaging over $w \in B_{\rho/2}(0)$, integrating over $u \in [0, 1)^2$, substituting $\hat u_0 = \hat u + \frac12 h + w$ at fixed $w$ (using $\mathbb Z^2$-periodicity of $\hat u_0 \mapsto f(\hat u_0, \hat u_0 \pm \frac12 h - w)$), and applying Fubini (since $w \mapsto \hat u_0 \pm \frac12 h - w$ maps $B_{\rho/2}(0)$ isometrically into $B_\rho(\hat u_0)$) gives
   $$
   \big|\Omega_{4, h}(b)\big|
   \ \le\ \frac{2}{|B_{\rho/2}|}\int_{\mathbb T^2}\big|B_\rho(\hat u_0)\setminus G(\hat u_0)\big|\,du_0
   \ =\ 8\int_{\mathbb T^2}\frac{|B_\rho(\hat u_0)\setminus G(\hat u_0)|}{|B_\rho|}\,du_0
   \ \le\ 8\cdot 32\,c \ =\ 256\,c
   $$
   by Proposition 7.1(3) eq. (7.3b).
   *(b)* Fix $\eta \in C_c^\infty((\frac18, \frac78); [0, 1])$ with $\eta \equiv 1$ on $[\frac14, \frac34]$. For any $\delta \in (0, \frac{1}{16})$, pick $g_+ \in C_c^\infty((\frac12, \frac34); [0, \frac{1}{16}])$ increasing smoothly from $0$ to $\frac{1}{16}$ on $[\frac12, \frac12 + \delta]$, constant $\frac{1}{16}$ on $[\frac12 + \delta, \frac58]$, and decreasing smoothly to $0$ on $[\frac58, \frac34]$; set $g(s) := g_+(s) - g_+(s + \frac{5}{16}) \in C_c^\infty((\frac18, \frac78))$ and $\phi(y_1) := \int_0^{y_1} g(s)\,ds \in C_c^\infty((\frac18, \frac78))$. Then $|\phi| \le \frac{1}{64}$, $|\phi'| \le \frac{1}{16}$, and $\int_0^1 |\phi''| = \frac14$ independently of $\delta$, so $B_0 := \nabla^\perp(\phi(y_1)\eta(y_2)) \in C_c^\infty((0, 1)^2; \mathbb R^2)$ has $\operatorname{cost}(B_0) \le \frac14 + \frac18\|\eta'\|_{L^1} + \frac{1}{64}\|\eta''\|_{L^1} =: \overline C_0$ independently of $\delta$. Setting $a := \min(1, \overline C_0^{-1})$ and $\delta := \min(\frac{1}{32}, \frac{a}{256})$, every trajectory of $a B_0$ starting in $[\frac14, \frac34]\times[\frac38, \frac58]$ stays in $[\frac14, \frac34]^2$ (as $|a\phi'| \le \frac{1}{16} < \frac18$), where $\eta \equiv 1$ and $\Phi_1(y_1, y_2) = (y_1, y_2 + a g(y_1))$. With $h_0 := (\frac32\delta, 0)$, every $(y_1, y_2) \in [\frac12 - \frac{\delta}{2}, \frac12]\times[\frac38, \frac58]$ (area $c_0 := \frac{\delta}{8} > 0$) has $y_1 + \frac{5}{16} > \frac34$ and $y_1 + \frac32\delta + \frac{5}{16} > \frac34$, so $g$ agrees with $g_+$ at both $y_1$ and $y_1 + \frac32\delta$, giving $g(y_1) = 0$ and $g(y_1 + \frac32\delta) = \frac{1}{16}$, hence $|\Phi_1(y + h_0) - \Phi_1(y)| \ge \frac{a}{16} \ge 16\delta > 4|h_0|$. For any $c \in (0, 1]$, rescaling $b_c(x) := a\lambda B_0(x/\lambda)\mathbf 1_{(0, \lambda)^2}(x)$ ($\lambda := \sqrt{c}$, $h_c := \lambda h_0$, $|h_c| \le \frac{3}{64} < \frac{1}{16}$) gives $\operatorname{cost}(b_c) \le c$ and $|\Omega_{4, h_c}(b_c)| \ge \lambda^2 c_0 = c_0 c$.
   *(c)* Given $b$ of cost $\le c$ and $|h| = \rho$, $\tilde b(t, y) := M^{-1} b(t, M y)$ is smooth, $\mathbb Z^2$-periodic, divergence-free, has $D_y\tilde b(t, y) = D_x b(t, M y)$ (hence $\operatorname{cost}(\tilde b) = \operatorname{cost}(b) \le c$), and lifted flow $\widetilde X_1(\hat y) = M^{-1}\widehat X_1(M\hat y)$, so $|\Omega_{R, h/M}(\tilde b)| = |\Omega_{R, h}(b)|$.
2. Set $Z(t, u) := \widehat X_t(\hat u + h) - \widehat X_t(\hat u)$ and define the Lipschitz radial function $\varphi(r) := \log\max(1, \frac{\min(R\rho, r)}{2\rho})$, so $\varphi(|Z(0, u)|) = \varphi(\rho) = 0$ and $|\varphi'(r)| = r^{-1}\mathbf 1_{(2\rho, R\rho)}(r)$ a.e. Differentiating $t \mapsto \varphi(|Z(t, u)|)$, integrating over $t \in [0, 1]$ and $u \in \mathbb T^2$, and substituting $x = X_t u$ (with $\widehat T(\hat x) := \widehat X_t(\widehat X_t^{-1}(\hat x) + h)$), it suffices to show at every fixed $t \in [0, 1]$, writing $v := b(t, \cdot)$ and $a := \|D_x v\|_{L^1(\mathbb T^2)}$, that
   $$
   \mathcal I \ :=\ \int_{\{x \in \mathbb T^2 : 2\rho < |\widehat T\hat x - \hat x| < R\rho\}} \frac{|v(\widehat T\hat x) - v(\hat x)|}{|\widehat T\hat x - \hat x|}\,dx \ \le\ 12000\,a\,(1 + \log R).
   $$
   First note the elementary 2D square Poincaré–Sobolev inequality on any square $Q = x_0 + [0, L]^2$: for any $g \in C^1(Q; \mathbb R^2)$ with $\int_Q g = 0$, putting $\bar g_1(x_2) := \fint_{x_{0,1}}^{x_{0,1}+L} g(y_1, x_2)\,dy_1$, $\bar g_2(x_1) := \fint_{x_{0,2}}^{x_{0,2}+L} g(x_1, y_2)\,dy_2$, $A(x_2) := \int_{x_{0,1}}^{x_{0,1}+L} |\partial_1 g(s, x_2)|\,ds$, and $B(x_1) := \int_{x_{0,2}}^{x_{0,2}+L} |\partial_2 g(x_1, s)|\,ds$, we have $|g(x_1, x_2) - \bar g_1(x_2)| \le A(x_2)$ and $|\bar g_1(x_2)| = |\fint (g(y_1, x_2) - \bar g_2(y_1))\,dy_1| \le \frac{1}{L}\|B\|_{L^1}$, so $|g(x_1, x_2)| \le A(x_2) + \frac{1}{L}\|B\|_{L^1}$ and symmetrically $|g(x_1, x_2)| \le B(x_1) + \frac{1}{L}\|A\|_{L^1}$; multiplying and integrating over $Q$ gives $\|g\|_{L^2(Q)}^2 \le (\|A\|_{L^1} + \|B\|_{L^1})^2 \le 2\|D g\|_{L^1(Q)}^2$, i.e. $\|g\|_{L^2(Q)} \le \sqrt{2}\|D g\|_{L^1(Q)}$.

   - *Subcase 2a ($R\rho < \frac{1}{16}$):* Put $N := \lfloor \frac{1}{4 R\rho} \rfloor \ge 4$ and $s := \frac{1}{N} \in [4 R\rho, 5 R\rho]$, and tile $[0, 1)^2$ by the $N^2$ congruent squares $Q_j$ of side $s$. Let $3 Q_j$ be the concentric square of side $3 s \le \frac34 < 1$, $f_j(z) := |D_x v(z)|_F\mathbf 1_{3 Q_j}(z)$, and $c_j := \|f_j\|_{L^1(\mathbb R^2)}$ ($\sum_{j=1}^{N^2} c_j = 9 a$). For every $\hat x \in S_j := \{\hat x \in Q_j : 2\rho < |\widehat T\hat x - \hat x| < R\rho\}$, $r := |\widehat T\hat x - \hat x| < \frac{s}{4}$ implies $\widehat T\hat x \in 2 Q_j \subset 3 Q_j$ and $B_{3r/2}(\hat x) \cup B_{3r/2}(\widehat T\hat x) \subset 3 Q_j$, so the Hajłasz–Morrey inequality of Theorem 7.4(1) (`research.md` lines 2054–2060) gives
     $$
     \frac{|v(\widehat T\hat x) - v(\hat x)|}{|\widehat T\hat x - \hat x|} \ \le\ 7\,\Big(M_{\mathbb R^2}(f_j)(\hat x) + M_{\mathbb R^2}(f_j)(\widehat T\hat x)\Big).
     $$
     Put $\lambda_j := \frac{c_j}{s^2}$, $\Lambda_j := \frac{c_j}{\rho^2}$ (so $\frac{\Lambda_j}{\lambda_j} = \frac{s^2}{\rho^2} \le 25 R^2$), and $E_j := \{\hat z \in 3 Q_j : M_{\mathbb R^2}(f_j)(\hat z) > \Lambda_j\}$. By Vitali's covering lemma on $\mathbb R^2$ ($|3 B| = 9|B|$), $|\{M_{\mathbb R^2}(f_j) > \lambda\}| \le \frac{9 c_j}{\lambda}$ for all $\lambda > 0$, so $|E_j| \le 9\rho^2$. Split $S_j$ into $S_j^{\mathrm{good}} := \{\hat x \in S_j : \hat x \notin E_j,\ \widehat T\hat x \notin E_j\}$ and $S_j^{\mathrm{bad}} := S_j\setminus S_j^{\mathrm{good}}$.
     - On $S_j^{\mathrm{good}}$: since $\widehat T$ is area-preserving and maps $S_j^{\mathrm{good}}$ into $3 Q_j\setminus E_j$,
       $$
       \int_{S_j^{\mathrm{good}}} \frac{|v(\widehat T\hat x) - v(\hat x)|}{|\widehat T\hat x - \hat x|}\,dx
       \ \le\ 14\int_{3 Q_j\setminus E_j} M_{\mathbb R^2}(f_j)\,dz
       \ \le\ 14\left(\lambda_j |3 Q_j| + \int_{\lambda_j}^{\Lambda_j}\frac{9 c_j}{\lambda}\,d\lambda\right)
       \ \le\ 14 c_j\big(9 + 9\log(25 R^2)\big).
       $$
     - On $S_j^{\mathrm{bad}}$: area preservation gives $|S_j^{\mathrm{bad}}| \le 2|E_j| \le 18\rho^2$. Putting $\bar v_j := \fint_{3 Q_j} v$, Cauchy–Schwarz, area preservation of $\widehat T$, and the square Poincaré–Sobolev inequality on $3 Q_j$ give
       $$
       \int_{S_j^{\mathrm{bad}}} \frac{|v(\widehat T\hat x) - v(\hat x)|}{|\widehat T\hat x - \hat x|}\,dx
       \ \le\ \frac{|S_j^{\mathrm{bad}}|^{1/2}}{2\rho}\cdot 2\|v - \bar v_j\|_{L^2(3 Q_j)}
       \ \le\ \sqrt{18}\cdot\sqrt{2}\,c_j \ =\ 6 c_j.
       $$
     Summing over $j = 1, \dots, N^2$ ($\sum c_j = 9 a$) yields $\mathcal I \le 9 a(132 + 126\log 25 + 252\log R) < 5000\,a\,(1 + \log R)$.
   - *Subcase 2b ($R\rho \ge \frac{1}{16}$, whence $\rho \ge \frac{1}{16 R}$):* For every $\hat x, \hat y \in \mathbb R^2$ with $\hat x \ne \hat y$, choosing $\hat y' \in \hat y + \mathbb Z^2$ with $r := |\hat y' - \hat x| = d_{\mathbb T^2}(x, y) \le \frac{1}{\sqrt{2}}$ gives $|v(\hat y) - v(\hat x)| / |\hat y - \hat x| \le |v(\hat y') - v(\hat x)| / r$ (as $v$ is $\mathbb Z^2$-periodic and $r \le |\hat y - \hat x|$). Since $\frac32 r \le \frac{3}{2\sqrt{2}} < \frac32$, setting $f(z) := |D_x v(z)|_F\mathbf 1_{[-3/2, 5/2]^2}(z)$ ($\|f\|_{L^1(\mathbb R^2)} = 16 a$) and evaluating at the $[0, 1)^2$-lifts of $x$ and $y = T x$ gives $\frac{|v(\widehat T\hat x) - v(\hat x)|}{|\widehat T\hat x - \hat x|} \le 7(M_{\mathbb R^2}(f)(\hat x) + M_{\mathbb R^2}(f)(\widehat{T x}))$. Splitting at $\lambda_0 := 16 a$ and $\Lambda_0 := \frac{16 a}{\rho^2}$ ($\frac{\Lambda_0}{\lambda_0} = \frac{1}{\rho^2} \le 256 R^2$, $|E_0| \le \frac{9\cdot 16 a}{\Lambda_0} = 9\rho^2$) exactly as in Subcase 2a gives $\mathcal I \le 14(16 a + 144 a\log(256 R^2)) + 6 a < 12000\,a\,(1 + \log R)$.
   Integrating over $t \in [0, 1]$ proves (7.14).
3. *(a)* Pick $f \in C^\infty(\mathbb T; [0, 1])$ equal to $0$ on $[-\frac14, -\frac{\rho}{2}]$, increasing smoothly to $1$ on $[-\frac{\rho}{2}, \frac{\rho}{2}]$, equal to $1$ on $[\frac{\rho}{2}, \frac14]$, and decreasing smoothly to $0$ on $[\frac14, \frac34]$; then $b(x) := (0, f(x_1))$ has $\operatorname{div}_x b \equiv 0$ and $\operatorname{cost}(b) = 2$. Put $K := \lfloor \log_2(R / (3\sqrt{2})) \rfloor + 1 \ge \log_2(R / 10)$ (so $2^K\rho \le \frac{R\rho}{3\sqrt{2}} < \frac14$), and for $k \in \{0, \dots, K - 1\}$ define the pairwise disjoint strips $S_k^- := (-2^{k+1}\rho, -2^k\rho)\times\mathbb T$ and $S_k^+ := (2^k\rho, 2^{k+1}\rho)\times\mathbb T$. Define the $\mathbb Z^2$-periodic lift $\widehat T(\hat x) := \hat x + (3\cdot 2^k\rho, 3\cdot 2^k\rho)$ on $S_k^-$, $\widehat T(\hat x) := \hat x - (3\cdot 2^k\rho, 3\cdot 2^k\rho)$ on $S_k^+$, and $\widehat T(\hat x) := \hat x$ elsewhere. Then $T$ swaps $S_k^-$ and $S_k^+$ bijectively by rigid translations, preserving Lebesgue measure. For every $x \in S_k^-\cup S_k^+$, $|\widehat T\hat x - \hat x| = 3\sqrt{2}\cdot 2^k\rho \in (2\rho, R\rho)$ and $(\widehat T\hat x - \hat x)\cdot(b(\widehat T\hat x) - b(\hat x)) / |\widehat T\hat x - \hat x|^2 = \frac{3\cdot 2^k\rho}{(3\sqrt{2}\cdot 2^k\rho)^2} = \frac{1}{6\cdot 2^k\rho}$; integrating over $|S_k^-\cup S_k^+| = 2\cdot 2^k\rho$ and summing over $0 \le k < K$ gives $\frac{K}{3} \ge \frac{1}{3}\log_2(R/10)$.
   *(b)* Put $d := \frac{\rho}{2} \le \frac{1}{16 R} \le \frac{1}{64}$, pick $f \in C^\infty(\mathbb T; [0, \frac12])$ increasing smoothly from $0$ to $\frac12$ on $[0, d]$, constant $\frac12$ on $[d, \frac12]$, decreasing smoothly to $0$ on $[\frac12, \frac12 + d]$, and $0$ on $[\frac12 + d, 1]$, and put $b(t, x) := (0, f(x_1 - t))$. Then $\operatorname{div}_x b \equiv 0$, $\operatorname{cost}(b) = \int_0^1 |f'| = 1$, and $\widehat X_t(u_1, u_2) = (u_1, u_2 + \int_0^t f(u_1 - s)\,ds)$, so $\widehat X_1(u) = u + (0, \int_0^1 f)$ is an exact rigid translation. Fix any $u \in \mathbb T^2$ and any $t \in [0, 1]$ with $r := d_{\mathbb T}(u_1, t) \in [\rho, R\rho]$. Then $2 r \le 2 R\rho \le \frac14$ and $d = \frac{\rho}{2} \le \frac{r}{2}$, so every vertical line $x_1 \in [t, t + d]$ lies at horizontal distance $\le r + d \le \frac32 r$ from $X_{t, 1}(u) = u_1$, intersecting $B_{2 r}(X_t u)$ in a vertical chord of length $\ge 2\sqrt{4 r^2 - \frac94 r^2} = \sqrt{7}\,r > 2 r$. Thus $\fint_{B_{2 r}(X_t u)} |D_x b(t, z)|_F\,dz \ge \frac{2 r}{4\pi r^2}\int_t^{t + d} f'(x_1 - t)\,dx_1 = \frac{1}{4\pi r} < \frac{1}{\rho}$. Integrating over the two intervals $\{t \in [0, 1] : \rho \le d_{\mathbb T}(u_1, t) \le R\rho\}$ gives $\int_0^1 \min(\frac{1}{\rho}, M_{\le 2 R\rho}(|D_x b(t)|_F)(X_t u))\,dt \ge 2\int_\rho^{R\rho} \frac{dr}{4\pi r} = \frac{1}{2\pi}\log R$. $\square$

---

### 7.10 Closing Carbon's Unsigned (and Positive-Part) Theorem 12.2 Route via Isochronous Nested Ellipses + Oscillating Vertical Shear [PROVED]

In `refs/carbon-notes.md` §12, Theorem 12.2 reduces $\omega_*(R)$ with no exponential tower to a single unsigned integral — the misaligned near-rank-1 encounters $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ (`refs/carbon-notes.md` eq. (12.5)) — observing that any universal bound $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) < \frac12\alpha K_*\ln 2$ (for instance, an $O(c)$ or $o(K_*)\,c$ bound as conjectured in `refs/carbon-notes.md` §12.3) would yield $M(\varepsilon) \ge c\,L^{1/52}$ for all smooth divergence-free flows via Theorem 7.3(3).

We now construct an explicit unit-cost smooth divergence-free flow on $[0, 1]\times\mathbb T^2$ for which **both** Carbon's unsigned integral $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ **and** its positive-part signed refinement $\mathcal I_{\mathrm{r1}}^{\mathrm{mis, +}}(\mathcal K_*)$ (replacing $\frac{|\Delta b_{\sigma'}|}{r_{k-1}}$ by $(\frac{w_h\cdot\Delta b_{\sigma'}}{|w_h|^2})_+$) grow **strictly linearly in $K_*$** on **every** scale-stable block $\mathcal K_*$ admitted by Carbon Theorem 12.2(1), while the exceedance measure $\alpha = |\Omega_{R, h}(b)|$ can be made arbitrarily small (so $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) \ge c_0 K_* \gg \frac12\alpha K_*\ln 2$). The key geometric ingredient is an explicit $C^\infty$ **isochronous nested-ellipse Hamiltonian flow** whose level curves have exponentially varying aspect ratios and constant period $T \equiv 2$, flipping every dyadic scale $r_k$ simultaneously by $180^\circ$ across $\{x_1 = 0\}$ *without ever overshooting $r_k$* (so that the entire oscillation interval $[\frac13, \frac23]$ lies strictly inside Carbon's exact doubling interval $I_k(u) = (\alpha_k(u), \sigma_k(u))$ for every $k \in \mathcal K_*$!).

**Theorem 7.8 (Unit-cost linear-$K_*$ counterexample closing the unsigned and positive-part routes of Carbon Theorem 12.2 — 2026-11-26 19:55 EST) [PROVED].** *Fix any $R \ge 2^{40}$ (so $R_1 := \lfloor\sqrt{R}\rfloor \ge 2^{20}$ and $K_1 := \lfloor\log_2 R_1\rfloor \ge 20$), any parameters $(\gamma, \eta_0, \Lambda_0, M_0, K_*, J)$ satisfying the hypotheses of `refs/carbon-notes.md` Theorem 12.2(1) (eq. (12.3)) with $\eta_0 \le \frac{1}{20}$ (in particular every tuple of Theorem 12.2(2)), and any target $\alpha_{\max} > 0$. Then there exist a smooth divergence-free velocity field $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with $\operatorname{cost}(b) = c \in [\frac14, 1]$ and a vertical shift $h = (0, \rho)$ with $0 < \rho < \frac{8}{R}\sqrt{\frac{\log R}{\log\log R}}$ such that:*
1. *(Arbitrarily small exceedance measure)* $\alpha := |\Omega_{R, h}(b)| \le \alpha_{\max}$;
2. *(Linear $K_*$ growth of Carbon's unsigned $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ on every admissible block)* *for **every** consecutive block $\mathcal K_* \subset \{12, \dots, K_1 - 15\}$ of length $K_*$ and **every** $(\sigma', \sigma)$ satisfying $0 < \sigma' \le \frac12\sigma \le \frac{1}{1000(\beta + 2)}$ and $M_0\sigma' \le r_{k-1} < r_k \le c_0\sigma$ ($\forall\, k \in \mathcal K_*$) — in particular for the exact scale-stable triple $(\sigma', \sigma, \mathcal K_*)$ produced by `refs/carbon-notes.md` Theorem 12.2(1) —*
   $$
   \mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) \ \ge\ \frac{K_*}{20000} \ \ge\ \frac{c\,K_*}{20000};
   \tag{7.16a}
   $$
3. *(Linear $K_*$ growth even for the positive-part radial derivative)* *defining $\mathcal I_{\mathrm{r1}}^{\mathrm{mis, +}}(\mathcal K_*)$ by replacing $\frac{|b_{\sigma'}(t, \widehat X_t(\hat u + h)) - b_{\sigma'}(t, \widehat X_t u)|}{r_{k-1}}$ in `refs/carbon-notes.md` (12.5) with $\left(\frac{w_h(t, \hat u)\cdot(b_{\sigma'}(t, \widehat X_t(\hat u + h)) - b_{\sigma'}(t, \widehat X_t u))}{|w_h(t, \hat u)|^2}\right)_+$, one still has*
   $$
   \mathcal I_{\mathrm{r1}}^{\mathrm{mis, +}}(\mathcal K_*) \ \ge\ \frac{K_*}{10^6};
   \tag{7.16b}
   $$
4. *(Consequence — clarified per `referee.md` Entry 16, item 75)* *Choosing $\alpha_{\max} < 10^{-7}$ yields $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) \ge \frac{K_*}{20000} \gg \frac12\alpha K_*\ln 2$ and $\mathcal I_{\mathrm{r1}}^{\mathrm{mis, +}}(\mathcal K_*) \ge \frac{K_*}{10^6} \gg \frac12\alpha K_*\ln 2$, ruling out every universal $o(K_*)\,c$ bound (including the $K_*$-free $O(c)$ bound suggested in `refs/carbon-notes.md` §12.3 item 1), every $\Phi(\alpha) K_*\,c$ bound with $\Phi(\alpha) \to 0$, and every unconditional upper bound $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) < \frac12\alpha K_*\ln 2$ (and likewise for $\mathcal I_{\mathrm{r1}}^{\mathrm{mis, +}}$) valid for all unit-cost flows. (Note: the half-turned core points satisfy $\alpha \ge (\frac{s}{8} - 2\rho)\cdot\frac{1}{20}$, while the cost constraint $s C_1(R) \le \frac{1}{100}$ keeps $s = O(R^{-1/2}) \ll (\log R)^{-1/51}$; indeed, if $\omega_*(R) < 10^6(\log R)^{-1/51}$ holds, no unit-cost flow can lie in Carbon's target regime $\alpha \ge 10^6(\log R)^{-1/51}$, so an upper bound restricted solely to that regime would be vacuous. What is unconditionally ruled out is any direct upper estimate on the unsigned or positive-part integral without already assuming $\alpha$ is large.) Conversely, on the exact same flow, the **full signed** radial integral $\mathcal I_{\mathrm{r1}}^{\mathrm{mis, sgn}}(\mathcal K_*)$ cancels identically to $0$ on the oscillation stage $[\frac13, \frac23]$.*

*Proof.*
**Step 1 (Isochronous nested-ellipse reference Hamiltonian on $(-1/2, 1/2)\times(-1, 1)$).**
Set $a_{\min} := \frac{1}{4 R_1} \in (0, 2^{-22}]$. Choose smooth functions:
- $\chi_0 \in C^\infty(\mathbb R; [0, 1])$ nondecreasing with $\chi_0 \equiv 0$ on $(-\infty, \frac18]$ and $\chi_0 \equiv 1$ on $[\frac14, \infty)$;
- $\chi_1 \in C_c^\infty((\frac14, \frac58); [0, 1])$ nonzero, with $I_1 := \int_{1/4}^{5/8} \chi_1(\xi)\,d\xi > 0$;
- $\chi_2 \in C^\infty([0, \infty); [0, 1])$ nonincreasing with $\chi_2 \equiv 1$ on $[0, \frac34]$ and $\chi_2 \equiv 0$ on $[\frac78, \infty)$.

Define smooth strictly increasing semi-axes $a, b : [0, 1] \to [0, 1)$ by
$$
b(\lambda) \ :=\ \int_0^\lambda \!\left(2 - \frac32\chi_0(\xi)\right) d\xi,
\qquad
a(\lambda) \ :=\ 4 a_{\min}\,\lambda\,\exp\!\left(\kappa\int_0^\lambda \chi_1(\xi)\,d\xi\right),
\qquad
\kappa \ :=\ \frac{1}{I_1}\log\!\left(\frac{R_1}{3}\right) > 0.
$$
Then $b'(\lambda) \in [\frac12, 2]$ and $a'(\lambda) > 0$ everywhere on $[0, 1]$; $b(\lambda) = 2\lambda$ on $[0, \frac18]$, $b(\frac14) \ge \frac{5}{16}$, $b(1) \le \frac78 < 1$; $a(\lambda) = 4 a_{\min}\lambda$ on $[0, \frac14]$ (so $a(\frac14) = a_{\min}$), and $a(\lambda) = \frac13\lambda$ on $[\frac58, 1]$ (so $a(\frac34) = \frac14$ and $a(1) = \frac13 < \frac12$). For every $\lambda \in (0, 1]$, let $\Omega_\lambda := \{(X, Y) \in \mathbb R^2 : \frac{X^2}{a(\lambda)^2} + \frac{Y^2}{b(\lambda)^2} < 1\}$, whose area is $A(\lambda) := \pi a(\lambda) b(\lambda)$ ($A'(\lambda) > 0$ on $(0, 1]$). For every $(X, Y) \in \Omega_1\setminus\{(0, 0)\}$, $\lambda \mapsto \frac{X^2}{a(\lambda)^2} + \frac{Y^2}{b(\lambda)^2} - 1$ has strictly negative derivative, tends to $+\infty$ as $\lambda \downarrow 0$, and is $< 0$ at $\lambda = 1$; by the Implicit Function Theorem there is a unique $\lambda = \lambda(X, Y) \in (0, 1)$ solving $\frac{X^2}{a(\lambda)^2} + \frac{Y^2}{b(\lambda)^2} = 1$, with $\lambda \in C^\infty(\Omega_1\setminus\{(0, 0)\})$ and $\lambda(-X, -Y) = \lambda(X, Y)$. Put
$$
g(\lambda) \ :=\ -\frac12\int_\lambda^1 \chi_2(\xi)\,A'(\xi)\,d\xi,
\qquad
\psi_{\mathrm{ell}}(X, Y) \ :=\ \begin{cases} g(\lambda(X, Y)) & (X, Y) \in \Omega_1, \\ 0 & (X, Y) \notin \Omega_1. \end{cases}
$$
On $\Omega_{1/8}$ ($\lambda < \frac18$), $a(\lambda) = 4 a_{\min}\lambda$, $b(\lambda) = 2\lambda$, and $\chi_2 \equiv 1$, so $g(\lambda) = g(0) + \frac12\pi(8 a_{\min})\lambda^2 = g(0) + \pi(\frac{X^2}{4 a_{\min}} + a_{\min} Y^2)$ is a quadratic polynomial; outside $\Omega_{7/8}$, $g(\lambda) \equiv 0$. Hence $\psi_{\mathrm{ell}} \in C_c^\infty(\Omega_1) \subset C_c^\infty((-1/2, 1/2)\times(-1, 1))$ with $\psi_{\mathrm{ell}}(-X, -Y) = \psi_{\mathrm{ell}}(X, Y)$.

Consider the Hamiltonian flow $(X(\tau), Y(\tau))$ of $\dot X = -\partial_Y\psi_{\mathrm{ell}}$, $\dot Y = +\partial_X\psi_{\mathrm{ell}}$. On $\Omega_{3/4}\setminus\{(0, 0)\}$, $g'(\lambda) = \frac12 A'(\lambda) > 0$, so every level curve $\Gamma_\lambda = \partial\Omega_\lambda$ is a regular closed orbit with exact period (by the coarea formula $A'(\lambda) = \oint_{\Gamma_\lambda} \frac{ds}{|\nabla\lambda|}$)
$$
T(\lambda) \ =\ \oint_{\Gamma_\lambda} \frac{ds}{|\nabla\psi_{\mathrm{ell}}|}
\ =\ \frac{1}{g'(\lambda)}\oint_{\Gamma_\lambda} \frac{ds}{|\nabla\lambda|}
\ =\ \frac{A'(\lambda)}{\frac12 A'(\lambda)} \ \equiv\ 2.
$$
By central symmetry $\psi_{\mathrm{ell}}(-X, -Y) = \psi_{\mathrm{ell}}(X, Y)$, the velocity field is odd, so the time-one map ($\tau = 1 = \frac12 T(\lambda)$) maps every $(X, Y) \in \Omega_{3/4}$ to **exact $(-X, -Y)$**, while keeping $|X(\tau)| \le a(\lambda(X, Y))$ and $|Y(\tau)| \le b(\lambda(X, Y)) < 1$ for all $\tau \in [0, 1]$. Moreover, for every $(X, Y)$ with $X \in (a_{\min}, \frac18]$ and $|Y| \le \frac15$: necessarily $\lambda := \lambda(X, Y) > \frac14$ (else $a(\lambda) \le a(\frac14) = a_{\min} < X$ gives $\frac{X^2}{a(\lambda)^2} > 1$, contradiction), so $b(\lambda) \ge \frac{5}{16}$, $\frac{Y^2}{b(\lambda)^2} \le (\frac{16}{25})^2 < 0.41$, $\frac{X^2}{a(\lambda)^2} > 0.59$, and thus
$$
X \ \le\ a(\lambda) \ <\ 1.31\,X \ <\ \frac{1}{4} \ =\ a\!\left(\tfrac34\right) \qquad \implies \qquad \lambda(X, Y) \in (\tfrac14, \tfrac34).
\tag{7.17}
$$

**Step 2 (Tiling into stacked squares along $\{x_1 = 0\}$ and four-stage velocity field).**
Put $\delta_0 := \frac{1}{4 R_1} = a_{\min}$. On the unit square $Q_{\mathrm{unit}} := [-\frac12, \frac12]^2$, let $\mathcal M$ be the set of all integers $m$ such that $[(2 m + 1)\delta_0,\, (2 m + 3)\delta_0] \subset [-\frac12 + \delta_0,\, \frac12 - \delta_0]$ (note $|\mathcal M| \ge \frac{1}{2\delta_0} - 3 = 2 R_1 - 3 \ge R_1$), put $\tilde c_m := (2 m + \frac32)\delta_0$, and define
$$
\psi_{\mathrm{unit}}(\tilde x_1, \tilde x_2) \ :=\ \sum_{m \in \mathcal M} \frac{\delta_0}{2}\,\psi_{\mathrm{ell}}\!\left(\tilde x_1,\ \frac{\tilde x_2 - \tilde c_m}{\delta_0 / 2}\right) \ \in\ C_c^\infty\!\left((-\tfrac12, \tfrac12)^2\right),
$$
whose summands have pairwise disjoint compact supports strictly inside the odd horizontal stripes $(\tilde x_2 \in ((2 m + 1)\delta_0, (2 m + 2)\delta_0))$, leaving all even stripes $(\tilde x_2 \in [2 m\delta_0, (2 m + 1)\delta_0])$ identically zero. Let $C_1(R) := \int_{Q_{\mathrm{unit}}} |D^2\psi_{\mathrm{unit}}|_F < \infty$ (a finite constant depending only on $R$).

Choose an integer $N \ge 16$ large enough that $s := \frac{1}{N}$ and $\rho := \delta_0 s = \frac{1}{4 R_1 N}$ simultaneously satisfy:
$$
s\,C_1(R) \ \le\ \frac{1}{100}, \qquad s \ \le\ \min\!\left(\alpha_{\max},\ \frac{1}{100}\right), \qquad R\rho \ <\ \frac{1}{16}, \qquad \rho \ <\ \frac{8}{R}\sqrt{\frac{\log R}{\log\log R}}.
$$
Put $h := (0, \rho)$ and $\mu := \frac{\rho}{4}$. Tile $[-\frac{s}{2}, \frac{s}{2}]\times\mathbb T$ by $N$ vertically stacked squares $Q_j := [-\frac{s}{2}, \frac{s}{2}]\times[j s, (j + 1)s]$ ($0 \le j < N$, center height $y_j := (j + \frac12)s$), and define the $C^\infty$ periodic stream function $\psi_1(x_1, x_2) := \sum_{j=0}^{N-1} s^2\psi_{\mathrm{unit}}(\frac{x_1}{s}, \frac{x_2 - y_j}{s})$ supported strictly inside $(-\frac{s}{2}, \frac{s}{2})\times\mathbb T$. Because $D_x^2\psi_1(x) = (D^2\psi_{\mathrm{unit}})(\frac{x_1}{s}, \frac{x_2 - y_j}{s})$ on $Q_j$, we have $\int_{\mathbb T^2} |D_x^2\psi_1|_F = N\cdot s^2 C_1(R) = s\,C_1(R) \le \frac{1}{100}$.

Now fix four disjoint-in-time smooth schedules on $[0, 1]$:
- *Stage 1 ($t \in (0, \frac14)$):* $b_1(t, x) := \eta_1(t)\,\nabla_x^\perp\psi_1(x)$, where $\eta_1 \in C_c^\infty((0, \frac14); [0, \infty))$ has $\int_0^{1/4}\eta_1 = 1$. Cost $\le \frac{1}{100}$.
- *Stage 1.5 ($t \in (\frac14, \frac13)$):* $b_{1.5}(t, x) := \eta_{1.5}(t)\,(0, g_0(x_1))$, where $\eta_{1.5} \in C_c^\infty((\frac14, \frac13); [0, \infty))$ has $\int_{1/4}^{1/3}\eta_{1.5} = 1$, and $g_0 \in C^\infty(\mathbb T)$ satisfies $g_0(x_1) = \frac{1}{10} x_1$ on $[-\frac{s}{4}, \frac{s}{4}]$, returns smoothly and monotonically to $0$ on $[\frac{s}{4}, \frac{s}{2}]$ and $[-\frac{s}{2}, -\frac{s}{4}]$, and vanishes outside $[-\frac{s}{2}, \frac{s}{2}]$. Cost $= \int_{\mathbb T}|g_0'| = \frac{s}{10} \le \frac{1}{1000}$.
- *Stage 2 ($t \in (\frac13, \frac23)$):* Pick $f \in C^\infty(\mathbb T; [0, 1])$ equal to $0$ on $[-\frac14, -\mu]$, increasing smoothly to $1$ on $[-\mu, \mu]$, equal to $1$ on $[\mu, \frac14]$, and decreasing smoothly to $0$ on $[\frac14, \frac34]$ ($\int_{\mathbb T}|f'| = 2$). Pick $\eta_2 \in C_c^\infty((\frac13, \frac23); [0, 1])$ symmetric about $t = \frac12$ ($\eta_2(1 - t) = \eta_2(t)$), nondecreasing on $[\frac13, \frac{5}{12}]$, constant $1$ on $[\frac{5}{12}, \frac{7}{12}]$, and nonincreasing on $[\frac{7}{12}, \frac23]$ (so $\|\eta_2'\|_{L^1} = 2$). Choose an **even** integer $M \ge \frac{1}{\rho}$, set $\phi_M(t) := \eta_2(t)\sin(6\pi M(t - \frac13))$, and put $b_2(t, x) := (0,\, \frac12\phi_M(t)\,f(x_1))$. Cost $= \int_{1/3}^{2/3}|\phi_M(t)|\,dt \le \frac13$. Since $M$ is even, $\phi_M(\frac12 + \tau) = \eta_2(\frac12 + \tau)\sin(6\pi M\tau)$ is odd in $\tau$, so $\int_{1/3}^{2/3}\phi_M = 0$; integrating by parts gives $|\int_{1/3}^t \frac12\phi_M(\tau)\,d\tau| \le \frac{1 + \|\eta_2'\|_{L^1}}{12\pi M} = \frac{1}{4\pi M} < \frac{\rho}{12}$ for all $t \in [\frac13, \frac23]$, while on $[\frac{5}{12}, \frac{7}{12}]$ (which contains $M/2$ exact periods of $6\pi M t$) we have $\int_{5/12}^{7/12} \frac12|\phi_M| = \int_{5/12}^{7/12}(\phi_M)_+ = \frac{1}{6\pi} > \frac{1}{20}$.
- *Stage 3 ($t \in (\frac23, 1)$):* $b_3(t, x) := \frac18\eta_3(t)\,(0, f(x_1))$, where $\eta_3 \in C_c^\infty((\frac23, 1); [0, \infty))$ has $\int_{2/3}^1\eta_3 = 1$. Cost $= \frac14$.

Set $b := b_1 + b_{1.5} + b_2 + b_3 \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$. Then $\operatorname{div}_x b \equiv 0$ and $\operatorname{cost}(b) = c \in [\frac14,\, \frac{1}{100} + \frac{1}{1000} + \frac13 + \frac14] \subset [\frac14, 1]$. For every $u \in \mathbb T^2$ with $u_1 \notin (-\frac{s}{2}, \frac{s}{2})$, Stages 1 and 1.5 leave both $\hat u$ and $\hat u + h$ fixed, so $\widehat X_{t, 1}(\hat u) = \widehat X_{t, 1}(\hat u + h) = \hat u_1$ for all $t \in [0, 1]$; hence the pure vertical shears $b_2, b_3$ act identically on $\hat u$ and $\hat u + h$, giving $\widehat X_1(\hat u + h) - \widehat X_1(\hat u) = h$. Thus $\Omega_{R, h}(b) \subset [-\frac{s}{2}, \frac{s}{2}]\times\mathbb T$ and $\alpha = |\Omega_{R, h}(b)| \le s \le \alpha_{\max}$, proving Part 1.

**Step 3 (Exact trajectory tracking and non-overshoot across every scale $k \in \{12, \dots, K_1 - 15\}$).**
Fix any $k \in \{12, \dots, K_1 - 15\}$ (so $r_{k-1} = 2^{k-1}\rho \ge 2^{11}\rho = 2048\rho$ and $r_{k-1} \le 2^{-16} R_1\rho = \frac{s}{2^{18}}$), and define the core set $S_k \subset [-\frac{s}{2}, \frac{s}{2}]\times\mathbb T$ of all $u = (x_1, x_2)$ with $x_1 \in [0.56\,r_{k-1},\, 0.64\,r_{k-1}]$ and $x_2 \in [y_j + s\tilde c_m - \frac{\rho}{10},\, y_j + s\tilde c_m + \frac{\rho}{10}]$ for some $0 \le j < N$ and $m \in \mathcal M$. Since $|\mathcal M| \ge R_1 = \frac{s}{4\rho}$, the vertical height of $S_k$ is at least $N\cdot R_1\cdot\frac{\rho}{5} = \frac{1}{20}$, so $|S_k| \ge \frac{1}{20}\cdot 0.08\,r_{k-1} = \frac{1}{250} r_{k-1}$. Fix any $u = (x_1, x_2) \in S_k$, write $\xi := x_2 - (y_j + s\tilde c_m) \in [-\frac{\rho}{10}, \frac{\rho}{10}]$, $X := x_1/s \in (a_{\min}, \frac18]$, and $Y := \xi/(\rho/2) \in [-\frac15, \frac15]$:
- *Stage 1 ($t \in [0, \frac14]$):* Because $u + h$ lies strictly in the adjacent even stripe inside $Q_j$, $\widehat X_t(\hat u + h) \equiv \hat u + h$. Meanwhile, in rescaled stripe coordinates, $(X(t), Y(t))$ solves the time-reparametrized canonical system of Step 1 with total clock $\int_0^{1/4}\eta_1 = 1$. By (7.17), $\lambda(X, Y) \in (\frac14, \frac34)$ and $a(\lambda) < 1.31 X$, so for all $t \in [0, \frac14]$, $|w_{h, 1}(t, \hat u)| \le a(\lambda) s + x_1 < 2.31\,x_1 < 1.48\,r_{k-1}$ and $|w_{h, 2}(t, \hat u)| \le 2\rho < 0.001\,r_{k-1}$, giving $|w_h(t, \hat u)| < 1.49\,r_{k-1} < 2 r_{k-1} = r_k$. At $t = \frac14$, the exact half-turn gives $\widehat X_{1/4}(\hat u) = (-x_1, y_j + s\tilde c_m - \xi)$, so $w_h(\frac14, \hat u) = (2 x_1,\, \rho + 2\xi)$ with $\rho + 2\xi \in [0.8\rho, 1.2\rho]$.
- *Stage 1.5 ($t \in [\frac14, \frac13]$):* Since $x_1 < \frac{s}{4}$, $w_{h, 1}(t, \hat u) \equiv 2 x_1$ and $w_{h, 2}(t, \hat u) = \rho + 2\xi + \frac{1}{5} x_1\int_{1/4}^t\eta_{1.5}$ rises monotonically to $\frac15 x_1 + \rho + 2\xi \in [0.112\,r_{k-1}, 0.129\,r_{k-1}]$, staying below $|w_h| < 1.30\,r_{k-1} < r_k$.
- *Stage 2 ($t \in [\frac13, \frac23]$):* Since $X_{1/3, 1}(u) = -x_1 < -\mu$ ($f = 0$) and $X_{1/3, 1}(u + h) = +x_1 > \mu$ ($f = 1$), $w_{h, 1}(t, \hat u) \equiv 2 x_1 \in [1.12\,r_{k-1}, 1.28\,r_{k-1}]$ while $w_{h, 2}(t, \hat u) = w_{h, 2}(\frac13, \hat u) + \int_{1/3}^t \frac12\phi_M(\tau)\,d\tau$ varies by $< \frac{\rho}{12} < 10^{-4} r_{k-1}$, staying in $[0.111\,r_{k-1}, 0.130\,r_{k-1}]$. Hence $1.12\,r_{k-1} \le |w_h(t, \hat u)| < 1.29\,r_{k-1} < r_k$ for all $t \in [\frac13, \frac23]$, with $w_h(\frac23, \hat u) = w_h(\frac13, \hat u)$.
- *Stage 3 ($t \in [\frac23, 1]$):* $w_{h, 1}(t, \hat u) \equiv 2 x_1$ and $w_{h, 2}(t, \hat u) = w_{h, 2}(\frac23, \hat u) + \frac18\int_{2/3}^t\eta_3$ rises monotonically from $> 0$ to $> \frac18 > R\rho$. Thus $u \in \Omega_{R, h}(b)$, $\alpha_k(u) < \frac14$, $\sigma_k(u) > \frac23$, and **$[\frac13, \frac23] \subset I_k(u)$**.

**Step 4 (Lower bounds on $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ and $\mathcal I_{\mathrm{r1}}^{\mathrm{mis, +}}(\mathcal K_*)$).**
Let $(\sigma', \sigma, \mathcal K_*)$ be any admissible triple with $\mathcal K_* \subset \{12, \dots, K_1 - 15\}$, $|\mathcal K_*| = K_*$, $0 < \sigma' \le \frac12\sigma \le \frac{1}{1000(\beta + 2)}$, and $M_0\sigma' \le r_{k-1} < r_k \le c_0\sigma$ ($\forall\, k \in \mathcal K_*$). Fix any $t \in [\frac{5}{12}, \frac{7}{12}]$ with $\phi_M(t) \ne 0$, any $k \in \mathcal K_*$, and any $u \in S_k$:
- *Rank-1 region and normal direction:* On $t \in (\frac13, \frac23)$, $D_x b(t, z) = \frac12\phi_M(t) f'(z_1)\,e_2\otimes e_1$, so $\bar F(t, x) = \frac12\phi_M(t)(f' *_x p_{\sigma^2}^{(1\mathrm D)})(x_1)\,e_2\otimes e_1$. For every $x$ with $d(x, X_t u) \le \beta\sigma$, we have $|x_1| \le |X_{t, 1} u| + \beta\sigma \le (\beta + 1)\sigma \le 10^{-3}$. On $[-\mu, \mu]$ ($f' \ge 0$, $\int_{-\mu}^\mu f' = 1$), $|x_1 - z_1| \le (\beta + 1.1)\sigma$, giving $(f'\mathbf 1_{[-\mu, \mu]} * p_{\sigma^2}^{(1\mathrm D)})(x_1) \ge (4\pi\sigma^2)^{-1/2} e^{-(\beta + 1.1)^2/4}$; on $[\frac14, \frac34]$ ($f' \le 0$, $\int |f'| = 1$), $d_{\mathbb T}(x_1, z_1) \ge \frac14 - 10^{-3} > \frac15$, giving $|(f'\mathbf 1_{[1/4, 3/4]} * p_{\sigma^2}^{(1\mathrm D)})(x_1)| \le 2(4\pi\sigma^2)^{-1/2} e^{-1/(100\sigma^2)}$. Since $(\beta + 2)\sigma \le 10^{-3}$, $\frac{1}{100\sigma^2} \ge 10^4(\beta + 2)^2 \gg \frac{(\beta + 1.1)^2}{4} + 10$, so $(f' * p_{\sigma^2}^{(1\mathrm D)})(x_1) > 0$ strictly. Thus $B_{\beta\sigma}(X_t u) \subset Z_{\mathrm{r1}}(t)$ (giving $\int_{Z_{\mathrm{r1}}(t)\cap B_{\beta\sigma}(X_t u)} \bar p(X_t u - x)\,dx \ge 1 - \Lambda_0^{-1} > \frac12$) and $U(t, x) = \pm e_2\otimes e_1$. Any unit pair $(e, n = e^\perp)$ with $|U - e\otimes n|_F < 5\gamma$ ($\gamma \in (0, \frac14]$) satisfies $2 - 2|(e\cdot e_2)(n\cdot e_1)| < 25\gamma^2$, so $|n\cdot e_1| > 1 - \frac{25}{2}\gamma^2 \ge \frac{7}{32}$. Hence
  $$
  \big|w_h(t, \hat u)\cdot n(t, x)\big|
  \ \ge\ \frac{7}{32}\cdot 0.56\,r_k - 1\cdot 0.065\,r_k
  \ =\ 0.0575\,r_k \ >\ \frac{1}{20}\,r_k \ \ge\ \eta_0\,r_k.
  $$
- *Smoothed velocity jump $b_{\sigma'}(t, \widehat X_t(\hat u + h)) - b_{\sigma'}(t, \widehat X_t u) = (0,\, \frac12\phi_M(t)(f_{\sigma'}(x_1) - f_{\sigma'}(-x_1)))$:* Write $D(z) := f(x_1 - z) - f(-x_1 - z)$. For $|z| \le x_1 - \mu$, $D(z) \equiv 1$; for $x_1 - \mu < |z| \le \frac14 - x_1$, $D(z) \ge 0$ (since $f$ is nondecreasing on $[-\frac14, \frac14]$); for $|z| > \frac14 - x_1 > \frac18$, $|D(z)| \le 1$ with Gaussian tail $\le 2 e^{-1/(256\sigma'^2)} < 10^{-100}$. Since $\sigma' \le \frac{r_{k-1}}{M_0} \le \frac12 r_{k-1}$ and $x_1 - \mu \ge (0.56 - 2^{-13}) r_{k-1} > 0.558\,r_{k-1}$,
  $$
  f_{\sigma'}(x_1) - f_{\sigma'}(-x_1)
  \ \ge\ \operatorname{erf}\!\left(\frac{x_1 - \mu}{2\sigma'}\right) - 10^{-100}
  \ \ge\ \operatorname{erf}(0.558) - 10^{-100} \ >\ \frac12.
  $$

Integrating over $t \in [\frac{5}{12}, \frac{7}{12}]$, $x \in B_{\beta\sigma}(X_t u) \subset Z_{\mathrm{r1}}(t)$, $u \in S_k$, and summing over $k \in \mathcal K_*$:
$$
\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)
\ \ge\ \left(\int_{5/12}^{7/12} \frac12|\phi_M(t)|\,dt\right)\cdot\frac12\cdot\frac12\cdot\sum_{k\in\mathcal K_*} \frac{|S_k|}{r_{k-1}}
\ \ge\ \frac{1}{20}\cdot\frac14\cdot\frac{K_*}{250}
\ =\ \frac{K_*}{20000},
$$
proving (7.16a). Similarly, on the positive half-cycles $\phi_M(t) > 0$, $\frac{w_h(t, \hat u)\cdot\Delta b_{\sigma'}}{|w_h(t, \hat u)|^2} \ge \frac{0.111\,r_{k-1}}{(1.29\,r_{k-1})^2}\cdot\frac14\phi_M(t) > \frac{0.016}{r_{k-1}}\phi_M(t)$, so
$$
\mathcal I_{\mathrm{r1}}^{\mathrm{mis, +}}(\mathcal K_*)
\ \ge\ \left(\int_{5/12}^{7/12} (\phi_M(t))_+\,dt\right)\cdot\frac12\cdot\sum_{k\in\mathcal K_*} \frac{0.016\,|S_k|}{r_{k-1}}
\ \ge\ \frac{1}{20}\cdot\frac12\cdot\frac{0.016\,K_*}{250}
\ >\ \frac{K_*}{10^6},
$$
proving (7.16b). Finally, on $[\frac13, \frac23]$, for every $k \in \mathcal K_*$ and $u \in S_k$, $[\frac13, \frac23] \subset I_k(u)$, $X_{t, 1}(u) \equiv -x_1$ and $X_{t, 1}(u + h) \equiv +x_1$ are independent of $t$, while $X_{t, 2}(u)$ and $w_{h, 2}(t, \hat u)$ are even functions of $\tau := t - \frac12$ (since $\phi_M(\frac12 + \tau)$ is odd in $\tau$, so $\int_{1/3}^{1/2+\tau}\phi_M = \int_{1/3}^{1/2-\tau}\phi_M$), and for a.e. $t \in [\frac13, \frac23]$ ($Z_{\mathrm{r1}}(t) = Z_{\mathrm{r1}, 0}$, $U(t, x) = \operatorname{sign}(\phi_M(t))\,U_0(x)$) the misalignment condition $|w_h(t, \hat u)\cdot n(t, x)| > \eta_0 r_k$ and Gaussian weight $\bar p(X_t u - x)$ are even in $\tau$ whereas $\Delta b_{\sigma'}(t)$ is odd in $\tau$; hence the exact signed radial integral over $u \in S_k$ and $t \in [\frac13, \frac23]$ vanishes identically. $\square$

---

### 7.11 Numerical Verification of Propositions 7.2, 7.5–7.7, Theorem 7.4, and Theorem 7.8 [NUMERICAL]

1. **Proposition 7.2 and Theorem 7.4 (`scripts/test_single_shift_and_lin.c`, `clang -O2 -Wall -Wextra -lm`):**
   - *Proposition 7.2:* Across $\rho \in \{0.06, 0.03, 0.01, 0.002\}$, $\operatorname{cost}(b) = 8\rho + 0.5 \in [0.516, 0.980] \le 1$, $\fint_{B_\rho(0)} g_{\mathrm{Lag}} = 2.5916 \le \frac{10}{\pi} \approx 3.1831$ (constant to $4$ decimals), gradient on $A_\pm$ vanished identically ($0.0\times 10^0$), and separation stayed $> 0.2501$ ($\Lambda$ reaching $375.1$).
   - *Theorem 7.4(1)–(3):* On the compactly supported radial vortex $\psi(x) = \lambda r^2(1 - |x|^2/r^2)^3$ ($r = \sqrt{c}$) across $c \in \{0.0625, 0.01, 0.0025, 0.0004\}$, $\|D - \bar b\|_{L^1}/c^{3/2} = 0.02481$ remained constant to $5$ digits (confirming exact $c^{3/2}$ sharpness), with coarse-shift tail at $|h| = \sqrt{c}$, $R = 2$ equal to $0.00000$. On Adversary 2 ($M = 8$, scaled to cost $c \in [0.0415, 0.4155]$), $\|D - \bar b\|_{L^1}/(1012\,c^{3/2}) \le 5.06\times 10^{-6}$.
2. **Proposition 7.5 and Carbon §9.4's fixed-flow concentration integral $\mathcal J_{\mathrm{conc}}(b, L)$ (`scripts/test_fixed_flow_conc.c`, `clang -O2 -Wall -Wextra -lm`, $L = 20$):**
   - *Adversary 1 ($M \in \{4, 16, 64\}$, cost $= 2$):* $\mathcal J_{\mathrm{conc}} \in [2.71, 3.82]$, $\mathcal I_{\mathrm{shift}} \in [0.23, 0.60]$, ratio $\mathcal I_{\mathrm{shift}}/(2\mathcal J_{\mathrm{conc}}) \le 0.0785 \le 1.0$.
   - *Adversary 2 ($M \in \{4, 8, 16\}$, unit-cost scaling $0.24$):* $\mathcal J_{\mathrm{conc}} \in [2.666, 2.678]$ (flat in $M$), $\mathcal I_{\mathrm{shift}} \approx 0.340$, ratio $\le 0.0639 \le 1.0$.
   - *Pure smooth shear (unit cost, $\delta \in \{0.02, 0.005, 0.001\}$):* $\mathcal J_{\mathrm{conc}} \in [3.02, 3.19]$, $\mathcal I_{\mathrm{shift}} \in [0.26, 0.31]$, ratio $\le 0.0508 \le 1.0$.
   - *Multiscale spatial superposition of rescaled single-column sweeping bands ($L \in \{20, 100, 500, 5000\}$, $K = 3\text{–}10$ dyadic bases $B_k$):* both equal-weight and harmonic-weight unit-cost superpositions stayed at $\mathcal J_{\mathrm{conc}}/\log L \in [0.379, 0.530]$, confirming that Carbon §9.4's fixed-flow bound $\mathcal J_{\mathrm{conc}}(b, L) \le C(1 + \log L)$ survives multiscale spatial superposition.
3. **Proposition 7.6 (`scripts/test_favard_obstruction.c`, `clang -O2 -Wall -Wextra -lm`):** On the unit-cost periodic sawtooth shear across $(\rho, R) \in \{(0.05, 64), (0.02, 256), (0.01, 1024)\}$ ($200$ disk centers each), exact cost $= 1.0000$, peak $\Lambda_{\mathrm{Jac}} \in \{6.17, 7.56, 8.95\} > \log R$, $\max|C_*\cap B_*|/|B_*| \in \{0.00405, 0.00101, 0.00025\} \ll \frac{1}{64}$, $\min\mathcal H^1(L_\gamma\cap B_*)/\rho \ge 10.91$, and $\min\mathcal P_1(L_\gamma\cap B_*)/\rho \ge 3.47 \gg \frac{1}{3500}$, while $\max|D|/\rho = 0.500$ and $\max|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)|/\rho = 1.000 \le 2$ everywhere.
4. **Proposition 7.7 (`scripts/test_cdl_and_obstructions.c`, `clang -O2 -Wall -Wextra -lm`):**
   - *Part 1:* On the compactly supported box shear rescaled across $c \in \{1, 0.25, 0.0625, 0.015625\}$, $|\Omega_{4, h_c}(b_c)| / c = 1.0350\times 10^{-3}$ stayed constant to $6$ digits (well below $256$).
   - *Part 2:* On unit-cost smooth shear ($\rho \in \{0.00391, 0.01562, 0.0625\}$, $R \in \{8, 32, 128\}$) and Adversary 1 ($M = 16$, $c = 2$), $\Phi_{\rho, R}/(c(1 + \log R)) \le 0.05602 \ll 12000$.
   - *Part 3(a):* Across $R \in \{32, 128, 512, 2048\}$ ($K \in \{3, 5, 7, 9\}$), the signed dot-product integral of the dyadic involution matched $K/3 \in \{1.000000, 1.666667, 2.333333, 3.000000\}$ to $6$ decimal places.
   - *Part 3(b):* On the unit-cost traveling-wave shear across $R \in \{16, 64, 256\}$, $\max|D - \bar f| = 2.35\times 10^{-14}$ (exact rigid translation), while $\int_0^1 \min(\frac{1}{\rho}, M_{\le 2 R\rho}(|D_x b(t)|)(X_t u))\,dt \in \{1.2376, 1.6198, 2.0017\} > \frac{\log R}{2\pi} \in \{0.4413, 0.6619, 0.8825\}$.
   - *Precursor unsigned space-time test (Test 5):* Constant-eccentricity elliptic-vortex flip + oscillating vertical shear ($C_H = 254.1317$, cost $\le 0.6250$, $\Phi_{\rho, R}(1) \le 3.41\times 10^{-4}$) gave $\mathcal K_{\rho, R}/\log(R/8) \in \{0.00476, 0.00491, 0.00494\}$.
5. **Theorem 7.8 (`scripts/test_carbon_ir1_mis_counterexample.c`, `clang -O2 -Wall -Wextra -lm`):**
   - *Direct RK4 ODE check of Stage 1 ($R_1 = 2^{20}$, $20000$ RK4 steps, $k \in \{8, 10, 12, 15\}$, $Y_0 \in \{-0.18, 0, 0.18\}$):* exact half-turn $(X(1), Y(1)) = (-X_0, -Y_0)$ verified to relative error $\le 2.12\times 10^{-8}$, with $a(\lambda)/X_0 \in [1.0679, 1.0767] < 1.31$ and $\max_{t\in[0,1]}|w_h(t)|/r_k \in [0.6204, 0.6230] < 1$ (zero overshoot across all scales) and end separation $|w_h(1/4)|/r_{k-1} = 1.2000$.
   - *Full 4-stage quadrature across $K_* \in \{4, 8, 12, 16\}$ (worst-case $M_0 = 2$, $f_{\sigma'}(x_1) - f_{\sigma'}(-x_1) \ge \operatorname{erf}(0.558) = 0.569965 > 0.5$):* Carbon's unsigned $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ scaled linearly as $1.281\times 10^{-4}\,K_* \ge \frac{K_*}{20000}$ ($\{0.000512, 0.001025, 0.001537, 0.002049\}$); the positive-part signed integral $\mathcal I_{\mathrm{r1}}^{\mathrm{mis, +}}(\mathcal K_*)$ scaled linearly as $5.287\times 10^{-6}\,K_* \ge \frac{K_*}{10^6}$ ($\{2.115, 4.230, 6.344, 8.458\}\times 10^{-5}$); and the exact signed Stage-2 integral cancelled to $\le 1.20\times 10^{-21}$.

---

### 7.12 Structural Diagnosis of $\omega_*^{(1/16)}(R)$ and Carbon's §8–§12 Program [HEURISTIC — 2026-11-26 19:55 EST]

Our investigation of Candidate (a) alongside Carbon's §§8–12 maps the exact landscape of the surviving targets and rules out eight natural shortcuts:
1. **Exact hierarchy of the three surviving Lagrangian targets:**
   - *Carbon §9.4 / Theorem 10.2's fixed-flow concentration integral* $\mathcal J_{\mathrm{conc}}(b, L)$: strongest target ($\mathcal J_{\mathrm{conc}}(b, L) \le C(1 + \log L) \implies M(\varepsilon) \ge c L/\log L$); survives Adversary 1, Adversary 2 (Proposition 7.5(3)), Carbon's four benchmark classes (Theorem 10.2), and multiscale superpositions of single-column sweeping bands (§7.11).
   - *Carbon Theorem 8.1's concentration-radius tail* $\eta_{\mathrm{conc}}^*(\Lambda)$: intermediate ($\mathcal J_{\mathrm{conc}} \le 4 + \int_1^L \eta_{\mathrm{conc}}^*(e^x)\,dx$), floored at $\Omega(\frac{\log\log\Lambda}{\log\Lambda})$ (capping at $L/(\log L)^2$).
   - *Our single-shift tail* $\omega_*^{(1/16)}(R)$ (Theorem 7.3 & Proposition 7.5; Carbon Theorem 11.1): strictly simplest to upper-bound ($\omega_*^{(1/16)}(1 + 12\Lambda) \le 2\eta_{\mathrm{conc}}^*(\Lambda)$), floored at $\Omega(\frac{\log\log R}{\log R})$ (capping at $\sqrt{L/\log L}$), and reduced by Carbon Proposition 11.3(1) to the ultra-fine regime $0 < |h| < \frac{8}{R}\sqrt{\frac{\log R}{\log\log R}}$.
2. **Eight closed shortcuts — including Carbon's unsigned Theorem 12.2 route:**
   - *Carbon's unsigned $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ and positive-part $\mathcal I_{\mathrm{r1}}^{\mathrm{mis, +}}(\mathcal K_*)$ (Theorem 12.2):* **Theorem 7.8** proves that an explicit unit-cost smooth flow (isochronous nested-ellipse $180^\circ$ flips + tiny linear tilt + rapidly oscillating vertical shear + finishing steady vertical shear) drives **both** $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) \ge \frac{K_*}{20000}$ and $\mathcal I_{\mathrm{r1}}^{\mathrm{mis, +}}(\mathcal K_*) \ge \frac{K_*}{10^6}$ on **every** admissible scale-stable block while $\alpha = |\Omega_{R, h}(b)| \to 0$, closing the unsigned and positive-part routes unconditionally.
   - *Single-time signed Crippa–De Lellis bounds:* Proposition 7.7(2) proves the scale-invariant bound $\Phi_{\rho, R} \le 12000\,c\,(1 + \log R)$, but Proposition 7.7(3a) shows the exact single-time signed dot-product supremum over measure-preserving bijections $T$ is already $\Theta(\log R)$ on a smooth vertical shear.
   - *Lagrangian time-integrated maximal functions:* Proposition 7.7(3b) shows $\int_0^1 \min(\frac{1}{\rho}, M_{\le 2 R\rho}(|D_x b(t)|)(X_t u))\,dt \ge \frac{1}{2\pi}\log R$ everywhere even on a unit-cost traveling-wave shear whose time-one map is an exact rigid translation.
   - *Carbon Theorem 10.1's Favard/coarea dichotomy and $\Lambda_{\mathrm{Jac}}$ level-set length:* closed by Proposition 7.6(2)'s periodic sawtooth shear and Carbon Theorem 11.2(2)'s fine comb.
   - *Earlier closed shortcuts:* single-ball Carbon (8.4)–(8.5) (Proposition 7.2), pointwise rank-2 mass $\iint|\lambda_2|$ (Carbon Theorem 9.3(2b)), cell log-perimeter $\mathcal P_\rho(t)$ (`sweeping-parallel-bands`), and direct singular-cylinder chaining (Bianchini–Bonicatto §11.2).
3. **What survives after Theorem 7.8 — the exact signed integral $\mathcal I_{\mathrm{r1}}^{\mathrm{mis, sgn}}(\mathcal K_*)$ and the Cooperman moving-disk test:**
   - Replacing the unsigned integrand in Carbon's (12.5) by the **exact signed** radial derivative $\frac{w_h\cdot\Delta b_{\sigma'}}{|w_h|^2}$ preserves Theorem 12.2(1)–(2) verbatim and cancels Stage 2 of Theorem 7.8 identically to $0$ on $S_k$. However, because $\int_{I_k(u)} \partial_t\log|w_h|\,dt = \ln 2$ identically, $\mathcal I_{\mathrm{r1}}^{\mathrm{mis, sgn}}(\mathcal K_*)$ is automatically pinned to $\alpha K_*\ln 2 \pm (\text{bracket}(12.4)\,c)$: bounding it below $\frac12\alpha K_*\ln 2$ cannot use a $K_*$-free estimate on the oscillation stage alone, and cannot rely on persistence of the shear direction $n(t, x)$ in time (since Carbon's spatial-only $\mathcal M_{\mathrm{sp}}(\sigma)$ incurs **zero** rank-2 mass or scale-stability cost when $b(t, x)$ switches rapidly in time between $V$ and $H$ shears, as in Adversary 1).
   - *Cooperman moving-disk test inside Carbon's spatial-only decomposition:* Evolving $D_t(\hat c) = \widetilde X_t^{(\sigma')}(B_\varrho(\hat c))$ by $b_{\sigma'}$ (as in Theorem 5.5) eliminates the sub-$\sigma'$ boundary error ($\frac{4\sigma'}{\delta} c$) and handles **arbitrary** rapid temporal switching of $n(t, x)$ on **both** aligned and misaligned near-rank-1 encounters via Cooperman's normal-leg cancellation ($44\,c$, zero $K_*$). However, isolating the residual $\widetilde E_{t, x} = D b_{\sigma'} - f_{t, x}\,e\otimes n$ on $B_{\tilde\sigma}(x)$ hits a sharp dilemma: averaging $b_{\sigma'}$ to a 1D shear at scale $\tilde\sigma$ incurs $\frac{\tilde\sigma}{\delta}\|\widetilde E\|_{L^1} \sim 2^{K_*}\|\widetilde E\|_{L^1}$ (re-introducing an exponential tower), whereas localizing the 1D shear to shell scale $r_k$ smears $r(t, w)$ by $4 r_k$ and destroys Cooperman's $\sqrt{d/r_k}$ summability while leaving $v_{\mathrm{err}}$ evaluated on $\partial D_t(\hat c)$. Resolving how to combine **sign cancellation** (to defeat Theorem 7.8) with **temporal direction-switching immunity** (to defeat Adversary 1) without losing $2^{K_*}$ on $\widetilde E_{t, x}$ is the exact mathematical crux of beating $\log^*(1/\varepsilon)$.

---

## 8. Unconditional $M(\varepsilon) \ge c\log\log(1/\varepsilon)$ and $\omega_*(R; 1) \le C/\log\log R$ via $\gamma$-Free SVD Decomposition and Decoupled Moving Disks (2026-11-26 20:30 EST)

Following the supervisor's two inputs — (1) checking whether the all-scales moving-disk / Hellinger mechanism of `refs/construct-notes.md` Theorem 8.2 & §8.3 transfers to smooth near-rank-1 fields to resolve the residual dilemma of §7.12 item 3, and (2) building on the signed-integral shift in `refs/carbon-notes.md` §13 (Theorems 13.1–13.2) — we resolve **both** scale-non-invariant obstructions identified in `refs/explicit-lower-bound.tex` §1.2 (the $\gamma^{-5/2}\sigma^{-2}$ rank-2 blowup and the $\sigma^{-1}$ partition-of-unity gluing blowup) simultaneously. This transfers Construct Theorem 8.2's temporal direction-switching immunity ($m_{\mathrm{sw}} = \infty$) to **all** smooth divergence-free flows and yields two unconditional breakthroughs:
- **Theorem 8.4 `[PROVED]`:** For **every** smooth divergence-free flow $b$ on $[0, 1]\times\mathbb T^2$ whose time-one map $\frac14$-mixes $A_1$ at scale $\varepsilon \in (0, \frac{1}{16})$,
  $$
  \operatorname{cost}(b) \ \ge\ \frac{1}{2.6\cdot 10^{10}}\log\log\frac{1}{\varepsilon} - 1,
  \qquad\text{and}\qquad
  \operatorname{cost}(b) \ \ge\ 10^{-15}\log\log\frac{1}{\varepsilon},
  $$
  unconditionally shattering the iterated-logarithm barrier $(\log^*(1/\varepsilon))^{1/48}$ of Theorem 2.5 (`refs/explicit-lower-bound.tex` Theorem 1).
- **Theorem 8.5 `[PROVED]`:** For **every** unit-cost smooth divergence-free flow ($\operatorname{cost}(b) \le 1$) and **every** $R \ge e^e$,
  $$
  \omega_*(R; 1) \ :=\ \sup_{\operatorname{cost}(b)\le 1,\ h\in\mathbb R^2\setminus\{0\}} \big|\Omega_{R, h}(b)\big| \ \le\ \frac{4\cdot 10^8}{\log\log R},
  $$
  unconditionally proving $\omega_*(R; 1) \to 0$ with an explicit quantitative decay rate.

The proof rests on three new mechanisms:
1. **$\gamma$-free $SO(2)$ traceless normal form & Local Decomposition Lemma (Lemma 8.2):** Every traceless unit $2\times 2$ matrix $U$ has an exact $SO(2)$-frame $O^T U O = \begin{pmatrix} 0 & \sigma_1 s_1 \\ \sigma_2 s_2 & 0 \end{pmatrix}$ ($s_1 \ge s_2 \ge 0$, $\sigma_1, \sigma_2 \in \{\pm 1\}$). Applying `refs/explicit-lower-bound.tex` Proposition~\ref{prop:rank2} to the scaled complex potential $\psi := \sigma_2 V_2 - i\sigma_1\frac{s_2}{s_1} V_1$ bounds **$s_2 f$ directly** on a Euclidean disk $B_{2r}$ with **universal constant $1$ and zero $\gamma$-dependence** (completely eliminating the determinant cutoff $\gamma$, the conjugation matrix $P$, and the $\gamma^{-5/2}$ blowup!). Inverting $\partial_{\bar z}$ on $V_2$ and exploiting the exact identity $\partial_2(\overline{\mathcal K}*h) = i\partial_1(\overline{\mathcal K}*h) - 2i h$ splits $v = v_{\mathrm{sh}} + v_{\mathrm{bd}} + v_{\mathrm{err}}$ locally into an exact 1D shear, an exact divergence-free field with $\|D v_{\mathrm{bd}}\|_{L^\infty} \le 2600\,m/r^2$, and an $L^1$/$L^\infty$-controlled remainder with no singular integral in $V_1^{\mathrm{err}}$.
2. **Scale-invariant $L^\infty$ Beurling–Ahlfors interpolation (Lemma 8.1):** $\|T g\|_{L^\infty(\mathbb C)} \le 5\,\|\nabla g\|_{L^\infty}^{2/3}\|g\|_{L^1}^{1/3}$ controls the glued partition-of-unity remainder in $L^\infty$ at scale $\sigma'$, multiplying the alignment error only by $(\rho/\sigma')^2 \sim R_b^2$ (completely independent of $\rho$ and $\sigma$!).
3. **Decoupled moving-disk flow + 6-line Vitali lower bound (Proposition 8.3 & Theorem 8.4):** Evolving $X_t(u)$ by the true flow $b$ while evolving the reference disks $D_t(\hat c) := \widetilde X_t(B_\rho(\hat c))$ by a piecewise-frozen-in-time, $C^\infty$-in-space glued divergence-free approximation $v_*^{(N)} = \nabla^\perp(\sum_i \chi_i \psi_i)$ keeps the remainder $b - v_*$ strictly on the interior point $z = X_t(u)$ (avoiding slit-tip focusing on $\partial D_t(\hat c)$), preserves Construct Theorem 8.2's complete immunity to arbitrary temporal direction switching ($m_{\mathrm{sw}} = \infty$, no time smoothing $\tau$!), cancels the $\rho^{-2}$ factor in $\|D v_i^{\mathrm{bd}}\|_{L^\infty}$ against the tile area $|Q_i| = 4\rho^2$, and still forces $\mathcal E(1) \ge \frac{1}{260}\log R_b$ by a 6-line Vitali covering argument (Theorem 8.4) and $2\mathcal E(1) \ge \frac34\alpha\log R_b$ by two-disk disjointness (Theorem 8.5).

---

### 8.1 Scale-Invariant $L^\infty$ Interpolation for the Conjugate Beurling–Ahlfors Transform [PROVED — 2026-11-26 20:30 EST]

**Lemma 8.1 (Scale-invariant $L^\infty$ interpolation for $T$).** *Let $\mathcal K(z) := \frac{1}{\pi\bar z}$ and $T g := \mathcal K * \partial_{\bar z} g$ be the conjugate Beurling–Ahlfors transform of `refs/explicit-lower-bound.tex` Lemma~\ref{lem:beurling}.*
1. *For every compactly supported Lipschitz function $g : \mathbb R^2 \to \mathbb R^d$ with Lipschitz constant $L := \operatorname{Lip}(g)$,*
   $$
   \|g\|_{L^\infty(\mathbb R^2)} \ \le\ \frac{3}{2}\,L^{2/3}\,\|g\|_{L^1(\mathbb R^2)}^{1/3}.
   \tag{8.1}
   $$
2. *For every $g \in C_c^\infty(\mathbb C)$ with $\|\nabla g\|_{L^\infty} := \sup_{z\in\mathbb C}\big(|\partial_1 g(z)|^2 + |\partial_2 g(z)|^2\big)^{1/2}$,*
   $$
   \|T g\|_{L^\infty(\mathbb C)} \ \le\ 5\,\|\nabla g\|_{L^\infty}^{2/3}\,\|g\|_{L^1(\mathbb C)}^{1/3}.
   \tag{8.2}
   $$

*Proof.* If $g \equiv 0$, both bounds are trivial; assume $A := \|g\|_{L^\infty} > 0$, $I := \|g\|_{L^1} > 0$, and $L > 0$, and set $B := L^{2/3} I^{1/3}$.

*Part 1.* Pick $z_0 \in \mathbb R^2$ with $|g(z_0)| = A$. For every $z \in B_{A/(2L)}(z_0)$, $|g(z)| \ge A - L|z - z_0| \ge \frac{A}{2}$. Integrating over $B_{A/(2L)}(z_0)$ gives $I \ge \frac{A}{2}\cdot\pi\big(\frac{A}{2L}\big)^2 = \frac{\pi A^3}{8 L^2}$, so $A \le \big(\frac{8}{\pi}\big)^{1/3} B < 1.37\,B < \frac{3}{2} B$, proving (8.1).

*Part 2.* Note $\operatorname{Lip}(g) \le L := \|\nabla g\|_{L^\infty}$, so $A \le 1.37\,B$ by Part 1. Fix $z \in \mathbb C$. Integrating by parts on $\Omega_\epsilon := \{\zeta \in \mathbb C : |\zeta - z| > \epsilon\}$ using $\partial_{\bar\zeta}\big((\bar z - \bar\zeta)^{-1}\big) = (\bar z - \bar\zeta)^{-2}$ and the divergence theorem (with outward unit normal $-\frac{\zeta - z}{\epsilon} = -e^{i\theta}$ on $|\zeta - z| = \epsilon$),
$$
\int_{\Omega_\epsilon} \frac{\partial_{\bar\zeta} g(\zeta)}{\pi(\bar z - \bar\zeta)}\,d\zeta
= -\frac{1}{\pi}\int_{\Omega_\epsilon} \frac{g(\zeta)}{(\bar z - \bar\zeta)^2}\,d\zeta
+ \frac{1}{2\pi}\int_0^{2\pi} e^{2i\theta}\,g(z + \epsilon e^{i\theta})\,d\theta.
$$
As $\epsilon \downarrow 0$, the boundary integral tends to $\frac{g(z)}{2\pi}\int_0^{2\pi} e^{2i\theta}\,d\theta = 0$, giving the exact principal-value formula $T g(z) = -\frac{1}{\pi}\lim_{\epsilon\downarrow 0}\int_{\Omega_\epsilon} g(\zeta)(\bar z - \bar\zeta)^{-2}\,d\zeta$. Put $r_0 := A/L > 0$ and $r_1 := \max(r_0,\, \sqrt{I/A})$, noting $\frac{r_1}{r_0} = \max\big(1,\, (B/A)^{3/2}\big)$. Splitting $\Omega_\epsilon$ at $r_0$ and $r_1$:
- *Inner disk ($\epsilon < |\zeta - z| < r_0$):* Since $\int_{\epsilon < |\zeta - z| < r_0} (\bar z - \bar\zeta)^{-2}\,d\zeta = 0$ by angular symmetry, subtracting $g(z)$ and using $|g(\zeta) - g(z)| \le L|\zeta - z|$ gives magnitude $\le \frac{1}{\pi}\int_0^{r_0}\frac{L}{s}\cdot 2\pi s\,ds = 2 L r_0 = 2 A$.
- *Middle annulus ($r_0 \le |\zeta - z| < r_1$):* Using $|g(\zeta)| \le A$ gives magnitude $\le \frac{A}{\pi}\int_{r_0}^{r_1}\frac{2\pi s}{s^2}\,ds = 2 A\log\frac{r_1}{r_0} = 3 A\log^+\frac{B}{A}$.
- *Outer region ($|\zeta - z| \ge r_1$):* Since $r_1^2 \ge I/A$, $|\bar z - \bar\zeta|^{-2} \le A/I$, giving magnitude $\le \frac{A}{\pi I}\int_{\mathbb C}|g| = \frac{A}{\pi}$.

Summing all three and using $t\log^+(1/t) \le e^{-1}$ for $t = A/B > 0$ yields
$$
|T g(z)| \ \le\ \left(2 + \frac{1}{\pi}\right) A + 3 A\log^+\frac{B}{A}
\ \le\ \left(2 + \frac{1}{\pi}\right)(1.37\,B) + \frac{3}{e}\,B \ <\ 4.3\,B \ <\ 5\,B,
$$
proving (8.2). $\square$

---

### 8.2 $\gamma$-Free $SO(2)$ Normal Form and Local Decomposition Lemma [PROVED — 2026-11-26 20:30 EST]

**Lemma 8.2 ($\gamma$-free local decomposition of smooth divergence-free fields).** *Let $r > 0$, $y_0 \in \mathbb R^2$, and let $v \in C^\infty(\overline{B_{2r}(y_0)}; \mathbb R^2)$ satisfy $\operatorname{div} v \equiv 0$. Let $U \in \mathbb R^{2\times 2}$ satisfy $\operatorname{tr} U = 0$ and $|U|_F = 1$ (with no lower bound on $|\det U|$). Define $f(z) := \langle D v(z), U\rangle_+ \ge 0$, $E(z) := D v(z) - f(z)\,U$, $m := \int_{B_{2r}(y_0)} |D v|_F$, and $\nu := \int_{B_{2r}(y_0)} |E|_F \le m$. Then there exist a positively oriented orthonormal frame $\{e, n\}$ ($n = e^\perp$) and, on the rotated square $Q := y_0 + \{x_1 e + x_2 n : |x_1|, |x_2| \le r/8\} \subset B_{r/4}(y_0)$, smooth vector fields $v_{\mathrm{sh}}, v_{\mathrm{bd}}, v_{\mathrm{err}} \in C^\infty(Q; \mathbb R^2)$ such that $v = v_{\mathrm{sh}} + v_{\mathrm{bd}} + v_{\mathrm{err}}$ on $Q$ and:*
1. *(Exact 1D shear)* $v_{\mathrm{sh}}(z) = g_{\mathrm{sh}}\big((z - y_0)\cdot n\big)\,e$ *(so $\operatorname{div} v_{\mathrm{sh}} \equiv 0$) with $\int_Q |D v_{\mathrm{sh}}|_F \le 126\,m$;*
2. *(Exact divergence-free bounded-gradient part, no $\gamma$)* $\operatorname{div} v_{\mathrm{bd}} \equiv 0$ *on $Q$ and*
   $$
   \|D v_{\mathrm{bd}}\|_{L^\infty(Q)} \ \le\ \frac{2600\,m}{r^2};
   \tag{8.3}
   $$
3. *(Remainder in $L^1(Q)$ and $L^\infty(Q)$, no $\gamma$)*
   $$
   \|v_{\mathrm{err}}\|_{L^1(Q)} \ \le\ 365\,r\,\nu\left(1 + \log^+\frac{m}{\nu}\right)
   \tag{8.4}
   $$
   *(interpreted as $0$ when $\nu = 0$), and whenever $v$ satisfies $\|D v\|_{L^\infty(B_{2r}(y_0))} \le A_0$ and $\sup_{B_{2r}(y_0)}(|\partial_1 D v|_F^2 + |\partial_2 D v|_F^2)^{1/2} \le L_0$,*
   $$
   \|v_{\mathrm{err}}\|_{L^\infty(Q)} \ \le\ 5\,r\left(\frac{5}{2}\left(\frac{3 A_0}{r} + L_0\right)^{2/3} + \frac{3}{2}\left(\frac{3 A_0}{r} + 2 L_0\right)^{2/3}\right)\nu^{1/3}.
   \tag{8.4b}
   $$

*Proof.*
**Step 1 (Exact $SO(2)$ traceless normal form).** Write $U = \begin{pmatrix} a & b \\ c & -a \end{pmatrix}$ ($2 a^2 + b^2 + c^2 = 1$). The continuous function $q(\theta) := e_\theta^T U e_\theta = a\cos(2\theta) + \frac{b + c}{2}\sin(2\theta)$ satisfies $q(\theta + \frac{\pi}{2}) = -q(\theta)$, so $q(\theta_0) = 0$ for some $\theta_0 \in [0, \frac{\pi}{2})$. Setting $O := [e_{\theta_0}, e_{\theta_0}^\perp] \in SO(2)$ gives $O^T U O = \begin{pmatrix} 0 & B \\ C & 0 \end{pmatrix}$ with $B^2 + C^2 = 1$. If $|C| > |B|$, post-multiply $O$ by $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in SO(2)$ (mapping $(B, C) \mapsto (-C, -B)$). Put $e := O e_1$, $n := O e_2 = e^\perp$, $s_1 := |B| \in [2^{-1/2}, 1]$, $s_2 := |C| \in [0, s_1]$, $\sigma_1 := \operatorname{sign}(B) \in \{\pm 1\}$, and $\sigma_2 := \operatorname{sign}(C) \in \{\pm 1\}$ (with $\operatorname{sign}(0) := +1$). Then
$$
O^T U O \ =\ \begin{pmatrix} 0 & \sigma_1 s_1 \\ \sigma_2 s_2 & 0 \end{pmatrix}, \qquad s_1 \ge s_2 \ge 0,\quad s_1^2 + s_2^2 = 1,\quad \sigma_1, \sigma_2 \in \{\pm 1\}.
$$
Switch to rotated coordinates $x = (x_1, x_2) \in B_{2r}(0)$ with $z = y_0 + x_1 e + x_2 n$, and put $V_1(x) := v(z)\cdot e$, $V_2(x) := v(z)\cdot n$, $E_{jk}(x) := (O^T E(z) O)_{jk}$ ($\sum_{j,k} E_{jk}^2 = |E(z)|_F^2$). Then $D_x V = f\begin{pmatrix} 0 & \sigma_1 s_1 \\ \sigma_2 s_2 & 0 \end{pmatrix} + E_{\mathrm{rot}}$ on $B_{2r}(0)$, i.e.,
$$
\partial_1 V_1 = E_{11}, \qquad \partial_2 V_1 = \sigma_1 s_1 f + E_{12}, \qquad \partial_1 V_2 = \sigma_2 s_2 f + E_{21}, \qquad \partial_2 V_2 = E_{22}.
\tag{8.5}
$$

**Step 2 ($\gamma$-free Cauchy–Riemann reduction for $s_2 f$).** Define the smooth complex function $\psi := \sigma_2 V_2 - i\sigma_1\frac{s_2}{s_1} V_1 \in C^\infty(\overline{B_{2r}(0)}; \mathbb C)$ (well-defined since $s_1 \ge 2^{-1/2}$). By (8.5),
$$
\partial_1\psi = s_2 f + \sigma_2 E_{21} - i\sigma_1\frac{s_2}{s_1} E_{11},
\qquad
i\partial_2\psi = s_2 f + \sigma_1\frac{s_2}{s_1} E_{12} + i\sigma_2 E_{22}.
$$
Hence $\partial_{\bar z}\psi = \frac12(\partial_1\psi + i\partial_2\psi) = s_2 f + \widetilde E_1$ and $\partial_z\psi = \frac12(\partial_1\psi - i\partial_2\psi) = \widetilde E_2$ on $B_{2r}(0)$, where
$$
\widetilde E_1 := \frac12\Big(\sigma_2 E_{21} + \sigma_1\frac{s_2}{s_1} E_{12}\Big) + \frac{i}{2}\Big(\sigma_2 E_{22} - \sigma_1\frac{s_2}{s_1} E_{11}\Big),
\qquad
\widetilde E_2 := \frac12\Big(\sigma_2 E_{21} - \sigma_1\frac{s_2}{s_1} E_{12}\Big) - \frac{i}{2}\Big(\sigma_2 E_{22} + \sigma_1\frac{s_2}{s_1} E_{11}\Big).
$$
Since $s_2/s_1 \le 1$, direct expansion gives $|\widetilde E_1|^2 + |\widetilde E_2|^2 = \frac12\big(E_{21}^2 + E_{22}^2 + \frac{s_2^2}{s_1^2}(E_{11}^2 + E_{12}^2)\big) \le \frac12 |E|_F^2$, so $|\widetilde E_1| + |\widetilde E_2| \le |E|_F$ and $|\widetilde E_1|, |\widetilde E_2| \le 2^{-1/2}|E|_F$. Crucially, $\widetilde E_2 = \partial_z\psi$ is smooth on $B_{2r}(0)$ with $|\nabla\widetilde E_2| \le 2^{-1/2}(|\partial_1 D v|_F^2 + |\partial_2 D v|_F^2)^{1/2} \le L_0$ (applying the same identity to $\partial_j D_x V$).

Apply `refs/explicit-lower-bound.tex` Proposition~\ref{prop:rank2} (lines 190–210) to $\hat\psi(\xi) := r^{-1}\psi(r\xi)$ on $B_2(0)$, using its radial cutoff $\chi \in C_c^\infty(B_2(0))$ ($\chi \equiv 1$ on $B_{3/2}(0)$, $|\nabla\chi| \le 3$, $|\partial_\xi\chi|, |\partial_{\bar\xi}\chi| \le \frac32$). Writing $\hat m := r^{-2}\int_{B_{2r}} s_2 f \le r^{-2} m$ and $\hat\nu := r^{-2}\int_{B_{2r}}(|\widetilde E_1| + |\widetilde E_2|) \le r^{-2}\nu \le r^{-2} m$, we obtain the smooth real function $\phi_2(x) := \operatorname{Re}\hat\Phi(r^{-1} x)$ on $B_r(0)$, where $\hat\Phi := \mathcal K * \big[(\partial_\xi\chi)(s_2 f(r\cdot) + \widetilde E_1(r\cdot)) - (\partial_{\bar\xi}\chi)\widetilde E_2(r\cdot)\big]$. Since the convolved density is supported in $B_2\setminus B_{3/2}$ and has $L^1$ norm $\le \frac32(\hat m + \hat\nu) \le 3 m / r^2$, while for $\xi \in B_1$ and $\eta \in B_2\setminus B_{3/2}$ we have $|\xi - \eta| \ge \frac12$ and $|\mathcal K(\xi-\eta)| \le \frac{2}{\pi}$, $|\partial_j\mathcal K(\xi-\eta)| \le \frac{4}{\pi}$, $|\partial_{jk}\mathcal K(\xi-\eta)| \le \frac{16}{\pi}$, rescaling to $B_r(0)$ yields:
$$
\|\phi_2\|_{L^\infty(B_r)} \le \frac{2 m}{r^2},
\qquad
\|\partial_j\phi_2\|_{L^\infty(B_r)} \le \frac{4 m}{r^3},
\qquad
\|\partial_{jk}\phi_2\|_{L^\infty(B_r)} \le \frac{16 m}{r^4}.
\tag{8.6}
$$
Moreover, by `refs/explicit-lower-bound.tex` (lines 195 & 208) and the scale invariance of $T$ (with $\chi_r(x) := \chi(x/r) \in C_c^\infty(B_{2r}(0))$):
$$
\int_{B_{r/2}(0)} |s_2 f - \phi_2|\,dx \ \le\ 145\,\nu\left(1 + \log^+\frac{m}{\nu}\right),
\qquad
s_2 f - \phi_2 \ =\ \operatorname{Re}\big(T(\chi_r\widetilde E_2)\big) - \operatorname{Re}(\widetilde E_1) \quad\text{on } B_r(0).
\tag{8.7}
$$

**Step 3 (Exact reconstruction of $V_2 = V_2^{\mathrm{bd}} + V_2^{\mathrm{err}}$ on $B_{r/4}(0)$).** Let $u_1 := 40\,\mathbf 1_{[-1/80, 1/80]}$, let $u_2 \in C_c^\infty((-1/80, 1/80); [0, \infty))$ be a smooth probability density, and define $\eta_0 := \mathbf 1_{(-\infty, 7/16]} * u_1 * u_1 * u_2 \in C^\infty(\mathbb R; [0, 1])$. Then $\eta_0 \equiv 1$ on $(-\infty, \frac25] \supset (-\infty, \frac38]$, $\eta_0 \equiv 0$ on $[\frac{19}{40}, \infty) \supset [\frac12, \infty)$, $|\eta_0'| \le \|u_1\|_{L^\infty} = 40$, and $|\eta_0''| = |\delta_{7/16} * (40\delta_{-1/80} - 40\delta_{1/80}) * u_1 * u_2| \le 40\cdot 40 = 1600$. Setting $\zeta_0(x) := \eta_0(|x|) \in C_c^\infty(B_{1/2}(0))$ gives $\zeta_0 \equiv 1$ on $B_{3/8}(0)$, $|\partial_j\zeta_0| \le 40$, $|\partial_{\bar z}\zeta_0| = \frac12|\nabla\zeta_0| \le 20$, and $|\partial_{jk}\zeta_0| \le \max(|\eta_0''|, |\eta_0'|/|x|) \le 1600$ (as the eigenvalues of the symmetric matrix $D^2\zeta_0$ are $\eta_0''(|x|)$ and $\eta_0'(|x|)/|x|$). Put $\zeta(x) := \zeta_0(x/r) \in C_c^\infty(B_{r/2}(0))$ and $\bar V_2 := \fint_{B_{r/2}(0)} V_2$.

By (8.5), $\partial_{\bar z} V_2 = \frac12(\partial_1 V_2 + i\partial_2 V_2) = \frac{\sigma_2}{2}\phi_2 + \frac12(\widetilde E_{21} + i\widetilde E_{22})$ on $B_r(0)$, where $\widetilde E_{21} := \sigma_2(s_2 f - \phi_2) + E_{21}$ and $\widetilde E_{22} := E_{22}$. Define $h := \zeta\cdot\frac12(\widetilde E_{21} + i\widetilde E_{22}) = \zeta(\partial_{\bar z} V_2 - \frac{\sigma_2}{2}\phi_2) \in C_c^\infty(B_{r/2}(0))$, noting $h$ is genuinely $C_c^\infty$ because $V_2$ and $\phi_2$ are smooth on $B_r(0)$. Taking the complex conjugate of `refs/explicit-lower-bound.tex` Lemma~\ref{lem:beurling}(i) gives $\overline{\mathcal K} * \partial_{\bar z} w = w$ for all $w \in C_c^\infty(\mathbb C)$, where $\overline{\mathcal K}(z) := \frac{1}{\pi z}$. Applying this to $w := \zeta(V_2 - \bar V_2) \in C_c^\infty(B_{r/2}(0))$ and taking real parts yields, for every $x \in B_{r/4}(0)$ (where $\zeta(x) = 1$), $V_2(x) = V_2^{\mathrm{bd}}(x) + V_2^{\mathrm{err}}(x)$ with
$$
V_2^{\mathrm{bd}} := \bar V_2 + \operatorname{Re} W^{(1)} + \operatorname{Re} W^{(2)},
\qquad
V_2^{\mathrm{err}} := \operatorname{Re} u,
$$
where $W^{(1)} := \overline{\mathcal K} * [(\partial_{\bar z}\zeta)(V_2 - \bar V_2)]$, $W^{(2)} := \overline{\mathcal K} * (\frac{\sigma_2}{2}\zeta\phi_2)$, and $u := \overline{\mathcal K} * h \in C^\infty(\mathbb C)$.

We bound $D V_2^{\mathrm{bd}}$ and $D^2 V_2^{\mathrm{bd}}$ on $B_{r/4}(0)$:
- *Elementary convex $L^1$ Poincaré inequality on $B_R$:* For any mean-zero $q \in C^1(\overline{B_R})$, $|q(x)| \le \frac{2R}{|B_R|}\int_{B_R}\int_0^1 |\nabla q((1-s)x + s w)|\,ds\,dw$; integrating over $x \in B_R$ and changing variables $y = (1-s)x + sw$ in $x$ for $s\in[0,\frac12]$ (Jacobian $(1-s)^{-2}$, $\int_0^{1/2}(1-s)^{-2}\,ds = 1$) and in $w$ for $s\in[\frac12, 1]$ ($\int_{1/2}^1 s^{-2}\,ds = 1$) yields $\|q\|_{L^1(B_R)} \le 4 R\|\nabla q\|_{L^1(B_R)}$. Thus $\|V_2 - \bar V_2\|_{L^1(B_{r/2})} \le 2 r m$.
- *$W^{(1)}$:* Since $\operatorname{supp}(\partial_{\bar z}\zeta) \subset B_{r/2}\setminus B_{3r/8}$, for $x \in B_{r/4}$ and $w \in \operatorname{supp}(\partial_{\bar z}\zeta)$ we have $|x - w| \ge r/8$, so $|\partial_j\overline{\mathcal K}(x - w)| \le \frac{64}{\pi r^2}$ and $|\partial_{jk}\overline{\mathcal K}(x - w)| \le \frac{1024}{\pi r^3}$. Using $|\partial_{\bar z}\zeta| \le 20/r$ gives $|\partial_j W^{(1)}| \le \frac{64}{\pi r^2}\cdot\frac{20}{r}\cdot 2r m < \frac{820\,m}{r^2}$ and $|\partial_{jk} W^{(1)}| \le \frac{1024}{\pi r^3}\cdot\frac{20}{r}\cdot 2r m < \frac{13100\,m}{r^3}$.
- *$W^{(2)}$:* By (8.6) and the bounds on $\zeta$, $g_0 := \frac{\sigma_2}{2}\zeta\phi_2 \in C_c^\infty(B_{r/2})$ satisfies $|\partial_j g_0| \le \frac12(\frac{40\cdot 2 + 4}{r^3})m = \frac{42\,m}{r^3}$ and $|\partial_{jk} g_0| \le \frac12(\frac{1600\cdot 2 + 2\cdot 40\cdot 4 + 16}{r^4})m = \frac{1768\,m}{r^4}$. Since $\nabla^k W^{(2)} = \overline{\mathcal K} * \nabla^k g_0$ and $|x - w| < \frac34 r$ for $x \in B_{r/4}, w \in B_{r/2}$ (with $\int_{B_{3r/4}}|\overline{\mathcal K}| = \frac32 r$), we obtain $|\partial_j W^{(2)}| \le \frac{63\,m}{r^2}$ and $|\partial_{jk} W^{(2)}| \le \frac{2652\,m}{r^3}$.

Combining $W^{(1)}$ and $W^{(2)}$ gives, on $B_{r/4}(0)$,
$$
|\partial_j V_2^{\mathrm{bd}}| \ <\ \frac{900\,m}{r^2},
\qquad
|\partial_{jk} V_2^{\mathrm{bd}}| \ <\ \frac{15800\,m}{r^3}.
\tag{8.8}
$$

**Step 4 (Exact divergence-free reconstruction of $V_1 = V_1^{\mathrm{sh}} + V_1^{\mathrm{bd}} + V_1^{\mathrm{err}}$ on $Q = [-a, a]^2$, $a := r/8$).** Define on $Q \subset B_{r/4}(0)$:
$$
V_1^{\mathrm{bd}}(x_1, x_2) := -\int_0^{x_1} \partial_2 V_2^{\mathrm{bd}}(t, x_2)\,dt,
\qquad
V_1^{\mathrm{sh}}(x_2) := \frac{1}{2a}\int_{-a}^a \big(V_1 - V_1^{\mathrm{bd}}\big)(s, x_2)\,ds,
\qquad
V_1^{\mathrm{err}} := V_1 - V_1^{\mathrm{sh}} - V_1^{\mathrm{bd}},
$$
and rotate back to $v_{\mathrm{sh}} := V_1^{\mathrm{sh}}\,e$, $v_{\mathrm{bd}} := V_1^{\mathrm{bd}}\,e + V_2^{\mathrm{bd}}\,n$, $v_{\mathrm{err}} := V_1^{\mathrm{err}}\,e + V_2^{\mathrm{err}}\,n$. By construction, $\operatorname{div} v_{\mathrm{bd}} = \partial_1 V_1^{\mathrm{bd}} + \partial_2 V_2^{\mathrm{bd}} \equiv 0$. By (8.8), $|\partial_1 V_1^{\mathrm{bd}}| = |\partial_2 V_2^{\mathrm{bd}}| < \frac{900\,m}{r^2}$ and $|\partial_2 V_1^{\mathrm{bd}}| \le a\cdot\frac{15800\,m}{r^3} < \frac{2000\,m}{r^2}$ on $Q$, giving $\|D v_{\mathrm{bd}}\|_{L^\infty(Q)} \le \sqrt{3\cdot 900^2 + 2000^2}\,\frac{m}{r^2} < \frac{2600\,m}{r^2}$, which proves (8.3). Differentiating $V_1^{\mathrm{sh}}$ yields $\int_Q |D v_{\mathrm{sh}}|_F \le \int_Q(|\partial_2 V_1| + |\partial_2 V_1^{\mathrm{bd}}|) \le m + (2a)^2\frac{2000\,m}{r^2} = 126\,m$, proving Claim 1.

To bound $V_1^{\mathrm{err}}$ with no singular integral, use $\operatorname{div} V = \operatorname{div} V^{\mathrm{bd}} = 0$, which gives $\partial_1(V_1 - V_1^{\mathrm{bd}}) = -\partial_2(V_2 - V_2^{\mathrm{bd}}) = -\partial_2 V_2^{\mathrm{err}} = -\operatorname{Re}(\partial_2 u)$. Since $u = \overline{\mathcal K} * h$ satisfies $\partial_{\bar z} u = \frac12(\partial_1 u + i\partial_2 u) = h$ pointwise on $\mathbb C$, multiplying by $-i$ gives the exact identity $\partial_2 u = i\partial_1 u - 2i h$. Integrating in $x_1$ from $s$ to $x_1$, taking minus the real part, and averaging over $s \in [-a, a]$ gives
$$
V_1^{\mathrm{err}}(x_1, x_2)
\ =\ \operatorname{Im} u(x_1, x_2) - \frac{1}{2a}\int_{-a}^a \operatorname{Im} u(s, x_2)\,ds - \frac{1}{a}\int_{-a}^a \int_s^{x_1} \operatorname{Im} h(t, x_2)\,dt\,ds.
\tag{8.9}
$$
Since $h$ is supported in $B_{r/2}(0)$ and $|x - w| < \frac34 r$ for $x \in Q, w \in B_{r/2}(0)$ ($\int_{B_{3r/4}}|\overline{\mathcal K}| = \frac32 r$), Young's inequality gives $\|u\|_{L^1(Q)} \le \frac32 r\|h\|_{L^1(B_{r/2})}$ and $\|u\|_{L^\infty(Q)} \le \frac32 r\|h\|_{L^\infty(B_{r/2})}$. For the double-integral term in (8.9), in $L^\infty$ we have $\frac{1}{a}\int_{-a}^a |x_1 - s|\,ds = a + \frac{x_1^2}{a} \le 2a = \frac{r}{4}$, while in $L^1$ Tonelli gives $\int_{-a}^a\big|\frac{1}{a}\int_{-a}^a\int_s^{x_1}\operatorname{Im} h(t, x_2)\,dt\,ds\big|\,dx_1 \le \int_{-a}^a |h(t, x_2)|\,\frac{2(a^2 - t^2)}{a}\,dt \le 2a\int_{-a}^a |h(t, x_2)|\,dt$; together with $V_2^{\mathrm{err}} = \operatorname{Re} u$ this yields
$$
\|v_{\mathrm{err}}\|_{L^1(Q)} \ \le\ 3\|u\|_{L^1(Q)} + 2a\|h\|_{L^1(Q)} \ \le\ 5 r\,\|h\|_{L^1(B_{r/2})},
\qquad
\|v_{\mathrm{err}}\|_{L^\infty(Q)} \ \le\ 3\|u\|_{L^\infty(Q)} + 2a\|h\|_{L^\infty(Q)} \ \le\ 5 r\,\|h\|_{L^\infty(B_{r/2})}.
$$
Since $|h| \le \frac12(|s_2 f - \phi_2| + |E|_F)$, (8.7) gives $\|h\|_{L^1(B_{r/2})} \le \frac12(1 + 145)\nu(1 + \log^+\frac{m}{\nu}) = 73\,\nu(1 + \log^+\frac{m}{\nu})$, yielding $\|v_{\mathrm{err}}\|_{L^1(Q)} \le 365\,r\,\nu(1 + \log^+\frac{m}{\nu})$ and proving (8.4). Finally, on $B_{r/2}(0)$ (where $\chi_r \equiv 1$), (8.7) and $|\widetilde E_1| \le |E|_F$ give $|h| \le \frac12|T(\chi_r\widetilde E_2)| + |\chi_r E|_F$. Here $g_2 := \chi_r\widetilde E_2 \in C_c^\infty(B_{2r})$ satisfies $\|g_2\|_{L^1} \le \nu$ and $\|\nabla g_2\|_{L^\infty} \le \frac{3 A_0}{r} + L_0$, while $g_E := \chi_r E$ is compactly supported Lipschitz with $\|g_E\|_{L^1} \le \nu$ and $\operatorname{Lip}(g_E) \le \frac{3 A_0}{r} + 2 L_0$ (as $A \mapsto A - \langle A, U\rangle_+ U$ is $2$-Lipschitz). Applying Lemma 8.1 to $g_2$ and $g_E$ gives $\|h\|_{L^\infty(B_{r/2})} \le \big(\frac52(\frac{3 A_0}{r} + L_0)^{2/3} + \frac32(\frac{3 A_0}{r} + 2 L_0)^{2/3}\big)\nu^{1/3}$, and multiplying by $5 r$ proves (8.4b). $\square$

---

### 8.3 Scale-Invariant Single-Band Decoupled Moving-Disk Inequality [PROVED — 2026-11-26 20:30 EST]

We now fix an explicit compactly supported smoothing kernel $\varphi$ and partition of unity $\theta$ with elementary analytic derivative bounds, build a geometric ladder of $J$ bands with **constant scale ratio** (no tower!), and prove a scale-invariant single-band energy bound for the decoupled moving-disk functional.

**Explicit bump functions.**
1. *Radial smoothing kernel $\varphi \in C_c^\infty(B_1(0))$:* Pick a nonzero $\psi_1 \in C_c^\infty((\frac18, \frac14); [0, \infty))$ and define the radial nonincreasing density $\beta_0(x) := c_0\int_{|x|}^{1/4}\psi_1(t)\,dt\cdot\mathbf 1_{B_{1/4}(0)}(x)$ normalized by $\int_{B_{1/4}}\beta_0 = 1$. Since $\beta_0$ is constant on $B_{1/8}(0)$ and nonincreasing, $\pi(\frac18)^2\beta_0(0) \le 1 \implies \beta_0(0) \le \frac{64}{\pi}$, and integrating by parts gives $\int_{B_{1/4}}|\nabla\beta_0| = \int_0^{1/4}(-\beta_0'(s))2\pi s\,ds = 2\pi\int_0^{1/4}\beta_0(s)\,ds \le \frac{\pi}{2}\beta_0(0) \le 32$. Set $\varphi := \frac{16}{9\pi}\mathbf 1_{B_{3/4}(0)} * \beta_0 \in C_c^\infty(B_1(0))$. Then $\varphi \ge 0$, $\int_{\mathbb R^2}\varphi = 1$, $\varphi \equiv \frac{16}{9\pi} > \frac12$ on $B_{1/2}(0)$, $\|\varphi\|_{L^\infty} = \frac{16}{9\pi} < 1$, and $\|\,|\nabla\varphi|\,\|_{L^\infty} \le \frac{16}{9\pi}\cdot 32 < 20$. For $s > 0$, put $\varphi_s(x) := s^{-2}\varphi(x/s)$.
2. *1D partition of unity $\theta \in C_c^\infty((-1, 1))$:* Let $w_1 := 6\,\mathbf 1_{[-1/12, 1/12]}$ and let $w_2 \in C_c^\infty((-1/12, 1/12); [0, \infty))$ be a smooth probability density; set $\theta := \mathbf 1_{[-1/2, 1/2]} * w_1 * w_1 * w_2 \in C_c^\infty((-\frac34, \frac34); [0, 1])$. Then $\sum_{k\in\mathbb Z}\theta(t - k) \equiv 1$, $\int_{\mathbb R}\theta = 1$, $|\theta'| \le \|w_1\|_{L^\infty} = 6$, and $|\theta''| \le \|(6\delta_{-1/12} - 6\delta_{1/12})*w_1\|_{L^\infty} = 36$.

**Proposition 8.3 (Scale-invariant single-band decoupled moving-disk energy bound).** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$, $\int_{\mathbb T^2} b(t, x)\,dx \equiv 0$, and $\operatorname{cost}(b) \le M$ ($M \ge 1$), with flow $X_t$. Fix any band ratio $R_b \ge e^6$, any integer $J \ge 1$, and any starting grid integer $N_{g, 0} \ge 1000$. Define inductively $N_{g, j+1} := \lceil 16000 R_b\rceil\, N_{g, j}$ ($0 \le j < J$), $\rho_j := \frac{1}{2 N_{g, j}}$, $\sigma_j := 160\rho_j = \frac{80}{N_{g, j}}$, and $\delta_j := \frac{\rho_j}{R_b}$ ($0 \le j \le J$). Then there exist an index $j \in \{0, \dots, J - 1\}$ and a globally area-preserving, bi-Lipschitz flow $\widetilde X_t$ ($t \in [0, 1]$, $\widetilde X_0 = \mathrm{id}$, generated by a piecewise-constant-in-time, $C^\infty$-in-space divergence-free velocity field $v_*^{(N)}$) such that, setting $D_t(\hat c) := \widetilde X_t(B_{\rho_j}(\hat c))$, $r_t(u, \hat c) := \operatorname{dist}(X_t(u),\, \mathbb T^2\setminus D_t(\hat c))$, and $\phi_{\delta_j}(r) := \log\frac{\rho_j}{\max(\delta_j, r)}$, the decoupled moving-disk energy*
$$
\mathcal E(t) \ :=\ \frac{1}{\pi\rho_j^2}\int_{\mathbb T^2}\int_{B_{\rho_j}(\hat c)} \phi_{\delta_j}\big(r_t(u, \hat c)\big)\,du\,d\hat c
\tag{8.10}
$$
*satisfies*
$$
\mathcal E(1) \ \le\ 2 + 8\cdot 10^6\,M + 2\cdot 10^{10}\,R_b\,\frac{M\big(1 + \log(1 + \sqrt{J})\big)}{\sqrt{J}} + 5\cdot 10^{15}\,R_b^2\,\frac{M}{J^{1/6}}.
\tag{8.11}
$$

*Proof.*
**Step 1 (Compactly supported nested smoothings and pigeonhole band).** Define the iterated kernels on $\mathbb R^2$ by $K_J := \varphi_{\sigma_J}$ and $K_j := \varphi_{\sigma_j} * K_{j+1}$ for $j = J - 1, \dots, 0$. Since $\sigma_{k+1}/\sigma_k = \lceil 16000 R_b\rceil^{-1} < \frac12$, $\operatorname{supp}(K_k) \subset B_{2\sigma_k}(0)$ for all $k$ (and $2\sigma_0 \le 0.16 < \frac12$, so $K_k$ embeds injectively on $\mathbb T^2$). Put $\mathcal M_k := \int_0^1 \|(D_x b) * K_k\|_{L^1(\mathbb T^2)}\,dt$. Because $K_k = \varphi_{\sigma_k} * K_{k+1}$ with $\varphi_{\sigma_k}$ a probability density, $0 \le \mathcal M_0 \le \mathcal M_1 \le \cdots \le \mathcal M_J \le M$. Fix $j \in \{0, \dots, J - 1\}$ with $\mathcal M_{j+1} - \mathcal M_j \le \frac{M}{J}$, and drop the subscript $j$: write $\rho := \rho_j$, $\delta := \delta_j = \rho/R_b$, $\sigma := \sigma_j = 160\rho$, $\sigma' := \sigma_{j+1} \in [\frac{\delta}{101}, \frac{\delta}{100}]$ (so $\frac{\rho}{\sigma'} \le 101 R_b$), $r := 40\rho$ (so $2r = 80\rho = \frac{\sigma}{2}$), $b' := b * K_{j+1}$, $F := D_x b' = (D_x b) * K_{j+1}$, and $\bar F := (D_x b) * K_j = F * \varphi_\sigma$. Put $G := D_x b * K_{j+2}$ if $j < J - 1$ and $G := D_x b$ if $j = J - 1$, so $F = \varphi_{\sigma'} * G$ and $\|G(t)\|_{L^1(\mathbb T^2)} \le M(t) := \|D_x b(t)\|_{L^1(\mathbb T^2)}$. Since $\operatorname{supp}(K_{j+1}) \subset B_{2\sigma'}(0)$,
$$
\|b(t) - b'(t)\|_{L^1(\mathbb T^2)} \ \le\ 2\sigma'\,M(t) \ \le\ \frac{\delta}{50}\,M(t).
\tag{8.12}
$$

**Step 2 (Grid selection and global divergence-free approximation $v_*(t, \cdot)$).** Let $U(t, y) := \bar F(t, y)/|\bar F(t, y)|_F$ where $\bar F(t, y) \ne 0$ and $U(t, y) := 0$ otherwise; put $E_{t, y}(z) := F(t, z) - \langle F(t, z), U(t, y)\rangle_+ U(t, y)$ and $\nu(t, y) := \int_{B_{2r}(y)} |E_{t, y}(z)|_F\,dz$. Since $\varphi_\sigma(y - z) \ge \frac{1}{2\sigma^2}$ on $B_{\sigma/2}(y) = B_{2r}(y)$, the exact Cauchy–Schwarz bound of `refs/explicit-lower-bound.tex` (lines 355–360) gives
$$
\int_0^1\int_{\mathbb T^2} \nu(t, y)\,dy\,dt
\ \le\ 2\sigma^2\int_0^1\int_{\mathbb T^2}\int_{\mathbb T^2} |E_{t, y}(z)|_F\,\varphi_\sigma(y - z)\,dz\,dy\,dt
\ \le\ 2\sigma^2\sqrt{2\,\mathcal M_{j+1}(\mathcal M_{j+1} - \mathcal M_j)}
\ \le\ 2\sqrt{2}\,\sigma^2\,\frac{M}{\sqrt{J}}.
$$
Tile $\mathbb T^2$ by the exact $N_g\times N_g$ grid $y_i(\xi) := \xi + (2\rho)\,i \bmod \mathbb Z^2$ ($i \in \{0, \dots, N_g - 1\}^2$, $2\rho = 1/N_g$). Averaging over $\xi \in [0, 2\rho)^2$ and using $\frac{\sigma^2}{4\rho^2} = 6400$ gives a fixed offset $\xi_0 \in [0, 2\rho)^2$ (write $y_i := y_i(\xi_0)$, $\nu_i(t) := \nu(t, y_i)$) such that
$$
\int_0^1 \sum_i \nu_i(t)\,dt \ \le\ 12800\sqrt{2}\,\frac{M}{\sqrt{J}} \ <\ 2\cdot 10^4\,\frac{M}{\sqrt{J}}.
\tag{8.13}
$$
Put $m_i(t) := \int_{B_{2r}(y_i)} |F(t, z)|_F\,dz$ and $\widetilde m_i(t) := \int_{B_{81\rho}(y_i)} |G(t, z)|_F\,dz$. Every $z \in \mathbb T^2$ lies in $B_{R_0}(y_i)$ only if the disjoint open square $y_i + (-\rho, \rho)^2$ (area $4\rho^2$) lies inside $B_{R_0 + \sqrt2\rho}(z)$, so the covering multiplicities satisfy $\#\{i : z \in B_{80\rho}(y_i)\} \le \frac{\pi(80 + \sqrt2)^2}{4} < 5300$ and $\#\{i : z \in B_{81\rho}(y_i)\} \le \frac{\pi(81 + \sqrt2)^2}{4} < 5400$; hence $\sum_i m_i(t) \le 5300\,M(t)$ and $\sum_i \widetilde m_i(t) \le 5400\,M(t)$. Since $F = \varphi_{\sigma'} * G$ with $\operatorname{supp}(\varphi_{\sigma'}) \subset B_{\sigma'}(0)$ ($\sigma' < \rho$), Minkowski's integral inequality gives on $B_{2r}(y_i)$:
$$
A_{0, i} := \|F(t)\|_{L^\infty(B_{2r}(y_i))} \le \frac{\widetilde m_i(t)}{\sigma'^2},
\qquad
L_{0, i} := \sup_{B_{2r}(y_i)}\big(|\partial_1 F|_F^2 + |\partial_2 F|_F^2\big)^{1/2} \le \frac{20\,\widetilde m_i(t)}{\sigma'^3}.
\tag{8.14}
$$
(Note that $\frac{3 A_{0, i}}{r} \le \frac{3\widetilde m_i}{40\rho\sigma'^2} < \frac{\widetilde m_i}{\sigma'^3}$, so $\frac{3 A_{0, i}}{r} + L_{0, i} < \frac{21\widetilde m_i}{\sigma'^3}$ and $\frac{3 A_{0, i}}{r} + 2 L_{0, i} < \frac{41\widetilde m_i}{\sigma'^3}$, giving $\frac52(21)^{2/3} + \frac32(41)^{2/3} < 37 < 40$!)

For each fixed $t \in [0, 1]$ and tile $i$:
- If $\bar F(t, y_i) \ne 0$, apply Lemma 8.2 to $b'(t, \cdot)$ on $B_{2r}(y_i)$ with $U_i(t) := U(t, y_i)$ to obtain $b'(t, \cdot) = v_i^{\mathrm{sh}} + v_i^{\mathrm{bd}} + v_i^{\mathrm{err}}$ on the rotated square $Q_i(t)$ of half-side $a = r/8 = 5\rho$ (so $B_{5\rho}(y_i) \subset Q_i(t)$!), with $v_i := v_i^{\mathrm{sh}} + v_i^{\mathrm{bd}}$ smooth and divergence-free on $Q_i(t)$, $\int_{Q_i} |D v_i^{\mathrm{sh}}|_F \le 126 m_i$, $\|D v_i^{\mathrm{bd}}\|_{L^\infty(Q_i)} \le \frac{2600 m_i}{r^2}$, $\|v_i^{\mathrm{err}}\|_{L^1(Q_i)} \le 365\,r\,\nu_i(1 + \log^+\frac{m_i}{\nu_i})$, and $\|v_i^{\mathrm{err}}\|_{L^\infty(Q_i)} \le \frac{200\,r}{\sigma'^2}\widetilde m_i^{2/3}\nu_i^{1/3}$.
- If $\bar F(t, y_i) = 0$ (so $\nu_i = m_i$), take $Q_i(t) := y_i + [-5\rho, 5\rho]^2$, $v_i^{\mathrm{sh}} := 0$, $v_i^{\mathrm{bd}} := \fint_{Q_i} b'(t, \cdot)$ (constant, $D v_i^{\mathrm{bd}} \equiv 0$), and $v_i^{\mathrm{err}} := b' - v_i^{\mathrm{bd}}$; by Poincaré on $Q_i$ (diameter $\le \frac{r}{2}$) and Lemma 8.1(1) applied to $\chi_r F$ (matching $F$ on $Q_i$), all four bounds hold with smaller constants.

Since $\int_{\mathbb T^2} b'(t, \cdot) = 0$ and $\operatorname{div} b' = 0$, $b'(t, \cdot) = \nabla^\perp\psi'(t, \cdot)$ for a unique smooth mean-zero periodic stream function $\psi'$ on $\mathbb T^2$. On each $Q_i$, choose the smooth stream function $\psi_i$ of $v_i = \nabla^\perp\psi_i$ normalized so $q_i := \psi_i - \psi'$ has $\int_{B_{3\rho}(y_i)} q_i = 0$. Since $|\nabla q_i| = |v_i - b'| = |v_i^{\mathrm{err}}|$, the convex $L^1$ Poincaré bound of Lemma 8.2 Step 3 and the mean-value theorem on $B_{3\rho}(y_i)$ give
$$
\|q_i\|_{L^1(B_{3\rho}(y_i))} \ \le\ 12\rho\,\|v_i^{\mathrm{err}}\|_{L^1(Q_i)},
\qquad
\|q_i\|_{L^\infty(B_{3\rho}(y_i))} \ \le\ 6\rho\,\|v_i^{\mathrm{err}}\|_{L^\infty(Q_i)}.
\tag{8.15}
$$
Define the partition of unity $\chi_i(z) := \theta(\frac{z_1 - y_{i,1}}{2\rho})\theta(\frac{z_2 - y_{i,2}}{2\rho})$ ($\sum_i \chi_i \equiv 1$, $\operatorname{supp}\chi_i \subset y_i + [-\frac32\rho, \frac32\rho]^2 \subset B_{3\rho}(y_i)$, $\int_{\mathbb T^2}\chi_i = 4\rho^2$, $|\nabla\chi_i| \le \frac{6\sqrt2}{2\rho} < \frac{5}{\rho}$, $|D^2\chi_i|_F \le \frac{18}{\rho^2}$). Set $\psi_*(t, x) := \sum_i \chi_i(x)\psi_i(t, x)$ and $v_*(t, x) := \nabla^\perp\psi_*(t, x) \in C^\infty(\mathbb T^2; \mathbb R^2)$. Since $\sum_i \nabla^\perp\chi_i \equiv 0$,
$$
v_*(t, x) \ =\ \sum_i \chi_i(x)\,v_i(t, x) + \sum_i \big(\nabla^\perp\chi_i(x)\big)\,q_i(t, x) \ =:\ A(t, x) + B(t, x),
\tag{8.16}
$$
which is **globally smooth and divergence-free** on $\mathbb T^2$ at every $t \in [0, 1]$, and satisfies $b' - v_* = \sum_i \chi_i v_i^{\mathrm{err}} - \sum_i (\nabla^\perp\chi_i) q_i$, hence by (8.15),
$$
\frac{1}{\delta}\|b'(t) - v_*(t)\|_{L^1(\mathbb T^2)}
\ \le\ \frac{1 + 5\cdot 12}{\delta}\sum_i \|v_i^{\mathrm{err}}\|_{L^1(Q_i)}
\ \le\ 61\cdot 365\cdot 40\,R_b \sum_i \nu_i(t)\left(1 + \log^+\frac{m_i(t)}{\nu_i(t)}\right).
\tag{8.17}
$$

**Step 3 (Piecewise-frozen-in-time flow $\widetilde X_t$ and spatial bound on $\frac{d}{dt}\mathcal E(t)$).** Define the bounded Borel-measurable function on $[0, 1]$:
$$
\overline H(t) := \frac{1}{50} M(t) + 61\cdot 365\cdot 40\,R_b\sum_i \nu_i(t)\left(1 + \log^+\frac{m_i(t)}{\nu_i(t)}\right)
+ (11\cdot 126 + 7)\sum_i m_i(t)
+ 16\pi\cdot 120\cdot 8000\,\frac{\rho^2}{\sigma'^2}\sum_i \widetilde m_i(t)^{2/3}\nu_i(t)^{1/3}.
$$
Fix an integer $N \ge \frac{4}{\delta}(\|\partial_t b\|_{L^\infty([0,1]\times\mathbb T^2)} + 1)$ and partition $[0, 1]$ into $N$ subintervals $I_k := [\frac{k-1}{N}, \frac{k}{N})$. On each $I_k$, choose $s_k \in I_k$ with $\overline H(s_k) \le N\int_{I_k}\overline H(\tau)\,d\tau$, and define $v_*^{(N)}(t, x) := v_*(s_k, x)$ for $t \in I_k$. Because $v_*^{(N)}$ is piecewise constant in $t$ and $C^\infty$ divergence-free in $x$, its flow $\widetilde X_t$ is globally well-defined, bi-Lipschitz, piecewise $C^\infty$ in $t$, $C^\infty$ in $x$, and exactly area-preserving, so $|D_t(\hat c)| = \pi\rho^2$, $\operatorname{dist}(z, D_t(\hat c)^c) \le \rho$, and $\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\mathbf 1_{D_t(\hat c)}(z)\,d\hat c \equiv 1$.

Moreover, $r_t(u, \hat c) = \inf_{y_0 \in \mathbb T^2\setminus B_\rho(\hat c)} d(X_t(u), \widetilde X_t(y_0))$ identically everywhere (including when $X_t(u) \notin D_t(\hat c)$, where $y_0 = \widetilde X_t^{-1}(X_t(u))$ gives $0$), so $t \mapsto r_t(u, \hat c)$ is Lipschitz on $[0, 1]$, and $t \mapsto \phi_\delta(r_t(u, \hat c))$ is Lipschitz on $[0, 1]$. For each fixed $\hat c$, by Rademacher's theorem and Fubini, for a.e. $t \in I_k$ and a.e. $u \in B_\rho(\hat c)$: if $r_t(u, \hat c) \le \delta$ then $\frac{d}{dt}\phi_\delta(r_t) = 0$; if $r = r_t(u, \hat c) \in (\delta, \rho]$ then for $z := X_t(u) \in D_t(\hat c)$ choose any closest boundary point $p = p(t, z, \hat c) \in \partial D_t(\hat c)$ ($|p - z| = r \le \rho < \frac14$; unique at a.e. $z \in D_t(\hat c)$ where the $1$-Lipschitz function $\operatorname{dist}(\cdot, D_t(\hat c)^c)$ is differentiable, ensuring measurability in $(z, \hat c)$). Letting $y_0 := \widetilde X_t^{-1}(p) \in \partial B_\rho(\hat c)$, $r_s(u, \hat c) \le d(X_s(u), \widetilde X_s(y_0))$ with equality at $s = t$, so
$$
\frac{d}{dt}\phi_\delta(r_t(u, \hat c))
\ =\ -\frac{r'_t}{r}
\ \le\ \mathbf 1_{\{r > \delta\}}\left[\frac{\big|b(t, z) - v_*(s_k, z)\big|}{\delta} + \frac{\big|\big(v_*(s_k, z) - v_*(s_k, p)\big)\cdot(p - z)\big|}{r^2}\right].
$$
Since the bracket is nonnegative and $r > \delta \implies z \in D_t(\hat c)$, replacing $\mathbf 1_{\{u \in B_\rho(\hat c)\}}$ by $\mathbf 1_{\{z \in D_t(\hat c)\}}$ and changing variables $z = X_t(u)$ (area-preserving) gives, for a.e. $t \in I_k$,
$$
\frac{d}{dt}\mathcal E(t)
\ \le\ \frac{1}{\delta}\int_{\mathbb T^2} |b(t, z) - v_*(s_k, z)|\,dz
+ \frac{1}{\pi\rho^2}\int_{\mathbb T^2}\int_{D_t(\hat c)} \frac{\big|\big(v_*(s_k, z) - v_*(s_k, p)\big)\cdot(p - z)\big|}{r(t, z)^2}\,dz\,d\hat c.
$$
By the triangle inequality, (8.12), and (8.17), the first term is at most $\frac{1}{\delta N}\|\partial_t b\|_{L^\infty} + \frac{1}{50} M(s_k) + 61\cdot 365\cdot 40\,R_b\sum_i \nu_i(s_k)(1 + \log^+\frac{m_i(s_k)}{\nu_i(s_k)})$. For the second term, write (at time $s_k$, suppressing $s_k$):
$$
v_*(z) - v_*(p)
\ =\ \underbrace{\sum_i \chi_i(z)\big(v_i(z) - v_i(p)\big)}_{\text{Piece I}}
+ \underbrace{\sum_i \big(\chi_i(z) - \chi_i(p)\big)\big(v_i(p) - b'(p)\big)}_{\text{Piece II}}
+ \underbrace{\sum_i \big(B_i(z) - B_i(p)\big)}_{\text{Piece III}},
$$
where $B_i := (\nabla^\perp\chi_i) q_i$ (using $\sum_i (\chi_i(z) - \chi_i(p)) = 0$ to insert $-b'(p)$ in Piece II):
- *Piece I ($v_i^{\mathrm{sh}}$ and $v_i^{\mathrm{bd}}$):* Whenever $\chi_i(z) > 0$, $z \in B_{3\rho}(y_i)$ and $r \le \rho$, so $B_r(z) \subset B_{4\rho}(y_i) \subset Q_i$. For $v_i^{\mathrm{sh}}$, Cooperman's exact local normal-leg slice estimate (`research.md` lines 681–689) stays strictly inside $B_r(z) \subset D_t(\hat c)\cap Q_i$ (with $|s| \le r \le \rho < \frac14$ ensuring injectivity on $\mathbb T^2$) and yields $\int_{D_t(\hat c)}\chi_i(z)\frac{|(v_i^{\mathrm{sh}}(z) - v_i^{\mathrm{sh}}(p))\cdot(p-z)|}{r^2}\,dz \le 11\int_{D_t(\hat c)\cap Q_i}|D v_i^{\mathrm{sh}}|_F\,dw$; averaging over $\hat c$ and summing over $i$ gives $\le 11\sum_i 126\,m_i$. For $v_i^{\mathrm{bd}}$, $|v_i^{\mathrm{bd}}(z) - v_i^{\mathrm{bd}}(p)|/r \le \|D v_i^{\mathrm{bd}}\|_{L^\infty(Q_i)} \le \frac{2600 m_i}{r^2}$; averaging over $\hat c$ and using $\int_{\mathbb T^2}\chi_i = 4\rho^2 = \frac{r^2}{400}$ gives $\le \frac{2600}{400}\sum_i m_i < 7\sum_i m_i$.
- *Pieces II and III (gluing terms):* Because $\operatorname{supp}\chi_i \subset B_{3\rho}(y_i)$ and $|p - z| = r \le \rho$, both $\chi_i(z) - \chi_i(p)$ and $B_i(z) - B_i(p)$ vanish unless $z \in B_{4\rho}(y_i)$, in which case $[z, p] \subset B_{5\rho}(y_i) \subset Q_i$ and $p \in B_{5\rho}(y_i) \subset Q_i$. In Piece II, $\frac{|\chi_i(z) - \chi_i(p)|}{r}|v_i^{\mathrm{err}}(p)| \le \frac{5}{\rho}\|v_i^{\mathrm{err}}\|_{L^\infty(Q_i)}$. In Piece III, $|D B_i|_F \le |D^2\chi_i|_F|q_i| + |\nabla\chi_i|\,|\nabla q_i| \le (\frac{18}{\rho^2}\cdot 6\rho + \frac{5}{\rho})\|v_i^{\mathrm{err}}\|_{L^\infty(Q_i)} = \frac{113}{\rho}\|v_i^{\mathrm{err}}\|_{L^\infty(Q_i)}$ by (8.15). Summing Pieces II and III ($5 + 113 < 120$), integrating over $z \in D_t(\hat c)$ against $\mathbf 1_{B_{4\rho}(y_i)}(z)$ ($|B_{4\rho}| = 16\pi\rho^2$), averaging over $\hat c$, and substituting $\|v_i^{\mathrm{err}}\|_{L^\infty(Q_i)} \le \frac{200\cdot 40\rho}{\sigma'^2}\widetilde m_i^{2/3}\nu_i^{1/3}$ gives $\le 16\pi\cdot 120\cdot 8000\frac{\rho^2}{\sigma'^2}\sum_i \widetilde m_i^{2/3}\nu_i^{1/3}$.

Hence $\frac{d}{dt}\mathcal E(t) \le \frac{1}{\delta N}\|\partial_t b\|_{L^\infty} + \overline H(s_k)$ for a.e. $t \in I_k$. Integrating over $I_k$, summing $k = 1, \dots, N$, and noting $\mathcal E(0) \le \frac{1}{\pi\rho^2}\int_0^\rho 2\pi s\log\frac{\rho}{\rho - s}\,ds = \frac32$ and $\frac{1}{\delta N}\|\partial_t b\|_{L^\infty} \le \frac14$ yields $\mathcal E(1) \le 2 + \int_0^1 \overline H(t)\,dt$.

**Step 4 (Evaluating $\int_0^1 \overline H(t)\,dt$).**
- *Main terms:* $\frac{1}{50} M + (11\cdot 126 + 7)\cdot 5300 M = 7{,}382{,}900.02\,M < 8\cdot 10^6 M$.
- *Term 1b (concave Jensen):* Since $\widetilde\Phi(u) := u(1 + \log(1 + 1/u))$ satisfies $\widetilde\Phi(u) \ge u(1 + \log^+(1/u))$ and $\widetilde\Phi''(u) = -\frac{1}{u(1+u)^2} < 0$ on $(0, \infty)$, Jensen's inequality with weights $m_i(t)/A_m$ ($A_m := \int_0^1\sum_i m_i \le 5300 M$, $A_\nu := \int_0^1\sum_i \nu_i \le 2\cdot 10^4 M/\sqrt{J}$) and monotonicity of $x \mapsto x(1 + \log(1 + A_m/x))$ give
  $$
  61\cdot 365\cdot 40\,R_b\int_0^1\sum_i \nu_i\left(1 + \log^+\frac{m_i}{\nu_i}\right) dt
  \ \le\ 8.91\cdot 10^5\,R_b\,A_\nu\left(1 + \log\!\left(1 + \frac{A_m}{A_\nu}\right)\right)
  \ <\ 2\cdot 10^{10}\,R_b\,\frac{M(1 + \log(1 + \sqrt{J}))}{\sqrt{J}}.
  $$
- *Pieces II and III (Hölder):* Using $\frac{\rho^2}{\sigma'^2} \le 101^2 R_b^2 = 10201 R_b^2$ and Hölder's inequality ($p = 3/2, q = 3$) over $(t, i)$ with $\int_0^1\sum_i \widetilde m_i \le 5400 M$ and (8.13):
  $$
  16\pi\cdot 120\cdot 8000\cdot 10201\,R_b^2\,(5400 M)^{2/3}\left(\frac{2\cdot 10^4 M}{\sqrt{J}}\right)^{1/3}
  \ <\ 4.12\cdot 10^{15}\,R_b^2\,\frac{M}{J^{1/6}}
  \ <\ 5\cdot 10^{15}\,R_b^2\,\frac{M}{J^{1/6}}.
  $$
Summing all terms proves (8.11). $\square$

---

### 8.4 Main Unconditional Theorems: $M(\varepsilon) \ge c\log\log(1/\varepsilon)$ and $\omega_*(R; 1) \le C/\log\log R$ [PROVED — 2026-11-26 20:30 EST]

**Theorem 8.4 (Unconditional $\log\log(1/\varepsilon)$ stirring-cost lower bound for all smooth divergence-free flows).** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$, and let $X_t$ be its flow. If $X_1(A_1)$ is $\frac14$-mixed at scale $\varepsilon \in (0, \frac{1}{16})$, then*
$$
\operatorname{cost}(b) \ =\ \int_0^1\int_{\mathbb T^2} |D_x b(t, x)|_F\,dx\,dt
\ \ge\ \frac{1}{2.6\cdot 10^{10}}\log\log\frac{1}{\varepsilon} - 1,
\tag{8.18}
$$
*and unconditionally for all $\varepsilon \in (0, \frac{1}{16})$,*
$$
\operatorname{cost}(b) \ \ge\ 10^{-15}\log\log\frac{1}{\varepsilon}.
\tag{8.19}
$$

*Proof.* Replacing $b(t, x)$ by $b(t, x) - \int_{\mathbb T^2} b(t, y)\,dy$ leaves $\operatorname{cost}(b)$ unchanged and translates $X_1(A_1)$ rigidly (preserving $\frac14$-mixing at scale $\varepsilon$); thus assume $\int_{\mathbb T^2} b(t, \cdot) \equiv 0$. Put $M := \max(\operatorname{cost}(b), 1) \ge 1$, $R_b := \exp(2.1\cdot 10^9 M) \ge e^6$, $J := \lceil (2\cdot 10^{16})^6 R_b^{12}\rceil$, and $N_{g, 0} := 1000$. Suppose for a contradiction that $2\varepsilon \le \delta_J = \frac{1}{2000 R_b}\lceil 16000 R_b\rceil^{-J}$.

Apply Proposition 8.3 to obtain a band $j \in \{0, \dots, J - 1\}$ (with $2\varepsilon \le \delta_J \le \delta_j < \rho_j \le \frac{1}{2000} < \frac18$) and an area-preserving flow $\widetilde X_t$ satisfying (8.11). By choice of $J$:
- $5\cdot 10^{15} R_b^2 M J^{-1/6} \le \frac14 M$;
- since $\log J > 224 + 12\log R_b$ and $x \mapsto e^{x/2}/(2 + x/2)$ is increasing, $1 + \log(1 + \sqrt{J}) < 2 + \frac12\log J$ gives $2\cdot 10^{10} R_b M(1 + \log(1 + \sqrt{J})) J^{-1/2} < \frac14 M$.

Hence (8.11) yields
$$
\mathcal E(1) \ \le\ 2 + \left(8\cdot 10^6 + \frac12\right) M \ <\ 8.01\cdot 10^6\,M.
\tag{8.20}
$$

We now prove the matching Vitali lower bound $\mathcal E(1) \ge \frac{1}{260}\log R_b$ for **any** area-preserving map $\widetilde X_1$. Put $E := X_1(A_1)$ and write $\rho := \rho_j, \delta := \delta_j \in [2\varepsilon, \frac18]$.
1. *Coarse-scale mixing at radius $\delta \ge 2\varepsilon$:* For every $x \in \mathbb T^2$, since $B_{\delta - \varepsilon}(x)\cap B_\varepsilon(z) = \emptyset$ unless $z \in B_\delta(x)$ and $|B_\varepsilon(y)\setminus E| \ge \frac14\pi\varepsilon^2$ for all $y$,
   $$
   |B_\delta(x)\setminus E|
   \ \ge\ \frac{1}{\pi\varepsilon^2}\int_{B_{\delta - \varepsilon}(x)} |B_\varepsilon(y)\setminus E|\,dy
   \ \ge\ \frac14 |B_{\delta - \varepsilon}(x)|
   \ \ge\ \frac{1}{16}|B_\delta(x)|.
   $$
2. *Equal-radius Vitali covering inside $D_1(\hat c)$:* Fix any $\hat c \in \mathbb T\times[\rho, \frac12 - \rho]$ (area $\frac12 - 2\rho \ge \frac14$, with $B_\rho(\hat c) \subset A_1$), and set $G_{\hat c} := \{u \in B_\rho(\hat c) : r_1(u, \hat c) > \delta\}$. For every $u \in G_{\hat c}$, $B_\delta(X_1(u)) \subset D_1(\hat c)$. Since $X_1$ and $\widetilde X_1$ preserve area and $G_{\hat c} \subset A_1$, $X_1(G_{\hat c}) \subset D_1(\hat c)\cap E$ has area $|G_{\hat c}|$, so $|D_1(\hat c)\setminus E| \le |D_1(\hat c)| - |X_1(G_{\hat c})| = \pi\rho^2 - |G_{\hat c}|$. Pick a maximal pairwise disjoint finite collection $\{B_\delta(x_\ell)\}_{\ell=1}^m$ with $x_\ell \in X_1(G_{\hat c})$. By maximality, $X_1(G_{\hat c}) \subset \bigcup_{\ell=1}^m B_{2\delta}(x_\ell)$, so $|G_{\hat c}| \le 4\sum_{\ell=1}^m |B_\delta(x_\ell)|$. Since $B_\delta(x_\ell) \subset D_1(\hat c)$ are pairwise disjoint,
   $$
   \frac{1}{64}|G_{\hat c}|
   \ \le\ \frac{1}{16}\sum_{\ell=1}^m |B_\delta(x_\ell)|
   \ \le\ \sum_{\ell=1}^m |B_\delta(x_\ell)\setminus E|
   \ \le\ |D_1(\hat c)\setminus E|
   \ \le\ \pi\rho^2 - |G_{\hat c}|,
   $$
   whence $|B_\rho(\hat c)\setminus G_{\hat c}| = \pi\rho^2 - |G_{\hat c}| \ge \frac{1}{65}\pi\rho^2$. On $B_\rho(\hat c)\setminus G_{\hat c}$, $\phi_\delta(r_1(u, \hat c)) = \log R_b$. Integrating over $\hat c \in \mathbb T\times[\rho, \frac12 - \rho]$ gives
   $$
   \mathcal E(1) \ \ge\ \frac14\cdot\frac{1}{65}\log R_b \ =\ \frac{1}{260}\log R_b \ =\ \frac{2.1\cdot 10^9}{260}\,M \ >\ 8.07\cdot 10^6\,M,
   $$
   contradicting (8.20)!

Therefore $2\varepsilon > \delta_J$, so $\frac{1}{\varepsilon} < \frac{2}{\delta_J} = 4000 R_b\lceil 16000 R_b\rceil^J$. Since $J \le 2(2\cdot 10^{16})^6 R_b^{12} < e^{226 + 12\log R_b}$, $\log\frac{1}{\varepsilon} < 2 J\log(16001 R_b)$, and taking a second logarithm yields
$$
\log\log\frac{1}{\varepsilon}
\ <\ \log 2 + 226 + 12\log R_b + \log(\log 16001 + \log R_b)
\ <\ 250 + 2.52\cdot 10^{10} M + \log M
\ <\ 2.6\cdot 10^{10} M.
$$
Since $M = \max(\operatorname{cost}(b), 1) \le \operatorname{cost}(b) + 1$, this proves (8.18). Finally, by `refs/explicit-lower-bound.tex` (line 296), every smooth divergence-free flow $\frac14$-mixing $A_1$ at scale $\varepsilon < \frac14$ satisfies $\operatorname{cost}(b) \ge 5\cdot 10^{-5}$. If $\operatorname{cost}(b) \ge 1$, then $M = \operatorname{cost}(b)$ gives $\operatorname{cost}(b) > 3.8\cdot 10^{-11}\log\log(1/\varepsilon)$; if $\operatorname{cost}(b) < 1$, then $M = 1$ gives $\log\log(1/\varepsilon) < 2.6\cdot 10^{10}$, so $\operatorname{cost}(b) \ge 5\cdot 10^{-5} > 10^{-15}\log\log(1/\varepsilon)$, proving (8.19). $\square$

---

**Theorem 8.5 (Unconditional quantitative decay of the single-shift tail $\omega_*(R; 1)$).** *For every smooth divergence-free velocity field $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with $\operatorname{cost}(b) \le 1$, every $h \in \mathbb R^2\setminus\{0\}$, and every $R \ge e^e$,*
$$
\big|\Omega_{R, h}(b)\big| \ :=\ \Big|\Big\{u \in \mathbb T^2 : \big|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)\big| > R|h|\Big\}\Big|
\ \le\ \frac{4\cdot 10^8}{\log\log R}.
\tag{8.21}
$$

*Proof.* Subtracting $\int_{\mathbb T^2} b(t, \cdot)$ leaves both $\operatorname{cost}(b)$ and $|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)|$ unchanged; assume $\int_{\mathbb T^2} b(t, \cdot) \equiv 0$. Put $\alpha := |\Omega_{R, h}(b)| \in [0, 1]$. If $\alpha = 0$ or $\log\log R < \frac{4\cdot 10^8}{\alpha}$, (8.21) holds trivially (since $\alpha \le 1$). Assume $\alpha > 0$ and $\log\log R \ge \frac{4\cdot 10^8}{\alpha}$.

**Step 1 (Integer scale-down to identify lifted and torus distances).** By Poincaré on $\mathbb T^2$ (`refs/explicit-lower-bound.tex` line 294), $\int_{\mathbb T^2}|\widehat X_1(\hat u) - \hat u|\,du \le \sqrt{2}\operatorname{cost}(b) \le \sqrt{2}$. Setting $L_0 := \frac{16}{\alpha}$, the set $B_{\mathrm{far}} := \{u : |\widehat X_1(\hat u) - \hat u| > L_0 \text{ or } |\widehat X_1(\hat u + h) - (\hat u + h)| > L_0\}$ has measure $\le \frac{2\sqrt2}{L_0} < \frac{\alpha}{4}$. Put $M_{\mathrm{int}} := \max\big(\lceil 4(2 L_0 + |h| + 1)\rceil,\, \lceil 2000 R|h|\rceil\big) \in \mathbb N$, $h' := h / M_{\mathrm{int}}$, and define the rescaled flow $b^{(M)}(t, x) := M_{\mathrm{int}}^{-1} b(t, M_{\mathrm{int}} x)$ (as in Proposition 7.7(1c): still smooth, divergence-free, spatial mean zero, and $\operatorname{cost}(b^{(M)}) = \operatorname{cost}(b) \le 1$). Its lifted flow satisfies $\widehat X_1^{(M)}(\hat u + h') - \widehat X_1^{(M)}(\hat u) = M_{\mathrm{int}}^{-1}\big(\widehat X_1(M_{\mathrm{int}}\hat u + h) - \widehat X_1(M_{\mathrm{int}}\hat u)\big)$. On the good set $\Omega' := \{u \in \mathbb T^2 : M_{\mathrm{int}} u \bmod \mathbb Z^2 \in \Omega_{R, h}(b)\setminus B_{\mathrm{far}}\}$ (area $|\Omega'| = |\Omega_{R, h}(b)\setminus B_{\mathrm{far}}| \ge \frac34\alpha$):
$$
R|h'| \ <\ \big|\widehat X_1^{(M)}(\hat u + h') - \widehat X_1^{(M)}(\hat u)\big| \ \le\ \frac{2 L_0 + |h|}{M_{\mathrm{int}}} \ <\ \frac14,
$$
so the torus distance equals the lifted Euclidean distance: $d_{\mathbb T^2}(X_1^{(M)}(u + h'), X_1^{(M)}(u)) > R|h'|$. Moreover, $R|h'| \le \frac{1}{2000}$ and $|h'| < \frac14$, so $d_{\mathbb T^2}(u + h', u) = |h'|$.

**Step 2 (Two-disk disjointness on the inverse flow).** Set $b_{\mathrm{inv}}(t, x) := -b^{(M)}(1 - t, x)$, which has $\operatorname{cost}(b_{\mathrm{inv}}) \le 1$ and time-one map $X_1^{\mathrm{inv}} = (X_1^{(M)})^{-1}$. Choose $R_b := \exp(\frac{3\cdot 10^7}{\alpha}) \ge e^6$, $J := \lceil (2\cdot 10^{16})^6 R_b^{12}\rceil$, and $N_{g, 0} := \lceil \frac{2}{R|h'|}\rceil \ge 4000$. Then $4\rho_0 = \frac{2}{N_{g, 0}} \le R|h'|$ and $\rho_0 = \frac{1}{2 N_{g, 0}} > \frac{R|h'|}{8}$, so $\delta_J = \frac{\rho_0}{R_b}\lceil 16000 R_b\rceil^{-J} > \frac{R|h'|}{8 R_b\lceil 16000 R_b\rceil^J}$. Since
$$
\log\log\big(8 R_b\lceil 16000 R_b\rceil^J\big)
\ <\ \log 2 + 226 + 12\log R_b + \log(\log 16001 + \log R_b)
\ <\ \frac{3.6\cdot 10^8}{\alpha} + 260 + \log\frac{1}{\alpha}
\ <\ \frac{4\cdot 10^8}{\alpha} \ \le\ \log\log R,
$$
we have $R \ge 8 R_b\lceil 16000 R_b\rceil^J$ and hence $\delta_j \ge \delta_J \ge |h'|$ for every $j \in \{0, \dots, J - 1\}$.

Apply Proposition 8.3 to $b_{\mathrm{inv}}$ (with $M = 1$) to obtain a band $j$ ($\delta := \delta_j \ge |h'|$, $4\rho := 4\rho_j \le R|h'|$) and an area-preserving flow $\widetilde X_t$ satisfying (8.11):
$$
\mathcal E(1) \ \le\ 2 + 8\cdot 10^6 + \frac14 + \frac14 \ <\ 8.01\cdot 10^6.
\tag{8.22}
$$
On the other hand, for every $u \in \Omega'$, put $z := X_1^{(M)}(u)$ and $w := X_1^{(M)}(u + h')$, so $d_{\mathbb T^2}(z, w) > R|h'| \ge 4\rho$ while $X_1^{\mathrm{inv}}(z) = u$ and $X_1^{\mathrm{inv}}(w) = u + h'$ satisfy $d_{\mathbb T^2}(u, u + h') = |h'| \le \delta$. For **every** $(\hat c_1, \hat c_2) \in B_\rho(z)\times B_\rho(w)$, $d_{\mathbb T^2}(\hat c_1, \hat c_2) > 2\rho$, so $B_\rho(\hat c_1)\cap B_\rho(\hat c_2) = \emptyset$, and since $\widetilde X_1$ is a bijection, $D_1(\hat c_1)\cap D_1(\hat c_2) = \emptyset$. Therefore $\min(r_1(z, \hat c_1), r_1(w, \hat c_2)) \le \frac{|h'|}{2} < \delta$ (otherwise the midpoint of the shortest geodesic between $u$ and $u + h'$ would lie in both $D_1(\hat c_1)$ and $D_1(\hat c_2)$), giving $\phi_\delta(r_1(z, \hat c_1)) + \phi_\delta(r_1(w, \hat c_2)) \ge \log R_b$. Averaging over $(\hat c_1, \hat c_2) \in B_\rho(z)\times B_\rho(w)$, integrating over $u \in \Omega'$ (measure $\ge \frac34\alpha$), and changing variables $z = X_1^{(M)}(u)$ and $w = X_1^{(M)}(u + h')$ (both area-preserving, with $\mathbf 1_{B_\rho(z)}(\hat c) = \mathbf 1_{B_\rho(\hat c)}(z)$) yields
$$
2\,\mathcal E(1) \ \ge\ \frac34\alpha\log R_b \ =\ 2.25\cdot 10^7 \ \implies\ \mathcal E(1) \ \ge\ 1.125\cdot 10^7,
$$
contradicting (8.22) and proving (8.21). $\square$

---

### 8.5 Numerical Verification of Lemmas 8.1–8.2, Proposition 8.3, and Theorems 8.4–8.5 [NUMERICAL — 2026-11-26 20:30 EST]

All four components of Section 8 were verified directly in `scripts/test_gamma_free_moving_disks.c` (`clang -O2 -Wall -Wextra -lm`, zero warnings, exit code `0`):
1. **Test 1 ($SO(2)$ traceless normal form & CR identity, $N = 100{,}000$ random matrices including $|\det U|$ down to $10^{-14}$, pure saddles, and pure rotations):** $\max |U - (\sigma_1 s_1 e\otimes n + \sigma_2 s_2 n\otimes e)|_F = 5.61\times 10^{-16}$, $\max(|\widetilde E_1|^2 + |\widetilde E_2|^2)/(\frac12 |E|_F^2) = 0.999977 \le 1.000000$, and $0$ Cauchy–Riemann mismatches across $10{,}000$ random $(f, E)$ pairs.
2. **Test 2 (Scale-invariant Beurling–Ahlfors $L^\infty$ interpolation, $256\times 256$ 2D FFT across $7$ profiles — isotropic Gaussian, $1{:}4/1{:}16/1{:}32$ needles, oscillatory wavepacket, ring, dipole):** $\|g\|_{L^\infty}/B \in [0.2082, 0.7563] < 1.5$ and $\|T g\|_{L^\infty}/B \in [0.2048, 0.2863] < 5.0$.
3. **Test 3 (Direct 2D grid verification of Lemma 8.2 on $B_{2r}$, $160\times 160$ grid across $6$ fields: near-rank-1 saddle+shear for $\varepsilon \in \{10^{-1}, 10^{-3}, 10^{-6}, 0\}$, near-rank-1 rotation+shear $\varepsilon = 10^{-1}$, and pure vortex):** zero blowup as $s_2 \to 0$: $\|s_2 f - \phi_2\|_{L^1(B_{r/2})} \in [0.0015, 0.0851]$ (vs bound $260\text{–}705$), $\|D V^{\mathrm{bd}}\|_{L^\infty(Q)} \in [0.003, 1.003]$ (recovering exact gradient $1.003$ on the pure vortex and dropping to $0.003$ on pure shear!), $\max|\operatorname{div} V^{\mathrm{bd}}| \le 1.23\times 10^{-5}$, and $\|V^{\mathrm{err}}\|_{L^1(Q)} \in [0.0002, 0.0007]$.
4. **Test 4 (Analytic bump constants and algebraic closure of Theorems 8.4–8.5):** verified explicit bounds for $\zeta_0$, $\theta$, $\varphi$, concavity $\widetilde\Phi''(u) < 0$, and full algebraic closure for Theorem 8.4 ($M \in \{1, 2, 10, 100\}$: $\text{LHS}/M = 8.077\times 10^6 > \text{RHS}/M = 8.000\times 10^6$, $\log\log(2/\delta_J)/M = 2.520\times 10^{10} < 2.6\times 10^{10}$) and Theorem 8.5 ($\alpha \in \{1, 0.1, 0.01, 0.001\}$: $\text{LHS} = 1.125\times 10^7 > \text{RHS} = 8.000\times 10^6$, $\alpha\log\log R = 3.600\times 10^8 < 4\times 10^8$).

---

### 8.6 Structural Assessment: From $c\log L$ Toward $c L^\alpha$ and Relation to Construct §8 & Carbon §13 [HEURISTIC — 2026-11-26 20:30 EST]

1. **Exact resolution of the §7.12 dilemma and the `refs/explicit-lower-bound.tex` §1.2 tower:** Section 8 confirms that `refs/construct-notes.md` Theorem 8.2's moving-disk immunity to arbitrary temporal direction switching ($m_{\mathrm{sw}} = \infty$) transfers **unconditionally** to all smooth divergence-free flows once paired with our $\gamma$-free Local Decomposition (Lemma 8.2), scale-invariant Beurling–Ahlfors $L^\infty$ interpolation (Lemma 8.1), and decoupled reference flow $v_*^{(N)}$ (Proposition 8.3). Both sources of the tower in `refs/explicit-lower-bound.tex` §1.2 are eliminated at once:
   - the $\gamma^{-5/2}\sigma^{-2}$ rank-2 blowup vanishes because Lemma 8.2 bounds $s_2 f$ directly (no $\gamma$) and $|Q_i| = 4\rho^2$ cancels $r^{-2} = (40\rho)^{-2}$;
   - the $\sigma^{-1}$ partition-of-unity gluing blowup vanishes because $\chi_i$ has gradient $O(\rho^{-1})$ matched to the tile scale $\rho$, and $v_i^{\mathrm{err}}$ is controlled in $L^\infty$ at scale $\sigma' = \Theta(\rho/R_b)$.
2. **Why $c\log L$ (and $\omega_*(R; 1) \le C/\log\log R$) is the exact natural barrier of the single-band decoupled method:** On a single band $[\delta, \rho]$ of ratio $R_b = \rho/\delta$, the sharp single-band Cooperman upper bound $\mathcal E(1) \le C M$ vs the lower bound $c\log R_b$ forces $R_b = e^{C M}$ (for Theorem 8.4) and $R_b = e^{C/\alpha}$ (for Theorem 8.5) — indeed, a unit-cost rescaled cat map inside a $\sqrt{\alpha}\times\sqrt{\alpha}$ box genuinely achieves $\alpha\log R = \Theta(1)$ on a single band, so $C M$ cannot be replaced by $C\alpha M$ without restricting to the active set. Meanwhile, both Term 1b ($\frac{1}{\delta}\|b' - v_*\|_{L^1} \sim R_b M/\sqrt{J}$) and Pieces II–III ($R_b^2 M / J^{1/6}$) scale polynomially in $R_b$, forcing $J \sim R_b^{12} = e^{12 C M}$ bands of constant ratio $16000 R_b$ and therefore $L \sim J\log R_b \sim e^{C' M}$, i.e., $M \gtrsim \log L$.
3. **Next frontier ($c\log L \to c L^\alpha$) via Carbon §13 + Lemma 8.2 + Construct §8.3:** Breaking beyond $c\log L$ to $c L^\alpha$ requires eliminating the polynomial dependence on $R_b = e^{C/\alpha}$ from the error term, so that only $J = \operatorname{poly}(1/\alpha)$ bands are needed (giving $\omega_*(R; 1) \le (\log R)^{-c}$ and $M(\varepsilon) \ge c L^{c'}$ via Theorem 7.3(3)). Two concrete routes now stand wide open:
   - *Combining Lemma 8.2 with `refs/carbon-notes.md` §13 (Theorems 13.1–13.2):* Inserting our $\gamma$-free Lemma 8.2 into Carbon's spatial-only decomposition eliminates Carbon's $Z_{\mathrm{two}}$ and $\gamma^{-5/2}$ loss completely, leaving only pure local 1D shears $v_i^{\mathrm{sh}}$ + bounded-gradient fields $v_i^{\mathrm{bd}}$; the sole remaining term is Carbon Theorem 13.1's signed vector doubling integral $\widetilde{\mathcal I}_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$, where Carbon Theorem 13.2(1) already controls all non-misaligned rotations across the entire traversal window $T_{\mathcal K_*}(u)$.
   - *Multi-band active-set localization (`refs/construct-notes.md` §8.2–8.3):* Using fixed-ratio bands $R_b = e^6$ (so $\text{err} \sim J^{-1/6}$ has **no** exponential $e^{CM}$!) and summing over $Q$ bands, provided one can replace the unweighted global shear cost $M$ on band $q$ by an active-set cost (or Hellinger time-overlap bound analogous to `refs/construct-notes.md` Corollary 8.3).

---

## 9. Exact Limit of Section 8's $\log\log(1/\varepsilon)$ Bound and $\gamma$-Free Upgrade Toward $M(\varepsilon) \ge c L^{1/4}$ (2026-11-26 21:10 EST)

Section 8 established the first unconditional general lower bound beyond the iterated logarithm ($M(\varepsilon) \ge c\log\log(1/\varepsilon) = c\log L$ and $\omega_*(R; 1) \le C/\log\log R$; independently verified `Correct` in `referee.md` Entry 18 and `second-referee-sec8.md`). To chart the exact path from $c\log L$ to a power of $L$ ($M(\varepsilon) \ge c L^\beta$), we prove three complementary results:
1. **Proposition 9.1 `[PROVED]` (Sharpness of Section 8's bottleneck estimates):** Pinpoints and proves sharpness of the two estimates in Section 8 whose combination produces $\log\log(1/\varepsilon)$:
   - *(a)* the single-band unweighted threshold $R_b = e^{\Omega(M)}$ (resp. $e^{\Omega(1/\alpha)}$), forced by Proposition 7.5(2);
   - *(b)* the top-vs-bottom scale mismatch in Term 1b (eq. (8.17)), where an explicit scale-$\rho$ cellular vortex lattice of cost $\le 1/J$ (whose smoothed gradient at scale $\sigma \gg \rho$ vanishes) genuinely displaces trajectories by $\Theta(\rho/J)$ on area $\ge \frac14$ and forces $\frac{1}{\delta}\|b' - v_*\|_{L^1} \ge \frac{1}{64\pi} R_b/J$ against every approximation $v_*$ with $\|D^2 v_{*, 1}\|_\infty \le \frac{1}{4\rho J}$;
   - *(c)* the exact geometric obstruction to naive multiscale shell swapping at the boundary $\partial D_t(\hat c)$: we prove a universal $(1 - \theta)$-strong convexity / $L^p$ radial-retraction Jacobian theorem ($p > 2$: $\|\int_0^1 g(z + \theta(p(z) - z))\,d\theta\|_{L^p(D)} \le \frac{p}{p-2}\|g\|_{L^p(D)}$ for **every** open set $D \subset \mathbb R^2$, still losing $(\rho/\sigma')^{2(1 - 1/p)} > R_b$ when interpolating against $\sigma'^{-2}$) paired with an explicit $p = 1$ anisotropic-saddle finger-tip counterexample (cost $\le 22\rho^2\log(\rho/\sigma'_{\min}) \ll 1$) driving $\frac{1}{\pi\rho^2}\iint \mathbf 1_{\{r \in (\frac12 r_k, 2 r_k)\}} \frac{|w(p)|}{r}\,dz\,d\hat c \ge c_0\,r_k/\sigma'_{\min} = \Theta(R_b)$.
2. **Theorem 9.2 `[PROVED]` ($\gamma$-free upgrade of Carbon §13's signed doubling reduction: $L^{1/52} \to L^{1/4}/\sqrt{\log L}$):** Replacing the rank-2 cutoff $\gamma$ and `refs/explicit-lower-bound.tex` Lemma 4 in `refs/carbon-notes.md` Theorems 12.2, 13.1, and 13.2 with our $\gamma$-free Lemma 8.2 (Steps 1–2), compactly supported iterated kernels $K_m$, and a 4-line anisotropic polar Riesz bound eliminates $Z_{\mathrm{two}}$, $\gamma^{-5/2}$, $5\gamma K_*$, and Gaussian tails $\Lambda_0$ completely. This cuts the required scale budget from Carbon's $\alpha^{-51}$ to $O(\alpha^{-3}(\log\frac{e}{\alpha})^2)$: any bound $\widetilde{\mathcal I}_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) \le \frac12\alpha K_*$ on the sole remaining signed misaligned-shear integral now implies $\omega_*(R) \le C(\log\log R)^{2/3}(\log R)^{-1/3}$ (for all $0 < |h| \le \frac18$, closing $|h| > \frac{1}{16\sqrt{R}}$ by Markov) and $M(\varepsilon) \ge c_0\,L^{1/4}/\sqrt{\log L}$ via Theorem 7.3 eq. (7.6).
3. **Proposition 9.3 `[PROVED]` (Sharp $O(1)$ linear-field bound vs $\Theta(\log(1/\delta))$ step-shear chirp obstruction for the Bianchini semi-norm derivative):** Explains why direct single-time estimates on $\frac{d}{dt}\|\mathbf 1_{A_t}\|_{B(\delta)}$ cannot bypass $\widetilde{\mathcal I}_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$: although Plancherel + the exact Bessel identity $\int_a^b \frac{J_2(s)}{s}\,ds = \frac{J_1(a)}{a} - \frac{J_1(b)}{b}$ gives $|\mathcal D_\delta(f, A)| \le \frac{1}{\sqrt2}|A|_F\|f\|_{L^2}^2 = O(1)$ for every linear traceless field, an explicit 2-adic orthogonal chirp set $A$ drives $\mathcal D_\delta(f_A, b_\mu) \ge 0.003\log_2(1/\delta)$ at $t = 0$ even on a cost-$2$ step-jump vertical shear.

---

### 9.1 Exact Anatomy of Section 8's $\log\log(1/\varepsilon)$ Barrier [PROVED — 2026-11-26 21:10 EST]

**Proposition 9.1 (Precise limiting mechanisms of Section 8).**
1. *(Necessity of $R_b = \exp(\Omega(1/\alpha))$ on a single unweighted band)* *By Proposition 7.5(2), $\omega_*^{(1/16)}(R; 1) \ge c_1\frac{\log\log R}{\log R}$ for all $R \ge 16$; hence no single-band energy bound of the form $\frac12\alpha\log R_b \le C_0\operatorname{cost}(b)$ (with $R_b = \rho/\delta$) can produce a contradiction unless $R_b \ge \exp(c/\alpha)$ (equivalently $R_b \ge \exp(c M)$ in Theorem 8.4).*
2. *(Genuine $R_b / J$ lower bound for Term 1b interior mismatch)* *Let $\rho \in (0, \frac{1}{16}]$ with $1/\rho \in \mathbb N$, $R_b \ge 100$, $\delta := \rho/R_b$, and $J \ge 2$. The smooth cellular vortex lattice $w(x) := \nabla^\perp\big(\frac{\rho^2}{16\pi^2 J}\sin(\frac{2\pi x_1}{\rho})\sin(\frac{2\pi x_2}{\rho})\big)$ on $\mathbb T^2$ has $\operatorname{div} w \equiv 0$ and $\operatorname{cost}(w) \le \frac{1}{J}$ (hence $\mathcal M_{j+1} - \mathcal M_j \le \frac{1}{J}$ on every band). Yet for every smooth approximation $v_*$ on $\mathbb T^2$ satisfying $\|D^2 v_{*, 1}\|_{L^\infty(\mathbb T^2)} \le \frac{1}{4\rho J}$ (in particular $v_* \equiv 0$), one has*
   $$
   \frac{1}{\delta}\int_{\mathbb T^2} |w(x) - v_*(x)|\,dx \ \ge\ \frac{1}{64\pi}\,\frac{R_b}{J},
   \tag{9.1}
   $$
   *and the true time-one flow $X_1$ of $w$ satisfies $|X_1(u) - u| \ge \frac{\rho}{64\pi J}$ on a set of area $\ge \frac14$ (exceeding $\delta$ whenever $J < \frac{R_b}{64\pi}$).*
3. *(Universal $L^p$ radial-retraction Jacobian bound for $p > 2$ and exact $p = 1$ finger-tip boundary focusing)*
   - *(a) Positive half ($p > 2$):* *Let $D \subset \mathbb R^2$ be any bounded open set, let $r(z) := \operatorname{dist}(z, D^c)$, and for a.e. $z \in D$ let $p(z) \in \partial D$ be the unique closest boundary point. For every $\theta \in [0, 1)$, the radial retraction $w_\theta(z) := (1 - \theta) z + \theta p(z)$ maps $D_{\mathrm{diff}} \to D$ injectively with $(1 - \theta)^{-1}$-Lipschitz inverse, satisfying $\int_D g(w_\theta(z))^p\,dz \le (1 - \theta)^{-2}\int_D g(w)^p\,dw$ for every nonnegative Borel function $g$ and $p \in [1, \infty)$, and*
     $$
     \left\|\int_0^1 g\big(z + \theta(p(z) - z)\big)\,d\theta\right\|_{L^p(D)} \ \le\ \frac{p}{p - 2}\,\|g\|_{L^p(D)} \qquad (\forall\, p > 2).
     \tag{9.2}
     $$
     *(When $g = |D v_i^{\mathrm{err}}|$ is interpolated between $\|E_i\|_{L^1} = \nu_i$ and $\|E_i\|_{L^\infty} \lesssim \widetilde m_i/\sigma'^2$, multiplying by $|Q_i|^{1 - 1/p} \sim \rho^{2 - 2/p}$ still yields $(\rho/\sigma')^{2(1 - 1/p)} > R_b$ for every $p > 2$.)*
   - *(b) Negative half ($p = 1$ finger-tip focusing):* *For every $\rho \in (0, \frac{1}{16}]$, every $r_k \in (0, \frac{\rho}{16}]$, and every $\sigma'_{\min} \in (0, \frac{r_k}{16}]$, there exist two smooth divergence-free flows on $\mathbb T^2$:*
     - *an anisotropic-saddle flow $\widetilde X_T$ of total cost $\le 22\,\rho^2\log\frac{\rho}{\sigma'_{\min}}$ (forming $D_T(\hat c) := \widetilde X_T(B_\rho(\hat c))$), and*
     - *a compactly supported radial vortex velocity field $w \in C_c^\infty(B_{8\sigma'_{\min}}(4\sigma'_{\min}, 0); \mathbb R^2)$ of cost $\operatorname{cost}(w) \le 1$ (whose own time-one flow displaces points by at most $16\sigma'_{\min}$),*
     *such that*
     $$
     \frac{1}{\pi\rho^2}\int_{\mathbb T^2}\int_{D_T(\hat c)} \mathbf 1_{\{\frac12 r_k < \operatorname{dist}(z, D_T(\hat c)^c) < 2 r_k\}}\,\frac{|w(p(z))|}{\operatorname{dist}(z, D_T(\hat c)^c)}\,dz\,d\hat c
     \ \ge\ c_0\,\frac{r_k}{\sigma'_{\min}}
     \tag{9.3}
     $$
     *for an absolute constant $c_0 > 0$ (showing that evaluating a $\sigma'_{\min}$-localized velocity residual on $\partial D_T(\hat c)$ loses $\Theta(R_b)$ at $r_k \sim \rho$).*

*Proof.*
1. Immediate from Proposition 7.5(2) (`research.md` line 2046).
2. Write $\psi_w(x) := \frac{\rho^2}{16\pi^2 J}\sin(\frac{2\pi x_1}{\rho})\sin(\frac{2\pi x_2}{\rho})$, so $w_1(x) = \partial_2\psi_w(x) = \frac{\rho}{8\pi J}\sin(\frac{2\pi x_1}{\rho})\cos(\frac{2\pi x_2}{\rho})$, $w_2(x) = -\partial_1\psi_w(x) = -\frac{\rho}{8\pi J}\cos(\frac{2\pi x_1}{\rho})\sin(\frac{2\pi x_2}{\rho})$, and $|D w|_F = |D^2\psi_w|_F = \frac{1}{4 J}\sqrt{2\sin^2\sin^2 + 2\cos^2\cos^2} \le \frac{\sqrt2}{4 J} < \frac{1}{J}$, giving $\operatorname{cost}(w) \le \frac{1}{J}$. Integrating twice by parts in $x_1$ against $\varphi_w(x) := \sin(\frac{2\pi x_1}{\rho})\cos(\frac{2\pi x_2}{\rho}) \in [-1, 1]$ on $\mathbb T^2$ (using $\|\varphi_w\|_{L^1(\mathbb T^2)} = (\frac{2}{\pi})^2 = \frac{4}{\pi^2}$):
   $$
   \int_{\mathbb T^2} w_1\varphi_w = \frac{\rho}{32\pi J},
   \qquad
   \left|\int_{\mathbb T^2} v_{*, 1}\varphi_w\right|
   = \frac{\rho^2}{4\pi^2}\left|\int_{\mathbb T^2} (\partial_{11} v_{*, 1})\,\varphi_w\right|
   \le \frac{\rho^2}{4\pi^2}\cdot\frac{1}{4\rho J}\cdot\frac{4}{\pi^2}
   = \frac{\rho}{4\pi^4 J} < \frac12\cdot\frac{\rho}{32\pi J}
   $$
   (as $\pi^3 > 31 > 16$), whence $\|w_1 - v_{*, 1}\|_{L^1(\mathbb T^2)} \ge \int_{\mathbb T^2}(w_1 - v_{*, 1})\varphi_w \ge \frac{\rho}{64\pi J}$, proving (9.1). Moreover, inside each cell $[0, \frac{\rho}{2}]^2$ (and symmetrically in the other three quadrants of $[0, \rho]^2$), $w = \nabla^\perp\psi_w$ preserves level sets of $\psi_w$ with $\|w\|_\infty \le \frac{\rho}{8\pi J}$ and $|D w|_{\mathrm{op}} \le |D w|_F \le \frac{\sqrt2}{4 J}$. Set $E_{\mathrm{cell}} := \{x \in [0, \frac{\rho}{2}]^2 : \frac16 \le \sin(\frac{2\pi x_1}{\rho})\sin(\frac{2\pi x_2}{\rho}) \le \frac56\}$. In rescaled coordinates $(s, t) \in [0, \pi]^2$, since $\sin(\frac{\pi}{6}) = \frac12$ and $\sin(\frac{3\pi}{10}) = \frac{1+\sqrt5}{4} < \frac56$ (as $45 < 49$), we have $[\frac{\pi}{6}, \frac{5\pi}{6}]^2 \setminus (\frac{3\pi}{10}, \frac{7\pi}{10})^2 \subset E_{\mathrm{cell}}$, so $|E_{\mathrm{cell}}|/(\frac{\rho}{2})^2 \ge (\frac23)^2 - (\frac25)^2 = \frac{64}{225} > \frac14$. Everywhere on the flow-invariant set $E_{\mathrm{cell}}$, putting $p := \sin s\sin t \in [\frac16, \frac56]$ and applying AM–GM yields $\sin^2 s\cos^2 t + \cos^2 s\sin^2 t = \sin^2 s + \sin^2 t - 2p^2 \ge 2p(1 - p) \ge \frac{5}{18} > \frac14$, so $|w(x)| > \frac{\rho}{16\pi J}$. Since $J \ge 2$, $|w(X_t u) - w(u)| \le \|D w\|_{\mathrm{op}}\int_0^t |w(X_\tau u)|\,d\tau \le \frac{\sqrt2}{8}\cdot\frac{\rho}{8\pi J} < \frac12|w(u)|$ for all $t \in [0, 1]$; integrating $\dot X_t u \cdot \frac{w(u)}{|w(u)|} \ge \frac12|w(u)|$ over $t \in [0, 1]$ gives $|X_1(u) - u| \ge \frac{\rho}{32\pi J} > \frac{\rho}{64\pi J}$ on total area $\ge \frac14$.
3. *(a)* Define $\phi(z) := \sup_{q \in D^c}\big(z\cdot q - \frac12|q|^2\big) = \frac12|z|^2 - \frac12 r(z)^2$. Since $z\cdot q - \frac12|q|^2 = \frac12|z|^2 - \frac12|z - q|^2 \le \frac12|z|^2$ and $D^c$ is closed and nonempty, $\phi$ is finite everywhere and convex on $\mathbb R^2$. On the full-measure set $D_{\mathrm{diff}} \subset D$ where $r$ (hence $\phi$) is differentiable, every closest point $q \in D^c$ achieves the supremum and hence lies in $\partial\phi(z) = \{\nabla\phi(z)\}$, so the closest point $p(z) = \nabla\phi(z) \in \partial D$ is unique and $w_\theta(z) \in B_{r(z)}(z) \subset D$ for every $\theta \in [0, 1)$. By monotonicity of the convex subdifferential, $(p(z_1) - p(z_2))\cdot(z_1 - z_2) \ge 0$ for all $z_1, z_2 \in D_{\mathrm{diff}}$, whence
   $$
   \big(w_\theta(z_1) - w_\theta(z_2)\big)\cdot(z_1 - z_2)
   = (1 - \theta)|z_1 - z_2|^2 + \theta\big(p(z_1) - p(z_2)\big)\cdot(z_1 - z_2)
   \ge (1 - \theta)|z_1 - z_2|^2,
   $$
   so $|w_\theta(z_1) - w_\theta(z_2)| \ge (1 - \theta)|z_1 - z_2|$. Thus $w_\theta : D_{\mathrm{diff}} \to D$ is injective and $w_\theta^{-1} : w_\theta(D_{\mathrm{diff}}) \to D_{\mathrm{diff}}$ is $(1 - \theta)^{-1}$-Lipschitz. Extending $w_\theta^{-1}$ to a $(1 - \theta)^{-1}$-Lipschitz map $\Phi_\theta : \mathbb R^2 \to \mathbb R^2$ by Kirszbraun's theorem, for every $t > 0$ the level sets $E_t := \{z \in D_{\mathrm{diff}} : g(w_\theta(z))^p > t\}$ and $A_t := \{w \in D : g(w)^p > t\}$ satisfy $E_t \subset \Phi_\theta(A_t)$, whence $|E_t| \le (1 - \theta)^{-2}|A_t|$. Integrating over $t > 0$ gives $\int_D g(w_\theta(z))^p\,dz \le (1 - \theta)^{-2}\int_D g(w)^p\,dw$, and Minkowski's integral inequality for $p > 2$ gives (9.2) via $\int_0^1 (1 - \theta)^{-2/p}\,d\theta = \frac{p}{p - 2}$.

   *(b)* Put $a := \sigma'_{\min} \le \frac{r_k}{16} \le \frac{\rho}{256}$. Define the $C^{1,1}$ odd cutoff $\eta_0(s) := s\,\chi_0(|s|)$ where $\chi_0(s) = 1$ on $[0, \frac{11}{20}]$, $\chi_0(s) = \frac12(1 + \cos(\frac{5\pi}{2}(s - \frac{11}{20})))$ on $[\frac{11}{20}, \frac{19}{20}]$, and $\chi_0(s) = 0$ on $[\frac{19}{20}, \infty)$, so $\|\eta_0\|_{L^1} \le 1$, $\|\eta_0'\|_{L^1} \le 4$, and $\|\eta_0''\|_{L^1} \le 4 + 5\pi < 20$. Convolving $\eta_0$ with an even nonnegative $C_c^\infty(-\frac{1}{40}, \frac{1}{40})$ mollifier preserves linearity on $[-\frac12, \frac12]$ and yields an odd $\eta_{\mathrm{odd}} \in C_c^\infty((-1, 1))$ with $\eta_{\mathrm{odd}}(s) = s$ on $[-\frac12, \frac12]$, $\|\eta_{\mathrm{odd}}\|_{L^1} \le 1$, $\|\eta'_{\mathrm{odd}}\|_{L^1} \le 4$, and $\|\eta''_{\mathrm{odd}}\|_{L^1} \le 20$. Define the steady stream function
   $$
   \psi(x_1, x_2) \ :=\ a\rho\,\eta_{\mathrm{odd}}\!\left(\frac{x_1}{a}\right)\eta_{\mathrm{odd}}\!\left(\frac{x_2}{\rho}\right),
   \qquad b_{\mathrm{sad}} := \nabla^\perp\psi = (\partial_2\psi, -\partial_1\psi),
   $$
   supported in $(-a, a)\times(-\rho, \rho) \subset [-\frac12, \frac12)^2 = \mathbb T^2$. On $[-\frac a2, \frac a2]\times[-\frac\rho 2, \frac\rho 2]$, $\psi(x_1, x_2) = x_1 x_2$ and $b_{\mathrm{sad}}(x_1, x_2) = (x_1, -x_2)$. Using $|D b_{\mathrm{sad}}|_F \le |\partial_{11}\psi| + \sqrt{2}|\partial_{12}\psi| + |\partial_{22}\psi|$ and $a \le \frac{\rho}{256}$,
   $$
   \int_{\mathbb T^2} |D b_{\mathrm{sad}}|_F\,dx
   \ \le\ \rho^2\|\eta''_{\mathrm{odd}}\|_1\|\eta_{\mathrm{odd}}\|_1 + \sqrt{2}\,a\rho\|\eta'_{\mathrm{odd}}\|_1^2 + a^2\|\eta_{\mathrm{odd}}\|_1\|\eta''_{\mathrm{odd}}\|_1
   \ \le\ 20\rho^2 + 16\sqrt{2}\,a\rho + 20 a^2 \ <\ 22\,\rho^2.
   $$
   Running $b_{\mathrm{sad}}$ for time $T := \log\frac{\rho}{a}$ (equivalently $T b_{\mathrm{sad}}$ on $[0, 1]$) has total cost $\le 22\rho^2\log\frac{\rho}{a}$.

   Consider every center $\hat c \in [-\frac{\rho}{8}, \frac{\rho}{8}]\times[\frac{9\rho}{16}, \frac{5\rho}{8}]$ (area $\frac{\rho^2}{64}$):
   - Since $|\hat c| \le \frac{\sqrt{26}}{8}\rho < 0.64\rho$ and $4 r_k \le \frac{\rho}{4}$, we have $B_{4 r_k}(0) \subset B_{0.89\rho}(\hat c) \subset B_\rho(\hat c)$. Similarly, all four corners $(\pm a, 0)$ and $(\pm a, \rho)$ lie strictly inside $B_\rho(\hat c)$ (at distance $\le 0.65\rho < \rho$ from $\hat c$), so the rectangle $[-a, a]\times[0, \rho] \subset B_\rho(\hat c)$.
   - Because $\eta_{\mathrm{odd}}(0) = \eta_{\mathrm{odd}}(\pm 1) = 0$, $b_{\mathrm{sad}}$ is tangent to all four edges of $[-a, a]\times[0, \rho]$; by ODE uniqueness, $[-a, a]\times[0, \rho]$ is flow-invariant under $\widetilde X_T$, giving $[-a, a]\times[0, \rho] \subset \widetilde X_T(B_\rho(\hat c)) = D_T(\hat c)$. Moreover, every $z \in B_{4 r_k}(0)$ with $|z_1| > a$ lies outside $\operatorname{supp}(b_{\mathrm{sad}})$ and is fixed by $\widetilde X_T$, so $z \in D_T(\hat c)$ as well. Hence $B_{4 r_k}(0) \cap D_T(\hat c)^c \subset [-a, a]\times[-4 r_k, 0]$.
   - The lower intersection $(0, y_-(\hat c))$ of $\partial B_\rho(\hat c)$ with $\{x_1 = 0\}$ satisfies $y_-(\hat c) = \hat c_2 - \sqrt{\rho^2 - \hat c_1^2} \in [-0.44\rho, -0.36\rho] \subset [-\frac\rho 2, -\frac\rho 4]$. Along $\{x_1 = 0\} \cap \{x_2 \in [-\frac\rho 2, 0]\}$, $b_{\mathrm{sad}}(0, x_2) = (0, -x_2)$, so $p_0(\hat c) := \widetilde X_T(0, y_-(\hat c)) = (0, y_0)$ with $y_0 := \frac{a}{\rho} y_-(\hat c) \in [-\frac a2, -\frac a4]$ lies in $B_{a/2}(0) \cap \partial D_T(\hat c)$.
   - For every $z$ in the upper cone $A_+ := \{r_k < |z| < \frac32 r_k,\; |z_1| \le \frac14 z_2\}$ (area $\frac54\arctan(\frac14)\,r_k^2 > \frac14 r_k^2$, with $z_2 > \frac34 r_k$), we have $r(z) \le |z - p_0(\hat c)| < \frac32 r_k + \frac a2 < 2 r_k$ and $r(z) \ge \min(\frac52 r_k, z_2) > \frac12 r_k$, so $r(z) \in (\frac12 r_k, 2 r_k)$ and $p(z) \in [-a, a]\times[-4 r_k, 0]$. For any $q = (q_1, q_2) \in [-a, a]\times[-4 r_k, -2 a]$,
     $$
     |z - q|^2 - |z - p_0(\hat c)|^2
     = (q_1^2 - 2 z_1 q_1) + (q_2^2 - y_0^2) + 2 z_2(y_0 - q_2)
     > -\tfrac12 a z_2 + 0 + 3 a z_2 = \tfrac52 a z_2 > 0,
     $$
     forcing $p(z) \in [-a, a]\times(-2 a, 0]$.

   Finally, put $x_* := (4 a, 0)$: every $q \in [-a, a]\times[-2 a, 0]$ lies in the annulus $3 a \le |q - x_*| \le \sqrt{29}\,a < 6 a$. Fix a smooth radial profile $\phi_0 \in C_c^\infty([0, 8))$ equal to $1$ on $[0, 2]$ with $\phi_0'(s) = -\frac14$ on $[3, 6]$, and define $w(x) := \nabla^\perp\big(c_w\,\phi_0(|x - x_*|/a)\big)$ where $c_w := \big(2\pi\int_0^8 \sqrt{\phi_0''(s)^2 + (\phi_0'(s)/s)^2}\,s\,ds\big)^{-1} > 0$. By radial scale invariance, $\operatorname{cost}(w) = 1$, $\operatorname{supp}(w) \subset B_{8 a}(x_*)$ (self-displacement $\le 16 a$), and $|w(q)| = \frac{c_w}{4 a}$ everywhere on $[-a, a]\times[-2 a, 0]$. Integrating over $\hat c \in [-\frac\rho 8, \frac\rho 8]\times[\frac{9\rho}{16}, \frac{5\rho}{8}]$ and $z \in A_+$ yields (9.3) with $c_0 := \frac{c_w}{2048\pi}$. $\square$

---

### 9.2 $\gamma$-Free Upgrade of Carbon §13's Signed Doubling Reduction: $L^{1/52} \to L^{1/4}/\sqrt{\log L}$ [PROVED — 2026-11-26 21:10 EST]

We now insert our $\gamma$-free Lemma 8.2 (Steps 1–2) and compactly supported iterated kernels $K_m$ directly into the signed full-time doubling framework of `refs/carbon-notes.md` §13 (Theorems 13.1–13.2), eliminating the rank-2 threshold $\gamma$, the rank-2 set $Z_{\mathrm{two}}$, the $\gamma^{-5/2}$ loss, and Gaussian tails $\Lambda_0$ completely.

**Theorem 9.2 ($\gamma$-free signed doubling reduction and $L^{1/4}/\sqrt{\log L}$ conditional bound).** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$ and $\operatorname{cost}(b) = c \in (0, 1]$, let $R \ge 2^{40}$ ($R_1 := \lfloor\sqrt{R}\rfloor$, $K_1 := \lfloor\log_2 R_1\rfloor$), let $h \in \mathbb R^2\setminus\{0\}$ with $\rho := |h| \in (0, \frac{1}{16\sqrt{R}}]$, put $r_k := 2^k\rho$, and set $\Omega_{R, h}(b) := \{u \in \mathbb T^2 : |w_h(1, \hat u)| > R\rho\}$ and $\alpha := |\Omega_{R, h}(b)| > 0$. For each $u \in \Omega_{R, h}(b)$ and $k \in \{1, \dots, K_1\}$, define the exit/re-entry doubling interval $I_k(u) := [\alpha_k(u), \sigma_k(u)]$ by $\sigma_k(u) := \inf\{t \in [0, 1] : |w_h(t, \hat u)| = r_k\}$ and $\alpha_k(u) := \sup\{t \in [0, \sigma_k(u)] : |w_h(t, \hat u)| = r_{k-1}\}$. Let $K_* \ge 2$, $J \ge 1$, $M_0 \ge 8$, and $\eta_0 \in (0, \frac14]$ satisfy $J(K_* + \lceil\log_2(160 M_0)\rceil + 2) \le K_1 - 10$.*
1. *(Scale-stable block with $\gamma$-free full-time control)* *There exist a consecutive block $\mathcal K_* = \{k_0 + 1, \dots, k_0 + K_*\} \subset \{1, \dots, K_1 - 10\}$, an exact grid $\{S_i = y_i + [-r_{\max}, r_{\max})^2\}$ of spacing $2 r_{\max} = 1/N_g$ ($r_{\max} \in [r_{k_0 + K_*}, 2 r_{k_0 + K_*})$), a compactly supported smoothing $b' = b * K'_m$ at scale $\sigma' = r_{k_0}/M_0$, and an $SO(2)$-frame $\{e_i(t), n_i(t)\}$ on each $(t, i)$ such that — defining on $T_{\mathcal K_*}(u) := \{t \in [0, 1] : r_{k_0} \le |w_h(t, \hat u)| < r_{k_0 + K_*}\}$ (with unique $k = k(t, u) \in \mathcal K_*$ and unique $i = i(t, u)$ with $X_t(u) \in S_i$) the pure misaligned tangential shear step*
   $$
   V^{\mathrm{mis}}_{u, k}(t) \ :=\ \mathbf 1_{\{|w_h(t, \hat u)\cdot n_i(t)| > \eta_0 r_k\}}\,\Big(\big(b'(t, \widehat X_t(\hat u + h)) - b'(t, \widehat X_t(\hat u))\big)\cdot e_i(t)\Big)\,e_i(t)
   \tag{9.4}
   $$
   *and $V^{\mathrm{good}}_{u, k}(t) := \dot w_h(t, \hat u) - V^{\mathrm{mis}}_{u, k}(t)$ — the entire non-misaligned contribution (sub-$\sigma'$ error, bounded Rank-2 rotations, alignment/Rank-2 error, and aligned shear steps) satisfies*
   $$
   \int_{\Omega_{R, h}(b)}\int_{T_{\mathcal K_*}(u)} \frac{|V^{\mathrm{good}}_{u, k(t, u)}(t)|}{r_{k(t, u)-1}}\,dt\,du
   \ \le\ c\,\mathcal B_{\mathrm{gf}},
   \qquad
   \mathcal B_{\mathrm{gf}} \ :=\ \frac{8}{M_0} + 430 + 2\cdot 10^5\,\eta_0 K_* + 5\cdot 10^7\,K_*\frac{1 + \log(1 + \sqrt{J})}{\sqrt{J}},
   \tag{9.5}
   $$
   *and the signed misaligned doubling integral and misaligned-doubling count $N_{\mathrm{mis}}(u) := \#\{k \in \mathcal K_* : \frac{1}{r_{k-1}}|\int_{I_k(u)} V^{\mathrm{mis}}_{u, k}(t)\,dt| \ge \frac12\}$ satisfy*
   $$
   \alpha\,K_* \ \le\ c\,\mathcal B_{\mathrm{gf}} + \widetilde{\mathcal I}^{\mathrm{mis}}_{\mathrm{gf}}(\mathcal K_*),
   \qquad
   \int_{\Omega_{R, h}(b)} N_{\mathrm{mis}}(u)\,du \ \ge\ \alpha\,K_* - 2 c\,\mathcal B_{\mathrm{gf}},
   \tag{9.6}
   $$
   *where $\widetilde{\mathcal I}^{\mathrm{mis}}_{\mathrm{gf}}(\mathcal K_*) := \int_{\Omega_{R, h}(b)}\sum_{k\in\mathcal K_*} \frac{1}{r_{k-1}}\big|\int_{I_k(u)} V^{\mathrm{mis}}_{u, k}(t)\,dt\big|\,du$.*
2. *(Upgraded conditional power-of-$L$ bound: $L^{1/52} \to L^{1/4}/\sqrt{\log L}$)* *Setting $M_0 := \lceil\frac{128}{\alpha}\rceil$, $K_* := \lceil\frac{6880}{\alpha}\rceil$, $\eta_0 := \frac{\alpha}{3.2\cdot 10^6}$, and $J := \lceil 10^{22}\alpha^{-2}(\log\frac{e}{\alpha})^2\rceil$, the block budget satisfies $J(K_* + \lceil\log_2(160 M_0)\rceil + 2) + 10 < 10^{26}\alpha^{-3}(\log\frac{e}{\alpha})^2$ and $c\,\mathcal B_{\mathrm{gf}} < \frac14\alpha K_*$. Hence whenever $\alpha \ge 10^9\frac{(\log\log R)^{2/3}}{(\log R)^{1/3}}$ (so $K_1 \ge 10^{26}\alpha^{-3}(\log\frac{e}{\alpha})^2$), one necessarily has $\widetilde{\mathcal I}^{\mathrm{mis}}_{\mathrm{gf}}(\mathcal K_*) > \frac34\alpha K_*$ and $|\{u \in \Omega_{R, h}(b) : N_{\mathrm{mis}}(u) > \frac14 K_*\}| > \frac13\alpha$. Consequently, any universal bound $\widetilde{\mathcal I}^{\mathrm{mis}}_{\mathrm{gf}}(\mathcal K_*) \le \frac12\alpha K_*$ (or $\int_{\Omega_{R, h}(b)} N_{\mathrm{mis}}(u)\,du \le \frac12\alpha K_*$) for unit-cost flows implies (for all $R \ge 2^{40}$ and all sufficiently small $\varepsilon > 0$)*
   $$
   \omega_*(R) \ \le\ 10^9\,\frac{(\log\log R)^{2/3}}{(\log R)^{1/3}}
   \qquad\text{and}\qquad
   M(\varepsilon) \ \ge\ c_0\,\frac{L^{1/4}}{\sqrt{\log L}}
   \tag{9.7}
   $$
   *(upgrading `refs/carbon-notes.md` Theorem 12.2(2)'s conditional $L^{1/52}$ exponent by a factor of $13$).*

*Proof.*
**Step 1 (Compactly supported nested blocks and $\gamma$-free Lemma 8.2).** Set $S := K_* + \lceil\log_2(160 M_0)\rceil + 2$. For $m = 0, \dots, J - 1$, put $k_{\mathrm{top}, m} := K_1 - 10 - m S$, $k_{\mathrm{bot}, m} := k_{\mathrm{top}, m} - K_*$, $\mathcal K^{(m)} := \{k_{\mathrm{bot}, m} + 1, \dots, k_{\mathrm{top}, m}\}$, $N_{g, m} := \lfloor\frac{1}{2 r_{k_{\mathrm{top}, m}}}\rfloor$, $r'_{\max, m} := \frac{1}{2 N_{g, m}} \in [r_{k_{\mathrm{top}, m}}, 2 r_{k_{\mathrm{top}, m}})$, $\sigma_m := 160\,r'_{\max, m}$, and $\sigma'_m := r_{k_{\mathrm{bot}, m}}/M_0$. Because $\rho \le \frac{1}{16\sqrt{R}}$ and $k_{\mathrm{top}, m} \le K_1 - 10$, we have $r_{k_{\mathrm{top}, m}} \le 2^{-10} R_1\rho \le 2^{-14}$, whence $N_{g, m} \ge 2^{13} > 8000$ and $2\sigma_0 < 640 r_{k_{\mathrm{top}, 0}} \le \frac{5}{128} < \frac12$. Since $k_{\mathrm{top}, m+1} = k_{\mathrm{bot}, m} - \lceil\log_2(160 M_0)\rceil - 2$ and $M_0 \ge 8$, $K_* \ge 2$, both $\sigma_{m+1} < 320 r_{k_{\mathrm{top}, m+1}} \le \frac12\sigma'_m$ and $\sigma'_m \le \frac18 r_{k_{\mathrm{top}, m}} < \frac12\sigma_m$ hold, so $\sigma_0 > \sigma'_0 > \sigma_1 > \cdots > \sigma'_{J-1}$ shrinks by at least $2$ at every step. Define the iterated compactly supported kernels of §8.3 inductively from the bottom: $K'_{J-1} := \varphi_{\sigma'_{J-1}}$, $K_m := \varphi_{\sigma_m} * K'_m$, $K'_m := \varphi_{\sigma'_m} * K_{m+1}$ (hence $\operatorname{supp}(K'_m) \subset B_{2\sigma'_m}(0)$). By monotonicity of $\mathcal M(K) := \int_0^1\|(D_x b)*K\|_{L^1}\,dt$, fix $m \in \{0, \dots, J - 1\}$ with $\mathcal M(K'_m) - \mathcal M(K_m) \le \frac{c}{J}$, and drop the index $m$: write $\mathcal K_* = \{k_0 + 1, \dots, k_0 + K_*\}$, $r_{\max} := r'_{\max, m}$, $\sigma := 160 r_{\max}$, $r := 40 r_{\max}$ ($2r = \sigma/2$), $b' := b * K'_m$, $F := D_x b'$, $\bar F := F * \varphi_\sigma = (D_x b)*K_m$.

Averaging over grid offsets $\xi \in [0, 2 r_{\max})^2$ verbatim as in Proposition 8.3 Step 2 (eq. (8.13)) selects a fixed exact grid $\{S_i = y_i + [-r_{\max}, r_{\max})^2\}$ with $\int_0^1\sum_i \nu_i(t)\,dt < 2\cdot 10^4 c/\sqrt{J}$ and $\sum_i m_i(t) \le 5300\,c(t)$. Applying Lemma 8.2 Steps 1–2 on $B_{2r}(y_i)$ for each $(t, i)$ (or taking $\{e_1, e_2\}$, $\phi_{2, i} \equiv 0$, $E_i = F$ where $\bar F(t, y_i) = 0$) yields an $SO(2)$-frame $\{e_i(t), n_i(t)\}$ and $\phi_{2, i} \in C^\infty(B_r(y_i))$ with $|\phi_{2, i}| \le \frac{2 m_i(t)}{r^2}$ such that, writing $V_1 := b'\cdot e_i$ and $V_2 := b'\cdot n_i$ in rotated coordinates on $B_{r/2}(y_i)$:
$$
|\partial_1 V_1| \le |E_i|_F, \qquad |\partial_2 V_1| \le |F|_F, \qquad |\nabla V_2| \le |\phi_{2, i}| + |\widetilde E_i|_F,
\qquad \int_{B_{r/2}(y_i)} |\widetilde E_i|_F \le 146\,\nu_i\left(1 + \log^+\frac{m_i}{\nu_i}\right).
$$

**Step 2 (Elementary 2-line polar Riesz inequality and bounds on all good terms).** For any $g \in C^1(\overline{B_D(z)\cup B_D(z')})$ with $D := |z' - z| > 0$, averaging $|g(z') - g(z)| \le |g(z') - g(y)| + |g(z) - g(y)|$ over $y \in B_{D/2}(\frac{z + z'}{2})$ (area $\frac{\pi}{4} D^2$, $|y - z|, |y - z'| \le D$) and integrating in polar coordinates $y = z + \rho_y\omega$ ($\int_s^D \rho_y\,d\rho_y \le \frac12 D^2$) yields
$$
\big|g(z') - g(z)\big| \ \le\ \frac{2}{\pi}\int_{B_D(z)} \frac{|\nabla g(\zeta)|}{|\zeta - z|}\,d\zeta + \frac{2}{\pi}\int_{B_D(z')} \frac{|\nabla g(\zeta)|}{|\zeta - z'|}\,d\zeta.
\tag{9.8}
$$
For $u \in \Omega_{R, h}(b)$ and $t \in T_{\mathcal K_*}(u)$ with $k = k(t, u)$ and $X_t(u) \in S_i$, put $z := \widehat X_t(\hat u)$ and $z' := \widehat X_t(\hat u + h)$ ($D = |w_h(t, \hat u)| \in [r_{k-1}, r_k)$, $r_k \le r_{\max}$, so $B_{4 r_{\max}}(z)\cup B_{4 r_{\max}}(z') \subset B_{8 r_{\max}}(y_i) \subset B_{r/2}(y_i)$):
1. *Sub-$\sigma'$ smoothing error ($b - b'$):* Since $\operatorname{supp}(K'_m) \subset B_{2\sigma'}(0)$, $\|b - b'\|_{L^1} \le 2\sigma' c(t)$. Area-preservation of $u \mapsto X_t(u)$ and $u \mapsto X_t(u + h)$ and summing over $k \in \mathcal K_*$ gives $\le \sum_{k=k_0+1}^{k_0+K_*} \frac{4\sigma'}{r_{k-1}} c < \frac{8}{M_0} c$.
2. *Normal component ($V_2(z') - V_2(z)$):* Apply (9.8) to $V_2$ with $|\nabla V_2| \le |\phi_{2, i}| + |\widetilde E_i|_F$:
   - *Bounded part $|\phi_{2, i}| \le \frac{2 m_i}{r^2}$:* Using $\int_{B_D(z)} \frac{d\zeta}{|\zeta - z|} = 2\pi D$ and $D < r_k = 2 r_{k-1}$, both balls contribute $\frac{1}{r_{k-1}}\cdot\frac{2}{\pi}\cdot 2\cdot\frac{2 m_i}{r^2}\cdot 2\pi D < \frac{32 m_i}{r^2}$ pointwise (with unique $k(t, u)$ at each $(t, u)$, so no sum over $k$). Integrating over $X_t(u) \in S_i$ ($|S_i| = 4 r_{\max}^2 = \frac{r^2}{400}$) and summing over $i$ gives $\int_0^1 \sum_i |S_i|\frac{32 m_i}{r^2}\,dt \le \frac{32}{400}\cdot 5300 c = 424 c < 430 c$.
   - *Error part $|\widetilde E_i|_F$:* For each $k \in \mathcal K_*$, Tonelli over $z = X_t(u) \in S_i$ and $z' = X_t(u + h)$ with $\frac{1}{r_{k-1}}\cdot\frac{2}{\pi}\int_{B_{r_k}(\zeta)} \frac{dz}{|z - \zeta|} = 8$ gives $\le 16\sum_i \|\widetilde E_i\|_{L^1(B_{r/2}(y_i))}$. Summing over $k \in \mathcal K_*$ and applying concave Jensen as in Proposition 8.3 Step 4 yields $\le 16\cdot 146\cdot 2\cdot 10^4 K_* \frac{c(1 + \log(1 + \sqrt{J}))}{\sqrt{J}} < 4.7\cdot 10^7 K_* \frac{c(1 + \log(1 + \sqrt{J}))}{\sqrt{J}}$.
3. *Aligned tangential component ($\mathbf 1_{\{|w_h\cdot n_i| \le \eta_0 r_k\}}(V_1(z') - V_1(z))$):* Rescale to $(\tilde x_1, \tilde x_2) := (x_1, \eta_0^{-1} x_2)$, so $\widetilde D := |\tilde z' - \tilde z| < \sqrt{2}\,r_k$ and every $\tilde\zeta \in B_{\widetilde D}(\tilde z)$ has $|\zeta - z| \le \widetilde D < \sqrt2 r_k \le \sqrt2 r_{\max}$, staying strictly inside $B_{r/2}(y_i)$. Applying (9.8) in $\tilde x$-coordinates with $|\nabla_{\tilde x} V_1| \le |E_i|_F + \eta_0|F|_F$, changing back ($d\tilde\zeta = \eta_0^{-1} d\zeta$, $dz = \eta_0\,d\tilde z$ cancelling $\eta_0$!), and applying Tonelli gives at most $\frac{1}{r_{k-1}}\cdot\frac{2}{\pi}\cdot 2\cdot 2\pi\sqrt2 r_k(\nu_i + \eta_0 m_i) = 16\sqrt2(\nu_i + \eta_0 m_i) < 23(\nu_i + \eta_0 m_i)$ per tile and scale. Summing over $i$ and $k \in \mathcal K_*$ yields $\le 23\cdot 5300\,\eta_0 K_* c + 23\cdot 2\cdot 10^4 K_* c/\sqrt{J} < 2\cdot 10^5\eta_0 K_* c + 5\cdot 10^5 K_* c/\sqrt{J}$.

Summing items 1–3 proves (9.5). On each open doubling interval $(\alpha_k(u), \sigma_k(u)) \subset T_{\mathcal K_*}(u)$ ($k \in \mathcal K_*$, pairwise disjoint in $k$), $k(t, u) \equiv k$ and
$$
1 \ \le\ \frac{|w_h(\sigma_k(u), \hat u) - w_h(\alpha_k(u), \hat u)|}{r_{k-1}}
\ \le\ \frac{1}{r_{k-1}}\int_{I_k(u)} |V^{\mathrm{good}}_{u, k}(t)|\,dt + \frac{1}{r_{k-1}}\left|\int_{I_k(u)} V^{\mathrm{mis}}_{u, k}(t)\,dt\right|.
$$
Summing over $k \in \mathcal K_*$ and integrating over $u \in \Omega_{R, h}(b)$ proves the first inequality in (9.6). Moreover, every $(u, k)$ with $\frac{1}{r_{k-1}}|\int_{I_k(u)} V^{\mathrm{mis}}_{u, k}\,dt| < \frac12$ satisfies $\frac{1}{r_{k-1}}\int_{I_k(u)} |V^{\mathrm{good}}_{u, k}|\,dt > \frac12$, so summing $1 - \mathbf 1_{\{\frac{1}{r_{k-1}}|\int_{I_k} V^{\mathrm{mis}}| \ge 1/2\}} \le \frac{2}{r_{k-1}}\int_{I_k(u)}|V^{\mathrm{good}}_{u, k}|\,dt$ over $k \in \mathcal K_*$ and integrating over $\Omega_{R, h}(b)$ yields the second inequality in (9.6).

**Step 3 (Parameter closure for Part 2).** With $M_0 = \lceil\frac{128}{\alpha}\rceil$, $K_* = \lceil\frac{6880}{\alpha}\rceil$, $\eta_0 = \frac{\alpha}{3.2\cdot 10^6}$, and $J = \lceil 10^{22}\alpha^{-2}(\log\frac{e}{\alpha})^2\rceil$, direct substitution gives $c\,\mathcal B_{\mathrm{gf}} < \frac14\alpha K_*$ (so $\widetilde{\mathcal I}^{\mathrm{mis}}_{\mathrm{gf}}(\mathcal K_*) > \frac34\alpha K_*$ and $\int_{\Omega_{R, h}(b)} N_{\mathrm{mis}}(u)\,du > \frac12\alpha K_*$, whence Markov against $N_{\mathrm{mis}}(u) \le K_*$ yields $|\{N_{\mathrm{mis}} > \frac14 K_*\}| > \frac13\alpha$) and $J S + 10 < 10^{26}\alpha^{-3}(\log\frac{e}{\alpha})^2$. Whenever $\alpha \in [10^9(\log\log R)^{2/3}(\log R)^{-1/3}, 1]$ (which forces $\log R > 10^{30}$ and $\log\frac{e}{\alpha} < \frac12\log\log R$), we have $10^{26}\alpha^{-3}(\log\frac{e}{\alpha})^2 < \frac{1}{40}\log R < 0.7\log R - 2 < K_1$. To cover all $0 < |h| \le \frac18$ in $\omega_*(R)$: when $|h| \in (\frac{1}{16\sqrt{R}}, \frac18]$, subtracting the spatial mean $\int_{\mathbb T^2} b(t, \cdot)$ leaves $w_h$ unchanged and gives $\|D\|_{L^1(\mathbb T^2)} \le \int_0^1 \|b(t, \cdot)\|_{L^1}\,dt \le \sqrt{2}\,\operatorname{cost}(b) \le \sqrt{2}$ (by Lemma 2.4), so Markov yields $|\Omega_{R, h}(b)| \le \frac{|h| + 2\|D\|_{L^1}}{R|h|} \le \frac{1}{R} + \frac{32\sqrt{2}}{\sqrt{R}} < \frac{48}{\sqrt{R}} < 10^9\frac{(\log\log R)^{2/3}}{(\log R)^{1/3}}$ for all $R \ge 2^{40}$. Finally, given $\omega_*(R) \le C_1(\log\log R)^{2/3}(\log R)^{-1/3}$ ($C_1 := 10^9$, $R \ge 2^{40}$), applying Theorem 7.3 eq. (7.6) with $A := \max(600 C_1 N, e^4)$ and $R := \max(2^{40}, \exp(A^3(\log A)^2))$ (where $\log\log R < 4\log A$ gives $\omega_*(R) \le \frac{3 C_1}{A} \le \frac{1}{200 N}$) yields $N\log(4 R) > L - \log 32$, hence $N^4(\log(e N))^2 \ge c'_0 L$ and $M(\varepsilon) \ge c_0 L^{1/4}/\sqrt{\log L}$, proving (9.7). $\square$

---

### 9.3 Exact Linear-Field $O(1)$ Bound vs 2-Adic Chirp $\Theta(\log(1/\delta))$ Obstruction for the Bianchini Semi-Norm Derivative [PROVED — 2026-11-26 21:10 EST]

In Theorem 5.7 Step 3 (`research.md` lines 1160–1161), the exact derivative of the truncated Bianchini semi-norm $\|\mathbf 1_{A_t}\|_{B(\delta)}$ under a smooth divergence-free velocity field $b$ is the bilinear form
$$
\mathcal D_\delta(f_A, b) \ :=\ \frac{1}{2\pi}\int_{\delta < |u| < 1/4}\int_{\mathbb T^2} f_A(z)\,f_A(z + u)\,\frac{\big(b(z + u) - b(z)\big)\cdot u}{|u|^4}\,dz\,du
\qquad (f_A := \mathbf 1_A - \mathbf 1_{A^c} \in \{\pm 1\}).
$$
We show that although the naive $|f_A| = 1$ estimate of Theorem 5.7 loses $\log(1/\delta)$ unnecessarily on **linear** traceless fields (where Plancherel gives $O(1)$!), the $\Theta(\log(1/\delta))$ growth is **genuine** even for a single smooth step-jump vertical shear of cost $2$.

**Proposition 9.3 (Linear-field $O(1)$ bound vs 2-adic chirp obstruction for $\mathcal D_\delta$).**
1. *(Exact $O(1)$ bound for linear traceless gradients)* *For every traceless $2\times 2$ matrix $A$ ($\operatorname{tr} A = 0$), every real-valued $f \in L^2(\mathbb T^2)$, and every $\delta \in (0, \frac14)$,*
   $$
   \left|\frac{1}{2\pi}\int_{\delta < |u| < 1/4}\int_{\mathbb T^2} f(z)\,f(z + u)\,\frac{(A u)\cdot u}{|u|^4}\,dz\,du\right|
   \ \le\ \frac{1}{\sqrt{2}}\,|A|_F\,\|f\|_{L^2(\mathbb T^2)}^2.
   \tag{9.9}
   $$
2. *(Exact $\Theta(\log(1/\delta))$ single-time chirp obstruction on a cost-$2$ step-jump shear)* *For every $\delta \in (0, 2^{-16}]$, there exist a smooth steady vertical shear $b_\mu(z) = (0, g_\mu(z_1))$ with $\operatorname{cost}(b_\mu) = 2$ and a measurable set $A \subset \mathbb T^2$ such that*
   $$
   \mathcal D_\delta(f_A, b_\mu) \ \ge\ 0.003\,\log_2\!\left(\frac{1}{\delta}\right).
   \tag{9.10}
   $$

*Proof.*
1. By Plancherel on $\mathbb T^2$, the left-hand side of (9.9) equals $\frac{1}{2\pi}\sum_{\xi\in\mathbb Z^2\setminus\{0\}} |\hat f(\xi)|^2 m_A(\xi)$ where $m_A(\xi) := \int_{\delta < |u| < 1/4} e^{2\pi i\xi\cdot u}\frac{(A u)\cdot u}{|u|^4}\,du$ (the $\xi = 0$ mode vanishes since $\operatorname{tr} A = 0$). Writing $(A u)\cdot u = r^2\kappa_A\cos(2\theta - \theta_0)$ with $0 \le \kappa_A \le |A|_F/\sqrt{2}$, using $\int_0^{2\pi} e^{i s\cos\phi}\cos(2\phi)\,d\phi = -2\pi J_2(s)$, and applying the exact Bessel identity $\frac{d}{ds}\big(\frac{J_1(s)}{s}\big) = -\frac{J_2(s)}{s}$ together with $\big|\frac{J_1(s)}{s}\big| = \big|\frac{1}{2\pi s}\int_0^{2\pi}\sin(s\cos\phi)\cos\phi\,d\phi\big| \le \frac{1}{2\pi}\int_0^{2\pi}\cos^2\phi\,d\phi = \frac12$ for all $s > 0$, we obtain $\big|\int_a^b \frac{J_2(s)}{s}\,ds\big| = \big|\frac{J_1(a)}{a} - \frac{J_1(b)}{b}\big| \le 1$ for all $0 < a < b$. Hence $|m_A(\xi)| \le 2\pi\kappa_A \le \sqrt{2}\pi|A|_F$, proving (9.9).
2. Fix $\delta \in (0, 2^{-16}]$, put $M := \lfloor\log_2(1/\delta)\rfloor - 3 \ge 13$ (so $M - 5 > \log_2(1/\delta) - 9 \ge \frac{7}{16}\log_2(1/\delta)$), $\mu := \delta^3 < 2^{-M-1}$, and pick $g_\mu \in C^\infty(\mathbb T; [0, 1])$ equal to $0$ on $[-\frac38, -\mu]$, rising smoothly to $1$ on $[-\mu, \mu]$, equal to $1$ on $[\mu, \frac38]$, and falling smoothly to $0$ on $[\frac38, \frac58]$ ($\operatorname{cost}(b_\mu) = 2$). Define $A \subset \mathbb T^2$ via $f_A(z_1, z_2) := \operatorname{sign}(\cos(2\pi k_m z_2))$ on $-2^{-m} < z_1 \le -2^{-m-1}$ and $f_A(z_1, z_2) := \operatorname{sign}(\sin(2\pi k_m z_2))$ on $2^{-m-1} \le z_1 < 2^{-m}$ for $m = 6, \dots, M$ with $k_m := 2^{m - 3}$, and $f_A(z_1, z_2) := +1$ elsewhere.

   Analyze all pairs $(z, z' = z + u)$ with $\delta < |u| < \frac14$ and $g_\mu(z'_1) \ne g_\mu(z_1)$:
   - *Transition strip $|z_1| \le \mu$ or $|z'_1| \le \mu$:* contributes at most $\frac{4\mu}{2\pi}\int_{\delta < |u| < 1/4} \frac{du}{|u|^3} \le \frac{4\mu}{\delta} = 4\delta^2 < 10^{-8}$.
   - *Return strip $[\frac38, \frac58]$:* if $z_1$ or $z'_1$ lies in $[\frac38, \frac58]$ and $|u| < \frac14$, then both $z_1, z'_1 \in (\frac18, \frac78)$ lie outside $[-\frac{1}{64}, \frac{1}{64}]$, so $f_A(z) = f_A(z') = +1$ and the $u_2$-integral vanishes identically by oddness of $u_2/|u|^4$.
   - *Jump across $z_1 = 0$ (one of $z_1, z'_1$ in $[-\frac38, -\mu]$, the other in $[\mu, \frac38]$):* Because $\operatorname{sign}(\cos(2\pi k_m z_2)) = \frac{4}{\pi}\sum_{j=0}^\infty \frac{(-1)^j}{2j+1}\cos(2\pi(2j+1)k_m z_2)$ and $\operatorname{sign}(\sin(2\pi k_m z_2)) = \frac{4}{\pi}\sum_{j=0}^\infty \frac{1}{2j+1}\sin(2\pi(2j+1)k_m z_2)$ have nonzero Fourier modes exclusively with 2-adic valuation $m - 3$, **all cross-terms between distinct strips $m \ne m'$ and between strips and the constant region $+1$ vanish identically** after integrating in $z_2 \in \mathbb T$.
   - *Matched strip $m \in \{6, \dots, M\}$ ($x := -z_1 \in [2^{-m-1}, 2^{-m}]$, $y := z'_1 \in [2^{-m-1}, 2^{-m}]$, plus the identical symmetric $z'_1 < 0 < z_1$ contribution):* Note $u_1 = x + y \in [2^{-m}, 2^{-m+1}] \subset [8\delta, \frac{1}{32}]$, so $|u| \ge u_1 > \delta$ holds automatically, while $v_0 := \sqrt{\frac{1}{16} - u_1^2} > \frac15$. Putting $X := k_m x, Y := k_m y \in [\frac{1}{16}, \frac18]$ ($S := X + Y \in [\frac18, \frac14]$) and using $\int_{-\infty}^\infty \sin(2\pi n v)\frac{v}{(u_1^2 + v^2)^2}\,dv = \frac{\pi^2 n}{u_1} e^{-2\pi n u_1}$ together with the Leibniz alternating-series bound on $x_j = \frac{e^{-2\pi(2j+1)S}}{2j+1}$ ($x_0 - x_1 = e^{-2\pi S}(1 - \frac13 e^{-4\pi S}) > 0.93\,e^{-2\pi S}$, and $\frac{e^{-2\pi S}}{S} \ge 4 e^{-\pi/2} > 0.831$ on $[\frac18, \frac14]$):
     - Full $v \in \mathbb R$ integral per strip: $\ge \frac{8}{\pi}\int_{1/16}^{1/8}\int_{1/16}^{1/8} 0.93\cdot 0.831\,dX\,dY > 0.0076$.
     - Outer tail $|v| \ge v_0 > \frac15$: since the $z_2$-correlation $C(k_m v) := \int_{\mathbb T}\operatorname{sign}(\cos(2\pi k_m z_2))\operatorname{sign}(\sin(2\pi k_m(z_2 + v)))\,dz_2$ is a $1$-periodic odd triangle wave whose antiderivative $P(s) = \int_0^s C$ satisfies $0 \le P(s) \le \frac14$, and $\psi(v) := \frac{v}{(u_1^2 + v^2)^2}$ is positive and strictly decreasing on $[v_0, \infty)$, integrating by parts once gives $\big|2\int_{v_0}^\infty C(k_m v)\psi(v)\,dv\big| \le \frac{1}{k_m}\psi(v_0) < \frac{1}{k_m v_0^3} < \frac{125}{k_m}$. Multiplying by $\frac{1}{\pi}(2^{-m-1})^2 = \frac{1}{256\pi k_m^2}$ bounds the tail per strip by $\frac{125}{256\pi k_m^3} \le \frac{125}{256\pi\cdot 512} < 0.0004$ (as $k_m \ge 8$).

   Hence each strip $m \in \{6, \dots, M\}$ contributes strictly more than $0.0076 - 0.0004 = 0.0072$, yielding
   $$
   \mathcal D_\delta(f_A, b_\mu) \ >\ 0.0072(M - 5) - 10^{-8} \ >\ 0.0072\cdot\frac{7}{16}\log_2\!\left(\frac{1}{\delta}\right) - 10^{-8} \ >\ 0.003\,\log_2\!\left(\frac{1}{\delta}\right). \qquad \square
   $$

---

### 9.4 Numerical Verification of Section 9 [NUMERICAL — 2026-11-26 21:11 EST]

Verified in `scripts/test_sec9_power_L_program.c` (`clang -O2 -Wall -Wextra -lm`, zero warnings, all 3 test suites `PASS`):
1. **Proposition 9.1 (`test1_prop91`):** Across $50{,}000$ random pairs on each of three nonconvex domains (slit disk, two-pinhole disk, two-segment disk), $\min(p(z_1) - p(z_2))\cdot(z_1 - z_2) = 0.000\times 10^0 \ge 0$ and $\min|w_\theta(z_1) - w_\theta(z_2)|/((1 - \theta)|z_1 - z_2|) = 1.000000 \ge 1$. For the centered anisotropic finger-tip saddle $\psi(x_1, x_2) = a\rho\,\eta_{\mathrm{odd}}(x_1/a)\,\eta_{\mathrm{odd}}(x_2/\rho)$ across $a/\rho \in \{0.1, 0.02, 0.005, 0.001\}$, $\operatorname{cost}/\rho^2 \in \{7.8494, 7.4727, 7.4141, 7.3996\} < 22$ remained flat as $a/\rho \to 0$.
2. **Theorem 9.2 (`test2_thm92`):** Across $\alpha \in \{10^{-1}, 10^{-2}, 10^{-3}, 10^{-4}\}$, $c\,\mathcal B_{\mathrm{gf}}/(\alpha K_*) \in [0.12685, 0.12952] < 0.25$ and $(J S + 10)/(10^{26}\alpha^{-3}(\log\frac{e}{\alpha})^2) \in [0.6880, 0.6882] < 1$ uniformly.
3. **Proposition 9.3 (`test3_prop93`):** The Bessel identity $\int_a^b \frac{J_2(s)}{s}\,ds = \frac{J_1(a)}{a} - \frac{J_1(b)}{b}$ matched Simpson quadrature to $3.94\times 10^{-15}$; on the 2-adic chirp set ($k_m = 2^{m - 3}$), the per-strip Fourier value $c_{\mathrm{strip}} = 0.016659$ matched direct 2D spatial integration on strip $m = 7$ with exact $|u| < \frac14$ cutoff ($0.016653$, relative error $3.72\times 10^{-4}$), growing linearly as $0.01666(M - 5)$ with $\log_2(1/\delta)$.

---

## 10. Multi-Band Weighted Pair-Stretching, Smooth Time-Block Overlap Law, and Sharp No-Go Theorems for Fixed-Ratio Moving Disks (2026-11-26 21:44 EST)

Following the supervisor's division of labor, we systematically investigate the **multi-band fixed-ratio route** (§8.6 item 3): replacing the single large band $R_b = e^{C M}$ of Section 8 by $Q$ bands of smaller or fixed ratio $R_b$ together with weighted moving disks and active-set / time-block localization (`refs/construct-notes.md` Theorem 8.2 & Corollary 8.3). We establish both the sharpest positive multi-band bound attainable from Section 8's $\gamma$-free machinery (**Theorem 10.1**) and four matching structural no-go theorems (**Proposition 10.2**) proving that fixed-ratio moving disks cannot unconditionally reach $\omega_*(R) \le (\log R)^{-c}$ without temporal cancellation:
1. **Theorem 10.1 `[PROVED]` (All-scales weighted pair-stretching and smooth time-block scale-drop overlap inequality):** Combining `refs/construct-notes.md` Theorem 8.2's band-occupancy absorption ($\sum m_q \le m + E_\varepsilon/\log R_b$) with weighted Proposition 8.3 across $3$ strictly nested strides and the exact $Q$-independent **multiscale gradient scale-drop** $\Delta_*(b) \in [0, \operatorname{cost}(b)]$, we prove for every smooth divergence-free flow $b$ of cost $c > 0$, every Borel pair measure $\mu$ of mass $m \in (0, 1]$ ($\mu_1, \mu_2 \le \mathrm{Leb}$), and every $\varepsilon \in (0, \frac{1}{16})$ ($L := \log(1/\varepsilon)$):
   $$
   E_\varepsilon(\mu, X_1) \ \le\ 210\,m \ +\ 10^{28}\,\max\!\left(\sqrt{m\,c\,L},\;\; \frac{c\,L}{\log\!\big(e + \frac{c\,L}{\Delta_*(b)}\big)}\right).
   $$
   Subadditivity across any $K$-block time partition $X_1 = G_K\circ\cdots\circ G_1$ yields a smooth-flow analogue of `refs/construct-notes.md` Corollary 8.3, giving an unconditional $\Omega(\log L)$ recovery via weighted pair-stretching (plus linear-in-$c$ decay $\omega_*(R; c) \le C c/\log\log R$), and proving unconditional **power-of-$L$ bounds $M(\varepsilon) \ge c_0 L^\gamma$** ($\gamma \in (0, 1]$) for every flow whose multiscale scale-drop satisfies $\Delta_*(b) \le M e^{-L^\gamma}$.
2. **Proposition 10.2 `[PROVED]` (Four sharp obstructions to beating $\log L$ via fixed-ratio or single-time moving disks):**
   - *(Part 1 — Steady shear saturation of un-timed fixed-ratio bands):* On a unit-cost steady vertical shear $b(x) = (0, g(x_1))$, for every $R_b \ge e^3$, every $\alpha \in (0, \frac{1}{6 R_b}]$, and **every** $Q \ge 1$, the exact weighted moving-disk energies on $Q$ fixed-ratio bands satisfy $\sum_{q=1}^Q (\mathcal E_q^{(\mathbf 1_{S_0})}(1) - \mathcal E_q^{(\mathbf 1_{S_0})}(0)) \ge \frac{\alpha}{4} Q\log R_b \to \infty$ at cost $\le 1$.
   - *(Part 2 — Sweeping step shear obstruction to space-time disjoint active-set localization):* On a smooth pure vertical sweeping step shear $b_\mu(t, x) = (0, \frac{1}{100} g_\mu(x_1 - t))$ of cost $\frac{1}{100}$ (with $m_{\mathrm{sw}} = 1$, zero rank-2, and a uniformly $2$-bi-Lipschitz flow $X_t$), **every** $Q \ge 1$ admits pairwise disjoint Lagrangian time intervals $J_1(u), \dots, J_Q(u) \subset [0, \frac12]$ generating pairwise disjoint Eulerian active sets $A_q(t) = \{X_t(u) : t \in J_q(u)\}$ ($\sum_{q=1}^Q \mathbf 1_{A_q(t)} \le 1$ everywhere), yet the exact undecoupled moving-disk derivative restricted to $D_t^{(q)}(\hat c)\cap A_q(t)$ still satisfies $\sum_{q=1}^Q \int_0^{1/2}(\cdots)\,dt \ge c_0 Q$.
   - *(Part 3 — Exact $\Omega(\frac{\log\log J}{\log J}\log R_b)$ lower bound on the decoupled energy $\mathcal E(1)$ itself):* Composing the integer-rescaled single-column `sweeping-parallel-bands` flow of Proposition 7.5(2) with a scale-$\rho$ periodic vertical shear of cost $< 1/J$ produces an $O(1)$-cost flow whose **exact** decoupled energy $\mathcal E(1)$ (not merely our upper bound on $\frac{d}{dt}\mathcal E$) satisfies $\mathcal E(1) \ge c_0\frac{\log\log J}{\log J}\log R_b$ against every coarse vertical approximation $v_*$ with $\|\partial_1 v_{*, 2}\|_\infty \le \frac{1}{32 J}$ (including $v_* \equiv 0$ and $w * \varphi_\sigma$). Hence $J \ge R_b^{c_1}$ is strictly necessary for decoupled moving disks, closing Referee #1's Entry 19 item 87 scope question.
   - *(Part 4 — Signed undecoupled slit-disk dipole spike):* On the open slit disk $D = B_\rho(0, \frac\rho 2)\setminus(\{0\}\times[-2\rho, 0])$, a smooth symmetric dipole $w = \nabla^\perp\psi_{\mathrm{dip}}$ of cost $\le 1/J$ supported in $B_{12 a}(0)$ has nonnegative integrand pointwise on $D\setminus B_{24 a}(0)$ and drives the **signed** instantaneous Cooperman derivative above $+\frac{c_1}{2 J}\frac{\rho}{a}$ (even though its time-one integrated displacement is $\le 24 a$).

---

### 10.1 All-Scales Weighted Pair-Stretching and Smooth Time-Block Scale-Drop Overlap Inequality [PROVED — 2026-11-26 21:44 EST]

For any smooth divergence-free velocity field $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with $\operatorname{cost}(b) = c > 0$, define its **multiscale gradient scale-drop**
$$
\Delta_*(b) \ :=\ \operatorname{cost}(b) - \inf_{\substack{\psi \in L^1(\mathbb R^2),\ \psi \ge 0,\ \int\psi = 1\\ \operatorname{supp}(\psi) \subset B_{1/4}(0)}} \int_0^1 \big\|(D_x b(t)) * \psi\big\|_{L^1(\mathbb T^2)}\,dt \ \in\ [0, c],
\tag{10.1}
$$
where convolution on $\mathbb T^2$ is taken against the $\mathbb Z^2$-periodic lift of $D_x b(t)$. Notice that $\Delta_*(b) = 0$ identically for any time-switching ($m_{\mathrm{sw}} = \infty$) 1D shear flow whose positive and negative $g'_t$-supports stay separated by distance $\ge \frac12$ on $\mathbb T$, and $\Delta_*(\bar b) = \Delta_*(b)$ under time reversal $\bar b(t, x) := -b(1 - t, x)$.

For $\varepsilon \in (0, \frac{1}{16})$ ($L := \log(1/\varepsilon)$) and any Borel measure $\mu$ on $\mathbb T^2\times\mathbb T^2$ of mass $m := \mu(\mathbb T^2\times\mathbb T^2) \in (0, 1]$ with marginals $\mu_1, \mu_2 \le \mathrm{Leb}$, write $d_\varepsilon(z, w) := \max(d(z, w), \varepsilon)$ and $E_\varepsilon(\mu, X_1) := \iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(X_1 z, X_1 w)}{d_\varepsilon(z, w)}\,d\mu(z, w)$.

**Theorem 10.1 (Weighted all-scales pair-stretching and smooth time-block overlap law).**
1. *(All-scales weighted pair-stretching for any smooth divergence-free flow)* *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$ and $\operatorname{cost}(b) = c > 0$, let $\varepsilon \in (0, \frac{1}{16})$ ($L := \log(1/\varepsilon)$), and let $\mu$ be any positive Borel measure on $\mathbb T^2\times\mathbb T^2$ of mass $m \in (0, 1]$ with $\mu_1, \mu_2 \le \mathrm{Leb}$. Then (with $\frac{c L}{\log(e + c L/0)} := 0$ when $\Delta_*(b) = 0$)*
   $$
   E_\varepsilon(\mu, X_1)
   \ \le\ 210\,m \ +\ 10^{28}\,\max\!\left(\sqrt{m\,c\,L},\;\; \frac{c\,L}{\log\!\big(e + \frac{c\,L}{\Delta_*(b)}\big)}\right).
   \tag{10.2}
   $$
2. *(Smooth time-block overlap law and power-of-$L$ corollary for scale-coherent flows)* *If $X_1(A_1)$ is $\kappa$-mixed at scale $\varepsilon \in (0, (\kappa/16)^2)$ ($\kappa \in (0, \frac12)$), then for every partition $0 = t_0 < t_1 < \cdots < t_K = 1$ into $K \ge 1$ consecutive time blocks with block restrictions $b_r := b|_{[t_{r-1}, t_r]}$ (costs $c_r > 0$, $\sum_{r=1}^K c_r = M$, multiscale scale-drops $\Delta_r := \Delta_*(b_r)$),*
   $$
   \frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon}
   \ \le\ 27\,\kappa\,K \ +\ 10^{28}\sum_{r=1}^K \max\!\left(\sqrt{\frac{\kappa}{8}\,c_r\,L},\;\; \frac{c_r\,L}{\log\!\big(e + \frac{c_r\,L}{\Delta_r}\big)}\right).
   \tag{10.3}
   $$
   *In particular:*
   - *(Unconditional $\Omega(\log L)$ via $K = 1$)* *for all smooth divergence-free flows $\frac14$-mixing $A_1$ at scale $\varepsilon$, $M(\varepsilon) \ge 10^{-32}\log L - 1$;*
   - *(Unconditional $M(\varepsilon) \ge c_0 L^\gamma$ for scale-coherent flows)* *for any $\gamma \in (0, 1]$, every smooth divergence-free flow $\frac14$-mixing $A_1$ at scale $\varepsilon$ with $\Delta_*(b) \le M e^{-L^\gamma}$ satisfies $M \ge 10^{-31} L^\gamma$ for all sufficiently small $\varepsilon > 0$.*

*Proof.*
**Step 1 (Weighted single-band moving-disk estimate with exact scale-drop $\Delta$).** Subtracting the spatial mean $\int_{\mathbb T^2} b(t, y)\,dy$ via the translating frame $\tilde b(t, x) := b(t, x + V(t)) - \int b(t, \cdot)$ translates $X_1$ rigidly and leaves $E_\varepsilon(\mu, X_1)$, $c$, and $\Delta_*(b)$ unchanged; thus assume $\int_{\mathbb T^2} b(t, \cdot) \equiv 0$. Pass to the time-reversed flow $\bar b(t, x) := -b(1 - t, x)$ ($\overline X_1 = X_1^{-1}$, same $c$ and $\Delta_*(\bar b) = \Delta_*(b)$).

Let $\rho = \frac{1}{2 N_g} \le \frac{1}{2000}$ ($N_g \in \mathbb N$, $N_g \ge 1000$), $\hat R_b \ge e^{10}$, $\delta := \rho/\hat R_b$, $\sigma := 160\rho$, and $\sigma' \in [\frac{\delta}{101}, \frac{\delta}{100}]$. Given any compactly supported probability densities $K_{\mathrm{bot}}, K_{\mathrm{top}}$ on $\mathbb R^2$ with $\operatorname{supp}(K_{\mathrm{bot}}) \subset B_{2\sigma'}(0)$ and $K_{\mathrm{top}} = \varphi_\sigma * K_{\mathrm{bot}}$, put $\Delta := \mathcal M(K_{\mathrm{bot}}) - \mathcal M(K_{\mathrm{top}}) \in [0, c]$ (where $\mathcal M(K) := \int_0^1 \|(D_x\bar b)*K\|_{L^1}\,dt$). For any measurable weight $f \in L^\infty(\mathbb T^2; [0, 1])$ of integral $m_f := \int_{\mathbb T^2} f > 0$, define the weighted moving-disk energy
$$
\mathcal E^{(f)}(t) \ :=\ \frac{1}{\pi\rho^2}\int_{\mathbb T^2}\int_{B_\rho(\hat c)} f(u)\,\phi_\delta\big(r_t(u, \hat c)\big)\,du\,d\hat c
$$
using the exact piecewise-frozen auxiliary flow $\widetilde X_t$ of Proposition 8.3 (with $N \ge \frac{4}{m_f\delta}(\|\partial_t\bar b\|_{L^\infty} + 1)$ so $\frac{1}{\delta N}\|\partial_t\bar b\|_{L^\infty} \le \frac14 m_f$). At $t = 0$, $\mathcal E^{(f)}(0) \le \frac32 m_f$. On each subinterval $I_k$, multiplying the nonnegative pointwise derivative bound of Proposition 8.3 Step 3 (`research.md` line 2657) by $f(u) \le 1$ recovers the exact unweighted spatial bound of Proposition 8.3 Step 3 with $\int_0^1\sum_i \nu_i(t)\,dt \le 12800\sqrt{2 c\Delta} < 2\cdot 10^4\sqrt{c\Delta}$ (and identically $0$ if $\Delta = 0$). Using the elementary inequality $x(1 + \log(1 + 1/x)) \le (1 + \log 2) x^{1/3} < 2 x^{1/3}$ on $(0, 1]$ (verified because $t \mapsto (1 + \log(1 + t)) t^{-2/3}$ has derivative $\frac{t/(1+t) - \frac23(1 + \log(1+t))}{t^{5/3}} < 0$ on $[1, \infty)$) at $x := \sqrt{\Delta / c}$ collapses Term 1b into Pieces II–III:
$$
2\cdot 10^{10}\,\hat R_b\,\sqrt{c\Delta}\left(1 + \log\!\left(1 + \sqrt{\frac{c}{\Delta}}\right)\right)
\ \le\ 4\cdot 10^{10}\,\hat R_b\,c^{5/6}\,\Delta^{1/6}
\ <\ 10^{15}\,\hat R_b^2\,c^{5/6}\,\Delta^{1/6}.
$$
Adding Pieces II–III ($< 5\cdot 10^{15}\hat R_b^2 c^{5/6}\Delta^{1/6}$) and the main terms ($< 8\cdot 10^6 c$) yields
$$
\mathcal E^{(f)}(1) \ \le\ 2 m_f \ +\ 8\cdot 10^6\,c \ +\ 6\cdot 10^{15}\,\hat R_b^2\,c^{5/6}\,\Delta^{1/6}.
\tag{10.4}
$$

**Step 2 (Multi-band covering with $3$ strictly nested strides).** If $L < 208$, the trivial bound $E_\varepsilon(\mu, X_1) \le m L < 210 m$ immediately gives (10.2). Assume now $L \ge 208$, so $L_\rho := \log\frac{1}{2000\varepsilon} = L - \log 2000 > 200.3 > \frac12 L$ and $Q_{\max} := \lfloor L_\rho / 10\rfloor \ge 20$. Fix any integer $Q \in [1, Q_{\max}]$ and set $R_b := \exp(L_\rho / Q) \ge e^{10} > 22026$, $\hat R_b := 1.002 R_b$, $\tilde\rho_q := \varepsilon R_b^q$, $\tilde\delta_q := \varepsilon R_b^{q-1}$ ($q = 1, \dots, Q$, so $\tilde\delta_1 = \varepsilon$ and $\tilde\rho_Q = \frac{1}{2000}$). For each $q = 1, \dots, Q$, set $N_{g, q} := \lceil\frac{1}{2\tilde\rho_q}\rceil \ge 1000$, $\rho_q := \frac{1}{2 N_{g, q}} \in (\frac{1000}{1001}\tilde\rho_q, \tilde\rho_q]$, $\delta_q := \rho_q/\hat R_b$, $\sigma_q := 160\rho_q$, and $\sigma'_q := \delta_q/100$. Note that both $\rho_q$ and $\delta_q$ are strictly increasing in $q$, $\delta_1 \le \frac{\varepsilon}{1.002} < \varepsilon$, and $\delta_Q > \frac{1}{2007 R_b}$.

For each $(z, w) \in \mathbb T^2\times\mathbb T^2$, put $d_0 := d_\varepsilon(z, w) \ge \varepsilon$, $d_1 := d_\varepsilon(X_1 z, X_1 w) \le \frac{1}{\sqrt2}$, and $S(z, w) := \sum_{q=1}^Q \log^+\frac{\rho_q}{\max(d(z, w), \delta_q)}\mathbf 1_{\{d(X_1 z, X_1 w) \ge 4\rho_q\}}$.
- If $d_0 > \delta_Q$ or $d_1 < 4\rho_1$, then $\frac{d_1}{d_0} < 1420 R_b$ and $\log^+\frac{d_1}{d_0} < 9 + 2\log R_b$.
- Otherwise $d_0 \le \delta_Q$ and $d_1 \ge 4\rho_1$. Setting $q_1 := \min\{q : \delta_q \ge d_0\} \ge 2$ and $q_2 := \max\{q : 4\rho_q \le d_1\}$, we have $\tilde\delta_{q_1} < 1.004 R_b d_0$ (from $\delta_{q_1 - 1} < d_0$) and $\tilde\rho_{q_2} > \frac{d_1}{1420 R_b}$, giving $\frac{\tilde\rho_{q_2}}{\tilde\delta_{q_1}} > \frac{d_1}{1426 R_b^2 d_0}$. Since $\log 1426 < 9$ and $\log\hat R_b > \log R_b$, both $q_2 < q_1$ and $q_2 \ge q_1$ yield $\log^+\frac{d_1}{d_0} \le 9 + 2\log R_b + S(z, w)$.

For each $q = 1, \dots, Q$, set $\mu_q := \mu\llcorner\{d(X_1 z, X_1 w) \ge 4\rho_q\text{ and } d(z, w) < \rho_q\}$ with mass $m_q := \mu_q(\mathbb T^2\times\mathbb T^2)$. Every $(z, w) \in \operatorname{supp}(\mu_q)$ satisfies $d_0 < \tilde\rho_q$ and $d_1 > 3.99\tilde\rho_q$, so $\#\{q : (z, w) \in \operatorname{supp}(\mu_q)\} \le 1 + \frac{\log^+(d_1/d_0)}{\log R_b}$, whence $\sum_{q=1}^Q m_q \le m + \frac{E_\varepsilon(\mu, X_1)}{\log R_b}$.

Partition $\{1, \dots, Q\}$ into $3$ strides $I_s := \{q \in \{1, \dots, Q\} : q \equiv s \pmod 3\}$ ($s = 0, 1, 2$). For any consecutive pair $q' < q$ in $I_s$, $q - q' \ge 3$ gives $\sigma_{q'} \le 160 R_b^{-3}\tilde\rho_q < \frac{160}{e^{20}}\frac{\tilde\rho_q}{R_b} < \frac12\sigma'_q$ (as $e^{20} > 4.8\cdot 10^8 > 32480$). Listing $I_s$ from top to bottom as $q_0 > q_1 > \cdots > q_{n_s - 1}$ and defining iterated compactly supported kernels inductively from the bottom ($K'_{q_{n_s - 1}} := \varphi_{\sigma'_{q_{n_s - 1}}}$, $K_{q_j} := \varphi_{\sigma_{q_j}} * K'_{q_j}$, $K'_{q_j} := \varphi_{\sigma'_{q_j}} * K_{q_{j+1}}$), every $K'_{q_j}$ has support in $B_{2\sigma'_{q_j}}(0)$, $K_{q_0}$ has support in $B_{2\sigma_{q_0}}(0) \subset B_{0.16}(0) \subset B_{1/4}(0)$, and the scale drops $\Delta_{q_j} := \mathcal M(K'_{q_j}) - \mathcal M(K_{q_j}) \ge 0$ telescope to $\sum_{j=0}^{n_s - 1}\Delta_{q_j} \le c - \mathcal M(K_{q_0}) \le \Delta_*(\bar b) = \Delta_*(b)$. Summing across the $3$ strides gives $\sum_{q=1}^Q \Delta_q \le 3\Delta_*(b)$, so Hölder's inequality yields $\sum_{q=1}^Q \Delta_q^{1/6} \le Q^{5/6}(3\Delta_*(b))^{1/6} < 1.21\,Q^{5/6}\Delta_*(b)^{1/6}$.

For each $q = 1, \dots, Q$, pushing $\mu_q$ forward to $\tilde\mu_q := (X_1\times X_1)_\#\mu_q$ (marginals $f_{1, q}, f_{2, q} \le 1$ of integral $m_q$, supported on $\{d(z', w') \ge 4\rho_q\}$) and applying two-disk disjointness (for $(z', w') \in \operatorname{supp}(\tilde\mu_q)$, $\hat c_1 \in B_{\rho_q}(z')$ and $\hat c_2 \in B_{\rho_q}(w')$ have $B_{\rho_q}(\hat c_1)\cap B_{\rho_q}(\hat c_2) = \emptyset$, hence $D_1(\hat c_1)\cap D_1(\hat c_2) = \emptyset$ and $\phi_{\delta_q}(r_1(z', \hat c_1)) + \phi_{\delta_q}(r_1(w', \hat c_2)) \ge \log^+\frac{\rho_q}{\max(d(z, w), \delta_q)}$) together with (10.4) for $f_{1, q}$ and $f_{2, q}$ yields
$$
\iint \log^+\frac{\rho_q}{\max(d(z, w), \delta_q)}\,d\mu_q \ \le\ 4 m_q \ +\ 1.6\cdot 10^7\,c \ +\ 1.2\cdot 10^{16}\,\hat R_b^2\,c^{5/6}\,\Delta_q^{1/6}.
$$
Summing over $q = 1, \dots, Q$ (using $\hat R_b^2 < 1.005 R_b^2$, $1.2\cdot 1.005\cdot 1.21 < 1.5$, and $\frac{4}{\log R_b} \le \frac{4}{10} < \frac12$), absorbing $\frac12 E_\varepsilon(\mu, X_1)$, and doubling yields, for every integer $Q \in [1, Q_{\max}]$,
$$
E_\varepsilon(\mu, X_1)
\ \le\ 26 m \ +\ 4 m\frac{L_\rho}{Q} \ +\ 3.2\cdot 10^7\,Q\,c \ +\ 3\cdot 10^{16}\,e^{2 L_\rho / Q}\,Q^{5/6}\,c^{5/6}\,\Delta_*(b)^{1/6}.
\tag{10.5}
$$

**Step 3 (Optimization over $Q \in [1, Q_{\max}]$).** Set $\delta_{\mathrm{rel}} := \Delta_*(b)/c \in [0, 1]$ and $W := \frac{L_\rho}{\max(\delta_{\mathrm{rel}}, e^{-L_\rho})} \in [L_\rho, L_\rho e^{L_\rho}]$. Since $L_\rho > 200$, $Q_{\max} = \lfloor L_\rho / 10\rfloor \ge 20$, so $\frac{L_\rho}{Q_{\max}} \le 10.5$ and $e^{2 L_\rho / Q_{\max}} \le e^{21} < 1.32\cdot 10^9$.
- *Branch A ($W < e^{192}$):* Take $Q = Q_{\max}$ in (10.5): $E_\varepsilon(\mu, X_1) \le 68 m + 4\cdot 10^{25} c L$. Here $\Delta_*(b) > c L_\rho e^{-192} > \frac{c L}{2} e^{-192}$, so $\log(e + \frac{c L}{\Delta_*(b)}) < 193$, giving $4\cdot 10^{25} c L < 10^{28}\frac{c L}{\log(e + c L/\Delta_*(b))}$.
- *Branch B ($W \ge e^{192}$, so $x_* := \frac{1}{14}\log W > 13.71$):* Since $L_\rho > 200$, $x_* \le \frac{1}{14}(L_\rho + \log L_\rho) < \frac{L_\rho}{10}$, so every $x \in [12, x_*]$ has $Q := \lceil L_\rho / x\rceil \in [1, Q_{\max}]$ with $\frac{10}{11} x < \frac{L_\rho}{Q} \le x$ and $Q < \frac{11}{10}\frac{L_\rho}{x}$. Because $u \mapsto (u/14)^{7/6} e^{-u/42}$ decreases on $[49, \infty)$ with value $< 0.34$ at $u = 168$, for every $x \in [12, x_*]$ we have $e^{2 x} x^{1/6}(\frac{\delta_{\mathrm{rel}}}{L_\rho})^{1/6} \le x_*^{1/6} W^{-1/42} < \frac{0.34}{x_*} < 1$, so the last two terms of (10.5) sum to $\le 4\cdot 10^{16}\frac{c L_\rho}{x}$. Put $\tilde x := 10^8\sqrt{\frac{c L_\rho}{m}}$:
  - *Subcase B1 ($\tilde x \ge x_*$):* If $\delta_{\mathrm{rel}} < e^{-L_\rho}$, then $\tilde x \ge x_* > \frac{L_\rho}{14} \implies m L < 2 m L_\rho < 4\cdot 10^{18} c$, so the trivial bound gives $E_\varepsilon(\mu, X_1) \le m L \le 2\cdot 10^9\sqrt{m c L}$. If $\delta_{\mathrm{rel}} \ge e^{-L_\rho}$, taking $x = x_*$ gives $E_\varepsilon \le 26 m + 8\cdot 10^{16}\frac{c L_\rho}{x_*}$, and $\log(e + \frac{c L}{\Delta_*(b)}) \le \log(3 W) < 28 x_*$ yields $\le 26 m + 2.3\cdot 10^{18}\frac{c L}{\log(e + c L/\Delta_*(b))}$.
  - *Subcase B2 ($12 \le \tilde x < x_*$):* Taking $x = \tilde x$ gives $E_\varepsilon \le 26 m + 8 m\tilde x < 26 m + 10^9\sqrt{m c L}$.
  - *Subcase B3 ($\tilde x < 12$):* Here $4\cdot 10^{16} c L_\rho < 576 m$ and $e^{21} W^{-1/6} \le e^{-11} < 2\cdot 10^{-5}$, so taking $Q = Q_{\max}$ gives $E_\varepsilon \le 68 m + 3.2\cdot 10^6 c L_\rho + 6\cdot 10^{11} c L_\rho < 69 m < 210 m$.

This proves (10.2) in all cases. For Part 2, take the rescaled scale-$\varepsilon$ matching $\tilde\pi$ of mass $m = \frac{\kappa}{8}$ ($\tilde\pi_1, \tilde\pi_2 \le \mathrm{Leb}$) with $\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \le E_\varepsilon(\tilde\pi, X_1^{-1})$ (`refs/construct-notes.md` Corollary 8.3). Subadditivity across $X_1^{-1} = G_1^{-1}\circ\cdots\circ G_K^{-1}$ and (10.2) (with $210\cdot\frac{\kappa}{8} < 27\kappa$) prove (10.3). Taking $K = 1$, $\kappa = \frac14$ gives the two corollaries directly (when $\Delta_*(b) \le M e^{-L^\gamma}$, $\frac{1}{32}\log\frac{1}{64\varepsilon} \le 7 + 10^{28}\max(\sqrt{\frac{1}{32} M L},\, M L^{1 - \gamma})$, forcing $M \ge 10^{-31} L^\gamma$ for all sufficiently small $\varepsilon$). $\square$

---

### 10.2 Four Sharp Obstructions to Beating $\log L$ via Fixed-Ratio or Single-Time Moving Disks [PROVED — 2026-11-26 21:44 EST]

**Proposition 10.2 (Structural barriers of the multi-band fixed-ratio and single-time moving-disk routes).**
1. *(Steady shear saturation of un-timed fixed-ratio bands)* *For every $R_b \ge e^3$, every $\alpha \in (0, \frac{1}{6 R_b}]$, and every $Q \ge 1$ with radii $0 < \rho_1 < \cdots < \rho_Q \le \frac{\alpha}{8}$ ($\delta_q := \rho_q / R_b$), there exists a smooth steady vertical shear $b(x) = (0, g(x_1))$ of cost $\operatorname{cost}(b) \le 1$ and a strip $S_0 := [\frac{\alpha}{4}, \frac{3\alpha}{4}]\times\mathbb T$ of area $\frac{\alpha}{2}$ such that the exact weighted moving-disk energies satisfy*
   $$
   \sum_{q=1}^Q \Big(\mathcal E_q^{(\mathbf 1_{S_0})}(1) - \mathcal E_q^{(\mathbf 1_{S_0})}(0)\Big) \ \ge\ \frac{\alpha}{4}\,Q\,\log R_b.
   \tag{10.6}
   $$
2. *(Sweeping step shear obstruction to space-time disjoint active-set localization)* *For every $Q \ge 1$, put $\rho_q := 4^{-q}\cdot\frac{1}{64}$ ($q = 1, \dots, Q$), $R_b \ge 16$, $\delta_q := \rho_q/R_b$, and $\mu := \rho_Q/100$. There exists a smooth pure vertical sweeping step shear $b_\mu(t, x) = (0, \frac{1}{100} g_\mu(x_1 - t))$ on $[0, \frac12]\times\mathbb T^2$ of cost $\operatorname{cost}(b_\mu) = \frac{1}{100}$ (with $m_{\mathrm{sw}} = 1$, zero rank-2, and uniformly $2$-bi-Lipschitz flow $X_t$) and pairwise disjoint Lagrangian time intervals $J_q(u) := [u_1 + \frac{\rho_q}{8}, u_1 + \frac{\rho_q}{4}] \subset [0, \frac12]$ generating pairwise disjoint Eulerian active sets $A_q(t) := \{X_t(u) : u \in [\frac{3}{32}, \frac14]\times\mathbb T,\; t \in J_q(u)\}$ ($\sum_{q=1}^Q \mathbf 1_{A_q(t)}(z) \le 1$ everywhere) such that, with exact undecoupled moving disks $D_t^{(q)}(\hat c) := X_t(B_{\rho_q}(\hat c))$,*
   $$
   \sum_{q=1}^Q \int_0^{1/2}\frac{1}{\pi\rho_q^2}\int_{\mathbb T^2}\int_{D_t^{(q)}(\hat c)\cap A_q(t)} \mathbf 1_{\{r_q > \delta_q\}}\,\frac{\big|\big(b_\mu(t, z) - b_\mu(t, p_q(z))\big)\cdot\big(p_q(z) - z\big)\big|}{r_q(z)^2}\,dz\,d\hat c\,dt
   \ \ge\ 5\cdot 10^{-8}\,Q.
   \tag{10.7}
   $$
3. *(Exact $\Omega(\frac{\log\log J}{\log J}\log R_b)$ lower bound on the decoupled moving-disk energy $\mathcal E(1)$ itself)* *There exist absolute constants $C_* > 0$ and $c_0 > 0$ such that for every $\rho \in (0, \frac{1}{64}]$ with $\frac{1}{64\rho} \in \mathbb N$, every $R_b \ge 10^4$ ($\delta := \rho/R_b$), and every $J \ge 10^4$, there exists a smooth divergence-free flow $b$ on $[0, 1]\times\mathbb T^2$ of cost $\operatorname{cost}(b) \le C_* + 1$ (whose $[\frac12, 1]$-piece is a scale-$\rho$ periodic vertical shear $w$ of cost $< \frac{1}{J}$) such that the exact decoupled energy $\mathcal E(1)$ formed by running $\widetilde X_t = X_t$ on $[0, \frac12]$ and ANY smooth vertical shear $v_* = (0, v_{*, 2}(t, x_1))$ with $\|\partial_1 v_{*, 2}\|_{L^\infty} \le \frac{1}{32 J}$ on $[\frac12, 1]$ (including both $v_* \equiv 0$ and the exact $\sigma$-smoothing $w * \varphi_\sigma$ at $\sigma = 160\rho$) satisfies*
   $$
   \mathcal E(1) \ \ge\ c_0\,\frac{\log\log J}{\log J}\,\log R_b.
   \tag{10.8}
   $$
   *Consequently, keeping $\mathcal E(1) \le O(1)$ strictly requires $J \ge R_b^{c_1}$.*
4. *(Exact signed single-disk finger-tip dipole spike)* *Let $D := B_\rho(0, \frac\rho 2)\setminus(\{0\}\times[-2\rho, 0])$ ($\rho > 0$), $J \ge 1$, $a \in (0, \frac{\rho}{200}]$, and $\delta \in (0, a]$. There exists a smooth compactly supported symmetric dipole $w = \nabla^\perp\psi_{\mathrm{dip}} \in C_c^\infty(B_{12 a}(0); \mathbb R^2)$ with $\operatorname{cost}(w) \le \frac{1}{J}$ whose signed instantaneous Cooperman integrand is pointwise nonnegative on $D\setminus B_{24 a}(0)$ and satisfies*
   $$
   \int_D \mathbf 1_{\{r(z) > \delta\}}\,\frac{\big(w(z) - w(p(z))\big)\cdot\big(p(z) - z\big)}{r(z)^2}\,dz
   \ \ge\ \frac{c_1}{J}\,\frac{\rho}{a} - \frac{C_2}{J}
   \tag{10.9}
   $$
   *for absolute constants $c_1, C_2 > 0$ (even though $w$ displaces points by at most $24 a$ over time $1$).*

*Proof.*
1. Set $M := \frac{1}{3\alpha}$ and choose $g \in C^\infty(\mathbb T)$ with $g'(x_1) \equiv M$ on $[0, \alpha]$, $0 \le g'(x_1) \le M$ on $[-\frac{\alpha}{100}, \alpha + \frac{\alpha}{100}]$, and returning smoothly on $[\alpha + \frac{\alpha}{100}, 1 - \frac{\alpha}{100}]$, so $\operatorname{cost}(b) = \int_{\mathbb T}|g'| \le 2 M(1.02\alpha) < 0.7 < 1$. For every $q = 1, \dots, Q$, every $u \in S_0 = [\frac{\alpha}{4}, \frac{3\alpha}{4}]\times\mathbb T$, and every $\hat c \in B_{\rho_q}(u)$, since $\rho_q \le \frac{\alpha}{8}$ we have $B_{\rho_q}(\hat c) \subset [0, \alpha]\times\mathbb T$, so $X_1(B_{\rho_q}(\hat c))$ is the exact ellipse $\{(x_1, x_2) : (x_1 - \hat c_1)^2 + (x_2 - \hat c_2 - M(x_1 - \hat c_1))^2 < \rho_q^2\}$. The larger eigenvalue of $\begin{pmatrix}1 + M^2 & -M\\ -M & 1\end{pmatrix}$ is $\lambda_{\max} = \frac{2 + M^2 + M\sqrt{M^2 + 4}}{2} > M^2$, so its semi-minor axis satisfies $b_{\min} = \rho_q/\sqrt{\lambda_{\max}} < \rho_q/M = 3\alpha\rho_q \le \frac12\delta_q < \delta_q$. Hence $r_1(u, \hat c) \le b_{\min} < \delta_q$ and $\phi_{\delta_q}(r_1(u, \hat c)) = \log R_b$ identically for all $u \in S_0, \hat c \in B_{\rho_q}(u)$, giving $\mathcal E_q^{(\mathbf 1_{S_0})}(1) = \frac{\alpha}{2}\log R_b$. Since $\mathcal E_q^{(\mathbf 1_{S_0})}(0) \le \frac32\cdot\frac{\alpha}{2} = \frac34\alpha \le \frac{\alpha}{4}\log R_b$ (as $R_b \ge e^3$), summing over $q = 1, \dots, Q$ yields (10.6).
2. Let $g_\mu \in C^\infty(\mathbb T; [0, 1])$ equal $0$ on $[-\frac38, -\mu]$, increase smoothly to $1$ on $[-\mu, \mu]$, equal $1$ on $[\mu, \frac38]$, and decrease smoothly to $0$ on $[\frac38, \frac58]$ ($\int_{\mathbb T}|g'_\mu| = 2$), and put $\lambda_0 := \frac{1}{100}$ and $b_\mu(t, x) := (0, \lambda_0 g_\mu(x_1 - t))$ on $[0, \frac12]\times\mathbb T^2$ ($\operatorname{cost}(b_\mu) = \int_0^{1/2} 2\lambda_0\,dt = \frac{1}{100}$). Its exact flow is $X_t(u_1, u_2) = (u_1, u_2 + G(t, u_1))$ where $G(t, u_1) := \lambda_0\int_0^t g_\mu(u_1 - s)\,ds$, so $\partial_{u_1} G(t, u_1) = \lambda_0(g_\mu(u_1) - g_\mu(u_1 - t)) \in [-\lambda_0, \lambda_0]$ everywhere (hence $X_t$ is $2$-bi-Lipschitz). Since $\rho_{q+1}/4 = \rho_q/16 < \rho_q/8$, the intervals $J_q(u)$ are pairwise disjoint and for every $t \in [\frac18, \frac14]$ we have $A_q(t) = [t - \frac{\rho_q}{4}, t - \frac{\rho_q}{8}]\times\mathbb T$ and $g_\mu(u_1) \equiv 1$ on $[t - 2\rho_q, t + 2\rho_q] \subset (\frac{1}{16}, \frac{5}{16}) \subset [\mu, \frac38]$. Putting $G_0 := G(t, t + \mu)$, we have $G(t, x_1) \equiv G_0$ for $x_1 \in [t + \mu, t + 2\rho_q]$ and $|G(t, x_1) - G_0| \le \lambda_0|x_1 - t| \le 0.02\rho_q$ on $[t - 2\rho_q, t + 2\rho_q]$.

   Fix $t \in [\frac18, \frac14]$, $z = (z_1, z_2) \in A_q(t)$, and consider all centers $\hat c = (\hat c_1, \hat c_2)$ with $d_1 := t - \hat c_1 \in [0.65\rho_q, 0.70\rho_q]$ and $\xi_2 := z_2 - (\hat c_2 + G_0) \in [0.12\rho_q, 0.20\rho_q]$ (area $0.004\rho_q^2$). Put $\xi_1 := z_1 - t \in [-0.25\rho_q, -0.125\rho_q]$ and $O := (-d_1, 0)$ in shifted coordinates $\xi = (x_1 - t, x_2 - (\hat c_2 + G_0))$. Then $\xi - O = (\xi_1 + d_1, \xi_2) \in [0.40, 0.575]\times[0.12, 0.20]\rho_q$, so $|\xi - O| \in [0.417, 0.609]\rho_q$, $\alpha_\xi := \arctan(\frac{\xi_2}{\xi_1 + d_1}) \le \arctan(\frac{1}{2}) < 26.6^\circ$, and the radial projection $q_* := O + \rho_q\frac{\xi - O}{|\xi - O|}$ onto $\partial B_{\rho_q}(O)$ satisfies $q_{*, 1} \ge -0.70\rho_q + \rho_q\frac{0.40}{\sqrt{0.40^2 + 0.20^2}} > 0.19\rho_q > \mu$, so $q_* \in \partial D_t^{(q)}(\hat c)$ with $|\xi - q_*| = \rho_q - |\xi - O| \in [0.391, 0.583]\rho_q$. Meanwhile, every boundary point $q \in \partial D_t^{(q)}(\hat c)$ with $q_1 \le \mu = 0.01\rho_q$ satisfies $|q - O| \ge \rho_q - |G(t, t + q_1) - G_0| \ge 0.98\rho_q$ and $\cos\alpha_q = \frac{q_1 + d_1}{|q - O|} \le \frac{0.71}{0.98} < 0.725$, so $|\alpha_q| > 43.5^\circ$ and $|\alpha_q - \alpha_\xi| > 16.9^\circ$ ($1 - \cos(\alpha_q - \alpha_\xi) > 0.043$). By the law of cosines around $O$,
   $$
   |\xi - q|^2 - |\xi - q_*|^2
   \ \ge\ -0.04(\rho_q - |\xi - O|)\rho_q + 2(0.98)(0.417)(0.043)\rho_q^2
   \ >\ (-0.024 + 0.035)\rho_q^2 \ >\ 0,
   $$
   so $p_q(z) = q_*$ lies strictly in $\{x_1 > t + \mu\}$ where $b_\mu(t, p_q(z)) = (0, \lambda_0)$ while $b_\mu(t, z) = (0, 0)$ and $r_q(z) = |\xi - q_*| \in (\delta_q, 0.59\rho_q]$. Since $q_{*, 2} - \xi_2 = r_q(z)\frac{\xi_2}{|\xi - O|} \ge 0.19\,r_q(z)$, the integrand exceeds $\frac{0.19\lambda_0}{0.59\rho_q} > \frac{0.0032}{\rho_q}$. Integrating over $t \in [\frac18, \frac14]$ ($\frac18$), $z \in A_q(t)$ ($\frac{\rho_q}{8}$), and $\hat c$ ($\frac{0.004\rho_q^2}{\pi\rho_q^2}$) gives $> \frac{0.004\cdot 0.0032}{64\pi} > 6\cdot 10^{-8} > 5\cdot 10^{-8}$ per band, proving (10.7).
3. Let $B \ge 768$ be the least multiple of $4$ with $B^B \ge 1200 B J$ (so $B \asymp \frac{\log J}{\log\log J}$). Let $g(t, x)$ ($\operatorname{cost}(g) \le C_*$) be the smooth single-column `sweeping-parallel-bands` field of Proposition 7.5(2) and `refs/carbon-notes.md` Theorem 9.2 (time-one map $Y$ agreeing with $W_*$ outside $E_{\mathrm{err}}$ of measure $< \eta := \frac{h_B^2}{100 B}$, where $h_B := B^{-B}$, $W_*(I_*) = I_*$, and $\mathbf 1_{A_1}(W_*(z)) = \mathbf 1_{A_{h_B}}(z)$ for a.e. $z \in I_* = [0, \frac1B)\times\mathbb T$). Put $M_{\mathrm{int}} := \frac{1}{64\rho} \in \mathbb N$. On $[0, \frac12]$, run the integer-rescaled time-reversed field of $g$ (smoothly cut off in time near $0$ and $\frac12$, cost $\le C_*$ by Proposition 7.7(1c)), whose time-$\frac12$ map is $Y_M^{-1}$. Put $S_{\mathrm{int}} := \mathbb T\times[\frac{1}{64}, \frac{31}{64}] \subset A_1$: since $W_*(I_*) = I_*$, $G_{\mathrm{blue}}^{(M)} := (A_{64\rho h_B}\cap I_*^{(M)}\setminus E_{\mathrm{err}}^{(M)})\cap Y_M^{-1}(S_{\mathrm{int}}^{(M)})$ covers at least $\frac{15}{16} - \frac{h_B^2}{100} > \frac78$ of $A_{64\rho h_B}\cap I_*^{(M)}$ (measure $\frac{1}{2 B}$), and for every $z \in G_{\mathrm{blue}}^{(M)}$ and every $\hat c \in B_\rho(Y_M(z))$, we have $B_\rho(\hat c) \subset A_1^{(M)}$, hence $D_{1/2}(\hat c) = Y_M^{-1}(B_\rho(\hat c)) \subset Y_M^{-1}(A_1^{(M)})$ is disjoint from $A_{64\rho h_B}^c\cap I_*^{(M)}\setminus E_{\mathrm{err}}^{(M)}$.

   On $[\frac12, 1]$, run the smooth scale-$\rho$ periodic vertical shear $w(t, x) := \chi_2'(t)(0, \frac{\rho}{4\pi J}\sin(\frac{2\pi x_1}{\rho}))$ ($\int_{1/2}^1 \chi_2'(t)\,dt = \frac12$, cost $\frac{1}{2\pi J} < \frac{1}{J}$), while $\widetilde X_t$ runs any smooth vertical shear $v_* = (0, v_{*, 2}(t, x_1))$ with $\|\partial_1 v_{*, 2}\|_{L^\infty} \le \frac{1}{32 J}$ (note $\|\partial_1(w_2 * \varphi_\sigma)\|_{L^\infty} \le \frac{\rho}{4\pi J}\cdot\frac{20}{160\rho} = \frac{1}{32\pi J} < \frac{1}{32 J}$). For $u \in \mathbb T^2$ with $z = X_{1/2}(u) = (x_1, x_2)$, $X_1(u) \in D_1(\hat c)$ iff $(x_1, x_2 + \Delta s(x_1)) \in D_{1/2}(\hat c)$, where $\Delta s(x_1) := \frac{\rho}{8\pi J}\sin(\frac{2\pi x_1}{\rho}) - \int_{1/2}^1 v_{*, 2}(t, x_1)\,dt$. On every cell $[0, \frac{64\rho}{B}] \subset [0, \frac{\rho}{12}]$ (as $B \ge 768$), $\cos(\frac{2\pi x_1}{\rho}) \in [\frac{\sqrt3}{2}, 1]$, so $\Delta s'(x_1) \in [\frac{0.19}{J}, \frac{0.27}{J}]$ (max/min ratio $< \frac32$), and $\Delta s([0, \frac{64\rho}{B}])$ spans length $\ge \frac{12\rho}{B J} > 100\cdot(64\rho h_B)$ (as $B^B \ge 1200 B J$). Writing $P := 64\rho h_B$ and $\theta(x_1) := (\Delta s(x_1)/P) \bmod 1$, each fiber shifts a fraction $2\min(\theta, 1 - \theta)$ (average $\frac12$) of $A_P$ into $A_P^c$, so the shifted-into-complement set $F := \{(x_1, x_2) \in A_P\cap I_*^{(M)} : (x_1, x_2 + \Delta s(x_1)) \in A_P^c\}$ has measure $\ge (\frac23\cdot\frac12 - \frac{1}{100})\frac{1}{2 B} > \frac{1}{4}\cdot\frac{1}{2 B}$. Intersecting with $G_{\mathrm{blue}}^{(M)}$ (which misses $< \frac18$ of $A_P\cap I_*^{(M)}$) and removing the shifted $E_{\mathrm{err}}^{(M)}$ leaves a set of measure $> (\frac14 - \frac18 - \frac{1}{100})\frac{1}{2 B} > \frac{1}{20 B}$ of points $u$ for which $X_1(u) \notin D_1(\hat c)$ for **all** $\hat c \in B_\rho(u)$, giving $r_1(u, \hat c) = 0$ and $\phi_\delta(r_1(u, \hat c)) = \log R_b$. Hence $\mathcal E(1) \ge \frac{1}{20 B}\log R_b \ge c_0\frac{\log\log J}{\log J}\log R_b$, proving (10.8).
4. Fix $\phi_0 \in C_c^\infty([0, 8); [0, 1])$ equal to $1$ on $[0, 2]$ with $\phi_0'(s) \le 0$ everywhere and $\phi_0'(s) = -\frac14$ on $[3, 6]$, and define the symmetric dipole stream function $\psi_{\mathrm{dip}}(x_1, x_2) := \frac{c_w}{2 J}\big(-\phi_0(\frac{|x - (4a, 0)|}{a}) + \phi_0(\frac{|x - (-4a, 0)|}{a})\big)$ ($c_w$ normalized as in Proposition 9.1(3b) so $\operatorname{cost}(w) \le \frac{1}{J}$), with $w := \nabla^\perp\psi_{\mathrm{dip}} \in C_c^\infty(B_{12 a}(0); \mathbb R^2)$. By symmetry, $w_1(0, x_2) \equiv 0$ along the entire vertical axis $\{x_1 = 0\}$, and at the origin $w(0, 0) = (0, W)$ with $W = \frac{c_w}{4 J a} > 0$. Take any $z \in D\setminus B_{24 a}(0)$ (so $w(z) = 0$ and $r(z) > a \ge \delta$):
   - If $p(z)$ lies on $\partial B_\rho(0, \frac\rho 2)$ or on $\{0\}\times[-2\rho, -12 a]$, then $w(p(z)) = 0$ and the integrand vanishes.
   - If $p(z)$ lies on $\{0\}\times(-12 a, 0)$: necessarily $z_2 \le 0$ and $p(z) = (0, z_2)$, so $p(z) - z = (-z_1, 0)$ is purely horizontal while $w(0, z_2) = (0, w_2(0, z_2))$ is purely vertical, whence $(w(z) - w(p(z)))\cdot(p(z) - z) \equiv 0$!
   - If $p(z) = (0, 0)$: necessarily $z_2 > 0$, so $\frac{(w(z) - w(0, 0))\cdot((0, 0) - z)}{r(z)^2} = \frac{W z_2}{|z|^2} > 0$!
   Hence the integrand is pointwise nonnegative on $D\setminus B_{24 a}(0)$, and on the half-annulus $A_+ := \{z : 24 a < |z| < \frac{\rho}{4},\; z_2 > 0\} \subset D$ every $z \in A_+$ has $p(z) = (0, 0)$ (as $\operatorname{dist}(z, \partial B_\rho(0, \frac\rho 2)) > \frac{\rho}{4} > |z|$), integrating to $\int_{24 a}^{\rho/4}\int_0^\pi \frac{W\sin\theta}{r}\,r\,d\theta\,dr = 2 W(\frac{\rho}{4} - 24 a) > \frac{c_w\rho}{16 J a}$. Inside $B_{24 a}(0)$ (area $576\pi a^2$), $|\frac{(w(z) - w(p(z)))\cdot(p(z) - z)}{r(z)^2}| \le \|D w\|_{L^\infty} \le \frac{C'_2}{J a^2}$, contributing at most $\frac{576\pi C'_2}{J}$. Combining the inner and outer regions proves (10.9) with $c_1 := \frac{c_w}{16}$ and $C_2 := 576\pi C'_2$. $\square$

---

### 10.3 Numerical Verification of Section 10 [NUMERICAL — 2026-11-26 21:44 EST]

Verified in `scripts/test_sec10_multiband.c` (`clang -O2 -Wall -Wextra -lm`, zero warnings, all 3 test suites `PASS`):
1. **Theorem 10.1 (`test1_thm101`):** $\max_{x\in(0, 1]} x^{2/3}(1 + \log(1 + 1/x)) = 1.693147 = 1 + \log 2 < 2$; $\max_{u \ge 168} (u/14)^{7/6} e^{-u/42} = 0.332558 < 1$; across $10{,}000$ random $(m, c, \Delta_*, L)$ tuples ($m \in [10^{-6}, 1]$, $c \in [10^{-20}, 10^4]$, $L \ge 210$, including $\Delta_* = 0$), `0` violations of the (10.5)$\to$(10.2) optimization (`max best/target = 8.04e-18 <= 1`).
2. **Proposition 10.2 Parts 1–2 (`test2_prop102_parts12`):** On the unit-cost steady shear ($R_b \in \{20, 100, 1000\}$), $b_{\min}/\delta \in \{0.499688, 0.499988, 0.500000\} < 0.5$. On the sweeping step shear $b_\mu(t, x) = (0, \frac{1}{100} g_\mu(x_1 - t))$ across $Q = 6$ scales ($\rho_q = 4^{-q}/64$), `0` violations of $p_q(z) = q_* \in \{x_1 > t + \mu\}$ on the analytic box, and the per-band active-set integral equalled **`1.281609e-07`** identically across all $6$ scales ($1024\times$ scale range).
3. **Proposition 10.2 Parts 3–4 (`test3_prop102_parts34`):** On the periodic vertical shear shift against worst-case counter-slope $-\frac{1}{64 J}$, the average flipped fraction across $B \in \{768, 1500, 3000\}$ equalled $\{0.50004, 0.50024, 0.49976\} \ge 0.25$. On the slit disk with symmetric dipole ($a/\rho \in \{0.02, 0.005, 0.00125\}$), `0` outer nonnegativity violations for $r > 24 a$ and $a\cdot\text{signed} \in \{+0.7102, +0.7104, +0.7111\}$ (with inner contribution flat at $+26.9$, confirming exact linear $+\Omega(\rho/(J a))$ blowup).

---

## 11. Attack on the Sharp Target `(S1)`: Unconditional Pair-Reset Reduction, Kantorovich Duality, and Four Sharp Route-Killing Obstructions (2026-11-26 22:36 EST)

Following the updated `SHARP-TARGET.md` (2026-11-26), we drop all intermediate rates and restricted-class targets and concentrate exclusively on settling the optimal mixing rate for all smooth divergence-free flows — either proving $\operatorname{cost}(b) \ge c\,L/\log L$ via the smooth pair-stretching inequality
$$
E_\varepsilon(\mu, X_1) \ :=\ \iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}\,d\mu(u, v) \ \le\ C\,(1 + A)\,\big(1 + \log(1 + L A)\big)
\qquad (\mu_1, \mu_2 \le \mathrm{Leb},\ A = \operatorname{cost}(b)),
\tag{S1}
$$
or constructing smooth divergence-free flows mixing $A_1$ at scale $\varepsilon$ at cost $o(L/\log L)$. In this section we prove:
1. **Theorem 11.1 `[PROVED]` (Unconditional Pair-Reset Reduction of Smooth `(S1)` via Dyadic Riesz Maximal Function, Unit-Cost / Kantorovich Equivalence, and Exact 2D-Doubling Segment Bound for Smooth $S_V + S_H$):**
   - Replaces the stationary-coordinate greedy-checkpoint machinery of `refs/turns-and-shears.tex` Theorem 1 (`earlier/research.md` §2.2) with a 6-line unconditional scale-maximal Riesz bound (11.1) valid for **every** smooth divergence-free flow $b$, **every** measure $\mu$ ($\mu_1, \mu_2 \le \mathrm{Leb}$), and **every** measurable pair-dependent reset partition $0 = \tau_0(u, v) < \cdots < \tau_{m(u, v)}(u, v) \le 1$.
   - Proves that `(S1)` holds whenever pair-dependent resets with $M_{\mathrm{pair}} = \iint(1 + m)\,d\mu \le C(1 + A)$ enforce polynomial between-reset stretching $d_\varepsilon(\tau_{r+1})/d_\varepsilon(\tau_r) \le C L^q (1 + \mathcal R_*(u, v, r))^p$ — which is **exact** ($M_{\mathrm{pair}} \le 2$, $p = 1$, $q = 0$) on every unit-cost slice of `refs/sweeping-parallel-bands.tex`.
   - Proves the unit-cost reduction (`(S1)` for $A \le 1 \implies$ `(S1)` for all $A \implies \operatorname{cost}(b) \ge c L/\log L$) and the Kantorovich-duality / Lusin–Lipschitz equivalence of `(S1)`.
   - Exhibits an explicit 2D-doubling pair-reset rule for arbitrary smooth $S_V + S_H$ flows ($m_{\mathrm{sw}} = \infty$ switches) that unconditionally satisfies the exact linear between-reset bound $d_{\infty, \varepsilon}(\tau_{r+1})/d_{\infty, \varepsilon}(\tau_r) \le 8(1 + \mathcal R_*(u, v, r))$, isolating the reset-count bound $\iint m_{\mathrm{sh}}\,d\mu \le C(1 + A)$ even in the zero-turn subproblem `(Q0)`.
2. **Proposition 11.2 `[PROVED]` (Four Sharp Route-Killing Obstructions Toward `(S1)` and $o(L/\log L)$ Mixing Audit):**
   - *(Part 1 — Fixed-time spatial rank-2 / $E$ vanishing):* Constructs a $C^\infty$ cost-$\le 1$ alternating $S_V + S_H$ box mixer whose trajectories in a positive-area core $S_K$ stay in a region where $s_2 \equiv 0$ and $E_{t, y} \equiv 0$ at **every** time $t \in [0, 1]$ and **every** spatial scale $\sigma \in (0, \frac{1}{16}]$, while stretching by $(3 + 2\sqrt{2})^K = e^{\Omega(\mathcal R_*)}$ — killing any `(S1)` route that detects resets purely from fixed-time spatial rank-2 / alignment error (Lemma 8.2) without temporal shear-turning.
   - *(Part 2 — Global Cooperman tooth-parabola blowup):* Proves that a single half-turn of a $2\ell\times\ell$ rectangle straddling $\partial A_1$ (cost $C\ell^2$) increases the exact signed global Cooperman energy $\mathcal F(D) = \int_D \log\frac{1}{\operatorname{dist}(z, D^c)}\,dz$ by $\ge \frac{1}{4}\ell^{3/2}$ (ratio $\Delta\mathcal F/\operatorname{cost} = \Omega(\ell^{-1/2}) = \Omega(e^{L/2}) \gg \log L$), killing per-step global Cooperman routes.
   - *(Part 3 — Exact Bianchini–Seis turn-vs-shear dichotomy):* Proves that every rectangle half-turn or square quarter-turn $H$ of sides $s_1, s_2 \le \frac{1}{8}$ changes the Bianchini–Seis logarithmic energy $\widetilde\Psi_\varepsilon(D)$ by at most $12 D_H^2$ (completely defeating the tooth-parabola blowup), while a single tiny step shear of jump $s \in (2\varepsilon, \frac18]$ (cost $2s$) has positive-part kernel integral $\ge \frac{s}{64\pi}\log\frac{1}{8s}$ — showing that on `refs/sweeping-parallel-bands.tex` the entire $\Omega(n\log n)$ growth of $\widetilde\Psi_\varepsilon$ must come from the tiny shears $S_t$ and killing additive-in-time $\widetilde\Psi_\varepsilon$ routes.
   - *(Part 4 — Weak-log tail failure on `sweeping-parallel-bands` and Level-2 comb-exchange flux conservation):* Proves $\mu(\{\log^+(d_\varepsilon(X_1 u, X_1 v)/d_\varepsilon(u, v)) \ge \frac{1}{2} L\}) \ge \frac{c\log L}{L}$ on a unit-cost slice of `refs/sweeping-parallel-bands.tex` (killing $\frac{C A}{K}$ weak-log tail routes), and proves the exact 1D horizontal-flux conservation law $|\Delta(R_I, P_I)| \le \int_{t_1}^{t_2}\|D_x b(t)\|_{L^1}\,dt$, explaining why extending open-exchange windows to $T = M\ell$ to boost refinement factor to $B M$ incurs matching $\Omega(M)$ comb-exchange cost and preserves the $L/\log L$ barrier.
   - Every obstruction flow is explicitly checked for $o(L/\log L)$ mixing potential; none beats $O(L/\log L)$.

---

### 11.1 Unconditional Pair-Reset Reduction of Smooth `(S1)` and Kantorovich Duality [PROVED — 2026-11-26 22:36 EST]

For $\varepsilon \in (0, \frac{1}{16})$ ($L := \log(1/\varepsilon) > \log 16$), put $K_\varepsilon := \lceil\log_2(1/\varepsilon)\rceil \ge 4$ and $N_\varepsilon := K_\varepsilon - 3 < \frac{L}{\log 2} < 2 L$. For any $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with $\operatorname{div}_x b \equiv 0$ and $\operatorname{cost}(b) = A$, and any $r \in (0, \frac{1}{8})$ (so $B_{4r}(z)$ embeds isometrically in $\mathbb T^2$), define the **scale-$r$ Riesz gradient density**
$$
R_r(t, z) \ :=\ \frac{1}{r}\int_{B_{4r}(z)} \frac{|D_x b(t, \zeta)|_F}{d(z, \zeta)}\,d\zeta.
$$

**Theorem 11.1 (Unconditional pair-reset reduction of smooth `(S1)`, unit-cost / Kantorovich equivalence, and smooth $S_V + S_H$ segment bound).**
1. *(Unconditional dyadic Riesz maximal bound over arbitrary pair-dependent resets)* *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be divergence-free with $\operatorname{cost}(b) = A \ge 0$ and flow $X_t$, and let $\mu$ be any positive Borel measure on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$. Let $m : \mathbb T^2\times\mathbb T^2 \to \mathbb Z_{\ge 0}$ and $0 = \tau_0(u, v) < \tau_1(u, v) < \cdots < \tau_{m(u, v)}(u, v) \le 1$ (putting $\tau_{m(u, v)+1}(u, v) := 1$ and $I_r(u, v) := [\tau_r(u, v), \tau_{r+1}(u, v))$) be **any** Borel-measurable pair-dependent reset partition with $0 < M_{\mathrm{pair}} := \iint (1 + m(u, v))\,d\mu(u, v) < \infty$. Define*
   $$
   \mathcal R_*(u, v, r) \ :=\ \max_{4 \le k \le K_\varepsilon} \int_{I_r(u, v)} \Big(R_{2^{-k}}(t, X_t u) + R_{2^{-k}}(t, X_t v)\Big)\,dt.
   $$
   *Then unconditionally:*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} \sum_{r=0}^{m(u, v)} \log\big(1 + \mathcal R_*(u, v, r)\big)\,d\mu(u, v)
   \ \le\ M_{\mathrm{pair}}\left(1 + \log\!\left(1 + \frac{16\pi\,N_\varepsilon\,A}{M_{\mathrm{pair}}}\right)\right).
   \tag{11.1}
   $$
   *In particular, if $M_{\mathrm{pair}} \le C_0(1 + A)$ and there exist absolute constants $C_1 \ge 1$ and $p, q \ge 0$ such that on every segment $I_r(u, v)$ ($0 \le r \le m(u, v)$),*
   $$
   \frac{d_\varepsilon(X_{\tau_{r+1}} u, X_{\tau_{r+1}} v)}{d_\varepsilon(X_{\tau_r} u, X_{\tau_r} v)}
   \ \le\ C_1\,L^q\,\big(1 + \mathcal R_*(u, v, r)\big)^p,
   \tag{11.2}
   $$
   *then `(S1)` holds:*
   $$
   E_\varepsilon(\mu, X_1)
   \ \le\ C_0(1 + A)\left(\log C_1 + p + q\log L + p\log\!\left(1 + \frac{32\pi\,L\,A}{C_0(1 + A)}\right)\right).
   \tag{11.3}
   $$
2. *(Exact 2D-doubling segment bound for arbitrary smooth $S_V + S_H$ with $m_{\mathrm{sw}} = \infty$ switches)* *Suppose $b(t, z) = \mathbf 1_{T_V}(t)(0, g_V(t, z_1)) + \mathbf 1_{T_H}(t)(g_H(t, z_2), 0)$ is a finite time-alternation of smooth periodic vertical and horizontal shear flows on $[0, 1]\times\mathbb T^2$ of total cost $A$ (arbitrary $m_{\mathrm{sw}} = \infty$ switches). Put $d_{\infty, \varepsilon}(z, w) := \max(d_{\mathbb T}(z_1, w_1), d_{\mathbb T}(z_2, w_2), \varepsilon)$ and $\Delta_i(t) := d_{\mathbb T}(X_{t, i} u, X_{t, i} v)$. Define pair resets inductively by $\tau_0 := 0$ and, given $\tau_r < 1$ with $r_r := d_{\infty, \varepsilon}(X_{\tau_r} u, X_{\tau_r} v)$, setting $A_i := \inf\{t \in [\tau_r, 1] : \Delta_i(t) \ge 2 r_r\}$ ($\inf\emptyset := +\infty$) and $\tau_{r+1} := \max(A_1, A_2)$ if $\max(A_1, A_2) \le 1$, stopping with $m_{\mathrm{sh}}(u, v) := r$ and $\tau_{r+1} := 1$ otherwise. Then $m_{\mathrm{sh}}(u, v) \le K_\varepsilon$, every segment satisfies*
   $$
   \frac{d_{\infty, \varepsilon}(X_{\tau_{r+1}} u, X_{\tau_{r+1}} v)}{d_{\infty, \varepsilon}(X_{\tau_r} u, X_{\tau_r} v)}
   \ \le\ 8\big(1 + \mathcal R_*(u, v, r)\big),
   \tag{11.4}
   $$
   *and unconditionally (with $M_{\mathrm{sh}} := \iint(1 + m_{\mathrm{sh}}(u, v))\,d\mu$):*
   $$
   E_\varepsilon(\mu, X_1) \ \le\ \frac12\log 2 + M_{\mathrm{sh}}\left(1 + \log 8 + \log\!\left(1 + \frac{32\pi\,L\,A}{M_{\mathrm{sh}}}\right)\right).
   \tag{11.5}
   $$
3. *(Unit-cost reduction and Kantorovich–Lusin–Lipschitz equivalence of `(S1)`)* *Suppose there exists an absolute constant $C_* \ge 1$ such that every smooth divergence-free flow of unit cost $\operatorname{cost}(b) \le 1$ satisfies $E_\varepsilon(\mu, X_1) \le C_*(1 + \log L)$ for all $\mu$ with $\mu_1, \mu_2 \le \mathrm{Leb}$. Then for **every** smooth divergence-free flow $b$ of cost $A \ge 0$, $E_\varepsilon(\mu, X_1) \le C_*(1 + A)(1 + \log L)$, and every flow making $X_1(A_1)$ $\frac14$-mixed at scale $\varepsilon \in (0, 10^{-4})$ satisfies $\operatorname{cost}(b) \ge \frac{L}{5.1\cdot 10^6\,C_*(1 + \log L)}$. Moreover, for any fixed $b$ and $\varepsilon \in (0, \frac{1}{16})$,*
   $$
   \sup_{\mu_1, \mu_2 \le \mathrm{Leb}} E_\varepsilon(\mu, X_1)
   \ =\ \inf\left\{2\int_{\mathbb T^2} F(u)\,du : F \in L^1(\mathbb T^2; [0, \infty)),\ \log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} \le F(u) + F(v)\ \forall\,u, v\right\},
   \tag{11.6}
   $$
   *so `(S1)` for unit-cost flows is equivalent to the existence of a Lusin–Lipschitz weight $W = e^F : \mathbb T^2 \to [1, \varepsilon^{-1}]$ with $d_\varepsilon(X_1 u, X_1 v) \le W(u) W(v)\,d_\varepsilon(u, v)$ and $\int_{\mathbb T^2} \log W(u)\,du \le \frac12 C_*(1 + \log L)$.*

*Proof.*
**Part 1.** For every $r \in (0, \frac{1}{8})$ and $t \in [0, 1]$, Tonelli's theorem and polar coordinates around $\zeta \in \mathbb T^2$ give
$$
\int_{\mathbb T^2} R_r(t, z)\,dz \ =\ \int_{\mathbb T^2} |D_x b(t, \zeta)|_F \left(\frac{1}{r}\int_0^{4r} \frac{2\pi\rho}{\rho}\,d\rho\right) d\zeta \ =\ 8\pi\,\|D_x b(t)\|_{L^1(\mathbb T^2)}.
$$
Equip $\mathcal P := \{(u, v, r) \in \mathbb T^2\times\mathbb T^2\times\mathbb Z_{\ge 0} : 0 \le r \le m(u, v)\}$ with the finite Borel measure $\tilde\nu(E) := \sum_{r=0}^\infty \mu(\{(u, v) : (u, v, r) \in E\})$, so $\tilde\nu(\mathcal P) = M_{\mathrm{pair}}$. For each fixed $k \in \{4, \dots, K_\varepsilon\}$, because $I_0(u, v), \dots, I_{m(u, v)}(u, v)$ partition $[0, 1)$, Tonelli, $\mu_1, \mu_2 \le \mathrm{Leb}$, and area preservation of $X_t$ yield
$$
\int_{\mathcal P} \left(\int_{I_r(u, v)} \big(R_{2^{-k}}(t, X_t u) + R_{2^{-k}}(t, X_t v)\big)\,dt\right) d\tilde\nu
\ =\ \iint \int_0^1 \big(R_{2^{-k}}(t, X_t u) + R_{2^{-k}}(t, X_t v)\big)\,dt\,d\mu
$$
$$
\ \le\ 2\int_0^1 \int_{\mathbb T^2} R_{2^{-k}}(t, X_t z)\,dz\,dt \ =\ 16\pi\,A.
$$
By Markov's inequality and a union bound over the $N_\varepsilon = K_\varepsilon - 3$ scales $k \in \{4, \dots, K_\varepsilon\}$,
$$
\tilde\nu\big(\{\mathcal R_* > \lambda\}\big) \ \le\ \min\!\left(M_{\mathrm{pair}},\ \frac{16\pi\,N_\varepsilon\,A}{\lambda}\right) \qquad \forall\,\lambda > 0.
$$
If $A = 0$ then $\mathcal R_* \equiv 0$ and (11.1) is trivial. If $A > 0$, put $\lambda_0 := \frac{16\pi N_\varepsilon A}{M_{\mathrm{pair}}} > 0$; layer-cake integration gives
$$
\int_{\mathcal P} \log(1 + \mathcal R_*)\,d\tilde\nu
\ =\ \int_0^\infty \frac{\tilde\nu(\{\mathcal R_* > \lambda\})}{1 + \lambda}\,d\lambda
\ \le\ M_{\mathrm{pair}}\int_0^{\lambda_0}\frac{d\lambda}{1 + \lambda} + 16\pi N_\varepsilon A\int_{\lambda_0}^\infty \frac{d\lambda}{\lambda(1 + \lambda)}
$$
$$
\ =\ M_{\mathrm{pair}}\log(1 + \lambda_0) + 16\pi N_\varepsilon A\log\!\left(1 + \frac{1}{\lambda_0}\right)
\ \le\ M_{\mathrm{pair}}\left(1 + \log\!\left(1 + \frac{16\pi\,N_\varepsilon\,A}{M_{\mathrm{pair}}}\right)\right),
$$
using $\log(1 + 1/\lambda_0) \le 1/\lambda_0$. This proves (11.1). Telescoping $\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} \le \sum_{r=0}^{m(u, v)}\log^+\frac{d_\varepsilon(X_{\tau_{r+1}} u, X_{\tau_{r+1}} v)}{d_\varepsilon(X_{\tau_r} u, X_{\tau_r} v)}$, substituting (11.2), and using monotonicity of $x \mapsto x(1 + \log(1 + B/x))$ on $(0, \infty)$ together with $N_\varepsilon < 2 L$ yields (11.3).

**Part 2.** Whenever $\tau_{r+1} = \max(A_1, A_2) \le 1$, continuity of $\Delta_1, \Delta_2$ gives $\max(\Delta_1(\tau_{r+1}), \Delta_2(\tau_{r+1})) \ge 2 r_r$, so $r_{r+1} \ge 2 r_r$; since $r_0 \ge \varepsilon$ and $r_r \le \frac12$, this forces $m_{\mathrm{sh}}(u, v) \le K_\varepsilon$. Fix $r \in \{0, \dots, m_{\mathrm{sh}}(u, v)\}$. If $r_r > \frac{1}{16}$, then $d_{\infty, \varepsilon}(X_{\tau_{r+1}} u, X_{\tau_{r+1}} v) / r_r \le \frac{1/2}{1/16} = 8$, giving (11.4). Assume $r_r \in [\varepsilon, \frac{1}{16}]$. By definition of $\tau_{r+1} = \max(A_1, A_2)$ (or $\tau_{r+1} = 1$ when $\max(A_1, A_2) = +\infty$), at least one coordinate satisfies $\sup_{s \in [\tau_r, \tau_{r+1}]} \Delta_i(s) \le 2 r_r$; assume without loss of generality that $\Delta_2(s) \le 2 r_r \le \frac{1}{8}$ for all $s \in [\tau_r, \tau_{r+1}]$ (the case $i = 1$ is identical by symmetry). Then $\Delta_1$ is Lipschitz on $[\tau_r, \tau_{r+1}]$ with $|\Delta'_1(t)| \le \mathbf 1_{T_H}(t)|g_H(t, X_{t, 2} u) - g_H(t, X_{t, 2} v)| \le \mathbf 1_{T_H}(t)\int_{X_{t, 2}(u) - 2 r_r}^{X_{t, 2}(u) + 2 r_r} |g'_H(t, y)|\,dy$ a.e., so
$$
\Delta_1(\tau_{r+1}) \ \le\ r_r + \int_{\tau_r}^{\tau_{r+1}} \mathbf 1_{T_H}(t) \int_{X_{t, 2}(u) - 2 r_r}^{X_{t, 2}(u) + 2 r_r} |g'_H(t, y)|\,dy\,dt.
$$
Set $k := \lfloor\log_2(1/r_r)\rfloor \in \{4, \dots, K_\varepsilon\}$, so $r_r \le 2^{-k} < 2 r_r$ and $4\cdot 2^{-k} \le \frac{1}{4}$. For any $t \in T_H$, $z = X_t(u)$, and $y \in [z_2 - 2 r_r, z_2 + 2 r_r] \subset [z_2 - 2\cdot 2^{-k}, z_2 + 2\cdot 2^{-k}]$, the segment $[z_1 - 2\cdot 2^{-k}, z_1 + 2\cdot 2^{-k}] \times \{y\}$ lies inside $B_{4\cdot 2^{-k}}(z)$ (since $\sqrt{4 + 4} = 2\sqrt{2} < 4$) and satisfies
$$
\int_{z_1 - 2\cdot 2^{-k}}^{z_1 + 2\cdot 2^{-k}} \frac{d\zeta_1}{\sqrt{(\zeta_1 - z_1)^2 + (y - z_2)^2}}
\ \ge\ \int_{-2\cdot 2^{-k}}^{2\cdot 2^{-k}} \frac{ds}{\sqrt{s^2 + 4\cdot 2^{-2k}}}
\ =\ 2\operatorname{arsinh}(1) \ >\ \frac{3}{2}.
$$
Integrating in $y$ against $|g'_H(t, y)| = |D_x b(t, (\zeta_1, y))|_F$ gives $\int_{z_2 - 2 r_r}^{z_2 + 2 r_r} |g'_H(t, y)|\,dy \le \frac{2}{3}\cdot 2^{-k} R_{2^{-k}}(t, z) < \frac{4}{3} r_r R_{2^{-k}}(t, X_t u)$. Thus $\Delta_1(\tau_{r+1}) \le r_r(1 + \frac{4}{3}\mathcal R_*(u, v, r))$ and $\Delta_2(\tau_{r+1}) \le 2 r_r$, proving (11.4). Using $d_{\infty, \varepsilon} \le d_\varepsilon \le \sqrt{2}\,d_{\infty, \varepsilon}$, telescoping over $0 \le r \le m_{\mathrm{sh}}(u, v)$, and applying (11.1) with $N_\varepsilon < 2 L$ yields (11.5).

**Part 3.** Partition $[0, 1]$ into $N := \max(1, \lceil A \rceil) \le 1 + A$ subintervals $[t_{j-1}, t_j]$ on each of which $\int_{t_{j-1}}^{t_j}\|D_x b(t)\|_{L^1}\,dt \le 1$. Because $X_{t_{j-1}}$ preserves area, $\mu^{(j)} := (X_{t_{j-1}}\times X_{t_{j-1}})_\#\mu$ has marginals $\le \mathrm{Leb}$, so telescoping $\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} \le \sum_{j=1}^N \log^+\frac{d_\varepsilon(X_{t_j} u, X_{t_j} v)}{d_\varepsilon(X_{t_{j-1}} u, X_{t_{j-1}} v)}$ and applying the unit-cost bound to each piece gives $E_\varepsilon(\mu, X_1) \le C_*(1 + A)(1 + \log L)$. If $X_1(A_1)$ is $\frac14$-mixed at scale $\varepsilon \in (0, 10^{-4})$, cover $\mathbb T^2$ by $M_0^2$ disjoint squares of side $s_0 = 1/M_0 \in [2\varepsilon, 4\varepsilon)$ ($M_0 := \lfloor\frac{1}{2\varepsilon}\rfloor$); each square contains a disk of radius $\varepsilon$, hence at least $\frac{\pi}{4}\varepsilon^2 > \frac{1}{21} s_0^2$ of both $X_1(A_1)$ and $X_1(A_1)^c$. Pairing equal-area subsets of measure $\frac{1}{21} s_0^2$ in each square gives a measure $\nu$ supported on $X_1(A_1)\times X_1(A_1)^c$ with $\nu_1, \nu_2 \le \mathrm{Leb}$, mass $\frac{1}{21}$, and $d(x, y) \le 4\sqrt{2}\varepsilon$. Pulling back via the reversed flow $Y_1 = X_1^{-1}$ (cost $A$), removing the strip $\{d(z, \partial A_1) < \frac{1}{168}\}$ of area $\frac{1}{42}$ leaves a set $G \subset \operatorname{supp}\nu$ of mass $\ge \frac{1}{42}$ of pairs stretched from $\le 4\sqrt{2}\varepsilon$ to $\ge \frac{1}{168}$, giving $E_\varepsilon(\nu, Y_1) \ge \frac{1}{42}\log\frac{1}{672\sqrt{2}\varepsilon} > \frac{L}{200}$ (for $\varepsilon < 10^{-4}$, where $L > 9.21$ and $\log(672\sqrt{2}) < 6.86 < 0.75 L$, leaving $\frac{0.25}{42} L > \frac{L}{200}$), hence $1 + A \ge \frac{L}{200 C_*(1 + \log L)}$. Simultaneously, passing to the zero-mean velocity $\tilde b(t, z) := b(t, z) - \bar b(t)$ (flow $\widetilde Y_1$ differing from $Y_1$ by a rigid translation, same cost $A$), every $(x, y) \in G$ satisfies $d(\widetilde Y_1 x, x) + d(\widetilde Y_1 y, y) \ge d(Y_1 x, Y_1 y) - d(x, y) > \frac{1}{168} - 4\sqrt{2}\cdot 10^{-4} > \frac{1}{210}$; integrating over $G$ ($\nu_1, \nu_2 \le \mathrm{Leb}$) and applying Lemma 2.4 ($\int_{\mathbb T^2}|\tilde b(t, z)|\,dz \le \sqrt{2}\|D_x b(t)\|_{L^1}$) gives $2\sqrt{2}\,A \ge 2\int_{\mathbb T^2} d(\widetilde Y_1 z, z)\,dz > \frac{1}{42}\cdot\frac{1}{210} = \frac{1}{8820}$, so $A > \frac{1}{25000}$ and $1 + A < 25001 A$, yielding $A > \frac{1 + A}{25001} \ge \frac{L}{5.1\cdot 10^6\,C_*(1 + \log L)}$. Finally, for (11.6), the function $c(u, v) := \log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} \in C(\mathbb T^2\times\mathbb T^2; [0, L])$ is continuous, nonnegative, and symmetric ($c(u, v) = c(v, u)$). By classical Kantorovich duality for partial/sub-marginal optimal transport on the compact space $\mathbb T^2$ (minimizing $\int(f + g)\,du$ over $f, g \in C(\mathbb T^2; [0, \infty))$ with $f(u) + g(v) \ge c(u, v)$, and symmetrizing $F := \frac12(f + g)$ via symmetry of $c$), $\sup_{\mu_1, \mu_2 \le \mathrm{Leb}} \iint c\,d\mu = \inf\{2\int F : F \ge 0,\ F(u) + F(v) \ge c(u, v)\}$. $\square$

*Test on `refs/sweeping-parallel-bands.tex`:* On any unit-cost slice $T_{[t_0, t_0 + 1/n]}$ of `refs/sweeping-parallel-bands.tex` Corollary 2 ($B = J = n$, $L = n\log n$, cost $O(1)$), the active strip $U$ of area $O(1/n)$ undergoes $n$ width-$\ell_j$ turns/exchanges while its complement undergoes rigid translation. Choosing those $n$ turn/exchange visits as resets on $U$ gives $M_{\mathrm{pair}} = 1 + O(\frac{1}{n}\cdot n) = O(1)$, $\mathcal R_*(u, v, r) \asymp n$ on each inter-reset segment (from the sweeping shear of slope $n$), and $d_\varepsilon(\tau_{r+1})/d_\varepsilon(\tau_r) \asymp n \asymp \mathcal R_*$ ($p = 1, q = 0$), so Theorem 11.1(1) yields $E_\varepsilon \le C(1 + \log L)$ — **attained up to absolute constants by the construction**.

---

### 11.2 Four Sharp Route-Killing Obstructions Toward `(S1)` and $o(L/\log L)$ Mixing Audit [PROVED — 2026-11-26 22:36 EST]

**Proposition 11.2 (Four sharp obstructions killing candidate routes to `(S1)` / $L/\log L$).**
1. *(Obstruction 1 — Fixed-time spatial rank-2 / $E$ vanishing on smooth alternating $S_V + S_H$ box mixers)* *Let $\varphi_\sigma$ be the Section 8.3 radial smoothing kernel. For every $\alpha \in (0, \frac{1}{16}]$ and $K := \lfloor\frac{1}{8\alpha}\rfloor \ge 2$, there exists a smooth divergence-free velocity field $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with $\operatorname{cost}(b) \le 1$ (consisting of $2K$ alternating smooth vertical and horizontal shears) and a positive-area core $S_K \subset \widetilde Q_\alpha := [\frac{3\alpha}{8}, \frac{5\alpha}{8}]^2$ such that for every $u \in S_K$, every $t \in [0, 1]$, and every smoothing scale $\sigma \in (0, \frac{1}{16}]$:*
   - *$X_t(u) \in \widetilde Q_\alpha$, the smoothed gradient $\bar F_\sigma(t, y) := (D_x b(t, \cdot) * \varphi_\sigma)(y)$ is exact rank-one ($s_2(\bar F_\sigma) \equiv 0$ everywhere on $\mathbb T^2$), and the alignment error $E_{t, y}(z) := D_x b(t, z) - \langle D_x b(t, z), U_\sigma(t, y)\rangle_+ U_\sigma(t, y)$ vanishes identically for all $y, z \in \widetilde Q_\alpha$;*
   - *yet for every $\varepsilon \in (0, \frac{\alpha}{48}\lambda^{-K}]$ ($\lambda := 3 + 2\sqrt{2} > 5.82$) and every pair $(u, v)$ in $S_K$ with $v - u = \varepsilon e_+$ ($e_+$ the unstable eigenvector of $\begin{pmatrix} 5 & 2 \\ 2 & 1 \end{pmatrix}$),*
     $$
     \frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} \ =\ (3 + 2\sqrt{2})^K,
     \qquad\text{while}\qquad
     \mathcal R_*(u, v; [0, 1]) \ <\ 80\pi\,K.
     \tag{11.7}
     $$
   *Hence no fixed-time spatial rank-2 / alignment-error detector (as in Lemma 8.2) can supply the resets required by Theorem 11.1(1); smooth resets must also detect temporal turning of the shear direction.*
2. *(Obstruction 2 — Global Cooperman tooth-parabola blowup $\Delta\mathcal F / \operatorname{cost} = \Omega(\ell^{-1/2})$)* *For every $\ell \in (0, \frac{1}{32}]$ and $\varepsilon \in (0, \ell^2]$, let $H$ be the exact half-turn of the $2\ell\times\ell$ rectangle $R := [-\ell, \ell]\times[\frac12 - \frac\ell2, \frac12 + \frac\ell2]$ straddling the boundary of $D_0 := (0, \frac12)\times\mathbb T$ (realizable outside arbitrarily small area by a smooth divergence-free flow of cost $\le C\ell^2$ via `refs/sweeping-parallel-bands.tex` Lemma 3). Then for Cooperman's global functional $\mathcal F(D) := \int_D \log\frac{1}{\max(\varepsilon, \operatorname{dist}(z, D^c))}\,dz$,*
   $$
   \mathcal F\big(H(D_0)\big) - \mathcal F(D_0) \ \ge\ \frac{1}{4}\,\ell^{3/2}
   \qquad\implies\qquad
   \frac{\mathcal F(H(D_0)) - \mathcal F(D_0)}{\operatorname{cost}(H)} \ \ge\ c_1\,\ell^{-1/2},
   \tag{11.8}
   $$
   *ruling out any per-step / instantaneous bound $\Delta\mathcal F(D_t) \le C(\log L)\operatorname{cost}$ for general smooth flows.*
3. *(Obstruction 3 — Exact Bianchini–Seis turn-vs-shear dichotomy)* *For $\varepsilon \in (0, \frac{1}{16})$ and any measurable $D \subset \mathbb T^2$, let $\widetilde\Psi_\varepsilon(D) := \frac{1}{4\pi}\iint_{\mathbb T^2\times\mathbb T^2} |\mathbf 1_D(z) - \mathbf 1_D(w)|\,K_\varepsilon(d(z, w))\,dz\,dw$ with $K_\varepsilon(r) := (\frac{1}{\max(r, \varepsilon)^2} - 4)_+$.*
   - *(a) Exact $O(D_H^2)$ turn stability:* *For every axis-parallel rectangle half-turn or square quarter-turn $H$ of sides $s_1, s_2 \in (0, \frac{1}{8}]$ (diameter $D_H = \sqrt{s_1^2 + s_2^2}$) and **every** measurable set $D \subset \mathbb T^2$,*
     $$
     \big|\widetilde\Psi_\varepsilon\big(H(D)\big) - \widetilde\Psi_\varepsilon(D)\big| \ \le\ 12\,D_H^2.
     \tag{11.9}
     $$
   - *(b) Tiny-jump step-shear $\Omega(s\log(1/s))$ positive-part kernel blowup:* *For every $s \in (2\varepsilon, \frac{1}{8}]$, the step shear $S(x, y) := (x, (y + s\mathbf 1_{[0, 1/2)}(x))\bmod 1)$ (cost $2s$) satisfies*
     $$
     \frac{1}{4\pi}\iint_{\mathbb T^2\times\mathbb T^2} \Big(K_\varepsilon\big(d(S z, S w)\big) - K_\varepsilon\big(d(z, w)\big)\Big)_+ dz\,dw
     \ \ge\ \frac{s}{64\pi}\,\log\frac{1}{8 s}.
     \tag{11.10}
     $$
   *Consequently, on `refs/sweeping-parallel-bands.tex` (where total turn cost is $O(J) = O(n)$ and $\widetilde\Psi_\varepsilon(A_h) - \widetilde\Psi_\varepsilon(A_1) \asymp n\log n$), all turns combined contribute at most $O(n)$ to $\widetilde\Psi_\varepsilon$ and the entire $\Omega(n\log n)$ growth must arise from the tiny sweeping shears $S_t$ (matching Proposition 9.3(2)'s $\Omega(L)$ instantaneous derivative obstruction).*
4. *(Obstruction 4 — Weak-log tail failure on `sweeping-parallel-bands` and Level-2 comb-exchange flux conservation)*
   - *(a)* *On a unit-cost time slice $b_m$ of `refs/sweeping-parallel-bands.tex` Corollary 2 ($B = J = n \ge 192$, $L = \log(1/\varepsilon) \in [(n - 5)\log(n - 4), (n - 1)\log n]$), there exists a pair measure $\mu$ ($\mu_1, \mu_2 \le \mathrm{Leb}$) with $\mu\big(\{\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} \ge \frac{1}{2} L\}\big) \ge \frac{c_0\log L}{L}$, ruling out any $\frac{C A}{K}$ weak-log tail bound (and any level-by-level bound at the sharp $\frac{\log K}{K}$ rate, which integrates to $(\log L)^2$).*
   - *(b)* *For any smooth divergence-free flow $b$ on $[0, 1]\times\mathbb T^2$, if during a subinterval $[t_1, t_2]$ the flow translates a vertical strip $R_I$ of height $1$ rigidly by $c_1(t)$ and a vertical strip $P_I$ of height $1$ rigidly by $c_2(t)$, then the net relative shift $\Delta(R_I, P_I) := \int_{t_1}^{t_2}(c'_2(t) - c'_1(t))\,dt$ satisfies*
     $$
     \big|\Delta(R_I, P_I)\big| \ \le\ \int_{t_1}^{t_2} \|D_x b(t)\|_{L^1(\mathbb T^2)}\,dt.
     \tag{11.11}
     $$
     *In particular, any family of $1/\ell$ width-$\ell$ columns using disjoint open windows $[t_1(I), t_2(I)]$ achieves average refinement factor $\frac{2\Delta}{\ell} \le 2\operatorname{cost}(b)$, while keeping width-$\ell$ columns open for duration $T = M\ell$ to achieve refinement factor $F = 2 B M$ requires exchanging $R_I$ with $P_I$ across distance $T$, costing $\Omega(M)$ across $\mathbb T^2$ per width ($B + J M$ total with $J\log(2 B M) = L \implies B + J M = \Omega(L/\log L)$).*

*Proof.*
**Part 1.** Fix a smooth bump $\eta \in C^\infty(\mathbb T; [0, 1])$ supported in $(0, \alpha)$ with $\eta \equiv 1$ on $[\frac\alpha4, \frac{3\alpha}{4}]$, and set $\bar\eta := \int_{\mathbb T}\eta \in [\frac\alpha2, \alpha]$. Put $\psi'(x) := \frac{2}{1 - \bar\eta}(\eta(x) - \bar\eta) \in C^\infty(\mathbb T)$ ($\int_{\mathbb T}\psi' = 0$) and let $\psi \in C^\infty(\mathbb T)$ be its unique primitive with $\psi(\frac\alpha2) = 0$. Since $\eta \in [0, 1]$, $(\eta - \bar\eta)_+ \le (1 - \bar\eta)\eta$, so $\int_{\mathbb T}|\eta - \bar\eta| = 2\int(\eta - \bar\eta)_+ \le 2\bar\eta(1 - \bar\eta)$, giving $\int_{\mathbb T}|\psi'| \le 4\bar\eta \le 4\alpha$. Fix $\rho_0 \in C_c^\infty((0, 1); [0, \infty))$ with $\int_0^1 \rho_0 = 1$, and define $b(t, z)$ on the $2K$ consecutive subintervals $[\frac{j-1}{2K}, \frac{j}{2K}]$ ($j = 1, \dots, 2K$) by $2K\rho_0(2Kt - (j-1))(0, \psi(z_1))$ for odd $j$ and $2K\rho_0(2Kt - (j-1))(\psi(z_2), 0)$ for even $j$. Then $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ is divergence-free with $\operatorname{cost}(b) \le 2K\cdot 4\alpha = 8 K\alpha \le 1$, and $\int_0^1 \|D_x b(t)\|_{L^\infty}\,dt = 2K\cdot\frac{2}{1 - \bar\eta} < 5 K$ (as $\bar\eta \le \frac{1}{16}$), yielding $\mathcal R_*(u, v; [0, 1]) \le 2\cdot 8\pi\cdot 5 K = 80\pi K$.

On $\widetilde Q_\alpha = [\frac{3\alpha}{8}, \frac{5\alpha}{8}]^2$, $\psi(s) = 2(s - \frac\alpha2)$, so each vertical+horizontal pair acts as the linear hyperbolic map $M = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}\begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix} = \begin{pmatrix} 5 & 2 \\ 2 & 1 \end{pmatrix}$ around $c_* := (\frac\alpha2, \frac\alpha2)$, with eigenvalues $\lambda = 3 + 2\sqrt{2}$ and $\lambda^{-1} = 3 - 2\sqrt{2}$ and orthonormal eigenvectors $e_+, e_-$. Set $S_K := \{c_* + a e_+ + b e_- : |a| \le \frac{\alpha}{48}\lambda^{-K},\ |b| \le \frac{\alpha}{48}\}$. After every integer round $r \in \{0, \dots, K\}$, $|z_r - c_*|_\infty \le \sqrt{2}\frac{\alpha}{48} < \frac{\alpha}{32}$; during the odd vertical half-step $z_1$ is fixed while $z_2 - \frac\alpha2$ moves monotonically between its start value and $w_2 + 2 w_1$ (magnitude $\le \frac{3\alpha}{32} < \frac\alpha8$), and during the even horizontal half-step $z_2$ is fixed while $z_1 - \frac\alpha2$ moves monotonically between its start value ($\le \frac{\alpha}{32}$) and end value ($z_{r+1, 1} - \frac\alpha2$, magnitude $\le \frac{\alpha}{32}$). Hence $X_t(u) \in \widetilde Q_\alpha$ for all $u \in S_K$ and all $t \in [0, 1]$, giving (11.7).

At every $t$, $D_x b(t, \cdot)$ is a scalar multiple of a single constant rank-1 matrix ($e_2\otimes e_1$ or $e_1\otimes e_2$), so $s_2(\bar F_\sigma) \equiv 0$ everywhere. To check $E_{t, y}(z) \equiv 0$ for $y, z \in \widetilde Q_\alpha$ and $\sigma \in (0, \frac{1}{16}]$, it suffices to show $(\eta * \varphi_\sigma)(y) > \bar\eta$ for every $y_1 \in [\frac{3\alpha}{8}, \frac{5\alpha}{8}]$ (then $(\psi' * \varphi_\sigma)(y) > 0$, so $U_\sigma(t, y) = e_2\otimes e_1$ or $e_1\otimes e_2$, matching the sign of $\psi'(z) = +2 > 0$ on $\widetilde Q_\alpha$). Recall from §8.3 that $\varphi_\sigma \equiv \frac{16}{9\pi\sigma^2}$ on $B_{\sigma/2}(0)$ and $\eta(y_1 - w_1) = 1$ whenever $|w_1| \le \frac\alpha8$:
- if $\sigma \le \frac\alpha8$, then $|w_1| \le \frac\alpha8$ on $\operatorname{supp}\varphi_\sigma \subset B_\sigma(0)$, giving $(\eta * \varphi_\sigma)(y) = 1 > \bar\eta$;
- if $\frac\alpha8 < \sigma \le \frac\alpha2$, then $[-\frac\sigma4, \frac\sigma4]^2 \subset B_{\sigma/2}(0)$ has $|w_1| \le \frac\alpha8$, giving $(\eta * \varphi_\sigma)(y) \ge \frac{\sigma^2}{4}\cdot\frac{16}{9\pi\sigma^2} = \frac{4}{9\pi} > 0.141 > \frac{1}{16} \ge \bar\eta$;
- if $\frac\alpha2 < \sigma \le \frac{1}{16}$, then $[-\frac\alpha8, \frac\alpha8]\times[-\frac{\sqrt{3}}{4}\sigma, \frac{\sqrt{3}}{4}\sigma] \subset B_{\sigma/2}(0)$ (since $\frac{\alpha^2}{64} + \frac{3\sigma^2}{16} < \frac{\sigma^2}{4}$), giving $(\eta * \varphi_\sigma)(y) \ge \frac\alpha4\cdot\frac{\sqrt{3}\sigma}{2}\cdot\frac{16}{9\pi\sigma^2} = \frac{2\sqrt{3}\alpha}{9\pi\sigma} \ge \frac{32\sqrt{3}}{9\pi}\alpha > 1.96\,\alpha > \bar\eta$.

**Part 2.** Write $W := [0, \ell]\times[\frac12 - \frac\ell2, \frac12 + \frac\ell2] \subset D_0$ and $W' := H(W) = [-\ell, 0]\times[\frac12 - \frac\ell2, \frac12 + \frac\ell2] \subset D_0^c$, so $H(D_0) = (D_0\setminus W)\cup W'$ and $H(D_0)^c = (D_0^c\setminus W')\cup W$. First, on $W$ (area $\ell^2$), $r_0(x) = x_1$, while on $W'$ every point has distance $r_1(x) \le \min(x_1 + \ell,\, -x_1,\, \frac\ell2 - |x_2 - \frac12|) \le x_1 + \ell$; shifting $W' \to W$ via $(x_1, x_2) \mapsto (x_1 + \ell, x_2)$ gives $\int_{W'}\log\frac{1}{\max(\varepsilon, r_1)} \ge \int_W \log\frac{1}{\max(\varepsilon, r_0)}$. Second, for every $x \in D_0\setminus W$ (which has $x_1 > 0$), any shortest path from $x$ to $W' \subset \{x_1 \le 0\}$ crosses $\{x_1 = 0\}$, which lies in $H(D_0)^c$ (either in $W$ or in $\{x_1 = 0\}\setminus\partial W$), so $r_1(x) \le r_0(x)$ pointwise everywhere on $D_0\setminus W$ (zero negative terms). Third, on the exterior parabolic region $\Pi := \{(x_1, x_2) : x_1 \in [2\ell, \frac14],\, |x_2 - \frac12| \le \sqrt{\ell x_1}\} \subset D_0\setminus W$, we have $r_0(x) = x_1$ and testing the tooth point $(\ell, \frac12) \in W \subset H(D_0)^c$ gives
$$
r_1(x)^2 \ \le\ (x_1 - \ell)^2 + \ell x_1 \ =\ x_1^2 - \ell x_1 + \ell^2 \ \le\ x_1^2\left(1 - \frac{\ell}{2 x_1}\right)
$$
(using $x_1 \ge 2\ell$), so $\log\frac{r_0(x)}{\max(\varepsilon, r_1(x))} \ge \frac12\log\frac{1}{1 - \ell/(2 x_1)} \ge \frac{\ell}{4 x_1}$ (since $r_1(x) \ge \ell > \varepsilon$). Integrating over $\Pi$ yields
$$
\mathcal F(H(D_0)) - \mathcal F(D_0) \ \ge\ \int_{2\ell}^{1/4} \frac{\ell}{4 x_1}\cdot 2\sqrt{\ell x_1}\,dx_1 \ =\ \ell^{3/2}\left(\frac12 - \sqrt{2\ell}\right) \ \ge\ \frac14\ell^{3/2}
$$
for all $\ell \le \frac{1}{32}$, proving (11.8).

**Part 3.**
*(a)* Since $H|_R$ is an isometry of $(R, d)$ (as $D_H \le \frac{\sqrt{2}}{8} < \frac14$) and $H|_{R^c} = \mathrm{id}$, the integrals over $R\times R$ and $R^c\times R^c$ cancel identically. Changing variables $z \mapsto H(z)$ in the $H(D)$ term on $R\times R^c$ gives
$$
\big|\widetilde\Psi_\varepsilon(H(D)) - \widetilde\Psi_\varepsilon(D)\big|
\ \le\ \frac{1}{2\pi}\int_{z \in R}\int_{w \notin R} \big|K_\varepsilon(d(H z, w)) - K_\varepsilon(d(z, w))\big|\,dw\,dz.
$$
Split into **Far** ($d(z, w) \ge 2 D_H$) and **Near** ($d(z, w) < 2 D_H$):
- *Far:* Since $d(H z, z) \le D_H$, $\min(d(H z, w), d(z, w)) \ge \frac12 d(z, w)$. Because $K_\varepsilon$ is Lipschitz on $(0, \infty)$ with $|K'_\varepsilon(s)| \le \frac{2}{s^3}$ a.e., $|K_\varepsilon(d(H z, w)) - K_\varepsilon(d(z, w))| \le D_H\cdot\frac{2}{(d(z, w)/2)^3} = \frac{16 D_H}{d(z, w)^3}$. Integrating over $d(z, w) \ge 2 D_H$ gives $\int_{2 D_H}^\infty \frac{16 D_H}{r^3}\cdot 2\pi r\,dr = 16\pi$, so dividing by $2\pi$ and integrating over $z \in R$ ($|R| \le \frac12 D_H^2$) contributes $\le 8|R| \le 4 D_H^2$.
- *Near:* Put $\ell(z) := \operatorname{dist}(z, \partial R) > 0$. Because $H$ is a half-turn (or quarter-turn of a square) about the center of $R$, $\operatorname{dist}(H z, \partial R) = \ell(z)$, so $\ell(z) \le d(z, w) < 2 D_H$ and $\ell(z) \le d(H z, w) < 3 D_H < \frac12$ for all $w \notin R$ with $d(z, w) < 2 D_H$. Using $K_\varepsilon(r) \le r^{-2}$ gives $\int_{w \notin R,\, d(z, w) < 2 D_H} (K_\varepsilon(d(H z, w)) + K_\varepsilon(d(z, w)))\,dw \le 2\int_{\ell(z) \le |\xi| \le 3 D_H} \frac{d\xi}{|\xi|^2} = 4\pi\log\frac{3 D_H}{\ell(z)}$. Writing $s_1 \ge s_2 > 0$ ($|R| = s_1 s_2 \le D_H s_2$), $|\{z \in R : \ell(z) < t s_2\}| \le 4 t |R|$ for $t \in (0, \frac12]$, so $\int_R \log\frac{s_2}{\ell(z)}\,dz \le |R|(\int_0^{1/2} 4\,dt + \int_{1/2}^1 \frac{dt}{t}) < 3|R|$. Putting $v := s_2/D_H \in (0, 2^{-1/2}]$ gives $\int_R \log\frac{3 D_H}{\ell(z)}\,dz \le D_H^2\cdot v(3 + \log\frac{3}{v}) < 3.15\,D_H^2 < 4 D_H^2$, so multiplying by $\frac{4\pi}{2\pi} = 2$ contributes $\le 8 D_H^2$.
Adding Far + Near gives (11.9).

*(b)* Restrict to $z_1 \in (0, \frac14)$, $w_1 \in (-\frac14, 0)$ with $\rho := z_1 - w_1 \in [2s, \frac14]$, $z_2 \in \mathbb T$, and $y := z_2 - w_2 \in [-\rho, -\frac34\rho]$ (length $\frac\rho4$). Here $\rho \ge 2s > 4\varepsilon$, $\rho^2 + y^2 \le 2\rho^2 \le \frac18 < \frac14$, $\rho^2 + (y + s)^2 \le 2\rho^2 < \frac14$, and $y^2 - (y + s)^2 = s(-2y - s) \ge s(\frac32\rho - \frac12\rho) = s\rho$, so
$$
K_\varepsilon\big(d(S z, S w)\big) - K_\varepsilon\big(d(z, w)\big)
\ =\ \frac{y^2 - (y + s)^2}{(\rho^2 + (y + s)^2)(\rho^2 + y^2)}
\ \ge\ \frac{s\rho}{4\rho^4} \ =\ \frac{s}{4\rho^3}.
$$
Integrating over $y$ (length $\frac\rho4$), $z_2 \in \mathbb T$, and $(z_1, w_1)$ ($\int_{\substack{z_1 \in (0, 1/4),\, w_1 \in (-1/4, 0) \\ z_1 - w_1 = \rho}} dz_1 = \rho$ for $\rho \le \frac14$) gives $\frac{1}{4\pi}\int_{2s}^{1/4} \rho\cdot\frac{s}{16\rho^2}\,d\rho = \frac{s}{64\pi}\log\frac{1}{8s}$, proving (11.10).

**Part 4.** *(a)* Follows immediately from `refs/sweeping-parallel-bands.tex` Corollary 2 and `refs/carbon-notes.md` Theorem 9.2/10.2(2a): on a unit-cost slice $b_m$ acting on a macro-column strip $U$ of width $\asymp \frac1n \asymp \frac{\log L}{L}$, stripes in $U$ refine from scale $\ge \frac1n$ to scale $h = n^{-n} \le \varepsilon$, so pairing opposite-color points at distance $\le 4\varepsilon$ inside $U$ produces mass $\ge \frac{c_0\log L}{L}$ of pairs stretched by $\ge \frac{c_1/n}{\varepsilon} \ge e^{L/2}$. *(b)* For each $t \in [t_1, t_2]$ and a.e. $y \in \mathbb T$, choosing $x_1 \in R_I(y)$ and $x_2 \in P_I(y)$ gives $|c'_2(t) - c'_1(t)| = |b(t, x_2, y) - b(t, x_1, y)| \le \int_{\mathbb T} |\partial_1 b(t, x, y)|\,dx$; integrating over $y \in \mathbb T$ and $t \in [t_1, t_2]$ gives (11.11). Summing over $1/\ell$ disjoint column windows gives $\sum_I |\Delta(R_I, P_I)| \le \operatorname{cost}(b)$, bounding average $\frac{2\Delta}{\ell}$ by $2\operatorname{cost}(b)$. $\square$

*Audit of Obstructions 1–4 for $o(L/\log L)$ mixing:* None of the four obstruction flows produces a $o(L/\log L)$ mixing scheme: Obstruction 1 is pure $S_V + S_H$ (total area $\times$ log-stretch $\alpha^2 \cdot \alpha^{-1} = \alpha \ll 1$, and global pure $S_V + S_H$ satisfies Cooperman's $\Omega(L)$ bound); Obstruction 2 only perturbs $L^\infty$ boundary distance while pure half-turns cost $\Omega(L)$ (`refs/rectangle-rearrangements-and-mixing.tex`); Obstruction 3's tiny step shear satisfies $E_\varepsilon(\mu, S) = O(s\log(1/s))$ on one step while repeating it $1/s$ times saturates at $O(1)$; and Obstruction 4(b) rules out Level-2 open-window amplification of `refs/sweeping-parallel-bands.tex`.

---

### 11.3 Numerical Verification of Section 11 [NUMERICAL — 2026-11-26 22:36 EST]

Verified in `scripts/test_sec11_s1_diagnostics.c` (`clang -O2 -Wall -Wextra -lm`, zero warnings, all assertions `PASS`):
1. **Theorem 11.1 (`Test 1` & `Test 5`):** $2\operatorname{arsinh}(1) = 1.762747 > 1.5$; across $10{,}000$ random $(M_{\mathrm{pair}}, A, N_\varepsilon)$ tuples, `max(exact/bound) = 1.000000 <= 1.0` (`PASS`). Across $6$ adversarial pure-$S_V + S_H$ ($m_{\mathrm{sw}} = \infty$) families at $\varepsilon = 10^{-5}$ ($40{,}000$ pairs each: smooth box mixer, dyadic sawtooth cascade, unbalanced cat map $T_{32}^4$, random 200-step multiscale V+H, big H + tiny V jump, nested 10-scale boxes), $E_\varepsilon/\operatorname{cost} \in [0.0116, 0.2889]$ and the 2D-doubling reset count satisfied $\overline m_{\mathrm{sh}}/\operatorname{cost} \le 0.0268$ (and $\overline m^{(L)}/\operatorname{cost} \le 0.0010$), strongly supporting $\iint m_{\mathrm{sh}}\,d\mu \le C(1 + A)$ in (11.5).
2. **Proposition 11.2 Part 1 (`Test 4`):** On the $C^\infty$ bump $\psi'(x) = \frac{2}{1 - \bar\eta}(\eta(x) - \bar\eta)$ across $\alpha \in \{0.0625, 0.02, 0.005\}$, $\int|\psi'| \in \{0.18562, 0.05979, 0.01499\} \le 4\alpha$, $K\log\lambda \in \{3.53, 10.58, 44.07\}$, and $\min_{\sigma \in [\alpha/16, 1/16]} (\psi' * \varphi_\sigma)(\frac{3\alpha}{8}) \in \{+1.10477, +0.36608, +0.09249\} > 0$ (`PASS`).
3. **Proposition 11.2 Part 2 (`Test 2`):** Exact quadrature on the tooth-parabola across $\ell \in \{10^{-2}, 2.5\cdot 10^{-3}, 6.25\cdot 10^{-4}, 1.5625\cdot 10^{-4}, 3.90625\cdot 10^{-5}\}$ gave $\Delta\mathcal F/\ell^{3/2} \in [1.9243, 1.9861] > 0.25$ and $\Delta\mathcal F/\ell^2$ growing $19.45 \to 307.89$ (`PASS`).
4. **Proposition 11.2 Part 3 (`Test 3`):** On square half-turns $\ell \in \{0.1, 0.02, 0.004\}$, the Bianchini–Seis upper bound / $D_H^2$ stabilized at $\{1.1044, 1.1620, 1.1770\} \le 12.0$; on tiny step shears $s \in \{10^{-1}, 10^{-2}, 10^{-3}, 10^{-4}\}$, $\frac{1}{4\pi}\iint(K_\varepsilon(d(Sz, Sw)) - K_\varepsilon(d(z, w)))_+ / (\frac{s}{64\pi}\log\frac{1}{8s}) \in [21.97, 209.38] \ge 1$ (`PASS`).

---

## 12. Sharp Attack on `(Q0)` and Turning-Controlled Resets: $2\pi$ Hopf–Lax Localized Cooperman, Streamline-Frame Turning Law, and Three Route-Killing Obstructions (2026-11-26 23:22 EST)

Following the supervisor's directive to make **`(Q0)`** (the zero-turn pure-$S_V + S_H$ subproblem isolated in Theorem 11.1 Part 2) and then the full reset count $M_{\mathrm{pair}} \le C(1 + A)$ our sole target — and specifically to test whether turning of the direction field $n(t, x)$ along trajectories is controlled by the rank-two part of $D_x b$ plus the cost — we prove:
1. **Theorem 12.1 `[PROVED]`:** (i) A 3-line concave-function upgrade of Cooperman's inequality (`HL-LOCAL-COOP`) that improves Cooperman's constant $4 + 4\sqrt{3}$ to **$2\pi$**, upgrades the LHS to the full **Lagrangian total variation in time**, generalizes from open sets to **arbitrary advected lower-semicontinuous Hopf–Lax potentials** $f_0 : \mathbb T^2 \to [0, \infty]$, and strictly **localizes** the RHS for open sets $D_0 \subsetneq \mathbb T^2$ to $2\pi \int_{D_0} G_{\mathrm{Lag}}(u)\,du$. As immediate corollaries for arbitrary pure shear flows ($m_{\mathrm{sw}} = \infty$), we obtain both the exact single-scale tail $\iint_{\{d_1 \ge R\}} \log^+\frac{R/64}{d_\varepsilon(u, v)}\,d\mu \le 384\pi A$ (integrating to $\iint(\log^+\frac{d_1}{384 d_0})^2\,d\mu \le 768\pi A L$) and the **spatial-overlap bound** $E_\varepsilon(\mu, X_1) \le \log 384 + 384\pi\int_{\mathbb T^2}\mathcal O_{\mu, X_1}(w)\,G_{\mathrm{Lag}}^Y(w)\,dw$, which solves `(Q0)` completely whenever final dyadic shells have $O(1)$ or $O(\log L)$ spatial overlap and isolates finely intermixed scales as the sole remaining gap in `(Q0)`. (ii) The exact **Streamline-Frame Pythagorean and Curvature Turning Law** for every smooth divergence-free flow $b(t, x)$, proving pointwise $|(b\cdot\nabla) n| = |(b\cdot\nabla) e| = |\kappa_e|\,|b| \le |D_x b|_F$ on $\{b \ne 0\}$ and $\int_0^1\int_{\{b \ne 0\}} |(b\cdot\nabla) n|\,du\,dt \le \operatorname{cost}(b)$ — directly answering the curved-shear-sheet turning question (where $\sigma_2(D_x b) = |\kappa_e|\,|b|$ inside a thin curved sheet while $|D_x b|_F$ controls spatial turning everywhere, leaving pure temporal turning $\partial_t n$, i.e. `(Q0)`, as the sole uncharged turning mechanism).
2. **Proposition 12.2 `[PROVED]`:** Three sharp route-killing obstructions toward `(Q0)` / `(S1)`, each explicitly audited for $o(L/\log L)$ mixing (none beats $L/\log L$):
   - *(1) Abstract black-box Cooperman $\sqrt{L}$ barrier:* no deduction using only the single-scale inequality $\iint_{\{d_1 \ge R\}}\log^+(R/d_0)\,d\mu \le C A$ across all $R \in [\varepsilon, \frac18]$ can beat $O(\sqrt{A L})$ on `(Q0)` (whereas `HL-LOCAL-COOP` beats it immediately on the same spatially separated strips).
   - *(2) Smooth cost-$< \frac12$ pure-$S_V + S_H$ geometric cascade refuting pointwise $M(G_{\mathrm{Lag}})$ domination:* an explicit $C^\infty$ flow with $\operatorname{cost}(b) < \frac12$ and pair $(u, v)$ at distance $2\sqrt{2}\varepsilon$ stretched by $\frac{1}{16\varepsilon}$ (with $\mathcal M_{\mathrm{conc}}(D)(0, 0) \ge \frac{1}{160\varepsilon}$), while ALL FOUR Hardy–Littlewood maximal averages $M(G_{\mathrm{Lag}}^X)(u), M(G_{\mathrm{Lag}}^X)(v), M(G_{\mathrm{Lag}}^Y)(X_1 u), M(G_{\mathrm{Lag}}^Y)(X_1 v)$ are bounded by explicit absolute constants independent of $\varepsilon$.
   - *(3) Concentric-disk unsigned sweeping-front obstruction:* even the scale-differenced concentric-disk functional $\Delta_k(t, u) := \log\frac{\max(\varepsilon, r_k(t, u))}{2\max(\varepsilon, r_{k+1}(t, u))}$ (which vanishes identically on all linear shears and cat maps) accumulates scale-invariant unsigned time derivative $\int_{0.55\rho_k}^{0.75\rho_k} |\frac{d}{dt}\Delta_k|\,dt > 0.018 W$ at every scale $k$ on a sweeping step shear of cost $2 W$, summing to $\Omega(W L)$ while $X_1$ is a rigid translation with $\Delta_k(1) - \Delta_k(0) \equiv 0$.
3. **Theorem 12.3 `[PROVED]`:** An exact, flow-independent **two-sided equivalence** $\frac12\mathcal E_{\mathrm{pair}}(X, \varepsilon) - \log 4 \le \int_{\mathbb T^2}\log^+\Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; u)\,du \le \frac{73}{2}\mathcal E_{\mathrm{pair}}(X, \varepsilon)$ between `(S1)` and the centered concentration maximal integral (which in turn directly implies `(S2)` in `SHARP-TARGET.md`), via Kantorovich duality (11.6) and an $L^1$-bounded Vitali median maximal operator $M_{\mathrm{med}}$.

---

### 12.1 Sharp $2\pi$ Hopf–Lax Localized Cooperman Inequality and Streamline-Frame Turning Law [PROVED — 2026-11-26 23:22 EST]

**Theorem 12.1 (`HL-LOCAL-COOP`, spatial-overlap resolution of separated `(Q0)`, and streamline-frame turning law).**
1. *(Sharp $2\pi$ Hopf–Lax Localized Cooperman Inequality)* *Let $b \in L^1([0, 1]; C^1(\mathbb T^2; \mathbb R^2))$ be a pure shear field at a.e. $t \in [0, 1]$, i.e. $b(t, x) = c(t) + g(t, x\cdot n(t))\,e(t)$ with $n(t) \in \mathbb S^1$, $e(t) = n(t)^\perp$, arbitrary (possibly infinite) direction switches, flow $X_t$, cost $A := \int_0^1 \int_{\mathbb T^2} |D_x b(t, x)|_F\,dx\,dt$, and Lagrangian gradient integral $G_{\mathrm{Lag}}(u) := \int_0^1 |D_x b(t, X_t u)|_F\,dt$. Let $\varepsilon \in (0, \frac14)$.*
   - *(a) Open-set Lagrangian localization:* *For every proper nonempty open set $D_0 \subsetneq \mathbb T^2$, setting $D_t := X_t(D_0)$ and $r_t(x) := \operatorname{dist}(x, D_t^c)$,*
     $$
     \int_{D_0} \mathrm{TV}_{[0, 1]}\Big(\log\max\!\big(\varepsilon,\, r_t(X_t u)\big)\Big)\,du
     \ \le\ 2\pi \int_{D_0} G_{\mathrm{Lag}}(u)\,du.
     \tag{12.1}
     $$
     *In particular, $\int_{D_0}\sup_{t \in [0, 1]} \left|\log\frac{\max(\varepsilon, r_0(u))}{\max(\varepsilon, r_t(X_t u))}\right|\,du \le 2\pi \int_{D_0} G_{\mathrm{Lag}}(u)\,du$.*
   - *(b) General advected Hopf–Lax potentials:* *For every lower semicontinuous function $f_0 : \mathbb T^2 \to [0, \infty]$ ($f_0 \not\equiv +\infty$), setting $f_t := f_0 \circ X_t^{-1}$ and $R_t(x) := \min\!\Big(\frac12,\, \inf_{q \in \mathbb T^2}\sqrt{d(x, q)^2 + f_t(q)}\Big)$,*
     $$
     \int_{\mathbb T^2} \mathrm{TV}_{[0, 1]}\Big(\log\max\!\big(\varepsilon,\, R_t(X_t u)\big)\Big)\,du
     \ \le\ 2\pi\,A.
     \tag{12.2}
     $$
   - *(c) Single-scale tail, $L^2$ pair bound, and spatial-overlap `(Q0)` bound:* *Let $\mu$ be any probability measure on $\mathbb T^2\times\mathbb T^2$ with marginals $\mu_1, \mu_2 \le \mathrm{Leb}$, and let $G_{\mathrm{Lag}}^Y(w) := G_{\mathrm{Lag}}(X_1^{-1} w)$. Then for every $R \in [\varepsilon, \frac18]$,*
     $$
     \iint_{\{d(X_1 u, X_1 v) \ge R\}} \log^+\frac{R/64}{d_\varepsilon(u, v)}\,d\mu(u, v) \ \le\ 384\pi\,A,
     \qquad
     \iint_{\mathbb T^2\times\mathbb T^2} \left(\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{384\,d_\varepsilon(u, v)}\right)^2 d\mu(u, v) \ \le\ 768\pi\,A\,L.
     \tag{12.3}
     $$
     *Moreover, partitioning $\{d(X_1 u, X_1 v) \ge 2^{-K_\varepsilon}\}$ ($K_\varepsilon := \lceil\log_2(1/\varepsilon)\rceil$) into dyadic final-scale shells $E_k := \{(u, v) : d(X_1 u, X_1 v) \in [2^{-k}, 2^{-k+1})\}$ ($k = 1, \dots, K_\varepsilon$), letting $S_k \subset \mathbb T^2$ be any measurable set supporting the first marginal of $(X_1\times X_1)_\#(\mu|_{E_k})$, $R_k := \min(\frac18, 2^{-k})$, $U_k := \{w \in \mathbb T^2 : \operatorname{dist}(w, S_k) < R_k/32\}$, and $\mathcal O_{\mu, X_1}(w) := \sum_{k=1}^{K_\varepsilon} \mathbf 1_{U_k}(w)$, one has*
     $$
     E_\varepsilon(\mu, X_1)
     \ \le\ \log(384) \;+\; 384\pi \int_{\mathbb T^2} \mathcal O_{\mu, X_1}(w)\,G_{\mathrm{Lag}}^Y(w)\,dw.
     \tag{12.4}
     $$
2. *(Streamline-Frame Pythagorean and Curvature Turning Law for general smooth flows)* *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be any smooth divergence-free velocity field with flow $X_t$. On the open set $\Omega_+ := \{(t, x) \in [0, 1]\times\mathbb T^2 : b(t, x) \ne 0\}$, put $v := |b| > 0$, $e := b/v$, $n := e^\perp = (-e_2, e_1)$, and streamline curvature $\kappa_e := \langle (e\cdot\nabla) e,\, n\rangle$. Then at every $(t, x) \in \Omega_+$, in the local orthonormal basis $(n, e)$,*
   $$
   D_x b \ =\ \begin{pmatrix} -e\cdot\nabla v & \kappa_e\,v \\ n\cdot\nabla v & e\cdot\nabla v \end{pmatrix},
   \qquad
   |D_x b|_F^2 \ =\ (n\cdot\nabla v)^2 + (\kappa_e\,v)^2 + 2(e\cdot\nabla v)^2,
   \qquad
   -\det(D_x b) \ =\ (e\cdot\nabla v)^2 + (\kappa_e\,v)(n\cdot\nabla v).
   \tag{12.5}
   $$
   *Along every trajectory $X_t u$ on $\{t : (t, X_t u) \in \Omega_+\}$,*
   $$
   \frac{d}{dt}\,e(t, X_t u) \ =\ \partial_t e(t, X_t u) + (\kappa_e v)\,n,
   \qquad
   \frac{d}{dt}\,n(t, X_t u) \ =\ \partial_t n(t, X_t u) - (\kappa_e v)\,e,
   \tag{12.6}
   $$
   *so $|(b\cdot\nabla) n| = |(b\cdot\nabla) e| = |\kappa_e|\,v \le |D_x b|_F$ pointwise on $\Omega_+$ and*
   $$
   \int_0^1 \int_{\{b(t, X_t u) \ne 0\}} \big|(b\cdot\nabla) n(t, X_t u)\big|\,du\,dt
   \ =\ \int_0^1 \int_{\{b(t, x) \ne 0\}} |\kappa_e(t, x)|\,|b(t, x)|\,dx\,dt
   \ \le\ \operatorname{cost}(b).
   \tag{12.7}
   $$
   *In particular: (i) inside any circular curved shear sheet $b(r, \theta) = f(r)\,\hat e_\theta$ ($e = \hat e_\theta, n = -\hat e_r$) with $|f'(r)| \ge |f(r)|/r$, the second singular value satisfies $\sigma_2(D_x b) = |f(r)|/r = |\kappa_e|\,v$ exactly; (ii) in a constant-speed curved band ($f(r) \equiv W$), $\sigma_2(D_x b) \equiv 0$ everywhere while $|\kappa_e|\,v = W/r = |D_x b|_F > 0$; and (iii) on pure $S_V + S_H$, $(b\cdot\nabla) n \equiv 0$ and $\sigma_2 \equiv 0$, so all trajectory turning lies in $\partial_t n$.*

*Proof.*
**Part 1(a) and 1(b).** We treat both together; for 1(a), take $f_0 = +\infty\cdot\mathbf 1_{D_0}$ and omit the $\frac12$ cap (since $D_t \subsetneq \mathbb T^2$ is proper, $r_t(x) \le \frac{1}{\sqrt{2}}$ automatically, and we integrate over $u \in D_0$). Let $\Phi_t(x)$ denote $r_t(x)$ in 1(a) and $R_t(x)$ in 1(b). For any $u \in \mathbb T^2$ (or $D_0$) and $t, t' \in [0, 1]$, $|d(X_{t'} u, X_{t'} v)^2 - d(X_t u, X_t v)^2| \le 2\sqrt{2}\int_t^{t'}\|b(s)\|_\infty\,ds$ uniformly in $v \in \mathbb T^2$, so $t \mapsto \Phi_t(X_t u)^2$ and $t \mapsto \log\max(\varepsilon, \Phi_t(X_t u))$ are absolutely continuous on $[0, 1]$, with $\mathrm{TV}_{[0, 1]}(\log\max(\varepsilon, \Phi_t(X_t u))) = \int_0^1 |\frac{d}{dt}\log\max(\varepsilon, \Phi_t(X_t u))|\,dt$.

Lift $\Phi_t$ and $f_t$ periodically to $\mathbb R^2$. For every $t$, $\tilde x \mapsto \Phi_t(\tilde x)^2 - |\tilde x|^2$ is an infimum of affine (and in 1(b), the concave function $\frac14 - |\tilde x|^2$) functions, hence concave on $\mathbb R^2$ and differentiable a.e. Since $f_t$ is LSC (and $D_t^c$ is closed in 1(a)), whenever $\Phi_t(\tilde x)^2 < \frac14$ (or $\tilde x \in \widetilde D_t$ in 1(a)), the infimum is attained at some $\tilde q_* \in \mathbb R^2$; if $\Phi_t^2 - |\cdot|^2$ is differentiable at $\tilde x$, then $-2\tilde q_*$ is its unique supergradient, so $\tilde q_*$ is unique. By Fubini and area preservation of $X_t$, at a.e. $(t, u)$: (i) $t$ is a Lebesgue point of $s \mapsto b(s, \cdot)$ in $C^1(\mathbb T^2)$ and $b(t, \cdot)$ is a shear $c(t) + g(t, x\cdot n) e$; (ii) $s \mapsto \Phi_s(X_s u)^2$ and $s \mapsto \log\max(\varepsilon, \Phi_s(X_s u))$ are differentiable at $t$; and (iii) $\Phi_t^2 - |\cdot|^2$ is differentiable at $X_t u$. At any such $(t, u)$:
- If $\Phi_t(X_t u) \le \varepsilon$, or (in 1(b)) $\Phi_t(X_t u) = \frac12$, then $s \mapsto \log\max(\varepsilon, \Phi_s(X_s u))$ attains a global extremum at $t$, so its derivative at $t$ is $0$.
- Otherwise, $\Phi_t(X_t u) > \varepsilon$ (and $< \frac12$ in 1(b)), and letting $v_* \in \mathbb T^2$ be the point whose lift is the unique minimizer $\tilde q_*$, for all small $h \ne 0$ we have $\Phi_{t+h}(X_{t+h} u)^2 \le d(X_{t+h} u, X_{t+h} v_*)^2 + f_0(v_*) = \Phi_t(X_t u)^2 + 2 h\langle X_t u - \tilde q_*,\, b(t, X_t u) - b(t, \tilde q_*)\rangle + o(h)$. Letting $h \to 0^+$ and $h \to 0^-$ pins the derivative to equality. Writing $\tilde q_* - \tilde x = \alpha n + \beta e$ at $x = X_t u$, $b(t, \tilde q_*) - b(t, \tilde x) = (g(t, \tilde x\cdot n + \alpha) - g(t, \tilde x\cdot n)) e$, so
$$
\left|\frac{d}{dt}\log\max\!\big(\varepsilon, \Phi_t(X_t u)\big)\right|
\ =\ \mathbf 1_{\{\Phi_t(x) > \varepsilon\}}\,\frac{|\beta(x)|}{\Phi_t(x)^2}\left|\int_0^{\alpha(x)} g'(t, x\cdot n + s)\,ds\right|.
$$
Split into $\alpha(x) > 0$ and $\alpha(x) < 0$. By area preservation of $X_t$ and Tonelli's theorem under the measure-preserving change of variables $(x, s) \mapsto (w, s) = (x + s n \bmod \mathbb Z^2,\, s)$ on $\mathbb T^2\times(0, \infty)$:
$$
\int_{\mathbb T^2} \mathbf 1_{\{\alpha(x) > 0,\ \Phi_t(x) > \varepsilon\}}\,\frac{|\beta(x)|}{\Phi_t(x)^2} \int_0^{\alpha(x)} |g'(t, (x + s n)\cdot n)|\,ds\,dx
\ =\ \int_{\mathbb T^2} |g'(t, w\cdot n)| \left(\int_0^\infty \mathbf 1_{\{\alpha(w - s n) > s,\ \Phi_t(w - s n) > \varepsilon\}}\,\frac{|\beta(w - s n)|}{\Phi_t(w - s n)^2}\,ds\right) dw.
$$
In 1(a), whenever $w - s n \in D_t$ and $0 < s < \alpha(w - s n) \le r_t(w - s n)$, we have $d(w, w - s n) = s < r_t(w - s n) = \operatorname{dist}(w - s n, D_t^c)$, so **$w \in D_t$ strictly** — localizing the outer $w$-integral strictly to $D_t$!

Now fix $w \in \mathbb T^2$ (with $w \in D_t$ in 1(a)), lift to $\tilde w \in \mathbb R^2$, and define for $s \ge 0$:
$$
h(s) \ :=\ \Phi_t(\tilde w - s n)^2 - s^2.
$$
Explicitly, $h(s) = \inf_{\tilde q \in \widetilde D_t^c}(|\tilde q - \tilde w|^2 + 2 s(\tilde q - \tilde w)\cdot n)$ in 1(a) and $h(s) = \min(\frac14 - s^2,\, \inf_{\tilde q}(|\tilde q - \tilde w|^2 + f_t(\tilde q) + 2 s(\tilde q - \tilde w)\cdot n))$ in 1(b). Then:
1. $h$ is concave on $[0, \infty)$, with $h(0) = \Phi_t(w)^2 \ge 0$ ($> 0$ in 1(a)), and $h(s) \le \frac12 - s^2 < 0$ for $s > \frac{1}{\sqrt{2}}$ (resp. $\le \frac14 - s^2 < 0$ for $s > \frac12$ in 1(b)).
2. At every $s > 0$ where $h$ is differentiable (all but countably many $s > 0$) and $\Phi_t(\tilde w - s n)$ is attained by $\tilde q_* = (\tilde w - s n) + \alpha n + \beta e$, setting $\tilde q := \tilde q_* - \tilde w = (\alpha - s) n + \beta e$ gives $h(s') \le |\tilde q|^2 + f_t(\tilde q_*) + 2 s'(\alpha - s) = h(s) + 2(\alpha - s)(s' - s)$ for all $s' \ge 0$, so $h'(s) = 2(\alpha - s)$. (In 1(b), the $\frac14 - s^2$ branch has derivative $-2 s < 0$, so $h'(s) > 0$ automatically rules it out.)
3. Hence $I_+ := \{s > 0 : h'(s) > 0\}$ is an interval $(0, s_*)$ with $0 \le s_* \le \frac{1}{\sqrt{2}}$ containing a.e. $s > 0$ with $\alpha(\tilde w - s n) > s$ (and $\Phi_t(\tilde w - s n) < \frac12$ in 1(b)). On $(0, s_*)$, $h'(s) > 0$ and $h(0) \ge 0$ give $h(s) > 0$, concavity gives $h(s) - s h'(s) \ge h(0) \ge 0 \implies \frac{h'(s)}{h(s)} \le \frac{1}{s}$, and since $q_1 := \alpha - s = \frac12 h'(s) > 0$, $s > 0$, and $f_t \ge 0$:
   $$
   h(s) \ =\ q_1^2 + \beta^2 + f_t(\tilde q_*) + 2 s q_1 \ \ge\ \beta^2,
   \qquad
   \Phi_t(\tilde w - s n)^2 \ =\ s^2 + h(s).
   $$
4. Putting $u(s) := h(s)/s^2 > 0$ on $(0, s_*)$, $u$ is locally Lipschitz and strictly decreasing on $(0, s_*)$ with $-\frac{u'(s)}{u(s)} = \frac{2}{s} - \frac{h'(s)}{h(s)} \ge \frac{1}{s}$ a.e. By absolute continuity on $[\delta, s_* - \delta]$ and monotone convergence as $\delta \downarrow 0^+$,
   $$
   \int_{I_+} \frac{|\beta(\tilde w - s n)|}{\Phi_t(\tilde w - s n)^2}\,ds
   \ \le\ \int_0^{s_*} \frac{\sqrt{u(s)}}{1 + u(s)}\,\frac{ds}{s}
   \ \le\ \int_0^{s_*} \frac{\sqrt{u(s)}}{1 + u(s)}\,\frac{-u'(s)}{u(s)}\,ds
   \ \le\ \int_0^\infty \frac{du}{\sqrt{u}(1 + u)} \ =\ \pi.
   $$
Replacing $n$ by $-n$ bounds the $\alpha(x) < 0$ piece by another $\pi$. Integrating over $t \in [0, 1]$ and pulling $D_t$ back to $D_0$ by area preservation of $X_t$ proves (12.1) and (12.2).

**Part 1(c).** Fix $R \in [\varepsilon, \frac18]$, put $N_1 := \lceil 1/R\rceil$, $N_2 := \lfloor 3/R\rfloor + 1$, $M := N_2 - N_1 + 1 > \frac{2}{R}$ (and every $N \in \{N_1, \dots, N_2\}$ satisfies $N \le \frac{3}{R} + 1 \le \frac{25}{8 R} < \frac{4}{R}$, so $\frac{1}{16 N} > \frac{R}{64}$). For $i \in \{1, 2\}$, $N \in \{N_1, \dots, N_2\}$, and $s \in [0, \frac{1}{N})$, define the open periodic strips $B^{(i)}_{N, s} := \{w \in \mathbb T^2 : \{(w_i - s) N\} \in (0, \frac12)\}$. For any $u_1, v_1 \in \mathbb T^2$ with $d(u_1, v_1) \ge R$, at least one coordinate $i \in \{1, 2\}$ satisfies $h := d_{\mathbb T}(u_{1, i}, v_{1, i}) \in [\frac{R}{\sqrt{2}}, \frac12]$. Set $\delta_N := d_{\mathbb T}(N h, 0) \in [0, \frac12]$. Since $\mathbf 1_{\{\delta_N \ge 1/8\}} \ge \sin^2(\pi N h) - \sin^2(\pi/8) = \frac{\sqrt{2}}{4} - \frac12\cos(2\pi N h)$ and $|\sum_{N = N_1}^{N_2} \cos(2\pi N h)| \le \frac{1}{\sin(\pi h)} \le \frac{1}{2 h} \le \frac{1}{\sqrt{2} R}$,
$$
\frac{1}{M}\sum_{N = N_1}^{N_2} \mathbf 1_{\{\delta_N \ge 1/8\}}
\ \ge\ \frac{\sqrt{2}}{4} - \frac{1}{2 M\sqrt{2} R}
\ >\ \frac{\sqrt{2}}{4} - \frac{\sqrt{2}}{8} \ =\ \frac{\sqrt{2}}{8} \ >\ \frac16.
$$
Whenever $\delta_N \ge \frac18$, letting $y := \{(u_{1, i} - s) N\}$ (uniform on $[0, 1)$ for uniform $s \in [0, \frac{1}{N})$) and $\tilde\theta := \{\pm N h\} \in [\frac18, \frac78]$ (sign of the shortest arc from $u_{1, i}$ to $v_{1, i}$), the event $\{y \in [\frac{1}{16}, \frac{7}{16}],\ \{y + \tilde\theta\} \in [\frac12, 1)\}$ has measure $\min(\frac38, \delta_N - \frac{1}{16}) \ge \frac{1}{16}$ (for $\tilde\theta \le \frac12$, take $y \in [\max(\frac{1}{16}, \frac12 - \tilde\theta), \frac{7}{16}]$; for $\tilde\theta > \frac12$, take $y \in [\frac{1}{16}, \min(\frac{7}{16}, 1 - \tilde\theta))$). On this event, $\operatorname{dist}(u_1, (B^{(i)}_{N, s})^c) \ge \frac{1}{16 N} > \frac{R}{64}$ and $v_1 \notin B^{(i)}_{N, s}$. Averaging uniformly over $(i, N, s)$ gives probability $> \frac12\cdot\frac16\cdot\frac{1}{16} = \frac{1}{192}$.

Applying (12.1) to the time-reversed pure shear flow $Y_t := X_{1-t}^{-1}$ (same cost $A$) on $D_0 = B^{(i)}_{N, s}$: whenever $u_1 \in D_0$ with $\operatorname{dist}(u_1, D_0^c) > \frac{R}{64}$ and $v_1 \notin D_0$, we have $u = Y_1 u_1 \in Y_1(D_0)$ and $v = Y_1 v_1 \notin Y_1(D_0)$, so $\operatorname{dist}(u, Y_1(D_0)^c) \le d(u, v) \le d_\varepsilon(u, v)$, hence $\log^+\frac{R/64}{d_\varepsilon(u, v)} \le \log^+\frac{\max(\varepsilon, r_0(u_1))}{\max(\varepsilon, r_1(Y_1 u_1))}$. Since the first marginal of $(X_1\times X_1)_\#\mu$ is $\le \mathrm{Leb}$, averaging over $(i, N, s)$ yields $\frac{1}{192}\iint_{\{d_1 \ge R\}} \log^+\frac{R/64}{d_\varepsilon(u, v)}\,d\mu \le 2\pi A$, proving the first inequality in (12.3). Integrating it with $R = e^{-t}$ over $t \in [\log 8, L]$ (noting that for any $(u, v)$ with $d_1 = d(X_1 u, X_1 v) \le \frac{1}{\sqrt{2}}$, $\min(d_1, \frac18) \ge \frac{\sqrt{2}}{8} d_1 > \frac{d_1}{6}$, and $a := \log\frac{1}{\min(d_1, 1/8)} < b := \log\frac{1}{64 d_\varepsilon(u, v)} \implies [a, b] \subset [\log 8, L]$) gives
$$
\frac12\iint \left(\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{384\,d_\varepsilon(u, v)}\right)^2 d\mu
\ \le\ \int_{\log 8}^L \iint_{\{d_1 \ge e^{-t}\}} \log^+\frac{e^{-t}/64}{d_\varepsilon(u, v)}\,d\mu\,dt
\ \le\ 384\pi\,A\,L,
$$
proving the second inequality in (12.3). Finally, for (12.4), on each dyadic shell $E_k$ ($k = 1, \dots, K_\varepsilon$, covering every pair with $d_\varepsilon(X_1 u, X_1 v) > d_\varepsilon(u, v)$), apply (12.1) to $Y_t$ on $D_k(i, N, s) := U_k \cap B^{(i)}_{N, s}$ with $R = R_k := \min(\frac18, 2^{-k})$: for $(u, v) \in E_k$ with $u_1 \in S_k$, $\operatorname{dist}(u_1, U_k^c) \ge R_k/32 > R_k/64$, so on the event of probability $> \frac{1}{192}$ we have $\operatorname{dist}(u_1, D_k^c) > R_k/64$ and $v_1 \notin D_k$, while the localized RHS of (12.1) is $\le 2\pi\int_{U_k} G_{\mathrm{Lag}}^Y(w)\,dw$. Noting $d(X_1 u, X_1 v) < 2^{-k+1} \le 6 R_k$ on $E_k$ gives $\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} \le \log(384) + \log^+\frac{R_k/64}{d_\varepsilon(u, v)}$; summing over $k = 1, \dots, K_\varepsilon$ yields (12.4).

**Part 2.** On $\Omega_+$, $b = v e$ with $|e| = 1$, so $(e\cdot\nabla) e \perp e$ and $(n\cdot\nabla) e \perp e$; hence $(e\cdot\nabla) e = \kappa_e n$ and $(n\cdot\nabla) e = \kappa_n n$ for $\kappa_n := \langle (n\cdot\nabla) e, n\rangle$. Differentiating $b = v e$ gives $(D_x b) e = (e\cdot\nabla v) e + (\kappa_e v) n$ and $(D_x b) n = (n\cdot\nabla v) e + (\kappa_n v) n$. Since $\operatorname{div} b = \operatorname{tr}(D_x b) = \kappa_n v + e\cdot\nabla v = 0$, we obtain $\kappa_n v = -e\cdot\nabla v$, giving all three identities in (12.5). Along $X_t u$, $\frac{d}{dt} e(t, X_t u) = \partial_t e + (b\cdot\nabla) e = \partial_t e + v(e\cdot\nabla) e = \partial_t e + (\kappa_e v) n$, and differentiating $n = e^\perp$ gives $\frac{d}{dt} n(t, X_t u) = \partial_t n - (\kappa_e v) e$, proving (12.6). From (12.5), $|\kappa_e| v \le |D_x b|_F$, and integrating over $[0, 1]\times\mathbb T^2$ with area preservation of $X_t$ proves (12.7). For $b(r, \theta) = f(r)\hat e_\theta$ ($e = \hat e_\theta, n = -\hat e_r$), $e\cdot\nabla v = 0$, $n\cdot\nabla v = -f'(r)$, and $\kappa_e v = f(r)/r$, so $D_x b = \begin{pmatrix}0 & f(r)/r \\ -f'(r) & 0\end{pmatrix}$ has singular values $\max(|f'(r)|, |f(r)|/r)$ and $\min(|f'(r)|, |f(r)|/r)$, establishing remarks (i)–(iii). $\square$

*Structural meaning for `(Q0)` and full resets:* Theorem 12.1 Part 1(c) shows that `HL-LOCAL-COOP` solves `(Q0)` completely whenever final dyadic shells have bounded (or $O(\log L)$) spatial overlap $\mathcal O_{\mu, X_1}$, isolating **finely intermixed** multiscale pairs inside common balls $B_{R_k/32}$ as the sole remaining obstruction in `(Q0)`. Meanwhile, Part 2 settles the curved-shear-sheet question: **all** spatial turning $|(b\cdot\nabla) n|$ is already controlled pointwise by $|D_x b|_F$ (integrating to $\le \operatorname{cost}(b)$, without needing $\sigma_2(D_x b)$ everywhere — and matching $\sigma_2 = |\kappa_e| v$ inside thin curved shear sheets). On a unit-cost slice of `refs/sweeping-parallel-bands.tex`, every active-strip particle undergoes $n \approx L/\log L$ turns across strip area $1/n$, so $\int_0^1\int |(b\cdot\nabla) n|\,du\,dt \asymp \frac{1}{n}\cdot n = 1 \asymp \operatorname{cost}(b)$ matches the pair-reset count $M_{\mathrm{pair}} = O(1)$ of Theorem 11.1 to the exact order.

---

### 12.2 Three Sharp Route-Killing Obstructions Toward `(Q0)` and `(S1)` [PROVED — 2026-11-26 23:22 EST]

Each obstruction below closes a concrete candidate route to `(Q0)` / `(S1)` and is explicitly audited for $o(L/\log L)$ mixing.

**Proposition 12.2 (Three sharp route-killing obstructions toward `(Q0)` and `(S1)`).**
1. *(Abstract black-box Cooperman $\sqrt{L}$ barrier)* *For every $\varepsilon \in (0, \frac18 e^{-16}]$, setting $L_0 := \log\frac{1}{8\varepsilon} \ge 16$, $Q := \lfloor\sqrt{L_0}\rfloor \ge 4$, and $\Delta := L_0/Q \in [\sqrt{L_0}, \frac54\sqrt{L_0}]$, the piecewise-constant functions $d_1(x) := \frac18 e^{-(j-1)\Delta}$ and $d_0(x) := \frac18 e^{-j\Delta} \ge \varepsilon$ on the $Q$ vertical strips $S_j := [\frac{j-1}{Q}, \frac{j}{Q})\times\mathbb T$ ($j = 1, \dots, Q$) satisfy*
   $$
   \sup_{R \in [\varepsilon, 1/8]} \int_{\{d_1(x) \ge R\}} \log^+\frac{R}{d_0(x)}\,dx \ \le\ 2,
   \qquad\text{yet}\qquad
   \int_{\mathbb T^2} \log^+\frac{d_1(x)}{d_0(x)}\,dx \ =\ \Delta \ \ge\ \sqrt{L_0}.
   \tag{12.8}
   $$
   *Hence no argument that treats single-scale Cooperman (12.3) as a black box can beat $O(\sqrt{A L})$ on `(Q0)` (whereas localized `HL-LOCAL-COOP` (12.4) immediately gives $O(1 + A)$ on any pure shear flow realizing the disjoint strips $S_j$).*
2. *(Smooth cost-$< \frac12$ pure-$S_V + S_H$ geometric cascade refuting pointwise $M(G_{\mathrm{Lag}})$ domination)* *For every integer $M \ge 3$ and $\varepsilon := 4^{-(M+2)}$, there exists an explicit $C^\infty$ pure $S_V + S_H$ flow $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with $\operatorname{cost}(b) < \frac12$ such that at $u := (0, 0)$ and $v := (2\varepsilon, 2\varepsilon)$:*
   $$
   \frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} \ =\ \frac{1}{16\varepsilon},
   \qquad
   \mathcal M_{\mathrm{conc}}(X_1 - \mathrm{id})(0, 0) \ \ge\ \frac{1}{160\varepsilon},
   \tag{12.9}
   $$
   *yet **all four** 2D Hardy–Littlewood maximal averages of the forward and backward Lagrangian gradient integrals $G_{\mathrm{Lag}}^X(z) := \int_0^1 |D_x b(t, X_t z)|_F\,dt$ and $G_{\mathrm{Lag}}^Y(w) := G_{\mathrm{Lag}}^X(X_1^{-1} w)$ are bounded by absolute constants independent of $M$ and $\varepsilon$:*
   $$
   M(G_{\mathrm{Lag}}^X)(u) < 205, \quad M(G_{\mathrm{Lag}}^X)(v) < 3280, \quad M(G_{\mathrm{Lag}}^Y)(X_1 u) < 21, \quad M(G_{\mathrm{Lag}}^Y)(X_1 v) < 184.
   \tag{12.10}
   $$
   *In particular, `(Q0)` and `(S1)` cannot be proved via any pointwise bound $\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} \le \Phi\big(M(G_{\mathrm{Lag}}^X)(u), M(G_{\mathrm{Lag}}^X)(v), M(G_{\mathrm{Lag}}^Y)(X_1 u), M(G_{\mathrm{Lag}}^Y)(X_1 v)\big)$.*
3. *(Concentric-disk unsigned sweeping-front obstruction)* *Fix $\varepsilon \in (0, 2^{-7})$, $W \in (0, 10^{-3}]$, and $\delta \in (0, 10^{-3}\varepsilon]$, and let $\psi \in C^\infty(\mathbb T)$ satisfy $\psi \equiv 1$ on $[\delta, \frac12]$, $\psi \equiv 0$ on $[\frac12 + \delta, 1]$, increasing smoothly on $[0, \delta]$ and decreasing smoothly on $[\frac12, \frac12 + \delta]$. Set $b(t, x_1, x_2) := \big(0,\, W\,\psi((x_1 - t)\bmod 1)\big)$ on $[0, 1]\times\mathbb T^2$ (cost $= 2 W$). For concentric disks $B_{\rho_k}(c)$ centered at $c = (\frac14, \frac14)$ with $\rho_k := 2^{-k} \in [4\varepsilon, \frac18]$, let $r_k(t, u) := \operatorname{dist}(X_t u, X_t(B_{\rho_k}(c))^c)$ and $\Delta_k(t, u) := \log\frac{\max(\varepsilon, r_k(t, u))}{2\max(\varepsilon, r_{k+1}(t, u))}$. Then on the sub-disk $U_k := B_{0.02\rho_k}(c + (0.34\rho_k, 0.16\rho_k)) \subset B_{\rho_k/2}(c)$ and time interval $I_k := [\frac14 + 0.55\rho_k,\, \frac14 + 0.75\rho_k]$,*
   $$
   \int_{I_k} \left|\frac{d}{dt}\Delta_k(t, u)\right| dt \ >\ 0.018\,W
   \qquad \forall u \in U_k,
   \qquad\Longrightarrow\qquad
   \sum_{k=3}^{K_\varepsilon - 2} \frac{1}{|B_{\rho_k/2}(c)|}\int_{B_{\rho_k/2}(c)} \int_0^1 \left|\frac{d}{dt}\Delta_k(t, u)\right| dt\,du
   \ >\ 2.8\cdot 10^{-5}\,W\,(K_\varepsilon - 4),
   \tag{12.11}
   $$
   *even though $X_1$ is an exact rigid vertical translation $(x_1, x_2) \mapsto (x_1, x_2 + W\int_{\mathbb T}\psi)$ (so $\Delta_k(1, u) - \Delta_k(0, u) \equiv 0$ identically for all $k$ and $u$).*

*Proof.*
**Part 1.** Write $R = \frac18 e^{-t}$ with $t \in [0, L_0]$. If $t = L_0$, then $R = \varepsilon \le d_0(x)$ everywhere and the integral is $0$. Otherwise choose the unique $k \in \{1, \dots, Q\}$ with $t \in [(k-1)\Delta, k\Delta)$. For $j < k$, $d_0 = \frac18 e^{-j\Delta} \ge \frac18 e^{-(k-1)\Delta} \ge R$, so $\log^+(R/d_0) = 0$. For $j > k$, $d_1 = \frac18 e^{-(j-1)\Delta} \le \frac18 e^{-k\Delta} < R$, so $S_j$ is disjoint from $\{d_1 \ge R\}$. Thus only $S_k$ (measure $1/Q$) contributes, with integrand $k\Delta - t \le \Delta$, giving $\le \frac{\Delta}{Q} = \frac{L_0}{Q^2} \le \frac{L_0}{(\sqrt{L_0} - 1)^2} \le \frac{16}{9} < 2$. Meanwhile $\int_{\mathbb T^2}\log^+(d_1/d_0)\,dx = \Delta \ge \sqrt{L_0}$.

**Part 2.** Pick $\chi \in C^\infty(\mathbb R)$ with $\chi = 0$ on $(-\infty, 0]$, $\chi = 1$ on $[1, \infty)$, $0 \le \chi' \le 1.1$ everywhere, $\chi'(t) \equiv 1.01$ on $[0.01, 0.99]$, and symmetric on $[0, 0.01]$ and $[0.99, 1]$ so $\chi(0.01) = \frac{1 - 0.98\cdot 1.01}{2} = 0.0051$ and $\chi(0.99) = 0.9949$. Put $\ell_j := 4^{j-1}\varepsilon$ ($j = 1, \dots, M$; $\ell_1 = \varepsilon$, $\ell_M = 4^{-3} = \frac{1}{64}$), and define $g_j \in C^\infty(\mathbb T)$ by
$$
g_j(s) \ :=\ \begin{cases}
0, & s \in [0, \ell_j] \cup [\frac34, 1], \\
6\ell_j\,\chi\!\left(\frac{s - \ell_j}{0.01\ell_j}\right), & s \in [\ell_j, 1.01\ell_j], \\
6\ell_j, & s \in [1.01\ell_j, \frac12], \\
6\ell_j\big(1 - \chi(4(s - \frac12))\big), & s \in [\frac12, \frac34].
\end{cases}
$$
Compose $V_1, H_1, \dots, V_M, H_M$ (where $V_j(x, y) = (x, y + g_j(x))$ and $H_j(x, y) = (x + g_j(y), y)$) on $2 M$ disjoint time subintervals of $[0, 1]$ using smooth $C_c^\infty$ time pulses of integral $1$. Then $b \in C^\infty([0, 1]\times\mathbb T^2)$ is pure $S_V + S_H$ with $\operatorname{cost}(b) = \sum_{j=1}^M 24\ell_j = 8\cdot 4^{-2}(1 - 4^{-M}) < \frac12$. Note that on the rising ramp $R_j := [\ell_j, 1.01\ell_j]$, $0 \le g_j' \le 660$, with $g_j'(s) = 606 > 600$ whenever $g_j(s) \in [0.0051\cdot 6\ell_j,\ 0.9949\cdot 6\ell_j]$.

*Orbits and (12.9):* $X_t(0, 0) \equiv (0, 0)$. For any $z \in B_{8\varepsilon}(0, 0) \cap [1.01\varepsilon, \infty)^2$ (including $v = (2\varepsilon, 2\varepsilon)$), induction on $j = 1, \dots, M$ shows that after $(V_1, H_1, \dots, V_{j-1}, H_{j-1})$, $(x^{(j-1)}, y^{(j-1)}) = z + (2\ell_j - 2\varepsilon)(1, 1) \in [1.01\ell_j, \frac12]^2$ (as $2\ell_j - 0.99\varepsilon > 1.01\ell_j$ and $2\ell_M + 8\varepsilon < \frac12$), so every $g_j$ acts at its plateau value $6\ell_j$, giving $X_1 z = z + (\frac18 - 2\varepsilon)(1, 1)$ (in particular $X_1 v = (\frac18, \frac18)$ and $\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} = \frac{\sqrt{2}/8}{2\sqrt{2}\varepsilon} = \frac{1}{16\varepsilon}$). Meanwhile, every $z \in B_{8\varepsilon}(0, 0) \cap (-8\varepsilon, 0]^2$ (area $\frac14|B_{8\varepsilon}|$) has $X_1 z - z = (0, 0)$, while $B_{8\varepsilon}(0, 0) \cap [1.01\varepsilon, \infty)^2$ has area $\ge (16\pi - 2\cdot 1.01\cdot 8)\varepsilon^2 > 34\varepsilon^2 > \frac18|B_{8\varepsilon}|$ and constant displacement $(\frac18 - 2\varepsilon)(1, 1)$ at distance $\sqrt{2}(\frac18 - 2\varepsilon) > \frac{1}{10}$ (for $M \ge 3$) from $(0, 0)$. Hence $r_{\mathrm{conc}}(X_1 - \mathrm{id}; (0, 0), 8\varepsilon) \ge \frac{1}{20}$ and $\mathcal M_{\mathrm{conc}}(X_1 - \mathrm{id})(0, 0) \ge \frac{1/20}{8\varepsilon} = \frac{1}{160\varepsilon}$, proving (12.9).

*Proof of (12.10):* For any $s \in (0, \frac12]$, whenever $s > \frac18$ (resp. $s \ge \frac{1}{16}$), the trivial global bound $\frac{1}{\pi s^2}\int_{B_s} G_{\mathrm{Lag}} \le \frac{\operatorname{cost}(b)}{\pi s^2}$ gives $< \frac{32}{\pi} < 11$ (resp. $< \frac{128}{\pi} < 41$). Thus assume $s \le \frac18$ (resp. $s < \frac{1}{16}$ for $X_1 v$).
1. *$M(G_{\mathrm{Lag}}^X)(u)$:* For $z \in B_s(0, 0)$ ($s \le \frac18$), every intermediate coordinate satisfies $(x^{(m)}, y^{(m)}) \in (-s,\, s + 2\ell_{M+1}) \subset (-\frac18, \frac14) \bmod 1$, disjoint from $[\frac12, \frac34]$. Hence NO falling ramp is ever hit, and every Jacobian $D V_m, D H_m$ has nonnegative entries ($g_m' \ge 0$). If $s \le \frac{\varepsilon}{4}$, then $G_{\mathrm{Lag}}^X \equiv 0$ on $B_s(0, 0)$. Otherwise let $i_0 \ge 1$ be the largest index with $\ell_{i_0} < 4 s$.
   - *Scales $j \le i_0$ ($\ell_j < 4 s$):* By area preservation of $\Phi_{j-1} := H_{j-1}\circ V_{j-1}\circ\cdots\circ V_1$, $\int_{B_s(0, 0)} g_j'(x^{(j-1)}(z))\,dz = \int_{\Phi_{j-1}(B_s)} g_j'(w_1)\,dw$. Since $w_2 \in (-s, s + 2\ell_j)$ (height $2 s + 2\ell_j < 10 s$) on $\Phi_{j-1}(B_s)$ and $\int_{R_j} g_j' = 6\ell_j$, this integral is $\le 60 s\ell_j$. The same bound holds for $g_j'(y^{(j)}(z))$ (as $V_j$ preserves $x^{(j-1)} \in (-s, s + 2\ell_j)$). Summing over $\ell_j < 4 s$ ($\sum_{j=1}^{i_0} \ell_j < \frac{16}{3} s$) and dividing by $\pi s^2$ gives $\le \frac{640}{\pi} < 204$.
   - *Scales $j \ge i_0 + 1$ ($\ell_j \ge 4 s$):* Put $u_m := (\partial_{z_1} + \partial_{z_2}) x^{(m)} \ge 1$, $v_m := (\partial_{z_1} + \partial_{z_2}) y^{(m)} \ge 1$, $\alpha_m := g_m'(x^{(m-1)}) \ge 0$, $\beta_m := g_m'(y^{(m)}) \ge 0$, so $v_m = v_{m-1} + \alpha_m u_{m-1}$ and $u_m = u_{m-1} + \beta_m v_m$. We show by strong induction on $k := j - i_0 \ge 1$ that $x^{(j-1)}(z) \in R_j \implies u_{j-1}(z) \ge 600^k$. Since $|z_1| < s \le \frac14\ell_j$ and $\sum_{m=1}^{j-2} g_m < 8\ell_{j-2} = \frac12\ell_j$, $x^{(j-1)} = z_1 + \sum_{m=1}^{j-2} g_m + g_{j-1}(y^{(j-1)}) \in [\ell_j, 1.01\ell_j]$ forces $g_{j-1}(y^{(j-1)}) \in (\frac14\ell_j, 1.26\ell_j) = (\frac16\cdot 6\ell_{j-1}, 0.84\cdot 6\ell_{j-1})$, so $y^{(j-1)} \in R_{j-1}$ and $\beta_{j-1} = 606 > 600$, giving $u_{j-1} \ge 600 v_{j-1}$ (proving $k = 1$). For $k \ge 2$, $\ell_{j-1} \ge 4 s$, so $y^{(j-1)} = z_2 + \sum_{m=1}^{j-2} g_m + g_{j-1}(x^{(j-2)}) \in [\ell_{j-1}, 1.01\ell_{j-1}]$ splits into: (B) $g_{j-1}(x^{(j-2)}) > \frac18\ell_{j-1}$, which forces $g_{j-1}(x^{(j-2)}) \in (\frac{1}{48}\cdot 6\ell_{j-1}, 0.21\cdot 6\ell_{j-1}) \implies x^{(j-2)} \in R_{j-1}$ and $\alpha_{j-1} = 606 > 600$, giving $u_{j-1} \ge 600^2 u_{j-2} \ge 600^{k+1}$; or (A) $g_{j-1}(x^{(j-2)}) \le \frac18\ell_{j-1}$, so $y^{(j-2)} \in [\frac78\ell_{j-1}, 1.01\ell_{j-1}]$, which (since $|z_2| + \sum_{m=1}^{j-3} g_m < \frac34\ell_{j-1}$) forces $g_{j-2}(x^{(j-3)}) \in (\frac{1}{12}\cdot 6\ell_{j-2}, 0.84\cdot 6\ell_{j-2}) \implies x^{(j-3)} \in R_{j-2}$ and $\alpha_{j-2} = 606 > 600$, giving $u_{j-1} \ge 600 v_{j-2} \ge 600^2 u_{j-3} \ge 600^k$ (with $u_0 = 1$ if $j - 3 = 0$). Writing $z = (q + p, -q + p)$ ($p, q \in (-s, s)$, Jacobian $2$), since $p \mapsto x^{(j-1)}(q + p, -q + p)$ is strictly increasing with derivative $u_{j-1} \ge 600^{j - i_0}$ on $\{x^{(j-1)} \in R_j\}$, 1D change of variables yields
   $$
   \int_{B_s(0, 0)} g_j'(x^{(j-1)}(z))\,dz
   \ \le\ 4 s \cdot \frac{\int_{R_j} g_j'}{600^{j - i_0}}
   \ =\ \frac{24 s\ell_j}{600^{j - i_0}}
   \ <\ \frac{384 s^2}{600}\left(\frac{4}{600}\right)^{j - 1 - i_0}.
   $$
   The identical argument for $y^{(j)}(z) \in R_j$ gives $v_j(z) \ge 600^{j - i_0}$ and the same upper bound. Summing over $j \ge i_0 + 1$ and dividing by $\pi s^2$ contributes $< 2\cdot\frac{384}{600\pi(1 - 4/600)} < 0.42$. Together with $\le 204$, $M(G_{\mathrm{Lag}}^X)(u) < 205$.
2. *$M(G_{\mathrm{Lag}}^X)(v)$:* For $s < 0.99\varepsilon$, $B_s(v) \subset [1.01\varepsilon, 3\varepsilon]^2$ stays on the plateaus at every stage, so $G_{\mathrm{Lag}}^X \equiv 0$ on $B_s(v)$. For $s \ge 0.99\varepsilon$, $B_s(v) \subset B_{4 s}(0, 0)$, so $M(G_{\mathrm{Lag}}^X)(v) \le 16\,M(G_{\mathrm{Lag}}^X)(u) < 3280$.
3. *$M(G_{\mathrm{Lag}}^Y)(X_1 u)$:* Running backward from $j = M$ down to $j = 1$ on $w \in B_s(0, 0)$ ($s \le \frac18$), backward induction shows $g_j(w_2) = g_j(w_1) = 0$ identically for every $j$ with $\ell_j \ge s$ (so $(x^{(j)}, y^{(j)}) = w$ and all $g_j'$-terms vanish for $\ell_j \ge s$). The remaining stages $\ell_j < s$ subtract at most $\sum_{\ell_m < s} 6\ell_m < 2 s$, keeping the backward image of $B_s(0, 0)$ in $(-3 s, s)^2$ (side $4 s$). Area preservation gives $\le 2\sum_{\ell_j < s} 4 s\cdot 6\ell_j < 64 s^2$, so dividing by $\pi s^2$ yields $M(G_{\mathrm{Lag}}^Y)(X_1 u) < \frac{64}{\pi} < 21$.
4. *$M(G_{\mathrm{Lag}}^Y)(X_1 v)$:* On $w \in B_s(\frac18, \frac18)$ ($s < \frac{1}{16}$), backward induction shows that for every $j$ with $\ell_j \ge 2 s$, $y^{(j)} = w_2 - \frac18 + 8\ell_j \in (8\ell_j - s, 8\ell_j + s) \subset [1.01\ell_j, \frac12]$ and $x^{(j-1)} = w_1 - \frac18 + 2\ell_j \in (2\ell_j - s, 2\ell_j + s) \subset [1.01\ell_j, \frac12]$, so $g_j(y^{(j)}) = g_j(x^{(j-1)}) = 6\ell_j$ and $g_j' \equiv 0$ identically. After the last such stage, $B_s(\frac18, \frac18)$ is rigidly translated; the remaining stages $\ell_j < 2 s$ subtract $< 16 s$, keeping every image inside a square of side $18 s$, so area preservation gives $\le 2\sum_{\ell_j < 2 s} 18 s\cdot 6\ell_j < 576 s^2$, and dividing by $\pi s^2$ yields $M(G_{\mathrm{Lag}}^Y)(X_1 v) < \frac{576}{\pi} < 184$.

**Part 3.** Since $b$ is a pure vertical shear, $x_1$ is preserved along every orbit. For $z \in \overline{B_{\rho_k}(c)}$ ($\rho_k \le \frac18$) and $t \in [0, \frac14 + 0.75\rho_k] \subset [0, \frac{11}{32}]$, we have $z_1 \in [\frac18, \frac38]$ and $z_1 - t \in [-\frac{7}{32}, \frac38]$, so $(z_1 - t)\bmod 1$ lies in $[\frac12 + \delta, 1]$ whenever $z_1 \le t$ (where $\psi = 0$) and in $[\delta, \frac12]$ whenever $z_1 \ge t + \delta$ (where $\psi = 1$). In particular, for every $t \in I_k = [\frac14 + 0.55\rho_k, \frac14 + 0.75\rho_k]$ and $z \in B_{\rho_k/2}(c)$, $z_1 < \frac14 + 0.5\rho_k < t$, so $b(t, \cdot) \equiv 0$ on $X_t(B_{\rho_k/2}(c))$ and $\frac{d}{dt}\log\max(\varepsilon, r_{k+1}(t, u)) \equiv 0$. Moreover, for $z \in \overline{B_{\rho_k}(c)}$ and $t \in I_k$, the vertical displacement $W\int_0^t \psi((z_1 - s)\bmod 1)\,ds$ is nondecreasing in $z_1$ and lies in $[W(\min(t, z_1) - \delta),\, W\min(t, z_1)]$. Subtracting the uniform vertical shift $W(\frac14 - \rho_k)$ leaves a differential displacement across $\overline{B_{\rho_k}(c)}$ in $[-\delta W,\, 1.75\rho_k W]$, so for all $q, u \in \overline{B_{\rho_k}(c)}$, $|(X_t q - X_t u) - (q - u)| \le (1.75\rho_k + \delta) W < 0.00176\rho_k$ (since $\delta \le 10^{-3}\varepsilon \le 2.5\cdot 10^{-4}\rho_k$ and $W \le 10^{-3}$).

Write local coordinates $\hat z := z - c$. For $u \in U_k = B_{0.02\rho_k}(c + (0.34\rho_k, 0.16\rho_k))$, $|\hat u| \in [0.355\rho_k, 0.396\rho_k]$ and polar angle $\phi \in [0.370, 0.513]$. Letting $p_0 := c + \rho_k \hat u/|\hat u|$ (so $|p_0 - u| = \rho_k - |\hat u| \le 0.645\rho_k$ and $r_k(t, u) \le 0.645\rho_k + 0.00176\rho_k < 0.65\rho_k$):
- Any $q = c + \rho_k(\cos\theta, \sin\theta) \in \partial B_{\rho_k}(c)$ with $\hat q_1 \le 0.76\rho_k$ has $|\theta| \ge \arccos(0.76) > 0.707$, so $|\theta - \phi| \ge 0.194 \implies 1 - \cos(\theta - \phi) > 0.0187 \implies |q - u| - |p_0 - u| = \frac{2\rho_k|\hat u|(1 - \cos(\theta - \phi))}{|q - u| + |p_0 - u|} > 0.355(0.0187)\rho_k > 0.0066\rho_k > 2\cdot 0.00176\rho_k$. Thus every nearest point $p_t \in \partial X_t(B_{\rho_k}(c))$ to $X_t u$ has preimage $q_t = X_t^{-1} p_t$ with $p_{t, 1} = q_{t, 1} > \frac14 + 0.76\rho_k > t + \delta$, so $b(t, p_t) = (0, W)$ while $b(t, X_t u) = (0, 0)$.
- Any $q \in \partial B_{\rho_k}(c)$ with $\hat q_2 \le 0.22\rho_k$ has $\theta \le \arcsin(0.22) < 0.222$, so $\phi - \theta \ge 0.148 \implies 1 - \cos(\theta - \phi) > 0.0109 \implies |q - u| - |p_0 - u| > 0.355(0.0109)\rho_k > 0.00386\rho_k > 2\cdot 0.00176\rho_k$. Thus $\hat q_{t, 2} > 0.22\rho_k$. Since $q_{t, 1} > u_1$, monotonicity of the vertical shift in $z_1$ gives $p_{t, 2} - (X_t u)_2 \ge \hat q_{t, 2} - \hat u_2 > 0.22\rho_k - 0.18\rho_k = 0.04\rho_k$.

Hence at a.e. $(t, u) \in I_k \times U_k$, $|\frac{d}{dt}\Delta_k(t, u)| = \frac{W(p_{t, 2} - (X_t u)_2)}{r_k(t, u)^2} > \frac{0.04 W\rho_k}{(0.65\rho_k)^2} > \frac{0.094 W}{\rho_k}$. Integrating over $I_k$ (length $0.20\rho_k$) gives $\int_{I_k}|\frac{d}{dt}\Delta_k|\,dt > 0.0188 W > 0.018 W$ for every $u \in U_k$. Since $|U_k|/|B_{\rho_k/2}(c)| = (0.02/0.5)^2 = 1.6\cdot 10^{-3}$ and $0.018\cdot 1.6\cdot 10^{-3} = 2.88\cdot 10^{-5} > 2.8\cdot 10^{-5}$, summing over $k = 3, \dots, K_\varepsilon - 2$ proves (12.11). Finally, $\int_0^1 \psi((x_1 - t)\bmod 1)\,dt = \int_{\mathbb T}\psi$ is independent of $x_1$, so $X_1$ is a rigid vertical translation and $\Delta_k(1, u) \equiv \Delta_k(0, u)$ identically. $\square$

*Audit of Obstructions 1–3 for $o(L/\log L)$ mixing:* None of the three flows beats $L/\log L$: Obstruction 1 is an abstract function pair $(d_0, d_1)$ not realized by a pure shear flow (and Theorem 12.1(c) rules it out on disjoint strips); Obstruction 2 is a pure $S_V + S_H$ flow (so Cooperman's inequality forces $\Omega(L)$ cost for mixing, and its own pair-stretching satisfies $E_\varepsilon(\mu, X_1) = O(1)$ since the stretched pairs at scale $\ell_j$ occupy area $O(\ell_j^2)$); Obstruction 3 has $X_1$ a rigid translation ($E_\varepsilon(\mu, X_1) \equiv 0$).

---

### 12.3 Exact Two-Sided Equivalence Between `(S1)` and Centered Concentration Maximal Integral [PROVED — 2026-11-26 23:30 EST]

Combining the Kantorovich duality (11.6) of Theorem 11.1 Part 3 with a Vitali $L^1$ bound for the $\frac78$-median maximal operator eliminates the adversarial measure $\mu$ completely, showing that `(S1)` is equivalent to the **centered** pointwise concentration bound $\mathcal I_{\mathrm{conc}}^{\mathrm{pt}}$ (which in turn directly implies the uncentered target `(S2)` of `SHARP-TARGET.md`; the converse `(S2) => (S1)` is not claimed).

**Theorem 12.3 (Universal two-sided equivalence of `(S1)` and $\mathcal I_{\mathrm{conc}}^{\mathrm{pt}}$).** *Let $X : \mathbb T^2 \to \mathbb T^2$ be any continuous map and $\varepsilon \in (0, \frac{1}{16})$. Define the centered $\frac78$-concentration radius and maximal stretching factor*
$$
r_{\mathrm{conc}}^{\mathrm{pt}}(X; u, r) \ :=\ \inf\left\{\rho \ge 0 : \big|\{z \in B_r(u) : d(X z, X u) \le \rho\}\big| \ge \frac78\,|B_r(u)|\right\},
\qquad
\Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; u) \ :=\ \sup_{r \in [\varepsilon, 1/8]} \frac{r_{\mathrm{conc}}^{\mathrm{pt}}(X; u, r)}{r},
$$
*together with $\mathcal I_{\mathrm{conc}}^{\mathrm{pt}}(X, \varepsilon) := \int_{\mathbb T^2} \log^+\Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; u)\,du$ and $\mathcal E_{\mathrm{pair}}(X, \varepsilon) := \sup_{\mu_1, \mu_2 \le \mathrm{Leb}} \iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(X u, X v)}{d_\varepsilon(u, v)}\,d\mu(u, v)$. Then $\Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; \cdot)$ is lower semicontinuous (hence Borel measurable), and*
$$
\frac12\,\mathcal E_{\mathrm{pair}}(X, \varepsilon) - \log 4
\ \le\ \mathcal I_{\mathrm{conc}}^{\mathrm{pt}}(X, \varepsilon)
\ \le\ \frac{73}{2}\,\mathcal E_{\mathrm{pair}}(X, \varepsilon).
\tag{12.12}
$$
*Moreover, $\mathcal M_{\mathrm{conc}}(X - \mathrm{id})(u) := \sup_{r \in [\varepsilon, 1/8]} \frac{r_{\mathrm{conc}}(X - \mathrm{id}; u, r)}{r} \le 1 + \Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; u)$ pointwise everywhere.*

*Proof.*
*Measurability:* For fixed $r \in [\varepsilon, \frac18]$ and $\rho \ge 0$, the closed set $\{(u, z) : d(X z, X u) \le \rho\}$ makes $u \mapsto |\{z \in B_r(u) : d(X z, X u) \le \rho\}|$ upper semicontinuous (by reverse Fatou), so $\{u : r_{\mathrm{conc}}^{\mathrm{pt}}(X; u, r) > \rho\}$ is open. Moreover, as $q \uparrow r$, $B_q(u) \uparrow B_r(u)$, so monotone convergence implies $\sup_{r \in [\varepsilon, 1/8]} r_{\mathrm{conc}}^{\mathrm{pt}}(X; u, r)/r = \sup_{r \in (\mathbb Q \cap [\varepsilon, 1/8]) \cup \{\varepsilon\}} r_{\mathrm{conc}}^{\mathrm{pt}}(X; u, r)/r$, which is lower semicontinuous.

*Left inequality:* Take any $u, v \in \mathbb T^2$. If $d(u, v) > \frac{1}{16}$, then $\frac{d_\varepsilon(X u, X v)}{d_\varepsilon(u, v)} \le \frac{1/\sqrt{2}}{1/16} < 16 = 4^2$, so $\log^+\frac{d_\varepsilon(X u, X v)}{d_\varepsilon(u, v)} < 2\log 4$. Otherwise $r := d_\varepsilon(u, v) \in [\varepsilon, \frac{1}{16}]$, so $2 r \in [2\varepsilon, \frac18] \subset [\varepsilon, \frac18]$. Let $m$ be the midpoint of a minimizing geodesic between $u$ and $v$. Since $d(u, v) \le r$ and $2 r \le \frac18 < \frac14$, $B_{3 r/2}(m) \subset B_{2 r}(u) \cap B_{2 r}(v)$, giving $|B_{2 r}(u) \cap B_{2 r}(v)| \ge \frac{9}{16}|B_{2 r}(u)| > \frac28|B_{2 r}(u)|$. Put $\rho_u := r_{\mathrm{conc}}^{\mathrm{pt}}(X; u, 2 r) \le 2 r\Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; u)$ and $\rho_v := r_{\mathrm{conc}}^{\mathrm{pt}}(X; v, 2 r) \le 2 r\Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; v)$. By right-continuity of $\rho \mapsto |\{z \in B_{2 r}(u) : d(X z, X u) \le \rho\}|$, the sets $G_u := \{z \in B_{2 r}(u) : d(X z, X u) \le \rho_u\}$ and $G_v := \{z \in B_{2 r}(v) : d(X z, X v) \le \rho_v\}$ satisfy $|B_{2 r}(u)\setminus G_u| \le \frac18|B_{2 r}(u)|$ and $|B_{2 r}(v)\setminus G_v| \le \frac18|B_{2 r}(v)|$. Hence $G_u \cap G_v \ne \emptyset$; picking $z_* \in G_u \cap G_v$ yields
$$
d(X u, X v) \ \le\ d(X u, X z_*) + d(X z_*, X v)
\ \le\ 2 r\big(\Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; u) + \Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; v)\big)
\ \le\ 4 r\max\!\big(\Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; u),\, \Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; v)\big).
$$
Thus $\frac{d_\varepsilon(X u, X v)}{d_\varepsilon(u, v)} \le 4\max(1, \Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; u))\max(1, \Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; v))$, so $\log^+\frac{d_\varepsilon(X u, X v)}{d_\varepsilon(u, v)} \le 2\log 4 + \log^+\Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; u) + \log^+\Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; v)$ for all $u, v \in \mathbb T^2$. Integrating against any $\mu$ with $\mu_1, \mu_2 \le \mathrm{Leb}$ gives $\mathcal E_{\mathrm{pair}}(X, \varepsilon) \le 2\log 4 + 2\mathcal I_{\mathrm{conc}}^{\mathrm{pt}}(X, \varepsilon)$.

*Right inequality:* Fix $\delta > 0$. By Kantorovich duality (11.6) of Theorem 11.1 Part 3 and symmetry of $c(u, v) := \log^+\frac{d_\varepsilon(X u, X v)}{d_\varepsilon(u, v)}$ (replacing $f_1, f_2$ by $g := \frac12(f_1 + f_2)$), there exists a nonnegative Borel function $g \in L^1(\mathbb T^2)$ with $\int_{\mathbb T^2} g\,du \le \frac12(\mathcal E_{\mathrm{pair}}(X, \varepsilon) + \delta)$ such that $c(u, v) \le g(u) + g(v)$ for all $u, v \in \mathbb T^2$. Define the $\frac78$-median maximal function
$$
M_{\mathrm{med}}(g)(u) \ :=\ \sup_{r \in [\varepsilon, 1/8]} \inf\left\{t \ge 0 : \big|\{v \in B_r(u) : g(v) > t\}\big| \le \frac18\,|B_r(u)|\right\}.
$$
For any $t \ge 0$, right-continuity of $s \mapsto |B_r(u) \cap \{g > s\}|$ gives $E_t := \{u \in \mathbb T^2 : M_{\mathrm{med}}(g)(u) > t\} = \bigcup_{r \in [\varepsilon, 1/8]} \{u : |B_r(u) \cap \{g > t\}| > \frac18|B_r(u)|\}$, which is a union of open sets (since $u \mapsto (\mathbf 1_{B_r(0)} * \mathbf 1_{\{g > t\}})(u)$ is continuous), hence open. For any compact $K \subset E_t$, covering $K$ by finitely many balls $B_{r_i}(u_i)$ with $r_i \in [\varepsilon, \frac18]$ and $|B_{r_i}(u_i) \cap \{g > t\}| > \frac18|B_{r_i}(u_i)|$ and applying greedy Vitali selection produces pairwise disjoint balls $B_{r_{j_k}}(u_{j_k})$ with $K \subset \bigcup_k B_{3 r_{j_k}}(u_{j_k})$, so $|K| \le 9\sum_k |B_{r_{j_k}}(u_{j_k})| < 72\sum_k |B_{r_{j_k}}(u_{j_k}) \cap \{g > t\}| \le 72|\{g > t\}|$. By inner regularity, $|E_t| \le 72|\{g > t\}|$ for every $t > 0$, so Fubini yields $\int_{\mathbb T^2} M_{\mathrm{med}}(g)\,du = \int_0^\infty |E_t|\,dt \le 72\int_{\mathbb T^2} g\,du$.

Now fix $u \in \mathbb T^2$ with $t_0 := M_{\mathrm{med}}(g)(u) < \infty$, any $r \in [\varepsilon, \frac18]$, and any $\eta > 0$. By definition of $M_{\mathrm{med}}(g)(u)$, $A_\eta := \{v \in B_r(u) : g(v) \le t_0 + \eta\}$ has $|A_\eta| \ge \frac78|B_r(u)|$. For every $v \in A_\eta$, $d_\varepsilon(u, v) \le r$ (as $r \ge \varepsilon$ and $d(u, v) < r$), so $\frac{d(X u, X v)}{r} \le \frac{d_\varepsilon(X u, X v)}{d_\varepsilon(u, v)} \le e^{g(u) + g(v)} \le e^{g(u) + t_0 + \eta}$. Hence $r_{\mathrm{conc}}^{\mathrm{pt}}(X; u, r) \le r\,e^{g(u) + t_0 + \eta}$ for all $\eta > 0$ and $r \in [\varepsilon, \frac18]$, giving $\log^+\Lambda_{\mathrm{conc}}^{\mathrm{pt}}(X; u) \le g(u) + M_{\mathrm{med}}(g)(u)$ pointwise. Integrating over $u \in \mathbb T^2$ gives $\mathcal I_{\mathrm{conc}}^{\mathrm{pt}}(X, \varepsilon) \le 73\int_{\mathbb T^2} g\,du \le \frac{73}{2}(\mathcal E_{\mathrm{pair}}(X, \varepsilon) + \delta)$; letting $\delta \downarrow 0^+$ completes (12.12). Finally, since $d((X z - z), (X u - u)) \le d(X z, X u) + d(z, u) < d(X z, X u) + r$ on $B_r(u)$, choosing center $c = X u - u$ gives $r_{\mathrm{conc}}(X - \mathrm{id}; u, r) \le r + r_{\mathrm{conc}}^{\mathrm{pt}}(X; u, r)$. $\square$

---

### 12.4 Numerical Verification of Section 12 [NUMERICAL — 2026-11-26 23:30 EST]

Verified in `scripts/test_sec12_local_coop.c` (`clang -O2 -Wall -Wextra -lm`, zero warnings, all five test suites `PASS`):
1. **Theorem 12.1 Part 1 (`Test 1` — `HL-LOCAL-COOP`):** On a 4-stage smooth localized alternating $V/H$ flow ($A = 0.80$, $2\pi A = 5.026548$) using exact 2D periodic EDT ($128\times 128$): Disk 1 at $(0.125, 0.125)$ gave `LHS = 0.012550 <= local_2pi_RHS = 0.302969 << global_2pi_RHS = 5.026548`; Disk 2 at $(0.650, 0.650)$ (outside support) gave `LHS = 0.000000 = local_2pi_RHS`; and the non-binary advected Hopf–Lax potential $f_0(q) = 0.04(\sin^2(\pi q_1) + \sin^2(\pi q_2))$ ($64\times 64$ exact all-pairs infimum) gave $\int|\log(R_0/R_1)| = 0.164886 \le 2\pi A = 5.026548$ (`PASS`).
2. **Proposition 12.2 Part 2 (`Test 2` — Smooth Pure $S_V + S_H$ Geometric Cascade, $C^1$ ramp with constant slope $1/0.99$ on $[0.01, 0.99]$):** Across $M \in \{5, 7, 9\}$ ($\varepsilon \in \{6.10\cdot 10^{-5},\, 3.81\cdot 10^{-6},\, 2.38\cdot 10^{-7}\}$, $\operatorname{cost} \in [0.4995, 0.5000] < \frac12$), $d_1/d_0 = \frac{1}{16\varepsilon} \in \{1.02\cdot 10^3,\, 1.64\cdot 10^4,\, 2.62\cdot 10^5\}$, all four dyadic maximal averages stabilized identically at `M0u = 3.33, M1u = 3.48, M0v = 2.58, M1v = 1.67`, and on $B_{8\varepsilon}(0, 0)$ the two constant-displacement clusters occupied area fractions `f0 = 0.334, f1 = 0.369 > 0.125` (`PASS`).
3. **Proposition 12.2 Part 3 (`Test 3` — Concentric-disk sweeping rate):** At $W = 10^{-3}$ and $u = c + (0.34\rho_k, 0.16\rho_k)$ across four dyadic scales $\rho_k \in \{2^{-5}, 2^{-7}, 2^{-9}, 2^{-11}\}$, $\int_{I_k} |\frac{d}{dt}\Delta_k|\,dt / W = 0.1365$ identically to 4 decimal places (`PASS`).
4. **Theorem 12.1 Part 2 & Strip Probability (`Test 4`):** On the curved non-circular divergence-free streamfunction $\psi(x, y) = \sin(2\pi x)\cos(2\pi y) + 0.3\cos(4\pi x + 2\pi y)$ ($2500$ grid points), the Pythagorean identity (12.5) held to `max_rel_err = 1.08e-15` with `max(|kappa_e*v|/|Db|_F) = 0.997897 <= 1`; and across 5 scales $R \in [5\cdot 10^{-4}, 0.125] \times 401$ shifts $h \in [R/\sqrt{2}, \frac12]$, the exact random-strip separation probability had `min_prob = 0.074151 >= 1/192 = 0.005208` (`PASS`).
5. **Theorem 12.3 (`Test 5` — pointwise left inequality and Vitali $72\times$ median bound):** Across 50 random heavy-tailed fields on a $32\times 32$ grid, `max(avg M_med / avg g) = 2.4865 <= 72.0`; for the nearest-neighbor shift coupling on both a smooth vertical shear (`E_nn = 0.2995, I_conc^pt = 0.3279, 2log4 + 2I = 3.4284`) and a 2-round cat map (`E_nn = 1.8977, I_conc^pt = 1.5512, 2log4 + 2I = 5.8749`), there were `0` pointwise violations of $\log^+(d_1/d_0) \le 2\log 4 + \log^+\Lambda_u + \log^+\Lambda_v$ (`PASS`).

---

## 13. Attack on the `(Q0)` Reset Count & Miter-Joint Resets: Coarea Short-Component Reduction, $W_H$ Obstructions, Miter-Joint Turning Lower Bound, and Folding Barrier (2026-11-26 23:51 EST)

Following the supervisor's directive and `refs/construct-notes.md` §14 (specifically §14.4 item 2's dwell-time diagnosis for $W_H$ and Theorem 14.2's miter-joint rank-2 vanishing on `refs/sweeping-parallel-bands.tex`), we analyze the exact mechanism governing the completed reset count $\iint m_{\mathrm{sh}}\,d\mu$ in `(Q0)` and the spatial turning cost across miter joints:
1. **Theorem 13.1 `[PROVED]`:**
   - *(Part 1 — Unconditional Coarea + Record-Breaking Short-Component Reduction):* Restricting each completed reset $[\tau_r, \sigma_r)$ to **running-maximum record-breaking times** $E_r^{\mathrm{rec}}(u, v) := \{t \in [\tau_r, \sigma_r) : M_1'(t) > 0\}$ and applying the 1D coarea layer-cake decomposition to $g_H(t, \cdot)$ and $g_V(t, \cdot)$ unconditionally bounds **all** short-component (dipole / fine-sawtooth) crossings across all $L$ scales simultaneously by **$8 A$** (with zero $\log L$ loss, for arbitrary signs, arbitrary folding, arbitrary finely intermixed $\mu$, and $m_{\mathrm{sw}} = \infty$), reducing $\iint m_{\mathrm{sh}}\,d\mu$ strictly to isolated **long-edge** crossings on record-breaking times (eq. 13.1).
   - *(Part 2 — Two Sharp Obstructions to Naive $W_H$ Dwell-Time Bounds):* Directly testing `refs/construct-notes.md` §14.4 item 2 shows that: *(a)* the naive unsigned integral $\iint |g_H'|\,W_H^{\mathrm{comp}}\,dy\,dt$ blows up as $\ge \frac{K_\varepsilon - 5}{32}$ on a smooth cost-$10$ pure $S_V + S_H$ flow with $m_{\mathrm{sh}} \le 1$ everywhere (time-oscillation obstruction); and *(b)* even after restricting to record-breaking times $E_r^{\mathrm{rec}}$ (which kills (a)), replacing $|g_H(t, v_2) - g_H(t, u_2)|$ by $\int_{u_2}^{v_2}|g_H'|$ still blows up as $\ge \frac{7(K_\varepsilon - 5)}{256}$ on a smooth cost-$< 10$ flow with $m_{\mathrm{sh}} \le 1$ everywhere (spatial-dipole obstruction). Both obstructions are defeated simultaneously by the coarea + record-breaking reduction of Part 1, and neither produces $o(L/\log L)$ mixing.
   - *(Part 3 — Exact $p$-Independent Miter-Joint Streamline Turning on `refs/sweeping-parallel-bands.tex`):* Directly complementing `refs/construct-notes.md` Theorem 14.2 (which showed $\int_0^1\|s_2(D_x b)\|_{L^1}\,dt \le \int_0^1\|\sqrt{|\det D_x b|}\|_{L^1}\,dt \le \frac{36\pi n}{\sqrt{p}} \to 0$ as $p \to \infty$), our Theorem 12.1 Part 2 spatial turning integral satisfies $\int_0^{T_q}\int_{C_p}|(w_p\cdot\nabla) n|\,dx\,dt = \frac{\pi}{2}|C_p|$ (and $\pi|C_Z|$ for every rescaled rectangle half-turn) **identically for all $p \ge 2$**, giving $\int_0^1\int_{\{b \ne 0\}}|(b\cdot\nabla) n|\,dx\,dt \ge \frac{\pi}{2}(1 - \eta) n \asymp \operatorname{cost}(b)$ uniformly as $p \to \infty$.
2. **Proposition 13.2 `[PROVED]` (Lifted Monotone $W^{1, 1}$ Barrier — $5$-Line Bound for Lifted Monotone Pure $S_V + S_H$):** Every smooth lifted monotone pure $S_V + S_H$ flow on $\mathbb R^2$ with $1$-periodic nonnegative derivatives $g_V', g_H' \ge 0$ ($g_i(s + 1) = g_i(s) + c_i(t)$, $c_i \ge 0$, $m_{\mathrm{sw}} = \infty$, e.g. cat-map powers) obeys $\|D\widehat X_1\|_{L^1([0, 1]^2; |\cdot|_1)} < 8 e^A$, hence $E_\varepsilon(\mu, X_1) < 20 + 2 A$ on $\mathbb T^2$ and $\iint m_{\mathrm{sh}}^{\mathrm{lift}}\,d\mu \le \frac{20 + 3 A}{\log 2}$ for arbitrary finely intermixed $\mu$ (zero $\log L$ factor). Note that torus shear flows have $\int_{\mathbb T} g' = 0$ and thus necessarily include return ramps where $g' < 0$, so Proposition 13.2 serves as a structural barrier showing that escaping $\log\|DX_1\|_{L^1} \lesssim A$ requires **non-monotone folding** (negative-derivative return ramps interacting with positive-derivative regions).
3. **Theorem 13.3 `[PROVED]` (Exact Constant-$1$ 2D Cross-Coupled Rising-Sun Inequality, Quadratic Folding 2-Step & 4-Step `(Q0)` Bounds, and All-Switches Single-Epoch Reset Bound):**
   - Proves a sharp, log-free 2D cross-coupled rising-sun inequality $|\Omega_{++}(F_V, F_H)| \le A_V A_H$ (exact constant $1$, strictly beating the strong maximal function's $A_V A_H \log(1/(A_V A_H))$) in 5 lines via an area-preserving shear change of variables and F. Riesz's 1D Rising Sun Lemma (eq. 13.7).
   - Yields the unconditional **quadratic** folding `(Q0)` bounds $\iint m_{\mathrm{sh}}\,d\mu \le 60 A_V A_H$ for arbitrary 2-step flows and $\mu(\{m_{\mathrm{sh}} \ge 1\}) \le 480 A_V A_H$, $\iint m_{\mathrm{sh}}\,d\mu \le 1440 A_V A_H$ for arbitrary 4-step folding flows $V_1, H_1, V_2, H_2$ (which already contain exact $90^\circ$ sawtooth rotations on $\frac34$ of every $\ell\times\ell$ square) via an exact degree-$1$ fiber upcrossing inequality (eqs. 13.8–13.9), plus the unconditional $m_{\mathrm{sw}} = \infty$ single-epoch reset bound $\le 16 A$ (eq. 13.10).

---

### 13.1 Coarea Short-Component Reduction, $W_H$ Obstructions, and Miter-Joint Turning Lower Bound [PROVED — 2026-11-26 23:51 EST]

**Theorem 13.1 (Unconditional coarea short-component bound, sharp $W_H$ obstructions, and $p$-independent miter-joint turning).**
1. *(Unconditional coarea + record-breaking short-component bound for arbitrary pure $S_V + S_H$)* *Let $b \in L^1([0, 1]; C^\infty(\mathbb T^2; \mathbb R^2))$ be any pure $S_V + S_H$ flow ($[0, 1] = T_V \sqcup T_H$, $b(t, x) = (0, g_V(t, x_1))$ on $T_V$ and $(g_H(t, x_2), 0)$ on $T_H$, arbitrary $m_{\mathrm{sw}} = \infty$, costs $A_V, A_H$, $A := A_V + A_H$), let $\varepsilon \in (0, \frac{1}{16})$ ($K_\varepsilon := \lceil\log_2(1/\varepsilon)\rceil$), and let $\mu$ be any Borel probability measure on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$. For each completed 2D-doubling reset $r < m_{\mathrm{sh}}(u, v)$ of Theorem 11.1 Part 2 (noting $r_r \in [\varepsilon, \frac14]$, so there is a unique $q \in \{2, \dots, K_\varepsilon\}$ with $r_r \in [2^{-q}, 2^{-q+1})$) with horizontal-first stopping time $\sigma_r = A_1 \le A_2$, define $M_1(t) := \max_{s \in [\tau_r, t]} \Delta_1(s)$ on $[\tau_r, \sigma_r]$, the record-breaking set $E_r^{(H), \mathrm{rec}}(u, v) := \{t \in [\tau_r, \sigma_r) : M_1'(t) > 0\}$, and $\mathcal A_q^{(H), \mathrm{rec}}(t) := \{(u, v) : \exists r < m_{\mathrm{sh}}(u, v) \text{ with } \sigma_r = A_1 \le A_2,\ r_r \in [2^{-q}, 2^{-q+1}),\ t \in E_r^{(H), \mathrm{rec}}(u, v)\}$ (and symmetrically $\mathcal A_q^{(V), \mathrm{rec}}(t)$ for vertical-first resets). For a.e. $(t, \lambda) \in T_H \times \mathbb R$ (regular values of $g_H(t, \cdot)$), let $S_\lambda^{(H)}(t) := \{y \in \mathbb T : g_H(t, y) > \lambda\}$, and for each $a \in \partial S_\lambda^{(H)}(t)$ let $I_a \subset S_\lambda^{(H)}(t)$ and $J_a \subset S_\lambda^{(H)}(t)^c$ be the connected components adjacent to $a$ (similarly $S_\lambda^{(V)}(t)$ on $T_V$). Writing $\gamma_H(u(t), v(t)) \subset \mathbb T$ for the shorter closed torus arc between $X_{t, 2} u$ and $X_{t, 2} v$ (and $\gamma_V$ between $X_{t, 1} u$ and $X_{t, 1} v$), all short-component crossings ($|I| \le 4\cdot 2^{-q}$ or $|J| \le 4\cdot 2^{-q}$) contribute unconditionally at most $8 A$, yielding*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}(u, v)\,d\mu(u, v)
   \ \le\ 8\,A \;+\; \sum_{i \in \{H, V\}} \int_{T_i} \int_{\mathbb R} \sum_{a \in \partial S_\lambda^{(i)}(t)} \sum_{\substack{q = 4 \\ 4\cdot 2^{-q} < |I_a|}}^{K_\varepsilon} 2^q\,\mu\Big(\big\{(u, v) \in \mathcal A_q^{(i), \mathrm{rec}}(t) : a \in \gamma_i(u(t), v(t)),\ \mathbf 1_{S_\lambda^{(i)}(t)}(X_{t, j_i} v) \ne \mathbf 1_{S_\lambda^{(i)}(t)}(X_{t, j_i} u)\big\}\Big)\,d\lambda\,dt,
   \tag{13.1}
   $$
   *where $j_H := 2$ and $j_V := 1$. Moreover, the double integral on the right-hand side of (13.1) is bounded above by $4\iint m_{\mathrm{sh}}\,d\mu$ (so (13.1) is lossless up to the $8 A$ short-component term and a factor of $4$).*
2. *(Two sharp obstructions killing naive unsigned and record-breaking $W_H$ bounds)* *For every $\varepsilon \in (0, 2^{-8}]$ ($K_\varepsilon := \lceil\log_2(1/\varepsilon)\rceil \ge 8$), fixing the representative $x_2 \in (-\frac12, \frac12]$, take the Borel measure-preserving involution $T(x_1, x_2) := (x_1 - \frac12 x_2 \bmod 1,\; -x_2 \bmod 1)$ of $\mathbb T^2$ (smooth on $\mathbb T\times(-\frac12, \frac12)$) and pairing measure $\mu := (\mathrm{Id}\times T)_\#\mathrm{Leb}$ ($\mu_1 = \mu_2 = \mathrm{Leb}$):*
   - *(a) Time-oscillation obstruction to $\iint |g_H'|\,W_H^{\mathrm{comp}}$:* *There exists a smooth pure $S_V + S_H$ flow $b_a \in C^\infty([0, 1]\times\mathbb T^2)$ with $\operatorname{cost}(b_a) \le 10$ and $m_{\mathrm{sh}}(u, v) \le 1$ identically on $\mathbb T^2\times\mathbb T^2$, for which the completed-reset weight $W_H^{\mathrm{comp}}(t, y) := \sum_{q=2}^{K_\varepsilon} 2^q \mu(\{(u, v) : \exists r < m_{\mathrm{sh}} \text{ with } \sigma_r = A_1 \le A_2,\ r_r \in [2^{-q}, 2^{-q+1}),\ t \in [\tau_r, \sigma_r),\ y \in \gamma_H(u(t), v(t))\})$ satisfies*
     $$
     \int_{T_H} \int_{\mathbb T} |g_H'(t, y)|\,W_H^{\mathrm{comp}}(t, y)\,dy\,dt \ \ge\ \frac{K_\varepsilon - 5}{32}.
     \tag{13.2}
     $$
   - *(b) Spatial-dipole obstruction to record-breaking $\iint |g_H'|\,W_H^{\mathrm{rec}}$:* *There exists a smooth pure $S_V + S_H$ flow $b_b \in C^\infty([0, 1]\times\mathbb T^2)$ with $\operatorname{cost}(b_b) < 10$ and $m_{\mathrm{sh}}(u, v) \le 1$ identically on $\mathbb T^2\times\mathbb T^2$, for which the record-breaking weight $W_H^{\mathrm{rec}}(t, y) := \sum_{q=2}^{K_\varepsilon} 2^q \mu(\{(u, v) \in \mathcal A_q^{(H), \mathrm{rec}}(t) : y \in \gamma_H(u(t), v(t))\})$ still satisfies*
     $$
     \int_{T_H} \int_{\mathbb T} |g_H'(t, y)|\,W_H^{\mathrm{rec}}(t, y)\,dy\,dt \ \ge\ \frac{7(K_\varepsilon - 5)}{256}.
     \tag{13.3}
     $$
3. *(Exact $p$-independent miter-joint streamline turning on `refs/sweeping-parallel-bands.tex`)* *For every integer $p \ge 2$, let $H_p(x, y) := \frac12(x^{2p} + y^{2p})^{1/p}$ on $G_p := \{x^{2p} + y^{2p} < 1\}$ and $w_p := \chi(H_p)\nabla^\perp H_p$ with $\chi \equiv 1$ on $[\alpha, \beta] \subset (0, \frac12)$ (`refs/sweeping-parallel-bands.tex` Lemma 4 and `refs/construct-notes.md` Theorem 14.2), core $C_p := \{\alpha \le H_p \le \beta\}$, quarter-turn time $T_q := \frac12|G_p|$, and half-turn time $T_h := |G_p|$. Then for every $p \ge 2$ and every affine rescaling $w_Z$ of $w_p$ onto any rectangle $Z$ of sides $s_1, s_2$ (rescaled core $C_Z$, $|C_Z| = \frac{s_1 s_2}{4}|C_p|$):*
   $$
   \int_0^{T_q} \int_{C_p} \big|(w_p\cdot\nabla) n\big|\,dx\,dt \ =\ \frac{\pi}{2}\,|C_p|,
   \qquad
   \int_0^{T_h} \int_{C_Z} \big|(w_Z\cdot\nabla) n\big|\,dx\,dt \ =\ \pi\,|C_Z|.
   \tag{13.4}
   $$
   *Consequently, in `refs/sweeping-parallel-bands.tex` Theorem 1 with $B = J = n$ and error area $\eta \in (0, \frac12)$, the spatial turning integral of Theorem 12.1 Part 2 satisfies $\int_0^1\int_{\{b \ne 0\}} |(b\cdot\nabla) n(t, x)|\,dx\,dt \ge \frac{\pi}{2}(1 - \eta) n$ uniformly for all $p \ge 2$, even as $\int_0^1\int_{\mathbb T^2} s_2(D_x b) \le \frac{36\pi n}{\sqrt{p}} \to 0$.*

*Proof.*
**Part 1.** Consider the horizontal-first count $m_{\mathrm{sh}}^{(H)}(u, v)$ (the vertical-first count is symmetric). For each completed horizontal-first reset $r < m_{\mathrm{sh}}(u, v)$ ($\sigma_r = A_1 \le A_2$), $2 r_r = \Delta_1(\sigma_r) \le \frac12$ implies $r_r \in [\varepsilon, \frac14]$, so $r_r \in [2^{-q}, 2^{-q+1})$ for a unique $q \in \{2, \dots, K_\varepsilon\}$. On $[\tau_r, \sigma_r]$, $t \mapsto \Delta_1(t) = d_{\mathbb T}(X_{t, 1} u, X_{t, 1} v)$ is Lipschitz, so its running maximum $M_1(t) := \max_{s \in [\tau_r, t]} \Delta_1(s)$ is Lipschitz and nondecreasing, with $M_1(\tau_r) \le r_r$ and $M_1(\sigma_r) = 2 r_r$. At a.e. $t \in [\tau_r, \sigma_r]$ where both $\Delta_1$ and $M_1$ are differentiable: if $\Delta_1(t) < M_1(t)$ then $M_1$ is locally constant so $M_1'(t) = 0$; if $\Delta_1(t) = M_1(t)$ then comparing $\frac{M_1(t+h) - M_1(t)}{h}$ with $\frac{\Delta_1(t+h) - \Delta_1(t)}{h}$ for $h > 0$ and $h < 0$ pins $M_1'(t) = \Delta_1'(t)$. Since $|\Delta_1'(t)| \le \mathbf 1_{T_H}(t)|g_H(t, X_{t, 2} v) - g_H(t, X_{t, 2} u)|$ a.e. and $r_r \ge 2^{-q}$,
$$
1 \ \le\ \frac{M_1(\sigma_r) - M_1(\tau_r)}{r_r}
\ \le\ 2^q \int_{E_r^{(H), \mathrm{rec}}(u, v)} \mathbf 1_{T_H}(t)\,\big|g_H(t, X_{t, 2} v) - g_H(t, X_{t, 2} u)\big|\,dt.
$$
Substituting the 1D layer-cake identity $|g_H(t, y_2) - g_H(t, y_1)| = \int_{\mathbb R} |\mathbf 1_{S_\lambda^{(H)}(t)}(y_2) - \mathbf 1_{S_\lambda^{(H)}(t)}(y_1)|\,d\lambda$, summing over $r < m_{\mathrm{sh}}$ (noting the intervals $[\tau_r, \sigma_r)$ are pairwise disjoint over $r$, so the sets $\mathcal A_q^{(H), \mathrm{rec}}(t)$ are pairwise disjoint over $q = 2, \dots, K_\varepsilon$ at every $t$), and integrating over $\mu$ yields
$$
\iint m_{\mathrm{sh}}^{(H)}\,d\mu
\ \le\ \int_{T_H} \int_{\mathbb R} \sum_{q=2}^{K_\varepsilon} 2^q\,\mu\Big(\big\{(u, v) \in \mathcal A_q^{(H), \mathrm{rec}}(t) : \mathbf 1_{S_\lambda^{(H)}(t)}(X_{t, 2} v) \ne \mathbf 1_{S_\lambda^{(H)}(t)}(X_{t, 2} u)\big\}\Big)\,d\lambda\,dt.
$$
Fix $t \in T_H$ and a regular value $\lambda \in \mathbb R$ of $g_H(t, \cdot) \in C^\infty(\mathbb T)$ (full measure by Sard's theorem). If $S_\lambda^{(H)}(t) \in \{\emptyset, \mathbb T\}$, the integrand vanishes. Otherwise $S_\lambda^{(H)}(t) = \bigsqcup_{\alpha=1}^N I_\alpha$ and $S_\lambda^{(H)}(t)^c = \bigsqcup_{\alpha=1}^N J_\alpha$ are disjoint unions of $N \ge 1$ arcs with $\#(\partial S_\lambda^{(H)}(t)) = 2 N$. Split each crossing $(u, v) \in \mathcal A_q^{(H), \mathrm{rec}}(t)$ into:
- *Short crossings:* either the component $I_\alpha \subset S_\lambda^{(H)}(t)$ containing the $S_\lambda$-endpoint or the component $J_\beta \subset S_\lambda^{(H)}(t)^c$ containing the $S_\lambda^c$-endpoint satisfies $|I_\alpha| \le 4\cdot 2^{-q}$ or $|J_\beta| \le 4\cdot 2^{-q}$. Let $f_q^{(1)}(t, \cdot), f_q^{(2)}(t, \cdot)$ be the $y$-marginal densities of $X_t u$ and $X_t v$ on $\mathcal A_q^{(H), \mathrm{rec}}(t)$. Because $\mu_1, \mu_2 \le \mathrm{Leb}$, $X_t$ preserves area, and $\{\mathcal A_q^{(H), \mathrm{rec}}(t)\}_q$ are pairwise disjoint, $\sum_{q=2}^{K_\varepsilon}(f_q^{(1)}(t, z_2) + f_q^{(2)}(t, z_2)) \le 2$ a.e. For each fixed component $I_\alpha$, summing over all $q$ with $4\cdot 2^{-q} \ge |I_\alpha|$ (i.e. $2^q \le 4/|I_\alpha|$) gives
  $$
  \sum_{q : 2^q \le 4/|I_\alpha|} 2^q \int_{I_\alpha} \big(f_q^{(1)}(t, z_2) + f_q^{(2)}(t, z_2)\big)\,dz_2
  \ \le\ \frac{4}{|I_\alpha|} \int_{I_\alpha} 2\,dz_2 \ =\ 8,
  $$
  and identically $\le 8$ for each $J_\beta$, totaling $\le 16 N = 8\,\#(\partial S_\lambda^{(H)}(t))$. Integrating over $\lambda \in \mathbb R$ by the 1D coarea formula ($\int_{\mathbb R} \#(\partial S_\lambda^{(H)}(t))\,d\lambda = \int_{\mathbb T} |g_H'(t, y)|\,dy$) and $t \in T_H$ bounds all short crossings by $8 A_H$.
- *Long crossings:* both $|I_\alpha| > 4\cdot 2^{-q}$ and $|J_\beta| > 4\cdot 2^{-q}$. Since $I_\alpha, J_\beta \subset \mathbb T$ are disjoint ($|I_\alpha| + |J_\beta| \le 1$), this forces $4\cdot 2^{-q} < \frac12$, i.e. $q \ge 4$. Because $(u, v) \in \mathcal A_q^{(H), \mathrm{rec}}(t)$ has $d_{\mathbb T}(X_{t, 2} u, X_{t, 2} v) < 2 r_r < 4\cdot 2^{-q} \le \frac14 < \frac12$, the shorter closed torus arc $\gamma_H(u(t), v(t))$ is uniquely defined; since it connects $I_\alpha$ to $J_\beta \subset I_\alpha^c$, connectedness yields at least one endpoint $a \in \partial I_\alpha \subset \partial S_\lambda^{(H)}(t)$ with $a \in \gamma_H(u(t), v(t))$ and $|I_a| = |I_\alpha| > 4\cdot 2^{-q}$.
Summing the $H$- and $V$-contributions proves (13.1). For the upper bound, note that at each $(t, \lambda, u, v)$, the arc $\gamma_i(u(t), v(t))$ of length $< 4\cdot 2^{-q}$ can contain at most one endpoint $a \in \partial I_\alpha$ of the long component $I_\alpha$ ($|I_\alpha| > 4\cdot 2^{-q}$) containing the $S_\lambda$-endpoint; hence the inner sum over $a \in \partial S_\lambda^{(i)}(t)$ with $4\cdot 2^{-q} < |I_a|$ and $a \in \gamma_i$ is at most $|\mathbf 1_{S_\lambda^{(i)}(t)}(X_{t, j_i} v) - \mathbf 1_{S_\lambda^{(i)}(t)}(X_{t, j_i} u)|$, whose integral over $\lambda \in \mathbb R$ equals $|g_i(t, X_{t, j_i} v) - g_i(t, X_{t, j_i} u)| = M_{k_i}'(t)$ a.e. on $E_r^{(i), \mathrm{rec}}(u, v)$ (with $k_H := 1$, $k_V := 2$). Integrating over $t \in E_r^{(i), \mathrm{rec}}(u, v)$ yields $2^q(M_{k_i}(\sigma_r) - M_{k_i}(\tau_r)) \le 2^q(2 r_r) < 4$, so summing over $r$ and integrating over $\mu$ bounds the double integral in (13.1) by $4\iint m_{\mathrm{sh}}\,d\mu$.

**Part 2.** Pick $\psi \in C^\infty(\mathbb T)$ satisfying $\psi(s) = 4 s$ on $[-\frac{3}{16}, \frac{3}{16}]$ with $\int_{\mathbb T}|\psi'| \le 4$ (rising from $-\frac34$ to $+\frac34$ linearly on $[-\frac{3}{16}, \frac{3}{16}]$, rounding smoothly to peak $\frac78$ in $[\frac{3}{16}, \frac{5}{16}]$, decreasing smoothly to $-\frac78$ on $[\frac{5}{16}, \frac{11}{16}]$, and rounding back to $-\frac34$ on $[\frac{11}{16}, \frac{13}{16}]$, variation $\frac72 < 4$). Let $\tau_1 \in C_c^\infty((\frac12, \frac34); [0, \infty))$ and $\tau_2 \in C_c^\infty((\frac34, 1); [0, \infty))$ have $\int\tau_1 = \int\tau_2 = 1$. On $[\frac12, 1]$ (Stage 2, shared by $b_a$ and $b_b$), set $b(t, x_1, x_2) = (\tau_1(t)\psi(x_2), 0)$ on $[\frac12, \frac34]$ and $(0, \tau_2(t)\psi(x_1))$ on $[\frac34, 1]$ (Stage 2 cost $\le 8$). Note $\det DT = -1$, so $\mu := (\mathrm{Id}\times T)_\#\mathrm{Leb}$ has $\mu_1 = \mu_2 = \mathrm{Leb}$. Restrict attention to the rectangle $R := [-\frac{1}{32}, \frac{1}{32}]\times[\frac12\varepsilon, \frac{1}{32}]$: for $u = (x, s) \in R$, $v = T u = (x - \frac12 s, -s)$, so $\Delta_1(0) = \frac12 s$, $\Delta_2(0) = 2 s \ge \varepsilon$, and $r_0 = 2 s \in [\varepsilon, \frac{1}{16}]$.
- *(a)* On $[0, \frac12]$, set $b_a(t, x_1, x_2) = (h(t) g_0(x_2), 0)$ where $g_0 \in C^\infty(\mathbb T; [0, 1])$ equals $0$ on $[-\frac12 + \eta, -\eta]$, rises monotonically to $1$ on $[-\eta, \eta]$, equals $1$ on $[\eta, \frac12 - \eta]$, and falls monotonically back to $0$ on $[\frac12 - \eta, \frac12 + \eta]$ ($\eta := \frac{\varepsilon}{16}$, $\int|g_0'| = 2$, $\int_{-\eta}^{\eta} g_0' = 1$), and $h \in C_c^\infty((0, \frac12))$ consists of $2 N$ alternating pulses ($N := \lceil 16/\varepsilon\rceil$ positive pulses of integral $+\frac{1}{2 N}$ and $N$ negative pulses of integral $-\frac{1}{2 N}$), so $\int_0^{1/2}|h| = 1$ (Stage 1 cost $= 2$, total cost $\le 10$), $|\int_0^t h| \le \frac{1}{2 N} \le \frac{\varepsilon}{32}$, and $\int_0^{1/2} h = 0$ (hence $X_{1/2} = \mathrm{id}$). For every $(u, v) \in \mathbb T^2\times\mathbb T^2$ and $t \in [0, \frac12]$, $|\Delta_1(t) - \Delta_1(0)| \le \frac{\varepsilon}{32} < r_0$ and $\Delta_2(t) = \Delta_2(0) \le r_0$, so no doubling occurs on $[0, \frac12]$; during Stage 2, $\Delta_2$ is constant on $[\frac12, \frac34]$ (forcing $A_2 > \frac34$ and $\tau_1 > \frac34$) and $\Delta_1$ is constant on $[\frac34, 1]$ (forcing the next horizontal doubling time $A_1^{(1)} = \infty$), whence $m_{\mathrm{sh}}(u, v) \le 1$ identically on $\mathbb T^2\times\mathbb T^2$. On $R$, at $t = \frac34$, $u_1(\frac34) = x + 4 s \in [-\frac{1}{32}, \frac{5}{32}]$, $v_1(\frac34) = x - \frac92 s \in [-\frac{11}{64}, \frac{1}{32}] \subset [-\frac{3}{16}, \frac{3}{16}]$, so $\Delta_1(\frac34) = \frac{17}{2} s \in (4 s, \frac{17}{64}] \subset (2 r_0, \frac12)$ (giving $A_1 \in (\frac12, \frac34)$); on $[\frac34, 1]$, the lifted vertical separation $u_2(t) - v_2(t) = 2 s + 34 s\int_{3/4}^t \tau_2$ increases continuously from $2 s$ to $36 s$, passing through $4 s = 2 r_0 \le \frac18 < \frac12$ at $A_2 \in (\frac34, 1)$. Thus every $(u, v) \in R$ completes a horizontal-first reset with $\sigma_0 = A_1 \in (\frac12, \frac34)$. Since $2^{-K_\varepsilon} \in [\frac12\varepsilon, \varepsilon]$, every shell $q \in \{5, \dots, K_\varepsilon - 1\}$ has $[2^{-q-1}, 2^{-q}) \subset [\frac12\varepsilon, \frac{1}{32}]$, $\mu$-mass $\frac{1}{16}\cdot 2^{-q-1} = \frac{1}{32} 2^{-q}$ in $R$, and $\gamma_H(u(t), v(t)) = [-s, s] \supset [-\eta, \eta]$ throughout $[0, \frac12]$. Hence $W_H^{\mathrm{comp}}(t, y) \ge \frac{K_\varepsilon - 5}{32}$ for all $(t, y) \in [0, \frac12]\times[-\eta, \eta]$; integrating against $|h(t)| g_0'(y)$ (integral $1\cdot 1 = 1$) proves (13.2).
- *(b)* On $[0, \frac12]$, set $b_b(t, x_1, x_2) = (\tau_0(t)(\phi_{\mathrm{dip}}(x_2) + \frac{1}{16}\psi(x_2)), 0)$, where $\tau_0 \in C_c^\infty((0, \frac12); [0, \infty))$ has $\int_0^{1/2}\tau_0 = \frac12$ and $\phi_{\mathrm{dip}} \in C_c^\infty((-\frac{\varepsilon}{4}, \frac{\varepsilon}{4}); [0, 1])$ rises from $0$ to $1$ on $(-\frac{\varepsilon}{4}, 0]$ and falls from $1$ to $0$ on $[0, \frac{\varepsilon}{4})$ ($\int|\phi_{\mathrm{dip}}'| = 2$). Stage 1 cost is $\le \frac12(2 + \frac14) = \frac98$, so $\operatorname{cost}(b_b) \le \frac{73}{8} < 10$. Because $b_b$ is purely horizontal on $[0, \frac34]$ and purely vertical on $[\frac34, 1]$, again $m_{\mathrm{sh}}(u, v) \le 1$ identically on $\mathbb T^2\times\mathbb T^2$. On $R$, $u_2 = s \ge \frac12\varepsilon > \frac{\varepsilon}{4}$ and $v_2 = -s \le -\frac12\varepsilon < -\frac{\varepsilon}{4}$, so $\phi_{\mathrm{dip}}(u_2) = \phi_{\mathrm{dip}}(v_2) = 0$ and $\Delta_1'(t) = \frac12\tau_0(t) s \ge 0$ on $(0, \frac12)$, increasing $\Delta_1$ monotonically from $\frac12 s$ to $\frac34 s < 4 s = 2 r_0$. Thus $\{t \in (0, \frac12) : \tau_0(t) > 0\} \subset E_0^{(H), \mathrm{rec}}(u, v)$ for every $(u, v) \in R$, and Stage 2 gives $u_1(\frac34) = x + \frac{33}{8} s \in [-\frac{1}{32}, \frac{41}{256}]$, $v_1(\frac34) = x - \frac{37}{8} s \in [-\frac{45}{256}, \frac{1}{32}] \subset [-\frac{3}{16}, \frac{3}{16}]$, $\Delta_1(\frac34) = \frac{35}{4} s \in (4 s, \frac{35}{128}] \subset (2 r_0, \frac12)$ ($A_1 \in (\frac12, \frac34)$), while on $[\frac34, 1]$ the lifted vertical separation rises continuously from $2 s$ to $37 s$, crossing $4 s = 2 r_0 \le \frac18 < \frac12$ at $A_2 \in (\frac34, 1)$. Since $\int_{-\varepsilon/4}^{\varepsilon/4}|\phi_{\mathrm{dip}}' + \frac{1}{16}\psi'| \ge 2 - \frac18\varepsilon \ge \frac74$ and $W_H^{\mathrm{rec}}(t, y) \ge \frac{K_\varepsilon - 5}{32}$ on $\{\tau_0 > 0\}\times(-\frac{\varepsilon}{4}, \frac{\varepsilon}{4})$, integrating gives $\ge \frac12\cdot\frac74\cdot\frac{K_\varepsilon - 5}{32} = \frac{7(K_\varepsilon - 5)}{256}$, proving (13.3).

**Part 3.** On the core $C_p = \{\alpha \le H_p \le \beta\}$, $\chi(H_p) \equiv 1$, so $w_p = \nabla^\perp H_p$ is steady ($\partial_t e \equiv 0$). By `refs/sweeping-parallel-bands.tex` Lemma 4, every trajectory $X_t u$ ($u \in C_p$) traverses the closed curve $\{H_p = H_p(u)\}$ counterclockwise with exact period $2|G_p|$, reaching $R_{\pi/2} u$ at $t = T_q = \frac12|G_p|$ and $-u$ at $t = T_h = |G_p|$. By `refs/construct-notes.md` eq. (14.6), $\det D^2 H_p > 0$ and $\partial_{xx} H_p > 0$ away from the coordinate axes (and $D^2 H_p \succeq 0$ everywhere on $G_p\setminus\{0\}$), so each level curve is convex and the velocity direction $e(X_t u) = w_p(X_t u)/|w_p(X_t u)|$ turns monotonically counterclockwise ($\kappa_e |w_p| \ge 0$), rotating by exact angle $\frac{\pi}{2}$ over $[0, T_q]$ and $\pi$ over $[0, T_h]$. Under any orientation-preserving diagonal affine rescaling onto $Z$ (sides $s_1, s_2$), each level curve remains convex and centrally symmetric with the same period $2|G_p|$, so $e(X_t u)$ still rotates monotonically from $+e(u)$ to $-e(u)$ (angle $\pi$) over $[0, T_h]$. By Theorem 12.1 Part 2 (eq. 12.6) and area preservation of $X_t$, $\int_0^{T_q}\int_{C_p}|(w_p\cdot\nabla) n|\,dx\,dt = \int_{C_p}\int_0^{T_q} \kappa_e |w_p|(X_t u)\,dt\,du = \frac{\pi}{2}|C_p|$, and identically $\pi|C_Z|$ on $C_Z$ over $[0, T_h]$, proving (13.4). Because $|(b\cdot\nabla) n|$ is positively $1$-homogeneous in $b$ and invariant under $b \mapsto -b$, it is preserved identically by smooth monotone time-reparametrization of each subinterval and by time-reversal $b(t, z) = -g(1 - t, z)$. In `refs/sweeping-parallel-bands.tex` Theorem 1 ($B = J = n$), at each of the $n$ widths $\ell_j$ the quarter turns $Q_I$ tile total square area $1$ and the total non-core error area summed across all maps is $< \eta$, so summing (13.4) over the quarter turns $Q_I$ alone gives $\int_0^1\int_{\{b \ne 0\}} |(b\cdot\nabla) n|\,dx\,dt \ge \frac{\pi}{2}(n - \eta) \ge \frac{\pi}{2}(1 - \eta) n$ uniformly in $p \ge 2$. $\square$

*Audit of Obstructions 2(a)–2(b) for $o(L/\log L)$ mixing:* Both flows are pure $S_V + S_H$ with $m_{\mathrm{sh}} \le 1$ everywhere ($E_\varepsilon(\mu, X_1) = O(1)$), so neither violates `(Q0)` or mixes cheaply.

---

### 13.2 Lifted Monotone $W^{1, 1}$ Barrier: 5-Line Bound for Lifted Monotone Pure $S_V + S_H$ [PROVED — 2026-11-26 23:51 EST]

Because any smooth periodic shear on $\mathbb T$ has $\int_{\mathbb T} g' = 0$, torus shear flows necessarily combine positive- and negative-derivative regions (return ramps). To isolate the role of **non-monotone folding** (interaction between positive and negative shear derivatives), we record the exact 5-line $W^{1, 1}$ bound on lifted monotone flows on $\mathbb R^2$ ($g_V', g_H' \ge 0$, i.e. $g_i(s + 1) = g_i(s) + c_i(t)$ with $c_i \ge 0$), where $E_\varepsilon(\mu, X_1) < 20 + 2 A$ holds with zero $\log L$ factor for arbitrary finely intermixed $\mu$.

**Proposition 13.2 (Exact $W^{1, 1}$ bound on lifted monotone pure $S_V + S_H$ flows, $m_{\mathrm{sw}} = \infty$).** *Let $\widehat X_t = (F_t, G_t) : \mathbb R^2 \to \mathbb R^2$ be the lifted flow of a smooth (or piecewise smooth in $t$) monotone pure $S_V + S_H$ velocity field $\dot x_1 = g_H(t, x_2)$, $\dot x_2 = g_V(t, x_1)$ on $\mathbb R^2$ whose derivatives $g_V'(t, \cdot) \ge 0$ and $g_H'(t, \cdot) \ge 0$ are $1$-periodic in space with lifted total variation $A := \int_0^1\int_0^1 (g_V'(t, x) + g_H'(t, y))\,dx\,dt$ (descending to a torus diffeomorphism $X_1 : \mathbb T^2 \to \mathbb T^2$ whenever $\widehat X_1(u + e_i) - \widehat X_1(u) \in \mathbb Z^2$, e.g. powers of Arnold's cat map). Then:*
$$
\int_{[0, 1]^2} \big|D\widehat X_1(u)\big|_1\,du \ <\ 8\,e^A,
\tag{13.5}
$$
*and whenever $\widehat X_1$ descends to $X_1 : \mathbb T^2 \to \mathbb T^2$, for **every** $\varepsilon \in (0, \frac14)$ and **every** probability measure $\mu$ on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$ (arbitrarily finely intermixed),*
$$
E_\varepsilon(\mu, X_1) \ <\ 20 + 2\,A,
\qquad\text{and}\qquad
\iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}^{\mathrm{lift}}(u, v)\,d\mu(u, v) \ \le\ \frac{20 + 3\,A}{\log 2},
\tag{13.6}
$$
*where $m_{\mathrm{sh}}^{\mathrm{lift}}$ counts 2D-doublings of the lifted displacement $\widehat X_t \hat v - \widehat X_t \hat u$ (distinct from the torus reset count $m_{\mathrm{sh}}$ of `(Q0)`).*

*Proof.*
Writing $|M|_1 := \sum_{i, j} |M_{ij}|$, the variational ODE $\frac{d}{dt} D\widehat X_t = \begin{pmatrix} 0 & g_H'(t, G_t) \\ g_V'(t, F_t) & 0 \end{pmatrix} D\widehat X_t$ with $D\widehat X_0 = I$ has nonnegative entries ($g_V', g_H' \ge 0$), so every entry of $D\widehat X_t = \begin{pmatrix} F_x & F_y \\ G_x & G_y \end{pmatrix}$ remains nonnegative everywhere on $\mathbb R^2$ ($F_x, G_y \ge 1$, $F_y, G_x \ge 0$), and $F_t, G_t$ are nondecreasing in both coordinates. Put $W_x(t) := F_t(1, 1) - F_t(0, 0)$, $W_y(t) := G_t(1, 1) - G_t(0, 0)$ ($W_x(0) = W_y(0) = 1$), $c_V(t) := \int_0^1 g_V'(t, x)\,dx$, and $c_H(t) := \int_0^1 g_H'(t, y)\,dy$. By $1$-periodicity of $g_H'(t, \cdot) \ge 0$, $\dot W_x(t) = \int_{G_t(0, 0)}^{G_t(1, 1)} g_H'(t, y)\,dy \le \lceil W_y(t)\rceil c_H(t) \le (1 + W_y(t)) c_H(t)$, and symmetrically $\dot W_y(t) \le (1 + W_x(t)) c_V(t)$. Setting $W(t) := 2 + W_x(t) + W_y(t)$ ($W(0) = 4$), we have $\dot W(t) \le (c_V(t) + c_H(t)) W(t)$, so Gronwall yields $W(1) \le 4 e^A$. Using nonnegativity of $F_x, F_y, G_x, G_y$:
$$
\int_{[0, 1]^2} |D\widehat X_1|_1\,du
\ =\ \int_0^1\big(F_1(1, y) - F_1(0, y)\big)\,dy + \int_0^1\big(F_1(x, 1) - F_1(x, 0)\big)\,dx + \int_0^1\big(G_1(1, y) - G_1(0, y)\big)\,dy + \int_0^1\big(G_1(x, 1) - G_1(x, 0)\big)\,dx
\ \le\ 2\big(W_x(1) + W_y(1)\big) \ <\ 8\,e^A,
$$
proving (13.5).

When $\widehat X_1$ descends to $X_1 : \mathbb T^2 \to \mathbb T^2$, the continuous $\mathbb Z^2$-valued functions $w \mapsto \widehat X_1(w + e_i) - \widehat X_1(w)$ are constant on $\mathbb R^2$, so $D\widehat X_1$ is $\mathbb Z^2$-periodic with $M := \|D\widehat X_1\|_{L^1(\mathbb T^2; |\cdot|_F)} \le \|D\widehat X_1\|_{L^1(\mathbb T^2; |\cdot|_1)} < 8 e^A$, and $\widehat X_1(z + (1, 1)) - \widehat X_1(z) \equiv \widehat X_1(1, 1) - \widehat X_1(0, 0) = (W_x(1), W_y(1))$ for all $z \in \mathbb R^2$. Define $M_2(f)(u) := \sup_{0 < \rho \le 1/4} \frac{1}{|B_\rho(u)|}\int_{B_\rho(u)} f$. For any $u, v \in \mathbb T^2$ with $r := d(u, v) \in (0, \frac14]$ and lifts $|\hat u - \hat v| = r$ with midpoint $m$ ($B_{r/2}(m) \subset B_r(\hat u) \cap B_r(\hat v)$), averaging $|\widehat X_1(\hat u) - \widehat X_1(\hat v)| \le |\widehat X_1(\hat u) - \widehat X_1(\zeta)| + |\widehat X_1(\zeta) - \widehat X_1(\hat v)|$ over $\zeta \in B_{r/2}(m)$ via radial line integrals and dyadic annuli in $B_r(\hat u), B_r(\hat v)$ gives
$$
|\widehat X_1(\hat u) - \widehat X_1(\hat v)|
\ \le\ \frac{2}{\pi}\left(\int_{B_r(\hat u)}\frac{|D\widehat X_1(w)|_F}{|w - \hat u|}\,dw + \int_{B_r(\hat v)}\frac{|D\widehat X_1(w)|_F}{|w - \hat v|}\,dw\right)
\ \le\ 8\,r\,\Big(M_2(|D\widehat X_1|_F)(u) + M_2(|D\widehat X_1|_F)(v)\Big).
$$
Hence for $d(u, v) \le \frac14$, $\frac{d_\varepsilon^{\mathrm{lift}}(1)}{d_\varepsilon^{\mathrm{lift}}(0)} \le (1 + 16 M_2(u))(1 + 16 M_2(v))$ and $\frac{d_{\infty,\varepsilon}^{\mathrm{lift}}(1)}{d_{\infty,\varepsilon}^{\mathrm{lift}}(0)} \le \sqrt{2}(1 + 16 M_2(u))(1 + 16 M_2(v))$ (as $d_\infty \le d \le \sqrt{2}\,d_\infty$). For $d(u, v) > \frac14$, $\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} < 3$, while for closest lifts $\hat u, \hat v$ ($\hat v - \hat u \in [-\frac12, \frac12]^2$), setting $z := (\min(\hat u_1, \hat v_1), \min(\hat u_2, \hat v_2))$ places both $\hat u, \hat v$ in $z + [0, 1]^2$, so monotonicity gives $|\widehat X_1(\hat u) - \widehat X_1(\hat v)|_\infty \le \max(W_x(1), W_y(1)) < 4 e^A$ and $\frac{d_{\infty,\varepsilon}^{\mathrm{lift}}(1)}{d_{\infty,\varepsilon}^{\mathrm{lift}}(0)} < 16\sqrt{2}\,e^A < 23 e^A$ (since $d_{\infty,\varepsilon}^{\mathrm{lift}}(0) > \frac{1}{4\sqrt{2}}$ and $\varepsilon < \frac14 < 4 e^A$). By finite greedy Vitali 3-covering on $\mathbb T^2$ ($|\{M_2(f) > t\}| \le \frac{9 M}{t}$ for all $t > 0$), $\int_{\mathbb T^2}\log(1 + 16 M_2(|D\widehat X_1|_F))\,du \le \log(1 + 144 M) + 144 M\log(1 + \frac{1}{144 M}) \le 1 + \log(1 + 1152 e^A) < 8.1 + A$. Integrating over $\mu$ yields $E_\varepsilon(\mu, X_1) < \log 3 + 2(8.1 + A) < 20 + 2 A$ and $\iint\log^+\frac{d_{\infty,\varepsilon}^{\mathrm{lift}}(1)}{d_{\infty,\varepsilon}^{\mathrm{lift}}(0)}\,d\mu < \log 23 + A + 2(8.1 + A) < 20 + 3 A$. Finally, for the lifted displacement $(\Delta_1(t), \Delta_2(t)) = \widehat X_t\hat v - \widehat X_t\hat u$: by monotonicity ($g_V', g_H' \ge 0$), $(\Delta_1, \Delta_2)$ is trapped in Quadrants I and III with both $|\Delta_1|, |\Delta_2|$ nondecreasing, while in Quadrants II and IV both $|\Delta_1|, |\Delta_2|$ are nonincreasing until entering Quadrant I or III at some time $t^* \in [0, 1]$. Hence no doubling occurs on $[0, t^*]$, while $d_{\infty,\varepsilon}^{\mathrm{lift}}(t)$ is nondecreasing on $[t^*, 1]$, so $m_{\mathrm{sh}}^{\mathrm{lift}} = 0$ whenever $d_{\infty,\varepsilon}^{\mathrm{lift}}(1) < 2 d_{\infty,\varepsilon}^{\mathrm{lift}}(0)$, and in all cases $m_{\mathrm{sh}}^{\mathrm{lift}}\log 2 \le \log^+\frac{d_{\infty,\varepsilon}^{\mathrm{lift}}(1)}{d_{\infty,\varepsilon}^{\mathrm{lift}}(0)}$; integrating over $\mu$ gives (13.6). $\square$

*Remark (Contrast with folding torus flows).* On the torus $\mathbb T^2$, every smooth shear satisfies $\int_{\mathbb T} g' = 0$ and must include return ramps ($g' < 0$). When negative return ramps fold trajectories back into positive-derivative regions (as in a $K$-round sawtooth box cat map on $[0, 1/K]^2$ of torus cost $A = 4$, illustrated numerically in §13.4 `Test 4`), $\|DX_1\|_{L^1(\mathbb T^2)}$ escapes $8 e^A$ exponentially in $K$, which is why Theorem 13.3 below attacks **folding torus flows** directly without monotonicity assumptions.

---

### 13.3 Exact Constant-$1$ 2D Cross-Coupled Rising-Sun Inequality and Quadratic Folding `(Q0)` Bounds [PROVED — 2026-11-27 00:08 EST]

To attack **non-monotone folding** pure $S_V + S_H$ flows (including arbitrary sweeping/oscillating profiles and 3-shear sawtooth $90^\circ$ rotations) on arbitrarily finely intermixed pairings $\mu$, we prove a sharp, log-free 2D cross-coupled rising-sun inequality that strictly beats the strong maximal function's $A_V A_H\log(1/(A_V A_H))$ barrier, and combine it with an exact degree-$1$ fiber upcrossing bound.

**Theorem 13.3 (2D cross-coupled rising-sun inequality, quadratic folding 2-step & 4-step `(Q0)` bounds, and single-epoch reset bound).**
1. *(Exact constant-$1$ 2D cross-coupled rising-sun inequality)* *Let $L_1, L_2 > 0$ and let $F_V \in C([0, L_1])$, $F_H \in C([0, L_2])$ be continuous and nondecreasing with $A_V := F_V(L_1) - F_V(0)$ and $A_H := F_H(L_2) - F_H(0)$. Then the cross-coupled rising-sun set*
   $$
   \Omega_{++}(F_V, F_H)
   \ :=\ \Big\{(x, y) \in [0, L_1)\times[0, L_2) : \exists\, u \in (x, L_1],\ v \in (y, L_2] \text{ with } u - x \le F_H(v) - F_H(y) \text{ and } v - y \le F_V(u) - F_V(x)\Big\}
   $$
   *satisfies the sharp, log-free bound*
   $$
   \big|\Omega_{++}(F_V, F_H)\big| \ \le\ A_V\,A_H,
   \tag{13.7}
   $$
   *with exact constant $1$ (saturated as $\delta \downarrow 0$ by smoothed step jumps of heights $A_V \le L_2$, $A_H \le L_1$).*
2. *(Exact degree-$1$ fiber upcrossing bound and unconditional quadratic 2-step & 4-step folding `(Q0)` bounds)* *Let $\varepsilon \in (0, \frac14)$ and let $\mu$ be any Borel probability measure on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$ (arbitrarily finely intermixed).*
   - *(a) Degree-$1$ fiber upcrossing bound:* *For any smooth $1$-periodic functions $h_1, g_2 \in C^\infty(\mathbb T)$ with $\int_{\mathbb T}|h_1'| \le b_1$ and $\int_{\mathbb T}|g_2'| \le a_2$, the map $(x, y) \mapsto (x,\; \bar\phi_x(y))$ on $\mathbb T^2$ with $\bar\phi_x(y) := y + g_2(x + h_1(y)) \bmod 1$ obeys, for every Borel set $E \subset \mathbb T^2$,*
     $$
     \big|\{(x, y) \in \mathbb T^2 : (x, \bar\phi_x(y)) \in E\}\big| \ \le\ 2\,|E| + 4\,a_2\,b_1.
     \tag{13.8}
     $$
   - *(b) Quadratic 2-step and 4-step folding `(Q0)` bounds:* *For any smooth 2-step pure $S_V + S_H$ flow $b$ (purely vertical on $[0, t_*]$ of cost $A_V$, purely horizontal on $[t_*, 1]$ of cost $A_H$, arbitrary time-dependent sweeping/folding profiles, or symmetrically $H$ then $V$), $\iint m_{\mathrm{sh}}\,d\mu = \mu(\{m_{\mathrm{sh}} = 1\}) \le 60\,A_V\,A_H$. More generally, for any smooth 4-step alternating pure $S_V + S_H$ flow $b$ on $V_1 \sqcup H_1 \sqcup V_2 \sqcup H_2$ ($0 < t_1 < t_2 < t_3 < 1$, epoch costs $a_1, b_1, a_2, b_2$, $A_V := a_1 + a_2$, $A_H := b_1 + b_2$, arbitrary folding including 3-shear sawtooth $90^\circ$ rotations on $\frac34$ of every $\ell\times\ell$ square),*
     $$
     \mu\big(\{m_{\mathrm{sh}} \ge 1\}\big) \ \le\ 480\,A_V\,A_H
     \qquad\text{and}\qquad
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}(u, v)\,d\mu(u, v) \ \le\ 1440\,A_V\,A_H.
     \tag{13.9}
     $$
3. *(Unconditional all-switches single-epoch reset bound)* *For any pure $S_V + S_H$ flow $b$ on $[0, 1] = \bigsqcup_{k} V_k \sqcup \bigsqcup_j H_j$ (arbitrary $m_{\mathrm{sw}} = \infty$, total cost $A$), let $m_{\mathrm{sh}}^{\mathrm{single}}(u, v)$ count completed resets $r < m_{\mathrm{sh}}(u, v)$ whose first-doubling coordinate ($\Delta_2$ if $\sigma_r = A_2 \le A_1$, or $\Delta_1$ if $\sigma_r = A_1 < A_2$) increases by at least $\frac12 r_r$ during some single epoch $V_k$ or $H_j$ intersecting $[\tau_r, \sigma_r]$. Then*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}^{\mathrm{single}}(u, v)\,d\mu(u, v) \ \le\ 16\,A.
   \tag{13.10}
   $$

*Proof.*
**Part 1.** Put $f(z) := F_V(\min(L_1, \max(0, z))) - F_V(0)$ on $\mathbb R$, so $f : \mathbb R \to [0, A_V]$ is continuous and nondecreasing with $f(z) = 0$ for $z \le 0$ and $f(z) = A_V$ for $z \ge L_1$. Fix $\eta > 0$ and apply the area-preserving shear change of variables $(x, y) \mapsto (w_1, y) := (F_H(y) - x,\; y)$ (Jacobian determinant $-1$, $dx\,dy = dw_1\,dy$). For any $(x, y) \in \Omega_{++}(F_V, F_H)$ with $y > 0$ and witnesses $u \in (x, L_1]$, $v \in (y, L_2]$, we have $u \le F_H(v) - F_H(y) + x = F_H(v) - w_1$ and $F_V(u) - F_V(x) \ge v - y > 0$. By monotonicity of $f$ on $\mathbb R$, $f(F_H(v) - w_1) \ge f(u) = F_V(u) - F_V(0)$, so setting $G_{w_1}(y) := (1 + \eta) f(F_H(y) - w_1)$ (continuous and nondecreasing on $[0, L_2]$) yields
$$
G_{w_1}(v) - v
\ \ge\ (1 + \eta) f(u) - v
\ >\ (1 + \eta) f(x) - y
\ =\ G_{w_1}(y) - y.
$$
For each fixed $w_1 \in \mathbb R$, the open set $E(w_1) := \{y \in (0, L_2) : \exists\, v \in (y, L_2],\; G_{w_1}(v) - v > G_{w_1}(y) - y\}$ is by F. Riesz's 1D Rising Sun Lemma a countable disjoint union of open intervals $(a_i, b_i) \subset (0, L_2)$ with $G_{w_1}(b_i) - G_{w_1}(a_i) \ge b_i - a_i$ on each component, giving $|E(w_1)| \le \sum_i (G_{w_1}(b_i) - G_{w_1}(a_i)) \le G_{w_1}(L_2) - G_{w_1}(0) = (1 + \eta)(f(B_1 - w_1) - f(B_0 - w_1))$, where $B_0 := F_H(0)$ and $B_1 := F_H(L_2) = B_0 + A_H$. Note $f(B_1 - w_1) - f(B_0 - w_1) = 0$ for $|w_1| > R := L_1 + |B_0| + |B_1| + 1$; integrating over $w_1 \in [-R, R]$ by Tonelli's theorem and shifting variables $z = B_i - w_1$ yields
$$
\big|\Omega_{++}(F_V, F_H)\big|
\ \le\ \int_{-R}^{R} |E(w_1)|\,dw_1
\ \le\ (1 + \eta)\left(\int_{B_0 + R}^{B_1 + R} f(z)\,dz - \int_{B_0 - R}^{B_1 - R} f(z)\,dz\right)
\ =\ (1 + \eta)\,(B_1 - B_0)\,A_V
\ =\ (1 + \eta)\,A_V\,A_H,
$$
since $f \equiv A_V$ on $[B_0 + R, B_1 + R]$ and $f \equiv 0$ on $[B_0 - R, B_1 - R]$. Letting $\eta \downarrow 0$ proves (13.7).

**Part 2(a).** For each fixed $x \in \mathbb T$, lift $\bar\phi_x$ to $\phi_x(y) := y + g_2(x + h_1(y))$ on $\mathbb R$, so $\phi_x(y + 1) = \phi_x(y) + 1$ and $\phi_x'(y) = 1 + g_2'(x + h_1(y))\,h_1'(y)$. Let $E_x := \{w \in \mathbb T : (x, w) \in E\}$. Split $\{y \in [0, 1) : \bar\phi_x(y) \in E_x\}$ into $B_x := \{y \in [0, 1) : \phi_x'(y) \le \frac12\}$ and $G_x := \{y \in [0, 1) : \phi_x'(y) > \frac12,\; \bar\phi_x(y) \in E_x\}$. On $G_x$, $1 < 2\phi_x'(y)$, so by the 1D area formula, $|G_x| \le 2\int_{E_x} N_+(\bar\phi_x, w)\,dw$, where for every regular value $w \in \mathbb T$ (full measure by Sard's theorem) $N_\pm(\bar\phi_x, w) := \#\{y \in [0, 1) : \bar\phi_x(y) = w,\; \pm\phi_x'(y) > 0\}$. Picking any lift $\tilde w \in \mathbb R$ of a regular value $w$, the intermediate value theorem on $[0, 1]$ gives $\sum_{k \in \mathbb Z} \sum_{y \in [0, 1) : \phi_x(y) = \tilde w + k} \operatorname{sgn}(\phi_x'(y)) = \sum_{k \in \mathbb Z} (\mathbf 1_{\{\phi_x(1) > \tilde w + k\}} - \mathbf 1_{\{\phi_x(0) > \tilde w + k\}}) = 1$ (since $\phi_x(1) = \phi_x(0) + 1$), i.e. $N_+(\bar\phi_x, w) = 1 + N_-(\bar\phi_x, w)$. Hence $|G_x| \le 2|E_x| + 2\int_{\mathbb T} N_-(\bar\phi_x, w)\,dw = 2|E_x| + 2\int_{\{\phi_x' < 0\}} |\phi_x'(y)|\,dy$. Notice that $\phi_x'(y) \le \frac12 \implies |g_2'(x + h_1(y))\,h_1'(y)| \ge \frac12$, while $\phi_x'(y) < 0 \implies |\phi_x'(y)| < |g_2'(x + h_1(y))\,h_1'(y)|$. Integrating over $x \in \mathbb T$ and changing variables $X = x + h_1(y)$ gives
$$
\big|\{(x, y) \in \mathbb T^2 : (x, \bar\phi_x(y)) \in E\}\big|
\ \le\ 2\,|E| + 4\iint_{\mathbb T^2} |g_2'(x + h_1(y))|\,|h_1'(y)|\,dx\,dy
\ \le\ 2\,|E| + 4\,a_2\,b_1,
$$
proving (13.8).

**Part 2(b).** We first record the torus specialization of Part 1: given $f_1, f_2 \in L^1(\mathbb T; [0, \infty))$ ($\int f_i = A_i$) and constants $c_1, c_2 > 0$, $R_1 \in (0, \frac12]$, $R_2 \in (0, \frac12]$, let $\Omega_{\mathrm{tor}} := \{(x, y) \in \mathbb T^2 : \exists\, r \in (0, R_1],\; D \in (0, R_2] \text{ with } D \le c_1\int_{x - r}^{x + r} f_1 \text{ and } r \le c_2\int_{y - D}^{y + D} f_2\}$. Splitting $[x - r, x + r]$ and $[y - D, y + D]$ into left/right halves partitions $\Omega_{\mathrm{tor}}$ into $4$ sign quadrants; in each quadrant, choosing the torus origin by averaging so that the overhang interval of length $R_i$ carries mass $\le R_i A_i$ (and reflecting coordinates for negative signs) applies Part 1 on $[0, 1 + R_1]\times[0, 1 + R_2]$ with $F_1' = 2 c_1 f_1$ (mass $\le 2 c_1(1 + R_1) A_1$) and $F_2' = 2 c_2 f_2$ (mass $\le 2 c_2(1 + R_2) A_2$), yielding
$$
\big|\Omega_{\mathrm{tor}}\big| \ \le\ 16\,c_1 c_2\,(1 + R_1)(1 + R_2)\,A_1 A_2.
$$
For a 2-step flow ($V$ on $[0, t_*]$, $H$ on $[t_*, 1]$), $m_{\mathrm{sh}} \le 1$ identically; if $m_{\mathrm{sh}}(u, v) = 1$ then $r_0 \le \frac14$, $D := \Delta_2(t_*) \in (0, \frac12]$, $I := \int_{\gamma_V(u_1, v_1)} f_V \ge r_0$ (where $f_V := \int_0^{t_*} |g_V'|\,dt$, $f_H := \int_{t_*}^1 |g_H'|\,dt$), $D \le r_0 + I \le 2 I \le 2\int_{u_1 - r_0}^{u_1 + r_0} f_V$, and $r_0 \le \int_{y_1 - D}^{y_1 + D} f_H$ ($y_1 := X_{t_*, 2} u$). Since $(u_1, u_2) \mapsto (u_1, y_1)$ is area-preserving and $\mu_1 \le \mathrm{Leb}$, the torus specialization with $c_1 = 2, c_2 = 1, R_1 = \frac14, R_2 = \frac12$ gives $\mu(\{m_{\mathrm{sh}} = 1\}) \le 16\cdot 2\cdot 1\cdot\frac54\cdot\frac32 A_V A_H = 60\,A_V A_H$.

For a 4-step flow $V_1, H_1, V_2, H_2$ ($0 < t_1 < t_2 < t_3 < 1$), put $f_{V, j}(x) := \int_{V_j}|g_V'(t, x)|\,dt$ (mass $a_j$) and $f_{H, j}(y) := \int_{H_j}|g_H'(t, y)|\,dt$ (mass $b_j$). If $m_{\mathrm{sh}}(u, v) \ge 1$ then $r_0 \le \frac14$. Write $I_1 := \int_{\gamma_V(X_0 u, X_0 v)} f_{V, 1}$, $I_2 := \int_{\gamma_V(X_{t_2} u, X_{t_2} v)} f_{V, 2}$, $J_1 := \int_{\gamma_H(X_{t_1} u, X_{t_1} v)} f_{H, 1}$, $J_2 := \int_{\gamma_H(X_{t_3} u, X_{t_3} v)} f_{H, 2}$. Since $\Delta_2$ rises by $\ge r_0$ across $V_1 \cup V_2$ and $\Delta_1$ rises by $\ge r_0$ across $H_1 \cup H_2$, we have $I_1 + I_2 \ge r_0$ and $J_1 + J_2 \ge r_0$. Put $y_1 := X_{t_1, 2} u$, $x_2 := X_{t_2, 1} u$, $y_3 := X_{t_3, 2} u$. Partition $\{m_{\mathrm{sh}} \ge 1\}$ into four exhaustive cases:
1. *$J_1 \ge \frac12 r_0$ and $I_1 \ge \frac12 r_0$:* $\Delta_1(0) \le r_0$, $D_1 := \Delta_2(t_1) \in (0, \frac12]$ obeys $D_1 \le r_0 + I_1 \le 3 I_1$, and $r_0 \le 2 J_1$; with $(u_1, y_1)$ area-preserving and $(c_1, c_2, R_1, R_2) = (3, 2, \frac14, \frac12)$, $\mu(\text{Case 1}) \le 16\cdot 6\cdot\frac54\cdot\frac32\,a_1 b_1 = 180\,a_1 b_1$.
2. *$J_1 \ge \frac12 r_0$ and $I_1 < \frac12 r_0$ (so $I_2 \ge \frac12 r_0$):* $\Delta_2(t_1) \le r_0 + I_1 < \frac32 r_0 =: \tilde r \le \frac38$, $D_2 := \Delta_1(t_2) \in (0, \frac12]$ obeys $D_2 \le r_0 + J_1 \le 3 J_1$, and $\tilde r \le 3 I_2$; with $(y_1, x_2) = (X_{t_2, 2} u, X_{t_2, 1} u)$ area-preserving and $(c_1, c_2, R_1, R_2) = (3, 3, \frac38, \frac12)$ ($1 + \frac38 < \frac32$), $\mu(\text{Case 2}) \le 16\cdot 9\cdot\frac32\cdot\frac32\,b_1 a_2 = 324\,b_1 a_2$.
3. *$J_1 < \frac12 r_0$ (so $J_2 \ge \frac12 r_0$) and $I_2 \ge \max(\frac12 r_0, I_1)$:* $\Delta_1(t_2) \le r_0 + J_1 < \frac32 r_0 =: \tilde r \le \frac38$, $D_3 := \Delta_2(t_3) \in (0, \frac12]$ obeys $D_3 \le r_0 + I_1 + I_2 \le 4 I_2$, and $\tilde r \le 3 J_2$; with $(x_2, y_3) = (X_{t_3, 1} u, X_{t_3, 2} u)$ area-preserving and $(c_1, c_2, R_1, R_2) = (4, 3, \frac38, \frac12)$, $\mu(\text{Case 3}) \le 16\cdot 12\cdot\frac32\cdot\frac32\,a_2 b_2 = 432\,a_2 b_2$.
4. *$J_1 < \frac12 r_0$ (so $J_2 \ge \frac12 r_0$) and $I_1 \ge \max(\frac12 r_0, I_2)$:* $\Delta_1(0) \le r_0$, $D_3 := \Delta_2(t_3) \in (0, \frac12]$ obeys $D_3 \le r_0 + I_1 + I_2 \le 4 I_1$, and $r_0 \le 2 J_2$. Thus $(u_1, y_3)$ lies in a set $E \subset \mathbb T^2$ with $|E| \le 16\cdot 4\cdot 2\cdot\frac54\cdot\frac32\,a_1 b_2 = 240\,a_1 b_2$. Because $H_1$ fixes $x_2 = y_1$ and $V_2$ fixes $x_1 = u_1 + h_1(y_1)$ (where $h_1(y) := \int_{H_1} g_H(t, y)\,dt$ has $\|h_1'\|_{L^1} \le b_1$ and $g_2(X) := \int_{V_2} g_V(t, X)\,dt$ has $\|g_2'\|_{L^1} \le a_2$), we have $y_3 = \bar\phi_{u_1}(y_1) := y_1 + g_2(u_1 + h_1(y_1)) \bmod 1$. Since $(u_1, y_1)$ has pushforward density $\le 1$, Part 2(a) yields $\mu(\text{Case 4}) \le 2|E| + 4 a_2 b_1 \le 480\,a_1 b_2 + 4\,a_2 b_1$.
Summing Cases 1–4 gives $\mu(\{m_{\mathrm{sh}} \ge 1\}) \le 480(a_1 + a_2)(b_1 + b_2) = 480\,A_V A_H$. Finally, on any 4-step flow $V_1, H_1, V_2, H_2$, no reset can finish during $V_1$ ($\Delta_1$ constant), and each subsequent epoch $H_1, V_2, H_2$ can contain at most one reset completion $\tau_r$ (as the complementary coordinate stays constant for the rest of that epoch), so $m_{\mathrm{sh}}(u, v) \le 3$ identically, giving $\iint m_{\mathrm{sh}}\,d\mu \le 3\,\mu(\{m_{\mathrm{sh}} \ge 1\}) \le 1440\,A_V A_H$ and proving (13.9).

**Part 3.** Fix any single vertical epoch $V_k$ (starting at time $s_k$, cost $a_k$, $F_{V, k}(x) := \int_{V_k}|g_V'(t, x)|\,dt$). Because $\Delta_1$ is frozen during $V_k$, at most one reset $r < m_{\mathrm{sh}}(u, v)$ can have $\sigma_r = A_2 \le A_1$ with $V_k \cap [\tau_r, \sigma_r] \ne \emptyset$ (any reset whose $\sigma_r \in V_k$ must finish at $\tau_{r+1} = A_1 > \sup V_k$). For any $(u, v)$ whose $\Delta_2$ increases by $\ge \frac12 r_r$ on $V_k \cap [\tau_r, \sigma_r]$, we have $\Delta_1(s_k) < 2 r_r$ and $\frac12 r_r \le \int_{\gamma_V(X_{s_k} u, X_{s_k} v)} F_{V, k} \le \int_{X_{s_k, 1} u - 2 r_r}^{X_{s_k, 1} u + 2 r_r} F_{V, k}$, so the 1D Hardy–Littlewood maximal function satisfies $M_{1\mathrm{D}}(F_{V, k})(X_{s_k, 1} u) \ge \frac18$. By area preservation of $X_{s_k}$, $\mu_1 \le \mathrm{Leb}$, and the 1D weak-$(1, 1)$ maximal inequality on $\mathbb T$ ($|\{M_{1\mathrm{D}}(f) \ge \lambda\}| \le \frac{2}{\lambda}\|f\|_{L^1}$), the $\mu$-measure of such pairs is at most $16 a_k$. Summing over all vertical epochs $V_k$ and symmetrically all horizontal epochs $H_j$ proves (13.10). $\square$

---

### 13.4 Numerical Verification of Section 13 [NUMERICAL — 2026-11-27 00:08 EST]

Verified in `scripts/test_sec13_coarea_monotone.c` (`clang -O2 -Wall -Wextra -Werror -lm`, zero warnings, 6/6 `PASS`):
1. **Theorem 13.1 Part 1 (`Test 1` — Coarea short-component bound):** Across $200$ random multiscale level-set configurations ($N \le 20$ intervals, $K = 16$ dyadic shells adversarially concentrated at endpoints), `max(short_sum / (8 * #dS_lambda)) = 0.563232 <= 1.0` (`PASS`).
2. **Theorem 13.1 Part 2 (`Test 2` — $W_H^{\mathrm{comp}}$ and $W_H^{\mathrm{rec}}$ obstructions):** Across $K \in \{8, 12, 16, 20\}$ ($\varepsilon \in [9.54\cdot 10^{-7}, 3.91\cdot 10^{-3}]$), all reset inequalities held with $m_{\mathrm{sh}} \le 1$ everywhere while $\iint |g_H'|\,W_H^{\mathrm{comp}} \in \{0.0938, 0.2188, 0.3438, 0.4688\} = \frac{K - 5}{32}$ ($A \le 10$) and $\iint |g_H'|\,W_H^{\mathrm{rec}} \in \{0.0820, 0.1914, 0.3008, 0.4102\} = \frac{7(K - 5)}{256}$ ($A \le 9.125$) (`PASS`).
3. **Theorem 13.1 Part 3 (`Test 3` — Miter-joint streamline turning vs vanishing rank-2):** Across $p \in \{2, 4, 8, 16, 32, 64\}$ on $C_p = \{0.05 \le H_p \le 0.45\}$ ($4000$-point angular quadrature), $\int_{G_p}\sqrt{\det D^2 H_p}$ decayed $2.72070 \to 0.55319$ (matching $\pi\frac{\sqrt{2p - 1}}{p}$ to 5 digits), while $\frac{1}{(\pi/2)|C_p|}\int_0^{T_q}\int_{C_p}|(w_p\cdot\nabla) n|\,dx\,dt = 1.00000000$ identically across all $p$ with total turning integral rising monotonically $4.65980 \to 5.02605 \approx 1.6\pi$ (`PASS`).
4. **Proposition 13.2 (`Test 4` — Monotone $W^{1, 1}$ bound vs folding sawtooth blowup):** On $16$-step alternating monotone lifted shears at $A \in \{0.5, 1.0, 2.0\}$, $\|D\widehat X_1\|_{L^1} \in \{2.5692, 3.3016, 5.4245\} \le 8 e^A \in \{13.1898, 21.7463, 59.1124\}$; on the folding sawtooth box cat map ($A = 4$, $K \in \{12, 16, 20\}$), $\|DX_1\|_{L^1} \ge \{7.20\cdot 10^2,\, 1.90\cdot 10^4,\, 5.72\cdot 10^5\} \gg 8 e^4 = 436.8$ (`PASS`).
5. **Theorem 13.3 Part 1 (`Test 5` — Exact constant-$1$ 2D cross-coupled rising-sun inequality):** Across single spikes ($a \in [0.0156, 0.25]$, exact ratio `1.000000`), power laws, multiscale dyadic staircases, and $12{,}000$ hill-climbing trials on $64\times 64$ grids, `max(|Omega_++| / (AV * AH)) = 1.000000 <= 1.0` (`PASS`).
6. **Theorem 13.3 Part 2 (`Test 6` — Degree-$1$ fiber upcrossing and 4-step sawtooth-rotation folding `(Q0)` bound):** Verified eq. (13.8) across $12$ folding sawtooth-rotation maps ($m \in \{1, 2, 4\}$, amplitudes $\in \{0.03, 0.08, 0.15, 0.25\}$, adversarial diagonal strip $|E| = 0.04$), giving `max(meas / (2|E| + 4 a2 b1)) = 0.295195 <= 1.0`; on steep smooth step profiles $\mathrm{amp}\cdot\tanh(40\sin(2\pi s))$ across $\mathrm{amp} \in \{0.03, 0.06, 0.12\}$ ($256\times 256$ particles), $\mu_2 \in \{0.00323, 0.01178, 0.05042\}$ scaled quadratically with $\mu_2/(A_V A_H) \in \{0.2246, 0.2045, 0.2188\} \le 60$ and $\mu_4 \in \{0.00519, 0.02454, 0.10608\}$ scaled quadratically with $\mu_4/(A_V A_H) \in \{0.0901, 0.1065, 0.1151\} \le 480$ (`PASS`).

---

## 14. Multi-Epoch Extension of the 2D Rising-Sun Inequality to $m_{\mathrm{sw}} = \infty$ and Exact Coupling to `(S1)` (2026-11-27 00:52 EST)

Continuing directly from Theorem 13.3 toward full $m_{\mathrm{sw}} = \infty$ `(Q0)` and the sharp bound `(S1)` ($\operatorname{cost}(b) \ge c\,L/\log L$), we prove two theorems:
1. **Theorem 14.1 `[PROVED]` (Multi-Epoch 2D Rising-Sun Extension to $m_{\mathrm{sw}} = \infty$: Dyadic Cost-Time Reduction to `(LRS)`, Unconditional Resolution of All Large-Scale & Low-Drift Regimes, and 6-Epoch Fiber-Upcrossing Obstruction vs Bad-Set Bound):**
   - *(Part 1 — Exact $\mu$-free, $\varepsilon$-free dyadic cost-time reduction, eq. 14.1):* Reduces the entire $m_{\mathrm{sw}} = \infty$ `(Q0)` conjecture (with all adversarial pairings $\mu$ and pair-dependent stopping times $\tau_r(u, v)$) to bounding the single-particle, $\mu$-free, $\varepsilon$-free **Lagrangian Cross-Coupled Rising-Sun** set $\Omega_{\mathrm{Lag}}(b|_I)$ by any superlinear function of cost (e.g., $C_0 A_V A_H(1 + \log^+\frac{1}{A_V A_H})$ or $C_0 A^{1 + \delta}$).
   - *(Part 2 — Unconditional $m_{\mathrm{sw}} = \infty$ resolution of all large-scale & low-drift regimes, eqs. 14.2–14.4):* Passing to the mean-zero comoving frame ($\int_{\mathbb T} g_V(t, \cdot) = \int_{\mathbb T} g_H(t, \cdot) = 0$) unconditionally bounds $|\Omega_{\mathrm{Lag}}^{\mathrm{large}}(b)| \le 192\,A_V A_H$ (large-scale regime $D \ge \frac12 A_H$ or $r \ge \frac12 A_V$, log-free!) and $|\Omega_{\mathrm{Lag}}^{\le \mathrm{drift}}(b)| \le 384\,A_V A_H(1 + \log^+\frac{1}{192\,A_V A_H})$ (every trajectory with $V_2(u) \le r$ or $V_1(u) \le D$), yielding $\iint m_{\mathrm{sh}}^{\mathrm{low\text{-}drift}}\,d\mu \le 82 + 83\,A$ across all dyadic cost-time scales for arbitrary $m_{\mathrm{sw}} = \infty$ and isolating **Sub-regime 2D** ($V_{1, I} > D$ and $V_{2, I} > r$ simultaneously) as the sole remaining piece of `(Q0)`.
   - *(Part 3 — 6-epoch $L^1$ upcrossing blowup vs bad-set area bound, eq. 14.5):* Proves that on 6 epochs ($V_1, H_1, V_2, H_2, V_3, H_3$), the $L^1$ negative-derivative upcrossing term $\iint_{\{\partial_y Y_4 < 0\}} |\partial_y Y_4|$ blows up as $> 3.5\cdot 10^{-4}\delta^2 K^2 \to \infty$ on a $K$-tooth folding sawtooth box (killing naive $L^1$ iteration of Theorem 13.3(2a); audited: no $o(L/\log L)$ mixing), while the bad-set area $|\{|\partial_y Y_4 - 1| \ge \frac12\}|$ itself remains $\le 12\,A_V A_H$ uniformly in $K$.
2. **Theorem 14.2 `[PROVED]` (Exact Coupling Theorem: From Hybrid Transverse + Tube-Longitudinal Reset Counts and Streamline Turning $\iint |(b\cdot\nabla) n|\,dx\,dt \le A$ to Sharp `(S1)` and $\operatorname{cost}(b) \ge c\,L/\log L$):**
   - Defines a Borel-measurable, frame-invariant **Hybrid Tube-Confinement Reset Partition** $0 = \tau_0 < \cdots < \tau_{m_{\mathrm{hyb}}} \le 1$ combining: *(1)* exact factor-$2$ transverse escape $|\Delta_\perp^{(\omega)}| \ge 2 r_r$ (`(Q0)` shear-switching trigger), *(2)* spatial streamline turning $\int (|(b\cdot\nabla) n(X_s u)| + |(b\cdot\nabla) n(X_s v)|)\,ds \ge \frac{1}{10}$ (miter-joint trigger of eqs. 12.7 & 13.4, unconditionally $\le 20 A$), *(3)* tube longitudinal derivative $\int \gamma_\omega(s, u, v)\,ds \ge 1$ (catching Trotterized $\pm 45^\circ$ hyperbolic saddles, which defeat naive strip-width resets), and *(4)* macroscopic cap $d \ge \frac18$ ($\le 1$ per pair).
   - Proves **unconditionally** for every smooth divergence-free flow $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ the exact linear between-reset bound $\frac{d_\varepsilon(X_{\tau_{r+1}} u, X_{\tau_{r+1}} v)}{d_\varepsilon(X_{\tau_r} u, X_{\tau_r} v)} < 700(1 + \mathcal R_*(u, v, r))$ (eq. 14.7), reducing full `(S1)` and $\operatorname{cost}(b) \ge c\,L/\log L$ cleanly to the single unit-cost reset-count hypothesis `(H-COUPLE)` (eq. 14.8), which reduces to `(Q0)` on pure $S_V + S_H$ flows, vanishes on all steady shears at any angle, and matches `refs/sweeping-parallel-bands.tex` uniformly in $p \ge 2$.

---

### 14.1 Multi-Epoch Extension of Theorem 13.3 to $m_{\mathrm{sw}} = \infty$: Dyadic Cost-Time Reduction to `(LRS)`, Low-Drift Resolution, and 6-Epoch Upcrossing Analysis [PROVED — 2026-11-27 00:52 EST]

For any pure $S_V + S_H$ flow $b(t, z) = \mathbf 1_{T_V}(t)(0, g_V(t, z_1)) + \mathbf 1_{T_H}(t)(g_H(t, z_2), 0)$ on $[0, 1]\times\mathbb T^2$ ($b \in L^1([0, 1]; C^\infty(\mathbb T^2; \mathbb R^2))$, arbitrary $m_{\mathrm{sw}} = \infty$) and any subinterval $I = [a, b] \subset [0, 1]$ (with partial costs $A_V(I) := \int_a^b \mathbf 1_{T_V}\|g_V'(t)\|_{L^1}\,dt$, $A_H(I) := \int_a^b \mathbf 1_{T_H}\|g_H'(t)\|_{L^1}\,dt$, $A(I) := A_V(I) + A_H(I)$), let $X_{t, a}(z) := X_t(X_a^{-1} z)$ ($t \in [a, b]$) be the flow started at time $a$, define for $z \in \mathbb T^2$ and $r, D \in (0, \frac12]$ the **Lagrangian ball-integrated costs**
$$
\mathcal G_{H, I}(z; r) \ :=\ \int_a^b \mathbf 1_{T_H}(t)\int_{X_{t, a, 2}(z) - r}^{X_{t, a, 2}(z) + r} |g_H'(t, y)|\,dy\,dt,
\qquad
\mathcal G_{V, I}(z; D) \ :=\ \int_a^b \mathbf 1_{T_V}(t)\int_{X_{t, a, 1}(z) - D}^{X_{t, a, 1}(z) + D} |g_V'(t, x)|\,dx\,dt,
$$
and define the $F_\sigma$ (hence Borel) **Lagrangian Cross-Coupled Rising-Sun Set**
$$
\Omega_{\mathrm{Lag}}(b|_I)
\ :=\ \Big\{z \in \mathbb T^2 : \exists\, r, D \in (0, \tfrac12] \text{ with } D \le 2\,\mathcal G_{H, I}(z; r) \text{ and } r \le 2\,\mathcal G_{V, I}(z; D)\Big\}.
$$

**Theorem 14.1 (Dyadic cost-time reduction of $m_{\mathrm{sw}} = \infty$ `(Q0)` to `(LRS)`, unconditional large-scale & low-drift bounds, and 6-epoch upcrossing analysis).**
1. *(Exact $\mu$-free, $\varepsilon$-free dyadic cost-time reduction of full $m_{\mathrm{sw}} = \infty$ `(Q0)`)* *Let $b$ be any pure $S_V + S_H$ flow on $[0, 1]\times\mathbb T^2$ ($m_{\mathrm{sw}} = \infty$, total cost $A \ge 0$), let $\varepsilon \in (0, \frac14)$, and let $\mu$ be any Borel probability measure on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$. Put $N := \lfloor A\rfloor + 1 \le 1 + A$, $\eta := N - A \in (0, 1]$, and define the strictly increasing cost-time reparametrization $s(t) := \int_0^t (\mathbf 1_{T_V}\|g_V'(\tau)\|_{L^1} + \mathbf 1_{T_H}\|g_H'(\tau)\|_{L^1} + \eta)\,d\tau$ from $[0, 1]$ onto $[0, N]$, with dyadic cost-time intervals $I_{k, m, j} := s^{-1}([k - 1 + j 2^{-m},\; k - 1 + (j + 1) 2^{-m}])$ ($k \in \{1, \dots, N\}$, $m \ge 0$, $0 \le j < 2^m$, each satisfying $A(I_{k, m, j}) < 2^{-m}$). Then:*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}(u, v)\,d\mu(u, v)
   \ \le\ \lfloor A\rfloor \;+\; \sum_{k=1}^N \sum_{m=0}^\infty \sum_{j=0}^{2^m - 1} \big|\Omega_{\mathrm{Lag}}(b|_{I_{k, m, j}})\big|.
   \tag{14.1}
   $$
   *In particular, if there exist constants $C_0 > 0$ and a nondecreasing function $\varphi : (0, 1] \to (0, \infty)$ with $\int_0^1 \frac{\varphi(a)}{a}\,da < \infty$ (for instance $\varphi(a) = a^\delta$ for any $\delta > 0$, or $\varphi(a) = a(1 + \log(1/a))$) such that every pure $S_V + S_H$ flow $b$ ($m_{\mathrm{sw}} = \infty$) with $A(b) \le 1$ obeys $|\Omega_{\mathrm{Lag}}(b)| \le C_0\,A(b)\,\varphi(A(b))$, then `(Q0)` holds unconditionally for all $m_{\mathrm{sw}} = \infty$ with $\iint m_{\mathrm{sh}}\,d\mu \le C(1 + A)$.*
2. *(Unconditional $m_{\mathrm{sw}} = \infty$ resolution of all large-scale and low-drift regimes)* *For any pure $S_V + S_H$ flow $b$ on $I = [a, b]$ ($m_{\mathrm{sw}} = \infty$, costs $A_V, A_H$), passing to the mean-zero comoving frame $\tilde g_V(t, x) := g_V(t, x + c_1(t)) - \bar g_V(t)$, $\tilde g_H(t, y) := g_H(t, y + c_2(t)) - \bar g_H(t)$ ($c_1(t) := \int_a^t \mathbf 1_{T_H}\bar g_H$, $c_2(t) := \int_a^t \mathbf 1_{T_V}\bar g_V$) leaves $A_V, A_H, m_{\mathrm{sh}}$, and $\Omega_{\mathrm{Lag}}(b|_I)$ identically unchanged while ensuring that the comoving trajectory drifts $V_{1, I}(z) := \sup_{t \in I} d_{\mathbb T}(\tilde X_{t, a, 1}(z), z_1) \le \frac12 A_H$ and $V_{2, I}(z) := \sup_{t \in I} d_{\mathbb T}(\tilde X_{t, a, 2}(z), z_2) \le \frac12 A_V$ everywhere. Define the large-scale subset $\Omega_{\mathrm{Lag}}^{\mathrm{large}}(b|_I) := \{z \in \Omega_{\mathrm{Lag}}(b|_I) : \exists\text{ witnesses } (r, D) \text{ with } D \ge \frac12 A_H \text{ or } r \ge \frac12 A_V\}$ and the larger low-drift subset $\Omega_{\mathrm{Lag}}^{\le \mathrm{drift}}(b|_I) := \{z \in \Omega_{\mathrm{Lag}}(b|_I) : \exists\text{ witnesses } (r, D) \text{ with } V_{2, I}(z) \le r \text{ or } V_{1, I}(z) \le D\}$ ($\supset \Omega_{\mathrm{Lag}}^{\mathrm{large}}(b|_I)$). Then unconditionally for all $m_{\mathrm{sw}} = \infty$:*
   $$
   \big|\Omega_{\mathrm{Lag}}^{\mathrm{large}}(b|_I)\big| \ \le\ 192\,A_V\,A_H,
   \tag{14.2}
   $$
   $$
   \big|\Omega_{\mathrm{Lag}}^{\le \mathrm{drift}}(b|_I)\big| \ \le\ 384\,A_V\,A_H\left(1 + \log^+\frac{1}{192\,A_V\,A_H}\right).
   \tag{14.3}
   $$
   *Consequently, letting $m_{\mathrm{sh}}^{\mathrm{low\text{-}drift}}(u, v)$ count all completed resets $r < m_{\mathrm{sh}}(u, v)$ whose minimal dyadic cost-time interval $I = I_{k, m, j} = [a, b]$ satisfies $X_a u \in \Omega_{\mathrm{Lag}}^{\le \mathrm{drift}}(b|_I)$ (which includes every reset with $r \ge \frac12 A_V(I)$ or $D \ge \frac12 A_H(I)$),*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}^{\mathrm{low\text{-}drift}}(u, v)\,d\mu(u, v) \ \le\ 82 + 83\,A.
   \tag{14.4}
   $$
3. *(6-epoch fiber-upcrossing $L^1$ blowup obstruction vs uniform bad-set area bound)* *For any 4 intermediate epochs $H_1, V_2, H_2, V_3$ of a 6-step pure $S_V + S_H$ flow (with time-integrated 1D shears $h_1, g_2, h_2, g_3 \in C^\infty(\mathbb T)$ of costs $\|h_1'\|_{L^1} \le b_1$, $\|g_2'\|_{L^1} \le a_2$, $\|h_2'\|_{L^1} \le b_2$, $\|g_3'\|_{L^1} \le a_3$, $A_V := a_2 + a_3$, $A_H := b_1 + b_2$) and composite vertical coordinate $Y_4(x, y) := y + g_2(x + h_1(y)) + g_3(x + h_1(y) + h_2(y + g_2(x + h_1(y))))$:*
   - *(a) Uniform bad-set area bound:* *Even under arbitrary folding,*
     $$
     \big|\{(x, y) \in \mathbb T^2 : |\partial_y Y_4(x, y) - 1| \ge \tfrac12\}\big| \ \le\ 12\,A_V\,A_H.
     \tag{14.5}
     $$
   - *(b) $L^1$ negative-derivative blowup obstruction:* *For every integer $K \ge 20$ and every $\delta \in (0, \frac{K}{10}]$, there exist smooth $K$-tooth folding shears $h_1, g_2, h_2, g_3 \in C^\infty(\mathbb T)$ supported in $[0, \eta]$ ($\eta := \frac{5\delta}{K} \le \frac12$) with costs $\le \delta$ each ($A_V = A_H = 2\delta$) such that*
     $$
     \iint_{\{\partial_y Y_4 < 0\}} \big|\partial_y Y_4(x, y)\big|\,dx\,dy \ >\ 3.5\cdot 10^{-4}\,\delta^2\,K^2 \ \longrightarrow\ \infty \qquad (K \to \infty).
     \tag{14.6}
     $$

*Proof.*
**Part 1.** First verify that $\Omega_{\mathrm{Lag}}(b|_I)$ is Borel: for each $n \ge 2$, the set $\{(z, r, D) \in \mathbb T^2\times[\frac1n, \frac12]^2 : D \le 2\mathcal G_{H, I}(z; r),\; r \le 2\mathcal G_{V, I}(z; D)\}$ is compact by continuity of $(z, r, D) \mapsto (\mathcal G_{H, I}(z; r), \mathcal G_{V, I}(z; D))$, so its projection onto $\mathbb T^2$ is compact, and $\Omega_{\mathrm{Lag}}(b|_I)$ is the countable union over $n \ge 2$ ($F_\sigma$).

Let $t_k := s^{-1}(k)$ ($k = 0, \dots, N$) partition $[0, 1]$ into $N$ blocks $B_k := [t_{k-1}, t_k]$ of cost $A(B_k) < 1$. For any $(u, v)$ and any completed reset $r < m_{\mathrm{sh}}(u, v)$, continuity gives $\tau_r < \tau_{r+1}$ strictly, and the open intervals $\{(\tau_r, \tau_{r+1})\}_{r < m_{\mathrm{sh}}}$ are pairwise disjoint. Hence at most $N - 1 = \lfloor A\rfloor$ resets of $(u, v)$ can contain one of the interior block endpoints $t_1, \dots, t_{N-1}$. Every remaining completed reset $[\tau_r, \tau_{r+1}]$ lies inside a single block $B_k$; since $s(\tau_r) < s(\tau_{r+1})$ in $[k - 1, k]$, there is a largest $m \ge 0$ and a unique $j \in \{0, \dots, 2^m - 1\}$ such that $[s(\tau_r), s(\tau_{r+1})] \subset J_{k, m, j} := [k - 1 + j 2^{-m}, k - 1 + (j + 1) 2^{-m}]$. By maximality of $m$, the midpoint $s_{\mathrm{mid}} := k - 1 + (j + \frac12) 2^{-m}$ lies strictly inside $(s(\tau_r), s(\tau_{r+1}))$, so $t_{\mathrm{mid}}(I_{k, m, j}) := s^{-1}(s_{\mathrm{mid}}) \in (\tau_r, \tau_{r+1})$. By disjointness of $\{(\tau_r, \tau_{r+1})\}_r$, for each fixed $(k, m, j)$ at most one completed reset $r$ of $(u, v)$ can satisfy $[\tau_r, \tau_{r+1}] \subset I_{k, m, j}$ and $t_{\mathrm{mid}}(I_{k, m, j}) \in (\tau_r, \tau_{r+1})$.

Now suppose $[\tau_r, \tau_{r+1}] \subset I = [a, b] := I_{k, m, j}$ is a completed reset ($r_r \in [\varepsilon, \frac14]$ since $2 r_r \le \frac12$). If horizontal-first ($\sigma_r = A_1 \le A_2 = \tau_{r+1}$), set $r := 2 r_r \in (0, \frac12]$ and $D := \max_{t \in [\tau_r, \tau_{r+1}]} \Delta_1(t) \in [r, \frac12]$, attained at $t_* \in [\tau_r, \tau_{r+1}]$. Throughout $[\tau_r, \tau_{r+1}]$, we have $\Delta_2(t) \le 2 r_r = r$ and $\Delta_1(t) \le D$. Since $\Delta_1(\tau_r) \le r_r = \frac12 r \le \frac12 D$ and $\Delta_2(\tau_r) \le \frac12 r$ while $\Delta_2(\tau_{r+1}) = r$, putting $z := X_a u$ yields
$$
\frac12 D \ \le\ D - \Delta_1(\tau_r)
\ \le\ \int_{\tau_r}^{t_*} \mathbf 1_{T_H}(t)\,\big|g_H(t, X_{t, 2} v) - g_H(t, X_{t, 2} u)\big|\,dt
\ \le\ \mathcal G_{H, I}(z; r),
$$
and
$$
\frac12 r \ \le\ \Delta_2(\tau_{r+1}) - \Delta_2(\tau_r)
\ \le\ \int_{\tau_r}^{\tau_{r+1}} \mathbf 1_{T_V}(t)\,\big|g_V(t, X_{t, 1} v) - g_V(t, X_{t, 1} u)\big|\,dt
\ \le\ \mathcal G_{V, I}(z; D).
$$
If vertical-first ($\sigma_r = A_2 < A_1 = \tau_{r+1}$), setting $D := 2 r_r$ and $r := \max_{t \in [\tau_r, \tau_{r+1}]} \Delta_2(t)$ yields the identical pair of inequalities $D \le 2\mathcal G_{H, I}(z; r)$ and $r \le 2\mathcal G_{V, I}(z; D)$. Thus $X_a u \in \Omega_{\mathrm{Lag}}(b|_I)$ in both cases. By $\mu_1 \le \mathrm{Leb}$ and area preservation of $X_a$, the $\mu$-measure of pairs with a reset assigned to $I_{k, m, j}$ is at most $|\Omega_{\mathrm{Lag}}(b|_{I_{k, m, j}})|$. Summing over $(k, m, j)$ proves (14.1). If $|\Omega_{\mathrm{Lag}}(b|_I)| \le C_0 A(I)\varphi(A(I))$ for $A(I) \le 1$, then $\sum_{m=0}^\infty 2^m \cdot C_0 2^{-m}\varphi(2^{-m}) = C_0\sum_{m=0}^\infty \varphi(2^{-m}) \le C_0(\varphi(1) + \frac{1}{\log 2}\int_0^1 \frac{\varphi(a)}{a}\,da) < \infty$, giving $\iint m_{\mathrm{sh}}\,d\mu \le C(1 + A)$.

**Part 2.** In the mean-zero comoving frame $\tilde X_{t, a}(z) = X_{t, a}(z) - (c_1(t), c_2(t)) \bmod \mathbb Z^2$, $\tilde g_H(t, \tilde y) = g_H(t, \tilde y + c_2(t)) - \bar g_H(t)$ has $|\tilde g_H'(t, \tilde y)| = |g_H'(t, \tilde y + c_2(t))|$, so translating the integration variable leaves $\mathcal G_{H, I}(z; r)$ and $\mathcal G_{V, I}(z; D)$ identically invariant; hence $\Omega_{\mathrm{Lag}}(\tilde b|_I) = \Omega_{\mathrm{Lag}}(b|_I)$. By 1D Poincaré on $\mathbb T$, $\|\tilde g_H(t, \cdot)\|_{L^\infty} \le \frac12\|g_H'(t)\|_{L^1}$ and $\|\tilde g_V(t, \cdot)\|_{L^\infty} \le \frac12\|g_V'(t)\|_{L^1}$, so integrating over $t \in I$ gives $V_{1, I}(z) \le \frac12 A_H$ and $V_{2, I}(z) \le \frac12 A_V$ everywhere. Drop tildes and write $f_V(x) := \int_I \mathbf 1_{T_V}|g_V'(t, x)|\,dt$ (mass $A_V$) and $f_H(y) := \int_I \mathbf 1_{T_H}|g_H'(t, y)|\,dt$ (mass $A_H$).

- *Proof of (14.2):* Consider $z \in \Omega_{\mathrm{Lag}}(b|_I)$ with $D \ge \frac12 A_H$. Note $D \le 2\mathcal G_{H, I}(z; r) \le 2 A_H$ always, and $d_{\mathbb T}(X_{s, a, 1}(z), X_{t, a, 1}(z)) \le 2 V_{1, I}(z) \le A_H$ for all $s, t \in I$. Hence for every $s, t \in I$, $[X_{s, a, 1}(z) - D, X_{s, a, 1}(z) + D] \subset [X_{t, a, 1}(z) - \rho_H, X_{t, a, 1}(z) + \rho_H]$ with $\rho_H := \min(\frac12, 3 A_H)$, so $r \le 2\mathcal G_{V, I}(z; D) \le \widetilde R(X_{t, a, 1}(z))$ where $\widetilde R(w_1) := 2\int_{w_1 - \rho_H}^{w_1 + \rho_H} f_V(x)\,dx$ satisfies $\int_{\mathbb T} \widetilde R(w_1)\,dw_1 = 4\rho_H A_V \le 12\,A_H A_V$. Put $\rho(w_1) := \min(\frac12, \widetilde R(w_1))$. Then $\mathcal G_{H, I}(z; r) \ge \frac12 D \ge \frac14 A_H$ implies $\int_I \mathbf 1_{T_H}(t)\int_{X_{t, a, 2}(z) - \rho(X_{t, a, 1}(z))}^{X_{t, a, 2}(z) + \rho(X_{t, a, 1}(z))} |g_H'(t, y)|\,dy\,dt \ge \frac14 A_H$. Integrating over $z \in \mathbb T^2$, changing variables $w = (w_1, w_2) := X_{t, a}(z)$ (area-preserving at every $t \in I$), and integrating in $w_2 \in \mathbb T$ first yields
  $$
  \iint_{\mathbb T^2} \left(\int_I \mathbf 1_{T_H}(t)\int_{X_{t, a, 2}(z) - \rho(X_{t, a, 1}(z))}^{X_{t, a, 2}(z) + \rho(X_{t, a, 1}(z))} |g_H'(t, y)|\,dy\,dt\right) dz
  \ =\ \int_I \mathbf 1_{T_H}(t)\|g_H'(t)\|_{L^1}\,dt \int_{\mathbb T} 2\rho(w_1)\,dw_1
  \ \le\ 24\,A_H^2\,A_V.
  $$
  By Markov at threshold $\frac14 A_H$, $|\{z \in \Omega_{\mathrm{Lag}}(b|_I) : D \ge \frac12 A_H\}| \le 96\,A_V A_H$; adding the symmetric $r \ge \frac12 A_V$ bound gives (14.2).

- *Proof of (14.3) and (14.4):* Consider $z = (z_1, z_2) \in \Omega_{\mathrm{Lag}}(b|_I)$ with $V_{2, I}(z) \le r$. For every $s \in I$, $d_{\mathbb T}(X_{s, a, 2}(z), z_2) \le r$, so $[X_{s, a, 2}(z) - r, X_{s, a, 2}(z) + r] \subset [z_2 - \min(\frac12, 2 r), z_2 + \min(\frac12, 2 r)]$, yielding
  $$
  \mathcal G_{H, I}(z; r) \ \le\ \int_{z_2 - \min(\frac12, 2 r)}^{z_2 + \min(\frac12, 2 r)} f_H(y)\,dy \ =:\ F_H(z_2, r) \ \le\ 4 r\,M_{1\mathrm{D}}(f_H)(z_2)
  $$
  (using $M_{1\mathrm{D}}(f_H)(z_2) \ge \int_{\mathbb T} f_H = A_H$ when $2 r > \frac12$). Setting $H_0(t, z_2) := \int_a^t \mathbf 1_{T_H}(s)\,g_H(s, z_2)\,ds$ (independent of $z_1$), the shorter arc from $z_2$ to $X_{s, a, 2}(z)$ lies in $[z_2 - r, z_2 + r]$ for all $s \in I$, so
  $$
  d_{\mathbb T}\big(X_{t, a, 1}(z),\; z_1 + H_0(t, z_2)\big)
  \ \le\ \int_a^t \mathbf 1_{T_H}(s)\,\big|g_H(s, X_{s, a, 2}(z)) - g_H(s, z_2)\big|\,ds
  \ \le\ F_H(z_2, r).
  $$
  Since $D \le 2\mathcal G_{H, I}(z; r) \le 2 F_H(z_2, r)$, putting $D_* := \min(\frac12, 3 F_H(z_2, r))$ gives $[X_{t, a, 1}(z) - D, X_{t, a, 1}(z) + D] \subset [z_1 + H_0(t, z_2) - D_*, z_1 + H_0(t, z_2) + D_*]$ for every $t \in I$. Defining $\widetilde f_{V, z_2}(x) := \int_I \mathbf 1_{T_V}(t)\,|g_V'(t, x + H_0(t, z_2))|\,dt$ (which satisfies $\int_{\mathbb T} \widetilde f_{V, z_2} = A_V$ identically for every $z_2 \in \mathbb T$), we obtain
  $$
  \frac12 r \ \le\ \mathcal G_{V, I}(z; D) \ \le\ \int_{z_1 - D_*}^{z_1 + D_*} \widetilde f_{V, z_2}(x)\,dx
  \ \le\ 2 D_*\,M_{1\mathrm{D}}(\widetilde f_{V, z_2})(z_1)
  \ \le\ 24 r\,M_{1\mathrm{D}}(f_H)(z_2)\,M_{1\mathrm{D}}(\widetilde f_{V, z_2})(z_1),
  $$
  whence $M_{1\mathrm{D}}(\widetilde f_{V, z_2})(z_1) \ge \frac{1}{48 M_{1\mathrm{D}}(f_H)(z_2)}$ (noting $M_{1\mathrm{D}}(f_H)(z_2) > 0$ as $D > 0$). For each fixed $z_2 \in \mathbb T$, the 1D weak-$(1, 1)$ maximal inequality on $\mathbb T$ (constant $2$) bounds the $z_1$-measure by $\min(1, 96 A_V M_{1\mathrm{D}}(f_H)(z_2))$. Integrating over $z_2 \in \mathbb T$ using $|\{96 A_V M_{1\mathrm{D}}(f_H) > s\}| \le \min(1, \frac{S}{s})$ with $S := 192 A_V A_H$ gives $\int_0^1 \min(1, S/s)\,ds \le S(1 + \log^+(1/S))$. Adding the symmetric $V_{1, I}(z) \le D$ bound proves (14.3). Finally, for each dyadic interval $I_{k, m, j}$ in (14.1), $A(I_{k, m, j}) < 2^{-m}$ gives $S_{m, j} := 192 A_V(I_{k, m, j}) A_H(I_{k, m, j}) < 48\cdot 4^{-m}$. Bounding $\min(1, S_{m, j}(1 + \log^+(1/S_{m, j})))$ by $1$ for $m \in \{0, 1, 2\}$ (total $\sum_{m=0}^2 2^m = 7$) and by $48\cdot 4^{-m}(1 - \log 48 + m\log 4) < 48\cdot 4^{-m}\cdot 1.4(m - 2)$ for $m \ge 3$ (since $\log 48 > 3.8$ and $\log 4 < 1.4$) yields per block $2\big(7 + 48\cdot 1.4\sum_{m=3}^\infty (m - 2) 2^{-m}\big) = 2(7 + 33.6) = 81.2 < 82$. Summing over $N \le 1 + A$ blocks and adding $\lfloor A\rfloor \le A$ boundary resets proves (14.4).

**Part 3.**
*(a)* Differentiating $Y_4(x, y)$ gives $\partial_y Y_4 = 1 + g_2'(X_1) h_1'(y) + g_3'(X_3) h_1'(y) + g_3'(X_3) h_2'(Y_2)(1 + g_2'(X_1) h_1'(y))$, where $X_1 = x + h_1(y)$, $Y_2 = y + g_2(X_1)$, $X_3 = X_1 + h_2(Y_2)$. If $|\partial_y Y_4 - 1| \ge \frac12$, then at least one of three events occurs: *(i)* $|g_2'(X_1) h_1'(y)| \ge \frac16$ (area $\le 6 a_2 b_1$ by area preservation of $(x, y) \mapsto (X_1, y)$); *(ii)* $|g_2'(X_1) h_1'(y)| < \frac16$ and $|g_3'(X_3) h_2'(Y_2)| \ge \frac17$ (area $\le 7 a_3 b_2$ by area preservation of $(x, y) \mapsto (X_3, Y_2)$); *(iii)* $|g_3'(X_3) h_1'(y)| \ge \frac16$. For *(iii)*, at fixed $y \in \mathbb T$ set $E_y := \{w \in \mathbb T : |g_3'(w)| \ge \frac{1}{6|h_1'(y)|}\}$ ($|E_y| \le 6 a_3 |h_1'(y)|$). Changing variables $X_1 = x + h_1(y)$ (area-preserving) turns $X_3 = X_1 + h_2(y + g_2(X_1)) \bmod 1$ into Theorem 13.3(2a) with $(x, y)$ swapped, giving $|\text{Event (iii)}| \le 2\int_{\mathbb T}|E_y|\,dy + 4 b_2 a_2 \le 12 a_3 b_1 + 4 a_2 b_2$. Summing gives $\le 6 a_2 b_1 + 7 a_3 b_2 + 12 a_3 b_1 + 4 a_2 b_2 \le 12(a_2 + a_3)(b_1 + b_2) = 12 A_V A_H$, proving (14.5).

*(b)* Fix $K \ge 20$, $\delta \in (0, \frac{K}{10}]$, $\eta := \frac{5\delta}{K} \le \frac12$, and tooth period $p := \frac{\eta}{K}$. Choose $f_0 \in C^\infty(\mathbb T; [0, \frac{\eta}{10}])$ supported in $[0, \eta]$ such that on each of the $K$ subintervals $[m p, (m + 1) p]$ ($m = 0, \dots, K - 1$), $f_0$ rises with constant slope $s := \frac{\eta/10}{0.95 p} = \frac{K}{9.5} > \frac{K}{10}$ on a subinterval of length $0.95 p$ (excluding tiny $C^\infty$ corner roundings of total measure $< 0.005 p$ per tooth) and drops smoothly back to $0$ on the remaining return ramp of length $0.05 p$; thus $\int_{\mathbb T}|f_0'| = 2 K\cdot\frac{\eta}{10} = \frac{K\eta}{5} = \delta$, and the non-linear set $R \subset [0, \eta]$ where $f_0' \ne s$ has measure $|R| < 0.055\eta$. Set $h_1 = g_2 = h_2 := f_0$ and $g_3 := -f_0$ ($A_V = A_H = 2\delta$). Every $(x, y) \in Q_0 := [\frac{\eta}{4}, \frac{3\eta}{4}]^2$ (area $0.25\eta^2$) satisfies $X_1 \in [0.25\eta, 0.85\eta]$, $Y_2 \in [0.25\eta, 0.85\eta]$, and $X_3 \in [0.25\eta, 0.95\eta] \subset [0, \eta]$. By area preservation of $(x, y) \mapsto (x, y)$, $(X_1, y)$, $(X_1, Y_2)$, and $(X_3, Y_2)$, the subsets of $Q_0$ where $y \in R$, $X_1 \in R$, $Y_2 \in R$, or $X_3 \in R$ have areas at most $0.055\eta\cdot 0.5\eta$, $0.055\eta\cdot 0.5\eta$, $0.055\eta\cdot 0.6\eta$, and $0.055\eta\cdot 0.6\eta$ respectively (total $\le 0.121\eta^2$). On the surviving set $S_K \subset Q_0$ of area $\ge (0.25 - 0.121)\eta^2 > 0.12\eta^2 = \frac{3\delta^2}{K^2}$, we have $h_1' = g_2' = h_2' = s$ and $g_3' = -s$, so $\partial_y Y_4 = 1 + s^2 - s^2 - s^2(1 + s^2) = 1 - s^2 - s^4 < -s^4 = -(\frac{K}{9.5})^4 < -1.2\cdot 10^{-4} K^4$. Integrating over $S_K$ gives $\iint_{\{\partial_y Y_4 < 0\}} |\partial_y Y_4| > 3.6\cdot 10^{-4}\delta^2 K^2 > 3.5\cdot 10^{-4}\delta^2 K^2$, proving (14.6). $\square$

*Audit of Obstruction 14.1(3b) for $o(L/\log L)$ mixing:* The 6-step folding sawtooth box of (14.6) is supported on a subset of area $\le \eta = \frac{5\delta}{K} \to 0$ with $m_{\mathrm{sh}} \le 5$ everywhere, so it does not mix at cost $o(L/\log L)$.

---

### 14.2 Exact Coupling Theorem: From Hybrid Transverse + Tube-Longitudinal Resets and Streamline Turning to Sharp `(S1)` [PROVED — 2026-11-27 00:52 EST]

We now state and prove the complete coupling reduction from `(Q0)`-type resets plus the spatial streamline-turning integral $\int_0^1\int_{\{b \ne 0\}} |(b\cdot\nabla) n|\,dx\,dt \le A$ (eqs. 12.7 and 13.4) to full `(S1)` and the sharp bound $\operatorname{cost}(b) \ge c\,L/\log L$ for all smooth divergence-free flows.

Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be divergence-free with $\operatorname{cost}(b) = A$, $\varepsilon \in (0, \frac{1}{16})$ ($K_\varepsilon := \lceil\log_2(1/\varepsilon)\rceil \ge 5$), and fix a countable dense subset $\mathcal D_{S^1} \subset S^1$. Define the **Hybrid Tube-Confinement Reset Partition** $0 = \tau_0(u, v) < \tau_1(u, v) < \cdots < \tau_{m_{\mathrm{hyb}}(u, v)}(u, v) \le 1$ (putting $\tau_{m_{\mathrm{hyb}} + 1} := 1$) inductively as follows:
Given $\tau_r < 1$ with $r_r := d_\varepsilon(X_{\tau_r} u, X_{\tau_r} v)$:
- If $r_r \ge \frac{1}{16}$, stop with $m_{\mathrm{hyb}}(u, v) := r$ and $\tau_{r+1} := 1$.
- If $r_r < \frac{1}{16}$, let $\Delta(t) := \widehat X_t v - \widehat X_t u \in \mathbb R^2$ be the continuous lifted displacement on $[\tau_r, 1]$ initialized with $|\Delta(\tau_r)| = d(X_{\tau_r} u, X_{\tau_r} v) \le r_r$. For each unit vector $\omega \in S^1$, write $\Delta_\parallel^{(\omega)}(t) := \Delta(t)\cdot\omega$, $\Delta_\perp^{(\omega)}(t) := \Delta(t)\cdot\omega^\perp$, let
  $$
  T_t^{(\omega)}(u, v) \ :=\ \Big\{X_t u + \tilde\xi\,\omega + \sigma\,\omega^\perp : \tilde\xi \in \big[\min(0, \Delta_\parallel^{(\omega)}(t)) - \tfrac14 r_r,\; \max(0, \Delta_\parallel^{(\omega)}(t)) + \tfrac14 r_r\big],\; \sigma \in [-\tfrac14 r_r, \tfrac14 r_r]\Big\}
  $$
  (area $|T_t^{(\omega)}(u, v)| = \frac12 r_r(|\Delta_\parallel^{(\omega)}(t)| + \frac12 r_r)$), and set
  $$
  \gamma_\omega(t, u, v) \ :=\ \frac{1}{|T_t^{(\omega)}(u, v)|}\iint_{T_t^{(\omega)}(u, v)} \big|\partial_\omega(b\cdot\omega)(t, \zeta)\big|\,d\zeta.
  $$
  Define the **direction-$\omega$ validity time** $\tau_\omega^{(r)}(u, v) \in [\tau_r, 1]$ as the first time $t \in [\tau_r, 1]$ ($\inf\emptyset := 1$) at which any of the four triggers occurs:
  1. *(Transverse escape — `(Q0)` shear-switching trigger):* $|\Delta_\perp^{(\omega)}(t)| \ge 2 r_r$;
  2. *(Spatial streamline turning — miter-joint trigger of eqs. 12.7 & 13.4):*
     $$
     \int_{\tau_r}^t \Big(\mathbf 1_{\{b \ne 0\}}|(b\cdot\nabla) n|(s, X_s u) + \mathbf 1_{\{b \ne 0\}}|(b\cdot\nabla) n|(s, X_s v)\Big)\,ds \ \ge\ \frac{1}{10};
     $$
  3. *(Tube longitudinal derivative — rank-2 / oblique-misalignment / Trotter-saddle trigger):*
     $$
     \int_{\tau_r}^t \gamma_\omega(s, u, v)\,ds \ \ge\ 1;
     $$
  4. *(Macroscopic cap):* $d(X_t u, X_t v) \ge \frac18$.

  Set $\tau_{r+1}(u, v) := \sup_{\omega \in \mathcal D_{S^1}} \tau_\omega^{(r)}(u, v)$. If $\tau_{r+1} = 1$, stop with $m_{\mathrm{hyb}}(u, v) := r$; otherwise continue from $\tau_{r+1}$.

Classify each completed reset $r < m_{\mathrm{hyb}}(u, v)$ ($\tau_{r+1} < 1$) into three disjoint counts:
- **$m_{\mathrm{turn}}(u, v)$:** Trigger 2 holds with equality at $\tau_{r+1}$;
- **$m_{\mathrm{cap}}(u, v)$:** not counted in $m_{\mathrm{turn}}$, and Trigger 4 holds ($d(X_{\tau_{r+1}} u, X_{\tau_{r+1}} v) = \frac18$);
- **$m_{\mathrm{trans+tube}}(u, v)$:** all remaining completed resets (where $\int_{\tau_r}^{\tau_{r+1}}(\mathbf 1_{\{b\ne 0\}}|(b\cdot\nabla) n|(X_s u) + \mathbf 1_{\{b\ne 0\}}|(b\cdot\nabla) n|(X_s v))\,ds < \frac{1}{10}$ and $\max_{[\tau_r, \tau_{r+1}]} d < \frac18$, so for **every** $\omega \in S^1$, either $\max_{[\tau_r, \tau_{r+1}]} |\Delta_\perp^{(\omega)}| \ge 2 r_r$ or $\int_{\tau_r}^{\tau_{r+1}} \gamma_\omega \ge 1$).

**Theorem 14.2 (Exact coupling from hybrid transverse/tube resets + streamline turning to sharp `(S1)` and $L/\log L$).**
1. *(Unconditional well-posedness, linear between-reset Gronwall bound, and streamline-turning budget)* *For **every** smooth divergence-free flow $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ of cost $A$, every $\varepsilon \in (0, \frac{1}{16})$, and every Borel probability measure $\mu$ on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$:*
   - *(a)* *$\omega \mapsto \tau_\omega^{(r)}(u, v)$ is lower semicontinuous on $S^1$, so $\tau_{r+1}(u, v) = \sup_{\omega \in \mathcal D_{S^1}} \tau_\omega^{(r)}(u, v) = \sup_{\omega \in S^1} \tau_\omega^{(r)}(u, v)$ is Borel-measurable, every completed reset $r < m_{\mathrm{hyb}}(u, v)$ obeys $\tau_{r+1} - \tau_r \ge \frac{1}{20\|D_x b\|_{L^\infty}} > 0$ (uniform finite termination $m_{\mathrm{hyb}} \le \lfloor 20\|D_x b\|_{L^\infty}\rfloor$), and $m_{\mathrm{hyb}} = m_{\mathrm{turn}} + m_{\mathrm{cap}} + m_{\mathrm{trans+tube}}$.*
   - *(b)* *Unconditionally, $\iint (m_{\mathrm{turn}} + m_{\mathrm{cap}})\,d\mu \le 1 + 20\,A$.*
   - *(c)* *Every segment $0 \le r \le m_{\mathrm{hyb}}(u, v)$ obeys the unconditional linear Riesz-maximal bound*
     $$
     \frac{d_\varepsilon(X_{\tau_{r+1}} u, X_{\tau_{r+1}} v)}{d_\varepsilon(X_{\tau_r} u, X_{\tau_r} v)}
     \ <\ 700\,\big(1 + \mathcal R_*(u, v, r)\big),
     \tag{14.7}
     $$
     *where $\mathcal R_*(u, v, r) := \max_{4 \le k \le K_\varepsilon} \int_{\tau_r}^{\tau_{r+1}} (R_{2^{-k}}(t, X_t u) + R_{2^{-k}}(t, X_t v))\,dt$ is the exact dyadic Riesz maximal quantity of Theorem 11.1 Part 1.*
   - *(d) Exact streamline-frame decomposition & behavior on benchmark flows:* *At every $(t, \zeta)$ with $b(t, \zeta) \ne 0$, writing $\alpha(\zeta) := \angle(e(t, \zeta), \omega)$,*
     $$
     \partial_\omega(b\cdot\omega) \ =\ \cos(2\alpha)\,(e\cdot\nabla v) \;+\; \frac12\sin(2\alpha)\,\big(n\cdot\nabla v + \kappa_e v\big).
     $$
     *Hence: (i) on every steady shear $b(x) = g(x\cdot n_0)\,e_0$ at any angle, Triggers 1–3 vanish identically at $\omega = e_0$, giving $m_{\mathrm{hyb}} \le 1$; (ii) on every pure $S_V + S_H$ flow ($m_{\mathrm{sw}} = \infty$), Triggers 2 and 3 vanish identically at $\omega \in \{e_1, e_2\}$, so $m_{\mathrm{turn}} \equiv 0$ and $\tau_{r+1} \ge \min(\tau_{\mathrm{cap}}^{(r)}, \max(\inf\{t \ge \tau_r : \Delta_1 \ge 2 r_r\},\; \inf\{t \ge \tau_r : \Delta_2 \ge 2 r_r\}))$ (a Euclidean-norm counterpart of `(Q0)`'s factor-$2$ 2D-doubling count; see Theorem 15.2 for the repaired ramp-gated formulation); (iii) on a Trotterized $\pm 45^\circ$ hyperbolic saddle aligned with $e_1$, Trigger 3 catches exponential stretching that defeats pure strip-width resets; and (iv) on `refs/sweeping-parallel-bands.tex` ($B = J = n$, arbitrary $p \ge 2$), Triggers 1–3 vanish identically on every shear $S_t, T_{R_I}(\Delta)$ ($\omega = e_2$), while Trigger 2 catches every quarter-turn $Q_I$ and half-turn $E_I$ miter joint uniformly in $p \ge 2$ by Theorem 13.1 Part 3.*
2. *(Exact conditional coupling to sharp `(S1)` and $\operatorname{cost}(b) \ge c\,L/\log L$)* *Suppose there exists an absolute constant $C_{\mathrm{hyb}} \ge 1$ such that for every unit-cost smooth divergence-free flow $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ ($\operatorname{cost}(b) \le 1$), every $\varepsilon \in (0, \frac{1}{16})$, and every Borel probability measure $\mu$ on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$,*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+tube}}(u, v)\,d\mu(u, v) \ \le\ C_{\mathrm{hyb}}.
   \tag{H-COUPLE}
   $$
   *Then **full `(S1)` holds for all smooth divergence-free flows of arbitrary cost $A \ge 0$**:*
   $$
   E_\varepsilon(\mu, X_1) \ \le\ 13\,(22 + C_{\mathrm{hyb}})\,(1 + A)\,(1 + \log L),
   \tag{14.8}
   $$
   *and every smooth divergence-free flow making $X_1(A_1)$ $\frac14$-mixed at scale $\varepsilon \in (0, 10^{-4})$ satisfies the sharp lower bound*
   $$
   \operatorname{cost}(b) \ \ge\ \frac{L}{6.7\cdot 10^7\,(22 + C_{\mathrm{hyb}})\,(1 + \log L)}.
   \tag{14.9}
   $$

*Proof.*
**Part 1(a).** Put $M_b := \|D_x b\|_{L^\infty([0, 1]\times\mathbb T^2; |\cdot|_F)} < \infty$ (if $M_b = 0$, $m_{\mathrm{hyb}} = 0$). Fix $(u, v)$ and $\tau_r < 1$ with $r_r < \frac{1}{16}$. Because $b \in C^\infty$, $(\omega, s) \mapsto \gamma_\omega(s, u, v)$ is jointly continuous on $S^1\times[\tau_r, 1]$ (as $|T_s^{(\omega)}| \ge \frac14 r_r^2 > 0$). If $\tau_{\omega_0}^{(r)} > T$ for some $T \in [\tau_r, 1)$, then on the compact interval $[\tau_r, T]$ all four continuous trigger functions at $\omega_0$ remain strictly below their thresholds $2 r_r$, $\frac{1}{10}$, $1$, $\frac18$; by uniform continuity in $\omega$, the same holds in a neighborhood of $\omega_0$, so $\tau_\omega^{(r)} > T$ near $\omega_0$. Thus $\omega \mapsto \tau_\omega^{(r)}$ is lower semicontinuous on $S^1$, whence $\sup_{\omega \in \mathcal D_{S^1}} \tau_\omega^{(r)} = \sup_{\omega \in S^1} \tau_\omega^{(r)}$ is a countable supremum of Borel functions (hence Borel-measurable). Picking $\omega_0 \in S^1$ parallel to $\Delta(\tau_r)$ gives $\Delta_\perp^{(\omega_0)}(\tau_r) = 0$, while $|\dot\Delta| \le M_b|\Delta|$ (so $|\Delta(t)| \le r_r e^{M_b(t - \tau_r)} < \min(2 r_r, \frac18)$ for $t - \tau_r < \frac{\log 2}{M_b}$), $|(b\cdot\nabla) n| \le M_b$ (Trigger 2 requires $\ge \frac{1}{20 M_b}$), and $\gamma_{\omega_0} \le M_b$ (Trigger 3 requires $\ge \frac{1}{M_b}$). Hence every completed reset $r < m_{\mathrm{hyb}}$ ($\tau_{r+1} < 1$) obeys $\tau_{r+1} - \tau_r \ge \frac{1}{20 M_b} > 0$, giving uniform finite termination $m_{\mathrm{hyb}} \le \lfloor 20 M_b\rfloor$.

**Part 1(b).** By Theorem 12.1 Part 2 (eq. 12.7), $\mu_1, \mu_2 \le \mathrm{Leb}$, and area preservation of $X_t$, $\iint m_{\mathrm{turn}}\,d\mu \le 10\iint\int_0^1 (\mathbf 1_{\{b\ne 0\}}|(b\cdot\nabla) n|(s, X_s u) + \mathbf 1_{\{b\ne 0\}}|(b\cdot\nabla) n|(s, X_s v))\,ds\,d\mu \le 20\,A$. Because Trigger 4 is independent of $\omega$, any cap reset reaches $d(X_{\tau_{r+1}} u, X_{\tau_{r+1}} v) = \frac18$, forcing $r_{r+1} = \frac18 \ge \frac{1}{16}$ and immediately terminating the recursion; thus $m_{\mathrm{cap}}(u, v) \le 1$ identically.

**Part 1(c).** If $r_r \ge \frac{1}{16}$ (final segment $\tau_{r+1} = 1$), then $\frac{d_\varepsilon(X_1 u, X_1 v)}{r_r} \le \frac{1/\sqrt{2}}{1/16} = 8\sqrt{2} < 700(1 + \mathcal R_*)$. Now assume $r_r < \frac{1}{16} = 2^{-4}$, and pick the unique $k \in \{5, \dots, K_\varepsilon\}$ with $2^{-k} \le r_r < 2^{-k+1}$ (so $k - 1 \in \{4, \dots, K_\varepsilon\}$ lies in the exact scale range of $\mathcal R_*$). Choose a maximizing sequence $\omega_n \in \mathcal D_{S^1}$ with $\tau_{\omega_n}^{(r)} \uparrow \tau_{r+1}$ and pass to a convergent subsequence $\omega_{n_j} \to \omega_* \in S^1$. By continuity in $\omega$, for every $t \in [\tau_r, \tau_{r+1}]$ we have $|\Delta_\perp^{(\omega_*)}(t)| \le 2 r_r$, $d(X_t u, X_t v) \le \frac18$ (so $T_t^{(\omega_*)}(u, v)$ has length $\le \frac18 + \frac{1}{32} < \frac12$ and width $\frac12 r_r < \frac{1}{32}$, embedding injectively into $\mathbb T^2$), and $\int_{\tau_r}^{\tau_{r+1}} \gamma_{\omega_*}(s, u, v)\,ds \le 1$.

Write $\omega := \omega_*$, $L(t) := |\Delta_\parallel^{(\omega)}(t)|$, and for a.e. $t \in (\tau_r, \tau_{r+1})$ (reversing $\omega \mapsto -\omega$ if $\Delta_\parallel^{(\omega)}(t) < 0$, which leaves $T_t^{(\omega)}$, $\gamma_\omega$, and $\partial_\omega(b\cdot\omega)$ unchanged) put $q_u(\eta, \sigma) := X_t u + \eta\,\omega + \sigma\,\omega^\perp$ and $q_v(\eta, \sigma) := q_u(\eta, \sigma) + L(t)\,\omega$ for $(\eta, \sigma) \in [-\frac14 r_r, \frac14 r_r]^2$. Then $q_v(\eta, \sigma) - \widehat X_t v = \eta\,\omega + (\sigma - \Delta_\perp^{(\omega)}(t))\,\omega^\perp$ has norm $\le \sqrt{(\frac14)^2 + (\frac94)^2}\,r_r = \frac{\sqrt{82}}{4} r_r < 2.27 r_r < 4.54\cdot 2^{-k} < \rho_* := 4\cdot 2^{-(k-1)} = 8\cdot 2^{-k}$, and $|q_u(\eta, \sigma) - X_t u| \le \frac{\sqrt{2}}{4} r_r < \rho_*$. Averaging
$$
\big(b(t, X_t v) - b(t, X_t u)\big)\cdot\omega
\ =\ \big(b(t, X_t v) - b(t, q_v)\big)\cdot\omega + \big(b(t, q_u) - b(t, X_t u)\big)\cdot\omega + \int_0^{L(t)} \partial_\omega(b\cdot\omega)(t,\, q_u + \xi\,\omega)\,d\xi
$$
over $(\eta, \sigma) \in [-\frac14 r_r, \frac14 r_r]^2$ (area $\frac14 r_r^2$) yields:
- For the first term (radial integration inside $B_{\rho_*}(X_t v)$ with Jacobian $1$, exactly as in Proposition 13.2):
  $$
  \frac{4}{r_r^2}\iint_{[-\frac14 r_r, \frac14 r_r]^2} |b(t, X_t v) - b(t, q_v)|\,d\eta\,d\sigma
  \ \le\ \frac{4}{r_r^2}\cdot\frac{\rho_*^2}{2}\int_{B_{\rho_*}(X_t v)} \frac{|D_x b(t, \zeta)|_F}{d(X_t v, \zeta)}\,d\zeta
  \ =\ \frac{128\cdot 2^{-2k}}{r_r^2}\cdot 2^{-(k-1)}\,R_{2^{-(k-1)}}(t, X_t v)
  \ \le\ 256\,r_r\,R_{2^{-(k-1)}}(t, X_t v),
  $$
  and identically $\le 256\,r_r\,R_{2^{-(k-1)}}(t, X_t u)$ for the second term.
- For the third term, substituting $\tilde\xi := \eta + \xi \in [-\frac14 r_r, L(t) + \frac14 r_r]$ integrates $\eta$ over $[-\frac14 r_r, \frac14 r_r]$ (factor $\frac12 r_r$), giving
  $$
  \frac{4}{r_r^2}\cdot\frac12 r_r\iint_{T_t^{(\omega)}(u, v)} |\partial_\omega(b\cdot\omega)(t, \zeta)|\,d\zeta
  \ =\ \Big(L(t) + \frac12 r_r\Big)\,\gamma_\omega(t, u, v).
  $$
Setting $y(t) := \frac{L(t) + \frac12 r_r}{r_r}$ ($y(\tau_r) \le \frac32$), we have $|y'(t)| \le 256(R_{2^{-(k-1)}}(t, X_t u) + R_{2^{-(k-1)}}(t, X_t v)) + \gamma_\omega(t, u, v)\,y(t)$ a.e. on $(\tau_r, \tau_{r+1})$. Gronwall's inequality with $\int_{\tau_r}^{\tau_{r+1}} \gamma_\omega \le 1$ gives $y(\tau_{r+1}) \le e(\frac32 + 256\,\mathcal R_*(u, v, r))$, whence $|\Delta(\tau_{r+1})| \le L(\tau_{r+1}) + |\Delta_\perp^{(\omega)}(\tau_{r+1})| \le r_r\,y(\tau_{r+1}) + 2 r_r < 700\,r_r(1 + \mathcal R_*(u, v, r))$, proving (14.7).

**Part 1(d).** Writing $\omega = (\cos\alpha)\,e + (\sin\alpha)\,n$ in the streamline frame of Theorem 12.1 Part 2 (where $D_x b = \begin{pmatrix} e\cdot\nabla v & n\cdot\nabla v \\ \kappa_e v & -e\cdot\nabla v \end{pmatrix}$) directly gives $\partial_\omega(b\cdot\omega) = \omega^T (D_x b)\omega = (\cos^2\alpha - \sin^2\alpha)(e\cdot\nabla v) + \sin\alpha\cos\alpha(n\cdot\nabla v + \kappa_e v) = \cos(2\alpha)(e\cdot\nabla v) + \frac12\sin(2\alpha)(n\cdot\nabla v + \kappa_e v)$. Properties (i)–(iv) follow immediately by checking $\omega = e_0$, $\omega \in \{e_1, e_2\}$, $\omega = e_1$ on the $\pm 45^\circ$ saddle, and Theorem 13.1 Part 3 on `refs/sweeping-parallel-bands.tex`.

**Part 2.** Assume `(H-COUPLE)` holds for all unit-cost flows ($A \le 1$). By Part 1(b), $M_{\mathrm{pair}} = \iint(1 + m_{\mathrm{hyb}})\,d\mu \le 2 + 20 A + C_{\mathrm{hyb}} \le 22 + C_{\mathrm{hyb}}$. By Part 1(c) (eq. 14.7) and Theorem 11.1 Part 1 (eq. 11.3 with $C_0 = 22 + C_{\mathrm{hyb}}$, $C_1 = 700$, $p = 1$, $q = 0$, noting $x \mapsto x(1 + \log(1 + c/x))$ is increasing), every unit-cost flow satisfies
$$
E_\varepsilon(\mu, X_1)
\ \le\ (22 + C_{\mathrm{hyb}})\left(1 + \log 700 + \log\!\left(1 + \frac{32\pi L}{22 + C_{\mathrm{hyb}}}\right)\right)
\ \le\ 13\,(22 + C_{\mathrm{hyb}})\,(1 + \log L)
$$
(using $1 + \log 700 + \log(1 + 32\pi) < 12.2 < 13$). Applying Theorem 11.1 Part 3 (unit-cost reduction) immediately yields (14.8) for arbitrary $A \ge 0$ and the sharp lower bound (14.9) (since $5.1\cdot 10^6\cdot 13 < 6.7\cdot 10^7$). $\square$

---

### 14.3 Numerical Verification of Section 14 [NUMERICAL — 2026-11-27 00:52 EST]

Verified in `scripts/test_sec14_multiepoch_coupling.c` (`clang -O2 -Wall -Wextra -Werror -lm`, zero warnings, 4/4 `PASS`):
1. **Theorem 14.1 Parts 1–2 (`Test 1 & 2` — Dyadic `(LRS)` inclusion & large-scale / low-drift bounds):** Dyadic series tail ($m \ge 3$) equals `32.0877 <= 33.6` (`per-block = 78.1754 <= 82.0`); on 16-epoch resonant jump-riding and alternating folding boxes across $\delta \in \{0.04, 0.08, 0.16\}$, all large-scale and low-drift measures obeyed eqs. (14.2)–(14.3) (`|large| = |low-drift| = |all|`, e.g. `JumpRide d=0.04`: `0.0176 <= 0.352`, `FoldBox d=0.04`: `0.0486 <= 0.750`); and direct reset simulation verified `48` completed resets with `0` violations of the Part 1 inclusion into $\Omega_{\mathrm{Lag}}(b|_I)$ (`PASS`).
2. **Theorem 14.1 Part 3 (`Test 3` — 6-epoch $L^1$ upcrossing blowup vs bad-set area bound):** On the $K$-tooth folding sawtooth box ($\delta = 0.2$, $K \in \{20, 40, 80\}$, $16 K$ grid points per side resolving all 5% ramps), $\iint_{\{\partial_y Y_4 < 0\}} |\partial_y Y_4| \in \{0.277,\, 1.362,\, 332.416\}$ exceeded the analytic lower bound $3.5\cdot 10^{-4}\delta^2 K^2 \in \{0.0056, 0.0224, 0.0896\}$ while the bad-set area $|\{|\partial_y Y_4 - 1| \ge \frac12\}|$ shrank cleanly as $O(\delta^2/K^2)$: $\{0.002256,\, 0.000564,\, 0.000141\} \ll 12 A_V A_H = 1.92$ (`PASS`).
3. **Theorem 14.2 (`Test 4` — Hybrid resets & Gronwall bound on steady shear, Trotterized saddle, and $H_p$ turns):** *(a)* On a $22.5^\circ$ steady shear ($M = 100$), $|\partial_e(b\cdot e)| = 1.7\cdot 10^{-15}$, $m_{\mathrm{hyb}} = 0$, stretch `100.0 < 700(1+R_*)`; *(b)* on the Trotterized $\pm 45^\circ$ hyperbolic saddle ($M = 4$, $K = 40$ switches), naive strip-width resets failed (`m_strip = 0`, `max|dy|/r0 = 1.361 < 2`, stretch `54.49`), whereas Trigger 3 fired `m_hyb = 4` times with `max seg = 2.717 < 700`; *(c)* on `refs/sweeping-parallel-bands.tex` $H_p$ quarter-turns ($p \in \{4, 16, 64\}$), Trigger 2 fired identically `31` times across all $p$ (`PASS`).

---

## 15. Sub-Regime 2D of `(LRS)` (Comoving Tile Localization & Block-Synchronized Rising-Sun) and Counterexample + Ramp-Gated Repair of `(H-COUPLE)` (2026-11-27 01:36 EST)

In this section we make two decisive advances on the two open targets isolated by Section 14 (Theorems 14.1–14.2) and Referee Entry 29:
1. **Sub-regime 2D of `(LRS)` for $m_{\mathrm{sw}} = \infty$ (Theorem 15.1 `[PROVED]`):** We prove three unconditional, $\mu$-free, $\varepsilon$-free, $m_{\mathrm{sw}} = \infty$ superlinear small-cost bounds that eliminate **all** double resonant jump-riding, multi-speed jump-riding, synchronized/Trotter-split small-scale trajectories, and tile-local low-drift trajectories down to arbitrarily small scales $r, D \to 0$ — with Parts 1–3 **100% invariant under the exact $N\times N$ spatial-tiling symmetry** $b_N(t, x, y) := \frac{1}{N} b(t, N x, N y)$ (which preserves $A_V, A_H$ and $|\Omega_{\mathrm{Lag}}|$ while shrinking witness scales by $1/N$).
2. **Counterexample to original `(H-COUPLE)` and exact ramp-gated repair `(H-COUPLE')` + full `refs/sweeping-parallel-bands.tex` audit (Theorem 15.2 `[PROVED]` + §15.3 `[NUMERICAL]`):** We construct an explicit unit-cost, static, $C^\infty$ divergence-free **Zigzag Ribbon Flow** $\tilde b_N$ on which Theorem 14.2's un-gated Trigger 3 blows up as $\iint m_{\mathrm{trans+tube}}\,d\mu \ge c\,\log_2 N \to \infty$ on completely stationary pairs ($X_1 = \mathrm{id}$ off area $1/N$, zero mixing). We then repair Theorem 14.2 with a continuous **ramp-gated Trigger 3'** ($\phi_{\mathrm{ramp}}(|\Delta_\parallel^{(\omega)}|/r_r)\,\gamma_\omega$), proving that it preserves the exact Gronwall constant $700$ and sharp coupling (14.8)–(14.9), enforces strict geometric expansion $r_{r+1} \ge \frac32 r_r$ on every reset in $m_{\mathrm{trans+tube}}'$, kills the Zigzag Ribbon counterexample completely ($m_{\mathrm{hyb}}' \equiv 0$), preserves Trotter-saddle detection, and passes a full 2196-step smooth `refs/sweeping-parallel-bands.tex` audit with $\mathbb E[m_{\mathrm{trans+tube}}']/A \le 1.2\cdot 10^{-4}$.

---

### 15.1 Scale-Invariant Comoving Tile Localization and Synchronized / Block-Synchronized 2D Rising-Sun for Sub-Regime 2D [PROVED — 2026-11-27 01:36 EST]

Let $b(t, x, y) = (g_H(t, y), g_V(t, x))$ be any smooth pure $S_V + S_H$ flow on $I = [a, b] \subset [0, 1]$ with costs $A_V := A_V(I)$, $A_H := A_H(I)$, $A := A(I) = A_V + A_H$, passed to the mean-zero comoving frame on $I$ ($\int_{\mathbb T} g_V(t, x)\,dx = \int_{\mathbb T} g_H(t, y)\,dy = 0$ for all $t \in I$, leaving $\Omega_{\mathrm{Lag}}(b|_I)$ and $m_{\mathrm{sh}}$ invariant). Define the exact maximum coordinate displacements on $I$:
$$
d_1(I) \ :=\ \sup_{t \in I,\, z \in \mathbb T^2} d_{\mathbb T}(X_{t, a, 1}(z),\, z_1) \ \le\ \frac12 A_H,
\qquad
d_2(I) \ :=\ \sup_{t \in I,\, z \in \mathbb T^2} d_{\mathbb T}(X_{t, a, 2}(z),\, z_2) \ \le\ \frac12 A_V,
\qquad
d_*(I) \ :=\ \max\!\big(d_1(I),\, d_2(I)\big).
$$
When $A \le \frac18$ and $d_1(I), d_2(I) > 0$, put $N_x := \lfloor 1/(4 d_1(I)) \rfloor \ge 4$, $N_y := \lfloor 1/(4 d_2(I)) \rfloor \ge 4$, $h_x := 1/N_x \in [4 d_1(I),\, 6 d_1(I))$, $h_y := 1/N_y \in [4 d_2(I),\, 6 d_2(I))$, and partition $\mathbb T^2$ into the $N_x N_y$ rectangular tiles $Q_{i, j} := [i h_x, (i+1)h_x) \times [j h_y, (j+1)h_y)$ ($0 \le i < N_x$, $0 \le j < N_y$). Define the tile-local costs on $\widetilde I_i := [(i - \frac14)h_x, (i + \frac54)h_x]$ and $\widetilde J_j := [(j - \frac14)h_y, (j + \frac54)h_y]$:
$$
a_V(i) \ :=\ \int_I \int_{\widetilde I_i} |g_V'(t, x)|\,dx\,dt,
\qquad
a_H(j) \ :=\ \int_I \int_{\widetilde J_j} |g_H'(t, y)|\,dy\,dt.
$$
Note that under the exact spatial-tiling symmetry $b_{N_1, N_2}(t, x, y) := (\frac{1}{N_1} g_H(t, N_2 y),\, \frac{1}{N_2} g_V(t, N_1 x))$ (for any $N_1, N_2 \in \mathbb N$, with $N_1 = N_2 = N$ preserving $A_V, A_H$ and $|\Omega_{\mathrm{Lag}}|$ identically), $d_1, h_x, D, a_H(j)$ scale by $1/N_1$ and $d_2, h_y, r, a_V(i)$ scale by $1/N_2$, so every condition in Parts 1–3 below is **100% scale-invariant under $N\times N$ tiling**.

**Theorem 15.1 (Three unconditional $m_{\mathrm{sw}} = \infty$ superlinear bounds on Sub-regime 2D of `(LRS)`).** *Let $b(t, x, y) = (g_H(t, y), g_V(t, x))$ be any smooth pure $S_V + S_H$ flow on $I = [a, b] \subset [0, 1]$ with costs $A_V, A_H$ and $A := A_V + A_H > 0$.*
1. *(Scale-Invariant Comoving Tile Localization — kills all tile-local low-drift trajectories down to $r, D \to 0$)* *Suppose $A \le \frac18$ and $d_1(I), d_2(I) > 0$. Define the tile-local low-drift subset outside global low-drift:*
   $$
   \Omega_{\mathrm{Lag}}^{\mathrm{tile\text{-}ld}}(b|_I)
   \ :=\ \bigcup_{i=0}^{N_x - 1}\bigcup_{j=0}^{N_y - 1}\Big\{z \in Q_{i, j} : \exists\, r, D \in (0, \tfrac12],\ D \le 2\mathcal G_{H, I}(z; r),\ r \le 2\mathcal G_{V, I}(z; D),\ V_{1, I}(z) > D,\ V_{2, I}(z) > r,\ \big(r \ge a_V(i) \text{ or } D \ge a_H(j)\big)\Big\}.
   $$
   *(If $d_1(I) = 0$ or $d_2(I) = 0$, every point of $\Omega_{\mathrm{Lag}}(b|_I)$ already lies in $\Omega_{\mathrm{Lag}}^{\le \mathrm{drift}}(b|_I)$.) Then*
   $$
   \big|\Omega_{\mathrm{Lag}}^{\mathrm{tile\text{-}ld}}(b|_I)\big|
   \ \le\ 2304\,A_V A_H\left(1 + \log^+\!\frac{1}{1152\,A_V A_H}\right).
   \tag{15.1}
   $$
   *Via Theorem 14.1 Part 1, all resets across $[0, 1]$ witnessing $\Omega_{\mathrm{Lag}}^{\mathrm{tile\text{-}ld}}(b|_{I_{k, m, j}})$ (with $A(I_{k, m, j}) \le \frac18$; levels $m \le 2$ capped at $1$) obey*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}^{\mathrm{tile\text{-}ld}}(u, v)\,d\mu(u, v) \ \le\ 164 + 165\,A.
   \tag{15.2}
   $$
2. *(Scale-Invariant Displacement-Ratio Corollary — kills all scales $\max(r, D) \ge A^{1/3} d_*(I)$ outside Part 1)* *For $A \le \frac18$ and $d_1(I), d_2(I) > 0$, define*
   $$
   \Omega_{\mathrm{Lag}}^{\mathrm{ratio}}(b|_I)
   \ :=\ \bigcup_{i, j}\Big\{z \in Q_{i, j} : \exists\, r, D \in (0, \tfrac12],\ D \le 2\mathcal G_{H, I}(z; r),\ r \le 2\mathcal G_{V, I}(z; D),\ r < a_V(i),\ D < a_H(j),\ \max(r, D) \ge A^{1/3} d_*(I)\Big\}.
   $$
   *Then*
   $$
   \big|\Omega_{\mathrm{Lag}}^{\mathrm{ratio}}(b|_I)\big| \ \le\ 80\,A^{7/6},
   \qquad\text{and}\qquad
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}^{\mathrm{ratio}}(u, v)\,d\mu(u, v) \ \le\ 430 + 431\,A.
   \tag{15.3}
   $$
   *(In particular, since $d_*(I) \le \frac12 A$, Parts 1–2 unconditionally bound all trajectories with $\max(r, D) \ge \frac12 A^{4/3}$.)*
3. *(Synchronized & Block-Synchronized 2D Rising-Sun — kills all double resonant & multi-speed jump-riding at all scales $r, D > 0$, with ZERO $M$-dependence)* *Write $\alpha_H(t, y; r) := \int_{y-r}^{y+r} |g_H'(t, \eta)|\,d\eta$ and $\alpha_V(t, x; D) := \int_{x-D}^{x+D} |g_V'(t, \xi)|\,d\xi$. For every $c_0 > 0$:*
   - *(a) Simultaneous continuous-time flows:*
     $$
     \left|\left\{z \in \mathbb T^2 : \exists\, r, D \in (0, \tfrac12],\ \int_I \min\!\left(\frac{\alpha_H(t, X_{t, a, 2}(z); r)}{D},\; \frac{\alpha_V(t, X_{t, a, 1}(z); D)}{r}\right) dt \ge c_0\right\}\right|
     \ \le\ \frac{144\,A}{c_0^2}\int_I \frac{\|g_V'(t)\|_{L^1}\,\|g_H'(t)\|_{L^1}}{\|g_V'(t)\|_{L^1} + \|g_H'(t)\|_{L^1}}\,dt
     \ \le\ \frac{36}{c_0^2}\,A^2.
     \tag{15.4}
     $$
   - *(b) Arbitrary alternating $2 M$-epoch flows ($M \ge 1$ arbitrary, $I = \bigsqcup_{m=1}^M J_m$ with $J_m = V_m \sqcup H_m$, $g_H \equiv 0$ on $V_m$, $g_V \equiv 0$ on $H_m$, costs $a_m := A_V(V_m)$, $b_m := A_H(H_m)$):*
     $$
     \left|\left\{z \in \mathbb T^2 : \exists\, r, D \in (0, \tfrac12],\ \sum_{m=1}^M \min\!\left(\frac{\mathcal G_{H, J_m}(z; r)}{D},\; \frac{\mathcal G_{V, J_m}(z; D)}{r}\right) \ge c_0\right\}\right|
     \ \le\ \frac{144\,A}{c_0^2}\sum_{m : a_m + b_m > 0}\frac{a_m b_m}{a_m + b_m}
     \ \le\ \frac{36}{c_0^2}\,A^2.
     \tag{15.5}
     $$
   *Setting $c_0 := \frac14 A^{1/4}$ gives measure $\le 576\,A^{3/2}$ and, via Theorem 14.1 Part 1, total synchronized/block-synchronized resets*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}^{\mathrm{sync}}(u, v)\,d\mu(u, v) \ \le\ 301 + 302\,A.
   \tag{15.6}
   $$

*Proof.*
**Part 1.** Assume $A \le \frac18$ and $d_1 := d_1(I) > 0$, $d_2 := d_2(I) > 0$. Since $d_1 \le \frac12 A_H \le \frac{1}{16}$ and $d_2 \le \frac12 A_V \le \frac{1}{16}$, we have $N_x = \lfloor 1/(4 d_1) \rfloor \ge 4$, $N_y = \lfloor 1/(4 d_2) \rfloor \ge 4$, and $4 d_1 \le h_x = 1/N_x < \frac{1}{1/(4 d_1) - 1} \le \frac{16}{3} d_1 < 6 d_1$ (and identically $4 d_2 \le h_y < 6 d_2$). Note $h_x, h_y \le \frac14$.

Fix a tile $Q_{i, j} = [i h_x, (i+1)h_x) \times [j h_y, (j+1)h_y)$ and let $z_{i, j} := (i h_x, j h_y) \in Q_{i, j}$ be its corner. Define the lifted coordinates $\widehat X_{t, a, 1}(z) := z_1 + \int_a^t g_H(s, X_{s, a, 2}(z))\,ds$ and $\widehat X_{t, a, 2}(z) := z_2 + \int_a^t g_V(s, X_{s, a, 1}(z))\,ds$ on $\mathbb R$. Because $t \mapsto \widehat X_{t, a, k}(z) - z_k$ is continuous, starts at $0$, and obeys $d_{\mathbb T}(X_{t, a, k}(z), z_k) \le d_k \le \frac{1}{16} < \frac14$ for all $t \in I$, it never wraps around $\mathbb T$: $|\widehat X_{t, a, 1}(z) - z_1| \le d_1 \le \frac14 h_x$ and $|\widehat X_{t, a, 2}(z) - z_2| \le d_2 \le \frac14 h_y$ for all $t \in I$ and $z \in \mathbb T^2$. In particular, for all $z \in Q_{i, j}$ and $t \in I$, $\widehat X_{t, a, 1}(z) \in \widetilde I_i = [(i - \frac14)h_x, (i + \frac54)h_x]$ (length $\frac32 h_x \le \frac38 < 1$) and $\widehat X_{t, a, 2}(z) \in \widetilde J_j = [(j - \frac14)h_y, (j + \frac54)h_y]$.

Define the tile reference vertical displacement $\bar y_{i, j}(t) := \widehat X_{t, a, 2}(z_{i, j}) - j h_y$, so $|\bar y_{i, j}(t)| \le d_2 \le \frac14 h_y$ for all $t \in I$. For every $z \in Q_{i, j}$ and $t \in I$, since both $\widehat X_{s, a, 1}(z)$ and $\widehat X_{s, a, 1}(z_{i, j})$ lie in $\widetilde I_i$,
$$
\big|\widehat X_{t, a, 2}(z) - (z_2 + \bar y_{i, j}(t))\big|
\ \le\ \int_a^t \big|g_V(s, \widehat X_{s, a, 1}(z)) - g_V(s, \widehat X_{s, a, 1}(z_{i, j}))\big|\,ds
\ \le\ \int_I \int_{\widetilde I_i} |g_V'(s, x)|\,dx\,ds \ =\ a_V(i).
$$
Now suppose $z = (z_1, z_2) \in Q_{i, j}$ has witnesses $(r, D)$ with $V_{1, I}(z) > D$, $V_{2, I}(z) > r$, and $r \ge a_V(i)$ (the symmetric case $D \ge a_H(j)$ follows by swapping $V \leftrightarrow H$). Then $D < V_{1, I}(z) \le d_1 \le \frac14 h_x$ and $r < V_{2, I}(z) \le d_2 \le \frac14 h_y$. Put $\overline I_i^{\mathrm{sm}} := [(i - \frac12)h_x, (i + \frac32)h_x]$ (length $2 h_x \le \frac12 < 1$) and $\overline J_j := [(j - \frac34)h_y, (j + \frac74)h_y]$ (length $\frac52 h_y \le \frac58 < 1$), with periodic extensions of $|g_V'|, |g_H'|$ to $\mathbb R$.
1. Since $|\widehat X_{t, a, 2}(z) - (z_2 + \bar y_{i, j}(t))| \le a_V(i) \le r$, we have $[\widehat X_{t, a, 2}(z) - r,\, \widehat X_{t, a, 2}(z) + r] \subset [z_2 + \bar y_{i, j}(t) - 2 r,\, z_2 + \bar y_{i, j}(t) + 2 r]$. Because $z_2 \in [j h_y, (j+1)h_y)$ and $2 r < \frac12 h_y$, every $\eta \in [z_2 - 2 r, z_2 + 2 r]$ lies in $[(j - \frac12)h_y, (j + \frac32)h_y]$ and obeys $\eta + \bar y_{i, j}(t) \in \overline J_j$. Defining $\tilde f_{H, i, j}(\eta) := \mathbf 1_{[(j - \frac12)h_y, (j + \frac32)h_y]}(\eta)\int_I |g_H'(t, \eta + \bar y_{i, j}(t))|\,dt$ on $\mathbb R$, we have $\|\tilde f_{H, i, j}\|_{L^1(\mathbb R)} \le \int_I\int_{\overline J_j} |g_H'(t, y)|\,dy\,dt =: \bar a_H(j)$ and
   $$
   \frac{D}{2} \ \le\ \mathcal G_{H, I}(z; r) \ \le\ \int_{z_2 - 2 r}^{z_2 + 2 r} \tilde f_{H, i, j}(\eta)\,d\eta \ \le\ 4 r\,M_{\mathbb R}(\tilde f_{H, i, j})(z_2).
   $$
2. Setting $\widehat H_{0, i, j}(t, z_2) := \int_a^t g_H(s, z_2 + \bar y_{i, j}(s))\,ds$ (independent of $z_1$), we get $|\widehat X_{t, a, 1}(z) - (z_1 + \widehat H_{0, i, j}(t, z_2))| \le \int_I \int_{z_2 + \bar y_{i, j}(s) - r}^{z_2 + \bar y_{i, j}(s) + r} |g_H'(s, y)|\,dy\,ds \le 4 r\,M_{\mathbb R}(\tilde f_{H, i, j})(z_2)$. Moreover, since $\widehat X_{t, a, 1}(z) \in \widetilde I_i$ and $D < \frac14 h_x$, we have $[\widehat X_{t, a, 1}(z) - D,\, \widehat X_{t, a, 1}(z) + D] \subset \overline I_i^{\mathrm{sm}}$ automatically. Putting $D_* := 12 r\,M_{\mathbb R}(\tilde f_{H, i, j})(z_2)$ (so $D + 4 r M_{\mathbb R}(\tilde f_{H, i, j})(z_2) \le D_*$) and defining on $\mathbb R$
   $$
   \tilde f_{V, i, j, z_2}(\xi) \ :=\ \int_I \mathbf 1_{\overline I_i^{\mathrm{sm}}}\big(\xi + \widehat H_{0, i, j}(t, z_2)\big)\,\big|g_V'\big(t, \xi + \widehat H_{0, i, j}(t, z_2)\big)\big|\,dt,
   $$
   Tonelli + translation invariance on $\mathbb R$ gives $\|\tilde f_{V, i, j, z_2}\|_{L^1(\mathbb R)} = \int_I\int_{\overline I_i^{\mathrm{sm}}} |g_V'(t, x)|\,dx\,dt =: \bar a_V(i)$ (independent of $z_2$), and
   $$
   \frac{r}{2} \ \le\ \mathcal G_{V, I}(z; D) \ \le\ \int_{z_1 - D_*}^{z_1 + D_*} \tilde f_{V, i, j, z_2}(\xi)\,d\xi \ \le\ 2 D_*\,M_{\mathbb R}(\tilde f_{V, i, j, z_2})(z_1)
   \ =\ 24 r\,M_{\mathbb R}(\tilde f_{H, i, j})(z_2)\,M_{\mathbb R}(\tilde f_{V, i, j, z_2})(z_1).
   $$
Hence $M_{\mathbb R}(\tilde f_{H, i, j})(z_2)\,M_{\mathbb R}(\tilde f_{V, i, j, z_2})(z_1) \ge \frac{1}{48}$ on the $r \ge a_V(i)$ subset of $Q_{i, j}$. By the 1D Hardy–Littlewood weak-$(1, 1)$ inequality on $\mathbb R$ (exact constant $2$), for each fixed $z_2 \in [j h_y, (j+1)h_y)$, the $z_1$-slice measure in $[i h_x, (i+1)h_x)$ is at most $\min(h_x,\, 96\,\bar a_V(i)\,M_{\mathbb R}(\tilde f_{H, i, j})(z_2))$. Integrating over $z_2 \in [j h_y, (j+1)h_y)$ by layer-cake and setting $S_{i, j} := 192\,\bar a_V(i)\,\bar a_H(j)$ gives
$$
\int_{j h_y}^{(j+1)h_y} \min\!\big(h_x,\, 96\,\bar a_V(i)\,M_{\mathbb R}(\tilde f_{H, i, j})(z_2)\big)\,dz_2
\ \le\ \int_0^{h_x} \min\!\Big(h_y,\, \frac{S_{i, j}}{u}\Big)\,du
\ =\ h_x h_y\,\psi\!\Big(\frac{S_{i, j}}{h_x h_y}\Big),
$$
where $\psi(x) := x(1 + \log(1/x))$ on $(0, 1]$, $\psi(0) := 0$, and $\psi(x) := 1$ on $(1, \infty)$ is $C^1$, nondecreasing, and concave on $[0, \infty)$. Since $N_x, N_y \ge 4$, the intervals $\overline I_i^{\mathrm{sm}}$ cover $\mathbb T$ with multiplicity $2$ ($\sum_{i=0}^{N_x-1} \bar a_V(i) = 2 A_V$) and the intervals $\overline J_j$ cover $\mathbb T$ with multiplicity $\le 3$ ($\sum_{j=0}^{N_y-1} \bar a_H(j) \le 3 A_H$), whence $\sum_{i, j} S_{i, j} \le 192\cdot 6\,A_V A_H = 1152\,A_V A_H$. Jensen's inequality with weights $h_x h_y$ ($\sum_{i, j} h_x h_y = 1$) bounds the $r \ge a_V(i)$ case by $\psi(1152 A_V A_H) \le 1152 A_V A_H(1 + \log^+\frac{1}{1152 A_V A_H})$. Adding the symmetric $D \ge a_H(j)$ case yields (15.1).

For (15.2), apply Theorem 14.1 Part 1: on each unit-cost block, levels $m = 0, \dots, 5$ contribute at most $\sum_{m=0}^5 2^m = 63$ (since $A_V A_H \le \frac14 4^{-m}$ gives $S_m = 288\cdot 4^{-m}$, which exceeds $1$ for $m \le 4$ and has $2 S_5(1 + \log(1/S_5)) > 1$), while for $m \ge 6$ we have $1 + \log(1/S_m) = 1 + m\log 4 - \log 288 < 1.4(m - 3)$, giving $\sum_{m=6}^\infty 2^m\cdot 576\cdot 4^{-m}\cdot 1.4(m - 3) = 806.4\cdot 2^{-5}\sum_{k=1}^\infty (k + 2) 2^{-k} = 100.8$. Hence each block contributes $\le 163.8 < 164$, and summing over $N = \lfloor A \rfloor + 1$ blocks plus $\lfloor A \rfloor$ cross-boundary resets yields (15.2).

**Part 2.** Assume $A \le \frac18$ and $d_1, d_2 > 0$, and put $d_* := \max(d_1, d_2)$, $s_1 := A^{1/3} d_*$, $s_2 := A^{1/2} d_*$. Consider the subset of $\Omega_{\mathrm{Lag}}^{\mathrm{ratio}}(b|_I)$ with $D \ge s_1$ (the case $r \ge s_1$ is symmetric). Split into two exhaustive subcases:
- *$r \le s_2$:* Then $\mathcal G_{H, I}(z; s_2) \ge \mathcal G_{H, I}(z; r) \ge \frac{D}{2} \ge \frac{s_1}{2}$. By Tonelli and area preservation of $X_{t, a}$, $\int_{\mathbb T^2} \mathcal G_{H, I}(z; s_2)\,dz = 2 s_2 A_H$, so Markov gives measure $\le \frac{4 s_2 A_H}{s_1} = 4 A^{1/6} A_H \le 4 A^{7/6}$.
- *$r > s_2$:* By definition of $\Omega_{\mathrm{Lag}}^{\mathrm{ratio}}$, every point $z \in Q_{i, j}$ here obeys BOTH $a_H(j) > D \ge s_1$ AND $a_V(i) > r > s_2$. Because $\widetilde I_i$ and $\widetilde J_j$ have lengths $\frac32 h_x$ and $\frac32 h_y$ ($N_x, N_y \ge 4$), $\sum_{i=0}^{N_x-1} a_V(i) \le 2 A_V$ and $\sum_{j=0}^{N_y-1} a_H(j) \le 2 A_H$. Hence at most $\frac{2 A_V}{s_2}$ columns $i$ satisfy $a_V(i) > s_2$ and at most $\frac{2 A_H}{s_1}$ rows $j$ satisfy $a_H(j) > s_1$. Each tile has area $h_x h_y < 36 d_1 d_2$, so the total area of all such tiles is at most
  $$
  \frac{2 A_V}{s_2}\cdot\frac{2 A_H}{s_1}\cdot 36\,d_1 d_2
  \ =\ \frac{144\,A_V A_H\,d_1 d_2}{A^{5/6}\,d_*^2}
  \ \le\ \frac{144\cdot \frac14 A^2}{A^{5/6}}
  \ =\ 36\,A^{7/6}.
  $$
Summing both subcases and multiplying by $2$ for the symmetric $r \ge s_1$ case gives $|\Omega_{\mathrm{Lag}}^{\mathrm{ratio}}(b|_I)| \le 80\,A^{7/6}$. For the dyadic sum in (15.3), levels $m = 0, \dots, 5$ contribute $\le 63$ and $\sum_{m=6}^\infty 2^m\cdot 80\cdot 2^{-7 m / 6} = \frac{40}{1 - 2^{-1/6}} < 366.7$, giving $\le 429.7 < 430$ per block and hence $\le 430 + 431 A$.

**Part 3.** We prove (b); the proof of (a) is identical with $t \in I$ replacing $m \in \{1, \dots, M\}$. Drop any block with $a_m + b_m = 0$ (where the integrand vanishes), and set $\theta_m := \frac{a_m + b_m}{A} > 0$, so $\sum_m \theta_m = 1$. For each block $J_m = V_m \sqcup H_m$ with switch time $t_m$, define the Borel function
$$
H_m(z) \ :=\ \sup_{(r, D) \in (\mathbb Q\cap(0, \frac12])^2} \min\!\left(\frac{\mathcal G_{H, J_m}(z; r)}{D},\; \frac{\mathcal G_{V, J_m}(z; D)}{r}\right)
$$
(equal to the full supremum over $(0, \frac12]^2$ by continuity in $(r, D)$). Pushing forward by the area-preserving diffeomorphism $w := X_{t_m, a}(z)$, we have $X_{t, a, 1}(z) \equiv w_1$ throughout $V_m$ (where $g_H \equiv 0$) and $X_{t, a, 2}(z) \equiv w_2$ throughout $H_m$ (where $g_V \equiv 0$). Setting $f_{V, m}(x) := \int_{V_m} |g_V'(t, x)|\,dt$ ($\|f_{V, m}\|_{L^1} = a_m$) and $f_{H, m}(y) := \int_{H_m} |g_H'(t, y)|\,dt$ ($\|f_{H, m}\|_{L^1} = b_m$), $H_m(z) > \lambda$ implies that there exist $r, D \in (0, \frac12]$ with $\int_{w_1 - D}^{w_1 + D} f_{V, m} > \lambda r$ and $\int_{w_2 - r}^{w_2 + r} f_{H, m} > \lambda D$. Splitting each two-sided ball into its left/right halves gives one of $4$ one-sided sign combinations $(\pm D, \pm r)$ with $\int_{\pm} f_{V, m} > \frac{\lambda}{2} r$ and $\int_{\pm} f_{H, m} > \frac{\lambda}{2} D$. Unrolling the periodic data from $\mathbb T^2$ to the rectangle $[0, \frac32]^2$ (since $r, D \le \frac12$, exactly as in Theorem 13.3 Part 2(b), multiplying each 1D total variation by $\frac32$), rescaling by $\frac{2}{\lambda}$, and applying the interval rising-sun inequality Theorem 13.3 Part 1 (eq. 13.7, constant $1$) to each of the $4$ sign combinations gives, by area preservation of $X_{t_m, a}$,
$$
\big|\{z \in \mathbb T^2 : H_m(z) > \lambda\}\big| \ \le\ 4\cdot\Big(\frac32\cdot\frac{2 a_m}{\lambda}\Big)\cdot\Big(\frac32\cdot\frac{2 b_m}{\lambda}\Big) \ =\ \frac{36\,a_m b_m}{\lambda^2} \qquad \forall\,\lambda > 0.
$$
Now set $X_m(z) := H_m(z)/\theta_m$. Then $\sum_m H_m(z) = \sum_m \theta_m X_m(z) \ge c_0$ implies $\sum_m \theta_m(X_m(z) - \frac{c_0}{2})_+ \ge \frac{c_0}{2}$ (as $\sum_m \theta_m = 1$). By Markov, Tonelli, and layer-cake integration,
$$
\Big|\Big\{z : \sum_m H_m(z) \ge c_0\Big\}\Big|
\ \le\ \frac{2}{c_0}\sum_m \theta_m \int_{c_0/2}^\infty \big|\{H_m > \theta_m \lambda\}\big|\,d\lambda
\ \le\ \frac{2}{c_0}\sum_m \theta_m\cdot\frac{36 a_m b_m}{\theta_m^2}\cdot\frac{2}{c_0}
\ =\ \frac{144\,A}{c_0^2}\sum_m \frac{a_m b_m}{a_m + b_m}
\ \le\ \frac{36}{c_0^2}\,A^2,
$$
using $\frac{a_m b_m}{a_m + b_m} \le \frac14(a_m + b_m)$. This proves (15.5) (and identically (15.4) with $\theta(t) := (\|g_V'(t)\|_1 + \|g_H'(t)\|_1)/A$, unrolled fixed-time Theorem 13.3 Part 1 at each $t \in I$). Finally, with $c_0 = \frac14 A^{1/4}$, the bound becomes $576\,A^{3/2}$, whose dyadic cost-time sum per unit-cost block is $\le \sum_{m=0}^6 2^m + 576\sum_{m=7}^\infty 2^{-m/2} = 127 + 72(\sqrt{2} + 1) < 300.9 < 301$, giving (15.6). $\square$

*Exact remaining gap for full $m_{\mathrm{sw}} = \infty$ `(Q0)` after Theorem 15.1:* Only trajectories $z \in Q_{i, j} \cap \Omega_{\mathrm{Lag}}(b|_I)$ satisfying **all four** extreme conditions simultaneously: (i) $V_{1, I}(z) > D$ and $V_{2, I}(z) > r$ (global high-drift), (ii) $r < a_V(i)$ and $D < a_H(j)$ (tile-local high-drift inside the $d_1 \times d_2$-adapted tile $Q_{i, j}$), (iii) $\max(r, D) < A(I)^{1/3} d_*(I)$ (deeply sub-displacement scale), and (iv) $\sum_{m=1}^M \min(\frac{\mathcal G_{H, J_m}(z; r)}{D},\, \frac{\mathcal G_{V, J_m}(z; D)}{r}) < \frac14 A(I)^{1/4}$ (time-separated $V$- and $H$-gains). On every concrete Sub-regime 2D flow tested in §15.3 (multi-speed jump-riding, hard time-separated jump-riding, $4\times 4$ tiled time-separated jump-riding, and two-scale nested flows), $|\Omega_{\mathrm{Lag}}|$ remains $\le 15\,A_V A_H$ and the residual outside Theorem 15.1 Parts 1–3 is $0$ (or $< 7\cdot 10^{-4}$ near $A \approx 0.09$).

---

### 15.2 Counterexample to Un-Gated `(H-COUPLE)` and Ramp-Gated Repair `(H-COUPLE')` [PROVED — 2026-11-27 01:36 EST]

Testing Theorem 14.2's Trigger 3 ($\int_{\tau_r}^t \gamma_\omega \ge 1$) against thin high-frequency shear ribbons reveals that the un-gated hypothesis `(H-COUPLE)` is **false** even for unit-cost, time-independent $C^\infty$ flows on completely stationary pairs (zero mixing): charging $\gamma_\omega$ when $|\Delta_\parallel^{(\omega)}| \approx r_r$ turns the $\frac14 r_r$-tube padding into a scale-$r_r$ maximal average that resets $O(2^k)$ times on stationary pairs of separation $2^{-k}$ sitting adjacent to a curved ribbon of thickness $1/N$. Gating Trigger 3 by a continuous ramp $\phi_{\mathrm{ramp}}(|\Delta_\parallel^{(\omega)}|/r_r)$ that vanishes for $|\Delta_\parallel^{(\omega)}| \le \frac32 r_r$ and equals $1$ for $|\Delta_\parallel^{(\omega)}| \ge 2 r_r$ repairs Theorem 14.2 completely with **zero loss** in the Gronwall constant $700$.

**Definition (Ramp-Gated Hybrid Reset Partition $\tau_r'$).** Put $\phi_{\mathrm{ramp}}(x) := \min(1,\, \max(0,\, 2 x - 3)) \in [0, 1]$ (continuous on $\mathbb R$, equal to $0$ on $(-\infty, \frac32]$ and $1$ on $[2, \infty)$). In the recursion of §14.2, replace Trigger 3 by **Trigger 3'**:
$$
\int_{\tau_r'}^t \phi_{\mathrm{ramp}}\!\left(\frac{|\Delta_\parallel^{(\omega)}(s)|}{r_r}\right)\gamma_\omega(s, u, v)\,ds \ \ge\ 1,
$$
keeping Triggers 1, 2, and 4 unchanged and setting $\tau_{r+1}'(u, v) := \sup_{\omega \in \mathcal D_{S^1}} \tau_\omega'^{(r)}(u, v)$. Classify completed resets into $m_{\mathrm{hyb}}' = m_{\mathrm{turn}}' + m_{\mathrm{cap}}' + m_{\mathrm{trans+tube}}'$ exactly as in §14.2.

**Theorem 15.2 (Disproof of un-gated `(H-COUPLE)` and exact ramp-gated repair `(H-COUPLE')`).**
1. *(Zigzag Ribbon Counterexample to original Theorem 14.2's `(H-COUPLE)`)* *Let $F(s) := \exp(4 - \frac{1}{s(1-s)})$ for $s \in (0, 1)$ and $F(s) := 0$ otherwise ($F \in C_c^\infty((0, 1))$). For any integer $N \ge 2^{12}$, define the static smooth divergence-free velocity field on $\mathbb T^2$ (with $y \in [-\frac12, \frac12)$ and $\eta(x, y) := N y - \frac{1}{2\pi}\sin(2\pi N x)$)*
   $$
   \psi_N(x, y) \ :=\ \frac{1}{N}\,F(\eta(x, y)),
   \qquad
   b_N(x, y) \ :=\ \nabla^\perp \psi_N(x, y) \ =\ F'(\eta(x, y))\,\big(-1,\; -\cos(2\pi N x)\big),
   \qquad
   \tilde b_N \ :=\ \frac{b_N}{C_{\mathrm{rib}}},
   $$
   *where $C_{\mathrm{rib}} := \int_0^1\int_0^1 |M(u, \eta)|_F\,d\eta\,du \in (0, \infty)$ is independent of $N$ ($M_{11} = -M_{22} = \cos(2\pi u) F''(\eta)$, $M_{12} = -F''(\eta)$, $M_{21} = \cos^2(2\pi u) F''(\eta) + 2\pi\sin(2\pi u) F'(\eta)$). Then $\tilde b_N \in C^\infty(\mathbb T^2; \mathbb R^2)$ is divergence-free with $\operatorname{cost}(\tilde b_N) = 1$, vanishes identically outside $y \in (-\frac{1}{N}, \frac{2}{N})$, and there exists a Borel probability measure $\mu_N$ on $\mathbb T^2\times\mathbb T^2$ with $\mu_{N, 1} = \mu_{N, 2} = \mathrm{Leb}$, supported entirely on stationary pairs in $\{\tilde b_N \equiv 0\}$ ($X_t u \equiv u$, $X_t v \equiv v$, $E_\varepsilon(\mu_N, X_1) \equiv 0$), such that for every $\varepsilon \in (0, \frac{64}{N})$:*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+tube}}(u, v)\,d\mu_N(u, v)
   \ \ge\ \frac{c_{\min}}{48}\,\big(\lfloor \log_2(N/64) \rfloor - 4\big) - \frac{1}{256}
   \ \longrightarrow\ +\infty \qquad (N \to \infty),
   \tag{15.7}
   $$
   *where $c_{\min} := \inf_{\omega \in S^1} C_{\mathrm{rib}}^{-1}\int_0^1\int_0^1 |\omega^T M(u, \eta)\omega|\,d\eta\,du \ge \frac{3}{2\sqrt{5}\,C_{\mathrm{rib}}} > 0$ is an absolute constant. By contrast, under the ramp-gated Trigger 3', $m_{\mathrm{hyb}}'(u, v) \equiv 0$ on $\operatorname{supp}(\mu_N)$.*
2. *(Exact Ramp-Gated Coupling Theorem — repairs Theorem 14.2 with zero constant loss)* *For every smooth divergence-free flow $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ of cost $A$, every $\varepsilon \in (0, \frac{1}{16})$, and every Borel probability measure $\mu$ with $\mu_1, \mu_2 \le \mathrm{Leb}$:*
   - *(a)* *$\omega \mapsto \tau_\omega'^{(r)}$ is lower semicontinuous, $\tau_{r+1}'$ is Borel measurable, $\tau_{r+1}' - \tau_r' \ge \frac{1}{20\|D_x b\|_{L^\infty}}$, $\iint(m_{\mathrm{turn}}' + m_{\mathrm{cap}}')\,d\mu \le 1 + 20\,A$, and **every** completed reset $r$ counted in $m_{\mathrm{trans+tube}}'(u, v)$ strictly expands the pair separation:*
     $$
     r_{r+1} \ =\ d_\varepsilon(X_{\tau_{r+1}'} u, X_{\tau_{r+1}'} v) \ \ge\ \frac32\,r_r.
     \tag{15.8}
     $$
   - *(b)* *Every segment $0 \le r \le m_{\mathrm{hyb}}'(u, v)$ obeys the **exact same** linear Riesz-maximal bound (14.7) with constant $700$: $\frac{d_\varepsilon(X_{\tau_{r+1}'} u, X_{\tau_{r+1}'} v)}{d_\varepsilon(X_{\tau_r'} u, X_{\tau_r'} v)} < 700(1 + \mathcal R_*(u, v, r))$.*
   - *(c)* *If there exists an absolute constant $C_{\mathrm{hyb}}' \ge 1$ such that every unit-cost smooth divergence-free flow ($\operatorname{cost}(b) \le 1$) obeys*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+tube}}'(u, v)\,d\mu(u, v) \ \le\ C_{\mathrm{hyb}}',
     \tag{H-COUPLE'}
     $$
     *then full `(S1)` (eq. 14.8) and the sharp lower bound $\operatorname{cost}(b) \ge \frac{L}{6.7\cdot 10^7(22 + C_{\mathrm{hyb}}')(1 + \log L)}$ (eq. 14.9) hold for all smooth divergence-free flows.*

*Proof.*
**Part 1.** Since $F \in C_c^\infty((0, 1))$ and $N \ge 2^{12}$, the support of $\psi_N$ lies in $y \in (-\frac{1}{2\pi N}, \frac{1}{N} + \frac{1}{2\pi N}) \subset (-\frac{1}{N}, \frac{2}{N}) \subset (-\frac14, \frac14)$, so $\tilde b_N \in C^\infty(\mathbb T^2; \mathbb R^2)$ is divergence-free. Under $(x, y) \mapsto (u, \eta) = (N x, N y - \frac{1}{2\pi}\sin(2\pi N x))$ (Jacobian $N^2$, $N$ periods in $x$), $D_x b_N(x, y) = N\,M(u, \eta)$, so $\operatorname{cost}(b_N) = N\cdot N^{-2}\cdot N \int_0^1\int_0^1 |M(u, \eta)|_F\,d\eta\,du = C_{\mathrm{rib}}$ and $\operatorname{cost}(\tilde b_N) = 1$.

For any $\omega = (\cos\theta, \sin\theta) \in S^1$, direct expansion gives $\omega^T M(u, \eta)\omega = P_\theta(\cos(2\pi u))\,F''(\eta) + Q_\theta(u)\,F'(\eta)$, where $P_\theta(c) := \cos(2\theta)\,c - \frac12\sin(2\theta)(1 - c^2)$ and $Q_\theta(u) := 2\pi\sin\theta\cos\theta\sin(2\pi u)$. Because $F(1 - \eta) = F(\eta)$, $F''$ is even and $F'$ is odd about $\eta = \frac12$, so pairing $\eta$ with $1 - \eta$ yields $\int_0^1 |\omega^T M(u, \eta)\omega|\,d\eta \ge |P_\theta(\cos(2\pi u))|\int_0^1 |F''(\eta)|\,d\eta$. Since $F(0) = F'(0) = F'(\frac12) = 0$ and $F(\frac12) = 1$, $\max_{[0, 1/2]} F' \ge 2$, whence $\int_0^1 |F''| = 2\int_0^{1/2} |F''| \ge 4\max_{[0, 1/2]} F' \ge 8$. Moreover, writing $P_\theta(\cos(2\pi u)) = \cos(2\theta)\cos(2\pi u) - \frac14\sin(2\theta) + \frac14\sin(2\theta)\cos(4\pi u)$, Parseval gives $\int_0^1 |P_\theta|^2\,du = \frac12\cos^2(2\theta) + \frac{3}{32}\sin^2(2\theta) \ge \frac{3}{32}$, while $\|P_\theta\|_\infty \le |\cos(2\theta)| + \frac12|\sin(2\theta)| \le \frac{\sqrt{5}}{2}$; hence $\int_0^1 |P_\theta|\,du \ge \frac{3}{16\sqrt{5}}$ and $c_{\min} \ge \frac{8}{C_{\mathrm{rib}}}\cdot\frac{3}{16\sqrt{5}} = \frac{3}{2\sqrt{5}\,C_{\mathrm{rib}}} > 0$.

Put $K_N := \lfloor \log_2(N/64) \rfloor \ge 6$. For $k \in \{5, \dots, K_N\}$, set $r_k := 2^{-k} > \varepsilon$ and $R_k := \mathbb T\times[-2^{-k-3},\, -2^{-k-4}]$ (pairwise disjoint strips of area $2^{-k-4}$ with $\sum_{k=5}^{K_N} |R_k| < \frac{1}{256}$). Define the measure-preserving map $S(u) := u + (2^{-k}, 0)$ on each $R_k$ and $S(u) := u$ on $\mathbb T^2\setminus\bigcup_{k=5}^{K_N} R_k$, and let $\mu_N := (\mathrm{id}, S)_\#\mathrm{Leb}$ ($\mu_{N, 1} = \mu_{N, 2} = \mathrm{Leb}$). Because $y_u \le -2^{-k-4} \le -\frac{4}{N} < -\frac{1}{N}$ on every $R_k$, both $u$ and $v = S(u)$ lie strictly inside $\{\tilde b_N \equiv 0\}$, so $X_t u \equiv u$, $X_t v \equiv v$, and $r_r \equiv r_k$ on $R_k$ (whence Triggers 1, 2, 4 never fire, and under Trigger 3' we have $\phi_{\mathrm{ramp}}(|\Delta_\parallel^{(\omega)}|/r_k) \le \phi_{\mathrm{ramp}}(1) = 0$, giving $m_{\mathrm{hyb}}' \equiv 0$ on $\operatorname{supp}(\mu_N)$). For every $u \in R_k$ and every $\omega \in S^1$, $T_s^{(\omega)}(u, v) \supset B_{r_k/4}(u)$ and $|T_s^{(\omega)}(u, v)| = \frac12 r_k(|\Delta_\parallel^{(\omega)}| + \frac12 r_k) \le \frac34 r_k^2$. Every ribbon point $(x, y) \in \operatorname{supp}(\tilde b_N)$ has $y \in (-\frac{1}{N}, \frac{2}{N}) \subset (-2^{-k-6}, 2^{-k-5})$, so $|y - y_u| \le 2^{-k-3} + 2^{-k-5} = \frac{5}{32} r_k$; thus for all $|x - x_u| \le \frac{3}{16} r_k$, $(x - x_u)^2 + (y - y_u)^2 \le \frac{61}{1024} r_k^2 < (\frac{r_k}{4})^2$. Hence $B_{r_k/4}(u)$ contains the full ribbon over an $x$-interval of length $\frac38 r_k$, containing at least $\lfloor \frac38 N r_k \rfloor \ge \frac14 N r_k$ complete periods (as $N r_k \ge 64$). Each period contributes $\ge c_{\min}/N$ to $\iint |\partial_\omega(\tilde b_N\cdot\omega)|$, so $\gamma_\omega(s, u, v) \ge \frac{c_{\min} r_k / 4}{3 r_k^2 / 4} = \frac{c_{\min}}{3} 2^k$ uniformly in $\omega \in S^1$ and $s \in [0, 1]$. Thus original Trigger 3 resets at least $\lfloor \frac{c_{\min}}{3} 2^k \rfloor \ge \frac{c_{\min}}{3} 2^k - 1$ times on $R_k$, and summing $2^{-k-4}(\frac{c_{\min}}{3} 2^k - 1)$ over $k = 5, \dots, K_N$ proves (15.7).

**Part 2.**
- *(a)* Because $\phi_{\mathrm{ramp}}$ is continuous, $(\omega, s) \mapsto \phi_{\mathrm{ramp}}(|\Delta_\parallel^{(\omega)}(s)|/r_r)\gamma_\omega(s, u, v)$ is jointly continuous on $S^1\times[\tau_r', 1]$, so lower semicontinuity of $\omega \mapsto \tau_\omega'^{(r)}$, Borel measurability of $\tau_{r+1}'$, $\tau_{r+1}' - \tau_r' \ge \frac{1}{20 M_b}$, and $\iint(m_{\mathrm{turn}}' + m_{\mathrm{cap}}')\,d\mu \le 1 + 20 A$ follow verbatim from Theorem 14.2 Part 1(a)–(b) (at $\omega_0 \parallel \Delta(\tau_r')$, Trigger 3' remains identically $0$ while $|\Delta(t)| \le \frac32 r_r$, requiring $\ge \frac{\log(3/2)}{M_b} > \frac{1}{20 M_b}$). For (15.8), let $r$ be counted in $m_{\mathrm{trans+tube}}'$, pick $\omega_{n_j} \to \omega_*$ with $\tau_{\omega_{n_j}}' \uparrow \tau_{r+1}'$; for all large $j$, Triggers 2 and 4 do not hold at $\tau_{\omega_{n_j}}'$, so either $|\Delta_\perp^{(\omega_{n_j})}(\tau_{\omega_{n_j}}')| = 2 r_r$ or Trigger 3' reaches $1$ for the first time at $\tau_{\omega_{n_j}}'$, forcing the integrand to be nonzero in every left neighborhood of $\tau_{\omega_{n_j}}'$ and hence $|\Delta_\parallel^{(\omega_{n_j})}(\tau_{\omega_{n_j}}')| \ge \frac32 r_r$. Thus $|\Delta(\tau_{\omega_{n_j}}')| \ge \frac32 r_r$; passing to $j \to \infty$ gives $r_{r+1} \ge |\Delta(\tau_{r+1}')| \ge \frac32 r_r$.
- *(b)* Pass to a limit direction $\omega_* \in S^1$ as in Theorem 14.2 Part 1(c), so $|\Delta_\perp^{(\omega_*)}| \le 2 r_r$, $d \le \frac18$, and $\int_{\tau_r'}^{\tau_{r+1}'} \phi_{\mathrm{ramp}}(L(s)/r_r)\gamma_{\omega_*}(s)\,ds \le 1$ on $[\tau_r', \tau_{r+1}']$ ($L(s) := |\Delta_\parallel^{(\omega_*)}(s)|$). If $L(\tau_{r+1}') \le 2 r_r$, then $|\Delta(\tau_{r+1}')| \le L(\tau_{r+1}') + |\Delta_\perp^{(\omega_*)}(\tau_{r+1}')| \le 4 r_r < 700\,r_r(1 + \mathcal R_*)$. Otherwise $L(\tau_{r+1}') > 2 r_r$; set $t_* := \sup\{t \in [\tau_r', \tau_{r+1}'] : L(t) \le 2 r_r\} \in [\tau_r', \tau_{r+1}')$. Then $L(t_*) = 2 r_r$, so $y(t_*) = \frac{L(t_*) + \frac12 r_r}{r_r} = \frac52$, while $L(s) \ge 2 r_r$ on $[t_*, \tau_{r+1}']$ implies $\phi_{\mathrm{ramp}}(L(s)/r_r) \equiv 1$ on $[t_*, \tau_{r+1}']$, whence $\int_{t_*}^{\tau_{r+1}'} \gamma_{\omega_*}(s)\,ds \le 1$. Applying Gronwall on $[t_*, \tau_{r+1}']$ to the exact differential inequality $|y'| \le 256(R_{2^{-(k-1)}}(X_t u) + R_{2^{-(k-1)}}(X_t v)) + \gamma_{\omega_*} y$ of Theorem 14.2 Part 1(c) gives $y(\tau_{r+1}') \le e(\frac52 + 256\,\mathcal R_*)$, so $|\Delta(\tau_{r+1}')| \le r_r(y(\tau_{r+1}') - \frac12) + 2 r_r \le r_r(\frac52 e + \frac32 + 256 e\,\mathcal R_*) < 700\,r_r(1 + \mathcal R_*)$ (since $\frac52 e + \frac32 < 8.30$ and $256 e < 695.9$).
- *(c)* Identical to Theorem 14.2 Part 2 using the same constant $700$ and turning/cap budget $1 + 20 A$. $\square$

*Audit of the Zigzag Ribbon flow $\tilde b_N$ for `(S1)` and $o(L/\log L)$ mixing:* The zigzag ribbon $\tilde b_N$ violates **only** the un-gated reset count of Theorem 14.2 and does **not** violate `(S1)` itself: under the $2$-bi-Lipschitz area-preserving shear $\Phi_N(x, y) := (x,\, y - \frac{1}{2\pi N}\sin(2\pi N x))$ ($\frac12 d(u, v) \le d(\Phi_N u, \Phi_N v) \le 2 d(u, v)$ for all $N \ge 1$), the flow of $\tilde b_N$ is conjugate to the pure horizontal shear $(x, \tilde y) \mapsto (x - C_{\mathrm{rib}}^{-1} F'(N\tilde y) t,\, \tilde y)$ of variation $\le 1$ (since $|F''(\eta)| = |M_{12}| \le |M|_F$), so **every** coupling $\mu$ with $\mu_1, \mu_2 \le \mathrm{Leb}$, every $\varepsilon > 0$, and every $N \ge 1$ satisfies $E_\varepsilon(\mu, X_1) \le \log 4 + \int_{\mathbb T}\log(1 + 2 M_{\mathbb T}(h')) \le \log 4 + \log 5 + 4\log\frac54 < 4$ (uniformly bounded, with no $\log L$ or $N$ growth). Moreover, $X_1 = \mathrm{id}$ outside a single ribbon of area $\frac{1}{N}$ (and $E_\varepsilon(\mu_N, X_1) \equiv 0$), so $\tilde b_N$ produces no mixing at all and confirms that (15.7) was strictly an artifact of un-gated Trigger 3.

---

### 15.3 Numerical Verification of Section 15 [NUMERICAL — 2026-11-27 01:36 EST]

Verified in `scripts/test_sec15_subregime2d.c` and `scripts/test_sec15_hcouple_audit.c` (`clang -O2 -Wall -Wextra -Werror -lm`, zero warnings, 100% `PASS`):
1. **Theorem 15.1 (`test_sec15_subregime2d.c`, 3/3 `PASS`):**
   - *Dyadic cost-time sums (`Test 1`):* Part 1 `153.74 < 164`, Part 2 `429.63 < 430`, Part 3 `300.82 < 301` per unit-cost block (after applying the unrolling factor $(\frac32)^2$ on $\mathbb T^2$ per `referee.md` Entry 30 item 117) (`PASS`).
   - *Sub-regime 2D & tiled flows (`Test 2 & 3`, $2 M = 16$ epochs, $96\times 96$ grid):* Across `MultiSpeedRide`, `HardTimeSepRide`, `4x4TiledTimeSep` (exact $b_4$ symmetry, where $N_x\times N_y$ automatically refined from $49\times 49$ to $198\times 199$), and `TwoScaleNested` at $\delta \in \{0.02, 0.04\}$ ($A \in [0.038, 0.090]$), all bounds (15.1), (15.3), (15.5) held cleanly; the combined residual failing global low-drift and Theorem 15.1 Parts 1–3 was `0.00000` on 7 of 8 runs (and `0.00065` on `HardTimeSepRide` at $A = 0.0896$), with $|\Omega_{\mathrm{Lag}}|/(A_V A_H) \in [5.63, 14.82]$ throughout (`PASS`).
2. **Theorem 15.2 & Full `refs/sweeping-parallel-bands.tex` Audit (`test_sec15_hcouple_audit.c`, 4/4 `PASS`):**
   - *`Test 1` ($C^\infty$ Zigzag Ribbon Counterexample):* Exact $N$-independent unnormalized cost $C_{\mathrm{rib}} = 28.41145$, exact $\min_\omega$ unit-cost ribbon density $c_{\min} = 0.20496$; direct prime-grid tube quadrature at $N = 2048$ gave $\min_\omega \gamma_\omega = 3.6203 \ge 2.1862$ ($k = 5$) and $6.8603 \ge 4.3724$ ($k = 6$); evaluating the proved analytic lower bound (15.7) gave linear growth at slope $0.00427/\text{bit}$ (`0.0117 -> 0.1736 -> 0.8141 -> 1.6681` for $N = 2^{12}, 2^{50}, 2^{200}, 2^{400}$), while ramp-gated Trigger 3' gave $\mathbb E[m_{\mathrm{trans+tube}}'] = 0.0000$ (`PASS`).
   - *`Test 2` (Trotterized $\pm 45^\circ$ hyperbolic saddle, $M = 4$):* Total stretch `54.49`, ramp-gated `m_hyb' = 2`, `max_seg = 4.744 < 700` (`PASS`).
   - *`Test 3` (Single smooth $H_p$ quarter turn, $p \in \{4, 16, 64\}$, 24 interior/miter/cutoff/exterior pairs):* `avg m_trans+tube' = 0.00`, `max m_trans+tube' = 0` across all $p$ (`PASS`).
   - *`Test 4` (Full smooth `refs/sweeping-parallel-bands.tex` flow, $B = 4, J = 2$, $2196$ smooth shear & $H_p$-turn steps, 96 multi-scale Halton + exact stripe-boundary mixing pairs):* At $p = 4$ ($A \approx 354.8$): `avg m_turn = 130.02`, `avg m_trans+tube' = 0.000` (`ratio/A = 0.00000`, `max_tr = 0`); at $p = 16$ ($A \approx 437.9$): `avg m_turn = 54.08`, `avg m_trans+tube' = 0.052` (`ratio/A = 0.00012`, `max_tr = 1`) (`PASS`).

---

## 16. Pointwise Tile-Relative `(LRS)` Upgrade, Disproof of Unsigned Ramp-Gated `(H-COUPLE')`, and Exact Signed Tube-End Coupling `(H-COUPLE-END)` (2026-11-27 02:06 EST)

Attacking the two remaining gaps of Section 15 yields two sharp structural results:
1. **Pointwise Tile-Relative Upgrade for `(LRS)` (Theorem 16.1 `[PROVED]`):** Theorem 15.1 Part 1 upgrades **with zero loss in constant $2304$** from the tile-TV threshold $a_V(i), a_H(j)$ to the strictly smaller **pointwise tile-relative displacement** $\delta_V(z), \delta_H(z)$ (killing all dense multi-bump plateau-nested flows where $a_V(i), a_H(j) \gg r, D$ while $\delta_V(z), \delta_H(z) \le r, D$), alongside an exact fiber-mass conservation bound $\int_{I_0} \Phi_v(t, x)\,dx \le (|I_0| + A_H) A_H$ and the steep-strip obstruction showing why naive $L^\infty$ bounds on $\Phi_v$ fail.
2. **Disproof of Unsigned Ramp-Gated `(H-COUPLE')` and Exact Signed Tube-End Repair `(H-COUPLE-END)` (Theorem 16.2 `[PROVED]`):** Strict geometric expansion $r_{r+1} \ge \frac32 r_r$ is **not** sufficient to salvage an unsigned tube average $\gamma_\omega$:
   - *Part 1* constructs a unit-$L^1$ Z-order quadtree sweeping point mass $f_K$ with $\int m(u)\,du = \frac34(K - 3) \to \infty$ across strictly expanding disjoint-time ball scales ($r_{j+1} \ge 2 r_j$).
   - *Part 2* translates this mechanism into an explicit smooth divergence-free flow (**modified `refs/sweeping-parallel-bands.tex` + a moving vertical $C^\infty$ zigzag ribbon riding the sweep front $x = t$**, total cost $O(n)$), **rigorously disproving `(H-COUPLE')`** by producing a unit-cost flow ($\operatorname{cost}(b_*) \le 1$) with $\iint m_{\mathrm{trans+tube}}'(b_*)\,d\mu_* \ge c_*\log n \to \infty$ (while the flow itself obeys `(S1)` and mixes only at the sharp rate $O(L/\log L)$).
   - *Part 3* identifies the exact root cause — putting $|\cdot|$ inside $\int_0^L \partial_\omega(b\cdot\omega)\,d\xi$ destroyed exact cancellation across compactly supported ribbons in the gap — and replaces $\gamma_\omega$ by the **signed tube-end rate** $\gamma_\omega^{\mathrm{end}}$, which acts as a divergence-free scale-$r_r$ band-pass transverse-flux filter, preserves the **exact same** Gronwall constant $700$ and strict expansion $r_{r+1} \ge \frac32 r_r$, vanishes identically ($\gamma_{e_2}^{\mathrm{end}} \equiv 0$, $m_{\mathrm{trans+tube}}^{\mathrm{end}} \equiv 0$) on both zigzag-ribbon counterexamples, catches the Trotterized $\pm 45^\circ$ saddle, and passes the full 2196-step smooth `refs/sweeping-parallel-bands.tex` audit.

---

### 16.1 Pointwise Tile-Relative Comoving Localization and Eulerian Fiber-Mass Structure [PROVED — 2026-11-27 02:06 EST]

Retain the notation of §15.1 in the mean-zero comoving frame on $I = [a, b]$ ($A = A_V + A_H \le \frac18$, $d_1, d_2 > 0$, tiles $Q_{i, j} = [i h_x, (i+1)h_x)\times[j h_y, (j+1)h_y)$ with corner $z_{i, j} = (i h_x, j h_y)$ and reference displacements $\bar x_{i, j}(t) := \widehat X_{t, a, 1}(z_{i, j}) - i h_x$, $\bar y_{i, j}(t) := \widehat X_{t, a, 2}(z_{i, j}) - j h_y$). For each $z \in Q_{i, j}$, define the **pointwise tile-relative displacements**
$$
\delta_V(z) \ :=\ \sup_{t \in I} \big|\widehat X_{t, a, 2}(z) - (z_2 + \bar y_{i, j}(t))\big|,
\qquad
\delta_H(z) \ :=\ \sup_{t \in I} \big|\widehat X_{t, a, 1}(z) - (z_1 + \bar x_{i, j}(t))\big|.
$$
Note that $\delta_V(z) \le \int_I \operatorname{osc}_{\widetilde I_i} g_V(s, \cdot)\,ds \le a_V(i)$ and $\delta_H(z) \le \int_I \operatorname{osc}_{\widetilde J_j} g_H(s, \cdot)\,ds \le a_H(j)$ pointwise on $Q_{i, j}$, with arbitrarily large gap whenever many small bumps of height $\epsilon$ sit inside $\widetilde I_i$ or $\widetilde J_j$.

**Theorem 16.1 (Pointwise tile-relative localization and local fiber-mass conservation).**
1. *(Pointwise upgrade of Theorem 15.1 Part 1 — exact same constant $2304$)* *Define the strictly larger set*
   $$
   \Omega_{\mathrm{Lag}}^{\mathrm{pt\text{-}tile}}(b|_I)
   \ :=\ \bigcup_{i=0}^{N_x - 1}\bigcup_{j=0}^{N_y - 1}\Big\{z \in Q_{i, j} : \exists\, r, D \in (0, \tfrac12],\ D \le 2\mathcal G_{H, I}(z; r),\ r \le 2\mathcal G_{V, I}(z; D),\ V_{1, I}(z) > D,\ V_{2, I}(z) > r,\ \big(r \ge \delta_V(z) \text{ or } D \ge \delta_H(z)\big)\Big\}.
   $$
   *Then for every $A(I) \le \frac18$ with $d_1(I), d_2(I) > 0$,*
   $$
   \big|\Omega_{\mathrm{Lag}}^{\mathrm{pt\text{-}tile}}(b|_I)\big|
   \ \le\ 2304\,A_V A_H\left(1 + \log^+\!\frac{1}{1152\,A_V A_H}\right),
   \qquad
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}^{\mathrm{pt\text{-}tile}}(u, v)\,d\mu(u, v) \ \le\ 164 + 165\,A.
   \tag{16.1}
   $$
2. *(Eulerian Lagrangian-derivative fiber-mass conservation and steep-strip obstruction)* *Let $W_t(z) := \min(1, \int_a^t |g_H'(s, X_{s, a, 2}(z))|\,ds)$, $U_t(z) := \min(1, \int_a^t |g_V'(s, X_{s, a, 1}(z))|\,ds)$, and push forward to Eulerian coordinates $v(t, w) := W_t(X_{t, a}^{-1} w)$, $u(t, w) := U_t(X_{t, a}^{-1} w)$, with vertical fiber integral $\Phi_v(t, x) := \int_{\mathbb T} v(t, x, y)\,dy$.*
   - *(a)* *For every $t \in I$ and every interval $I_0 \subset \mathbb T$ (in the mean-zero comoving frame, $A_H \le \frac12$),*
     $$
     \int_{I_0} \Phi_v(t, x)\,dx \ \le\ \big(|I_0| + A_H\big)\,A_H.
     \tag{16.2}
     $$
   - *(b)* *Conversely, for every small $\delta = \frac{1}{N} \in (0, \frac18]$ ($N \in \mathbb N$), there exists a 3-epoch pure $S_V + S_H$ flow $b_\delta$ with $A_V = 2\delta$ and $A_H \le 4\delta$ such that $\Phi_v(1, x) \ge 1 - 2\delta$ on $[0, \delta^3]$ (and $\Phi_v(1, x) = 1$ after widening Epoch 1's strips to $3\delta^2$ with $A_H \le 8\delta$, killing naive $L^\infty$-fiber bounds on $\frac{d}{dt}\iint u v$), while $\int_{\mathbb T} \Phi_v(1, x)^2\,dx \le 18\delta^2$ (resp. $66\delta^2$ when widened) and $|\{U_1 = V_1 = 1\}| \le 2\delta^3 \ll A_V A_H$.*

*Proof.*
**Part 1.** Fix $(i, j)$ and $z = (z_1, z_2) \in Q_{i, j}$ with $V_{1, I}(z) > D$, $V_{2, I}(z) > r$, and $r \ge \delta_V(z)$ (the case $D \ge \delta_H(z)$ is symmetric). In Steps 1–2 of the proof of Theorem 15.1 Part 1, the bound $a_V(i)$ was used **solely** at the single point $z$ to deduce $|\widehat X_{t, a, 2}(z) - (z_2 + \bar y_{i, j}(t))| \le r$ for all $t \in I$ — which is literally the hypothesis $\delta_V(z) \le r$. Since $\bar y_{i, j}(t)$, $\tilde f_{H, i, j}$, and $\tilde f_{V, i, j, z_2}$ depend only on $(i, j)$ and $z_2$ (never on $a_V(i)$), the identical pointwise inequality $M_{\mathbb R}(\tilde f_{H, i, j})(z_2)\,M_{\mathbb R}(\tilde f_{V, i, j, z_2})(z_1) \ge \frac{1}{48}$ holds on the $r \ge \delta_V(z)$ subset of $Q_{i, j}$. Weak-$(1, 1)$ integration, Jensen's inequality, and the dyadic sum of Theorem 15.1 Part 1 therefore yield (16.1) verbatim.

**Part 2.** *(a)* For any $z \in \mathbb T^2$ with $X_{t, a, 1}(z) \in I_0$ and any $s \in [a, t]$, $d_{\mathbb T}(X_{s, a, 1}(z), X_{t, a, 1}(z)) \le \int_s^t \|g_H(\tau)\|_\infty\,d\tau \le \frac12 A_H$, so $X_{s, a}(z) \in I_0^{(A_H/2)}\times\mathbb T$ (whose $x$-measure is $\le |I_0| + A_H$). By area preservation of $X_{t, a}$ and $X_{s, a}$ and Tonelli's theorem,
$$
\int_{I_0} \Phi_v(t, x)\,dx
\ =\ \iint_{\{X_{t, a, 1}(z) \in I_0\}} W_t(z)\,dz
\ \le\ \int_a^t \iint_{\{X_{s, a, 1}(z) \in I_0^{(A_H/2)}\}} |g_H'(s, X_{s, a, 2}(z))|\,dz\,ds
\ \le\ \big(|I_0| + A_H\big)\,A_H.
$$
*(b)* Let $N = 1/\delta \ge 8$:
- Epoch 1 ($H_1$): $g_H^{(1)}(y)$ is a smooth $N$-bump profile with $|(g_H^{(1)})'| \ge 1$ on $\bigcup_{j=0}^{N-1} [j\delta, j\delta + \delta^2]$ and total variation $\le 2\delta$ (creating $v = 1$ on $S_0 := \mathbb T\times\bigcup_{j=0}^{N-1} [j\delta, j\delta + \delta^2]$, area $\delta$).
- Epoch 2 ($V_1$): $g_V^{(1)}(x)$ rises linearly with slope $1/\delta$ from $0$ to $\delta$ on $[0, \delta^2]$ and returns smoothly to $0$ on $[\delta^2, 2\delta^2]$ (cost $A_V = 2\delta$), shearing $S_0 \cap ([0, \delta^2]\times\mathbb T)$ into $N$ steep strips $x - \delta(y - j\delta) \in [-\delta^3, 0]$ of slope $1/\delta$ spanning $y \in [j\delta, (j+1)\delta]$.
- Epoch 3 ($H_2$): $g_H^{(2)}(y)$ is a smooth $N$-tooth sawtooth equal to $-\delta(y - j\delta)$ on $[j\delta + \delta^2, (j+1)\delta - \delta^2]$ (cost $2 N\delta^2 = 2\delta$, total $A_H \le 4\delta$), aligning the $N$ steep strips onto $x \in [0, \delta^3]$ for $y \in \bigcup_{j=0}^{N-1} [j\delta + \delta^2, (j+1)\delta - \delta^2]$ (so $\Phi_v(1, x) \ge 1 - 2\delta$, or $= 1$ after widening Epoch 1's strips to $3\delta^2$ with total $A_H \le 8\delta$). Because every fiber $x \notin [0, 2\delta^2]$ is untouched by $V_1$ and satisfies $\Phi_v(1, x) \le \int_{\mathbb T}(|(g_H^{(1)})'| + |(g_H^{(2)})'|)\,dy \le A_H \le 4\delta$ (resp. $8\delta$), while $[0, 2\delta^2]$ has measure $2\delta^2$ with $\Phi_v \le 1$, we obtain $\int_{\mathbb T}\Phi_v(1, x)^2\,dx \le A_H^2 + 2\delta^2 \le 18\delta^2$ (resp. $66\delta^2$), and $|\{U_1 = V_1 = 1\}| \le 2\delta^3$. $\square$

---

### 16.2 Disproof of Unsigned Ramp-Gated `(H-COUPLE')` and Exact Signed Tube-End Coupling `(H-COUPLE-END)` [PROVED — 2026-11-27 02:06 EST]

In §15.2 we proved that gating Trigger 3 by $\phi_{\mathrm{ramp}}(|\Delta_\parallel^{(\omega)}|/r_r)$ kills the static Zigzag Ribbon counterexample and forces strict geometric expansion $r_{r+1} \ge \frac32 r_r$ on every reset in $m_{\mathrm{trans+tube}}'$. We now prove that **even with strict geometric expansion $r_{r+1} \ge \frac32 r_r$**, the unsigned tube-average hypothesis `(H-COUPLE')` is **still false** on unit-cost smooth divergence-free flows, and we give the exact **signed tube-end** repair `(H-COUPLE-END)`.

**Definition (Signed Tube-End Ramp-Gated Hybrid Reset Partition $\tau_r^{\mathrm{end}}$).** For a smooth divergence-free flow $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$, segment starting scale $r_r := d_\varepsilon(X_{\tau_r^{\mathrm{end}}} u, X_{\tau_r^{\mathrm{end}}} v) < \frac{1}{16}$, and $\omega \in S^1$, define for $s \in [\tau_r^{\mathrm{end}}, 1]$ (while $d(X_s u, X_s v) < \frac18$) the endpoint squares $q_u(\eta, \sigma) := X_s u + \eta\omega + \sigma\omega^\perp$ and $q_v(\eta, \sigma) := q_u(\eta, \sigma) + \Delta_\parallel^{(\omega)}(s)\,\omega$ for $(\eta, \sigma) \in [-\frac14 r_r, \frac14 r_r]^2$, and the **signed tube-end difference rate**
$$
\gamma_\omega^{\mathrm{end}}(s, u, v)
\ :=\ \frac{1}{|\Delta_\parallel^{(\omega)}(s)| + \frac12 r_r}\left|\frac{4}{r_r^2}\iint_{[-\frac14 r_r, \frac14 r_r]^2} \big(b(s, q_v(\eta, \sigma)) - b(s, q_u(\eta, \sigma))\big)\cdot\omega\,d\eta\,d\sigma\right|.
\tag{16.3}
$$
In the recursion of §15.2, replace Trigger 3' by **Trigger 3$^{\mathrm{end}}$**:
$$
\int_{\tau_r^{\mathrm{end}}}^t \phi_{\mathrm{ramp}}\!\left(\frac{|\Delta_\parallel^{(\omega)}(s)|}{r_r}\right)\gamma_\omega^{\mathrm{end}}(s, u, v)\,ds \ \ge\ 1,
$$
keeping Triggers 1, 2, 4 unchanged and setting $\tau_{r+1}^{\mathrm{end}}(u, v) := \sup_{\omega \in \mathcal D_{S^1}} \tau_\omega^{\mathrm{end}, (r)}(u, v)$ and $m_{\mathrm{hyb}}^{\mathrm{end}} = m_{\mathrm{turn}}^{\mathrm{end}} + m_{\mathrm{cap}}^{\mathrm{end}} + m_{\mathrm{trans+tube}}^{\mathrm{end}}$.

**Theorem 16.2 (Z-order maximal obstruction, $\Omega(\log L)$ disproof of `(H-COUPLE')`, and exact signed coupling `(H-COUPLE-END)`).**
1. *(Abstract multi-scale disjoint-time maximal obstruction)* *For every integer $K \ge 4$, there exists a nonnegative function $f_K \in L^1([0, 1]\times\mathbb T^2)$ with $\int_0^1\iint_{\mathbb T^2} f_K(t, \zeta)\,d\zeta\,dt = 1$ such that for a.e. $u \in \mathbb T^2$ there are $m(u)$ disjoint, chronologically ordered time intervals $I_1(u) < I_2(u) < \cdots < I_{m(u)}(u) \subset [0, 1]$ and strictly expanding radii $r_1(u) < \cdots < r_{m(u)}(u) \le \frac{1}{16}$ obeying $r_{j+1}(u) \ge 2 r_j(u)$ and*
   $$
   \int_{I_j(u)} \frac{1}{r_j(u)^2}\iint_{B_{5 r_j(u)}(u)} f_K(t, \zeta)\,d\zeta\,dt \ =\ 1 \qquad (1 \le j \le m(u)),
   \qquad
   \int_{\mathbb T^2} m(u)\,du \ =\ \frac34\,(K - 3) \ \longrightarrow\ +\infty.
   \tag{16.4}
   $$
2. *(Disproof of unsigned ramp-gated `(H-COUPLE')` on unit-cost smooth divergence-free flows)* *There exist absolute constants $c_*, C_3 > 0$ such that for every integer $n \ge 8$, modifying `refs/sweeping-parallel-bands.tex` with $B = 64 n$, $J = n$, $h = B^{-J}$, $P_I = [e + 9\ell, e + \frac{19}{2}\ell)\times\mathbb T$, and adding a simultaneous moving vertical $C^\infty$ zigzag ribbon $b_{\mathrm{rib}}^{(k)}$ at $x = t$ on each shear step $S_t$ ($N \ge 10^4 B^J$) yields a smooth divergence-free flow $b_n \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with $\operatorname{cost}(b_n) \le C_3 n$ and a unit-cost time slice $b_{*, n} := b_n|_{[s_{k_*}, s_{k_*+1}]}$ (reparametrized to $[0, 1]$, $\operatorname{cost}(b_{*, n}) \le 1$) together with a coupling $\mu_{*, n}$ ($\mu_{*, n, 1}, \mu_{*, n, 2} \le \mathrm{Leb}$) such that for every $\varepsilon \in (0, h)$:*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+tube}}'\big(b_{*, n};\, u, v\big)\,d\mu_{*, n}(u, v)
   \ \ge\ c_*\,\log n \ \longrightarrow\ +\infty \qquad (n \to \infty).
   \tag{16.5}
   $$
   *By contrast, on every active doubling interval $(t_1(I_j), t_2(I_j))$ of $b_n$ (off the error preimage of area $< \frac{1}{50}$), the signed tube-end rate at $\omega = e_2$ vanishes **identically**: $\gamma_{e_2}^{\mathrm{end}}(s, u, v) \equiv 0$, so $b_{\mathrm{rib}}$ induces **zero** resets in $m_{\mathrm{trans+tube}}^{\mathrm{end}}$.*
3. *(Exact Signed Tube-End Coupling Theorem — repairs Theorem 15.2 with zero constant loss)* *For every smooth divergence-free flow $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ of cost $A$, every $\varepsilon \in (0, \frac{1}{16})$, and every $\mu$ with $\mu_1, \mu_2 \le \mathrm{Leb}$:*
   - *(a) Transverse-Flux Identity:* *By $\operatorname{div} b = 0$,*
     $$
     \gamma_\omega^{\mathrm{end}}(s, u, v)
     \ =\ \frac{4}{r_r^2(|\Delta_\parallel^{(\omega)}(s)| + \frac12 r_r)}\left|\int_{-\frac14 r_r}^{\frac14 r_r}\int_0^{\Delta_\parallel^{(\omega)}(s)} \Big(b(s, q_u(\eta, \tfrac14 r_r) + \xi\omega) - b(s, q_u(\eta, -\tfrac14 r_r) + \xi\omega)\Big)\cdot\omega^\perp\,d\xi\,d\eta\right|
     \ \le\ \gamma_\omega(s, u, v).
     \tag{16.6}
     $$
   - *(b)* *$\omega \mapsto \tau_\omega^{\mathrm{end}, (r)}$ is lower semicontinuous, $\tau_{r+1}^{\mathrm{end}}$ is Borel measurable, $\tau_{r+1}^{\mathrm{end}} - \tau_r^{\mathrm{end}} \ge \frac{1}{20\|D_x b\|_{L^\infty}}$, $\iint(m_{\mathrm{turn}}^{\mathrm{end}} + m_{\mathrm{cap}}^{\mathrm{end}})\,d\mu \le 1 + 20\,A$, every reset in $m_{\mathrm{trans+tube}}^{\mathrm{end}}$ obeys strict geometric expansion $r_{r+1} \ge \frac32 r_r$, and every segment obeys the **exact same** linear Riesz-maximal Gronwall bound (14.7) with constant $700$: $\frac{d_\varepsilon(X_{\tau_{r+1}^{\mathrm{end}}} u, X_{\tau_{r+1}^{\mathrm{end}}} v)}{d_\varepsilon(X_{\tau_r^{\mathrm{end}}} u, X_{\tau_r^{\mathrm{end}}} v)} < 700(1 + \mathcal R_*(u, v, r))$.*
   - *(c)* *If every unit-cost smooth divergence-free flow ($\operatorname{cost}(b) \le 1$) obeys*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+tube}}^{\mathrm{end}}(u, v)\,d\mu(u, v) \ \le\ C_{\mathrm{hyb}}^{\mathrm{end}},
     \tag{H-COUPLE-END}
     $$
     *then full `(S1)` (eq. 14.8) and the sharp lower bound $\operatorname{cost}(b) \ge \frac{L}{6.7\cdot 10^7(22 + C_{\mathrm{hyb}}^{\mathrm{end}})(1 + \log L)}$ (eq. 14.9) hold for all smooth divergence-free flows.*

*Proof.*
**Part 1.** Partition $[0, 1)^2$ into $4^K$ dyadic squares $Q_1, \dots, Q_{4^K}$ of side $2^{-K}$ listed in recursive Z-order (quadtree order), so every level-$\ell$ dyadic square $Q^{(\ell)}$ ($0 \le \ell \le K$, side $2^{-\ell}$) corresponds to a contiguous time block $J(Q^{(\ell)}) \subset [0, 1)$ of length $4^{-\ell}$, subdivided chronologically into its four child quadrant blocks $0, 1, 2, 3$ of length $4^{-(\ell + 1)}$ each. On each slot $T_i := [(i - 1) 4^{-K}, i 4^{-K})$, set $f_K(t, \zeta) := |B_{2^{-K-2}}(c_i)|^{-1}\mathbf 1_{B_{2^{-K-2}}(c_i)}(\zeta)$, where $c_i$ is the center of $Q_i$; then $\int_0^1\iint f_K = \sum_{i=1}^{4^K} 4^{-K} = 1$.

For any $u \in [0, 1)^2$, let $Q^{(K)}(u) \subset \cdots \subset Q^{(3)}(u)$ be the nested dyadic squares containing $u$, and let $L(u) := \{\ell \in \{4, \dots, K\} : u \text{ lies in child } 0, 1, \text{ or } 2 \text{ of } Q^{(\ell - 1)}(u)\}$. For each $\ell \in L(u)$, let $I_\ell(u)$ be the time block of child $3$ of $Q^{(\ell - 1)}(u)$ (length $4^{-\ell}$). If $\ell_1 > \ell_2$ both lie in $L(u)$, then $I_{\ell_1}(u) \subset J(Q^{(\ell_1 - 1)}(u)) \subset J(Q^{(\ell_2)}(u))$, whereas $I_{\ell_2}(u)$ lies strictly after $J(Q^{(\ell_2)}(u))$ inside $J(Q^{(\ell_2 - 1)}(u))$. Ordering $L(u)$ from largest $\ell$ down to smallest $\ell$ thus yields pairwise disjoint, chronologically ordered intervals $I_{\ell_1}(u) < \cdots < I_{\ell_m}(u)$ with strictly expanding radii $r_j := 2^{-\ell_j} \le \frac{1}{16}$ ($r_{j+1} \ge 2 r_j$). For every $t \in I_\ell(u)$, $c_i \in Q^{(\ell - 1)}(u)$ (diameter $2\sqrt{2}\cdot 2^{-\ell}$), so $B_{2^{-K-2}}(c_i) \subset B_{(2\sqrt{2} + \frac14)2^{-\ell}}(u) \subset B_{5\cdot 2^{-\ell}}(u)$, giving $\int_{I_\ell(u)} 4^\ell \iint_{B_{5\cdot 2^{-\ell}}(u)} f_K\,d\zeta\,dt = 4^\ell\cdot 4^{-\ell} = 1$. Since $\mathbb P[\ell \in L(u)] = \frac34$ for each $\ell \in \{4, \dots, K\}$, linearity of expectation yields $\int_{\mathbb T^2} m(u)\,du = \frac34(K - 3)$, proving (16.4).

**Part 2.** Set $B := 64 n$, $J := n$ ($n \ge 8$), $h := B^{-J}$, $\tau := \frac{h}{4}$, and form the modified `refs/sweeping-parallel-bands.tex` composition $W_{\mathrm{mod}}$ using $P_I := [e + 9\ell, e + \frac{19}{2}\ell)\times\mathbb T$ for columns with $e \le 1 - 10\ell$ (keeping labels $t_1 = e + \frac{\ell}{4}$, $t_2 = e + \frac{3\ell}{4}$, and $T_{R_I}(\Delta)$ on the last $10$ columns). Every finer map of width $r \le \ell/B$ with label $s \in (t_1, t_2)$ is supported in $[s - 10 r, s + 10 r]\times\mathbb T \subset [e, e + \ell]\times\mathbb T$ (as $10 r \le \frac{10\ell}{512} < \frac{\ell}{4}$), hence strictly inside the gap $[e, e + 9\ell]\times\mathbb T$, so Lemma 1 of `refs/sweeping-parallel-bands.tex` holds verbatim. Realizing each $E_I$ by 4 half-turns of rectangles of width $\le 10\ell$ and height $\ell$ (cost $\le 100 C\ell^2$ per row) gives a smooth forward flow $g_{\mathrm{mod}}$ of cost $\le C_2 n$ agreeing with $W_{\mathrm{mod}}$ outside a set of area $< \frac{1}{100}$ (choosing total smooth error $\eta < \frac{1}{100}$ and shear smoothing width $\delta_{\mathrm{sh}} := \frac{1}{N}$).

Choose $N := \lceil 10^4 / \tau \rceil$ and $C_{\mathrm{amp}} := \frac{40}{c_{\min}}$ (where $c_{\min} > 0$ is the absolute constant of Theorem 15.2 Part 1). On each shear subinterval $I_k^{\mathrm{sh}}$ ($t = (k + \frac12)\tau$, $0 \le k < 1/\tau$, flat time weight $\dot\beta_k$ with $\int_{I_k^{\mathrm{sh}}} \dot\beta_k = 1$), add simultaneously the vertical $C^\infty$ zigzag ribbon
$$
b_{\mathrm{rib}}^{(k)}(s, x, y) \ :=\ \dot\beta_k(s)\,\frac{C_{\mathrm{amp}}\,B\tau}{C_{\mathrm{rib}}}\,\nabla^\perp\!\left(\frac{1}{N} F\!\Big(N(x - t) - \frac{1}{2\pi}\sin(2\pi N y)\Big)\right).
$$
Its cost on $I_k^{\mathrm{sh}}$ is $C_{\mathrm{amp}} B\tau$, so $\operatorname{cost}(b_{\mathrm{rib}}) = C_{\mathrm{amp}} B = 64 C_{\mathrm{amp}} n$ and $\operatorname{cost}(b_n) \le (C_2 + 64 C_{\mathrm{amp}}) n =: C_3 n$. Because $\operatorname{supp}(b_{\mathrm{rib}}^{(k)}) \subset (t - \frac{1}{N}, t + \frac{2}{N})\times\mathbb T$ has area $\frac{3}{N}$, area preservation bounds the union of preimages of all ribbon supports across all $k < 1/\tau$ by $\frac{3}{\tau N} < 10^{-3}$. Thus outside a single bad initial set $E_{\mathrm{err}}$ of area $< \frac{1}{50}$, trajectories of $b_n = g_{\mathrm{mod}} + b_{\mathrm{rib}}$ **never enter any ribbon support** or smooth cutoff error set and match $W_{\mathrm{mod}}$ pointwise at every map boundary.

Define the measure-preserving involution $S(x, y) := (x, y + \frac{h}{2})$ if $y\bmod h \in [0, \frac{h}{2})$ and $(x, y - \frac{h}{2})$ if $y\bmod h \in [\frac{h}{2}, h)$, and put $\mu := (\mathrm{id}, S)_\#\mathrm{Leb}$ ($\mu_1 = \mu_2 = \mathrm{Leb}$). Exclude from $u$ the union of: (i) $u \in E_{\mathrm{err}}$ or $S(u) \in E_{\mathrm{err}}$ (area $< \frac{1}{25}$); (ii) $x_0$ in the last $10$ columns of any width $j \in \{2, \dots, J - 2\}$ (area $< \sum_{j=2}^{J-2} 10\ell_j < \frac{20}{B^2} < \frac{1}{100}$); and (iii) $u$ or $S(u)$ landing within $2\ell_j$ of a multiple of $\frac{\ell_{j+1}}{2}$ right before $Q_{I_j}$ for any $j \in \{1, \dots, J - 2\}$ (preimage area $\le \sum_{j=1}^{J-2} 2\cdot\frac{8\ell_j}{\ell_{j+1}} < \frac{16 n}{64 n} = \frac14$). The remaining good set $G$ has area $> 0.70$. By induction on $j = 1, \dots, J - 2$, on $G$ right before $Q_{I_j}$, $u$ and $v = S(u)$ lie in the same column $I_j$ in the same or vertically adjacent $\ell_j$-squares (both inside the same stripe of $A_{\ell_{j+1}}$ or $A_{\ell_{j+1}}^c$, so rotated by the same sign under $Q_{I_j}$), one in $A_{\ell_j}$ and the other in $A_{\ell_j}^c$. Hence after $Q_{I_j}$ and $E_{I_j}$, one lies in $L_{I_j} = [e_j - \ell_j, e_j - \frac{\ell_j}{2})$ and the other in $P_{I_j} = [e_j + 9\ell_j, e_j + \frac{19}{2}\ell_j)$ with vertical offset $\le 2\ell_j$ and $9.5\ell_j \le d(X u, X v) < 11\ell_j$. For each $j \in \{2, \dots, J - 2\}$, the subset $G_j \subset G$ where $u \in L_{I_j}$ (and $v \in P_{I_j}$) has area $\ge \frac12 - 0.30 = 0.20$.

Fix $j \in \{2, \dots, J - 2\}$ and $u \in G_j$. During $(t_1(I_j), t_2(I_j))$, no finer map or ribbon touches $u$ or $v$, while the shears $S_t$ increase $L(t) := |\Delta_2(t)|$ monotonically from $\le 2\ell_j$ to $\ge \frac{B\ell_j}{2} - 2\ell_j > 31 n\ell_j$ (still $< \frac{1}{B} \ll \frac18$, so Trigger 4 never fires) in discrete steps of size $B\tau \le \frac{\ell_j}{4}$, while the horizontal offset $|\Delta_1(t)| \in [9.5\ell_j, 10.5\ell_j]$ stays constant. Partition $[0, 1]$ into $K := \lceil\operatorname{cost}(b_n)\rceil \le C_3 n$ unit-cost blocks $[s_k, s_{k+1}]$. Suppose $(t_1(I_j), t_2(I_j))$ contains **no** block endpoint $s_k$, so $(t_1(I_j), t_2(I_j)) \subset [s_k, s_{k+1}]$, and let $\tilde\tau_0 < \tilde\tau_1 < \cdots$ be the ramp-gated resets of $b_n|_{[s_k, s_{k+1}]}$ for $(X_{s_k} u, X_{s_k} v)$. Let $t_{\mathrm{start}} \in (t_1(I_j), t_2(I_j))$ be the first shear boundary with $L(t_{\mathrm{start}}) \ge 11\ell_j$, and let $\tilde r_0$ be the active reset scale at $t_{\mathrm{start}}$. Because $d(X_t u, X_t v) < \sqrt{(11.25\ell_j)^2 + (10.5\ell_j)^2} < 16\ell_j$ on $[t_1(I_j), t_{\mathrm{start}}]$ (and if $s_k < t_1(I_j)$, $E_{I_j}$ already fired Trigger 2 at $v$ with $r < 11\ell_j$), we have $\tilde r_0 < 16\ell_j$. Now apply the forcing-chain argument inductively: whenever a reset scale $\tilde r \ge 11\ell_j$ is active at a time $t_a \in [t_{\mathrm{start}}, t_2(I_j))$ with $4\tilde r \le 31 n\ell_j$ and $L(t_a) \le 3\tilde r$, consider the subinterval where $L(t) \in [3\tilde r, 4\tilde r]$ (if no reset has already fired between $t_a$ and the exit of $[3\tilde r, 4\tilde r]$). On $\{L \in [3\tilde r, 4\tilde r]\}$, every $\omega \in S^1$ obeying Trigger 1 ($|\Delta_\perp^{(\omega)}| < 2\tilde r$) satisfies $|\Delta_\parallel^{(\omega)}| > \sqrt{5}\tilde r > 2\tilde r$, so $\phi_{\mathrm{ramp}}(|\Delta_\parallel^{(\omega)}|/\tilde r) \equiv 1$, $|T_s^{(\omega)}| \le \frac{11}{4}\tilde r^2$, and $|t - x_u| \le \frac{7}{4}\ell_j < \frac{7}{44}\tilde r < 0.19\tilde r$, so the vertical ribbon at $x = t$ cuts $B_{\tilde r/4}(X_s u) \subset T_s^{(\omega)}$ in a vertical chord of length $\ge 2\sqrt{0.25^2 - 0.19^2}\,\tilde r > 0.32\tilde r$ (containing $\ge \frac14 N\tilde r$ periods). Since $B\tau \le \frac{\ell_j}{4} < \frac{\tilde r}{44}$, at least $\frac{\tilde r}{2 B\tau}$ complete shear+ribbon steps lie in $\{L \in [3\tilde r, 4\tilde r]\}$, contributing total ribbon cost $\ge \frac12 C_{\mathrm{amp}}\tilde r$ and hence
$$
\int_{\{L \in [3\tilde r, 4\tilde r]\}} \phi_{\mathrm{ramp}}\!\left(\frac{|\Delta_\parallel^{(\omega)}|}{\tilde r}\right)\gamma_\omega\,ds
\ \ge\ \frac{c_{\min}\cdot(\frac12 C_{\mathrm{amp}}\tilde r)\cdot(0.25\tilde r)}{\frac{11}{4}\tilde r^2}
\ =\ \frac{c_{\min}\,C_{\mathrm{amp}}}{22}
\ =\ \frac{40}{22} \ >\ 1.
$$
Thus a completed reset in $m_{\mathrm{trans+tube}}'(b_n|_{[s_k, s_{k+1}]})$ MUST fire at or before the first time $L(t) = 4\tilde r$, and because $|\Delta_1| \le 10.5\ell_j < \tilde r$ (and the discrete shear step is $\le \frac{\ell_j}{4}$), the next reset scale obeys $\tilde r_{\mathrm{next}} \le \sqrt{(4.1\tilde r)^2 + \tilde r^2} < 4.5\tilde r$ (with $L \le \tilde r_{\mathrm{next}} < 3\tilde r_{\mathrm{next}}$ at its start). Starting from $\tilde r_0 < 16\ell_j$ and iterating until $4\tilde r > 31 n\ell_j$ forces at least $M_n := \lfloor \frac{\log(31 n / 64)}{\log 4.5} \rfloor \ge c_0\log n$ completed resets in $m_{\mathrm{trans+tube}}'(b_n|_{[s_k, s_{k+1}]})$ inside $(t_1(I_j), t_2(I_j))$. Finally, for each fixed endpoint $s_k$ ($1 \le k \le K - 1$), at each width $j \in \{2, \dots, J - 2\}$ at most one column $I_j$ has $s_k \in (t_1(I_j), t_2(I_j))$ (area $\ell_j$), so the expected number of doubling intervals $(t_1(I_j), t_2(I_j))$ hit by ANY endpoint $s_k$ (weighted by $M_n$) is at most $M_n (K - 1)\sum_{j=2}^{J-2} \ell_j < M_n C_3 n\cdot\frac{2}{B} = \frac{C_3}{32} M_n$. Summing over $k = 0, \dots, K - 1$ gives
$$
\sum_{k=0}^{K-1}\iint m_{\mathrm{trans+tube}}'\big(b_n|_{[s_k, s_{k+1}]}; X_{s_k} u, X_{s_k} v\big)\,d\mu
\ \ge\ 0.20\,(n - 3)\,M_n - \frac{C_3}{32}\,M_n,
$$
and dividing by $K \le C_3 n$ (for all sufficiently large $n$) yields a unit-cost block $b_{*, n}$ with $\mu_{*, n} := (X_{s_{k_*}} \times X_{s_{k_*}})_\#\mu$ satisfying (16.5). Meanwhile, at $\omega = e_2$, every shear $S_t$ has $(b(q_v) - b(q_u))\cdot e_2 \equiv 0$, while for every $b_{\mathrm{rib}}^{(k)}$ whose $x$-support $(t - \frac{1}{N}, t + \frac{2}{N})$ lies strictly inside $[x_u - \frac14 r_r, x_u + \frac14 r_r]$, FTC gives $\int_{x_u - \frac14 r_r}^{x_u + \frac14 r_r} F'(N(x - t) - \frac{1}{2\pi}\sin(2\pi N y))\,dx = N^{-1}(F(1) - F(0)) \equiv 0$ for every $y$, whence $\gamma_{e_2}^{\mathrm{end}}(s, u, v) \equiv 0$ identically.

**Part 3.**
- *(a)* Writing $b(s, q_v(\eta, \sigma))\cdot\omega - b(s, q_u(\eta, \sigma))\cdot\omega = \int_0^{\Delta_\parallel^{(\omega)}(s)} \partial_\omega(b\cdot\omega)(s, q_u(\eta, \sigma) + \xi\omega)\,d\xi$ immediately yields $\gamma_\omega^{\mathrm{end}} \le \gamma_\omega$ (by the change of variables $\tilde\xi = \eta + \xi$ of Theorem 14.2 Part 1(c)), while substituting $\partial_\omega(b\cdot\omega) = -\partial_{\omega^\perp}(b\cdot\omega^\perp)$ (from $\operatorname{div} b = 0$) and integrating in $\sigma \in [-\frac14 r_r, \frac14 r_r]$ yields (16.6).
- *(b)–(c)* Because $q_u, q_v$ depend continuously on $(\omega, s)$ and $\gamma_\omega^{\mathrm{end}} \le \|D_x b\|_{L^\infty}$, lower semicontinuity of $\tau_\omega^{\mathrm{end}, (r)}$, Borel measurability, $\tau_{r+1}^{\mathrm{end}} - \tau_r^{\mathrm{end}} \ge \frac{1}{20 M_b}$, $\iint(m_{\mathrm{turn}}^{\mathrm{end}} + m_{\mathrm{cap}}^{\mathrm{end}})\,d\mu \le 1 + 20 A$, and strict expansion $r_{r+1} \ge \frac32 r_r$ follow verbatim from Theorem 15.2 Part 2(a). For the Gronwall bound (14.7), the exact algebraic decomposition of Theorem 14.2 Part 1(c) (line 4047) gives
  $$
  \big|(b(t, X_t v) - b(t, X_t u))\cdot\omega\big|
  \ \le\ 256\,r_r\big(R_{2^{-(k-1)}}(t, X_t u) + R_{2^{-(k-1)}}(t, X_t v)\big) + \big(L(t) + \tfrac12 r_r\big)\gamma_\omega^{\mathrm{end}}(t, u, v),
  $$
  giving $|y'| \le 256(R_{2^{-(k-1)}}(X_t u) + R_{2^{-(k-1)}}(X_t v)) + \gamma_\omega^{\mathrm{end}} y$; applying Gronwall on the final excursion $[t_*, \tau_{r+1}^{\mathrm{end}}]$ (where $L \ge 2 r_r$ and $\phi_{\mathrm{ramp}} \equiv 1$) reproduces constant $700$ and hence (14.8)–(14.9) under `(H-COUPLE-END)` verbatim. $\square$

*Audit of the Moving-Ribbon flow $b_n$ for `(S1)` and $o(L/\log L)$ mixing:* Because $b_n$ agrees pointwise with the modified `refs/sweeping-parallel-bands.tex` isometry $W_{\mathrm{mod}}$ off an initial set of area $< \frac{1}{50}$, it has cost $\Theta(n) = \Theta(L/\log L)$ and pair-stretching $E_\varepsilon(\mu, X_1) = \Theta(n\log n) = \Theta(A\log L)$, obeying `(S1)` and producing no $o(L/\log L)$ mixing.

---

### 16.3 Numerical Verification of Section 16 [NUMERICAL — 2026-11-27 02:06 EST]

Verified in `scripts/test_sec16_signed_hcouple.c` (`clang -O2 -Wall -Wextra -Werror -lm`, zero warnings, 4/4 `PASS`):
1. **`Test 1` (Moving Vertical Ribbon Disproof of `(H-COUPLE')` & Signed Annihilation):** On a single width $\ell_j$ of modified `refs/sweeping-parallel-bands.tex` ($P_I = [e + 9\ell, e + \frac{19}{2}\ell)$, $r_{\mathrm{init}} = 10\ell$) with the moving vertical $C^\infty$ ribbon at $x = t$ ($C_{\mathrm{amp}} = 200$, $N = 256/\ell$), ramp-gated unsigned $m_{\mathrm{trans+tube}}'$ grew linearly with $\log_2 B$ across $B \in \{512, 2048, 8192, 32768\}$ (`3 -> 5 -> 6 -> 8`), whereas signed tube-end $m_{\mathrm{trans+tube}}^{\mathrm{end}}$ was identically `0` (`max gam_end <= 6.36e-8` from finite `qx=513` quadrature of the exact zero integral $\int F'(\eta)\,d\eta = 0$) (`PASS`).
2. **`Test 2` (Trotterized $\pm 45^\circ$ hyperbolic saddle, $M = 4$):** Signed tube-end trigger preserved exponential-stretching detection (`Total stretch = 54.49`, `m_hyb^end = 2`, `max_seg = 5.608 < 700`) (`PASS`).
3. **`Test 3` (Pointwise tile-relative upgrade of Theorem 16.1 Part 1):** On `DenseNestedTimeSep` (16 epochs, 32 dense tiny bumps per side inside macroscopic plateaus, $A = 0.0860$, $24\times 24$ tiles), $|\Omega_{\mathrm{Lag}}| = 0.02062$ ($|\Omega_{\mathrm{Lag}}|/(A_V A_H) = 11.14$) and `res(pointwise delta) = 0.00000` (`PASS`).
4. **`Test 4` (Full smooth `refs/sweeping-parallel-bands.tex` flow, $B = 4, J = 2$, $2196$ steps, 96 multi-scale + stripe-boundary pairs under `(H-COUPLE-END)`):** At $p = 4$: `avg m_turn = 130.02`, `avg m_trans+tube^end = 0.0000`, `max_end = 0`; at $p = 16$: `avg m_turn = 54.08`, `avg m_trans+tube^end = 0.0312`, `max_end = 1` (`PASS`).

---

## 17. Window-Adapted `(Q0)` Narrowing, All-$m_{\mathrm{sw}}$ No-Fold `(CAUSAL-TV)`, Time-Signed `(H-COUPLE-TS)`, and Rigorous Proof of `(H-COUPLE-END)` on `refs/sweeping-parallel-bands.tex` (2026-11-27 02:50 EST)

Building on Construct's Theorems 16.1 and 16.3 (`refs/construct-notes.md`, §16) and our Sections 14–16, this section proves three sharp results addressing both remaining targets in order:
1. **Target 1 — Narrowing the Open `(Q0)` Windows $\delta \in (L^{-2}, \frac{1}{32}]$ & Exact Folding Threshold (Theorem 17.1 `[PROVED]`):**
   - *Part 1* adapts Construct's comoving-box recursion (Theorem 16.3(1)) to window-dependent depth $K_\delta := \max(6, \lceil \delta^{-1/2}(\log(e/\delta))^{-2}\rceil)$ and combines it with a Regime-2A aspect-ratio bound across the $O(\log L)$ open windows $\delta \in (L^{-2}, \frac{1}{32}]$, unconditionally eliminating (with zero $L$-loss) **all** witnesses with scale-product $r D \ge \exp(-\delta^{-1/2}(\log(e/\delta))^{-2})$ or aspect ratio $\max(r/D, D/r) \ge L^2$.
   - *Part 2* combines Construct's sharp constant-$1$ single-point fold barrier (Theorem 16.1(2)) with a smooth $L^1$-contraction analysis of the 1D continuity equation for $\nu_t := (X_{t, 1}, u_2)_\#\mathrm{Leb}$ and backward monotone fiber-TV $\operatorname{TV}_x(X_{t, 2}^{-1}(\cdot, y_*)) \le A_V([0, t])$ to prove **exact constant-$1$ `(CAUSAL-TV)` for ALL $m_{\mathrm{sw}} = \infty$ in the no-fold regime** ($U_{[0, 1]} W_{[0, 1]} < 1$ everywhere), proving that Construct's 4-step refutation of constant-$1$ `(CAUSAL-TV)` (Theorem 16.2(4)) is strictly a folding phenomenon.
   - *Part 3* constructs a 3-step $C^\infty$ flow of cost $< 5\delta$ whose vertical slice integral satisfies $\int_{\{y : U(1, X_1^{-1}(x_*, y)) = 0\}} \min(W, 1)\,dy \ge \frac35 > \frac12$, proving that even restricting to the **zero-$U$ unstopped subset** $\{U \equiv 0\} \subset \Omega_{1, 1}$ cannot prevent $L^\infty$-fiber blowup once folds exist outside $\Omega_{1, 1}$.
2. **Target 2 — Band-Pass Spectral Decay, Time-Signed `(H-COUPLE-TS)`, and Complete Proof of `(H-COUPLE-END)` on `refs/sweeping-parallel-bands.tex` (Theorems 17.2 & 17.3 `[PROVED]`):**
   - *Theorem 17.2* establishes the exact **4-Corner Stream-Function Identity** for $\gamma_\omega^{\mathrm{end}}$, proves unconditional quadratic high-frequency $L^1$ Littlewood-Paley suppression $\|\partial_\omega(b_q\cdot\omega) * K_{r, \omega}\|_{L^1} \le C(r\,2^q)^{-2}\|D b_q\|_{L^1}$, and introduces the **time- and space-signed coupling `(H-COUPLE-TS)`** via the Kadane suffix trigger $\sup_{\tau_r^{\mathrm{ts}} \le s \le t}\int_s^t \phi_{\mathrm{ramp}}\,\sigma_\omega^{\mathrm{end}}\,d\tau \ge 1$, preserving the exact Gronwall constant $700$, strict expansion $r_{r+1} \ge \frac32 r_r$, and sharp `(S1)` / $L/\log L$ reduction while eliminating pure temporal oscillations.
   - *Theorem 17.3* gives the first **complete, unconditional proof of `(H-COUPLE-END)` on the entire smooth `refs/sweeping-parallel-bands.tex` construction** for **every** $B \ge 8$ ($4 \mid B$), $J \ge 1$, $\varepsilon \in (0, \frac{1}{16})$, $p \ge 1$, error budget $\eta \in (0, \min(\frac18, \frac{h}{L})]$ (including Corollary 1's $\eta = h^2$), and admissible pair measure $\mu$, proving $\iint m_{\mathrm{trans+tube}}^{\mathrm{end}}(b; u, v)\,d\mu \le 57{,}000(1 + J) \le 228{,}000(1 + \operatorname{cost}(b))$ (resolving `referee.md` Entry 30 item 118 and Entry 31 item 123).

> **Scope note:** Section 17 closes `(H-COUPLE-END)` on `refs/sweeping-parallel-bands.tex` and narrows the remaining open `(Q0)` windows $\delta \in (L^{-2}, \frac{1}{32}]$ to super-exponentially tiny nearly square scales $\max(r, D) < L\exp(-\frac12\delta^{-1/2}(\log(e/\delta))^{-2})$, but does **not** yet close general-flow `(Q0)` on those ultra-tiny folding scales (nor full `(S1)` for arbitrary smooth flows, nor an $o(L/\log L)$ counterexample).

---

### 17.1 Window-Adapted Super-Exponential Scale Elimination, Aspect-Ratio Bound, All-$m_{\mathrm{sw}}$ No-Fold `(CAUSAL-TV)`, and Zero-$U$ Slice Blowup [PROVED — 2026-11-27 02:50 EST]

For any smooth pure $S_V + S_H$ flow $b$ on $I = [a, b] \subset [0, 1]$ with costs $A_V, A_H$, $A = A_V + A_H = \delta$, and any scale-product cutoff $\rho \in (0, \frac{1}{16}]$, define the scale-product Lagrangian doubling set
$$
\Omega_{\mathrm{Lag}}^{(r D \ge \rho^2)}(b|_I)
\ :=\ \Big\{z \in \mathbb T^2 : \exists\, r, D \in (0, \tfrac12],\;\; r\,D \ge \rho^2,\;\; D \le 2\,\mathcal G_{H, I}(z; r),\;\; r \le 2\,\mathcal G_{V, I}(z; D)\Big\}.
\tag{17.1}
$$

**Theorem 17.1 (Scale-product & aspect-ratio elimination on $\delta \in (L^{-2}, \frac{1}{32}]$, all-$m_{\mathrm{sw}}$ no-fold `(CAUSAL-TV)`, and zero-$U$ slice blowup).**
1. *(Unconditional elimination of $r D \ge \exp(-\delta^{-1/2}(\log(e/\delta))^{-2})$ and $\max(r/D, D/r) \ge L^2$ for ALL $m_{\mathrm{sw}} = \infty$)*
   - *(a)* *For every smooth pure $S_V + S_H$ flow $b$ on $I$ ($m_{\mathrm{sw}} = \infty$) and every $\rho \in (0, \frac{1}{16}]$,*
     $$
     \big|\Omega_{\mathrm{Lag}}^{(r D \ge \rho^2)}(b|_I)\big|
     \ \le\ 36\,e^4\,\lceil 2\log(1/\rho)\rceil^2\,A_V(I)\,A_H(I).
     \tag{17.2}
     $$
     *Setting $K_\delta := \max\!\big(6,\; \lceil \delta^{-1/2}(\log(e/\delta))^{-2}\rceil\big)$ and $\rho_\delta := e^{-K_\delta / 2} \le \exp(-\frac12\delta^{-1/2}(\log(e/\delta))^{-2})$ on each dyadic cost-window $I$ of cost $\delta \le \frac{1}{32}$, the count $m_{\mathrm{sh}}^{\mathrm{prod}}(u, v)$ of all completed resets whose covering window $I$ (cost $\delta \le \frac{1}{32}$) admits a witness with $r D \ge \rho_\delta^2$ satisfies, for every admissible $\mu$ ($\mu_1, \mu_2 \le \mathrm{Leb}$) and every $\varepsilon \in (0, \frac{1}{16})$,*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}^{\mathrm{prod}}(u, v)\,d\mu(u, v) \ \le\ 23{,}000\,A.
     \tag{17.3}
     $$
   - *(b)* *On any window $I$ of cost $\delta \in (L^{-2}, \frac{1}{32}]$ ($L = \log(1/\varepsilon) \ge \log 16$), let $\mathcal D_{\mathrm{asp}}(I) \subset \mathcal D(I)$ be the set of doubling pairs $(u, v)$ whose first-hitting triple $(t_0, t_1^*, t_2^*)$ has $T := \max(t_1^*, t_2^*)$, $D := \max_{[t_0, T]} \Delta_1$, $r := \max_{[t_0, T]} \Delta_2$ satisfying $\max(r/D, D/r) \ge L^2$. Then $\mu(\mathcal D_{\mathrm{asp}}(I)) \le \frac{64\,\delta}{L}$, and summing over all dyadic cost-window levels $2^{-j} \in (L^{-2}, \frac{1}{32}]$ gives*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}^{\mathrm{asp}, (L^{-2}, 1/32]}(u, v)\,d\mu(u, v) \ \le\ 1600\,A.
     \tag{17.4}
     $$
     *Consequently, combining Construct's Theorem 16.3(1), Theorems 14.1, 15.1, 16.1, and (17.3)–(17.4), full $m_{\mathrm{sw}} = \infty$ `(Q0)` reduces solely to cost-windows $\delta \in (L^{-2}, \frac{1}{32}]$ on the ultra-tiny nearly square high-drift tile-interior residual satisfying*
     $$
     \max(r, D) \ <\ L\,\exp\!\left(-\frac12\,\delta^{-1/2}\big(\log(e/\delta)\big)^{-2}\right),
     \qquad
     r < \delta_V(z),\quad D < \delta_H(z),\quad V_{1, I} > D,\quad V_{2, I} > r.
     \tag{17.5}
     $$

2. *(Exact all-$m_{\mathrm{sw}}$ constant-$1$ `(CAUSAL-TV)` in the no-fold regime)* *Let $b$ be any smooth pure $S_V + S_H$ flow on $[0, 1]\times\mathbb T^2$ with arbitrary $m_{\mathrm{sw}} = \infty$ switches satisfying the no-fold condition $U_{[0, 1]}(u)\,W_{[0, 1]}(u) < 1$ for every $u \in \mathbb T^2$, and let $\nu_t := (X_{t, 1}, \mathrm{pr}_2)_\#\mathrm{Leb}$. Then:*
   - *(a)* *For all $0 \le s \le t \le 1$ and all $(x, y) \in \mathbb T^2$, $a(t, x, y) > 0$ and $a_{t\to s}(x, y) := \partial_x(X_{t\to s, 1}(x, y)) > 0$;*
   - *(b)* *For every $t \in [0, 1]$ and every $y_* \in \mathbb T$,*
     $$
     \operatorname{TV}_{x \in \mathbb T}\!\big(X_{t, 2}^{-1}(\cdot, y_*)\big)
     \ =\ \int_{\mathbb T} \big|c\big(t, X_t^{-1}(x, y_*)\big)\big|\,dx
     \ \le\ A_V([0, t]);
     \tag{17.6}
     $$
   - *(c)* *Exact constant-$1$ `(CAUSAL-TV)` holds unconditionally for all $m_{\mathrm{sw}} = \infty$:*
     $$
     \|\nu_1 - \mathrm{Leb}\|_{L^1(\mathbb T^2)}
     \ \le\ \int_{T_H} \|g'_H(t)\|_{L^1(\mathbb T)}\,A_V([0, t])\,dt
     \ \le\ A_V A_H.
     \tag{17.7}
     $$

3. *(Sharp 3-step $C^\infty$ zero-$U$ slice-marginal blowup)* *For every $\delta = \frac{1}{M}$ with integer $M \ge 8$, there exists a 3-step $C^\infty$ pure $S_V + S_H$ flow $X_1 = H_2 \circ V_1 \circ H_1$ of total cost $A = A_{H_1} + A_{V_1} + A_{H_2} < 5\delta$ and a vertical slice $x_* \in \mathbb T$ such that on the **zero-$U$ unstopped subset** $G_0(x_*) := \{y \in \mathbb T : U(1, X_1^{-1}(x_*, y)) = 0\} \subset \{y : X_1^{-1}(x_*, y) \in \Omega_{1, 1}\}$,*
   $$
   \int_{G_0(x_*)} \min\!\Big(W\big(1, X_1^{-1}(x_*, y)\big),\; 1\Big)\,dy \ \ge\ \frac35 \ >\ \frac12.
   \tag{17.8}
   $$

*Proof.*
**Part 1.** *(a)* Run Construct's adaptive comoving-box recursion (`refs/construct-notes.md`, Theorem 16.3(1)) on $I$ with $K := \lceil 2\log(1/\rho)\rceil \ge 6$, $\Lambda := 6 K \ge 36$, and $M := 6 e K$, tracking the unclipped box width parameters $W_1(Q), W_2(Q)$ (so $|Q| \le W_1(Q) W_2(Q)$) and pruning any node $Q$ with $Q \cap \Omega_{\mathrm{Lag}}^{(r D \ge \rho^2)}(b|_I) = \emptyset$. Suppose for contradiction that some depth-$K$ box $Q_K$ contains a point $z \in Q_K \cap \Omega_{\mathrm{Lag}}^{(r D \ge \rho^2)}(b|_I)$ with witness $(r, D) \in (0, \frac12]^2$ obeying $r D \ge \rho^2$, and follow its ancestor chain $Q_0 \supset Q_1 \supset \cdots \supset Q_K$. At every ancestor $Q_k$, (16.16) gives $D \le 2 b_{Q_k}$ and $r \le 2 a_{Q_k}$ (so $a_{Q_k}, b_{Q_k} > 0$, ensuring every first chop has $N = \lfloor \frac{1}{\Lambda b_{Q_k}} \rfloor \ge 2$ and width $\frac{1}{N} \in [\Lambda b_{Q_k}, 2\Lambda b_{Q_k}]$). If **both** axes were chopped at least once along the chain, letting $Q_{k_1}, Q_{k_2}$ be the last ancestors where axes $1, 2$ were chopped yields $W_1(Q_K) \ge \Lambda b_{Q_{k_1}} \ge \frac{\Lambda}{2} D$ and $W_2(Q_K) \ge \Lambda a_{Q_{k_2}} \ge \frac{\Lambda}{2} r$, so $W_1(Q_K) W_2(Q_K) \ge \frac{\Lambda^2}{4} r D \ge 324\,\rho^2$; meanwhile $W_1(Q_K) W_2(Q_K) \le (\frac12)^2 e^{-(K - 2)} = \frac{e^2}{4} e^{-K} \le \frac{e^2}{4}\rho^2 < 2\rho^2$, contradiction. If only **one** axis was chopped (say axis $1$ was never chopped, so $W_1(Q_K) = 1 \ge 2 D$, while axis $2$ was chopped $K$ times), then $W_1(Q_K) W_2(Q_K) \ge (2 D)(\frac{\Lambda}{2} r) = \Lambda r D \ge 36\rho^2$, whereas $W_1(Q_K) W_2(Q_K) \le 1\cdot\frac12 e^{-(K - 1)} = \frac{e}{2} e^{-K} \le \frac{e}{2}\rho^2 < 2\rho^2$, contradiction. Hence no active box survives at depth $K$, and the identical leaf summation $\sum_{Q \in \mathcal L} |Q| \le M^2 \sum_{Q \in \mathcal L} a_Q b_Q \le 36 e^4 K^2 A_V(I) A_H(I)$ proves (17.2).

Applying (17.2) with $K_\delta := \max(6, \lceil \delta^{-1/2}(\log(e/\delta))^{-2}\rceil)$ and $\rho_\delta := e^{-K_\delta / 2}$ on any window $I$ of cost $\delta \le \frac{1}{32}$ (where $A_V A_H \le \frac14\delta^2$ and $K_\delta^2 \le 72 + 2\delta^{-1}(\log(e/\delta))^{-4}$) yields $\phi(\delta) := 9 e^4 K_\delta^2 \delta^2 \le 648 e^4 \delta^2 + 18 e^4 \delta(\log(e/\delta))^{-4}$. By Construct Theorem 15.1(2), Class II ($A \le \frac{1}{32}$) contributes at most $4\phi(A) \le 4 e^4(648\cdot\frac{1}{32} + 18(1 + 5\log 2)^{-4}) A < 4450\,A$, and Class III ($j \ge 6$, $\delta = 2\cdot 2^{-j} = 2^{-(j-1)}$) contributes at most
$$
4 A\sum_{j=6}^\infty \frac{\phi(2\cdot 2^{-j})}{2^{-j}}
\ \le\ 8 e^4 A\sum_{m=5}^\infty \left(648\cdot 2^{-m} + \frac{18}{(1 + m\log 2)^4}\right)
\ \le\ 8 e^4 A\left(\frac{648}{16} + \frac{18}{3\log 2\,(1 + 4\log 2)^3}\right)
\ <\ 17{,}800\,A,
$$
giving $\iint m_{\mathrm{sh}}^{\mathrm{prod}}\,d\mu < 23{,}000\,A$ and proving (17.3).

*(b)* Let $(u, v) \in \mathcal D_{\mathrm{asp}}(I)$ with first-hitting triple $(t_0, t_1^*, t_2^*)$, $r_0 := d_{\infty, \varepsilon}(X_{t_0} u, X_{t_0} v) \ge \varepsilon$, and suppose $t_1^* \le t_2^*$ (the case $t_2^* < t_1^*$ is symmetric with $A_V$ in place of $A_H$). Then $T = t_2^*$, so $r = \max_{[t_0, T]} \Delta_2 = 2 r_0$, and $D/r \ge L^2$ means $D \ge 2 L^2 r_0$. Let $p, q \in \mathbb Z$ satisfy $2^{-q-1} \le r_0 < 2^{-q}$ and $2^{-p-1} < D \le 2^{-p}$. Then $p \ge 0$ (since $D \le \frac12$), $p \le \lfloor\log_2(\frac{1}{2\varepsilon})\rfloor < 1.45 L$ (since $2^{-p} \ge D \ge 2\varepsilon$), $2^{q - p} \ge \frac{D}{2 r_0} \ge L^2$ (so $q \ge p + \lceil 2\log_2 L\rceil$), and $2\cdot 2^{-q} \le 4 r_0 \le \frac{2 D}{L^2} \le \frac{1}{L^2} < \frac12$ (since $L \ge \log 16 > 2.77$). Pick $s_* \in [t_0, T]$ with $\Delta_1(s_*) = D$; then $\Delta_1(s_*) - \Delta_1(t_0) \ge D - r_0 \ge D(1 - \frac{1}{2 L^2}) > \frac12 D > 2^{-p-2}$, while $\Delta_2(t) \le 2 r_0 < 2\cdot 2^{-q}$ for all $t \in [t_0, s_*]$. Hence $u \in B_{p, q}^{(1)} := \{u : F_{H, q}(u) > 2^{-p-2}\}$ with $\mathrm{Leb}(B_{p, q}^{(1)}) \le 16\cdot 2^{p - q} A_H$ (by Tonelli and Markov). Summing over $q \ge p + \lceil 2\log_2 L\rceil$ ($\sum 2^{p - q} \le 2 L^{-2}$) and over $0 \le p \le \lfloor 1.45 L \rfloor$ ($\le 1.45 L + 1 < 2 L$ terms) gives $\mathrm{Leb}(\bigcup_{p, q} B_{p, q}^{(1)}) \le 16\cdot 2 L\cdot 2 L^{-2} A_H = \frac{64 A_H}{L}$. Adding the symmetric $t_2^* < t_1^*$ bound yields $\mu(\mathcal D_{\mathrm{asp}}(I)) \le \frac{64\delta}{L}$. Summing Class II ($\le \frac{256 A}{L}$) and Class III over the $\le \lceil 2\log_2 L\rceil - 4 \le 2\log_2 L$ dyadic levels $2^{-j} \in (L^{-2}, \frac{1}{32}]$ gives $\le \frac{256 A}{L} + 4 A\cdot (2\log_2 L)\cdot\frac{128}{L} < 1600 A$, proving (17.4). For any remaining witness $(r, D)$ with $r D < \rho_\delta^2$ and $\max(r/D, D/r) < L^2$, $\max(r, D) = \sqrt{r D\cdot\max(r/D, D/r)} < L\rho_\delta$, giving (17.5).

**Part 2.** *(a)* Fix $u \in \mathbb T^2$ and trace $(a(\tau), c(\tau)) = (\partial_{u_1} X_{\tau, 1}(u), \partial_{u_1} X_{\tau, 2}(u))$ for $\tau \in [0, t]$, solving $a(0) = 1$, $c(0) = 0$, $c'(\tau) = v'(\tau) a(\tau)$, $a'(\tau) = h'(\tau) c(\tau)$ a.e. (where $v'(\tau) := \mathbf 1_{T_V}(\tau)\partial_x g_V(\tau, X_{\tau, 1} u)$, $h'(\tau) := \mathbf 1_{T_H}(\tau)\partial_y g_H(\tau, X_{\tau, 2} u)$). If $a(t) \le 0$, let $\tau_* := \inf\{\tau \in [0, t] : a(\tau) \le 0\} \in (0, t]$ and $M_a := \max_{[0, \tau_*]} a = a(\tau_1) \ge 1$. Then $|c(\sigma)| \le M_a U_{[0, \tau_*]}(u)$ on $[0, \tau_*]$, so $M_a = a(\tau_1) - a(\tau_*) = -\int_{\tau_1}^{\tau_*} h'(\sigma) c(\sigma)\,d\sigma \le M_a U_{[0, \tau_*]}(u) W_{[\tau_1, \tau_*]}(u)$, contradicting $U_{[0, 1]}(u) W_{[0, 1]}(u) < 1$. Thus $a(t, u) > 0$ everywhere. For the backward flow $X_{t\to\tau}(x, y_*)$ ($\tau \in [0, t]$), reparametrizing $\tilde\tau = t - \tau$ gives the identical linear system for $(a_{t\to\tau}, c_{t\to\tau})$ along the trajectory $w := X_t^{-1}(x, y_*)$, forcing $a_{t\to s}(x, y_*) > 0$ for all $0 \le s \le t \le 1$.

*(b)* Fix $t \in [0, 1]$ and $y_* \in \mathbb T$, and set $(\xi(s, x), \eta(s, x)) := X_{t\to s}(x, y_*)$ for $s \in [0, t]$. Because $D(X_t^{-1})(X_t u) = (D X_t(u))^{-1} = \begin{pmatrix} d & -b \\ -c & a \end{pmatrix}$ (det $= 1$), we have $\partial_x\eta(0, x) = \partial_x(X_{t, 2}^{-1}(x, y_*)) = -c(t, X_t^{-1}(x, y_*))$. On the other hand, $\eta(0, x) - y_* = -\int_{[0, t]\cap T_V} g_V(s, \xi(s, x))\,ds$, so differentiating in $x$ gives $\partial_x\eta(0, x) = -\int_{[0, t]\cap T_V} g'_V(s, \xi(s, x))\,\partial_x\xi(s, x)\,ds$. Since $\partial_x\xi(s, x) = a_{t\to s}(x, y_*) > 0$ by (a), $x \mapsto \xi(s, x)$ is an orientation-preserving degree-$1$ circle diffeomorphism for each $s \in [0, t]$, and substituting $z = \xi(s, x)$ yields
$$
\operatorname{TV}_{x \in \mathbb T}\!\big(X_{t, 2}^{-1}(\cdot, y_*)\big)
\ =\ \int_{\mathbb T} |\partial_x\eta(0, x)|\,dx
\ \le\ \int_{[0, t]\cap T_V}\int_{\mathbb T} |g'_V(s, \xi(s, x))|\,\partial_x\xi(s, x)\,dx\,ds
\ =\ \int_{[0, t]\cap T_V}\int_{\mathbb T} |g'_V(s, z)|\,dz\,ds
\ =\ A_V([0, t]).
$$

*(c)* By (a), for every $(t, y_0)$ the map $u_1 \mapsto X_{t, 1}(u_1, y_0)$ is a smooth orientation-preserving degree-$1$ diffeomorphism of $\mathbb T$ with inverse $u_1 = \xi_0(t, x, y_0)$ ($\partial_x \xi_0 = 1/a(t, \xi_0, y_0) > 0$). Hence $\nu_t = (X_{t, 1}, \mathrm{pr}_2)_\#\mathrm{Leb}$ has smooth positive density $\rho(t, x, y_0) = \partial_x\xi_0(t, x, y_0)$ solving $\partial_t\rho = 0$ on $T_V$ and the 1D continuity equation $\partial_t\rho + \partial_x(w\rho) = 0$ on $T_H$, where $w(t, x, y_0) := g_H(t, X_{t, 2}(\xi_0(t, x, y_0), y_0))$. Put $f := \rho - 1$, so $\partial_t f + \partial_x(w f) = -\partial_x w$ on $T_H$ (and $f(0, \cdot) \equiv 0$). For any $\eta > 0$, set $\phi_\eta(r) := \sqrt{r^2 + \eta^2} - \eta$ (so $|\phi'_\eta(r)| < 1$ and $r\phi'_\eta(r) - \phi_\eta(r) = \eta - \frac{\eta^2}{\sqrt{r^2 + \eta^2}} \in [0, \eta]$). On $T_H$, integration by parts on $\mathbb T$ gives
$$
\frac{d}{dt}\int_{\mathbb T} \phi_\eta(f)\,dx
\ =\ -\int_{\mathbb T} \phi'_\eta(f)\big(\partial_x(w f) + \partial_x w\big)\,dx
\ =\ -\int_{\mathbb T} (\partial_x w)\big(\phi'_\eta(f) + f\phi'_\eta(f) - \phi_\eta(f)\big)\,dx
\ \le\ (1 + \eta)\int_{\mathbb T} |\partial_x w(t, x, y_0)|\,dx.
$$
Integrating over $t \in [0, 1]$ and letting $\eta \to 0^+$ yields $\int_{\mathbb T} |f(1, x, y_0)|\,dx \le \int_{T_H}\int_{\mathbb T} |\partial_x w(t, x, y_0)|\,dx\,dt$. Since $\partial_x w(t, x, y_0) = g'_H(t, X_{t, 2}(\xi_0, y_0))\,\frac{c(t, \xi_0, y_0)}{a(t, \xi_0, y_0)}$, substituting $x = X_{t, 1}(u_1, y_0)$ ($dx = a\,du_1$), integrating over $y_0 \in \mathbb T$, changing variables to $(x, y) = X_t(u_1, y_0)$ (area-preserving), and applying (17.6) gives
$$
\|\nu_1 - \mathrm{Leb}\|_{L^1(\mathbb T^2)}
\ \le\ \int_{T_H}\int_{\mathbb T} |g'_H(t, y)|\left(\int_{\mathbb T} |c(t, X_t^{-1}(x, y))|\,dx\right) dy\,dt
\ \le\ \int_{T_H} \|g'_H(t)\|_{L^1(\mathbb T)}\,A_V([0, t])\,dt
\ \le\ A_V A_H.
$$

**Part 3.** Set $K := M = \frac{1}{\delta} \ge 8$, $\mathrm{step}_y := \delta^2$, $h := \frac34\delta^2$, $r_y := \frac14\delta^2$, $\eta := \frac{\delta^3}{2}$, and let $\sigma \in C^\infty(\mathbb R; [0, 1])$ be a monotone smooth step equal to $0$ on $(-\infty, 0]$ and $1$ on $[1, \infty)$, and let $\beta \in C_c^\infty((0, 1); [0, 1])$ satisfy $\int_0^1 |\beta'| = 2$ and $|\beta'(s)| = \frac{11}{5}$ on $[0.05, 0.45] \cup [0.55, 0.95]$ (measure $0.80$). Define three $C^\infty$ $1$-periodic shears:
- $g_{H_1}(y)$ is $\delta$-periodic, equal to $\delta^2\beta(y_{\mathrm{loc}} / h)$ for $y_{\mathrm{loc}} := y \bmod \delta \in [0, h]$ and $0$ on $[h, \delta)$; then $A_{H_1} = M\cdot 2\delta^2 = 2\delta$, and $|g'_{H_1}(y)| = \frac{11}{5}\cdot\frac{\delta^2}{h} = \frac{44}{15} > 1$ on $80\%$ of $[m\delta, m\delta + h]$ for every $m = 0, \dots, M - 1$.
- $g_{V_1}(x)$ is supported in $[0, K\eta + \frac12\eta] \subset [0, \delta^2]$, equal to the constant $(K - 1 - m)\,\mathrm{step}_y$ on each flat plateau $[m\eta, m\eta + \frac12\eta]$ ($0 \le m \le K - 1$), descending smoothly via $\sigma$ on $[m\eta + \frac12\eta, (m + 1)\eta]$ ($m < K - 1$), and rising from $0$ to $(K - 1)\,\mathrm{step}_y$ smoothly on $[-\frac12\eta, 0]$ (mod $1$). Thus $A_{V_1} = 2(K - 1)\,\mathrm{step}_y < 2\delta$.
- $g_{H_2}(y)$ is $\delta$-periodic, equal to $k\eta$ on each plateau $I_{m, k} := [m\delta + k\,\mathrm{step}_y,\; m\delta + k\,\mathrm{step}_y + h]$ ($0 \le k \le K - 1$), stepping up via $\sigma$ on the intervening ramps of width $r_y$, and returning smoothly to $0$ on the last ramp $k = K - 1$. Thus $A_{H_2} = M\cdot 2(K - 1)\eta < \delta$.

Then $A = A_{H_1} + A_{V_1} + A_{H_2} < 5\delta$. Put $x_* := (K - 1)\eta + \frac14\eta$. For every $y_2 \in I_{m, k}$ ($0 \le m < M$, $0 \le k < K$): $g_{H_2}(y_2) = k\eta$, so $x_1 = x_* - k\eta = (K - 1 - k)\eta + \frac14\eta$ lies at the center of the $(K - 1 - k)$-th flat plateau of $g_{V_1}$. Therefore $g'_{V_1}(x_1) = 0$ (hence $U(1, X_1^{-1}(x_*, y_2)) = 0$ and $y_2 \in G_0(x_*)$) and $y_0 = y_2 - g_{V_1}(x_1) = y_2 - k\,\mathrm{step}_y$ maps $I_{m, k}$ isometrically onto $[m\delta, m\delta + h]$, where $|g'_{H_1}(y_0)| = \frac{44}{15} > 1$ on measure $0.80 h$. Summing over all $M K$ disjoint intervals $I_{m, k}$ yields $\int_{G_0(x_*)} \min(W(1, X_1^{-1}(x_*, y)), 1)\,dy \ge M K\cdot 0.80 h = 0.80\cdot\frac34 = \frac35 > \frac12$, proving (17.8). $\square$

---

### 17.2 Four-Corner Stream-Function Band-Pass Decay and Time-Signed Tube-End Coupling `(H-COUPLE-TS)` [PROVED — 2026-11-27 02:50 EST]

To analyze `(H-COUPLE-END)` on general divergence-free flows $b = \nabla^\perp\psi = (-\partial_y\psi, \partial_x\psi)$ (where $\Delta\psi = \operatorname{curl} b$ with $\iint\psi = 0$), let $K_{r, \omega}(z) := \frac{4}{r^2}\mathbf 1_{[-\frac14 r, \frac14 r]^2}(z\cdot\omega, z\cdot\omega^\perp)$ be the oriented square-averaging kernel, and define the **signed tube-end rate** (removing the outer absolute value from (16.3))
$$
\sigma_\omega^{\mathrm{end}}(s, u, v)
\ :=\ \frac{\operatorname{sgn}(\Delta_\parallel^{(\omega)}(s))}{|\Delta_\parallel^{(\omega)}(s)| + \frac12 r_r}\cdot\frac{4}{r_r^2}\iint_{[-\frac14 r_r, \frac14 r_r]^2} \big(b(s, q_v(\eta, \sigma)) - b(s, q_u(\eta, \sigma))\big)\cdot\omega\,d\eta\,d\sigma
\tag{17.9}
$$
(putting $\sigma_\omega^{\mathrm{end}} := 0$ when $\Delta_\parallel^{(\omega)}(s) = 0$; since $\phi_{\mathrm{ramp}}(z) \equiv 0$ for $z \le \frac32$, the product $\phi_{\mathrm{ramp}}(|\Delta_\parallel^{(\omega)}(s)|/r_r)\,\sigma_\omega^{\mathrm{end}}(s, u, v)$ is **jointly continuous** on $S^1\times[\tau_r^{\mathrm{ts}}, 1]$). Define the **Time-Signed Tube-End Reset Partition** $\tau_r^{\mathrm{ts}}$ by replacing Trigger 3$^{\mathrm{end}}$ of §16.2 with **Trigger 3$^{\mathrm{ts}}$**:
$$
\sup_{\tau_r^{\mathrm{ts}} \le s \le t} \int_s^t \phi_{\mathrm{ramp}}\!\left(\frac{|\Delta_\parallel^{(\omega)}(\tau)|}{r_r}\right)\,\sigma_\omega^{\mathrm{end}}(\tau, u, v)\,d\tau \ \ge\ 1,
\tag{17.10}
$$
keeping Triggers 1, 2, 4 unchanged and writing $m_{\mathrm{hyb}}^{\mathrm{ts}} = m_{\mathrm{turn}}^{\mathrm{ts}} + m_{\mathrm{cap}}^{\mathrm{ts}} + m_{\mathrm{trans+tube}}^{\mathrm{ts}}$.

**Theorem 17.2 (Four-corner band-pass $L^1$ decay and exact time-signed coupling `(H-COUPLE-TS)`).**
1. *(Exact 4-Corner Stream-Function Identity & quadratic high-frequency $L^1$ suppression)* *For every smooth divergence-free vector field $b = \nabla^\perp \psi$ on $\mathbb T^2$, every $\omega \in S^1$, and every $r \in (0, \frac14)$:*
   - *(a)* *Putting $p_u := X_s u$ and $p_v := X_s u + \Delta_\parallel^{(\omega)}(s)\,\omega$,*
     $$
     \gamma_\omega^{\mathrm{end}}(s, u, v)
     \ =\ \frac{4}{r_r^2(|\Delta_\parallel^{(\omega)}(s)| + \frac12 r_r)}\left|\int_{-\frac14 r_r}^{\frac14 r_r}\Big[-\psi(p_v + \eta\omega + \tfrac14 r_r\omega^\perp) + \psi(p_v + \eta\omega - \tfrac14 r_r\omega^\perp) + \psi(p_u + \eta\omega + \tfrac14 r_r\omega^\perp) - \psi(p_u + \eta\omega - \tfrac14 r_r\omega^\perp)\Big]\,d\eta\right|,
     \tag{17.11}
     $$
     *and pointwise on $\mathbb T^2$,*
     $$
     \big(\partial_\omega(b\cdot\omega) * K_{r, \omega}\big)(z)
     \ =\ -\frac{4}{r^2}\Big[\psi(z + \tfrac14 r\omega + \tfrac14 r\omega^\perp) - \psi(z - \tfrac14 r\omega + \tfrac14 r\omega^\perp) - \psi(z + \tfrac14 r\omega - \tfrac14 r\omega^\perp) + \psi(z - \tfrac14 r\omega - \tfrac14 r\omega^\perp)\Big].
     \tag{17.12}
     $$
   - *(b) Compact-support annihilation & quadratic fine-scale decay:* *If $\operatorname{supp}(\psi)$ is disjoint from the four $\omega$-parallel end edges $p_u + [-\frac14 r_r, \frac14 r_r]\omega \pm \frac14 r_r\omega^\perp$ and $p_v + [-\frac14 r_r, \frac14 r_r]\omega \pm \frac14 r_r\omega^\perp$, then $\gamma_\omega^{\mathrm{end}}(s, u, v) = 0$. In all cases, whenever $|\Delta_\parallel^{(\omega)}(s)| \ge \frac32 r_r$,*
     $$
     \gamma_\omega^{\mathrm{end}}(s, u, v) \ \le\ \frac{4}{r_r^2}\,\|\psi\|_{L^\infty(\mathbb T^2)}.
     \tag{17.13}
     $$
   - *(c) High-frequency $L^1$ Littlewood-Paley decay:* *Let $b = \sum_{q \ge 0} b_q$ be a standard dyadic Littlewood-Paley decomposition on $\mathbb T^2$ ($\operatorname{supp}\widehat b_q \subset \{2^{q-1} \le |k| \le 2^{q+1}\}$ for $q \ge 1$). Then there exists an absolute constant $C_{\mathrm{LP}} > 0$ (depending only on the fixed cutoff $\chi$) such that for every $q \ge 1$, every $r \in (0, \frac14)$, and every $\omega \in S^1$,*
     $$
     \big\|\partial_\omega(b_q\cdot\omega) * K_{r, \omega}\big\|_{L^1(\mathbb T^2)}
     \ \le\ C_{\mathrm{LP}}\,(r\,2^q)^{-2}\,\|D_x b_q\|_{L^1(\mathbb T^2)}.
     \tag{17.14}
     $$

2. *(Exact Time-Signed Coupling Theorem `(H-COUPLE-TS)` — zero constant loss)* *For every smooth divergence-free flow $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ of cost $A$, every $\varepsilon \in (0, \frac{1}{16})$, and every $\mu$ with $\mu_1, \mu_2 \le \mathrm{Leb}$:*
   - *(a)* *$\omega \mapsto \tau_\omega^{\mathrm{ts}, (r)}$ is lower semicontinuous, $\tau_{r+1}^{\mathrm{ts}}$ is Borel measurable, $\tau_{r+1}^{\mathrm{ts}} - \tau_r^{\mathrm{ts}} \ge \frac{1}{20\|D_x b\|_{L^\infty}}$, $\iint(m_{\mathrm{turn}}^{\mathrm{ts}} + m_{\mathrm{cap}}^{\mathrm{ts}})\,d\mu \le 1 + 20\,A$, every reset in $m_{\mathrm{trans+tube}}^{\mathrm{ts}}$ obeys strict geometric expansion $r_{r+1} \ge \frac32 r_r$, and on every single segment Trigger 3$^{\mathrm{ts}}$ is dominated by Trigger 3$^{\mathrm{end}}$ ($\sup_{s \le t}\int_s^t \phi_{\mathrm{ramp}}\sigma_\omega^{\mathrm{end}} \le \int_{\tau_r}^t \phi_{\mathrm{ramp}}\gamma_\omega^{\mathrm{end}}$), eliminating pure temporal oscillations.*
   - *(b)* *Every segment $0 \le r \le m_{\mathrm{hyb}}^{\mathrm{ts}}(u, v)$ obeys the **exact same** linear Riesz-maximal bound (14.7) with constant $700$: $\frac{d_\varepsilon(X_{\tau_{r+1}^{\mathrm{ts}}} u, X_{\tau_{r+1}^{\mathrm{ts}}} v)}{d_\varepsilon(X_{\tau_r^{\mathrm{ts}}} u, X_{\tau_r^{\mathrm{ts}}} v)} < 700(1 + \mathcal R_*(u, v, r))$.*
   - *(c)* *If every unit-cost smooth divergence-free flow ($\operatorname{cost}(b) \le 1$) obeys*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+tube}}^{\mathrm{ts}}(u, v)\,d\mu(u, v) \ \le\ C_{\mathrm{hyb}}^{\mathrm{ts}},
     \tag{H-COUPLE-TS}
     $$
     *then full `(S1)` (eq. 14.8) and the sharp lower bound $\operatorname{cost}(b) \ge \frac{L}{6.7\cdot 10^7(22 + C_{\mathrm{hyb}}^{\mathrm{ts}})(1 + \log L)}$ (eq. 14.9) hold for all smooth divergence-free flows.*

*Proof.*
**Part 1.** *(a)–(b)* Since $\omega^\perp = (-\omega_2, \omega_1)$, we have $b\cdot\omega = (-\partial_y\psi, \partial_x\psi)\cdot(\omega_1, \omega_2) = \omega_2\partial_x\psi - \omega_1\partial_y\psi = -\partial_{\omega^\perp}\psi$. Integrating $-\partial_{\omega^\perp}\psi(p + \eta\omega + \sigma\omega^\perp)$ over $\sigma \in [-\frac14 r_r, \frac14 r_r]$ by FTC yields $-\psi(p + \eta\omega + \frac14 r_r\omega^\perp) + \psi(p + \eta\omega - \frac14 r_r\omega^\perp)$; subtracting $p = p_u$ from $p = p_v$ and integrating over $\eta \in [-\frac14 r_r, \frac14 r_r]$ proves (17.11). Applying FTC in $\eta \in [-\frac14 r, \frac14 r]$ to $\partial_\omega(b\cdot\omega) = -\partial_\omega\partial_{\omega^\perp}\psi$ yields (17.12). In (17.11), if $\operatorname{supp}(\psi)$ misses the four $\omega$-parallel edges, the integrand vanishes identically; in general, $|\Delta_\parallel^{(\omega)}| \ge \frac32 r_r$ gives $|\Delta_\parallel^{(\omega)}| + \frac12 r_r \ge 2 r_r$, and bounding each of the four terms by $\|\psi\|_\infty$ over length $\frac12 r_r$ yields $\gamma_\omega^{\mathrm{end}} \le \frac{4}{r_r^2\cdot 2 r_r}\cdot 4\cdot\frac12 r_r\|\psi\|_\infty = \frac{4}{r_r^2}\|\psi\|_\infty$, proving (17.13).

*(c)* For $q \ge 1$, $\Delta\psi_q = \operatorname{curl} b_q$ has Fourier support in $\{2^{q-1} \le |k| \le 2^{q+1}\}$. Fix $\widetilde\chi \in C_c^\infty(\{\frac14 \le |\xi| \le 4\})$ equal to $1$ on $\{\frac12 \le |\xi| \le 2\}$, and put $m(\xi) := -\frac{\widetilde\chi(\xi)}{4\pi^2|\xi|^2} \in C_c^\infty(\mathbb R^2)$ (so $\check m \in \mathcal S(\mathbb R^2)$ has $C_m := \|\check m\|_{L^1(\mathbb R^2)} < \infty$). Then $\widehat\psi_q(k) = 2^{-2 q} m(2^{-q} k)\,\widehat{\operatorname{curl} b_q}(k)$ for every $k \in \mathbb Z^2$, so by Poisson summation $\psi_q = K_q *_{\mathbb T^2} \operatorname{curl} b_q$ with $K_q(z) := 2^{-2 q}\sum_{n \in \mathbb Z^2} 2^{2 q}\check m(2^q(z + n))$ satisfying $\|K_q\|_{L^1(\mathbb T^2)} \le C_m 2^{-2 q}$. Young's inequality gives $\|\psi_q\|_{L^1(\mathbb T^2)} \le C_m 2^{-2 q}\|\operatorname{curl} b_q\|_{L^1(\mathbb T^2)} \le \sqrt{2}\,C_m 2^{-2 q}\|D_x b_q\|_{L^1(\mathbb T^2)}$. Taking the $L^1(\mathbb T^2)$ norm of (17.12) by the triangle inequality yields $\|\partial_\omega(b_q\cdot\omega) * K_{r, \omega}\|_{L^1} \le \frac{16}{r^2}\|\psi_q\|_{L^1} \le 16\sqrt{2}\,C_m (r\,2^q)^{-2}\|D_x b_q\|_{L^1}$, proving (17.14).

**Part 2.** Because $(\omega, \tau) \mapsto \phi_{\mathrm{ramp}}(|\Delta_\parallel^{(\omega)}(\tau)|/r_r)\,\sigma_\omega^{\mathrm{end}}(\tau, u, v)$ is jointly continuous on $S^1\times[\tau_r^{\mathrm{ts}}, 1]$ and bounded in absolute value by $|\sigma_\omega^{\mathrm{end}}| = \gamma_\omega^{\mathrm{end}} \le \|D_x b\|_{L^\infty}$, the function $(\omega, t) \mapsto \sup_{\tau_r^{\mathrm{ts}} \le s \le t}\int_s^t \phi_{\mathrm{ramp}}\,\sigma_\omega^{\mathrm{end}}\,d\tau$ is jointly continuous on $S^1\times[\tau_r^{\mathrm{ts}}, 1]$. Thus lower semicontinuity of $\omega \mapsto \tau_\omega^{\mathrm{ts}, (r)}$, Borel measurability of $\tau_{r+1}^{\mathrm{ts}}$, $\tau_{r+1}^{\mathrm{ts}} - \tau_r^{\mathrm{ts}} \ge \frac{1}{20\|D_x b\|_{L^\infty}}$, and $\iint(m_{\mathrm{turn}}^{\mathrm{ts}} + m_{\mathrm{cap}}^{\mathrm{ts}})\,d\mu \le 1 + 20 A$ follow verbatim from Theorem 14.2 Part 1. For strict expansion $r_{r+1} \ge \frac32 r_r$: if Trigger 3$^{\mathrm{ts}}$ fires at $t = \tau_\omega^{\mathrm{ts}, (r)}$ (first hitting $1$), the running maximum $\sup_{s \le t}\int_s^t \phi_{\mathrm{ramp}}\,\sigma_\omega^{\mathrm{end}}\,d\tau$ must be strictly increasing at $t^-$, forcing $\phi_{\mathrm{ramp}}(|\Delta_\parallel^{(\omega)}(t)|/r_r) > 0$, hence $|\Delta_\parallel^{(\omega)}(t)| \ge \frac32 r_r$ and $d(X_t u, X_t v) \ge \frac32 r_r$; passing to a maximizing sequence $\omega_{n_j} \to \omega_*$ gives $r_{r+1} \ge \frac32 r_r$.

For (b), take $\omega_* = \lim \omega_{n_j}$ as in Theorem 14.2 Part 1(c), so on $[\tau_r^{\mathrm{ts}}, T]$ ($T := \tau_{r+1}^{\mathrm{ts}}$) we have $|\Delta_\perp^{(\omega_*)}| \le 2 r_r$ and $\sup_{\tau_r^{\mathrm{ts}} \le s \le T}\int_s^T \phi_{\mathrm{ramp}}\,\sigma_{\omega_*}^{\mathrm{end}}\,d\tau \le 1$. If $L(T) := |\Delta_\parallel^{(\omega_*)}(T)| \le 2 r_r$, then $d_\varepsilon(X_T u, X_T v) \le 4 r_r < 700 r_r(1 + \mathcal R_*)$. Otherwise let $t_* \in [\tau_r^{\mathrm{ts}}, T)$ be the last time with $L(t_*) = 2 r_r$. On $[t_*, T]$, $L(\tau) \ge 2 r_r$ so $\phi_{\mathrm{ramp}}(L(\tau)/r_r) \equiv 1$ and $\Delta_\parallel^{(\omega_*)}(\tau)$ has constant sign. Putting $y(\tau) := \frac{L(\tau) + \frac12 r_r}{r_r}$ ($y(t_*) = \frac52$), the exact algebraic decomposition (line 4047) gives $y'(\tau) = \sigma_{\omega_*}^{\mathrm{end}}(\tau)\,y(\tau) + \frac{E_{\mathrm{Riesz}}(\tau)}{r_r}$ with $|E_{\mathrm{Riesz}}(\tau)| \le 256 r_r(R_{2^{-(k-1)}}(\tau, X_\tau u) + R_{2^{-(k-1)}}(\tau, X_\tau v))$. Setting $I(\tau) := \int_{t_*}^\tau \sigma_{\omega_*}^{\mathrm{end}}(s)\,ds$, integrating $\frac{d}{d\tau}(e^{-I(\tau)} y(\tau)) = e^{-I(\tau)}\frac{E_{\mathrm{Riesz}}(\tau)}{r_r}$ over $[t_*, T]$, and using $I(T) - I(s) = \int_s^T \sigma_{\omega_*}^{\mathrm{end}}\,d\tau \le 1$ for every $s \in [t_*, T]$ yields $y(T) \le \frac52 e + 256 e\,\mathcal R_*$, whence $d_\varepsilon(X_T u, X_T v) \le L(T) + 2 r_r = r_r(y(T) + \frac32) < 700 r_r(1 + \mathcal R_*)$. Part (c) then follows verbatim from Theorem 14.2 Part 2. $\square$

---

### 17.3 Complete Proof of `(H-COUPLE-END)` on the Smooth `refs/sweeping-parallel-bands.tex` Construction [PROVED — 2026-11-27 02:50 EST]

Referee Entry 30 (item 118) and Entry 31 (item 123) noted that verifying `(H-COUPLE-END)` rigorously on the full `refs/sweeping-parallel-bands.tex` construction (for arbitrary $B, J, p, \mu$, beyond small-$B, J$ numerics) was still open. Combining Theorem 17.2(1)'s quadratic fine-scale suppression with a uniform-$p$ bi-Lipschitz estimate and a boundary-distance logarithmic integral for $L^{2p}$-ball Hamiltonian rotations, we now prove `(H-COUPLE-END)` unconditionally on the entire construction.

**Theorem 17.3 (Unconditional proof of `(H-COUPLE-END)` on `refs/sweeping-parallel-bands.tex`).** *Let $B \ge 8$ be a multiple of $4$, $J \ge 1$ an integer, $h := B^{-J}$, $\varepsilon \in (0, \frac{1}{16})$ ($L := \log(1/\varepsilon)$), and let $b(t, z) = -g(1 - t, z)$ be any smooth divergence-free realization of Theorem 1 of `refs/sweeping-parallel-bands.tex` (with arbitrary $L^{2p_k}$-ball exponents $p_k \ge 1$ in Lemma 2 and total smooth error budget $\eta \in (0, \min(\frac18, \frac{h}{L})]$; in particular Corollary 1's $\eta = h^2$ satisfies this for all $n \ge 8$). Then $\operatorname{cost}(b) \ge \frac14 J$, and for **every** Borel probability measure $\mu$ on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$,*
$$
\iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+tube}}^{\mathrm{end}}(b; u, v)\,d\mu(u, v)
\ \le\ 57{,}000\,(1 + J)
\ \le\ 228{,}000\,\big(1 + \operatorname{cost}(b)\big).
\tag{17.15}
$$

*Proof.*
The smooth flow $b(t, z) = -g(1 - t, z)$ runs on pairwise disjoint consecutive time intervals, each realizing either:
- a **Type S** (pure vertical shear) step $S_t$ or $T_{R_I}(\Delta)$ ($b = (0, g_\alpha(t, x))$); or
- a **Type R** (column rotation) step $M_k$ ($1 \le k \le N_{\mathrm{rot}}$) on time interval $J_k$ at some width $\ell_k \in \{\ell_1, \dots, \ell_J\}$ ($\ell_j = B^{j-1} h$), consisting of $\frac{1}{\ell_k}$ disjoint identical copies of a smooth $L^{2p_k}$-ball rotation (from Lemma 2 of `refs/sweeping-parallel-bands.tex`, time-reversed and rescaled to rectangles $Z$ of sides $s_1 \times s_2 \in \{\ell_k\times\ell_k,\, 2\ell_k\times\ell_k,\, \frac12\ell_k\times\ell_k\}$) supported in a vertical strip $S_k \subset \mathbb T^2$ of horizontal width $\le 2\ell_k$.

At each width $\ell_j$, each of the $\frac{1}{\ell_j}$ columns $I$ has $1$ quarter-turn step $Q_I$ and (for $e \le 1 - 2\ell_j$) $2$ exchanges $E_I$ of $4$ half-turn steps each, so there are at most $\frac{9}{\ell_j}$ Type R steps at width $\ell_j$, and $N_{\mathrm{rot}} \le \sum_{j=1}^J \frac{9}{B^{j-1} h} \le \frac{9}{h(1 - 1/8)} < \frac{11}{h}$ steps in total. We establish three preliminary lemmas uniformly in $p \ge 1$.

*Lemma A (Uniform-$p$ turning, bi-Lipschitz, and cost lower bounds on $L^{2p}$-ball rotations).* Let $H_p(z) := \frac12\|z\|_{2p}^2$ on $G_p := \{H_p < \frac12\} \subset (-1, 1)^2$ ($p \ge 1$).
1. *(Pointwise turning)* Every level curve $\{H_p = \lambda\}$ ($0 < \lambda < \frac12$) is a centrally symmetric convex closed curve; its affine image in any rectangle $Z$ remains convex with antipodal tangents, and $\chi(H_p) \in [0, 1]$ slows trajectories uniformly along level curves. Hence every point $z \in \mathbb T^2$ turns its velocity direction monotonically by at most $\pi$ during any single step $M_k$: $\int_{J_k} |(b\cdot\nabla) n|(X_s z)\,ds \le \pi$ identically (and $= 0$ on every Type S step).
2. *(Uniform-$p$ bi-Lipschitz flow on $\{\alpha_k \le H_Z \le \beta_k\}$)* On $\partial G_p = \{\|z\|_{2p} = 1\}$, writing $a = x^{2p} \in [0, 1]$ and $b = 1 - a$ gives $|\nabla H_p(z)|^2 = a^{2 - 1/p} + b^{2 - 1/p} \in [\frac12, 1]$, so $|\nabla H_p(z)| \in [\frac{1}{\sqrt{2}}\|z\|_{2p},\; \|z\|_{2p}]$ for all $z \in \mathbb R^2$ and $p \ge 1$. Parametrizing $\partial G_p$ in polar coordinates $r(\theta) = (|\cos\theta|^{2p} + |\sin\theta|^{2p})^{-1/(2p)} \in [1, \sqrt{2}]$, we have $|r'(\theta)/r(\theta)| = \frac{||\cos\theta|^{2p-1}|\sin\theta| - |\sin\theta|^{2p-1}|\cos\theta||}{|\cos\theta|^{2p} + |\sin\theta|^{2p}} \le 1$, so $\sqrt{r^2 + (r')^2} \le \sqrt{2}\,r \le 2$; meanwhile for any $\hat u = r(\theta_1) e^{i\theta_1}, \hat v = r(\theta_2) e^{i\theta_2} \in \partial G_p$ with $\Delta\theta \in [0, \pi]$, the law of cosines gives $|\hat u - \hat v|^2 \ge 4 r_1 r_2 \sin^2(\frac{\Delta\theta}{2}) \ge \frac{4}{\pi^2}(\Delta\theta)^2$, so the shorter arc length along $\partial G_p$ satisfies $s(\hat u, \hat v) \le 2\Delta\theta \le \pi|\hat u - \hat v|$. Because the Hamiltonian flow $\Phi_t$ of $\nabla^\perp H_p$ is $1$-homogeneous ($\Phi_t(\lambda z) = \lambda\Phi_t(z)$) and preserves travel time along $\partial G_p$ (where speed $|\nabla H_p| \in [\frac{1}{\sqrt{2}}, 1]$), for any $u = \lambda_1\hat u$, $v = \lambda_2\hat v$ in $\{\alpha_k \le H_p \le \beta_k\}$ ($\lambda_i = \|z_i\|_{2p}$, so $|\lambda_2 - \lambda_1| \le |v - u|$ and $|\hat v - \hat u| \le \frac{1 + \sqrt{2}}{\lambda_1}|v - u|$),
   $$
   |\Phi_t(v) - \Phi_t(u)|
   \ \le\ |\lambda_2 - \lambda_1|\,|\Phi_t(\hat v)| + \lambda_1\,s\big(\Phi_t(\hat u), \Phi_t(\hat v)\big)
   \ \le\ \sqrt{2}\,|v - u| + \lambda_1\sqrt{2}\,\pi\,\frac{1 + \sqrt{2}}{\lambda_1}\,|v - u|
   \ <\ 12.2\,|v - u|.
   $$
   Applying the same to $\Phi_{-t}$ and rescaling to any rectangle $Z$ of aspect ratio $\max(s_1/s_2, s_2/s_1) \le 2$ (noting $\operatorname{diam}(Z) \le \sqrt{5}\ell_k < 0.28 < \frac12$, so $d_{\mathbb T^2} = |\cdot|_{\mathbb R^2}$ inside $Z$) yields $\frac{1}{25} d(u, v) \le d(X_t u, X_t v) \le 25\,d(u, v)$ for all $t \in J_k$ and all $u, v$ in the good core $\{\alpha_k \le H_Z \le \beta_k\}$.
3. *(Cost lower bound $\operatorname{cost}(b) \ge \frac14 J$)* Because total error area across all maps is $< \eta \le \frac18$, at each width $\ell_j$ at least half of the $\frac{1}{\ell_j^2}$ quarter-turn squares of $Q_I$ have cutoff error fraction $< \frac14$, forcing $\beta_k \ge \frac14$ on each such square. On $(-1, 1)^2$, the quarter-turn velocity $w = T_{\mathrm{qtr}}\chi(H_p)\nabla^\perp H_p$ ($T_{\mathrm{qtr}} = \frac12|G_p| \ge \frac{\pi}{2}$) is $C^\infty$ across the origin (as $\chi = 0$ near $0$) and equals $T_{\mathrm{qtr}}\nabla^\perp H_p$ on $\{H_p = \beta_k\}$ (perimeter $\ge 2\pi\sqrt{2\beta_k} > 8\sqrt{\beta_k}$, $|\nabla H_p| \ge \sqrt{\beta_k}$). Green's theorem gives $\iint_{G_p(\beta_k)} |\operatorname{curl} w| \ge \oint_{\{H_p = \beta_k\}} w\cdot d\ell \ge \frac32\cdot\sqrt{\beta_k}\cdot 8\sqrt{\beta_k} = 12\beta_k \ge 3$, so $\iint_{(-1, 1)^2} |D w|_F \ge \frac{3}{\sqrt{2}} > 2$. Rescaling to a square $Z$ of side $\ell_j$ multiplies $\iint |D w|_F$ by $\frac{\ell_j^2}{4}$, giving $\operatorname{cost}(Z) \ge \frac12\ell_j^2$ on at least $\frac{1}{2\ell_j^2}$ squares at width $\ell_j$, hence $\operatorname{cost}(\text{width } j) \ge \frac14$ and $\operatorname{cost}(b) \ge \frac14 J$.

Now partition $\mathbb T^2 = G \sqcup E_{\mathrm{err}}$, where $E_{\mathrm{err}}$ is the union of preimages of all smooth cutoff error sets across all maps ($|E_{\mathrm{err}}| < \eta$). We bound $m_{\mathrm{trans+tube}}^{\mathrm{end}}(b; u, v)$ across all pairs in four exhaustive cases.

*Case 1 (Error pairs: $u \in E_{\mathrm{err}}$ or $v \in E_{\mathrm{err}}$).* By Lemma A(1), every pair $(u, v) \in \mathbb T^2\times\mathbb T^2$ obeys $\int_0^1 (|(b\cdot\nabla) n|(X_s u) + |(b\cdot\nabla) n|(X_s v))\,ds \le 2\pi N_{\mathrm{rot}} < \frac{70}{h}$, so $m_{\mathrm{turn}}^{\mathrm{end}}(u, v) < \frac{700}{h}$ pointwise. Between consecutive Trigger-2 resets, strict geometric expansion $r_{r+1} \ge \frac32 r_r$ (from $\ge \varepsilon$ to $< \frac18$) allows at most $\lceil\log_{3/2}(1/(8\varepsilon))\rceil \le 3 L$ resets in $m_{\mathrm{trans+tube}}^{\mathrm{end}}$, so $m_{\mathrm{trans+tube}}^{\mathrm{end}}(u, v) \le 3 L(1 + \frac{700}{h}) \le \frac{2103 L}{h}$ pointwise. Integrating over $\mu(E_{\mathrm{err}}\times\mathbb T^2 \cup \mathbb T^2\times E_{\mathrm{err}}) \le 2\eta \le \frac{2 h}{L}$ yields $\le 4206$.

*Case 2 (Good pairs $(u, v) \in G\times G$: resets $I_r = [\tau_r^{\mathrm{end}}, \tau_{r+1}^{\mathrm{end}}]$ crossing an endpoint of some $J_k$ with $X_{\inf J_k} u \in S_k$ or $X_{\inf J_k} v \in S_k$).* Since the open reset intervals $(\tau_r^{\mathrm{end}}, \tau_{r+1}^{\mathrm{end}})$ are pairwise disjoint, each $J_k$ has at most $2$ resets crossing its two endpoints, and $\mu(\{X_{\inf J_k} u \in S_k \text{ or } X_{\inf J_k} v \in S_k\}) \le 2|S_k| \le 4\ell_k$. Summing $8\ell_k$ over at most $\frac{9}{\ell_j}$ steps at each width $\ell_j$ and over $j = 1, \dots, J$ gives $\le 72 J$.

*Case 3 (Good pairs $(u, v) \in G\times G$: resets $I_r \subset J_k$ strictly contained in a single Type R step $M_k$).* Fix $k$, put $z_u := X_{\inf J_k} u$, $z_v := X_{\inf J_k} v$, and let $T_k(u, v)$ count all resets $I_r \subset J_k$ in $m_{\mathrm{trans+tube}}^{\mathrm{end}}(u, v)$. By Lemma A(1), at most $\lfloor 20\pi \rfloor = 62$ Trigger-2 resets occur in $J_k$, dividing $J_k$ into at most $63$ Trigger-2-free subsegments.
- If neither $z_u$ nor $z_v$ lies in $\operatorname{supp}(M_k)$, both are stationary on $J_k$, so $T_k(u, v) = 0$ (as $r_{r+1} \ge \frac32 r_r$ is impossible).
- If both $z_u, z_v$ lie in the **same** rectangle $Z$ of $M_k$, then $(u, v) \in G\times G$ puts both in $\{\alpha_k \le H_Z \le \beta_k\}$, where Lemma A(2) gives $\max_{s, t \in J_k} \frac{d_\varepsilon(X_t u, X_t v)}{d_\varepsilon(X_s u, X_s v)} \le 625$, allowing at most $\lceil\log_{3/2}(625)\rceil = 16$ resets per Trigger-2-free subsegment and hence $T_k(u, v) \le 63\cdot 16 = 1008$. Integrating over $z_u \in Z$ (area $\le 2\ell_k^2$) gives $\le 2016\ell_k^2$ per rectangle $Z$, hence $\le 18{,}144\,J$ across all rectangles, steps, and widths.
- If $z_u \in Z$ and $z_v \notin Z$ (either stationary or in a distinct rectangle $Z' \ne Z$; the symmetric case $z_v \in Z, z_u \notin Z$ is identical), then because $Z$ and $Z'$ are invariant of diameter $< 3\ell_k$: if $d(z_u, z_v) \ge 40\ell_k$, then $d(X_s u, X_s v) \in [34\ell_k, 46\ell_k]$ for all $s \in J_k$ (ratio $\frac{46}{34} < \frac32$), so $T_k(u, v) = 0$. If $d(z_u, z_v) < 40\ell_k$, then $d(X_s u, X_s v) \le 46\ell_k$ on $J_k$, while conservation of $H_Z(X_s u) = H_Z(z_u) =: \frac12\lambda_u^2$ ($\lambda_u \in (0, 1)$) keeps $X_s u$ inside the rescaled $[-\lambda_u, \lambda_u]^2 \subset (-1, 1)^2$, at Euclidean distance at least $\delta_{\mathrm{edge}}(z_u) \ge \frac{\min(s_1, s_2)}{2}(1 - \lambda_u) \ge \frac{\ell_k}{4}(1 - \lambda_u)$ from $\partial Z$ and hence from $X_s v \notin Z$. Thus $T_k(u, v) \le 63\,\log_{3/2}(\frac{184}{1 - \lambda_u})$ (and $= 0$ if $46\ell_k \le \varepsilon$). Using $|\{H_p < \frac12\lambda^2\}| = |G_p|\lambda^2$ ($|G_p| \le 4$) and $\frac{s_1 s_2}{4}\cdot 2|G_p| \le 4\ell_k^2$, integrating over $z_u \in Z \cap G_Z$ yields
  $$
  \iint_{Z \cap G_Z} 63\,\log_{3/2}\!\left(\frac{184}{1 - \lambda}\right) dz
  \ \le\ 63\cdot 4\ell_k^2 \int_0^1 \lambda\log_{3/2}\!\left(\frac{184}{1 - \lambda}\right) d\lambda
  \ =\ 252\,\ell_k^2\,\frac{\frac12\log 184 + \frac34}{\log(3/2)}
  \ <\ 2092\,\ell_k^2.
  $$
  Doubling for the symmetric $z_v \in Z, z_u \notin Z$ case gives $< 4184\,\ell_k^2$ per rectangle $Z$, hence $\le 4184\cdot 9 J = 37{,}656\,J$ across all rectangles, steps, and widths.

*Case 4 (Good pairs $(u, v) \in G\times G$: resets $I_r$ during which neither $X_s u$ nor $X_s v$ enters $\operatorname{supp}(M_k)$ for any Type R step $M_k$ overlapping $I_r$).* Throughout $I_r$, both $X_s u$ and $X_s v$ experience only Type S pure vertical shears, so $X_{s, 1}(u) \equiv x_u$ and $X_{s, 1}(v) \equiv x_v$ are **constant** on $I_r$. Hence $|\Delta_1(s)| \equiv |\Delta_1(\tau_r^{\mathrm{end}})| \le r_r < 2 r_r$ on $I_r$, so Trigger 1 never fires at $\omega = e_2$. Since $\tau_{r+1}^{\mathrm{end}} \ge \tau_{e_2}^{\mathrm{end}, (r)}$ and Triggers 2 and 4 did not fire, **Trigger 3$^{\mathrm{end}}$ must fire at $\omega = e_2$**: $\int_{I_r} \phi_{\mathrm{ramp}}(|\Delta_2(s)|/r_r)\,\gamma_{e_2}^{\mathrm{end}}(s, u, v)\,ds \ge 1$.

Every Type S step has $\gamma_{e_2}^{\mathrm{end}} \equiv 0$. On each Type R step $M_k$ (width $\ell_k$, smooth time weight $\int_{J_k} \dot\beta_k = 1$), each rectangle $Z$ has compactly supported stream function $\psi_Z(z) = \pm\frac{s_1 s_2}{4} T_{\mathrm{rot}}\int_{H_p(\tilde z)}^{1/2} \chi(\lambda)\,d\lambda$ with $T_{\mathrm{rot}} \le |G_p| \le 4$ and $s_1 s_2 \le 2\ell_k^2$, so $\|\psi_Z\|_\infty \le \ell_k^2$. By Theorem 17.2(1)(b) (eq. 17.13), $\int_{J_k} \phi_{\mathrm{ramp}}\,\gamma_{e_2}^{\mathrm{end}}[M_k]\,ds \le \frac{4\ell_k^2}{r_r^2}$, and this integral **vanishes** unless $S_k$ intersects one of the two fixed vertical lines $\{x = x_u \pm \frac14 r_r\}$. At each fixed width $\ell_j$, any point $x_* \in \mathbb T$ belongs to at most $1$ strip $Q_I$ and at most $2\cdot 2\cdot 4 = 16$ strips $E_I$ (at most $17$ steps per line, $34$ steps across both lines). Summing over all **fine** widths $\ell_j < \frac{1}{100} r_r$ ($B \ge 8$) yields
$$
\sum_{\ell_j < \frac{1}{100} r_r} 34\cdot\frac{4\,\ell_j^2}{r_r^2}
\ \le\ \frac{136}{10{,}000}\cdot\frac{1}{1 - 8^{-2}}
\ <\ 0.014 \ <\ \frac12.
$$
Therefore, to reach integral $\ge 1$, **at least one** coarse/matched Type R step $M_k$ with $\ell_k \ge \frac{1}{100} r_r$ must satisfy $J_k \cap I_r \ne \emptyset$ and $\{x_u \pm \frac14 r_r\} \cap S_k \ne \emptyset$, which puts $X_{\inf J_k, 1}(u) = x_u \in S_k^{(25\ell_k)}$ (a strip of horizontal measure $\le 52\ell_k$). Moreover, because $u$ and $v$ are stationary throughout $J_k$ for any Case-4 reset overlapping $J_k$, no Case-4 reset can be contained inside $J_k$ (as $r_{r+1} \ge \frac32 r_r$ would fail); hence each fixed $J_k$ overlaps at most $2$ Case-4 resets of $(u, v)$. Integrating $2\cdot\mathbf 1_{\{X_{\inf J_k, 1}(u) \in S_k^{(25\ell_k)}\}}$ over $\mu$ ($\le 104\ell_k$) and summing over $\le \frac{9}{\ell_j}$ steps per width and $j = 1, \dots, J$ yields $\le 936\,J$.

Summing Cases 1–4 gives $\iint m_{\mathrm{trans+tube}}^{\mathrm{end}}(b; u, v)\,d\mu \le 4206 + (72 + 18{,}144 + 37{,}656 + 936) J = 4206 + 56{,}808 J \le 57{,}000(1 + J) \le 228{,}000(1 + \operatorname{cost}(b))$, proving (17.15). $\square$

---

### 17.4 Numerical Verification of Section 17 [NUMERICAL — 2026-11-27 02:50 EST]

Verified in `scripts/test_sec17_q0_and_bands_end.c` (`clang -O2 -Wall -Wextra -Werror -lm`, zero warnings, 5/5 `PASS`):
1. **`Test 1` (Theorem 17.1(1) window-adapted & aspect-ratio constants):** For $\rho_\delta = e^{-K_\delta/2}$ with $K_\delta = \max(6, \lceil \delta^{-1/2}(\log(e/\delta))^{-2}\rceil)$, exact dyadic Class III sum $/ A = 8845.3$ and max Class II $/ A = 2211.2$ (total $< 23{,}000$); for $\rho_\delta = \exp(-\delta^{-1/3})$, Class III $= 26{,}022.9$, max Class II $= 3009.7$; aspect-ratio sum max $/ A = 537.6 < 1600$ (`PASS`).
2. **`Test 2` (Theorem 17.1(2)–(3)):** Across $47$ random $20$-epoch no-fold flows ($U W < 0.95$), `max L1/causal = 0.315055 <= 1` and `max TV_x/AV = 0.624796 <= 1`. On the 3-step unstopped ($U \equiv 0$) slice-marginal flow (implemented with $C^2$ ramps) at $\delta \in \{0.10, 0.05, 0.025\}$, $A \in \{0.4700, 0.2425, 0.1229\} < 5\delta$ while $\int_{G_0(x_*)} \min(W, 1)\,dy \in \{0.6006, 0.5844, 0.5686\} \ge 0.50$ (`PASS`).
3. **`Test 3` (Theorem 17.2):** Oblique 4-Corner Stream-Function Identity matched to `9.39e-08`; high-frequency $L^1$ decay $(r|k|)^2\|\partial_\omega(b_q\cdot\omega)*K_{r,\omega}\|_1/\|D b_q\|_1 \in [0.0467, 0.3063] \le 0.405$ across $q = 3, \dots, 7$; Time-Signed `(H-COUPLE-TS)` detected steady hyperbolic saddle (`stretch = 54.60`, `m_ts = 2`, `max_seg = 5.585 < 700`) while annihilating rapidly time-oscillating saddles (`net stretch = 1.00`, `m_end = 2` vs `m_ts = 0`) (`PASS`).
4. **`Test 4` (Theorem 17.3 lemmas):** Across $p \in \{1, 2, 4, 16, 64\}$, $L^{2p}$-ball bi-Lipschitz ratio saturated in `[0.618, 1.615]` (inside proved `[1/12.2, 12.2]`), Green's-theorem cost lower bound increased `3.489 -> 5.613 >= 2.0`, worst-case opposite-stripe fine-rotation decay gave exact quadratic scaling $\gamma_{e_2}^{\mathrm{end}} / (4(\ell/r_r)^2) = 0.061$ across $\ell/r_r \in \{0.10, 0.05, 0.025\}$, and the boundary-distance integral coefficient equaled `2086.69 < 2092` (`PASS`).
5. **`Test 5` (Construct §16 4-step folding flow audit, per Referee Entry 31 item 123):** On Construct Theorem 16.2(4)'s smooth 4-step folding flow ($\lambda = \frac{1}{32}$, $A = 0.3750$, $4096$ multi-scale pairs), $\mathbb E[m_{\mathrm{trans+tube}}^{\mathrm{end}}] = 0.00220$, $\mathbb E[m_{\mathrm{trans+tube}}^{\mathrm{end}}]/A = 0.00586$, $\mathbb E[m_{\mathrm{trans+tube}}^{\mathrm{end}}]/(A_V A_H) = 0.062$ (`PASS`). Additionally, `scratch/diag_sec17.c` audited stationary/moving miter joints, Z-order compact eddies and point vortices, and 16-mode multi-scale Fourier flows, finding $\mathbb E[m_{\mathrm{trans+tube}}^{\mathrm{end}}] = \mathbb E[m_{\mathrm{trans+tube}}^{\mathrm{ts}}] = 0.000$ on all six flows (all turning caught by Trigger 2).

---

## 18. Breaking Carbon's $\alpha_c = \frac12$ Barrier via Coarea $L^1$/$L^2$, Grid-Localized De-Concentration, and Per-Slice Verification of `(H-COUPLE-WEAK)` (2026-11-27 03:22 EST)

Motivated by `refs/carbon-notes.md` §20 (Theorems 20.1–20.2) and the Referee Entry 32 precision note on Theorem 17.3, this section resolves three core problems for the general-flow reset couplings `(H-COUPLE-WEAK)` (`refs/carbon-notes.md` eq. 20.1), `(H-COUPLE-TS)` (Theorem 17.2), and `(H-COUPLE-END)` (Theorem 16.2):
1. **Unconditional resolution of Carbon's $\alpha_c = \frac12$ scale-zooming barrier for ALL general smooth divergence-free flows (`Theorem 18.1`):** Carbon Theorem 20.2 showed that global $L^2$ Loomis–Whitney dyadic cost-time summation covers scales $r_r \ge \operatorname{cost}(b|_I)^\alpha$ for $\alpha < \frac12$ and hits an exact linear-in-$\delta$ barrier at $\alpha_c = \frac12$ on the crossed-dipole flow $b_\delta$. By combining a local non-periodic Loomis–Whitney inequality on $4$ shifted dyadic spatial grids, an exact torus isoperimetric inequality, a zero-slack shifted two-grid cost-time partition, and a **coarea level-set perimeter split** at threshold $\Lambda = \delta_{k, m}^{1/2}$ ($L^1$ Markov below $\Lambda$, weighted $L^2$ Markov above $\Lambda$, with $\sqrt{a b}\min(a, b) \le a b$), we prove unconditionally that **every** smooth divergence-free flow obeys $\iint m_{\mathrm{trans+\bullet}}^{\ge c_0\,\mathrm{cost}^{1/2}}\,d\mu \le (1 + \frac{1.2\cdot 10^7}{c_0}) A$ ($\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$), with zero additive constant and zero logarithmic loss—crushing Carbon's $\alpha_c = \frac12$ flow $b_\delta$ and all multi-scale/vortex/step-shear/bump superpositions simultaneously.
2. **Grid-localized Loomis–Whitney past $\alpha = \frac12$, unconditional Lagrangian-strain elimination at all scales, and the $N\times N$-tiled Carbon sub-$\frac12$ barrier (`Theorem 18.2`):** Replacing global $L^2$ Loomis–Whitney by its $4$-grid localized square-sum $\mathcal E_R(b|_I)$ pushes the general-flow exponent strictly past $\frac12$ to every $\alpha < \frac{1}{2 - \gamma}$ whenever spatial concentration obeys $\theta_R(t) \le C_{\mathrm{conc}} R^\gamma$—in particular to **every $\alpha \in (0, 1)$** for all time-varying rational-slope straight-streamline shears (including all arbitrary-$m_{\mathrm{sw}}$ pure $S_V + S_H$ flows, where $\theta_R(t) \le \frac54 R$). Simultaneously, all $c_1$-strained resets ($\int_{I_r}(|D b(X_t u)| + |D b(X_t v)|)\,dt \ge c_1$) contribute $\le \frac{2}{c_1} A$ unconditionally at **every** scale $r_r \ge \varepsilon$ (eliminating Trotterized hyperbolic saddles and point-vortex cores). Conversely, tiling Carbon's $b_\delta$ into $N^2$ disjoint copies inside $[0, \rho]^2$ yields an explicit smooth flow $b_{\delta, N}$ of cost $\delta$ with zero Lagrangian strain and turning along active trajectories, linear active reset measure $c_1\delta$ at arbitrarily tiny scale $r_0 = c_0 C_0^{-1/2}\delta^{1/2}/N$ down to $\varepsilon$, exact $N^2$-cancellation under $\mathcal E_R$, and $E_\varepsilon(\mu, X_1) = O(\delta)$ (audited per `SHARP-TARGET.md`: satisfies `(S1)` and cannot mix at cost $o(L/\log L)$).
3. **Complete whole-flow and per-unit-cost-slice proof of `(H-COUPLE-WEAK)`, `(H-COUPLE-TS)`, and `(H-COUPLE-END)` on `refs/sweeping-parallel-bands.tex` (`Theorem 18.3`):** Addressing Referee Entry 32 item 127's precision point, we extend Theorem 17.3 to all three couplings in both whole-flow form ($\le 57{,}000(1 + J) \le 228{,}000(1 + \operatorname{cost}(b))$) and **per-unit-cost-slice** form with a fresh reset partition ($\le 38{,}000$, uniform in all $B \ge 8$, $J \ge 1$, $p_k \ge 1$, $\eta \le \min(\frac18, \frac{h}{L})$, and all admissible $\mu$).

---

### 18.1 Coarea $L^1$/$L^2$ Critical-Exponent Theorem at $\alpha_c = \frac12$ for All General Smooth Flows [PROVED — 2026-11-27 03:22 EST]

For any smooth divergence-free $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with instantaneous cost density $w(t) := \|D_x b(t)\|_{L^1(\mathbb T^2; |\cdot|_F)}$ and total cost $A := \int_0^1 w(t)\,dt$, any $\varepsilon \in (0, \frac{1}{16})$, any coupling label $\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$ (referring respectively to $m_{\mathrm{trans+weak}}$ of `refs/carbon-notes.md` Theorem 20.1, $m_{\mathrm{trans+tube}}^{\mathrm{end}}$ of Theorem 16.2, and $m_{\mathrm{trans+tube}}^{\mathrm{ts}}$ of Theorem 17.2), and any $c_0 > 0$, $\alpha > 0$, let $m_{\mathrm{trans+\bullet}}^{\ge c_0\,\mathrm{cost}^\alpha}(b; u, v)$ denote the number of completed resets $I_r = [\tau_r^\bullet, \tau_{r+1}^\bullet]$ counted in $m_{\mathrm{trans+\bullet}}(b; u, v)$ whose initial scale $r_r := d_\varepsilon(X_{\tau_r^\bullet} u, X_{\tau_r^\bullet} v)$ and intrinsic reset cost $\delta_r := \operatorname{cost}(b|_{I_r}) = \int_{\tau_r^\bullet}^{\tau_{r+1}^\bullet} w(t)\,dt$ satisfy
$$
r_r \ \ge\ c_0\,\delta_r^\alpha.
\tag{18.1}
$$

**Theorem 18.1 (Local Loomis–Whitney, torus isoperimetry, and unconditional coarea $L^1$/$L^2$ reset bound at $\alpha_c = \frac12$).**
1. *(Self-contained geometric ingredients)*
   - *(a) Local non-periodic Loomis–Whitney on squares:* *For every square $Q = [x_0, x_0 + R]\times[y_0, y_0 + R] \subset \mathbb R^2$ ($R > 0$), every scalar $f \in C^1(\overline Q; \mathbb R)$ with mean $\bar f_Q := \frac{1}{R^2}\iint_Q f$, and every vector field $v \in C^1(\overline Q; \mathbb R^2)$ with mean $\bar v_Q$,*
     $$
     \|f - \bar f_Q\|_{L^2(Q)} \ \le\ \|\partial_x f\|_{L^1(Q)} + \|\partial_y f\|_{L^1(Q)} \ \le\ \sqrt{2}\,\|\nabla f\|_{L^1(Q; |\cdot|_2)},
     \qquad
     \|v - \bar v_Q\|_{L^2(Q)} \ \le\ \sqrt{2}\,\|D_x v\|_{L^1(Q; |\cdot|_F)}.
     \tag{18.2}
     $$
   - *(b) Torus Loomis–Whitney and exact torus isoperimetric inequality:* *Every $f \in C^1(\mathbb T^2; \mathbb R)$ with global mean $\bar f$ satisfies $\|f - \bar f\|_{L^2(\mathbb T^2)} \le \frac{1}{\sqrt{2}}\|\nabla f\|_{L^1(\mathbb T^2; |\cdot|_2)}$ (and every $v \in C^1(\mathbb T^2; \mathbb R^2)$ satisfies $\|v - \bar v\|_{L^2(\mathbb T^2)} \le \frac{1}{\sqrt{2}}\|D_x v\|_{L^1(\mathbb T^2; |\cdot|_F)}$, recovering `refs/carbon-notes.md` eq. 20.3). Consequently, for every $g \in C^\infty(\mathbb T^2; \mathbb R)$, a.e. level $\lambda \in \mathbb R$ (with superlevel set $E_\lambda := \{g > \lambda\}$ and perimeter $P(\lambda) := \mathcal H^1(\{g = \lambda\})$), and every partition $\mathcal G_R^{(a, b)}$ of $\mathbb T^2$ into $R\times R$ dyadic squares ($R = 2^{-n} \le \frac14$, $a, b \in \{0, \frac12 R\}$),*
     $$
     \sum_{Q \in \mathcal G_R^{(a, b)}} \|\mathbf 1_{E_\lambda} - \overline{\mathbf 1_{E_\lambda}}_Q\|_{L^1(Q)}
     \ \le\ \|\mathbf 1_{E_\lambda} - |E_\lambda|\|_{L^1(\mathbb T^2)}
     \ =\ 2\,|E_\lambda|(1 - |E_\lambda|)
     \ \le\ P(\lambda)^2.
     \tag{18.3}
     $$
   - *(c) Grid-localized level-set $L^2$ inequality:* *For every $g \in C^\infty(\mathbb T^2; \mathbb R)$ and a.e. $\lambda \in \mathbb R$, every dyadic scale $R = 2^{-n} \le \frac14$ ($n \ge 2$) and shift $(a, b) \in \{0, \frac12 R\}^2$ satisfy*
     $$
     \sum_{Q \in \mathcal G_R^{(a, b)}} \|\mathbf 1_{E_\lambda} - \overline{\mathbf 1_{E_\lambda}}_Q\|_{L^2(Q)}^2
     \ \le\ \frac{1}{\sqrt{2}}\,R\,P(\lambda),
     \qquad\text{and}\qquad
     \|\mathbf 1_{E_\lambda} - |E_\lambda|\|_{L^2(\mathbb T^2)}^2 \ \le\ \frac{1}{2\sqrt{2}}\,P(\lambda).
     \tag{18.4}
     $$
2. *(Unconditional general-flow resolution of the critical exponent $\alpha_c = \frac12$)* *For **every** smooth divergence-free velocity field $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ of total cost $A \ge 0$, **every** $\varepsilon \in (0, \frac{1}{16})$, **every** $c_0 > 0$, **every** coupling $\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$, and **every** Borel probability measure $\mu$ on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$,*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{\ge c_0\,\mathrm{cost}^{1/2}}(b; u, v)\,d\mu(u, v)
   \ \le\ \left(1 + \frac{1.2 \times 10^7}{c_0}\right) A.
   \tag{18.5}
   $$
   *In particular, on Carbon's $\alpha_c = \frac12$ crossed-dipole flow $b_\delta$ (`refs/carbon-notes.md` Theorem 20.2(3), where $r_0 = c_0\delta^{1/2}$ and $\operatorname{cost}(b_\delta) = \delta$), (18.5) holds unconditionally with right-hand side $O(\delta)$, and likewise on arbitrary multi-scale, vortex, 1D-shear, and repeated-bump superpositions.*

*Proof.*
**Part 1.** *(a)* For $(x, y) \in Q = [x_0, x_0 + R]\times[y_0, y_0 + R]$, set $\bar f_1(y) := \frac{1}{R}\int_{x_0}^{x_0 + R} f(x', y)\,dx'$, $\bar f_2(x) := \frac{1}{R}\int_{y_0}^{y_0 + R} f(x, y')\,dy'$, $F_1(y) := \int_{x_0}^{x_0 + R}|\partial_x f(\xi, y)|\,d\xi$, and $F_2(x) := \int_{y_0}^{y_0 + R}|\partial_y f(x, \eta)|\,d\eta$. By the fundamental theorem of calculus, $|f(x, y) - \bar f_1(y)| \le F_1(y)$ and $|\bar f_1(y) - \bar f_Q| = |\frac{1}{R}\int_{y_0}^{y_0 + R}(\bar f_1(y) - \bar f_1(y'))\,dy'| \le \frac{1}{R}\|\partial_y f\|_{L^1(Q)}$, so $|f(x, y) - \bar f_Q| \le F_1(y) + \frac{1}{R}\|\partial_y f\|_{L^1(Q)}$. Symmetrically, $|f(x, y) - \bar f_Q| \le F_2(x) + \frac{1}{R}\|\partial_x f\|_{L^1(Q)}$. Multiplying the two bounds and integrating over $(x, y) \in Q$ (the factors separate in $x$ and $y$) yields
$$
\|f - \bar f_Q\|_{L^2(Q)}^2
\ \le\ \left(\int_{y_0}^{y_0 + R} F_1(y)\,dy + \|\partial_y f\|_{L^1(Q)}\right)\left(\int_{x_0}^{x_0 + R} F_2(x)\,dx + \|\partial_x f\|_{L^1(Q)}\right)
\ =\ \big(\|\partial_x f\|_{L^1(Q)} + \|\partial_y f\|_{L^1(Q)}\big)^2,
$$
and Cauchy–Schwarz $|\partial_x f| + |\partial_y f| \le \sqrt{2}|\nabla f|_2$ gives the scalar bound in (18.2). For $v = (v_1, v_2)$, Minkowski's inequality in $\mathbb R^2$ applied to the vector-valued integral $\iint_Q (|\nabla v_1|_2, |\nabla v_2|_2)$ gives $\|\nabla v_1\|_{L^1(Q)}^2 + \|\nabla v_2\|_{L^1(Q)}^2 \le \|D_x v\|_{L^1(Q; |\cdot|_F)}^2$, proving the vector bound in (18.2).

*(b)* On $\mathbb T^2$, any two points $x, x' \in \mathbb T$ are joined by two arcs of complementary lengths, so $|f(x, y) - f(x', y)| \le \frac12\int_{\mathbb T}|\partial_x f(\xi, y)|\,d\xi$ and likewise $|\bar f_1(y) - \bar f| \le \frac12\|\partial_y f\|_{L^1(\mathbb T^2)}$. Repeating the product-and-integrate argument of (a) gains a factor $\frac14$ in $L^2$ squared, yielding $\|f - \bar f\|_{L^2(\mathbb T^2)} \le \frac12(\|\partial_x f\|_{L^1} + \|\partial_y f\|_{L^1}) \le \frac{1}{\sqrt{2}}\|\nabla f\|_{L^1(\mathbb T^2; |\cdot|_2)}$ (and for vector fields, $\le \frac{1}{\sqrt{2}}\|D_x v\|_{L^1(\mathbb T^2; |\cdot|_F)}$ by Minkowski in $\mathbb R^2$). Now let $g \in C^\infty(\mathbb T^2; \mathbb R)$; by Sard's theorem, a.e. $\lambda \in \mathbb R$ is a regular value of $g$ whose level curve $\Gamma_\lambda = \{g = \lambda\}$ is a smooth compact $1$-manifold. Approximating $\mathbf 1_{E_\lambda}$ by $\psi_\eta(g - \lambda)$ ($\psi_\eta \in C^\infty(\mathbb R;[0, 1])$, $\psi_\eta' \ge 0$, $\operatorname{supp}(\psi_\eta') \subset (-\eta, \eta)$, $\int\psi_\eta' = 1$) gives $\|\nabla(\psi_\eta(g - \lambda))\|_{L^1(\mathbb T^2)} = \int_{-\eta}^\eta \psi_\eta'(s)\mathcal H^1(\{g = \lambda + s\})\,ds \to P(\lambda)$ as $\eta \to 0^+$ (by stability of regular level sets). Letting $\eta \to 0^+$ in the torus $L^2$ bound gives $|E_\lambda|(1 - |E_\lambda|) = \|\mathbf 1_{E_\lambda} - |E_\lambda|\|_{L^2(\mathbb T^2)}^2 \le \frac12 P(\lambda)^2$, hence $\|\mathbf 1_{E_\lambda} - |E_\lambda|\|_{L^1(\mathbb T^2)} = 2|E_\lambda|(1 - |E_\lambda|) \le P(\lambda)^2$. For any grid $\mathcal G_R^{(a, b)}$, writing $p_Q := |E_\lambda \cap Q|/|Q|$ gives $\|\mathbf 1_{E_\lambda} - p_Q\|_{L^1(Q)} = 2|Q|\,p_Q(1 - p_Q)$; since $p \mapsto p(1 - p)$ is concave and $\sum_Q |Q|\,p_Q = |E_\lambda|$, Jensen's inequality gives $\sum_Q 2|Q|\,p_Q(1 - p_Q) \le 2|E_\lambda|(1 - |E_\lambda|) \le P(\lambda)^2$, proving (18.3).

*(c)* By Sard's theorem applied simultaneously to $g$ on $\mathbb T^2$ and to the restriction of $g$ to the countably many $1$-dimensional edges and $0$-dimensional corners of all grids $\mathcal G_{2^{-n}}^{(a, b)}$ ($n \ge 2$, $a, b \in \{0, 2^{-n-1}\}$), a.e. $\lambda \in \mathbb R$ is a regular value of $g$ such that $\Gamma_\lambda$ avoids all grid corners and intersects all grid edges transversely (so $\mathcal H^1(\Gamma_\lambda \cap \partial Q) = 0$ and $\mathcal H^1(\Gamma_{\lambda + s}\cap Q) \to \mathcal H^1(\Gamma_\lambda \cap Q)$ as $s \to 0$). Applying (18.2) to $\psi_\eta(g - \lambda)$ on each $Q \in \mathcal G_R^{(a, b)}$ and letting $\eta \to 0^+$ yields $\|\mathbf 1_{E_\lambda} - p_Q\|_{L^2(Q)}^2 \le 2\,\mathcal H^1(\Gamma_\lambda \cap Q)^2$. Combined with the trivial variance bound $\|\mathbf 1_{E_\lambda} - p_Q\|_{L^2(Q)}^2 = R^2 p_Q(1 - p_Q) \le \frac14 R^2$ via $\min(u, v) \le \sqrt{u v}$, we get
$$
\|\mathbf 1_{E_\lambda} - \overline{\mathbf 1_{E_\lambda}}_Q\|_{L^2(Q)}^2
\ \le\ \min\!\left(2\,\mathcal H^1(\Gamma_\lambda \cap Q)^2,\; \frac14 R^2\right)
\ \le\ \frac{1}{\sqrt{2}}\,R\,\mathcal H^1(\Gamma_\lambda \cap Q).
$$
Summing over $Q \in \mathcal G_R^{(a, b)}$ (using $\mathcal H^1(\Gamma_\lambda \cap \partial Q) = 0$) gives the first bound in (18.4); similarly $\min(\frac12 P(\lambda)^2, \frac14) \le \frac{1}{2\sqrt{2}} P(\lambda)$ gives the second bound.

**Part 2.** If $A = 0$, $b(t, \cdot)$ is spatially constant for all $t$, so $d_\varepsilon(X_t u, X_t v)$ is constant and $m_{\mathrm{trans+\bullet}} \equiv 0$. Assume $A > 0$.

*Step 1 (Zero-slack shifted two-grid cost-time partition).* Set $C(t) := \int_0^t w(\tau)\,d\tau$ ($C(0) = 0$, $C(1) = A$) and $t^-(c) := \inf\{t \in [0, 1] : C(t) = c\}$ for $c \in [0, A]$. Put $K := \lceil A\rceil \ge 1$, $T_0 := 0$, $T_k := t^-(k)$ for $1 \le k \le K - 1$, and $T_K := 1$. The blocks $B_k := [T_{k-1}, T_k]$ ($1 \le k \le K$) have pairwise disjoint interiors and exact costs $A_k := \int_{B_k} w(t)\,dt \in (0, 1]$ with $\sum_{k=1}^K A_k = A$. On each block $B_k$ and each dyadic level $m \ge 0$ ($\delta_{k, m} := 2^{-m} A_k$), define two grids of cost subintervals of length $\delta_{k, m}$:
- Grid $\sigma = 0$: $\mathcal C_{k, m, j}^{(0)} := [C(T_{k-1}) + j\,\delta_{k, m},\; C(T_{k-1}) + (j + 1)\,\delta_{k, m}]$ ($0 \le j \le 2^m - 1$);
- Grid $\sigma = 1$ (for $m \ge 1$): $\mathcal C_{k, m, j}^{(1)} := [C(T_{k-1}) + (j - \frac12)\,\delta_{k, m},\; C(T_{k-1}) + (j + \frac12)\,\delta_{k, m}]$ ($1 \le j \le 2^m - 1$).

Map each cost interval $[a, b] = \mathcal C_{k, m, j}^{(\sigma)}$ to the time interval $I_{k, m, j}^{(\sigma)} := [t^-(a), t^-(b)] \subset B_k$. Then $\int_{I_{k, m, j}^{(\sigma)}} w(t)\,dt = \delta_{k, m}$ identically, and for each fixed $(k, m, \sigma)$ the intervals $I_{k, m, j}^{(\sigma)}$ have pairwise disjoint interiors in $B_k$, so $\sum_j \int_{I_{k, m, j}^{(\sigma)}} F(t)\,dt \le \int_{B_k} F(t)\,dt$ for every nonnegative integrable $F$.

Consider any completed reset $I_r = [\tau_r^\bullet, \tau_{r+1}^\bullet]$ of $(u, v)$ counted in $m_{\mathrm{trans+\bullet}}^{\ge c_0\,\mathrm{cost}^{1/2}}(b; u, v)$. Because $r_{r+1} \ge \frac32 r_r > r_r$ (by Carbon Theorem 20.1(2a), Theorem 16.2(1), or Theorem 17.2(2)), $X_t u - X_t v$ is nonconstant on $I_r$, forcing $\delta_r = C(\tau_{r+1}^\bullet) - C(\tau_r^\bullet) > 0$ strictly. Because the open cost-intervals $J_r := (C(\tau_r^\bullet), C(\tau_{r+1}^\bullet))$ are pairwise disjoint across $r$, at most $K - 1 = \lceil A\rceil - 1 < A$ resets contain an interior block boundary $k \in \{1, \dots, K - 1\}$. Every remaining reset has $J_r \subset (C(T_{k-1}), C(T_k))$ for a unique block $k \in \{1, \dots, K\}$. Choose the unique $m \ge 0$ such that $\frac14\delta_{k, m} < \delta_r \le \frac12\delta_{k, m}$ (or $m = 0$ if $\delta_r > \frac12 A_k$). Then $J_r$ has length $\delta_r \le \frac12\delta_{k, m}$ (when $m \ge 1$), so it contains at most one integer multiple of $\delta_{k, m}$: if none, $J_r$ lies in a unique Grid-$0$ interval $\mathcal C_{k, m, j}^{(0)}$; if it contains $C(T_{k-1}) + j\delta_{k, m}$ ($1 \le j \le 2^m - 1$), then $J_r \subset \mathcal C_{k, m, j}^{(1)}$ (and when $m = 0$, $J_r \subset \mathcal C_{k, 0, 0}^{(0)}$). Thus every non-boundary reset is assigned to a cell $I = I_{k, m, j}^{(\sigma)}$ satisfying:
1. $\delta_r \le \delta_{k, m} < 4\,\delta_r$, so $r_r \ge c_0\,\delta_r^{1/2} > \frac{c_0}{2}\,\delta_{k, m}^{1/2}$;
2. at most $3$ completed resets of $(u, v)$ can be assigned to the same cell $I_{k, m, j}^{(\sigma)}$ (since their open cost-intervals $J_r \subset \mathcal C_{k, m, j}^{(\sigma)}$ are pairwise disjoint and each has length $\delta_r > \frac14\delta_{k, m}$, and $4\cdot\frac14 = 1$);
3. setting $[\tilde\tau_r, \tilde\tau_{r+1}] := I_r \cap I_{k, m, j}^{(\sigma)} \subset I_{k, m, j}^{(\sigma)}$, the deleted subintervals $[\tau_r^\bullet, \tilde\tau_r]$ and $[\tilde\tau_{r+1}, \tau_{r+1}^\bullet]$ have $C$ constant (hence $w = 0$ a.e. and $b(t, \cdot)$ spatially constant), so $X_t u - X_t v$ is constant on each deleted piece and attains the same values on $[\tilde\tau_r, \tilde\tau_{r+1}]$ as on $I_r$.

*Step 2 (Same-square spatial localization).* For a reset assigned to $I = I_{k, m, j}^{(\sigma)}$, assign its spatial scale $n \ge 1$ as follows: put $n := 1$ ($R := \frac12$) if $r_r \in [\frac{1}{12}, \frac{1}{\sqrt{2}}]$, and let $n \ge 2$ ($R := 2^{-n} \le \frac14$) be the unique integer with $\frac16 R \le r_r < \frac13 R$ if $r_r < \frac{1}{12}$. Note that in both cases, $r_r > \frac{c_0}{2}\delta_{k, m}^{1/2}$ forces $2^{-n} > \frac{c_0}{3}\delta_{k, m}^{1/2}$ (for $n = 1$, $\frac{c_0}{2}\delta_{k, m}^{1/2} < \frac{1}{\sqrt{2}} \implies \frac{c_0}{3}\delta_{k, m}^{1/2} < \frac{\sqrt{2}}{3} < \frac12$; for $n \ge 2$, $\frac13 2^{-n} > \frac{c_0}{2}\delta_{k, m}^{1/2} \implies 2^{-n} > \frac{3 c_0}{2}\delta_{k, m}^{1/2} > \frac{c_0}{3}\delta_{k, m}^{1/2}$). Define
$$
\tilde v_R(t, z) \ :=\ \begin{cases}
|b(t, z) - \bar b(t)|_2 & \text{if } n = 1 \ (R = \frac12), \\
\displaystyle\sum_{a, b \in \{0, \frac12 R\}} |b(t, z) - \bar b_{Q_{a, b}(z)}(t)|_2 & \text{if } n \ge 2 \ (R = 2^{-n} \le \frac14),
\end{cases}
$$
where $Q_{a, b}(z) \in \mathcal G_R^{(a, b)}$ is the unique square containing $z$. Since $d(X_{\tilde\tau_r} u, X_{\tilde\tau_r} v) \le r_r < \frac32 r_r \le d(X_{\tilde\tau_{r+1}} u, X_{\tilde\tau_{r+1}} v)$, let $t_* \in (\tilde\tau_r, \tilde\tau_{r+1}]$ be the first time at which $d(X_{t_*} u, X_{t_*} v) = \frac32 r_r$. For $n \ge 2$ and every $t \in [\tilde\tau_r, t_*]$, $d_\infty(X_t u, X_t v) \le d(X_t u, X_t v) \le \frac32 r_r < \frac12 R$; since the grid boundaries of the $0$- and $\frac12 R$-shifted grids alternate at spacing $\frac12 R$ in each coordinate, at least one shift $(a, b) \in \{0, \frac12 R\}^2$ places $X_t u$ and $X_t v$ in the **same** square $Q = Q_{a, b}(X_t u) = Q_{a, b}(X_t v)$, giving $|b(t, X_t u) - b(t, X_t v)|_2 \le |b(t, X_t u) - \bar b_Q(t)|_2 + |b(t, X_t v) - \bar b_Q(t)|_2 \le \tilde v_R(t, X_t u) + \tilde v_R(t, X_t v)$ (and trivially for $n = 1$ by subtracting $\bar b(t)$). Since $d$ on $\mathbb T^2$ is $1$-Lipschitz along $C^1$ curves, integrating over $[\tilde\tau_r, t_*] \subset I$ yields
$$
\frac12 r_r \ \le\ d(X_{t_*} u, X_{t_*} v) - d(X_{\tilde\tau_r} u, X_{\tilde\tau_r} v)
\ \le\ \int_I \tilde v_R(t, X_t u)\,dt + \int_I \tilde v_R(t, X_t v)\,dt,
$$
so $\max\big(\int_I \tilde v_R(t, X_t u)\,dt,\; \int_I \tilde v_R(t, X_t v)\,dt\big) \ge \frac14 r_r \ge \frac{1}{24} R$ (for $n = 1$, $\frac14 r_r \ge \frac{1}{48} = \frac{1}{24} R$; for $n \ge 2$, $\frac14 r_r \ge \frac{1}{24} R$).

*Step 3 (Coarea level-set perimeter split at $\Lambda := \delta_{k, m}^{1/2}$).* On $\{t \in I : w(t) = 0\}$, $\tilde v_R(t, \cdot) \equiv 0$. On $\{t \in I : w(t) > 0\}$, normalize $\hat b(t, z) := b(t, z)/w(t)$, so $\|\nabla\hat b_\iota(t)\|_{L^1(\mathbb T^2; |\cdot|_2)} \le 1$ for $\iota \in \{1, 2\}$. Writing $m_\iota(t) := \min_{\mathbb T^2} \hat b_\iota(t, \cdot)$, $M_\iota(t) := \max_{\mathbb T^2} \hat b_\iota(t, \cdot)$, $E_{\iota, \lambda}(t) := \{\hat b_\iota(t, \cdot) > \lambda\}$, and $\widehat P_\iota(t, \lambda) := \mathcal H^1(\{\hat b_\iota(t, \cdot) = \lambda\})$, the coarea formula gives $\int_{m_\iota(t)}^{M_\iota(t)} \widehat P_\iota(t, \lambda)\,d\lambda = \|\nabla\hat b_\iota(t)\|_{L^1(\mathbb T^2)} \le 1$. Split $\hat b_\iota(t, z) - m_\iota(t) = \hat b_{\iota, \le \Lambda}(t, z) + \hat b_{\iota, > \Lambda}(t, z)$ at the $n$-independent perimeter cutoff $\Lambda := \delta_{k, m}^{1/2}$:
$$
\hat b_{\iota, \le \Lambda}(t, z) := \int_{\{\widehat P_\iota(t, \lambda) \le \Lambda\}} \mathbf 1_{E_{\iota, \lambda}(t)}(z)\,d\lambda,
\qquad
\hat b_{\iota, > \Lambda}(t, z) := \int_{\{\widehat P_\iota(t, \lambda) > \Lambda\}} \mathbf 1_{E_{\iota, \lambda}(t)}(z)\,d\lambda.
$$
Using $|\cdot|_2 \le |\cdot|_1$ on $\mathbb R^2$ gives $\tilde v_R(t, z) \le w(t)(\hat v_{R, \le \Lambda}(t, z) + \hat v_{R, > \Lambda}(t, z))$, where $\hat v_{R, \le \Lambda}$ (resp. $\hat v_{R, > \Lambda}$) sums $|\hat b_{\iota, \le \Lambda} - \overline{\hat b_{\iota, \le \Lambda}}_Q|$ (resp. $> \Lambda$) over $\iota \in \{1, 2\}$ and the $4$ grids (or the single torus cell for $n = 1$). By Part 1(b)–(c) and Minkowski's inequality (in $L^1$ for $\le \Lambda$ and in $L^2$ for $> \Lambda$, noting that for $n = 1$ the single-grid constants are even smaller):
$$
\|\hat v_{R, \le \Lambda}(t, \cdot)\|_{L^1(\mathbb T^2)}
\ \le\ 4 \sum_{\iota=1}^2 \int_{\{\widehat P_\iota(t, \lambda) \le \Lambda\}} \widehat P_\iota(t, \lambda)^2\,d\lambda,
$$
$$
\|\hat v_{R, > \Lambda}(t, \cdot)\|_{L^2(\mathbb T^2)}^2
\ \le\ 2\cdot 16\cdot \frac{R}{\sqrt{2}} \sum_{\iota=1}^2 \left(\int_{\{\widehat P_\iota(t, \lambda) > \Lambda\}} \widehat P_\iota(t, \lambda)^{1/2}\,d\lambda\right)^2
\ =\ 16\sqrt{2}\,R \sum_{\iota=1}^2 \left(\int_{\{\widehat P_\iota(t, \lambda) > \Lambda\}} \widehat P_\iota(t, \lambda)^{1/2}\,d\lambda\right)^2.
$$

*Step 4 (Markov bounds and exact dyadic $(n, j, m)$ summation).* Splitting the threshold $\frac{1}{24} R = \frac{1}{96} R + \frac{1}{32} R$, any pair with a reset assigned to $I = I_{k, m, j}^{(\sigma)}$ at scale $n$ satisfies either $\int_I w(t)\hat v_{R, \le \Lambda}(t, X_t z)\,dt \ge \frac{1}{96} R$ (Event 1) or $\int_I w(t)\hat v_{R, > \Lambda}(t, X_t z)\,dt \ge \frac{1}{32} R$ (Event 2) for $z = u$ or $z = v$. Using $\mu_1, \mu_2 \le \mathrm{Leb}$, measure preservation of $X_t$, $L^1$ Markov on Event 1, and weighted Cauchy–Schwarz $(\int_I w\hat v\,dt)^2 \le \delta_{k, m}\int_I w\hat v^2\,dt$ plus $L^2$ Markov on Event 2:
$$
\mu(\text{Event 1}) \ \le\ \frac{2\cdot 96}{R}\cdot 4 \int_I w(t)\sum_{\iota=1}^2 \int_{\{\widehat P_\iota \le \delta_{k, m}^{1/2}\}} \widehat P_\iota^2\,d\lambda\,dt
\ =\ \frac{768}{R}\int_I w(t)\sum_{\iota=1}^2 \int_{\{\widehat P_\iota \le \delta_{k, m}^{1/2}\}} \widehat P_\iota^2\,d\lambda\,dt,
$$
$$
\mu(\text{Event 2}) \ \le\ \frac{2\,\delta_{k, m}}{(\frac{1}{32} R)^2}\cdot 16\sqrt{2}\,R \int_I w(t)\sum_{\iota=1}^2 \left(\int_{\{\widehat P_\iota > \delta_{k, m}^{1/2}\}} \widehat P_\iota^{1/2}\,d\lambda\right)^2 dt
\ =\ \frac{32{,}768\sqrt{2}\,\delta_{k, m}}{R}\int_I w(t)\sum_{\iota=1}^2 \left(\int_{\{\widehat P_\iota > \delta_{k, m}^{1/2}\}} \widehat P_\iota^{1/2}\,d\lambda\right)^2 dt.
$$
Multiplying by $3$ (at most $3$ resets per pair per $I_{k, m, j}^{(\sigma)}$), summing $\frac{1}{R} = 2^n$ over all $n \ge 1$ with $2^{-n} > \frac{c_0}{3}\delta_{k, m}^{1/2}$ ($\sum 2^n < \frac{6}{c_0\,\delta_{k, m}^{1/2}}$), summing over $j$ ($\sum_j \int_{I_{k, m, j}^{(\sigma)}} \le \int_{B_k}$) and $\sigma \in \{0, 1\}$ (factor $2$), and finally summing over $m \ge 0$ ($\delta_{k, m} = 2^{-m} A_k$) via Tonelli's theorem gives, for each fixed $t \in B_k$ and $\iota \in \{1, 2\}$ (writing $c_g := \frac{1}{1 - 2^{-1/2}} = 2 + \sqrt{2}$):
- in Event 1: $\sum_{m=0}^\infty \delta_{k, m}^{-1/2} \int_{\{\widehat P_\iota \le \delta_{k, m}^{1/2}\}} \widehat P_\iota^2\,d\lambda = \int \widehat P_\iota^2\big(\sum_{\delta_{k, m}^{1/2} \ge \widehat P_\iota} \delta_{k, m}^{-1/2}\big)\,d\lambda \le c_g \int \widehat P_\iota\,d\lambda \le c_g$;
- in Event 2: expanding the square in $(\lambda, \mu)$ and applying the elementary identity $\sqrt{a b}\,\min(a, b) \le a b$ ($a, b \ge 0$),
  $$
  \sum_{m=0}^\infty \delta_{k, m}^{1/2}\left(\int_{\{\widehat P_\iota > \delta_{k, m}^{1/2}\}} \widehat P_\iota^{1/2}\,d\lambda\right)^2
  \ =\ \iint \widehat P_\iota(\lambda)^{1/2}\widehat P_\iota(\mu)^{1/2} \left(\sum_{\delta_{k, m}^{1/2} < \min(\widehat P_\iota(\lambda), \widehat P_\iota(\mu))} \delta_{k, m}^{1/2}\right) d\lambda\,d\mu
  \ \le\ c_g\left(\int \widehat P_\iota\,d\lambda\right)^2 \ \le\ c_g.
  $$
Integrating $w(t)$ over $B_k$ ($\int_{B_k} w = A_k$) and summing over $\iota \in \{1, 2\}$ and $k = 1, \dots, K$ ($\sum_k A_k = A$) gives non-boundary contribution $\le \frac{6\cdot 6\cdot 2\cdot c_g}{c_0}(768 + 32{,}768\sqrt{2})\,A = \frac{72(2 + \sqrt{2})(768 + 32{,}768\sqrt{2})}{c_0}\,A < \frac{1.2 \times 10^7}{c_0}\,A$. Adding the $< A$ block-boundary resets proves (18.5). $\square$

---

### 18.2 Grid-Localized Loomis–Whitney Beyond $\alpha = \frac12$, Unconditional Lagrangian-Strain Elimination, and the $N\times N$-Tiled Carbon Sub-$\frac12$ Barrier [PROVED — 2026-11-27 03:22 EST]

Theorem 18.1 resolves $\alpha_c = \frac12$ universally, leaving only the strictly sub-$\frac12$ regime $r_r \ll \operatorname{cost}(b|_{I_r})^{1/2}$. We now show: (1) localizing Loomis–Whitney to the $4$ shifted $R$-grids pushes the exponent strictly past $\frac12$ to every $\alpha < \frac{1}{2 - \gamma}$ under spatial de-concentration $\theta_R \le C_{\mathrm{conc}} R^\gamma$—in particular to **every $\alpha < 1$** on all straight-streamline shears (including all-$m_{\mathrm{sw}}$ pure $S_V + S_H$ flows); (2) large-Lagrangian-strain resets are eliminated unconditionally down to $r_r = \varepsilon$; and (3) tiling Carbon's $b_\delta$ $N\times N$ times produces an explicit smooth zero-strain flow hitting linear reset measure $c_1\delta$ at arbitrarily tiny scale $r_0 = c_0 C_0^{-1/2}\delta^{1/2}/N$ down to $\varepsilon$ (while obeying `(S1)` and exact $N^2$-cancellation under the $4$-grid bound).

For any smooth $b$, time interval $I \subset [0, 1]$, and dyadic scale $R = 2^{-n} \le \frac14$ ($n \ge 2$), define the **grid-localized $L^2$-cost functional** and **spatial concentration ratio**:
$$
\mathcal E_R(b|_I) \ :=\ \int_I \left(\sum_{a, b \in \{0, \frac12 R\}} \sum_{Q \in \mathcal G_R^{(a, b)}} \|D_x b(t)\|_{L^1(Q; |\cdot|_F)}^2\right)^{1/2} dt,
\qquad
\theta_R(t) \ :=\ \max_{a, b \in \{0, \frac12 R\}} \max_{Q \in \mathcal G_R^{(a, b)}} \frac{\|D_x b(t)\|_{L^1(Q; |\cdot|_F)}}{\|D_x b(t)\|_{L^1(\mathbb T^2; |\cdot|_F)}}
\tag{18.6}
$$
(setting $\theta_R(t) := 0$ when $w(t) = 0$). Call a completed reset $I_r = [\tau_r^\bullet, \tau_{r+1}^\bullet]$ **$c_1$-strained** ($c_1 > 0$) if $\int_{I_r}(|D_x b(t, X_t u)|_F + |D_x b(t, X_t v)|_F)\,dt \ge c_1$, and denote the count of such resets by $m_{\mathrm{trans+\bullet}}^{\mathrm{strain} \ge c_1}(b; u, v)$.

**Theorem 18.2 (Grid-localized Loomis–Whitney past $\alpha = \frac12$, strain elimination, and $N\times N$-tiled Carbon sub-$\frac12$ barrier).** *Let $\varepsilon \in (0, \frac{1}{16})$, $\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$, and $\mu$ be any Borel probability measure on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$.*
1. *(Grid-localized Loomis–Whitney and beyond-$\frac12$ de-concentration exponent)*
   - *(a)* *For every smooth divergence-free $b$, time interval $I \subset [0, 1]$, and dyadic scale $R = 2^{-n} \le \frac14$ ($n \ge 2$),*
     $$
     \mu\!\left(\left\{\text{reset } I_r \text{ with } I_r \cap I \text{ carrying } d(X_{t_*} u, X_{t_*} v) = \tfrac32 r_r,\; r_r \in \Big[\tfrac16 R, \tfrac13 R\Big)\right\}\right)
     \ \le\ \frac{9216\,\mathcal E_R(b|_I)^2}{R^2}.
     \tag{18.7}
     $$
   - *(b)* *If $b$ satisfies $\theta_R(t) \le C_{\mathrm{conc}}\,R^\gamma$ for a.e. $t \in [0, 1]$ and all $R = 2^{-n} \le \frac14$ (for some $\gamma \in (0, 2)$ and $C_{\mathrm{conc}} \ge 1$), then for **every** $\alpha \in (0, \frac{1}{2 - \gamma})$ and $c_0 > 0$,*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{\ge c_0\,\mathrm{cost}^\alpha}(b; u, v)\,d\mu(u, v)
     \ \le\ \left(27{,}649 + \frac{221{,}184\,C_{\mathrm{conc}}\,\big(\frac{4^\alpha}{3 c_0}\big)^{2 - \gamma}}{\big(1 - 2^{-(2 - \gamma)}\big)\big(1 - 2^{-(1 - \alpha(2 - \gamma))}\big)}\right) A.
     \tag{18.8}
     $$
   - *(c) Straight-streamline shears and all-$m_{\mathrm{sw}}$ pure $S_V + S_H$ flows:* *If for a.e. $t \in [0, 1]$, $b(t, z) = g(t, p(t) x + q(t) y)\,e(t)$ is a smooth periodic straight-streamline shear ($(p(t), q(t)) \in \mathbb Z^2\setminus\{(0, 0)\}$, $e(t) \perp (p(t), q(t))$, $|e(t)| = 1$, $g(t, \cdot) \in C^\infty(\mathbb T; \mathbb R)$), then $\theta_R(t) \le R(R + \frac{1}{\max(|p(t)|, |q(t)|)}) \le \frac54 R$ for all $R \le \frac14$ (and $\theta_R(t) \le R$ for axis-aligned $S_V + S_H$ shears). Hence (18.8) holds with $\gamma = 1$, $C_{\mathrm{conc}} = \frac54$ for **every** $\alpha \in (0, 1)$:*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{\ge c_0\,\mathrm{cost}^\alpha}(b; u, v)\,d\mu(u, v)
     \ \le\ \left(27{,}649 + \frac{552{,}960\,\frac{4^\alpha}{3 c_0}}{1 - 2^{-(1 - \alpha)}}\right) A.
     \tag{18.9}
     $$
2. *(Unconditional elimination of strained resets at all scales $r_r \ge \varepsilon$)* *For **every** smooth divergence-free $b$ of cost $A \ge 0$ and every $c_1 > 0$,*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{\mathrm{strain} \ge c_1}(b; u, v)\,d\mu(u, v)
   \ \le\ \frac{2}{c_1}\,A.
   \tag{18.10}
   $$
3. *($N\times N$-tiled Carbon sub-$\frac12$ barrier down to $r_0 = \varepsilon$ and `SHARP-TARGET.md` audit)* *Let $\tilde b_0 \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be Carbon's reference crossed-dipole flow supported in $(0.1, 0.9)^2$ (with smooth time bumps on $[0, \frac12]$ and $[\frac12, 1]$ and exact cost $C_0 := \operatorname{cost}(\tilde b_0) > 0$). For every $\delta \in (0, \frac14 C_0]$ ($\rho := \sqrt{\delta / C_0} \le \frac12$) and every integer $N \ge 1$ ($\rho_N := \rho / N$), the $N\times N$-tiled smooth divergence-free flow*
   $$
   b_{\delta, N}(t, z) \ :=\ \sum_{i, j = 0}^{N - 1} \rho_N\,\tilde b_0\!\left(t,\; \frac{z - (i\rho_N, j\rho_N)}{\rho_N}\right)\mathbf 1_{[i\rho_N, (i+1)\rho_N]\times[j\rho_N, (j+1)\rho_N]}(z)
   \tag{18.11}
   $$
   *satisfies:*
   - *(a)* *$\operatorname{cost}(b_{\delta, N}) = \delta$ identically (independent of $N$);*
   - *(b)* *at initial scale $r_0 := \frac{1}{40}\rho_N = \frac{1}{40\sqrt{C_0}}\frac{\delta^{1/2}}{N}$ (reaching any scale down to $\varepsilon$ as $N$ grows), with $\mu_{\delta, N}(du, dv) := \mathrm{Leb}(du)\,\delta_{u + (0, r_0)}(dv)$, there is an active set $G_{\delta, N}$ of measure $|G_{\delta, N}| = c_1\delta$ ($c_1 := \frac{4\cdot 10^{-4}}{C_0}$, independent of $N$) on which both Lagrangian strain $\int_0^1(|D_x b_{\delta, N}(t, X_t u)|_F + |D_x b_{\delta, N}(t, X_t v)|_F)\,dt = 0$ and Lagrangian turning $m_{\mathrm{turn}}(u, v) = 0$ vanish identically, while $\min_{\omega \in S^1}\max_{t \in [0, 1]}|\Delta_\perp^{(\omega)}(t)| > 2.05\,r_0 > 2 r_0$, forcing $m_{\mathrm{trans+\bullet}}(b_{\delta, N}; u, v) \ge 1$ and $\mu_{\delta, N}(\{m_{\mathrm{trans+\bullet}} \ge 1\}) \ge c_1\delta$;*
   - *(c)* *at $R \in [\rho_N, 2\rho_N)$, $\mathcal E_R(b_{\delta, N})^2 / r_0^2 \le C\,\delta$ (exact $N^2$-cancellation vs global $\operatorname{cost}^2/r_0^2 = C' N^2\delta$);*
   - *(d) `SHARP-TARGET.md` audit:* *$X_1$ is the identity outside $[0, \rho]^2$ (area $\delta/C_0$) and obeys $\|D_x X_1\|_{L^\infty(\mathbb T^2)} \le C_{\mathrm{Lip}}$ uniformly in $(\delta, N)$, so for every admissible $\mu$ and $\varepsilon \in (0, \frac14]$, $E_\varepsilon(\mu, X_1) \le \frac{2\log^+ C_{\mathrm{Lip}}}{C_0}\,\delta$ (and any $M$-step concatenation of cost $A = M\delta$ obeys $E_\varepsilon(\mu, X_1) \le \frac{2\log^+ C_{\mathrm{Lip}}}{C_0} A$); thus $b_{\delta, N}$ satisfies `(S1)`, `(H-COUPLE-WEAK/END/TS)`, and cannot mix at cost $o(L/\log L)$.*

*Proof.*
1. *(a)* By Theorem 18.1(1)(a) on each $Q \in \mathcal G_R^{(a, b)}$ and Cauchy–Schwarz over the $4$ grids $(a, b) \in \{0, \frac12 R\}^2$, $\|\tilde v_R(t, \cdot)\|_{L^2(\mathbb T^2)}^2 \le 4\sum_{a, b}\sum_{Q \in \mathcal G_R^{(a, b)}} 2\|D_x b(t)\|_{L^1(Q; |\cdot|_F)}^2$. By Minkowski's integral inequality in $L^2(\mathbb T^2)$ and measure preservation of $X_t$, $\|\int_I \tilde v_R(t, X_t\cdot)\,dt\|_{L^2(\mathbb T^2)} \le 2\sqrt{2}\,\mathcal E_R(b|_I)$. Applying $L^2$ Markov at threshold $\frac{1}{24} R$ (from Step 2 of Theorem 18.1, with factor $2$ for $u$ and $v$) yields $\frac{2\cdot 8\,\mathcal E_R(b|_I)^2}{(R/24)^2} = \frac{9216\,\mathcal E_R(b|_I)^2}{R^2}$, proving (18.7).
   *(b)* Use the exact cost-time shifted two-grid partition $\{I_{k, m, j}^{(\sigma)}\}$ of Theorem 18.1(2) Step 1. Block-boundary crossings contribute $< A$. For large-scale resets $r_r \in [\frac{1}{12}, \frac{1}{\sqrt{2}}]$ ($n = 1$) assigned to $I = I_{k, m, j}^{(\sigma)}$, Theorem 18.1(1)(b) gives $\|\int_I |b(t, X_t\cdot) - \bar b(t)|_2\,dt\|_{L^2(\mathbb T^2)} \le \frac{1}{\sqrt{2}}\delta_{k, m}$, so $L^2$ Markov at threshold $\frac{1}{48}$ gives $\mu(\text{reset in } I,\; r_r \ge \frac{1}{12}) \le \frac{2\cdot\frac12\delta_{k, m}^2}{(1/48)^2} = 2304\,\delta_{k, m}^2$; multiplying by $3$ (multiplicity), summing over $\le 2^m$ intervals in Grid $0$ and $\le 2^m - 1$ in Grid $1$ ($\le 6\cdot 2304\cdot 2^{-m} A_k^2 \le 13{,}824\cdot 2^{-m} A_k$), over $m \ge 0$ ($\sum 2^{-m} = 2$), and over $k$ gives $\le 27{,}648 A$. For $n \ge 2$ ($R = 2^{-n} \le \frac14$), since $\sum_{Q \in \mathcal G_R^{(a, b)}} \|D_x b(t)\|_{L^1(Q)}^2 \le \theta_R(t)\,w(t)^2 \le C_{\mathrm{conc}} R^\gamma w(t)^2$, we have $\mathcal E_R(b|_I) \le 2 C_{\mathrm{conc}}^{1/2} R^{\gamma/2}\delta_{k, m}$, so (18.7) gives $\le 36{,}864\,C_{\mathrm{conc}}\,\delta_{k, m}^2 / R^{2 - \gamma}$. Every reset with $r_r \ge c_0\delta_r^\alpha$ has $r_r > c_0 4^{-\alpha}\delta_{k, m}^\alpha$, hence $R > 3 c_0 4^{-\alpha}\delta_{k, m}^\alpha$. Summing $R^{-(2-\gamma)}$ over $n \ge 2$ gives $\le \frac{(4^\alpha / (3 c_0))^{2-\gamma}}{1 - 2^{-(2-\gamma)}}\delta_{k, m}^{-\alpha(2-\gamma)}$. Multiplying by $3$ (multiplicity) and $2$ (two grids), summing over $j$ ($\sum_j \delta_{k, m}^{2 - \alpha(2-\gamma)} \le A_k(2^{-m})^{1 - \alpha(2-\gamma)}$ since $A_k \le 1$ and $1 - \alpha(2-\gamma) > 0$), over $m \ge 0$, and over $k$, and adding $27{,}649 A$ yields (18.8).
   *(c)* For $b(t, z) = g(t, p x + q y)\,e(t)$ with $(p, q) \in \mathbb Z^2\setminus\{(0, 0)\}$, $|D_x b(t, z)|_F = \sqrt{p^2 + q^2}\,|g'(t, p x + q y)|$ and $\|D_x b(t)\|_{L^1(\mathbb T^2)} = \sqrt{p^2 + q^2}\int_{\mathbb T}|g'(t, s)|\,ds$. Assuming WLOG $|p| \ge |q|$ ($|p| \ge 1$), for any square $Q = [x_0, x_0 + R]\times[y_0, y_0 + R]$ ($R \le \frac14$) and each fixed $y$, the interval $x \mapsto p x + q y \bmod 1$ of length $|p| R$ covers at most $\lceil |p| R\rceil \le |p| R + 1$ periods of $\mathbb T$, so $\int_{x_0}^{x_0 + R}|g'(t, p x + q y)|\,dx \le \frac{|p| R + 1}{|p|}\int_{\mathbb T}|g'(t, s)|\,ds = (R + \frac{1}{|p|})\int_{\mathbb T}|g'|$. Integrating over $y \in [y_0, y_0 + R]$ gives $\theta_R(t) \le R(R + \frac{1}{|p|}) \le \frac54 R$ (and for $(p, q) \in \{(\pm 1, 0), (0, \pm 1)\}$, $\int_{x_0}^{x_0 + R}|g'(x)|\,dx \le \int_{\mathbb T}|g'|$ gives $\theta_R(t) \le R$). Substituting $\gamma = 1$, $C_{\mathrm{conc}} = \frac54$ into (18.8) proves (18.9).
2. Because the open reset intervals $(\tau_r^\bullet, \tau_{r+1}^\bullet)$ of $(u, v)$ are pairwise disjoint, $m_{\mathrm{trans+\bullet}}^{\mathrm{strain} \ge c_1}(b; u, v) \le \frac{1}{c_1}\int_0^1(|D_x b(t, X_t u)|_F + |D_x b(t, X_t v)|_F)\,dt$. Integrating against $\mu$ (using $\mu_1, \mu_2 \le \mathrm{Leb}$ and measure preservation of $X_t$) yields (18.10).
3. Disjointness of $\operatorname{supp}(\tilde b_0(t, \cdot)) \subset (0.1, 0.9)^2$ across tiles makes $b_{\delta, N}$ smooth and divergence-free. On each tile $Q_{i, j}$, $D_x b_{\delta, N}(t, z) = (D_x\tilde b_0)(t, \frac{z - (i\rho_N, j\rho_N)}{\rho_N})$, so each tile has cost $\rho_N^2 C_0 = \delta / N^2$, summing to $\operatorname{cost}(b_{\delta, N}) = \delta$. Rescaling Carbon Theorem 20.2(3) onto each tile $Q_{i, j}$ (with active plateau $\widetilde G = [0.35, 0.37]\times[0.335, 0.355]$ of area $4\cdot 10^{-4}$ strictly inside the zero-velocity region while $X_t v$ translates rigidly strictly inside the constant-velocity plateaus) gives $|G_{\delta, N}| = N^2\rho_N^2\cdot 4\cdot 10^{-4} = c_1\delta$, zero strain and turning along $(X_t u, X_t v)$, and $\min_\omega\max_t|\Delta_\perp^{(\omega)}(t)| > 2.05\,r_0$, proving (a)–(b). At $R \in [\rho_N, 2\rho_N)$, each $Q \in \mathcal G_R^{(a, b)}$ meets at most $9$ tiles $Q_{i, j}$, so $\|D_x b_{\delta, N}(t)\|_{L^1(Q)} \le 9\frac{w(t)}{N^2}$ on $O(N^2)$ squares, giving $\mathcal E_R(b_{\delta, N}) \le C\frac{\delta}{N}$ and $\mathcal E_R^2 / r_0^2 \le C'\delta$, proving (c). For (d), the scaling $X_t(z) = (i\rho_N, j\rho_N) + \rho_N \widetilde X_t(\frac{z - (i\rho_N, j\rho_N)}{\rho_N})$ on $Q_{i, j}$ gives $\|D_x X_1\|_{L^\infty(\mathbb T^2)} = \|D_x\widetilde X_1\|_{L^\infty(\mathbb T^2)} =: C_{\mathrm{Lip}}$ (independent of $\delta, N$) while $X_1 = \mathrm{id}$ off $[0, \rho]^2$ (area $\delta/C_0$), yielding $E_\varepsilon(\mu, X_1) \le \frac{2\log^+ C_{\mathrm{Lip}}}{C_0}\delta$ (and subadditivity across $M$ concatenations). $\square$

---

### 18.3 Whole-Flow and Per-Unit-Cost-Slice Proof of `(H-COUPLE-WEAK)`, `(H-COUPLE-TS)`, and `(H-COUPLE-END)` on `refs/sweeping-parallel-bands.tex` [PROVED — 2026-11-27 03:22 EST]

Referee Entry 32 (item 127) confirmed Theorem 17.3 (`(H-COUPLE-END)` on the full `refs/sweeping-parallel-bands.tex` flow) as `Correct` and asked for the **per-unit-cost-slice** form (with a fresh reset partition on any unit-cost subinterval, matching the unit-cost hypothesis `(H-COUPLE-END)` / `(H-COUPLE-TS)` / `(H-COUPLE-WEAK)`). Using a Green's-theorem lower bound valid on all three rectangle shapes of `refs/sweeping-parallel-bands.tex` ($s_1\times s_2 \in \{\ell_k\times\ell_k,\, 2\ell_k\times\ell_k,\, \frac12\ell_k\times\ell_k\}$), we now prove **both** forms simultaneously for all three couplings—with a universal slice constant $38{,}000$ independent of $B$ and $J$ (even when $J \gg B$).

**Theorem 18.3 (Unconditional whole-flow and per-unit-cost-slice verification of `(H-COUPLE-WEAK)`, `(H-COUPLE-TS)`, and `(H-COUPLE-END)` on `refs/sweeping-parallel-bands.tex`).** *Let $B \ge 8$ be a multiple of $4$, $J \ge 1$ an integer, $h := B^{-J}$, $\varepsilon \in (0, \frac{1}{16})$ ($L := \log(1/\varepsilon)$), and let $b(t, z) = -g(1 - t, z)$ be any smooth divergence-free realization of Theorem 1 of `refs/sweeping-parallel-bands.tex` with arbitrary $L^{2p_k}$-ball exponents $p_k \ge 1$ and total smooth error budget $\eta \in (0, \min(\frac18, \frac{h}{L})]$. Then for **every** coupling $\bullet \in \{\mathrm{end}, \mathrm{ts}, \mathrm{weak}\}$ and **every** Borel probability measure $\mu$ on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$:*
1. *(Whole-flow form)*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}(b; u, v)\,d\mu(u, v)
   \ \le\ 57{,}000\,(1 + J)
   \ \le\ 228{,}000\,\big(1 + \operatorname{cost}(b)\big).
   \tag{18.12}
   $$
2. *(Per-unit-cost-slice form, fresh reset partition)* *For **every** subinterval $I_{\mathrm{slice}} = [t_a, t_b] \subset [0, 1]$ with $\operatorname{cost}(b|_{I_{\mathrm{slice}}}) \le 1$, let $b_{\mathrm{slice}}(\tilde t, z) := (t_b - t_a)\,b(t_a + \tilde t(t_b - t_a), z)$ ($\tilde t \in [0, 1]$) be the time-rescaled unit-cost slice flow (evaluated with a fresh reset partition starting at $\tilde t = 0$). Then uniformly in $B, J, p_k, \eta, I_{\mathrm{slice}}, \varepsilon, \mu$,*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}(b_{\mathrm{slice}}; u, v)\,d\mu(u, v)
   \ \le\ 38{,}000.
   \tag{18.13}
   $$

*Proof.*
1. *(Whole-flow form for all three couplings).* All three couplings $\bullet \in \{\mathrm{end}, \mathrm{ts}, \mathrm{weak}\}$ share identical Triggers 1, 2, and 4, identical turning count $m_{\mathrm{turn}}^\bullet$, and strict geometric expansion $r_{r+1} \ge \frac32 r_r$ on every counted reset. Consequently, Cases 1, 2, and 3 of Theorem 17.3 apply **verbatim** to $m_{\mathrm{trans+tube}}^{\mathrm{ts}}$ and $m_{\mathrm{trans+weak}}$ with the exact same bounds ($4206$, $72 J$, $18{,}144 J$, and $37{,}656 J$). In Case 4 (resets $I_r$ during which neither $X_s u$ nor $X_s v$ enters $\operatorname{supp}(M_k)$ for any overlapping Type R step $M_k$), $X_{s, 1} u \equiv x_u$ and $X_{s, 1} v \equiv x_v$ are constant on $I_r$, so Trigger 1 never fires at $\omega = e_2$ and Trigger 3$^\bullet$ must fire at $\omega = e_2$. Every Type S pure vertical shear $(0, g_\alpha(t, x))$ has $F_{e_2} \equiv 0$, $\sigma_{e_2}^{\mathrm{end}} \equiv 0$, and $\gamma_{e_2}^{\mathrm{end}} \equiv 0$ identically (both end squares share the same $x$-coordinates). On each Type R step $M_k$:
   - for $\bullet = \mathrm{ts}$, $\sup_{s \in [\tau_r, t]} \int_s^t \phi_{\mathrm{ramp}}\,\sigma_{e_2}^{\mathrm{end}}\,d\tau \le \int_{\tau_r}^t \phi_{\mathrm{ramp}}\,\gamma_{e_2}^{\mathrm{end}}\,d\tau$, so fine widths $\ell_j < \frac{1}{100} r_r$ contribute $< 0.014 < \frac12$;
   - for $\bullet = \mathrm{weak}$, by `refs/carbon-notes.md` Theorem 20.1(2a), $\frac{|\mathcal J_{\mathrm{ramp}}^{(e_2)}([\tau_r, t]; u, v)|}{\frac13(\max_{[\tau_r, t]}|\Delta_2| + \frac12 r_r)} \le 3\int_{\tau_r}^t \phi_{\mathrm{ramp}}\,\gamma_{e_2}^{\mathrm{end}}\,ds$, so fine widths $\ell_j < \frac{1}{100} r_r$ contribute $< 3\cdot 0.014 = 0.042 < \frac12$.
   In all three cases, at least one coarse/matched Type R step $M_k$ with $\ell_k \ge \frac{1}{100} r_r$ must overlap $I_r$ and meet $\{x_u \pm \frac14 r_r\}$, yielding the exact same Case-4 bound $\le 936 J$ and hence (18.12).

2. *(Per-unit-cost-slice form).* Fix any $I_{\mathrm{slice}} = [t_a, t_b] \subset [0, 1]$ with $\operatorname{cost}(b|_{I_{\mathrm{slice}}}) \le 1$. We first prove an all-shape Green's-theorem cost bound on every Type R step $M_k$ ($1 \le k \le N_{\mathrm{rot}}$, width $\ell_k$). Each $M_k$ rotates $\frac{1}{\ell_k}$ disjoint identical rectangles $Z$ of sides $s_1 \times s_2 \in \{\ell_k\times\ell_k \text{ (quarter turn, } T_{\mathrm{rot}} = \frac12|G_p| > \frac32\text{)},\; 2\ell_k\times\ell_k,\; \ell_k\times\ell_k,\; \frac12\ell_k\times\ell_k \text{ (half turns in } E_I\text{, } T_{\mathrm{rot}} = |G_p| > 3\text{)}\}$, with total area $\sum_{Z \in M_k} |Z| = \frac{s_1 s_2}{\ell_k} \ge \frac12\ell_k$. On a rescaled rectangle $Z$, $w_Z(x, y) = (\frac{s_1}{2}\tilde w_1, \frac{s_2}{2}\tilde w_2)$ with $\tilde w = T_{\mathrm{rot}}\chi(H_p)\nabla^\perp H_p$. Along every positively oriented level curve $\{H_p = \beta\}$, $(d\tilde x, d\tilde y) = \frac{\tilde w}{|\tilde w|}d\tilde s$, so both $\tilde w_1 d\tilde x \ge 0$ and $\tilde w_2 d\tilde y \ge 0$ pointwise; hence $w_Z\cdot d\ell = \frac{s_1^2}{4}\tilde w_1 d\tilde x + \frac{s_2^2}{4}\tilde w_2 d\tilde y \ge \frac{\min(s_1, s_2)^2}{4}\tilde w\cdot d\tilde\ell$. If the smooth cutoff error area inside $Z$ satisfies $|E_{\mathrm{err}, k}\cap Z| < \frac14|Z|$, then $4 - 2(\beta_Z - \alpha_Z)|G_p| < 1 \implies \beta_Z > \frac{3}{2|G_p|} \ge \frac38 > \frac14$. By Green's theorem and $|\operatorname{curl} w_Z| \le \sqrt{2}|D w_Z|_F$:
   - for $Q_I$ ($s_1 = s_2 = \ell_k$, $|Z| = \ell_k^2$, $T_{\mathrm{rot}} > \frac32$): $\operatorname{cost}(Z) \ge \frac{1}{\sqrt{2}}\cdot\frac{\ell_k^2}{4}\cdot 12\beta_Z \ge \frac{3}{4\sqrt{2}}\ell_k^2 > \frac12|Z|$;
   - for $E_I$ ($T_{\mathrm{rot}} > 3$): on $2\ell_k\times\ell_k$ or $\ell_k\times\ell_k$, $\operatorname{cost}(Z) \ge \frac{1}{\sqrt{2}}\cdot\frac{\ell_k^2}{4}\cdot 24\beta_Z \ge \frac{3}{2\sqrt{2}}\ell_k^2 > \ell_k^2 \ge \frac12|Z|$; on $\frac12\ell_k\times\ell_k$ ($|Z| = \frac12\ell_k^2$), $\operatorname{cost}(Z) \ge \frac{1}{\sqrt{2}}\cdot\frac{\ell_k^2}{16}\cdot 24\beta_Z \ge \frac{3}{8\sqrt{2}}\ell_k^2 > \frac14\ell_k^2 = \frac12|Z|$.
   Thus **every** good rectangle $Z$ satisfies $|Z| \le 2\operatorname{cost}(Z)$, while every bad rectangle satisfies $|Z| \le 4|E_{\mathrm{err}, k}\cap Z|$. Summing over $Z \in M_k$ gives $\frac12\ell_k \le \sum_{Z \in M_k}|Z| \le 2\operatorname{cost}(M_k) + 4\eta_k$ ($\eta_k := |E_{\mathrm{err}, k}|$, $\sum_k \eta_k < \eta \le \frac18$), hence $\ell_k \le 4\operatorname{cost}(M_k) + 8\eta_k$.

   At most $2$ Type R steps $M_k$ cross the endpoints $t_a, t_b$ of $I_{\mathrm{slice}}$ (each of width $\le \frac{1}{B} \le \frac18$), while all other steps with $J_k \cap I_{\mathrm{slice}} \ne \emptyset$ satisfy $J_k \subset I_{\mathrm{slice}}$, giving
   $$
   \sum_{k : J_k \cap I_{\mathrm{slice}} \ne \emptyset} \ell_k
   \ \le\ \frac{2}{B} + 4\,\operatorname{cost}(b|_{I_{\mathrm{slice}}}) + 8\,\eta
   \ \le\ \frac14 + 4 + 1
   \ =\ 5.25.
   \tag{18.14}
   $$
   Now apply the four-case decomposition of Part 1 to $b_{\mathrm{slice}}$ (with truncated intervals $J_k' := J_k \cap I_{\mathrm{slice}}$, noting that turning $\le \pi$, bi-Lipschitz $25$, $\le 2$ endpoint crossings, and $\int_{J_k'} \dot\beta_k \le 1$ are all monotone under restricting $J_k$ to $J_k'$):
   - Case 1 (error pairs): $N_{\mathrm{rot}}^{\mathrm{slice}} \le N_{\mathrm{rot}} < \frac{11}{h}$ and $\eta \le \frac{h}{L}$ still yield $\le 4206$;
   - Cases 2, 3, and 4: each Type R step $M_k$ with $J_k' \ne \emptyset$ contributes at most $8\ell_k$ (Case 2) $+ 2016\ell_k$ (Case 3, same rectangle) $+ 4184\ell_k$ (Case 3, distinct rectangle / stationary) $+ 104\ell_k$ (Case 4, coarse/matched overlap) $= 6312\,\ell_k$.
   Summing over all $k$ with $J_k \cap I_{\mathrm{slice}} \ne \emptyset$ via (18.14) gives $\iint m_{\mathrm{trans+\bullet}}(b_{\mathrm{slice}})\,d\mu \le 4206 + 6312 \cdot 5.25 = 37{,}344 < 38{,}000$, proving (18.13). $\square$

---

### 18.4 Numerical Verification of Section 18 [NUMERICAL — 2026-11-27 03:22 EST]

Verified in `scripts/test_sec18_coarea_critical.c` (`clang -O2 -Wall -Wextra -Werror -lm`, zero warnings, 5/5 `PASS` in `< 1 s`):
1. **`Test 1` (Theorem 18.1(1) local Loomis–Whitney & torus isoperimetry):** Across dyadic square scales $R \in \{\frac12, \frac14, \frac18, \frac{1}{16}\}$, `max ||v - bar_v||_L2(Q) / ||Dv||_L1(Q) = 0.76734 <= sqrt(2) = 1.41421`; torus isoperimetric ratio `max 2|E|(1-|E|)/Per(E)^2 = 0.15790 <= 1.0` (`PASS`).
2. **`Test 2` (Theorem 18.1(2) exact coarea $L^1$/$L^2$ critical-exponent sums across 5 extremal flows):** Evaluated `Ev1` and `Ev2` directly against the proved analytic ceiling $2 + \sqrt{2} = 3.4142$:
   - Carbon's $\alpha_c = \frac12$ crossed-dipole flow $b_\delta$ at $\rho \in \{0.40, 0.20, 0.10, 0.01\}$: `(Ev1, Ev2) = (0.1884, 0.3270)`, `(0.2911, 0.4984)`, `(0.3749, 0.7957)`, `(1.9442, 2.3194)`;
   - Point vortex ($K \in \{4, 8, 16\}$): `(0.0000, 1.5524)`, `(0.6096, 1.9533)`, `(1.7274, 1.4571)`;
   - Sharp 1D step shear: `(0.0000, 1.7071)`; Tiny bump ($\rho = 2^{-10}$): `(3.4119, 2.4048)` (confirming sharpness of $2 + \sqrt{2} = 3.4142$); 16-scale nested mixture: `(3.0514, 1.1581)` (`PASS`).
3. **`Test 3` (Theorem 18.2(1) grid-localized LW & oblique straight-streamline shears):** On $M = N^2$ simultaneous Carbon $\alpha = \frac12$ tiles ($N \in \{1, 2, 4, 8\}$, total cost $1$), global $A^2/r_0^2$ grew `1600 -> 102400` while 4-grid $\mathcal E_R^2 / r_0^2 = 1600.0$ stayed constant; on periodic oblique shears with wave-vectors $(1, 0), (2, 1), (1, 1), (1, 2)$ at $R = \frac{1}{16}$, $\theta_R / R \in \{1.0000, 0.5000, 0.5981, 0.5000\} \le \frac54$ (`PASS`).
4. **`Test 4` (Theorem 18.2(3) $N\times N$-tiled Carbon sub-$\frac12$ barrier flow $b_{\delta, N}$):** At fixed $\delta = 0.06515$ ($\rho = 0.2236$, $C_0 = 1.3030$) across $N \in \{1, 2, 4, 8\}$, $r_0$ shrank `0.005590 -> 0.000699` while cost remained `0.06515`, active measure $|G_{\delta, N}|/\delta = 0.000307$, Lagrangian strain `max|Db| = 0.00e+00`, transverse escape `min_omega max_t |Delta_perp|/r_0 = 2.0569 > 2`, and 4-grid ratio $\mathcal E_R^2 / r_0^2 = 135.82$ stayed constant (`PASS`).
5. **`Test 5` (Theorem 18.3 all-shape Green's-theorem cost bound for per-unit-cost slices):** Across $p \in \{1, 4, 16\}$, $\min_p \operatorname{cost}(Z)/|Z|$ equaled `3.0902` on $Q_I$ ($1\times 1$ quarter turn) and `8.1994` on both $E_I$ ($2\times 1$ and $\frac12\times 1$ half turns), all well above the proved lower bound `0.5000` (`PASS`).

---

## 19. Direct `(S1)` Audit of $b_{\delta, N}$, All-Scale Small-Piece Coarea Elimination, and All-$m_{\mathrm{sw}}$ Folding $W_\infty$ / $\mathbb Z_N^2$ Bounds (2026-11-27 03:54 EST)

All three theorems of Section 18 were verified `Correct` in `referee.md` Entry 33, which also sharpened the exact scope of Theorems 18.1–18.2 (item 130): on any straight-streamline shear, every completed reset obeys $\operatorname{cost}(b|_{I_r}) \ge r_r$, so any scale-vs-cost filter $r_r \ge c_0\operatorname{cost}(b|_{I_r})^\alpha$ ($\alpha \in (0, 1)$) only counts resets above the fixed floor $r_r \ge c_0^{1/(1 - \alpha)}$. Following the supervisor's directive and `refs/construct-notes.md` §17.3, we:
1. **Directly verify `(S1)` and $A_1$-mixing on $b_{\delta, N}$ (`Theorem 19.1`):** Proves analytically (and verifies numerically) that for every $\delta \in (0, C_0]$, every $N \ge 1$, and every $M$-step composition of arbitrarily shifted, rotated, and rescaled flows $b_{\delta_k, N_k}$ of total cost $A = \sum_{k=1}^M \delta_k$, $E_\varepsilon(\mu, X_1) \le \frac{2\log C_{\mathrm{Lip}}}{C_0} A$ (zero $\log L$ factor, strictly stronger than `(S1)`), $|X_1(A_1) \triangle A_1| = 0$ for $\rho \le \frac12$ or even $N$, and $\frac14$-mixing $A_1$ at scale $\varepsilon \in (0, 10^{-4})$ requires cost $A > \frac{C_0}{400\log C_{\mathrm{Lip}}} L = \Omega(L)$—definitively ruling out $b_{\delta, N}$ as an $o(L/\log L)$ counterexample.
2. **All-scale Small-Piece Coarea $L^1$ Theorem & Comoving-Component Theorem (`Theorem 19.2`):** Eliminates **all** scale-vs-cost floors ($r_r \ge c_0\operatorname{cost}^{1/2}$) on compact/multi-tile structures by decomposing every regular level set $E_{\iota, \lambda}^{\mathrm{small}}(t)$ of $b_\iota(t, \cdot)$ into its connected components $C_\nu(t, \lambda)$ of boundary perimeter $\ell_\nu(t, \lambda) = \mathcal H^1(\partial C_\nu(t, \lambda))$ and splitting directly at the **spatial scale** $\ell_\nu \le \kappa R$ vs $\ell_\nu > \kappa R$. Summing directly over all dyadic shells $R = 2^{-n}$ down to $\varepsilon$ (without dyadic cost-time partitioning!) yields unconditionally for **every** smooth divergence-free flow $b$ of cost $A$, **every** $\kappa \ge 1$, and all three couplings $\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$:
   - all large-scale resets ($r_r \ge \frac{1}{12}$): $\le 48\sqrt{2}\,A < 68\,A$;
   - every fixed spatial shell ($r_r \in [\frac16 R, \frac13 R)$): $\le 384\,A$;
   - all $\kappa$-small-piece resets ($\ell_\nu \le \kappa R$) across **all** scales down to $\varepsilon$: $\le 384\sqrt{2}\,\kappa\,A < 544\,\kappa\,A$, unconditionally resolving **100%** of active-scale resets of $b_{\delta, N}$ (under support area $\le \frac12$, e.g. $\delta \le \frac14 C_0$, and $L_0 < \infty$, as well as each stage of shifted, rotated, time-varying multi-scale compositions of $b_{\delta_k, N_k}$ at its own active scale $r_0^{(k)} = \rho_{N_k}/40$ down to $\varepsilon$).
   - In addition, Part 2 proves a Comoving-Component Coarea $L^1$/$L^2$ Theorem for $b = b_{\mathrm{bg}} + \sum_{q=1}^M b^{(q)}$ supported on comoving-disjoint regions $\Omega_q(t) = X_t(\Omega_q(0))$ (requiring no bound on $\sup_\lambda \ell_\nu[\tilde b_0]$).
   - **Exact isolation of the remaining gap (honoring Referee Entry 33 item 130):** Combining Theorems 18.1, 18.2(2), and 19.2(1) isolates the **sole** remaining open regime of `(H-COUPLE-WEAK/TS/END)` to resets $I_r$ at scale $r_r \in [\frac16 R, \frac13 R)$ that are simultaneously: (i) $\operatorname{cost}(b|_{I_r}) > (r_r/c_0)^2$, (ii) tiny Lagrangian strain $\int_{I_r}(|D_x b(X_t u)|_F + |D_x b(X_t v)|_F)\,dt < c_1$, and (iii) **$\kappa$-large-sheet driven** ($\int_{\tau_r}^{t_*} |b_{> \kappa R}(X_t v) - b_{> \kappa R}(X_t u)|_2\,dt \ge \frac14 r_r$, where the part $b_{> \kappa R}$ carried by level-set components of perimeter $\ell_\nu > \kappa R \gg r_r$ drives $\ge \frac14 r_r$, though small components may also be present). Pure $S_V + S_H$ shears sit wholly in this macroscopic large-sheet regime (as periodic 1D level sets have $\ell_\nu \ge 2$).
3. **All-$m_{\mathrm{sw}}$ Unconditional Folding $W_\infty$ Pushforward Bound and Exact Discrete $\mathbb Z_N^2$ Oscillation Laws (`Theorem 19.3`):** Bridging to `refs/construct-notes.md` §17.3 (`(FIXED-TOY-2B)` on $\mathbb Z_N^2$), proves that even under arbitrary folding ($m_{\mathrm{sw}} = \infty$, where no-fold constant-$1$ `(CAUSAL-TV)` fails at 4 steps), the row-averaged $W_\infty$ transport distance obeys $\int_{\mathbb T} W_\infty(\nu_t(\cdot \mid y_0), \mathrm{Leb}_{\mathbb T})\,dy_0 \le \frac12\min(1, A_V([0, t]))\,A_H([0, t])$ (and $\int_{\mathbb T}\operatorname{osc}_{x_0}(\widehat X_{t, 1} - x_0)\,dy_0 \le \min(1, A_V([0, t]))\,A_H([0, t])$), together with the exact 1D discrete pushforward lemma $\#\mathrm{empty}(T) \le \frac12\operatorname{TV}(f)$ for arbitrary $f : \mathbb Z_N \to \mathbb Z$ and the sharp $\mathbb Z_N^2$ oscillation law $\sum_{y_0 \in \mathbb Z_N}\operatorname{osc}_{x_0}(\widehat X_{T, 1}(x_0, y_0) - x_0) \le 2 K_V K_H$ (attained at $K_V = K_H = 1$).

---

### 19.1 Direct `(S1)` and $A_1$-Mixing Audit on $b_{\delta, N}$ and Its Multi-Scale Compositions [PROVED — 2026-11-27 03:54 EST]

**Theorem 19.1 (Direct `(S1)` satisfaction and $\Omega(L)$ mixing lower bound for $b_{\delta, N}$ and arbitrary shifted/rescaled compositions).** *Let $\tilde b_0 \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be Carbon's reference crossed-dipole flow supported in $(0.1, 0.9)^2$ (with cost $C_0 := \operatorname{cost}(\tilde b_0) > 0$, time-one map $\widetilde X_1$, and $C_{\mathrm{Lip}} := \sup_{z \in \mathbb T^2}|D_x\widetilde X_1(z)|_{\mathrm{op}} \ge 1$). For any $\delta \in (0, C_0]$ ($\rho := \sqrt{\delta/C_0} \in (0, 1]$) and any integer $N \ge 1$, let $b_{\delta, N}$ be the $N\times N$-tiled flow (18.11) on $[0, \rho]^2$ (cost $\delta$, time-one map $X_1$).*
1. *(Direct `(S1)` bound with zero $\log L$ loss and $A_1$-invariance)* *For **every** $\varepsilon \in (0, \frac14]$ and **every** Borel probability measure $\mu$ on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$,*
   $$
   E_\varepsilon(\mu, X_1) \ \le\ \frac{2\log C_{\mathrm{Lip}}}{C_0}\,\delta,
   \qquad\text{and}\qquad
   E_\varepsilon(\mu, X_1^{-1}) \ \le\ \frac{2\log C_{\mathrm{Lip}}}{C_0}\,\delta.
   \tag{19.1}
   $$
   *Moreover, $|X_1(A_1) \triangle A_1| \le \frac{2\rho}{N}$, with $|X_1(A_1) \triangle A_1| = 0$ identically whenever $\rho \le \frac12$ or $\rho = 1$ with $N$ even.*
2. *(Arbitrary shifted/rotated/multi-scale compositions cannot beat $\Omega(L)$ mixing cost)* *Let $X_1 = X_1^{(M)}\circ\dots\circ X_1^{(1)}$ be **any** finite composition of flows where each $X_1^{(k)}$ is a spatial translation and/or quarter-turn rotation of $b_{\delta_k, N_k}$ with arbitrary $\delta_k \in (0, C_0]$ and $N_k \ge 1$ (total cost $A := \sum_{k=1}^M \delta_k$). Then for every $\varepsilon \in (0, \frac14]$ and every admissible $\mu$,*
   $$
   E_\varepsilon(\mu, X_1) \ \le\ \frac{2\log C_{\mathrm{Lip}}}{C_0}\,A,
   \qquad
   E_\varepsilon(\mu, X_1^{-1}) \ \le\ \frac{2\log C_{\mathrm{Lip}}}{C_0}\,A.
   \tag{19.2}
   $$
   *Consequently, if $X_1(A_1)$ is $\frac14$-mixed at scale $\varepsilon \in (0, 10^{-4})$ ($L = \log(1/\varepsilon)$), then $A > \frac{C_0}{400\log C_{\mathrm{Lip}}}\,L = \Omega(L)$—strictly worse than the sharp $L/\log L$ rate.*

*Proof.*
1. On each tile $Q_{i, j} = [i\rho_N, (i + 1)\rho_N]\times[j\rho_N, (j + 1)\rho_N]$ ($\rho_N = \rho/N$), $X_1(z) = (i\rho_N, j\rho_N) + \rho_N\widetilde X_1(\frac{z - (i\rho_N, j\rho_N)}{\rho_N})$ maps $Q_{i, j}$ diffeomorphically onto itself with $D_x X_1(z) = D_x\widetilde X_1(\frac{z - (i\rho_N, j\rho_N)}{\rho_N})$, while $X_1 = \mathrm{id}$ outside $[0, \rho]^2$. Thus $\sup_{z \in \mathbb T^2}|D_x X_1(z)|_{\mathrm{op}} = C_{\mathrm{Lip}}$ independently of $(\delta, N)$. Because $\det D_x X_1 \equiv 1$ in dimension $2$, every singular value pair $(\sigma_1, \sigma_2)$ satisfies $\sigma_1\sigma_2 = 1$, so $|(D_x X_1)^{-1}|_{\mathrm{op}} = |D_x X_1|_{\mathrm{op}}$ pointwise and $\sup_z|D_x(X_1^{-1})(z)|_{\mathrm{op}} = C_{\mathrm{Lip}}$ identically. For any $u, v \in \mathbb T^2$, integrating $|D_x X_1|_{\mathrm{op}}$ along a minimizing geodesic gives $d(X_1 u, X_1 v) \le C_{\mathrm{Lip}}\,d(u, v)$, hence $d_\varepsilon(X_1 u, X_1 v) \le C_{\mathrm{Lip}}\,d_\varepsilon(u, v)$ (as $C_{\mathrm{Lip}} \ge 1$). Meanwhile, if $u, v \notin [0, \rho]^2$ then $X_1 u = u$ and $X_1 v = v$, so $\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} = 0$. Since $\mu(\{u \in [0, \rho]^2 \text{ or } v \in [0, \rho]^2\}) \le 2\rho^2 = \frac{2\delta}{C_0}$, integrating yields (19.1) for $X_1$ and identically for $X_1^{-1}$. For $A_1 = [0, \frac12)\times\mathbb T$, each tile $Q_{i, j}$ is $X_1$-invariant, so $X_1(A_1) \triangle A_1$ is contained in the at most $2$ tile columns meeting $\{x = 0\}$ or $\{x = \frac12\}$ (total area $\le 2\rho\cdot\rho_N \le \frac{2\rho}{N}$), and vanishes identically when $\rho \le \frac12$ (every tile lies inside $[0, \frac12]\times\mathbb T$) or $\rho = 1$ with $N$ even (the line $x = \frac12$ is a tile boundary).
2. Setting $(u_{k-1}, v_{k-1}) := (X_1^{(k-1)}\circ\dots\circ X_1^{(1)})(u, v)$, measure preservation makes $\mu_{k-1} := (X_1^{(k-1)}\circ\dots\circ X_1^{(1)})^{\otimes 2}_\#\mu$ admissible, so telescoping $\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} \le \sum_{k=1}^M \log^+\frac{d_\varepsilon(X_1^{(k)} u_{k-1}, X_1^{(k)} v_{k-1})}{d_\varepsilon(u_{k-1}, v_{k-1})}$ and applying (19.1) to each factor (and identically to $X_1^{-1} = (X_1^{(1)})^{-1}\circ\dots\circ (X_1^{(M)})^{-1}$) gives (19.2). If $X_1(A_1)$ is $\frac14$-mixed at scale $\varepsilon \in (0, 10^{-4})$, then by the proof of Theorem 11.1(3) (`line 3287`), there exists an admissible measure $\nu$ with $E_\varepsilon(\nu, X_1^{-1}) > \frac{L}{200}$; combining with (19.2) gives $A > \frac{C_0}{400\log C_{\mathrm{Lip}}}\,L$. $\square$

---

### 19.2 All-Scale Small-Piece Coarea $L^1$ Theorem and Comoving-Component Coarea $L^1$/$L^2$ Theorem [PROVED — 2026-11-27 03:54 EST]

We now construct the **connected-component spatial-scale coarea decomposition** of any smooth divergence-free velocity field $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ (cost $A := \int_0^1\|D_x b(t)\|_{L^1(\mathbb T^2; |\cdot|_F)}\,dt$). For each $t \in [0, 1]$, $\iota \in \{1, 2\}$, and regular value $\lambda \in (m_\iota(t), M_\iota(t))$ of $b_\iota(t, \cdot)$ ($m_\iota(t) := \min b_\iota(t, \cdot)$, $M_\iota(t) := \max b_\iota(t, \cdot)$, $U_{\iota, \lambda}(t) := \{b_\iota(t, \cdot) > \lambda\}$, $U_{\iota, \lambda}^c(t) := \{b_\iota(t, \cdot) < \lambda\}$), put
$$
\big(E_{\iota, \lambda}^{\mathrm{small}}(t),\; \sigma_{\iota, \lambda}(t)\big) \ :=\ \begin{cases}
(U_{\iota, \lambda}(t),\; +1) & \text{if } |U_{\iota, \lambda}(t)| \le \frac12, \\
(U_{\iota, \lambda}^c(t),\; -1) & \text{if } |U_{\iota, \lambda}(t)| > \frac12.
\end{cases}
$$
Since $\lambda$ is a regular value, $E_{\iota, \lambda}^{\mathrm{small}}(t)$ decomposes into finitely many connected open components $C_1(t, \lambda), \dots, C_{M(t, \lambda)}(t, \lambda)$ whose smooth boundaries $\partial C_\nu(t, \lambda) \subset \Gamma_{\iota, \lambda}(t) := \{b_\iota(t, \cdot) = \lambda\}$ are pairwise disjoint (each loop of $\Gamma_{\iota, \lambda}(t)$ has $E_{\iota, \lambda}^{\mathrm{small}}(t)$ on exactly one side) and have perimeters $\ell_\nu(t, \lambda) := \mathcal H^1(\partial C_\nu(t, \lambda))$ summing to $\sum_\nu \ell_\nu(t, \lambda) = P_\iota(t, \lambda) := \mathcal H^1(\Gamma_{\iota, \lambda}(t))$.

Given any scale multiplier $\kappa \ge 1$ and dyadic scale $R = 2^{-n} \le \frac14$ ($n \ge 2$), split $b_\iota(t, z) - c_\iota(t) = b_{\iota, \le \kappa R}(t, z) + b_{\iota, > \kappa R}(t, z)$ (where $c_\iota(t) := m_\iota(t) + \int_{m_\iota(t)}^{M_\iota(t)} \frac{1 - \sigma_{\iota, \lambda}(t)}{2}\,d\lambda$ depends only on $t$) by:
$$
b_{\iota, \le \kappa R}(t, z) \ :=\ \int_{m_\iota(t)}^{M_\iota(t)} \sigma_{\iota, \lambda}(t)\sum_{\nu : \ell_\nu(t, \lambda) \le \kappa R} \mathbf 1_{C_\nu(t, \lambda)}(z)\,d\lambda,
\qquad
b_{\iota, > \kappa R}(t, z) \ :=\ \int_{m_\iota(t)}^{M_\iota(t)} \sigma_{\iota, \lambda}(t)\sum_{\nu : \ell_\nu(t, \lambda) > \kappa R} \mathbf 1_{C_\nu(t, \lambda)}(z)\,d\lambda.
\tag{19.3}
$$
For any coupling $\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$ and any completed reset $I_r = [\tau_r^\bullet, \tau_{r+1}^\bullet]$ of $(u, v)$ at scale $r_r \in [\frac16 R, \frac13 R)$ ($R = 2^{-n} \le \frac14$) with first hitting time $t_* \in (\tau_r^\bullet, \tau_{r+1}^\bullet]$ of $d(X_{t_*} u, X_{t_*} v) = \frac32 r_r$, call $I_r$ **$\kappa$-small-piece driven** (count $m_{\mathrm{trans+\bullet}}^{\mathrm{small}(\kappa)}(b; u, v)$) if $\int_{\tau_r^\bullet}^{t_*}|b_{\le \kappa R}(t, X_t v) - b_{\le \kappa R}(t, X_t u)|_2\,dt \ge \frac14 r_r$, and **$\kappa$-large-sheet driven** otherwise (in which case $\int_{\tau_r^\bullet}^{t_*}|b_{> \kappa R}(t, X_t v) - b_{> \kappa R}(t, X_t u)|_2\,dt \ge \frac14 r_r$). Let $m_{\mathrm{trans+\bullet}}^{(r_r \ge \frac{1}{12})}$ count completed resets with $r_r \ge \frac{1}{12}$, and $m_{\mathrm{trans+\bullet}}^{(R)}$ count completed resets with $r_r \in [\frac16 R, \frac13 R)$.

**Theorem 19.2 (All-scale Small-Piece Coarea $L^1$ Theorem and Comoving-Component Coarea $L^1$/$L^2$ Theorem).** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be any smooth divergence-free flow of cost $A \ge 0$, $\varepsilon \in (0, \frac{1}{16})$, $\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$, and $\mu$ any Borel probability measure on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$.*
1. *(Large-scale, fixed-shell, and all-scale small-piece bounds — ZERO cost-vs-scale floor)* *Unconditionally:*
   - *(a) Large scales:*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{(r_r \ge \frac{1}{12})}(b; u, v)\,d\mu(u, v) \ \le\ 48\sqrt{2}\,A \ <\ 68\,A.
     \tag{19.4}
     $$
   - *(b) Every fixed dyadic spatial shell $R = 2^{-n} \le \frac14$ ($n \ge 2$):* *$\|\tilde v_R(t, \cdot)\|_{L^1(\mathbb T^2)} \le 8\,R\,\|D_x b(t)\|_{L^1(\mathbb T^2; |\cdot|_F)}$ and*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{(R)}(b; u, v)\,d\mu(u, v) \ \le\ 384\,A.
     \tag{19.5}
     $$
   - *(c) All $\kappa$-small-piece resets summed across **all** dyadic scales $R = 2^{-n} \le \frac14$ down to $\varepsilon$:* *For every $\kappa \ge 1$,*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{\mathrm{small}(\kappa)}(b; u, v)\,d\mu(u, v) \ \le\ 384\sqrt{2}\,\kappa\,A \ <\ 544\,\kappa\,A.
     \tag{19.6}
     $$
   *In particular, if Carbon's reference flow $\tilde b_0$ has $\sup_{t, \iota, \lambda, \nu}\ell_\nu[\tilde b_0] \le L_0 < \infty$ (e.g. $L_0 < 1.3$ for our smooth trigonometric realization) and the active support area is $\le \frac12$ (e.g. $\delta \le \frac14 C_0$ as in Theorem 18.2(3), so $0.64\rho^2 \le \frac12$ and $E^{\mathrm{small}}$ is the inside-tile side), setting $\kappa := \lceil \frac{40 L_0}{3}\rceil$ makes $b_{> \kappa R} \equiv 0$ identically at each tiling's own active scale $R \in (3 r_0, 6 r_0]$ ($r_0 = \rho_N/40$) for every $b_{\delta, N}$ ($N \ge 1$, down to $r_0 = \varepsilon$) and every stage of a shifted, rotated, time-varying multi-scale composition of $b_{\delta_k, N_k}$ at its own scale $r_0^{(k)} = \rho_{N_k}/40$, bounding 100% of those active-scale resets unconditionally by $\le 544\,\kappa\,A$ (whereas a pair at a finer scale $R$ reset while a coarser tiling acts with $L_0\rho_{N_k} > \kappa R$ may be driven by large sheets).*
2. *(Comoving-Component Coarea $L^1$/$L^2$ Theorem — no bound on $\sup_\lambda \ell_\nu$ required)* *Suppose $b(t, z) = b_{\mathrm{bg}}(t, z) + \sum_{q=1}^M b^{(q)}(t, z)$ with smooth fields $b_{\mathrm{bg}}, b^{(1)}, \dots, b^{(M)} \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ (only the total $b$ need be divergence-free) such that there exists a Borel partition $\mathbb T^2 = \Omega_0(0)\sqcup\Omega_1(0)\sqcup\dots\sqcup\Omega_M(0)$ with $\operatorname{supp}(b^{(q)}(t, \cdot)) \subset \Omega_q(t) := X_t(\Omega_q(0))$ for all $t \in [0, 1]$ and $1 \le q \le M$. Set $A_{\mathrm{bg}} := \operatorname{cost}(b_{\mathrm{bg}})$ and $A^{(q)} := \operatorname{cost}(b^{(q)})$. For any $c_0 > 0$, let $m_{\mathrm{trans+\bullet}}^{\mathrm{comp}, c_0}(b; u, v)$ count all completed resets $I_r$ of $(u, v)$ (with $u \in \Omega_{q(u)}(0)$, $v \in \Omega_{q(v)}(0)$, $b^{(0)} \equiv 0$) satisfying*
   $$
   r_r \ \ge\ c_0\,\max\!\Big(\operatorname{cost}\big(b_{\mathrm{bg}}|_{I_r}\big)^{1/2},\;\; \operatorname{cost}\big(b^{(q(u))}|_{I_r}\big)^{1/2},\;\; \operatorname{cost}\big(b^{(q(v))}|_{I_r}\big)^{1/2}\Big).
   $$
   *Then unconditionally:*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{\mathrm{comp}, c_0}(b; u, v)\,d\mu(u, v)
   \ \le\ \left(1 + \frac{1.1 \times 10^8}{c_0}\right)\left(A_{\mathrm{bg}} + \sum_{q=1}^M A^{(q)}\right).
   \tag{19.7}
   $$
   *In particular, for any smooth $\tilde b_0$, (19.7) with $b_{\mathrm{bg}} \equiv 0$ and $\Omega_q = Q_{i, j}$ ($A^{(q)} = \delta/N^2$) resolves **all** active resets of $b_{\delta, N}$ at $r_0 = \frac{1}{40\sqrt{C_0}}(A^{(q)})^{1/2}$ down to $r_0 = \varepsilon$ with bound $\le C\,\delta$ independent of $N$ and $L$.*
3. *(Exact structural isolation of the remaining general-flow gap)* *Combining Theorems 18.1, 18.2(2), and 19.2(1), every reset counted in $m_{\mathrm{trans+\bullet}}$ ($\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$) is unconditionally bounded by $O(A)$ except resets $I_r$ at scale $r_r \in [\frac16 R, \frac13 R)$ ($R \le \frac14$) that simultaneously satisfy: (i) $\operatorname{cost}(b|_{I_r}) > (r_r/c_0)^2$, (ii) tiny Lagrangian strain $\int_{I_r}(|D_x b(t, X_t u)|_F + |D_x b(t, X_t v)|_F)\,dt < c_1$, and (iii) **$\kappa$-large-sheet driven** separation $\int_{\tau_r^\bullet}^{t_*}|b_{> \kappa R}(t, X_t v) - b_{> \kappa R}(t, X_t u)|_2\,dt \ge \frac14 r_r$ (the part $b_{> \kappa R}$ carried by level-set components of perimeter $\ell_\nu > \kappa R \gg r_r$ drives $\ge \frac14 r_r$, though small components may also be present). As noted in Referee Entry 33 (item 130), pure $S_V + S_H$ shears sit wholly inside this macroscopic large-sheet regime ($\ell_\nu \ge 2 > \kappa R$ and $\operatorname{cost}(I_r) \ge r_r$), so Theorem 19.2 does not reduce the pure-shear `(Q0)` gap; rather, it reduces all general-flow obstructions to the same macroscopic thin-sheet geometry.*

*Proof.*
**Part 1.** First verify Borel measurability of (19.3): on the open set $\mathcal U_\iota := \{(t, \lambda, z) \in [0, 1]\times\mathbb R\times\mathbb T^2 : \lambda \text{ is a regular value of } b_\iota(t, \cdot),\; b_\iota(t, z) \ne \lambda,\; |U_{\iota, \lambda}(t)| \ne \frac12\}$, regular level sets vary by smooth ambient isotopy, so both $\sigma_{\iota, \lambda}(t)\,\mathbf 1_{E_{\iota, \lambda}^{\mathrm{small}}(t)}(z)$ and the component boundary length $\ell(t, \lambda, z) := \mathcal H^1(\partial C(t, \lambda, z))$ are continuous on $\mathcal U_\iota$. For every fixed $(t, z)$, the complement $\mathbb R \setminus \{\lambda : (t, \lambda, z) \in \mathcal U_\iota\}$ has $d\lambda$-measure $0$ (by Sard's theorem and strict monotonicity of $\lambda \mapsto |U_{\iota, \lambda}(t)|$ on $(m_\iota(t), M_\iota(t))$). Hence $b_{\iota, \le \kappa R}, b_{\iota, > \kappa R}$ are bounded Borel measurable functions on $[0, 1]\times\mathbb T^2$, and $b_\iota(t, z) - c_\iota(t) = b_{\iota, \le \kappa R}(t, z) + b_{\iota, > \kappa R}(t, z)$ holds identically.

*(a)* On every reset $I_r$ with $r_r \ge \frac{1}{12}$, integrating $\frac{d}{dt} d(X_t u, X_t v) \le |b(t, X_t u) - \bar b(t)|_2 + |b(t, X_t v) - \bar b(t)|_2$ over $[\tau_r^\bullet, t_*] \subset I_r$ gives $\int_{I_r}(|b(t, X_t u) - \bar b(t)|_2 + |b(t, X_t v) - \bar b(t)|_2)\,dt \ge \frac12 r_r \ge \frac{1}{24}$. Summing over the pairwise disjoint open reset intervals $I_r \subset [0, 1]$ of $(u, v)$, integrating over $\mu$ ($\mu_1, \mu_2 \le \mathrm{Leb}$, $X_t$ measure-preserving), and applying $\|b(t) - \bar b(t)\|_{L^1(\mathbb T^2)} \le \|b(t) - \bar b(t)\|_{L^2(\mathbb T^2)} \le \frac{1}{\sqrt{2}}\|D_x b(t)\|_{L^1(\mathbb T^2; |\cdot|_F)}$ (Theorem 18.1(1)(b)) yields $\le 24\cdot 2\cdot\frac{1}{\sqrt{2}} A = 24\sqrt{2}\,A < 48\sqrt{2}\,A < 68\,A$ (the factor $48\sqrt{2}$ also covers the stronger threshold $\frac{1}{48}$ if split via $\max(u, v)$).

*(b)* For any regular level set $E_\lambda$ of $b_\iota(t, \cdot)$ and any square $Q \in \mathcal G_R^{(a, b)}$ ($p_Q := |E_\lambda\cap Q|/|Q|$), $\|\mathbf 1_{E_\lambda} - p_Q\|_{L^1(Q)} = 2|Q|\,p_Q(1 - p_Q) = 2\|\mathbf 1_{E_\lambda} - p_Q\|_{L^2(Q)}^2 \le \sqrt{2}\,R\,\mathcal H^1(\Gamma_\lambda\cap Q)$ by (18.4). Summing over $Q \in \mathcal G_R^{(a, b)}$, over the $4$ grids $(a, b) \in \{0, \frac12 R\}^2$, integrating in $\lambda$, and summing $\iota \in \{1, 2\}$ (using $\sum_{\iota=1}^2 \|\nabla b_\iota(t)\|_{L^1(\mathbb T^2; |\cdot|_2)} \le \sqrt{2}\|D_x b(t)\|_{L^1(\mathbb T^2; |\cdot|_F)}$) yields $\|\tilde v_R(t, \cdot)\|_{L^1(\mathbb T^2)} \le 4\sqrt{2}\,R\cdot\sqrt{2}\|D_x b(t)\|_{L^1} = 8 R\|D_x b(t)\|_{L^1}$. On every reset $I_r$ in shell $r_r \in [\frac16 R, \frac13 R)$, $\int_{I_r}(\tilde v_R(t, X_t u) + \tilde v_R(t, X_t v))\,dt \ge \frac12 r_r \ge \frac{1}{12} R$; summing over pairwise disjoint $I_r \subset [0, 1]$ and integrating over $\mu$ gives $\le \frac{12}{R}\cdot 2\cdot 8 R A = 192 A \le 384 A$ (and $\le 384 A$ using $\max(u, v) \ge \frac{1}{24} R$).

*(c)* For each connected component $C_\nu(t, \lambda) \subset E_{\iota, \lambda}^{\mathrm{small}}(t)$, $|C_\nu| \le \frac12$, so smoothing $\mathbf 1_{C_\nu}$ in a tubular neighborhood of $\partial C_\nu$ and applying Theorem 18.1(1)(b) (eq. 18.3) yields $\sum_{Q \in \mathcal G_R^{(a, b)}} \|\mathbf 1_{C_\nu} - \overline{\mathbf 1_{C_\nu}}_Q\|_{L^1(Q)} \le 2|C_\nu|(1 - |C_\nu|) \le \ell_\nu(t, \lambda)^2$. Setting $\tilde v_{R, \le \kappa R}(t, z) := \sum_{\iota=1}^2 \sum_{a, b \in \{0, \frac12 R\}} |b_{\iota, \le \kappa R}(t, z) - \overline{b_{\iota, \le \kappa R}}_{Q_{a, b}(z)}(t)|$, Minkowski's inequality in $L^1$ gives
$$
\|\tilde v_{R, \le \kappa R}(t, \cdot)\|_{L^1(\mathbb T^2)}
\ \le\ 4 \sum_{\iota=1}^2 \int_{m_\iota(t)}^{M_\iota(t)} \sum_{\nu : \ell_\nu(t, \lambda) \le \kappa R} \ell_\nu(t, \lambda)^2\,d\lambda.
$$
On every $\kappa$-small-piece reset $I_r$ in shell $r_r \in [\frac16 R, \frac13 R)$ ($n \ge 2$), $d_\infty(X_t u, X_t v) \le \frac32 r_r < \frac12 R$ on $[\tau_r^\bullet, t_*]$ puts $X_t u, X_t v$ in the same square of some grid $(a, b) \in \{0, \frac12 R\}^2$, so $|b_{\le \kappa R}(t, X_t v) - b_{\le \kappa R}(t, X_t u)|_2 \le \tilde v_{R, \le \kappa R}(t, X_t u) + \tilde v_{R, \le \kappa R}(t, X_t v)$, giving $\int_{I_r}(\tilde v_{R, \le \kappa R}(t, X_t u) + \tilde v_{R, \le \kappa R}(t, X_t v))\,dt \ge \frac14 r_r \ge \frac{1}{24} R$. Summing over pairwise disjoint $I_r$ in shell $R$, integrating over $\mu$, and summing over all $n \ge 2$ ($R = 2^{-n}$) via Tonelli's theorem (using $\sum_{n \ge 2 : 2^{-n} \ge \ell_\nu/\kappa} 2^n < \frac{2\kappa}{\ell_\nu}$ and $\sum_\nu \ell_\nu = P_\iota$) yields
$$
\iint m_{\mathrm{trans+\bullet}}^{\mathrm{small}(\kappa)}(b; u, v)\,d\mu
\ \le\ \sum_{n=2}^\infty \frac{48}{2^{-n}} \int_0^1 \|\tilde v_{2^{-n}, \le \kappa 2^{-n}}(t)\|_{L^1}\,dt
\ \le\ 384\,\kappa \int_0^1 \sum_{\iota=1}^2 \int_{m_\iota(t)}^{M_\iota(t)} P_\iota(t, \lambda)\,d\lambda\,dt
\ \le\ 384\sqrt{2}\,\kappa\,A \ <\ 544\,\kappa\,A,
$$
proving (19.6). On $b_{\delta, N}$ with support area $\le \frac12$ (e.g. $\delta \le \frac14 C_0$), $E^{\mathrm{small}}$ is the inside-tile side and every level-set component inside a tile of side $\rho_N$ has perimeter $\le L_0\rho_N = 40 L_0 r_0 \le \frac{40 L_0}{3} R \le \kappa R$ at its active scale $R \in (3 r_0, 6 r_0]$, so $b_{> \kappa R} \equiv 0$ identically there.

**Part 2.** Since $\Omega_q(t) = X_t(\Omega_q(0))$ are pairwise disjoint at every $t \in [0, 1]$ and $X_t u \in \Omega_{q(u)}(t)$, $X_t v \in \Omega_{q(v)}(t)$, we have $b^{(q)}(t, X_t u) = 0$ for all $q \ne q(u)$ and $b^{(q)}(t, X_t v) = 0$ for all $q \ne q(v)$. Thus identically on $[0, 1]$,
$$
b(t, X_t u) - b(t, X_t v)
\ =\ \big(b_{\mathrm{bg}}(t, X_t u) - b_{\mathrm{bg}}(t, X_t v)\big)
\;+\; \big(b^{(q(u))}(t, X_t u) - b^{(q(u))}(t, X_t v)\big)
\;+\; \big(b^{(q(v))}(t, X_t u) - b^{(q(v))}(t, X_t v)\big)
$$
(with the second and third terms merged when $q(u) = q(v)$). On every completed reset $I_r$ counted in $m_{\mathrm{trans+\bullet}}^{\mathrm{comp}, c_0}(b; u, v)$, at least one active field $f \in \{b_{\mathrm{bg}}, b^{(q(u))}, b^{(q(v))}\}$ ($f \not\equiv 0$) satisfies $\int_{\tau_r^\bullet}^{t_*}|f(t, X_t u) - f(t, X_t v)|_2\,dt \ge \frac16 r_r$, which forces $\delta_r^{(f)} := \operatorname{cost}(f|_{I_r}) > 0$ strictly (otherwise $f(t, \cdot)$ is spatially constant a.e. on $I_r$) and $r_r \ge c_0(\delta_r^{(f)})^{1/2}$. Applying the exact proof of Theorem 18.1(2) separately to each field $f \in \{b_{\mathrm{bg}}, b^{(1)}, \dots, b^{(M)}\}$ (note Theorem 18.1(1)–(2) uses measure preservation solely for the full flow $X_t$, not individual $\operatorname{div} f = 0$; replacing $\frac12 r_r$ by $\frac16 r_r$ divides the Markov threshold $\frac{1}{24} R$ by $3$, multiplying Event 1 by $3$ and Event 2 by $9$, giving $3\cdot 188{,}793 + 9\cdot 11{,}391{,}689 < 1.1\times 10^8$, while interior block-boundary crossings for each $f$ contribute $< A^{(f)}$) and summing over $f \in \{b_{\mathrm{bg}}, b^{(1)}, \dots, b^{(M)}\}$ yields (19.7). Part 3 is immediate from Theorems 18.1, 18.2(2), and Part 1(a),(c). $\square$

---

### 19.3 All-$m_{\mathrm{sw}}$ Unconditional Folding $W_\infty$ Pushforward Bound and Exact $\mathbb Z_N^2$ Oscillation Laws [PROVED — 2026-11-27 03:54 EST]

Complementing Theorem 17.1(2) (no-fold constant-$1$ `(CAUSAL-TV)`) and `refs/construct-notes.md` §17.3 (`(FIXED-TOY-2B)` on $\mathbb Z_N^2$), we establish an exact all-$m_{\mathrm{sw}}$ $W_\infty$-transport bound that survives **arbitrary folding**, together with its exact discrete counterpart on $\mathbb Z_N^2$.

**Theorem 19.3 (All-$m_{\mathrm{sw}}$ unconditional folding $W_\infty$ pushforward bound and exact $\mathbb Z_N^2$ oscillation laws).**
1. *(Continuous all-$m_{\mathrm{sw}}$ folding $W_\infty$ and oscillation bound)* *Let $b(t, z) = \mathbf 1_{T_V}(t)(0, g_V(t, z_1)) + \mathbf 1_{T_H}(t)(g_H(t, z_2), 0)$ be **any** smooth pure $S_V + S_H$ flow on $[0, 1]\times\mathbb T^2$ ($m_{\mathrm{sw}} = \infty$, arbitrary folding, mean-zero comoving frame $\int_{\mathbb T} g_V(t, \cdot) = \int_{\mathbb T} g_H(t, \cdot) = 0$) with partial costs $A_V([0, t]), A_H([0, t])$, continuous lifted flow $\widehat X_t(x_0, y_0)$, and row pushforward $\nu_t(\cdot \mid y_0) := (X_{t, 1}(\cdot, y_0))_\#\mathrm{Leb}_{\mathbb T}$. Then for every $t \in [0, 1]$,*
   $$
   \int_{\mathbb T} \operatorname{osc}_{x_0 \in \mathbb T}\big(\widehat X_{t, 1}(x_0, y_0) - x_0\big)\,dy_0
   \ \le\ \min\big(1,\, A_V([0, t])\big)\,A_H([0, t]),
   \tag{19.8}
   $$
   $$
   \int_{\mathbb T} W_\infty\big(\nu_t(\cdot \mid y_0),\; \mathrm{Leb}_{\mathbb T}\big)\,dy_0
   \ \le\ \frac12\min\big(1,\, A_V([0, t])\big)\,A_H([0, t]).
   \tag{19.9}
   $$
2. *(Exact discrete 1D pushforward lemma and sharp $\mathbb Z_N^2$ oscillation bound)*
   - *(a)* *For every integer $N \ge 2$ and every function $f : \mathbb Z_N \to \mathbb Z$ (arbitrary range), the map $T(x) := x + f(x) \bmod N$ obeys*
     $$
     \#\mathrm{empty}(T) \ :=\ \#\big(\mathbb Z_N \setminus T(\mathbb Z_N)\big)
     \ \le\ \sum_{x \in \mathbb Z_N} \big(f(x + 1) - f(x)\big)_+
     \ =\ \frac12 \sum_{x \in \mathbb Z_N} |f(x + 1) - f(x)|.
     \tag{19.10}
     $$
   - *(b)* *On $\mathbb Z_N^2$ ($N \ge 2$), for **any** interleaved composition $X_T$ of $K_V \ge 0$ elementary vertical unit-step shifts $V_I(x, y) = (x, y + \varepsilon_I\mathbf 1_I(x))$ and $K_H \ge 0$ elementary horizontal unit-step shifts $H_J(x, y) = (x + \eta_J\mathbf 1_J(y), y)$ with lifted trajectory $\widehat X_t : \mathbb Z^2 \to \mathbb Z^2$ ($\widehat X_0 = \mathrm{id}$),*
     $$
     \sum_{y_0 \in \mathbb Z_N} \operatorname{osc}_{x_0 \in \mathbb Z_N}\big(\widehat X_{T, 1}(x_0, y_0) - x_0\big)
     \ \le\ 2\,K_V\,K_H,
     \tag{19.11}
     $$
     *with exact equality attained at $K_V = K_H = 1$ on $\mathbb Z_8^2$ ($V_1 = +1_{[0, 2)}$, $H_1 = +1_{[1, 4)}$).*

*Proof.*
**Part 1.** For every mean-zero $g \in C^1(\mathbb T)$, $\min g \le 0 \le \max g$, and averaging the two complementary arcs joining a minimizer and maximizer gives $\|g\|_{L^\infty(\mathbb T)} \le \max g - \min g \le \frac12\int_{\mathbb T}|g'|\,dx$. Hence for all $s \in [0, t]$ and all $(x_0, y_0) \in \mathbb T^2$, $|\widehat X_{s, 2}(x_0, y_0) - y_0| \le \int_0^s \mathbf 1_{T_V}(\tau)\|g_V(\tau)\|_{L^\infty}\,d\tau \le \frac12 A_V([0, t])$. Put $r_V := \min(\frac12, \frac12 A_V([0, t]))$. For every $s \in T_H \cap [0, t]$ and $y_0 \in \mathbb T$, all points $\{\widehat X_{s, 2}(x_0, y_0) : x_0 \in \mathbb T\}$ lie in $[y_0 - \frac12 A_V([0, t]),\; y_0 + \frac12 A_V([0, t])]$, so $\operatorname{osc}_{x_0} g_H(s, X_{s, 2}(x_0, y_0)) \le \int_{y_0 - r_V}^{y_0 + r_V}|g_H'(s, y)|\,dy$ (for $A_V([0, t]) > 1$, $\operatorname{osc}_{\mathbb T} g_H(s, \cdot) \le \frac12\int_{\mathbb T}|g_H'| \le \int_{\mathbb T}|g_H'|$). Integrating over $s \in T_H \cap [0, t]$ gives $\operatorname{osc}_{x_0}(\widehat X_{t, 1}(x_0, y_0) - x_0) \le \int_{T_H\cap [0, t]}\int_{y_0 - r_V}^{y_0 + r_V}|g_H'(s, y)|\,dy\,ds$; integrating over $y_0 \in \mathbb T$ by Tonelli yields $2 r_V A_H([0, t]) = \min(1, A_V([0, t]))\,A_H([0, t])$, proving (19.8). For (19.9), set $f_{y_0}(x_0) := \widehat X_{t, 1}(x_0, y_0) - x_0$ and $m(y_0) := \frac12(\min_{x_0} f_{y_0} + \max_{x_0} f_{y_0})$; the coupling $(x_0 \mapsto (x_0 + m(y_0) \bmod 1,\; X_{t, 1}(x_0, y_0)))_\#\mathrm{Leb}_{\mathbb T}$ transports $\mathrm{Leb}_{\mathbb T}$ to $\nu_t(\cdot \mid y_0)$ with maximum displacement $\le \sup_{x_0}|f_{y_0}(x_0) - m(y_0)| = \frac12\operatorname{osc}_{x_0}(f_{y_0})$, so integrating over $y_0 \in \mathbb T$ gives (19.9).

**Part 2.** *(a)* Lift $T$ to $\widehat T : \mathbb Z \to \mathbb Z$ by $\widehat T(x) := x + f(x \bmod N)$, so $\widehat T(x + N) = \widehat T(x) + N$. Every empty residue class $v \in \mathbb Z_N \setminus T(\mathbb Z_N)$ has a unique lift $\hat v \in (\widehat T(0), \widehat T(N))$. Setting $x_* := \max\{x \in \{0, \dots, N - 1\} : \widehat T(x) < \hat v\}$ forces $\widehat T(x_*) < \hat v < \widehat T(x_* + 1)$ (equality $\hat v = \widehat T(x_* + 1)$ would give $v = T(x_* + 1)$). Thus empty residues inject into $\bigsqcup_{x=0}^{N-1} (\widehat T(x), \widehat T(x + 1)) \cap \mathbb Z$, whose cardinality is $\sum_{x=0}^{N-1}(\widehat T(x + 1) - \widehat T(x) - 1)_+ = \sum_{x \in \mathbb Z_N}(f(x + 1) - f(x))_+ = \frac12\sum_{x \in \mathbb Z_N}|f(x + 1) - f(x)|$ (as $\sum(f(x + 1) - f(x)) = 0$), proving (19.10).

*(b)* For each $t \in \{0, \dots, T\}$, let $p_V(t)$ and $q_V(t)$ count the vertical unit-steps among the first $t$ steps with $\varepsilon = +1$ and $\varepsilon = -1$ respectively ($p_V(t) + q_V(t) \le K_V$). Then $\widehat X_{t, 2}(x_0, y_0) \in [y_0 - q_V(t), y_0 + p_V(t)]$ for all $(x_0, y_0) \in \mathbb Z^2$. For any horizontal step $H_{J_\ell}$ at time $s_\ell$ ($J_\ell = [c_\ell, d_\ell) \subset \mathbb Z_N$), $\operatorname{osc}_{x_0}\mathbf 1_{J_\ell}(\widehat X_{s_\ell - 1, 2}(x_0, y_0) \bmod N)$ can equal $1$ only if $[y_0 - q_V, y_0 + p_V]$ contains an adjacent pair $\{m, m + 1\}$ straddling $c_\ell - \frac12$ or $d_\ell - \frac12 \pmod N$, i.e. $y_0 \in [m_* - p_V + 1, m_* + q_V] \bmod N$ for $m_* \in \{c_\ell - 1, d_\ell - 1\}$—at most $2(p_V + q_V) \le 2 K_V$ rows $y_0 \in \mathbb Z_N$. Summing over $\ell = 1, \dots, K_H$ by subadditivity of $\operatorname{osc}_{x_0}$ yields (19.11). On $\mathbb Z_8^2$ with $V_1 = +1_{[0, 2)}$ and $H_1 = +1_{[1, 4)}$, rows $y_0 \in \{0, 3\}$ each have oscillation $1$ and all other rows $0$, giving sum $2 = 2\cdot 1\cdot 1$. $\square$

*Remark (Asymmetric $\mathbb Z_N^2$ fold-set stress audit `[NUMERICAL]`):* Independent multi-restart simulated annealing in `scratch/diag_sec19_sa_fold.c` and `scratch/diag_sec19_swap.c` tested asymmetric $(K_V, K_H) \in \{(3, 4), (4, 4), (6, 3), (3, 6), (4, 8), (5, 5), (6, 4), (3, 10), (8, 4)\}$ on $\mathbb Z_{24}^2$–$\mathbb Z_{48}^2$: every run hit `#empty(0, T) = 2 K_V K_H`, `|F_x(0, T)| = 4 K_V K_H`, and `|M_all| = 4 K_V K_H` to `ratio = 1.0000` with zero violations. Moreover, repeating $H_{[0, 8)}$ six times on Construct Theorem 17.3(3c)'s exact $K_V = 3$ witness collapsed the 1-step jump immediately (`delta = +7, +5, +1, +1, 0, +1`, while a single adjacent swap $V_3 \leftrightarrow H_{\mathrm{last}}$ changed `#empty` by $+3 > 2$), confirming that `#empty <= 2 K_V K_H` is an amortized global conservation law.

---

### 19.4 Numerical Verification of Section 19 [NUMERICAL — 2026-11-27 03:54 EST]

Verified in `scripts/test_sec19_small_piece_and_fold.c` (`clang -O2 -Wall -Wextra -Werror -lm`, zero warnings, 4/4 `PASS` in `< 3 s`):
1. **`Test 1` (Theorem 19.1 direct `(S1)` and $A_1$-mixing audit on $b_{\delta, N}$):** Measured `C_Lip = 1510.29` (proved analytic ceiling `E_eps/delta <= 11.2357`). Across $\rho \in \{0.25, 0.50, 1.00\}$ and $N \in \{1, 4, 16\}$ at $\varepsilon = 10^{-4}$, single-step `max E_eps/delta = 0.0777 << 11.2357` with exact `|X_1(A_1) ^ A_1| = 0` for all $\rho \le 0.5$ or even $N$; a 4-step shifted multi-scale cascade ($N_k = 2, 4, 8, 16$, total cost $A = 1.3030$) gave `E_eps = 0.08214` (`E/A = 0.0630 << 11.2357`) (`PASS`).
2. **`Test 2` (Theorem 19.2(1) small-piece coarea sum & Carbon perimeter $L_0$):** Carbon's reference flow had max single-tile level-set perimeter `L_0 = 1.2778`, so $\kappa = 18$ covers 100% of active resets of $b_{\delta, N}$ ($N = 1, \dots, 16$); across $b_{\delta, N}$ and a 16-scale eddy mixture, `max dyadic sum/(2*kappa*cost) = 0.8819 <= 1.0` (`PASS`).
3. **`Test 3` (Theorem 19.3(1) continuous all-$m_{\mathrm{sw}}$ folding $W_\infty$ / oscillation bound):** Across 20 random 10-epoch steep folding flows (`peak U*W ~ 21.9 >> 1`), `max int osc/(AV*AH) = 0.12615 <= 1.0` (`PASS`).
4. **`Test 4` (Theorem 19.3(2) exact 1D discrete pushforward & $\mathbb Z_N^2$ oscillation laws):** Across 1000 wild functions $f : \mathbb Z_{32} \to [-96, 96]$, `max #empty/(0.5*TV(f)) = 0.0232 <= 1.0`; exact sharpness `sum osc = 2 == 2*1*1` verified at $(K_V, K_H) = (1, 1)$ on $\mathbb Z_8^2$; across 500 random interleaved $\mathbb Z_{24}^2$ flows ($K_V, K_H \in \{1, \dots, 6\}$), `max sum osc/(2*KV*KH) = 1.0000 <= 1.0` with zero violations (`PASS`).

---

## 20. Universal All-Scale Flat-Sheet Reduction, Quantitative $W^{1, 1}$ Divergence-Free Rigidity, and Curvilinear Two-Family Straightening (`SHARP-TARGET.md`, 2026-11-27 04:25 EST)

By Theorem 19.2(3), every reset counted in `(H-COUPLE-WEAK/TS/END)` is unconditionally controlled by $O(A)$ except resets $I_r$ in shell $r_r \in [\frac16 R, \frac13 R)$ that have high cost-to-scale ratio $\operatorname{cost}(b|_{I_r}) > (r_r/c_0)^2$, tiny Lagrangian strain $< c_1$, and separation driven by $\kappa$-large sheets ($\ell_\nu > \kappa R$). While `Construct` attacks the pure $V + H$ shear combinatorial laws `(FIXED-TOY-2B)` on $\mathbb Z_N^2$ and `Carbon` treats multi-directional straight filaments, this section performs the complementary general-flow structural reduction with **zero $C^2$ norm and zero cost-vs-scale floor**, across **all** dyadic scales $R = 2^{-n}$ down to $\varepsilon$:

1. **Theorem 20.1 `[PROVED]` (Universal All-Scale Flat-Through-Crossing Sheet Reduction & Embeddedness Parallelism):** After a self-contained 1D **Multiscale Peak-Cap Theorem** (Part 1, eq. 20.1) and an exact sign-alternating short-loop filling identity for every regular level set $E_\lambda = \{b_\iota(t, \cdot) > \lambda\}$, Part 2 decomposes **every** smooth divergence-free flow $b$ of cost $A$ at **all** scales $R = 2^{-n}$ down to $\varepsilon$ into four pieces, eliminating: (i) coarse scales $R > \frac{1}{16 M}$, (ii) short-diameter loops $d_j \le 4 M R$ ($< 4345 M A$, eq. 20.2), (iii) bent squares where $\beta_{\hat\gamma_j}(\widehat{M Q}_\alpha) > \frac{1}{K M}$ via Peter Jones's Traveling Salesman Theorem ($< 4888 C_{\mathrm{PJ}} K^2 M^3 A$, eq. 20.3), and (iv) hairpin / one-sided arc squares via the Peak-Cap Theorem ($< 1.18\times 10^5 M A$, eq. 20.4). Part 3 then proves by Jordan separation inside $\widehat{M Q}$ that on **every** surviving flat, hairpin-free square $Q$, **all** surviving long level-curve arcs of $b_\iota(t, \cdot)$ hitting $\overline Q$ across **all** regular levels $\lambda$ are simultaneously through-crossing across $M Q$, trapped in $\frac{1}{K} R$-strips, and mutually parallel to a **single** unit direction $e_{Q, \iota}(t) \in \mathbb S^1$ up to angle $\theta \le \arcsin(6/M)$ (eq. 20.5).
2. **Theorem 20.2 `[PROVED]` (Streamline Curvature Coarea Law, Exact $\operatorname{div} b = 0$ Local Straight-Shear & Quantitative $W^{1, 1}$ Rigidity Theorem, and Global Curvilinear Two-Family Straightening):** Part 1 establishes the exact streamline-frame identity $|D_x b|_F^2 = (\partial_{n^\perp} v)^2 + (v\kappa_e)^2 + 2(\partial_n v)^2$ (eq. 20.6), yielding both the stream-function total curvature coarea law $\int_{\mathbb R}\mathcal K(\{\psi = \lambda\})\,d\lambda \le \|D_x b\|_{L^1(\mathbb T^2; |\cdot|_F)}$ (eq. 20.7) and the pointwise rigid-rotation control $|\omega| = |v\kappa_e| \le |D_x b|_F$ (so tiny Lagrangian strain $< c_1$ bounds streamline turning along trajectories by $< c_1$). Part 2 proves three zero-$C^2$ scale-invariant $\operatorname{div} b = 0$ local decompositions on any square $Q$ of side $R$: (a) aligned straight-shear and **rigid-rotation-corrected** straight-shear $L^1$/$L^2$ residual bounds (eqs. 20.8–20.10, where subtracting the zero-stretching solid-body rotation $\omega_Q(z - z_Q)^\perp$ makes $(1/R)\sum_Q \|\tilde r_Q^{(e_Q)}\|_{L^1(Q)}$ genuinely decay as $O(\kappa_0 R\|D_x b\|_{L^1})$ on curved shear rings), (b) pure $V + H$ axis-aligned residual $\|b - b_Q^{(VH)}\|_{L^1(Q)} \le R\|\partial_x b_1\|_{L^1(Q)}$ (eq. 20.11), and (c) a **Quantitative $W^{1, 1}$ Divergence-Free Rigidity Theorem** for crossed non-axis-aligned directions $e_1 \not\parallel e_2$ (eq. 20.12, with zero $1/|\det(e_1, e_2)|$ blowup on the inscribed parallelogram $P \subset Q$), showing that crossed non-axis-aligned sheets must collapse to either a pure $V$/$H$ shear or a constant-strain affine linear flow $b_{\mathrm{aff}}$ (eliminated by tiny Lagrangian strain). Part 3 proves that any flow driven by two time-independent curvilinear sheet families forming a smooth area-preserving $M_{\mathrm{Lip}}$-bi-Lipschitz diffeomorphism $\Phi = (\phi_1, \phi_2) : \mathbb T^2 \to \mathbb T^2$ conjugates identically to an exact pure $V + H$ shear flow $\tilde b$ with explicit cost and $E_\varepsilon$ bounds (eqs. 20.13–20.14).

---

### 20.1 Universal All-Scale Flat-Through-Crossing Sheet Reduction & Embeddedness Parallelism [PROVED — 2026-11-27 04:25 EST]

**Notation (Jones $\beta$-number and lifted curves).** For any nonempty compact set $E \subset \mathbb R^2$ and closed square $S \subset \mathbb R^2$ of side length $\ell(S) > 0$, define
$$
\beta_E(S) \ :=\ \inf_{L \text{ line in }\mathbb R^2}\ \sup_{z \in E \cap S} \frac{\operatorname{dist}(z, L)}{\ell(S)}
$$
(with $\beta_E(S) := 0$ if $E \cap S = \emptyset$). By compactness of $E \cap S$, the infimum is attained by a line $L$ whenever $E \cap S \ne \emptyset$. By Peter Jones's Traveling Salesman Theorem (Jones 1990, Theorem 1), there is an absolute constant $C_{\mathrm{PJ}} < \infty$ such that for every compact connected set $\Gamma \subset \mathbb R^2$ of finite length $\mathcal H^1(\Gamma) < \infty$, summing over all standard dyadic squares $Q^* \in \mathcal D(\mathbb R^2)$ (all scales $2^k$, $k \in \mathbb Z$, and all grid translates in $\mathbb R^2$) obeys
$$
\sum_{Q^* \in \mathcal D(\mathbb R^2)} \beta_\Gamma(3 Q^*)^2\,\ell(Q^*) \ \le\ C_{\mathrm{PJ}}\,\mathcal H^1(\Gamma),
$$
where $3 Q^*$ is the concentric triple of $Q^*$ ($\ell(3 Q^*) = 3\,\ell(Q^*)$).

Fix a power of two $M = 2^m \ge 16$ ($m \ge 4$) and a flatness parameter $K \ge 16$. For every dyadic scale $R = 2^{-n} \le \frac{1}{16 M}$ ($n \ge m + 4$, so $4 M R \le \frac14$ and $M R = 2^{m - n} \le \frac{1}{16}$ is dyadic), every $t \in [0, 1]$, $\iota \in \{1, 2\}$, and every regular value $\lambda \in (m_\iota(t), M_\iota(t))$ of $b_\iota(t, \cdot)$, write $E_\lambda := \{z \in \mathbb T^2 : b_\iota(t, z) > \lambda\}$ and $\Gamma_\lambda := \partial E_\lambda = \bigsqcup_j \gamma_j$ (a finite disjoint union of smooth simple closed curves on $\mathbb T^2$). Let $d_j := \operatorname{diam}_{\mathbb T^2}(\gamma_j)$, $\mathcal S := \{j : d_j \le 4 M R\}$, and $\mathcal L := \{j : d_j > 4 M R\}$.

- **Short loops ($j \in \mathcal S$):** Since $d_j \le 4 M R \le \frac14$, $\gamma_j$ lifts isometrically to a Jordan curve $\hat\gamma_j \subset \mathbb R^2$ bounding a unique open disk $D(\gamma_j) \subset \mathbb T^2$ of area $|D(\gamma_j)| \le d_j^2 \le \frac12 d_j\mathcal H^1(\gamma_j)$. Put $\sigma_j := +1$ if $E_\lambda$ lies on the $D(\gamma_j)$-side of $\gamma_j$ and $\sigma_j := -1$ otherwise. As proved in Part 2 below, $\mathbf 1_{E_\lambda} = \sum_{j \in \mathcal S} \sigma_j\,\mathbf 1_{D(\gamma_j)} + \mathbf 1_{\widetilde E_{\lambda, > 4 M R}}$ a.e. for a unique open set $\widetilde E_{\lambda, > 4 M R} \subset \mathbb T^2$ with $\partial\widetilde E_{\lambda, > 4 M R} = \bigsqcup_{j \in \mathcal L} \gamma_j$.
- **Long-loop lifts ($j \in \mathcal L$):** Parameterize $\gamma_j : \mathbb R / L_j\mathbb Z \to \mathbb T^2$ by arc length ($L_j := \mathcal H^1(\gamma_j)$) and fix a smooth lift $\tilde\gamma_j : \mathbb R \to \mathbb R^2$ ($\pi\circ\tilde\gamma_j = \gamma_j$, $\tilde\gamma_j(s + L_j) = \tilde\gamma_j(s) + v_j$, $v_j \in \mathbb Z^2$). Set $\hat\gamma_j := \tilde\gamma_j([0, L_j])$ if $v_j = 0$ (contractible) and $\hat\gamma_j := \tilde\gamma_j([0, 2 L_j])$ if $v_j \ne 0$ (non-contractible), so $\mathcal H^1(\hat\gamma_j) \le 2 L_j$. For any square $Q \in \mathcal G_R^{(a, b)}$ ($(a, b) \in \{0, \frac12 R\}^2$), let $M Q \subset \mathbb T^2$ be the concentric square of side $M R \le \frac{1}{16}$ ($\operatorname{diam}_{\mathbb T^2}(\overline{M Q}) = \sqrt{2} M R < 4 M R < d_j$). Every connected component $\alpha$ of $\gamma_j \cap \overline{M Q}$ hitting $\overline Q$ is a closed arc with both endpoints on $\partial(M Q)$ and arc length $< L_j$, so choosing its starting parameter $s_1 \in [0, L_j)$ yields a unique unbroken isometric lift $\hat\alpha = \tilde\gamma_j([s_1, s_2]) \subset \hat\gamma_j \cap \widehat{M Q}_\alpha$ inside the corresponding lifted square $\widehat{M Q}_\alpha \subset \mathbb R^2$ (concentric with $\widehat Q_\alpha$).
- **Three-way square partition of $\mathcal G_R^{(a, b)}$ for each $(t, \iota, \lambda)$:**
  1. $Q \in \mathcal G_{\mathrm{bent}}(t, \iota, \lambda; R, a, b)$ if there exist $j \in \mathcal L$ and a component arc $\alpha$ of $\gamma_j \cap \overline{M Q}$ hitting $\overline Q$ such that $\beta_{\hat\gamma_j}(\widehat{M Q}_\alpha) > \frac{1}{K M}$.
  2. $Q \in \mathcal G_{\mathrm{hair}}(t, \iota, \lambda; R, a, b)$ if $Q \notin \mathcal G_{\mathrm{bent}}$ and there exist $j \in \mathcal L$ and a component arc $\alpha$ of $\gamma_j \cap \overline{M Q}$ hitting $\overline Q$ such that, for an attaining line $L_\alpha$ of $\beta_{\hat\gamma_j}(\widehat{M Q}_\alpha) \le \frac{1}{K M}$ (unit tangent $e_L$), both endpoints of $\hat\alpha$ lie in the same end-cap $E_\alpha^+$ or $E_\alpha^-$ of $\mathcal N_{\frac{1}{K} R}(L_\alpha) \cap \partial(\widehat{M Q}_\alpha)$, where $E_\alpha^\pm := \{z \in \mathcal N_{\frac{1}{K} R}(L_\alpha) \cap \partial(\widehat{M Q}_\alpha) : \pm(z - z_Q)\cdot e_L > 0\}$.
  3. $Q \in \mathcal G_{\mathrm{flat}}(t, \iota, \lambda; R, a, b) := \mathcal G_R^{(a, b)} \setminus (\mathcal G_{\mathrm{bent}} \cup \mathcal G_{\mathrm{hair}})$.

Define the Borel measurable short-loop part $b_{\iota, \mathrm{short}}^{(R)}(t, z) := \int_{m_\iota(t)}^{M_\iota(t)} \sum_{j \in \mathcal S} \sigma_j\,\mathbf 1_{D(\gamma_j)}(z)\,d\lambda$, the bent and hairpin indicators $w_{\iota, R}^{\mathrm{bent}}(t, z) := \sum_{a, b} \int_{m_\iota(t)}^{M_\iota(t)} \mathbf 1_{Q_{a, b}(z) \in \mathcal G_{\mathrm{bent}}}\,d\lambda$ and $w_{\iota, R}^{\mathrm{hair}}(t, z) := \sum_{a, b} \int_{m_\iota(t)}^{M_\iota(t)} \mathbf 1_{Q_{a, b}(z) \in \mathcal G_{\mathrm{hair}}}\,d\lambda$, and for $z_1, z_2 \in Q \in \mathcal G_R^{(a, b)}$ the flat long-sheet difference
$$
\Delta_{\iota, Q}^{\mathrm{flat}}(t; z_1, z_2) \ :=\ \int_{m_\iota(t)}^{M_\iota(t)} \mathbf 1_{Q \in \mathcal G_{\mathrm{flat}}(t, \iota, \lambda; R, a, b)}\,\Big(\mathbf 1_{\widetilde E_{\iota, \lambda, > 4 M R}(t)}(z_2) - \mathbf 1_{\widetilde E_{\iota, \lambda, > 4 M R}(t)}(z_1)\Big)\,d\lambda.
$$
For any completed reset $I_r = [\tau_r^\bullet, \tau_{r+1}^\bullet]$ ($\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$) at fine scale $r_r \in [\frac16 R, \frac13 R)$ ($R = 2^{-n} \le \frac{1}{16 M}$) with first hitting time $t_*$ of $d(X_{t_*} u, X_{t_*} v) = \frac32 r_r$, every $t \in [\tau_r^\bullet, t_*]$ has $d_\infty(X_t u, X_t v) < \frac12 R$, so $X_t u, X_t v$ lie in a common square $Q(t) \in \mathcal G_R^{(a(t), b(t))}$, giving
$$
|b(t, X_t v) - b(t, X_t u)|_2 \ \le\ \sum_{\iota=1}^2 \Big(|b_{\iota, \mathrm{short}}^{(R)}(t, X_t v) - b_{\iota, \mathrm{short}}^{(R)}(t, X_t u)| + w_{\iota, R}^{\mathrm{bent}}(t, X_t u) + w_{\iota, R}^{\mathrm{hair}}(t, X_t u) + |\Delta_{\iota, Q(t)}^{\mathrm{flat}}(t; X_t u, X_t v)|\Big).
$$
Since $\int_{\tau_r^\bullet}^{t_*} |b(t, X_t v) - b(t, X_t u)|_2\,dt \ge \frac12 r_r$, every fine-scale reset belongs to at least one of four categories (each with threshold $\frac18 r_r \ge \frac{1}{48} R$): short-loop driven ($m_{\mathrm{trans+\bullet}}^{\mathrm{short}}$), bent-sheet driven ($m_{\mathrm{trans+\bullet}}^{\mathrm{bent}}$), hairpin driven ($m_{\mathrm{trans+\bullet}}^{\mathrm{hair}}$), or **flat through-crossing sheet driven** ($m_{\mathrm{trans+\bullet}}^{\mathrm{flat}}$).

**Theorem 20.1 (1D Multiscale Peak-Cap Theorem, Universal All-Scale Flat-Sheet Reduction, and Embeddedness Parallelism).**
1. *(Self-contained 1D Multiscale Peak-Cap Theorem)* *Let $f : [0, L] \to \mathbb R$ be continuous with finite total variation $\operatorname{TV}(f) < \infty$, and fix any base $c > 0$ and dyadic ladder $H_n := c\,2^{-n}$ ($n \in \mathbb Z$). For each $n \in \mathbb Z$, let $\mathcal P_n(f)$ denote the set of **peak-caps** $(J, k)$ where $k \in \mathbb Z$, $J = (a, b) \subset (0, L)$ is a connected component of $\{s \in (0, L) : f(s) > k\frac{H_n}{2}\}$ satisfying $f(a) \le k\frac{H_n}{2}$ and $f(b) \le k\frac{H_n}{2}$, and $\sup_{s \in J} f(s) \in [(k + 1)\frac{H_n}{2},\; (k + 2)\frac{H_n}{2})$. Then:*
   - *(i)* *Every $H_n$-peak $0 \le s_1 < s_* < s_2 \le L$ with $f(s_*) - \max(f(s_1), f(s_2)) \ge H_n$ contains at least one peak-cap $(J, k) \in \mathcal P_n(f)$ with $J \Subset (s_1, s_2)$;*
   - *(ii)* *For each fixed $n \in \mathbb Z$, the intervals $\{J : (J, k) \in \mathcal P_n(f)\}$ are pairwise disjoint;*
   - *(iii)* *Summing across all dyadic scales $n \in \mathbb Z$ obeys*
     $$
     \sum_{n \in \mathbb Z} H_n\,|\mathcal P_n(f)| \ \le\ 4\,\operatorname{TV}(f).
     \tag{20.1}
     $$
2. *(Universal All-Scale Flat-Sheet Reduction — ZERO $C^2$ norm, ZERO cost-vs-scale floor)* *For every smooth divergence-free flow $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ of cost $A \ge 0$, every $\varepsilon \in (0, \frac{1}{16})$, $\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$, every admissible pair measure $\mu$ ($\mu_1, \mu_2 \le \mathrm{Leb}$), every power of two $M = 2^m \ge 16$, and every flatness parameter $K \ge 16$:*
   - *(a) Coarse scales $R > \frac{1}{16 M}$:* $\iint m_{\mathrm{trans+\bullet}}^{(r_r \ge \frac{1}{48 M})}\,d\mu \le (68 + 384\log_2(4 M))\,A$.
   - *(b) Short-diameter loops ($d_j \le 4 M R$, summed over all $R = 2^{-n} \le \frac{1}{16 M}$ down to $\varepsilon$):*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{\mathrm{short}}(b; u, v)\,d\mu(u, v) \ \le\ 3072\sqrt{2}\,M\,A \ <\ 4345\,M\,A.
     \tag{20.2}
     $$
   - *(c) Bent / non-flat squares ($\beta_{\hat\gamma_j}(\widehat{M Q}_\alpha) > \frac{1}{K M}$, summed over all $R = 2^{-n} \le \frac{1}{16 M}$ down to $\varepsilon$):*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{\mathrm{bent}}(b; u, v)\,d\mu(u, v) \ \le\ 3456\sqrt{2}\,C_{\mathrm{PJ}}\,K^2 M^3\,A \ <\ 4888\,C_{\mathrm{PJ}}\,K^2 M^3\,A.
     \tag{20.3}
     $$
   - *(d) Hairpin / one-sided arc squares (summed over all $R = 2^{-n} \le \frac{1}{16 M}$ down to $\varepsilon$):*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{\mathrm{hair}}(b; u, v)\,d\mu(u, v) \ \le\ 83{,}232\sqrt{2}\,M\,A \ <\ 1.18\times 10^5\,M\,A.
     \tag{20.4}
     $$
3. *(Embeddedness Parallelism Theorem)* *Fix any $t \in [0, 1]$, $\iota \in \{1, 2\}$, $R = 2^{-n} \le \frac{1}{16 M}$, and $Q \in \mathcal G_R^{(a, b)}$. Let $\Lambda_{\mathrm{flat}}(Q; t, \iota)$ be the set of regular values $\lambda \in (m_\iota(t), M_\iota(t))$ such that $Q \in \mathcal G_{\mathrm{flat}}(t, \iota, \lambda; R, a, b)$ and $\partial\widetilde E_{\iota, \lambda, > 4 M R}(t) \cap \overline Q \ne \emptyset$. If $\Lambda_{\mathrm{flat}}(Q; t, \iota) \ne \emptyset$, then there exists a single unit direction $e_{Q, \iota}(t) \in \mathbb S^1$ such that **every** component arc $\alpha$ of $\partial\widetilde E_{\iota, \lambda, > 4 M R}(t) \cap \overline{M Q}$ hitting $\overline Q$ across **every** $\lambda \in \Lambda_{\mathrm{flat}}(Q; t, \iota)$ is through-crossing across $M Q$, lies in $\mathcal N_{\frac{1}{K} R}(L_\alpha)$ for a line $L_\alpha$ whose unit direction $e_\alpha$ satisfies*
   $$
   \sin\angle\big(e_\alpha,\; e_{Q, \iota}(t)\big) \ \le\ \frac{6}{M},
   \tag{20.5}
   $$
   *and hence inside $Q$ lies in a straight strip of width $\le 2\big(\frac{1}{K} + \frac{9.1}{M}\big) R$ parallel to $e_{Q, \iota}(t)$.*

*Proof.*
**Part 1.** *(i)* Let $s_{**} \in [s_1, s_2]$ be a global maximizer of $f$ on $[s_1, s_2]$. Then $f(s_{**}) \ge f(s_*) \ge \max(f(s_1), f(s_2)) + H_n$, so $s_{**} \in (s_1, s_2)$. Set $k := \lfloor \frac{2 f(s_{**})}{H_n}\rfloor - 1$, so $(k + 1)\frac{H_n}{2} \le f(s_{**}) < (k + 2)\frac{H_n}{2}$ and $\max(f(s_1), f(s_2)) \le f(s_{**}) - H_n < k\frac{H_n}{2}$. Let $J = (a, b)$ be the connected component of $\{s \in (0, L) : f(s) > k\frac{H_n}{2}\}$ containing $s_{**}$. Since $f(s_1), f(s_2) < k\frac{H_n}{2}$, we have $s_1 < a < s_{**} < b < s_2$, $f(a) = f(b) = k\frac{H_n}{2}$, and $\sup_J f = f(s_{**}) \in [(k + 1)\frac{H_n}{2},\; (k + 2)\frac{H_n}{2})$, so $(J, k) \in \mathcal P_n(f)$.

*(ii)* Let $(J_1, k_1), (J_2, k_2) \in \mathcal P_n(f)$ for the same $n$ with $J_1 \cap J_2 \ne \emptyset$. If $k_1 = k_2$, both are connected components of the same set $\{f > k_1\frac{H_n}{2}\}$, so $J_1 = J_2$. If $k_1 < k_2$ (so $k_2 \ge k_1 + 1$), then $f > k_2\frac{H_n}{2} > k_1\frac{H_n}{2}$ on $J_2$, forcing $J_2 \subset J_1$, whence $\sup_{J_1} f \ge \sup_{J_2} f \ge (k_2 + 1)\frac{H_n}{2} \ge (k_1 + 2)\frac{H_n}{2}$, contradicting $(J_1, k_1) \in \mathcal P_n(f)$.

*(iii)* For each $(J, k) \in \mathcal P_n(f)$ ($J = (a, b)$), pick a maximizer $s_J \in J$ with $f(s_J) = \sup_J f$, and consider the open height band $I_{J, k} := (k\frac{H_n}{2},\; (k + \frac12)\frac{H_n}{2})$ of length $\frac14 H_n$. For every $y \in I_{J, k}$, let $C_J(y) = (a_y, b_y)$ be the connected component of $\{s \in (0, L) : f(s) > y\}$ containing $s_J$. Since $f(a), f(b) \le k\frac{H_n}{2} < y$, we have $C_J(y) \Subset J \subset (0, L)$ and $f(a_y) = f(b_y) = y$, with $\sup_{C_J(y)} f = f(s_J) \in [(k + 1)\frac{H_n}{2},\; (k + 2)\frac{H_n}{2})$. Subtracting $y \in (k\frac{H_n}{2}, (k + \frac12)\frac{H_n}{2})$ yields the strict two-sided sandwich $\frac14 H_n < \sup_{C_J(y)} f - y < H_n$, i.e. $h(C, y) < c\,2^{-n} < 4\,h(C, y)$ where $h(C, y) := \sup_C f - y$. An open interval $(h, 4 h)$ of ratio $4 = 2^2$ contains at most $2$ numbers of the form $c\,2^{-n}$ ($n \in \mathbb Z$), and for each fixed $n$, pairwise disjointness of $J$ implies at most one $(J, k) \in \mathcal P_n(f)$ satisfies $C_J(y) = C$. Letting $\mathcal C(y)$ be the set of all interior connected components $C = (a_y, b_y) \Subset (0, L)$ of $\{f > y\}$, we get $\sum_{n \in \mathbb Z}\sum_{(J, k) \in \mathcal P_n(f)} \mathbf 1_{I_{J, k}}(y) \le 2\,|\mathcal C(y)|$. Moreover, if two distinct $C_1, C_2 \in \mathcal C(y)$ share an endpoint $b_1 = a_2$, then $b_1$ is a local minimum of $f$ with value $y$, so $y \in E_{\min} := \{\min_{[p, q]} f : p, q \in \mathbb Q,\; 0 \le p < q \le L\}$, which is at most countable. For every $y \in \mathbb R \setminus E_{\min}$, the $2|\mathcal C(y)|$ endpoints are pairwise distinct points of $f^{-1}(y)$, so $2|\mathcal C(y)| \le \# f^{-1}(y)$. Integrating over $y \in \mathbb R$ by Tonelli and Banach's indicatrix theorem ($\int_{\mathbb R}\# f^{-1}(y)\,dy = \operatorname{TV}(f)$) gives $\frac14\sum_{n \in \mathbb Z} H_n |\mathcal P_n(f)| \le \operatorname{TV}(f)$, proving (20.1).

**Part 2.** First verify the exact short-loop filling identity on $\mathbb T^2 \setminus \Gamma_\lambda$: set $f(z) := \mathbf 1_{E_\lambda}(z) - \sum_{j \in \mathcal S} \sigma_j\,\mathbf 1_{D(\gamma_j)}(z)$. Across every short loop $\gamma_j$ ($j \in \mathcal S$), $\mathbf 1_{E_\lambda}$ and $\sigma_j\mathbf 1_{D(\gamma_j)}$ have the exact same jump $\sigma_j$ while all other terms are continuous, so $f$ extends continuously as a locally constant integer-valued function on every connected component $W$ of $\mathbb T^2 \setminus \bigcup_{j \in \mathcal L} \gamma_j$. Any two closed disks $\overline{D(\gamma_j)}, \overline{D(\gamma_k)}$ ($j, k \in \mathcal S$) that intersect lie together in a ball of radius $\frac14$ lifting isometrically to $\mathbb R^2$, so by disjointness of their boundaries they are nested; hence $K_{\mathcal S} := \bigcup_{j \in \mathcal S} \overline{D(\gamma_j)}$ is a finite pairwise disjoint union of compact disks $K_1, \dots, K_r$ each of diameter $\le 4 M R$. If $W \subset K_{\mathcal S}$, connectedness of $W$ forces $\overline W \subset K_i$ for one $i$, giving $\operatorname{diam}(\overline W) \le 4 M R$; yet either $\mathcal L = \emptyset$ ($W = \mathbb T^2$, $\operatorname{diam} = \frac{1}{\sqrt{2}} > \frac14 \ge 4 M R$) or $\partial W$ contains an entire loop $\gamma_{j_0}$ ($j_0 \in \mathcal L$, $\operatorname{diam}(\overline W) \ge d_{j_0} > 4 M R$), a contradiction. Thus every $W$ contains $z_0 \in W \setminus K_{\mathcal S}$ where $f(z_0) = \mathbf 1_{E_\lambda}(z_0) \in \{0, 1\}$, so $f = \mathbf 1_{\widetilde E_{\lambda, > 4 M R}}$ is an exact indicator with $\partial\widetilde E_{\lambda, > 4 M R} = \bigsqcup_{j \in \mathcal L} \gamma_j$. Under smooth ambient isotopy of regular level sets, the loop diameters $d_j$ and $\beta_{\hat\gamma_j}(\widehat{M Q}_\alpha)$ vary continuously, so $b_{\iota, \mathrm{short}}^{(R)}, w_{\iota, R}^{\mathrm{bent}}, w_{\iota, R}^{\mathrm{hair}}, \Delta_{\iota, Q}^{\mathrm{flat}}$ are Borel measurable.

*(a)* Coarse scales $r_r \ge \frac{1}{12}$ contribute $< 68 A$ by (19.4), and the $\log_2(4 M)$ shells $R = 2^{-n}$ with $\frac{1}{8 M} \le R \le \frac14$ ($2 \le n \le m + 3$) each contribute $\le 384 A$ by (19.5).

*(b)* For each $j \in \mathcal S$, $\hat\gamma_j$ lies in an axis-aligned square of side $d_j$, so by convexity $|D(\gamma_j)| \le d_j^2$, while joining two points of $\hat\gamma_j$ at distance $d_j$ by two disjoint arcs gives $\mathcal H^1(\gamma_j) \ge 2 d_j$; thus $\sum_{Q \in \mathcal G_R^{(a, b)}} \|\mathbf 1_{D(\gamma_j)} - \overline{\mathbf 1_{D(\gamma_j)}}_Q\|_{L^1(Q)} \le 2|D(\gamma_j)| \le d_j\mathcal H^1(\gamma_j)$. Summing over $4$ shifted grids, integrating in $\lambda$, and summing over $n \ge m + 4$ ($R = 2^{-n}$) with the reset Markov threshold $\frac18 r_r \ge \frac{1}{48} R$ (using $\sum_{2^{-n} \ge d_j/(4 M)} 2^n < \frac{8 M}{d_j}$, factor $2$ for $X_t u, X_t v$, and $\sum_\iota \|\nabla b_\iota\|_{L^1} \le \sqrt{2}\|D_x b\|_{L^1}$) yields $\le 48\cdot 2\cdot 4\cdot 8 M\cdot\sqrt{2}\,A = 3072\sqrt{2}\,M\,A < 4345\,M\,A$, proving (20.2).

*(c)* Fix $R = 2^{-n} \le \frac{1}{16 M}$ ($M R = 2^{m - n}$ dyadic). If $Q \in \mathcal G_{\mathrm{bent}}(t, \iota, \lambda; R, a, b)$ is witnessed by $(j, \alpha)$, let $Q^* \in \mathcal D_{M R}(\mathbb R^2)$ be the unique dyadic square of side $M R$ containing the center $z_Q$ of $\widehat Q_\alpha$. Then $\widehat{M Q}_\alpha \subset 3 Q^*$ (since $|z - z_Q|_\infty \le \frac12 M R$ implies $\operatorname{dist}_\infty(z, \text{center}(Q^*)) \le M R < \frac32 M R$), so $\beta_{\hat\gamma_j}(3 Q^*) \ge \frac13 \beta_{\hat\gamma_j}(\widehat{M Q}_\alpha) > \frac{1}{3 K M}$. For each fixed $Q^* \in \mathcal D_{M R}(\mathbb R^2)$, at most $4 M^2$ pairs $((a, b), Q)$ across the $4$ shifted grids have centers in $Q^*$. Since $|Q| = R^2$ and $\frac{4 M^2 R^2}{R} = 4 M\,\ell(Q^*)$, Chebyshev's inequality $\mathbf 1_{\beta > \frac{1}{3 K M}} \le 9 K^2 M^2 \beta^2$ and Jones's theorem ($\mathcal H^1(\hat\gamma_j) \le 2\mathcal H^1(\gamma_j)$) give
$$
\sum_{n = m + 4}^\infty \frac{1}{2^{-n}} \int_{\mathbb T^2} w_{\iota, 2^{-n}}^{\mathrm{bent}}(t, z)\,dz
\ \le\ \int_{m_\iota(t)}^{M_\iota(t)} \sum_{j \in \mathcal L} 36 K^2 M^3 \sum_{Q^* \in \mathcal D(\mathbb R^2)} \beta_{\hat\gamma_j}(3 Q^*)^2\,\ell(Q^*)\,d\lambda
\ \le\ 72 C_{\mathrm{PJ}} K^2 M^3 \int_{m_\iota(t)}^{M_\iota(t)} \mathcal H^1(\Gamma_{\iota, \lambda}(t))\,d\lambda.
$$
Multiplying by $48$ (since $w^{\mathrm{bent}}$ is evaluated only at $X_t u$ with threshold $\frac{1}{48} R$) and $\sqrt{2}$ (summing $\iota \in \{1, 2\}$) gives $48\sqrt{2}\cdot 72 C_{\mathrm{PJ}} K^2 M^3 A = 3456\sqrt{2}\,C_{\mathrm{PJ}} K^2 M^3 A < 4888\,C_{\mathrm{PJ}} K^2 M^3 A$, proving (20.3).

*(d)* Fix $Q \in \mathcal G_{\mathrm{hair}}(t, \iota, \lambda; R, a, b)$ witnessed by $(j, \alpha)$ with lift $\hat\alpha = \tilde\gamma_j([s_1, s_2]) \subset \mathcal N_{\frac{1}{K} R}(L_\alpha)$ hitting $\widehat Q_\alpha$ at $z_* = \tilde\gamma_j(s_*)$ ($s_* \in (s_1, s_2)$). Since $\operatorname{dist}(z_Q, L_\alpha) \le |z_Q - z_*|_2 + \frac{1}{K} R \le (\frac{\sqrt{2}}{2} + \frac{1}{16}) R < 0.8 R$, every $z \in \mathcal N_{\frac{1}{K} R}(L_\alpha) \cap \partial(\widehat{M Q}_\alpha)$ obeys $|(z - z_Q)\cdot n_L| < 0.9 R$ and $|z - z_Q|_2 \ge \frac{M}{2} R$, hence $|(z - z_Q)\cdot e_L| > \sqrt{(M/2)^2 - 0.81}\,R > (\frac{M}{2} - 0.1) R$ (for $M \ge 16$). Thus $E_\alpha^\pm$ are disjoint end-caps. Replacing $e_L$ by $-e_L$ if needed, both endpoints $\hat\alpha(s_1), \hat\alpha(s_2)$ lie in $E_\alpha^+$. Pick $q \in \{0, \dots, 15\}$ so $u_q := (\cos\frac{q\pi}{8}, \sin\frac{q\pi}{8})$ makes angle $\le \frac{\pi}{16}$ with $-e_L$ ($\cos\frac{\pi}{16} > 0.98$, $\sin\frac{\pi}{16} < 0.20$), and set $f_{j, q}(s) := \tilde\gamma_j(s)\cdot u_q$ on $[0, L_j]$ (if $v_j = 0$) or $[0, 2 L_j]$ (if $v_j \ne 0$). Then for $p \in \{\hat\alpha(s_1), \hat\alpha(s_2)\}$, $(p - z_Q)\cdot u_q < -0.98(\frac{M}{2} - 0.1) R + 0.20(0.9) R < -0.49 M R + 0.28 R$, while $(z_* - z_Q)\cdot u_q \ge -0.71 R$, giving $f_{j, q}(s_*) - \max(f_{j, q}(s_1), f_{j, q}(s_2)) > 0.49 M R - 0.99 R \ge \frac{M}{3} R =: H_n$ (for all $M \ge 16$). By Part 1(i), there exists $(J, k) \in \mathcal P_n(f_{j, q})$ with $J \Subset (s_1, s_2)$; picking its leftmost maximizer $z_{J, k} := \tilde\gamma_j(s_{J, k}) \in \hat\alpha \subset \widehat{M Q}_\alpha$ gives $|z_Q - z_{J, k}|_\infty \le \frac12 M R$, so at most $4(M + 1)^2$ pairs $((a, b), Q)$ map to $(J, k)$. Substituting $2^{-n} = \frac{3}{M} H_n$, applying (20.1) with $\sum_{q=0}^{15} \operatorname{TV}(f_{j, q}) \le 16\,\mathcal H^1(\hat\gamma_j) \le 32\,\mathcal H^1(\gamma_j)$, and using $(M + 1)^2/M \le \frac{289}{256} M$ (for $M \ge 16$) yields
$$
\sum_{n = m + 4}^\infty \frac{1}{2^{-n}} \int_{\mathbb T^2} w_{\iota, 2^{-n}}^{\mathrm{hair}}(t, z)\,dz
\ \le\ \int_{m_\iota(t)}^{M_\iota(t)} \sum_{j \in \mathcal L} \frac{12(M + 1)^2}{M}\cdot 4\cdot 32\,\mathcal H^1(\gamma_j)\,d\lambda
\ \le\ 1734\,M \int_{m_\iota(t)}^{M_\iota(t)} \mathcal H^1(\Gamma_{\iota, \lambda}(t))\,d\lambda.
$$
Multiplying by $48\sqrt{2}$ gives $83{,}232\sqrt{2}\,M\,A < 1.18\times 10^5\,M\,A$, proving (20.4).

**Part 3.** Pick any $\lambda_0 \in \Lambda_{\mathrm{flat}}(Q; t, \iota)$ and any component arc $\alpha_0$ of $\partial\widetilde E_{\lambda_0, > 4 M R} \cap \overline{M Q}$ hitting $\overline Q$, and let $e_{Q, \iota}(t)$ be the unit tangent of its attaining line $L_0$. Lift $\overline{M Q}$ isometrically to $\widehat{M Q} = [-\frac{M}{2} R, \frac{M}{2} R]^2$ centered at $0$ ($\widehat Q = [-\frac12 R, \frac12 R]^2$). Take any other $\lambda_1 \in \Lambda_{\mathrm{flat}}(Q; t, \iota)$ and any component arc $\alpha_1 \ne \alpha_0$ hitting $\overline Q$ (with attaining line $L_1$, unit tangent $e_1$, normal $n_1 = e_1^\perp$). Since regular level sets at distinct levels are disjoint and distinct components at the same level are disjoint, $\alpha_0 \cap \alpha_1 = \emptyset$. Both strips $S_i := \mathcal N_{\frac{1}{K} R}(L_i) = \{z : |z\cdot n_i - d_i| \le \frac{1}{K} R\}$ satisfy $|d_i| < 0.8 R$ and $\frac{1}{K} R \le \frac{1}{16} R$, so $|z\cdot n_i| < 0.87 R$ on $S_i$. Let $\theta \in [0, \frac{\pi}{2}]$ be the acute angle between $L_0$ and $L_1$, and suppose for contradiction $\sin\theta > \frac{6}{M}$. Writing any $z \in S_0 \cap S_1$ in the basis $\{e_0, e_1\}$ gives $|z|_2 \le \frac{|z\cdot n_0| + |z\cdot n_1|}{\sin\theta} < \frac{1.74 R}{6/M} = 0.29 M R < \frac{M}{2} R$, so $S_0 \cap S_1 \Subset \operatorname{int}(\widehat{M Q})$. For any $z \in E_0^\pm$, writing $z = a e_0 + b n_0$ with $\pm a > (\frac{M}{2} - 0.1) R \ge 0.49 M R$ and $|b| < 0.87 R$ gives $|a(e_0\cdot n_1)| > 0.49 M R \cdot \frac{6}{M} = 2.94 R$ while $|b(n_0\cdot n_1) - d_1| < 1.67 R$, so $z\cdot n_1 - d_1$ has strictly opposite signs on $E_0^+$ and $E_0^-$ with magnitude $> 1.27 R > \frac{1}{K} R$. Because $\alpha_1 \subset S_1 \cap \widehat{M Q}$ connects $E_1^-$ to $E_1^+$ on $\partial(\widehat{M Q})$, Jordan's crosscut theorem in the closed square $\widehat{M Q}$ separates $E_0^+$ and $E_0^-$ into distinct components of $\widehat{M Q} \setminus \alpha_1$. Since $\alpha_0$ is a connected arc in $\widehat{M Q}$ joining $E_0^-$ to $E_0^+$, $\alpha_0 \cap \alpha_1 \ne \emptyset$, a contradiction. Thus $\sin\theta \le \frac{6}{M}$, proving (20.5). Rotating $L_\alpha$ about its intersection with $\{z\cdot e_{Q, \iota}(t) = 0\}$ (which lies at distance $< 0.8 R$ from $0$, hence at distance $< (\frac{\sqrt{2}}{2} + 0.8) R < 1.51 R$ from every point of $\widehat Q$) to be parallel to $e_{Q, \iota}(t)$ shifts points in $\widehat Q$ by at most $1.51 R\sin\theta < \frac{9.1}{M} R$, trapping $\alpha \cap Q$ inside a straight strip of width $2(\frac{1}{K} + \frac{9.1}{M}) R$ parallel to $e_{Q, \iota}(t)$. $\square$

---

### 20.2 Streamline Curvature Law, Exact $\operatorname{div} b = 0$ Local Rigidity, and Global Curvilinear Straightening [PROVED — 2026-11-27 04:25 EST]

Theorem 20.1 reduces **every** smooth divergence-free flow at all scales down to $\varepsilon$ to locally parallel flat sheets $e_{Q, 1}(t), e_{Q, 2}(t)$ on each surviving square $Q$. We now establish the exact $\operatorname{div} b = 0$ local structural laws that govern those sheets without any $C^2$ assumption, together with the exact global straightening theorem for curvilinear two-family shear flows.

**Theorem 20.2 (Streamline Curvature Coarea Law, Quantitative $W^{1, 1}$ Divergence-Free Rigidity, and Curvilinear Two-Family Straightening).** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be any smooth divergence-free flow of cost $A$, and write $\tilde b(t, z) := b(t, z) - \bar b(t) = \nabla^\perp\psi(t, z)$ with smooth stream function $\psi(t, \cdot) \in C^\infty(\mathbb T^2)$.*
1. *(Exact streamline-frame Frobenius identity, total curvature coarea law, and Lagrangian rotation control)* *At every point where $v := |\tilde b|_2 > 0$, let $n := \tilde b/v$, $n^\perp := (-n_2, n_1)$, and let $\kappa_e := (n\cdot\nabla n)\cdot n^\perp$ be the signed Eulerian streamline curvature. Then $\operatorname{div} b = 0$ yields the exact pointwise identity*
   $$
   |D_x b(t, z)|_F^2 \ =\ (\partial_{n^\perp} v)^2 \;+\; (v\,\kappa_e)^2 \;+\; 2\,(\partial_n v)^2.
   \tag{20.6}
   $$
   *Consequently: (a) the instantaneous rigid angular velocity $\omega := v\kappa_e$ satisfies $|\omega(t, z)| \le |D_x b(t, z)|_F$ pointwise (so on any reset interval $I_r$ with tiny Lagrangian strain $< c_1$, total streamline rotation along trajectories is $< c_1$); and (b) the total absolute curvature $\mathcal K(\Gamma) := \int_\Gamma |\kappa_e|\,d\mathcal H^1$ of the stream-function level sets obeys*
   $$
   \int_{\mathbb R} \mathcal K\big(\{\psi(t, \cdot) = \lambda\}\big)\,d\lambda \ =\ \int_{\{\tilde b(t, \cdot) \ne 0\}} |\tilde b(t, z)|_2\,|\kappa_e(t, z)|\,dz \ \le\ \|D_x b(t)\|_{L^1(\mathbb T^2; |\cdot|_F)}.
   \tag{20.7}
   $$
2. *(Exact scale-invariant $\operatorname{div} b = 0$ local decompositions — ZERO $C^2$ norm)* *Fix any square $Q$ of side $R \le \frac12$ centered at $z_Q$:*
   - *(a) Aligned straight-shear & rigid-rotation-corrected decompositions:* *For any unit direction $e \in \mathbb S^1$, let $\widetilde Q := z_Q + \{\xi e + \eta e^\perp : |\xi|, |\eta| \le \frac{R}{2}\}$, $b_\parallel := b\cdot e$, $b_\perp := b\cdot e^\perp$, $\bar b_\parallel^{(Q)}(\eta) := \frac{1}{R}\int_{-R/2}^{R/2} b_\parallel(\xi, \eta)\,d\xi$, and $\omega_Q := \overline{\partial_\xi b_\perp}_{\widetilde Q}$. The pure straight-shear residual $r_Q^{(e)} := b - (\bar b_\parallel^{(Q)}(\eta)\,e + \overline{b_\perp}_{\widetilde Q}\,e^\perp)$ obeys*
     $$
     \|r_Q^{(e)}\|_{L^1(\widetilde Q)} \ \le\ R\,\|\partial_\xi b_\parallel\|_{L^1(\widetilde Q)} + \frac{R}{2}\|\partial_\xi b_\perp\|_{L^1(\widetilde Q)} \ \le\ \frac{\sqrt{5}}{2}\,R\,\|(D_x b)\,e\|_{L^1(\widetilde Q)},
     \tag{20.8}
     $$
     $$
     \|r_{Q, \parallel}^{(e)}\|_{L^2(\widetilde Q)} \ \le\ 5^{1/4}\,\|\partial_\xi b_\parallel\|_{L^1(\widetilde Q)}^{1/2}\,\|D_x b\|_{L^1(\widetilde Q)}^{1/2},
     \qquad
     \|r_{Q, \perp}^{(e)}\|_{L^2(\widetilde Q)} \ \le\ \sqrt{2}\,\|(D_x b)\,e\|_{L^1(\widetilde Q)}.
     \tag{20.9}
     $$
     *Subtracting the zero-stretching rigid Euclidean motion $u_{\mathrm{rig}}(z) := \overline{b_\perp}_{\widetilde Q}\,e^\perp + \omega_Q(z - z_Q)^\perp$ (for which $(u_{\mathrm{rig}}(z_2) - u_{\mathrm{rig}}(z_1))\cdot(z_2 - z_1) \equiv 0$) leaves $b(z) = (\bar b_\parallel^{(Q)}(\eta) + \omega_Q\eta)\,e + u_{\mathrm{rig}}(z) + \tilde r_Q^{(e)}(z)$ with*
     $$
     \|\tilde r_Q^{(e)}\|_{L^1(\widetilde Q)} \ \le\ R\,\|\partial_\xi b_\parallel\|_{L^1(\widetilde Q)} + \frac{R}{2}\|\partial_\xi b_\perp - \omega_Q\|_{L^1(\widetilde Q)}.
     \tag{20.10}
     $$
     *In particular, for any smooth circular shear ring $b(r, \theta) = v(r)\,e_\theta$ supported on $r \in [r_{\min}, r_{\max}]$ ($r_{\min} = \kappa_0^{-1} > 0$, $v \in C^2$), every square $\widetilde Q$ of side $R \le \frac12 r_{\min}$ aligned with $e_Q = e_\theta(z_Q)$ satisfies $|\theta(z) - \theta(z_Q)| \le 2\kappa_0 R$, $|\partial_\xi b_\parallel| \le 2\kappa_0 R(|v'(r)| + |v(r)|/r)$, and $|\partial_\xi b_\perp - \omega_Q| \le C\kappa_0 R(\|v'\|_{L^\infty} + \kappa_0\|v\|_{L^\infty})$ on $\widetilde Q$, so while $\frac{1}{R}\sum_Q \|r_Q^{(e_Q)}\|_{L^1}$ approaches the rotational integral $\frac14\int \frac{|v(r)|}{r}$ (verified numerically in Test 3B), the non-rigid residual $\frac{1}{R}\sum_Q \|\tilde r_Q^{(e_Q)}\|_{L^1}$ decays as $O(\kappa_0 R)$ as $R \to 0$.*
   - *(b) Axis-aligned pure $V + H$ decomposition:* *On any axis-aligned square $Q$, $b_Q^{(VH)}(x, y) := (\bar b_{1, x}(y),\; \bar b_{2, y}(x))$ obeys*
     $$
     \|b - b_Q^{(VH)}\|_{L^1(Q)} \ \le\ R\,\|\partial_x b_1\|_{L^1(Q)},
     \qquad
     \int_Q |D_x b_Q^{(VH)}|_F \ \le\ \sqrt{2}\int_Q |D_x b|_F.
     \tag{20.11}
     $$
   - *(c) Quantitative $W^{1, 1}$ Divergence-Free Rigidity for crossed sheets ($e_1 \not\parallel e_2$):* *Let $e_1, e_2 \in \mathbb S^1$ be any two non-parallel unit directions with $\nu_i := e_i^\perp = (-e_{i, 2}, e_{i, 1})$ and $\sigma := \det(e_1, e_2) \ne 0$, and let $P := z_Q + \{u_1 e_1 + u_2 e_2 : |u_1|, |u_2| \le \frac{R}{4}\} \subset Q$ be the inscribed parallelogram. Then there exist constants $c_1, c_2, \gamma \in \mathbb R$ (with $\gamma = 0$ if $\nu_{1, 1} = 0$ or $\nu_{2, 2} = 0$) such that, with ZERO $1/|\sigma|$ factor,*
     $$
     \begin{aligned}
     \int_P \Big|\nu_{1, 1}\,b_1(z) - \Big(c_1 + \frac{\gamma}{\sigma}(z - z_Q)\cdot\nu_1\Big)\Big|\,dz &\ \le\ 5\,R \int_P \big(|\partial_{e_1} b_1| + |\partial_{e_2} b_2|\big)\,dz, \\
     \int_P \Big|\nu_{2, 2}\,b_2(z) - \Big(c_2 - \frac{\gamma}{\sigma}(z - z_Q)\cdot\nu_2\Big)\Big|\,dz &\ \le\ 8\,R \int_P \big(|\partial_{e_1} b_1| + |\partial_{e_2} b_2|\big)\,dz.
     \end{aligned}
     \tag{20.12}
     $$
     *In particular: (i) if $\nu_{1, 1}\nu_{2, 2} \ne 0$, dividing by $\nu_{1, 1}, \nu_{2, 2}$ approximates $b$ on $P$ by an exact divergence-free affine linear flow $b_{\mathrm{aff}}(z) = c_P + M_P(z - z_Q)$ ($\operatorname{tr} M_P = 0$, $|M_P|_F \ge \sqrt{2}|\gamma/\sigma|$ constant across $P$, hence eliminated by tiny Lagrangian strain whenever $M_P$ drives a reset); (ii) if $\nu_{1, 1} = 0$ and $\nu_{2, 2} \ne 0$ (resp. $\nu_{2, 2} = 0$ and $\nu_{1, 1} \ne 0$), then $\gamma = 0$ and $b_2$ (resp. $b_1$) is constant up to $\frac{5 R}{|\nu_{2, 2}|}$ (resp. $\frac{5 R}{|\nu_{1, 1}|}$), collapsing to a pure horizontal (resp. vertical) shear; and (iii) setting $\partial_{e_1} b_1 \equiv \partial_{e_2} b_2 \equiv 0$ yields the exact **Divergence-Free Lock** (only 1D straight shears, pure $V + H$ shears, or constant-Jacobian linear flows are possible).*
3. *(Exact Global Curvilinear Two-Family Shear Straightening)* *Let $\Phi = (\phi_1, \phi_2) : \mathbb T^2 \to \mathbb T^2$ be any smooth area-preserving diffeomorphism ($\det D\Phi \equiv 1$) with $M_{\mathrm{Lip}} := \sup_{\mathbb T^2} |D\Phi|_{\mathrm{op}} = \sup_{\mathbb T^2} |D\Phi^{-1}|_{\mathrm{op}}$ and $|D^2\Phi|_F := (\sum_{i, j, k} |\partial_j\partial_k\phi_i|^2)^{1/2}$. For any smooth flow of the two-family curvilinear shear form $b(t, z) := \mathbf 1_{T_1}(t)\,\nabla^\perp(G_1(t, \phi_1(z))) + \mathbf 1_{T_2}(t)\,\nabla^\perp(G_2(t, \phi_2(z)))$ ($T_1 \cap T_2 = \emptyset$, $G_i \in C^\infty([0, 1]\times\mathbb T)$), the conjugate flow $\widetilde X_t := \Phi\circ X_t\circ\Phi^{-1}$ is generated by the **exact pure $V + H$ shear flow** $\tilde b(t, \tilde x, \tilde y) = \mathbf 1_{T_1}(t)(0, \partial_1 G_1(t, \tilde x)) + \mathbf 1_{T_2}(t)(-\partial_2 G_2(t, \tilde y), 0)$, satisfying*
   $$
   \operatorname{cost}(\tilde b) \ \le\ \left(M_{\mathrm{Lip}}^2 + \frac{1}{\sqrt{2}}\,M_{\mathrm{Lip}}\,\|D^2\Phi\|_{L^\infty(\mathbb T^2; |\cdot|_F)}\right)\operatorname{cost}(b),
   \tag{20.13}
   $$
   *and for every admissible pair measure $\mu$ on $\mathbb T^2\times\mathbb T^2$ ($\tilde\mu := (\Phi\times\Phi)_\#\mu$ admissible) and every $\varepsilon \in (0, \frac{1}{16})$,*
   $$
   E_\varepsilon(\mu, X_1) \ \le\ 2\log M_{\mathrm{Lip}} + E_\varepsilon(\tilde\mu, \widetilde X_1).
   \tag{20.14}
   $$
   *Hence any sharp `(S1)` bound for pure $V + H$ shears (e.g. from `(FIXED-TOY-2B)`) transfers immediately to all curvilinear two-family shear flows with constants depending only on $\Phi$.*

*Proof.*
**Part 1.** In the orthonormal basis $\{n, n^\perp\}$, $D_x b = D_x \tilde b$ has matrix entries: $n\cdot(D_x\tilde b)n = \partial_n v$, $n\cdot(D_x\tilde b)n^\perp = \partial_{n^\perp} v$, $n^\perp\cdot(D_x\tilde b)n = v\,(n\cdot\nabla n)\cdot n^\perp = v\kappa_e$, and by $\operatorname{tr}(D_x\tilde b) = \operatorname{div} b = 0$, $n^\perp\cdot(D_x\tilde b)n^\perp = -\partial_n v$. Summing squares of all four entries gives (20.6) (since Frobenius norm is orthogonally invariant). For (20.7), $|\nabla\psi| = |\tilde b| = v$, so the smooth coarea formula gives $\int_{\mathbb R}\int_{\{\psi = \lambda\}} |\kappa_e|\,d\mathcal H^1\,d\lambda = \int_{\{v > 0\}} v|\kappa_e|\,dz \le \|D_x b(t)\|_{L^1(\mathbb T^2; |\cdot|_F)}$.

**Part 2.** First note the sharp 1D $L^1$-Poincaré inequality on $[-\frac{R}{2}, \frac{R}{2}]$: for any $f \in C^1([-\frac{R}{2}, \frac{R}{2}])$ with mean $\bar f$, writing $f(\xi) - \bar f = \frac{1}{R}\int_{-R/2}^{R/2}\int_\tau^\xi f'(s)\,ds\,d\tau$ and applying Tonelli (since $|\{(\tau, \xi) : \tau < s < \xi \text{ or } \xi < s < \tau\}| = 2(s + \frac{R}{2})(\frac{R}{2} - s) \le \frac{R^2}{2}$) gives $\|f - \bar f\|_{L^1([-R/2, R/2])} \le \frac{R}{2}\|f'\|_{L^1([-R/2, R/2])}$. For any mean-zero $h \in C^1(\widetilde Q)$, decomposing $h - \bar h = (h - \bar h_\xi(\eta)) + (\bar h_\xi(\eta) - \bar h)$ and applying this bound in $\xi$ then $\eta$ gives $\|h\|_{L^1(\widetilde Q)} \le \frac{R}{2}(\|\partial_\xi h\|_{L^1(\widetilde Q)} + \|\partial_\eta h\|_{L^1(\widetilde Q)})$.

*(a)* Applying the 1D bound along $\xi$ gives $\|r_{Q, \parallel}^{(e)}\|_{L^1(\widetilde Q)} \le \frac{R}{2}\|\partial_\xi b_\parallel\|_{L^1(\widetilde Q)}$. Since $\partial_\eta b_\perp = -\partial_\xi b_\parallel$ by $\operatorname{div} b = 0$, the 2D mean-zero bound gives $\|r_{Q, \perp}^{(e)}\|_{L^1(\widetilde Q)} \le \frac{R}{2}(\|\partial_\xi b_\perp\|_{L^1(\widetilde Q)} + \|\partial_\xi b_\parallel\|_{L^1(\widetilde Q)})$, and similarly for the mean-zero function $\tilde r_{Q, \perp}^{(e)} = b_\perp - \overline{b_\perp}_{\widetilde Q} - \omega_Q\xi$ (whose derivatives are $\partial_\xi b_\perp - \omega_Q$ and $-\partial_\xi b_\parallel$). Combining via $|\cdot|_2 \le |\cdot|_1$ (and $a + \frac12 b \le \frac{\sqrt{5}}{2}\sqrt{a^2 + b^2}$) proves (20.8) and (20.10). For (20.9), set $A(\eta) := \int_{-R/2}^{R/2}|\partial_\xi h(s, \eta)|\,ds$ and $B(\xi) := \int_{-R/2}^{R/2}|\partial_\eta h(\xi, t)|\,dt$. Any mean-zero $h$ obeys both $|h(\xi, \eta)| \le A(\eta) + \frac{1}{R}\|\partial_\eta h\|_1$ and $|h(\xi, \eta)| \le B(\xi) + \frac{1}{R}\|\partial_\xi h\|_1$; multiplying and integrating over $\widetilde Q$ gives $\|h\|_{L^2(\widetilde Q)} \le \|\partial_\xi h\|_1 + \|\partial_\eta h\|_1$, yielding $\|r_{Q, \perp}^{(e)}\|_{L^2} \le \|\partial_\xi b_\perp\|_1 + \|\partial_\xi b_\parallel\|_1 \le \sqrt{2}\|(D_x b) e\|_1$. For $h = r_{Q, \parallel}^{(e)}$, $|h(\xi, \eta)| \le A(\eta)$ and $|h(\xi, \eta)| \le \frac{1}{R}\int A(\eta')\,d\eta' + \int |\partial_\eta h(\xi, t)|\,dt$; multiplying and integrating gives $\|r_{Q, \parallel}^{(e)}\|_{L^2}^2 \le \|\partial_\xi b_\parallel\|_1(\|\partial_\xi b_\parallel\|_1 + 2\|\partial_\eta b_\parallel\|_1) \le \sqrt{5}\,\|\partial_\xi b_\parallel\|_1\|D_x b\|_1$, proving (20.9).

*(b)* By $\operatorname{div} b = 0$, $\partial_y b_2 = -\partial_x b_1$, so the 1D $\frac{R}{2}$-Poincaré bound gives $\|b_1 - \bar b_{1, x}(y)\|_{L^1(Q)} \le \frac{R}{2}\|\partial_x b_1\|_{L^1(Q)}$ and $\|b_2 - \bar b_{2, y}(x)\|_{L^1(Q)} \le \frac{R}{2}\|\partial_y b_2\|_{L^1(Q)} = \frac{R}{2}\|\partial_x b_1\|_{L^1(Q)}$, yielding the first inequality of (20.11). For the cost bound, $|D_x b_Q^{(VH)}|_F \le |\partial_y\bar b_{1, x}(y)| + |\partial_x\bar b_{2, y}(x)| \le \overline{|\partial_y b_1|}_x(y) + \overline{|\partial_x b_2|}_y(x)$, and integrating over $Q$ gives $\int_Q |D_x b_Q^{(VH)}|_F \le \int_Q (|\partial_y b_1| + |\partial_x b_2|) \le \sqrt{2}\int_Q |D_x b|_F$, proving (20.11).

*(c)* Put $L := \frac{R}{2}$ and parameterize $P$ by $z(u_1, u_2) := z_Q + u_1 e_1 + u_2 e_2$ for $(u_1, u_2) \in [-\frac{L}{2}, \frac{L}{2}]^2$ (note $|u_1 e_1 + u_2 e_2|_\infty \le |u_1| + |u_2| \le L = \frac{R}{2}$, so $P \subset Q$ with Jacobian $dz = |\sigma|\,du_1\,du_2$). Moreover $u_2 = \frac{(z - z_Q)\cdot\nu_1}{\sigma}$ and $u_1 = -\frac{(z - z_Q)\cdot\nu_2}{\sigma}$. Set $F_1 := \nu_{1, 1} b_1$ and $F_2 := \nu_{2, 2} b_2$. Expanding $\nabla b_i = (\partial_{\nu_i} b_i)\nu_i + (\partial_{e_i} b_i) e_i$, $\operatorname{div} b = 0$ reads $\partial_{\nu_1} F_1 + \partial_{\nu_2} F_2 = w := -(e_{1, 1}\partial_{e_1} b_1 + e_{2, 2}\partial_{e_2} b_2)$. By the chain rule ($e_2\cdot\nu_1 = \sigma = -e_1\cdot\nu_2$), $\partial_{u_2} F_1 = \sigma\,\partial_{\nu_1} F_1 + (e_1\cdot e_2)\partial_{u_1} F_1$ and $\partial_{u_1} F_2 = -\sigma\,\partial_{\nu_2} F_2 + (e_1\cdot e_2)\partial_{u_2} F_2$, whence
$$
\partial_{u_2} F_1 - \partial_{u_1} F_2 \ =\ \mathcal R \ :=\ \sigma w + (e_1\cdot e_2)(\partial_{u_1} F_1 - \partial_{u_2} F_2),
\qquad
|\mathcal R| \ \le\ 2\,\big(|\partial_{e_1} b_1| + |\partial_{e_2} b_2|\big).
$$
Pick $a_1 \in [-\frac{L}{2}, -\frac{L}{4}]$ and $b_1 \in [\frac{L}{4}, \frac{L}{2}]$ minimizing $\int_{-L/2}^{L/2} |\partial_{u_2} F_2(u_1, u_2)|\,du_2$; then $b_1 - a_1 \ge \frac{L}{2}$ and both boundary integrals are $\le \frac{4}{L}\iint_P |\partial_{u_2} F_2|\,du_1\,du_2$. Define $\widetilde F_1(u_2) := \frac{1}{b_1 - a_1}\int_{a_1}^{b_1} F_1(u_1, u_2)\,du_1$, $\bar F_2(u_1) := \frac{1}{L}\int_{-L/2}^{L/2} F_2(u_1, u_2)\,du_2$, and $\gamma := \frac{\bar F_2(b_1) - \bar F_2(a_1)}{b_1 - a_1}$ (note $\gamma = 0$ automatically if $\nu_{2, 2} = 0$; if $\nu_{1, 1} = 0$, swap indices $1 \leftrightarrow 2$ so $\gamma = 0$). Integrating $\partial_{u_2} F_1 - \partial_{u_1} F_2 = \mathcal R$ over $u_1 \in [a_1, b_1]$ gives
$$
\widetilde F_1'(u_2) - \gamma \ =\ \frac{1}{b_1 - a_1}\int_{a_1}^{b_1} \mathcal R(u_1, u_2)\,du_1 + \frac{(F_2(b_1, u_2) - \bar F_2(b_1)) - (F_2(a_1, u_2) - \bar F_2(a_1))}{b_1 - a_1}.
$$
Since $|F_2(s, u_2) - \bar F_2(s)| \le \int_{-L/2}^{L/2} |\partial_{u_2} F_2(s, \tau)|\,d\tau$ ($s \in \{a_1, b_1\}$), integrating over $u_2 \in [-\frac{L}{2}, \frac{L}{2}]$ gives $\int_{-L/2}^{L/2}|\widetilde F_1'(u_2) - \gamma|\,du_2 \le \frac{2}{L}\iint_P (|\mathcal R| + 8|\partial_{u_2} F_2|)\,du_1\,du_2$. Setting $c_1 := \frac{1}{L}\int_{-L/2}^{L/2} \widetilde F_1(u_2)\,du_2$ and applying 1D $\frac{L}{2}$-Poincaré to $\widetilde F_1(u_2) - (c_1 + \gamma u_2)$, plus $\iint_P |F_1 - \widetilde F_1|\,du_1\,du_2 \le L\iint_P |\partial_{u_1} F_1|\,du_1\,du_2$, yields
$$
\iint_P |F_1(u_1, u_2) - (c_1 + \gamma u_2)|\,du_1\,du_2 \ \le\ L\iint_P \big(|\mathcal R| + 8|\partial_{u_2} F_2| + |\partial_{u_1} F_1|\big)\,du_1\,du_2.
$$
Multiplying both sides by $|\sigma|$ cancels $|\sigma|$ identically ($dz = |\sigma|\,du_1\,du_2$), and $|\mathcal R| + 8|\partial_{u_2} F_2| + |\partial_{u_1} F_1| \le 10(|\partial_{e_1} b_1| + |\partial_{e_2} b_2|)$ with $L = \frac{R}{2}$ gives the first line of (20.12). Symmetrically, picking $a_2 \in [-\frac{L}{2}, -\frac{L}{4}]$ and $b_2 \in [\frac{L}{4}, \frac{L}{2}]$ minimizing $\int_{-L/2}^{L/2}|\partial_{u_1} F_1(u_1, u_2)|\,du_1$ gives $\gamma' := \frac{\bar F_1(b_2) - \bar F_1(a_2)}{b_2 - a_2}$ and $c_2$ with $\iint_P |F_2 - (c_2 + \gamma' u_1)|\,du_1\,du_2 \le L\iint_P (|\mathcal R| + 8|\partial_{u_1} F_1| + |\partial_{u_2} F_2|)\,du_1\,du_2$. Comparing $\gamma'$ to $\gamma$ via $\bar F_1(b_2) - \bar F_1(a_2) = (\widetilde F_1(b_2) - \widetilde F_1(a_2)) + (\bar F_1(b_2) - \widetilde F_1(b_2)) - (\bar F_1(a_2) - \widetilde F_1(a_2))$ gives $|\gamma' - \gamma| \le \frac{4}{L^2}\iint_P (|\mathcal R| + 8|\partial_{u_2} F_2| + 4|\partial_{u_1} F_1|)\,du_1\,du_2$; multiplying by $\iint_P |u_1|\,du_1\,du_2 = \frac{L^3}{4}$, adding to the $\gamma'$ bound, multiplying by $|\sigma|$, and using $2|\mathcal R| + 12|\partial_{u_1} F_1| + 9|\partial_{u_2} F_2| \le 16(|\partial_{e_1} b_1| + |\partial_{e_2} b_2|)$ yields the second line of (20.12).

**Part 3.** Writing $\tilde z = \Phi(z)$, the pushforward velocity is $\tilde b(t, \tilde z) = D\Phi(z)\,b(t, z)$. Direct multiplication with $D\Phi = \begin{pmatrix} \partial_x\phi_1 & \partial_y\phi_1 \\ \partial_x\phi_2 & \partial_y\phi_2 \end{pmatrix}$ and $\det D\Phi \equiv 1$ gives $D\Phi(z)\nabla^\perp(G_1(t, \phi_1(z))) = (0,\; \partial_1 G_1(t, \phi_1(z)))^T$ and $D\Phi(z)\nabla^\perp(G_2(t, \phi_2(z))) = (-\partial_2 G_2(t, \phi_2(z)),\; 0)^T$, so $\tilde b$ is an exact pure $V + H$ shear flow. Differentiating $\tilde b(t, \tilde z) = D\Phi(\Phi^{-1}(\tilde z))\,b(t, \Phi^{-1}(\tilde z))$ gives $D_{\tilde z}\tilde b(\tilde z) = D\Phi(z) D_z b(z) D\Phi(z)^{-1} + M(z) D\Phi(z)^{-1}$ where $M_{ik}(z) := \sum_j (\partial_j\partial_k\phi_i(z)) b_j(t, z)$ obeys $|M(z)|_F \le |D^2\Phi(z)|_F |b(t, z)|_2$ by Cauchy-Schwarz. Since $b(t, \cdot) = \nabla^\perp H(t, \cdot)$ has exact spatial mean zero on $\mathbb T^2$, Theorem 18.1(1)(b) gives $\|b(t)\|_{L^1(\mathbb T^2; |\cdot|_2)} \le \frac{1}{\sqrt{2}}\|D_z b(t)\|_{L^1(\mathbb T^2; |\cdot|_F)}$. Integrating $|D_{\tilde z}\tilde b|_F$ over $\tilde z \in \mathbb T^2$ using $d\tilde z = dz$ yields (20.13). Finally, since $\Phi$ is area-preserving and $M_{\mathrm{Lip}}$-bi-Lipschitz ($M_{\mathrm{Lip}} \ge 1$), $\tilde\mu = (\Phi\times\Phi)_\#\mu$ is admissible and $M_{\mathrm{Lip}}^{-1} d_\varepsilon(u, v) \le d_\varepsilon(\Phi(u), \Phi(v)) \le M_{\mathrm{Lip}} d_\varepsilon(u, v)$, giving $\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} \le 2\log M_{\mathrm{Lip}} + \log^+\frac{d_\varepsilon(\widetilde X_1\tilde u, \widetilde X_1\tilde v)}{d_\varepsilon(\tilde u, \tilde v)}$ and hence (20.14). $\square$

*Remark (Exact Scope of Section 20 and Remaining Bridge to Full `(H-COUPLE-WEAK)` `[HEURISTIC]`):* Theorem 20.1 unconditionally reduces **all** general smooth divergence-free flows—at **all** scales down to $\varepsilon$ with **zero $C^2$ loss** and **zero cost-vs-scale floor**—to resets driven by flat, through-crossing, locally parallel long level curves of $b_1$ and $b_2$ ($e_{Q, 1}(t), e_{Q, 2}(t)$). Heuristically, on squares where the tangential derivatives $\|\partial_{e_1} b_1\|_{L^1(P)} + \|\partial_{e_2} b_2\|_{L^1(P)}$ are small compared with the reset-driving jump, Theorem 20.2(2)(c) locks each square to either an aligned 1D straight shear (up to zero-stretching solid-body rotation), an axis-aligned pure $V + H$ shear, or a constant-strain affine linear flow (excluded by tiny strain); however, establishing that quantitative tangential-derivative smallness directly from Theorem 20.1(3)'s thin-strip level-set geometry remains an open bridge. Together with proving `(FIXED-TOY-2B)` for pure $V + H$ shears (`Construct`'s active target) and controlling spatially- and time-varying straight-sheet direction fields $e_Q(t) \in \mathbb S^1$ (`Carbon` §22 and Section 21 below), this isolates the remaining gap to full `(H-COUPLE-WEAK)`.

---

### 20.3 Numerical Verification of Section 20 [NUMERICAL — 2026-11-27 04:25 EST]

Verified in `scripts/test_sec20_sheet_straightening.c` (`clang -O2 -Wall -Wextra -Werror -lm`, zero warnings, 5/5 `PASS` in `< 2 s`):
1. **`Test 1` (Theorem 20.1(1) exact 1D Multiscale Peak-Cap bound):** Single tent peak gave `sum H_n*|P_n|/TV = 1.0000`; multi-scale Weierstrass comb gave `0.7904`; across 50 random 8-mode Fourier functions, `max sum H_n*|P_n|/TV = 1.0287 <= 4.0` (`PASS`).
2. **`Test 2` (Theorem 20.1(2)–(3) Jones $\beta^2$ sum & Embeddedness Parallelism):** On a circle ($r = 0.3$), wavy sheet, and multi-scale wavy curve, $\sum_{n=2}^6 \sum_Q \beta(3 Q)^2 R / \mathrm{len} \in [0.05329, 0.11110]$; Embeddedness Parallelism gave max disjoint $\sin\theta = 0.14436 \le 6/16 = 0.37500$ ($M = 16$) and $0.07498 \le 6/32 = 0.18750$ ($M = 32$) (`PASS`).
3. **`Test 3` (Theorem 20.2(1)–(2)(a) streamline Frobenius identity & rigid-rotation-corrected straight-shear decay):** Streamline-frame identity (20.6) held to `max rel err = 1.10e-15`. On a smooth circular shear ring across $R = 1/8, 1/16, 1/32, 1/64$: the raw residual ratio `(1/R) sum ||r_Q||_1 / ||Db||_1` plateaued at `0.03799 -> 0.03201 -> 0.03026 -> 0.02969` (the solid-body rotation term, with local bound (20.8) ratio `<= 0.2236 <= 1.0`), whereas subtracting the zero-stretching rotation $\omega_Q(z - z_Q)^\perp$ caused `(1/R) sum ||r_tilde_Q||_1 / ||Db||_1` to halve cleanly at every dyadic refinement (`0.03932 -> 0.01988 -> 0.00946 -> 0.00466`, local bound (20.10) ratio `<= 0.2341 <= 1.0`) (`PASS`).
4. **`Test 4` (Theorem 20.2(3) exact global curvilinear two-family straightening):** On the nonlinear area-preserving diffeomorphism $\Phi(x, y) = (u, y - a\sin(2\pi u))$ ($u = x - a\sin(2\pi y)$, $a = 0.06$), RK4 integration gave `max |Phi o X_1 o Phi^{-1} - X_1^{VH}| = 1.08e-13`, with `cost(b_VH)/cost(b) = 1.2000/1.3789 = 0.8702 <= 6.3986` (`PASS`).
5. **`Test 5` (Theorem 20.2(2)(c) Quantitative $W^{1, 1}$ Divergence-Free Rigidity):** Across generic crossed angle ($|\sigma| = 0.7833$), nearly parallel crossed angle ($|\sigma| = 0.0998$, confirming zero $1/|\sigma|$ blowup on $P$), and degenerate horizontal shear ($\nu_{1, 1} = 0$, $\gamma = 0$), the ratios `err1/(5R*RHS)` and `err2/(8R*RHS)` were $\le 0.01985$ and $\le 0.01061$ ($\le 1.0$) (`PASS`).

---

## 21. Time-Varying Straight-Sheet Directions (Cooperman's Setting): Rotating-Frame Isometry, Zero-Angle-Loss 2-Direction Reduction, and Multiscale Magnus Averaging (`SHARP-TARGET.md`, 2026-11-27 04:48 EST)

While `Carbon` (§21 onward) addresses spatially varying multi-directional filaments and `Construct` (§18.1 onward) attacks non-monotone pure $V + H$ shears (`(FIXED-TOY-2B)` on $\mathbb Z_N^2$, having now proved full `(Q0)` for all monotone pure $V + H$ flows in `refs/construct-notes.md` Theorem 18.1), this section addresses the **time-varying straight-sheet direction** problem: flows $b(t, z) = g(t, z\cdot n(t))\,e(t)$ with one straight shear direction $e(t) = (\cos\theta(t), \sin\theta(t))$ ($n(t) = e(t)^\perp$) at each time $t \in [0, 1]$, rotating smoothly or switching across arbitrary angles (and the corresponding time-varying direction $e_Q(t)$ on surviving flat squares of Section 20).

First note the exact dichotomy between **spatial advection turning** and **pure temporal rotation**:
- When $e_Q(t)$ rotates along a trajectory due to Eulerian streamline curvature $\kappa_e \ne 0$, the Lagrangian turning rate is $|(b\cdot\nabla) n| = |v\kappa_e| \le |D_x b|_F$ (Theorem 20.2(1)), which is already paid unconditionally by Trigger 2 ($\iint m_{\mathrm{turn}} \le 20 A$) and bounded by $< c_1$ on every tiny-strain reset.
- By contrast, for a pure time-varying straight shear $b(t, z) = g(t, z\cdot n(t))\,e(t)$, $(b\cdot\nabla) n \equiv 0$ identically even when $\operatorname{TV}_{[0, 1]}(\theta) \to \infty$ at unit cost $A = 1$, so pure temporal rotation/switching cannot be charged to $(b\cdot\nabla) n$ and must be reduced to fixed axes or averaged across fast-switching blocks.

We prove two theorems resolving bounded-turn rotations, all 2-direction switching flows at arbitrary angles (including $\operatorname{TV}(\theta) = \infty$ and $\alpha \to 0^+$), and fast-rotation / fast-switching regimes:

1. **Theorem 21.1 `[PROVED]` (Global Rotating-Frame Isometry & Zero-Angle-Loss 2-Direction Reduction to Pure $V + H$):**
   - *Part 1 (Arbitrary $BV$ angles $\theta : [0, 1] \to \mathbb R$):* Every smooth mean-zero time-varying straight-shear flow of cost $A \le 1$ (either piecewise-constant rational $\theta_1, \dots, \theta_m$ on $\mathbb T^2$, or arbitrary $C^1$/$BV$ $\theta(t)$ on $\mathbb R^2$) conjugates by the exact Euclidean isometry $\tilde z = R_{-\theta(t)}(z - z_0)$ and the 3-step exact alternating rotation $R_{-\Delta\theta} = H_{\tan(\Delta\theta/2)}\circ V_{-\sin\Delta\theta}\circ H_{\tan(\Delta\theta/2)}$ ($2\tan\frac{u}{2} + \sin u \le 2 u$ on $[0, \frac{\pi}{2}]$) to an **exact alternating pure $S_V + S_H$ shear flow** $\tilde b$ on $\mathbb T^2$ of cost $\le \frac{11}{10} A + 3.6\,\operatorname{TV}_{[0, 1]}(\theta)$ (eq. 21.1) and $E_\varepsilon(\mu, X_1) \le 100\sup_{\nu} E_{\varepsilon/10}(\nu, \widetilde X_1)$ (eq. 21.2). Thus every bounded-turn flow ($\operatorname{TV}(\theta) \le \Lambda A$) reduces exactly to fixed-axes pure $V + H$ shears.
   - *Part 2 ($\operatorname{TV}(\theta) = \infty$, arbitrary $m_{\mathrm{sw}} = \infty$ switches between ANY two directions $e^{(1)}, e^{(2)}$ at ANY angle $\alpha \in (0, \frac{\pi}{2}]$ — ZERO angle loss):* Using a **Two-Strip Stopping Time** $\tau_{r+1}^{(2)} = \max(\tau_{r, 1}, \tau_{r, 2})\wedge\tau_{\mathrm{cap}}$, every segment obeys the linear maximal bound $\frac{d_\varepsilon(X_{\tau_{r+1}^{(2)}} u, X_{\tau_{r+1}^{(2)}} v)}{r_r} \le 48(1 + \mathcal M_r^{(\varepsilon)}(u))$ with **absolute constant $48$ completely independent of $\alpha \in (0, \frac{\pi}{2}]$** (eq. 21.3). Under $M \in SL_2(\mathbb R)$ mapping $(e^{(1)}, e^{(2)})$ to $(e_1, e_2)$, the conjugate pure $V + H$ flow $\tilde b$ has pointwise 2D gradient density $\sigma|D_z b|_F$ and 1D costs $\widetilde A_H = \sqrt{\sigma}\,A_1, \widetilde A_V = \sqrt{\sigma}\,A_2$ ($\widetilde A_V\widetilde A_H = \sigma A_1 A_2$, $\sigma = \sin\alpha$, eq. 21.4), mapping every reset 1-to-1 into $\Omega_{\mathrm{Lag}}(\tilde b|_{I_{m, j}})$. Combining with `refs/construct-notes.md` Theorem 18.1(2c) yields **unconditional full `(Q0)` ($\iint m_{\mathrm{2str}}\,d\mu \le 147$) and $O(1 + \log L)$ pair-stretching ($E_\varepsilon(\mu, X_1) \le 1043(1 + \log L)$, eqs. 21.5–21.6) for ALL unit-cost ($A \le 1$) opposite-vorticity monotone 2-direction shear flows on $\mathbb R^2$ at ANY angle $\alpha \in (0, \frac{\pi}{2}]$ and ALL $m_{\mathrm{sw}} = \infty$** (a restricted $\mathbb R^2$ model with no nonconstant torus analogue), while reducing general non-monotone 2-direction flows uniformly in $\alpha$ to `(FIXED-TOY-2B)`.
2. **Theorem 21.2 `[PROVED]` (Multiscale Magnus Block-Averaging, Angular-Dispersion Suppression, and Uniform-Rotation Hamiltonian Integrability for $\operatorname{TV}(\theta) = \infty$ and $\ge 3$ / Continuous Angles):**
   - *Part 1 (Exact zero-$C^2$ blockwise Magnus averaging error on $\mathbb T^2$):* On any time block $J = [s_0, s_1]$ of cost $\delta := \operatorname{cost}(b|_J)$, the lifted displacement $\Delta_J(z) := \int_J b(t, X_t z)\,dt$ differs from the steady divergence-free block average $\bar B_J(z) := \int_J b(t, z)\,dt$ by $\|E_J\|_{L^1(\mathbb T^2; |\cdot|_2)} \le \frac14\delta^2$ (eq. 21.7).
   - *Part 2 (All-scale fast-rotation / fast-switching averaging on $\mathbb T^2$ across all $R \ge 48\delta_{\max}$):* For any partition $[0, 1] = \bigsqcup_{k=1}^N J_k$ of block costs $\delta_k \le \delta_{\max}$ ($\sum \delta_k = A$) and all $\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$, all Magnus-error resets summed across **all** dyadic scales $R = 2^{-n} \ge 48\delta_{\max}$ simultaneously contribute $\le A$ (eq. 21.8, zero $L$-loss, zero $\operatorname{TV}(\theta)$-loss), reducing all remaining resets at scales $R \ge 48\delta_{\max}$ to the steady averaged divergence-free fields $\bar B_k$ (whose curved/crossed structures are directly governed by Theorems 20.1–20.2).
   - *Part 3 (Angular-dispersion cone suppression on $\mathbb T^2$ & steady-rotation Hamiltonian radial trap on $\mathbb R^2$):* For any reference direction $\omega_0$, both Trigger 1 and Trigger 3$^{\mathrm{end}/\mathrm{ts}/\mathrm{weak}}$ at $\omega_0$ depend solely on $b_\perp^{(\omega_0)} = b\cdot\omega_0^\perp$ of cost $\mathcal D(\omega_0) = \int_0^1 |\sin(\theta(t) - \phi_0)|\,\operatorname{cost}(b(t))\,dt$, suppressing localized cone resets (where Trigger 1 fires while $d \le \frac32 r_r$) linearly in $\sin\eta$ (eq. 21.9); and every uniformly rotating straight shear $b(t, z) = g_0(z\cdot n(\omega t))\,e(\omega t)$ on $\mathbb R^2$ ($\forall \omega > 0$) is exactly Hamiltonian-integrable in the rotating frame ($\Psi(\tilde z) = -\frac12\omega|\tilde z|^2 - G_0(\tilde y)$), trapping every particle permanently in the radial annulus $\big||X_t(z)|_2 - |z|_2\big| \le \frac{A}{\omega}$ for all $t \in \mathbb R$ (eq. 21.10).

---

### 21.1 Rotating-Frame Isometry and Zero-Angle-Loss 2-Direction Reduction [PROVED — 2026-11-27 04:48 EST]

**Theorem 21.1 (Global Rotating-Frame Isometry & Zero-Angle-Loss 2-Direction Conjugation to Pure $V + H$ Shears).**
1. *(Global Rotating-Frame Isometry for arbitrary $BV$ time-varying angles)* *Let $b(t, z) = g(t, z\cdot n(t))\,e(t)$ ($e(t) = (\cos\theta(t), \sin\theta(t))$, $n(t) = (-\sin\theta(t), \cos\theta(t))$) be a smooth mean-zero time-varying straight-shear flow of total cost $A \le 1$, either:*
   - *(Torus case)* *on $[0, 1]\times\mathbb T^2$ with piecewise-constant rational angles $\theta_1, \dots, \theta_m$ ($\tan\theta_k \in \mathbb Q\cup\{\infty\}$) and smooth $1$-periodic mean-zero profiles $g_k(t, \cdot)$, $\operatorname{TV}_{[0, 1]}(\theta) := \sum_{k=1}^{m-1} d_{\mathbb R\mathbb P^1}(\theta_{k+1}, \theta_k)$; or*
   - *(Euclidean case)* *on $[0, 1]\times\mathbb R^2$ with $\theta \in C^1([0, 1]; \mathbb R)$ (or piecewise $C^1$ with jumps), $\int_0^1\int_{\mathbb R}|g'(t, s)|\,ds\,dt = A \le 1$, $\|g(t)\|_{L^\infty(\mathbb R)} \le \frac12\int_{\mathbb R}|g'(t, s)|\,ds$, and $\operatorname{TV}_{[0, 1]}(\theta) := \int_0^1 |\dot\theta(t)|\,dt + \sum_k d_{\mathbb R\mathbb P^1}(\theta(t_k^+), \theta(t_k^-))$.*

   *Then for every $\varepsilon \in (0, \frac{1}{16})$ and every $\eta > 0$, there exists a smooth alternating pure $S_V + S_H$ shear flow $\tilde b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ (time-one map $\widetilde X_1$, zero $\eta$ needed in the piecewise-constant torus case) such that*
   $$
   \operatorname{cost}_{\mathbb T^2}(\tilde b) \ \le\ \frac{11}{10}\,A \;+\; 3.6\,\operatorname{TV}_{[0, 1]}(\theta),
   \tag{21.1}
   $$
   *and for every Borel probability measure $\mu$ on $\mathbb T^2\times\mathbb T^2$ (resp. $[0, 1]^2\times[0, 1]^2$) with $\mu_1, \mu_2 \le \mathrm{Leb}$,*
   $$
   E_\varepsilon(\mu, X_1) \ \le\ \eta \;+\; 100 \sup_{\nu_1, \nu_2 \le \mathrm{Leb}_{\mathbb T^2}} E_{\varepsilon/10}(\nu, \widetilde X_1).
   \tag{21.2}
   $$
   *In particular, conditional on `(S1)` for pure $S_V + S_H$ shears (e.g. from `(FIXED-TOY-2B)`), every time-varying straight-shear flow with $\operatorname{TV}_{[0, 1]}(\theta) \le \Lambda A$ satisfies full sharp `(S1)` and $\operatorname{cost}(b) \ge c_\Lambda L/\log L$.*
2. *(Zero-Angle-Loss 2-Direction Theorem — $\operatorname{TV}(\theta) = \infty$, arbitrary $m_{\mathrm{sw}} = \infty$, uniform in all $\alpha \in (0, \frac{\pi}{2}]$)* *Let $b(t, z) = \mathbf 1_{T_1}(t)\,g_1(t, z\cdot n_1)\,e^{(1)} + \mathbf 1_{T_2}(t)\,g_2(t, z\cdot n_2)\,e^{(2)}$ be any smooth 2-direction straight-shear flow on $[0, 1]\times\mathbb R^2$ ($T_1 \sqcup T_2 = [0, 1]$ with arbitrary $m_{\mathrm{sw}} < \infty$ switches, $\int_{T_i}\int_{\mathbb R}|g_i'(t, s)|\,ds\,dt = A_i$, $A := A_1 + A_2 \le 1$, normalized so $|g_i(t, \cdot)| \le \int_{\mathbb R}|g_i'(t, s)|\,ds$) at **any** acute angle $\alpha := \angle(e^{(1)}, e^{(2)}) \in (0, \frac{\pi}{2}]$ ($\sigma := \sin\alpha \in (0, 1]$). For any $(u, v) \in [0, 1]^2\times[0, 1]^2$ and $\varepsilon \in (0, \frac{1}{16})$, define the **Two-Strip Stopping Time** recursion $\tau_0 := 0$, $r_r := d_\varepsilon(X_{\tau_r} u, X_{\tau_r} v)$ (stopping if $r_r \ge \frac{1}{16}$ or $\tau_r = 1$),*
   $$
   \tau_{r+1} \ :=\ \min\!\Big(1,\;\; \inf\{t \ge \tau_r : |X_t v - X_t u|_2 \ge \tfrac18\},\;\; \max(\tau_{r, 1}, \tau_{r, 2})\Big),
   $$
   *where $\tau_{r, i} := \inf\{t \ge \tau_r : |(X_t v - X_t u)\cdot n_i| \ge 2 r_r\}$ ($\inf\emptyset := 1$), and let $m_{\mathrm{2str}}(u, v)$ count completed non-cap resets ($\tau_{r+1} < 1$, $|X_{\tau_{r+1}} v - X_{\tau_{r+1}} u|_2 < \frac18$).*
   - *(a) $\alpha$-independent linear maximal segment bound:* *With the truncated 1D Hardy–Littlewood maximal integral $\mathcal M_r^{(\varepsilon)}(u) := \int_{\tau_r}^{\tau_{r+1}} (\mathbf 1_{T_1}(t)\,M_{1\mathrm{D}}^{(\varepsilon)}(|g_1'(t)|)(X_t u\cdot n_1) + \mathbf 1_{T_2}(t)\,M_{1\mathrm{D}}^{(\varepsilon)}(|g_2'(t)|)(X_t u\cdot n_2))\,dt$, **every** segment $0 \le r \le m_{\mathrm{2str}}(u, v) + 1$ obeys (with absolute constant $48$ independent of $\alpha \in (0, \frac{\pi}{2}]$)*
     $$
     \frac{d_\varepsilon(X_{\tau_{r+1}} u, X_{\tau_{r+1}} v)}{d_\varepsilon(X_{\tau_r} u, X_{\tau_r} v)} \ \le\ 48\,\big(1 + \mathcal M_r^{(\varepsilon)}(u)\big).
     \tag{21.3}
     $$
   - *(b) Exact $SL_2(\mathbb R)$ conjugation to orthogonal pure $V + H$:* *Rotating coordinates so $e^{(1)} = (1, 0), e^{(2)} = (\cos\alpha, \sin\alpha)$ and setting $M := \frac{1}{\sqrt{\sigma}}\begin{pmatrix} \sigma & -\cos\alpha \\ 0 & 1 \end{pmatrix} \in SL_2(\mathbb R)$, the conjugate flow $\widetilde X_t := M\circ X_t\circ M^{-1}$ is generated by the exact orthogonal pure $V + H$ shear flow $\tilde b(t, \tilde x, \tilde y) = \mathbf 1_{T_1}(t)\,(\sqrt{\sigma}\,g_1(t, \sqrt{\sigma}\,\tilde y),\; 0) + \mathbf 1_{T_2}(t)\,(0,\; \sqrt{\sigma}\,g_2(t, -\sqrt{\sigma}\,\tilde x))$ with pointwise Frobenius norm $|D_{\tilde z}\tilde b(t, \tilde z)|_F = \sigma\,|D_z b(t, z)|_F$ and exact 1D costs*
     $$
     \widetilde A_H \ =\ \sqrt{\sigma}\,A_1, \qquad \widetilde A_V \ =\ \sqrt{\sigma}\,A_2, \qquad \widetilde A_V\,\widetilde A_H \ =\ \sigma\,A_1\,A_2.
     \tag{21.4}
     $$
     *For every dyadic cost-time interval $I_{m, j} = [a, b]$ and every pair $(u, v)$ with a completed reset $I_r \subset I_{m, j}$, the area-preserving image $M(X_a u)$ lies in the orthogonal Lagrangian rising-sun set $\Omega_{\mathrm{Lag}}(\tilde b|_{I_{m, j}}) \cap R_0$ of `refs/construct-notes.md` eq. (18.1), where $R_0 \supset M([-1, 2]^2)$ is an axis-aligned rectangle of area $\le 13/\sigma$.*
   - *(c) Unconditional unit-cost `(Q0)` and $O(1 + \log L)$ pair-stretching for opposite-vorticity monotone 2-direction shears on $\mathbb R^2$ at ANY angle $\alpha \in (0, \frac{\pi}{2}]$ ($m_{\mathrm{sw}} = \infty$):* *Whenever $g_1'(t, \cdot) \ge 0$ and $g_2'(t, \cdot) \le 0$ (or vice versa, so $\partial_{\tilde y}\tilde b_1 \ge 0$ and $\partial_{\tilde x}\tilde b_2 \ge 0$), for every unit-cost ($A \le 1$) flow on $\mathbb R^2$, every $\varepsilon \in (0, \frac{1}{16})$ ($L := \log(1/\varepsilon)$), every $\alpha \in (0, \frac{\pi}{2}]$, every $m_{\mathrm{sw}} < \infty$, and every Borel probability measure $\mu$ on $[0, 1]^2\times[0, 1]^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$,*
     $$
     \iint_{[0, 1]^2\times[0, 1]^2} m_{\mathrm{2str}}(u, v)\,d\mu(u, v) \ \le\ 147,
     \tag{21.5}
     $$
     *and*
     $$
     E_\varepsilon(\mu, X_1) \ \le\ 1043\,(1 + \log L).
     \tag{21.6}
     $$
     *(Scope & precision note: (21.5)–(21.6) hold for the restricted $\mathbb R^2$ model of unit-cost monotone opposite-vorticity 2-direction shears, which has no nonconstant torus analogue; moreover $(1 + \log L)$ is the $A = O(1)$ bound rather than `(S1)`'s $\log(1 + L A)$ when $A \ll 1/L$. For $A > 1$ on $\mathbb R^2$, slicing into $K = \lceil A\rceil$ unit-cost pieces sees $X_{t_k}([0, 1]^2) \subset [-K, K + 1]^2$, so the enclosing rectangle $R_0$ in (18.5) grows to area $\le 13(K + 1)^2/\sigma$, adding $O(\log(1 + A))$ factors per slice.) For general non-monotone 2-direction shears at any $\alpha \in (0, \frac{\pi}{2}]$, any `(LRS)` bound $|\Omega_{\mathrm{Lag}}(\tilde b|_I)\cap R_0| \le C\widetilde A_V\widetilde A_H(1 + \log^+\frac{|R_0|}{\widetilde A_V\widetilde A_H})$ (e.g. from `(FIXED-TOY-2B)`) transfers identically via (21.3)–(21.4) with zero $\alpha$-loss.*

*Proof.*
**Part 1.** First prove the piecewise-constant case ($\theta(t) = \theta_k$ on $I_k = [t_{k-1}, t_k]$, $1 \le k \le m$, $d_{\mathbb R\mathbb P^1}(\theta_{k+1}, \theta_k) = |\Delta\theta_k| \le \frac{\pi}{2}$ after replacing $e(\theta_k)$ by $-e(\theta_k)$ and $g_k$ by $-g_k$ if necessary so $\theta_{k+1} - \theta_k = \Delta\theta_k \in [-\frac{\pi}{2}, \frac{\pi}{2}]$). Lift $b$ to $\mathbb R^2$. For every $1$-periodic mean-zero straight shear $b(t, z) = g_k(t, z\cdot n(\theta_k))\,e(\theta_k)$ along a primitive rational direction $(p_k, q_k) \in \mathbb Z^2\setminus\{0\}$ ($f_k := \sqrt{p_k^2 + q_k^2} \ge 1$), $g_k(t, \cdot)$ has period $1/f_k$, $\mathbb T^2$-cost $a_k(t) = f_k\int_0^{1/f_k}|g_k'(t, s)|\,ds$, and $\|g_k(t)\|_{L^\infty} \le \frac{1}{2 f_k} a_k(t) \le \frac12 a_k(t)$; the same bound $\|g(t)\|_{L^\infty} \le \frac12 a(t)$ holds by hypothesis in the Euclidean case. In the torus case, lift each pair $(u, v) \in \mathbb T^2\times\mathbb T^2$ to $\hat u \in [0, 1)^2$ and the unique $\hat v \in \hat u + [-\frac12, \frac12)^2 \subset [-\frac12, \frac32)^2$ achieving $|\hat v - \hat u|_2 = d_{\mathbb T^2}(u, v) \le \frac{1}{\sqrt{2}}$; the lifted measure $\hat\mu$ obeys $\hat\mu_1 \le \mathrm{Leb}_{\mathbb R^2}$ and $\hat\mu_2(E) \le \mu_2(\pi(E)) \le |\pi(E)| \le |E|$ for every Borel $E \subset \mathbb R^2$. Put $z_0 := (\frac12, \frac12)$. Since $|\hat u - z_0|_2 \le \frac{1}{\sqrt{2}}$, $|\hat v - z_0|_2 \le \sqrt{2}$, and $|\widehat X_t(z) - z|_2 \le \frac12 A \le \frac12$, both trajectories $\widehat X_t(\hat u), \widehat X_t(\hat v)$ remain strictly inside the open disk $B_2(z_0)$ for all $t \in [0, 1]$ (as $\sqrt{2} + \frac12 < 1.92 < 2$).

Choose a smooth even cutoff $\chi \in C_c^\infty(\mathbb R; [0, 1])$ equal to $1$ on $[-4, 4]$, $0$ outside $[-4.5, 4.5]$, and monotone on $[4, 4.5]$ ($\int_{\mathbb R}|\chi'| = 2$). Construct the alternating pure $S_V + S_H$ flow on $[-5, 5]^2$ (periodic with period $10$) starting from $\tilde z_0 := R_{-\theta_1}(\hat z - z_0) \in B_2(0)$:
- On epoch $k$, apply the pure horizontal shear $\tilde b^{(k)}_H(t, \tilde y) := \chi(\tilde y)\,g_k(t, \tilde y + z_0\cdot n(\theta_k))$ (which equals $g_k(t, \tilde y + z_0\cdot n(\theta_k))$ on $B_2(0)$ since $|\tilde y| \le 2 < 4$, advancing $\tilde z = R_{-\theta_k}(\widehat X_t(\hat z) - z_0)$ identically!).
- Between epochs $k$ and $k + 1$, apply the 3-step exact alternating rotation $R_{-\Delta\theta_k} = H_{\tan(\Delta\theta_k/2)}\circ V_{-\sin\Delta\theta_k}\circ H_{\tan(\Delta\theta_k/2)}$ with each linear profile multiplied by $\chi$: for any $(\tilde x, \tilde y) \in B_2(0)$ and $|\Delta\theta_k| \le \frac{\pi}{2}$, Step 1 maps $\tilde x_1 = \tilde x + \tan(\frac{\Delta\theta_k}{2})\tilde y \in [-4, 4]$ ($\tilde y_1 = \tilde y \in [-2, 2]$); Step 2 maps $\tilde y_2 = \tilde y - \sin\Delta\theta_k\cdot \tilde x_1 = -\tilde x\sin\Delta\theta_k + \tilde y\cos\Delta\theta_k \in [-2, 2]$ ($\tilde x_2 = \tilde x_1 \in [-4, 4]$); Step 3 maps $\tilde x_3 = \tilde x_1 + \tan(\frac{\Delta\theta_k}{2})\tilde y_2 = \tilde x\cos\Delta\theta_k + \tilde y\sin\Delta\theta_k \in [-2, 2]$ (so all three intermediate states stay in $[-4, 4]\times[-2, 2]$ where $\chi \equiv 1$, reproducing $R_{-\Delta\theta_k}$ identically!).

Rescaling $[-5, 5]^2$ by $\frac{1}{10}$ (plus shift $(\frac12, \frac12)$) to $\mathbb T^2$ yields a smooth alternating pure $S_V + S_H$ flow $\tilde b$ on $[0, 1]\times\mathbb T^2$ with exact distance identity $|\widetilde X_1\tilde v - \widetilde X_1\tilde u|_2 = \frac{1}{10}|\widehat X_1\hat v - \widehat X_1\hat u|_2 \le \frac{1}{10}(\sqrt{2} + 1) < 0.25 < \frac12$, so $d_{\mathbb T^2}(\widetilde X_1\tilde u, \widetilde X_1\tilde v) = \frac{1}{10}|\widehat X_1\hat v - \widehat X_1\hat u|_2 \ge \frac{1}{10} d_{\mathbb T^2}(X_1 u, X_1 v)$ and $d_{\mathbb T^2}(\tilde u, \tilde v) = \frac{1}{10} d_{\mathbb T^2}(u, v)$. The rescaled pushforward measure $\tilde\mu$ has marginals $\tilde\mu_i \le 100\,\mathrm{Leb}_{\mathbb T^2}$, so $\nu := \frac{1}{100}\tilde\mu$ is admissible and gives (21.2) (with $\eta = 0$). For the cost on $[-5, 5]^2$ divided by period $10$:
- Each horizontal epoch $k$ has $\frac{1}{10}\int_{-5}^5 |\partial_{\tilde y}(\chi(\tilde y) g_k(t, \tilde y + c_k))|\,d\tilde y \le \frac{1}{10}(10 a_k(t) + 2\cdot\frac12 a_k(t)) = \frac{11}{10} a_k(t)$ (in the torus case, $\int_{-5}^5 |g_k'| = 10 a_k(t)$ because $[-5, 5]$ spans $10 f_k$ exact periods; in the Euclidean case, $\int_{-5}^5 |g_k'| \le a_k(t) < 10 a_k(t)$).
- Each cut-off linear shear $\chi(s)\,s$ has $\frac{1}{10}\int_{-5}^5 |\partial_s(\chi(s) s)|\,ds \le \frac{1}{10}(9 + 2\cdot 4.5) = 1.8$. Using the exact inequality $2\tan\frac{u}{2} + \sin u \le 2 u$ for all $u \in [0, \frac{\pi}{2}]$ (since $\frac{d}{du}(2 u - 2\tan\frac{u}{2} - \sin u) = \frac{(1 - \cos u)\cos u}{1 + \cos u} \ge 0$), each 3-step rotation costs $\le 1.8(2|\tan\frac{\Delta\theta_k}{2}| + |\sin\Delta\theta_k|) \le 3.6|\Delta\theta_k|$. Summing yields (21.1).

In the continuous Euclidean case ($\theta \in C^1([0, 1])$ or piecewise $C^1$), partition $[0, 1]$ into $N$ equal steps and freeze $\theta^{(N)}(t) := \theta(t_{k-1})$ on $[t_{k-1}, t_k]$: $\operatorname{cost}(b^{(N)}) = A$, $\operatorname{TV}(\theta^{(N)}) \le \operatorname{TV}(\theta)$, and $X_1^{(N)} \to X_1$ uniformly on $B_2(z_0)$ as $N \to \infty$; bounded convergence of $\log^+(d_\varepsilon(\cdot)/d_\varepsilon(\cdot))$ gives (21.2) for any $\eta > 0$.

**Part 2.**
*(a)* For any final segment with $r_r \ge \frac{1}{16}$, $|X_1 v - X_1 u|_2 \le \sqrt{2} + A < 3$, so $d_\varepsilon(X_1 u, X_1 v)/r_r \le 48 \le 48(1 + \mathcal M_r^{(\varepsilon)}(u))$. Now assume $r_r < \frac{1}{16}$, write $w(t) := X_t v - X_t u$, and note that whenever $|w(t)\cdot n_i| \le \Lambda r_r$ ($\Lambda \ge 1$) at $t \in T_i$, since $\Lambda r_r \ge \varepsilon$ we have $|g_i(t, X_t v\cdot n_i) - g_i(t, X_t u\cdot n_i)| \le \int_{X_t u\cdot n_i - \Lambda r_r}^{X_t u\cdot n_i + \Lambda r_r} |g_i'(t, s)|\,ds \le 2\Lambda r_r\,M_{1\mathrm{D}}^{(\varepsilon)}(|g_i'(t)|)(X_t u\cdot n_i)$. Set $t_4 := \inf\{t \ge \tau_r : \max(|w(t)\cdot n_1|, |w(t)\cdot n_2|) \ge 4 r_r\} \wedge \tau_{r+1}$.
- *Case 1 ($t_4 = \tau_{r+1}$):* Both $|w(t)\cdot n_1| \le 4 r_r$ and $|w(t)\cdot n_2| \le 4 r_r$ on $[\tau_r, \tau_{r+1}]$, so $|w(\tau_{r+1})|_2 \le r_r + 8 r_r\,\mathcal M_r^{(\varepsilon)}(u)$.
- *Case 2 ($t_4 < \tau_{r+1}$):* Since $t_4 < \tau_{r+1} \le \max(\tau_{r, 1}, \tau_{r, 2})$, at least one $i \in \{1, 2\}$ (WLOG $i = 1$) satisfies $|w(t)\cdot n_1| \le 2 r_r$ throughout $[\tau_r, \tau_{r+1}]$, whence $|w(t_4)\cdot n_2| = 4 r_r$. On $[\tau_r, t_4]$, both $|w(t)\cdot n_1| \le 2 r_r$ and $|w(t)\cdot n_2| \le 4 r_r$, so $|w(t_4)|_2 \le r_r(1 + 8\mathcal M_r^{(\varepsilon)}(u))$. Moreover, expanding $w(t_4)$ in $\{e^{(1)}, n_1\}$ and dotting with $n_2$ gives $4 r_r = |w(t_4)\cdot n_2| \le |w(t_4)|_2\sin\alpha + |w(t_4)\cdot n_1|\cos\alpha \le |w(t_4)|_2\sin\alpha + 2 r_r$, so $\frac{2 r_r}{\sin\alpha} \le |w(t_4)|_2$. On $[t_4, \tau_{r+1}]$, the $T_1$-contribution has norm $\le 4 r_r\,\mathcal M_r^{(\varepsilon)}(u)$ (as $|w\cdot n_1| \le 2 r_r$), while $\frac{d}{dt}(w(t)\cdot n_1) = \mathbf 1_{T_2}(t)\,\Delta g_2(t)\,(e^{(2)}\cdot n_1)$ ($|e^{(2)}\cdot n_1| = \sin\alpha$) makes the $T_2$-vector integral telescope identically:
  $$
  \left|\int_{t_4}^{\tau_{r+1}} \mathbf 1_{T_2}(t)\,\Delta g_2(t)\,e^{(2)}\,dt\right|_2
  \ =\ \frac{|w(\tau_{r+1})\cdot n_1 - w(t_4)\cdot n_1|}{\sin\alpha}
  \ \le\ \frac{4 r_r}{\sin\alpha} \ \le\ 2\,|w(t_4)|_2.
  $$
  Hence $|w(\tau_{r+1})|_2 \le 3|w(t_4)|_2 + 4 r_r\,\mathcal M_r^{(\varepsilon)}(u) \le r_r(3 + 28\,\mathcal M_r^{(\varepsilon)}(u)) \le 48 r_r(1 + \mathcal M_r^{(\varepsilon)}(u))$, proving (21.3).

*(b)* Rotate coordinates so $e^{(1)} = (1, 0)$, $n_1 = (0, 1)$, $e^{(2)} = (\cos\alpha, \sin\alpha)$, $n_2 = (-\sin\alpha, \cos\alpha)$. With $M = \frac{1}{\sqrt{\sigma}}\begin{pmatrix} \sigma & -\cos\alpha \\ 0 & 1 \end{pmatrix}$ ($\det M = 1$), direct multiplication gives $M e^{(1)} = \sqrt{\sigma}\,e_1$, $M e^{(2)} = \sqrt{\sigma}\,e_2$, $z\cdot n_1 = \sqrt{\sigma}\,\tilde y$, and $z\cdot n_2 = -\sqrt{\sigma}\,\tilde x$, yielding the stated $\tilde b(t, \tilde x, \tilde y)$ with $\partial_{\tilde y}\tilde b_1 = \sigma g_1'(t, \sqrt{\sigma}\,\tilde y)$ and $\partial_{\tilde x}\tilde b_2 = -\sigma g_2'(t, -\sqrt{\sigma}\,\tilde x)$. Substituting $s = \sqrt{\sigma}\,\tilde y$ (resp. $s = -\sqrt{\sigma}\,\tilde x$) gives $\widetilde A_H = \sqrt{\sigma}\,A_1$ and $\widetilde A_V = \sqrt{\sigma}\,A_2$, proving (21.4). Moreover $\tilde w(t) := M w(t) = (-\frac{1}{\sqrt{\sigma}} w(t)\cdot n_2,\; \frac{1}{\sqrt{\sigma}} w(t)\cdot n_1)$. Put $\tilde r_r := r_r/\sqrt{\sigma}$; on any completed non-cap reset $I_r = [\tau_r, \tau_{r+1}] \subset I_{m, j} = [a, b]$, $|\tilde w_1(\tau_r)|, |\tilde w_2(\tau_r)| \le \tilde r_r$ and both reach $2\tilde r_r$ during $I_r$. Assuming WLOG $\tau_{r, 2} \le \tau_{r, 1} = \tau_{r+1}$, put $\tilde r := 2\tilde r_r$ and $\tilde D := \sup_{[\tau_r, \tau_{r+1}]} |\tilde w_1(t)| \ge 2\tilde r_r$ (attained at $t_* \in [\tau_r, \tau_{r+1}]$). Since $|\tilde w_2| \le \tilde r$ on $[\tau_r, t_*]$ and $|\tilde w_1| \le \tilde D$ on $[\tau_r, \tau_{r+1}]$, we obtain $\widetilde{\mathcal G}_H^{I_{m, j}}(M(X_a u); \tilde r) \ge \tilde D - \tilde r_r \ge \frac12\tilde D$ and $\widetilde{\mathcal G}_V^{I_{m, j}}(M(X_a u); \tilde D) \ge 2\tilde r_r - \tilde r_r = \frac12\tilde r$ (symmetrically when $\tau_{r, 1} < \tau_{r, 2}$), so $M(X_a u) \in \Omega_{\mathrm{Lag}}(\tilde b|_{I_{m, j}})$. Since $X_a([0, 1]^2) \subset [-1, 2]^2$, $M([-1, 2]^2)$ has $\tilde x$-span $\le \frac{3(\sigma + \cos\alpha)}{\sqrt{\sigma}} \le \frac{3\sqrt{2}}{\sqrt{\sigma}}$ and $\tilde y$-span $\frac{3}{\sqrt{\sigma}}$, fitting inside an axis-aligned rectangle $R_0$ of area $L_1 L_2 \le \frac{9\sqrt{2}}{\sigma} < \frac{13}{\sigma}$.

*(c)* Partition $[0, 1]$ by original cost $A \le 1$ into dyadic intervals $I_{m, j} = [a, b]$ ($m \ge 0$, $0 \le j < 2^m$, $A(I_{m, j}) = 2^{-m} A \le 2^{-m}$), assigning each completed reset $I_r$ to the unique maximal $m$ with $I_r \subset I_{m, j}$ (at most one reset per pair per $I_{m, j}$). On each $I_{m, j}$, $\widetilde A_V \widetilde A_H = \sigma A_1(I_{m, j}) A_2(I_{m, j}) \le \sigma\,4^{-m-1}$. Since $M\circ X_a$ is area-preserving and $\mu_1 \le \mathrm{Leb}_{[0, 1]^2}$, the $\mu$-measure of pairs assigned to $I_{m, j}$ is $\le \min(1, |\Omega_{\mathrm{Lag}}(\tilde b|_{I_{m, j}}) \cap R_0|)$. For $0 \le m \le 5$, $\sum_{m=0}^5 2^m = 63$. For $m \ge 6$, `refs/construct-notes.md` Theorem 18.1(2c) (eq. 18.5) gives $|\Omega_{\mathrm{Lag}}(\tilde b|_{I_{m, j}}) \cap R_0| \le 768\cdot 4^{-m-1}\,h_m(\sigma)$, where $h_m(\sigma) := \sigma(6 + \log_2\frac{13\cdot 4^{m+1}}{4608} + 2\log_2\frac{1}{\sigma})$ (as $\frac{13\cdot 4^{m+1}}{4608\sigma^2} \ge \frac{13\cdot 16384}{4608} > 46 > 1$). Since $h_m'(\sigma) = 6 + \log_2\frac{13\cdot 4^{m+1}}{4608} + 2\log_2\frac{1}{\sigma} - \frac{2}{\ln 2} > 8 > 0$ on $(0, 1]$, we have $h_m(\sigma) \le h_m(1) < 6 + (2 m - 6) = 2 m$ (since $\frac{13\cdot 4^4}{4608} < 1$) uniformly for all $\sigma \in (0, 1]$. Summing $2^m\cdot 768\cdot 4^{-m-1}\cdot 2 m = 384 m\,2^{-m}$ over $m \ge 6$ yields $384\cdot\frac{7}{32} = 84$, hence $\iint m_{\mathrm{2str}}\,d\mu \le 63 + 84 = 147$, proving (21.5).

Finally, put $N(u, v) := m_{\mathrm{2str}}(u, v) + 2$ ($\bar N := \iint N\,d\mu \le 149$) and $\mathcal M_{\mathrm{tot}}^{(\varepsilon)}(u) := \sum_{r=0}^{N-1}\mathcal M_r^{(\varepsilon)}(u)$. Since $X_t([0, 1]^2) \subset [-1, 2]^2$ projects along $n_i$ onto an interval $I_i$ of length $3\sqrt{2}$ centered at $(\frac12, \frac12)\cdot n_i$, the 1D weak-$(1, 1)$ inequality $|\{s \in I_i : M_{1\mathrm{D}}^{(\varepsilon)}(|g_i'(t)|)(s) > \lambda\}| \le \min(3\sqrt{2}, \frac{2}{\lambda} a_i(t))$ and $M_{1\mathrm{D}}^{(\varepsilon)} \le \frac{a_i(t)}{2\varepsilon}$ integrated over $\lambda \in (0, \frac{a_i(t)}{2\varepsilon}]$ give $\int_{I_i} M_{1\mathrm{D}}^{(\varepsilon)}(|g_i'(t)|)(s)\,ds \le 2 a_i(t)(1 + \log\frac{3\sqrt{2}}{4\varepsilon}) < 2 a_i(t)(1.06 + L)$ (as $\frac{3\sqrt{2}}{4} < 1.061$ and $\log 1.061 < 0.06$). Since $X_t([0, 1]^2) \subset [-1, 2]^2$ also has cross-section $\le 3\sqrt{2} < 5$ along $e^{(i)}$, area preservation of $X_t$ yields $\iint \mathcal M_{\mathrm{tot}}^{(\varepsilon)}(u)\,d\mu \le 10 A(1.06 + L)$. Telescoping (21.3) and applying Jensen's inequality twice (first over $r$, then over $d\mu$ weighted by $N/\bar N$) gives $E_\varepsilon(\mu, X_1) \le \bar N(\log 48 + \log(1 + 10(1.06 + L))) \le 149(7 + \log L) \le 1043(1 + \log L)$ for $A \le 1$ (since $11.6 + 10 L < 15 L$ for $L \ge \log 16 > 2.77$ and $\log(48\cdot 15) = \log 720 < 6.58 < 7$), proving (21.6). $\square$

---

### 21.2 Multiscale Magnus Averaging, Cone Dispersion Suppression, and Uniform-Rotation Integrability [PROVED — 2026-11-27 04:48 EST]

Turning to **arbitrary** measurable time-varying straight-sheet angles $\theta : [0, 1] \to [0, \pi)$ with $\operatorname{TV}_{[0, 1]}(\theta) = \infty$ and $\ge 3$ (or continuously many) directions, we prove an exact zero-$C^2$ blockwise Magnus averaging theorem across all scales $R \ge 48\delta_{\max}$, angular-dispersion suppression for narrow cones, and exact Hamiltonian integrability for uniformly rotating shears.

**Theorem 21.2 (Multiscale Magnus Block-Averaging, Angular-Dispersion Suppression, and Uniform-Rotation Radial Trap).** *Let $b(t, z) = g(t, z\cdot n(t))\,e(t)$ be a smooth mean-zero time-varying straight-shear flow of total cost $A = \int_0^1 a(t)\,dt$ (with $\|b(t)\|_{L^\infty} \le \frac12 a(t)$). Parts (1), (2), and (3a) apply on $[0, 1]\times\mathbb T^2$ (piecewise-constant rational $\theta(t)$ with $a(t) := \|D_x b(t)\|_{L^1(\mathbb T^2; |\cdot|_F)}$); Part (3b) applies on $\mathbb R\times\mathbb R^2$ (with $A := \int_{\mathbb R}|g_0'(s)|\,ds$).*
1. *(Exact $L^1(\mathbb T^2)$ Blockwise Magnus Averaging Error — ZERO $C^2$ norm)* *For any time block $J = [s_0, s_1] \subset [0, 1]$ of cost $\delta := \int_J a(t)\,dt$, let $\Delta_J(z) := \int_{s_0}^{s_1} b(t, X_t z)\,dt \in \mathbb R^2$ be the lifted displacement, $\bar B_J(z) := \int_{s_0}^{s_1} b(t, z)\,dt$ the steady divergence-free block average ($\operatorname{div}\bar B_J \equiv 0$, $\|D_x\bar B_J\|_{L^1(\mathbb T^2; |\cdot|_F)} \le \delta$), and $E_J(z) := \Delta_J(z) - \bar B_J(X_{s_0} z)$. Then unconditionally:*
   $$
   \int_{\mathbb T^2} |E_J(z)|_2\,dz \ \le\ \frac14\,\delta^2.
   \tag{21.7}
   $$
2. *(All-Scale Fast-Rotation / Fast-Switching Averaging Theorem on $\mathbb T^2$ across ALL $R \ge 48\delta_{\max}$)* *Let $[0, 1] = \bigsqcup_{k=1}^N J_k$ ($J_k = [s_{k-1}, s_k]$) be any partition into blocks of costs $\delta_k := \operatorname{cost}(b|_{J_k}) \le \delta_{\max}$ ($\sum_{k=1}^N \delta_k = A$). For any $\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$, every completed reset $I_r = [\tau_r^\bullet, \tau_{r+1}^\bullet]$ at scale $r_r \in [\frac16 R, \frac13 R)$ with $48\delta_{\max} \le R = 2^{-n} \le \frac14$ (first hitting time $t_*$ of $d(X_{t_*} u, X_{t_*} v) = \frac32 r_r$) has strictly interior blocks $\mathcal K_r := \{k : J_k \subset [\tau_r^\bullet, t_*]\}$ satisfying either*
   - *(Magnus-error driven, count $m_{\mathrm{trans+\bullet}}^{\mathrm{Magnus}}$):* $\sum_{k \in \mathcal K_r} (|E_{J_k}(u)|_2 + |E_{J_k}(v)|_2) \ge \frac18 r_r$, *or*
   - *(Block-averaged steady-field driven):* $\sum_{k \in \mathcal K_r} |\bar B_{J_k}(X_{s_{k-1}} v) - \bar B_{J_k}(X_{s_{k-1}} u)|_2 \ge \frac18 r_r$.

   *Summed across **all** dyadic scales $R = 2^{-n} \ge 48\delta_{\max}$ simultaneously (with ZERO $L$-loss and ZERO $\operatorname{TV}(\theta)$-loss),*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{\mathrm{Magnus}}(b; u, v)\,d\mu(u, v) \ \le\ A.
   \tag{21.8}
   $$
3. *(Angular-Dispersion Cone Suppression on $\mathbb T^2$ & Steady-Rotation Exact Hamiltonian Radial Trap on $\mathbb R^2$)*
   - *(a) Localized angular-dispersion suppression on $\mathbb T^2$:* *For any fixed unit direction $\omega_0 = (\cos\phi_0, \sin\phi_0) \in S^1$, set $b_\perp^{(\omega_0)}(t, z) := b(t, z)\cdot\omega_0^\perp$ and $\mathcal D(\omega_0) := \operatorname{cost}(b_\perp^{(\omega_0)}) = \int_0^1 |\sin(\theta(t) - \phi_0)|\,a(t)\,dt$. Both Trigger 1 and Trigger 3$^{\mathrm{end}/\mathrm{ts}/\mathrm{weak}}$ at $\omega_0$ depend solely on $b_\perp^{(\omega_0)}$ (by eq. 16.6). Consequently, for every $c_0 > 0$, letting $m_{\mathrm{T1}, \omega_0}^{c_0, \mathrm{loc}}(b; u, v)$ count all completed resets $I_r = [\tau_r^\bullet, \tau_{r+1}^\bullet]$ in which Trigger 1 at $\omega_0$ fires at a time $t_1 \le t_*$ while $d(X_t u, X_t v) \le \frac32 r_r$ on $[\tau_r^\bullet, t_1]$ (hence $\int_{\tau_r^\bullet}^{t_*} |b_\perp^{(\omega_0)}(t, X_t v) - b_\perp^{(\omega_0)}(t, X_t u)|\,dt \ge r_r$) and $r_r \ge c_0\big(\operatorname{cost}(b_\perp^{(\omega_0)}|_{I_r})\big)^{1/2}$,*
     $$
     \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{T1}, \omega_0}^{c_0, \mathrm{loc}}(b; u, v)\,d\mu(u, v)
     \ \le\ \left(1 + \frac{1.2\times 10^7}{c_0}\right)\mathcal D(\omega_0)
     \tag{21.9}
     $$
     *(and $\le 192\,\mathcal D(\omega_0)$ per fixed spatial shell $R$). Whenever $\theta(t)$ stays in a cone $|\theta(t) - \phi_0| \le \eta$, $\mathcal D(\omega_0) \le (\sin\eta)\,A$.*
   - *(b) Uniformly rotating straight shear on $\mathbb R^2$ ($\forall\,\omega > 0$):* *Let $b(t, z) = g_0(z\cdot n(\omega t))\,e(\omega t)$ on $\mathbb R\times\mathbb R^2$ with smooth $g_0 \in C^1(\mathbb R)$, $\int_{\mathbb R}|g_0'(s)|\,ds = A$, and $\|g_0\|_{L^\infty} \le \frac12 A$. In the rotating frame $\tilde z(t) := R_{-\omega t} z(t)$, the flow is generated by the time-independent Hamiltonian vector field $\tilde b(\tilde x, \tilde y) = (g_0(\tilde y) + \omega\tilde y,\; -\omega\tilde x) = \nabla^\perp\Psi(\tilde x, \tilde y)$ with $\Psi(\tilde x, \tilde y) := -\frac12\omega(\tilde x^2 + \tilde y^2) - \int_0^{\tilde y} g_0(s)\,ds$. Consequently, $\Psi(\widetilde X_t(z)) \equiv \Psi(z)$ is exactly conserved and every trajectory satisfies the permanent radial trap*
     $$
     \Big|\,|X_t(z)|_2 - |z|_2\,\Big| \ \le\ \frac{A}{\omega}
     \qquad (\forall\,z \in \mathbb R^2,\ \forall\,t \in \mathbb R).
     \tag{21.10}
     $$

*Proof.*
**Part 1.** Writing $E_J(z) = \int_{s_0}^{s_1} (b(t, X_t z) - b(t, X_{s_0} z))\,dt = \int_{s_0}^{s_1}\int_{s_0}^t D_x b(t, X_s z)\,b(s, X_s z)\,ds\,dt$, integrating over $z \in \mathbb T^2$, and substituting $\zeta := X_s(z)$ (exact area preservation of $X_s$) yields
$$
\int_{\mathbb T^2} |E_J(z)|_2\,dz
\ \le\ \int_{s_0}^{s_1}\int_{s_0}^t \int_{\mathbb T^2} |D_x b(t, \zeta)|_F\,|b(s, \zeta)|_2\,d\zeta\,ds\,dt
\ \le\ \frac12\int_{s_0}^{s_1}\int_{s_0}^t a(s)\,a(t)\,ds\,dt \ =\ \frac14\,\delta^2,
$$
proving (21.7).

**Part 2.** On any completed reset $I_r$ in shell $r_r \in [\frac16 R, \frac13 R)$ with $48\delta_{\max} \le R \le \frac14$, $d(X_t u, X_t v) \le \frac32 r_r < \frac12 R \le \frac18$ on $[\tau_r^\bullet, t_*]$, so the lifted separation $w(t) = \widehat X_t v - \widehat X_t u$ satisfies $|w(t_*) - w(\tau_r^\bullet)|_2 \ge \frac12 r_r$. At most two boundary blocks $J_{k_{\mathrm{left}}}, J_{k_{\mathrm{right}}}$ partially intersect $[\tau_r^\bullet, t_*]$, and each changes $w(t)$ by at most $\int_{J_k} 2\|b(t)\|_{L^\infty}\,dt \le \delta_k \le \delta_{\max} \le \frac{1}{48} R$, so both boundary blocks together contribute at most $\frac{1}{24} R \le \frac14 r_r$. Hence $\sum_{k \in \mathcal K_r} |\Delta_{J_k}(v) - \Delta_{J_k}(u)|_2 \ge \frac14 r_r$, splitting into the two stated alternatives at threshold $\frac18 r_r \ge \frac{1}{48} R$. Because the intervals $[\tau_r^\bullet, t_*] \subset I_r$ of a given pair $(u, v)$ are pairwise disjoint, each $k$ belongs to $\mathcal K_r$ for at most one reset in shell $R$. Applying Markov's inequality in each shell $R = 2^{-n} \ge 48\delta_{\max}$, integrating over $\mu$ ($\mu_1, \mu_2 \le \mathrm{Leb}$), applying (21.7), and summing over $n$ with $2^{-n} \ge 48\delta_k$ (using $\sum_{2^{-n} \ge 48\delta_k} 2^n < \frac{2}{48\delta_k}$) yields
$$
\iint m_{\mathrm{trans+\bullet}}^{\mathrm{Magnus}}\,d\mu
\ \le\ \sum_{k=1}^N \left(\sum_{n : 2^{-n} \ge 48\delta_k} 48\cdot 2^n\right)\cdot 2\cdot\frac{\delta_k^2}{4}
\ <\ \sum_{k=1}^N \frac{2}{\delta_k}\cdot\frac{\delta_k^2}{2} \ =\ A,
$$
proving (21.8).

**Part 3.** *(a)* Immediate from Theorem 16.2(3a) (eq. 16.6) and Theorem 18.1(2) applied directly to the scalar field $f := b_\perp^{(\omega_0)}$ on $[0, 1]\times\mathbb T^2$ (which requires measure preservation solely for the full flow $X_t$, as in Theorem 19.2(2)): since Trigger 1 at $\omega_0$ fires at $t_1 \le t_*$ while $d(X_t u, X_t v) \le \frac32 r_r < \frac12 R$ on $[\tau_r^\bullet, t_1]$, both trajectories stay within distance $<\frac12 R$ throughout $[\tau_r^\bullet, t_1]$ (so a shifted $R$-grid places both inside one square at every $t \in [\tau_r^\bullet, t_1]$) with $\int_{\tau_r^\bullet}^{t_1} |b_\perp^{(\omega_0)}(t, X_t v) - b_\perp^{(\omega_0)}(t, X_t u)|\,dt \ge r_r \ge \frac12 r_r$, matching Theorem 18.1(2) verbatim and giving constant $11{,}580{,}482 < 1.2\times 10^7$. *(b)* Differentiating $\tilde z(t) = R_{-\omega t} z(t)$ gives $\dot{\tilde z} = (g_0(\tilde y) + \omega\tilde y,\; -\omega\tilde x) = (-\partial_{\tilde y}\Psi, \partial_{\tilde x}\Psi) = \nabla^\perp\Psi(\tilde z)$, so $\Psi(\widetilde X_t(z)) \equiv \Psi(z)$. Putting $G_0(y) := \int_0^y g_0(s)\,ds$ ($|G_0(y_1) - G_0(y_0)| \le \frac12 A|y_1 - y_0|$) and $\tilde z_t := \widetilde X_t(z)$ ($|\tilde z_t|_2 = |X_t(z)|_2$) yields $\frac12\omega||\tilde z_t|_2 - |z|_2|(|\tilde z_t|_2 + |z|_2) = |G_0(\tilde y_0) - G_0(\tilde y_t)| \le \frac12 A|\tilde y_t - \tilde y_0| \le \frac12 A(|\tilde z_t|_2 + |z|_2)$; cancelling $\frac12(|\tilde z_t|_2 + |z|_2)$ (trivial if both vanish) proves (21.10). $\square$

*Remark (Exact Residual Status of Time-Varying Straight Shears):* Theorems 21.1–21.2 settle: (i) all bounded-turn time-varying straight shears ($\operatorname{TV}(\theta) \le \Lambda A$) via exact rotating-frame isometry to pure $V + H$; (ii) all 2-direction straight shears at **any** angle $\alpha \in (0, \frac{\pi}{2}]$ and **all** $m_{\mathrm{sw}} = \infty$ with zero angle loss (unconditionally proving unit-cost `(Q0)` and $O(1 + \log L)$ pair-stretching for opposite-vorticity monotone 2-direction flows on $\mathbb R^2$ via Construct Theorem 18.1, and reducing general non-monotone 2-direction flows uniformly to `(FIXED-TOY-2B)`); (iii) all uniformly rotating straight shears $g_0(z\cdot n(\omega t))\,e(\omega t)$ ($\forall \omega > 0$) on $\mathbb R^2$; and (iv) all scales $R \ge 48\delta_{\max}$ of arbitrary rapidly switching/rotating multi-angle flows on $\mathbb T^2$ via blockwise Magnus averaging to steady divergence-free fields $\bar B_k$. The sole remaining open sub-regime inside Cooperman's time-varying setting is **non-monotone multi-angle switching ($\ge 3$ angles with $\operatorname{TV}(\theta) \gg A$)** at sub-cycle fine scales $R < 48\delta_{\max}$ (simultaneously with the open non-monotone pure $V + H$ problem `(FIXED-TOY-2B)`).

---

### 21.3 Numerical Verification of Section 21 [NUMERICAL — 2026-11-27 04:48 EST]

Verified in `scripts/test_sec21_time_varying_shears.c` (`clang -O2 -Wall -Wextra -Werror -lm`, zero warnings, 5/5 `PASS` in `< 2 s`):
1. **`Test 1` (Theorem 21.1(1) rotating-frame isometry on 4 rational angles):** Verified `max (2*tan(u/2) + sin(u) - 2*u) = -3.23e-10 <= 0` on $[0, \frac{\pi}{2}]$, exact distance preservation `max |10*d_T2(X_tilde) - d_R2(X)| = 1.05e-15`, and pure $V + H$ cost `7.9335 <= 1.1*0.6400 + 3.6*2.3562 = 9.1863` (`PASS`).
2. **`Test 2` (Theorem 21.1(2) zero-angle-loss 2-direction conjugation across $\alpha = 1.0, 0.2, 0.02, 0.002$ rad):** Across 16-switch opposite-vorticity monotone flows down to $\alpha = 0.002$ rad: conjugation error $\le 9.6\times 10^{-15}$, exact 2D Frobenius cost ratio `cost_tilde/cost = sin(alpha)` to `< 1e-6`, Two-Strip maximal ratio `max_seg_ratio <= 0.2316 <= 1.0` (staying $\le 0.0426$ at $\alpha = 0.002$ rad with zero angle blowup!), `m_2str <= 0.0011 <= 147`, and `E <= 0.1532` (`PASS`).
3. **`Test 3` (Theorem 21.2(1)–(2) blockwise Magnus error $\le \frac14\delta^2$ on 3-direction shears):** Across $\delta \in \{0.20, 0.10, 0.05, 0.02\}$, `||E_J||_L1 / (delta^2/4)` converged sharply to `0.84193, 0.84358, 0.84388, 0.84386 <= 1.0` (`PASS`).
4. **`Test 4` (Theorem 21.2(3a) cone dispersion suppression):** Across cone half-widths $\eta \in \{0.50, 0.10, 0.02\}$, `D(omega_0)/(sin(eta)*A) = 0.64021, 0.63172, 0.63139 <= 1.0` (`PASS`).
5. **`Test 5` (Theorem 21.2(3b) steady-rotation Hamiltonian conservation & $\frac{A}{\omega}$ radial trap):** For $\omega \in \{10, 40, 160\}$ ($A = 0.8851$), relative Hamiltonian error $\le 6.23\times 10^{-10}$ and max radial drift `0.010002 <= 0.088514`, `0.002465 <= 0.022128`, `0.000193 <= 0.005532` (`PASS`).

---

## 22. Sub-Cycle Multi-Angle ($\ge 3$) Straight Shears: Exact 3-Epoch Oblique Theorem, Adaptive Per-Block Magnus Decomposition, and High-Switch Sub-Cycle Audit (`SHARP-TARGET.md`, 2026-11-27 05:06 EST)

With `Carbon` §22 (`refs/carbon-notes.md`, refereed `Correct`) closing spatially varying multi-directional filaments (and $\le 1$-switch oblique periodic straight-filament windows) apart from the multi-switch folding cascade, this section directly resolves the questions posed for item (c) of Section 21 — **sub-cycle fine scales $R < 48\delta_{\max}$ of fast ($\operatorname{TV}(\theta) \gg A$), non-monotone straight shears with $\ge 3$ angles**:

1. **Can fast $\ge 3$-angle rotation at sub-cycle scales $R \ll \delta_{\max}$ be Magnus-averaged into an effective 2-direction flow plus an $O(A)$ error?** **No — provably obstructed (`Theorem 22.2(1)`):** on an explicit 3-angle cycle $(1, 0), (1, 1), (0, 1)$ of cost $\delta \le \frac12$, the exact Magnus averaging error obeys the sharp two-sided sandwich $\frac{1}{72\pi}\delta^2 \le \|E_J\|_{L^1(\mathbb T^2)} \le \frac14\delta^2$ (eq. 22.3), so $\|E_J\|_{L^1}/(R\delta) \gtrsim \delta/R \to \infty$ as $R/\delta \to 0^+$. However, **Theorem 22.2(2)** upgrades Theorem 21.2(2) from a uniform $\delta_{\max}$ to an **adaptive per-block Magnus decomposition** (eq. 22.4): for any non-uniform block spectrum $\{\delta_k\}$ ($\sum\delta_k = A$), every fast block ($\delta_k \le \frac{1}{48} R$) averages out with total all-scale Magnus error $\le \frac32 A$, isolating sub-cycle dynamics strictly to slow blocks ($\delta_k > \frac{1}{48} R$).
2. **Unconditional elimination of ALL $\le 2$-switch (3-epoch oblique!) sub-cycle windows down to $r_r = \varepsilon$ (`Theorem 22.1 [PROVED]`):** Strictly extending `refs/carbon-notes.md` Theorem 22.3 from $\le 1$ switch (2 epochs) to **$\le 2$ switches (3 consecutive epochs at arbitrary wavevectors $N_1, N_2, N_3 \in \mathbb Z^2\setminus\{0\}$, arbitrary non-monotone profiles, zero Lipschitz cap $\eta \to 0^+$, and zero angle lower bound $s_{13} \to 0^+$!)**, we resolve the singular nearly-parallel 3-angle alignment regime ($s_{13} = |\sin\theta_{13}| \to 0$) by interpolating two complementary bounds — a direct $\Phi_{23}$ dyadic level-balancing bound $O(\sqrt{s_{13} A_1 A_3})$ (Bound A) and a fundamental-domain 1D circle-degree fiber bound $O(A_1 A_3(1 + \log^+\frac{1}{A_3}) + \frac{A_1 A_2}{s_{13}})$ (Bound B) — cancelling $s_{13}^{1/3}\cdot s_{13}^{-1/3} \equiv 1$ identically to obtain the sublinear-exponent bound $O(\delta^2(1 + \log\frac{1}{\delta}) + \delta^{4/3})$ (eq. 22.1) and the unconditional all-scale bound $\iint m_{\mathrm{trans+\bullet}}^{\mathrm{sw}\le 2}\,d\mu \le 3.4\times 10^6 A$ (eq. 22.2). In particular, **100% of single-cycle sub-cycle resets ($R < 48\delta_k$ down to $\varepsilon$) of every 3-angle cyclic flow are now unconditionally eliminated**; only genuine $\ge 3$-switch ($\ge 4$-epoch) folding cascades survive.
3. **High-switch ($\ge 3$-switch) 3-angle and 4-angle sub-cycle `(S1)` & $A_1$-mixing audit (`§22.3 [NUMERICAL]`):** Testing multi-scale steep non-monotone 2-angle vs 3-angle vs 4-angle cascades ($m_{\mathrm{sw}} = 23, 35$, $A = 2, 4$, sub-cycle $r_0 = 2\times 10^{-4} \ll \delta_{\mathrm{cycle}}$) finds no new folding mechanism defeating `(S1)` and no $o(L/\log L)$ mixing boost: $E_\varepsilon/(A(1 + \log L)) \in [0.048, 0.059]$ across all 2-, 3-, and 4-angle families (with 3- and 4-angle $H^{-1}$ mixing drops $\le 0.134$, comparable to 2-angle $V + H$).

---

### 22.1 Unconditional All-Scale $\le 2$-Switch (3-Epoch Oblique) Straight-Shear Theorem [PROVED — 2026-11-27 05:06 EST]

**Theorem 22.1 (Angle-, frequency-, and $\eta$-free 3-epoch oblique straight-shear bound and $\le 2$-switch dyadic summation).** *Let $\varepsilon \in (0, \frac{1}{16})$, $\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$, and $\mu$ be any Borel probability measure on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$.*
1. *(Three-epoch oblique straight-shear window — zero angle lower bound, zero Lipschitz cap)* *Let $I = [a, d] \subset [0, 1]$ ($a \le b \le c \le d$) and suppose a smooth divergence-free flow $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ has the form $b(t, z) = \bar b(t) + g_i(t, N_i\cdot z)\,e_i$ on $E_i$ ($E_1 = [a, b]$, $E_2 = [b, c]$, $E_3 = [c, d]$), where $N_1, N_2, N_3 \in \mathbb Z^2\setminus\{0\}$ are arbitrary wavevectors, $e_i := N_i^\perp/|N_i|$, and $g_i \in C^\infty(E_i\times\mathbb T; \mathbb R)$ are arbitrary smooth profiles of costs $A_i := \operatorname{cost}(b|_{E_i})$ with total cost $\delta := A_1 + A_2 + A_3 \in (0, 1]$. Then:*
   - *(a)* *Every pair $(u, v) \in \mathbb T^2\times\mathbb T^2$ has **at most two** completed resets $I_r = [\tau_r^\bullet, \tau_{r+1}^\bullet] \subset [a, d]$ counted in $m_{\mathrm{trans+\bullet}}(b; u, v)$ (and at most one spanning reset $a \le \tau_r^\bullet < b < c < \tau_{r+1}^\bullet \le d$);*
   - *(b)* *Unconditionally across all $N_1, N_2, N_3 \in \mathbb Z^2\setminus\{0\}$ (including $s_{13} := |\sin\angle(e_1, e_3)| \to 0^+$), all smooth non-monotone profiles $g_1, g_2, g_3$ (no Lipschitz cap), and all $\varepsilon \in (0, \frac{1}{16})$:*
     $$
     \mu\Big(\big\{(u, v) : \exists\, r \text{ counted in } m_{\mathrm{trans+\bullet}}(b; u, v) \text{ with } I_r \subset [a, d]\big\}\Big)
     \ \le\ 248{,}400\,\delta^2\left(1 + \log\frac{1}{\delta}\right) \;+\; 750\,\delta^{4/3}.
     \tag{22.1}
     $$
2. *(Dyadic cost-time summation across all $\le 2$-switch straight-shear windows)* *Let $b(t, z) = \bar b(t) + g(t, N(t)\cdot z)\,e(t)$ be any smooth divergence-free flow of cost $A \ge 0$ with piecewise-constant wavevector $N(t) \in \mathbb Z^2\setminus\{0\}$, and let $m_{\mathrm{trans+\bullet}}^{\mathrm{sw}\le 2}(b; u, v)$ count all completed resets that either cross an integer cost-block boundary $T_k$ or whose assigned cell $I_{k, m, j}^{(\sigma)}$ in the shifted two-grid cost-time partition (Theorem 18.1 Step 1) contains at most two direction switches in its interior (at most three consecutive unidirectional shear epochs). Then unconditionally:*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{\mathrm{sw}\le 2}(b; u, v)\,d\mu(u, v) \ \le\ 3.4\times 10^6\,A.
   \tag{22.2}
   $$
   *In particular, for every 3-angle cyclic flow ($e_1 \to e_2 \to e_3 \to e_1 \to \cdots$), 100% of resets completed within a single 3-angle cycle at any sub-cycle fine scale $R < 48\delta_k$ down to $\varepsilon$ are unconditionally bounded by (22.2).*

*Proof.*
**Part 1.** Pass to the comoving frame ($\bar b \equiv 0$, preserving all costs and reset times identically). As in `refs/carbon-notes.md` Theorem 22.3(1)(a), no completed reset $I_r$ can lie strictly inside a unidirectional epoch $E_1, E_2$, or $E_3$; hence every completed reset $I_r \subset [a, d]$ contains $b$ or $c$ in its open interior $(\tau_r^\bullet, \tau_{r+1}^\bullet)$. By pairwise disjointness of $(\tau_r^\bullet, \tau_{r+1}^\bullet)$ across $r$, each $(u, v)$ has at most $2$ completed resets in $[a, d]$ and at most $1$ spanning reset $a \le \tau_r^\bullet < b < c < \tau_{r+1}^\bullet \le d$, proving *(a)*.

For *(b)*, if $\det(N_1, N_2) = 0$ or $\det(N_2, N_3) = 0$, then $[a, d]$ has at most $1$ direction switch and `refs/carbon-notes.md` Theorem 22.3(1) directly yields $\le 648\,\delta^2(1 + \log\frac{1}{\delta})$ (note the same proof applies verbatim to $\bullet = \mathrm{ts}$ since Trigger 3$^{\mathrm{ts}}$ is dominated by Trigger 3$^{\mathrm{end}}$). Thus assume $D_{12} := |\det(N_1, N_2)| \ge 1$ and $D_{23} := |\det(N_2, N_3)| \ge 1$ (with $A_1, A_2, A_3 > 0$, otherwise $\le 1$ switch). Resets contained in $[a, c]$ or $[b, d]$ have combined $\mu$-measure $\le 648 A_1 A_2(1 + \log^+\frac{1}{18 A_2}) + 648 A_2 A_3(1 + \log^+\frac{1}{18 A_3})$ by `refs/carbon-notes.md` Theorem 22.3(1). It remains to bound pairs $(u, v)$ with a **spanning reset** $a \le \tau_r^\bullet < b < c < \tau_{r+1}^\bullet \le d$.

Set $z_b := X_{b, a}(X_a u) \in \mathbb T^2$ (note $(X_{b, a}\circ X_a)_\#\mu_1 \le \mathrm{Leb}_{\mathbb T^2}$), $G_2(s) := \int_b^c g_2(t, s)\,dt$, and define $\xi_1(z) := N_1\cdot z \bmod 1$, $\xi_2(z) := N_2\cdot z \bmod 1$, and $\xi_3(z) := N_3\cdot X_{c, b}(z) \bmod 1 = N_3\cdot z + (N_3\cdot e_2)\,G_2(N_2\cdot z) \bmod 1$. Both $\Phi_{12}(z) := (\xi_1(z), \xi_2(z))$ ($D_{12}$-sheeted linear cover) and $\Phi_{23}(z) := (\xi_2(z), \xi_3(z))$ (fiber translation of the $D_{23}$-sheeted cover) push $\mathrm{Leb}_{\mathbb T^2}$ forward identically to $\mathrm{Leb}_{\mathbb T\times\mathbb T}$. Because $N_i\cdot e_i = 0$, $N_1\cdot X_t u \equiv \xi_1(z_b)$ on $E_1$, $N_2\cdot X_t u \equiv \xi_2(z_b)$ on $E_2$, and $N_3\cdot X_t u \equiv \xi_3(z_b)$ on $E_3$ (mod $1$). Set $w_i(\xi) := \int_{E_i}|\partial_s g_i(t, \xi)|\,dt$ ($\|w_i\|_{L^1(\mathbb T)} = A_i/|N_i|$) and $U_i(\xi) := |N_i|\,M_{\mathbb T} w_i(\xi)$ (obeying $|\{U_i > \lambda\}| \le \min(1, \frac{3 A_i}{\lambda})$ by Vitali 3-covering on $\mathbb T$, $|G_2'(s)| \le w_2(s) \le U_2(s)/|N_2|$, and the wraparound-free bound $\int_{\xi - H}^{\xi + H} w_i(y)\,dy \le 4 H\,M_{\mathbb T} w_i(\xi)$ for every $H > 0$, since $\lceil 2 H\rceil \le 4 H$ for $H > \frac12$ and $\int_{\mathbb T} w_i \le M_{\mathbb T} w_i(\xi)$).

Put $\Delta(t) := \widehat X_t v - \widehat X_t u$ on $[\tau_r^\bullet, \tau_{r+1}^\bullet]$ ($|\Delta(\tau_r^\bullet)| = r_r < \frac18$), $\rho_1 := \max_{[\tau_r^\bullet, b]}|\Delta(s) - \Delta(\tau_r^\bullet)|$, $\rho_2 := \max_{[b, c]}|\Delta(s) - \Delta(b)|$, and $\rho_3 := \max_{[c, \tau_{r+1}^\bullet]}|\Delta(s) - \Delta(c)|$. Writing $K_1(\xi_1) := 1 + 2 U_1(\xi_1)$, the exact 1-periodicity maximal bound gives $\rho_1 \le 2 r_r U_1(\xi_1)$, $|\Delta(b)| \le K_1(\xi_1) r_r$, $\rho_2 \le 2 K_1(\xi_1) r_r U_2(\xi_2)$, $|\Delta(c)| \le |\Delta(b)| + \rho_2$, and $\rho_3 \le 2|\Delta(c)| U_3(\xi_3)$. Split spanning resets into three exhaustive subcases at $z_b$:

- **Subcase 1A ($U_1(\xi_1) \ge \frac{1}{24}$ and $U_2(\xi_2) \ge \frac{1}{48 K_1(\xi_1)}$):** Since $K_1 \le 26 U_1$ for $U_1 \ge \frac{1}{24}$, $\Phi_{12\#}\mathrm{Leb} = \mathrm{Leb}$ and layer-cake integration over $U_1 \ge \frac{1}{24}$ (with $\Lambda_* := \max(\frac{1}{24}, \frac{1}{3744 A_2})$) give $\mu(\text{1A}) \le \int_{\{U_1 \ge \frac{1}{24}\}} \min(1, 3744 A_2 U_1)\,d\xi_1 \le 11{,}232\,A_1 A_2(1 + \log^+\frac{1}{156 A_2})$.
- **Subcase 1B ($U_1(\xi_1) < \frac{1}{24}$, $U_2(\xi_2) \ge \frac{1}{24}$, and $U_3(\xi_3) \ge \frac{1}{48(1 + 2 U_2(\xi_2))}$):** Identically via $\Phi_{23\#}\mathrm{Leb} = \mathrm{Leb}$, $\mu(\text{1B}) \le 11{,}232\,A_2 A_3(1 + \log^+\frac{1}{156 A_3})$.
- **Elimination of remaining $U_1 < \frac{1}{24}$ cases:**
  - If $U_1 < \frac{1}{24}$ and $U_2 < \frac{1}{24}$, then $\rho_1 < \frac{1}{12} r_r$ and $\rho_2 < 2\cdot\frac{13}{12}\cdot\frac{1}{24} r_r < \frac{1}{10} r_r$, so $|\Delta(s)| < \frac65 r_r < \frac32 r_r$ on $[\tau_r^\bullet, c]$; hence at $\omega = e_3$, both Trigger 1 ($< 2 r_r$) and Trigger 3$_\bullet$ ($\phi_{\mathrm{ramp}} \equiv 0$) fail on $[\tau_r^\bullet, c]$, while $E_3$ contributes zero to $\omega = e_3$, a contradiction.
  - If $U_1 < \frac{1}{24}$, $U_2 \ge \frac{1}{24}$, and $U_3 < \frac{1}{48(1 + 2 U_2)}$, then on $E_1$, $|\Delta(s)| < \frac{13}{12} r_r < \frac32 r_r$ ($\phi_{\mathrm{ramp}} \equiv 0$), $E_2$ contributes zero to $\omega = e_2$, and on $E_3$, $\rho_3 < 2\cdot\frac{13}{12}(1 + 2 U_2)\frac{r_r}{48(1 + 2 U_2)} < \frac{1}{20} r_r$, so $|\Delta_\perp^{(e_2)}| < 1.14 r_r < 2 r_r$ on $[\tau_r^\bullet, \tau_{r+1}^\bullet]$; hence Trigger 3$_\bullet$ must fire at $\omega = e_2$ on $E_3$, which by `refs/carbon-notes.md` eq. (22.6)'s Tonelli estimate (`with \rho_3 < \frac12 r_r`) forces $U_3(\xi_3) \ge \frac{1}{12} > \frac{1}{48(1 + 2 U_2)}$, a contradiction.
- **Subcase 1C' ($U_1(\xi_1) \ge \frac{1}{24}$ and $U_2(\xi_2) < \frac{1}{48 K_1(\xi_1)}$):** Then $\rho_2 < \frac{1}{24} r_r$ and $|\Delta(c)| < 2 K_1(\xi_1) r_r$. Test $\omega = e_1$: $E_1$ contributes zero; on $E_2$, $|\Delta_\perp^{(e_1)}(c)| < \frac{25}{24} r_r$ and Tonelli bounds the Trigger-3 integral at $\omega = e_1$ on $E_2$ by $4 U_2(\xi_2) < \frac{1}{12} < \frac16$ (less than half of Trigger 3$_{\mathrm{weak}}$'s $\frac13$ threshold and Trigger 3$^{\mathrm{end}/\mathrm{ts}}$'s $1$ threshold). Thus $E_3$ must fire $\omega = e_1$ (either $|\Delta_\perp^{(e_1)}(t_1) - \Delta_\perp^{(e_1)}(c)| \ge \frac{23}{24} r_r$ or Trigger-3 integral on $E_3$ $\ge \frac16$). Put $s_{ij} := |\sin\angle(e_i, e_j)|$ and $c_{13} := |\cos\angle(e_1, e_3)|$. If $s_{13} = 0$, $E_3$ contributes zero to $\omega = e_1$, contradiction; thus $s_{13} > 0$ ($D_{13} := |\det(N_1, N_3)| \ge 1$).
  - If Trigger 1 fires at $\omega = e_1$ on $E_3$, then $\frac{23}{24} r_r \le s_{13}\rho_3 \le 4 s_{13} K_1 r_r U_3(\xi_3)$, giving $s_{13} U_3(\xi_3) \ge \frac{23}{96 K_1} > \frac{1}{480 K_1}$.
  - If Trigger 3$_\bullet$ fires at $\omega = e_1$ on $[c, t_1] \subset E_3$, put $M_* := \sup_{s \in [c, t_1]}|\Delta_\parallel^{(e_1)}(s)|$. If $M_* \ge \frac{4 K_1}{s_{13}} r_r$, then $\rho_3 \ge M_* - 2 K_1 r_r \ge \frac{2 K_1}{s_{13}} r_r$, so $4 K_1 r_r U_3 \ge \rho_3$ gives $s_{13} U_3 \ge \frac12 > \frac{1}{480 K_1}$. If $M_* < \frac{4 K_1}{s_{13}} r_r$, set $H_3 := |N_3|(\frac12 r_r + s_{13}(M_* + \frac14 r_r)) \le 5 K_1 |N_3| r_r$. Since $N_3\cdot X_s u \equiv \xi_3$ on $E_3$, writing $g_3(s, N_3\cdot q_v) - g_3(s, N_3\cdot q_u) = \int_0^{|\Delta_\parallel|} (N_3\cdot e_1)\partial_\zeta g_3(s, \xi_3 + (\hat\eta + \xi)(N_3\cdot e_1) + \sigma(N_3\cdot e_1^\perp))\,d\xi$, substituting $\tilde\xi = \hat\eta + \xi$, and integrating first in $\sigma$ (when $c_{13} \ge \frac12$, $|N_3\cdot e_1^\perp| \ge \frac12|N_3|$) or first in $\tilde\xi$ (when $c_{13} < \frac12$, $s_{13} > \frac{\sqrt{3}}{2}$, $|\Delta_\parallel| + \frac12 r_r \ge 2 r_r$), Tonelli over $s \in [c, t_1]$ with the wraparound-free bound $\int_{\xi_3 - H_3}^{\xi_3 + H_3} w_3 \le 4 H_3 M_{\mathbb T} w_3(\xi_3)$ yields $\frac16 \le \frac{4 s_{13}}{r_r}\cdot 4 H_3 M_{\mathbb T} w_3(\xi_3) \le 80 K_1 s_{13} U_3(\xi_3)$, i.e. $s_{13} U_3(\xi_3) \ge \frac{1}{480 K_1(\xi_1)}$ in all cases.

We now bound $\mu(\text{1C'})$ in two complementary ways and interpolate:
- **Bound A (exact $\Phi_{23}$ pushforward + dyadic balancing, uniform in $s_{13} \to 0^+$):** Decompose $\{U_1 \ge \frac{1}{24}\}$ into dyadic levels $E_{1, j} := \{U_1(\xi_1) \in [2^j, 2^{j+1})\}$ ($j \ge -5$, $2^j \ge \frac{1}{32}$), on which $|E_{1, j}| \le 3 A_1 2^{-j}$ and $K_1 < 36\cdot 2^j$, so $s_{13} U_3(\xi_3) \ge \frac{1}{17{,}280\cdot 2^j}$ defines $E_{3, j}$ with $|E_{3, j}| \le 51{,}840\,s_{13}\,2^j A_3$. Using $\Phi_{23\#}\mathrm{Leb} = \mathrm{Leb}$ and $\sum_{j \in \mathbb Z} \min(X 2^{-j}, Y 2^j) \le 4\sqrt{X Y}$ yields $\mu(\text{1C'}) \le 4\sqrt{3\cdot 51{,}840}\,\sqrt{s_{13} A_1 A_3} < 1578\,\sqrt{s_{13} A_1 A_3}$.
- **Bound B (fundamental-domain 1D degree bound):** Set $\tau_2 := \min(\frac{1}{48}, \frac{s_{13}}{2 s_{12} s_{23}})$. The part with $U_2(\xi_2) \ge \tau_2$ has measure $\le 72 A_1\cdot\frac{3 A_2}{\tau_2} \le \frac{10{,}368 A_1 A_2}{s_{13}}$ via $\Phi_{12\#}\mathrm{Leb} = \mathrm{Leb}$. On the complementary set $G_{\mathrm{good}} := \{U_2 < \tau_2\}$, write $N_3 = \alpha N_1 + \beta N_2$ ($\beta = \frac{\det(N_1, N_3)}{\det(N_1, N_2)}$, $|\beta| = \frac{|N_3| s_{13}}{|N_2| s_{12}} > 0$). Lifting the $\mathbb Z^2$-periodic indicator $F(z) := \mathbf 1_{E_1}(\xi_1)\mathbf 1_{G_{\mathrm{good}}}(\xi_2)\mathbf 1_{E_3(\xi_1)}(\xi_3)$ via the linear bijection $L(z) = (y_1, y_2) = (N_1\cdot z, N_2\cdot z)$ on $\mathbb R^2$ gives $\iint_{\mathbb T^2} F(z)\,dz = \lim_{K\to\infty}\frac{1}{(2 R)^2}\iint_{[-R, R]^2} \mathbf 1_{E_1}(y_1)\mathbf 1_{G_{\mathrm{good}}}(y_2)\mathbf 1_{E_3(y_1)}(\widehat T_{y_1}(y_2) \bmod 1)\,dy_2\,dy_1$ with $R := K D_{12} \in \mathbb Z$ (so $2 R\beta \in \mathbb Z$) and $\widehat T_{y_1}(y_2) := \alpha y_1 + \beta y_2 + (N_3\cdot e_2) G_2(y_2)$. On $G_{\mathrm{good}}$, $|(N_3\cdot e_2) G_2'(y_2)| \le \frac{|N_3| s_{23}}{|N_2|}\tau_2 \le \frac12|\beta|$, so $|\widehat T_{y_1}'(y_2)| \ge \frac12|\beta|$ with constant sign $\operatorname{sgn}(\beta)$ on $G_{\mathrm{good}}$. Assuming WLOG $\beta > 0$, topological degree on $[-R, R]/(2 R\mathbb Z)$ gives $N_+(y) - N_-(y) = 2 R\beta$ for a.e. $y \in \mathbb T$, whence
  $$
  \int_{-R}^R \mathbf 1_{G_{\mathrm{good}}}(y_2)\,\mathbf 1_{E_3(y_1)}(\widehat T_{y_1}(y_2) \bmod 1)\,dy_2
  \ \le\ \frac{2}{\beta}\left(2 R\beta\,|E_3(y_1)| + \int_{-R}^R |(N_3\cdot e_2) G_2'(y_2)|\,dy_2\right)
  \ =\ 4 R\,|E_3(y_1)| + 4 R\,\frac{s_{12} s_{23}}{s_{13}}\,A_2.
  $$
  Dividing by $2 R$, integrating over $y_1 \in [-R, R]$ (layer-cake over $U_1 \ge \frac{1}{24}$ with $E_3(y_1) = \{s_{13} U_3 \ge \frac{1}{480 K_1(y_1)}\}$ gives $2\int_{E_1}|E_3(y_1)|\,dy_1 \le 224{,}640\,s_{13} A_1 A_3(1 + \log^+\frac{1}{1560 s_{13} A_3}) \le 224{,}640\,A_1 A_3(1 + \log^+\frac{1}{1560 A_3})$ since $x(B + \log\frac{1}{x})$ increases on $(0, 1]$ for $B \ge 1$), and adding the $U_2 \ge \tau_2$ part yields $\mu(\text{1C'}) \le 224{,}640\,A_1 A_3(1 + \log^+\frac{1}{1560 A_3}) + \frac{10{,}512 A_1 A_2}{s_{13}}$.
- **Angle-free interpolation:** Using $\min(X, Y + Z) \le Y + X^{2/3} Z^{1/3}$ on Bound A and Bound B cancels $s_{13}^{1/3}\cdot s_{13}^{-1/3} \equiv 1$ identically:
  $$
  X^{2/3} Z^{1/3} \ =\ 1578^{2/3}\,10{,}512^{1/3}\,A_1^{2/3} A_2^{1/3} A_3^{1/3} \ \le\ 3000\,A_1^{2/3} A_2^{1/3} A_3^{1/3} \ \le\ 750\,\delta^{4/3}
  $$
  (by weighted AM-GM: $A_1^{2/3} A_2^{1/3} A_3^{1/3} \le \frac14\delta^{4/3}$). Adding $[a, c]$, $[b, d]$, Subcases 1A, 1B, and 1C' (using $2(648 + 11{,}232) + 224{,}640 = 248{,}400$ and $A_i A_j(1 + \log^+\frac{1}{c A_j}) \le \delta^2(1 + \log\frac{1}{\delta})$ for $c \ge 1, \delta \le 1$) proves (22.1).

**Part 2.** Apply the shifted two-grid cost-time partition $\{I_{k, m, j}^{(\sigma)}\}$ of Theorem 18.1 Step 1 ($K = \lceil A\rceil$, block costs $A_k \in (0, 1]$ summing to $A$, $\delta_{k, m} = 2^{-m} A_k$, $< 2\cdot 2^m$ cells at each $m \ge 0$ across $\sigma \in \{0, 1\}$). Fewer than $A$ resets cross interior block boundaries $T_k$. Each remaining reset counted in $m_{\mathrm{trans+\bullet}}^{\mathrm{sw}\le 2}$ trims to a completed reset inside its assigned cell $I_{k, m, j}^{(\sigma)}$ (at most $2$ resets per pair per cell by Part 1(a)). Summing $2\cdot(248{,}400\,\delta_{k, m}^2(1 + \log\frac{1}{\delta_{k, m}}) + 750\,\delta_{k, m}^{4/3})$ over all cells (using $A_k^2(1 + \log\frac{1}{A_k}) \le A_k$, $A_k^{4/3} \le A_k$, $\sum_{m=0}^\infty 2^{-m}(1 + m\ln 2) = 2 + 2\ln 2 < 3.39$, and $\sum_{m=0}^\infty 2^{-m/3} < 4.85$) yields $< A + \sum_{k=1}^K (4\cdot 248{,}400\cdot 3.39 + 4\cdot 750\cdot 4.85) A_k < 3.4\times 10^6 A$, proving (22.2). $\square$

---

### 22.2 Sub-Cycle Magnus Non-Averaging Obstruction & Adaptive Per-Block Magnus Decomposition [PROVED — 2026-11-27 05:06 EST]

**Theorem 22.2 (Sharp Magnus Error Lower Bound at Sub-Cycle Scales and Adaptive Non-Uniform Block-Averaging Decomposition).**
1. *(Exact two-sided Magnus sandwich and sub-cycle averaging obstruction)* *For every $\delta \in (0, \frac12]$, let $b_\delta$ be the 3-angle straight-shear cycle on $[0, 1]\times\mathbb T^2$ of total cost $\delta = 12 a$ ($a := \frac{\delta}{12}$) given by $E_1 = [0, \frac13]$ ($N_1 = (0, 1)$, $g_1(y) = 3 a\sin(2\pi y)$), $E_2 = [\frac13, \frac23]$ ($N_2 = (1, -1)$, $g_2(s) = \frac{3 a}{\sqrt{2}}\sin(2\pi s)$), and $E_3 = [\frac23, 1]$ ($N_3 = (1, 0)$, $g_3(x) = 3 a\sin(2\pi x)$). Then its blockwise Magnus error $E_J(z) = \Delta_J(z) - \bar B_J(z)$ satisfies*
   $$
   \frac{1}{72\pi}\,\delta^2 \ \le\ \|E_{J, 1}\|_{L^1(\mathbb T^2)} \ \le\ \|E_J\|_{L^1(\mathbb T^2; |\cdot|_2)} \ \le\ \frac14\,\delta^2.
   \tag{22.3}
   $$
   *In particular, $\|E_J\|_{L^1}/(R\delta) \ge \frac{1}{72\pi}\frac{\delta}{R} \to \infty$ as $R/\delta \to 0^+$, proving that blockwise Magnus averaging cannot absorb sub-cycle fine scales $R \ll \delta$ into an $O(\delta)$ error.*
2. *(Adaptive Per-Block Magnus Decomposition — removes uniform $\delta_{\max}$ from Theorem 21.2(2))* *Let $b(t, z) = g(t, z\cdot n(t))\,e(t)$ be any smooth mean-zero time-varying straight-shear flow on $[0, 1]\times\mathbb T^2$ of cost $A$ with **any** partition $[0, 1] = \bigsqcup_{k=1}^N J_k$ into blocks $J_k = [s_{k-1}, s_k]$ of arbitrary non-uniform costs $\delta_k := \operatorname{cost}(b|_{J_k})$ ($\sum_{k=1}^N \delta_k = A$). For each dyadic scale $R = 2^{-n} \le \frac14$, split block indices into **fast blocks** $\mathcal F(R) := \{k : \delta_k \le \frac{1}{48} R\}$ and **slow blocks** $\mathcal S(R) := \{k : \delta_k > \frac{1}{48} R\}$. Then for all $\bullet \in \{\mathrm{weak}, \mathrm{end}, \mathrm{ts}\}$, every completed reset $I_r$ in shell $r_r \in [\frac16 R, \frac13 R)$ satisfies at least one of:*
   - *(i) Fast-block Magnus error ($m_{\mathrm{trans+\bullet}}^{\mathrm{fast-Mag}}$):* $\sum_{k \in \mathcal K_r \cap \mathcal F(R)}(|E_{J_k}(u)|_2 + |E_{J_k}(v)|_2) \ge \frac{1}{12} r_r$;
   - *(ii) Fast-block steady averages:* $\sum_{k \in \mathcal K_r \cap \mathcal F(R)}|\bar B_{J_k}(X_{s_{k-1}} v) - \bar B_{J_k}(X_{s_{k-1}} u)|_2 \ge \frac{1}{12} r_r$;
   - *(iii) Slow-block driven:* $\sum_{k \in \mathcal S(R)}\int_{[\tau_r^\bullet, t_*]\cap J_k}|b(t, X_t v) - b(t, X_t u)|_2\,dt \ge \frac{1}{12} r_r$.

   *Summed across **all** dyadic scales $R = 2^{-n} \le \frac14$ simultaneously (with zero uniform $\delta_{\max}$ assumption),*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{trans+\bullet}}^{\mathrm{fast-Mag}}(b; u, v)\,d\mu(u, v) \ \le\ \frac32\,A.
   \tag{22.4}
   $$

*Proof.*
**Part 1.** Direct composition gives $x_1 = x_0 + a\sin(2\pi y_0)$, $y_1 = y_0$, $s_1 = x_0 - y_0 + a\sin(2\pi y_0)$, and $x_3 = x_2 = x_1 + \frac{a}{2}\sin(2\pi s_1)$, while $\bar B_{J, 1}(x_0, y_0) = a\sin(2\pi y_0) + \frac{a}{2}\sin(2\pi(x_0 - y_0))$. Thus $E_{J, 1}(x_0, y_0) = \frac{a}{2}(\sin(2\pi(x_0 - y_0) + 2\pi a\sin(2\pi y_0)) - \sin(2\pi(x_0 - y_0)))$. Using $|\sin(u + h) - \sin u - h\cos u| \le \frac12 h^2$, integrating over $\mathbb T^2$ ($\iint |\cos(2\pi(x_0 - y_0))|\,|\sin(2\pi y_0)| = \frac{4}{\pi^2}$, $\iint\sin^2(2\pi y_0) = \frac12$) gives $\|E_{J, 1}\|_{L^1} \ge \frac{4}{\pi} a^2 - \frac{\pi^2}{2} a^3$. For $\delta = 12 a \le \frac12$ ($a \le \frac{1}{24}$), $\frac{\pi^2}{2} a < 0.21 < \frac{2}{\pi}$, giving $\|E_{J, 1}\|_{L^1} \ge \frac{2}{\pi} a^2 = \frac{1}{72\pi}\delta^2$; the upper bound is (21.7).

**Part 2.** On $[\tau_r^\bullet, t_*]$ in shell $R$, at most two partial boundary blocks belong to $\mathcal F(R)$, contributing together $\le \frac{2}{48} R \le \frac14 r_r$ to $|w(t_*) - w(\tau_r^\bullet)|_2 \ge \frac12 r_r$. Thus the slow blocks $\mathcal S(R)$ plus strictly interior fast blocks $\mathcal K_r \cap \mathcal F(R)$ carry $\ge \frac14 r_r$, forcing at least one of (i)–(iii) at threshold $\frac{1}{12} r_r \ge \frac{1}{72} R$. Summing (i) over all $n \ge 2$ via (21.7) and $\sum_{2^{-n} \ge 48\delta_k} 2^n < \frac{1}{24\delta_k}$ yields $\sum_{k=1}^N 72\cdot\frac{1}{24\delta_k}\cdot\frac{\delta_k^2}{2} = \frac32 A$, proving (22.4). $\square$

---

### 22.3 Numerical Verification & High-Switch Sub-Cycle 3/4-Angle `(S1)` and $A_1$-Mixing Audit [NUMERICAL — 2026-11-27 05:06 EST]

Verified in `scripts/test_sec22_three_angle_subcycle.c` (`clang -O2 -Wall -Wextra -Werror -lm`, zero warnings, 4/4 `PASS` in `< 2 s`):
1. **`Test 1` (Theorem 22.1 non-vacuous 3-epoch oblique reset bound across $\eta \to 0^+$, $s_{13} \to 0$, and $\delta$-scaling):** On $220\times 220$ grids with smooth plateau-steps of razor-thin ramp $\eta \in \{0.008, 0.002, 0.0005\}$ ($16\times$ thinning) along $(0^\circ, 45^\circ, 90^\circ)$ ($\delta = 0.24$), reset measure remained $\eta$-independent (`mu = 0.00091, 0.00126, 0.00079`, `max_res = 1 <= 2`, `mu/UB <= 3.62e-8`); on the nearly parallel 3-angle configuration $N_1 = (0, 1), N_2 = (1, 0), N_3 = (1, 16)$ ($s_{13} = 0.0624$) with an alignment wave in $E_2$, `max_res = 1 <= 2`, `mu = 0.00052`, `mu/UB = 8.63e-9`; and across $\delta = 0.24, 0.12, 0.06$, `mu = 0.00060, 0.00031, 0.00012` (`max_res = 1 <= 2`, `mu/UB <= 3.62e-8`) (`PASS`).
2. **`Test 2` (Theorem 22.2(1) sharp Magnus sandwich & sub-cycle blowup):** Across $\delta \in \{0.24, 0.12, 0.06\}$, $\|E_{J, 1}\|_{L^1}/\delta^2 = 0.00884$ (matching $\frac{1}{36\pi} = 0.0088419$ to 5 digits, $\ge \frac{1}{72\pi} = 0.00442$) and $\|E_J\|_{L^1}/\delta^2 = 0.02352 \le 0.25$, while $\|E_J\|_{L^1}/(R\delta)$ crosses from $0.00067 \ll 1$ at $R = 48\delta$ to $2.048 \gg 1$ at $R = \delta/64$ (`PASS`).
3. **`Test 3` (Theorem 22.2(2) adaptive non-uniform block Magnus sum):** Across a 10-block cost spectrum spanning $4$ orders of magnitude ($\delta_k \in [2\times 10^{-4}, 0.40]$, $A = 1.0$), all-scale fast-block Magnus sum $= 0.0031 \le 1.5 A$ (`PASS`).
4. **`Test 4` (Adversarial high-switch sub-cycle 2-angle vs 3-angle vs 4-angle `(S1)` & $A_1$-mixing audit):** Across multi-scale steep non-monotone cascades at $m_{\mathrm{sw}} = 23, 35$ ($A = 2, 4$, $r_0 = 2\times 10^{-4} \ll \delta_{\mathrm{cycle}}$): 2-angle $V + H$ gave `E/(A*(1+log L)) = 0.0554` (`H^-1 drop = 0.0711`); 3-angle $(0, 90, 45)$ gave `0.0594` (`drop = 0.0682`) at $m_{\mathrm{sw}} = 23$ and `0.0509` (`drop = 0.1340`) at $m_{\mathrm{sw}} = 35$; 4-angle $(0, 90, 45, -45)$ gave `0.0530` (`drop = 0.0506`) and `0.0543` (`drop = 0.1289`) — confirming no new 3/4-angle folding mechanism defeating `(S1)` or mixing at cost $o(L/\log L)$ (`PASS`).

---

## 23. Summary of Results and Open Gaps (2026-11-27 05:06 EST)

| Goal (`SHARP-TARGET.md` / `brief.md`) | Main proved results in `research.md` | Sharpness / remaining gap |
|---|---|---|
| **Sharp Target: settle optimal rate ($\operatorname{cost} \ge c L/\log L$ vs $o(L/\log L)$ counterexample)** | **Section 22 — Sub-Cycle Multi-Angle ($\ge 3$) Straight Shears:** **Theorem 22.1** unconditionally eliminates **all $\le 2$-switch (3-epoch oblique) straight-shear windows** across all scales down to $\varepsilon$ with **zero angle lower bound ($s_{13} \to 0^+$), zero frequency cap, and zero Lipschitz cap ($\eta \to 0^+$)** ($\mu \le 248{,}400\,\delta^2(1 + \log\frac{1}{\delta}) + 750\,\delta^{4/3}$, eq. 22.1; dyadic sum $\iint m_{\mathrm{trans+\bullet}}^{\mathrm{sw}\le 2}\,d\mu \le 3.4\times 10^6 A$, eq. 22.2), strictly extending `Carbon` Theorem 22.3 from $1$ switch to $2$ switches and closing 100% of single-cycle sub-cycle resets of 3-angle cyclic flows. **Theorem 22.2** proves the exact two-sided Magnus sandwich $\frac{1}{72\pi}\delta^2 \le \|E_J\|_{L^1} \le \frac14\delta^2$ (eq. 22.3, rigorously establishing why blockwise Magnus averaging cannot absorb sub-cycle scales $R \ll \delta$) and upgrades Theorem 21.2(2) to an **adaptive non-uniform per-block Magnus decomposition** (all-scale fast-block Magnus sum $\le \frac32 A$, eq. 22.4). High-switch ($m_{\mathrm{sw}} = 23, 35$) 3- and 4-angle sub-cycle audits confirm `(S1)` (`E/(A*(1+log L)) <= 0.059`) with no anomalous mixing boost. **Section 21 (awaiting referee review):** Theorems 21.1–21.2 (rotating-frame isometry to pure $V + H$ for $BV$ angles, zero-angle-loss 2-direction reduction + unconditional sharp `(S1)` for all opposite-vorticity monotone 2-direction shears at any $\alpha \in (0, \frac{\pi}{2}]$, blockwise Magnus averaging, cone dispersion suppression, and uniform-rotation Hamiltonian radial trap). **Sections 11–20 (ALL verified `Correct` in `referee.md` Entries 24–35, with Entry 35's local fixes applied to §20):** Theorems 11.1–20.2. | Optimal rate remains open in $[\log L,\, L/\log L]$. Combining Neon §§18–22, Carbon §22, and Construct §18.1, `(H-COUPLE-WEAK/TS/END)` (hence `(S1)` and $\operatorname{cost}(b) \ge c L/\log L$) is now unconditionally reduced **solely** to **multi-switch ($\ge 3$ switches / $\ge 4$ consecutive epochs) non-monotone sub-cycle folding cascades** inside small dyadic cost-time cells (pure $V + H$ `(FIXED-TOY-2B)` on $\mathbb Z_N^2$ — `Construct`'s target — and its $\ge 3$-angle $\ge 4$-epoch multi-switch counterpart), together with the local tangential-derivative bridge from Theorem 20.1(3) to Theorem 20.2(2)(c) for completely general smooth flows. |
| **Prior General-Flow & Restricted-Class Results (verified `Correct` in `referee.md` Entries 1–33 & `second-referee-sec8.md`)** | **Section 8 (Theorems 8.4–8.5):** Unconditional $M(\varepsilon) \ge 10^{-15}\log\log(1/\varepsilon)$ and $\omega_*(R; 1) \le 4\cdot 10^8/\log\log R$ (independently confirmed `Correct` by both referees). **Sections 9–10:** Conditional $L^{1/4}/\sqrt{\log L}$, all-scales multi-band $O(\sqrt{m c L})$, and moving-disk no-go theorems. **Sections 1–7:** All verified `Correct` in Entries 1–17. | Intermediate-rate and restricted-class lines are closed per `SHARP-TARGET.md`; all active work targets the sharp $L/\log L$ rate (in either direction). |

---

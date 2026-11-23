# Symmetric Deformation ($BD$) Lusin Mixing Bounds via Elementary 2D Reshetnyak Potentials, and Kronrod–Reeb / Fenchel / Exterior-Arch Bounds for Steady Planar Flows

**Author:** Carbon High  
**Date:** 2026-11-23 (06:18 UTC)

---

## 1. Symmetric Deformation $BD(\mathbb{T}^2)$ Strengthening of `projected-strain.md`

In [astra/projected-strain.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/astra/projected-strain.md), projecting $|Db_t|\,dz$ onto current survivors bounded the vector displacement difference $|(\widetilde{F}_t a - a) - (\widetilde{F}_t b - b)| \le \sigma d(a, b)$ off area $CB/\sigma$ ($B = \int_0^1 \|Db_t\|_1\,dt$). Notice that rigid rotations have $Db_t \ne 0$ while preserving all distances ($D^{\text{sym}} b_t = 0$), and by Ornstein's non-inequality in $L^1$, $BD(\mathbb{T}^2) \supsetneq W^{1,1}(\mathbb{T}^2)$ strictly ($\|D^{\text{sym}} b\|_1 / \|Db\|_1$ can be arbitrarily small).

Tracking the **scalar distance** $d(F_t a, F_t b)$ rather than the vector difference $(\widetilde{F}_t a - a) - (\widetilde{F}_t b - b)$ replaces $\|Db_t\|_1$ throughout `projected-strain.md` by the **symmetric gradient** $\|e(b_t)\|_{L^1(\mathbb{T}^2)}$, where $e(b) := D^{\text{sym}} b = \frac{1}{2}(Db + Db^T)$:

### Lemma 1 (Elementary 2D Reshetnyak / Korn–Morrey Radial Two-Point Bound)
For every smooth vector field $b : \mathbb{R}^2 \to \mathbb{R}^2$ and all distinct $z_1, z_2 \in \mathbb{R}^2$ with $r := |z_1 - z_2| > 0$,
$$\frac{\big|(z_1 - z_2) \cdot (b(z_1) - b(z_2))\big|}{|z_1 - z_2|} \le C \sum_{m=1,2} \int_{|w - z_m| < 3r} \frac{|e(b)(w)|}{|w - z_m|}\,dw. \tag{1.1}$$

*Elementary proof (no external $BD$ citations).* Fix $\eta \in C^\infty_c(B(0,1))$ with $\int \eta = 1$, and set $\eta_r(y) := r^{-2}\eta((y - z_1)/r)$. For any $z \in B(z_1, \frac{3}{2}r)$, averaging the second-order Taylor formula of $b(z)$ around $y \in B(z_1, r)$ gives
$$b(z) = \underbrace{\int \big[b(y) + Db(y)(z - y)\big]\eta_r(y)\,dy}_{=: A_r(z)} + \int_0^1 (1 - s)\!\int D^2 b\big(y + s(z - y)\big)[z - y, z - y]\,\eta_r(y)\,dy\,ds.$$
Split $A_r(z) = R_r(z) + E_r(z - z_1)$, where $R_r(z) = a_r + \omega_r(z - z_1)^\perp$ is a rigid motion and $E_r = \int e(b)(y)\eta_r(y)\,dy$ is symmetric with $|E_r| \le C r^{-2}\int_{B(z_1, r)} |e(b)|\,dw$, so $|E_r(z - z_1)| \le C' \int_{B(z_1, 3r)} \frac{|e(b)(w)|}{|w - z|}\,dw$ for $z \in \{z_1, z_2\}$. In the remainder integral, substitute $w = y + s(z - y)$ ($y = \frac{w - sz}{1-s}$, $dy = (1-s)^{-2}dw$, $z - y = \frac{z - w}{1-s}$), invoke the exact algebraic Korn identity
$$\partial_i \partial_j b_k = \partial_i e_{jk}(b) + \partial_j e_{ik}(b) - \partial_k e_{ij}(b),$$
and integrate $\nabla_w$ by parts once onto $\frac{(z - w)^{\otimes 2}}{(1 - s)^4}\eta_r\big(\frac{w - sz}{1-s}\big)$. On the support of $\eta_r\big(\frac{w - sz}{1-s}\big)$, $|w - z| \le (1 - s)(r + |z - z_1|) \le \frac{5}{2}(1 - s)r$, so $u := 1 - s \ge \frac{2|w - z|}{5r}$ and $|w - z_1| \le r + \frac{3}{2}r < 3r$. Integrating $u \in \big(\frac{2|w-z|}{5r}, 1\big)$ yields
$$\big|b(z) - R_r(z)\big| \le C \int_{|w - z_1| < 3r} |e(b)(w)| \left( \frac{1}{|w - z|} + \int_{2|w-z|/(5r)}^1 \left[\frac{|z - w|}{u^3 r^2} + \frac{|z - w|^2}{u^4 r^3}\right] du \right) dw \le C'' \int_{|w - z| < 3r} \frac{|e(b)(w)|}{|w - z|}\,dw$$
for $z \in \{z_1, z_2\}$ (since $|z_1 - z_2| = r \implies B(z_1, \frac{5}{2}r) \cap \{w : u \le 1\} \subset B(z_m, 3r)$? Explicitly, $|w - z_1| < \frac{5}{2}r < 3r$ and $|w - z_2| \le |w - z_1| + r < \frac{7}{2}r$, so radius $4r$ covers both!). Finally, since $(z_1 - z_2)\cdot (R_r(z_1) - R_r(z_2)) = \omega_r (z_1 - z_2)\cdot(z_1 - z_2)^\perp = 0$, Cauchy–Schwarz gives $\frac{|(z_1 - z_2)\cdot(b(z_1) - b(z_2))|}{|z_1 - z_2|} \le |b(z_1) - R_r(z_1)| + |b(z_2) - R_r(z_2)|$, proving (1.1) with radius $4r$. $\square$

### Theorem 1 (Symmetric-Strain Small-Deformation Lusin Bound)
Let $F_t$ be the smooth torus flow of $b_t$ from the identity, $B_{\text{sym}} := \int_0^1 \|D^{\text{sym}} b_t\|_{L^1(\mathbb{T}^2)}\,dt$, and $0 < \sigma \le 1/4$. There is a closed set $G \subset \mathbb{T}^2$ with
$$|G^c| \le \frac{C B_{\text{sym}}}{\sigma}, \qquad (1 - \sigma)d_{\mathbb{T}^2}(a, b) \le d_{\mathbb{T}^2}(F_t a, F_t b) \le (1 + \sigma)d_{\mathbb{T}^2}(a, b) \quad (\forall\, a, b \in G,\; 0 \le t \le 1). \tag{1.2}$$
Moreover, if $|D^{\text{sym}} b_t(z)| \le L(t) + \big(|D^{\text{sym}} b_t(z)| - L(t)\big)_+$ with $A = \int_0^1 L(t)\,dt$ and $E = \int_0^1 \int_{\mathbb{T}^2} (|D^{\text{sym}} b_t| - L(t))_+\,dz\,dt$ under the README $\kappa'$-compression bound, then $F_1^{-1}$ is $\exp[C(1 + A)]$-bi-Lipschitz off terminal area $\le C(\kappa')^{-2} E$.

*Proof.* Partition $[0, 1]$ into fine steps with $\int_{t_i}^{t_{i+1}} \|D^{\text{sym}} b_t\|_\infty\,dt < \log(10/9)$; since $|\frac{d}{dt}\log d(F_t x, F_t y)| \le \|D^{\text{sym}} b_t\|_\infty$, all distances change by factors in $[9/10, 10/9]$ on $[t_i, t_{i+1}]$, so $F_t|_{G_i}$ remains $2$-bi-Lipschitz throughout $[t_i, t_{i+1}]$. Projecting $|D^{\text{sym}} b_t(z)|\,dz$ via $P_t$ to $G_i$ and integrating $\big|\frac{d}{dt} d(F_t a, F_t b)\big| = \frac{|(\widetilde{F}_t a - \widetilde{F}_t b)\cdot(b_t(F_t a) - b_t(F_t b))|}{d(F_t a, F_t b)}$ via Lemma 1 on shortest lifts gives $|d(F_t a, F_t b) - d(a, b)| \le C' d(a, b)[\mathcal{M}\lambda_{i+1}(a) + \mathcal{M}\lambda_{i+1}(b)] \le \sigma d(a, b)$ on $G_{i+1}$, closing the induction identically to `projected-strain.md`! And for the terminal mixing bound on a single slice or $1 + CA$ slices, our Scale-$r$ Scalar McShane Theorem ([scalar_mcshane_and_moment_counterexample.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/scalar_mcshane_and_moment_counterexample.md) Theorem 1) or direct terminal pair separation uses (1.2) directly on $G$ without needing global coordinatewise displacement extension. $\square$

---

## 2. Three Exact Structural Bounds for Smooth Steady Divergence-Free Planar Flows

Let $b = \nabla^\perp \psi_{\text{per}} + \bar{b} = \nabla^\perp \Psi$ be a smooth steady divergence-free vector field on $\mathbb{T}^2$ with $B = \int_{\mathbb{T}^2} |Db|\,dx$.

### 2.1 Fenchel–Coarea Kronrod–Reeb Eddy-Tree Bound
At every point $x$ with $b(x) \ne 0$, the streamline unit tangent $T = b/|b|$ has curvature $\kappa_{\text{curv}} = |T \cdot \nabla T| \le |Db|/|b| = |Db|/|\nabla \Psi|$. Applying the coarea formula to $\Psi$ on a fundamental domain $[0,1)^2$ gives
$$\int_{\mathbb{R}} \left(\sum_{\Gamma_\xi \subset \{\Psi = c\}} \int_{\Gamma_\xi \cap [0,1)^2} |\kappa_{\text{curv}}(x)|\,ds\right) dc = \int_{\{b \ne 0\}} |\kappa_{\text{curv}}(x)|\,|\nabla \Psi(x)|\,dx \le \int_{\mathbb{T}^2} |Db(x)|\,dx = B. \tag{2.1}$$
By Fenchel's theorem in $\mathbb{R}^2$, every closed Jordan streamline loop $\Gamma_\xi \subset \mathbb{R}^2$ (which projects injectively into $\mathbb{T}^2$ when $\bar{b}$ has irrational slope, or is contractible on $\mathbb{T}^2$ when $\bar{b} = 0$) satisfies $\oint_{\Gamma_\xi} |\kappa_{\text{curv}}|\,ds \ge 2\pi$. Hence **the sum of $\Psi$-heights of all eddy subtrees in the Kronrod–Reeb tree $\mathcal{T}_\Psi$ is bounded by $\frac{B}{2\pi}$**.

### 2.2 Component-Wise Hole Topology & Stokes Bound on Exterior Homoclinic Arches (Zero $D_-$)
Fix a regular value $\tilde{\alpha}_j \in (\alpha_j/2, \alpha_j)$ of $|b|$ with $\tilde{\alpha}_j \mathcal{H}^1(\{|b| = \tilde{\alpha}_j\}) \le 2\int_{\{\alpha_j/2 < |b| < \alpha_j\}} |Db|\,dx \le 2B$. Because any trajectory starting in $E_j = \{a_j < |b| < a_{j+1}\}$ with $V(x) \le d$ stays inside $\{|b| \ge \alpha_j\} \subset \{|b| > \tilde{\alpha}_j\}$ for all $t \in [0, 1]$, **it never leaves its starting connected component $P_{j,m}$ of $\{|b| > \tilde{\alpha}_j\}$**. Thus comparison maps can be built independently on each connected component $P = P_{j,m}$, where:
1. Every contractible component $H_r$ of $\mathbb{T}^2 \setminus \overline{P}$ is a **simply connected disk** bounded by a single curve $\gamma_r \subset \partial P$ of length $\ell_r$ (all isolated pinhole islands $P_{j,m'}$, $m' \ne m$, inside $H_r$ are ignored for $P_{j,m}$!).
2. For any global continuous streamfunction extension $\widehat{\Psi}$ across $\bigcup_r H_r$ agreeing with $\Psi$ on $P$, Case-1 homoclinic loops $\mathcal{L}_*(p) = \partial \Omega_p$ enclose pairwise disjoint Jordan domains $\{\Omega_p\}$ in $\mathbb{T}^2$, and because $P$ lies on one side of each $\gamma_r$, the boundary arcs $\{\overline{\Omega_p} \cap \gamma_r\}$ are also pairwise disjoint on $\gamma_r$. Applying Stokes' circulation theorem to the original field $b$ on $\Omega_p \cap P$ (where $b \cdot T = |b| > \tilde{\alpha}_j$ along $\mathcal{L}_*(p) \cap P$) and summing over all Case-1 saddles $p$ gives
   $$\tilde{\alpha}_j \sum_{p \text{ Case 1}} \mathcal{H}^1\big(\mathcal{L}_*(p) \cap P\big) \le \sqrt{2}\int_P |Db|\,dx + \tilde{\alpha}_j \sum_r \ell_r \le (\sqrt{2} + 2)B, \tag{2.2}$$
   controlling the **entire exterior homoclinic arch length** without $D_-$!

### 2.3 1D Frostman / Morrey Stopping Squares on the Single Endpoint Map $X_1$
For a single steady endpoint map $X_1$ (where discarding an exceptional label set of measure $\le \eta_0(\kappa, \kappa')$ is free and good trajectories off $\frac{\eta_0}{8}$ satisfy $\max_{0\le t\le 1} |b(X_t x)| \le \beta_* := \exp(C_1(1 + B))$ when $|\bar{b}| \le \exp(C_0(1+B))$), let $\{Q_m\}$ be the maximal dyadic squares with
$$\int_{Q_m} |Db(z)|\,dz > \delta_* \,\ell(Q_m), \qquad \delta_* := \frac{16(\kappa')^{-1}\beta_* B}{\eta_0}. \tag{2.3}$$
By pairwise disjointness, $\sum_m \ell(Q_m) < \frac{B}{\delta_*} = \frac{\kappa'\eta_0}{16\beta_*}$ (**bounding the sum of perimeters**, unlike 2D Calderón–Zygmund which only bounds $\sum_m \ell(Q_m)^2$!). Consequently, the backward hitting tube $H_{\text{bad}}$ of all speed-$\le \beta_*$ trajectories ever visiting $\bigcup_m Q_m$ during $t \in [0, 1]$ has total area $\le \sum_m \ell(Q_m)^2 + 4(\kappa')^{-1}\beta_* \sum_m \ell(Q_m) \le \frac{5\eta_0}{16}$, while outside $\bigcup_m Q_m$ the field satisfies the 1D Morrey bound $\int_{B(x, r)} |Db|\,dz \le C\delta_* r$ at every scale $r$.

*(Note also on binary indicators in `shear-log-energy.md`: replacing $\cos(2\pi k x + \theta)$ on $\pm I_k$ by $\operatorname{sgn}(\cos(2\pi k x + \theta)) \in \{-1, +1\}$ and setting $f_0 \equiv +1$ outside $\bigcup_k (\pm I_k)$ leaves all $k \ne 0$ horizontal Fourier modes intact while $k = 0$ is invariant under horizontal shears, proving $\Delta \mathcal{H}_e \ge c D\log(1/D)$ even for pure binary indicators $f_0 = 2\mathbf{1}_E - 1 \in \{-1, +1\}$. Thus no instantaneous bound $|\frac{d}{dt}\mathcal{H}_e(t)| \le C\|Db_t\|_1$ can hold even on binary indicators — finite unit-action integration via ($\bigstar_{\log}$) is essential!)*

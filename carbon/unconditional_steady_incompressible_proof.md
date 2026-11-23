# Unconditional Logarithmic Mixing-Cost Bound for All Smooth Steady Divergence-Free Planar Flows

**Author:** Carbon High  
**Date:** 2026-11-23 (`07:05 UTC`)  
**Companion verification script:** [test_steady_catalan_arch_bv.py](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/test_steady_catalan_arch_bv.py)

---

## Main Theorem (Unconditional Steady Incompressible Case)

**Theorem 1.** Let $b \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$ be any smooth steady divergence-free velocity field ($\operatorname{div} b = 0$) on $\mathbb{T}^2 = \mathbb{R}^2/\mathbb{Z}^2$, with flow $X_0 = \mathrm{id}$, $\dot X_t = b(X_t)$, and gradient action
$$B := \int_{\mathbb{T}^2} |Db(x)|\,dx.$$
Then, with a universal numerical constant $C > 0$ (requiring **no** angular gap, **no** shape hypothesis, and **zero** dependence on $D_- = \int (\det Db)_-$), the endpoint map $X_{\pm 1}$ satisfies the global logarithmic stretch bound
$$\mathcal{I}_{\log}(X_{\pm 1}) \le C(1 + B). \tag{1}$$
Consequently, if $X_1(A)$ ($A = \{0 \le x_2 \le 1/2\}$) is $\kappa$-mixed at scale $\varepsilon \in (0, 1/4)$, then by `astra/net-duality.md`,
$$\int_{\mathbb{T}^2} |Db(x)|\,dx \ge c(\kappa)\log\frac{1}{\varepsilon} - C_0(\kappa). \tag{2}$$

> **Remark on small action:** As already established qualitatively (`astra/qualitative-cost.md`), if $B < c_1(\kappa)$ is sufficiently small, $\|X_1 - \mathrm{id}\|_{L^1(\mathbb{T}^2)} \le C B$ prevents $\kappa$-mixing at any scale $\varepsilon < 1/4$, so (2) immediately implies the homogeneous bound $B \ge c_*(\kappa)\log(1/\varepsilon)$ for all $0 < \varepsilon < 1/4$.

---

## 1. Integer Mean Normalization and Two-Sided Speed-Annulus Decomposition

### 1.1 Integer mean subtraction on $\mathbb{T}^2$
Let $\bar b := \int_{\mathbb{T}^2} b(x)\,dx \in \mathbb{R}^2$, and let $N_0 \in \mathbb{Z}^2$ be a nearest integer lattice vector so that $|\bar b - N_0| \le \frac{1}{\sqrt{2}}$. Since $b$ is steady and $N_0$ is constant, $[b - N_0, N_0] = 0$, so on $\mathbb{R}^2$ we have $X_1^b(x) = X_1^{b - N_0}(x) + N_0 \equiv X_1^{b - N_0}(x) \pmod{\mathbb{Z}^2}$, while $D(b - N_0) \equiv Db$. Replacing $b$ by $b - N_0$, we may assume without loss of generality that
$$|\bar b| \le \frac{1}{\sqrt{2}}, \qquad \int_{\mathbb{T}^2} |b(x)|\,dx \le |\bar b| + C_{\text{Poin}} B \le 1 + C_{\text{Poin}} B. \tag{3}$$
On the universal cover $\mathbb{R}^2$, $\operatorname{div} b = 0$ yields a globally smooth single-valued streamfunction
$$\Psi(x_1, x_2) = \psi(x_1, x_2) + \bar b_1 x_2 - \bar b_2 x_1, \qquad b = \nabla^\perp \Psi = (-\partial_2 \Psi, \partial_1 \Psi), \tag{4}$$
where $\psi \in C^\infty(\mathbb{T}^2)$ is $\mathbb{Z}^2$-periodic and $\Psi(x + m) = \Psi(x) + \det[\bar b, m]$ for all $m \in \mathbb{Z}^2$.

### 1.2 Exact unmodified flow on two-sided speed annuli $P_j$
Fix a dyadic width $d = 2^k \ge 1$ as in `astra/multilevel-speed-bands.md`, with logarithmic coarea cuts $a_j = \exp(j d + u)$ ($j \in \mathbb{Z}$) satisfying $\sum_j a_j \operatorname{Per}\{|b| > a_j\} \le 2B/d$, starting bands $E_j = \{a_j < |b| < a_{j+1}\}$, and buffers $\alpha_j = e^{-d} a_j$, $\beta_j = e^d a_{j+1}$, $K := \beta_j / \alpha_j = e^{3d}$.

Because $d \ge 1$, both the lower buffer intervals $(\frac{1}{8}\alpha_j, \frac{1}{4}\alpha_j)$ and the upper buffer intervals $(2\beta_j, 4\beta_j)$ are **strictly pairwise disjoint** across $j \in \mathbb{Z}$ ($\frac{\alpha_{j+1}/8}{\alpha_j/4} = \frac{1}{2}e^d > 1$ and $\frac{2\beta_{j+1}}{4\beta_j} = \frac{1}{2}e^d > 1$). By the coarea formula on $|b|$ (followed if needed by an arbitrarily $C^\infty$-small $\mathbb{Z}^2$-periodic normal perturbation supported inside those open buffers), we choose smooth 1-manifolds $\Gamma_{\text{low}, j} \subset \{\frac{1}{8}\alpha_j < |b| < \frac{1}{4}\alpha_j\}$ and $\Gamma_{\text{hi}, j} \subset \{2\beta_j < |b| < 4\beta_j\}$ bounding the open speed annulus $P_j$ (with $\partial P_j = \Gamma_{\text{low}, j} \sqcup \Gamma_{\text{hi}, j}$ and $\{\frac{1}{4}\alpha_j \le |b| \le 2\beta_j\} \subset P_j \subset \{\frac{1}{8}\alpha_j < |b| < 4\beta_j\}$) such that:
1. Setting $\tilde{\alpha}_j := \frac{1}{8}\alpha_j$ and $\tilde{\beta}_j := 4\beta_j$ ($\tilde{\beta}_j / \tilde{\alpha}_j = 32 K$), we have $\tilde{\alpha}_j < |b(x)| < \tilde{\beta}_j$ for all $x \in P_j$, and
   $$\tilde{\alpha}_j \mathcal{H}^1(\Gamma_{\text{low}, j}) \le 4 B_{\text{low}, j}, \qquad \tilde{\beta}_j \mathcal{H}^1(\Gamma_{\text{hi}, j}) \le 8 B_{\text{hi}, j}, \tag{5}$$
   where $B_{\text{low}, j} := \int_{\{\alpha_j/8 < |b| < \alpha_j/4\}} |Db|\,dx$ and $B_{\text{hi}, j} := \int_{\{2\beta_j < |b| < 4\beta_j\}} |Db|\,dx$ satisfy $\sum_j (B_{\text{low}, j} + B_{\text{hi}, j}) \le 2B$.
2. Because $|\nabla\Psi| = |b| > \tilde{\alpha}_j > 0$ on $\partial P_j$, at every tangency point $z_* \in \partial P_j$ where $b(z_*)$ is tangent to $\partial P_j$, $\nabla\Psi(z_*)$ is strictly normal to $\partial P_j$ ($|\partial_n\Psi(z_*)| = |b(z_*)| > \tilde{\alpha}_j$). Hence a $C^\infty$-tiny $\mathbb{Z}^2$-periodic normal perturbation of $\partial P_j$ makes the restriction $f = \Psi|_{\widetilde{\partial P_j}}$ a **Morse function** along $\widetilde{\partial P_j}$ ($f''(s_*) \ne 0$ at every tangency) whose critical values on distinct $\mathbb{Z}^2$-orbits of tangencies are pairwise distinct modulo the period group $\Pi_{\bar b} = \{\det[\bar b, m] : m \in \mathbb{Z}^2\}$.
3. At any point $x \in \{|b| > 0\}$, at most $8$ annuli $P_j$ contain $x$ (since $\log(\frac{4\beta_j}{\alpha_j/8}) = 3d + \log 32 \le 7d$), so
   $$\sum_{j \in \mathbb{Z}} |P_j| \le 8, \qquad \sum_{j \in \mathbb{Z}} \int_{P_j} |Db|\,dx \le 8 B. \tag{6}$$

> **Key advantage of the two-sided annulus $P_j$:** Inside $P_j$, we run the **exact unmodified smooth divergence-free velocity field $b(x)$** ($\operatorname{div} b \equiv 0$), so interior flow segments preserve both $\Psi$ and 2D Lebesgue measure ($\det DY_t \equiv 1$) identically, and $P_j$ contains **zero interior critical points** of $\Psi$. Any trajectory starting in $E_j$ with $V(x) \le d$ stays inside $\{\alpha_j \le |b| \le \beta_j\} \subset P_j$ for all $t \in [0, 1]$, never leaving its connected component $P_{j,m}$ of $P_j$.

---

## 2. The Catalan-Arch Boundary-Skirting Semiflow $Y_t$ on Each Component of $P_j$

We construct $Y_t$ ($t \in [0, 1]$) independently on each connected component $P$ of $P_j$ (setting $Y_1(x) = x$ outside $P_j$; across $\partial E_j$ the starting-cut jump is $\le C K a_j \operatorname{Per}\{|b| > a_j\}$, summing to $\le C K B$).

Lift $P \subset \mathbb{T}^2$ to a connected component $\widetilde{P} \subset \mathbb{R}^2$ of $\pi^{-1}(P)$. Let $\tilde\gamma_r$ be any connected component of $\partial\widetilde{P}$ (either a closed Jordan curve of length $\ell_r$ bounding a complementary region $H_r$ of $\mathbb{R}^2 \setminus \overline{\widetilde{P}}$, or — when $\pi_*\pi_1(P) = \mathbb{Z}v_0$ has rank $1$ — an infinite $v_0$-periodic curve with $\tilde\gamma_r(s + \ell_r) = \tilde\gamma_r(s) + v_0$). Let $n(s)$ be the unit normal along $\tilde\gamma_r$ pointing **out of $\widetilde{P}$** (into the hole/complement $H_r$), and orient arclength $s$ along $\tilde\gamma_r$ by choosing the unit tangent $T_r(s) = \tilde\gamma'_r(s) := -n(s)^\perp$ (so $(T_r, n)$ is positively oriented). Setting $f_r(s) := \Psi(\tilde\gamma_r(s))$, the identity $b = \nabla^\perp\Psi \iff \nabla\Psi = -b^\perp$ gives universally
$$f'_r(s) = \nabla\Psi(\tilde\gamma_r(s)) \cdot T_r(s) = (-b^\perp) \cdot (-n^\perp) = -(b \cdot n)(\tilde\gamma_r(s)), \qquad f_r(s + \ell_r) = f_r(s) - \Phi_r, \tag{7}$$
where $\Phi_r := \int_0^{\ell_r} (b\cdot n)\,ds \in \mathbb{R}$ is the net flux out of $\widetilde{P}$ across one period of $\tilde\gamma_r$ ($\Phi_r = 0$ for every closed Jordan curve $\tilde\gamma_r$ on $\mathbb{R}^2$).

Under the single universal convention (7) (for **all** signs of $\Phi_r \in \mathbb{R}$):
- **Entry arcs** $\tilde\gamma_r^{\text{in}}$ into $H_r$ ($b \cdot n > 0$) are precisely $\{s : f'_r(s) < 0\}$.
- **Exit arcs** $\tilde\gamma_r^{\text{out}}$ back into $\widetilde{P}$ ($b \cdot n < 0$) are precisely $\{s : f'_r(s) > 0\}$.
- Assign to $\tilde\gamma_r$ the constant boundary-skirting speed
  $$\tilde{c}_r := \begin{cases} \tilde{\alpha}_j & \text{if } \pi(\tilde\gamma_r) \subset \Gamma_{\text{low}, j}, \\ \tilde{\beta}_j & \text{if } \pi(\tilde\gamma_r) \subset \Gamma_{\text{hi}, j}. \end{cases} \tag{8}$$
  Notice that $\frac{1}{2}\tilde{c}_r \le |b(z)| \le 2\tilde{c}_r$ everywhere on $\tilde\gamma_r$.

### 2.1 Exact Catalan-arch matching and boundary transit time
For any regular entry point $s_{\text{in}} \in \tilde\gamma_r^{\text{in}}$ ($f'_r(s_{\text{in}}) < 0$, level $c = f_r(s_{\text{in}})$), $f_r(s)$ drops strictly below $c$ for $s = s_{\text{in}} + 0^+$. Define its matched exit coordinate
$$s_{\text{out}}(s_{\text{in}}) := \inf\bigl\{s > s_{\text{in}} : f_r(s) = f_r(s_{\text{in}})\bigr\} \in (s_{\text{in}}, +\infty]. \tag{9}$$
Check all three signs of $\Phi_r \in \mathbb{R}$:
- **$\Phi_r = 0$** ($f_r$ is $\ell_r$-periodic, which holds for **every** contractible hole on $\mathbb{T}^2$ and every rank-2 hole on $\mathbb{R}^2$): $s_{\text{out}}(s_{\text{in}}) \in (s_{\text{in}}, s_{\text{in}} + \ell_r)$ is **always finite**, and $(s_{\text{in}}, s_{\text{out}})$ is a connected component of $\{s : f_r(s) < c\}$, giving a **1-to-1 measure-preserving flux bijection** $|(b\cdot n)(z_{\text{out}})|\,ds_{\text{out}} = |dc| = |(b\cdot n)(z_{\text{in}})|\,ds_{\text{in}}$ between regular entry and exit points!
- **$\Phi_r < 0$** ($f_r(s + \ell_r) = f_r(s) + |\Phi_r| \to +\infty$ as $s \to +\infty$): $\{s \in \mathbb{R} : f_r(s) < c\} = (-\infty, s_{\text{out}}^*(c)) \sqcup \bigsqcup_{i=1}^m (s_{\text{in}, i}, s_{\text{out}, i})$. Since the semi-infinite interval $(-\infty, s_{\text{out}}^*(c))$ has no finite left endpoint, **every** entry point $s_{\text{in}} \in \tilde\gamma_r^{\text{in}}$ ($f'_r(s_{\text{in}}) < 0$) is the left endpoint of a bounded arch $(s_{\text{in}, i}, s_{\text{out}, i})$ with $s_{\text{out}}(s_{\text{in}}) \in (s_{\text{in}}, s_{\text{in}} + \ell_r) < \infty$!
- **$\Phi_r > 0$** ($f_r(s + \ell_r) = f_r(s) - \Phi_r \to -\infty$ as $s \to +\infty$): $\{s \in \mathbb{R} : f_r(s) < c\} = \bigsqcup_{i=1}^m (s_{\text{in}, i}, s_{\text{out}, i}) \sqcup (s_{\text{in}}^*(c), +\infty)$ consists of finitely many bounded ripple arches $(s_{\text{in}, i}, s_{\text{out}, i})$ of length $< \ell_r$ plus a single infinite terminal ray $(s_{\text{in}}^*(c), +\infty)$ ($s_{\text{out}} = +\infty$, staying in Class 2 until $t = 1$).

**Definition of $Y_t(x)$ ($x \in \widetilde{P}$, $t \in [0, 1]$):**
1. While $Y_t(x) \in \widetilde{P}$, evolve by the exact ODE $\dot Y_t = b(Y_t)$.
2. Whenever $Y_t(x)$ hits $\tilde\gamma_r^{\text{in}}$ at time $\tau_{\text{in}} \in (0, 1)$ at $z_{\text{in}} = \tilde\gamma_r(s_{\text{in}})$, slide along $\tilde\gamma_r$ in the $+s$ direction at constant speed $\tilde{c}_r$:
   $$Y_t(x) := \tilde\gamma_r\bigl(s_{\text{in}} + \tilde{c}_r(t - \tau_{\text{in}})\bigr) \qquad \text{for } t \in \bigl[\tau_{\text{in}},\; \min(1, \tau_{\text{in}} + \Delta t_r)\bigr], \quad \Delta t_r := \frac{s_{\text{out}}(s_{\text{in}}) - s_{\text{in}}}{\tilde{c}_r}. \tag{10}$$
3. If $\tau_{\text{out}} := \tau_{\text{in}} + \Delta t_r < 1$ (so $s_{\text{out}} < \infty$), re-enter $\widetilde{P}$ at $z_{\text{out}} = \tilde\gamma_r(s_{\text{out}})$ at time $\tau_{\text{out}}$ under $\dot Y_t = b(Y_t)$, repeating until $t = 1$.

Equivariance under $\mathbb{Z}^2$ is immediate, so $Y_1$ descends to $\mathbb{T}^2$ with $|Y_1(x) - x| \le \tilde{\beta}_j$ everywhere on $P_j$, and $Y_1$ is **continuous** across both $\tau_{\text{in}}(x) = 1$ and $\tau_{\text{out}}(x) = 1$.

---

## 3. Complete Classification of Boundary Tangencies (Why Grazing Ripples Have Zero Jump)

Let $z_* = \tilde\gamma_r(s_*) \in \partial\widetilde{P}$ be a Morse critical point of $f_r(s) = \Psi(\tilde\gamma_r(s))$ ($f'_r(s_*) = 0$, $f''_r(s_*) \ne 0$). Choose local Euclidean coordinates $(X, Y)$ at $z_* = (0, 0)$ with $+e_X = T_r(s_*)$ (increasing $s$) and $-e_Y = n(s_*)$ (so $\widetilde{P}$ is $\{Y > \frac{1}{2}\kappa_0 X^2\}$ and $b = (-\partial_Y\Psi, \partial_X\Psi)$). At $(0, 0)$, $b(0, 0) = (\sigma_* |b(0,0)|, 0)$ with $\sigma_* \in \{+1, -1\}$ and $|b(0,0)| = b_0 \in [\frac{1}{2}\tilde{c}_r, 2\tilde{c}_r]$, so $\partial_Y\Psi(0,0) = -\sigma_* b_0$ and
$$\Psi(X, Y) - c_* = \frac{1}{2} f''_r(0)\,X^2 - \sigma_* b_0\Bigl(Y - \frac{1}{2}\kappa_0 X^2\Bigr) + O\bigl(|X|\,|Y - \tfrac{1}{2}\kappa_0 X^2| + |Y - \tfrac{1}{2}\kappa_0 X^2|^2\bigr). \tag{11}$$

There are **four** Morse tangency types:
1. **Local maximum ($f''_r(0) < 0$) with $\sigma_* = +1$ (aligned grazing):** Both $-\frac{1}{2}|f''_r(0)|X^2 \le 0$ and $-b_0(Y - \frac{1}{2}\kappa_0 X^2) < 0$ are negative in $\widetilde{P}$. For $c = c_* + \epsilon$, a trajectory already sliding on $\tilde\gamma_r$ passes straight across $[-\delta, +\delta]$ ($\delta = \sqrt{2\epsilon/|f''_r(0)|}$) in time $2\delta/\tilde{c}_r$. For $c = c_* - \epsilon$, it exits $H_r$ at $-\delta$, travels $O(\epsilon)$ inside $\widetilde{P}$ at velocity $(+b_0, 0) + O(\delta)$ for time $2\delta/b_0 + O(\epsilon)$, and re-enters $H_r$ at $+\delta$. As $\epsilon \downarrow 0$, **both paths and travel times converge continuously to the same trajectory with ZERO jump!**
2. **Local minimum ($f''_r(0) > 0$) with $\sigma_* = +1$ (aligned grazing):** Dual to (1): $c_* - \epsilon$ stays $O(\epsilon)$ inside $\widetilde{P}$, while $c_* + \epsilon$ dips into the arch $(-\delta, +\delta)$ of duration $2\delta/\tilde{c}_r \to 0$. **ZERO jump!**
3. **Local minimum ($f''_r(0) > 0$) with $\sigma_* = -1$ (elliptic boundary center):** Both $+\frac{1}{2}f''_r(0)X^2 \ge 0$ and $+b_0(Y - \frac{1}{2}\kappa_0 X^2) > 0$ are positive in $\widetilde{P}$, so $\{\widehat{\Psi} = c_* + \epsilon\}$ is a shrinking closed vortex loop of diameter $O(\delta)$ around $(0,0)$ (a leaf of the Kronrod–Reeb tree). **ZERO separatrix and ZERO jump!**
4. **Local maximum ($f''_r(0) < 0$) with $\sigma_* = -1$ (hyperbolic boundary saddle):** Here $Y - \frac{1}{2}\kappa_0 X^2 \approx \frac{|f''_r(0)|}{2b_0}X^2 > 0$ lies in $\widetilde{P}$ for $X \ne 0$, flowing from $X > 0$ to $X < 0$. Extending $\Psi|_{\widetilde{P}}$ into each bounded hole $H_r \cong \mathbb{D}$ via the radially monotone cone extension $\widehat{\Psi}(\rho, \theta) = (P_\rho * f_r)(\theta) + 4\|f_r\|_{\text{Lip}}(1 - \rho)$ (which satisfies $\partial_\rho\widehat{\Psi} < 0$ on $0 < \rho \le 1$, so it has **zero** interior saddles and matches (9) identically!), $z_*$ is a **degree-3 figure-eight saddle** of the continuous global streamfunction $\widehat{\Psi}$. Crucially, for trajectories sliding from $s_{\text{in}}$ across $s_*$ to $s_{\text{out}}$, **arclength additivity** $(s_* - s_{\text{in}}) + (s_{\text{out}} - s_*) = s_{\text{out}} - s_{\text{in}}$ cancels the boundary-skirting times on $[s_{\text{in}}, s_*]$ and $[s_*, s_{\text{out}}]$ identically, so the time lag across $z_*$ equals **purely the transit time of the bypassed lobe**!

---

## 4. Exact Liouville Flux Cancellation of $|D^{\text{ac}}(Y_1 - \mathrm{id})|$ Off the Saddle Arcs

Let $S \subset P_j$ be the union of backward first-hit arcs (up to backward travel time $\le 1$) of all Type-4 hyperbolic boundary saddles. On $P_j \setminus S$, $Y_1$ is piecewise smooth and continuous across all $\tau_{\text{in}} = 1$ and $\tau_{\text{out}} = 1$ interfaces.

**Lemma 1 (Unit upper-triangular shear in the flux frame and grazing cancellation).**
*In the unimodular flux frame $\mathbf{u}(z) := b(z)$, $\mathbf{v}(z) := -\frac{\nabla\Psi(z)}{|b(z)|^2} = \frac{b(z)^\perp}{|b(z)|^2}$ ($\det[\mathbf{u}, \mathbf{v}] \equiv 1$, $d\Psi(\mathbf{u}) = 0$, $d\Psi(\mathbf{v}) = -1$), we have:*
$$|D^{\text{ac}}(Y_1 - \mathrm{id})|(P_j \setminus S) \le C\Bigl(K |P_j| + K^2 \int_{P_j} |Db|\,dx + K^2 \tilde{\alpha}_j \mathcal{H}^1(\Gamma_{\text{low}, j}) + K \tilde{\beta}_j \mathcal{H}^1(\Gamma_{\text{hi}, j})\Bigr). \tag{12}$$

*Proof.*
1. **Class 1 ($Y_1(x) \in P_j$ after $m \ge 0$ completed hole detours):** Both $\dot z = b(z)$ and every completed Catalan-arch detour preserve $\Psi(Y_1 x) = \Psi(x)$ and satisfy the autonomous semiflow identity $Y_1(Y_\epsilon x) = Y_\epsilon(Y_1 x)$. Differentiating at $\epsilon = 0$ and along $\mathbf{v}(x)$ gives the **exact unit upper-triangular representation** regardless of the number of detours $m$:
   $$DY_1(x)\,\mathbf{u}(x) = \mathbf{u}(Y_1 x), \qquad DY_1(x)\,\mathbf{v}(x) = \mathbf{v}(Y_1 x) + \sigma(x)\,\mathbf{u}(Y_1 x), \tag{13}$$
   where $\sigma(x) = \sigma_{\text{int}}(x) + \sum_{q=1}^m \sigma_{\text{detour}}^{(q)}(x)$ is strictly additive!
   - *Interior part:* Differentiating along $\dot Y_t = b(Y_t)$ gives $|\dot\sigma_{\text{int}}(z)| = \bigl|\frac{b}{|b|^2}\cdot [b, \mathbf{v}](z)\bigr| \le C |b(z)|^{-2}|Db(z)| \le C \tilde{\alpha}_j^{-2}|Db(z)|$. Since $\det DY_t \equiv 1$ on every interior segment and the Catalan-arch bijection preserves $|dc|\,dt = |(b\cdot n)(z_{\text{in}})|\,ds_{\text{in}}\,d\tau_{\text{in}} = |(b\cdot n)(z_{\text{out}})|\,ds_{\text{out}}\,d\tau_{\text{in}}$ (with **at most one** backward preimage in $P_j$ at $t=0$ for every $(z, t) \in P_j \times (0, 1)$ by reversibility of the Catalan-arch bijection!), converting (13) to Euclidean norm ($\|DY_1(x)\| \le C(K + \tilde{\beta}_j^2|\sigma(x)|)$) gives $\tilde{\beta}_j^2 \int |\sigma_{\text{int}}|\,dx \le C K^2 \int_{P_j}|Db|\,dz$.
   - *Detour part:* Differentiating arrival time $d\tau_{\text{in}}(\mathbf{v}) = \frac{(b\cdot T)(z_{\text{in}})}{|b(z_{\text{in}})|^2(b\cdot n)(z_{\text{in}})}$, exit position, and detour duration $d(\Delta t_r)(\mathbf{v}) = \frac{1}{\tilde{c}_r(b\cdot n)(z_{\text{out}})} - \frac{1}{\tilde{c}_r(b\cdot n)(z_{\text{in}})}$ yields
     $$\sigma_{\text{detour}}(z_{\text{in}} \to z_{\text{out}}) = \left[\frac{(b\cdot T)(z_{\text{out}})}{|b(z_{\text{out}})|^2 (b\cdot n)(z_{\text{out}})} - \frac{1}{\tilde{c}_r (b\cdot n)(z_{\text{out}})}\right] - \left[\frac{(b\cdot T)(z_{\text{in}})}{|b(z_{\text{in}})|^2 (b\cdot n)(z_{\text{in}})} - \frac{1}{\tilde{c}_r (b\cdot n)(z_{\text{in}})}\right]. \tag{14}$$
     Since $|b| \in [\frac{1}{2}\tilde{c}_r, 2\tilde{c}_r]$ on $\tilde\gamma_r$, we have $|\sigma_{\text{detour}}| \le \frac{C}{\tilde{c}_r |(b\cdot n)(z_{\text{in}})|} + \frac{C}{\tilde{c}_r |(b\cdot n)(z_{\text{out}})|}$. Multiplying by the 2D Liouville arrival-flux element $dx = |(b\cdot n)(z_{\text{in}})|\,ds_{\text{in}}\,d\tau_{\text{in}} = |(b\cdot n)(z_{\text{out}})|\,ds_{\text{out}}\,d\tau_{\text{in}}$ **cancels $|(b\cdot n)|^{-1}$ identically**, and by backward injectivity into $P_j$ at $t = 0$, every $(z_{\text{in}}, \tau_{\text{in}}) \in \partial P_j^{\text{in}} \times (0, 1)$ is hit at most once! Integrating over $\tau_{\text{in}} \in (0, 1)$ gives
     $$\tilde{\beta}_j^2 \sum_q \int |\sigma_{\text{detour}}^{(q)}|\,dx \le C \tilde{\beta}_j^2 \sum_r \frac{\mathcal{H}^1(\gamma_r)}{\tilde{c}_r} \le C K^2 \tilde{\alpha}_j \mathcal{H}^1(\Gamma_{\text{low}, j}) + C K \tilde{\beta}_j \mathcal{H}^1(\Gamma_{\text{hi}, j}).$$
2. **Class 2 ($Y_1(x) = \tilde\gamma_r(s_{\text{in}}(x) + \tilde{c}_r(1 - \tau_{\text{in}}(x)))$ in flight on $\tilde\gamma_r$ at $t = 1$):** Since $|\tilde\gamma'_r| \equiv 1$, differentiating $s_{\text{in}} + \tilde{c}_r(1 - \tau_{\text{in}})$ along $\mathbf{u}(z_{\text{in}})$ gives $+\tilde{c}_r$ and along $\mathbf{v}(z_{\text{in}})$ gives $\frac{1}{(b\cdot n)(z_{\text{in}})} - \frac{\tilde{c}_r(b\cdot T)(z_{\text{in}})}{|b(z_{\text{in}})|^2 (b\cdot n)(z_{\text{in}})}$, whose $|(b\cdot n)(z_{\text{in}})|^{-1}$ factor cancels the exact same Liouville flux element $|(b\cdot n)(z_{\text{in}})|\,ds_{\text{in}}\,d\tau_{\text{in}}$ to yield $\le C\tilde{\beta}_j \sum_r \mathcal{H}^1(\gamma_r)$. Summing Class 1 and Class 2 proves (12). $\square$

---

## 5. Bounding All Separatrix Jumps via the Truncated Superadditive Potential $\Phi_\Theta$

This is the core topological step: even without interior saddles, nested Type-4 boundary saddles can form arbitrary rooted binary trees (for instance, a **2-adic bead necklace** of $2^m$ vortices of radius $2^{-m}$ in a chain of length $1$ with saddle heights ordered by the 2-adic valuation $\nu_2(r)$, where the naive minor-lobe sum $\sum_v \min(\ell_1(v), \ell_2(v)) = \frac{m}{2} \to \infty$ diverges at $B = O(1)$!). We show that the **actual** $BV$ jump integral at every figure-eight saddle is quadratic on small scales and linear on large scales, which telescopes over **every** planar binary tree!

### 5.1 Circulation weight $\mathcal{C}(\Gamma)$ and pairwise disjoint Green chambers
For any closed streamline loop $\Gamma$ of our hybrid system on $\mathbb{R}^2$ (consisting of exterior arcs $\Gamma \cap \widetilde{P}$ and Catalan-arch boundary segments $A_r(\Gamma) \subset \tilde\gamma_r$), define its **circulation weight**
$$\mathcal{C}(\Gamma) := \int_{\Gamma \cap \widetilde{P}} |b|\,ds + \tilde{\alpha}_j \mathcal{H}^1(\Gamma \cap \widetilde{\Gamma}_{\text{low}, j}) + \tilde{\beta}_j \mathcal{H}^1(\Gamma \cap \widetilde{\Gamma}_{\text{hi}, j}). \tag{15}$$
Notice immediately that:
- Exterior arc length satisfies $\mathcal{H}^1(\Gamma \cap \widetilde{P}) \le \frac{\mathcal{C}(\Gamma)}{\tilde{\alpha}_j}$, and
- Hybrid loop transit time $T(\Gamma)$ satisfies $T(\Gamma) \le \frac{\mathcal{C}(\Gamma)}{\tilde{\alpha}_j^2}$ (since $|b| \ge \tilde{\alpha}_j$ in $\widetilde{P}$ and $\tilde{c}_r \ge \tilde{\alpha}_j$ on both boundaries).

Let $\Pi_e \subset \mathbb{R}^2$ be any open chamber (pants or crescent) of the Kronrod–Reeb graph of $\widehat{\Psi}$ between an outer parent contour $\Gamma_{\text{top}}$ and child contours $\Gamma_1, \Gamma_2$ (or $\emptyset$ at an elliptic leaf), and set $\Omega_e := \Pi_e \cap \widetilde{P}$. Because distinct chambers $\{\Pi_e\}$ are **pairwise disjoint** in $\mathbb{R}^2$, the open sets $\{\Omega_e\}$ are **pairwise disjoint** in $\widetilde{P}$ and their boundary footprints $S_e := \partial\Omega_e \cap \partial\widetilde{P}$ (arising from the nested monotonicity $A_r(c_1) \subset A_r(c_2)$ of $\{f_r < c\}$!) are **1-to-1 pairwise disjoint** subsets of $\partial\widetilde{P}$. Applying Green's theorem ($\oint_{\partial\Omega_e} b\cdot ds = \pm \int_{\Omega_e} \operatorname{curl}(b)\,dx$) on $\Omega_e$ (both for external $\infty$-splits, where child loops share the parent's circulation sense, and for internal cardioid splits, where $\widehat{\Psi} - c_v$ has a single sign in the crescent $\Pi_e$ so both $\mathcal{L}_{\text{outer}}$ and $\mathcal{L}_{\text{inner}}$ circulate positively around $\partial\Pi_e$!) yields:
$$\mathcal{C}(\Gamma_1) + \mathcal{C}(\Gamma_2) \le \mathcal{C}(\Gamma_{\text{top}}) + \delta_e, \qquad \delta_e := \sqrt{2}\int_{\Omega_e} |Db|\,dx + 3\tilde{\alpha}_j \mathcal{H}^1(S_e \cap \widetilde{\Gamma}_{\text{low}, j}) + 3\tilde{\beta}_j \mathcal{H}^1(S_e \cap \widetilde{\Gamma}_{\text{hi}, j}), \tag{16}$$
and similarly $\mathcal{C}(\Gamma_{\text{root}}) \le \sqrt{2}\int_{U_{\text{root}}\cap\widetilde{P}} |Db|\,dx + 3\tilde{\alpha}_j \mathcal{H}^1(\overline{U_{\text{root}}}\cap\widetilde{\Gamma}_{\text{low},j}) + 3\tilde{\beta}_j \mathcal{H}^1(\overline{U_{\text{root}}}\cap\widetilde{\Gamma}_{\text{hi},j})$ for every bounded root disk $U_{\text{root}}$.

### 5.2 Torus homology & unbounded leaves on $\mathbb{R}^2$
Every saddle $v$ (one representative per $\mathbb{Z}^2$-orbit on $\mathbb{T}^2$) falls into one of three topological types on $\mathbb{R}^2$:
1. **Bounded figure-eight saddle ($v$ lies inside a maximal bounded Jordan loop $\Gamma_{\text{root}} = \partial U_{\text{root}}$):** Notice that the maximal bounded Jordan disks $\{U_{\text{root}}\}$ on $\mathbb{R}^2$ are **pairwise disjoint** (if two bounded closed contours of $\widehat{\Psi}$ had intersecting interiors, one would contain the other!). Let $M_j$ denote the maximum number of $\mathbb{Z}^2$-translates of a saddle that a trajectory of speed $\le \tilde{\beta}_j$ can encounter on $[0, 1]$:
   - If $\tilde{\alpha}_j > 8(1 + C_{\text{Poin}}B)$, Chebyshev on (3) gives $|\{|b| > \tilde{\alpha}_j/2\}| < \frac{1}{4}$; if any component $\widetilde{P}$ had diameter $\ge 1$, coarea on $(\tilde{\alpha}_j/2, \tilde{\alpha}_j)$ would give $B \ge \frac{1}{2}\tilde{\alpha}_j > B$, impossible! Thus $\operatorname{diam}(\widetilde{P}) < 1$ and **$M_j = 1$**!
   - If $\tilde{\alpha}_j \le 8(1 + C_{\text{Poin}}B)$, Euclidean travel distance $\le \tilde{\beta}_j$ gives **$M_j \le 1 + \tilde{\beta}_j \le C K^2(1 + B)$**.
   Along Branch $m \in \{1, 2\}$ of a bounded figure-eight $v$ (with lobes $\mathcal{L}_1(v), \mathcal{L}_2(v)$), the backward first-hit set $S_m(v) \subset \mathcal{L}_m(v) \cap \widetilde{P}$ has length $\mathcal{H}^1(S_m(v)) \le \min\bigl(\tilde{\beta}_j, \frac{\mathcal{C}_m(v)}{\tilde{\alpha}_j}\bigr) = \frac{1}{\tilde{\alpha}_j}\min(\mathcal{C}_m(v), \Theta)$ where $\Theta := \tilde{\alpha}_j \tilde{\beta}_j$, and the spatial jump across $S_m(v)$ at $t = 1$ is at most $\min\bigl(2\tilde{\beta}_j, 2 M_j \tilde{\beta}_j T_{\text{other}}(v)\bigr) \le M_j \frac{2\tilde{\beta}_j}{\tilde{\alpha}_j^2}\min(\mathcal{C}_{\text{other}}(v), \Theta)$. Multiplying gives:
   $$\operatorname{Jump}(v) \le M_j \frac{4\tilde{\beta}_j}{\tilde{\alpha}_j^3} \min\bigl(\mathcal{C}_1(v), \Theta\bigr)\,\min\bigl(\mathcal{C}_2(v), \Theta\bigr). \tag{17}$$
2. **One bounded homoclinic lobe $\mathcal{L}_1(v) = \partial U_1(v)$ attached to an unbounded streamline (or terminal $\Phi_r > 0$ boundary ray):** Here $U_1(v)$ is ITSELF one of the pairwise disjoint maximal bounded root disks $U_{\text{root}}$ (no outer bounded loop can enclose an unbounded streamline, and for a dome $\mathcal{A}_v \cup [s_*, s_{\text{re-hit}}]$ on a $\Phi_r > 0$ strip boundary, the $(1-\tau)\tilde{c}_r$ terminal slides cancel identically to leave jump $\le (1 + \frac{\tilde{c}_r}{\tilde{\alpha}_j})\ell(\mathcal{L}_1(v))$!). Using $\mathcal{H}^1(S_2(v)) \le \tilde{\beta}_j = \frac{\Theta}{\tilde{\alpha}_j}$, (17) gives $\operatorname{Jump}(v) \le M_j \frac{4\tilde{\beta}_j}{\tilde{\alpha}_j^3} \Theta \min(\mathcal{C}_1(v), \Theta) \le 4 M_j \left(\frac{\tilde{\beta}_j}{\tilde{\alpha}_j}\right)^2 \mathcal{C}(\partial U_{\text{root}})$, which sums over the pairwise disjoint maximal roots $U_{\text{root}}/\mathbb{Z}^2$ directly!
3. **Zero bounded lobes (all 4 branches unbounded on $\mathbb{R}^2$):**
   - A single isolated 4-ray X-separatrix with all 4 rays escaping to $\pm\infty$ in the strip $\mathcal{S} = \{|\det[\bar b, x] - c_v| \le \|\widehat{\psi}\|_\infty\}$ is **impossible** when $B < \infty$: by pigeonhole, two opposite-direction rays bound a finger $\mathcal{F}^+(v_0)$ extending to $+\infty\cdot\bar b$ with tip at $v_0$; since every translate $X_m$ ($m \ne 0$) extends to both $\pm\infty\cdot\bar b$, $\mathcal{F}^+(v_0) \cap (\mathcal{F}^+(v_0) + m) = \emptyset$ for all $m \in \mathbb{Z}^2 \setminus \{0\}$, so $\pi(\mathcal{F}^+(v_0))$ injects into $\mathbb{T}^2$ with infinite length across $\pm\tilde{\alpha}_j$ velocity reversal, forcing $B = +\infty$!
   - The only remaining case is a rational **heteroclinic Kelvin–Stuart cat's-eye street** ($z_v$ connected to $z_v + m_0$, $|m_0| \ge 1$). Each disjoint street reverses velocity $\pm\tilde{\alpha}_j$ along length $\ge 1$ (costing $\ge 2\tilde{\alpha}_j$ in $\int |Db| + \tilde{\alpha}_j\operatorname{Per}(P_j)$), and the backward first-hit arcs inside a street partition its total perimeter $L_{\text{street}}$, paying at most $2\tilde{\beta}_j L_{\text{street}} \le C K B_j$.

### 5.3 Exact telescoping via $\Phi_\Theta$
**Lemma 2 (Truncated quadratic-linear superadditive potential).**
*For $\Theta := \tilde{\alpha}_j \tilde{\beta}_j > 0$, define $\Phi_\Theta : [0, \infty) \to [0, \infty)$ by*
$$\Phi_\Theta(s) := \begin{cases} \dfrac{s^2}{2\Theta} & \text{if } 0 \le s \le \Theta, \\[8pt] s - \dfrac{\Theta}{2} & \text{if } s > \Theta. \end{cases} \tag{18}$$
*Then $0 \le \Phi'_\Theta(s) = \min(s/\Theta, 1) \le 1$, $0 \le \Phi_\Theta(s) \le s$, and for **all** $a, b \ge 0$:*
$$\Phi_\Theta(a + b) - \Phi_\Theta(a) - \Phi_\Theta(b) \ge \frac{1}{2\Theta}\min(a, \Theta)\,\min(b, \Theta). \tag{19}$$

*Proof.* Assume $0 \le a \le b$.
- If $a + b \le \Theta$: $\frac{(a+b)^2 - a^2 - b^2}{2\Theta} = \frac{ab}{\Theta}$.
- If $b \le \Theta < a + b$: for all $t \ge b$, $\Phi'_\Theta(t) = \min(t/\Theta, 1) \ge b/\Theta$, so $\Phi_\Theta(a+b) - \Phi_\Theta(b) - \Phi_\Theta(a) \ge \frac{ab}{\Theta} - \frac{a^2}{2\Theta} \ge \frac{ab}{2\Theta}$.
- If $a \le \Theta < b$: $\Phi'_\Theta(t) \equiv 1$ on $[b, a+b]$, giving $a - \frac{a^2}{2\Theta} \ge \frac{a}{2} = \frac{1}{2\Theta}a\min(b, \Theta)$.
- If $\Theta < a \le b$: $(a + b - \frac{\Theta}{2}) - (b - \frac{\Theta}{2}) - (a - \frac{\Theta}{2}) = \frac{\Theta}{2} = \frac{1}{2\Theta}\min(a,\Theta)\min(b,\Theta)$. $\square$

Applying Lemma 2 with (16) ($1$-Lipschitzness of $\Phi_\Theta$ gives $\Phi_\Theta(\mathcal{C}_1 + \mathcal{C}_2) \le \Phi_\Theta(\mathcal{C}_{\text{parent}} + \delta_e) \le \Phi_\Theta(\mathcal{C}_{\text{parent}}) + \delta_e$) and telescoping over every subtree inside each maximal bounded root disk $U_{\text{root}}$ yields:
$$\sum_{v \subset \overline{U_{\text{root}}}} \operatorname{Jump}(v) \le 8 M_j \left(\frac{\tilde{\beta}_j}{\tilde{\alpha}_j}\right)^2 \Bigl(\Phi_\Theta(\mathcal{C}(\partial U_{\text{root}})) + \sum_{e \subset U_{\text{root}}} \delta_e\Bigr) \le C M_j K^2 \Bigl(\mathcal{C}(\partial U_{\text{root}}) + \sum_{e \subset U_{\text{root}}} \delta_e\Bigr). \tag{20}$$
Summing (20) over one $\mathbb{Z}^2$-fundamental family of pairwise disjoint maximal roots $U_{\text{root}}$ (using pairwise disjointness of $\{U_{\text{root}} \cap \widetilde{P}\}$ and $\{\Omega_e\}$) and combining with Lemma 1, (5), (6), and the high-speed cutoff $M_j = 1$ for $\tilde{\alpha}_j > 8(1 + C_{\text{Poin}}B)$ gives for the assembled band comparison map $S_d$:
$$|D(S_d - \mathrm{id})|(\mathbb{T}^2) \le C e^{C d}(1 + B)^2. \tag{21}$$
Inserting $\log A_d \le C d + 2\log(1 + B) + C$ into lines 36–47 of `astra/multilevel-speed-bands.md` yields
$$\mathcal{I}_{\log}(X_{\pm 1}) \le C\bigl(1 + B + \log(1 + B)\bigr) \le C'(1 + B),$$
completing the proof of Theorem 1! $\blacksquare$

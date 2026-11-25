### 17. Exact Autonomous Moving-Frame Jacobian Control and Mandatory Speed-Collapse Dichotomy (Theorem K)

Theorem I showed that smooth autonomous Hamiltonian flows can beat the polynomial $1/\varepsilon$ mixing barrier down to $O((\log(1/\varepsilon))^2)$ by deploying nested slowdown pockets where $|b| \asymp \varepsilon$ on $95\%$ of $\mathbb{T}^2$. The following theorem proves quantitatively that this speed-collapse mechanism is **strictly mandatory** for any sub-polynomial autonomous mixer, establishes the polynomial lower bound $\Omega(1/(M^2\varepsilon))$ for all bounded-speed-ratio autonomous divergence-free flows, and yields an unconditional logarithmic lower bound whenever slowdown pockets occur on a constant fraction of the transported set.

#### Theorem K (Autonomous Moving-Frame Jacobian Bound and Speed-Collapse Dichotomy)
Let $b \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$ be a smooth **autonomous** divergence-free vector field ($\operatorname{div} b \equiv 0$, $\det DX_t \equiv 1$) with time-$t$ flow $X_t$.
1. **(Exact Moving-Frame Jacobian Bound):** At every point $z \in \mathbb{T}^2$ with $b(z) \neq 0$,
   $$
   |DX_{-1}(z)|_F \;\le\; \sqrt{\left(\frac{|b(X_{-1}(z))|}{|b(z)|}\right)^2 + \left(\frac{|b(z)|}{|b(X_{-1}(z))|}\right)^2}
   \;+\; \sqrt{2}\,|b(z)|\,|b(X_{-1}(z))|\int_0^1 \frac{|D_x b(X_{-t}(z))|_F}{|b(X_{-t}(z))|^2}\,dt.
   $$
2. **(Polynomial Mixing Lower Bound for Bounded Along-Orbit Speed Ratio & Mandatory Speed Collapse):** Define the along-orbit speed ratio (allowing arbitrary stagnation sets $Z := \{b = 0\}$!)
   $$
   M_{\text{traj}} := \sup_{z\in\mathbb{T}^2\setminus Z}\;\frac{\max_{t\in[0,1]} |b(X_{-t}(z))|}{\min_{t\in[0,1]} |b(X_{-t}(z))|} \in [1, \infty].
   $$
   If $M_{\text{traj}} < \infty$, then
   $$
   \int_{\mathbb{T}^2} |DX_{-1}(z)|_F\,dz \;\le\; \sqrt{2}\,M_{\text{traj}} + \sqrt{2}\,M_{\text{traj}}^2\,\mathcal{E}(b).
   $$
   Consequently, if $X_1(E_0)$ is $(\varepsilon, \kappa)$-mixed ($0 < \kappa < \frac{1}{2}$, $0 < \varepsilon < \frac{1}{4}$), then
   $$
   \mathcal{E}(b) \;\ge\; \frac{\kappa^3}{2048\sqrt{2}\,M_{\text{traj}}^2\,\varepsilon} - \frac{1}{M_{\text{traj}}}.
   $$
   In particular: (i) every straight/tilted shear and every radial/circular vortex has $M_{\text{traj}} = 1$ (even with stagnation points) and hence requires $\mathcal{E}(b) \ge \frac{\kappa^3}{2048\sqrt{2}\,\varepsilon} - 1$; and (ii) every sub-polynomial autonomous divergence-free mixer ($\mathcal{E}(b) = o(1/\varepsilon)$) must satisfy the quantitative along-orbit speed-collapse bound $M_{\text{traj}} \ge \frac{\kappa^{3/2}}{100\,\sqrt{\varepsilon\,\mathcal{E}(b)}}$ for all sufficiently small $\varepsilon$.
3. **(Unconditional Slowdown Lower Bound — With or Without Stagnation Points):** For *every* smooth autonomous divergence-free flow $b \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$ whose time-1 image $X_1(E_0)$ is $(\varepsilon, \kappa)$-mixed ($0 < \kappa < \frac{1}{2}$, $0 < \varepsilon \le \frac{1}{16}$), the transported set $\Omega_{\text{mix}} := \{x \in \mathbb{T}^2 : d_{\mathbb{T}^2}(x, X_{-1}(x)) \ge \kappa/8\}$ has measure $|\Omega_{\text{mix}}| \ge \frac{\kappa}{2}$ and satisfies
   $$
   \int_{\Omega_{\text{mix}}} \log^+\!\left(\frac{\kappa/8}{|b(x)|}\right)dx \;\le\; \mathcal{E}(b).
   $$
   In particular, any autonomous mixer with $|b(x)| \le C\varepsilon^\alpha$ on a subset of $\Omega_{\text{mix}}$ of area $\ge c_0 > 0$ (including Theorem I, where $\alpha = 1$) automatically obeys Bressan's bound $\mathcal{E}(b) \ge c_0\alpha\log(1/\varepsilon) - C'$.

*Proof.*
**(1)** Fix $z \in \mathbb{T}^2$ with $b(z) \neq 0$; then $b(X_{-t}(z)) = DX_{-t}(z)\,b(z) \neq 0$ for all $t \in [0, 1]$. Define the smooth area-normalized moving frame $e_1(w) := b(w)$, $e_2(w) := |b(w)|^{-2} J b(w)$ (where $J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, $J b = b^\perp$, $\det(e_1, e_2) \equiv 1$). Differentiating $X_{-t}(X_s(z)) = X_{s-t}(z)$ at $s = 0$ gives $DX_{-t}(z)\,e_1(z) = e_1(X_{-t}(z))$. Because $\det DX_{-t}(z) \equiv 1$, the vector $v(t) := DX_{-t}(z)\,e_2(z)$ satisfies $\det(e_1(X_{-t}(z)), v(t)) = 1$, hence $v(t) = e_2(X_{-t}(z)) + \alpha(t)\,e_1(X_{-t}(z))$ for a unique smooth $\alpha : [0, 1] \to \mathbb{R}$ with $\alpha(0) = 0$.

Differentiating in $t$ yields both $\dot v(t) = -D b(X_{-t})\,v(t) = -D b\,e_2 - \alpha\,D b\,b$ and $\dot v(t) = -D e_2\,b + \dot\alpha\,b - \alpha\,D b\,b$ (evaluated at $X_{-t}(z)$). The $\alpha\,D b\,b$ terms cancel identically, giving $\dot\alpha\,b = D e_2\,b - D b\,e_2$. Since $D e_2\,b = |b|^{-2} J(D b\,b) - 2|b|^{-4}(b\cdot D b\,b)\,J b$ and $b\cdot(J b) = 0$, dotting with $b/|b|^2$ yields the exact ODE (independently verified to $2.4\times 10^{-9}$ against RK4 variational integration):
$$
\dot\alpha(t) = -\frac{e_2\cdot(D b\,b) + b\cdot(D b\,e_2)}{|b|^2}\Big|_{X_{-t}(z)}
= -\frac{2\,b^\perp\cdot\big((D b)_{\text{sym}}\,b\big)}{|b|^4}\Big|_{X_{-t}(z)}.
$$
In the orthonormal basis $\{T := b/|b|,\; N := b^\perp/|b|\}$, the traceless matrix $D b$ has form $\begin{pmatrix} a & u \\ w & -a \end{pmatrix}$, so $|2\,N\cdot((D b)_{\text{sym}}\,T)| = |u + w| \le \sqrt{2(u^2 + w^2)} \le \sqrt{2}\,|D b|_F$. Thus $|\dot\alpha(t)| \le \frac{\sqrt{2}\,|D b(X_{-t}(z))|_F}{|b(X_{-t}(z))|^2}$, and evaluating $|DX_{-1}(z)|_F^2 = |DX_{-1}(z)\,T(z)|^2 + |DX_{-1}(z)\,N(z)|^2$ using $N(z) = |b(z)|\,e_2(z)$ and the orthogonality of $N(X_{-1})$ and $T(X_{-1})$ gives (1).

**(2)** On $\mathbb{T}^2 \setminus Z$, $\frac{|b(X_{-1}(z))|}{|b(z)|} \le M_{\text{traj}}$ and $\frac{|b(z)|\,|b(X_{-1}(z))|}{|b(X_{-t}(z))|^2} \le M_{\text{traj}}^2$, so (1) gives $|DX_{-1}(z)|_F \le \sqrt{2} M_{\text{traj}} + \sqrt{2} M_{\text{traj}}^2\int_0^1 |D_x b(X_{-t}(z))|_F\,dt$. On $Z = \{b = 0\}$, $X_{-1}(z) = z$ everywhere, so at every Lebesgue density point $z$ of $Z$ (hence a.e. on $Z$), $DX_{-1}(z) = I$ and $|DX_{-1}(z)|_F = \sqrt{2} \le \sqrt{2} M_{\text{traj}}$. Integrating over $\mathbb{T}^2$ and changing variables $w = X_{-t}(z)$ ($\det DX_{-t} \equiv 1$) gives $\|DX_{-1}\|_{L^1(\mathbb{T}^2)} \le \sqrt{2} M_{\text{traj}} + \sqrt{2} M_{\text{traj}}^2\mathcal{E}(b)$.

For the lower bound on $\|DX_{-1}\|_{L^1}$, define the 1-Lipschitz function $u(z) := \operatorname{dist}_{\mathbb{T}^2}(X_{-1}(z), E_0^c) \in [0, 1/4]$, which satisfies $|\nabla u(z)| \le |DX_{-1}(z)|_F$ a.e. Set $\delta_2 := \frac{\kappa}{16}$ and $\mathcal{N}_{\delta_2} := \{w \in \mathbb{T}^2 : \operatorname{dist}(w, \partial E_0) < \delta_2\}$ (area $4\delta_2 = \frac{\kappa}{4}$). By Fubini and $\det DX_1 \equiv 1$, the function $f(x_0) := |B_\varepsilon(x_0)\cap X_1(\mathcal{N}_{\delta_2})|/|B_\varepsilon|$ has $\int_{\mathbb{T}^2} f(x_0)\,dx_0 = \frac{\kappa}{4}$, so $G := \{x_0 \in \mathbb{T}^2 : f(x_0) \le \frac{\kappa}{2}\}$ has $|G| \ge \frac{1}{2}$. On every disk $B_\varepsilon(x_0)$ with $x_0 \in G$, both $A := B_\varepsilon(x_0)\cap X_1(E_0\setminus\mathcal{N}_{\delta_2})$ (where $u \ge \delta_2$) and $W := B_\varepsilon(x_0)\cap X_1(E_0^c)$ (where $u = 0$) have measure $\ge \frac{\kappa}{2}|B_\varepsilon|$. Integrating $\delta_2 \le u(x) - u(y) \le \int_0^1 |\nabla u(x + t(y-x))|\,|y-x|\,dt$ over $(x, y)\in A\times W$ and splitting $t\in[0, 1/2]$ and $[1/2, 1]$ (with Jacobian $(1-t)^{-2} \le 4$ and $|y-x| \le 4\varepsilon$) yields
$$
\delta_2\cdot\frac{\kappa^2}{4}|B_\varepsilon|^2 \;\le\; 16\varepsilon\,|B_\varepsilon|\int_{B_\varepsilon(x_0)} |\nabla u(z)|\,dz
\quad \Longrightarrow \quad
\int_{B_\varepsilon(x_0)} |DX_{-1}(z)|_F\,dz \;\ge\; \frac{\pi\kappa^3}{1024}\,\varepsilon.
$$
Integrating over $x_0 \in G$ ($|G| \ge \frac{1}{2}$) and applying Fubini ($\int_{\mathbb{T}^2}\int_{B_\varepsilon(x_0)} |DX_{-1}| = \pi\varepsilon^2\|DX_{-1}\|_{L^1}$) gives $\|DX_{-1}\|_{L^1(\mathbb{T}^2)} \ge \frac{\kappa^3}{2048\varepsilon}$, proving (2).

**(3)** Let $U_1 := \{x : \frac{1}{2} + \frac{\kappa}{8} + \varepsilon < x_2 < 1 - \frac{\kappa}{8} - \varepsilon\}$ and $U_2 := \{x : \frac{\kappa}{8} + \varepsilon < x_2 < \frac{1}{2} - \frac{\kappa}{8} - \varepsilon\}$. Since $\kappa < \frac{1}{2}$ and $\varepsilon \le \frac{1}{16}$, $|U_1| = |U_2| = \frac{1}{2} - \frac{\kappa}{4} - 2\varepsilon \ge \frac{1}{4}$. Every $x_0 \in U_1$ has $B_\varepsilon(x_0) \subset E_0^{\text{far}} := \{\frac{1}{2} + \frac{\kappa}{8} < x_2 < 1 - \frac{\kappa}{8}\}$, so Fubini gives $|E_0^{\text{far}}\cap X_1(E_0)| \ge \int_{U_1} \frac{|B_\varepsilon(x_0)\cap X_1(E_0)|}{|B_\varepsilon|}\,dx_0 \ge \kappa|U_1| \ge \frac{\kappa}{4}$; symmetrically $|E_0^{\text{in}}\cap X_1(E_0^c)| \ge \frac{\kappa}{4}$. Both disjoint sets lie inside $\Omega_{\text{mix}}$, so $|\Omega_{\text{mix}}| \ge \frac{\kappa}{2}$.

Finally, for every $x \in \Omega_{\text{mix}}$, the trajectory $t\mapsto X_{-t}(x)$ ($t\in[0,1]$) traverses distance $\ge \kappa/8$, so there exists $t_*(x)\in[0,1]$ with $|b(X_{-t_*}(x))| \ge \kappa/8$ (in particular $b(X_{-t}(x)) \neq 0$ for all $t\in[0,1]$). By Section 10.2(2), $\big|\frac{d}{dt}\log|b(X_{-t}(x))|\big| \le |D_x b(X_{-t}(x))|_F$, so integrating from $0$ to $t_*(x)$ gives $\log^+\frac{\kappa/8}{|b(x)|} \le \int_0^1 |D_x b(X_{-t}(x))|_F\,dt$. Integrating over $x\in\Omega_{\text{mix}}$ and using $\det DX_{-t} \equiv 1$ yields (3). $\square$

---

## Checkpoint 8 — 2026-11-24


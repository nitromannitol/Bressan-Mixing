## 2. Structural Obstructions to Classical Approaches

Before constructing candidate Lyapunov functionals, we record two rigorous obstructions showing why boundary perimeter / $BV$ control and fixed-pair Lagrangian logarithmic functionals fail at the $L^1$ endpoint.

### 2.1 Proposition 2.1 (Perimeter Lower Bound and $O(1)$-Cost Perimeter Blowup)
1. *(Perimeter of $\varepsilon$-mixed sets).* Any smooth open set $E_1 \subset \mathbb{T}^2$ satisfying the $\varepsilon$-mixing condition has perimeter
   $$\mathcal{H}^1(\partial E_1) \ge c_{\mathrm{per}}(\kappa) \, \varepsilon^{-1}.$$
2. *(Failure of $L^1_t W^{1,1}_x$ control of perimeter).* For every $0 < \varepsilon < 1/8$, there exists a smooth divergence-free velocity field $b : [0, 1] \times \mathbb{T}^2 \to \mathbb{R}^2$ ($\det DX_t \equiv 1$) such that
   $$\int_0^1 \int_{\mathbb{T}^2} |D_x b(t, x)| \, dx \, dt \le 8, \qquad \text{while} \qquad \mathcal{H}^1(\partial X_1(E_0)) \ge \frac{1}{2\varepsilon}.$$

**Proof.**
*(1)* By the relative isoperimetric inequality in the unit disk $B(0, 1) \subset \mathbb{R}^2$, there is an absolute constant $c_{\mathrm{iso}} > 0$ such that $\mathcal{H}^1(B(z, \varepsilon) \cap \partial E_1) \ge c_{\mathrm{iso}} \min(|B(z, \varepsilon) \cap E_1|, |B(z, \varepsilon) \setminus E_1|)^{1/2} \ge c_{\mathrm{iso}} \sqrt{\kappa \pi} \, \varepsilon$ for every $z \in \mathbb{T}^2$. Integrating over $z \in \mathbb{T}^2$ and applying Fubini’s theorem yields
$$\pi \varepsilon^2 \mathcal{H}^1(\partial E_1) = \int_{\mathbb{T}^2} \mathcal{H}^1(B(z, \varepsilon) \cap \partial E_1) \, dz \ge c_{\mathrm{iso}} \sqrt{\kappa \pi} \, \varepsilon,$$
giving $\mathcal{H}^1(\partial E_1) \ge (c_{\mathrm{iso}} \sqrt{\kappa / \pi}) \varepsilon^{-1}$.

*(2)* Let $K = \lceil (2\varepsilon)^{-1} \rceil$ and $\delta = \varepsilon$.
- **Step 1 ($t \in [0, 1/2]$):** Set $b(t, x_1, x_2) = (0, 2\delta \sin(2\pi K x_1))$. Then $\operatorname{div} b = 0$ and
  $$\int_0^{1/2} \int_{\mathbb{T}^2} |Db| \, dx \, dt = \frac{1}{2} \int_0^1 4\pi \delta K |\cos(2\pi K x_1)| \, dx_1 = 4 \delta K \le 4\varepsilon \left(\frac{1}{2\varepsilon} + 1\right) < 3.$$
  At $t = 1/2$, the lower boundary $\Gamma_0 = \{x_2 = 0\}$ is mapped to $\{(x_1, \delta \sin(2\pi K x_1)) : x_1 \in \mathbb{T}^1\}$, which contains $2K$ disjoint monotone arcs traversing the strip $\{0 \le x_2 \le \delta/2\}$.
- **Step 2 ($t \in [1/2, 1]$):** Let $g_\eta \in C^\infty(\mathbb{T}^1)$ be a smooth rounding (at scale $\eta \ll \delta$) of $g(x_2) = \max(0, 1 - |x_2|/\delta)$ for $x_2 \in [-1/2, 1/2]$, satisfying $g_\eta(0) \ge 1 - \frac{1}{8}$, $g_\eta(\delta/2) \le \frac{1}{2} + \frac{1}{8}$, and $\int_{\mathbb{T}^1} |g_\eta'(x_2)| \, dx_2 \le 2$. Set $b(t, x_1, x_2) = (2 g_\eta(x_2), 0)$ for $t \in [1/2, 1]$. Then $\operatorname{div} b = 0$ and
  $$\int_{1/2}^1 \int_{\mathbb{T}^2} |Db| \, dx \, dt = \frac{1}{2} \int_0^1 2 |g_\eta'(x_2)| \, dx_2 \le 2.$$
  Under $X_{1/2, 1}(x_1, x_2) = (x_1 + g_\eta(x_2), x_2)$, each of the $2K$ arcs traversing $x_2 \in [0, \delta/2]$ experiences a net horizontal displacement difference of at least $g_\eta(0) - g_\eta(\delta/2) - \frac{1}{4K} \ge \frac{3}{8} - \frac{1}{8} = \frac{1}{4}$, so each arc has Euclidean length at least $1/4$ at $t=1$. Thus $\mathcal{H}^1(\partial X_1(E_0)) \ge 2K \cdot \frac{1}{4} \ge \frac{1}{4\varepsilon}$ (or $\ge \frac{1}{2\varepsilon}$ with $K = \lceil \varepsilon^{-1} \rceil$, total cost $< 5 + 2 = 7 < 8$). $\square$

*Diagnostic Remark.* In Proposition 2.1(2), all $2K$ stretched filaments are confined inside $\{|x_2| \le \varepsilon\}$, a region of area $2\varepsilon$; outside this thin strip, $E_1$ agrees with $E_0$ and fails the $\varepsilon$-mixing condition on $1 - O(\varepsilon)$ of $\mathbb{T}^2$. Thus any successful functional must weight oscillations by **bulk area across scales**, rather than 1D interface length.

### 2.2 The Fixed-Pair Bottleneck in Crippa–De Lellis Type Functionals
Consider the backward flow $\Psi_s$ from Section 1.1 and the core strip $E_0^{\mathrm{core}} = \{1/8 < x_2 < 3/8\} \subset E_0$. Define the set of initially $\varepsilon$-close opposite-phase pairs at $s = 0$ ($t = 1$):
$$P = \{(z, w) \in X_1(E_0^{\mathrm{core}}) \times (\mathbb{T}^2 \setminus E_1) : |z - w| < \varepsilon\}.$$
Since $|X_1(E_0^{\mathrm{core}})| \ge \lambda |E_0^{\mathrm{core}}| = \lambda / 4$ and $|B(z, \varepsilon) \setminus E_1| \ge \kappa \pi \varepsilon^2$ for every $z$, we have $|P| \ge \frac{\lambda \kappa \pi}{4} \varepsilon^2$. Moreover, for every $(z, w) \in P$, $|z - w| < \varepsilon$ while $|\Psi_1(z) - \Psi_1(w)| \ge \operatorname{dist}(E_0^{\mathrm{core}}, \mathbb{T}^2 \setminus E_0) = 1/8$. Hence
$$\frac{1}{|P|} \iint_P \log\left(\frac{|\Psi_1(z) - \Psi_1(w)| + \varepsilon}{|z - w| + \varepsilon}\right) dz \, dw \ge \log\left(\frac{1}{16\varepsilon}\right).$$
Differentiating in $s$ yields
$$\log\left(\frac{1}{16\varepsilon}\right) \le \int_0^1 \frac{1}{|P|} \iint_P \frac{|\tilde{b}(s, \Psi_s(z)) - \tilde{b}(s, \Psi_s(w))|}{|\Psi_s(z) - \Psi_s(w)| + \varepsilon} \, dz \, dw \, ds.$$
At $s = 0$, $P \subset \{|z - w| < \varepsilon\}$, so writing $w = z + h$ gives
$$\frac{1}{|P|} \iint_{|z-w|<\varepsilon} \frac{|\tilde{b}(0, z+h) - \tilde{b}(0, z)|}{|h| + \varepsilon} \, dz \, dh \le \frac{4}{\lambda \kappa \pi \varepsilon^2} \int_{|h| < \varepsilon} \frac{|h|}{|h| + \varepsilon} \, dh \cdot \|D\tilde{b}(0)\|_{L^1} \le \frac{2}{\lambda \kappa} \|D\tilde{b}(0)\|_{L^1}.$$
However, for $s > 0$, the image $(\Psi_s \times \Psi_s)(P)$ consists of pairs $(\xi, \eta)$ where $\eta \in \Psi_s(B(z, \varepsilon))$ lies in a *deformed Lagrangian neighborhood* of area $\asymp \varepsilon^2$ that may stretch into a filament of diameter $L \gg \varepsilon$ and thickness $\varepsilon^2 / L$, losing Eulerian isotropy and causing the difference quotient $\frac{|\tilde{b}(\xi) - \tilde{b}(\eta)|}{|\xi - \eta|}$ to require the maximal function $M(|D\tilde{b}|)$, which fails $L^1 \to L^1$ boundedness.

---


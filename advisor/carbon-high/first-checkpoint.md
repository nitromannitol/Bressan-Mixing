# Independent Research on Bressan’s Mixing Conjecture

## 1. Problem Statement and Equivalent Reformulations

Let $\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$ be the flat unit torus with Lebesgue measure $|\cdot|$, and let
$$E_0 = \{(x_1, x_2) \in \mathbb{T}^2 : 0 < x_2 < 1/2\}.$$
Let $b : [0, 1] \times \mathbb{T}^2 \to \mathbb{R}^2$ be a smooth time-dependent velocity field generating the flow $X_t : \mathbb{T}^2 \to \mathbb{T}^2$:
$$\partial_t X_t(x) = b(t, X_t(x)), \qquad X_0(x) = x.$$
Fix parameters $0 < \lambda \le 1$, $0 < \kappa < 1/2$, and $0 < \varepsilon < 1/4$. Assume:
1. **Uniform near-incompressibility:** For all $(t, x) \in [0, 1] \times \mathbb{T}^2$,
   $$\lambda \le \det D X_t(x) \le \lambda^{-1}.$$
2. **Scale-$\varepsilon$ geometric mixing at $t=1$:** Setting $E_1 = X_1(E_0)$, every Euclidean disk $B(z, \varepsilon) \subset \mathbb{T}^2$ of radius $\varepsilon$ satisfies
   $$\kappa |B(z, \varepsilon)| \le |B(z, \varepsilon) \cap E_1| \le (1 - \kappa) |B(z, \varepsilon)|.$$

**Goal (Bressan’s Mixing Conjecture).** Prove that there exists $c(\kappa, \lambda) > 0$ such that for all sufficiently small $\varepsilon > 0$,
$$\int_0^1 \int_{\mathbb{T}^2} |D_x b(t, x)| \, dx \, dt \ge c(\kappa, \lambda) \log(1/\varepsilon).$$
Here $|D_x b|$ denotes the Euclidean (Frobenius or operator; all matrix norms on $\mathbb{R}^{2\times 2}$ are equivalent up to universal constants, with $|A|_{\mathrm{op}} \le |A|_{\mathrm{F}} \le \sqrt{2}|A|_{\mathrm{op}}$) norm of the spatial Jacobian matrix $D_x b(t, x)$.

### 1.1 Time-Reversal Symmetry
Define the backward-from-$t=1$ flow $\Psi_s(z) := X_{1-s}(X_1^{-1}(z))$ for $s \in [0, 1]$. Differentiating $X_{1-s}(x)$ at $x = X_1^{-1}(z)$ gives
$$\partial_s \Psi_s(z) = -b(1 - s, \Psi_s(z)), \qquad \Psi_0(z) = z, \qquad \Psi_1(z) = X_1^{-1}(z).$$
Thus $\Psi_s$ is the forward flow of $\tilde{b}(s, z) := -b(1 - s, z)$, which satisfies:
- $\int_0^1 \int_{\mathbb{T}^2} |D_z \tilde{b}(s, z)| \, dz \, ds = \int_0^1 \int_{\mathbb{T}^2} |D_x b(t, x)| \, dx \, dt$,
- $\det D\Psi_s(z) = \frac{\det DX_{1-s}(X_1^{-1}(z))}{\det DX_1(X_1^{-1}(z))} \in [\lambda^2, \lambda^{-2}]$ for all $(s, z) \in [0, 1] \times \mathbb{T}^2$,
- $\Psi_1(E_1) = E_0$ ("unmixing" an $\varepsilon$-mixed set $E_1$ back to the strip $E_0$).

---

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

## 3. Multiscale Eulerian Variance Functional $\mathcal{Q}_\varepsilon$

Motivated by the observation that Eulerian balls preserve isotropy at every time $t$, define for any measurable $f : \mathbb{T}^2 \to \mathbb{R}$ and scale $r \in (0, 1/2)$ the local $L^2$ oscillation at scale $r$:
$$V_r(f) := \frac{1}{2\pi r^2} \int_{\mathbb{T}^2} \int_{|h| < r} |f(x + h) - f(x)|^2 \, dh \, dx,$$
and the logarithmic multiscale functional
$$\mathcal{Q}_\varepsilon(f) := \int_{4\varepsilon}^{1/4} V_r(f) \, \frac{dr}{r}.$$

### 3.1 Lemma 3.1 (Sharp Endpoint Contrast for $\mathcal{Q}_\varepsilon$)
Assume $0 < \varepsilon < 1/32$. Then:
1. *(Initial unmixed strip).* $\mathcal{Q}_\varepsilon(\mathbf{1}_{E_0}) \le \frac{1}{3\pi}$.
2. *(Mixed state at $t = 1$).* If $E_1 \subset \mathbb{T}^2$ satisfies $\kappa |B(y, \varepsilon)| \le |B(y, \varepsilon) \cap E_1| \le (1-\kappa)|B(y, \varepsilon)|$ for every $\varepsilon$-disk, then for every $r \in [2\varepsilon, 1/2]$ and every $z \in \mathbb{T}^2$,
   $$\frac{\kappa}{4} |B(z, r)| \le |B(z, r) \cap E_1| \le \left(1 - \frac{\kappa}{4}\right) |B(z, r)|,$$
   and consequently for every $r \in [4\varepsilon, 1/4]$, $V_r(\mathbf{1}_{E_1}) \ge \frac{\kappa^2}{64}$, yielding
   $$\mathcal{Q}_\varepsilon(\mathbf{1}_{E_1}) \ge \frac{\kappa^2}{64} \log\left(\frac{1}{16\varepsilon}\right).$$

**Proof.**
*(1)* For $f_0 = \mathbf{1}_{E_0}$ and $0 < r \le 1/4$, $|f_0(x+h) - f_0(x)|^2 = 1$ with $|h| < r$ and $x \in E_0$ occurs only when $x_2 \in (0, r)$ and $x_2 + h_2 \le 0$, or $x_2 \in (1/2 - r, 1/2)$ and $x_2 + h_2 \ge 1/2$. By symmetry,
$$V_r(\mathbf{1}_{E_0}) = \frac{1}{\pi r^2} \int_{E_0} |B(x, r) \setminus E_0| \, dx = \frac{2}{\pi r^2} \int_0^r \left(r^2 \arccos\frac{s}{r} - s\sqrt{r^2 - s^2}\right) ds = \frac{4}{3\pi} r.$$
Integrating $V_r(\mathbf{1}_{E_0}) / r = \frac{4}{3\pi}$ over $r \in [4\varepsilon, 1/4]$ gives $\mathcal{Q}_\varepsilon(\mathbf{1}_{E_0}) = \frac{4}{3\pi}(1/4 - 4\varepsilon) \le \frac{1}{3\pi}$.

*(2)* Fix $r \in [2\varepsilon, 1/2]$ and $z \in \mathbb{T}^2$. For every $y \in B(z, r - \varepsilon)$, we have $B(y, \varepsilon) \subset B(z, r)$. By Fubini’s theorem,
$$\pi \varepsilon^2 |B(z, r) \cap E_1| \ge \int_{B(z, r - \varepsilon)} |B(y, \varepsilon) \cap E_1| \, dy \ge \kappa \pi \varepsilon^2 |B(z, r - \varepsilon)| = \kappa \pi \varepsilon^2 \cdot \pi (r - \varepsilon)^2.$$
Since $r \ge 2\varepsilon$, $(r - \varepsilon)^2 \ge (r/2)^2 = r^2 / 4$, so $|B(z, r) \cap E_1| \ge \frac{\kappa}{4} |B(z, r)|$. Applying the same argument to $\mathbb{T}^2 \setminus E_1$ gives $|B(z, r) \setminus E_1| \ge \frac{\kappa}{4} |B(z, r)|$.

Now fix $r \in [4\varepsilon, 1/4]$, so $r/2 \ge 2\varepsilon$. Integrating over $z \in \mathbb{T}^2$ gives
$$\left(\frac{\kappa}{4} \frac{\pi r^2}{4}\right)^2 \le \int_{\mathbb{T}^2} |B(z, r/2) \cap E_1| \, |B(z, r/2) \setminus E_1| \, dz = \iint_{\mathbb{T}^2 \times \mathbb{T}^2} \mathbf{1}_{E_1}(x) \mathbf{1}_{E_1^c}(y) |B(x, r/2) \cap B(y, r/2)| \, dx \, dy.$$
Whenever $B(x, r/2) \cap B(y, r/2) \ne \emptyset$, we have $|y - x| < r$ and $|B(x, r/2) \cap B(y, r/2)| \le \pi (r/2)^2$. Hence
$$\frac{\kappa^2 \pi^2 r^4}{256} \le \frac{\pi r^2}{4} \iint_{|x - y| < r} \mathbf{1}_{E_1}(x) \mathbf{1}_{E_1^c}(y) \, dx \, dy = \frac{\pi^2 r^4}{4} V_r(\mathbf{1}_{E_1}),$$
so $V_r(\mathbf{1}_{E_1}) \ge \frac{\kappa^2}{64}$. Integrating against $dr/r$ on $[4\varepsilon, 1/4]$ yields the result. $\square$

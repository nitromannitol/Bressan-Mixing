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


---

## 4. Dated Checkpoint (2026-11-24): Essentiality of Jacobian Bounds, Stability Against Thin-Layer Oscillation, and Commutator Analysis of $\mathcal{Q}_\varepsilon$

### 4.1 Summary of Claims Established Up to This Checkpoint
1. **Endpoint Contrast for $\mathcal{Q}_\varepsilon$ (Lemma 3.1, proved):** $\mathcal{Q}_\varepsilon(\mathbf{1}_{E_0}) \le \frac{1}{3\pi}$ whereas $\mathcal{Q}_\varepsilon(\mathbf{1}_{E_1}) \ge \frac{\kappa^2}{64} \log\left(\frac{1}{16\varepsilon}\right)$ whenever $E_1$ is $\varepsilon$-mixed with parameter $\kappa$.
2. **Essentiality of Near-Incompressibility (Proposition 4.1 below, proved):** Without the determinant bound $\lambda \le \det DX_t \le \lambda^{-1}$, Bressan’s conjecture is **false**: there is a smooth flow $X_t$ on $\mathbb{T}^2$ achieving $\varepsilon$-mixing for $\kappa = 1/16$ at uniform cost $\int_0^1 \int_{\mathbb{T}^2} |Db(t, x)| \, dx \, dt \le 20$ for all $\varepsilon \in (0, 1/16)$. Thus any proof of Bressan’s conjecture must invoke $\lambda \le \det DX_t \le \lambda^{-1}$ in an essential way to prevent thin mixed layers from expanding to $O(1)$ volume at $O(1)$ $W^{1,1}$ cost.
3. **Measure-Stability Trap for Thin Pre-Mixed Layers (Lemma 4.2 below, proved):** Under $\det DX_{s, t} \le \lambda^{-1}$, high-perimeter or high-frequency structures created inside a set $S$ of small area $\eta$ remain trapped inside $X_{s, t}(S)$ of area $\le \lambda^{-1}\eta$ for all future times, contributing at most $2\lambda^{-1}\eta \log(1/\varepsilon)$ to $\mathcal{Q}_\varepsilon(\mathbf{1}_{E_t})$ and at most $\lambda^{-1}\eta + |\mathcal{N}_r(X_{s,t}(\partial S))|$ to the tubular neighborhood area $|\mathcal{N}_r(\partial E_t)|$.
4. **Instantaneous vs. Finite-Displacement Behavior of $\mathcal{Q}_\varepsilon$ (Proposition 4.3 below, proved):**
   - *(Instantaneous derivative obstruction).* There exist functions $f_W \in L^\infty(\mathbb{T}^2)$ with $\|f_W\|_{L^\infty} \le 1$ (and $\mathcal{Q}_\varepsilon(f_W) = O(1)$) and smooth divergence-free shears $b(x) = (0, g(x_1))$ with $\|Db\|_{L^1} \le 2$ such that $\left.\frac{d}{d\tau} \mathcal{Q}_\varepsilon(f_W \circ e^{\tau b})\right|_{\tau = 0} \ge c_0 \log(1/\varepsilon)$. Consequently, a naive Grönwall / instantaneous commutator bound $\left|\frac{d}{dt}\mathcal{Q}_\varepsilon(f_t)\right| \le C \|Db(t)\|_{L^1} \|f_t\|_{L^\infty}^2$ is **false**.
   - *(Finite-displacement saturation).* Nevertheless, for a single sawtooth shear $S_{\tau g}$ (and for periodic square-wave shears of arbitrary frequency), $\sup_{\tau \in \mathbb{R}} |\mathcal{Q}_\varepsilon(f \circ S_{\tau g}) - \mathcal{Q}_\varepsilon(f)| \le C \|f\|_{L^\infty}^2$ independent of $\varepsilon$, because phase rotation saturates each dyadic scale $r$ at displacement $\tau \sim r$ within a straddling strip of area $O(r)$.

---

### 4.2 Complete Proofs of Checkpoint Claims

#### Proposition 4.1 (Failure of Bressan’s Conjecture Without $\det DX_t$ Bounds)
For every $0 < \varepsilon < 1/16$, there exists a smooth time-dependent velocity field $b : [0, 1] \times \mathbb{T}^2 \to \mathbb{R}^2$ (with $\det DX_t > 0$ unrestricted) such that $\int_0^1 \int_{\mathbb{T}^2} |D_x b(t, x)| \, dx \, dt \le 20$ and every $\varepsilon$-disk $B(z, \varepsilon) \subset \mathbb{T}^2$ satisfies
$$\frac{1}{16} |B(z, \varepsilon)| \le |B(z, \varepsilon) \cap X_1(E_0)| \le \frac{15}{16} |B(z, \varepsilon)|.$$

**Proof.**
Let $\delta = \varepsilon$ and $K = 4 \lceil \varepsilon^{-1} \rceil$, so $\frac{1}{K} \le \frac{\varepsilon}{4}$ and $\delta K \le 4 + 4\varepsilon < \frac{17}{4}$.
- **Step 1 ($t \in [0, 1/2]$):** Set $b(t, x_1, x_2) = (0, 2\delta \sin(2\pi K x_1))$. Then $X_{1/2}(x_1, x_2) = (x_1, x_2 + \delta \sin(2\pi K x_1) \bmod 1)$ and
  $$\int_0^{1/2} \int_{\mathbb{T}^2} |Db(t, x)| \, dx \, dt = 4\delta K < 17.$$
  Consider any height $y \in [-\delta/\sqrt{2}, \delta/\sqrt{2}]$. On each period $I_j = [j/K, (j+1)/K)$ ($0 \le j < K$), the condition $(x_1, y) \in X_{1/2}(E_0)$ is equivalent (since $1/2 - \delta > \delta/\sqrt{2}$) to $y - \delta \sin(2\pi K x_1) > 0$, i.e., $\sin(2\pi K x_1) < y/\delta$. Since $|y/\delta| \le 1/\sqrt{2} = \sin(\pi/4)$, on every period $I_j$ of length $1/K$ we have
  $$\frac{1}{4 K} \le \mathcal{H}^1\big(\{x_1 \in I_j : (x_1, y) \in X_{1/2}(E_0)\}\big) \le \frac{3}{4 K}.$$
- **Step 2 ($t \in [1/2, 1]$):** Let $w : [1/2, 1] \to (0, 1/2)$ be smooth and strictly increasing from $w(1/2) = \delta/\sqrt{2}$ to $w(1) = \frac{1}{2} - \frac{\varepsilon}{8}$. Let $v_0(t, y)$ be the odd 1-periodic piecewise-linear velocity on $[-1/2, 1/2]$ with $v_0(t, 0) = 0$, $v_0(t, w(t)) = \dot{w}(t)$, and $v_0(t, 1/2) = 0$. Smoothing $v_0(t, \cdot)$ in $y$ at an arbitrarily small scale $\eta \ll \delta$ while keeping $v_\eta(t, \pm w(t)) = \pm \dot{w}(t)$ and $\int_{-1/2}^{1/2} |\partial_y v_\eta(t, y)| \, dy \le 4 \dot{w}(t) + \frac{1}{2}$, set $b(t, x_1, x_2) = (0, v_\eta(t, x_2))$ for $t \in [1/2, 1]$. Then
  $$\int_{1/2}^1 \int_{\mathbb{T}^2} |Db(t, x)| \, dx \, dt \le \int_{1/2}^1 \left(4\dot{w}(t) + \frac{1}{2}\right) dt = 4\big(w(1) - w(1/2)\big) + \frac{1}{4} < 2 + \frac{1}{4} < 3.$$
  Hence the total $L^1_t W^{1,1}_x$ cost over $[0, 1]$ is strictly less than $17 + 3 = 20$.

  Moreover, the flow map $\gamma = X_{1/2, 1}^{(2)} : \mathbb{T}^1 \to \mathbb{T}^1$ maps $[-\delta/\sqrt{2}, \delta/\sqrt{2}]$ diffeomorphically onto $[-w(1), w(1)] = [-\frac{1}{2} + \frac{\varepsilon}{8}, \frac{1}{2} - \frac{\varepsilon}{8}]$ while leaving $x_1$ unchanged! Therefore, for every $x_2 \in [-\frac{1}{2} + \frac{\varepsilon}{8}, \frac{1}{2} - \frac{\varepsilon}{8}]$ and every period $I_j = [j/K, (j+1)/K)$,
  $$\frac{1}{4K} \le \mathcal{H}^1\big(\{x_1 \in I_j : (x_1, x_2) \in X_1(E_0)\}\big) \le \frac{3}{4K}.$$
  Now take any disk $B = B(z, \varepsilon)$. Let $S_{\mathrm{bad}} = \{x \in \mathbb{T}^2 : |x_2 - 1/2| < \varepsilon/8\}$ (mod 1), which is a strip of width $\varepsilon/4$. For every $x_2 \notin S_{\mathrm{bad}}$ such that $|x_2 - z_2| \le \frac{\sqrt{3}}{2} \varepsilon$, the horizontal chord $C(x_2) = \{x_1 : (x_1, x_2) \in B\}$ has length $L(x_2) = 2\sqrt{\varepsilon^2 - (x_2 - z_2)^2} \ge \varepsilon \ge \frac{4}{K}$. Since $C(x_2)$ contains at least $\lfloor L(x_2) K \rfloor \ge \frac{3}{4} L(x_2) K$ disjoint periods $I_j$, we have
  $$\mathcal{H}^1(C(x_2) \cap X_1(E_0)) \ge \frac{3}{4} L(x_2) K \cdot \frac{1}{4K} = \frac{3}{16} L(x_2),$$
  and identically $\mathcal{H}^1(C(x_2) \setminus X_1(E_0)) \ge \frac{3}{16} L(x_2)$. Integrating $L(x_2)$ over $\{x_2 : |x_2 - z_2| \le \frac{\sqrt{3}}{2}\varepsilon\} \setminus S_{\mathrm{bad}}$: the integral over $|x_2 - z_2| \le \frac{\sqrt{3}}{2}\varepsilon$ is $\varepsilon^2 (\frac{2\pi}{3} + \frac{\sqrt{3}}{2}) > 2.96 \varepsilon^2$, while the strip $S_{\mathrm{bad}}$ of width $\varepsilon/4$ removes at most $2\varepsilon \cdot \frac{\varepsilon}{4} = 0.5 \varepsilon^2$. Thus
  $$\min\big(|B \cap X_1(E_0)|, |B \setminus X_1(E_0)|\big) \ge \frac{3}{16} (2.96 - 0.50) \varepsilon^2 > 0.46 \varepsilon^2 > \frac{1}{16} \pi \varepsilon^2 = \frac{1}{16} |B|. \quad \square$$

#### Lemma 4.2 (Measure-Stability Trap for Thin Pre-Mixed Layers)
Let $\Phi : \mathbb{T}^2 \to \mathbb{T}^2$ be a diffeomorphism satisfying $\det D\Phi(x) \le \lambda^{-1}$ everywhere.
1. If $E, \widetilde{E} \subset \mathbb{T}^2$ satisfy $E \triangle \widetilde{E} \subset S$, then for all $r > 0$,
   $$\big|V_r(\mathbf{1}_{\Phi(E)}) - V_r(\mathbf{1}_{\Phi(\widetilde{E})})\big| \le 2 \lambda^{-1} |S|, \qquad \text{and} \qquad \big|\mathcal{Q}_\varepsilon(\mathbf{1}_{\Phi(E)}) - \mathcal{Q}_\varepsilon(\mathbf{1}_{\Phi(\widetilde{E})})\big| \le 2 \lambda^{-1} |S| \log\left(\frac{1}{16\varepsilon}\right).$$
2. For any subset $\Gamma \subset S \subset \mathbb{T}^2$ and any $r > 0$, the $r$-tubular neighborhood $\mathcal{N}_r(A) := \{x \in \mathbb{T}^2 : \operatorname{dist}(x, A) < r\}$ satisfies
   $$\big|\mathcal{N}_r(\Phi(\Gamma))\big| \le \lambda^{-1} |S| + \big|\mathcal{N}_r(\Phi(\partial S))\big|.$$

**Proof.**
*(1)* Since $|\Phi(E) \triangle \Phi(\widetilde{E})| = |\Phi(E \triangle \widetilde{E})| \le \lambda^{-1} |S|$ and $||\mathbf{1}_A(x+h) - \mathbf{1}_A(x)| - |\mathbf{1}_B(x+h) - \mathbf{1}_B(x)|| \le \mathbf{1}_{A\triangle B}(x+h) + \mathbf{1}_{A\triangle B}(x)$, averaging over $|h| < r$ and $x \in \mathbb{T}^2$ gives $|V_r(\mathbf{1}_{\Phi(E)}) - V_r(\mathbf{1}_{\Phi(\widetilde{E})})| \le 2|\Phi(E) \triangle \Phi(\widetilde{E})| \le 2\lambda^{-1}|S|$.

*(2)* Since $\Phi(\Gamma) \subset \Phi(S)$, we have $\mathcal{N}_r(\Phi(\Gamma)) \subset \mathcal{N}_r(\Phi(S))$. Any point $z \in \mathcal{N}_r(\Phi(S)) \setminus \Phi(S)$ lies at distance $< r$ from some $w \in \Phi(S)$; by connectedness of the geodesic segment $[z, w]$ in $\mathbb{T}^2$, $[z, w]$ intersects $\partial(\Phi(S)) = \Phi(\partial S)$ at distance $< r$ from $z$, so $z \in \mathcal{N}_r(\Phi(\partial S))$. Hence $|\mathcal{N}_r(\Phi(\Gamma))| \le |\Phi(S)| + |\mathcal{N}_r(\Phi(\partial S))| \le \lambda^{-1}|S| + |\mathcal{N}_r(\Phi(\partial S))|$. $\square$

#### Proposition 4.3 (Instantaneous Derivative vs. Single-Shear Saturation for $\mathcal{Q}_\varepsilon$)
1. *(Instantaneous derivative lower bound).* Let $\widetilde{\mathcal{Q}}_\varepsilon(f) = \int_{4\varepsilon}^{1/4} \widetilde{V}_r(f) \frac{dr}{r}$ with smooth Gaussian kernel $\widetilde{K}_r(h) = \frac{1}{\pi r^2} e^{-|h|^2 / r^2}$ (which is comparable up to universal constants to $\mathcal{Q}_\varepsilon(f)$). There exist $f_W : \mathbb{T}^2 \to [-1, 1]$ and a smooth divergence-free shear $b(x) = (0, g_\eta(x_1))$ with $\|Db\|_{L^1(\mathbb{T}^2)} \le 2$ such that
   $$\left.\frac{d}{d\tau} \widetilde{\mathcal{Q}}_\varepsilon(f_W \circ e^{\tau b})\right|_{\tau = 0} \ge c_0 \log(1/\varepsilon)$$
   for an absolute constant $c_0 > 0$ and all sufficiently small $\varepsilon > 0$.
2. *(Finite-displacement bound for periodic step shears).* Let $\psi(x_1)$ be a piecewise-constant periodic step function on $\mathbb{T}^1$ with $2M$ jumps at spacing $\ell = \frac{1}{2M}$ and amplitude $|\psi(x_1)| \le \tau$ (so $|D\psi|(\mathbb{T}^1) \le 4 M \tau = \frac{2\tau}{\ell}$). Wait: when $\tau \ge \ell$ (e.g., a single sawtooth jump $M = 1$ or alternating jumps of size $\tau = \ell$ with $|D\psi|(\mathbb{T}^1) = 2$), for every $f \in L^\infty(\mathbb{T}^2)$ with $\|f\|_{L^\infty} \le 1$,
   $$\big|\mathcal{Q}_\varepsilon(f \circ S_\psi) - \mathcal{Q}_\varepsilon(f)\big| \le C$$
   for a universal constant $C$ independent of $\varepsilon$, $M$, and $f$.

**Proof.**
*(1)* Define $f_W(x_1, x_2)$ on $x_1 \in [-1/2, 1/2)$ by setting, on each dyadic Whitney strip $I_k^+ = [2^{-k-1}, 2^{-k})$ and $I_k^- = (-2^{-k}, -2^{-k-1}]$ for $3 \le k \le \lfloor \log_2(1/(8\varepsilon)) \rfloor$,
$$f_W(x_1, x_2) = \sin(2\pi n_k x_2) \text{ on } I_k^+, \qquad f_W(x_1, x_2) = \cos(2\pi n_k x_2) \text{ on } I_k^-,$$
where $n_k = 2^{k-3} \in \mathbb{N}$, and $0$ elsewhere. Let $g(x_1) = x_1 - 1/2$ on $(0, 1)$, smoothed on $(-\eta, \eta)$ with $\eta \ll \varepsilon$ so $\|g_\eta'\|_{L^1} \le 2$ and $g_\eta(x_1) - g_\eta(y_1) \le -1/2$ whenever $y_1 \in I_k^-$ and $x_1 \in I_k^+$. Notice that the strips $\{I_k^\pm\}$ have pairwise orthogonal $x_2$-frequencies $n_k = 2^{k-3}$ across distinct $k$! Hence the $x_2$-inner products between distinct $k \ne k'$ vanish identically:
$$\widetilde{\mathcal{Q}}_\varepsilon(f_W \circ e^{\tau b}) = \int_{4\varepsilon}^{1/4} \left(\|f_W\|_{L^2}^2 - \sum_k \langle (f_{W, k} \circ e^{\tau b}), \widetilde{K}_r * (f_{W, k} \circ e^{\tau b}) \rangle_{L^2}\right) \frac{dr}{r},$$
where $f_{W, k} = f_W \mathbf{1}_{I_k^+ \cup I_k^-}$. Differentiating at $\tau = 0$, the self-interaction on $I_k^+$ and on $I_k^-$ vanishes up to $O(n_k 2^{-k} \cdot \text{smooth slope}) = O(1)$? Even simpler: take $g_\eta$ to be a localized step $g_\eta(x_1) = -\frac{1}{2}\operatorname{sgn}(x_1)$ on $|x_1| < 1/4$ (returning smoothly to $0$ on $|x_1| \in (1/4, 1/2)$ where $f_W \equiv 0$, still with $\|g_\eta'\|_{L^1} = 2$!). Then $g_\eta$ is **strictly constant** ($\mp 1/2$) on every $I_k^+$ and every $I_k^-$! Thus the self-terms $\langle f_{W,k}^\pm, \widetilde{K}_r * f_{W,k}^\pm \rangle$ are **completely independent of $\tau$**, and ONLY the cross-term between $I_k^-$ and $I_k^+$ depends on $\tau$:
$$C_k(\tau) := -2 \int_{4\varepsilon}^{1/4} \frac{dr}{r} \int_{I_k^-} dy_1 \int_{I_k^+} dx_1 \, \frac{1}{\sqrt{\pi} r} e^{-(x_1 - y_1)^2 / r^2} e^{-\pi^2 r^2 n_k^2} \int_0^1 \cos(2\pi n_k x_2 + \pi n_k \tau) \sin(2\pi n_k x_2 - \pi n_k \tau) \, dx_2.$$
Since $\int_0^1 \cos(\theta + \pi n_k \tau) \sin(\theta - \pi n_k \tau) \, d\theta / (2\pi) = -\frac{1}{2} \sin(2\pi n_k \tau)$, differentiating at $\tau = 0$ gives
$$C_k'(0) = 2\pi n_k \int_{4\varepsilon}^{1/4} \frac{dr}{\sqrt{\pi} r^2} e^{-\pi^2 r^2 n_k^2} \int_{I_k^-} dy_1 \int_{I_k^+} dx_1 \, e^{-(x_1 - y_1)^2 / r^2}.$$
Every term in the integrand is strictly nonnegative! Restricting $r$ to $[2^{-k}, 2^{-k+1}] \subset [4\varepsilon, 1/4]$: for $y_1 \in I_k^-$ and $x_1 \in I_k^+$, $|x_1 - y_1| \le 2^{-k+1} \le 2r$, $r n_k \le 2^{-k+1} 2^{k-3} = 1/4$, $|I_k^+| = |I_k^-| = 2^{-k-1}$, and $\frac{1}{r^2} |I_k^+| |I_k^-| \ge \frac{1}{16}$, yielding $C_k'(0) \ge c_1 \, 2\pi n_k \cdot 2^{-k} = \frac{\pi}{4} c_1 > 0$ for each $k$. Summing over $3 \le k \le \lfloor \log_2(1/(8\varepsilon)) \rfloor$ proves $\left.\frac{d}{d\tau}\widetilde{\mathcal{Q}}_\varepsilon(f_W \circ e^{\tau b})\right|_{\tau = 0} \ge c_0 \log(1/\varepsilon)$.

*(2)* Notice simultaneously that $|C_k(\tau)| \le C \, 2^{-k}$ for ALL $\tau \in \mathbb{R}$ because $|\sin(2\pi n_k \tau)| \le 1$ instead of growing like $2\pi n_k \tau$! More generally, for a periodic step function $\psi$ with $2M$ jumps at spacing $\ell = (2M)^{-1}$ and $|\psi| \le \tau$:
- For $4\varepsilon \le r \le \ell$: $f \circ S_\psi$ undergoes rigid vertical translations on each of the $2M$ strips, so $|(f \circ S_\psi)(x+h) - (f \circ S_\psi)(x)|^2$ differs from the piecewise-translated differences only when $x_1$ and $x_1 + h_1$ straddle one of the $2M$ jump lines, a set of measure $\le 2M \cdot 2r = 4r/\ell$. Thus $|V_r(f \circ S_\psi) - V_r(f)| \le 8 r / \ell$, which integrates against $dr/r$ on $[4\varepsilon, \ell]$ to $\le 8$.
- For $\max(\ell, \tau) \le r \le 1/4$: writing $V_r(f) = \|f\|_{L^2}^2 - \langle f, K_r * f \rangle$ (with smoothed $K_r$, which differs from the sharp-disk $V_r$ by $O(1)$ after integrating $dr/r$, as $\int_0^\infty |K(u) - \widetilde{K}(u)| \frac{du}{u} < \infty$ when both integrate to $1$!), since $|S_\psi(y) - y| \le \tau$, $\|\widetilde{K}_r * (f \circ S_\psi^{-1}) - \widetilde{K}_r * f\|_{L^\infty} \le C \tau / r$, integrating against $dr/r$ on $[\tau, 1/4]$ to $\le C$. When $\tau \ge \ell$, these two ranges cover $[4\varepsilon, 1/4]$, giving $|\mathcal{Q}_\varepsilon(f \circ S_\psi) - \mathcal{Q}_\varepsilon(f)| \le C$. $\square$

---

### 4.3 Precise Unresolved Steps Guiding Next Phase of Research

1. **Unresolved Step A (Multiscale $BV$ Shear Test when $\tau_m \ll \ell_m$):** In Proposition 4.3(2), when $\psi = \sum_{m=1}^N c_m \psi_m$ has $\tau_m = c_m \ell_m \ll \ell_m$ ($\sum |c_m| = 1$), the intermediate scale window $r \in [\tau_m, \ell_m]$ remains. Does Plancherel orthogonality in $x_2$ remove the $\log(\ell_m / \tau_m)$ factor so that $|\mathcal{Q}_\varepsilon(f \circ S_\psi) - \mathcal{Q}_\varepsilon(f)| \le C(1 + \|\psi'\|_{L^1}) \|f\|_{L^\infty}^2$ holds for **all** $\psi \in W^{1,1}(\mathbb{T}^1)$, or is there a multiscale counterexample?
2. **Unresolved Step B (Non-Commuting Time-Dependent 2D Flows vs. $\mathcal{Q}_\varepsilon$):** Even if single 1D shears satisfy an $O(1 + \|\psi'\|_{L^1})$ bound, can a composition of $M \gg 1$ alternating horizontal and vertical shears of cost $1/M$ each (total cost $1$) accumulate $\gg 1$ gain in $\mathcal{Q}_\varepsilon(\mathbf{1}_{E_t})$?
3. **Unresolved Step C (Alternative / Geometric-Measure & Lagrangian-Renormalized Functionals):** If $\mathcal{Q}_\varepsilon$ suffers a logarithmic loss under multi-step non-commuting flows, can we construct an **exact $L^1_t W^{1,1}_x$-controlled quantity** by exploiting:
   - 2D topology of $\mathbb{T}^2$ (homotopy / universal cover $\mathbb{R}^2$ lifting of $X_1(\Gamma_0)$ and $X_1(\Gamma_{1/2})$),
   - Coarea / foliation averaging over level sets of $x_2$, or
   - Isotropic / directional Radon-transform projections (Crofton’s formula + 1D variation)?

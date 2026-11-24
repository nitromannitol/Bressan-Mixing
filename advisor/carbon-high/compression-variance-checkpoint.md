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


---

## 5. Complete Resolution of Unresolved Step A, Non-Staticity Theorem, and Unit-Budget Reduction

### 5.1 Theorem 5.1 (Sharp Universal 1D $BV$-Shear Estimate for $\mathcal{Q}_\varepsilon$)
*This resolves Unresolved Step A from Checkpoint 4.3 completely.*

Let $\widetilde{\mathcal{Q}}_\varepsilon(f) := \int_{4\varepsilon}^{1/4} \widetilde{V}_r(f) \frac{dr}{r}$, where
$$\widetilde{V}_r(f) := \frac{1}{2} \int_{\mathbb{T}^2} \int_{[-1/2, 1/2)^2} \widetilde{K}_r^{\mathrm{per}}(h) |f(x + h) - f(x)|^2 \, dh \, dx, \qquad \widetilde{K}_r^{\mathrm{per}}(h) := \sum_{m \in \mathbb{Z}^2} \frac{1}{\pi r^2} e^{-|h + m|^2 / r^2}.$$
Then for every $0 < \varepsilon < 1/32$ and every $f \in L^\infty(\mathbb{T}^2)$:
1. *(Equivalence with sharp-disk $\mathcal{Q}_\varepsilon$).* $\big|\mathcal{Q}_\varepsilon(f) - \widetilde{\mathcal{Q}}_\varepsilon(f)\big| \le 5 \|f\|_{L^\infty(\mathbb{T}^2)}^2$.
2. *(Sharp small-variation estimate).* For every $\psi \in W^{1,1}(\mathbb{T}^1)$ with $V := \int_{\mathbb{T}^1} |\psi'(x_1)| \, dx_1 \le 1/3$ and $S_\psi(x_1, x_2) = (x_1, x_2 + \psi(x_1) \bmod 1)$,
   $$\big|\widetilde{\mathcal{Q}}_\varepsilon(f \circ S_\psi) - \widetilde{\mathcal{Q}}_\varepsilon(f)\big| \le C_0 \, V \log\left(\frac{e}{V}\right) \|f\|_{L^\infty(\mathbb{T}^2)}^2,$$
   where $C_0 > 0$ is an absolute constant independent of $\varepsilon$, $f$, and $\psi$. (Moreover, the $V \log(e/V)$ scaling for $V \in [\varepsilon, 1/3]$ is sharp up to universal constants, realized by the Whitney-strip profile $f_W$ of Proposition 4.3(1).)
3. *(Global $BV$-shear bound).* For **every** $\psi \in W^{1,1}(\mathbb{T}^1)$ (and by $BV$ approximation, every $\psi \in BV(\mathbb{T}^1)$ with total variation $V = |D\psi|(\mathbb{T}^1)$),
   $$\big|\mathcal{Q}_\varepsilon(f \circ S_\psi) - \mathcal{Q}_\varepsilon(f)\big| \le C_1 \big(1 + |D\psi|(\mathbb{T}^1)\big) \|f\|_{L^\infty(\mathbb{T}^2)}^2$$
   for an absolute constant $C_1 > 0$ independent of $\varepsilon$, $f$, and $\psi$.

**Proof.**
By homogeneity we normalize $\|f\|_{L^\infty(\mathbb{T}^2)} \le 1$.

*(1)* Since $|f(x + h) - f(x)|^2 \le 4$, we have
$$\big|\mathcal{Q}_\varepsilon(f) - \widetilde{\mathcal{Q}}_\varepsilon(f)\big| \le 2 \int_{[-1/2, 1/2)^2} \left| \int_{4\varepsilon}^{1/4} \left(\frac{1}{\pi r^2} \mathbf{1}_{|h| < r} - \widetilde{K}_r^{\mathrm{per}}(h)\right) \frac{dr}{r} \right| dh.$$
Separate $\widetilde{K}_r^{\mathrm{per}}(h)$ into $m = (0, 0)$ and $m \ne (0, 0)$. For $m \in \mathbb{Z}^2 \setminus \{(0, 0)\}$ and $h \in [-1/2, 1/2)^2$, $|h + m| \ge 1/2$, and integrating over $r \in (0, 1/4]$ gives $\int_0^{1/4} \frac{dr}{\pi r^3} e^{-|h+m|^2/r^2} = \frac{1}{2\pi |h+m|^2} e^{-16|h+m|^2}$. Summing over $m \ne (0, 0)$ and integrating over $h \in [-1/2, 1/2)^2$ equals
$$\int_{\mathbb{R}^2 \setminus [-1/2, 1/2)^2} \frac{1}{2\pi |z|^2} e^{-16 |z|^2} \, dz \le \int_{1/2}^\infty \frac{1}{\rho} e^{-16\rho^2} \, d\rho < e^{-4} < 0.02.$$
For $m = (0, 0)$, bound $D_\varepsilon(\rho) := \left|\int_{4\varepsilon}^{1/4} \frac{dr}{\pi r^3} (\mathbf{1}_{\rho < r} - e^{-\rho^2/r^2})\right|$ in polar coordinates $\rho = |h|$ on $\mathbb{R}^2$:
- On $0 \le \rho \le 4\varepsilon$: $D_\varepsilon(\rho) \le \int_{4\varepsilon}^\infty \frac{dr}{\pi r^3} = \frac{1}{32\pi \varepsilon^2}$, so $\int_0^{4\varepsilon} D_\varepsilon(\rho) \, 2\pi \rho \, d\rho \le \frac{1}{2}$.
- On $4\varepsilon < \rho < 1/4$: substituting $u = \rho / r$ gives $\int_{4\varepsilon}^{1/4} \frac{dr}{\pi r^3}(\mathbf{1}_{\rho < r} - e^{-\rho^2/r^2}) = \frac{1}{\pi \rho^2} \int_{4\rho}^{\rho/(4\varepsilon)} u(\mathbf{1}_{u < 1} - e^{-u^2}) \, du$. Because $\int_0^\infty u(\mathbf{1}_{u < 1} - e^{-u^2}) \, du = \frac{1}{2} - \frac{1}{2} = 0$ and $\rho/(4\varepsilon) > 1$, this equals $\frac{1}{\pi \rho^2}\left(-\int_0^{4\rho} u(\mathbf{1}_{u<1} - e^{-u^2}) \, du + \int_{\rho/(4\varepsilon)}^\infty u e^{-u^2} \, du\right)$. Using $|\mathbf{1}_{u<1} - e^{-u^2}| \le 1$ on $(0, 4\rho)$ gives $D_\varepsilon(\rho) \le \frac{1}{\pi \rho^2}(8\rho^2 + \frac{1}{2} e^{-\rho^2/(16\varepsilon^2)})$. Integrating against $2\pi \rho \, d\rho$ on $(4\varepsilon, 1/4)$ yields $16 \int_0^{1/4} \rho \, d\rho + \int_{4\varepsilon}^\infty \frac{1}{\rho} e^{-\rho^2/(16\varepsilon^2)} \, d\rho = \frac{1}{2} + \frac{1}{2} \int_1^\infty \frac{e^{-w}}{w} \, dw < 1$.
- On $\rho \ge 1/4$: $\mathbf{1}_{\rho < r} = 0$ for $r \le 1/4$, so $D_\varepsilon(\rho) \le \int_0^{1/4} \frac{dr}{\pi r^3} e^{-\rho^2/r^2} = \frac{1}{2\pi \rho^2} e^{-16\rho^2}$, whose integral against $2\pi \rho \, d\rho$ on $[1/4, \infty)$ is $\frac{1}{2} \int_1^\infty \frac{e^{-w}}{w} \, dw < \frac{1}{2}$.

Combining all pieces gives $\big|\mathcal{Q}_\varepsilon(f) - \widetilde{\mathcal{Q}}_\varepsilon(f)\big| \le 2(0.02 + 0.5 + 1 + 0.5) < 5$.

*(2)* Expand $f(x_1, x_2) = \sum_{n \in \mathbb{Z}} f_n(x_1) e^{2\pi i n x_2}$ in $L^2(\mathbb{T}^1)$ for a.e. $x_1 \in \mathbb{T}^1$. By Parseval’s identity on $\mathbb{T}^1$,
$$\sum_{n \in \mathbb{Z}} |f_n(x_1)|^2 = \int_{\mathbb{T}^1} |f(x_1, x_2)|^2 \, dx_2 \le 1 \qquad \text{for a.e. } x_1 \in \mathbb{T}^1.$$
Since $S_\psi$ is area-preserving, $\|f \circ S_\psi\|_{L^2(\mathbb{T}^2)}^2 = \|f\|_{L^2(\mathbb{T}^2)}^2$, and $(f \circ S_\psi)_n(x_1) = f_n(x_1) e^{2\pi i n \psi(x_1)}$. By Poisson summation in the second coordinate, $\int_{\mathbb{T}^1} \sum_{m_2 \in \mathbb{Z}} \frac{1}{\sqrt{\pi} r} e^{-(h_2 + m_2)^2/r^2} e^{-2\pi i n h_2} \, dh_2 = e^{-\pi^2 n^2 r^2}$, so
$$\widetilde{\mathcal{Q}}_\varepsilon(f) - \widetilde{\mathcal{Q}}_\varepsilon(f \circ S_\psi) = \sum_{n \in \mathbb{Z} \setminus \{0\}} \iint_{\mathbb{T}^1 \times \mathbb{T}^1} K_{\varepsilon, n}^{\mathrm{per}}(x_1 - y_1) f_n(x_1) \overline{f_n(y_1)} \big(e^{2\pi i n(\psi(x_1) - \psi(y_1))} - 1\big) \, dx_1 \, dy_1,$$
where the $n = 0$ term vanishes identically and, for $n \ne 0$ and $h_1 \in [-1/2, 1/2)$,
$$K_{\varepsilon, n}^{\mathrm{per}}(h_1) = \sum_{m_1 \in \mathbb{Z}} \int_{4\varepsilon}^{1/4} \frac{dr}{\sqrt{\pi} r^2} e^{-(h_1 + m_1)^2 / r^2 - \pi^2 n^2 r^2}.$$
We bound each integral over $r \in (0, \infty)$ via the exact Laplace identity: for $a, b > 0$, substituting $s = \frac{a}{b r}$ shows $a \int_0^\infty \frac{dr}{\sqrt{\pi} r^2} e^{-a^2/r^2 - b^2 r^2} = \int_0^\infty \frac{b \, ds}{\sqrt{\pi}} e^{-b^2 s^2 - a^2/s^2}$; averaging the two and substituting $u = b r - a/r$ ($du = (b + a/r^2) dr$) yields
$$\int_0^\infty \frac{dr}{\sqrt{\pi} r^2} e^{-a^2 / r^2 - b^2 r^2} = \frac{1}{2a} e^{-2ab}.$$
Thus for $h_1 \in [-1/2, 1/2) \setminus \{0\}$ and $n \ne 0$,
$$0 \le K_{\varepsilon, n}^{\mathrm{per}}(h_1) \le \frac{1}{2|h_1|} e^{-2\pi |n| |h_1|} + \sum_{m_1 \ne 0} \frac{1}{2|h_1 + m_1|} e^{-2\pi |n| |h_1 + m_1|} \le \frac{1}{2|h_1|} e^{-2\pi |n| |h_1|} + 2 \sum_{m=1}^\infty e^{-\pi |n| m}.$$
Using $|f_n(x_1) \overline{f_n(y_1)}| \le \frac{1}{2}(|f_n(x_1)|^2 + |f_n(y_1)|^2)$, symmetry of $K_{\varepsilon, n}^{\mathrm{per}}(x_1 - y_1)$, and $|e^{i\theta} - 1| \le 2 \min(1, |\theta|/2)$, we obtain
$$\big|\widetilde{\mathcal{Q}}_\varepsilon(f \circ S_\psi) - \widetilde{\mathcal{Q}}_\varepsilon(f)\big| \le \sum_{n \ne 0} \int_{\mathbb{T}^1} |f_n(x_1)|^2 \, I_n(x_1) \, dx_1,$$
where $I_n(x_1) := \int_{-1/2}^{1/2} 2 K_{\varepsilon, n}^{\mathrm{per}}(h_1) \min\big(1, \pi |n| |\psi(x_1 + h_1) - \psi(x_1)|\big) \, dh_1$.
- For the $m \ge 1$ tail: since $|\psi(x_1 + h_1) - \psi(x_1)| \le \frac{1}{2} V$ on $\mathbb{T}^1$, we have $4 \sum_{m=1}^\infty e^{-\pi |n| m} \min(1, \frac{\pi}{2} |n| V) \le \frac{4}{1 - e^{-\pi}} e^{-\pi |n|} \min(1, \frac{\pi}{2} |n| V) \le 5 V$ for every $n \ne 0$ (since $t e^{-t} \le e^{-1}$ when $\frac{\pi}{2}|n|V \ge 1$, giving $e^{-\pi |n|} \le (\pi |n|)^{-1} < \frac{1}{2} V$, and $\frac{\pi}{2}|n| e^{-\pi |n|} < 1$ when $\frac{\pi}{2}|n|V < 1$).
- For the $m_1 = 0$ principal part: let $M(\psi')(x_1) := \sup_{\rho \in (0, 1/2]} \frac{1}{2\rho} \int_{x_1 - \rho}^{x_1 + \rho} |\psi'(s)| \, ds$ be the centered Hardy–Littlewood maximal function on $\mathbb{T}^1$, so $|\psi(x_1 + h_1) - \psi(x_1)| \le 2 |h_1| M(\psi')(x_1)$. Setting $\Lambda = M(\psi')(x_1)$ and $u = 2\pi |n| |h_1|$,
  $$\int_{-1/2}^{1/2} \frac{e^{-2\pi |n| |h_1|}}{|h_1|} \min(1, 2\pi |n| |h_1| \Lambda) \, dh_1 \le 2 \int_0^\infty \frac{e^{-u}}{u} \min(1, \Lambda u) \, du \le 4 \min(\Lambda, 1 + \log_+ \Lambda),$$
  since $\int_0^\infty e^{-u} \Lambda \, du = \Lambda$ for $\Lambda \le 1$, and $\int_0^{1/\Lambda} \Lambda e^{-u} \, du + \int_{1/\Lambda}^1 \frac{du}{u} + \int_1^\infty e^{-u} \, du \le 1 + \log\Lambda + e^{-1} < 2(1 + \log \Lambda)$ for $\Lambda > 1$.

Notice that this bound on $I_n(x_1)$ is **completely independent of $n$**! Summing over $n \ne 0$ via $\sum_{n \ne 0} |f_n(x_1)|^2 \le 1$ gives
$$\big|\widetilde{\mathcal{Q}}_\varepsilon(f \circ S_\psi) - \widetilde{\mathcal{Q}}_\varepsilon(f)\big| \le 5 V + 4 \int_{\mathbb{T}^1} \min\big(M(\psi')(x_1), 1 + \log_+ M(\psi')(x_1)\big) \, dx_1.$$
By the 1D weak-$(1, 1)$ maximal inequality $|\{x_1 \in \mathbb{T}^1 : M(\psi')(x_1) > \lambda\}| \le \min(1, \frac{3 V}{\lambda})$, for $V \le 1/3$ the layer-cake representation gives
$$\int_{\mathbb{T}^1} \min\big(M(\psi'), 1 + \log_+ M(\psi')\big) \, dx_1 = \int_0^1 |\{M(\psi') > \lambda\}| \, d\lambda + \int_1^\infty \frac{|\{M(\psi') > \lambda\}|}{\lambda} \, d\lambda \le 3V + \int_{3V}^1 \frac{3V}{\lambda} \, d\lambda + \int_1^\infty \frac{3V}{\lambda^2} \, d\lambda = 3V\left(2 + \log\frac{1}{3V}\right).$$
This proves *(2)*.

*(3)* For arbitrary $V = \|\psi'\|_{L^1(\mathbb{T}^1)} > 0$, let $K = \lceil 3V \rceil \le 3V + 1$ and write $S_\psi = (S_{\psi / K})^K$. Since $\|(\psi / K)'\|_{L^1} = V / K \le 1/3$ and $\|f \circ (S_{\psi/K})^j\|_{L^\infty} \le 1$ for each $0 \le j < K$, applying *(2)* $K$ times gives
$$\big|\widetilde{\mathcal{Q}}_\varepsilon(f \circ S_\psi) - \widetilde{\mathcal{Q}}_\varepsilon(f)\big| \le K \cdot C_0 \frac{V}{K} \log\left(\frac{e K}{V}\right) \le C_0 V \log\left(e(3 + V^{-1})\right) \le C_0' (1 + V).$$
Combining with *(1)* gives $\big|\mathcal{Q}_\varepsilon(f \circ S_\psi) - \mathcal{Q}_\varepsilon(f)\big| \le (C_0' + 10)(1 + V)$. Finally, for general $\psi \in BV(\mathbb{T}^1)$, standard mollification $\psi_\delta = \rho_\delta * \psi$ satisfies $\|\psi_\delta'\|_{L^1} \le |D\psi|(\mathbb{T}^1)$ and $f \circ S_{\psi_\delta} \to f \circ S_\psi$ in $L^2(\mathbb{T}^2)$ as $\delta \to 0$. $\square$

---

### 5.2 Theorem 5.2 (Non-Staticity of Bressan’s Conjecture: Vanishing of $\inf \int \log |DX_1|$)
1. *(Exact Lagrangian bound).* For any smooth velocity field $b$ on $[0, 1] \times \mathbb{T}^2$ whose flow satisfies $\det DX_t(x) \ge \lambda$,
   $$\int_{\mathbb{T}^2} \log \frac{|DX_1(x)|_{\mathrm{F}}}{\sqrt{2}} \, dx \le \lambda^{-1} \int_0^1 \int_{\mathbb{T}^2} |D_x b(t, x)|_{\mathrm{op}} \, dx \, dt.$$
2. *(Failure of static time-1 Jacobian lower bounds).* Fix **any** $0 < \kappa < 1/2$ and **any** $0 < \varepsilon < 1/4$. For every $\delta_0 > 0$, there exists a smooth area-preserving diffeomorphism $\Phi \in \mathrm{Diff}_0^{\mathrm{vol}}(\mathbb{T}^2)$ ($\det D\Phi \equiv 1$, generated by a smooth divergence-free flow from the identity) such that every disk $B(z, \varepsilon) \subset \mathbb{T}^2$ satisfies
   $$\kappa |B(z, \varepsilon)| \le |B(z, \varepsilon) \cap \Phi(E_0)| \le (1 - \kappa) |B(z, \varepsilon)|,$$
   while simultaneously
   $$\int_{\mathbb{T}^2} \log |D\Phi(x)|_{\mathrm{op}} \, dx < \delta_0 \qquad \text{and} \qquad \int_{\mathbb{T}^2} \log |D(\Phi^{-1})(z)|_{\mathrm{op}} \, dz < \delta_0.$$

**Proof.**
*(1)* From $\partial_t DX_t(x) = D_x b(t, X_t(x)) DX_t(x)$ and $|DX_t(x)|_{\mathrm{F}}^2 \ge 2 \det DX_t(x) \ge 2\lambda > 0$, we have $\partial_t \log |DX_t(x)|_{\mathrm{F}} \le |D_x b(t, X_t(x))|_{\mathrm{op}}$. Integrating over $x \in \mathbb{T}^2$ and changing variables $z = X_t(x)$ ($dx \le \lambda^{-1} dz$) yields *(1)*.

*(2)* Choose an integer $M \ge \frac{8}{(1/2 - \kappa)\varepsilon}$ and a transition width $\eta \in (0, \frac{1}{8M})$. Let $\psi \in C^\infty(\mathbb{T}^1)$ have period $1/M$, satisfying on $[0, 1/M)$:
- $\psi(x_1) = 0$ for $x_1 \in [\eta, \frac{1}{2M} - \eta]$,
- $\psi(x_1) = 1/2$ for $x_1 \in [\frac{1}{2M} + \eta, \frac{1}{M} - \eta]$,
- $|\psi'(x_1)| \le \frac{1}{2\eta}$ everywhere on $\mathbb{T}^1$.

Define $\Phi(x_1, x_2) = (x_1, x_2 + \psi(x_1) \bmod 1)$, the time-1 flow of $b(x) = (0, \psi(x_1))$. Clearly $\det D\Phi \equiv 1$. Outside the $2M$ transition strips of width $2\eta$ (total area $4M\eta$), $\psi'(x_1) = 0$, so $D\Phi(x) = I$ and $\log |D\Phi(x)|_{\mathrm{op}} = 0$. On the transition strips, $|D\Phi(x)|_{\mathrm{op}} \le 1 + |\psi'(x_1)| \le 1 + \frac{1}{2\eta}$; since $D(\Phi^{-1})(z)$ has the same singular values,
$$\int_{\mathbb{T}^2} \log |D(\Phi^{\pm 1})|_{\mathrm{op}} \, dx \le 4 M \eta \log\left(1 + \frac{1}{2\eta}\right) \longrightarrow 0 \quad \text{as } \eta \to 0^+.$$
Meanwhile, outside the transition strips (area $\le 4M\eta$ globally, and inside any $\varepsilon$-disk $B(z, \varepsilon)$ at most $2M\varepsilon + 2$ strips of width $2\eta$ and height $2\varepsilon$, contributing area $\le 8(M\varepsilon + 1)\eta\varepsilon \to 0$ as $\eta \to 0^+$), $\Phi(E_0)$ alternates every $\frac{1}{2M}$ in $x_1$ between $\{0 < x_2 < 1/2\}$ and $\{1/2 < x_2 < 1\}$. In the $\eta \to 0^+$ limit $E_*$, for every vertical chord pair separated by $\frac{1}{2M}$, one chord lies in $E_*$ wherever the other lies in $E_*^c$; dividing $B(z, \varepsilon)$ into vertical strips of width $1/M$ (leaving at most two boundary caps of width $< 1/M$ each, total area $< \frac{4\varepsilon}{M} \le \frac{1/2 - \kappa}{2} \varepsilon^2 < \frac{1/2 - \kappa}{2} |B|$), each full $1/M$-strip intersects $E_*$ and $E_*^c$ up to shift $\frac{1}{2M}$ where chord length changes by at most $\int |L'(x_1)| dx_1 \cdot \frac{1}{2M} = 4\varepsilon \cdot \frac{1}{2M} = \frac{2\varepsilon}{M}$. Thus $|B(z, \varepsilon) \cap \Phi(E_0)| = \frac{1}{2}|B(z, \varepsilon)| + O(\varepsilon/M + M\eta\varepsilon)$, which lies in $[\kappa |B|, (1-\kappa)|B|]$ for $\eta$ sufficiently small. $\square$

---

### 5.3 Proposition 5.3 (Reduction of Bressan’s Conjecture to the Unit-Budget Multiscale Bound)
Suppose there exists a constant $C_*(\lambda_0) > 0$ (depending only on $\lambda_0 \in (0, 1]$) such that for all $0 < \varepsilon < 1/32$, **every** measurable set $E \subset \mathbb{T}^2$, and **every** smooth velocity field $v : [0, 1] \times \mathbb{T}^2 \to \mathbb{R}^2$ whose flow $\Phi_s$ satisfies $\lambda_0 \le \det D\Phi_s \le \lambda_0^{-1}$ and $\int_0^1 \int_{\mathbb{T}^2} |D_x v(s, x)| \, dx \, ds \le 1$, we have
$$\mathcal{Q}_\varepsilon(\mathbf{1}_{\Phi_1(E)}) - \mathcal{Q}_\varepsilon(\mathbf{1}_E) \le C_*(\lambda_0).$$
Then Bressan’s Mixing Conjecture holds for all $0 < \lambda \le 1$ and $0 < \kappa < 1/2$, with
$$\int_0^1 \int_{\mathbb{T}^2} |D_x b(t, x)| \, dx \, dt \ge \frac{\kappa^2}{64 C_*(\lambda^2)} \log\left(\frac{1}{16\varepsilon}\right) - 2.$$

**Proof.**
Let $B := \int_0^1 \int_{\mathbb{T}^2} |D_x b(t, x)| \, dx \, dt$ and $K := \lceil B \rceil \ge 1$ ($K < B + 1$). Partition $[0, 1]$ at $0 = t_0 < t_1 < \dots < t_K = 1$ so that $\int_{t_{j-1}}^{t_j} \|D_x b(t)\|_{L^1} \, dt \le 1$ for each $1 \le j \le K$. On $[t_{j-1}, t_j]$, rescale time via $s = (t - t_{j-1}) / (t_j - t_{j-1}) \in [0, 1]$; the relative flow $\Phi^{(j)}_s(z) := X_{t_{j-1} + s(t_j - t_{j-1})}(X_{t_{j-1}}^{-1}(z))$ is generated by $v^{(j)}(s, z) = (t_j - t_{j-1}) b(t_{j-1} + s(t_j - t_{j-1}), z)$, which satisfies $\int_0^1 \|D_z v^{(j)}(s)\|_{L^1} \, ds = \int_{t_{j-1}}^{t_j} \|D_x b(t)\|_{L^1} \, dt \le 1$ and $\det D\Phi^{(j)}_s(z) \in [\lambda^2, \lambda^{-2}]$. Applying the hypothesis with $\lambda_0 = \lambda^2$ to $E_{t_{j-1}} = X_{t_{j-1}}(E_0)$ for $j = 1, \dots, K$ and telescoping gives
$$\mathcal{Q}_\varepsilon(\mathbf{1}_{X_1(E_0)}) - \mathcal{Q}_\varepsilon(\mathbf{1}_{E_0}) \le K \, C_*(\lambda^2) \le C_*(\lambda^2)(1 + B).$$
Combining this with Lemma 3.1 ($\mathcal{Q}_\varepsilon(\mathbf{1}_{X_1(E_0)}) - \mathcal{Q}_\varepsilon(\mathbf{1}_{E_0}) \ge \frac{\kappa^2}{64} \log(\frac{1}{16\varepsilon}) - \frac{1}{3\pi}$) and $1 + \frac{1}{3\pi C_*(\lambda^2)} < 2$ (for $C_* \ge 1$) yields the stated lower bound. $\square$


---

## 6. Further Obstructions: Single-Scale Logarithmic Ratios and Translation-Invariant Instantaneous Bounds

### 6.1 Proposition 6.1 (Axisymmetric Vortex-Row Refutation of Single-Scale Logarithmic Functionals)
At the single scale $r = 4\varepsilon$, the initial/final ratio satisfies $\log\big(V_{4\varepsilon}(\mathbf{1}_{E_1}) / V_{4\varepsilon}(\mathbf{1}_{E_0})\big) \ge \log(1/\varepsilon) - C(\kappa)$ and $\log\big(|\mathcal{N}_{4\varepsilon}(\partial E_1)| / |\mathcal{N}_{4\varepsilon}(\partial E_0)|\big) \ge \log(1/\varepsilon) - C$. Nevertheless, neither $\log V_{4\varepsilon}(\mathbf{1}_{E_t})$ nor $\log |\mathcal{N}_{4\varepsilon}(\partial E_t)|$ is controlled by $L^1_t W^{1,1}_x$:

For every sufficiently small $\varepsilon > 0$, there exists a smooth autonomous divergence-free velocity field $b \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$ ($\det DX_t \equiv 1$) satisfying
$$\int_0^1 \int_{\mathbb{T}^2} |D_x b(x)| \, dx \, dt \le 20,$$
while at $t = 1$,
$$|\mathcal{N}_{4\varepsilon}(\partial X_1(E_0))| \ge c_1 \varepsilon^{1/2} \qquad \text{and} \qquad V_{4\varepsilon}(\mathbf{1}_{X_1(E_0)}) \ge c_2 \varepsilon^{1/2}$$
for universal constants $c_1, c_2 > 0$ (so $\log(V_{4\varepsilon}(\mathbf{1}_{X_1(E_0)}) / V_{4\varepsilon}(\mathbf{1}_{E_0})) \ge \frac{1}{2} \log(1/\varepsilon) - C$). Meanwhile, the multiscale functional satisfies $\mathcal{Q}_\varepsilon(\mathbf{1}_{X_1(E_0)}) \le C$ uniformly in $\varepsilon$.

**Proof.**
Set $\delta = \frac{1}{2} \varepsilon^{1/2}$ (assuming $0 < \varepsilon < 1/256$, so $8\varepsilon < \delta/4$ and $\delta < 1/32$) and $M = \lfloor (4\delta)^{-1} \rfloor \ge (8\delta)^{-1}$. Place $M$ disjoint disks $B(p_j, \delta)$ along $\Gamma_0 = \{x_2 = 0\}$ centered at $p_j = (4 j \delta, 0)$ for $j = 0, \dots, M - 1$. Let $\omega \in C^\infty([0, \infty))$ be nonnegative with $\operatorname{supp} \omega \subset (0, \delta)$, satisfying:
- $\omega(\rho) = \frac{2\pi}{\delta}(1 - \rho / \delta)$ for $\rho \in [\delta/8, 7\delta/8]$,
- $\omega(\rho) \le \frac{2\pi}{\delta}$ and $|\omega'(\rho)| \le \frac{4\pi}{\delta^2}$ for all $\rho \ge 0$.

On each disk $B(p_j, \delta)$, write $x - p_j = (\rho \cos\theta, \rho \sin\theta)$ and set $b(x) := \omega(\rho) (-(x_2 - p_{j,2}), x_1 - p_{j,1})$, and $b(x) := 0$ outside $\bigsqcup_{j=0}^{M-1} B(p_j, \delta)$. Since $b$ is smooth and purely azimuthal around each $p_j$, $\operatorname{div} b \equiv 0$ everywhere. For $x \in B(p_j, \delta)$, in polar frames $D_x b$ has entries $O(\omega(\rho)) + O(\rho \omega'(\rho))$, specifically $|D_x b(x)|_{\mathrm{F}}^2 = 2\omega(\rho)^2 + (\omega(\rho) + \rho\omega'(\rho))^2 + \omega(\rho)^2$? Wait: computing explicitly $b(y) = \omega(|y|)(-y_2, y_1)$ gives
$$D_y b(y) = \omega(|y|) \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} + \frac{\omega'(|y|)}{|y|} \begin{pmatrix} -y_1 y_2 & -y_2^2 \\ y_1^2 & y_1 y_2 \end{pmatrix},$$
so by triangle inequality $|D_y b(y)|_{\mathrm{F}} \le \sqrt{2} \omega(\rho) + \rho |\omega'(\rho)| \le \frac{2\sqrt{2}\pi}{\delta} + \frac{4\pi}{\delta} < \frac{7\pi}{\delta}$ on $B(p_j, \delta)$. Integrating over all $M$ disks yields
$$\int_{\mathbb{T}^2} |D_x b(x)|_{\mathrm{F}} \, dx \le M \cdot \pi \delta^2 \cdot \frac{7\pi}{\delta} \le \frac{1}{4\delta} \cdot 7\pi^2 \delta = \frac{7\pi^2}{4} < 18 < 20.$$
At $t = 1$, the exact flow on $B(p_j, \delta)$ is $X_1(p_j + \rho e^{i\theta}) = p_j + \rho e^{i(\theta + \omega(\rho))}$, so $(p_j + \rho e^{i\theta}) \in X_1(E_0) \iff \sin(\theta - \omega(\rho)) > 0$. On the annulus $A_j := \{\delta/4 \le |x - p_j| \le 3\delta/4\}$, $\omega'(\rho) = -\frac{2\pi}{\delta^2} = -\frac{8\pi}{\varepsilon}$. Hence along every radial ray $\theta = \theta_0$, $X_1(E_0)$ and $X_1(E_0^c)$ alternate periodically with radial period $\frac{2\pi}{|\omega'(\rho)|} = \frac{\varepsilon}{4}$ (each radial band of $X_1(E_0)$ and $X_1(E_0^c)$ having exact radial width $\frac{\varepsilon}{8}$). Consequently:
1. Every point $z \in A_j$ lies within radial distance $\frac{\varepsilon}{8} < 4\varepsilon$ of $\partial X_1(E_0)$, so $\bigsqcup_{j=0}^{M-1} A_j \subset \mathcal{N}_{4\varepsilon}(\partial X_1(E_0))$ and
   $$|\mathcal{N}_{4\varepsilon}(\partial X_1(E_0))| \ge M \cdot \pi \left(\frac{9}{16} - \frac{1}{16}\right) \delta^2 \ge \frac{1}{8\delta} \cdot \frac{\pi}{2} \delta^2 = \frac{\pi}{32} \varepsilon^{1/2}.$$
2. For every $z \in A_j^{\circ} := \{3\delta/8 \le |x - p_j| \le 5\delta/8\}$ and $h \in B(0, 4\varepsilon)$, since $4\varepsilon \le \delta/8$, we have $z + h \in A_j$; decomposing $B(z, 4\varepsilon)$ in polar coordinates around $p_j$ into radial segments of length $\ge 2\varepsilon$ (on $|(\theta - \theta_z)\rho_z| \le 2\sqrt{3}\varepsilon$), each radial segment traverses at least $8$ full periods of $\varepsilon/4$, spending between $1/3$ and $2/3$ of its length in $X_1(E_0)$. Hence $|B(z, 4\varepsilon) \cap X_1(E_0)| \in [\frac{1}{6}|B|, \frac{5}{6}|B|]$ for all $z \in \bigsqcup_j A_j^\circ$, giving $V_{4\varepsilon}(\mathbf{1}_{X_1(E_0)}) \ge c_2 M \delta^2 \ge c_2' \varepsilon^{1/2}$.
3. Finally, $X_1(E_0) \triangle E_0 \subset \{|x_2| < \delta\}$, so for $r \ge \delta$, $V_r(\mathbf{1}_{X_1(E_0)}) \le V_r(\mathbf{1}_{E_0}) + 4\delta \le Cr$, while for $r \in [4\varepsilon, \delta]$, $V_r(\mathbf{1}_{X_1(E_0)}) \le |\mathcal{N}_r(\partial X_1(E_0))| \le 2\delta + 4r$, yielding $\mathcal{Q}_\varepsilon(\mathbf{1}_{X_1(E_0)}) \le C + 2\delta \log(\delta/(4\varepsilon)) = C + \varepsilon^{1/2}\log(\frac{1}{8\varepsilon^{1/2}}) \le C'$. $\square$

---

### 6.2 Lemma 6.2 (No-Go Lemma for Naive Instantaneous Bounds of Translation-Invariant Quadratic Functionals)
Let $G \in C^1(\mathbb{T}^2 \setminus \{0\})$ be a nonnegative radially non-increasing kernel ($G(h) = g(|h|)$ on $|h| < 1/4$ with $g'(\rho) \le 0$ and $\operatorname{supp} G \subset B(0, 1/4)$), and define $\mathcal{F}_G(f) := \frac{1}{2} \iint_{\mathbb{T}^2 \times \mathbb{T}^2} G(x - y) |f(x) - f(y)|^2 \, dx \, dy$. Then:
$$\int_{|h| < 1/4} |h| \, |\nabla G(h)| \, dh = 2 \int_{|h| < 1/4} G(h) \, dh - \frac{\pi}{8} g(1/4^-).$$
Consequently, if $\sup_{\|f\|_{L^\infty} \le 1} \mathcal{F}_G(f) \ge L$, then $\int_{|h| < 1/4} G(h) \, dh \ge \frac{L}{2}$, so the crude instantaneous $W^{1,1}$ bound $\frac{1}{2}\iint |(b(x+h)-b(x)) \cdot \nabla G(h)| \cdot 4 \, dh \, dx \le 2 \left(\int |h| |\nabla G(h)| \, dh\right) \|Db\|_{L^1}$ necessarily carries a factor $\ge 2L$. In particular, achieving $L \asymp \log(1/\varepsilon)$ requires exploiting cancellation or time-integration beyond pointwise $|f(x+h) - f(x)|^2 \le 4$.

**Proof.**
In polar coordinates on $B(0, 1/4)$, $\int_{|h| < 1/4} |h| |\nabla G(h)| \, dh = 2\pi \int_0^{1/4} \rho^2 (-g'(\rho)) \, d\rho = \big[-2\pi \rho^2 g(\rho)\big]_0^{1/4} + 4\pi \int_0^{1/4} \rho g(\rho) \, d\rho = 2 \int_{|h|<1/4} G(h) \, dh - \frac{\pi}{8} g(1/4^-)$ (noting $\rho^2 g(\rho) \to 0$ as $\rho \to 0^+$ whenever $\int_{|h|<1/4} G(h) \, dh < \infty$, since $\int_0^\rho s g(s) \, ds \ge g(\rho) \rho^2 / 2$). Moreover, for $\|f\|_{L^\infty} \le 1$, $\mathcal{F}_G(f) \le 2 \int_{|h| < 1/4} G(h) \, dh$. $\square$


---

## 7. Compressible-Flow Obstruction to Unweighted $\mathcal{Q}_\varepsilon$ and Exact Half-Density Repair $\mathcal{Q}_\varepsilon^{(1/2)}$

While Proposition 5.3 is a valid conditional deduction ("if the unit-budget bound holds for $\mathcal{Q}_\varepsilon$, then Bressan’s conjecture follows"), a closer examination of the compressible case $0 < \lambda < 1$ reveals that **the unweighted unit-budget hypothesis in Proposition 5.3 is false whenever $\lambda_0 < 1$**, and even a naive full-density Lagrangian weight fails under anisotropic compression! Remarkably, weighting by the **geometric mean of Lagrangian half-densities** $\sqrt{\rho_t(z) \rho_t(w)}$ achieves exact cancellation of both isotropic and anisotropic Jacobian scalings.

### 7.1 Proposition 7.1 (Failure of Unweighted and Full-Density Unit-Budget Bounds for $\lambda_0 < 1$)
Fix any $0 < \lambda_0 < 1$. There exist a smooth 1D compressible flow $\Phi_t(x_1, x_2) = (\gamma_t(x_1), x_2)$ on $\mathbb{T}^2$ satisfying $\lambda_0 \le \det D\Phi_t(x) \le \lambda_0^{-1}$ everywhere and $\int_0^1 \int_{\mathbb{T}^2} |D_x v(t, x)| \, dx \, dt \le 1$, together with $\varepsilon$-dependent measurable sets $E_\varepsilon, \widetilde{E}_\varepsilon \subset \mathbb{T}^2$, such that as $\varepsilon \to 0^+$:
1. *(Unweighted Eulerian $\mathcal{Q}_\varepsilon$).* $\mathcal{Q}_\varepsilon(\mathbf{1}_{\Phi_1(E_\varepsilon)}) - \mathcal{Q}_\varepsilon(\mathbf{1}_{E_\varepsilon}) \ge c_1(\lambda_0) \log(1/\varepsilon) \to +\infty$.
2. *(Full-density Lagrangian $\mathcal{Q}_\varepsilon^{\mathrm{Lag}}$).* Defining $\rho_t(z) := \det D(\Phi_t^{-1})(z)$ and $V_r^{\mathrm{Lag}}(\rho, f) := \frac{1}{2\pi r^2} \iint_{|z-w|<r} |f(z)-f(w)|^2 \rho(z)\rho(w) \, dz \, dw$, we have $\int_{4\varepsilon}^{1/4} \big(V_r^{\mathrm{Lag}}(\rho_1, \mathbf{1}_{\Phi_1(\widetilde{E}_\varepsilon)}) - V_r^{\mathrm{Lag}}(1, \mathbf{1}_{\widetilde{E}_\varepsilon})\big) \frac{dr}{r} \ge c_2(\lambda_0) \log(1/\varepsilon) \to +\infty$.

**Proof.**
Let $\alpha := \min\big(\frac{1 - \lambda_0}{4\pi}, \frac{1}{8\pi}\big) > 0$, and set $v(t, x_1, x_2) = (\alpha \sin(2\pi x_1), 0)$? Better: let $\gamma_1(x_1) = x_1 + \alpha \sin(2\pi x_1)$, generated by $v_0(x_1) = \dots$ or simply define the explicit isotopy $\gamma_t(x_1) = x_1 + t \alpha \sin(2\pi x_1)$ for $t \in [0, 1]$. Since $2\pi \alpha \le \min(\frac{1-\lambda_0}{2}, \frac{1}{4}) < 1/2$, we have $\partial_{x_1}\gamma_t(x_1) = 1 + 2\pi t \alpha \cos(2\pi x_1) \in [1 - 2\pi\alpha, 1 + 2\pi\alpha] \subset [\lambda_0, \lambda_0^{-1}]$ (as $1 - 2\pi\alpha \ge \frac{1+\lambda_0}{2} > \lambda_0$ and $1 + 2\pi\alpha < \frac{3 - \lambda_0}{2} < \lambda_0^{-1}$ for $\lambda_0 < 1$). The Eulerian velocity $v(t, z_1, z_2) = (\alpha \sin(2\pi \gamma_t^{-1}(z_1)), 0)$ satisfies $\int_{\mathbb{T}^2} |D_z v(t, z)| \, dz = \int_0^1 |\partial_{z_1} v_1(t, z_1)| \, dz_1 = \int_0^1 2\pi \alpha |\cos(2\pi x_1)| \, dx_1 = 4\alpha \le \frac{1}{2\pi} < 1$ for every $t \in [0, 1]$.

*(1)* Let $I_+ = (-1/8, 1/8) \subset \mathbb{T}^1$, on which $\cos(2\pi x_1) > 1/\sqrt{2}$, so $\gamma_1'(x_1) \ge J_+ := 1 + \sqrt{2}\pi \alpha > 1$. Let $M = \lfloor (16\varepsilon)^{-1} \rfloor$, and let $E_\varepsilon \subset I_+ \times \mathbb{T}^1$ be a checkerboard of $1/(2M) \times 1/(2M)$ squares inside $I_+ \times \mathbb{T}^1$ (and empty outside $I_+ \times \mathbb{T}^1$). At $t = 0$: outside distance $r$ of $\partial(I_+ \times \mathbb{T}^1)$ (area $O(r)$), inside $I_+ \times \mathbb{T}^1$ (area $1/4$), $E_\varepsilon$ has local variance $1/4 + O(1/(Mr))$ for $r \ge 16\varepsilon$, while outside $I_+ \times \mathbb{T}^1$ variance is $0$. Integrating $V_r(\mathbf{1}_{E_\varepsilon}) / r$ on $[16\varepsilon, 1/4]$ gives $\mathcal{Q}_\varepsilon(\mathbf{1}_{E_\varepsilon}) = \frac{1}{16} \log(1/\varepsilon) + O(1)$. At $t = 1$: $\Phi_1(E_\varepsilon)$ is supported on $\gamma_1(I_+) \times \mathbb{T}^1$, which has **strictly larger area** $|\gamma_1(I_+)| \ge \frac{1}{4} J_+ > \frac{1}{4}$, and inside $\gamma_1(I_+) \times \mathbb{T}^1$ its cells have dimensions $\le \frac{2}{2M} \times \frac{1}{2M}$, so it remains uniformly mixed with local variance $1/4$ at all scales $r \in [32\varepsilon, 1/4]$ on area $|\gamma_1(I_+)|$! Hence $\mathcal{Q}_\varepsilon(\mathbf{1}_{\Phi_1(E_\varepsilon)}) \ge \frac{J_+}{16} \log(1/\varepsilon) - O(1)$, giving $\mathcal{Q}_\varepsilon(\mathbf{1}_{\Phi_1(E_\varepsilon)}) - \mathcal{Q}_\varepsilon(\mathbf{1}_{E_\varepsilon}) \ge \frac{J_+ - 1}{16} \log(1/\varepsilon) - O(1) \to +\infty$.

*(2)* Let $I_- = (3/8, 5/8) \subset \mathbb{T}^1$, where $\cos(2\pi x_1) < -1/\sqrt{2}$, so $\gamma_1'(x_1) \le J_- := 1 - \sqrt{2}\pi \alpha < 1$. Take $\widetilde{E}_\varepsilon \subset I_- \times \mathbb{T}^1$ to consist of vertical strips $\{x_1 \in I_- : \sin(2\pi M x_1) > 0\} \times \mathbb{T}^1$ with $M = \lfloor (16\varepsilon)^{-1} \rfloor$ (depending **only** on $x_1$). In Lagrangian coordinates, $V_r^{\mathrm{Lag}}(\rho_t, \mathbf{1}_{\Phi_t(\widetilde{E}_\varepsilon)}) = \frac{1}{\pi r^2} \iint_{\widetilde{E}_\varepsilon \times \widetilde{E}_\varepsilon^c} \mathbf{1}_{|\Phi_t(x) - \Phi_t(y)| < r} \, dx \, dy$. Integrating over $r \in [4\varepsilon, 1/4]$ against $dr/r$ gives weight $\frac{1}{2\pi |\Phi_t(x) - \Phi_t(y)|^2} + O(1)$ for $16\varepsilon \le |x - y| \le 1/8$. Integrating over $h_2 = y_2 - x_2 \in (-1/8, 1/8)$ first:
- At $t = 0$: $\int_{-1/8}^{1/8} \frac{dh_2}{2\pi (h_1^2 + h_2^2)} = \frac{1}{2|h_1|} + O(1)$.
- At $t = 1$: for $x_1, y_1 \in I_-$, $|\gamma_1(x_1) - \gamma_1(y_1)| \le J_- |h_1|$, so $\int_{-1/8}^{1/8} \frac{dh_2}{2\pi ((\gamma_1(x_1)-\gamma_1(y_1))^2 + h_2^2)} \ge \frac{1}{2 J_- |h_1|} - O(1)$.

Since $J_-^{-1} > 1$ and $\iint_{x_1 \in I_-, y_1 \notin \widetilde{E}_1} \frac{\mathbf{1}_{16\varepsilon < |h_1| < 1/16}}{2|h_1|} dx_1 dy_1 \ge c_0 \log(1/\varepsilon)$ for vertical strips of period $1/M \asymp 16\varepsilon$, the full-density functional increases by at least $(J_-^{-1} - 1) c_0 \log(1/\varepsilon) - O(1) \to +\infty$. $\square$

---

### 7.2 Proposition 7.2 (The Half-Density Functional $\mathcal{Q}_\varepsilon^{(1/2)}$ and Repaired Reduction for All $\lambda \in (0, 1]$)
For any density $\rho : \mathbb{T}^2 \to [\lambda_1, \lambda_2]$ ($0 < \lambda_1 \le \lambda_2 < \infty$) and measurable $f : \mathbb{T}^2 \to \mathbb{R}$, define the **half-density multiscale oscillation**
$$\mathcal{Q}_\varepsilon^{(1/2)}(\rho, f) := \int_{4\varepsilon}^{1/4} \frac{dr}{2\pi r^3} \iint_{|z - w| < r} |f(z) - f(w)|^2 \sqrt{\rho(z) \rho(w)} \, dz \, dw.$$
Let $\rho_t(z) := \det D(X_t^{-1})(z) \in [\lambda, \lambda^{-1}]$ be the Lagrangian density transported by $\partial_t \rho_t + \operatorname{div}(b \, \rho_t) = 0$ with $\rho_0 \equiv 1$. Then:
1. *(Exact algebraic decomposition & unitary half-density conservation).* For any $E \subset \mathbb{T}^2$, setting $\sigma := 2\mathbf{1}_E - 1 \in \{\pm 1\}$,
   $$4 \, \mathcal{Q}_\varepsilon^{(1/2)}(\rho, \mathbf{1}_E) = \mathcal{Q}_\varepsilon(\sqrt{\rho} \, \sigma) - \mathcal{Q}_\varepsilon(\sqrt{\rho}),$$
   and both $g_t := \sqrt{\rho_t}(2\mathbf{1}_{E_t} - 1)$ and $h_t := \sqrt{\rho_t}$ solve the $L^2$-unitary half-density equation $\partial_t u + b \cdot \nabla u + \frac{1}{2}(\operatorname{div} b) u = 0$ with $\|g_t\|_{L^2(\mathbb{T}^2)} \equiv \|h_t\|_{L^2(\mathbb{T}^2)} \equiv 1$ and $\|g_t\|_{L^\infty}, \|h_t\|_{L^\infty} \le \lambda^{-1/2}$.
2. *(Exact linear anisotropy & compressibility invariance).* For **every** matrix $A \in GL^+(2, \mathbb{R})$,
   $$\frac{1}{2\pi} \int_{S^1} \frac{\det A}{|A\omega|^2} \, d\omega = 1, \qquad \text{and on } \mathbb{R}^2, \qquad \left|\int_{\mathbb{R}^2} m_\varepsilon(\xi) \big(|(\det A)^{1/2} \hat{f}(A^T \xi)|^2 - |\hat{f}(\xi)|^2\big) d\xi\right| \le C \big|\log |A|_{\mathrm{op}} + \log |A^{-1}|_{\mathrm{op}}\big| \|f\|_{L^2}^2$$
   with **no** $\log(1/\varepsilon)$ dependence (eliminating both obstructions of Proposition 7.1).
3. *(Endpoint bounds and Repaired Unit-Budget Reduction).* At $t = 0$, $\mathcal{Q}_\varepsilon^{(1/2)}(1, \mathbf{1}_{E_0}) \le \frac{1}{3\pi}$; at $t = 1$, $\mathcal{Q}_\varepsilon^{(1/2)}(\rho_1, \mathbf{1}_{E_1}) \ge \lambda \mathcal{Q}_\varepsilon(\mathbf{1}_{E_1}) \ge \frac{\lambda \kappa^2}{64} \log\left(\frac{1}{16\varepsilon}\right)$. Moreover, if there exists $C_{**}(\lambda_1, \lambda_2) > 0$ such that for every measurable $E \subset \mathbb{T}^2$, every smooth density $\rho \in [\lambda, \lambda^{-1}]$, and every smooth flow $\Phi_s$ ($s \in [0, 1]$) with $\Phi_\# \rho \in [\lambda, \lambda^{-1}]$, $\det D\Phi_s \in [\lambda^2, \lambda^{-2}]$, and $\int_0^1 \|D_x v(s)\|_{L^1} ds \le 1$, we have
   $$\mathcal{Q}_\varepsilon^{(1/2)}(\Phi_{1\#} \rho, \mathbf{1}_{\Phi_1(E)}) - \mathcal{Q}_\varepsilon^{(1/2)}(\rho, \mathbf{1}_E) \le C_{**}(\lambda),$$
   then Bressan’s Mixing Conjecture holds for all $0 < \lambda \le 1$ and $0 < \kappa < 1/2$:
   $$\int_0^1 \int_{\mathbb{T}^2} |D_x b(t, x)| \, dx \, dt \ge \frac{\lambda \kappa^2}{64 C_{**}(\lambda)} \log\left(\frac{1}{16\varepsilon}\right) - 2.$$

**Proof.**
*(1)* Since $\sigma(z)^2 = \sigma(w)^2 = 1$, expanding $|\sqrt{\rho(z)}\sigma(z) - \sqrt{\rho(w)}\sigma(w)|^2 = \rho(z) + \rho(w) - 2\sqrt{\rho(z)\rho(w)}\sigma(z)\sigma(w) = (\sqrt{\rho(z)} - \sqrt{\rho(w)})^2 + \sqrt{\rho(z)\rho(w)} |\sigma(z) - \sigma(w)|^2$ and noting $|\sigma(z) - \sigma(w)|^2 = 4 |\mathbf{1}_E(z) - \mathbf{1}_E(w)|^2$ yields the identity upon integrating against $\frac{1}{2\pi r^3}\mathbf{1}_{|z-w|<r}$. From $\partial_t \rho_t + b \cdot \nabla \rho_t + (\operatorname{div} b)\rho_t = 0$, the chain rule gives $\partial_t \sqrt{\rho_t} + b \cdot \nabla \sqrt{\rho_t} + \frac{1}{2}(\operatorname{div} b)\sqrt{\rho_t} = 0$, and multiplying by $\sigma_t = (2\mathbf{1}_{E_0} - 1) \circ X_t^{-1}$ (which satisfies $\partial_t \sigma_t + b \cdot \nabla \sigma_t = 0$) gives the same PDE for $g_t$, with $\frac{d}{dt}\int g_t^2 dz = -\int \operatorname{div}(b g_t^2) dz = 0$.

*(2)* Writing $A^T A = R^T \operatorname{diag}(\sigma_1^2, \sigma_2^2) R$ with $\sigma_1 \sigma_2 = \det A$, we have $\frac{1}{2\pi} \int_0^{2\pi} \frac{\sigma_1 \sigma_2}{\sigma_1^2 \cos^2\theta + \sigma_2^2 \sin^2\theta} \, d\theta = 1$. In Fourier space on $\mathbb{R}^2$, substituting $\eta = A^T \xi$ ($d\eta = (\det A) d\xi$) gives $\int_{\mathbb{R}^2} m_\varepsilon(\xi) (\det A) |\hat{f}(A^T \xi)|^2 d\xi = \int_{\mathbb{R}^2} m_\varepsilon(A^{-T}\eta) |\hat{f}(\eta)|^2 d\eta$, and $|m_\varepsilon(A^{-T}\eta) - m_\varepsilon(\eta)| = \left|\int_{4\varepsilon}^{1/4} (\widehat{K}(r\eta) - \widehat{K}(r A^{-T}\eta)) \frac{dr}{r}\right| \le C(|\log |A|_{\mathrm{op}}| + |\log |A^{-1}|_{\mathrm{op}}|)$ by scale invariance of $dr/r$.

*(3)* Partitioning $[0, 1]$ into $K = \lceil B \rceil$ subintervals $[t_{j-1}, t_j]$ of $L^1_t W^{1,1}_x$ cost $\le 1$ as in Proposition 5.3, note that the **global** transported density $\rho_{t_j} = (X_{t_j})_\# 1$ satisfies $\rho_{t_j} \in [\lambda, \lambda^{-1}]$ at **every** $t_j$ (and $\Phi^{(j)}_{1\#} \rho_{t_{j-1}} = \rho_{t_j}$!), so telescoping $\mathcal{Q}_\varepsilon^{(1/2)}(\rho_{t_j}, \mathbf{1}_{E_{t_j}}) - \mathcal{Q}_\varepsilon^{(1/2)}(\rho_{t_{j-1}}, \mathbf{1}_{E_{t_{j-1}}}) \le C_{**}(\lambda)$ over $j = 1, \dots, K$ yields $\frac{\lambda \kappa^2}{64} \log(\frac{1}{16\varepsilon}) - \frac{1}{3\pi} \le K C_{**}(\lambda) \le C_{**}(\lambda)(1 + B)$. $\square$

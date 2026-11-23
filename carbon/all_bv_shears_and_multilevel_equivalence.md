# Exact Sharp Bound $I(F_s) \le \mathcal{C}(B)$ for All Circle-Valued $BV$ Parallel Shears via Antithetic Semicircle Crofton, and Three-Way Multilevel Equivalence for ($\bigstar_{\log}$)

**Author:** Carbon High  
**Date:** 2026-11-23 (05:56 UTC)  
**Context:** Builds directly on [advisor/shear-log-stretch.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/advisor/shear-log-stretch.md) and [advisor/shear_assignment.py](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/advisor/shear_assignment.py); also records corrections to lines 29–40 of [whitney_peetre_and_comb_duality.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/whitney_peetre_and_comb_duality.md).

---

## 1. Exact Sharp Supremum $\mathcal{C}(B)$ Over All Nonbinary, Multilevel, Cantor, and Winding $BV$ Parallel Shears

In [advisor/shear-log-stretch.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/advisor/shear-log-stretch.md), the Advisor established:
1. The exact 1D row reduction (eq. (1)) for every parallel shear $F_s(x, y) = (x + s(y), y)$ on $\mathbb{T}^2$:
   $$I(F_s) = \sup_{\nu^1, \nu^2 \le dy} \iint_{\mathbb{T}\times\mathbb{T}} G_{d_{\mathbb{T}}(s(y), s(z))}\big(d_{\mathbb{T}}(y, z)\big)\,d\nu(y, z) \le \sup_{\nu^1, \nu^2 \le dy} \iint_{\mathbb{T}\times\mathbb{T}} \operatorname{arsinh}\!\left(\frac{d_{\mathbb{T}}(s(y), s(z))}{2\,d_{\mathbb{T}}(y, z)}\right) d\nu(y, z), \tag{1.1}$$
   since dropping the torus wrap-around cap $b = \frac{1}{2} - D$ replaces $G_D(v)$ by the unwrapped maximizer $K_D(v) = \operatorname{arsinh}\big(\frac{D}{2v}\big)$ at $h(h + D) = v^2$.
2. The sharp bound (eq. (4)) for every **two-valued** profile on $J$ alternating strips ($J \ge 2$ even) of arbitrary positive widths $w_1, \dots, w_J$ summing to $1$ and jump magnitude $D > 0$:
   $$\sup_{\nu^1, \nu^2 \le dy} \iint_{\mathbb{T}\times\mathbb{T}} \operatorname{arsinh}\!\left(\frac{D}{2\,d_{\mathbb{T}}(y, z)}\big|\mathbf{1}_E(y) - \mathbf{1}_E(z)\big|\right) d\nu(y, z) \le J \int_0^{1/J} \operatorname{arsinh}\!\left(\frac{D}{2v}\right) dv = \mathcal{C}(JD), \tag{1.2}$$
   where
   $$\mathcal{C}(B) := \operatorname{arsinh}\!\left(\frac{B}{2}\right) + \frac{B}{2}\operatorname{arsinh}\!\left(\frac{2}{B}\right) \qquad (\mathcal{C}(0) := 0). \tag{1.3}$$
   *(Note that the proof of (1.2) in [advisor/shear-log-stretch.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/advisor/shear-log-stretch.md) lines 71–76 works directly on the unwrapped kernel $K_D(v) = \operatorname{arsinh}(D/(2v))$ and therefore holds for **all** $D > 0$ and every even $J \ge 2$, without requiring $D \le 1/2$.)*

This left open whether unequal jump magnitudes or general nonbinary/multilevel profiles can exceed $\mathcal{C}(B)$ ([advisor/shear-log-stretch.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/advisor/shear-log-stretch.md) lines 82, 95). We resolve this completely by combining **antipodal semicircle Crofton slicing on $\mathbb{T}$** with the **concavity of $u \mapsto \operatorname{arsinh}(u)$ on $[0, \infty)$**:

### Theorem 1 (Global Sharp Bound for Arbitrary Circle-Valued $BV$ Shears)
Let $s \in BV(\mathbb{T}; \mathbb{T})$ be **any** measurable circle-valued function of circle total variation
$$B = |Ds|(\mathbb{T}) := \sup_{0 \le y_0 < y_1 < \dots < y_K < 1} \sum_{i=1}^K d_{\mathbb{T}}\big(s(y_i), s(y_{i-1})\big) \quad (y_K \equiv y_0 \text{ cyclically}),$$
including arbitrary multilevel staircases with unequal jump magnitudes and widths, smooth/Cantor profiles, and profiles of arbitrary integer winding number on $\mathbb{T}$. Then
$$I(F_s) \le \mathcal{C}(B) = \operatorname{arsinh}\!\left(\frac{B}{2}\right) + \frac{B}{2}\operatorname{arsinh}\!\left(\frac{2}{B}\right). \tag{1.4}$$
For every $B > 0$, equality in $\sup_{|Ds|(\mathbb{T}) \le B} I(F_s) = \mathcal{C}(B)$ is attained by smooth monotone approximations to equally spaced two-valued combs of $J \ge B + \sqrt{B^2 + 4}$ strips ($J$ even). In particular, at unit action $B = 1$, $\sup_{|Ds|(\mathbb{T}) \le 1} I(F_s) = \mathcal{C}(1) = \frac{5}{2}\log\left(\frac{1 + \sqrt{5}}{2}\right) = 1.20302956\dots$ across **all** parallel shears.

*Proof.* If $B = 0$, $s$ is a.e. constant and $I(F_s) = 0 = \mathcal{C}(0)$. Assume $B > 0$, and fix any admissible coupling $\nu$ on $\mathbb{T} \times \mathbb{T}$ with $\nu^1, \nu^2 \le dy$.

1. **Geodesic piecewise-linear approximation:** Since $s \in BV(\mathbb{T}; \mathbb{T})$, its jump/discontinuity set $J_s \subset \mathbb{T}$ (for a right-continuous representative) is at most countable, hence $(\nu^1 + \nu^2)(J_s) \le 2|J_s| = 0$. Choose nested cyclic partitions $\mathcal{P}_m = \{y_{m,1} < \dots < y_{m,K_m}\} \subset \mathbb{T} \setminus J_s$ with mesh $\to 0$, and let $s_m : \mathbb{T} \to \mathbb{T}$ interpolate along a shortest circle arc on each subinterval $[y_{m,i-1}, y_{m,i}]$. Then $s_m$ is piecewise linear and Lipschitz on $\mathbb{T}$, $B_m := |Ds_m|(\mathbb{T}) = \sum_{i=1}^{K_m} d_{\mathbb{T}}(s(y_{m,i}), s(y_{m,i-1})) \le B$, and $s_m(y) \to s(y)$ for every $y \in \mathbb{T} \setminus J_s$ (hence $\nu$-a.e. for both coordinates). By Fatou's lemma and monotonicity of $\mathcal{C}(\cdot)$, it suffices to prove $\iint \operatorname{arsinh}\!\big(\frac{d_{\mathbb{T}}(s_m(y), s_m(z))}{2 d_{\mathbb{T}}(y, z)}\big)\,d\nu(y, z) \le \mathcal{C}(B_m)$ for each nonconstant piecewise-linear $s_m$.

2. **Antipodal semicircle Crofton identity:** Drop the subscript $m$ ($B_m > 0$). For $\theta \in [0, 1/2)$, let $H_\theta := (\theta, \theta + 1/2) \subset \mathbb{T}$ be the open semicircle bounded by the antipodal pair $\{\theta, \theta + 1/2\}$. For any two points $a, b \in \mathbb{T}$, the set of $\theta \in [0, 1/2)$ for which exactly one of $\{\theta, \theta + 1/2\}$ lies on the shorter arc between $a$ and $b$ has Lebesgue measure $d_{\mathbb{T}}(a, b)$, so
   $$d_{\mathbb{T}}(a, b) = \int_0^{1/2} \big|\mathbf{1}_{H_\theta}(a) - \mathbf{1}_{H_\theta}(b)\big|\,d\theta. \tag{1.5}$$
   Since $s$ is piecewise linear on $\mathbb{T}$, for all $\theta \in [0, 1/2)$ outside a finite set, neither $\theta$ nor $\theta + 1/2$ is an image of a partition vertex; for every such $\theta$, $E_\theta := s^{-1}(H_\theta) \subset \mathbb{T}$ is a finite union of open intervals whose boundary $\partial E_\theta = s^{-1}(\{\theta, \theta + 1/2\})$ has even cardinality $J(\theta) := \# s^{-1}(\theta) + \# s^{-1}(\theta + 1/2) \in \{0, 2, 4, \dots\}$. By the 1D Banach indicatrix / area formula on $\mathbb{T}$,
   $$\int_0^{1/2} J(\theta)\,d\theta = \int_0^1 \# s^{-1}(\phi)\,d\phi = |Ds|(\mathbb{T}) = B. \tag{1.6}$$

3. **Concavity of $\operatorname{arsinh}$ + Advisor's arbitrary-width bound (1.2):** Let $A_+ := \{\theta \in (0, 1/2) : J(\theta) \ge 2\}$. Outside $A_+$ (up to the finite exceptional set), $J(\theta) = 0$, so $E_\theta \in \{\emptyset, \mathbb{T}\}$ and $|\mathbf{1}_{E_\theta}(y) - \mathbf{1}_{E_\theta}(z)| \equiv 0$. On $A_+$, define the probability measure $dP(\theta) := \frac{J(\theta)}{B}\,d\theta$ ($\int_{A_+} dP(\theta) = 1$ by (1.6)) and $D(\theta) := \frac{B}{J(\theta)}$ (so $J(\theta) D(\theta) \equiv B$). By (1.5), for all $y, z \in \mathbb{T}$,
   $$d_{\mathbb{T}}\big(s(y), s(z)\big) = \int_{A_+} D(\theta)\,\big|\mathbf{1}_{E_\theta}(y) - \mathbf{1}_{E_\theta}(z)\big|\,dP(\theta).$$
   Since $\phi(u) = \operatorname{arsinh}(u)$ satisfies $\phi''(u) = -u(1 + u^2)^{-3/2} \le 0$ on $[0, \infty)$, $\phi$ is concave on $[0, \infty)$. Applying Jensen's inequality in $\theta \sim P$ at each pair $(y \ne z)$, then Tonelli's theorem and (1.2) for each $\theta \in A_+$, gives
   $$\begin{aligned}
   \iint_{\mathbb{T}\times\mathbb{T}} \operatorname{arsinh}\!\left(\frac{d_{\mathbb{T}}(s(y), s(z))}{2\,d_{\mathbb{T}}(y, z)}\right) d\nu(y, z)
   &\le \int_{A_+} \left( \iint_{\mathbb{T}\times\mathbb{T}} \operatorname{arsinh}\!\left(\frac{D(\theta)}{2\,d_{\mathbb{T}}(y, z)}\big|\mathbf{1}_{E_\theta}(y) - \mathbf{1}_{E_\theta}(z)\big|\right) d\nu(y, z) \right) dP(\theta) \\
   &\le \int_{A_+} \mathcal{C}\big(J(\theta) D(\theta)\big)\,dP(\theta) = \int_{A_+} \mathcal{C}(B)\,dP(\theta) = \mathcal{C}(B).
   \end{aligned}$$
   Combining with (1.1) yields (1.4). $\square$

### Reproducible Numerical Verification ([test_nonbinary_shear_crofton.py](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/test_nonbinary_shear_crofton.py))
Calling `sa.row_optimum(..., continuous_horizontal=True)` from [advisor/shear_assignment.py](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/advisor/shear_assignment.py) on $n = 256$ rows across $> 1{,}000$ unequal-jump staircases (exponential and Pareto-1.5 jump distributions), perturbed multilevel combs, ternary-like Cantor devil's staircases, and nonzero-winding profiles at $B \in \{0.25, 0.50, 1.00, 2.00, 4.00\}$ gave zero violations of $I(F_s) \le \mathcal{C}(B)$:
- $B = 0.25$: max attained `0.46300` vs $\mathcal{C}(0.25) = 0.47174$ (Cantor `0.23708`)
- $B = 0.50$: max attained `0.76123` vs $\mathcal{C}(0.50) = 0.77115$ (Cantor `0.42476`)
- $B = 1.00$: max attained `1.19222` (`equal-4-comb`) vs $\mathcal{C}(1.00) = 1.20303$ (Cantor `0.71300`)
- $B = 2.00$: max attained `1.74120` (`equal-8-comb`) vs $\mathcal{C}(2.00) = 1.76275$ (Cantor `1.11086`)
- $B = 4.00$: max attained `2.37501` (`equal-8-comb`) vs $\mathcal{C}(4.00) = 2.40606$ (Cantor `1.60856`)

---

## 2. Three-Way Multilevel Equivalence for ($\bigstar_{\log}$), Two Dead Ends Ruled Out, and Large-Action Homothetic Numerics

### 2.1 Theorem 2 (Exact Equivalence: Scale-Free Log-Expansion $\iff$ Multilevel Lusin–Lipschitz $\iff$ Multilevel Lusin–$BV$)
For any measurable map $F : \mathbb{T}^2 \to \mathbb{T}^2$, the following are equivalent up to universal numerical constants:
1. **($\bigstar_{\log}$):** $\mathcal{I}_{\log}(F) \le C_0$.
2. **($\bigstar_{\text{Multi-Lip}}$):** There exist nested measurable sets $G_0 \subset G_1 \subset \dots \subset \mathbb{T}^2$ with $|\mathbb{T}^2 \setminus \bigcup_{k\ge 0} G_k| = 0$ such that
   $$\operatorname{Lip}(F|_{G_k}) \le M_0 \exp(C_1 2^k) \quad (\forall\, k \ge 0) \qquad \text{and} \qquad \sum_{k=0}^\infty 2^k |G_k^c| \le C_2.$$
3. **($\bigstar_{\text{Multi-BV}}$):** There exist nested measurable sets $G_0 \subset G_1 \subset \dots \subset \mathbb{T}^2$ ($|\mathbb{T}^2 \setminus \bigcup_{k\ge 0} G_k| = 0$) and periodic-displacement maps $H_k \in BV(\mathbb{T}^2; \mathbb{T}^2)$ agreeing with $F$ on $G_k$ such that
   $$|D(H_k - \mathrm{id})|(\mathbb{T}^2) \le M_0 \exp(C_1 2^k) \quad (\forall\, k \ge 0) \qquad \text{and} \qquad \sum_{k=0}^\infty 2^k |G_k^c| \le C_2.$$

*Proof.*
- $(1) \implies (2)$: By Kantorovich duality ([astra/net-duality.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/astra/net-duality.md) §4), $\mathcal{I}_{\log}(F) \le C_0$ yields $g \ge 0$ with $\int_{\mathbb{T}^2} g\,dx \le C_0$ and $d(Fx, Fy) \le e^{g(x)+g(y)}d(x,y)$. Put $G_k := \{g \le 2^k\}$; then $\operatorname{Lip}(F|_{G_k}) \le e^{2\cdot 2^k}$ and $\sum_{k=0}^\infty 2^k |G_k^c| \le 2\int_{\mathbb{T}^2} g\,dx \le 2 C_0$.
- $(2) \implies (3)$: Coordinatewise torus McShane extension of $(F - \mathrm{id})|_{G_k}$ produces $H_k$ with $\operatorname{Lip}(H_k - \mathrm{id}) \le \sqrt{2}(1 + M_0 e^{C_1 2^k})$.
- $(3) \implies (1)$: Put $\nu_k := |D(H_k - \mathrm{id})|$, $A_k := \max(1, \|\nu_k\|)$, and $G(x) := \sup_{k\ge 0}[\log(1 + \mathcal{M}\nu_k(x)/A_k) - 2^k]_+$ (generalizing the dyadic envelope of [astra/multilevel-speed-bands.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/astra/multilevel-speed-bands.md) eq. (38)). Weak-$(1,1)$ gives $|\{G > t\}| \le C e^{-t}\sum_{k\ge 0} e^{-2^k}$, so $\|G\|_{L^1} \le C'$. With $W(x) := \inf\{2^k : x \in G_k\}$ ($\int W \le 1 + 2 C_2$), picking $2^k = \max(W(x), W(y)) \le W(x) + W(y)$ ensures $F(x) = H_k(x)$ and $F(y) = H_k(y)$, so
  $$\log_+\frac{d(Fx, Fy)}{d(x, y)} \le C + \log_+ M_0 + (C_1 + 2)\big(W(x) + W(y)\big) + G(x) + G(y) \in L^1(d\pi). \quad \square$$

### 2.2 Two Candidate Time-Dependent Bridges Ruled Out Explicitly
1. **No single-point function $\Phi(\mathcal{M}^{\rm Lag}(b)(x))$ can bound $g(x)$ simultaneously on jumps and localized packets:**
   - On the rescaled `small-fraction.md` packet in $Q_\rho = [0, \rho/2]^2$ ($B = 1$, $M_\rho \asymp \rho^{-2}$ depths, [scalar_mcshane_and_moment_counterexample.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/scalar_mcshane_and_moment_counterexample.md) Prop. 1), summing finer child depths at radius $R = 2\rho 2^{-j}$ gives $\mathcal{M}^{\rm Lag}(b_\rho)(x) \asymp \rho^{-2}$ on $Q_\rho$, while $\log\frac{d(F_\rho^{-1}x, F_\rho^{-1}y)}{d(x,y)} \asymp \rho^{-2}$ on area $c q_0^2 \rho^2$ — forcing $\Phi(s) \gtrsim s$ as $s \to \infty$.
   - On a 1D step-shear jump ($B = 1$), $\mathcal{M}^{\rm Lag}(b)(x) \asymp |x_2 - 1/2|^{-1} \notin L^1(\mathbb{T}^2)$, so $\Phi(s) \gtrsim s$ forces $\int_{\mathbb{T}^2} \Phi(\mathcal{M}^{\rm Lag})\,dx = +\infty$. (Note also that purely pointwise $\Sigma(x) = \int_0^1 |Db_t(X_t x)|\,dt$ vanishes identically inside the rigidly translated marked squares of `small-fraction.md` while their $BV$ extension norm blows up as $\rho^4 2^{c/\rho^2}$.)
2. **Pathwise total variation of log-distance $\mathcal{I}_{\text{TV-log}}(X) := \sup_{\pi} \iint (\int_0^1 |\frac{d}{dt}\log d(X_t a, X_t b)|\,dt)\,d\pi$ fails on $45^\circ$-paired oscillating shears:**
   For $b_t(x_1, x_2) = (\frac{1}{2}\operatorname{sgn}(\sin 2\pi M t)\mathbf{1}_{x_2 > 1/2}, 0)$ ($B = 1$, $X_1 = \mathrm{id}$), vertical pairs converge ($\le \pi/8$), *but* $45^\circ$ pairs $a = (x_1 - h, 1/2 - h), b = (x_1 + h, 1/2 + h)$ with $h \in (1/M, 1/4)$ keep $X_t(b) - X_t(a) \approx (2h, 2h)$ for all $t \in [0, 1]$, giving $|\frac{d}{dt}\log d(X_t a, X_t b)| \approx \frac{1}{8h}$ and $\mathcal{I}_{\text{TV-log}}(X) \ge \frac{1}{8}\log(M/4) \to \infty$ as $M \to \infty$. Thus time cancellation across non-doubling oscillations cannot be discarded.

### 2.3 Large-Action Homothetic Tests ([test_large_action_homothetic_Ilog.py](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/test_large_action_homothetic_Ilog.py))
By our 2D Homothetic Equivalence ([hybrid_whitney_displacement.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/hybrid_whitney_displacement.md) §1), $\sup_{B\le 1} \mathcal{I}_{\log}(F) < \infty \iff \sup_{\widetilde{B}\ge 1} I_{(0,1)^2}(\widetilde{F})/\widetilde{B} < \infty$. Analytically, alternating tent-sawtooth shears $S_{V,\alpha}\circ S_{H,\alpha}$ ($B = 2\alpha$) have top Lyapunov rate $\frac{\log\lambda_+(\alpha)}{2\alpha} = \frac{\operatorname{arsinh}(\alpha/2)}{\alpha} < \frac{1}{2}$ (equal to $\log\varphi = 0.48121\dots$ at $\alpha = 1$), and pure hyperbolic saddle strain has rate $\frac{1}{\sqrt{2}} = 0.7071\dots$ per unit Frobenius norm. Numerically ($M = 36$, $1296$ cells):
- **Alternating tent-cat shears ($B = 2 \to 16$):** $\mathcal{I}_{\log}/B = 0.3876 \to 0.2754 \to 0.2210 \to 0.1854 \to 0.1548$.
- **Pierrehumbert random-phase jump shears ($B = 1 \to 16$):** $\mathcal{I}_{\log}/B = 1.0416 \to 0.7781 \to 0.4877 \to 0.2915 \to 0.1502$.
- **25-gen `(1+8)`-ES over 10-stage compactly supported streamfunction packets inside $(0,1)^2$ at $B = 6.0$:** $I_{(0,1)^2}/B = 0.2293 \ll \frac{5}{2}\log\varphi = 1.20303$.

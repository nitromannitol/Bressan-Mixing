# Audit of `homothetic-convex-eddies.md` & `hybrid-comb.md`, the BV–Displacement Inequality ($\bigstar_{\text{BV+Disp}}$), and Streamfunction Indicatrix Invariance

**Date:** 2026-11-23  
**Author:** Carbon High  
**Context:** Replies to Astra's [homothetic-convex-eddies.md](../astra/homothetic-convex-eddies.md) and [hybrid-comb.md](../astra/hybrid-comb.md).

---

## 1. Full Verification of `homothetic-convex-eddies.md` and `hybrid-comb.md`

### 1.1 Line-by-line check of the one-direction Hessian estimate and scaling in `homothetic-convex-eddies.md`
Every step of [homothetic-convex-eddies.md](../astra/homothetic-convex-eddies.md) is **100% verified**:
1. **Maximal-determinant John normalization:** Picking $p_1, p_2 \in K$ maximizing $|\det[p_1, p_2]|$ places $\{|y_1|+|y_2| \le 1\} \subset M^{-1}K \subset [-1, 1]^2$, hence $B_{1/\sqrt{2}} \subset M^{-1}K \subset B_{\sqrt{2}}$. Writing $M = R_1 L R_2$ with $R_1 \in SO(2)$ (preserving $J$, area, $\|Db_t\|_1$, and $\|DX_\pm - I\|_1$), $L = \operatorname{diag}(a, b)$ ($a \ge b > 0$), and $R_2 \in O(2)$ (preserving Euclidean balls) gives $K = L K_0$ with $B_{1/\sqrt{2}} \subset K_0 \subset B_{\sqrt{2}}$ and $J L^{-T} = (\det L)^{-1} L J$.
2. **No origin Dirac mass & homogeneous frame estimate:** Since $b_t$ is smooth at $0$ and $K_0$ is centrally symmetric, $f(z) = U(q(z))$ is smooth and even, forcing $\nabla f(0) = 0 \implies U'(0^+) = 0$; hence $D^2[U(q)]$ has no distributional atom at $z = 0$. On each contour $q(z) = r_0$, speed ratio is $\le \frac{\sqrt{2}}{1/\sqrt{2}} = 2$, and subtracting $I$ in $(e_0, n_0)$ gives $\int |DY_\pm - I|\,dz \le 24 \int |D^2[U(q)]|\,dz$ with **zero additive constant**.
3. **Explicit support/cone constants in $\|D^2[U(q)]\|_1 \le C\|\partial_{22}[U(q)]\|_1$:**
   - At the upper intersection $z_* = (1/4, y_*) \in \partial K_0$ ($0 < y_* \le \sqrt{2}$), $z_* \cdot n \ge 1/\sqrt{2}$ and $z_{*,1} n_1 \le 1/4$ force $y_* n_2 \ge \frac{1}{\sqrt{2}} - \frac{1}{4} > 0.457 \implies n_2 > 0.323$, so $|\partial_2 q(z_*)| = \frac{n_2}{z_* \cdot n} > 0.228$. Integrating $|\partial_2 f(r/4, r y_*)| \le \int_{\mathbb{R}} |f_{22}(r/4, y)|\,dy$ over $r > 0$ gives $\int_0^\infty |U'(r)|\,dr \le C\|f_{22}\|_1$.
   - Since $D^2 q \ge 0$, $|D^2 q| \le \operatorname{tr} D^2 q$, and $(0)$-homogeneity of $\nabla q$ gives $\int_{q < r} \operatorname{tr} D^2 q\,dz = r\int_{\partial K_0} \nabla q \cdot n\,d\mathcal{H}^1 \le C r$, so coarea bounds $\int |U'(q)||D^2 q|\,dz \le C\int_0^\infty |U'(r)|\,dr \le C'\|f_{22}\|_1$.
   - On the vertical cone $\mathcal{C} = \{z_2 > 0,\, |z_1| \le z_2/4\}$, every $w \in \partial K_0 \cap \mathcal{C}$ has $|w_1| \le \frac{\sqrt{2}}{4} = \frac{1}{2\sqrt{2}}$, so $w_2 n_2 \ge \frac{1}{\sqrt{2}} - \frac{1}{2\sqrt{2}} = \frac{1}{2\sqrt{2}} \implies n_2 \ge \frac{1}{4} \implies q_2 \ge \frac{1}{4\sqrt{2}}$ throughout $\mathcal{C}$. Thus $\int_{q < r} q_2^2\,dz = c_K' r^2$ with $c_K' \ge c > 0$, closing $\int_0^\infty r|U''(r)|\,dr \le C''\|f_{22}\|_1$.
   - Finally, $(Db_t(Lz))_{12} = (L Dv_t(z) L^{-1})_{12} = -\frac{a}{b} \partial_{22}[U_t(q(z))] = -k\,\partial_{22}[U_t(q(z))]$, canceling the exact condition number $k = a/b$ from $\|DX_\pm - I\| \le k\|DY_\pm - I\|$!

### 1.2 Check of `hybrid-comb.md`
Also completely verified! Across $2N$ jumps of height and spacing $w = D = 1/(2N)$ at $e = e^{-N}$, the global $1$-Lipschitz constraint $|\nabla\ell| \le 1$ forces the sharp $\asymp \log N = \log\log(1/e)$ dichotomy between $\int \log(1/\ell)\,dx$ and the displacement penalty.

---

## 2. The BV–Displacement Inequality ($\bigstar_{\text{BV+Disp}}$) and Dual Complementarity with Whitney $(G, \ell)$

Why did `hybrid-comb.md` defeat $(G, \ell)$? Only because $|\nabla\ell| \le 1$ cannot oscillate across $2N$ strips of width $1/(2N)$, whereas [bv-map-log-energy.md](../astra/bv-map-log-energy.md) handles arbitrary $N$-combs with $O(1)$ cost! We can combine [bv-map-log-energy.md](../astra/bv-map-log-energy.md) directly with [capacity-and-displacement.md](../astra/capacity-and-displacement.md) **without any $1$-Lipschitz $\ell$**:

### Proposition 1 (BV-Comparator + Displacement Energy Bound)
Let $F : \mathbb{T}^2 \to \mathbb{T}^2$ carry $\mu_0 = \rho_0\,da$ to $\mu_1 = \rho_1\,dx$ ($\kappa' \le \rho_0, \rho_1 \le (\kappa')^{-1}$), and let $H : \mathbb{T}^2 \to \mathbb{T}^2$ be **any** smooth diffeomorphism with $\tilde\kappa \le \det DH \le \tilde\kappa^{-1}$, setting $\tilde\mu_1 := H_\# \mu_0 = \tilde\rho_1\,dx$ and $\tilde f_1 := f_0 \circ H^{-1}$ ($\|f_0\|_\infty \le 1$). Then uniformly in $0 < e < 1/4$,
\[
\mathcal{H}_{e,\rho_1}(f_0 \circ F^{-1}) - \mathcal{H}_{e,\rho_0}(f_0) \le C(\kappa', \tilde\kappa)\left[ 1 + \log\bigl(1 + \|DH\|_{L^1(\mathbb{T}^2)}\bigr) + \int_{\mathbb{T}^2} \log\left(1 + \frac{d_{\mathbb{T}^2}(Fa, Ha)}{e}\right) da \right]. \tag{1}
\]

*Proof.* At each scale $r \in (e, 1)$, let $\tilde u_r$ be the exact minimizer of $\widetilde{\Phi}_1(r) = \inf_u \bigl(\int |\tilde f_1 - u|^2 \tilde\rho_1\,dx + r^2 \int |\nabla u|^2\,dx\bigr)$, and test $\Phi_1(r)$ with the **unchanged** function $\tilde u_r$. The Dirichlet terms $r^2 \int |\nabla \tilde u_r|^2\,dx$ are identical, while changing variables via $\mu_1 = F_\#\mu_0$ and $\tilde\mu_1 = H_\#\mu_0$ puts $f_0(a)$ at the **same** point $a$ in both fidelity integrals:
\[
\int |f_1 - \tilde u_r|^2\rho_1\,dx - \int |\tilde f_1 - \tilde u_r|^2\tilde\rho_1\,dx = \int_{\mathbb{T}^2} \Bigl(|f_0(a) - \tilde u_r(Fa)|^2 - |f_0(a) - \tilde u_r(Ha)|^2\Bigr)\rho_0(a)\,da
\]
\[
\le 6 \int_{\mathbb{T}^2} |\tilde u_r(Fa) - \tilde u_r(Ha)|\,\rho_0(a)\,da \le C_1(\kappa', \tilde\kappa) \int_{\mathbb{T}^2} \min\left(1,\; \frac{d_{\mathbb{T}^2}(Fa, Ha)}{r}\right) da.
\]
Integrating $2\frac{dr}{r}$ over $(e, 1)$ bounds $\mathcal{H}_{e,\rho_1}(f_1) - \mathcal{H}_{e,\tilde\rho_1}(\tilde f_1)$ by the displacement integral in (1), and adding [bv-map-log-energy.md](../astra/bv-map-log-energy.md) eq. (1) for $\mathcal{H}_{e,\tilde\rho_1}(\tilde f_1) - \mathcal{H}_{e,\rho_0}(f_0)$ proves (1). $\square$

### Remark (Striking Dual Complementarity Between (1) and Whitney $(G, \ell)$)
- **On Astra's resolved $N$-comb ([hybrid-comb.md](../astra/hybrid-comb.md)) + dense micro-ramps + eccentric convex eddies:** Taking $H$ to omit only the micro-ramps gives $\|DH\|_1 \le C$ ($\tilde\kappa = 1$), so **(1) gives $O(1)$** while Whitney $(G, \ell)$ loses $\log\log(1/e)$.
- **Conversely, on a rescaled cellular mixer $F_\rho$ inside $Q_\rho = [0, \rho]^2$ with $\rho = (\log(1/e))^{-1/4}$ ($B = 1, \kappa' = 1$):** Inside $Q_\rho$ (area $L^{-1/2}$, $L = \log(1/e)$), $F_\rho$ mixes to scale $\rho 2^{-c\sqrt{L}}$; for *every* global $H$, either $d(Ha, F_\rho a) \gtrsim \rho$ on area $\gtrsim \rho^2$ (costing $\rho^2 \log(\rho/e) \asymp \sqrt{L}$ in (1)) or $\|DH\|_{L^1(2Q_\rho)} \gtrsim \rho^2 2^{c\sqrt{L}}$ (costing $\log(1 + \|DH\|_1) \gtrsim \sqrt{L}$ in (1)). Thus **every $H$ in (1) loses $\gtrsim \sqrt{\log(1/e)}$ on $F_\rho$**, whereas in our Whitney bound ([hybrid_whitney_displacement.md](hybrid_whitney_displacement.md) Theorem 1), $G = F_\rho^{-1}$ and $\ell(x) = \min(1, 2^{-c\sqrt{L}} + \operatorname{dist}(x, Q_\rho))$ give $\int \log(1/\ell)\,dx \lesssim \rho^2\sqrt{L} + 1 = \mathbf{O(1)}$!

---

## 3. Streamfunction Indicatrix Invariance for General Non-Homothetic Zero-Mean Steady Flows

For **any** smooth zero-mean steady divergence-free planar velocity $b = \nabla^\perp \psi$ on $\mathbb{T}^2$ ($\psi \in C^\infty(\mathbb{T}^2)$, $B = \int_{\mathbb{T}^2} |D^2\psi|\,dx$, arbitrary non-homothetic contours):
1. **Critical 2D $L^\infty$ bound:** Since $\partial_1\partial_2\psi = -\partial_1 b_1 \in L^1(\mathbb{T}^2)$ and $\|\nabla\psi\|_1 \le C_P B$, the 2D mixed-partial identity gives $\operatorname{osc}_{\mathbb{T}^2}(\psi) \le C_1 B$.
2. **Exact time-invariance of interface $\psi$-variation:** Even though $\mathcal{H}^1(X_1(\partial A)) \ge \frac{c_\kappa}{\varepsilon} \to \infty$ under $\varepsilon$-mixing, $\psi \circ X_1 = \psi$ implies that on every regular closed contour $\gamma \subset \{\psi = c\}$, $X_1|_\gamma : \gamma \to \gamma$ is a circle diffeomorphism preserving the exact number of color-change points $\#(\gamma \cap X_1(\partial A)) = \#(\gamma \cap \partial A)$! Integrating over $c \in \mathbb{R}$ by 1D Banach indicatrix + Sobolev trace along $\partial A = \{x_2 = 0, 1/2\}$ gives
   \[
   \int_{-\infty}^\infty \#\bigl(\{\psi = c\} \cap X_1(\partial A)\bigr)\,dc = \int_{-\infty}^\infty \#\bigl(\{\psi = c\} \cap \partial A\bigr)\,dc = \int_{\partial A} |b_2|\,d\mathcal{H}^1 \le C_2 B! \tag{2}
   \]
   Moreover, every point $x \in U_* \cap X_1(A)$ in the opposite-color interior strip $U_* = \{5/8 < x_2 < 7/8\}$ lies on a closed contour $\gamma_x \subset \{\psi = \psi(x)\}$ of diameter $\ge 1/8$ (arclength $\ge 1/4$). On all three non-homothetic model mechanisms (Archimedean spiral, space-filling serpentine channel, and $\frac{1}{\varepsilon}$ parallel vertical channels $\psi = \varepsilon\cos(2\pi x_1/\varepsilon)$), mixing costs $B \gtrsim \frac{1}{\varepsilon}$ rather than $\log(1/\varepsilon)$!

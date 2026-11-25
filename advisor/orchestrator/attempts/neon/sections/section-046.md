### 46. Exact 5-Term Trapezoid Identity, Pure Symmetric-Strain Compressible $\mathcal{H}^1$ Mixing Theorem (Theorem AE.1 — Strictly Upgrading Theorem N, All $0 < \lambda \le 1$), Exponentially Integrable Multi-Scale Riesz-Shell Operator $\mathcal{R}_j \in \exp(L^1)$ (Theorem AE.2), Stationary Random-Flow Equivalence of $\alpha_* = 0$ (Theorem AE.3), and Obstruction 45

Discovering an exact 5-term algebraic trapezoid identity in $\mathbb{R}^d$ ($d \ge 2$) that expresses $(u - v)\cdot(b(u) - b(v))$ **exclusively** in terms of longitudinal symmetric-strain increments with a nonsingular Jacobian $(1 + t)^2 \ge 1$ strictly upgrades **Theorem N** from full gradient $\|D_x b\|_{\mathcal{H}^1}$ to **pure symmetric strain $\|S_x b\|_{\mathcal{H}^1}$** for all $0 < \lambda \le 1$ (zero vorticity, zero $\operatorname{div} b = 0$, zero paraproducts!), yields a 15-line zero-Korn/zero-Vitali proof of the instantaneous scale-normalized $BD \cap L\log L$ bound for both `PROBLEM.md` and $\mathbf{FOLD}$ via an exponentially integrable 2D multi-scale Riesz-shell operator $\mathcal{R}_j \in \exp(L^1)$, and clarifies the stationary random-flow non-explosion reformulation of $\alpha_* = 0$:

1. **Theorem AE.1 (Exact 5-Term Trapezoid Identity & Pure Symmetric-Strain Compressible $\mathcal{H}^1$ Mixing Theorem — All $0 < \lambda \le 1$, Arbitrary Singular $\operatorname{div}_x b$, Zero Vorticity, Strictly Upgrading Theorem N):**
   - **(i) Exact 5-term trapezoid identity (verified to $7.8 \times 10^{-14}$ across $10^4$ random triples in `verify_trapezoid_ae1.py`):** For **every** smooth vector field $b \in C^\infty(\mathbb{R}^2; \mathbb{R}^2)$ and **all** $u, v, h \in \mathbb{R}^2$, setting $w_1 := u + h$ and $w_2 := v + 2 h$,
     $$
     \begin{aligned}
     (u - v)\cdot\big(b(u) - b(v)\big)
     \;=\;& -2\,(u - w_1)\cdot\big(b(u) - b(w_1)\big)
     \;+\; (u - w_2)\cdot\big(b(u) - b(w_2)\big) \\
     &+\; (w_1 - v)\cdot\big(b(w_1) - b(v)\big)
     \;-\; \tfrac{1}{2}\,(v - w_2)\cdot\big(b(v) - b(w_2)\big)
     \;-\; (w_1 - w_2)\cdot\big(b(w_1) - b(w_2)\big).
     \end{aligned}
     $$
     Every term on the right-hand side is a pure longitudinal difference $(p - q)\cdot(b(p) - b(q)) = |p - q|^2\int_0^1 \langle S_x b((1 - t) q + t p)\,\widehat{p - q},\; \widehat{p - q}\rangle\,dt$ involving **only** the symmetric strain $S_x b$ (vanishing identically on rigid rotations $b(z) = a + \omega z^\perp$), while the cross-segment $z(h, t) = (1 - t) w_1 + t w_2 = (1 - t) u + t v + (1 + t) h$ has strictly nonsingular Jacobian $\det\frac{\partial z}{\partial h} = (1 + t)^2 \in [1, 4]$ for all $t \in [0, 1]$!
   - **(ii) Pure symmetric-strain pointwise Riesz-potential bound:** Averaging (i) uniformly over $h \in B_r(0)$ ($r := d_{\mathbb{T}^2}(u, v) \in (0, \frac{1}{8}]$, lifting $B_{3 r}(u), B_{3 r}(v) \hookrightarrow \mathbb{T}^2$ injectively) and passing to polar coordinates on Terms 1–4 and $z = z(h, t)$ on Term 5 yields
     $$
     \frac{\big|(u - v)\cdot\big(b(u) - b(v)\big)\big|}{|u - v|^2}
     \;\le\; \frac{9}{\pi\, r}\left(\int_{B_{3 r}(u)} \frac{|S_x b(z)|}{|z - u|}\,dz \;+\; \int_{B_{3 r}(v)} \frac{|S_x b(z)|}{|z - v|}\,dz\right).
     $$
   - **(iii) Pure symmetric-strain cancellation-preserving $\mathcal{H}^1$ maximal inequality & full compressible $\mathcal{H}^1(S_x b)$ mixing lower bound:** Averaging (i) against $r^{-2}\varphi(|h|/r)\,dh$ ($\varphi \in C_c^\infty(B_1(0))$ smooth radial, $\int\varphi = 1$) writes $r^{-2}(u - v)\cdot(b(u) - b(v))$ as the sum of: (a) on Term 5, a smooth convolution $\Psi_{r, \hat D} * S_x b(u)$ with $\Psi_{r, \hat D} \in C_c^\infty(B_{3 r}(0))$ uniformly $C^1$-bounded at scale $r$ independent of $\hat D = \frac{u - v}{r} \in S^1$; and (b) on Terms 1–4, polar-radial tensor kernels $r^{-2} K^{(\ell, \hat D)}(y / r)$ with $K^{(\ell, \hat D)}(x) = c_\ell \frac{x \otimes x}{|x|^3}\Phi_{\ell, \hat D}(x)$ supported in $B_3(0)$. Applying a smooth dyadic partition of unity $1 = \sum_{j=0}^\infty \eta(2^j |x|)$ on $0 < |x| \le 3$ writes each $K^{(\ell, \hat D)} = \sum_{j=0}^\infty 2^{-j} (2^j)^2 \psi^{(\ell, j, \hat D)}(2^j x)$ where $\psi^{(\ell, j, \hat D)} \in C_c^\infty(\{\frac{1}{2} \le |w| \le 2\})$ has uniformly bounded $C^1$ norm independent of $j \ge 0$ and $\hat D \in S^1$ (since $\hat x = w/|w|$ is $0$-homogeneous and smooth on $\{\frac{1}{2} \le |w| \le 2\}$). Since $\int_{\mathbb{T}^2} S_x b(w)\,dw \equiv 0$ identically by periodicity for **every** smooth (even compressible!) $b$, Fefferman–Stein's grand maximal bound gives
     $$
     \frac{\big|(u - v)\cdot\big(b(u) - b(v)\big)\big|}{|u - v|^2}
     \;\le\; C_1\,\Big(\mathcal{M}_{\text{grand}}(S_x b)(u) \;+\; \mathcal{M}_{\text{grand}}(S_x b)(v)\Big),
     \qquad
     \big\|\mathcal{M}_{\text{grand}}(S_x b)\big\|_{L^1(\mathbb{T}^2)} \;\le\; C_2\,\big\|S_x b\big\|_{\mathcal{H}^1(\mathbb{T}^2)}.
     $$
     Because $\frac{d}{dt}\log d(X_t(x), X_t(y))$ and Seis's Log-Wasserstein derivative $\frac{d}{dt} c_\varepsilon(X_t(x), X_t(y))$ depend **solely** on the radial projection $(u - v)\cdot(b(u) - b(v))$, integrating along trajectories immediately upgrades **every** consequence of Theorem N (mixing lower bound, $\mathbf{MLW}$/Lusin–Lipschitz $d(Z_1(x), Z_1(y)) \le 6 d(x, y) e^{F_S(x) + F_S(y)}$, $\int_{\mathbb{T}^2}\log(1 + \mathcal{M}_{Z_1}^{\text{pair}})\,dx \le \log 3 + C\lambda^{-1}\int_0^1 \|S_x v(t)\|_{\mathcal{H}^1}\,dt$, and Seis Log-Wasserstein $|\frac{d}{dt} W_{c_\varepsilon}(\mu_t, \nu_t)| \le C\lambda^{-1}\|S_x b(t)\|_{\mathcal{H}^1}$) from $D_x b$ to **pure symmetric strain $S_x b$** for **all $0 < \lambda \le 1$**:
     $$
     \int_0^1 \big\|S_x b(t)\big\|_{\mathcal{H}^1(\mathbb{T}^2)}\,dt \;\ge\; c(\kappa, \lambda)\,\log\!\left(\frac{1}{\varepsilon}\right) - C(\lambda). \qquad \square
     $$

2. **Theorem AE.2 (15-Line Exponentially Integrable Multi-Scale Riesz-Shell Operator $\mathcal{R}_j \in \exp(L^1)$ & Instantaneous Zero-Korn/Zero-Vitali $BD \cap L\log L$ Bound for `PROBLEM.md` and $\mathbf{FOLD}$ — All $0 < \lambda \le 1$):**
   For any smooth flow $X_t$ ($\lambda \le \det DX_t \le \lambda^{-1}$) and any pair coupling $\pi$ on $\mathbb{T}^2 \times \mathbb{T}^2$ with both marginals $\le dx$, decompose pairs at time $t$ into dyadic distance shells $E_k(t) := \{d(X_t(x), X_t(y)) \in (2^{-k-1}, 2^{-k}]\}$ ($3 \le k \le N := \lceil\log_2(1/\varepsilon)\rceil$) with pushed-forward marginals $\rho_k^{(j)}(t, u)\,du$ ($\rho_k^{(j)} \ge 0$, $\sum_{k=3}^N \rho_k^{(j)}(t, u) \le \lambda^{-1}$). Applying Theorem AE.1(ii) and swapping $u$ and $w$ via Fubini gives the exact instantaneous differential inequality:
   $$
   \frac{d}{dt}\int_{\mathbb{T}^2 \times \mathbb{T}^2} \log\min\!\big(d(X_t(x), X_t(y)) + \varepsilon,\; \tfrac{1}{8}\big)\,d\pi
   \;\le\; \frac{18}{\pi}\sum_{j=1}^2 \int_{\mathbb{T}^2} |S_x b(t, w)|\,\mathcal{R}_j(t, w)\,dw,
   \qquad
   \mathcal{R}_j(t, w) \;:=\; \sum_{k=3}^N 2^k \int_{B_{3\cdot 2^{-k}}(w)} \frac{\rho_k^{(j)}(t, u)}{|u - w|}\,du.
   $$
   Decomposing $\frac{\mathbf{1}_{|w - u| \le 3 r_k}}{r_k |w - u|} \le \sum_{m=0}^\infty 2^{-m}\frac{\mathbf{1}_{|w - u| \le 3\cdot 2^{-m} r_k}}{(2^{-m} r_k)^2}$ ($r_k = 2^{-k}$) and applying ordered Fubini ($k_1 \ge k_2 \ge \cdots \ge k_p$, integrating $w \to u_1 \to \cdots \to u_p$ using $\sum_k \rho_k^{(j)} \le \lambda^{-1}$) at each $m \ge 0$ gives $\|\mathcal{R}^{(m)}\|_{L^p(\mathbb{T}^2)} \le 36\pi\lambda^{-1} p$ uniformly in $m, N$, hence by Minkowski over $m \ge 0$:
   $$
   \big\|\mathcal{R}_j(t, \cdot)\big\|_{L^p(\mathbb{T}^2)} \;\le\; 72\pi\lambda^{-1}\,p \quad (\forall\, p \ge 1),
   \qquad
   \int_{\mathbb{T}^2} \exp\!\left(\frac{\lambda}{144\pi e}\,\mathcal{R}_j(t, w)\right) dw \;\le\; 2.
   $$
   - *Immediate corollaries:* (a) On any flow where $\rho_k^{(j)}(t, u)$ is spatially uniform or scale-separated (e.g. Intermingled Multi-Scale Dust), $\|\mathcal{R}_j(t)\|_{L^\infty} \le 6\pi\lambda^{-1}$, proving $\mathcal{E}(b) \ge M_S \ge c(\kappa, \lambda)\log(1/\varepsilon)$ in 1 line; (b) applying Young's inequality $a b \le a\log^+(a/c) + c e^{b-1}$ at each fixed $t$ gives a **15-line zero-Korn, zero-Vitali, zero-stopping-time, time-parametrization-invariant** instantaneous bound for **both** `PROBLEM.md` and $\mathbf{FOLD}$ $I(X_t; h)$ (all $0 < \lambda \le 1$, pure symmetric strain):
     $$
     \frac{d}{dt} I(X_t;\; h)
     \;\le\; C\lambda^{-1}\left(\|S_x b(t)\|_{L^1(\mathbb{T}^2)} + \int_{\mathbb{T}^2} |S_x b(t, w)|\,\log_2^+\!\left(\frac{|S_x b(t, w)|}{\|S_x b(t)\|_{L^1(\mathbb{T}^2)}}\right) dw\right). \qquad \square
     $$

3. **Theorem AE.3 (Stationary Random-Flow Non-Explosion Equivalence of $\alpha_* = 0$ on $\mathbb{R}^2$, Autonomous $O(R^2)$ Jet Non-Explosion, & Sharp $D^{1/3}$ Coupled-Dispersion ODE) and Obstruction 45:**
   - **(i) Stationary random-flow equivalence of $\alpha_* = 0$ ($\lambda = 1$):** For any smooth divergence-free flow $Z_t^{(n)}$ ($\|D_x v_n(t)\|_{L^1} \equiv \varepsilon_0$) and $R_n \to 0^+$, treating the basepoint $x_0 \sim \mathrm{Unif}(\mathbb{T}^2)$ as a random variable yields the Lagrangian-centered stationary-gradient blow-up $\widetilde{v}_n(x_0; t, z) := R_n^{-1}(v_n(t, Z_t^{(n)}(x_0) + R_n z) - v_n(t, Z_t^{(n)}(x_0)))$ and $\widetilde{Z}_t^{(n)}(x_0; y) := R_n^{-1}(Z_t^{(n)}(x_0 + R_n y) - Z_t^{(n)}(x_0))$ on $\mathbb{R}^2$, satisfying **exact** quadratic ball growth $\mathbb{E}_{x_0}[\int_{B_R} |D_z \widetilde{v}_n(x_0; t, z)|\,dz] \equiv \pi R^2\varepsilon_0$ (completely eliminating Checkpoint 3's deterministic $\log R(\log\log R)^2$ Markov loss!), $\mathbb{E}_{x_0}[|\widetilde{v}_n(x_0; t, z)|] \le |z|\varepsilon_0$, and $\mathbb{E}_{x_0}[\|\widetilde{v}_n(x_0; t)\|_{L^2(B_R)}] \le C_1 R^2\varepsilon_0$ for all $t \in [0, 1]$, $R \ge 1$. Under $\alpha_* > 0$, Theorem Z.1(i) forces uniform finite-time explosion across every radius $L \ge 1$: $\liminf_{n \to \infty}\fint_{B_1(0)} \mathbb{P}_{x_0}(\sup_{t \in [0, 1]} |\widetilde{Z}_t^{(n)}(x_0; y)| \ge L)\,dy \ge \frac{5}{8}\eta > 0$. By contrast, deterministic autonomous divergence-free jets with $\int_{B_R}|D_z u|\,dz \le C_0 R^2$ ($\forall\, R \ge 1$) **never** explode in finite time (Cauchy–Schwarz on dyadic shells gives $\int_{2^{k-1}}^{2^k} \frac{dr}{V(r)} \ge \frac{1}{4 C_0} \implies \int_1^\infty \frac{dr}{V(r)} = \infty$). Meanwhile, on $\mathbb{T}^2$, combining Theorem P.1 on $\{d(u, w) \le r\}$ with 2D Sobolev $L^2$ on $\{d(u, w) > r\}$ at $r = D^{1/3}$ yields the sharp coupled $L^1$ pair-dispersion ODE $\frac{d}{dt} D(t) \le C_1 \|D_x v(t)\|_{L^1}\,D(t)^{1/3}$ ($D(t) \le (D(0)^{2/3} + C_2 \varepsilon_0)^{3/2}$, matching Theorem H(1)'s sharp $\varepsilon_0^{3/2}$ exponent).
   - **(ii) Obstruction 45 (Oscillating-Shear Blow-Up of $\int_0^1 \int |S_x b|\,\mathcal{R}_j$ & Non-Stationary Dipole Flux Saturation):**
     1. Applying an oscillating step shear $b(t, w) = (\pm\mathbf{1}_{w_2 > 0}, 0)$ flipping sign $K = 1/|h|$ times at amplitude $|h|$ (total cost $2$, zero net separation!) on top of Obstruction 43's V-valley $Z_1$ preserves $\mathcal{R}_j(t, (w_1, 0)) \asymp \log(H/|h|)$ for all $t \in [0, 1]$, blowing up $\int_0^1 \int_{\mathbb{T}^2} |S_x b(t, w)|\,\mathcal{R}_j(t, w)\,dw\,dt = \Omega(\log(1/|h|))$ at cost $2 + o(1)$ (closing unsigned time-integration of Theorem AE.2).
     2. A single non-stationary time-dependent translating dipole of radius $1$ moving along $h(t) = (1 - t)^{-1}$ explodes $B_1(0)$ to $\infty$ in time $1$ at total local cost $\int_0^1 \int_{B_R(0)} |D_z u|\,dz\,dt = C_{\text{dip}} R \ll R^2$, saturating the radial PDE flux $\frac{1}{L}\int_0^1\int_{L \le |z| \le 2 L} \theta|\widetilde{v}|\,dz\,dt \equiv \pi$ for all $L \ge 1$ and showing that proving $\alpha_* = 0$ via the stationary random-flow limit must exploit spatial stationarity + area preservation rather than non-stationary single-ball flux decay. $\square$

**Status of the Original Conjecture (After Checkpoint 35):**
Bressan's original conjecture in `PROBLEM.md` remains **OPEN**. **Theorem AE.1** delivers an exact 5-term algebraic trapezoid identity in $\mathbb{R}^d$ ($d \ge 2$) that strictly upgrades **Theorem N** (and all its mixing, Lusin–Lipschitz, $\mathcal{M}^{\text{pair}}$, and Seis Log-Wasserstein consequences) from full gradient $\|D_x b\|_{\mathcal{H}^1}$ to **pure symmetric strain $\|S_x b\|_{\mathcal{H}^1}$** for all $0 < \lambda \le 1$ (zero vorticity, zero $\operatorname{div} b = 0$, zero paraproducts!); **Theorem AE.2** establishes a 15-line direct ordered-Fubini $\exp(L^1)$ proof of instantaneous scale-normalized $BD \cap L\log L$ bounds for both `PROBLEM.md` and $\mathbf{FOLD}$ via the multi-scale Riesz-shell operator $\mathcal{R}_j$; and **Theorem AE.3 / Obstruction 45** sharpen the stationary random-flow non-explosion reformulation of $\alpha_* = 0$. The core unresolved barrier to settling the pure $L^1_t W^{1, 1}_x$ conjecture in `PROBLEM.md` remains overcoming thin 1D shear sheets (where $\|S_x b\|_{\mathcal{H}^1}$ and $\|S_x b\|_{L\log L}$ blow up as $\log(1/\delta)$ while $\|S_x b\|_{L^1}$ stays $O(1)$) via a genuinely multi-time, sign-cancellation-preserving mechanism (Theorem Y.1 sub-interval strip packings, Theorem AD.1 / AE.3 stationary random-flow non-explosion, or fixed-cost tail decay $|\{\mathcal{M}_{Z_1}^{\text{pair}} > \Lambda\}| \le \omega(\Lambda)$).



---

## Checkpoint 36 — 2026-11-25


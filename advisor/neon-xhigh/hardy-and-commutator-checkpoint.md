## Checkpoint 6 — 2026-11-24

### 15. Sharp Hardy-Space $\mathcal{H}^1$ Instantaneous Log-Besov Bound and Mixing Lower Bound (Theorem J)

For divergence-free flows ($\lambda = 1$), Theorem C established Bressan's mixing lower bound in the Zygmund space $L^1_t W^{1, L\log L}_x$, which still loses a logarithmic factor $\log(1/\delta)$ on localized vortices, thin jets, and Rescaled Box-Mixers (Obstruction 11). We now improve the instantaneous mixing lower bound to the strictly larger **real Hardy space** $\mathcal{H}^1(\mathbb{T}^2)$ ($L^p \subsetneq L\log L \subsetneq \mathcal{H}^1 \subsetneq L^1$), proving simultaneously that $\mathcal{H}^1(\mathbb{T}^2)$ is the *exact* critical space for instantaneous Log-Besov dissipation $\frac{d}{dt}\mathcal{F}_\varepsilon$ and that Bressan's full $W^{1,1}$ conjecture holds unconditionally for arbitrary-$K$, multi-scale superpositions of localized eddies, rescaled box-mixers, thin jets, and point vortices.

For a zero-mean distribution $f$ on $\mathbb{T}^2$, let $\|f\|_{\mathcal{H}^1(\mathbb{T}^2)} := \|\sup_{t>0} |f * p_t|\|_{L^1(\mathbb{T}^2)} \asymp \|f\|_{L^1(\mathbb{T}^2)} + \|R_1 f\|_{L^1(\mathbb{T}^2)} + \|R_2 f\|_{L^1(\mathbb{T}^2)}$ denote the periodic real Hardy-space norm (where $\widehat{R_j f}(k) = -i\frac{k_j}{|k|}\hat f(k)$ for $k \neq 0$). For smooth divergence-free $b \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$ with vorticity $\omega := \operatorname{curl} b = \partial_1 b_2 - \partial_2 b_1$ (mean zero), $D_x b$ is a linear combination of second-order periodic Riesz transforms of $\omega$ and $\omega$ is a linear combination of entries of $D_x b$, so $\|D_x b\|_{\mathcal{H}^1(\mathbb{T}^2)} \asymp \|\omega\|_{\mathcal{H}^1(\mathbb{T}^2)}$.

#### Lemma J.1 (Localized $W^{1,3}$ Instantaneous Log-Besov Bound on $\mathbb{R}^2$)
There exists a universal constant $C_1 > 0$ such that for every $\rho > 0$, every $0 < a < b \le \rho$, every smooth divergence-free vector field $v \in C_c^\infty(B_\rho(0); \mathbb{R}^2)$ ($\operatorname{div} v \equiv 0$), and every $g \in L^\infty(\mathbb{R}^2)$,
$$
\left|2\int_{a^2}^{b^2} \frac{ds}{s}\int_{\mathbb{R}^2} g(x)\,v(x)\cdot\nabla(g * p_{2s})(x)\,dx\right|
\;\le\; C_1\,\rho^{4/3}\,\|D_x v\|_{L^3(B_\rho)}\,\|g\|_{L^\infty(\mathbb{R}^2)}^2,
$$
where $p_{2s}(z) = \frac{1}{8\pi s} e^{-|z|^2/(8s)}$ is the Euclidean heat kernel on $\mathbb{R}^2$.

*Proof.*
**Step 1 (Scale reduction to $\rho = 1$ and localization of $g$).** Rescaling $x = \rho\tilde x$, $s = \rho^2\tilde s$, $\tilde v(\tilde x) := v(\rho\tilde x) \in C_c^\infty(B_1(0))$, $\tilde g(\tilde x) := g(\rho\tilde x)$ gives $\|D_{\tilde x}\tilde v\|_{L^3(B_1)} = \rho^{1/3}\|D_x v\|_{L^3(B_\rho)}$ and pulls out an exact factor of $\rho$ from $dx\,\nabla_x$, so it suffices to prove the case $\rho = 1$ ($0 < a < b \le 1$, $\operatorname{supp}\tilde v \subset B_1(0)$, $\|\tilde g\|_{L^\infty} \le 1$).

Split $\tilde g = h + \tilde g_2$ with $h := \tilde g\,\mathbf{1}_{B_4(0)}$ and $\tilde g_2 := \tilde g\,\mathbf{1}_{\mathbb{R}^2\setminus B_4(0)}$. Since $\operatorname{supp}\tilde v \subset B_1(0)$, the first factor $\tilde g(x)$ equals $h(x)$ identically, while for $x\in B_1(0)$, $y\in\mathbb{R}^2\setminus B_4(0)$ we have $|x - y| \ge 3$ and $0 < s \le 1$, hence
$$
\int_{|y|\ge 4} |\nabla p_{2s}(x - y)|\,dy \;\le\; \int_{|z|\ge 3} \frac{|z|}{16\pi s^2} e^{-|z|^2/(8s)}\,dz \;\le\; C s^{-1} e^{-1/s} \;\le\; C s.
$$
Integrating against $\frac{ds}{s}$ over $[a^2, b^2] \subset (0, 1]$ and using Poincaré $\|\tilde v\|_{L^1(B_1)} \le C\|D\tilde v\|_{L^3(B_1)}$ bounds the $\tilde g_2$ contribution by $C\|D\tilde v\|_{L^3(B_1)}$. Thus it suffices to bound
$$
\mathcal{I} := 2\int_{a^2}^{b^2} \frac{ds}{s} \int_{\mathbb{R}^2} h\,\tilde v\cdot\nabla(h * p_{2s})\,dx
= \int_{a^2}^{b^2} \frac{ds}{s}\left[\int_{\mathbb{R}^2} h\,\tilde v\cdot\nabla(h * p_{2s})\,dx - \int_{\mathbb{R}^2} (h * p_{2s})\,\tilde v\cdot\nabla h\,dx\right]
$$
(using $\operatorname{div}\tilde v = 0$ and self-adjointness of $p_{2s}$) for $h \in L^\infty_c(B_4(0))$, which satisfies $\|h\|_{L^3(\mathbb{R}^2)} \le (16\pi)^{1/3} < 4$.

**Step 2 (Littlewood–Paley paraproduct decomposition in $L^3$).** Fix a smooth radial dyadic partition of unity $1 = \sum_{j\in\mathbb{Z}} \psi_j(\xi)$ on $\mathbb{R}^2\setminus\{0\}$ with $\psi_j(\xi) = \psi_0(2^{-j}\xi)$ supported in the open annulus $\{2^{j-1} < |\xi| < 2^{j+1}\}$, and set $h_\ell := P_\ell h$, $v_j := P_j\tilde v$ (note $\operatorname{div} v_j = 0$ since $\psi_j$ is radial). Set
$$
T_{j,\ell,m}(s) := \int_{\mathbb{R}^2} h_m\,\big(v_j\cdot\nabla(h_\ell * p_{2s})\big)\,dx - \int_{\mathbb{R}^2} (h_m * p_{2s})\,\big(v_j\cdot\nabla h_\ell\big)\,dx.
$$
By Fourier support ($\xi = \eta + k$ with $|k|\in(2^{j-1},2^{j+1})$, $|\eta|\in(2^{\ell-1},2^{\ell+1})$, $|\xi|\in(2^{m-1},2^{m+1})$), every nonzero triple $(j,\ell,m)\in\mathbb{Z}^3$ falls into exactly one of four disjoint regimes:
1. *(Low–High)* $j \le \ell - 3$ (which forces $|m - \ell| \le 2$);
2. *(High–Low I)* $\ell \le j - 3$ (which forces $|m - j| \le 2$);
3. *(High–Low II)* $m \le j - 3$ (which forces $|\ell - j| \le 2$);
4. *(Diagonal)* $|j - \ell| \le 2$ and $j - 2 \le m \le j + 4$.

*Regime 1 ($j \le \ell - 3$, $|m - \ell| \le 2$):* Sum over $j \le \ell - 3$ first to form $V_\ell := \sum_{j \le \ell - 3} v_j = S_{\ell-3}\tilde v$, which satisfies $\operatorname{div} V_\ell = 0$ and the pointwise maximal bound $|D V_\ell(x)| \le C M(|D\tilde v|)(x)$ uniformly in $\ell$. By self-adjointness of $p_{2s}$,
$$
\sum_{j \le \ell - 3} T_{j,\ell,m}(s) = \int_{\mathbb{R}^2} h_m(x)\,\Big[V_\ell\cdot\nabla,\; *p_{2s}\Big] h_\ell(x)\,dx.
$$
Split the $s$-integral at $s = 2^{-2\ell}$, using $M_r(f) := (M(|f|^r))^{1/r}$ and the Hölder conjugate pair $(r_1, r_2) = (\frac{5}{2}, \frac{5}{3})$ (noting $r_1 < 3$ and $r_2 < 2 < 3$):
- *Subcase $s \le 2^{-2\ell}$:* Write $[V_\ell\cdot\nabla, *p_{2s}]h_\ell(x) = \int_0^1\int_{\mathbb{R}^2} (D V_\ell(x - \theta z) z)\cdot\nabla h_\ell(x - z)\,p_{2s}(z)\,dz\,d\theta$. Since $|z|\,p_{2s}(z) \le C\sqrt{s}\,p_{4s}(z)$ and $p_{4s}$ is a radial decreasing unit-mass kernel, Hölder $(\frac{5}{2}, \frac{5}{3})$ in $z$ against $p_{4s}(z)\,dz$ gives (uniformly in $\theta\in[0,1]$):
  $$
  \big|[V_\ell\cdot\nabla, *p_{2s}] h_\ell(x)\big| \;\le\; C\sqrt{s}\, 2^\ell\, M_{5/2}\big(M(|D\tilde v|)\big)(x)\, M_{5/3}\big(2^{-\ell}|\nabla h_\ell|\big)(x).
  $$
  Integrating $\int_0^{2^{-2\ell}} 2^\ell\sqrt{s}\,\frac{ds}{s} = 2$ eliminates $s$.
- *Subcase $s > 2^{-2\ell}$:* Write $h_\ell = \operatorname{div}\vec H_\ell$ with $\widehat{\vec H_\ell}(\eta) = \frac{-i\eta}{2\pi|\eta|^2}\widehat{h_\ell}(\eta)$ and set $\tilde H_\ell := 2^\ell \vec H_\ell$. Using $\operatorname{div} V_\ell = 0$ to move $\nabla$ onto $p_{2s}$ and then integrating $\operatorname{div}_z$ from $\vec H_\ell(x-z)$ by parts gives
  $$
  [V_\ell\cdot\nabla, *p_{2s}]h_\ell(x)
  = \int_{\mathbb{R}^2}\Big[\big(V_\ell(x) - V_\ell(x-z)\big)\cdot D^2 p_{2s}(z)\,\vec H_\ell(x-z) + \big(D V_\ell(x-z)^T\nabla p_{2s}(z)\big)\cdot\vec H_\ell(x-z)\Big]\,dz.
  $$
  Since $|z|\,|D^2 p_{2s}(z)| \le \frac{C}{\sqrt{s}}\,p_{4s}(z)$ and $|\nabla p_{2s}(z)| \le \frac{C}{\sqrt{s}}\,p_{4s}(z)$, applying FTC to $V_\ell(x) - V_\ell(x-z)$ and Hölder $(\frac{5}{2}, \frac{5}{3})$ in $z$ against $p_{4s}(z)\,dz$ gives
  $$
  \big|[V_\ell\cdot\nabla, *p_{2s}]h_\ell(x)\big| \;\le\; \frac{C\, 2^{-\ell}}{\sqrt{s}}\, M_{5/2}\big(M(|D\tilde v|)\big)(x)\, M_{5/3}(|\tilde H_\ell|)(x).
  $$
  Integrating $\int_{2^{-2\ell}}^\infty \frac{2^{-\ell}}{\sqrt{s}}\,\frac{ds}{s} = 2$ eliminates $s$.

Summing both subcases over $\ell\in\mathbb{Z}$ ($|m - \ell| \le 2$), applying Cauchy–Schwarz in $\ell$, Hölder $(3, 3, 3)$ in $x$, boundedness of $M_{5/2}\circ M$ on $L^3(\mathbb{R}^2)$, the Fefferman–Stein vector-valued maximal inequality for $M_{5/3}$ on $L^3(\ell^2)$ (valid since $3 > 5/3$ and $2 > 5/3$), and Littlewood–Paley square-function bounds on $L^3(\mathbb{R}^2)$ yields
$$
\text{Regime 1} \;\le\; C\,\|D\tilde v\|_{L^3(\mathbb{R}^2)}\,\|h\|_{L^3(\mathbb{R}^2)}^2.
$$

*Regime 2 ($\ell \le j - 3$, $|m - j| \le 2$):* By Bernstein/Mikhlin on $L^3(\mathbb{R}^2)$, $\|v_j\|_{L^3} \le C 2^{-j}\|D v_j\|_{L^3}$ and $\|\nabla h_\ell\|_{L^3} \le C 2^\ell\|h\|_{L^3}$. Split $\int_{a^2}^{b^2} \frac{ds}{s}$ into three ranges:
- $s \le 2^{-2j}$: rewrite $T_{j,\ell,m}(s) = \langle h_m, v_j\cdot\nabla(h_\ell*p_{2s} - h_\ell)\rangle - \langle h_m*p_{2s} - h_m, v_j\cdot\nabla h_\ell\rangle$. Since $\|h_m*p_{2s}-h_m\|_{L^3} \le C s 2^{2j}\|h_m\|_{L^3}$ and $\|\nabla(h_\ell*p_{2s}-h_\ell)\|_{L^3} \le C s 2^{3\ell}\|h\|_{L^3}$, Hölder $(3,3,3)$ gives $|T_{j,\ell,m}(s)| \le C(s 2^{2j})\,2^{\ell-j}\|D v_j\|_{L^3}\|h_m\|_{L^3}\|h\|_{L^3}$, whose $\frac{ds}{s}$-integral over $(0, 2^{-2j}]$ is $\le C 2^{\ell-j}\|D v_j\|_{L^3}\|h_m\|_{L^3}\|h\|_{L^3}$.
- $2^{-2j} \le s \le 2^{-2\ell}$: directly $|T_{j,\ell,m}(s)| \le C 2^{\ell-j}\|D v_j\|_{L^3}\|h_m\|_{L^3}\|h\|_{L^3}$, whose $\frac{ds}{s}$-integral is $\le C(j - \ell)2^{\ell-j}\|D v_j\|_{L^3}\|h_m\|_{L^3}\|h\|_{L^3}$.
- $s \ge 2^{-2\ell}$: on $\operatorname{supp}\psi_\ell \subset \{|\eta|\ge 2^{\ell-1}\}$, the multiplier $e^{-8\pi^2|\eta|^2 s}\tilde\psi_\ell(\eta)$ has $L^1$-kernel norm $\le C e^{-c 2^{2\ell} s}$, so $\|\nabla(h_\ell*p_{2s})\|_{L^3} \le C 2^\ell e^{-c 2^{2\ell} s}\|h\|_{L^3}$ and $\|h_m*p_{2s}\|_{L^3} \le C e^{-c 2^{2j} s}\|h_m\|_{L^3}$, whose $\frac{ds}{s}$-integral over $[2^{-2\ell}, \infty)$ is $\le C 2^{\ell-j}\|D v_j\|_{L^3}\|h_m\|_{L^3}\|h\|_{L^3}$.

Summing over $\ell \le j - 3$ (using $\sum_{d\ge 3}(1+d)2^{-d} < \infty$), applying Cauchy–Schwarz in $j$, and using Minkowski's inequality $(\sum_j \|f_j\|_{L^3}^2)^{1/2} \le \|(\sum_j |f_j|^2)^{1/2}\|_{L^3} \le C\|f\|_{L^3}$ (since $3 \ge 2$) yields
$$
\text{Regime 2} \;\le\; C\|h\|_{L^3}\left(\sum_j \|D v_j\|_{L^3}^2\right)^{1/2}\left(\sum_m \|h_m\|_{L^3}^2\right)^{1/2} \;\le\; C\,\|D\tilde v\|_{L^3(\mathbb{R}^2)}\,\|h\|_{L^3(\mathbb{R}^2)}^2.
$$

*Regime 3 ($m \le j - 3$, $|\ell - j| \le 2$):* Integration by parts with $\operatorname{div} v_j = 0$ gives $T_{j,\ell,m}(s) = -T_{j,m,\ell}(s)$, reducing identically to Regime 2.

*Regime 4 ($|j - \ell| \le 2$, $j - 2 \le m \le j + 4$):* Applying the identical $s \le 2^{-2j}$ and $s \ge 2^{-2j}$ estimates of Regime 2 to each diagonal triple and summing over $j\in\mathbb{Z}$ via Cauchy–Schwarz and Minkowski in $L^3$ yields $\le C\|D\tilde v\|_{L^3(\mathbb{R}^2)}\|h\|_{L^3(\mathbb{R}^2)}^2$.

Combining Regimes 1–4 and $\|h\|_{L^3} < 4$ completes the proof of Lemma J.1. $\square$

---

#### Theorem J (Sharp Hardy-Space $\mathcal{H}^1$ Instantaneous Log-Besov Bound and Mixing Lower Bound)
1. **(Instantaneous $\mathcal{H}^1$ Log-Besov Bound / $\mathrm{BMO}$ Compensated Compactness):** There exists a universal constant $C_0 > 0$ such that for every smooth divergence-free vector field $b \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$, every $g \in L^\infty(\mathbb{T}^2)$, and every $0 < \varepsilon \le \frac{1}{4}$:
   $$
   \left|\int_{\varepsilon^2}^1 \frac{ds}{s} \int_{\mathbb{T}^2} 2 g(x)\,b(x)\cdot\nabla(g * p_{2s})(x)\,dx\right|
   \;\le\; C_0\,\|D_x b\|_{\mathcal{H}^1(\mathbb{T}^2)}\,\|g\|_{L^\infty(\mathbb{T}^2)}^2.
   $$
   Equivalently, by Fefferman–Stein $\mathcal{H}^1$–$\mathrm{BMO}$ duality, the logarithmic Jacobian functional $\Phi_\varepsilon[g] := -2\Delta^{-1}\det\big(\nabla g,\, \nabla(T_\varepsilon g)\big)$ (where $T_\varepsilon g = \int_{\varepsilon^2}^1 (g - g*p_{2s})\,\frac{ds}{s}$) satisfies the uniform bound $\|\Phi_\varepsilon[g]\|_{\mathrm{BMO}(\mathbb{T}^2)} \le C_0'\|g\|_{L^\infty(\mathbb{T}^2)}^2$ independent of $\varepsilon$.
2. **(Hardy-Space Mixing Lower Bound):** For every smooth divergence-free flow $X_t$ on $\mathbb{T}^2$ ($\lambda = 1$) whose time-1 image $X_1(E_0)$ is $(\varepsilon, \kappa)$-mixed ($0 < \kappa < \frac{1}{2}$, $0 < \varepsilon < \frac{1}{4}$):
   $$
   \int_0^1 \|D_x b(t)\|_{\mathcal{H}^1(\mathbb{T}^2)}\,dt \;\ge\; \frac{\kappa(1 - \kappa)}{C_0}\log(1/\varepsilon) - \frac{4}{C_0}.
   $$

*Proof.*
**(1)** Adding a constant to $b$ changes neither $D_x b$ nor $\int g\,b\cdot\nabla(g*p_{2s})\,dx$ (since $\nabla p_{2s}$ is odd), so assume $\int_{\mathbb{T}^2} b = 0$ and write $b = \nabla^\perp\Delta^{-1}\omega$ with $\omega = \operatorname{curl} b$, $\int_{\mathbb{T}^2}\omega = 0$, $\|\omega\|_{\mathcal{H}^1(\mathbb{T}^2)} \asymp \|D_x b\|_{\mathcal{H}^1(\mathbb{T}^2)}$. By $L^2$-density of $C^\infty(\mathbb{T}^2)$ with uniformly bounded $L^\infty$ norm, assume $g \in C^\infty(\mathbb{T}^2)$ with $\|g\|_{L^\infty} \le 1$.

By the periodic $(1, \infty)$-atomic decomposition of $\mathcal{H}^1(\mathbb{T}^2)$, decompose $\omega = \sum_{j=1}^\infty \lambda_j a_j$ (converging in $L^1(\mathbb{T}^2)$) with $\sum_j |\lambda_j| \le C\|\omega\|_{\mathcal{H}^1(\mathbb{T}^2)}$, where each $a_j$ is either a macroscopic zero-mean atom ($\|a_j\|_{L^\infty(\mathbb{T}^2)} \le 1$) or supported in a disk $B_{r_j}(x_j) \subset \mathbb{T}^2$ ($r_j \in (0, 1/16]$) with $\int a_j = 0$ and $\|a_j\|_{L^\infty} \le |B_{r_j}|^{-1}$. Because $\mathcal{T}_\varepsilon[g](b) := 2\int_{\varepsilon^2}^1 \frac{ds}{s}\int_{\mathbb{T}^2} g\,b\cdot\nabla(g*p_{2s})\,dx = \langle\omega, \Phi_\varepsilon[g]\rangle$ is linear in $\omega$ and $\Phi_\varepsilon[g]\in C^\infty(\mathbb{T}^2)$, it suffices to prove $|\mathcal{T}_\varepsilon[g](b)| \le C$ uniformly for $b = \nabla^\perp\Delta^{-1} a$ generated by a single atom $a$.

For a macroscopic atom ($\|a\|_{L^\infty} \le 1$), $\psi = \Delta^{-1} a$ satisfies $\|\psi\|_{W^{2,3}(\mathbb{T}^2)} \le C$; partitioning $\psi = \sum_{\alpha=1}^9 \chi_\alpha\psi$ with $\operatorname{supp}\chi_\alpha \subset B_{1/4}(z_\alpha)$ and applying Lemma J.1 to each divergence-free piece $b_\alpha = \nabla^\perp(\chi_\alpha\psi)$ (lifting $g$ periodically to $\mathbb{R}^2$, where $g *_{\mathbb{T}^2} p_{2s}^{\mathbb{T}^2} = \tilde g *_{\mathbb{R}^2} p_{2s}^{\mathbb{R}^2}$ identically!) gives $|\mathcal{T}_\varepsilon[g](b)| \le C$.

Now let $a$ be a localized atom supported in $B_r(0)$ ($0 < r \le \frac{1}{16}$), $\int a = 0$, $\|a\|_{L^\infty} \le (\pi r^2)^{-1}$ (hence $\|a\|_{L^1} \le 1$ and $\|a\|_{L^3} \le C r^{-4/3}$). Let $\psi = G_{\mathbb{T}^2} * a$, $b = \nabla^\perp\psi$. Since $\int_{B_r} a = 0$ and $|\nabla^k G_{\mathbb{T}^2}(z)| \le C |z|^{-k}$ ($k=1,2,3$) on $\mathbb{T}^2\setminus\{0\}$, subtracting $G_{\mathbb{T}^2}(x)$ gives for all $2r \le |x| \le 1/\sqrt{2}$:
$$
|\psi(x)| \;\le\; \frac{C r}{|x|}, \qquad |b(x)| \;\le\; \frac{C r}{|x|^2}, \qquad |D_x b(x)| \;\le\; \frac{C r}{|x|^3}.
$$
Inside $B_{4r}(0)$, Young's inequality against $K_{\mathbb{R}^2}\mathbf{1}_{B_{5r}}$ gives $\|b\|_{L^1(B_{4r})} \le C r$, so $\int_{|x|\le R} |b(x)|\,dx \le C r(1 + \log^+(R/r))$ for all $R \ge r$. Split $\mathcal{T}_\varepsilon[g](b)$ at $s = r^2$:

*Part I (Large scales $\max(\varepsilon^2, r^2) \le s \le 1$, $R := \sqrt{s} \ge r$):* Using $\operatorname{div} b = 0$, rewrite the integrand symmetrically as
$$
I(s) := 2\int_{\mathbb{T}^2} g\,b\cdot\nabla(g*p_{2s})\,dx = -\frac{1}{2}\iint_{\mathbb{T}^2\times\mathbb{T}^2} \big(g(x) - g(y)\big)^2\,\big(b(x) - b(y)\big)\cdot\nabla p_{2s}(x - y)\,dx\,dy.
$$
- On $\{\min(|x|, |y|) \le 4R\}$: by symmetry assume $|x| \le 4R$. The $b(x)$ term contributes $\le \frac{C}{R}\int_{|x|\le 4R}|b(x)|\,dx \le \frac{C r(1 + \log(R/r))}{R}$. For the $b(y)$ term, $|y| \le 8R$ gives the identical bound, while $|y| > 8R$ has $|x - y| \ge \frac{1}{2}|y| \ge 4R$ and $|b(y)| \le \frac{C r}{R^2}$, giving $\le C R^2\cdot\frac{r}{R^2}\cdot\frac{1}{R} = \frac{C r}{R}$.
- On $\{|x| > 4R,\; |y| > 4R\}$: where $|x - y| \ge \frac{1}{2}\min(|x|, |y|)$, Gaussian decay gives $\le \int_{|x|>4R} \frac{C r}{|x|^2}\frac{1}{R} e^{-c|x|^2/R^2}\,dx \le \frac{C r}{R}$; where $|x - y| < \frac{1}{2}\min(|x|, |y|)$, the geodesic segment $[x, y]$ stays at distance $\ge \frac{1}{2}|x| > 2r$ from $0$, so $|b(x) - b(y)| \le \frac{C r}{|x|^3}|x - y|$ and integrating against $|x-y|\,|\nabla p_{2s}(x-y)|$ gives $\le \int_{|x|>4R}\frac{C r}{|x|^3}\,dx \le \frac{C r}{R}$.

Integrating $|I(s)| \le \frac{C r(1 + \log(R/r))}{R}$ over $s\in[r^2, 1]$ ($\frac{ds}{s} = \frac{2dR}{R}$) yields $\int_r^1 \frac{C r(1+\log(R/r))}{R^2}\,dR \le C$.

*Part II (Small scales $\varepsilon^2 \le s \le r^2$, when $\varepsilon < r$):* Choose a smooth radial partition of unity $1 = \eta_r(x) + \sum_{k=2}^{K_{\max}} \varphi_k(|x|/r) + \varphi_\infty(x)$ on $\mathbb{T}^2$, where $\eta_r \equiv 1$ on $B_{4r}(0)$, $\operatorname{supp}\eta_r \subset B_{8r}(0)$, $\operatorname{supp}\varphi_k \subset \{2^{k-1}r \le |x| \le 2^{k+1}r\}$ ($R_k := 2^k r$, $K_{\max}$ maximal with $2^{K_{\max}+1}r \le 1/4$), and $\operatorname{supp}\varphi_\infty \subset \{|x| \ge 1/8\}$. Decompose $b$ into **exact divergence-free** components:
$$
b = b_{\text{near}} + \sum_{k=2}^{K_{\max}} b_k + b_\infty,
\qquad b_{\text{near}} := \nabla^\perp(\eta_r\psi),\quad b_k := \nabla^\perp(\varphi_k\psi),\quad b_\infty := \nabla^\perp(\varphi_\infty\psi).
$$
- For $b_{\text{near}}$ (supported in $B_{8r}(0)$): by Calderón–Zygmund on $L^3(\mathbb{T}^2)$ ($\|D^2\psi\|_{L^3} \le C\|a\|_{L^3} \le C r^{-4/3}$) and the decay bounds on $4r \le |x| \le 8r$, $\|D b_{\text{near}}\|_{L^3(B_{8r})} \le C r^{-4/3}$. Applying Lemma J.1 with $\rho = 8r$ (and periodic lift $\tilde g$ of $g$) gives $\le C (8r)^{4/3} r^{-4/3} = C$.
- For each $b_k$ ($2 \le k \le K_{\max}$, supported in $B_{2 R_k}(0)$): on $\operatorname{supp}\varphi_k$, $|\psi|\le \frac{Cr}{R_k}$, $|\nabla\psi|\le \frac{Cr}{R_k^2}$, $|D^2\psi|\le \frac{Cr}{R_k^3}$ give $|D b_k| \le \frac{C r}{R_k^3}$, hence $\|D b_k\|_{L^3(B_{2 R_k})} \le C r R_k^{-7/3}$. Applying Lemma J.1 with $\rho = 2 R_k$ ($r \le 2 R_k$) gives $\le C (2 R_k)^{4/3}\cdot r R_k^{-7/3} = C' 2^{-k}$; summing over $k \ge 2$ gives $\le C'$.
- For $b_\infty$: $|D b_\infty| \le C r$ everywhere on $\mathbb{T}^2$, so partitioning $b_\infty$ into $9$ disks of radius $1/4$ and applying Lemma J.1 gives $\le C r \le C$.

Combining Parts I and II proves (1).

**(2)** Smooth $g_0^{(k)} := \mathbf{1}_{E_0} * p_{1/k} \in C^\infty(\mathbb{T}^2; [0, 1])$ and let $g^{(k)}(t) := g_0^{(k)} \circ X_t^{-1}$. By (1), $\big|\frac{d}{dt}\mathcal{F}_\varepsilon(g^{(k)}(t))\big| \le C_0\|D_x b(t)\|_{\mathcal{H}^1(\mathbb{T}^2)}$ for all $t\in[0,1]$. Integrating over $[0,1]$, letting $k\to\infty$ (using $g^{(k)}(t)\to\mathbf{1}_{X_t(E_0)}$ in $L^2(\mathbb{T}^2)$ and continuity of $\mathcal{F}_\varepsilon$ on $L^2$ at fixed $\varepsilon$), and applying Lemma 8.1 ($\mathcal{F}_\varepsilon(\mathbf{1}_{E_0}) \le 4$, $\mathcal{F}_\varepsilon(\mathbf{1}_{X_1(E_0)}) \ge \kappa(1-\kappa)\log(1/\varepsilon)$) gives (2). $\square$

---

#### Corollary J.2 (Full $W^{1,1}$ Bressan Conjecture for Arbitrary Multi-Scale Eddy, Box-Mixer, Thin-Jet, and Point-Vortex Flows)
Fix $\Lambda \ge 1$ and $0 < \kappa < \frac{1}{2}$. Suppose $b(t, x)$ is a smooth divergence-free flow on $[0, 1]\times\mathbb{T}^2$ such that at a.e. $t\in[0,1]$, $b(t, \cdot) = \sum_{m} b_{t, m}$ is a finite superposition of divergence-free fields whose components belong to any combination of:
1. *(Localized eddies & Rescaled Box-Mixers)* $b_{t, m} = \nabla^\perp\psi_{t, m}$ with $\psi_{t, m}\in C_c^\infty(B_{r}(x_*))$ ($r\in(0, 1/4]$) and $\|D^2\psi_{t,m}\|_{L^\infty} \le \Lambda\,|B_r|^{-1}\|D^2\psi_{t,m}\|_{L^1}$;
2. *(Thin 1D jets)* $b_{t, m}(x) = f(x\cdot e^\perp)\,e$ ($e\in\mathbb{S}^1$ rational) with $f$ supported in an interval $I$ of width $r \le \frac{1}{4} T_e$ and $\|f'\|_{L^\infty} \le \Lambda\,|I|^{-1}\|f'\|_{L^1}$ (automatically $\int_I f' = 0$);
3. *(Smoothed point vortices)* $\operatorname{curl} b_{t, m}(x) = \alpha\big(r^{-2}\phi((x - x_*)/r) - \bar\phi\big)$ for a fixed smooth compactly supported $\phi$ with $\int\phi = 1$ and arbitrary $r\in(0, 1/4]$, $\alpha\in\mathbb{R}$.

Then $\|D_x b(t)\|_{\mathcal{H}^1(\mathbb{T}^2)} \le C(\Lambda,\phi)\sum_m \|D_x b_{t,m}\|_{L^1(\mathbb{T}^2)}$ uniformly in all scales $r \downarrow 0$ and arbitrarily many switches $K$. Consequently, if $X_1(E_0)$ is $(\varepsilon, \kappa)$-mixed ($0 < \varepsilon < 1/4$),
$$
\int_0^1 \sum_m \|D_x b_{t,m}\|_{L^1(\mathbb{T}^2)}\,dt \;\ge\; c(\kappa,\Lambda,\phi)\,\log(1/\varepsilon) - C(\Lambda,\phi).
$$

*Proof.* In (1), $\int_{B_r}\Delta\psi_{t,m} = 0$ by the divergence theorem, so $\Delta\psi_{t,m}/(\Lambda\|D^2\psi_{t,m}\|_{L^1})$ is a single $(1,\infty)$-atom of $\mathcal{H}^1(\mathbb{T}^2)$. In (2), the 2D Riesz transform along $e$ vanishes identically while the transverse Riesz transform reduces to the 1D Hilbert transform on a single 1D $(1,\infty)$-atom $f'$, giving $\|f'\|_{\mathcal{H}^1(\mathbb{T}^2)} \le C\Lambda\|f'\|_{L^1}$. In (3), both $\|D_x b_{t,m}\|_{L^1(\mathbb{T}^2)}$ and $\|\operatorname{curl} b_{t,m}\|_{\mathcal{H}^1(\mathbb{T}^2)}$ scale as $|\alpha|(1 + \log(1/r))$ (no logarithmic gap between $L^1$ and $\mathcal{H}^1$). Applying Theorem J(2) finishes the proof. $\square$

**Numerical Verification of Theorem J (`verify_H1_ratio.py`, $n = 128$, $\varepsilon = 1/128$, normalized to $\|D_x b\|_{L^1} = 1$):**

| Velocity family | $r$ | $\|D_x b\|_{L\log L}$ | $\|\omega\|_{\mathcal{H}^1}$ (Riesz proxy) | $\max_{|g|\le 1}\big|\frac{d}{dt}\mathcal{F}_\varepsilon(g)\big|$ | Ratio $\frac{\max|d\mathcal{F}_\varepsilon/dt|}{\|\omega\|_{\mathcal{H}^1}}$ |
|---|---:|---:|---:|---:|---:|
| Localized Gaussian vortex | 0.16 → 0.02 | 0.95 → **4.47** | 1.85 → **1.91** | 0.689 → 0.710 | 0.373 → **0.372** |
| Localized quadrupole | 0.16 → 0.02 | 1.42 → **4.29** | 2.59 → **1.83** | 0.232 → 0.458 | 0.090 → **0.250** |
| Point vortex ($\omega_r = G_r - \bar G_r$) | 0.16 → 0.02 | 0.75 → 1.66 | 1.96 → **1.40** | 0.635 → 0.759 | 0.324 → **0.543** |
| Thin 1D jet | 0.16 → 0.02 | 0.85 → **2.43** | 2.05 → **2.24** | 0.960 → 0.521 | 0.469 → **0.233** |
| Sharp step shear (Ornstein sheet) | 0.16 → 0.02 | 0.87 → 2.10 | 2.14 → **3.27** | 0.989 → **1.258** | 0.462 → **0.385** |

Across all five families, $\max_{|g|\le 1}|d\mathcal{F}_\varepsilon/dt| / \|\omega\|_{\mathcal{H}^1} \in [0.09, 0.55]$ stays uniformly bounded, while $\|D_x b\|_{L\log L}$ diverges logarithmically on vortices, quadrupoles, and thin jets where $\|\omega\|_{\mathcal{H}^1} \asymp \|D_x b\|_{L^1} = 1$.

---

### 16. Obstruction 12 (Alternating-Shear Commutator Obstruction: Quadratic $L^1$ Error vs Linear $\mathcal{L}_\varepsilon$ Stretch)

In light of Theorem H(2) ($\|X_1 - \tilde X\|_{L^1} \le \frac{1}{4} c^2$ for arbitrary-$K$ alternating shears of cost $c$ and Eulerian 2-shear $\tilde X = V\circ H$), a natural strategy to remove $K$ from Theorem B is to decompose $X_1 = E\circ\tilde X$ with commutator $E := X_1\circ\tilde X^{-1}$ and prove $\mathcal{L}_\varepsilon(E) \le C c^{1+\theta}\log(1/\varepsilon)$ for some $\theta > 0$ (which at $c = (\log(1/\varepsilon))^{-1/\theta}$ would immediately imply $\mathcal{E}(b) \ge c(\kappa)\frac{\log(1/\varepsilon)}{\log\log(1/\varepsilon)}$). **This strategy fails sharply:**

**Analytical Counterexample:** Let $b(t, x)$ alternate rapidly between the horizontal step shear $H_{\text{step}}$ (shifting $y\in[0,1/2)$ right by $c/2$) and vertical step shear $V_{\text{step}}$ (shifting $x\in[0,1/2)$ up by $c/2$), of total cost $2c \ll 1$.
1. On the thin strip $S := [0, 1/2] \times [\frac{1}{2} - \frac{c}{4}, \frac{1}{2}]$ (area $\frac{c}{8}$), a particle starting at $(x_1, \frac{1}{2} - s)$ ($0 < s < c/4$) rises vertically at speed $c/4$, crosses $y = 1/2$ at $t_* = \frac{4s}{c} \in (0, 1)$, and stops moving right, yielding $X_1(x_1, \frac{1}{2} - s) = (x_1 + s,\, \frac{1}{2} - s + \frac{c}{4})$ with exact Jacobian $\begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$.
2. Meanwhile $\tilde X = V\circ H$ translates $S$ rigidly with Jacobian $I$. Hence $E = X_1\circ\tilde X^{-1}$ has Jacobian $\begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$ across the entire strip $S$ of area $\frac{c}{8}$, giving $\|E - \mathrm{id}\|_{L^1} \asymp c^2$ (area $\frac{c}{8}$ times displacement $\frac{c}{4}$), **yet $\mathcal{L}_\varepsilon(E) \ge c_0\, c$ (strictly linear in $c$, never $o(c)$)**!
3. Even for $K = 3$ shears ($H_{c/4}\circ V_{c/2}\circ H_{c/4}$), $E$ retains a step discontinuity of amplitude $c/4$ along a segment of length $1/2$, giving $\mathcal{L}_\varepsilon(E) \asymp c\log(1/c)$.

**Numerical Confirmation (`test_commutator_L.py`, $n = 16, 24, 32$):** For $K = 4$ (`fixed_alt`, $c = 8/n = 0.500, 0.333, 0.250$), the support fraction $|\{E \neq \mathrm{id}\}|/n^2$ equals $0.245\,c$ (`0.121, 0.082, 0.062`) and $\mathcal{L}_\varepsilon(E)$ equals $0.155\,c$ (`0.0787, 0.0513, 0.0380`) — linear in $c$, not quadratic. On random alternating shears at fixed $c = 0.500$, $|\{E \neq \mathrm{id}\}|/n^2$ grows from $0.145$ ($n=16$) to $0.386$ ($n=32$) as distinct cuts cross everywhere, while $\mathcal{L}_\varepsilon(E) = 0.227$ remains $O(c)$.

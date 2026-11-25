### 11. Sharp Eulerian–Lagrangian $L^1$ Approximation Bounds (Theorem H) and $W^{1,p}\to W^{1,1}$ Interpolation (Corollary C.3)

#### Theorem H (Sharp Eulerian–Lagrangian Approximation in $L^1$)
Let $b(t,x)$ be a smooth divergence-free velocity field on $[0,1]\times\mathbb{T}^2$ with $\int_{\mathbb{T}^2} b(t,x)\,dx = 0$ for all $t\in[0,1]$ and cost $c := \mathcal{E}(b) = \int_0^1 \|D_x b(t)\|_{L^1(\mathbb{T}^2)}\,dt$. Let $X_t$ be its flow ($X_0 = \mathrm{id}$), and let $E_1(x) := x + \int_0^1 b(t,x)\,dt \pmod{\mathbb{Z}^2}$ be the Eulerian time-averaged displacement map.

1. **(General $L^1_t W^{1,1}_x$ divergence-free flows — sharp $c^{3/2}$ rate):** If $c \le 1$, then
   $$
   \int_{\mathbb{T}^2} d_{\mathbb{T}^2}\big(X_1(x),\, E_1(x)\big)\,dx \;\le\; C_0\, c^{3/2},
   $$
   for a universal constant $C_0 < \infty$. The exponent $3/2$ is sharp.
2. **(Arbitrary-$K$ alternating horizontal/vertical shears — sharp $c^2$ rate):** Suppose at every $t\in[0,1]$, either $b(t,x) = (f(t,x_2), 0)$ or $b(t,x) = (0, g(t,x_1))$ (smooth in $x$, measurable in $t$, with arbitrarily many direction switches $K$ and $\int b(t) = 0$). Set $F(x_2) := \int_0^1 f(t,x_2)\,dt$, $G(x_1) := \int_0^1 g(t,x_1)\,dt$ (zeroing $f$ on vertical-shear times and $g$ on horizontal-shear times), and define the area-preserving 2-shear composition $\tilde X(x_1,x_2) := \big(x_1 + F(x_2),\, x_2 + G(x_1+F(x_2))\big)$. Then
   $$
   \int_{\mathbb{T}^2} d_{\mathbb{T}^2}\big(X_1(x),\, E_1(x)\big)\,dx \;\le\; \frac{1}{8}\, c^2,
   \qquad
   \int_{\mathbb{T}^2} d_{\mathbb{T}^2}\big(X_1(x),\, \tilde X(x)\big)\,dx \;\le\; \frac{1}{4}\, c^2,
   $$
   completely independent of the number of switches $K$. The exponent $2$ is sharp.

*Proof.*
**(1) General divergence-free flows:** Fix a smooth radial mollifier $\eta\in C_c^\infty(B_1(0))$ with $\eta\ge 0$, $\int\eta = 1$, and set $\eta_\rho(z) = \rho^{-2}\eta(z/\rho)$ for $\rho\in(0,1/4]$, $b^\rho(t,\cdot) := b(t,\cdot)*\eta_\rho$. Lifting $X_t(x) - x = \int_0^t b(s, X_s(x))\,ds$ to $\mathbb{R}^2$ gives
$$
\int_{\mathbb{T}^2} d_{\mathbb{T}^2}(X_1(x), E_1(x))\,dx \le \int_0^1\int_{\mathbb{T}^2} |b(t, X_t(x)) - b(t, x)|\,dx\,dt.
$$
For each $t\in[0,1]$, by the triangle inequality and $\det DX_t \equiv 1$,
$$
\int_{\mathbb{T}^2} |b(t, X_t(x)) - b(t,x)|\,dx \le 2\|b(t) - b^\rho(t)\|_{L^1(\mathbb{T}^2)} + \int_{\mathbb{T}^2} |b^\rho(t, X_t(x)) - b^\rho(t,x)|\,dx.
$$
The first term is bounded by $2\rho\|D_x b(t)\|_{L^1(\mathbb{T}^2)}$. For the second term, applying the fundamental theorem of calculus along $s\mapsto X_s(x)$ ($0\le s\le t$), changing variables $z = X_s(x)$ ($\det DX_s\equiv 1$), and using Cauchy–Schwarz, Young's convolution inequality $\|D_x b^\rho(t)\|_{L^2} \le \|\eta_\rho\|_{L^2}\|D_x b(t)\|_{L^1} = \frac{\|\eta\|_{L^2}}{\rho}\|D_x b(t)\|_{L^1}$, and 2D Sobolev–Poincaré $\|b(s)\|_{L^2} \le C_S\|D_x b(s)\|_{L^1}$:
$$
\int_{\mathbb{T}^2} |b^\rho(t, X_t(x)) - b^\rho(t,x)|\,dx
\le \int_0^t \int_{\mathbb{T}^2} |D_x b^\rho(t,z)|\,|b(s,z)|\,dz\,ds
\le \frac{\|\eta\|_{L^2} C_S}{\rho}\,\|D_x b(t)\|_{L^1}\int_0^t \|D_x b(s)\|_{L^1}\,ds.
$$
Integrating over $t\in[0,1]$ (using $\int_0^1 a(t)\int_0^t a(s)\,ds\,dt = \frac{1}{2}c^2$) gives
$$
\int_{\mathbb{T}^2} d_{\mathbb{T}^2}(X_1(x), E_1(x))\,dx \le 2\rho c + \frac{\|\eta\|_{L^2} C_S}{2\rho}\, c^2.
$$
Setting $\rho := \frac{1}{4}\sqrt{c} \le \frac{1}{4}$ yields $\le (\frac{1}{2} + 2\|\eta\|_{L^2} C_S)\, c^{3/2}$.

*Sharpness of $c^{3/2}$:* Take $b(x) = \nabla^\perp\psi(x)$ where $\psi(r) = \frac{r^2}{2}\chi(r/\sqrt{c})$ ($\chi\in C_c^\infty(-1,1)$, $\chi\equiv 1$ on $[0,1/2]$) centered at $(1/2,1/2)$. Then $\int b = 0$, $|D^2\psi| = O(1)$ on $B_{\sqrt{c}}$, so $\mathcal{E}(b) \asymp c$. On $B_{\sqrt{c}/2}$, $b(x) = (-x_2, x_1)$ is rigid rotation at unit angular speed, so $|X_1(x) - (x + b(x))| = r\sqrt{3 - 2(\cos 1 + \sin 1)} \approx 0.488 r$; integrating over $B_{\sqrt{c}/2}$ gives $\|X_1 - E_1\|_{L^1} \ge c_1 c^{3/2}$.

**(2) Alternating horizontal/vertical shears:** Let $A_H := \int_0^1 \|f'(t)\|_{L^1(\mathbb{T}^1)}\,dt$ and $A_V := \int_0^1 \|g'(t)\|_{L^1(\mathbb{T}^1)}\,dt$, so $A_H + A_V = c$. Since $\int_{\mathbb{T}^1} g(s, u)\,du = 0$, for all $u,v\in\mathbb{T}^1$ we have $|g(s,u) - g(s,v)| \le \frac{1}{2}\|g'(s)\|_{L^1}$, and integrating over $v$ gives $\|g(s)\|_{L^1(\mathbb{T}^1)} \le \frac{1}{2}\|g'(s)\|_{L^1(\mathbb{T}^1)}$ (and similarly $\|f(s)\|_{L^1} \le \frac{1}{2}\|f'(s)\|_{L^1}$). Applying FTC along $s\mapsto X_s(x)$ and changing variables $z = X_s(x)$ ($\det DX_s\equiv 1$):
$$
\int_{\mathbb{T}^2} |f(t, X_{t,2}(x)) - f(t, x_2)|\,dx
\le \int_0^t\int_{\mathbb{T}^2} |f'(t, X_{s,2}(x))|\,|g(s, X_{s,1}(x))|\,dx\,ds
= \|f'(t)\|_{L^1}\int_0^t \|g(s)\|_{L^1}\,ds
\le \frac{1}{2}\|f'(t)\|_{L^1}\int_0^t \|g'(s)\|_{L^1}\,ds.
$$
Adding the symmetric bound for $|g(t, X_{t,1}(x)) - g(t, x_1)|$ and integrating over $t\in[0,1]$ yields
$$
\int_{\mathbb{T}^2} d_{\mathbb{T}^2}(X_1(x), E_1(x))\,dx
\le \frac{1}{2}\iint_{0\le s < t\le 1}\big(\|f'(t)\|_{L^1}\|g'(s)\|_{L^1} + \|g'(t)\|_{L^1}\|f'(s)\|_{L^1}\big)\,ds\,dt
= \frac{1}{2} A_H A_V \le \frac{1}{8}\, c^2.
$$
Finally,
$$
\int_{\mathbb{T}^2} d_{\mathbb{T}^2}(\tilde X(x), E_1(x))\,dx
\le \iint_{\mathbb{T}^2} |G(x_1 + F(x_2)) - G(x_1)|\,dx_1\,dx_2
\le \|G'\|_{L^1}\|F\|_{L^1} \le \frac{1}{2} A_V A_H \le \frac{1}{8}\, c^2.
$$
Summing gives $\|X_1 - \tilde X\|_{L^1} \le \frac{1}{4} c^2$. Sharpness of $c^2$ is attained by the three smooth linear shears $H_{c/2}\circ V_c\circ H_{c/2}$, where $X_1(x,y) - \tilde X(x,y) = (\frac{c^2}{2}x, -\frac{c^2}{2}y) + O(c^3)$. $\square$

---

#### Corollary C.3 (Sharp $W^{1,p} \to W^{1,1}$ Logarithmic Interpolation)
Under the hypotheses of Theorem C (all $0 < \lambda \le 1$, $0 < \kappa < 1/2$, $0 < \varepsilon < \frac{\kappa\lambda}{16}$), for every $p > 1$:
$$
\int_0^1 \|D_x b(t)\|_{L^1(\mathbb{T}^2)}\left(5 + \frac{9p}{p-1}\log\frac{\|D_x b(t)\|_{L^p(\mathbb{T}^2)}}{\|D_x b(t)\|_{L^1(\mathbb{T}^2)}}\right)dt
\;\ge\; \frac{\kappa^2\lambda^2}{1024}\log\left(\frac{\kappa\lambda}{24\varepsilon}\right).
$$

*Proof.*
At each $t$ with $A := \|D_x b(t)\|_{L^1} > 0$, set $u(x) := |D_x b(t,x)|/A$ so $\int_{\mathbb{T}^2} u\,dx = 1$. Since $-u\log u \le 1/e$ for $u\in(0,1)$, applying Jensen's inequality to the probability measure $d\nu = u\,dx$ and the concave function $\log$ yields
$$
\int_{\mathbb{T}^2} u\log^+ u\,dx
= \int_{\mathbb{T}^2} u\log u\,dx + \int_{\{u<1\}} (-u\log u)\,dx
\le \frac{1}{p-1}\int_{\mathbb{T}^2} \log(u^{p-1})\,u\,dx + \frac{1}{e}
\le \frac{1}{p-1}\log\left(\int_{\mathbb{T}^2} u^p\,dx\right) + \frac{1}{e}
= \frac{p}{p-1}\log\frac{\|D_x b(t)\|_{L^p}}{\|D_x b(t)\|_{L^1}} + \frac{1}{e}.
$$
Substituting this into Theorem C and noting $1 + \frac{9}{e} < 5$ proves Corollary C.3. $\square$

---


# Research Log: Sharp Lower Bounds for the Cost of Mixing in Bressan's Problem

**Started:** 2026-11-26 13:35 EST

---

## 1. Shear-Sum Equivalence, Scale-Window Bianchini Bound, and the Unit-Cost Stretch Reduction (2026-11-26 14:12 EST)

### 1.1 Notation and Conventions
On the flat unit torus $\mathbb T^2 = (\mathbb R/\mathbb Z)^2$ with geodesic distance $d(\cdot,\cdot)$, let $A_1 := \{(x,y)\in\mathbb T^2 : 0\le y < 1/2\}$. For a smooth velocity field $b \in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ with $\operatorname{div}_x b \equiv 0$, let $X_t$ ($\partial_t X_t = b(t, X_t)$, $X_0 = \mathrm{id}$) be its area-preserving flow and
$$
\operatorname{cost}(b) \ :=\ \int_0^1 \int_{\mathbb T^2} |D_x b(t,z)|_F\,dz\,dt
$$
its cost, where $|M|_F = (\operatorname{tr}(M^T M))^{1/2}$. For $\kappa\in(0,1/2)$ and $\varepsilon\in(0,1/4)$, a measurable set $E\subset\mathbb T^2$ is **$\kappa$-mixed at scale $\varepsilon$** if every closed (or open) torus disk $K$ of radius $\varepsilon$ satisfies $\kappa|K|\le |K\cap E|\le (1-\kappa)|K|$. Write $L := \log(1/\varepsilon)$, $M_\kappa(\varepsilon) := \inf\{\operatorname{cost}(b) : b\text{ smooth, }\operatorname{div}_x b = 0,\ X_1(A_1)\text{ is }\kappa\text{-mixed at scale }\varepsilon\}$, and $M(\varepsilon) := M_{1/4}(\varepsilon)$. Set $d_\varepsilon(z,w) := \max(d(z,w),\varepsilon)$.

---

### 1.2 Exact Cost Equivalence Between Finite Sums of Shears and General Smooth Flows [PROVED]

One of the partial-goal classes mentioned in `brief.md` is *"flows whose velocity is at each time a sum of shears in arbitrarily many directions"* (measured by $\operatorname{cost}(b)$). We first record that via 2D Fejér convolution, this class has the **exact same cost infimum** (up to an arbitrarily small shift in $\kappa$, or identically in tolerant form) as the class of **all** smooth divergence-free flows.

Let $\mathcal F_{\mathrm{shear}}$ denote the set of smooth divergence-free velocity fields on $[0,1]\times\mathbb T^2$ of the form
$$
b(t,z) \ =\ \bar v(t) + \sum_{m=1}^K e_m\, G_m(t, k_m\cdot z),
$$
where $K\ge 1$, $\bar v\in C^\infty([0,1];\mathbb R^2)$, each $k_m \in \mathbb Z^2\setminus\{0\}$ is a primitive integer vector, $e_m := (-k_{m,2}, k_{m,1})/|k_m|$, and $G_m \in C^\infty([0,1]\times\mathbb T;\mathbb R)$. Write $M_\kappa^{\mathrm{shear}}(\varepsilon)$ for the infimum of $\operatorname{cost}(b)$ over $b\in\mathcal F_{\mathrm{shear}}$ such that $X_1(A_1)$ is $\kappa$-mixed at scale $\varepsilon$.

**Proposition 1.1 (Shear-sum density without cost increase).** *For every smooth divergence-free velocity field $b$ on $[0,1]\times\mathbb T^2$ with flow $X_t$ and every $\eta > 0$, there exists $b_N \in \mathcal F_{\mathrm{shear}}$ with flow $X_t^{(N)}$ such that*
$$
\operatorname{cost}(b_N) \ \le\ \operatorname{cost}(b) \qquad \text{and} \qquad \big|X_1^{(N)}(A_1) \triangle X_1(A_1)\big| \ <\ \eta.
$$
*Consequently, for every $0 < \kappa' < \kappa < 1/2$ and every $\varepsilon \in (0, 1/4)$,*
$$
M_{\kappa'}^{\mathrm{shear}}(\varepsilon) \ \le\ M_\kappa(\varepsilon) \ \le\ M_\kappa^{\mathrm{shear}}(\varepsilon).
$$

*Proof.* For each integer $N \ge 1$, let $K_N(s) := \sum_{n=-N}^N (1 - \frac{|n|}{N+1}) e^{2\pi i n s} = \frac{1}{N+1}\big(\frac{\sin(\pi(N+1)s)}{\sin(\pi s)}\big)^2$ ($s\in\mathbb T\setminus\{0\}$, $K_N(0)=N+1$) be the 1D Fejér kernel, which satisfies $K_N \in C^\infty(\mathbb T)$, $K_N \ge 0$, and $\int_{\mathbb T} K_N(s)\,ds = 1$. Set $F_N(x_1,x_2) := K_N(x_1) K_N(x_2)$ on $\mathbb T^2$ and define $b_N(t,z) := \int_{\mathbb T^2} b(t, z-w) F_N(w)\,dw$.
1. Clearly $b_N \in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ and $\operatorname{div}_x b_N = (\operatorname{div}_x b)*_x F_N \equiv 0$. Since $D_x b_N(t,z) = \int_{\mathbb T^2} D_x b(t,z-w) F_N(w)\,dw$, $F_N \ge 0$, and $\int_{\mathbb T^2} F_N = 1$, the triangle inequality for $|\cdot|_F$ and Tonelli's theorem give $\|D_x b_N(t,\cdot)\|_{L^1(\mathbb T^2)} \le \|D_x b(t,\cdot)\|_{L^1(\mathbb T^2)}$ for every $t\in[0,1]$, so $\operatorname{cost}(b_N) \le \operatorname{cost}(b)$.
2. Let $\mathcal P_N$ be the finite set of primitive vectors $k = (k_1,k_2)\in([-N,N]^2\cap\mathbb Z^2)\setminus\{0\}$ with either $k_1 > 0$, or $k_1 = 0$ and $k_2 = 1$. Every $\xi \in ([-N,N]^2\cap\mathbb Z^2)\setminus\{0\}$ admits a unique representation $\xi = m k$ with $k\in\mathcal P_N$ and $m\in\mathbb Z\setminus\{0\}$ ($|m|\le N$). Because $\widehat{F_N}(\xi) = 0$ outside $[-N,N]^2$ and $\xi\cdot\widehat{b_N}(t,\xi) = 0$ for all $\xi$, we have $\widehat{b_N}(t, mk) = c_{N,k,m}(t)\,e_k$ with $c_{N,k,m}(t) := e_k\cdot\widehat{b_N}(t,mk)$. Since $b_N$ is real-valued, $c_{N,k,-m}(t) = \overline{c_{N,k,m}(t)}$, so $G_{N,k}(t,s) := \sum_{1\le |m|\le N} c_{N,k,m}(t) e^{2\pi i m s}$ is real-valued and smooth on $[0,1]\times\mathbb T$, and $b_N(t,z) = \bar v(t) + \sum_{k\in\mathcal P_N} e_k G_{N,k}(t, k\cdot z) \in \mathcal F_{\mathrm{shear}}$, where $\bar v(t) = \int_{\mathbb T^2} b(t,z)\,dz$.
3. By uniform continuity of $b$ on $[0,1]\times\mathbb T^2$, $\epsilon_N := \|b_N - b\|_{L^\infty([0,1]\times\mathbb T^2)} \to 0$ as $N\to\infty$. Let $\Psi_t, \Psi_t^{(N)} : \mathbb R^2\to\mathbb R^2$ be the lifted flows of the reversed fields $-b(1-t,\cdot)$ and $-b_N(1-t,\cdot)$ starting from $\mathrm{id}_{\mathbb R^2}$, so $\Psi_1(z)\bmod\mathbb Z^2 = X_1^{-1}(z)$ and $\Psi_1^{(N)}(z)\bmod\mathbb Z^2 = (X_1^{(N)})^{-1}(z)$. Putting $M_\infty := \sup_{t,z}\|D_x b(t,z)\|_{\mathrm{op}}$, we have
   $$
   \frac{d}{dt}\big|\Psi_t^{(N)}(z) - \Psi_t(z)\big| \ \le\ \big|b(1-t,\Psi_t^{(N)}(z)) - b(1-t,\Psi_t(z))\big| + \epsilon_N \ \le\ M_\infty\big|\Psi_t^{(N)}(z)-\Psi_t(z)\big| + \epsilon_N,
   $$
   so Gronwall's inequality gives $\eta_N := \sup_{z\in\mathbb R^2}|\Psi_1^{(N)}(z) - \Psi_1(z)| \le e^{M_\infty}\epsilon_N \to 0$. For $N$ large enough that $\eta_N < \min(\eta/4, 1/4)$, any $z \in X_1^{(N)}(A_1)\triangle X_1(A_1)$ has $\mathbf 1_{A_1+\mathbb Z^2}(\Psi_1^{(N)}(z)) \ne \mathbf 1_{A_1+\mathbb Z^2}(\Psi_1(z))$, so the segment $[\Psi_1(z), \Psi_1^{(N)}(z)]$ crosses $\mathbb R\times\frac12\mathbb Z$, forcing $X_1^{-1}(z) \in S_{\eta_N} := \{(x,y)\in\mathbb T^2 : \min(y, |y-1/2|, 1-y) < \eta_N\}$. Since $X_1$ preserves area, $|X_1^{(N)}(A_1)\triangle X_1(A_1)| \le |S_{\eta_N}| = 4\eta_N < \eta$.
4. Finally, if $X_1(A_1)$ is $\kappa$-mixed at scale $\varepsilon\in(0,1/4)$ (where every torus disk $K$ of radius $\varepsilon$ has $|K|=\pi\varepsilon^2$), choosing $\eta := (\kappa - \kappa')\pi\varepsilon^2$ makes $|K\cap X_1^{(N)}(A_1)|/|K| \in [\kappa', 1-\kappa']$ for every radius-$\varepsilon$ disk $K$, proving $M_{\kappa'}^{\mathrm{shear}}(\varepsilon) \le M_\kappa(\varepsilon)$. The upper inequality $M_\kappa(\varepsilon) \le M_\kappa^{\mathrm{shear}}(\varepsilon)$ is immediate since $\mathcal F_{\mathrm{shear}}\subset C^\infty$. $\square$

---

### 1.3 Scale-Window Mollified Bianchini Estimate via Elementary Fourier–Calderón–Zygmund Cancellation [PROVED]

For $0 < \varepsilon < R \le 1/4$ and $g \in L^1(\mathbb T^2)$, define the scale-window Bianchini seminorm (cf. `refs/hadzic-seeger-smart-street.pdf` §1.3)
$$
\|g\|_{\mathcal B(\varepsilon, R)} \ :=\ \int_\varepsilon^R \int_{\mathbb T^2} \left|g(x) - \fint_{B_r(x)} g(y)\,dy\right| dx\,\frac{dr}{r}.
$$
Fix once and for all a nonnegative radial bump $\phi \in C_c^\infty(B_1(0))$ on $\mathbb R^2$ obtained by convolving $\frac{4}{\pi}\mathbf 1_{B_{1/2}(0)}$ with a nonnegative radial $C_c^\infty(B_{1/2}(0))$ mollifier of integral $1$; then $\phi \ge 0$, $\int_{\mathbb R^2}\phi = 1$, $\|\phi\|_{L^\infty(\mathbb R^2)} \le \frac{4}{\pi}$, and $\|\nabla\phi\|_{L^1(\mathbb R^2)} \le \frac{4}{\pi}\mathcal H^1(\partial B_{1/2}(0)) = 4$. Set $\phi_R(y) := R^{-2}\phi(y/R)$ and $(v *_x \phi_R)(x) := \int_{\mathbb R^2} v(x-y)\phi_R(y)\,dy$ for $\mathbb Z^2$-periodic $v$.

**Theorem 1.2 (Uniform $L^1$-cost control of scale-window Bianchini increments for $R$-mollified flows).** *Let $0 < \varepsilon < R \le 1/4$, let $b \in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$, and let $Y_t$ be the flow of $b_{\le R}(t,\cdot) := b(t,\cdot) *_x \phi_R$. Then for every measurable set $A \subset \mathbb T^2$,*
$$
\Big|\|\mathbf 1_{Y_1(A)}\|_{\mathcal B(\varepsilon, R)} - \|\mathbf 1_A\|_{\mathcal B(\varepsilon, R)}\Big| \ \le\ 26\,\operatorname{cost}(b),
$$
*with the constant $26$ completely independent of $\varepsilon$, $R$, and $A$.*

*Proof.*
**Step 1 (Self-contained Eulerian derivative identity on $[\varepsilon, R]$).** Put $f_A := \mathbf 1_A - \mathbf 1_{A^c} \in \{-1,+1\}$, so $\|\mathbf 1_A\|_{\mathcal B(\varepsilon, R)} = \frac12\|f_A\|_{\mathcal B(\varepsilon, R)}$. Since $f_A(x) \in \{-1,+1\}$ and $m_r(x) := \fint_{B_r(x)} f_A \in [-1,1]$, we have $|f_A(x) - m_r(x)| = f_A(x)(f_A(x) - m_r(x)) = 1 - f_A(x) m_r(x)$ for a.e. $x\in\mathbb T^2$. Integrating $\frac{dr}{r}$ over $(\varepsilon, R)$ ($R \le 1/4$, so $B_r(x)$ embeds isometrically on $\mathbb T^2$) gives
$$
\|f_A\|_{\mathcal B(\varepsilon, R)} \ =\ \log\frac{R}{\varepsilon} - \mathcal Q_{\varepsilon, R}(f_A), \qquad
\mathcal Q_{\varepsilon, R}(f) \ :=\ \int_{\mathbb T^2}\int_{|h| < 1/3} H_{\varepsilon, R}(|h|)\,f(x) f(x+h)\,dh\,dx,
$$
where $H_{\varepsilon, R}(u) := \int_{\max(u,\varepsilon)}^R \frac{dr}{\pi r^3} = \frac{1}{2\pi}(\max(u,\varepsilon)^{-2} - R^{-2})_+$ ($u\ge 0$). Note that $H_{\varepsilon, R}$ is continuous on $[0,\infty)$, supported in $[0,R]$, constant on $[0,\varepsilon]$, and smooth on $(\varepsilon, R)$ with $H'_{\varepsilon, R}(u) = -\frac{1}{\pi u^3}$.
For any smooth $f^{(0)} \in C^\infty(\mathbb T^2)$, let $f_t := f^{(0)}\circ Y_t^{-1} \in C^\infty([0,1]\times\mathbb T^2)$, solving $\partial_t f_t + b_{\le R}\cdot\nabla_x f_t = 0$ with $\operatorname{div}_x b_{\le R} = 0$. Differentiating $\mathcal Q_{\varepsilon, R}(f_t)$ in $t$ gives
$$
\frac{d}{dt}\mathcal Q_{\varepsilon, R}(f_t)
= -\int_{\mathbb T^2}\int_{|h|<1/3} H_{\varepsilon, R}(|h|)\Big[b_{\le R}(t,x)\cdot\nabla_x\big(f_t(x)f_t(x+h)\big) + f_t(x)\big(b_{\le R}(t,x+h)-b_{\le R}(t,x)\big)\cdot\nabla_h f_t(x+h)\Big]dh\,dx.
$$
The first term integrates to $0$ in $x\in\mathbb T^2$ because $\operatorname{div}_x b_{\le R} = 0$. In the second term, integrating by parts in $h$ separately on $\{|h|<\varepsilon\}$ and $\{\varepsilon < |h| < R\}$ (the boundary integrals at $|h|=\varepsilon$ cancel by continuity of $H_{\varepsilon, R}$, the boundary integral at $|h|=R$ vanishes since $H_{\varepsilon, R}(R)=0$, and $\operatorname{div}_h b_{\le R}(t,x+h) = 0$) yields
$$
\mathcal Q_{\varepsilon, R}(f^{(0)}) - \mathcal Q_{\varepsilon, R}(f^{(0)}\circ Y_1^{-1})
\ =\ \frac{1}{\pi}\int_0^1 \mathfrak S_{\varepsilon, R}\big[f_t, b_{\le R}(t,\cdot)\big]\,dt,
$$
where $\mathfrak S_{\varepsilon, R}[f, v] := \int_{\mathbb T^2}\int_{\varepsilon < |h| < R} \frac{\langle h,\, v(x+h)-v(x)\rangle}{|h|^4} f(x) f(x+h)\,dh\,dx$. Approximating $f_A$ in $L^2(\mathbb T^2)$ by $f^{(0)}_m \in C^\infty(\mathbb T^2)$ (since $Y_1$ preserves $L^2$ norm and both kernels $H_{\varepsilon, R}(|h|)$ and $|h|^{-3}\mathbf 1_{\varepsilon < |h| < R}$ lie in $L^1(\mathbb R^2)$ for fixed $\varepsilon > 0$) gives
$$
\|\mathbf 1_{Y_1(A)}\|_{\mathcal B(\varepsilon, R)} - \|\mathbf 1_A\|_{\mathcal B(\varepsilon, R)} \ =\ \frac{1}{2\pi}\int_0^1 \mathfrak S_{\varepsilon, R}\big[f_{Y_t(A)}, b_{\le R}(t,\cdot)\big]\,dt.
\tag{1.1}
$$

**Step 2 (Bounding $\mathfrak S_{\varepsilon, R}[f, b *_x \phi_R]$ uniformly in $\varepsilon$ and $R$).** Fix $t\in[0,1]$, write $v := b(t,\cdot) *_x \phi_R$ and $f := f_{Y_t(A)}$ ($|f|\equiv 1$). By Taylor's theorem on $\mathbb R^2$, $v(x+h) - v(x) = D_x v(x) h + \int_0^1 (1-s) D^2_x v(x+sh)[h,h]\,ds$, splitting $\mathfrak S_{\varepsilon, R}[f, v] = \mathrm{I} + \mathrm{II}$.
- *Remainder $\mathrm{II}$:* Since $|D^2_x v(z)[h,h]| \le |h|^2 (\sum_{i,j,m=1}^2 |\partial_j\partial_m v_i(z)|^2)^{1/2}$, Minkowski's integral inequality on $\partial_j\partial_m v_i = (\partial_m b_i) * \partial_j\phi_R$ and $|\partial_1\phi_R|+|\partial_2\phi_R| \le \sqrt{2}|\nabla\phi_R|$ give
  $$
  \int_{\mathbb T^2}\left(\sum_{i,j,m=1}^2 |\partial_j\partial_m v_i(z)|^2\right)^{1/2}dz \ \le\ \sqrt{2}\,\|\nabla\phi_R\|_{L^1(\mathbb R^2)}\|D_x b(t)\|_{L^1(\mathbb T^2)} \ \le\ \frac{4\sqrt{2}}{R}\,\|D_x b(t)\|_{L^1(\mathbb T^2)}.
  $$
  Using $|f|\le 1$, translation invariance on $\mathbb T^2$, $\int_0^1(1-s)\,ds = \frac12$, and $\int_{|h|<R} \frac{dh}{|h|} = 2\pi R$, we obtain
  $$
  |\mathrm{II}| \ \le\ \frac12 \cdot 2\pi R \cdot \frac{4\sqrt{2}}{R}\|D_x b(t)\|_{L^1(\mathbb T^2)} \ =\ 4\sqrt{2}\,\pi\,\|D_x b(t)\|_{L^1(\mathbb T^2)}.
  $$
- *Linear term $\mathrm{I}$:* Since $\operatorname{div}_x v = 0$ ($\partial_2 v_2 = -\partial_1 v_1$), we have $\langle h, D_x v(x) h\rangle = (\partial_1 v_1)(x)(h_1^2 - h_2^2) + (\partial_2 v_1 + \partial_1 v_2)(x) h_1 h_2$. Define on $\mathbb R^2$ the even kernels
  $$
  K^{(1)}(h) := \frac{h_1^2 - h_2^2}{|h|^4}\mathbf 1_{\varepsilon < |h| < R}, \qquad
  K^{(2)}(h) := \frac{h_1 h_2}{|h|^4}\mathbf 1_{\varepsilon < |h| < R}.
  $$
  We prove the explicit Fourier multiplier bounds $\|\widehat{K^{(1)}}\|_{L^\infty(\mathbb R^2)} \le 2\pi$ and $\|\widehat{K^{(2)}}\|_{L^\infty(\mathbb R^2)} \le \pi$. At $\xi = 0$, $\widehat{K^{(\alpha)}}(0) = 0$ by angular cancellation. For $\xi = |\xi|(\cos\psi, \sin\psi) \ne 0$, writing $h = \rho(\cos(\psi+\varphi), \sin(\psi+\varphi))$ and dropping the odd $\sin(2\varphi)$ part gives
  $$
  \widehat{K^{(1)}}(\xi) = \cos(2\psi)\int_{2\pi\varepsilon|\xi|}^{2\pi R|\xi|} I_2(u)\,\frac{du}{u}, \qquad
  \widehat{K^{(2)}}(\xi) = \frac12\sin(2\psi)\int_{2\pi\varepsilon|\xi|}^{2\pi R|\xi|} I_2(u)\,\frac{du}{u},
  $$
  where $I_2(u) := \int_{-\pi}^\pi \cos(2\varphi) e^{-i u\cos\varphi}\,d\varphi$. Define for $u > 0$:
  $$
  F(u) \ :=\ \frac{i}{u}\int_{-\pi}^\pi \cos\varphi\,\big(e^{-i u\cos\varphi} - 1\big)\,d\varphi.
  $$
  Since $|e^{-i u\cos\varphi} - 1| \le u|\cos\varphi|$, we have $|F(u)| \le \int_{-\pi}^\pi \cos^2\varphi\,d\varphi = \pi$ for all $u > 0$. Differentiating $F(u)$ under the integral sign (noting $\int_{-\pi}^\pi \cos\varphi\,d\varphi = 0$) and integrating the $\frac{1}{u^2}$ term by parts in $\varphi$ via $\cos\varphi\,d\varphi = d(\sin\varphi)$ gives
  $$
  F'(u) = -\frac{i}{u^2}\int_{-\pi}^\pi \cos\varphi\,e^{-i u\cos\varphi}\,d\varphi + \frac{1}{u}\int_{-\pi}^\pi \cos^2\varphi\,e^{-i u\cos\varphi}\,d\varphi
  = \frac{1}{u}\int_{-\pi}^\pi (\cos^2\varphi - \sin^2\varphi)\,e^{-i u\cos\varphi}\,d\varphi = \frac{I_2(u)}{u}.
  $$
  Thus $|\int_a^b I_2(u)\frac{du}{u}| = |F(b) - F(a)| \le 2\pi$ for all $0 < a < b < \infty$, proving $\|\widehat{K^{(1)}}\|_{L^\infty} \le 2\pi$ and $\|\widehat{K^{(2)}}\|_{L^\infty} \le \pi$.
  Now set $G^{(\alpha)}(x) := f(x)(K^{(\alpha)} * f)(x)$ ($\mathbb Z^2$-periodic). For every $z\in\mathbb T^2$, since $\operatorname{supp}(\phi_R)\subset B_R(0)$ ($|\phi_R|\le \frac{4}{\pi R^2}$) and $\operatorname{supp}(K^{(\alpha)})\subset B_R(0)$, on $x\in B_R(z)$ we have $(K^{(\alpha)} * f)(x) = (K^{(\alpha)} * \tilde f)(x)$ where $\tilde f := f\mathbf 1_{B_{2R}(z)} \in L^2(\mathbb R^2)$ satisfies $\|\tilde f\|_{L^2(\mathbb R^2)}^2 \le |B_{2R}(z)| = 4\pi R^2$. By Cauchy–Schwarz and Plancherel on $\mathbb R^2$,
  $$
  \big|(G^{(\alpha)} * \phi_R)(z)\big| \ \le\ \frac{4}{\pi R^2}\,\|\tilde f\|_{L^2(\mathbb R^2)}\,\|K^{(\alpha)} * \tilde f\|_{L^2(\mathbb R^2)} \ \le\ 16\,\|\widehat{K^{(\alpha)}}\|_{L^\infty(\mathbb R^2)},
  $$
  so $\|G^{(1)} * \phi_R\|_{L^\infty(\mathbb T^2)} \le 32\pi$ and $\|G^{(2)} * \phi_R\|_{L^\infty(\mathbb T^2)} \le 16\pi$. Since $\phi_R$ is radial, moving $*_x\phi_R$ from $\partial_1 v_1 = \partial_1 b_1 *_x \phi_R$ and $\partial_2 v_1 + \partial_1 v_2 = (\partial_2 b_1 + \partial_1 b_2)*_x\phi_R$ onto $G^{(\alpha)}$ (and using $|\partial_1 b_1| = \frac{1}{\sqrt{2}}((\partial_1 b_1)^2 + (\partial_2 b_2)^2)^{1/2} \le \frac{1}{\sqrt{2}}|D_x b|_F$ and $|\partial_2 b_1 + \partial_1 b_2| \le \sqrt{2}|D_x b|_F$) yields
  $$
  |\mathrm{I}| \ \le\ \left(\frac{32\pi}{\sqrt{2}} + 16\sqrt{2}\,\pi\right)\|D_x b(t)\|_{L^1(\mathbb T^2)} \ =\ 32\sqrt{2}\,\pi\,\|D_x b(t)\|_{L^1(\mathbb T^2)}.
  $$

Combining $\mathrm{I}$ and $\mathrm{II}$ in (1.1), $\frac{36\sqrt{2}\,\pi}{2\pi} = 18\sqrt{2} < 26$, completing the proof. $\square$

---

### 1.4 The $L^1$ Unit-Cost Truncated Pair-Stretching Constant $\Lambda^*(\varepsilon)$ [PROVED]

Analogously to the $L^{1+\theta}$ reduction of `refs/discrete-model-notes.md` Proposition 3.4, we formulate the exact unit-cost pair-stretching reduction directly in $L^1$ using $d_\varepsilon(z,w) = \max(d(z,w),\varepsilon)$.

**Proposition 1.3 ($L^1$ unit-cost pair-stretching reduction and $\Omega(\log L)$ lower bound).** *For $\varepsilon \in (0, 1/64)$, define*
$$
\Lambda^*(\varepsilon) \ :=\ \sup\left\{\iint_{\mathbb T^2\times\mathbb T^2} \log\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u,v)}\,d\pi(u,v)\right\},
$$
*where the supremum ranges over all smooth divergence-free velocity fields $b$ on $[0,1]\times\mathbb T^2$ with $\operatorname{cost}(b) \le 1$ and all positive Borel measures $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le \mathrm{Leb}$. Then:*
1. *(Exact reduction)* *For every $\varepsilon \in (0, 1/64)$ ($L = \log(1/\varepsilon)$),*
   $$
   M(\varepsilon) \ \ge\ \frac{\frac{1}{32}\log\frac{1}{64\varepsilon}}{\Lambda^*(\varepsilon)} - 1.
   $$
   *In particular, proving $\Lambda^*(\varepsilon) \le C\log L$ implies $M(\varepsilon) \ge c\frac{L}{\log L}$ for all smooth divergence-free flows; proving $\Lambda^*(\varepsilon) \le C L^{1-\alpha}$ implies $M(\varepsilon) \ge c L^\alpha$; and proving $\Lambda^*(\varepsilon) \le C\frac{L}{\log L}$ implies $M(\varepsilon) \ge c\log L$.*
2. *(Two-sided bounds)* *There is an absolute constant $c_0 > 0$ such that for all sufficiently small $\varepsilon > 0$,*
   $$
   c_0\log L \ \le\ \Lambda^*(\varepsilon) \ \le\ L.
   $$

*Proof.*
1. Let $b$ be any smooth divergence-free velocity field on $[0,1]\times\mathbb T^2$ such that $X_1(A_1)$ is $\frac14$-mixed at scale $\varepsilon \in (0, 1/64)$. Put $M := \max(1, \lceil\operatorname{cost}(b)\rceil) \le \operatorname{cost}(b) + 1$, let $\Psi_t := X_{1-t}\circ X_1^{-1}$ be the flow of the reversed field $\tilde b(t,z) := -b(1-t,z)$ ($\operatorname{cost}(\tilde b) = \operatorname{cost}(b)$), and partition $[0,1]$ into $0 = t_0 < t_1 < \dots < t_M = 1$ with $\int_{t_{m-1}}^{t_m} \|D_x\tilde b(t)\|_{L^1}\,dt \le 1$ for each $m=1,\dots,M$. Let $\pi$ be the scale-$\varepsilon$ matching of Step 1 of `refs/discrete-model-notes.md` Theorem 2.1 with $\kappa = 1/4$ and $\delta = 0$: $\pi(\mathbb T^2\times\mathbb T^2) > \frac{1}{32}$, both marginals of $\pi$ are $\le\mathrm{Leb}$, and on $\operatorname{supp}(\pi)$ we have $d_\varepsilon(u,v) = \varepsilon$ and $d_\varepsilon(\Psi_1 u, \Psi_1 v) \ge \frac{1}{64}$. Telescoping $\log\frac{d_\varepsilon(\Psi_1 u, \Psi_1 v)}{d_\varepsilon(u,v)} = \sum_{m=1}^M \log\frac{d_\varepsilon(\Psi_{t_m} u, \Psi_{t_m} v)}{d_\varepsilon(\Psi_{t_{m-1}} u, \Psi_{t_{m-1}} v)}$ and applying the definition of $\Lambda^*(\varepsilon)$ to each time-reparametrized chunk $\Psi_{t_m}\circ\Psi_{t_{m-1}}^{-1}$ with the area-preserving pushforward $(\Psi_{t_{m-1}}\times\Psi_{t_{m-1}})_\#\pi$ gives $\frac{1}{32}\log\frac{1}{64\varepsilon} \le M\Lambda^*(\varepsilon) \le (\operatorname{cost}(b)+1)\Lambda^*(\varepsilon)$.
2. For the upper bound, $d_\varepsilon(X_1 u, X_1 v) \le \frac{1}{\sqrt{2}} < 1$ and $d_\varepsilon(u,v)\ge\varepsilon$, while $\pi(\mathbb T^2\times\mathbb T^2) \le \pi_1(\mathbb T^2) \le 1$, so $\iint \log\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u,v)}\,d\pi \le \log(1/\varepsilon) = L$. For the lower bound, Corollary 2 of `refs/sweeping-parallel-bands.tex` gives $M(\varepsilon) \le C_1 L/\log L$ for all small $\varepsilon$; combining this with part (1) (for $\varepsilon < 64^{-2}$, where $\log\frac{1}{64\varepsilon} > \frac12 L$) yields $\Lambda^*(\varepsilon) \ge \frac{L/64}{C_1 L/\log L + 1} \ge c_0\log L$. $\square$

---

## 2. Sharp Lower Bounds for Smooth Circular & Elliptic Vortices and Arbitrary-Direction Shears (2026-11-26 14:12 EST)

In `refs/neon-notes.md` Theorem 3.1, localized moves on convex domains $\Omega_i$ were charged $8 D_i^2 + |\Omega_i|\log^+\operatorname{Lip}_d(f_i^{-1}|_{\Omega_i})$. That charge fails in two important ways on **smooth vortices**:
1. For a smooth circular vortex $b(t,z) = \Omega(t,|z-c|)J(z-c)$ with a steep or power-law core (e.g. $\Omega(r) = (r^2+\delta^2)^{-\alpha} - (R^2+\delta^2)^{-\alpha}$ with $0 < \alpha < 1$ as $\delta\downarrow 0$), $\operatorname{cost}(b)$ stays uniformly bounded while $\log^+\operatorname{Lip}_d(\Phi^{-1}|_{B_R(c)}) \to \infty$. Similarly, in Lemma 4 of `refs/sweeping-parallel-bands.tex`, as the exceptional area $\gamma\downarrow 0$, the collar shear strain blows up while $\operatorname{cost}(b) \le C D^2$.
2. For small-amplitude vortices with $\operatorname{cost}(b) \ll R^2$ (or parallel families of tiny vortices), charging $8 D_i^2$ per vortex diverges even when $\sum \operatorname{cost}(b_i) = O(1)$.

We prove two clean, self-contained pair-stretching theorems that resolve **both** issues simultaneously, yielding:
- **Theorem 2.4:** The sharp $\Omega(L/\log L)$ lower bound for arbitrary compositions of smooth circular vortices, smooth elliptic vortices (including the obstruction vortices of `refs/elliptic-vortex-approximation.pdf`), convex bi-Lipschitz turns, and $m$-phase rational shears — with **zero** $\operatorname{Lip}_d$ dependence on the vortices.
- **Theorem 2.5:** A universal cost-only lower bound $A \ge \frac{c_\kappa L}{1 + \log(1 + N/L)}$ for **any $N$-step interleaved composition** of parallel smooth circular vortices (at arbitrary radii and centers) and smooth periodic shears (in arbitrary rational directions, switched in any order), charged **solely** by their true $L^1$ gradient cost $\sum_{k=1}^N \operatorname{cost}(b_k)$ (with no $+ R_i^2$ penalty and no $|k|$ dependence). In particular, up to $N \le L^K$ arbitrary direction switches and parallel vortex steps still satisfy the sharp bound $A \ge c_{\kappa,K} L/\log L$, and up to $N \le \exp(L^{1-\alpha})$ switches satisfy $A \ge c_\kappa L^\alpha$.

---

### 2.1 Dual Pair-Stretching Bounds for Parallel Smooth Circular Vortices, Elliptic Vortices, and Rational Shears [PROVED]

Throughout §2, $J := \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ denotes counterclockwise $90^\circ$ rotation on $\mathbb R^2$. For $c\in\mathbb T^2$ and $0 < R \le 1/4$, the open disk $B_R(c)\subset\mathbb T^2$ has Euclidean diameter $2R \le 1/2$, so its lift $\widehat B_R(\hat c)\subset\mathbb R^2$ embeds **isometrically** into $(\mathbb T^2, d)$: for all $\hat x, \hat y \in \widehat B_R(\hat c)$, $|\hat x - \hat y| \le 2R \le 1/2$, hence $d(x,y) = |\hat x - \hat y|$. A **smooth circular vortex** supported in $B_R(c)$ is a smooth velocity field on $[0,1]\times\mathbb T^2$ of the form
$$
b(t, z) \ =\ \Omega\big(t, |\hat z - \hat c|\big)\,J(\hat z - \hat c) \quad \text{for } z\in B_R(c), \qquad b(t,z) = 0 \quad \text{for } z\notin B_R(c),
$$
where $(t,x) \mapsto \Omega(t, |x|) J x$ is smooth and compactly supported in $[0,1]\times B_R(0)\subset[0,1]\times\mathbb R^2$.

**Lemma 2.1 (1D greedy interval covering for arbitrary Borel measures).** *Let $\mu, \nu$ be finite nonnegative Borel measures on an open interval $(0, R)\subset\mathbb R$. For $r\in(0,R)$, define*
$$
M_+\nu(r) \ :=\ \sup\left\{\frac{\nu([r, r+\delta])}{\mu([r, r+\delta])} : 0 < \delta < R - r,\ \mu([r, r+\delta]) > 0\right\}
$$
*(with $\sup\emptyset := 0$). Then $M_+\nu$ is Borel measurable (by continuity from the right of $\delta\mapsto\nu([r,r+\delta]),\mu([r,r+\delta])$, the supremum equals the supremum over rational $\delta\in\mathbb Q_+$), and for every $\lambda > 0$,*
$$
\mu\big(\{r\in(0,R) : M_+\nu(r) > \lambda\}\big) \ \le\ \frac{2}{\lambda}\,\nu\big((0,R)\big).
$$

*Proof.* Let $K \subset \{r\in(0,R) : M_+\nu(r) > \lambda\}$ be compact. For each $r\in K$, pick $\delta_r \in (0, R-r)$ with $\nu([r, r+\delta_r]) > \lambda\mu([r, r+\delta_r])$. Since $\bigcap_{n\ge 1}[r - \frac{1}{n}, r + \delta_r] = [r, r+\delta_r]$ and $\mu$ is finite, $\lim_{\eta\downarrow 0}\mu([r-\eta, r+\delta_r]) = \mu([r, r+\delta_r])$, so we may choose $\eta_r \in (0, \min(r, R - r - \delta_r))$ small enough that $U_r := (r - \eta_r, r + \delta_r)$ satisfies $\nu(\overline{U_r}) \ge \nu([r,r+\delta_r]) > \lambda\mu(\overline{U_r})$. Extract a finite subcover $U_{r_1},\dots,U_{r_m}$ of $K$ and set $I_j := \overline{U_{r_j}} = [a_j, b_j] \subset (0,R)$, so $\nu(I_j) > \lambda\mu(I_j)$ and $K \subset \bigcup_{j=1}^m I_j$.
Discard from $\{I_1,\dots,I_m\}$ any interval strictly contained in another (and keep one copy of any duplicates). Re-index the remaining intervals as $I'_1,\dots,I'_s$ with strictly increasing left endpoints $a'_1 < \dots < a'_s$; by no-containment, the right endpoints also satisfy $b'_1 < \dots < b'_s$. Select a subcollection $I'_{i_1}, I'_{i_2}, \dots, I'_{i_q}$ inductively: put $i_1 := 1$; given $i_p$, if $i_p = s$ then stop, else if $\{j > i_p : a'_j \le b'_{i_p}\}$ is nonempty let $i_{p+1}$ be its maximum, and otherwise let $i_{p+1} := i_p + 1$. By construction, every $I'_j$ is contained in $I'_{i_p}\cup I'_{i_{p+1}}$ for some $p$, so $K \subset \bigcup_{p=1}^q I'_{i_p}$; moreover, for every $p \le q - 2$, $a'_{i_{p+2}} > b'_{i_p}$, so $\{I'_{i_{2p-1}}\}$ are pairwise disjoint and $\{I'_{i_{2p}}\}$ are pairwise disjoint. Hence $\sum_{p=1}^q \mathbf 1_{I'_{i_p}} \le 2$ everywhere on $(0,R)$, giving
$$
\mu(K) \ \le\ \sum_{p=1}^q \mu(I'_{i_p}) \ <\ \frac{1}{\lambda}\sum_{p=1}^q \nu(I'_{i_p}) \ \le\ \frac{2}{\lambda}\,\nu\big((0,R)\big).
$$
Inner regularity of the finite Borel measure $\mu$ on $(0,R)$ completes the proof. $\square$

**Lemma 2.2 (Dual pair-stretching bounds for parallel smooth circular vortices).** *Let $b(t,z) = \sum_{q=1}^M b_q(t,z)$, where $b_q$ ($q=1,\dots,M$) are smooth circular vortices supported in **pairwise disjoint** open disks $B_{R_q}(c_q)\subset\mathbb T^2$ with $0 < R_q \le 1/4$. Let $\Phi$ be the time-one map of $b$, $\Psi := \Phi^{-1}$, $c_q^* := \operatorname{cost}(b_q)$, and $c_0 := \operatorname{cost}(b) = \sum_{q=1}^M c_q^* > 0$. Then for every $\varepsilon \ge 0$ and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le\mathrm{Leb}$ (interpreting $\frac{d(\Psi u,\Psi v)}{d(u,v)} := 1$ on $\{u=v\}$),*
$$
\iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(\Psi u, \Psi v)}{d_\varepsilon(u,v)}\,d\pi(u,v)
\ \le\ \min\left\{\,\sum_{q=1}^M \big(7 R_q^2 + 19\,c_q^*\big),\quad 45\,c_0\left(1 + \log^+\frac{1}{c_0}\right)\,\right\},
$$
*where $d_0 := d$ when $\varepsilon = 0$. Note that neither bound depends on $M$, $\varepsilon$, or $\operatorname{Lip}_d(\Psi)$.*

*Proof.* Since $\log^+\frac{\max(b,\varepsilon)}{\max(a,\varepsilon)} \le \log^+\frac{b}{a}$ for all $a,b>0$ and $\varepsilon\ge 0$, it suffices to treat $\varepsilon = 0$.
1. *Cost lower bound per vortex:* Fix $q\in\{1,\dots,M\}$. On $B_{R_q}(c_q)\setminus\{c_q\}$, in polar orthonormal coordinates $e_r = (\hat z-\hat c_q)/r$, $e_\theta = J e_r$ ($r = |\hat z-\hat c_q|\in(0,R_q)$), we have $b_q = r\Omega_q(t,r)e_\theta$ and $D_x b_q = (\Omega_q + r\partial_r\Omega_q)e_\theta\otimes e_r - \Omega_q e_r\otimes e_\theta$. Using $(x+y)^2 + x^2 = 2(x+y/2)^2 + y^2/2 \ge y^2/2$, we have $|D_x b_q(t,z)|_F \ge \frac{1}{\sqrt{2}} r|\partial_r\Omega_q(t,r)|$. Put $\Theta_q(r) := \int_0^1 \Omega_q(t,r)\,dt$ (smooth on $(0,R_q]$, vanishing near $R_q$, with $\Psi|_{B_{R_q}(c_q)}$ rotating each circle $d(z,c_q)=r$ by $-\Theta_q(r)$) and $A_{V,q} := \int_0^{R_q} r^2 |\Theta'_q(r)|\,dr$. Then
   $$
   c_q^* = \int_0^1\int_0^{R_q} 2\pi r\,|D_x b_q|_F\,dr\,dt \ \ge\ \sqrt{2}\,\pi \int_0^{R_q} r^2 |\Theta'_q(r)|\,dr \ =\ \sqrt{2}\,\pi A_{V,q}.
   \tag{2.1}
   $$
2. *Pointwise bound $\log^+\frac{d(\Psi u,\Psi v)}{d(u,v)} \le G_V(u) + G_V(v)$:* On each $(0, R_q)$, define $d\mu_q(\rho) := 2\pi\rho\,d\rho$ and $d\nu_q(\rho) := \rho^2 |\Theta'_q(\rho)|\,d\rho$, let $M_+\nu_q$ be as in Lemma 2.1, and set
   $$
   g_q(z) \ :=\ \left[\log\big(1 + 6\pi\, M_+\nu_q(r)\big) + \int_r^{R_q} |\Theta'_q(\rho)|\,d\rho\right]\mathbf 1_{\{0 < r < R_q\}}, \qquad r := d(z, c_q),
   $$
   and $G_V(z) := \sum_{q=1}^M g_q(z)$ (disjointly supported; note $\pi_1(\{c_q\}) \le \mathrm{Leb}(\{c_q\}) = 0$). We verify $\log^+\frac{d(\Psi u,\Psi v)}{d(u,v)} \le G_V(u) + G_V(v)$ for all $u\ne v$, $u,v\notin\{c_1,\dots,c_M\}$:
   - *Both $u,v \notin \bigcup_{q=1}^M B_{R_q}(c_q)$:* $\Psi u = u$, $\Psi v = v$, so $\log^+ = 0$.
   - *Both $u,v \in B_{R_q}(c_q)$ for the same $q$, or $u\in B_{R_q}(c_q)$ and $v\notin\bigcup_{q'} B_{R_{q'}}(c_{q'})$ (or vice versa):* By symmetry assume $r_1 := d(u,c_q) \le \tilde r_2 := \min(d(v,c_q), R_q)$ with $r_1\in(0,R_q)$. If $\tilde r_2 = r_1$, then $d(v,c_q) = r_1 < R_q$, so $\Psi$ rotates both $u$ and $v$ rigidly by $-\Theta_q(r_1)$ inside the isometric disk $B_{R_q}(c_q)$ and $\log^+ = 0$. Assume now $r_1 < \tilde r_2$, and note $d(u,v) \ge d(v,c_q) - d(u,c_q) \ge \tilde r_2 - r_1 > 0$.
     - *Subcase A ($\tilde r_2 \le 2 r_1$):* If $v\in B_{R_q}(c_q)$ ($\tilde r_2 = d(v,c_q)$), rotating both $\hat u, \hat v \in \widehat B_{R_q}(\hat c_q)$ about $\hat c_q$ by $-\Theta_q(r_1)$ sends $\hat u\mapsto\widehat{\Psi u}$ and $\hat v\mapsto\hat v'$ with $|\hat v' - \widehat{\Psi u}| = |\hat v - \hat u| = d(u,v)$ and $|\widehat{\Psi v} - \hat v'| \le \tilde r_2 |\Theta_q(\tilde r_2) - \Theta_q(r_1)| \le \tilde r_2 \int_{r_1}^{\tilde r_2}|\Theta'_q(\rho)|\,d\rho$. If $v\notin B_{R_q}(c_q)$ ($\tilde r_2 = R_q$, $\Psi v = v$, $\Theta_q(R_q)=0$), $d(\Psi u, \Psi v) \le d(u,v) + d(\Psi u, u)$ with $d(\Psi u, u) \le r_1|\Theta_q(r_1)| \le \tilde r_2\int_{r_1}^{\tilde r_2}|\Theta'_q(\rho)|\,d\rho$. Pick $\eta \in (0, R_q - \tilde r_2)$ when $\tilde r_2 < R_q$ (or take a limit $\delta \uparrow R_q - r_1$ when $\tilde r_2 = R_q$, using $\Theta_q'\equiv 0$ near $R_q$ so $\int_{r_1}^{R_q} = \int_{r_1}^{R_q-\eta}$!). Setting $\delta := \tilde r_2 - r_1 \le r_1$, we have $\mu_q([r_1, r_1+\delta]) = \pi(2r_1\delta + \delta^2) \le 3\pi r_1\delta$, and since $\tilde r_2 \le 2r_1$ and $\rho \ge r_1$ on $[r_1, \tilde r_2]$,
       $$
       \frac{d(\Psi u,\Psi v) - d(u,v)}{d(u,v)} \ \le\ \frac{2}{r_1\delta}\int_{r_1}^{r_1+\delta}\rho^2|\Theta'_q(\rho)|\,d\rho \ \le\ 6\pi\,\frac{\nu_q([r_1,r_1+\delta])}{\mu_q([r_1,r_1+\delta])} \ \le\ 6\pi\,M_+\nu_q(r_1),
       $$
       hence $\log^+\frac{d(\Psi u,\Psi v)}{d(u,v)} \le \log(1 + 6\pi M_+\nu_q(r_1)) \le g_q(u)$.
     - *Subcase B ($\tilde r_2 > 2 r_1$):* Here $d(u,v) \ge \tilde r_2 - r_1 > r_1$. If $v\in B_{R_q}(c_q)$, rotating $\hat u,\hat v$ about $\hat c_q$ by $-\Theta_q(\tilde r_2)$ sends $\hat v\mapsto\widehat{\Psi v}$ and $\hat u\mapsto\hat u'$ with $|\widehat{\Psi u} - \hat u'| \le r_1\int_{r_1}^{\tilde r_2}|\Theta'_q(\rho)|\,d\rho$; if $v\notin B_{R_q}(c_q)$, $\Psi v = v$ and $d(\Psi u, u) \le r_1\int_{r_1}^{R_q}|\Theta'_q(\rho)|\,d\rho$. Dividing by $d(u,v) > r_1$ gives $\log^+\frac{d(\Psi u,\Psi v)}{d(u,v)} \le \log(1 + \int_{r_1}^{R_q}|\Theta'_q(\rho)|\,d\rho) \le \int_{r_1}^{R_q}|\Theta'_q(\rho)|\,d\rho \le g_q(u)$.
   - *$u\in B_{R_q}(c_q)$ and $v\in B_{R_{q'}}(c_{q'})$ with $q \ne q'$:* Lift $u,v$ to $\hat u,\hat v\in\mathbb R^2$ with $|\hat u - \hat v| = d(u,v)$, and let $\hat c_q, \hat c_{q'}\in\mathbb R^2$ be the lifts of $c_q, c_{q'}$ with $|\hat u - \hat c_q| = r_1 < R_q$ and $|\hat v - \hat c_{q'}| = r'_1 < R_{q'}$. Disjointness of $B_{R_q}(c_q)$ and $B_{R_{q'}}(c_{q'})$ on $\mathbb T^2$ implies $|\hat c_q - \hat c_{q'}| \ge R_q + R_{q'}$, so $d(u,v) = |\hat u - \hat v| \ge (R_q - r_1) + (R_{q'} - r'_1)$. Hence
     $$
     \log^+\frac{d(\Psi u,\Psi v)}{d(u,v)} \ \le\ \log\!\left(1 + \frac{d(\Psi u, u)}{R_q - r_1} + \frac{d(\Psi v, v)}{R_{q'} - r'_1}\right) \ \le\ \log\!\left(1 + \frac{d(\Psi u, u)}{R_q - r_1}\right) + \log\!\left(1 + \frac{d(\Psi v, v)}{R_{q'} - r'_1}\right) \ \le\ g_q(u) + g_{q'}(v),
     $$
     applying Subcase A (when $R_q \le 2r_1$) or Subcase B (when $R_q > 2r_1$) to each term separately.
3. *Integration against $\pi$:* Since $\pi_1, \pi_2 \le \mathrm{Leb}$, the left-hand side is at most $2\int_{\mathbb T^2} G_V(z)\,dz = 2\sum_{q=1}^M \int_{B_{R_q}(c_q)} g_q(z)\,dz$. Notice $2\int_{B_{R_q}(c_q)}(\int_r^{R_q}|\Theta'_q(\rho)|\,d\rho)\,dz = 2\int_0^{R_q}(\int_r^{R_q}|\Theta'_q(\rho)|\,d\rho)2\pi r\,dr = 2\pi A_{V,q}$. For the maximal term:
   - *First bound (per disk $q$):* By Lemma 2.1, $\mu_q(\{M_+\nu_q > \lambda\}) \le \min(\pi R_q^2,\, \frac{2 A_{V,q}}{\lambda})$. Splitting $\int_0^\infty \frac{12\pi}{1+6\pi\lambda}\mu_q(\{M_+\nu_q > \lambda\})\,d\lambda$ at $\lambda_0 := \frac{2 A_{V,q}}{\pi R_q^2}$ (when $A_{V,q}>0$) gives at most $2\pi R_q^2\log(1+6\pi\lambda_0) + 24\pi A_{V,q}\log(1+\frac{1}{6\pi\lambda_0}) \le 24\pi A_{V,q} + 2\pi R_q^2$. Adding $2\pi A_{V,q}$ and using (2.1) ($2\pi < 7$ and $26\pi/(\sqrt{2}\pi) = 13\sqrt{2} < 19$) yields $2\int_{B_{R_q}} g_q \le 7 R_q^2 + 19 c_q^*$.
   - *Second bound (jointly over all $q=1,\dots,M$):* Put $A_V := \sum_{q=1}^M A_{V,q} \le \frac{c_0}{\sqrt{2}\pi}$. Since $\{B_{R_q}(c_q)\}_{q=1}^M$ are pairwise disjoint, $\sum_{q=1}^M \mu_q((0,R_q)) = \sum_{q=1}^M \pi R_q^2 \le 1$, and Lemma 2.1 gives $\sum_{q=1}^M \mu_q(\{M_+\nu_q > \lambda\}) \le \min(1, \frac{2 A_V}{\lambda})$. Splitting $\int_0^\infty \frac{12\pi}{1+6\pi\lambda}\min(1, \frac{2 A_V}{\lambda})\,d\lambda$ at $\lambda_0 := 2 A_V$ and adding $2\pi A_V$ gives, with $u := 12\pi A_V \le \frac{12}{\sqrt{2}}c_0 < 9 c_0$ and $\log(1 + 1/u) \le 1 + \log^+(1/u)$,
     $$
     2\int_{\mathbb T^2} G_V(z)\,dz \ \le\ 2\log(1+u) + 2u\log\!\left(1+\frac{1}{u}\right) + \frac{u}{6} \ <\ u\left(5 + 2\log^+\frac{1}{u}\right) \ \le\ 45\,c_0\left(1 + \log^+\frac{1}{c_0}\right),
     $$
     since $u \mapsto u(5 + 2\log^+(1/u))$ is strictly increasing on $(0,\infty)$. $\square$

**Lemma 2.3 (Smooth elliptic vortices without Lipschitz charge).** *Let $\widehat E = \hat c + P(B_R(0)) \subset \mathbb R^2$ ($P\in SL_2(\mathbb R)$, $R > 0$) be an open Euclidean ellipse of diameter $D := \operatorname{diam}(\widehat E) = 2\|P\|_{\mathrm{op}} R \le 1/2$, projecting onto $E\subset\mathbb T^2$ (isometrically, since $D\le 1/2$). Let $b(t,z) := \Omega(t, |P^{-1}(\hat z - \hat c)|)\,P J P^{-1}(\hat z - \hat c)$ on $E$ ($b=0$ outside $E$) be a smooth elliptic vortex with time-one map $\Phi$ and $\Psi := \Phi^{-1}$. Then for every $\varepsilon \ge 0$ and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le\mathrm{Leb}$,*
$$
\iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(\Psi u, \Psi v)}{d_\varepsilon(u,v)}\,d\pi(u,v) \ \le\ 9 D^2 + 52\,\operatorname{cost}(b).
$$

*Proof.* Write the singular value decomposition $P = U\operatorname{diag}(\lambda, \lambda^{-1}) V^T$ with $U, V\in SO(2)$ and $\lambda = \|P\|_{\mathrm{op}} \ge 1$ ($D = 2\lambda R$). On $B_R(0)$, let $\tilde b(t,\tilde w) := \Omega(t, |\tilde w|) J\tilde w$ with reversed time-one map $\tilde\Psi$. Using $SO(2)$-equivariance of $\tilde b$ and $U\in SO(2)$, for $\tilde w = r(\cos\theta,\sin\theta)\in B_R(0)$ we have
$$
|D_z b(t, c + P V\tilde w)|_F \ =\ \big|\operatorname{diag}(\lambda,\lambda^{-1})\,D_{\tilde w}\tilde b(t,\tilde w)\,\operatorname{diag}(\lambda^{-1},\lambda)\big|_F
\ \ge\ \lambda^2\big|\Omega(t,r) + r\partial_r\Omega(t,r)\sin^2\theta\big|,
$$
from the $(1,2)$ matrix entry. Since $\Omega + r\partial_r\Omega\sin^2\theta = (\Omega + \frac12 r\partial_r\Omega) - \frac12 r\partial_r\Omega\cos(2\theta)$ and $\int_0^{2\pi}|A_0 - B_0\cos(2\theta)|\,d\theta \ge \big|\int_0^{2\pi}(A_0 - B_0\cos(2\theta))\cos(2\theta)\,d\theta\big| = \pi |B_0|$ for all $A_0,B_0\in\mathbb R$, integrating over $\theta\in[0,2\pi)$, $r\in(0,R)$ ($\det(PV)=1$), and $t\in[0,1]$ yields
$$
\operatorname{cost}(b) \ \ge\ \frac{\pi}{2}\lambda^2 \int_0^R r^2 |\Theta'(r)|\,dr \ =\ \frac{\pi}{2}\lambda^2 A_V, \qquad \Theta(r) := \int_0^1 \Omega(t,r)\,dt.
$$
Now split $\iint \log^+\frac{d(\Psi u,\Psi v)}{d(u,v)}\,d\pi$:
- *Both $u,v\notin E$:* $0$.
- *Crossing pairs ($u\in E, v\notin E$ or $u\notin E, v\in E$):* Since $\widehat E$ is convex of diameter $D$ and $\Psi(E) = E$, the perimeter-monotonicity bound of `refs/neon-notes.md` Theorem 3.1 (lines 524–534, which uses only convexity of $\widehat E$ and $d(\Psi z, z) \le D$) bounds the integral over all crossing pairs by $6 D^2$.
- *Interior pairs ($u,v\in E$, $u\ne v$):* Put $\tilde u = P^{-1}(\hat u - \hat c), \tilde v = P^{-1}(\hat v - \hat c)\in B_R(0)$. Since $D\le 1/2$, $d(u,v) = |P(\tilde u - \tilde v)| \ge \lambda^{-1}|\tilde u - \tilde v|$ and $d(\Psi u,\Psi v) = |P(\tilde\Psi\tilde u - \tilde\Psi\tilde v)| \le \lambda|\tilde\Psi\tilde u - \tilde\Psi\tilde v|$, so
  $$
  \log^+\frac{d(\Psi u,\Psi v)}{d(u,v)} \ \le\ \log(\lambda^2) + \log^+\frac{|\tilde\Psi\tilde u - \tilde\Psi\tilde v|}{|\tilde u - \tilde v|}.
  $$
  Since $\pi_1(E) \le |E| = \pi R^2 = \frac{\pi D^2}{4\lambda^2}$ and $\max_{s\ge 1}\frac{\log s}{s} = \frac{1}{e}$, the $\log(\lambda^2)$ term contributes at most $\frac{\pi D^2}{4e} < 0.3 D^2$. Pushing $\pi|_{E\times E}$ forward by $P^{-1}\times P^{-1}$ ($\det P^{-1} = 1$, so both marginals on $B_R(0)$ remain $\le\mathrm{Leb}$) and applying Step 3 of Lemma 2.2 gives $2\pi R^2 + 26\pi A_V \le \frac{\pi}{2} D^2 + 52\,\operatorname{cost}(b) < 1.6 D^2 + 52\,\operatorname{cost}(b)$ (using $R \le \lambda R = D/2$ and $26\pi A_V \le 52\cdot\frac{\pi}{2}\lambda^2 A_V$).

Adding $6 D^2 + 0.3 D^2 + 1.6 D^2 < 9 D^2$ completes the proof. $\square$

**Lemma 2.4 (Direction-independent pair-stretching bound for arbitrary rational shears).** *Let $k\in\mathbb Z^2\setminus\{0\}$ be primitive, $e := k^\perp/|k|$, $G\in BV(\mathbb T)$, and let $S(z) := z + e\,G(k\cdot z)\bmod\mathbb Z^2$ have $L^1(\mathbb T^2)$ cost $c_0 := |k|\operatorname{TV}(G) > 0$. Let $\mathcal N_S \subset \mathbb T^2$ be the measure-zero union of lines $\{z\in\mathbb T^2 : k\cdot z\bmod 1 \in \mathrm{Disc}(G)\}$. Then for every $\varepsilon \ge 0$ and every positive Borel measure $\pi$ supported off $(\mathcal N_S\times\mathbb T^2)\cup(\mathbb T^2\times\mathcal N_S)$ with first marginal $\pi_1 \le \mathrm{Leb}$,*
$$
\iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(S^{-1} u, S^{-1} v)}{d_\varepsilon(u,v)}\,d\pi(u,v) \ \le\ 24\,c_0\left(2 + \log^+\frac{1}{24\,c_0}\right),
$$
*with constants completely independent of $k$ and $\varepsilon$. (Note: any contiguous time interval of smooth or BV shears sharing the same direction $k$ composes to a single shear $S$ whose total variation is at most the sum of the component total variations.)*

*Proof.* Define the 1D maximal function of the finite Borel measure $\nu := |k|\,|DG|$ on $\mathbb T$ ($\nu(\mathbb T) = c_0$) by $M_{\mathbb T}\nu(s) := \sup_{0 < r \le 1/2} \frac{1}{2r}\nu((s-r, s+r))$ (lifting $\nu$ $1$-periodically to $\mathbb R$). By standard Vitali covering on $(-1/2, 3/2)$ (identical to `refs/discrete-model-notes.md` Lemma 5.0(2), or approximating $G$ by $G * \rho_\mu$), $|\{s\in\mathbb T : M_{\mathbb T}\nu(s) > \lambda\}| \le \min(1,\, \frac{12 c_0}{\lambda})$ for all $\lambda > 0$.
For $(u,v)$ off the null set with $u\ne v$, lift $u,v$ to $\hat u,\hat v\in\mathbb R^2$ with $|\hat u - \hat v| = d(u,v)$, and put $s_1 := k\cdot\hat u\bmod 1$, $s_2 := k\cdot\hat v\bmod 1$, and $\delta := d_{\mathbb T}(s_1, s_2) \in [0, 1/2]$. Note $\delta \le |k\cdot(\hat u - \hat v)| \le |k|\,d(u,v)$. If $\delta = 0$, $G(s_1)=G(s_2)$ and $d(S^{-1}u, S^{-1}v) = d(u,v)$. If $\delta > 0$, let $\gamma\subset\mathbb T$ be a shortest open arc between $s_1$ and $s_2$ (length $\delta$); since $s_1, s_2\notin\mathrm{Disc}(G)$ and $\gamma \subset (s_1 - \frac32\delta, s_1 + \frac32\delta)$ (or $(s_1-\delta_*, s_1+\delta_*)$ for any $\delta_* > \delta$ when $\delta < 1/2$, and $\nu(\gamma)\le c_0 = M_{\mathbb T}\nu(s_1)$ when $\delta = 1/2$), we have $|G(s_1)-G(s_2)| \le |DG|(\gamma) \le \frac{2\delta}{|k|} M_{\mathbb T}\nu(s_1) \le 2 d(u,v) M_{\mathbb T}\nu(s_1)$. Thus $\log^+\frac{d_\varepsilon(S^{-1}u,S^{-1}v)}{d_\varepsilon(u,v)} \le \log(1 + 2 M_{\mathbb T}\nu(k\cdot u\bmod 1))$.
Since $k$ is primitive, $u\mapsto k\cdot u\bmod 1$ pushes $\mathrm{Leb}(\mathbb T^2)$ to $\mathrm{Leb}(\mathbb T)$. Integrating against $\pi_1 \le \mathrm{Leb}$ and splitting layer-cake integration at $\lambda_0 := 12 c_0$ gives
$$
\int_{\mathbb T}\log\big(1 + 2 M_{\mathbb T}\nu(s)\big)\,ds
\ \le\ \int_0^{12 c_0}\frac{2}{1+2\lambda}\,d\lambda + \int_{12 c_0}^\infty \frac{24 c_0}{\lambda(1+2\lambda)}\,d\lambda
\ =\ \log(1+24 c_0) + 24 c_0\log\!\left(1 + \frac{1}{24 c_0}\right) \ \le\ 24 c_0\left(2 + \log^+\frac{1}{24 c_0}\right),
$$
using $\log(1+24c_0)\le 24 c_0$ and $\log(1+t)\le 1+\log^+ t$. $\square$

---

### 2.2 Main Consequences for Classes Containing Smooth Vortices and Multi-Direction Shears [PROVED]

Combining Lemmas 2.2–2.4 with `refs/neon-notes.md` Theorem 3.3 / Corollary 3.4 yields two complementary lower-bound theorems.

**Theorem 2.4 (Sharp $\Omega(L/\log L)$ bound for smooth circular & elliptic vortices + $m$-phase rational shears).** *Let $\kappa\in(0,1/2)$, $0\le\delta\le\kappa/8$, and $0<\varepsilon<(\kappa/16)^2$ ($L = \log(1/\varepsilon)$, $K_\varepsilon = \lceil\log_2(1/\varepsilon)\rceil$). Suppose $F = F_m \circ \cdots \circ F_1$ consists of $m \ge 1$ phases, where each phase $F_q$ is a finite composition of:*
- *smooth circular vortices $b_i$ supported in disks $B_{R_i}(c_i)$ ($R_i \le 1/4$), charged $\tilde c_i := 7 R_i^2 + 19\,\operatorname{cost}(b_i)$;*
- *smooth elliptic vortices $b_i$ supported in ellipses $E_i$ of Euclidean diameter $D_i \le 1/2$, charged $\tilde c_i := 9 D_i^2 + 52\,\operatorname{cost}(b_i)$;*
- *convex bi-Lipschitz maps $f_i$ on injectively embedded convex sets $\Omega_i$ of diameter $D_i$, charged $\tilde c_i := 8 D_i^2 + |\Omega_i|\log^+\operatorname{Lip}_d(f_i^{-1}|_{\Omega_i})$ (as in `refs/neon-notes.md` Theorem 3.1); and*
- *BV or smooth periodic shears along a primitive rational direction $e_q \perp k_q$ (which may vary arbitrarily from phase to phase), charged their exact $L^1(\mathbb T^2)$ cost $|k_q|\operatorname{TV}(G_j)$.*

*Write $\widetilde A_V := \sum_{i} \tilde c_i$ (summed over all localized vortex/convex moves across all $m$ phases) and $A_S := \sum_{j} |k_{q(j)}|\operatorname{TV}(G_j)$. If $|F(A_1)\triangle E| \le \delta$ for a set $E\subset\mathbb T^2$ that is $\kappa$-mixed at scale $\varepsilon$, then*
$$
\frac{\kappa}{16} L \ \le\ \widetilde A_V + 2\left(m + \frac{\widetilde A_V}{2}\right)\left(1 + \log\!\left(1 + \frac{4(2 + 4 K_\varepsilon) A_S}{m + \widetilde A_V/2}\right)\right).
$$
*In particular, $m + \widetilde A_V + A_S \ge c_\kappa \frac{L}{\log L}$.*

*Proof.* Every localized domain has area $|\Omega_i| \le \frac{\pi}{4} D_i^2$: for circular vortices $|B_{R_i}| = \pi R_i^2 < \frac12(7 R_i^2) \le \frac12\tilde c_i$; for elliptic vortices $|E_i| \le \frac{\pi}{4} D_i^2 < \frac12(9 D_i^2) \le \frac12\tilde c_i$; and for convex moves $|\Omega_i| < D_i^2 < \frac12\tilde c_i$. Within each phase $q$, Steps 1, 2, 4, 5, and 6 of `refs/neon-notes.md` Theorem 3.3 use only area preservation and pointwise fixation outside the localized supports, while Lemmas 2.2 and 2.3 supply the Step 3 pair-stretching bound $\tilde c_i$ for smooth circular and elliptic vortices without any Lipschitz requirement. Telescoping across the $m$ phases and applying Jensen's inequality exactly as in `refs/neon-notes.md` Corollary 3.4 (with $M_C = m + \sum_i |\Omega_i| \le m + \widetilde A_V/2$) yields the result. $\square$

**Theorem 2.5 (Pure $L^1$-cost lower bound for $N$-step interleaved parallel circular vortices at all radii + arbitrary-direction shears).** *Let $\kappa\in(0,1/2)$, $0\le\delta\le\kappa/8$, and $0<\varepsilon<(\kappa/16)^2$ ($L = \log(1/\varepsilon)$). Let $F = f_N \circ \cdots \circ f_1$ ($N \ge 1$) be a finite composition in which each step $f_k$ is either:*
1. *the time-one map of a parallel family of smooth circular vortices supported in pairwise disjoint disks $B_{R_{k,q}}(c_{k,q})\subset\mathbb T^2$ of arbitrary radii $0 < R_{k,q} \le 1/4$ and centers $c_{k,q}\in\mathbb T^2$, with exact $L^1(\mathbb T^2)$ flow cost $a_k := \operatorname{cost}(b_k) = \sum_q \operatorname{cost}(b_{k,q})$, or*
2. *a periodic BV (or smooth) shear $z \mapsto z + e_k G_k(k_k\cdot z)\bmod\mathbb Z^2$ in an arbitrary primitive rational direction $k_k\in\mathbb Z^2\setminus\{0\}$, with exact $L^1(\mathbb T^2)$ cost $a_k := |k_k|\operatorname{TV}(G_k)$.*

*Set $A := \sum_{k=1}^N a_k$. If $|F(A_1)\triangle E| \le \delta$ for a set $E\subset\mathbb T^2$ that is $\kappa$-mixed at scale $\varepsilon$, then*
$$
\frac{\kappa}{16} L \ \le\ 48\,A\left(1 + \log\!\left(1 + \frac{N}{A}\right)\right),
$$
*and consequently*
$$
A \ >\ \frac{\kappa L}{1536\left(1 + \log\!\left(1 + \frac{768 N}{\kappa L}\right)\right)}.
$$
*In particular:*
- *for $N \le L$, $A \ge c_\kappa L$ (full logarithmic bound);*
- *for $N \le L^K$ ($K \ge 1$), $A \ge \frac{c_\kappa}{K}\,\frac{L}{\log L}$ (sharp $L/\log L$ rate with up to polynomially many arbitrary direction switches in $L$);*
- *for $N \le \exp(L^{1-\alpha})$ ($\alpha\in(0,1)$), $A \ge c_\kappa L^\alpha$ (polynomial lower bound in $L$).*

*Proof.* Let $\pi$ be the scale-$\varepsilon$ matching of Step 1 of `refs/discrete-model-notes.md` Theorem 2.1, supported off the measure-zero union of preimages of shear discontinuity lines, with $\pi(\mathbb T^2\times\mathbb T^2) > \frac{\kappa}{8}$, $\pi_1,\pi_2 \le \mathrm{Leb}$, $d_\varepsilon(u,v) = \varepsilon$, and $d_\varepsilon(F^{-1}u, F^{-1}v) \ge \frac{\kappa}{16}$ (so $\log\frac{\kappa}{16\varepsilon} > \frac12 L$ and $F^{-1}\ne\mathrm{id}$ on a set of positive measure). Discard any steps with $a_k = 0$ (which equal $\mathrm{id}_{\mathbb T^2}$ off the null set), so $a_k > 0$ for all remaining steps and $N \ge 1$.
By Lemma 2.2 (second bound: $45 a_k(1 + \log^+(1/a_k)) \le 48 a_k(1 + \log(1 + 1/a_k))$) for vortex steps and Lemma 2.4 ($24 a_k(2 + \log^+\frac{1}{24 a_k}) = 48 a_k + 24 a_k\log^+\frac{1}{24 a_k} \le 48 a_k(1 + \log(1 + 1/a_k))$) for shear steps, telescoping across $F^{-1} = f_1^{-1}\circ\cdots\circ f_N^{-1}$ yields
$$
\frac{\kappa}{16} L \ <\ \frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \ \le\ 48 \sum_{k=1}^N a_k\left(1 + \log\!\left(1 + \frac{1}{a_k}\right)\right).
$$
Since $t \mapsto \log(1 + t)$ is concave on $(0,\infty)$, Jensen's inequality with weights $w_k := a_k / A$ ($\sum_{k=1}^N w_k = 1$) and $t_k := 1/a_k$ gives $\sum_{k=1}^N a_k\log(1 + 1/a_k) \le A\log(1 + N/A)$, proving the first inequality.
For the explicit inversion, set $B_0 := \frac{\kappa L}{768} > 0$, $u := 1 + \log(1 + N/B_0) \ge 1$, and $x_0 := \frac{B_0}{2u}$. Since $1 + \frac{N}{x_0} = 1 + \frac{2u N}{B_0} \le 2u(1 + \frac{N}{B_0}) = 2 u e^{u-1}$ and $\log 2 + \log u < 0.7 + (u - 1) < u$ for all $u \ge 1$, we have
$$
x_0\left(1 + \log\!\left(1 + \frac{N}{x_0}\right)\right) \ \le\ \frac{B_0}{2u}\big(u + \log 2 + \log u\big) \ <\ B_0 \ \le\ A\left(1 + \log\!\left(1 + \frac{N}{A}\right)\right).
$$
Because $x\mapsto x(1 + \log(1 + N/x))$ has derivative $1 + \log(1 + N/x) - \frac{N}{x+N} > 0$ on $(0,\infty)$, it follows that $A > x_0$. Substituting $N \le L$, $N \le L^K$, and $N \le \exp(L^{1-\alpha})$ yields the three special cases. $\square$

---

### 2.3 Numerical Verification of Theorem 1.2 and Lemmas 2.2 & 2.4 [NUMERICAL]

We verified our analytic inequalities numerically in `scripts/verify_vortex_shear_bianchini.c` (compiled with `clang -O2 -lm`):
1. **Fourier–Calderón–Zygmund integral identity (Theorem 1.2):** Across $5$ frequency-ratio ranges $[a, b] \subset [10^{-3}, 200]$ ($4000\times 512$ quadrature), the identity $\int_a^b I_2(u)\frac{du}{u} = F(b) - F(a)$ matched to $1.67\times 10^{-5}$, with $\max_{a,b}\big|\int_a^b I_2(u)\frac{du}{u}\big| = 3.1465 \le 2\pi = 6.2832$.
2. **Smooth circular vortices with singular cores and tiny amplitudes (Lemma 2.2):** Tested on $\Omega(r) = A((r^2+\delta^2)^{-0.7} - (R^2+\delta^2)^{-0.7})$ across $\delta \in \{10^{-1}, 10^{-2}, 10^{-3}, 10^{-4}\}$ (where $\operatorname{Lip}_d(\Psi)$ grows by $> 10^5$) and $A \in \{10^{-3}, 0.05, 1.0\}$ at pair separations $h \in \{10^{-5}, 10^{-3}, 2\times 10^{-2}\}$ ($40000$ Monte Carlo pairs each): $\max \mathrm{LHS}/(7R^2 + 19 c_0) = 0.0130 \le 1$ and $\max \mathrm{LHS}/(45 c_0(1+\log^+(1/c_0))) = 0.0039 \le 1$.
3. **Arbitrary primitive rational shears (Lemma 2.4):** Tested across $k \in \{(1,0), (1,1), (3,5), (8,13)\}$ ($|k|$ up to $\sqrt{233} \approx 15.26$) and amplitudes $A \in \{0.002, 0.05, 0.25\}$: $\max \mathrm{LHS}/(24 c_0(2+\log^+\frac{1}{24c_0})) = 0.0069 \le 1$, confirming complete $|k|$-independence.

---

### 2.4 Recorded Obstruction: Why Frequency-Gap Crippa–De Lellis / Bianchini Telescoping Stalls [HEURISTIC]

We tested combining Theorem 1.2 with the 2D Sobolev–Poincaré identity $\sum_{k=0}^\infty \int_0^1 \|\Delta_k b(t)\|_{L^2}^2\,dt = \int_0^1 \|b(t)\|_{L^2}^2\,dt \le 4 M_0(M_0+1)$ (after time uniformization, where $M_0 = \operatorname{cost}(b)$) across $J$ disjoint frequency gaps $[2^{a_j}, 2^{b_j}]$ ($j=0,\dots,J-1$).
- Splitting $b = b_{\mathrm{low}} + b_{\mathrm{gap}} + b_{\mathrm{high}}$ at $(2^{a_j}, 2^{b_j})$, Theorem 1.2 proves that the flow $\Phi^{\mathrm{low}}_t$ of $b_{\mathrm{low}}$ ($R_j = 2^{-a_j}$) satisfies $|\|\mathbf 1_{\Phi^{\mathrm{low}}_1(A_1)}\|_{\mathcal B(\varepsilon', R_j)} - \|\mathbf 1_{A_1}\|_{\mathcal B(\varepsilon', R_j)}| \le 26 M_0$, which rules out mixing of $\Phi^{\mathrm{low}}_1(A_1)$ below scale $r_j = R_j \exp(-C M_1)$ ($M_1 = M_0 + 1$, with **no** $a_j$ factor in the exponent).
- Comparing $X_t$ and $\Phi^{\mathrm{low}}_t$ via Crippa–De Lellis logarithmic stability (`refs/crippa-de-lellis.pdf`) gives
  $$
  \int_{\mathbb T^2}\log\!\left(1 + \frac{d(X_1(z), \Phi^{\mathrm{low}}_1(z))}{\delta}\right)dz \ \le\ C_1 a_j M_0 + \frac{\int_0^1 \|b_{\mathrm{gap}}(t)\|_{L^2}\,dt}{\delta} + \frac{C_2 M_0 2^{-b_j}}{\delta}.
  $$
- **Why it stalls:** Ensuring $|\{d(X_1, \Phi^{\mathrm{low}}_1) > r_j\}| \le \frac{1}{256}$ requires $\delta = r_j \exp(-C_3 a_j M_1) = 2^{-a_j}\exp(-C_4 a_j M_1)$, hence $\int_0^1 \|b_{\mathrm{gap},j}\|_{L^2}^2\,dt \lesssim \delta^2 \asymp \exp(-2 C_4 a_j M_1)$. By disjointness of the integer intervals $[a_j, b_j]$, $a_j \ge j$, so $\sum_{j=0}^{J-1} \exp(-2 C_4 a_j M_1) \le \sum_{j=0}^\infty \exp(-2 C_4 j M_1) < 2 < 4 M_0(M_0+1)$, which never forces a pigeonhole contradiction for large $M_0$. The Eulerian splitting of $\mathfrak S_{r_j, R_j}[f_t, b_{\mathrm{gap}}]$ hits the identical $\frac{1}{r_j}\|b_{\mathrm{gap}}\|_{L^2} \asymp 2^{a_j} e^{C M_1} \|b_{\mathrm{gap}}\|_{L^2}$ barrier.

---

## 3. Continuous-Time Moving Circular Vortices + Simultaneous $K$-Shears, and Complete Resolution of the Bounded-Piece Decomposition Question (2026-11-26 14:26 EST)

### 3.1 Continuous-Time Cooperman Moving-Disk Inequality for Simultaneous Moving Vortices and $K$-Shears [PROVED]

In §2.2 (Theorem 2.5), the lower bound depended on the number $N$ of discrete direction/vortex switches, whereas `refs/neon-notes.md` Theorem 3.5 handled arbitrary switching of $K$-shears only with discrete rigid/bi-Lipschitz turns. Furthermore, `refs/earlier-attempts.md` line 18 (`mixing-by-moving-vortices.pdf`) handled moving circular vortices and shears only under dyadic-interval count or power-law decay hypotheses on the radii.

We now prove a single **continuous-time moving-disk inequality** valid for velocity fields that are at each instant $t\in[0,1]$ a simultaneous sum of **arbitrarily many moving smooth circular vortices** (at arbitrary time-dependent centers and radii) and **at most $K$ smooth periodic shears** (in arbitrary time-varying directions), with **no** bound on switching frequency and **no** Lipschitz requirement.

**Theorem 3.1 (Moving-disk pair-stretching inequality for simultaneous moving circular vortices and $K$-shears).** *Let $K \ge 1$ be an integer, and let $b \in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ be a smooth divergence-free velocity field with flow $X_t$ such that at each $t\in[0,1]$,*
$$
b(t, z) \ =\ \bar v(t) \ +\ b_K^{\mathrm{shear}}(t, z) \ +\ \sum_{i=1}^{M} b_i^{\mathrm{vort}}(t, z),
$$
*where $\bar v(t)\in\mathbb R^2$, $b_K^{\mathrm{shear}}(t,\cdot)$ is a sum of at most $K$ smooth periodic shears (whose primitive integer directions $k_m(t)\in\mathbb Z^2\setminus\{0\}$ may vary arbitrarily with $t$), and each $b_i^{\mathrm{vort}}(t,z) = \Omega_i(t, |\hat z - \hat c_i(t)|)\,J(\hat z - \hat c_i(t))$ is a smooth circular vortex supported in an open disk $B_{R_i(t)}(c_i(t))\subset\mathbb T^2$ with $0 < R_i(t) \le 1/4$ (centers $c_i(t)$ and radii $R_i(t)$ may vary arbitrarily in $t$, and the disks may overlap). Define the shear cost, summed vortex cost, and radial shear measure on $(0, 1/4]$ by*
$$
A_S := \int_0^1 \|D_x b_K^{\mathrm{shear}}(t)\|_{L^1(\mathbb T^2)}\,dt, \qquad
A_V := \int_0^1 \sum_{i=1}^M \|D_x b_i^{\mathrm{vort}}(t)\|_{L^1(\mathbb T^2)}\,dt,
$$
$$
d\sigma(R) \ :=\ \left(\int_0^1 \sum_{i=1}^M \mathbf 1_{\{R < R_i(t)\}}\, R\,|\partial_r\Omega_i(t, R)|\,dt\right) dR, \qquad \text{so} \qquad \int_{(0,1/4]} R\,d\sigma(R) \ \le\ \frac{A_V}{\sqrt{2}\,\pi}.
$$
*Then for every $\rho \in (0, 1/8]$ and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with first marginal $\pi_1 \le \mathrm{Leb}$,*
$$
\iint_{\{d(u,v) \ge 2\rho\}} \log^+\frac{\rho}{d(X_1 u, X_1 v)}\,d\pi(u,v)
\ \le\ \frac32 \ +\ 11 K A_S \ +\ 57 A_V \ +\ 4\pi \int_{(0,\rho)} (\rho - R)\,d\sigma(R).
\tag{3.1}
$$

*Proof.* Fix $\rho \in (0, 1/8]$. For each $c\in\mathbb T^2$ and $t\in[0,1]$, set $D_t(c) := X_t(B_\rho(c))$ (an open set of area $\pi\rho^2$, so $r(t,z) := \operatorname{dist}(z, \partial D_t(c)) \le \rho$ for all $z\in D_t(c)$) and $E(D_t(c)) := \int_{D_t(c)}\log\frac{1}{r(t,z)}\,dz$, with $E(D_0(c)) = \pi\rho^2(\log\frac{1}{\rho} + \frac32)$. As shown in Case A of `refs/neon-notes.md` Theorem 3.5 (lines 673–695), for a.e. $t\in[0,1]$ and a.e. $(c,z)$ with $z\in D_t(c)$, there is a unique closest point $p = p(t,c,z)\in\partial D_t(c)$ with $d(z,p) = r(t,z) \le \rho$, and
$$
\frac{d}{dt}\left(\frac{1}{\pi\rho^2}\int_{\mathbb T^2} E(D_t(c))\,dc\right)
\ =\ \frac{1}{\pi\rho^2}\int_{\mathbb T^2}\int_{D_t(c)} \frac{\big(b(t,p) - b(t,z)\big)\cdot(p - z)}{r(t,z)^2}\,dz\,dc,
\tag{3.2}
$$
where $p - z$ denotes the unique shortest torus geodesic vector from $z$ to $p$. By linearity of the numerator in $b(t,\cdot)$:
- The constant $\bar v(t)$ contributes $0$, and `refs/neon-notes.md` Theorem 3.5 eq. (3.3) bounds the $b_K^{\mathrm{shear}}(t,\cdot)$ contribution by $11 K \|D_x b_K^{\mathrm{shear}}(t)\|_{L^1(\mathbb T^2)}$.
- For a single smooth circular vortex $v(z) = \Omega(|z - c_0|) J(z - c_0)$ supported in $B_{R_0}(c_0)$ ($R_0 \le 1/4$), writing $\Omega(r) = -\int_r^{R_0} \Omega'(R)\,dR$ expresses $v(z) = -\int_0^{R_0} R^2 \Omega'(R)\,q_{c_0, R}(z)\,dR$, where $q_{c_0, R}(z) := R^{-2} J(\hat z - \hat c_0)\mathbf 1_{B_R(c_0)}(z)$ ($0 < R \le R_0 \le 1/4$). By Tonelli's theorem, it suffices to bound, for each fixed $t\in[0,1]$, $c_0\in\mathbb T^2$, and $R \in (0, 1/4]$,
  $$
  I_R(\rho) \ :=\ \frac{1}{\pi\rho^2}\int_{\mathbb T^2}\int_{D_t(c)} \frac{\big|\big(q_{c_0, R}(p) - q_{c_0, R}(z)\big)\cdot(p - z)\big|}{r(t,z)^2}\,dz\,dc.
  $$

Translate coordinates so $c_0 = 0$. Since $R \le 1/4$ and $d(z,p) = r(t,z) \le \rho \le 1/8$, if neither $z$ nor $p$ lies in $B_R(0)$ the numerator is $0$; otherwise $\min(d(z,0), d(p,0)) < R$, so $\max(d(z,0), d(p,0)) < R + \rho \le 3/8 < 1/2$, whence both $z$ and $p$ lift uniquely into $\widehat B_{3/8}(0)\subset(-1/2,1/2)^2$ with $p - z = \hat p - \hat z$ and $q_{0,R}(w) = R^{-2} J\hat w\,\mathbf 1_{\{|\hat w|<R\}}$. Recall also that for every $w\in\mathbb T^2$, $\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\mathbf 1_{\{w\in D_t(c)\}}\,dc = 1$. Split into the remaining three cases for $(\hat z, \hat p)$ (with $r := r(t,z) = |\hat p - \hat z| \le \rho$):
1. *$|\hat z| < R$ and $|\hat p| < R$:* $q_{0,R}(\hat p) - q_{0,R}(\hat z) = R^{-2} J(\hat p - \hat z)$, which is orthogonal to $\hat p - \hat z$, contributing $0$.
2. *$|\hat z| < R$ and $|\hat p| \ge R$:* Put $s := R - |\hat z| \in (0, R]$, noting $r = |\hat p - \hat z| \ge |\hat p| - |\hat z| \ge s$.
   - *Subcase 2a ($|\hat z| \le R/2$, so $r \ge s \ge R/2$):* Here $\frac{|J\hat z\cdot(\hat p-\hat z)|}{R^2 r^2} \le \frac{|\hat z|}{R^2 r} \le \frac{R/2}{R^2(R/2)} = \frac{1}{R^2}$. Averaging over $c$ and integrating over $|\hat z|\le R/2$ gives at most $\frac{1}{R^2}\cdot\frac{\pi R^2}{4} = \frac{\pi}{4} < 1$.
   - *Subcase 2b ($R/2 < |\hat z| < R$, so $0 < s < R/2$):* Write $\hat z = (R - s)e_r(\theta)$ ($e_\theta = J e_r$) and $\hat p - \hat z = \alpha e_r + \eta e_\theta$ ($\alpha^2 + \eta^2 = r^2$). If $s = r$, then $|\hat p| \le R - s + r = R$ forces $\hat p = R e_r(\theta)$ and $\eta = 0$. If $0 < s < r$, the boundary point $\hat w(\theta) := R e_r(\theta)$ has $|\hat w(\theta) - \hat z| = s < r = \operatorname{dist}(z, \partial D_t(c))$, so $\hat w(\theta) \in D_t(c)$. Put $d := r(t, \hat w(\theta)) > 0$; $1$-Lipschitzness of $r(t,\cdot)$ gives $s < r \le s + d$ and $d \le 2r$.
     - For $0 < s \le 8d$: $\frac{|\eta|}{r^2} \le \frac{1}{r} \le \frac{2}{d}$, integrating over $s\in(0,8d)$ to $16$.
     - For $8d < s < R/2$: from $|\hat p|^2 = (R - s)^2 + 2(R - s)\alpha + r^2 \ge R^2$, we have $2(R - s)\alpha \ge 2(R - s)s - (r^2 - s^2)$. Since $r \le s + d$ and $s > 8d$, $r^2 - s^2 \le 2sd + d^2 < 3sd$; since $s < R/2$, $2(R - s) > 2s$, so $\frac{r^2 - s^2}{2(R - s)} < \frac32 d$, giving $\alpha > s - \frac32 d > 0$. Squaring $\sqrt{r^2 - \eta^2} \ge \alpha > s - \frac32 d$ gives $r^2 - \eta^2 > s^2 - 3sd$, so $\eta^2 < (r^2 - s^2) + 3sd < 6sd$ and $\frac{|\eta|}{r^2} < \frac{\sqrt{6d}}{s^{3/2}}$, whose integral over $s\in(8d,\infty)$ is $\sqrt{3} < 2$.
     Since $\frac{|\hat z|}{R^2}\cdot dz = \frac{(R - s)^2}{R^2}\,ds\,d\theta < ds\,d\theta$, integrating $s$ and $\theta\in[0,2\pi)$ (only where $\hat w(\theta)\in D_t(c)$) and averaging over $c\in\mathbb T^2$ gives $< 18\cdot 2\pi = 36\pi$.
3. *$|\hat z| \ge R$ ($|\hat z| > R$ a.e.) and $|\hat p| < R$:* Put $s := |\hat z| - R > 0$, so $r = |\hat p - \hat z| > s$ and $s < \rho$. Writing $\hat z = (R + s)e_r(\theta)$ and $\hat p - \hat z = \alpha e_r + \eta e_\theta$, since $J(\hat p - \hat z)\cdot(\hat p - \hat z) = 0$ we have $|q_{0,R}(\hat p)\cdot(\hat p - \hat z)| = R^{-2}|J\hat z\cdot(\hat p - \hat z)| = \frac{R+s}{R^2}|\eta|$, and we also have $|q_{0,R}(\hat p)\cdot(\hat p - \hat z)| < \frac{r}{R}$.
   - *Subcase 3a ($0 < s \le R$):* Since $s < r$, $\hat w(\theta) = R e_r(\theta)\in D_t(c)$; put $d := r(t, \hat w(\theta)) > 0$, so $s < r \le s + d$ and $d \le 2r$. Since $|\hat p| < R$, $\hat p\cdot e_r(\theta) = R + s + \alpha < R$, so $\alpha < -s$, hence $\eta^2 = r^2 - \alpha^2 < r^2 - s^2 \le 2sd + d^2$. Thus $\frac{|\eta|}{r^2} \le \frac{2}{d}$ for $0 < s \le d$ and $\frac{|\eta|}{r^2} < \frac{\sqrt{3d}}{s^{3/2}}$ for $s > d$, integrating over $s\in(0,R)$ to at most $2 + 2\sqrt{3}$. Since $\frac{(R+s)^2}{R^2} \le 4$ on $s\le R$, averaging over $c$ and integrating over $\theta\in[0,2\pi)$ gives $\le 4(2 + 2\sqrt{3})\cdot 2\pi < 44\pi$.
   - *Subcase 3b ($R < s < \rho$, nonempty only if $R < \rho$):* Here $2R < |\hat z| < R + \rho$, so $r > |\hat z| - R > \frac12|\hat z|$ and $\frac{|q_{0,R}(\hat p)\cdot(\hat p-\hat z)|}{r^2} < \frac{1}{R r} < \frac{2}{R|\hat z|}$. Averaging over $c$ and integrating over $2R < |\hat z| < R + \rho$ yields $\int_{2R}^{R+\rho}\frac{2}{R\tilde r}\cdot 2\pi\tilde r\,d\tilde r \le \frac{4\pi(\rho - R)_+}{R}$.

Combining Cases 1–3 gives $I_R(\rho) \le 1 + 36\pi + 44\pi + \frac{4\pi(\rho - R)_+}{R} < 253 + \frac{4\pi(\rho - R)_+}{R}$. Multiplying by $R^2|\partial_r\Omega_i(t,R)|\,dR = R\,d\sigma_i(t,R)$, summing over $i$, and integrating over $R\in(0,1/4]$ and $t\in[0,1]$ (noting $\frac{253}{\sqrt{2}\pi} < 57$) yields
$$
\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\int_{D_1(c)}\log\frac{\rho}{\operatorname{dist}(z,\partial D_1(c))}\,dz\,dc \ \le\ \frac32 + 11 K A_S + 57 A_V + 4\pi\int_{(0,\rho)}(\rho - R)\,d\sigma(R).
$$
Finally, as in the conclusion of `refs/neon-notes.md` Theorem 3.5 (line 739), for every $(u,v)$ with $d(u,v) \ge 2\rho$ and every $c\in B_\rho(u)$, $X_1 u\in D_1(c)$ and $X_1 v\notin D_1(c)$, so $\operatorname{dist}(X_1 u, \partial D_1(c)) \le d(X_1 u, X_1 v)$, proving (3.1). $\square$

**Corollary 3.2 (Unconditional switching-free logarithmic bounds under small-radius decay or cutoff).** *Under the hypotheses of Theorem 3.1, suppose $X_1(A_1)$ is $\kappa$-mixed at scale $\varepsilon < \kappa/32$ ($\kappa\in(0,1/2)$).*
1. *(Radius cutoff)* *If $\partial_r\Omega_i(t,R) = 0$ for all $R < r_{\min}$ ($0 < r_{\min} \le 1/8$), then taking $\rho := \min(r_{\min}, \kappa/32)$ gives*
   $$
   \frac{\kappa}{8}\log\frac{\min(r_{\min}, \kappa/32)}{\varepsilon} \ \le\ \frac32 + 11 K A_S + 57 A_V.
   $$
2. *(Small-radius variation control)* *More generally, if $\sup_{0 < \rho \le \rho_0} \rho\,\sigma((0,\rho]) \le C_* (1 + A_V)$ for some $\rho_0 \in (\varepsilon, \min(1/8, \kappa/32)]$, then taking $\rho = \rho_0$ gives $K A_S + A_V \ge c_{\kappa, C_*}\log(\rho_0/\varepsilon) - C_0$.*

*Proof.* Apply Theorem 3.1 to the pullback via $X_1^{-1}$ of the scale-$\varepsilon$ matching of `refs/discrete-model-notes.md` Theorem 2.1 Step 1 ($\delta = 0$, mass $> \kappa/8$, $d(u,v) \ge \kappa/16 \ge 2\rho$, $d(X_1 u, X_1 v) < \varepsilon$), noting $\int_{(0,\rho)}(\rho - R)\,d\sigma(R) \le \rho\,\sigma((0,\rho])$. $\square$

---

### 3.2 Complete Resolution of Suggested Direction #2: A Positive $5$-Piece Grid Decomposition vs. a Rigorous No-Go Theorem for Shears + Small Regions [PROVED]

Suggested Direction #2 of `brief.md` proposes: *"A decomposition of a general smooth field into a bounded number of pieces, each a shear or a field supported in small regions, whose costs add up to at most a constant times the original cost."*
We prove two complementary theorems that completely settle what is true and what is false here:
- **Proposition 3.3 (Positive $9$-piece divergence-free Whitney/grid decomposition; $4$ pieces for even $N$):** Every smooth mean-zero divergence-free field $b$ on $\mathbb T^2$ decomposes at any grid scale $\rho = 1/N$ ($N\ge 4$) into **one** smooth scale-$\rho$ skeleton field $B_\rho$ plus **$9$** smooth divergence-free fields $v^{(1)},\dots,v^{(9)}$ ($4$ when $N$ is even), each supported in a union of **pairwise disjoint** squares of side $2\rho$, with total $L^1$ cost $\le C\|D_x b\|_{L^1(\mathbb T^2)}$.
- **Theorem 3.4 (Rigorous No-Go Theorem for Suggested Direction #2):** One **cannot** replace the smooth skeleton $B_\rho$ by a bounded number $K$ of periodic shears as $\rho \to 0$: there exists a single fixed smooth circular vortex $b \in C^\infty(\mathbb T^2;\mathbb R^2)$ ($\operatorname{div} b = 0$) such that for **every** $K \ge 1$ and $C_1 > 0$, once $\rho < \rho_*(K, C_1)$, $b$ admits **no** decomposition $b = \bar v + \sum_{m=1}^K b_m^{\mathrm{shear}} + \sum_{\beta=1}^M v^{(\beta)}$ (even for arbitrarily large $M$) where each $v^{(\beta)}$ is supported in pairwise disjoint open sets of torus diameter $\le \rho$ and $\sum_{\beta=1}^M \|D_x v^{(\beta)}\|_{L^1(\mathbb T^2)} \le C_1 \|D_x b\|_{L^1(\mathbb T^2)}$.

**Proposition 3.3 (Divergence-free grid decomposition at scale $\rho$).** *There is an absolute constant $C > 0$ such that for every integer $N \ge 4$ ($\rho := 1/N$) and every smooth divergence-free vector field $b$ on $\mathbb T^2$ with $\int_{\mathbb T^2} b(z)\,dz = 0$, setting $M_0 := 4$ if $N$ is even and $M_0 := 9$ if $N$ is odd, there exist $M_0 + 1$ smooth divergence-free vector fields $B_\rho, v^{(1)}, \dots, v^{(M_0)}$ on $\mathbb T^2$ such that $b = B_\rho + \sum_{\alpha=1}^{M_0} v^{(\alpha)}$ and:*
1. *For each $\alpha\in\{1,\dots,M_0\}$, $v^{(\alpha)}$ is compactly supported in a union of **pairwise disjoint** open squares $Q_j^* \subset \mathbb T^2$ of side $2\rho$, with $\sum_{\alpha=1}^{M_0} \|D_x v^{(\alpha)}\|_{L^1(\mathbb T^2)} \le C\|D_x b\|_{L^1(\mathbb T^2)}$ and $\sum_{\alpha=1}^{M_0} \|v^{(\alpha)}\|_{L^1(\mathbb T^2)} \le C\rho\|D_x b\|_{L^1(\mathbb T^2)}$.*
2. *$\|D_x B_\rho\|_{L^1(\mathbb T^2)} \le C\|D_x b\|_{L^1(\mathbb T^2)}$ and $\|D_x B_\rho\|_{L^\infty(\mathbb T^2)} \le \frac{C}{\rho^2}\|D_x b\|_{L^1(\mathbb T^2)}$.*

*Proof.* Write $b = \nabla^\perp\psi$ for the unique smooth mean-zero stream function $\psi$ on $\mathbb T^2$, so $|D^2\psi|_F = |D_x b|_F$. Fix a smooth 1D cutoff $\chi \in C_c^\infty((-1, 1))$ such that $\chi \ge 0$ and $\sum_{n\in\mathbb Z}\chi(s - n) \equiv 1$ on $\mathbb R$ (e.g. $\mathbf 1_{[-1/2,1/2]} * \rho_{1/4}$). For each grid index $j = (j_1, j_2)\in\{0,\dots,N-1\}^2$, set $c_j := (\frac{j_1 + 1/2}{N}, \frac{j_2 + 1/2}{N})$, let $Q_j^* := c_j + (-\rho, \rho)^2 \subset \mathbb T^2$ (injectively embedded since $2\rho \le 1/2$), and define $\eta_j(z) := \chi(\frac{z_1 - c_{j,1}}{\rho})\chi(\frac{z_2 - c_{j,2}}{\rho})$ (periodized on $\mathbb T^2$), so $\operatorname{supp}(\eta_j)\subset Q_j^*$, $\sum_j \eta_j \equiv 1$, $\|\nabla\eta_j\|_\infty \le C_0/\rho$, and $\|D^2\eta_j\|_\infty \le C_0/\rho^2$.
On each lifted square $\widehat Q_j^*$ of side $2\rho$, define the affine Taylor average $L_j(\hat z) := \bar\psi_j + \bar g_j\cdot(\hat z - \hat c_j)$, where $\bar g_j := \fint_{\widehat Q_j^*}\nabla\psi$ and $\bar\psi_j := \fint_{\widehat Q_j^*}\psi$. By the 2D Poincaré inequality on $\widehat Q_j^*$, $\|\nabla(\psi - L_j)\|_{L^1(Q_j^*)} \le C_1\rho\|D^2\psi\|_{L^1(Q_j^*)}$ and $\|\psi - L_j\|_{L^1(Q_j^*)} \le C_1\rho^2\|D^2\psi\|_{L^1(Q_j^*)}$.
Set $w_j := \nabla^\perp(\eta_j(\psi - L_j))$, supported in $Q_j^*$. By the product rule, $\|D_x w_j\|_{L^1(Q_j^*)} = \|D^2(\eta_j(\psi - L_j))\|_{L^1(Q_j^*)} \le C_2\|D^2\psi\|_{L^1(Q_j^*)}$, and integrating $\partial_1 w_j$ across horizontal chords of $Q_j^*$ gives $\|w_j\|_{L^1(Q_j^*)} \le 2\rho\|D_x w_j\|_{L^1(Q_j^*)}$.
Notice that $Q_j^*$ and $Q_{j'}^*$ ($j \ne j'$) intersect on $\mathbb T^2$ if and only if $\operatorname{dist}_{\mathbb Z/N\mathbb Z}(j_1, j'_1) \le 1$ and $\operatorname{dist}_{\mathbb Z/N\mathbb Z}(j_2, j'_2) \le 1$. Let $\kappa : \mathbb Z/N\mathbb Z \to \{0, \dots, q_0-1\}$ be a proper coloring of the $N$-cycle ($q_0 = 2$ via $j_1\bmod 2$ when $N$ is even; $q_0 = 3$ via $j_1\bmod 2$ on $\{0,\dots,N-2\}$ and $2$ at $N-1$ when $N\ge 5$ is odd). Grouping $j = (j_1,j_2)$ into the $M_0 = q_0^2 \in \{4, 9\}$ classes $\mathcal F_\alpha$ indexed by $(\kappa(j_1), \kappa(j_2))$ ensures that $\{Q_j^* : j\in\mathcal F_\alpha\}$ are pairwise disjoint for each $\alpha$, and setting $v^{(\alpha)} := \sum_{j\in\mathcal F_\alpha} w_j$ gives (1) since $\sum_j \mathbf 1_{Q_j^*} \equiv 4$.
Finally, set $\Psi_\rho := \psi - \sum_j \eta_j(\psi - L_j) = \sum_j \eta_j L_j$ and $B_\rho := \nabla^\perp\Psi_\rho = b - \sum_\alpha v^{(\alpha)}$. Clearly $\|D_x B_\rho\|_{L^1} \le (1 + 4 C_2)\|D_x b\|_{L^1}$. For any $z\in Q_{j_0}^*$, since $\sum_j \eta_j \equiv 1$ and $D^2 L_{j_0} \equiv 0$, we have $D^2\Psi_\rho(z) = \sum_{j : z\in Q_j^*} D^2(\eta_j(L_j - L_{j_0}))$. Every $Q_j^*$ containing $z$ lies inside $\widetilde Q_{j_0} := \hat c_{j_0} + (-3\rho, 3\rho)^2$ (using $N\ge 4$), where Poincaré gives $|\bar g_j - \bar g_{j_0}| \le \frac{C_3}{\rho}\|D^2\psi\|_{L^1(\widetilde Q_{j_0})}$ and $|L_j(\hat z) - L_{j_0}(\hat z)| \le C_3\|D^2\psi\|_{L^1(\widetilde Q_{j_0})}$, hence $|D_x B_\rho(z)|_F = |D^2\Psi_\rho(z)|_F \le \frac{C_4}{\rho^2}\|D_x b\|_{L^1(\mathbb T^2)}$. $\square$

**Theorem 3.4 (No-Go Theorem refuting bounded-count shear + small-region decompositions).** *There exists a smooth circular vortex $b \in C^\infty(\mathbb T^2;\mathbb R^2)$ ($\operatorname{div} b = 0$, supported in $B_{1/4}(0)$) with the following property. For every integer $K \ge 1$ and every $C_1 > 0$, there exists $\rho_* = \rho_*(K, C_1) > 0$ such that for every $0 < \rho < \rho_*$, $b$ **cannot** be written in the form*
$$
b \ =\ \bar v \ +\ \sum_{m=1}^K b_m^{\mathrm{shear}} \ +\ \sum_{\beta=1}^M v^{(\beta)},
\tag{3.3}
$$
*where $M \ge 1$ is **any** integer, $\bar v\in\mathbb R^2$, each $b_m^{\mathrm{shear}}(z) = e_m G_m(k_m\cdot z)$ is a smooth (or $L^1$) periodic shear along a primitive vector $k_m\in\mathbb Z^2\setminus\{0\}$, and each $v^{(\beta)} \in C^\infty(\mathbb T^2;\mathbb R^2)$ vanishes outside a union of pairwise disjoint open sets $\Omega_{\beta,j}\subset\mathbb T^2$ of torus diameter $\operatorname{diam}_d(\Omega_{\beta,j}) \le \rho$ satisfying*
$$
\sum_{\beta=1}^M \|D_x v^{(\beta)}\|_{L^1(\mathbb T^2)} \ \le\ C_1\,\|D_x b\|_{L^1(\mathbb T^2)}.
$$

*Proof.*
1. *Construction of $b$:* Let $\psi_0 \in C_c^\infty(B_{1/4}(0))$ on $\mathbb R^2$ be radial, nonnegative, and not identically zero. Its $\mathbb R^2$-Fourier transform is $\widehat{\psi_0}(\xi) = \int_{B_{1/4}(0)} \psi_0(y)\cos(2\pi|\xi| y_1)\,dy = H(|\xi|^2)$, where
   $$
   H(w) \ :=\ \sum_{n=0}^\infty \frac{(-4\pi^2 w)^n}{(2n)!}\int_{B_{1/4}(0)} y_1^{2n}\psi_0(y)\,dy
   $$
   is an entire holomorphic function on $\mathbb C$ (since $|y_1|<1/4$) with $H(0) = \int\psi_0 > 0$. Because $H \not\equiv 0$ is entire, its positive real zero set $Z_+ := \{s > 0 : H(s) = 0\}$ is at most countable. For each integer $r \ge 1$, $\{\alpha \in (1/2, 1) : \alpha^2(1 + r^2) \in Z_+\}$ is countable, so the union over all $r \ge 1$ is countable; choose $\alpha_* \in (1/2, 1)$ outside this union. Set $\psi(y) := \psi_0(y/\alpha_*) \in C_c^\infty(B_{\alpha_*/4}(0)) \subset C_c^\infty(B_{1/4}(0))$, periodize $\psi$ to $\mathbb T^2$, and define the smooth circular vortex $b := \nabla^\perp\psi \in C^\infty(\mathbb T^2;\mathbb R^2)$ ($\|D_x b\|_{L^1(\mathbb T^2)} > 0$). For every integer $r \ge 1$, putting $\xi_r := (1, r) \in \mathbb Z^2$, the $\mathbb T^2$-Fourier coefficient of $b$ at $\xi_r$ is
   $$
   \widehat b(\xi_r) \ =\ 2\pi i\,(-r, 1)\,\widehat\psi(\xi_r) \ =\ 2\pi i\,(-r, 1)\,\alpha_*^2 H\big(\alpha_*^2(1 + r^2)\big) \ \ne\ 0.
   $$
2. *Poincaré bound on small-diameter pieces:* Suppose (3.3) holds for some $\rho \in (0, 1/8)$. Fix $\beta\in\{1,\dots,M\}$ and a nonempty component $\Omega_{\beta,j}$ with $\operatorname{diam}_d(\Omega_{\beta,j}) \le \rho < 1/8$. Picking $z_0\in\Omega_{\beta,j}$, we have $\Omega_{\beta,j} \subset B_\rho(z_0)$, which lifts isometrically to $\widehat\Omega_{\beta,j} \subset B_\rho(\hat z_0) \subset \mathbb R^2$. Extending $v^{(\beta)}|_{\Omega_{\beta,j}}$ by $0$ outside $\widehat\Omega_{\beta,j}$ gives a $W^{1,1}$ function on $B_\rho(\hat z_0)$ vanishing outside $\widehat\Omega_{\beta,j}$; integrating $\partial_1 v^{(\beta)}$ from both endpoints of each horizontal chord of $B_\rho(\hat z_0)$ (length $\le 2\rho$) yields $2|v^{(\beta)}(y_1, y_2)| \le \int_{\{s : |s - \hat z_{0,1}| < \rho\}} |\partial_1 v^{(\beta)}(s, y_2)|\,ds$, and integrating over $(y_1, y_2)\in B_\rho(\hat z_0)$ gives $\|v^{(\beta)}\|_{L^1(\Omega_{\beta,j})} \le \rho\,\|\partial_1 v^{(\beta)}\|_{L^1(\Omega_{\beta,j})} \le \rho\,\|D_x v^{(\beta)}\|_{L^1(\Omega_{\beta,j})}$. Summing over $j$ and $\beta$ gives
   $$
   \left\|\sum_{\beta=1}^M v^{(\beta)}\right\|_{L^1(\mathbb T^2)} \ \le\ \rho \sum_{\beta=1}^M \|D_x v^{(\beta)}\|_{L^1(\mathbb T^2)} \ \le\ \rho\,C_1\,\|D_x b\|_{L^1(\mathbb T^2)}.
   $$
3. *Fourier pigeonhole contradiction:* The $K + 1$ lattice vectors $\xi_1 = (1,1), \xi_2 = (1,2), \dots, \xi_{K+1} = (1, K+1)$ are pairwise non-collinear over $\mathbb R$, whereas each periodic shear $b_m^{\mathrm{shear}}(z) = e_m G_m(k_m\cdot z)$ has Fourier support contained in the single line $\mathbb Z k_m$, and $\widehat{\bar v}(\xi_r) = 0$. By the pigeonhole principle, there exists $r^* \in \{1,\dots,K+1\}$ such that $\xi_{r^*} \notin \bigcup_{m=1}^K \mathbb Z k_m$, so $\widehat{b_m^{\mathrm{shear}}}(\xi_{r^*}) = 0$ for every $m = 1,\dots,K$. Taking the $\xi_{r^*}$-th Fourier coefficient of (3.3) yields
   $$
   0 \ <\ \min_{1\le r\le K+1} |\widehat b(\xi_r)| \ \le\ |\widehat b(\xi_{r^*})| \ =\ \left|\widehat{\sum_{\beta=1}^M v^{(\beta)}}(\xi_{r^*})\right| \ \le\ \left\|\sum_{\beta=1}^M v^{(\beta)}\right\|_{L^1(\mathbb T^2)} \ \le\ \rho\,C_1\,\|D_x b\|_{L^1(\mathbb T^2)},
   $$
   which is impossible whenever $\rho < \rho_*(K, C_1) := \frac{\min_{1\le r\le K+1}|\widehat b(\xi_r)|}{C_1 \|D_x b\|_{L^1(\mathbb T^2)}}$. $\square$

*(Quantitative rate remark [HEURISTIC]: Applying the same Fourier annulus test on $N \le |\xi| \le 2N$ with $N \asymp K$ to a smoothed cone vortex $b_\delta(z) = \chi(|z|)\frac{J z}{\sqrt{|z|^2+\delta^2}}$ ($|\widehat{b_\delta}(\xi)|\asymp|\xi|^{-2}$) or smoothed disk vortex $q_{0,1/4}$ ($|\widehat{q_{0,1/4}}(\xi)|\asymp|\xi|^{-3/2}$ on most directions) shows that $K$ must grow as a negative power of $\rho$, specifically $K \gtrsim (\rho C_1)^{-2/3}$, as $\rho\downarrow 0$.)*

---

### 3.3 Numerical Verification of Theorem 3.1 and Theorem 3.4 [NUMERICAL]

Verified in `scripts/verify_vortex_cooperman_and_nogo.c` (`clang -O2 -lm`):
1. **Elementary disk vortex Cooperman bound ($I_R(\rho) \le 253 + 4\pi(\rho/R - 1)_+$):** Tested across all $16$ pairs $(R, \rho) \in \{0.20, 0.10, 0.04, 0.01\} \times \{0.15, 0.08, 0.04, 0.02\}$ on $80^4$ grid quadrature points; the maximum ratio $\mathrm{avg}/(253 + 4\pi(\rho/R - 1)_+)$ was $0.0005 \le 1$.
2. **Nonvanishing Fourier modes $\widehat b(1, r)$ of a smooth circular vortex:** For $\psi(z) = \exp(-0.05/(0.24^2 - |z|^2))\mathbf 1_{|z|<0.24}$ ($b = \nabla^\perp\psi$), $\|D_x b\|_{L^1} = 9.0167$ and $\min_{1\le r\le 10}|\widehat b(1,r)| = 1.019\times 10^{-2} > 0$, directly giving $\rho_*(9, C_1) > 1.13\times 10^{-3} / C_1$.

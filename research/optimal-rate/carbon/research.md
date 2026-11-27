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
- **Theorem 2.4:** The sharp $\Omega(L/\log L)$ lower bound for arbitrary compositions of smooth circular vortices, smooth elliptic vortices (with smooth radial profile, comparable to the obstruction vortices of `refs/elliptic-vortex-approximation.pdf`), convex bi-Lipschitz turns, and $m$-phase rational shears — with **zero** $\operatorname{Lip}_d$ dependence on the vortices.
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

## 3. Continuous-Time Moving Circular Vortices + Simultaneous $K$-Shears, and Single-Scale Decomposition vs. No-Go Theorem (2026-11-26 14:26 EST; heading revised 15:15 EST)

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

### 3.2 Single-Scale Grid Decomposition vs. a No-Go Theorem for Bounded-Count Shears + Single-Scale Small Regions [PROVED]

*(Heading and scope note revised 2026-11-26 15:15 EST per `referee.md` Entry 1, item 12.)*
Suggested Direction #2 of `brief.md` proposes: *"A decomposition of a general smooth field into a bounded number of pieces, each a shear or a field supported in small regions, whose costs add up to at most a constant times the original cost."*
At a single spatial scale $\rho > 0$, we establish both a positive grid decomposition with a smooth skeleton and a no-go theorem ruling out replacing that skeleton by a bounded number $K$ of periodic shears as $\rho \to 0$ (this single-scale no-go theorem does not exclude multiscale decompositions across regions of many different sizes, or decompositions in which $K = K(\rho)$ grows as $\rho\to 0$):
- **Proposition 3.3 (Positive $9$-piece divergence-free grid decomposition at scale $\rho$; $4$ pieces for even $N$):** Every smooth mean-zero divergence-free field $b$ on $\mathbb T^2$ decomposes at any grid scale $\rho = 1/N$ ($N\ge 4$) into **one** smooth scale-$\rho$ skeleton field $B_\rho$ plus **$9$** smooth divergence-free fields $v^{(1)},\dots,v^{(9)}$ ($4$ when $N$ is even), each supported in a union of **pairwise disjoint** squares of side $2\rho$, with total $L^1$ cost $\le C\|D_x b\|_{L^1(\mathbb T^2)}$.
- **Theorem 3.4 (No-Go Theorem for bounded-count shears + single-scale small-diameter pieces):** One **cannot** replace the smooth skeleton $B_\rho$ by a fixed number $K$ of periodic shears as $\rho \to 0$: there exists a single fixed smooth circular vortex $b \in C^\infty(\mathbb T^2;\mathbb R^2)$ ($\operatorname{div} b = 0$) such that for **every** $K \ge 1$ and $C_1 > 0$, once $\rho < \rho_*(K, C_1)$, $b$ admits **no** decomposition $b = \bar v + \sum_{m=1}^K b_m^{\mathrm{shear}} + \sum_{\beta=1}^M v^{(\beta)}$ (even for arbitrarily large $M$) where each $v^{(\beta)}$ is supported in pairwise disjoint open sets of torus diameter $\le \rho$ and $\sum_{\beta=1}^M \|D_x v^{(\beta)}\|_{L^1(\mathbb T^2)} \le C_1 \|D_x b\|_{L^1(\mathbb T^2)}$.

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

---

### 3.3 Numerical Verification of Theorem 3.1 and Theorem 3.4 [NUMERICAL]

Verified in `scripts/verify_vortex_cooperman_and_nogo.c` (`clang -O2 -lm`):
1. **Elementary disk vortex Cooperman bound ($I_R(\rho) \le 253 + 4\pi(\rho/R - 1)_+$):** Tested across all $16$ pairs $(R, \rho) \in \{0.20, 0.10, 0.04, 0.01\} \times \{0.15, 0.08, 0.04, 0.02\}$ on $80^4$ grid quadrature points; the maximum ratio $\mathrm{avg}/(253 + 4\pi(\rho/R - 1)_+)$ was $0.0005 \le 1$.
2. **Nonvanishing Fourier modes $\widehat b(1, r)$ of a smooth circular vortex:** For $\psi(z) = \exp(-0.05/(0.24^2 - |z|^2))\mathbf 1_{|z|<0.24}$ ($b = \nabla^\perp\psi$), $\|D_x b\|_{L^1} = 9.0167$ and $\min_{1\le r\le 10}|\widehat b(1,r)| = 1.019\times 10^{-2} > 0$, directly giving $\rho_*(9, C_1) > 1.13\times 10^{-3} / C_1$.

---

### 3.4 Quantitative Rate Remark on Theorem 3.4 [HEURISTIC]

Applying the same Fourier annulus test on $N \le |\xi| \le 2N$ with $N \asymp K$ to a smoothed cone vortex $b_\delta(z) = \chi(|z|)\frac{J z}{\sqrt{|z|^2+\delta^2}}$ ($|\widehat{b_\delta}(\xi)|\asymp|\xi|^{-2}$) or smoothed disk vortex $q_{0,1/4}$ ($|\widehat{q_{0,1/4}}(\xi)|\asymp|\xi|^{-3/2}$ on most directions) indicates that $K$ must grow as a negative power of $\rho$, specifically $K \gtrsim (\rho C_1)^{-2/3}$, as $\rho\downarrow 0$.

---

## 4. Aspect-Ratio-Free Pure-Cost Bounds for Parallel Smooth Elliptic Vortices and Universal Bounds for Smooth Convex-Gauge Vortices (2026-11-26 15:15 EST)

In §2.1, Lemma 2.2 established a radius- and area-free pair-stretching bound $45 c_0(1 + \log^+(1/c_0))$ for parallel smooth circular vortices, whereas Lemma 2.3 for smooth elliptic vortices still carried an area/diameter term $+ 9 D^2$ and covered only quadratic gauges ($p=1$). Meanwhile, the smooth rectangle half-turns and quarter-turns in Lemma 4 of `refs/sweeping-parallel-bands.tex` and §1 of `refs/preparing-a-set-of-finite-perimeter.pdf` are realized by $\ell^{2p}$-gauge convex stream functions $H_p(z) = \frac12\|z\|_{2p}^2$ conjugated by diagonal $SL_2(\mathbb R)$ maps, whose inverse Lipschitz constant blows up as $p\to\infty$ and collar width $\to 0$.

We now prove:
1. **Lemma 4.1 & Theorem 4.3:** Parallel families of smooth elliptic vortices on pairwise disjoint ellipses of **arbitrary eccentricities $\lambda_q \ge 1$, orientations, and sizes ($D_q \le 1/2$)** satisfy the **pure $L^1$-cost bound** $120 c_0(1 + \log^+(1/c_0))$ (with **zero** $+ D_q^2$ penalty and **zero** $\lambda_q$-dependence), upgrading Theorem 2.5 to include arbitrary-eccentricity elliptic vortices with smooth radial profile (comparable to the obstruction vortices of `refs/elliptic-vortex-approximation.pdf`).
2. **Lemma 4.2 & Theorem 4.4:** Arbitrary smooth centrally symmetric **convex-gauge vortices** (for *any* centrally symmetric convex body $K\subset\mathbb R^2$ of diameter $D \le 1/2$ with smooth Minkowski gauge $N_K$) satisfy $\le 15 D^2 + 5630\,\operatorname{cost}(b)$ with constants completely independent of the shape of $K$, its aspect ratio, and $\operatorname{Lip}_d(\Psi)$ — extending Theorem 2.4 directly to the smooth flows of `refs/sweeping-parallel-bands.tex` uniformly in $p \ge 1$ and exceptional area $\gamma > 0$.

---

### 4.1 Pure-Cost Elliptic Vortex Lemma and Universal Convex-Gauge Vortex Lemma [PROVED]

**Lemma 4.1 (Dual pair-stretching bounds for parallel smooth elliptic vortices at arbitrary aspect ratios).** *Let $b(t,z) = \sum_{q=1}^M b_q(t,z)$, where $b_q$ ($q=1,\dots,M$) are smooth elliptic vortices supported in **pairwise disjoint** open ellipses $E_q \subset \mathbb T^2$ whose Euclidean lifts $\widehat E_q = \hat c_q + P_q(B_{R_q}(0)) \subset \mathbb R^2$ ($P_q \in SL_2(\mathbb R)$, $\lambda_q := \|P_q\|_{\mathrm{op}} \ge 1$, $R_q > 0$) have Euclidean diameters $D_q := 2\lambda_q R_q \le 1/2$. Let $\Phi$ be the time-one map of $b$, $\Psi := \Phi^{-1}$, $c_q^* := \operatorname{cost}(b_q)$, and $c_0 := \operatorname{cost}(b) = \sum_{q=1}^M c_q^* > 0$. Then for every $\varepsilon \ge 0$ and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le \mathrm{Leb}$,*
$$
\iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(\Psi u, \Psi v)}{d_\varepsilon(u, v)}\,d\pi(u, v)
\ \le\ \min\left\{\,\sum_{q=1}^M \big(2 D_q^2 + 56\,c_q^*\big),\quad 120\,c_0\left(1 + \log^+\frac{1}{c_0}\right)\,\right\},
$$
*with constants completely independent of $M$, $\varepsilon$, the diameters $D_q$, the aspect ratios $\lambda_q$, and $\operatorname{Lip}_d(\Psi)$.*

*Proof.* It suffices to treat $\varepsilon = 0$. By the cost lower bound established in the proof of Lemma 2.3, for each $q\in\{1,\dots,M\}$, putting $\Theta_q(r) := \int_0^1 \Omega_q(t,r)\,dt$ (smooth on $(0,R_q]$, vanishing near $R_q$) and $A_{V,q} := \int_0^{R_q} r^2 |\Theta'_q(r)|\,dr$, we have
$$
c_q^* \ \ge\ \frac{\pi}{2}\,\lambda_q^2 A_{V,q}.
\tag{4.1}
$$
On $(0, R_q)$, define $d\mu_q(\rho) := 2\pi\rho\,d\rho$ and $d\tilde\nu_q(\rho) := \lambda_q^2 \rho^2 |\Theta'_q(\rho)|\,d\rho$ (so $\tilde\nu_q((0,R_q)) = \lambda_q^2 A_{V,q} \le \frac{2}{\pi} c_q^*$), let $M_+\tilde\nu_q$ be as in Lemma 2.1, and set for $z\in E_q$ ($r := |P_q^{-1}(\hat z - \hat c_q)| \in (0, R_q)$)
$$
\tilde g_q(z) \ :=\ \log\big(1 + 6\pi\,M_+\tilde\nu_q(r)\big) + 2\lambda_q^2 \int_r^{R_q} |\Theta'_q(\rho)|\,d\rho, \qquad \widetilde G_V(z) \ :=\ \sum_{q=1}^M \mathbf 1_{E_q}(z)\,\tilde g_q(z).
$$
Notice that for every $\theta\in\mathbb R$, writing $e^{-\theta J} = I + (\cos\theta - 1)I - (\sin\theta)J$ and using $|\cos\theta - 1| = 2\sin^2(\theta/2) \le |\theta|$, $|\sin\theta| \le |\theta|$, $\|P_q J P_q^{-1}\|_{\mathrm{op}} = \lambda_q^2$, and $\lambda_q \ge 1$ gives
$$
\big\|P_q e^{-\theta J} P_q^{-1}\big\|_{\mathrm{op}} \ \le\ 1 + |\theta| + \lambda_q^2 |\theta| \ \le\ 1 + 2\lambda_q^2 |\theta|.
\tag{4.2}
$$
We verify $\log^+\frac{d(\Psi u,\Psi v)}{d(u,v)} \le \widetilde G_V(u) + \widetilde G_V(v)$ for all $u\ne v$ with $u,v\notin\{c_1,\dots,c_M\}$:
- *Both $u,v \notin \bigcup_{q=1}^M E_q$:* $\Psi u = u$, $\Psi v = v$, so $\log^+ = 0$.
- *Interior pairs ($u,v \in E_q$ for the same $q$):* By symmetry assume $0 < r_1 := |\tilde u| \le r_2 := |\tilde v| < R_q$, where $\tilde u = P_q^{-1}(\hat u - \hat c_q)$ and $\tilde v = P_q^{-1}(\hat v - \hat c_q)$. Since $D_q \le 1/2$, $d(u,v) = |P_q(\tilde u - \tilde v)| \ge \lambda_q^{-1}|\tilde u - \tilde v| \ge \lambda_q^{-1}(r_2 - r_1)$.
  - If $r_2 = r_1$: $\widehat{\Psi u} - \widehat{\Psi v} = P_q e^{-\Theta_q(r_1)J}(\tilde u - \tilde v)$, so by (4.2), $\frac{d(\Psi u,\Psi v)}{d(u,v)} \le 1 + 2\lambda_q^2|\Theta_q(r_1)|$, giving $\log^+\frac{d(\Psi u,\Psi v)}{d(u,v)} \le 2\lambda_q^2|\Theta_q(r_1)| \le 2\lambda_q^2\int_{r_1}^{R_q}|\Theta'_q(\rho)|\,d\rho \le \tilde g_q(u)$.
  - If $r_1 < r_2 \le 2 r_1$: writing $\widehat{\Psi u} - \widehat{\Psi v} = P_q e^{-\Theta_q(r_1)J}(\tilde u - \tilde v) + P_q(e^{-\Theta_q(r_1)J} - e^{-\Theta_q(r_2)J})\tilde v$, (4.2) and $|P_q(e^{-\Theta_q(r_1)J} - e^{-\Theta_q(r_2)J})\tilde v| \le \lambda_q r_2 \int_{r_1}^{r_2}|\Theta'_q(\rho)|\,d\rho$ give, with $\delta := r_2 - r_1 \le r_1$,
    $$
    \frac{d(\Psi u,\Psi v)}{d(u,v)} \ \le\ \big(1 + 2\lambda_q^2|\Theta_q(r_1)|\big) + \frac{\lambda_q^2 r_2}{r_2 - r_1}\int_{r_1}^{r_2}|\Theta'_q(\rho)|\,d\rho \ \le\ \big(1 + 2\lambda_q^2|\Theta_q(r_1)|\big)\big(1 + 6\pi M_+\tilde\nu_q(r_1)\big),
    $$
    using $A + B \le A(1+B)$ for $A \ge 1, B \ge 0$; taking $\log$ gives $\le \tilde g_q(u)$.
  - If $r_2 > 2 r_1$: here $d(u,v) \ge \lambda_q^{-1}(r_2 - r_1) > \lambda_q^{-1} r_1$. Expanding around $\Theta_q(r_2)$ as $\widehat{\Psi u} - \widehat{\Psi v} = P_q e^{-\Theta_q(r_2)J}(\tilde u - \tilde v) + P_q(e^{-\Theta_q(r_1)J} - e^{-\Theta_q(r_2)J})\tilde u$ gives
    $$
    \frac{d(\Psi u,\Psi v)}{d(u,v)} \ \le\ \big(1 + 2\lambda_q^2|\Theta_q(r_2)|\big) + \lambda_q^2\int_{r_1}^{R_q}|\Theta'_q(\rho)|\,d\rho \ \le\ \big(1 + 2\lambda_q^2|\Theta_q(r_2)|\big)\left(1 + \lambda_q^2\int_{r_1}^{R_q}|\Theta'_q(\rho)|\,d\rho\right),
    $$
    whose logarithm is bounded by $2\lambda_q^2|\Theta_q(r_2)| + \lambda_q^2\int_{r_1}^{R_q}|\Theta'_q(\rho)|\,d\rho \le \tilde g_q(v) + \tilde g_q(u)$.
- *Crossing pairs ($u\in E_q$ and $v\notin \bigcup_{q'} E_{q'}$, or symmetric):* Lift $u$ to $\hat u \in \widehat E_q$ and lift $v$ to $\hat v \in \mathbb R^2$ with $|\hat u - \hat v| = d(u,v)$. Since $v\notin E_q$, $\hat v \notin \widehat E_q$, so $|P_q^{-1}(\hat v - \hat c_q)| \ge R_q$ and $d(u,v) \ge \lambda_q^{-1}(R_q - r_1)$. Meanwhile $\Psi v = v$ and $d(\Psi u, u) \le |P_q(e^{-\Theta_q(r_1)J} - I)\tilde u| \le \lambda_q r_1 \int_{r_1}^{R_q}|\Theta'_q(\rho)|\,d\rho$. Thus $\frac{d(\Psi u,\Psi v)}{d(u,v)} \le 1 + \frac{\lambda_q^2 r_1}{R_q - r_1}\int_{r_1}^{R_q}|\Theta'_q(\rho)|\,d\rho$, which is bounded by $1 + 6\pi M_+\tilde\nu_q(r_1)$ when $R_q \le 2 r_1$ (using $\Theta'_q \equiv 0$ near $R_q$) and by $1 + \lambda_q^2\int_{r_1}^{R_q}|\Theta'_q(\rho)|\,d\rho$ when $R_q > 2 r_1$; hence $\log^+ \le \tilde g_q(u)$.
- *Pairs in distinct ellipses ($u\in E_q$, $v\in E_{q'}$ with $q\ne q'$):* Lift $u,v$ to $\hat u,\hat v\in\mathbb R^2$ with $|\hat u - \hat v| = d(u,v)$, lying in disjoint open lifted ellipses $\widehat E'_q$ and $\widehat E'_{q'}$. Setting $t_1 := \sup\{t\in[0,1] : (1-t)\hat u + t\hat v \in \widehat E'_q\}$ and $t_2 := \inf\{t\in[t_1,1] : (1-t)\hat u + t\hat v \in \widehat E'_{q'}\}$, we have $0 < t_1 \le t_2 < 1$, $\hat w_q := (1-t_1)\hat u + t_1\hat v \in \partial\widehat E'_q$, and $\hat w_{q'} := (1-t_2)\hat u + t_2\hat v \in \partial\widehat E'_{q'}$, so $d(u,v) \ge |\hat u - \hat w_q| + |\hat w_{q'} - \hat v| \ge \lambda_q^{-1}(R_q - r_1) + \lambda_{q'}^{-1}(R_{q'} - r'_1)$. Hence $\log^+\frac{d(\Psi u,\Psi v)}{d(u,v)} \le \log(1 + \frac{d(\Psi u, u)}{\lambda_q^{-1}(R_q - r_1)}) + \log(1 + \frac{d(\Psi v, v)}{\lambda_{q'}^{-1}(R_{q'} - r'_1)}) \le \tilde g_q(u) + \tilde g_{q'}(v)$.

Finally, since $\det P_q = 1$, $z \mapsto P_q^{-1}(\hat z - \hat c_q)$ pushes $\mathrm{Leb}(E_q)$ to $\mathrm{Leb}(B_{R_q}(0))$ (so $|E_q| = \pi R_q^2 \le \frac{\pi}{4} D_q^2$ and $\sum_{q=1}^M \pi R_q^2 \le 1$). Integrating against $\pi$ ($\pi_1, \pi_2 \le \mathrm{Leb}$) gives $\mathrm{LHS} \le 2\sum_{q=1}^M \int_{B_{R_q}(0)} \tilde g_q\,d\tilde w$. Note $2\int_{B_{R_q}(0)} 2\lambda_q^2(\int_r^{R_q}|\Theta'_q(\rho)|\,d\rho)\,d\tilde w = 4\pi\lambda_q^2 A_{V,q}$. Applying Lemma 2.1 exactly as in Step 3 of Lemma 2.2:
1. *Per-ellipse bound:* $2\int_{B_{R_q}(0)}\tilde g_q \le 2\pi R_q^2 + 28\pi\lambda_q^2 A_{V,q} \le \frac{\pi}{2} D_q^2 + 56\,c_q^* < 2 D_q^2 + 56\,c_q^*$ by (4.1).
2. *Joint pure-cost bound:* Put $\widetilde A_V := \sum_{q=1}^M \lambda_q^2 A_{V,q} \le \frac{2}{\pi} c_0$ and $u := 12\pi\widetilde A_V \le 24 c_0$. Splitting at $\lambda_0 := 2\widetilde A_V$ gives
   $$
   2\int_{\mathbb T^2}\widetilde G_V(z)\,dz \ \le\ 2\log(1+u) + 2u\log\!\left(1+\frac{1}{u}\right) + \frac{u}{3} \ <\ u\left(5 + 2\log^+\frac{1}{u}\right) \ \le\ 24\,c_0\left(5 + 2\log^+\frac{1}{24\,c_0}\right) \ \le\ 120\,c_0\left(1 + \log^+\frac{1}{c_0}\right),
   $$
   using monotonicity of $u\mapsto u(5 + 2\log^+(1/u))$ on $(0,\infty)$. $\square$

**Lemma 4.2 (Universal pair-stretching bound for centrally symmetric smooth convex-gauge vortices).** *Let $K \subset \mathbb R^2$ be a centrally symmetric ($K = -K$) compact convex body with $0\in\operatorname{int}(K)$, Euclidean diameter $D := \operatorname{diam}(K) \le 1/2$, and smooth Minkowski gauge $N_K \in C^\infty(\mathbb R^2\setminus\{0\})$ ($K = \{w\in\mathbb R^2 : N_K(w) \le 1\}$). Let $\widehat\Omega := \hat c + \operatorname{int}(K)$ project (isometrically) onto $\Omega\subset\mathbb T^2$, and let $b \in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ be supported in $[0,1]\times\Omega$ and have the form*
$$
b(t, z) \ =\ \nabla_z^\perp\Big(g\big(t, N_K(\hat z - \hat c)\big)\Big) \qquad \text{for } z\in\Omega\setminus\{c\},
$$
*where $g \in C^\infty([0,1]\times(0,1))$ satisfies $\partial_r g(t,r) = 0$ for $r$ near $1$. Let $\Phi$ be the time-one map of $b$ and $\Psi := \Phi^{-1}$. Then for every $\varepsilon \ge 0$ and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le \mathrm{Leb}$,*
$$
\iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(\Psi u, \Psi v)}{d_\varepsilon(u, v)}\,d\pi(u, v) \ \le\ 15\,D^2 \ +\ 5630\,\operatorname{cost}(b),
$$
*with constants completely independent of $K$, its aspect ratio, $\varepsilon$, and $\operatorname{Lip}_d(\Psi)$.*

*Proof.* It suffices to treat $\varepsilon = 0$.
1. *Self-contained $SL_2(\mathbb R)$ normalization:* Since $K = -K$, $\max_{w\in K}|w| = D/2 =: a_1$; pick $U\in SO(2)$ so $(\pm a_1, 0) \in U^T K$ (hence $|w_1| \le a_1$ on $U^T K$). Let $a_2 := \max_{(w_1,w_2)\in U^T K}|w_2| \in (0, a_1]$, attained at some $(w_1^*, a_2) \in U^T K$ ($|w_1^*| \le a_1$). Taking a convex combination of $(w_1^*, a_2)$ with $(-a_1, 0)$ (if $w_1^* \ge 0$) or $(a_1, 0)$ (if $w_1^* < 0$) shows $\big(0, \frac{a_1}{a_1 + |w_1^*|} a_2\big) \in U^T K$, so $(0, \pm\frac12 a_2) \in U^T K$ by symmetry and convexity. Thus $U^T K$ contains the rhombus $\{|w_1|/a_1 + 2|w_2|/a_2 \le 1\} \supset \operatorname{diag}(a_1, a_2) B_{1/(2\sqrt{2})}(0)$ and lies inside $[-a_1, a_1]\times[-a_2, a_2] \subset \operatorname{diag}(a_1, a_2) B_{\sqrt{2}}(0)$. Setting $\lambda := \sqrt{a_1/a_2} \ge 1$, $P := U\operatorname{diag}(\lambda, \lambda^{-1}) \in SL_2(\mathbb R)$, $R := \frac{\sqrt{a_1 a_2}}{2\sqrt{2}}$ (so $\lambda R = \frac{D}{4\sqrt{2}}$), and $\widetilde K := P^{-1} K$, we obtain
   $$
   B_R(0) \ \subset\ \widetilde K \ \subset\ 4 B_R(0), \qquad |\Omega| = |\operatorname{int}(\widetilde K)| \ \le\ 16\pi R^2 \ =\ \frac{\pi D^2}{2\lambda^2}.
   \tag{4.3}
   $$
2. *Action-angle coordinates and uniform $17$-Lipschitzness of rigid gauge rotations:* Define the $1$-homogeneous smooth convex gauge $N(\tilde w) := R\,N_K(P\tilde w)$ on $\mathbb R^2\setminus\{0\}$, so $\operatorname{int}(\widetilde K) = \{N(\tilde w) < R\}$ and $\frac14|\tilde w| \le N(\tilde w) \le |\tilde w|$ by (4.3). Convexity of $N$ gives $|\nabla N(\tilde w)| \le 1$, and Euler's identity $\tilde w\cdot\nabla N(\tilde w) = N(\tilde w) \ge \frac14|\tilde w|$ gives $|\nabla N(\tilde w)| \ge \frac14$ everywhere on $\mathbb R^2\setminus\{0\}$. Let $\Gamma := \{\tilde\xi : N(\tilde\xi) = 1\}$ ($B_1(0) \subset \{N \le 1\} \subset B_4(0)$), parametrized counterclockwise by $\dot\gamma(\tau) = \nabla^\perp N(\gamma(\tau))$ ($J\nabla N$) with period $T_0 = 2|\{N < 1\}| \in [2\pi, 32\pi]$. The map $(r, \tau) \mapsto \tilde w = r\gamma(\tau)$ from $(0, R)\times(\mathbb R/T_0\mathbb Z)$ onto $\operatorname{int}(\widetilde K)\setminus\{0\}$ is a diffeomorphism with Jacobian $\det[\gamma(\tau), r\nabla^\perp N(\gamma(\tau))] = r\,\gamma(\tau)\cdot\nabla N(\gamma(\tau)) = r$.
   For each $s\in\mathbb R$, define $\mathcal R_s(r\gamma(\tau)) := r\gamma(\tau + s)$ ($\mathcal R_s(0) := 0$, continuous on $\mathbb R^2$ since $|\mathcal R_s(\tilde w)| \le 4 N(\tilde w) \le 4|\tilde w|$). Setting $v_1(\tau) := \gamma(\tau)$ ($1 \le |v_1| \le 4$) and $v_2(\tau) := \nabla^\perp N(\gamma(\tau))$ ($\frac14 \le |v_2| \le 1$), we have $\det[v_1(\tau), v_2(\tau)] \equiv 1$, hence $|[v_1(\tau), v_2(\tau)]^{-1}|_F = |[v_1(\tau), v_2(\tau)]|_F \le \sqrt{17}$, and therefore for all $\tilde w = r\gamma(\tau) \ne 0$,
   $$
   \big\|D\mathcal R_s(\tilde w)\big\|_{\mathrm{op}} \ =\ \big\|[v_1(\tau+s), v_2(\tau+s)][v_1(\tau), v_2(\tau)]^{-1}\big\|_{\mathrm{op}} \ \le\ \sqrt{17}\cdot\sqrt{17} \ =\ 17.
   $$
   Integrating along segments in $\mathbb R^2\setminus\{0\}$ (and perturbing off $0$ by continuity if $0\in[\tilde u,\tilde v]$) gives $|\mathcal R_s(\tilde u) - \mathcal R_s(\tilde v)| \le 17|\tilde u - \tilde v|$ for all $\tilde u,\tilde v\in\mathbb R^2$ and $s\in\mathbb R$.
3. *Cost lower bound:* Put $\tilde g(t, r) := g(t, r/R)$, $\Omega(t,r) := \frac{1}{r}\partial_r\tilde g(t,r)$, and $\tilde\psi(t,\tilde w) := \tilde g(t, N(\tilde w))$ on $\operatorname{int}(\widetilde K)$, so $\tilde b(t,\tilde w) := P^{-1} b(t, \hat c + P\tilde w) = \nabla_{\tilde w}^\perp\tilde\psi(t,\tilde w)$ (note $b(t,\hat c) = 0$ by oddness since $N_K(-w) = N_K(w)$, and smoothness of $b$ at $\hat c$ bounds $|\Omega(t,r)|$ as $r\downarrow 0$), and $\tilde\Psi(\tilde w) = \mathcal R_{-\Theta(N(\tilde w))}(\tilde w)$ where $\Theta(r) := \int_0^1 \Omega(t,r)\,dt$. Because $P = U\operatorname{diag}(\lambda, \lambda^{-1})$ with $U\in SO(2)$, at $z = \hat c + P\tilde w$ we have
   $$
   |D_z b(t, z)|_F \ =\ \big|\operatorname{diag}(\lambda,\lambda^{-1})\,J D_{\tilde w}^2\tilde\psi(t,\tilde w)\,\operatorname{diag}(\lambda^{-1},\lambda)\big|_F \ \ge\ \lambda^2\,\big|\partial_{\tilde w_2}^2\tilde\psi(t,\tilde w)\big|
   $$
   from the $(1,2)$ entry. Using $\partial_{\tilde w_2} = (\partial_2 N)\partial_r + \frac{\gamma_1}{r}\partial_\tau$ on $\partial_{\tilde w_2}\tilde\psi = r\Omega(t,r)\partial_2 N(\gamma(\tau))$ yields
   $$
   \partial_{\tilde w_2}^2\tilde\psi\big(t, r\gamma(\tau)\big) \ =\ r\,\partial_r\Omega(t,r)\,A(\tau) \ +\ \Omega(t,r)\,B(\tau),
   $$
   where $A(\tau) := (\partial_2 N(\gamma(\tau)))^2 \ge 0$ and $B(\tau) := A(\tau) + \gamma_1(\tau)\frac{d}{d\tau}(\partial_2 N(\gamma(\tau)))$. Since $\gamma'_1(\tau) = -\partial_2 N(\gamma(\tau))$, we have $\frac{d}{d\tau}(\gamma_1(\tau)\partial_2 N(\gamma(\tau))) = B(\tau) - 2 A(\tau)$. Integrating over $\tau\in[0, T_0)$ gives $\beta_2 := \int_0^{T_0} B(\tau)\,d\tau = 2\int_0^{T_0} A(\tau)\,d\tau =: 2\alpha_2$ (with $\alpha_2 > 0$ since $\int_0^{T_0}|\gamma'_1| \ge 4$). Testing against $\chi(s) := (1 - 2|s|)_+$ and integrating $\int_0^{T_0}\chi(\gamma_1(\tau))(B(\tau) - 2A(\tau))\,d\tau$ by parts gives
   $$
   \beta_1 \ :=\ \int_0^{T_0}\chi(\gamma_1(\tau))\,B(\tau)\,d\tau \ =\ 2\alpha_1 \ -\ \int_{|\gamma_1(\tau)|<1/2} 2\,|\gamma_1(\tau)|\,A(\tau)\,d\tau, \qquad \alpha_1 := \int_0^{T_0}\chi(\gamma_1(\tau))\,A(\tau)\,d\tau.
   $$
   Notice $|\beta_1| = \big|\int_{|\gamma_1|<1/2}(2 - 6|\gamma_1|)A(\tau)\,d\tau\big| \le 2\alpha_2$. Moreover, whenever $|\gamma_1(\tau)| \le \frac12$, Euler's identity $1 = \gamma_1\partial_1 N + \gamma_2\partial_2 N \le \frac12 + 4|\partial_2 N|$ gives $|\partial_2 N(\gamma(\tau))| = |\gamma'_1(\tau)| \ge \frac18$. Because $B_1(0) \subset \{N \le 1\}$ is convex, for each $s\in(-1/2, 1/2)$ the line $\{\tilde\xi_1 = s\}$ meets $\{N < 1\}$ at $(s,0)$ and hence intersects $\Gamma$ in two points $(s, y_\pm(s))$ ($\pm y_\pm(s) > 0$); thus $\gamma_1$ maps each of the two open arcs $\{\tau : |\gamma_1(\tau)| < 1/2,\ \pm\gamma_2(\tau) > 0\}$ diffeomorphically onto $(-1/2, 1/2)$, giving
   $$
   2\alpha_1 - \beta_1 \ \ge\ \frac{1}{8}\cdot 2\int_{-1/2}^{1/2} 2|s|\,ds \ =\ \frac{1}{8}.
   $$
   Setting $I_1 := \int_0^{T_0}\chi(\gamma_1(\tau))\partial_{\tilde w_2}^2\tilde\psi\,d\tau$ and $I_2 := \int_0^{T_0}\partial_{\tilde w_2}^2\tilde\psi\,d\tau$, the $\Omega(t,r)$ term cancels in $2\alpha_2 I_1 - \beta_1 I_2 = \alpha_2(2\alpha_1 - \beta_1)r\,\partial_r\Omega(t,r)$, so $\frac18 r|\partial_r\Omega(t,r)| \le 2|I_1| + \frac{|\beta_1|}{\alpha_2}|I_2| \le 4\int_0^{T_0}|\partial_{\tilde w_2}^2\tilde\psi(t, r\gamma(\tau))|\,d\tau$. Integrating $r\,dr\,dt$ over $(0, R)\times[0,1]$ yields
   $$
   \operatorname{cost}(b) \ \ge\ \frac{\lambda^2}{32}\int_0^R r^2|\Theta'(r)|\,dr \ =:\ \frac{\lambda^2}{32}\,A_V \ \ge\ \frac{1}{32}\,A_V.
   \tag{4.4}
   $$
4. *Pair-stretching estimate:* Crossing pairs ($u\in\Omega, v\notin\Omega$ or vice versa) contribute at most $6 D^2$ by `refs/neon-notes.md` Theorem 3.1. For interior pairs $u,v\in\Omega$ ($0 < r_1 = N(\tilde u) \le r_2 = N(\tilde v) < R$, $|\tilde u - \tilde v| \ge r_2 - r_1$), $\log^+\frac{d(\Psi u,\Psi v)}{d(u,v)} \le \log(\lambda^2) + \log^+\frac{|\tilde\Psi\tilde u - \tilde\Psi\tilde v|}{|\tilde u - \tilde v|}$. By (4.3), $\log(\lambda^2)|\Omega| \le \frac{\pi D^2}{2e} < 0.6 D^2$. On $\operatorname{int}(\widetilde K)$, put $d\mu(\rho) := T_0\rho\,d\rho$ ($\mu((0,R)) = |\Omega| \le \frac{\pi}{2} D^2$) and $d\nu(\rho) := \rho^2|\Theta'(\rho)|\,d\rho$ ($\nu((0,R)) = A_V$). Using $|\mathcal R_{-s}(\tilde u) - \mathcal R_{-s}(\tilde v)| \le 17|\tilde u - \tilde v|$, $|\gamma'| \le 1$, and $T_0 \le 32\pi$:
   - if $r_2 = r_1$: $|\tilde\Psi\tilde u - \tilde\Psi\tilde v| \le 17|\tilde u - \tilde v|$;
   - if $r_1 < r_2 \le 2 r_1$: $\frac{|\tilde\Psi\tilde u - \tilde\Psi\tilde v|}{|\tilde u - \tilde v|} \le 17 + \frac{r_2}{r_2 - r_1}\int_{r_1}^{r_2}|\Theta'(\rho)|\,d\rho \le 17(1 + 6\pi M_+\nu(r_1))$ (since $\frac{3 T_0}{17} < 6\pi$);
   - if $r_2 > 2 r_1$: $\frac{|\tilde\Psi\tilde u - \tilde\Psi\tilde v|}{|\tilde u - \tilde v|} \le 17 + \frac{r_1}{r_2 - r_1}\int_{r_1}^{r_2}|\Theta'(\rho)|\,d\rho \le 17\big(1 + \int_{r_1}^R|\Theta'(\rho)|\,d\rho\big)$.
   Pushing $\pi|_{\Omega\times\Omega}$ forward by $P^{-1}\times P^{-1}$ and integrating via Lemma 2.1 (splitting at $\lambda_0 = \frac{2 A_V}{|\Omega|}$) bounds the interior contribution by $0.6 D^2 + (\log 17)|\Omega| + 2|\Omega| + (24\pi + T_0)A_V \le (0.6 + \frac{\pi\log 17}{2} + \pi)D^2 + 56\pi A_V < 8.3 D^2 + 5630\,\operatorname{cost}(b)$ by (4.4). Adding $6 D^2$ for crossing pairs gives $< 15 D^2 + 5630\,\operatorname{cost}(b)$. $\square$

---

### 4.2 Upgraded Theorems for Arbitrary-Eccentricity Elliptic Vortices and Smooth Rectangle-Turn Flows [PROVED]

**Theorem 4.3 (Pure $L^1$-cost lower bound for $N$-step interleaved parallel smooth elliptic vortices + arbitrary-direction shears).** *Let $\kappa\in(0,1/2)$, $0\le\delta\le\kappa/8$, and $0<\varepsilon<(\kappa/16)^2$ ($L = \log(1/\varepsilon)$). Let $F = f_N \circ \cdots \circ f_1$ ($N \ge 1$) be a finite composition in which each step $f_k$ is either:*
1. *the time-one map of a parallel family of smooth elliptic vortices (including circular vortices as $\lambda=1$) supported in pairwise disjoint open ellipses $E_{k,q}\subset\mathbb T^2$ of arbitrary Euclidean diameters $0 < D_{k,q} \le 1/2$, orientations, and aspect ratios $\lambda_{k,q}^2 \ge 1$, with exact $L^1(\mathbb T^2)$ flow cost $a_k := \operatorname{cost}(b_k) = \sum_q \operatorname{cost}(b_{k,q})$, or*
2. *a periodic BV (or smooth) shear $z \mapsto z + e_k G_k(k_k\cdot z)\bmod\mathbb Z^2$ in an arbitrary primitive rational direction $k_k\in\mathbb Z^2\setminus\{0\}$, with exact $L^1(\mathbb T^2)$ cost $a_k := |k_k|\operatorname{TV}(G_k)$.*

*Set $A := \sum_{k=1}^N a_k$. If $|F(A_1)\triangle E| \le \delta$ for a set $E\subset\mathbb T^2$ that is $\kappa$-mixed at scale $\varepsilon$, then*
$$
\frac{\kappa}{16} L \ \le\ 120\,A\left(1 + \log\!\left(1 + \frac{N}{A}\right)\right), \qquad \text{hence} \qquad
A \ >\ \frac{\kappa L}{3840\left(1 + \log\!\left(1 + \frac{1920 N}{\kappa L}\right)\right)}.
$$

*Proof.* Identical to the proof of Theorem 2.5, replacing Lemma 2.2 by the second bound of Lemma 4.1 ($120 a_k(1 + \log^+(1/a_k)) \le 120 a_k(1 + \log(1 + 1/a_k))$) on elliptic vortex steps and setting $B_0 := \frac{\kappa L}{1920}$. $\square$

**Theorem 4.4 (Sharp $\Omega(L/\log L)$ lower bound for smooth convex-gauge vortices + $m$-phase rational shears).** *In Theorem 2.4, allow each phase $F_q$ to contain additionally any finite number of smooth centrally symmetric convex-gauge vortices $b_i$ (as in Lemma 4.2, including in particular all smooth $\ell^{2p}$-rectangle half-turns and quarter-turns of Lemma 4 of `refs/sweeping-parallel-bands.tex` at arbitrary $p \ge 1$ and exceptional area $\gamma > 0$), supported in convex domains $\Omega_i$ of Euclidean diameter $D_i \le 1/2$ and charged $\tilde c_i := 15 D_i^2 + 5630\,\operatorname{cost}(b_i)$. Then the displayed inequality of Theorem 2.4 holds unchanged, and $m + \widetilde A_V + A_S \ge c_\kappa \frac{L}{\log L}$.*

*Proof.* Each such domain satisfies $|\Omega_i| \le \frac{\pi}{4} D_i^2 < \frac12(15 D_i^2) \le \frac12\tilde c_i$, and Lemma 4.2 supplies the pair-stretching bound $\tilde c_i$ in Step 3 of `refs/neon-notes.md` Theorem 3.3 without any Lipschitz charge. $\square$

---

## 5. Finite-Time Bianchini Semi-Norm Bounds for Arbitrary-Direction Shears vs. the HSSS §6 Obstruction (2026-11-26 15:15 EST)

In `refs/hadzic-seeger-smart-street.pdf` §6 (Proposition 6.1), Hadžić, Seeger, Smart, and Street proved that the instantaneous bilinear singular-integral derivative $\frac{d}{dc_0}\big|_{c_0=0}\|\mathbf 1_{S_{c_0}(E)}\|_{\mathcal B(\varepsilon)}$ for a step shear concentrated on a line grows like $\Theta(L)$ ($L = \log(1/\varepsilon)$), ruling out an $L^1$-cost version of their infinitesimal singular-integral estimate. A natural question for Bressan's problem (cf. §1.3–1.4) is how much a **unit-cost** (or finite-cost $c_0$) periodic shear $S$ can actually change the truncated Bianchini semi-norm $\|\mathbf 1_E\|_{\mathcal B(\varepsilon)} := \|\mathbf 1_E\|_{\mathcal B(\varepsilon, 1/4)}$ across **all** measurable sets $E \subset \mathbb T^2$.

We prove that because aligned blocks slide past each other after displacement $\Delta \gtrsim r$, the $\Theta(L)$ rate of HSSS Proposition 6.1 holds **only** in the infinitesimal regime $c_0 \lesssim \varepsilon$, whereas for **every** unit-cost $BV$ or smooth shear in **any** primitive rational direction $k \in \mathbb Z^2\setminus\{0\}$, the finite-time Bianchini increment is at most $O(\log L)$ — matching the per-unit-cost Bianchini growth of `refs/sweeping-parallel-bands.tex`.

---

### 5.1 Direction-Independent Finite-Time Bianchini Bound for $BV$ and Smooth Shears [PROVED]

**Theorem 5.1 (Finite-time Bianchini bound for arbitrary-direction periodic shears).** *There is an absolute constant $C > 0$ such that for every $\varepsilon \in (0, 1/8)$ ($L = \log(1/\varepsilon)$), every primitive integer vector $k \in \mathbb Z^2\setminus\{0\}$ ($e_k := k^\perp/|k|$), every $G \in BV(\mathbb T)$ with $L^1(\mathbb T^2)$ cost $c_0 := |k|\operatorname{TV}_{\mathbb T}(G) > 0$, and every measurable set $E \subset \mathbb T^2$, putting $S_G(z) := z + e_k G(k\cdot z)\bmod\mathbb Z^2$,*
$$
\Big|\|\mathbf 1_{S_G(E)}\|_{\mathcal B(\varepsilon)} - \|\mathbf 1_E\|_{\mathcal B(\varepsilon)}\Big|
\ \le\ C\,c_0\,\min\!\left\{\,L,\quad 1 + \log\!\left(1 + \frac{1 + \log^+(2 c_0 / \varepsilon)}{c_0}\right)\,\right\}.
\tag{5.1}
$$
*In particular, for every periodic shear of cost $c_0 \le 1$ and every measurable set $E\subset\mathbb T^2$,*
$$
\Big|\|\mathbf 1_{S_G(E)}\|_{\mathcal B(\varepsilon)} - \|\mathbf 1_E\|_{\mathcal B(\varepsilon)}\Big| \ \le\ C\,(1 + \log L).
$$

*Proof.*
1. *Reduction to $G \in C^\infty(\mathbb T)$ and unfolded shift bound:* Let $G_\eta := G * \rho_\eta \in C^\infty(\mathbb T)$ ($\eta\downarrow 0$) be standard $1$-periodic mollifications of $G$. Then $|k|\|G'_\eta\|_{L^1(\mathbb T)} \le c_0$, and since $\mathrm{Disc}(G)\subset\mathbb T$ is at most countable, $S_{G_\eta}(z) \to S_G(z)$ for a.e. $z\in\mathbb T^2$. By Step 1 of Theorem 1.2 (with $R = 1/4$), for any area-preserving map $\Phi : \mathbb T^2\to\mathbb T^2$ and $f_E := \mathbf 1_E - \mathbf 1_{E^c}$,
   $$
   2\Big(\|\mathbf 1_{\Phi(E)}\|_{\mathcal B(\varepsilon)} - \|\mathbf 1_E\|_{\mathcal B(\varepsilon)}\Big) \ =\ \iint_{\mathbb T^2\times\mathbb T^2}\Big(\widetilde H_\varepsilon(x - y) - \widetilde H_\varepsilon\big(\Phi(x) - \Phi(y)\big)\Big) f_E(x) f_E(y)\,dx\,dy,
   $$
   where $\widetilde H_\varepsilon(w) := \frac{1}{2\pi}(\max(d(w,0), \varepsilon)^{-2} - 16)_+$ is continuous and bounded on $\mathbb T^2$ for fixed $\varepsilon > 0$. By the Dominated Convergence Theorem, it suffices to prove (5.1) for $G \in C^\infty(\mathbb T)$.
   Furthermore, for any $\tilde G \in W^{1,\infty}(\mathbb T)$, lifting $\widetilde H_\varepsilon$ to $H_0(v) := \frac{1}{2\pi}(\max(|v|,\varepsilon)^{-2} - 16)_+$ on $\mathbb R^2$ ($\operatorname{supp} H_0 = \overline{B_{1/4}(0)} \subset (-1/2,1/2)^2$), unfolding $y\in\mathbb T^2$ to $\hat y\in\mathbb R^2$ for each $\hat x\in[0,1)^2$, and writing $\hat x - \hat y = u_\perp (k/|k|) + s e_k$ ($d\hat y = du_\perp\,ds$, noting $k\cdot\hat y = k\cdot\hat x - |k| u_\perp$ is independent of $s$ and $H_0$ vanishes for $|u_\perp| \ge 1/4$) gives, via $|f_E|\le 1$,
   $$
   2\Big|\|\mathbf 1_{S_{\tilde G}(E)}\|_{\mathcal B(\varepsilon)} - \|\mathbf 1_E\|_{\mathcal B(\varepsilon)}\Big|
   \ \le\ \int_{-1/4}^{1/4} du_\perp \int_{\mathbb T^2} dx \int_{\mathbb R} \Big|H_0\big(u_\perp \tfrac{k}{|k|} + s e_k\big) - H_0\big(u_\perp \tfrac{k}{|k|} + (s + \tilde\Delta(x,u_\perp)) e_k\big)\Big|\,ds,
   $$
   where $\tilde\Delta(x, u_\perp) := \tilde G(k\cdot x\bmod 1) - \tilde G((k\cdot x - |k| u_\perp)\bmod 1)$. Put $m := \max(|u_\perp|, \varepsilon)$. For each $u_\perp \in (-1/4, 1/4)$, $s \mapsto H_0(u_\perp\frac{k}{|k|} + s e_k)$ is even, nonnegative, and unimodal on $\mathbb R$, with peak $\le \frac{1}{2\pi m^2}$ (total variation $\le \frac{1}{\pi m^2}$) and pointwise bound $H_0(u_\perp\frac{k}{|k|} + s e_k) \le \frac{1}{2\pi}\min(m^{-2}, s^{-2})$, so its $L^1(\mathbb R)$ norm is at most $\frac{1}{2\pi}(2 m\cdot m^{-2} + 2\int_m^\infty s^{-2}\,ds) = \frac{2}{\pi m}$. Hence the inner $s$-integral is at most $\min\!\big(\frac{4}{\pi m},\, \frac{|\tilde\Delta(x,u_\perp)|}{\pi m^2}\big) \le \frac{4}{\pi m}\min\!\big(1, \frac{|\tilde\Delta(x,u_\perp)|}{m}\big)$. Since $x\mapsto k\cdot x\bmod 1$ pushes $\mathrm{Leb}(\mathbb T^2)$ to $\mathrm{Leb}(\mathbb T)$, this yields
   $$
   2\Big|\|\mathbf 1_{S_{\tilde G}(E)}\|_{\mathcal B(\varepsilon)} - \|\mathbf 1_E\|_{\mathcal B(\varepsilon)}\Big|
   \ \le\ \frac{4}{\pi}\int_{-1/4}^{1/4} \int_{\mathbb T} \frac{1}{\max(|u_\perp|,\varepsilon)}\,\min\!\left(1,\ \frac{|\tilde G(\xi) - \tilde G(\xi - |k|u_\perp)|}{\max(|u_\perp|,\varepsilon)}\right) d\xi\,du_\perp.
   \tag{5.2}
   $$
   In particular, taking $\tilde G = G$ and using the Lipschitz branch $\frac{|\tilde\Delta|}{\pi m^2}$ together with $\int_{\mathbb T}|G(\xi) - G(\xi - |k|u_\perp)|\,d\xi \le |k|\,|u_\perp|\,\|G'\|_{L^1(\mathbb T)} = c_0|u_\perp|$ immediately gives the first bound $2\big|\|\mathbf 1_{S_G(E)}\|_{\mathcal B(\varepsilon)} - \|\mathbf 1_E\|_{\mathcal B(\varepsilon)}\big| \le \frac{2 c_0}{\pi}\big(\int_0^\varepsilon \frac{u_\perp}{\varepsilon^2}\,du_\perp + \int_\varepsilon^{1/4}\frac{du_\perp}{u_\perp}\big) \le 2 c_0 L$.

2. *Calderón–Zygmund decomposition $G = G_1 + G_2$ for the second bound:* Fix $\lambda := \max\big(24 c_0,\ 2 + \log^+\frac{2 c_0}{\varepsilon}\big)$. For the measure $d\nu(\xi) := |k|\,|G'(\xi)|\,d\xi$ on $\mathbb T$ ($\nu(\mathbb T) = c_0$), let $M_{\mathbb T}\nu(\xi) := \sup_{0 < r \le 1/2}\frac{1}{2r}\nu((\xi - r, \xi + r))$ as in Lemma 2.4, and set $U_\lambda := \{\xi\in\mathbb T : M_{\mathbb T}\nu(\xi) > \lambda\}$. Since $M_{\mathbb T}\nu$ is lower semicontinuous and $|U_\lambda| \le \frac{12 c_0}{\lambda} \le \frac12 < 1$, $U_\lambda = \bigsqcup_j (a_j, b_j)$ is a countable union of pairwise disjoint open intervals on $\mathbb T$ with $a_j, b_j \notin U_\lambda$. Define $G_1 \in W^{1,\infty}(\mathbb T)$ by setting $G_1 := G$ on $\mathbb T\setminus U_\lambda$ and interpolating $G$ linearly across each $(a_j, b_j)$, and set $G_2 := G - G_1 \in W^{1,\infty}(\mathbb T)$. Then $S_G = S_{G_1} \circ S_{G_2}$, and:
   - On $\mathbb T\setminus U_\lambda$, $|k|\,|G'_1| = |k|\,|G'| \le M_{\mathbb T}\nu \le \lambda$ a.e.; on each $(a_j, b_j)$ (length $\ell_j \le |U_\lambda| \le 1/2$), $|k|\frac{|G(b_j) - G(a_j)|}{\ell_j} \le \frac{1}{\ell_j}\nu((a_j, b_j)) \le 2 M_{\mathbb T}\nu(a_j) \le 2\lambda$. Also $|k|\,\|G'_1\|_{L^1(\mathbb T)} \le |k|\,\|G'\|_{L^1(\mathbb T)} = c_0$.
   - $G_2 \equiv 0$ on $\mathbb T\setminus U_\lambda$, and $|k|\,\|G'_2\|_{L^1(\mathbb T)} \le 2 c_0$, so $\|G_2\|_{L^\infty(\mathbb T)} \le \frac{c_0}{|k|} \le c_0$ (as $G_2$ vanishes on $\mathbb T\setminus U_\lambda \ne \emptyset$).

3. *Bounding $S_{G_2}$ and $S_{G_1}$:*
   - Apply (5.2) to $\tilde G = G_2$ on $E$: for each $u_\perp \in (-1/4, 1/4)$, $G_2(\xi) - G_2(\xi - |k|u_\perp)$ is nonzero only for $\xi \in U_\lambda \cup (U_\lambda + |k|u_\perp \bmod 1)$ (measure $\le 2|U_\lambda| \le \frac{24 c_0}{\lambda}$) and has magnitude $\le 2\|G_2\|_{L^\infty} \le 2 c_0$. Integrating $\frac{4}{\pi}\cdot\frac{24 c_0}{\lambda}\frac{1}{\max(|u_\perp|,\varepsilon)}\min(1, \frac{2 c_0}{\max(|u_\perp|,\varepsilon)})$ over $u_\perp \in (-1/4, 1/4)$ (splitting at $\varepsilon$ and $\max(\varepsilon, 2 c_0)$) gives
     $$
     \Big|\|\mathbf 1_{S_{G_2}(E)}\|_{\mathcal B(\varepsilon)} - \|\mathbf 1_E\|_{\mathcal B(\varepsilon)}\Big| \ \le\ \frac{96 c_0}{\pi\lambda}\left(2 + \log^+\frac{2 c_0}{\varepsilon}\right) \ \le\ \frac{96}{\pi}\,c_0.
     $$
   - For $S_{G_1}$ applied to $E' := S_{G_2}(E)$: mollifying $G_1$ by $\rho_\eta$ ($\eta\downarrow 0$), the steady smooth divergence-free field $b_{1,\eta}(z) := e_k (G_1 * \rho_\eta)(k\cdot z)$ has time-one map $S_{G_1 * \rho_\eta}$, $\|D_x b_{1,\eta}\|_{L^1(\mathbb T^2)} \le c_0$, and $\|D_x b_{1,\eta}\|_{L^\infty(\mathbb T^2)} \le 2\lambda$. By Proposition 2.1 and Theorem 2.2(ii) of `refs/hadzic-seeger-smart-street.pdf` together with Goldberg's maximal characterization $\|g\|_{h^1(\mathbb T^2)} \le C_0(\|g\|_{L^1(\mathbb T^2)} + \|M_{HL} g\|_{L^1(\mathbb T^2)})$ and the Hardy–Littlewood weak-$(1,1)$ layer-cake bound $\|M_{HL} g\|_{L^1(\mathbb T^2)} \le \|g\|_{L^1(\mathbb T^2)}\big(1 + C_1\log^+\frac{\|g\|_{L^\infty(\mathbb T^2)}}{\|g\|_{L^1(\mathbb T^2)}}\big)$, letting $\eta\downarrow 0$ yields
     $$
     \Big|\|\mathbf 1_{S_{G_1}(E')}\|_{\mathcal B(\varepsilon)} - \|\mathbf 1_{E'}\|_{\mathcal B(\varepsilon)}\Big| \ \le\ C_2\,c_0\left(1 + \log\!\left(1 + \frac{2\lambda}{c_0}\right)\right).
     $$
   Substituting $\lambda = \max\big(24 c_0,\ 2 + \log^+\frac{2 c_0}{\varepsilon}\big)$ and adding the two bounds yields (5.1). For $0 < c_0 \le 1$ and $\varepsilon \in (0, 1/8)$, $c_0\big(1 + \log(1 + \frac{1 + L + \log 2}{c_0})\big) \le 1 + \log(2 + L + \log 2) \le C'(1 + \log L)$ by monotonicity of $x\mapsto x(1 + \log(1 + M/x))$. $\square$

---

### 5.2 Numerical Verification of Lemmas 4.1–4.2 and Theorem 5.1 [NUMERICAL]

Verified in `scripts/verify_elliptic_convex_and_shear_bianchini.c` (`clang -O2 -lm`):
1. **Aspect-ratio-free pure-cost elliptic vortex bound (Lemma 4.1):** Tested across $\lambda \in \{1, 2, 5, 10, 25\}$ (aspect ratios $\lambda^2$ up to $625$), amplitudes $A \in \{10^{-3}, 0.05, 1.0\}$, steep core parameter $\delta = 0.05 R$, and pair separations $h \in \{10^{-5}, 10^{-3}, 0.015\}$ ($25000$ Monte Carlo pairs per case): $\min \frac{\operatorname{cost}(b)}{(\pi/2)\lambda^2 A_V} = 1.5713 \ge 1$, $\max \frac{\mathrm{LHS}}{108 c_0(1+\log^+(1/c_0))} = 0.00128 < 1$ (hence $< 120 c_0(1+\log^+(1/c_0))$), and $\max \frac{\mathrm{LHS}}{2 D^2 + 56 c_0} < 0.0043 \le 1$.
2. **Smooth convex-gauge determinant and $SL_2$ frame bounds (Lemma 4.2):** Tested on $\ell^{2p}$-gauges across $p \in \{1, 2, 4, 8, 16, 32\}$ and scalings in $[1.0, 2.5]$ ($20000$ quadrature nodes along $\Gamma = \{N=1\}$): $\min(2\alpha_1 - \beta_1) = 0.77849 \ge 0.125$ and $\max|[v_1(\tau), v_2(\tau)]|_F^2 = 7.8313 \le 17$.
3. **Finite-time Bianchini shift bound on step and multiscale square-wave shears (Theorem 5.1):** Evaluated (5.2) at unit cost ($c_0 = 1$) across $\varepsilon \in \{2^{-6}, 2^{-8}, 2^{-10}, 2^{-12}\}$: the single-step shear of HSSS §6 saturated at $0.5040$ (independent of $\varepsilon$), while an $8$-scale square-wave shear grew slowly from $0.5888$ to $1.5221 \lesssim \log L$.

---

### 5.3 Diagnostic Analysis: Why Anisotropic Commutator Renormalization Produces a Tower ($\log^*$) [HEURISTIC]

We investigated whether the unconditional bound $M(\varepsilon) \ge 10^{-7}(\log^*(1/\varepsilon))^{1/48} - 1$ of `refs/neon-notes.md` Theorem 2.5 can be upgraded to $\Omega(\log\log L)$ or $\Omega(\log L)$ by eliminating the inverse-scale factors $1/\tau_k, 1/\sigma_k$ in its scale recursion $W_{k+1} \le A_0 2^{5 W_k}$ ($W_k = \log_2(1/\min(\tau_k,\sigma_k))$):
1. **Where the tower originates:** In `refs/neon-notes.md` Step 3, if the inner $L^2$-pigeonhole count $N_k$ were independent of $(\tau_k, \sigma_k)$, then $W_{k+1} \le C(M_1) W_k$ would grow exponentially rather than as a tower, yielding $M(\varepsilon) \ge c(\log L / \log\log L)^c$. Instead, $N_k = B_k^2 \asymp \min(\tau_k, \sigma_k)^{-4}$ enters at two places:
   - *Rank-2 bounded piece (`I_r2,bdd`):* A single smooth vortex $\psi(z) = \frac{M_1}{\sigma^2}|z|^2\chi(z/\sigma)$ supported in $B_{2\sigma}(0)$ has $\|D_x b\|_{L^1(\mathbb T^2)} \asymp M_1$, yet inside $B_\sigma(0)$ it has constant rank-2 Jacobian $D_x b \equiv \frac{M_1}{\sigma^2} J$ (zero Scheffé error $E_{t,x} \equiv 0$ at all finer scales $\sigma_k \ll \sigma$ and $|\phi_i| \asymp M_1/\sigma^2$). While $\mathcal A_\sigma(t', x) := \fint_{B_{(R_0+2)\sigma}(x)} |A_{\mathrm{fine}}|_F$ has $\sigma$-independent $L^1$ norm $\le M_1$, cutting off the high-density set $\{\mathcal A_\sigma > \Lambda M_1\}$ in Eulerian coordinates breaks $\sum_q \tilde\zeta_q \equiv 1$ and introduces an uncancelled flux $(\partial_t\Theta + \bar b\cdot\nabla\Theta)(w_\delta^{(q)})^2 \sim 1/\tau_k$.
   - *Partition-of-unity switching (`I_sw`):* Even when `I_r2,bdd` vanishes, switching anisotropic mollifiers $\phi_\delta^{(q)}$ across $q = q^*(t,x)$ produces $(\partial_{t'}\tilde\zeta_q + \bar b\cdot\nabla_z\tilde\zeta_q)((w_\delta^{(q)})^2 - w^2)$. Because smoothing $\partial_t v + \operatorname{div}(b v) = \operatorname{div} E_R$ in time creates $\|H\|_{L^1} \lesssim \tau_{\mathrm{in}}/R$ and $\operatorname{div}(H *_x \phi_\delta^{(q)})$ divides by $\delta$, one is forced to take $\tau_{k+1} \lesssim s_{k, N_k}^2 \ll \sigma_k^2$; at step $k+1$, $\|\partial_t\tilde\zeta_q\|_{L^\infty} \sim 1/\tau_{k+1}$ then requires $\|w_\delta^{(q)} - w\|_{L^2} \lesssim \tau_{k+1}$, which via $\sum_{j=0}^{N_{k+1}-1}\|u_{s_{j+1}} - u_{s_j}\|_{L^2}^2 \le 3/2$ forces $N_{k+1} \gtrsim \tau_{k+1}^{-2}$ and hence $\sigma_{k+2} \le \sigma_{k+1}^{\mathrm{poly}(1/\tau_{k+1})}$.
2. **Takeaway for unconditional bounds:** Overcoming $\log^*$ for general smooth divergence-free flows requires a functional (such as the unit-cost pair-stretching constant $\Lambda^*(\varepsilon)$ of Proposition 1.3 or the finite-time Bianchini increment of §5.1) that handles rank-1 shears and localized vortices simultaneously **without** space-time switching weights $\tilde\zeta_q(t,x)$ whose derivatives scale inversely with the local spatial/temporal resolution.

---

## 6. Pure-Cost Pair-Stretching Bounds for Bounded-Gradient Smooth Steps and Exact Spatially Mollified Obstruction Vortices (2026-11-26 15:31 EST)

In `referee.md` Entry 2 (item 17), the referee noted that the exact obstruction velocity fields $v_\sigma = \sigma\,(u *_x \rho_\sigma)$ ($u = J\nabla((1 - x_1^2/a^2 - x_2^2/b^2)_+)$) of `refs/elliptic-vortex-approximation.pdf` are spatially mollified across the ellipse boundary, so their streamlines are not exact ellipses as in Lemma 4.1. We prove a self-contained $L^1\cap L^\infty$-gradient pair-stretching bound showing that **all** smooth divergence-free steps with uniformly bounded spatial gradient $\|D_x b\|_{L^\infty} \le M_*$ — and in particular the **exact** spatially mollified obstruction fields $v_\sigma$ of `refs/elliptic-vortex-approximation.pdf` uniformly for all $\sigma > 0$ — satisfy the same pure $L^1$-cost bound $O_{M_*}\big(c_0(1 + \log(1 + 1/c_0))\big)$ and can be freely interleaved in Theorem 4.3.

---

### 6.1 $L^1\cap L^\infty$-Gradient Pair-Stretching Proposition and Inclusion of Exact Mollified Obstruction Flows [PROVED]

**Proposition 6.1 (Self-contained pair-stretching bound for $L^\infty$-gradient-bounded smooth flows).** *Let $b \in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$, with time-one map $\Phi$, $\Psi := \Phi^{-1}$, $c_0 := \operatorname{cost}(b) > 0$, and $M_\infty := \sup_{t\in[0,1]}\|D_x b(t)\|_{L^\infty(\mathbb T^2)}$ (measured in $|\cdot|_F$). Then for every $\varepsilon \ge 0$ and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le \mathrm{Leb}$,*
$$
\iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(\Psi u, \Psi v)}{d_\varepsilon(u, v)}\,d\pi(u, v)
\ \le\ 7200\,c_0\left(1 + \log\!\left(1 + \frac{M_\infty}{c_0}\right)\right).
\tag{6.1}
$$
*In particular, for any bounded divergence-free field $u \in L^\infty(\mathbb T^2;\mathbb R^2)$ ($\|u\|_{L^\infty(\mathbb T^2)} \le U_0$), any nonnegative mollifier $\rho_1 \in C_c^\infty(B_1(0))$ of integral $1$ ($\rho_\sigma(y) := \sigma^{-2}\rho_1(y/\sigma)$), and any $\sigma > 0$, the spatially mollified steady field $v_\sigma := \sigma\,(u *_x \rho_\sigma)$ (including the exact obstruction fields of `refs/elliptic-vortex-approximation.pdf` §3) satisfies $\|D_x v_\sigma\|_{L^\infty(\mathbb T^2)} \le U_0\|\nabla\rho_1\|_{L^1(\mathbb R^2)} =: M_*$ independently of $\sigma$, and hence its reversed time-one map $\Psi_\sigma$ satisfies (6.1) with $M_\infty = M_*$ and $c_0 = \operatorname{cost}(v_\sigma)$.*

*Proof.*
1. *Truncated 2D maximal bound:* For nonnegative $g \in C^\infty(\mathbb T^2)$ (extended $\mathbb Z^2$-periodically to $\mathbb R^2$), set $M_2 g(x) := \sup_{0 < \rho \le \sqrt{2}} \fint_{B_\rho(x)} g(\zeta)\,d\zeta$, which is lower semicontinuous, $\mathbb Z^2$-periodic, and bounded by $\|g\|_{L^\infty(\mathbb T^2)}$. For any $\lambda > 0$ and compact $K \subset \{x\in[0,1]^2 : M_2 g(x) > \lambda\}$, cover $K$ by finitely many balls $B_{\rho_j}(x_j)$ ($x_j\in K$, $0 < \rho_j \le \sqrt{2}$) with $\int_{B_{\rho_j}(x_j)} g > \lambda |B_{\rho_j}(x_j)|$. Sorting by nonincreasing radius and greedily selecting a maximal pairwise disjoint subcollection $\{B_{\rho_{j_q}}(x_{j_q})\}_{q=1}^p$ gives $K \subset \bigcup_{q=1}^p B_{3\rho_{j_q}}(x_{j_q})$ and $\bigsqcup_{q=1}^p B_{\rho_{j_q}}(x_{j_q}) \subset [-\sqrt{2}, 1+\sqrt{2}]^2 \subset [-2, 3]^2$. Since $\int_{[-2,3]^2} g = 25\|g\|_{L^1(\mathbb T^2)}$, we get $|K| < \frac{9}{\lambda}\cdot 25\|g\|_{L^1(\mathbb T^2)} = \frac{225}{\lambda}\|g\|_{L^1(\mathbb T^2)}$, so $|\{x\in\mathbb T^2 : M_2 g(x) > \lambda\}| \le \min(1, \frac{225 a}{\lambda})$ for $a := \|g\|_{L^1(\mathbb T^2)}$. For $0 < a \le N_\infty := \|g\|_{L^\infty(\mathbb T^2)}$, splitting $\int_0^{N_\infty}|\{M_2 g > \lambda\}|\,d\lambda$ at $\lambda_0 := \min(N_\infty, 225 a)$ yields
   $$
   \|M_2 g\|_{L^1(\mathbb T^2)} \ \le\ 225\,a\left(1 + \log^+\frac{N_\infty}{225\,a}\right) \ \le\ 225\,a\left(1 + \log\!\left(1 + \frac{N_\infty}{a}\right)\right).
   $$
2. *Pointwise velocity difference on $\mathbb T^2$:* For any $v \in C^\infty(\mathbb T^2;\mathbb R^2)$ and $z_1\ne z_2 \in \mathbb T^2$, pick lifts $\hat x, \hat y \in \mathbb R^2$ with $0 < r := |\hat x - \hat y| = d(z_1, z_2) \le \frac{1}{\sqrt{2}}$ ($2r \le \sqrt{2}$). By the ray-averaging inequality (`refs/neon-notes.md` §4.1, lines 780–786) and dyadic decomposition $B_{2r}(\hat x)\setminus\{\hat x\} = \bigsqcup_{m=0}^\infty\{2^{-m}r < |\zeta - \hat x| \le 2^{-m+1}r\}$ (each outer radius $2^{-m+1}r \le \sqrt{2}$),
   $$
   \frac{2}{\pi}\int_{B_{2r}(\hat x)}\frac{|Dv(\zeta)|_F}{|\zeta - \hat x|}\,d\zeta \ \le\ \frac{2}{\pi}\sum_{m=0}^\infty \frac{\pi(2^{-m+1}r)^2}{2^{-m}r}\,M_2(|Dv|_F)(\hat x) \ =\ 16\,r\,M_2(|Dv|_F)(z_1),
   $$
   hence $|v(z_1) - v(z_2)| \le 16\,d(z_1, z_2)\big(M_2(|Dv|_F)(z_1) + M_2(|Dv|_F)(z_2)\big)$.
3. *Integration along the reversed flow:* Let $\Psi_t$ be the flow of $\tilde b(t,z) := -b(1-t,z)$ ($\Psi_0 = \mathrm{id}$, $\Psi_1 = \Psi$). Assume first $\varepsilon > 0$. Fix $u,v\in\mathbb T^2$ and put $f(t) := \log d_\varepsilon(\Psi_t u, \Psi_t v)$, which is Lipschitz on $[0,1]$. At any $t\in(0,1)$ where $f'(t)$ exists: if $d(\Psi_t u, \Psi_t v) < \varepsilon$, then $f'(t) = 0$; if $d(\Psi_t u, \Psi_t v) \ge \varepsilon$, pick lifts $\hat w_1, \hat w_2\in\mathbb R^2$ of $\Psi_t u, \Psi_t v$ with $|\hat w_1 - \hat w_2| = d(\Psi_t u, \Psi_t v)$ and let $\hat w_i(s)$ follow the lifted ODE $\frac{d}{ds}\hat w_i(s) = \tilde b(s, \hat w_i(s))$ from $\hat w_i(t) = \hat w_i$. Since $d_\varepsilon(\Psi_{t+h}u, \Psi_{t+h}v) \le \max(|\hat w_1(t+h) - \hat w_2(t+h)|, \varepsilon)$ for all $h > 0$ with equality at $h = 0$, letting $h\downarrow 0^+$ gives
   $$
   f'(t) \ \le\ \frac{|\tilde b(t, \Psi_t u) - \tilde b(t, \Psi_t v)|}{d(\Psi_t u, \Psi_t v)} \ \le\ 16\,\Big(M_2(|D_x\tilde b(t)|_F)(\Psi_t u) + M_2(|D_x\tilde b(t)|_F)(\Psi_t v)\Big).
   $$
   Integrating $\log^+\frac{d_\varepsilon(\Psi u,\Psi v)}{d_\varepsilon(u,v)} \le \int_0^1 (f'(t))_+\,dt$ against $\pi$ (using area preservation of $\Psi_t$, $\pi_1,\pi_2 \le \mathrm{Leb}$, step 1 with $a(t) := \|D_x\tilde b(t)\|_{L^1(\mathbb T^2)}$, and Jensen's inequality on $[0,1]$ for the concave function $a\mapsto a(1 + \log(1 + M_\infty/a))$) gives (6.1) for $\varepsilon > 0$. The case $\varepsilon = 0$ follows by Fatou's lemma as $\varepsilon\downarrow 0^+$.
4. *Spatially mollified fields $v_\sigma = \sigma(u *_x \rho_\sigma)$:* Writing $D_x v_\sigma(x) = \sigma\int_{\mathbb R^2} u(x - y)\otimes\nabla\rho_\sigma(y)\,dy = \int_{B_1(0)} u(x - \sigma w)\otimes\nabla\rho_1(w)\,dw$, Minkowski's inequality gives $|D_x v_\sigma(x)|_F \le \int_{B_1(0)} |u(x-\sigma w)|\,|\nabla\rho_1(w)|\,dw \le U_0\|\nabla\rho_1\|_{L^1(\mathbb R^2)} = M_*$ for all $x\in\mathbb T^2$ and $\sigma > 0$. $\square$

**Corollary 6.2 (Inclusion of exact spatially mollified obstruction flows in Theorem 4.3).** *Fix $M_* \ge 1$. In Theorem 4.3, allow each step $f_k$ to be additionally the time-one map of any smooth divergence-free field $b_k$ satisfying $\sup_{t\in[0,1]}\|D_x b_k(t)\|_{L^\infty(\mathbb T^2)} \le M_*$ (including the exact spatially mollified elliptic obstruction flows of `refs/elliptic-vortex-approximation.pdf` for arbitrary $\sigma > 0$), charged solely by its exact $L^1$ cost $a_k := \operatorname{cost}(b_k)$. Setting $C_* := 7200(1 + \log M_*)$, we have*
$$
\frac{\kappa}{16} L \ \le\ C_*\,A\left(1 + \log\!\left(1 + \frac{N}{A}\right)\right), \qquad \text{hence} \qquad
A \ >\ \frac{\kappa L}{32\,C_*\left(1 + \log\!\left(1 + \frac{16\,C_*\,N}{\kappa L}\right)\right)}.
$$

*Proof.* For $a_k > 0$ and $M_* \ge 1$, $1 + \frac{M_*}{a_k} \le M_*(1 + \frac{1}{a_k})$, so $7200 a_k(1 + \log(1 + M_*/a_k)) \le 7200(1 + \log M_*)\,a_k(1 + \log(1 + 1/a_k)) = C_* a_k(1 + \log(1 + 1/a_k))$ (which also dominates $120 > 48$ from Theorem 4.3). Telescoping and inverting as in Theorem 2.5 yields the bound. $\square$

---

### 6.2 Numerical Verification of Proposition 6.1 on Spatially Mollified Elliptic Obstruction Flows [NUMERICAL]

Verified in `test_mollified_obstruction_vortex` in `scripts/verify_elliptic_convex_and_shear_bianchini.c`: for $H(x) = (1 - x_1^2/a^2 - x_2^2/b^2)_+$ ($a = 1/4, b = 1/16$), $u = J\nabla H$, $\rho_1(y) = \frac{4}{\pi}(1-|y|^2)_+^3$, and $v_\sigma = \sigma(u *_x \rho_\sigma)$ across $\sigma \in \{0.020, 0.008, 0.003\}$, the $L^1$ cost decayed linearly ($\operatorname{cost}(v_\sigma) \in \{0.7815, 0.3674, 0.1480\}$) while $\|D_x v_\sigma\|_{L^\infty(\mathbb T^2)} \in \{32.59, 35.40, 35.84\}$ remained uniformly bounded as $\sigma\downarrow 0$.

---

## 7. Universal Displacement Pair-Stretching, Calderón–Poincaré Oscillation Reduction, and Trajectory Functionals for General Smooth Divergence-Free Flows (2026-11-26 16:51 EST)

By Theorem 3.4, a general smooth divergence-free velocity field cannot be split at a single scale into a bounded number of periodic shears plus small-diameter pieces at bounded cost multiple. We therefore develop direct, decomposition-free tools that apply to **every** smooth divergence-free velocity field $b \in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$:
1. A universal static $W^{1,1}$-displacement pair-stretching inequality (**Theorem 7.1**) depending solely on $\|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)}$ (with zero $\varepsilon$- or $L^\infty$-dependence, simultaneously unifying Lemmas 2.2, 2.4, 4.1, and steady transverse-drift + sharp-shear flows);
2. A Lusin / Calderón–Poincaré local oscillation reduction (**Theorem 7.2**) showing that any quantitative decay rate on the superlevel measure $\eta^*(\Lambda)$ of the maximal local Poincaré oscillation of the unit-cost displacement $D(u) = \widehat X_1(u) - u$ (even triple-logarithmic!) directly yields an unconditional lower bound on $M(\varepsilon)$ for all smooth divergence-free flows, together with the dual unit-cost Bianchini reduction (**Proposition 7.3**);
3. Two trajectory-level weak-$(1,1)$ / segment estimates for arbitrary smooth divergence-free flows (**Proposition 7.4**): placing $\sup_{s\ge\varepsilon}$ outside the time integral reduces the moving-shear-front blowup of Crippa–De Lellis from $\Theta(L)$ to $O(\log L)$, and resetting the relative flow Jacobian whenever $|D_z(X_t\circ X_{\tau_r}^{-1}) - I|_F$ reaches $1$ yields a canonical trajectory partition of total count $\int_{\mathbb T^2} m(u)\,du \le 2\,\operatorname{cost}(b)$;
4. A sharp small-cost obstruction (**Proposition 7.5**) proving that $1$-homogeneous pair-stretching bounds fail at rate $\Omega(L\,\operatorname{cost}(b))$ even on a single smooth shear of cost $2\varepsilon$ (and instantaneously at rate $\frac18 L\|D_x b\|_{L^1}$ at unit cost), establishing that finite-cost chunking ($\operatorname{cost}(b) = \Theta(1)$) or superlinear cost dependence is strictly necessary.

---

### 7.1 Universal $W^{1,1}$ Displacement Bound, Calderón–Poincaré Oscillation Reduction, and Dual Bianchini Reduction [PROVED]

For any smooth velocity field $b \in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$, let $\widehat X_t : \mathbb R^2 \to \mathbb R^2$ be its lifted flow solving $\partial_t\widehat X_t(\hat u) = b(t, \widehat X_t(\hat u))$ with $\widehat X_0(\hat u) = \hat u$. Because $b(t,\cdot)$ is $\mathbb Z^2$-periodic, $\widehat X_t(\hat u + n) - n$ solves the same ODE with initial value $\hat u$ for every $n\in\mathbb Z^2$, so $\widehat X_t(\hat u + n) = \widehat X_t(\hat u) + n$ for all $(t,\hat u)\in[0,1]\times\mathbb R^2$. Consequently, the lifted time-one displacement
$$
D(\hat u) \ :=\ \widehat X_1(\hat u) - \hat u
$$
is smooth and $\mathbb Z^2$-periodic on $\mathbb R^2$ (hence well-defined in $C^\infty(\mathbb T^2;\mathbb R^2)$), with $D_u D(u) = D_u\widehat X_1(u) - I$.

**Theorem 7.1 (Universal static $W^{1,1}$ displacement pair-stretching bound).** *Let $b \in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ have flow $X_t$ and lifted time-one displacement $D(u) = \widehat X_1(u) - u$, and set $a := \int_{\mathbb T^2} |D_u\widehat X_1(u) - I|_F\,du$. Then for every $\varepsilon > 0$ and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le \mathrm{Leb}$,*
$$
\iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}\,d\pi(u, v)
\ \le\ 2\log(1 + 3600\,a) + 7200\,a\log\!\left(1 + \frac{1}{3600\,a}\right)
\ \le\ 7200\,a\left(2 + \log^+\frac{1}{3600\,a}\right),
\tag{7.1}
$$
*where the middle expression is interpreted as $0$ when $a = 0$.*

*Proof.* If $a = 0$, then $D$ is constant on $\mathbb R^2$, so $d(X_1 u, X_1 v) = d(u, v)$ for all $u,v\in\mathbb T^2$ and the left-hand side vanishes. Assume $a > 0$. For any $u,v\in\mathbb T^2$ with $u\ne v$, choose lifts $\hat u, \hat v \in \mathbb R^2$ such that $|\hat v - \hat u| = d(u, v) \in (0, 1/\sqrt{2}]$. Since $X_1 u = \widehat X_1(\hat u)\bmod\mathbb Z^2$ and $X_1 v = \widehat X_1(\hat v)\bmod\mathbb Z^2$, Proposition 6.1 Step 2 applied to the $\mathbb Z^2$-periodic smooth field $D$ gives
$$
d(X_1 u, X_1 v) \ \le\ \big|\widehat X_1(\hat v) - \widehat X_1(\hat u)\big| \ \le\ |\hat v - \hat u| + |D(\hat v) - D(\hat u)|
\ \le\ d(u, v)\Big(1 + 16\,M_2(|D_u D|_F)(u) + 16\,M_2(|D_u D|_F)(v)\Big).
$$
Hence $d_\varepsilon(X_1 u, X_1 v) \le d_\varepsilon(u, v)\big(1 + 16 M_2(|D_u D|_F)(u) + 16 M_2(|D_u D|_F)(v)\big)$ for all $u,v\in\mathbb T^2$, and using $\log(1 + x + y) \le \log(1 + x) + \log(1 + y)$ ($x,y\ge 0$) yields
$$
\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}
\ \le\ \log\big(1 + 16\,M_2(|D_u D|_F)(u)\big) + \log\big(1 + 16\,M_2(|D_u D|_F)(v)\big).
$$
By Proposition 6.1 Step 1, $|\{u\in\mathbb T^2 : M_2(|D_u D|_F)(u) > \lambda\}| \le \min(1, \frac{225 a}{\lambda})$ for all $\lambda > 0$. Integrating against $\pi$ ($\pi_1, \pi_2 \le \mathrm{Leb}$) and splitting layer-cake integration at $\lambda_0 := 225 a$ gives
$$
\int_{\mathbb T^2}\log\big(1 + 16\,M_2(|D_u D|_F)(u)\big)\,du
\ \le\ \int_0^{225 a}\frac{16}{1 + 16\lambda}\,d\lambda + \int_{225 a}^\infty \frac{16\cdot 225 a}{\lambda(1 + 16\lambda)}\,d\lambda
\ =\ \log(1 + 3600\,a) + 3600\,a\log\!\left(1 + \frac{1}{3600\,a}\right).
$$
Multiplying by $2$ yields the first inequality in (7.1), and $\log(1 + 3600 a) \le 3600 a$ together with $\log(1 + \frac{1}{3600 a}) \le \log 2 + \log^+\frac{1}{3600 a} < 1 + \log^+\frac{1}{3600 a}$ gives the second. $\square$

For a general smooth divergence-free flow $b$, local hyperbolic or multi-stage stirring inside small regions can make $\|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)}$ large even when $\operatorname{cost}(b) \le 1$, while $D$ itself remains small outside a small exceptional set. Replacing $M_2(|D_u D|_F)$ by Calderón's maximal local Poincaré oscillation eliminates all interior Jacobian blowup cleanly:

**Theorem 7.2 (Calderón–Poincaré oscillation reduction for $\Lambda^*(\varepsilon)$ and $M(\varepsilon)$ on general smooth divergence-free flows).** *For any zero-mean smooth divergence-free velocity field $b \in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ ($\int_{\mathbb T^2} b(t,z)\,dz = 0$ for all $t\in[0,1]$) with lifted displacement $D(\hat u) = \widehat X_1(\hat u) - \hat u$, define the $\mathbb Z^2$-periodic lower semicontinuous oscillation maximal function*
$$
\mathcal M_{\mathrm{osc}}(D)(u) \ :=\ \sup_{0 < \rho \le \sqrt{2}} \frac{1}{\rho}\fint_{B_\rho(\hat u)}\big|D(\zeta) - (D)_{B_\rho(\hat u)}\big|\,d\zeta, \qquad (D)_B := \fint_B D,
$$
*and for $\Lambda > 0$ set $E_\Lambda(b) := \{u\in\mathbb T^2 : \mathcal M_{\mathrm{osc}}(D)(u) > \Lambda\}$ and $F_\Lambda(b) := \mathbb T^2\setminus E_\Lambda(b)$. Then:*
1. *(Pointwise Lipschitz bound on $F_\Lambda(b)$ and layer-cake pair-stretching estimate)* *For all $u,v\in F_\Lambda(b)$ and lifts $\hat u,\hat v\in\mathbb R^2$ with $|\hat v - \hat u| = d(u,v)$, one has $|D(\hat v) - D(\hat u)| \le 32\Lambda\,d(u,v)$. Consequently, for every $\varepsilon \in (0, 1/64)$ and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le \mathrm{Leb}$,*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}\,d\pi(u, v)
   \ \le\ \inf_{\Lambda > 0}\Big\{2\,\big|E_\Lambda(b)\big|\,L + \log(1 + 32\Lambda)\Big\},
   \tag{7.2a}
   $$
   *and more sharply, without choosing a single cutoff $\Lambda$,*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}\,d\pi(u, v)
   \ \le\ 2\int_{\mathbb T^2}\min\Big(L,\ \log\big(1 + 32\,\mathcal M_{\mathrm{osc}}(D)(u)\big)\Big)\,du
   \ =\ 2\int_0^{(e^L - 1)/32}\frac{32\,\big|E_\lambda(b)\big|}{1 + 32\lambda}\,d\lambda.
   \tag{7.2b}
   $$
2. *(Quantitative reduction of $M(\varepsilon)$ to $\eta^*(\Lambda)$ and borderline divergence)* *Define the unit-cost oscillation tail*
   $$
   \eta^*(\Lambda) \ :=\ \sup\Big\{\big|E_\Lambda(b)\big| : b\in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2),\ \operatorname{div}_x b = 0,\ \int_{\mathbb T^2} b(t,\cdot) = 0,\ \operatorname{cost}(b) \le 1\Big\}.
   $$
   *Then for every $\varepsilon \in (0, 1/64)$ ($L = \log(1/\varepsilon) > 4$),*
   $$
   \Lambda^*(\varepsilon) \ \le\ 9 + 2\int_1^L \eta^*(e^x)\,dx.
   \tag{7.3}
   $$
   *In particular, via Proposition 1.3:*
   - *(Borderline lower bound on $\eta^*$)* *For all sufficiently large $L$, $\int_1^L \eta^*(e^x)\,dx \ge \frac{c_0}{2}\log L - \frac92$, so $\int_e^\infty \frac{\eta^*(\Lambda)}{\Lambda}\,d\Lambda = +\infty$ (in particular, $\eta^*(\Lambda)$ cannot decay as $O((\log\Lambda)^{-(1+\delta)})$ for any $\delta > 0$);*
   - *if $\eta^*(\Lambda) \le C/\log\Lambda$ ($\Lambda \ge \Lambda_0$), then $\Lambda^*(\varepsilon) \le C'\log L$ and $M(\varepsilon) \ge c\frac{L}{\log L}$ (and if $\eta^*(\Lambda) \le C\frac{\log\log\Lambda}{\log\Lambda}$, then $\Lambda^*(\varepsilon) \le C'(\log L)^2$ and $M(\varepsilon) \ge c\frac{L}{(\log L)^2}$);*
   - *if $\eta^*(\Lambda) \le C(\log\Lambda)^{-\gamma}$ with $\gamma\in(0,1)$ ($\Lambda \ge \Lambda_0$), then $\Lambda^*(\varepsilon) \le C'_\gamma L^{1-\gamma}$ and $M(\varepsilon) \ge c_\gamma L^\gamma$;*
   - *if $\eta^*(\Lambda) \le C(\log\log\Lambda)^{-\gamma}$ ($\gamma > 0$, $\Lambda \ge \Lambda_0$), then $\Lambda^*(\varepsilon) \le C'_\gamma\frac{L}{(\log L)^\gamma}$ and $M(\varepsilon) \ge c_\gamma(\log L)^\gamma$;*
   - *if $\eta^*(\Lambda) \le C(\log\log\log\Lambda)^{-\gamma}$ ($\gamma > 0$, $\Lambda \ge \Lambda_0$), then $\Lambda^*(\varepsilon) \le C'_\gamma\frac{L}{(\log\log L)^\gamma}$ and $M(\varepsilon) \ge c_\gamma(\log\log L)^\gamma$.*
3. *(A priori elimination of coarse radii $\rho \ge \rho_0$)* *For every zero-mean smooth divergence-free $b$, every $\Lambda > 0$, and every $\rho_0 \in (0, \sqrt{2}]$,*
   $$
   \left|\left\{u\in\mathbb T^2 : \sup_{\rho_0 \le \rho \le \sqrt{2}}\frac{1}{\rho}\fint_{B_\rho(\hat u)}\big|D(\zeta) - (D)_{B_\rho(\hat u)}\big|\,d\zeta > \Lambda\right\}\right|
   \ \le\ \frac{1800\,\operatorname{cost}(b)^2}{\Lambda^2\rho_0^2}.
   \tag{7.4}
   $$

*Proof.*
1. Take $u\ne v \in F_\Lambda(b)$ and lifts $\hat u, \hat v\in\mathbb R^2$ with $r := |\hat v - \hat u| = d(u,v) \in (0, 1/\sqrt{2}]$ (so $2r \le \sqrt{2}$). Put $B_m := B_{2^{-m} r}(\hat u)$ for integers $m\ge 0$. Since $B_{m+1}\subset B_m$ and $|B_m|/|B_{m+1}| = 4$,
   $$
   \big|(D)_{B_{m+1}} - (D)_{B_m}\big| \ \le\ \fint_{B_{m+1}}\big|D(\zeta) - (D)_{B_m}\big|\,d\zeta \ \le\ 4\fint_{B_m}\big|D(\zeta) - (D)_{B_m}\big|\,d\zeta \ \le\ 4\,(2^{-m} r)\,\Lambda.
   $$
   Because $D$ is continuous at $\hat u$, $(D)_{B_m}\to D(\hat u)$ as $m\to\infty$, so summing over $m\ge 0$ gives $|D(\hat u) - (D)_{B_r(\hat u)}| \le 8\Lambda r$, and symmetrically $|D(\hat v) - (D)_{B_r(\hat v)}| \le 8\Lambda r$. Since both $B_r(\hat u)$ and $B_r(\hat v)$ lie inside $B_{2r}(\hat u)$ ($2r\le\sqrt{2}$, $|B_{2r}(\hat u)|/|B_r| = 4$), we also have $|(D)_{B_r(\hat u)} - (D)_{B_{2r}(\hat u)}| \le 4(2r)\Lambda = 8\Lambda r$ and $|(D)_{B_r(\hat v)} - (D)_{B_{2r}(\hat u)}| \le 8\Lambda r$. By the triangle inequality, $|D(\hat v) - D(\hat u)| \le 32\Lambda r = 32\Lambda\,d(u,v)$.
   Splitting $\mathbb T^2\times\mathbb T^2$ at any fixed $\Lambda > 0$ into $F_\Lambda(b)\times F_\Lambda(b)$ ($\pi$-measure $\le 1$, integrand $\le \log(1+32\Lambda)$) and $(E_\Lambda(b)\times\mathbb T^2)\cup(\mathbb T^2\times E_\Lambda(b))$ ($\pi$-measure $\le 2|E_\Lambda(b)|$, integrand $\le \log(\frac{1/\sqrt{2}}{\varepsilon}) < L$) proves (7.2a). Moreover, since $D\in C^\infty(\mathbb T^2)$, $\mathcal M_{\mathrm{osc}}(D)$ is finite everywhere ($\le 2\|D_u D\|_{L^\infty}$); applying the Lipschitz bound at $\Lambda = \lambda_* := \max(\mathcal M_{\mathrm{osc}}(D)(u), \mathcal M_{\mathrm{osc}}(D)(v))$ gives pointwise
   $$
   \log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}
   \ \le\ \min\big(L,\, \log(1 + 32\lambda_*)\big)
   \ \le\ \min\Big(L,\ \log\big(1 + 32\,\mathcal M_{\mathrm{osc}}(D)(u)\big)\Big) + \min\Big(L,\ \log\big(1 + 32\,\mathcal M_{\mathrm{osc}}(D)(v)\big)\Big),
   $$
   and integrating against $\pi$ ($\pi_1,\pi_2\le\mathrm{Leb}$) with Fubini / layer-cake integration yields (7.2b).
2. For any smooth divergence-free $b$ on $[0,1]\times\mathbb T^2$ with $\operatorname{cost}(b)\le 1$, subtracting its spatial mean $\bar v(t) := \int_{\mathbb T^2} b(t,z)\,dz$ via $\tilde b(t,z) := b(t, z + \int_0^t\bar v(s)\,ds) - \bar v(t)$ produces a zero-mean smooth divergence-free field of identical cost $\le 1$ whose time-one map $\widetilde X_1(u) = X_1(u) - \int_0^1\bar v(s)\,ds$ preserves all torus distances $d(\widetilde X_1 u, \widetilde X_1 v) = d(X_1 u, X_1 v)$. Taking the supremum of (7.2b) over all unit-cost $b$ and $\pi$ and splitting $\lambda\in(0, (e^L-1)/32)$ at $\lambda = e$: on $(0, e)$, $\eta^*(\lambda)\le 1$ gives $2\int_0^e \frac{32}{1+32\lambda}\,d\lambda = 2\log(1+32e) \approx 8.954 < 9$, while on $(e, (e^L-1)/32)$ (noting $(e^L-1)/32 < e^L$ and $\frac{32}{1+32\lambda} < \frac{1}{\lambda}$), substituting $\lambda = e^x$ yields $\le 2\int_1^L \eta^*(e^x)\,dx$, proving (7.3).
   Combining (7.3) with $\Lambda^*(\varepsilon) \ge c_0\log L$ (Proposition 1.3(2)) gives $\int_1^L \eta^*(e^x)\,dx \ge \frac{c_0}{2}\log L - \frac92$, proving $\int_e^\infty \frac{\eta^*(\Lambda)}{\Lambda}\,d\Lambda = +\infty$. For the four upper-bound rates, integrate $\eta^*(e^x)$ directly on $[1, L]$ (splitting at $x = \max(e, \log\Lambda_0)$ for the first two, and at $x = \sqrt{L}$ for the last two, since $\log x \ge \frac12\log L$ and $\log\log x \ge \frac12\log\log L$ on $[\sqrt{L}, L]$ for large $L$) and apply Proposition 1.3(1).
3. By Lemma 2.4 of `refs/neon-notes.md` ($\|b(t)\|_{L^2(\mathbb T^2)} \le \sqrt{2}\|D_x b(t)\|_{L^1(\mathbb T^2)}$), Minkowski's integral inequality, and area preservation of $X_t$, $\|D\|_{L^2(\mathbb T^2)} \le \int_0^1 \|b(t, X_t(\cdot))\|_{L^2(\mathbb T^2)}\,dt = \int_0^1\|b(t)\|_{L^2(\mathbb T^2)}\,dt \le \sqrt{2}\,\operatorname{cost}(b)$. For every $\rho\in[\rho_0, \sqrt{2}]$, Cauchy–Schwarz gives $\frac{1}{\rho}\fint_{B_\rho(\hat u)}|D - (D)_{B_\rho}| \le \frac{2}{\rho_0}(\fint_{B_\rho(\hat u)}|D|^2)^{1/2} \le \frac{2}{\rho_0}(M_2(|D|^2)(u))^{1/2}$. Applying Proposition 6.1 Step 1 to $g := |D|^2$ ($\|g\|_{L^1(\mathbb T^2)} = \|D\|_{L^2(\mathbb T^2)}^2 \le 2\,\operatorname{cost}(b)^2$) at level $\frac14\Lambda^2\rho_0^2$ yields $|\{M_2(|D|^2) > \frac14\Lambda^2\rho_0^2\}| \le \frac{225\cdot 2\,\operatorname{cost}(b)^2}{\Lambda^2\rho_0^2/4} = \frac{1800\,\operatorname{cost}(b)^2}{\Lambda^2\rho_0^2}$. $\square$

We also record the Eulerian counterpart of Proposition 1.3 for the truncated Bianchini seminorm $\|\mathbf 1_E\|_{\mathcal B(\delta_0)} = \int_{\delta_0}^{1/4}\int_{\mathbb T^2}|\mathbf 1_E(x) - \fint_{B_r(x)}\mathbf 1_E(y)\,dy|\,dx\,\frac{dr}{r}$ ($\delta_0\in(0,1/4)$), motivated by Theorem 5.1:

**Proposition 7.3 (Dual unit-cost Bianchini reduction $\Gamma^*(\varepsilon)$).** *For $\delta_0 \in (0, 1/4)$, define*
$$
\Gamma^*(\delta_0) \ :=\ \sup\Big\{\big|\|\mathbf 1_{X_1(E)}\|_{\mathcal B(\delta_0)} - \|\mathbf 1_E\|_{\mathcal B(\delta_0)}\big| : b\text{ smooth, }\operatorname{div}_x b = 0,\ \operatorname{cost}(b) \le 1,\ E\subset\mathbb T^2\text{ measurable}\Big\}.
$$
*Then for every $\varepsilon \in (0, 1/16)$,*
$$
M(\varepsilon) \ \ge\ \frac{\frac{1}{16}\log\frac{1}{8\varepsilon} - 1}{\Gamma^*(2\varepsilon)} - 1,
\tag{7.5}
$$
*and there is an absolute constant $c_1 > 0$ such that $c_1\log L \le \Gamma^*(\varepsilon) \le L$ for all sufficiently small $\varepsilon > 0$.*

*Proof.* Let $b$ be smooth and divergence-free with $X_1(A_1)$ $\frac14$-mixed at scale $\varepsilon\in(0,1/16)$. Put $M := \max(1, \lceil\operatorname{cost}(b)\rceil) \le \operatorname{cost}(b) + 1$ and split $[0,1]$ into $0 = t_0 < t_1 < \dots < t_M = 1$ with $\int_{t_{m-1}}^{t_m}\|D_x b(t)\|_{L^1}\,dt \le 1$. Linearly rescaling each interval $[t_{m-1}, t_m]$ to $[0,1]$ gives smooth divergence-free fields $b_m$ of cost $\le 1$ with time-one maps $X_{t_m}\circ X_{t_{m-1}}^{-1}$, so telescoping gives $\|\mathbf 1_{X_1(A_1)}\|_{\mathcal B(2\varepsilon)} - \|\mathbf 1_{A_1}\|_{\mathcal B(2\varepsilon)} \le M\,\Gamma^*(2\varepsilon) \le (\operatorname{cost}(b)+1)\Gamma^*(2\varepsilon)$. For $A_1$, $\mathbf 1_{A_1}$ is constant on $B_r(x)$ outside distance $r$ of $\partial A_1$ (area $4r$), so $\|\mathbf 1_{A_1}\|_{\mathcal B(2\varepsilon)} \le \int_{2\varepsilon}^{1/4}\frac{4r}{r}\,dr \le 1$. For $E_1 := X_1(A_1)$, every $r\in[2\varepsilon, 1/4]$ and $x\in\mathbb T^2$ satisfy $B_{r-\varepsilon}(x) + B_\varepsilon(0)\subset B_r(x)$ with $|B_{r-\varepsilon}(x)| = \pi(r-\varepsilon)^2 \ge \frac14|B_r(x)|$, so averaging $|B_\varepsilon(z)\cap E_1|\ge\frac14|B_\varepsilon|$ and $|B_\varepsilon(z)\cap E_1^c|\ge\frac14|B_\varepsilon|$ over $z\in B_{r-\varepsilon}(x)$ gives $\fint_{B_r(x)}\mathbf 1_{E_1} \in [\frac{1}{16}, \frac{15}{16}]$, hence $|\mathbf 1_{E_1}(x) - \fint_{B_r(x)}\mathbf 1_{E_1}| \ge \frac{1}{16}$ and $\|\mathbf 1_{E_1}\|_{\mathcal B(2\varepsilon)} \ge \frac{1}{16}\log\frac{1}{8\varepsilon}$, proving (7.5). Finally, $|\mathbf 1_E - \fint_{B_r}\mathbf 1_E|\le 1$ gives $\Gamma^*(\varepsilon) \le \log\frac{1}{4\varepsilon} \le L$, while combining (7.5) (evaluated at $\varepsilon/2$) with $M(\varepsilon/2) \le C\frac{L}{\log L}$ (`refs/sweeping-parallel-bands.tex` Corollary 2) gives $\Gamma^*(\varepsilon) \ge c_1\log L$. $\square$

---

### 7.2 Outer-Supremum Trajectory Maximal Bound and Lagrangian Jacobian-Reset Partition [PROVED]

In Crippa–De Lellis's Lagrangian maximal method (`refs/discrete-model-notes.md` §1.3), placing $\sup_{s\ge\varepsilon}$ inside the time integral produces $\int_0^1 M_{\varepsilon,2}(|D_x b(t)|)(X_t u)\,dt = \Theta(L)$ everywhere even on a unit-cost moving shear front $b(t,z) = (0, G_\mu(z_1 - t))$ whose time-one map is a rigid translation. Commuting $\sup_{s\ge\varepsilon}$ outside the time integral restores $O(\log L)$ logarithmic integrability for **every** smooth divergence-free flow, while resetting the relative flow Jacobian whenever $|D_z(X_t\circ X_{\tau_r}^{-1}) - I|_F$ reaches $1$ yields a coordinate-free smooth analogue of the segment partition of `refs/discrete-model-notes.md` §2.2:

**Proposition 7.4 (Outer-supremum trajectory maximal bound and Jacobian-reset segment bound).** *Let $b \in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$, with flow $X_t$.*
1. *(Outer-supremum trajectory maximal operator)* *For $\varepsilon \in (0, 1/4)$, put $K_\varepsilon := \lceil\log_2(\sqrt{2}/\varepsilon)\rceil$ and define (using the $\mathbb Z^2$-periodic lift of $|D_x b|_F$)*
   $$
   \mathcal H_\varepsilon(u) \ :=\ \sup_{\varepsilon \le s \le \sqrt{2}} \int_0^1 \left(\fint_{B_s(X_t u)} |D_x b(t, \zeta)|_F\,d\zeta\right) dt \qquad (u\in\mathbb T^2).
   $$
   *Then for every $\lambda > 0$,*
   $$
   \big|\{u\in\mathbb T^2 : \mathcal H_\varepsilon(u) > \lambda\}\big| \ \le\ \min\!\left(1,\ \frac{4(K_\varepsilon + 1)\,\operatorname{cost}(b)}{\lambda}\right),
   \tag{7.6}
   $$
   *and consequently*
   $$
   \int_{\mathbb T^2} \log\big(1 + \mathcal H_\varepsilon(u)\big)\,du \ \le\ \log\big(1 + 4(K_\varepsilon + 1)\,\operatorname{cost}(b)\big) + 1.
   \tag{7.7}
   $$
2. *(Lagrangian Jacobian-reset counter)* *For each $u\in\mathbb T^2$, define $0 = \tau_0(u) < \tau_1(u) < \dots < \tau_{m(u)}(u) \le 1$ inductively by*
   $$
   \tau_{r+1}(u) \ :=\ \inf\Big\{t\in(\tau_r(u), 1] : \big|D_z\big(\widehat X_t\circ\widehat X_{\tau_r(u)}^{-1}\big)(\widehat X_{\tau_r(u)} u) - I\big|_F \ge 1\Big\},
   $$
   *stopping at $m(u)\ge 0$ when the set in braces is empty. Then $m : \mathbb T^2 \to \mathbb Z_{\ge 0}$ is bounded and Borel measurable, satisfies $m(u) \le 2\int_0^1 |D_x b(t, X_t u)|_F\,dt$ for every $u\in\mathbb T^2$, and hence*
   $$
   \int_{\mathbb T^2} m(u)\,du \ \le\ 2\,\operatorname{cost}(b).
   \tag{7.8}
   $$

*Proof.*
1. Put $s_k := 2^{-k}\sqrt{2}$ for $k = 0, 1, \dots, K_\varepsilon$, and $h_k(u) := \int_0^1 (\fint_{B_{s_k}(X_t u)} |D_x b(t,\zeta)|_F\,d\zeta)\,dt$. For every $s\in[\varepsilon, \sqrt{2}]$, $k := \lfloor\log_2(\sqrt{2}/s)\rfloor \in \{0, \dots, K_\varepsilon\}$ satisfies $s \le s_k < 2s$, so $B_s(X_t u)\subset B_{s_k}(X_t u)$ with $|B_{s_k}|/|B_s| \le 4$; integrating over $t\in[0,1]$ and taking $\sup_{s\in[\varepsilon,\sqrt{2}]}$ gives $\mathcal H_\varepsilon(u) \le 4\max_{0\le k\le K_\varepsilon} h_k(u)$ (which is measurable as a finite maximum of continuous functions). For each $k$, area preservation of $X_t$ and Tonelli's theorem give
   $$
   \int_{\mathbb T^2} h_k(u)\,du = \int_0^1 \int_{\mathbb T^2}\left(\fint_{B_{s_k}(z)} |D_x b(t,\zeta)|_F\,d\zeta\right) dz\,dt = \int_0^1 \|D_x b(t)\|_{L^1(\mathbb T^2)}\,dt = \operatorname{cost}(b).
   $$
   Markov's inequality and a union bound over $0\le k\le K_\varepsilon$ give $|\{\mathcal H_\varepsilon > \lambda\}| \le \sum_{k=0}^{K_\varepsilon} |\{h_k > \lambda/4\}| \le \frac{4(K_\varepsilon+1)\operatorname{cost}(b)}{\lambda}$, proving (7.6). Splitting $\int_0^\infty \frac{|\{\mathcal H_\varepsilon > \lambda\}|}{1+\lambda}\,d\lambda$ at $\lambda_0 := 4(K_\varepsilon+1)\operatorname{cost}(b)$ gives $\le \log(1+\lambda_0) + \int_{\lambda_0}^\infty \frac{\lambda_0}{\lambda^2}\,d\lambda \le \log(1+\lambda_0) + 1$ (and $0$ if $\lambda_0 = 0$), proving (7.7).
2. Put $M_\infty := \sup_{[0,1]\times\mathbb T^2}|D_x b|_F < \infty$. On any $[s,t]\subset[0,1]$, Gronwall's inequality gives $|D_z(\widehat X_t\circ\widehat X_s^{-1})(z) - I|_F \le e^{M_\infty(t-s)} - 1$, so $\tau_{r+1}(u) - \tau_r(u) \ge \frac{\log 2}{M_\infty}$ for all $0\le r < m(u)$, whence $m(u) \le N_* := \lfloor M_\infty/\log 2\rfloor$. By continuity of $(s,t,z)\mapsto |D_z(\widehat X_t\circ\widehat X_s^{-1})(z) - I|_F$ on $[0,1]^2\times\mathbb T^2$ and induction on $r$, $\{\tau_r \le t\} = \{\tau_{r-1} \le t \text{ and } \max_{\eta\in[\tau_{r-1}, t]} |D_z(\widehat X_\eta\circ\widehat X_{\tau_{r-1}}^{-1})(\widehat X_{\tau_{r-1}} u) - I|_F \ge 1\}$ is Borel measurable for every $r\ge 1$, so $m(u) = \sum_{r=1}^{N_*}\mathbf 1_{\{\tau_r(u)\le 1\}}$ is Borel measurable. For each $0\le r < m(u)$ and $t\in[\tau_r(u), \tau_{r+1}(u)]$, $J_{r,t}(u) := D_z(\widehat X_t\circ\widehat X_{\tau_r(u)}^{-1})(\widehat X_{\tau_r(u)} u)$ solves $\partial_t J_{r,t}(u) = D_x b(t, X_t u) J_{r,t}(u)$ with $J_{r,\tau_r(u)}(u) = I$ and $\|J_{r,t}(u)\|_{\mathrm{op}} \le 1 + |J_{r,t}(u) - I|_F \le 2$. Using $|AB|_F \le |A|_F \|B\|_{\mathrm{op}}$,
   $$
   1 = \big|J_{r,\tau_{r+1}(u)}(u) - I\big|_F \le \int_{\tau_r(u)}^{\tau_{r+1}(u)} |D_x b(t, X_t u)|_F\,\|J_{r,t}(u)\|_{\mathrm{op}}\,dt \le 2\int_{\tau_r(u)}^{\tau_{r+1}(u)} |D_x b(t, X_t u)|_F\,dt.
   $$
   Summing over the disjoint intervals $(\tau_r(u), \tau_{r+1}(u))$ ($0\le r < m(u)$) gives $m(u) \le 2\int_0^1 |D_x b(t, X_t u)|_F\,dt$, and integrating over $u\in\mathbb T^2$ via area preservation of $X_t$ proves (7.8). $\square$

---

### 7.3 Sharp Small-Cost and Instantaneous Pair-Stretching Obstruction on Smooth Shears [PROVED]

We prove an explicit counterexample showing that no positively $1$-homogeneous bound $\iint \log\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u,v)}\,d\pi \le o(L)\,\operatorname{cost}(b)$ can hold for small-cost smooth flows (nor can any instantaneous derivative bound $\frac{d}{dt}\iint \log d_\varepsilon(X_t u, X_t v)\,d\pi \le o(L)\|D_x b(t)\|_{L^1}$ hold even at unit cost), complementing HSSS §6's Bianchini counterexample:

**Proposition 7.5 ($45^\circ$-tilted pairing obstruction for small-cost and instantaneous pair-stretching).** *For every $\varepsilon \in (0, 1/32)$, there exist a smooth steady zero-mean divergence-free vertical shear $b(z_1, z_2) = (0, G(z_1))$ on $\mathbb T^2$ with $\operatorname{cost}(b) = 2\varepsilon$ and a deterministic measure-preserving pairing $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le \mathrm{Leb}$ such that:*
1. *(Small-cost finite-time $\Omega(L\,\operatorname{cost}(b))$ stretch)* *The time-one map $X_1$ of $b$ satisfies*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} \log\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}\,d\pi(u, v) \ \ge\ \frac{1}{12}\,\operatorname{cost}(b)\,\log\frac{1}{8\varepsilon}.
   \tag{7.9}
   $$
2. *(Unit-cost instantaneous $\Theta(L)$ derivative)* *Rescaling to the unit-cost field $\tilde b := \frac{1}{2\varepsilon} b$ ($\operatorname{cost}(\tilde b) = 1$, flow $\widetilde X_t$) on the same coupling $\pi$,*
   $$
   \left.\frac{d}{dt}\right|_{t=0} \iint_{\mathbb T^2\times\mathbb T^2} \log d_\varepsilon(\widetilde X_t u, \widetilde X_t v)\,d\pi(u, v) \ =\ \frac{1}{8}\log\frac{1}{8\varepsilon}\,\|D_x\tilde b\|_{L^1(\mathbb T^2)},
   \tag{7.10}
   $$
   *even though at $t = 1$ the integrated stretch of $\tilde b$ is at most $48$ by Lemma 2.4.*

*Proof.* Fix $\chi \in C^\infty(\mathbb R)$ with $\chi(s) = -\frac12$ for $s \le -1$, $\chi(s) = +\frac12$ for $s \ge 1$, $\chi(-s) = -\chi(s)$ (odd), and $\chi' \ge 0$ (so $\int_{-1}^1 \chi' = 1$). Put $\mu := \varepsilon/2 < 1/64$, and define the $1$-periodic smooth odd-shifted profile $G$ on $[-1/4, 3/4)$ by $G(z_1) := \varepsilon\chi(z_1/\mu)$ for $z_1\in[-1/4, 1/4]$ and $G(z_1) := -\varepsilon\chi((z_1 - 1/2)/\mu)$ for $z_1\in[1/4, 3/4)$. Note $G\equiv +\varepsilon/2$ near $z_1 = 1/4$, $G\equiv -\varepsilon/2$ near $z_1 = -1/4\equiv 3/4$, $\int_{\mathbb T} G(z_1)\,dz_1 = 0$ by oddness of $\chi$, and $b(z_1, z_2) := (0, G(z_1))$ has $\operatorname{cost}(b) = \int_{-1/4}^{3/4}|G'(z_1)|\,dz_1 = 2\varepsilon$.
Let $U_- := (-1/8, -\varepsilon)\times\mathbb T$, define the diffeomorphism $T : U_- \to (\varepsilon, 1/8)\times\mathbb T$ by $T(u_1, u_2) := (-u_1,\, u_2 - 2u_1 \bmod 1)$ ($\det DT = -1$, so $T$ preserves area), and set $\pi := (\mathrm{id}\times T)_\#(\mathbf 1_{U_-}\mathrm{Leb})$, which has both marginals $\le\mathrm{Leb}$. For $u = (-\delta, z_2 - \delta)\in U_-$ ($\delta = -u_1 \in (\varepsilon, 1/8)$) and $v = T(u) = (+\delta, z_2 + \delta)$, since $\mu = \varepsilon/2 < \varepsilon < \delta < 1/8 < 1/2 - \mu$, we have $G(-\delta) = -\varepsilon/2$ and $G(+\delta) = +\varepsilon/2$. Along the flow $X_t(z_1, z_2) = (z_1, z_2 + t G(z_1))$ ($t\in[0,1]$), the shortest torus lift of $X_t(v) - X_t(u)$ is $(2\delta, 2\delta + t\varepsilon) \in (0, 1/4)\times(0, 5/16) \subset (-1/2, 1/2)^2$, with length $r_t(\delta) := \sqrt{4\delta^2 + (2\delta + t\varepsilon)^2} \ge 2\sqrt{2}\,\delta > \varepsilon$, so $d_\varepsilon(X_t u, X_t v) = r_t(\delta)$.
At $t = 1$, using $\frac{r_1(\delta)^2}{r_0(\delta)^2} = 1 + \frac{\varepsilon}{2\delta} + \frac{\varepsilon^2}{8\delta^2} > 1 + \frac{\varepsilon}{2\delta}$ and $\log(1 + x) \ge \frac{x}{1+x} \ge \frac23 x$ for $x = \frac{\varepsilon}{2\delta} \in (0, 1/2)$,
$$
\iint_{\mathbb T^2\times\mathbb T^2} \log\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}\,d\pi(u, v)
\ =\ \int_\varepsilon^{1/8} \frac12\log\!\left(1 + \frac{\varepsilon}{2\delta} + \frac{\varepsilon^2}{8\delta^2}\right) d\delta
\ \ge\ \int_\varepsilon^{1/8} \frac{\varepsilon}{6\delta}\,d\delta
\ =\ \frac{1}{12}\,\operatorname{cost}(b)\,\log\frac{1}{8\varepsilon},
$$
proving (7.9). For $\tilde b = \frac{1}{2\varepsilon} b$, $\widetilde X_t(v) - \widetilde X_t(u)$ has shortest lift $(2\delta, 2\delta + \frac{t}{2})$ for $t\in[0, 1/4]$, with length $\tilde r_t(\delta) = \sqrt{4\delta^2 + (2\delta + t/2)^2} > \varepsilon$, and differentiating under the integral sign at $t = 0$ ($\left.\partial_t\log\tilde r_t(\delta)\right|_{t=0} = \frac{\delta}{8\delta^2} = \frac{1}{8\delta}$) gives $\int_\varepsilon^{1/8}\frac{1}{8\delta}\,d\delta = \frac18\log\frac{1}{8\varepsilon}$, proving (7.10). $\square$

---

### 7.4 Diagnostic Analysis of Four Structural Obstructions Tested Toward the General Case [HEURISTIC]

We record four key mechanisms uncovered while stress-testing general-flow candidate bounds:
1. **Heuristic asymptotic $\eta^*(\Lambda) \asymp \frac{\log\log\Lambda}{\log\Lambda}$ vs. fixed-flow vs. supremum layer-cake bounds in Theorem 7.2:** On a unit-cost window $[s_0, s_0 + 1/B]$ of `refs/sweeping-parallel-bands.tex` with parameter $B \gg 1$ and $J = B$ ($h = B^{-B}$), activity is confined to a strip $S$ of area $\asymp 1/B$ inside which $D(u)$ oscillates by $\Omega(1)$ across period $h = B^{-B}$, giving $\mathcal M_{\mathrm{osc}}(D) \gtrsim B^B =: \Lambda$ on area $\frac{1}{B} \asymp \frac{\log\log\Lambda}{\log\Lambda}$. Notice the contrast between the three bounds of Theorem 7.2:
   - Single-threshold truncation (7.2a) at $\eta^*(\Lambda) \asymp \frac{\log\log\Lambda}{\log\Lambda}$ optimizes at $\log\Lambda \asymp \sqrt{L\log L}$, giving only $M(\varepsilon) \gtrsim \sqrt{L/\log L}$.
   - Taking the supremum over $b$ inside the layer-cake integral (7.3) with $\eta^*(\Lambda) \asymp \frac{\log\log\Lambda}{\log\Lambda}$ gives $\int_e^L \frac{\log x}{x}\,dx = \frac12(\log L)^2$, yielding $M(\varepsilon) \gtrsim \frac{L}{(\log L)^2}$.
   - Evaluating the fixed-flow integral (7.2b) directly on a single unit-cost slice $b$ of `refs/sweeping-parallel-bands.tex` ($|E_\lambda(b)| \lesssim 1/B$ for $\lambda \lesssim B^B$, decaying outside $S$) gives $\int_1^{B^B} \frac{1}{B}\frac{d\lambda}{\lambda} = \log B \asymp \log L$ — matching the sharp $\Omega(L/\log L)$ target with zero loss! *(Update, Theorem 9.1 below: for the raw $L^1$-mean operator $\mathcal M_{\mathrm{osc}}(D)$, both $\eta^*(\Lambda) \to 0$ and uniform $O(\log L)$ control of (7.2b) over all unit-cost flows are **refuted** by multi-stage dipole spikes ($\eta^*(\Lambda) \equiv 1$, eq. (9.2)); replacing $\mathcal M_{\mathrm{osc}}(D)$ by the $7/8$-concentration operator $\mathcal M_{\mathrm{conc}}(D)$ in Theorem 8.1 eliminates that obstruction and restores the $O(1 + \log L)$ fixed-flow target, proved for every unit-cost slice of `refs/sweeping-parallel-bands.tex` in Theorem 10.2 below.)*
2. **"Parasitic nearby shear" on active dyadic doubling intervals:** Let $M(t) = \max_{0\le s\le t} d_\varepsilon(X_s u, X_s v)$ be the running maximum pair distance, and for each $k$ let $(\tilde\tau_k, \tau_{k-1})$ be the last-exit-to-first-hit interval on which $2^{-k} \le d(X_t u, X_t v) \le 2^{-k+1}$ (pairwise disjoint in $t$). Even starting from $d(u, T u) < \varepsilon$, one can prepare at cost $O(1)$ (using $2^k$ localized flows of total cost $2^{-k/2}$ in squares of side $2^{-k}$ adjacent to $\{z_1 = 0\}$ for $k \ge 10$) pairs of separation $d \asymp |z_1|$ along $\{z_1 = 0\}$, and then apply the sum of a gentle hyperbolic strain $b_{\mathrm{strain}}(z) = (\ln 2\,z_1, -\ln 2\,z_2)$ and a unit-cost sharp shear at $\{z_1 = 0\}$. Because $b_{\mathrm{strain}}$ actively doubles every pair in $t\in[0,1]$, all dyadic scales adjacent to $\{z_1 = 0\}$ are simultaneously active, causing isotropic Riesz balls $B_{4\cdot 2^{-k}}(X_t u)$ to sum to $\Omega(L)$ at unit cost even though every pair stretches by only $\log 2$.
3. **Transverse-drift smearing vs. time-integrated Eulerian Calderón–Zygmund truncation:** If one defines a time-independent bad set $U_\Lambda = \{M_2(\int_0^1 |D_x b(t)|_F\,dt) > \Lambda\}$ ($|U_\Lambda| \le 225/\Lambda$) and extends the stream function across $U_\Lambda$ by Whitney affine interpolation, then on the steady zero-mean field $b(z_1, z_2) = (\sin(2\pi z_2), G_\mu(z_1))$ ($\mu \ll \varepsilon$, $\operatorname{cost}(b) = O(1)$), an $O(1)$ area of trajectories crosses $U_\Lambda$ transversely during $t\in[0,1]$ ($|E_{\mathrm{visit}}| = \Omega(1)$). Crucially, however, that same transverse speed $|\sin(2\pi z_2)|$ limits dwell time inside the $\mu$-collar to $O(\mu/|\sin(2\pi z_2)|)$, smearing the jump in Lagrangian coordinates so that $\|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)} = O(1)$ uniformly as $\mu\downarrow 0$ — where **Theorem 7.1** bounds pair stretching by $O(1)$ directly!
4. **Scale invariance of parallel box-rescaling for upper-bound constructions:** Testing whether recursive parallelization can beat $O(L/\log L)$: if a smooth divergence-free flow $v_0$ compactly supported in $(-1/2, 1/2)^2$ has cost $M_0$ and refines the half-square to horizontal stripes of period $h_1$, tiling $\mathbb T^2$ at stage $2$ by $1/h_1^2$ squares of side $h_1$ containing rescaled copies $h_1 v_0(t, (z - c_{i,j})/h_1)$ costs $\frac{1}{h_1^2}\cdot h_1^2 M_0 = M_0$ and refines period $h_1 \mapsto h_1^2$. Iterating $K$ stages gives period $h_1^K$ ($\log(1/h_K) = K\log(1/h_1)$) at cost $K M_0$, leaving the ratio $\frac{\log(1/\text{period})}{\operatorname{cost}} = \frac{\log(1/h_1)}{M_0}$ unchanged rather than compounding super-exponentially.

---

### 7.5 Numerical Verification of Theorems 7.1–7.2 and Propositions 7.4–7.5 [NUMERICAL]

Verified in `scripts/verify_displacement_and_trajectory_bounds.c` (`clang -O2 -lm`):
1. **Theorem 7.1 & transverse-collar smearing (`test_theorem_7_1`):**
   - On the coupled steady field $b(z_1, z_2) = (0.35\sin(2\pi z_2), G_\mu(z_1))$ across $\mu \in \{0.04, 0.01, 0.0025\}$, the collar-visit area stayed macroscopic ($0.5842, 0.4640, 0.4293$) while $\|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)} \in \{2.3467, 2.3043, 2.2229\}$ remained uniformly $O(1)$ as $\mu\downarrow 0$.
   - On a general smooth superposition (moving circular vortex + two time-modulated perpendicular shears + cellular mode, $\operatorname{cost}(b) = 3.0891$, $a = \|D_u\widehat X_1 - I\|_{L^1} = 3.6278$), across $\varepsilon \in \{10^{-2}, 10^{-4}, 10^{-6}\}$, pair stretching stayed $\le 0.5933 \le 20.95$ (Theorem 7.1 RHS) and the Jacobian-reset counter satisfied $\int_{\mathbb T^2} m(u)\,du = 2.3739 \le 2\,\operatorname{cost}(b) = 6.1782$.
2. **Theorem 7.2 (`test_theorem_7_2`):** On $6$ alternating nonlinear localized twists inside $B_{0.08}(1/2, 1/2)$, across $\Lambda \in \{1.5, 3.0, 6.0\}$ at $\varepsilon = 10^{-4}$, $\max_{u,v\in F_\Lambda}\frac{|D(v)-D(u)|}{32\Lambda d(u,v)} \in [0.0519, 0.0738] \le 1$ and (7.2a) held with $\mathrm{LHS} = 0.0294 \le \mathrm{RHS} \in [4.2302, 5.3234]$.
3. **Proposition 7.4 (`test_proposition_7_4_moving_front`):** On the unit-cost moving shear front $b(t,z) = (0, G_\mu(z_1 - t))$ ($\mu = \varepsilon/2$) across $\varepsilon \in \{2^{-5}, 2^{-7}, 2^{-9}, 2^{-11}\}$, Crippa–De Lellis's inner-supremum integral grew linearly ($2.1861, 3.0069, 3.8269, 4.6470 \sim 0.59 L$), whereas our outer-supremum $\log(1 + \mathcal H_\varepsilon)$ stayed constant at $1.6101 \approx \log 5$ ($\le \mathrm{RHS} \in [4.3673, 4.9703]$).
4. **Proposition 7.5 (`test_proposition_7_5_tilted_shear`):** Across $\varepsilon \in \{2^{-6}, 2^{-8}, 2^{-10}, 2^{-12}, 2^{-14}\}$ on the smooth shear of cost $2\varepsilon$, the $45^\circ$-tilted pairing ratio $\frac{\text{stretch}}{\operatorname{cost}(b)\log(0.2/\varepsilon)}$ converged monotonically toward the exact theoretical value $1/8 = 0.125$.

---

## 8. Spike-Insensitive Concentration-Radius Oscillation, Threshold-One Single-Radius Bound, and Vitali Slab-Separation Witness (2026-11-26 17:05 EST)

In Theorem 7.2, the $L^1$-mean oscillation $\frac{1}{\rho}\fint_{B_\rho(\hat u)}|D - (D)_{B_\rho}|$ can be inflated by thin fingers or narrow strip shifts occupying $< \frac18|B_\rho(\hat u)|$, preventing direct application of the truncated difference-quotient bound (`refs/neon-notes.md` Proposition 4.1). Replacing $L^1$-mean oscillation by the **$7/8$-quantile Lévy concentration radius** removes all thin-set sensitivity while preserving the full Campanato–Lipschitz telescoping and layer-cake reduction of Theorem 7.2, yields a scale-invariant $O(\operatorname{cost}(b))$ superlevel bound at every individual radius $\rho \in (0, 1/8]$, and isolates the exact microscopic two-set slab-separation problem inside low-cost Vitali balls.

---

### 8.1 Concentration-Radius Oscillation Theorem and Vitali Slab-Separation Witness [PROVED]

For any smooth velocity field $b \in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ with lifted displacement $D(\hat u) = \widehat X_1(\hat u) - \hat u$ and any closed Euclidean disk $B = \overline{B_\rho(\hat u)} \subset \mathbb R^2$ ($\rho > 0$), define the $7/8$-concentration radius
$$
\mathcal R_{\mathrm{conc}}(D; B) \ :=\ \inf\Big\{t \ge 0 : \exists\, c\in\mathbb R^2 \text{ such that } \big|\{\zeta\in B : |D(\zeta) - c| \le t\}\big| \ge \tfrac78|B|\Big\},
$$
and set
$$
\mathcal M_{\mathrm{conc}}(D)(u) \ :=\ \sup_{0 < \rho \le 1/8} \frac{\mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u)})}{\rho}, \qquad
E_\Lambda^{\mathrm{conc}}(b) \ :=\ \big\{u\in\mathbb T^2 : \mathcal M_{\mathrm{conc}}(D)(u) > \Lambda\big\}.
$$
*(Note that shifting $b$ to its zero-mean translating frame changes $D$ by a constant vector, leaving $\mathcal R_{\mathrm{conc}}(D; B)$ and $\mathcal M_{\mathrm{conc}}(D)$ identically invariant.)*

**Theorem 8.1 (Concentration-radius reduction, single-scale rigidity, and Vitali slab separation).** *Let $b \in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$, with flow $X_t$ and lifted displacement $D(\hat u) = \widehat X_1(\hat u) - \hat u$. Then:*
1. *(Openness, comparison with $\mathcal M_{\mathrm{osc}}$, and layer-cake reduction)* *For each fixed $\rho > 0$, $\hat u \mapsto \mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u)})$ is continuous and $\mathbb Z^2$-periodic, and the infimum defining $\mathcal R_{\mathrm{conc}}(D; B)$ is attained at some $c_B \in \mathbb R^2$. Consequently, $\mathcal M_{\mathrm{conc}}(D)$ is lower semicontinuous on $\mathbb T^2$, $E_\Lambda^{\mathrm{conc}}(b)$ is open, and $\mathcal M_{\mathrm{conc}}(D)(u) \le 8\,\mathcal M_{\mathrm{osc}}(D)(u)$ everywhere. Moreover, for every $\Lambda \ge 1$ and all $u,v \in F_\Lambda^{\mathrm{conc}}(b) := \mathbb T^2\setminus E_\Lambda^{\mathrm{conc}}(b)$,*
   $$
   d_\varepsilon(X_1 u, X_1 v) \ \le\ (1 + 12\Lambda)\,d_\varepsilon(u, v) \qquad \forall\,\varepsilon > 0,
   \tag{8.1}
   $$
   *and defining $\eta_{\mathrm{conc}}^*(\Lambda) := \sup\big\{|E_\Lambda^{\mathrm{conc}}(b)| : b\text{ smooth, }\operatorname{div}_x b = 0,\ \operatorname{cost}(b) \le 1\big\} \le \eta^*(\Lambda/8)$, we have for every $\varepsilon \in (0, 1/64)$,*
   $$
   \Lambda^*(\varepsilon) \ \le\ 8 + 2\int_1^L \eta_{\mathrm{conc}}^*(e^x)\,dx.
   \tag{8.2}
   $$
2. *(Scale-invariant single-radius bound)* *For every individual radius $\rho \in (0, 1/8]$,*
   $$
   \left|\left\{u\in\mathbb T^2 : \frac{\mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u)})}{\rho} > 1\right\}\right| \ \le\ 128\,\operatorname{cost}(b).
   \tag{8.3}
   $$
3. *(Vitali Lagrangian-budget & slab-separation witness)* *Suppose $\Lambda \ge 6$ and $\alpha := |E_\Lambda^{\mathrm{conc}}(b)| > 0$. Then there exist finitely many pairwise disjoint closed torus balls $B_{\rho_1}(u_1), \dots, B_{\rho_P}(u_P) \subset \mathbb T^2$ ($0 < \rho_j \le 1/8$) with $\sum_{j=1}^P |B_{\rho_j}(u_j)| \ge \frac{\alpha}{10}$ and $\mathcal R_{\mathrm{conc}}(D; \overline{B_{\rho_j}(\hat u_j)}) > \Lambda\rho_j$ for each $j$. In particular, at least one ball $B_* = \overline{B_\rho(\hat u_0)}$ ($0 < \rho \le 1/8$) satisfies **both**:*
   - *the average Lagrangian gradient bound*
     $$
     \fint_{B_*} \left(\int_0^1 |D_x b(t, X_t u)|_F\,dt\right) du \ \le\ \frac{10\,\operatorname{cost}(b)}{\alpha};
     \tag{8.4}
     $$
   - *and there exist a coordinate $i \in \{1, 2\}$ and measurable subsets $A_+, A_- \subset B_*$, each of measure $\ge \frac{1}{32}|B_*|$, whose time-one lifted images are separated in coordinate $i$ by at least $\frac{\Lambda}{3}\rho$:*
     $$
     \inf_{\zeta_+ \in A_+} \widehat X_{1, i}(\zeta_+) - \sup_{\zeta_- \in A_-} \widehat X_{1, i}(\zeta_-) \ \ge\ \frac{\Lambda}{3}\,\rho.
     \tag{8.5}
     $$

*Proof.*
1. *Attainment, continuity, and comparison:* Fix $B = \overline{B_\rho(\hat u)}$ and let $t_n \downarrow t_* := \mathcal R_{\mathrm{conc}}(D; B)$ with $c_n \in \mathbb R^2$ satisfying $|S_n| \ge \frac78|B|$ for $S_n := \{\zeta\in B : |D(\zeta) - c_n| \le t_n\}$. Since $S_n\ne\emptyset$ and $D$ is bounded on $B$, $\{c_n\}$ is bounded; passing to a subsequence $c_{n_k} \to c_* \in \mathbb R^2$, every $\zeta \in \bigcap_{m=1}^\infty \bigcup_{k=m}^\infty S_{n_k}$ (a set of measure $\ge \limsup_{k\to\infty}|S_{n_k}| \ge \frac78|B|$) satisfies $|D(\zeta) - c_*| \le t_*$, proving attainment. For any $\hat u, \hat u'\in\mathbb R^2$, translating $\zeta\in\overline{B_\rho(\hat u)}$ to $\zeta + (\hat u' - \hat u)\in\overline{B_\rho(\hat u')}$ changes $D$ by at most $\omega_D(|\hat u' - \hat u|) := \sup_{|x-y|\le|\hat u'-\hat u|}|D(x)-D(y)|$, so $|\mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u')}) - \mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u)})| \le \omega_D(|\hat u' - \hat u|) \to 0$ as $\hat u'\to\hat u$. Hence $\mathcal M_{\mathrm{conc}}(D)$ is lower semicontinuous and $E_\Lambda^{\mathrm{conc}}(b)$ is open. Taking $c = (D)_B$ in the definition of $\mathcal R_{\mathrm{conc}}(D; B)$, Markov's inequality gives $|\{\zeta\in B : |D(\zeta) - (D)_B| > 8\fint_B |D - (D)_B|\}| < \frac18|B|$, so $\mathcal R_{\mathrm{conc}}(D; B) \le 8\fint_B |D - (D)_B|$ and $\mathcal M_{\mathrm{conc}}(D) \le 8\,\mathcal M_{\mathrm{osc}}(D)$ (whence $E_\Lambda^{\mathrm{conc}}(b) \subset E_{\Lambda/8}(b)$ on the zero-mean frame and $\eta_{\mathrm{conc}}^*(\Lambda) \le \eta^*(\Lambda/8)$).
   *Lipschitz and layer-cake bounds:* Fix $\Lambda \ge 1$ and $u\ne v \in F_\Lambda^{\mathrm{conc}}(b)$. If $d(u,v) > \frac{1}{16}$, then $d_\varepsilon(X_1 u, X_1 v)/d_\varepsilon(u,v) \le \frac{1/\sqrt{2}}{1/16} = 8\sqrt{2} < 12 < 1 + 12\Lambda$. If $r := d(u,v) \in (0, 1/16]$, pick lifts $\hat u, \hat v$ with $|\hat v - \hat u| = r$ (so $2r \le 1/8$). For $B_m := \overline{B_{2^{-m} r}(\hat u)}$ ($m\ge 0$), choose $c_m\in\mathbb R^2$ with $|G_m|\ge\frac78|B_m|$ where $G_m := \{\zeta\in B_m : |D(\zeta)-c_m|\le\Lambda(2^{-m} r)\}$. Inside $B_{m+1}\subset B_m$ ($|B_m| = 4|B_{m+1}|$), $|B_{m+1}\setminus G_m| \le |B_m\setminus G_m| \le \frac18|B_m| = \frac12|B_{m+1}|$ and $|B_{m+1}\setminus G_{m+1}| \le \frac18|B_{m+1}|$, so $G_m\cap G_{m+1}\ne\emptyset$, giving $|c_{m+1} - c_m| \le \frac32\Lambda(2^{-m} r)$. Since $G_m\ne\emptyset$ and $D$ is continuous at $\hat u$, $c_m\to D(\hat u)$, so summing over $m\ge 0$ gives $|D(\hat u) - c_0| \le 3\Lambda r$, and symmetrically $|D(\hat v) - c'_0| \le 3\Lambda r$ for $B'_0 := \overline{B_r(\hat v)}$. Comparing both $B_0$ and $B'_0$ inside $B_* := \overline{B_{2r}(\hat u)}$ ($2r\le 1/8$, $|B_*| = 4|B_0|$) identically gives $|c_0 - c_*| \le 3\Lambda r$ and $|c'_0 - c_*| \le 3\Lambda r$, so $|D(\hat v) - D(\hat u)| \le 12\Lambda r$, proving (8.1). Setting $\tilde m(u) := \max(1, \mathcal M_{\mathrm{conc}}(D)(u)) \ge 1$ and applying (8.1) at $\Lambda = \max(\tilde m(u), \tilde m(v))$ gives $\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u,v)} \le \min(L, \log(1 + 12\tilde m(u))) + \min(L, \log(1 + 12\tilde m(v)))$; integrating by layer cake and splitting at $\lambda = e$ ($2\log(1 + 12e) < 7.1 < 8$, while for $\lambda > e > 1$, $\{\tilde m > \lambda\} = E_\lambda^{\mathrm{conc}}(b)$ and $\frac{12}{1+12\lambda} < \frac{1}{\lambda}$) yields (8.2).
2. Fix $\rho \in (0, 1/8]$. For every $\hat u\in[0,1)^2$ and $h\in\overline{B_\rho(0)}\setminus\{0\}$, $|h|\le\rho$ implies $\mathbf 1_{\{|D(\hat u+h) - D(\hat u)| > \rho\}} \le \min\big(\frac{|D(\hat u+h)-D(\hat u)|}{|h|}, 1\big)$. Averaging over $h\in\overline{B_\rho(0)}$ and integrating over $u\in\mathbb T^2$ via `refs/neon-notes.md` Proposition 4.1 ($\int_{\mathbb T^2}\min(\frac{|D(u+h)-D(u)|}{|h|}, 1)\,du \le 16\,\operatorname{cost}(b)$ for $0 < |h| \le 1/8$) gives
   $$
   \int_{\mathbb T^2} \frac{\big|\{\zeta\in\overline{B_\rho(\hat u)} : |D(\zeta) - D(\hat u)| > \rho\}\big|}{|\overline{B_\rho(0)}|}\,du \ \le\ 16\,\operatorname{cost}(b).
   $$
   Whenever $\mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u)}) > \rho$, testing $c = D(\hat u)$ forces $|\{\zeta\in\overline{B_\rho(\hat u)} : |D(\zeta) - D(\hat u)| > \rho\}| > \frac18|\overline{B_\rho(0)}|$, so Markov's inequality yields (8.3).
3. Choose a compact set $K\subset E_\Lambda^{\mathrm{conc}}(b)$ with $|K| \ge \frac{9}{10}\alpha$, and cover $K$ by finitely many closed torus balls $B_{\rho_m}(u_m)$ ($u_m\in K$, $0 < \rho_m \le 1/8$) with $\mathcal R_{\mathrm{conc}}(D; \overline{B_{\rho_m}(\hat u_m)}) > \Lambda\rho_m$. Greedy Vitali selection in nonincreasing order of $\rho_m$ yields pairwise disjoint closed torus balls $B_{\rho_1}(u_1), \dots, B_{\rho_P}(u_P)$ such that $K\subset\bigcup_{j=1}^P B_{3\rho_j}(u_j)$. Since $3\rho_j \le 3/8 < 1/2$, each $B_{3\rho_j}(u_j)$ has area $9|B_{\rho_j}(u_j)|$, so $\sum_{j=1}^P |B_{\rho_j}(u_j)| \ge \frac19|K| \ge \frac{\alpha}{10}$. Because $B_{\rho_1}(u_1), \dots, B_{\rho_P}(u_P)$ are pairwise disjoint in $\mathbb T^2$ and $X_t$ preserves area, $\sum_{j=1}^P \int_{B_{\rho_j}(u_j)}(\int_0^1 |D_x b(t, X_t u)|_F\,dt)\,du \le \operatorname{cost}(b)$, so at least one ball $B_* = \overline{B_\rho(\hat u_0)}$ satisfies (8.4).
   On $B_*$, let $m_i\in\mathbb R$ ($i=1,2$) be a median of $D_i|_{B_*}$ ($|\{D_i \le m_i\}|\ge\frac12|B_*|$ and $|\{D_i \ge m_i\}|\ge\frac12|B_*|$). Putting $c_0 := (m_1, m_2)$, since $\{\zeta\in B_* : |D(\zeta)-c_0|\le\Lambda\rho\} \supset \bigcap_{i=1}^2\{\zeta\in B_* : |D_i(\zeta)-m_i|\le\frac{\Lambda}{\sqrt{2}}\rho\}$ and $\mathcal R_{\mathrm{conc}}(D; B_*) > \Lambda\rho$, there exists $i\in\{1,2\}$ with $|\{\zeta\in B_* : |D_i(\zeta)-m_i| > \frac{\Lambda}{\sqrt{2}}\rho\}| > \frac{1}{16}|B_*|$. Thus either $S_+ := \{\zeta\in B_* : D_i(\zeta) > m_i + \frac{\Lambda}{\sqrt{2}}\rho\}$ or $S_- := \{\zeta\in B_* : D_i(\zeta) < m_i - \frac{\Lambda}{\sqrt{2}}\rho\}$ has measure $> \frac{1}{32}|B_*|$. Setting $(A_+, A_-) := (S_+,\, \{D_i\le m_i\})$ in the first case and $(\{D_i\ge m_i\},\, S_-)$ in the second gives $|A_+|,|A_-|\ge\frac{1}{32}|B_*|$ and $D_i(\zeta_+) - D_i(\zeta_-) > \frac{\Lambda}{\sqrt{2}}\rho$ for all $\zeta_+\in A_+$, $\zeta_-\in A_-$. Since $|\zeta_{+,i} - \zeta_{-,i}| \le 2\rho$ on $B_*$ and $\Lambda \ge 6$ ($\frac{\Lambda}{\sqrt{2}} - 2 > \frac{\Lambda}{3}$), $\widehat X_{1,i}(\zeta_+) - \widehat X_{1,i}(\zeta_-) > (\frac{\Lambda}{\sqrt{2}} - 2)\rho > \frac{\Lambda}{3}\rho$, proving (8.5). $\square$

---

### 8.2 Microscopic Collar-Severing Mechanism in Theorem 8.1(3) [HEURISTIC]

Theorem 8.1(3) isolates why bounding $\eta_{\mathrm{conc}}^*(\Lambda)$ at $\frac{\log\log\Lambda}{\log\Lambda}$ (or $\frac{1}{\log\Lambda}$) cannot follow from pointwise Gronwall bounds $|D_u\widehat X_1(u)| \le \exp(g_{\mathrm{Lag}}(u))$ ($g_{\mathrm{Lag}}(u) = \int_0^1 |D_x b(t, X_t u)|_F\,dt$) inside the low-budget Vitali ball $B_* = \overline{B_\rho(\hat u_0)}$:
- By (8.4) and Markov's inequality, on $\frac{63}{64}$ of $B_*$ one has $g_{\mathrm{Lag}}(u) \le \frac{640}{\alpha}$, so $|D_u\widehat X_1(u)|_F \le \exp(640/\alpha)$. If $B_*\cap\{g_{\mathrm{Lag}}\le 640/\alpha\}$ remained connected by short paths, $A_+$ and $A_-$ could separate by at most $O(\exp(640/\alpha)\rho)$, which would immediately force $\Lambda \lesssim \exp(640/\alpha)$, i.e. $\eta_{\mathrm{conc}}^*(\Lambda) \lesssim 1/\log\Lambda$ and $M(\varepsilon) \gtrsim L/\log L$.
- On a unit-cost window of `refs/sweeping-parallel-bands.tex` ($\alpha \asymp 1/B$, $\rho = h = B^{-B}$, $\Lambda \asymp B^{B-1} \gg e^{C B}$), however, at the finest scale $\ell_1 = \rho$, a smooth turn/exchange collar of cost $O(\rho^2)$ ($\fint_{B_*} g_{\mathrm{Lag}} = O(1)$) severs $B_*$ along a thin strip of area $\ll \frac{1}{64}|B_*|$ into two disconnected pieces at distance $\sim \rho$; the subsequent $B - 1$ coarser levels then move those already-disconnected pieces apart by a factor of $B$ per level without needing high Jacobian inside either piece, reaching $\Lambda \asymp B^{B-1} = e^{(B-1)\log B}$. Thus Theorem 8.1(3) connects bounding $\eta_{\mathrm{conc}}^*(\Lambda)$ directly to the planar two-set separation problem inside $B_*$.

---

### 8.3 Numerical Verification of Theorem 8.1 [NUMERICAL]

Verified in `test_theorem_8_1_conc` in `scripts/verify_displacement_and_trajectory_bounds.c`: on a narrow vertical strip shift of width $w = 0.008$ and displacement $0.20$ ($\operatorname{cost}(b) = 0.40$) evaluated at radius $\rho = 0.06 > \frac{2w}{\pi/8}$, the $L^1$-mean oscillation $\frac{1}{\rho}\fint_{B_\rho}|D - (D)_{B_\rho}|$ exceeded $0.4$ on $9.0\%$ of $\mathbb T^2$, whereas the $7/8$-concentration radius satisfied $\mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u)})/\rho = 0 \le 1$ on $100\%$ of $\mathbb T^2$ ($0.0000 \le 128\,\operatorname{cost}(b) = 51.2$).

---

## 9. Complete Failure of Decay for $\eta^*(\Lambda)$, Sharp $\frac{\log\log\Lambda}{\log\Lambda}$ Lower Bound for $\eta_{\mathrm{conc}}^*(\Lambda)$, and Shear-Turning / Rank-2 Tests on Vortices, the Construction, and Nearby Strains (2026-11-26 17:44 EST)

Theorem 7.2 reduced general-flow lower bounds to quantitative decay as $\Lambda \to \infty$ of the unit-cost Calderón–Poincaré oscillation tail $\eta^*(\Lambda)$, while Theorem 8.1 replaced $L^1$-mean oscillation by the $7/8$-quantile concentration-radius tail $\eta_{\mathrm{conc}}^*(\Lambda) \le \eta^*(\Lambda/8)$. Simultaneously, in pair-stretching approaches toward $\Omega(L/\log L)$, Proposition 2 of `refs/explicit-lower-bound.tex` controls near-rank-two regions, raising the question whether spatial/temporal turning of a near-rank-one shear direction carries an $L^1$ rank-two gradient cost playing the role of turn cost in the discrete turns-and-shears proof. We settle both questions rigorously and test all candidate mechanisms on vortices, on `refs/sweeping-parallel-bands.tex`, and on sharp shears with nearby strains:
1. **Complete failure of decay for $\eta^*(\Lambda)$ (**Theorem 9.1**):** Using a three-stage self-propelling vortex-dipole gather–swap–ungather conjugation $X_1 = G^{-1}\circ S\circ G$, we prove that for every $\Lambda > 0$ and $\delta \in (0, 1)$ there exists a zero-mean smooth divergence-free velocity field $b$ with $\operatorname{cost}(b) < \delta$ and $|\{D\ne 0\}| < \delta$ such that $|E_\Lambda(b)| > 1 - \delta$. Consequently **$\eta^*(\Lambda) = 1$ for every $\Lambda > 0$** (closing the raw $L^1$-mean oscillation route of Theorem 7.2(2) and refuting the fixed-flow $\mathcal M_{\mathrm{osc}}$ heuristic in §7.4 item 1), whereas $\mathcal M_{\mathrm{conc}}(D) = 0$ outside area $< 1800\delta$ on all such flows.
2. **Sharp $\Omega(\frac{\log\log\Lambda}{\log\Lambda})$ lower bound for $\eta_{\mathrm{conc}}^*(\Lambda)$ (**Theorem 9.2**):** Restricting `refs/sweeping-parallel-bands.tex` to a single macro-column $I_* = [0, 1/B)\times\mathbb T$ at $O(1)$ total cost and telescoping Theorem 8.1(1)'s Lipschitz bound across boundedly many unit-cost slices proves $\eta_{\mathrm{conc}}^*(\Lambda) \ge c_0\frac{\log\log\Lambda}{\log\Lambda}$ for all $\Lambda \ge \Lambda_0$. Thus $\eta_{\mathrm{conc}}^*(\Lambda)$ cannot reach the $O(1/\log\Lambda)$ rate needed for $\Omega(L/\log L)$ in the supremum bound (8.2) (capping (8.2) at $M(\varepsilon) \gtrsim \frac{L}{(\log L)^2}$), whereas the fixed-flow concentration integral on a unit-cost single-column sweeping-bands flow remains $O(\log L)$.
3. **Codazzi shear-curvature rigidity vs. vanishing rank-2 mass on thin vortices and `sweeping-parallel-bands.tex`, plus fiber-preserving strain + shear stability (**Theorem 9.3** and **Proposition 9.4**):** Although $\det D_x v \equiv 0$ globally on $\mathbb T^2$ forces $v - \bar v$ to be a single unidirectional rational shear (Theorem 9.3(1)), the $L^1$ integral of the smaller singular value $|\lambda_2(D_x b)|$ collapses to $0$ both on thin annular vortex jets as $\mu\downarrow 0$ and on the smooth rounded-square turns $w_p = \chi(H_p)\nabla^\perp H_p$ of `refs/sweeping-parallel-bands.tex` Lemma 3 at rate $O(\frac{\log p}{p}) \to 0$ as $p \to \infty$ (Theorem 9.3(2)), because $90^\circ$ corner bends are executed by rank-1 vortex sheets transverse to the velocity (which still trigger $m(u) \ge 1$ in Proposition 7.4(2)). Finally, Proposition 9.4 proves exact $O(1/\Lambda)$ decay of $|E_\Lambda^{\mathrm{conc}}(b)|$ and $O(1)$ pair stretching uniformly in shear thickness on sharp shears coupled to fiber-preserving smooth strains (§7.4 item 2).

---

### 9.1 Multi-Stage Dipole Gather–Swap–Ungather Construction: $\eta^*(\Lambda) = 1$ for All $\Lambda > 0$ [PROVED]

We first establish two elementary building blocks for moving disjoint closed Euclidean disks rigidly inside open domains by zero-mean smooth divergence-free flows.

**Lemma 9.1a (Traveling-dipole rigid disk transport).** *There exists an absolute constant $C_\phi > 0$ with the following property. Let $\Gamma$ be a polygonal curve in $\mathbb R^2$ formed by $k \ge 1$ consecutive line segments from $p = p_0$ to $q = p_k$ of total Euclidean length $\ell(\Gamma) := \sum_{s=1}^k |p_s - p_{s-1}|$, let $r > 0$, and let $\mathcal T_{2r}(\Gamma) := \{x \in \mathbb R^2 : \operatorname{dist}(x, \Gamma) < 2r\}$. Then there exists $v \in C_c^\infty((0, 1)\times\mathcal T_{2r}(\Gamma); \mathbb R^2)$ with $\operatorname{div}_x v \equiv 0$, $\int_{\mathbb R^2} v(t, x)\,dx = (0, 0)$ for all $t\in(0, 1)$, and $\int_0^1 \int_{\mathbb R^2} |D_x v(t, x)|_F\,dx\,dt \le C_\phi\,r\,\ell(\Gamma)$, whose flow $\Phi_t$ satisfies $\Phi_1(x) = x + (q - p)$ for every $x \in \overline{B_r(p)}$ and $\Phi_t(x) = x$ for all $(t, x) \in [0, 1]\times(\mathbb R^2\setminus\mathcal T_{2r}(\Gamma))$.*

*Proof.* Fix $\vartheta \in C_c^\infty(B_2(0); [0, 1])$ radial with $\vartheta \equiv 1$ on $\overline{B_1(0)}$, and fix $\alpha \in C_c^\infty((0, 1); [0, \infty))$ with $\int_0^1 \alpha(t)\,dt = 1$. For any unit vector $e = (e_1, e_2) \in \mathbb S^1$, set $\phi_e(y) := (e_2 y_1 - e_1 y_2)\,\vartheta(|y|) \in C_c^\infty(B_2(0))$; on $\overline{B_1(0)}$, $\nabla^\perp\phi_e(y) = (-\partial_2\phi_e, \partial_1\phi_e) = e$, and by rotational invariance of $\vartheta$, $C_\phi := \int_{B_2(0)} |D^2\phi_e(y)|_F\,dy$ is independent of $e \in \mathbb S^1$. For a single segment from $p_0$ to $p_1$ ($p_1 \ne p_0$, $\ell_1 := |p_1 - p_0|$, $e := (p_1 - p_0)/\ell_1$, and $v \equiv 0$ if $p_1 = p_0$), put $\gamma(t) := p_0 + \ell_1(\int_0^t \alpha(\tau)\,d\tau)\,e$ and define
$$
v_1(t, x) \ :=\ \nabla_x^\perp\!\left[r\,\ell_1\,\alpha(t)\,\phi_e\!\left(\frac{x - \gamma(t)}{r}\right)\right]
\ =\ \ell_1\,\alpha(t)\,(\nabla^\perp\phi_e)\!\left(\frac{x - \gamma(t)}{r}\right).
$$
Then $v_1 \in C_c^\infty((0, 1)\times\mathcal T_{2r}([p_0, p_1]);\mathbb R^2)$ is divergence-free with spatial integral $\int_{\mathbb R^2}\nabla_x^\perp[\cdots]\,dx = (0, 0)$ for each $t$, and substituting $y = (x - \gamma(t))/r$ gives $\int_0^1\int_{\mathbb R^2}|D_x v_1(t, x)|_F\,dx\,dt = \int_0^1 \ell_1\alpha(t)\,r\,C_\phi\,dt = C_\phi r \ell_1$. For any $x_0 \in \overline{B_r(p_0)}$, $x(t) := x_0 + \gamma(t) - p_0$ satisfies $|x(t) - \gamma(t)| = |x_0 - p_0| \le r$, so $v_1(t, x(t)) = \ell_1\alpha(t) e = \dot x(t)$, giving $\Phi_1(x_0) = x_0 + (p_1 - p_0)$ by ODE uniqueness. Concatenating the $k$ segments on consecutive subintervals $[(s-1)/k, s/k]$ via $k\,v_s(k(t - \frac{s-1}{k}), x)$ (smooth across $t = s/k$ since $\operatorname{supp}\alpha \Subset (0, 1)$) yields the lemma. $\square$

**Lemma 9.1b (Collision-free single-stage $m\times m$ block gather).** *Let $m \ge 4$ be an even integer, let $L > 0$, let $Q := (-L/2, L/2)^2$, and let $r > 0$ satisfy $20 m^2 r \le L$. Define the $m\times m$ initial and target centers in $Q$ by*
$$
p_{a, b} := \left(\Big(-\frac12 + \frac{2a - 1}{2m}\Big)L,\ \Big(-\frac12 + \frac{2b - 1}{2m}\Big)L\right), \qquad
q_{a, b} := \left(6r\Big(a - \frac{m + 1}{2}\Big),\ 6r\Big(b - \frac{m + 1}{2}\Big)\right) \qquad (1 \le a, b \le m).
$$
*Then $\bigcup_{a, b=1}^m \overline{B_r(q_{a, b})} \subset B_{5 m r}(0) \subset Q$, and there exists $v \in C_c^\infty((0, 1)\times Q; \mathbb R^2)$ with $\operatorname{div}_x v \equiv 0$, $\int_{\mathbb R^2} v(t, x)\,dx = (0, 0)$ for all $t$, and $\int_0^1\int_Q |D_x v(t, x)|_F\,dx\,dt \le 3 C_\phi m^2 r L$, whose time-one map $\Phi_1$ satisfies $\Phi_1(x) = x + (q_{a, b} - p_{a, b})$ for every $1 \le a, b \le m$ and every $x \in \overline{B_r(p_{a, b})}$.*

*Proof.* Since $1 \le a, b \le m$, $|q_{a, b}| \le 3\sqrt{2}(m - 1)r < (5 m - 1)r$, so $\overline{B_r(q_{a, b})} \subset B_{5 m r}(0)$. Because $m \ge 4$ is even and $L/m \ge 20 m r \ge 80 r$, every initial center satisfies $|p_{a, b, 1}|, |p_{a, b, 2}| \ge \frac{L}{2m} \ge 10 m r$ and $\frac{L}{2} - |p_{a, b, i}| \ge \frac{L}{2m} \ge 40 r$, while every target center satisfies $3r \le |q_{a, b, i}| < 3 m r$.
Order the $m^2$ indices $(a, b)$ row by row ($b = 1, \dots, m$), processing within each row $b$ first the right half $a = \frac{m}{2} + 1, \frac{m}{2} + 2, \dots, m$ in **increasing** order of $a$, and then the left half $a = \frac{m}{2}, \frac{m}{2} - 1, \dots, 1$ in **decreasing** order of $a$. For $a > m/2$ (and symmetrically with $-4r$ for $a \le m/2$), route $p_{a, b}$ to $q_{a, b}$ along the $3$-segment polygonal path $\Gamma_{a, b}$:
$$
p_{a, b} \ \xrightarrow{\text{Seg 1}}\ (p_{a, b, 1} + 4r,\, p_{a, b, 2}) \ \xrightarrow{\text{Seg 2}}\ (p_{a, b, 1} + 4r,\, q_{a, b, 2}) \ \xrightarrow{\text{Seg 3}}\ q_{a, b}.
$$
Every point $(x, y) \in \Gamma_{a, b}$ satisfies $|x|, |y| \le \frac{L}{2} - \frac{L}{2m} + 4r \le \frac{L}{2} - 36r$, so $\mathcal T_{2r}(\Gamma_{a, b}) \Subset Q$, and $\ell(\Gamma_{a, b}) \le 4r + L + (L + 4r) < 3L$. Moreover, at the step when $(a, b)$ ($a > m/2$) moves, every other disk $(a', b') \ne (a, b)$ sits either at $p_{a', b'}$ or (if already moved) at $q_{a', b'}$, and $\Gamma_{a, b}$ stays at Euclidean distance $> 3r$ from all such centers (so $\mathcal T_{2r}(\Gamma_{a, b})$ is disjoint from every waiting $\overline{B_r(p_{a', b'})}$ and every parked $\overline{B_r(q_{a', b'})}$, leaving them pointwise fixed):
- *Seg 1 ($y = p_{a, b, 2}$, $x \in [p_{a, b, 1}, p_{a, b, 1} + 4r]$):* $|y - p_{a, b', 2}| \ge \frac{L}{m} \ge 80r$ ($b' \ne b$), $|x - p_{a', b', 1}| \ge \frac{L}{m} - 4r \ge 76r$ ($a' \ne a$), and $|y - q_{a', b', 2}| > 10 m r - 3 m r = 7 m r \ge 28r$.
- *Seg 2 ($x = p_{a, b, 1} + 4r \ge 10 m r + 4r$):* $|x - p_{a', b', 1}| \ge \min(4r, \frac{L}{m} - 4r) = 4r > 3r$ for all $(a', b')$, and $x - q_{a', b', 1} > 7 m r \ge 28r$.
- *Seg 3 ($y = q_{a, b, 2}$, $x \in [q_{a, b, 1}, p_{a, b, 1} + 4r]$):* $|y - p_{a', b', 2}| > 7 m r \ge 28r$; for parked $(a', b')$ with $b' \ne b$, $|y - q_{a', b', 2}| = 6r|b - b'| \ge 6r > 3r$; and for already-parked $(a', b)$ in the same row $b$, our ordering ensures $\frac{m}{2} + 1 \le a' \le a - 1$, hence $q_{a', b, 1} \le q_{a, b, 1} - 6r \le x - 6r$. (When $a \le m/2$ subsequently moves along $x \in [p_{a, b, 1} - 4r, q_{a, b, 1}] \subset (-\infty, -3r]$, parked right-half disks in row $b$ have $q_{a', b, 1} \ge +3r$ at distance $\ge 6r$, and already-parked left-half disks in row $b$ have $a + 1 \le a' \le \frac{m}{2}$, so $q_{a', b, 1} \ge q_{a, b, 1} + 6r \ge x + 6r$.)
Concatenating the $m^2$ flows of Lemma 9.1a on consecutive subintervals of $(0, 1)$ gives total cost $\le m^2 \cdot 3 C_\phi r L$. $\square$

**Theorem 9.1 (Complete failure of decay for $\eta^*(\Lambda)$).** *For every $\Lambda > 0$ and every $\delta \in (0, 1)$, there exists a smooth divergence-free velocity field $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfying $\int_{\mathbb T^2} b(t, z)\,dz = (0, 0)$ for all $t \in [0, 1]$ and $\operatorname{cost}(b) < \delta$ whose lifted time-one displacement $D(\hat u) = \widehat X_1(\hat u) - \hat u$ satisfies:*
1. $|\{u \in \mathbb T^2 : D(u) \ne 0\}| < \delta$, *and consequently $|\{u \in \mathbb T^2 : \mathcal M_{\mathrm{conc}}(D)(u) > 0\}| \le 1800\,\delta$;*
2. $|\{u \in \mathbb T^2 : \mathcal M_{\mathrm{osc}}(D)(u) > \Lambda\}| > 1 - \delta$.

*In particular, the unit-cost Calderón–Poincaré oscillation tail of Theorem 7.2(2) satisfies*
$$
\eta^*(\Lambda) \ =\ 1 \qquad \text{for every } \Lambda > 0,
\tag{9.1}
$$
*and for every $\varepsilon \in (0, 1/64)$ ($L = \log(1/\varepsilon)$),*
$$
\sup\left\{\int_{\mathbb T^2} \min\Big(L,\ \log\big(1 + 32\,\mathcal M_{\mathrm{osc}}(D)(u)\big)\Big)\,du : b\text{ smooth, }\operatorname{div}_x b = 0,\ \int_{\mathbb T^2} b(t,\cdot) = 0,\ \operatorname{cost}(b) \le 1\right\} \ =\ L.
\tag{9.2}
$$

*Proof.* Let $m \ge 10^{12}$ be an even integer, set $N := 2 m^3$, $w := m^{-17/4}$, $r_0 := w$, $r_1 := 5 m w = 5 m^{-13/4}$, $r_2 := 25 m^2 w = 25 m^{-9/4}$, and $R_3 := 5 m r_2 = 125 m^3 w = 125 m^{-5/4}$. Partition $(0, 1)^2$ (up to a grid of lines of measure zero) into the four open quadrants $Q_{\alpha, \beta} := (\frac\alpha2, \frac\alpha2 + \frac12) \times (\frac\beta2, \frac\beta2 + \frac12)$ ($\alpha, \beta \in \{0, 1\}$) of side $L_3 := \frac12$, centered at $c_{\alpha, \beta} := (\frac14 + \frac\alpha2, \frac14 + \frac\beta2)$. Subdivide each $Q_{\alpha, \beta}$ into $m\times m$ open squares of side $L_2 := \frac{1}{2m}$, subdivide each of those into $m\times m$ open squares of side $L_1 := \frac{1}{2 m^2}$, and place in each $L_1$-square the $m\times m$ subgrid of Lemma 9.1b. Across all $4 m^4$ Stage-1 squares, the $4 m^6 = N^2$ initial centers form the uniform grid $\{p_{I, J} := (\frac{2I - 1}{2N}, \frac{2J - 1}{2N}) : 1 \le I, J \le N\} \subset (0, 1)^2$. Since $m^{1/4} \ge 10^3$, we have $20 m^2 r_0 = 20 m^{-9/4} \le \frac{1}{2 m^2} = L_1$, $20 m^2 r_1 = 100 m^{-5/4} \le \frac{1}{2m} = L_2$, and $20 m^2 r_2 = 500 m^{-1/4} \le \frac12 = L_3$.

1. *Three-stage gather flow $v_G$ on $[0, 1/3]$:* Inside each quadrant $Q_{\alpha, \beta}$, compose three stages of Lemma 9.1b on $[0, 1/9]$, $[1/9, 2/9]$, and $[2/9, 1/3]$:
   - Stage 1 gathers in parallel inside each of the $m^4$ squares of side $L_1$ the $m^2$ disks $\overline{B_{r_0}(p_{I, J})}$ rigidly into $B_{r_1}$ around the $L_1$-square center (cost per quadrant $\le m^4 \cdot 3 C_\phi m^2 r_0 L_1 = \frac32 C_\phi m^{-1/4}$);
   - Stage 2 gathers inside each of the $m^2$ squares of side $L_2$ the $m^2$ resulting $\overline{B_{r_1}}$-disks rigidly into $B_{r_2}$ around the $L_2$-square center (cost per quadrant $\le m^2 \cdot 3 C_\phi m^2 r_1 L_2 = \frac{15}{2} C_\phi m^{-1/4}$);
   - Stage 3 gathers inside $Q_{\alpha, \beta}$ (side $L_3 = \frac12$) the $m^2$ resulting $\overline{B_{r_2}}$-disks rigidly into $B_{R_3}(c_{\alpha, \beta})$ (cost per quadrant $\le 3 C_\phi m^2 r_2 L_3 = \frac{75}{2} C_\phi m^{-1/4}$).
   Summing over the $4$ disjoint quadrants (using identical translates on $Q_{\alpha, 0}$ and $Q_{\alpha, 1} = Q_{\alpha, 0} + (0, \frac12)$) and extending $\mathbb Z^2$-periodically gives $v_G \in C^\infty([0, 1/3]\times\mathbb T^2;\mathbb R^2)$ supported in $\bigcup_{\alpha, \beta} Q_{\alpha, \beta} \bmod\mathbb Z^2$, with $\operatorname{div}_x v_G \equiv 0$, $\int_{\mathbb T^2} v_G(t, \cdot) \equiv 0$, and cost $\le 186 C_\phi m^{-1/4}$. Because $v_G \equiv 0$ on $\partial([0, 1]^2)$ and $v_G|_{Q_{\alpha, 1}}(\cdot, z + (0, \frac12)) = v_G|_{Q_{\alpha, 0}}(\cdot, z)$, its lifted map $\widehat G : [0, 1]^2 \to [0, 1]^2$ satisfies $\widehat G(z + (0, \frac12)) = \widehat G(z) + (0, \frac12)$ for all $z \in Q_{0, 0}\cup Q_{1, 0}$ and maps every $\overline{B_w(p_{I, J})} \subset Q_{\alpha, \beta}$ by translation into $\overline{B_{R_3}(c_{\alpha, \beta})}$.

2. *Swap flow $v_S$ on $[1/3, 2/3]$ and ungather $v_{G^{-1}}$ on $[2/3, 1]$:* Note $R_3 = 125 m^{-5/4} < 10^{-12}$. For each $\alpha \in \{0, 1\}$, inside the open contractible strip $\Sigma_\alpha := (\frac\alpha2 + \frac18, \frac\alpha2 + \frac38) \times (\frac18, \frac78) \subset (0, 1)^2$, apply Lemma 9.1a at radius $R_3$ in three sequential sub-steps:
   - move $\overline{B_{R_3}(c_{\alpha, 1})}$ right by $+4 R_3$ to $c_{\alpha, 1} + (4 R_3, 0)$ (length $4 R_3$);
   - move $\overline{B_{R_3}(c_{\alpha, 0})}$ straight up by $(0, +\frac12)$ to $c_{\alpha, 1}$ (length $\frac12$; center distance from $c_{\alpha, 1} + (4 R_3, 0)$ is $\ge 4 R_3 > 3 R_3$);
   - move $\overline{B_{R_3}(c_{\alpha, 1} + (4 R_3, 0))}$ down by $(0, -\frac12)$ to $c_{\alpha, 0} + (4 R_3, 0)$ and left by $-4 R_3$ to $c_{\alpha, 0}$ (length $\frac12 + 4 R_3$; center distance from $c_{\alpha, 1}$ is $\ge 4 R_3 > 3 R_3$).
   Both $2 R_3$-tubes lie inside $(\frac\alpha2 + \frac14 - 2 R_3, \frac\alpha2 + \frac14 + 6 R_3) \times (\frac14 - 2 R_3, \frac34 + 2 R_3)$ of area $8 R_3(\frac12 + 4 R_3) < 8 R_3$, so across $\alpha \in \{0, 1\}$ the active support $U_S \subset (0, 1)^2$ has area $|U_S| < 16 R_3 = 2000 m^{-5/4}$ and cost $\le 2 C_\phi R_3(1 + 8 R_3) < 4 C_\phi R_3 = 500 C_\phi m^{-5/4}$. On $[2/3, 1]$, set $b(t, z) := -v_G(1 - t, z)$.
   Then $b \in C^\infty([0, 1]\times\mathbb T^2;\mathbb R^2)$ has $\operatorname{div}_x b \equiv 0$, $\int_{\mathbb T^2} b(t, \cdot) \equiv 0$, and $\operatorname{cost}(b) \le (372 C_\phi + 500 C_\phi m^{-1}) m^{-1/4}$. On $[0, 1]^2$, $\widehat X_1 = \widehat G^{-1}\circ\widehat S\circ\widehat G$:
   - If $\zeta \in [0, 1]^2 \setminus \widehat G^{-1}(U_S)$, then $\widehat S(\widehat G(\zeta)) = \widehat G(\zeta)$, so $\widehat X_1(\zeta) = \zeta$ and $D(\zeta) = 0$. Since $\widehat G$ preserves area, $|\{u \in \mathbb T^2 : D(u) \ne 0\}| \le |U_S| < 2000 m^{-5/4}$. Whenever $\mathcal M_{\mathrm{conc}}(D)(u) > 0$, testing $c = 0$ at some $\rho' \in (0, 1/8]$ gives $|B_{\rho'}(\hat u)\cap\{D\ne 0\}| > \frac18|B_{\rho'}|$, so $M_2(\mathbf 1_{\{D\ne 0\}})(u) > \frac18$, and Proposition 6.1 Step 1 yields $|\{\mathcal M_{\mathrm{conc}}(D) > 0\}| \le 225\cdot 8\,|\{D\ne 0\}| = 1800\,|\{D\ne 0\}|$.
   - If $\zeta \in \overline{B_w(p_{I, J})} \subset Q_{\alpha, 0}$, then $\widehat G(\zeta) \in \overline{B_{R_3}(c_{\alpha, 0})}$, so $\widehat S(\widehat G(\zeta)) = \widehat G(\zeta) + (0, \frac12) = \widehat G(\zeta + (0, \frac12))$, whence $\widehat X_1(\zeta) = \zeta + (0, \frac12)$ and $D(\zeta) = (0, +\frac12)$. Symmetrically, $D(\zeta) = (0, -\frac12)$ on every $\overline{B_w(p_{I, J})} \subset Q_{\alpha, 1}$.

3. *Lower bound on $\mathcal M_{\mathrm{osc}}(D)$ at $\rho := \frac{2}{N} = m^{-3}$:* For every $\hat u \in \mathbb R^2$, some grid center $\hat p_{I, J}$ satisfies $|\hat u - \hat p_{I, J}| \le \frac{1}{\sqrt{2} N} < \frac{1}{N}$, and since $w = m^{-17/4} < \frac{1}{N}$, we have $\overline{B_w(\hat p_{I, J})} \subset B_\rho(\hat u)$ with $|D| \equiv \frac12$ on $\overline{B_w(\hat p_{I, J})}$. By Fubini's theorem ($\rho < \frac12$), $\int_{\mathbb T^2}\frac{|B_\rho(\hat u)\cap\{D\ne 0\}|}{|B_\rho(0)|}\,du = |\{D\ne 0\}| < 2000 m^{-5/4}$, so $U_m := \{u\in\mathbb T^2 : |B_\rho(\hat u)\cap\{D\ne 0\}| \le \frac12|B_\rho(0)|\}$ satisfies $|\mathbb T^2\setminus U_m| < 4000 m^{-5/4}$. For every $u \in U_m$, put $\bar c := (D)_{B_\rho(\hat u)}$: if $|\bar c| \ge \frac14$, then $|D - \bar c| = |\bar c| \ge \frac14$ on $B_\rho(\hat u)\cap\{D = 0\}$ (measure $\ge \frac12|B_\rho|$), giving $\fint_{B_\rho(\hat u)}|D - \bar c| \ge \frac18$; if $|\bar c| < \frac14$, then $|D - \bar c| \ge \frac14$ on $\overline{B_w(\hat p_{I, J})} \subset B_\rho(\hat u)$, giving $\fint_{B_\rho(\hat u)}|D - \bar c| \ge \frac{w^2}{4\rho^2} < \frac18$. Thus every $u \in U_m$ satisfies
   $$
   \mathcal M_{\mathrm{osc}}(D)(u) \ \ge\ \frac{1}{\rho}\fint_{B_\rho(\hat u)}|D - \bar c| \ \ge\ \frac{w^2}{4\rho^3} \ =\ \frac{m^{-17/2}}{4 m^{-9}} \ =\ \frac14 m^{1/2}.
   $$
   Choosing $m \ge 10^{12}$ even with $373 C_\phi m^{-1/4} < \delta$, $4000 m^{-5/4} < \delta$, and $\frac14 m^{1/2} > \Lambda$ proves Claims 1–2, which immediately imply (9.1) and (taking $\Lambda = e^L$ and $\delta \downarrow 0$) (9.2). $\square$

---

### 9.2 Single-Column Sweeping-Bands Lower Bound for $\eta_{\mathrm{conc}}^*(\Lambda)$ [PROVED]

While Theorem 8.1's concentration-radius tail $\eta_{\mathrm{conc}}^*(\Lambda)$ is completely immune to the vanishing-area dipole spikes of Theorem 9.1, localizing `refs/sweeping-parallel-bands.tex` to a single macro-column proves that $\eta_{\mathrm{conc}}^*(\Lambda)$ cannot decay as $O(1/\log\Lambda)$:

**Theorem 9.2 (Sharp $\Omega(\frac{\log\log\Lambda}{\log\Lambda})$ lower bound for $\eta_{\mathrm{conc}}^*(\Lambda)$).** *There exist absolute constants $c_0 > 0$ and $\Lambda_0 > e$ such that the unit-cost $7/8$-concentration-radius tail of Theorem 8.1(1) satisfies*
$$
\eta_{\mathrm{conc}}^*(\Lambda) \ \ge\ c_0\,\frac{\log\log\Lambda}{\log\Lambda} \qquad \forall\,\Lambda \ge \Lambda_0.
\tag{9.3}
$$
*In particular, in the supremum layer-cake bound (8.2), $2\int_1^L \eta_{\mathrm{conc}}^*(e^x)\,dx \ge c'_0(\log L)^2$ for all large $L$ (capping any lower bound on $M(\varepsilon)$ obtainable from $\eta_{\mathrm{conc}}^*$ alone via (8.2) at $O(\frac{L}{(\log L)^2})$, and via single-threshold truncation at $O(\sqrt{L/\log L})$).*

*Proof.* Let $B \ge 16$ be a multiple of $4$, set $J := B$, $h := B^{-B}$, $\tau := h/4$, and $I_* := [0, 1/B)\times(\mathbb R/\mathbb Z)$. In the ordered list of piecewise isometries of `refs/sweeping-parallel-bands.tex` §3, form the sublist $W_* = f_{N_*}\circ\dots\circ f_1$ retaining **only**:
- the shears $S_t = T_{(t, 1)\times(\mathbb R/\mathbb Z)}(B\tau)$ with labels $t = (k + \frac12)\tau \in (0, \frac{2}{B})$ ($0 \le k < \frac{2}{B\tau}$); and
- for each width $\ell = \ell_j = B^{j-1} h$ ($1 \le j \le B$) and each column $I = [e - \ell, e)\times(\mathbb R/\mathbb Z) \subset I_*$ ($0 < e \le \frac{1}{B}$; note $e \le 1 - 2\ell$ since $B \ge 16$), the quarter-turn map $Q_I$ at label $t_1 = e + \frac\ell4$ and the two exchanges $E_I$ at labels $t_1$ (immediately after $Q_I$) and $t_2 = e + \frac{3\ell}4$.

Every column $I \subset I_*$ satisfies $t_1 < t_2 \le \frac{1}{B} + \frac{3}{4B} < \frac{2}{B}$, so **all** $\frac{t_2 - t_1}{\tau}$ shears $S_t$ with $t_1 < t < t_2$ belong to $W_*$, while any non-shear map in $W_*$ with label $s \in (t_1, t_2)$ belongs to a finer column of width $r \le \ell/B$ supported in $[s - 2r, s + 2r]\times(\mathbb R/\mathbb Z) \subset [e, e + \ell]\times(\mathbb R/\mathbb Z)$ (disjoint from $R_I$ and $P_I$) and hence commutes with $E_I$ and vertical translations of $R_I, P_I$. Steps 2–4 of Lemma 2 of `refs/sweeping-parallel-bands.tex` therefore apply verbatim to $W_*$, giving $W_* = \widetilde F_{\ell_B}\circ\dots\circ\widetilde F_{\ell_1}\circ V_*$, where $\widetilde F_\ell$ applies $F_I = T_{R_I}(B\ell/2)\circ Q_I$ on every column $I \subset I_*$ of width $\ell$ (fixing $\mathbb T^2\setminus I_*$) and $V_*(x, y) = (x, y + m_*(x) h)$ ($m_* : [0, 1)\to\mathbb Z$). Thus $W_*(I_*) = I_*$, and by eq. (1) of `refs/sweeping-parallel-bands.tex`, $\mathbf 1_{A_1}(W_*(z)) = \mathbf 1_{A_h}(V_*(z)) = \mathbf 1_{A_h}(z)$ for a.e. $z \in I_*$.

Now realize $W_*$ smoothly as in `refs/sweeping-parallel-bands.tex` §4 (running the forward composition $g$ whose time-one map is $Y$, with total exceptional area $|E_{\mathrm{err}}| < \eta := \frac{h^2}{100 B}$ where $E_{\mathrm{err}} := \{z\in\mathbb T^2 : Y(z)\ne W_*(z)\}$):
- the $\frac{2}{B\tau}$ strip shears $S_t$ cost at most $\frac{2}{B\tau}\cdot 2 B\tau = 4$ in total;
- at each width $\ell_j$ ($1 \le j \le B$), there are $\frac{1/B}{\ell_j}$ columns $I \subset I_*$, each cut into $\frac{1}{\ell_j}$ squares/rows of side $\ell_j$ costing $\le C_1\ell_j^2$ (`refs/sweeping-parallel-bands.tex` Lemma 3), for a cost $\le \frac{C_1}{B}$ per width and $\le C_1$ summed over $1 \le j \le B$.

Hence $\operatorname{cost}(g) \le C_* := 4 + C_1$, an absolute constant independent of $B$. Partition $[0, 1]$ into $M_* := \lceil C_* \rceil$ subintervals on each of which $g$ (linearly rescaled in time to $[0, 1]$) is a smooth divergence-free velocity field $g_m$ with $\operatorname{cost}(g_m) \le 1$, so $Y = \Phi_{M_*}\circ\dots\circ\Phi_1$.
Put $S_{\mathrm{int}} := [0, 1)\times[\frac{1}{64}, \frac{31}{64}] \subset A_1$, $G_{\mathrm{blue}} := (A_h\cap I_*\setminus E_{\mathrm{err}})\cap Y^{-1}(S_{\mathrm{int}})$, and $G_{\mathrm{white}} := A_h^c\cap I_*\setminus E_{\mathrm{err}}$. For a.e. $z \in (A_h\cap I_*\setminus E_{\mathrm{err}})\setminus G_{\mathrm{blue}}$, $Y(z) = W_*(z) \in (A_1\cap I_*)\setminus S_{\mathrm{int}}$, which has measure $\frac{1}{32 B}$; since $Y$ preserves measure, $|(A_h\cap I_*)\setminus G_{\mathrm{blue}}| \le \frac{1}{32 B} + \eta$ and $|(A_h^c\cap I_*)\setminus G_{\mathrm{white}}| \le \eta$.
Set $\rho := 4 h = 4 B^{-B} < \frac{1}{8 B}$ and $I_*^\circ := [\rho, \frac{1}{B} - \rho]\times\mathbb T \subset I_*$ ($|I_*^\circ| = \frac{1}{B} - 2\rho \ge \frac{3}{4 B}$). For every $u \in I_*^\circ$, $B_\rho(u) \subset I_*$ and integrating along vertical chords (`refs/sweeping-parallel-bands.tex` Corollary 2) gives $|B_\rho(u)\cap A_h|/|B_\rho| \ge \frac12 - \frac{h}{2\pi\rho} = \frac12 - \frac{1}{8\pi} > \frac{7}{16}$ and $|B_\rho(u)\cap A_h^c|/|B_\rho| > \frac{7}{16}$.

Fix any $\Lambda \ge 1$ with $(1 + 12\Lambda)^{M_*} < \frac{1}{512} B^B$, and set $\mathcal E_\Lambda := \bigcup_{m=1}^{M_*} (\Phi_{m-1}\circ\dots\circ\Phi_1)^{-1}(E_\Lambda^{\mathrm{conc}}(g_m))$ ($|\mathcal E_\Lambda| \le M_*\eta_{\mathrm{conc}}^*(\Lambda)$). Suppose for contradiction that $M_*\eta_{\mathrm{conc}}^*(\Lambda) \le \frac{1}{64 B}$. Then $\mathrm{Bad} := ((A_h\cap I_*)\setminus G_{\mathrm{blue}})\cup((A_h^c\cap I_*)\setminus G_{\mathrm{white}})\cup\mathcal E_\Lambda$ satisfies $|\mathrm{Bad}| \le \frac{1}{32 B} + 2\eta + \frac{1}{64 B} < \frac{1}{16 B}$, so Fubini and Markov give $|\{u\in I_*^\circ : |B_\rho(u)\cap\mathrm{Bad}| \ge \frac{7}{16}|B_\rho|\}| \le \frac{16}{7}|\mathrm{Bad}| < \frac{1}{7 B} < |I_*^\circ|$. Pick $u \in I_*^\circ$ with $|B_\rho(u)\cap\mathrm{Bad}| < \frac{7}{16}|B_\rho|$; then both $B_\rho(u)\cap(G_{\mathrm{blue}}\setminus\mathcal E_\Lambda)$ and $B_\rho(u)\cap(G_{\mathrm{white}}\setminus\mathcal E_\Lambda)$ have positive measure. Choosing $\zeta_+, \zeta_-$ in these two sets ($d(\zeta_+, \zeta_-) \le 2\rho = 8 B^{-B}$) and iterating Theorem 8.1(1) eq. (8.1) as $\varepsilon\downarrow 0$ across $m = 1, \dots, M_*$ yields
$$
\frac{1}{64} \ \le\ \operatorname{dist}_{\mathbb R/\mathbb Z}\!\big(Y_2(\zeta_+),\, Y_2(\zeta_-)\big) \ \le\ d\big(Y(\zeta_+),\, Y(\zeta_-)\big) \ \le\ (1 + 12\Lambda)^{M_*}\,d(\zeta_+, \zeta_-) \ \le\ (1 + 12\Lambda)^{M_*}\,8 B^{-B} \ <\ \frac{1}{64},
$$
a contradiction. Thus $\eta_{\mathrm{conc}}^*(\Lambda) > \frac{1}{64 M_* B}$ whenever $(1 + 12\Lambda)^{M_*} < \frac{1}{512} B^B$. For every $\Lambda \ge \Lambda_0 := 16^{16/M_*}$, letting $B \ge 16$ be the least multiple of $4$ with $\frac{1}{512} B^B > (1 + 12\Lambda)^{M_*}$ gives $(B - 4)\log(B - 4) \le \log 512 + M_*\log(1 + 12\Lambda) \le C_2 M_*\log\Lambda$, hence $B \le C_3 M_*\frac{\log\Lambda}{\log\log\Lambda}$ and $\eta_{\mathrm{conc}}^*(\Lambda) > \frac{1}{64 M_* B} \ge c_0\frac{\log\log\Lambda}{\log\Lambda}$. Integrating (9.3) on $[\max(1, \log\Lambda_0), L]$ gives $2\int_1^L \eta_{\mathrm{conc}}^*(e^x)\,dx \ge c'_0(\log L)^2$. $\square$

---

### 9.3 Codazzi Shear-Curvature Identities, Vanishing Rank-2 Mass on Vortices and `sweeping-parallel-bands.tex`, and Nearby-Strain Stability [PROVED]

We next test mathematically whether the $L^1$ norm of the rank-2 part of $D_x b$ controls shear-direction turning along particle paths on vortices, on `refs/sweeping-parallel-bands.tex`, and on sharp shears with nearby strains:

**Theorem 9.3 (Codazzi rank-1 rigidity vs. vanishing rank-2 mass on annular vortices and `sweeping-parallel-bands.tex`).**
1. *(Canonical shear-plus-rotation decomposition and global rank-1 rigidity on $\mathbb T^2$)* *Let $v \in C^\infty(\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div} v \equiv 0$, with spatial mean $\bar v := \int_{\mathbb T^2} v$ and stream function $\psi \in C^\infty(\mathbb R^2)$ ($v = \nabla^\perp\psi$, $D^2\psi$ $\mathbb Z^2$-periodic). At every $x \in \mathbb T^2$, let $\lambda_1(x), \lambda_2(x) \in \mathbb R$ be the eigenvalues of $D^2\psi(x)$ ordered with $|\lambda_1(x)| \ge |\lambda_2(x)|$, with positively oriented orthonormal eigenvectors $(e(x), n(x))$ ($e = J n$, $D^2\psi = \lambda_1 n\otimes n + \lambda_2 e\otimes e$). Then*
   $$
   D_x v(x) \ =\ \big(\lambda_1(x) - \lambda_2(x)\big)\,e(x)\otimes n(x) \ +\ \lambda_2(x)\,J,
   \qquad |D_x v(x)|_F = \sqrt{\lambda_1(x)^2 + \lambda_2(x)^2},
   \qquad |\lambda_2(x)| = \min_{|u|=1}|D_x v(x)\,u|.
   \tag{9.4}
   $$
   *On the open set $\{x\in\mathbb R^2 : |\lambda_1(x)| > |\lambda_2(x)|\}$, any local smooth angle $\theta(x)$ with $e = (\cos\theta, \sin\theta)$ and $n = (-\sin\theta, \cos\theta)$ satisfies the Codazzi system*
   $$
   (\lambda_1 - \lambda_2)\,(e\cdot\nabla\theta) \ =\ -\,n\cdot\nabla\lambda_2, \qquad
   (\lambda_1 - \lambda_2)\,(n\cdot\nabla\theta) \ =\ -\,e\cdot\nabla\lambda_1.
   \tag{9.5}
   $$
   *Consequently (as the periodic case of the classical theorem of Hartman and Nirenberg, 1959, characterizing $C^2$ solutions of $\det D^2\psi = 0$ on $\mathbb R^2$), if $\det D_x v \equiv 0$ ($\lambda_2 \equiv 0$) everywhere on $\mathbb T^2$, then either $v \equiv \bar v$ is constant or there exist a primitive integer vector $k \in \mathbb Z^2\setminus\{0\}$ ($n_0 = k/|k|$, $e_0 = J n_0$) and a zero-mean $g \in C^\infty(\mathbb T)$ such that $v(x) = \bar v + g(k\cdot x)\,e_0$ for all $x \in \mathbb T^2$.*
2. *(Quantitative collapse of rank-2 mass $\iint |\lambda_2(D_x b)| \to 0$ on annular vortices and on `sweeping-parallel-bands.tex`)*
   - *(a) Thin annular vortex jets:* *Fix $\varphi \in C_c^\infty((-1, 1); [0, 1])$ with $\varphi(0) = 1$, $r_0 \in (0, 1/4]$, and $\omega_0 > 0$. For $\mu \in (0, r_0/2)$, the smooth steady circular vortex $v_\mu(z) := \omega_0\,\varphi(\frac{|z| - r_0}{\mu})\,J z$ (centered on $(-1/2, 1/2)^2 \simeq \mathbb T^2$) rotates trajectories on $\{|z| = r_0\}$ by angle $\omega_0$ and satisfies $\operatorname{cost}(v_\mu) \ge 4\pi r_0^2\omega_0$, whereas*
     $$
     \int_{\mathbb T^2} \big|\lambda_2(D_x v_\mu(z))\big|\,dz \ \le\ 4\pi r_0\,\mu\,\omega_0 \ \le\ \frac{\mu}{r_0}\,\operatorname{cost}(v_\mu) \ \longrightarrow\ 0 \quad (\mu \downarrow 0).
     \tag{9.6}
     $$
   - *(b) Rounded-square turns (`refs/sweeping-parallel-bands.tex` Lemma 3) as $p \to \infty$:* *Fix $0 < \alpha_0 < \alpha < \beta < \beta_0 < \frac12$ and $\chi \in C_c^\infty((\alpha_0, \beta_0); [0, 1])$ with $\chi \equiv 1$ on $[\alpha, \beta]$. For every integer $p \ge 8$, let $H_p(z) := \frac12(z_1^{2p} + z_2^{2p})^{1/p}$ and $w_p(z) := \chi(H_p(z))\,\nabla^\perp H_p(z)$ on $(-1, 1)^2$. Then with $C_\chi := \frac{1 + \|\chi'\|_{L^\infty}}{\sqrt{\alpha_0}}$, one has $|\lambda_2(D w_p(z))| \le C_\chi$ everywhere on $(-1, 1)^2$ and*
     $$
     \int_{(-1, 1)^2} \big|\lambda_2(D w_p(z))\big|\,dz \ \le\ \frac{8 C_\chi \log p + 4(\sqrt{2} + \|\chi'\|_{L^\infty})}{p} \ \longrightarrow\ 0 \quad (p \to \infty).
     \tag{9.7}
     $$
     *Consequently, for every $\varepsilon \in (0, 1/4)$ sufficiently small and **every** $\delta > 0$, there exists a smooth divergence-free velocity field $b_{\varepsilon, \delta} \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ mixing $A_1$ at scale $\varepsilon$ (in the sense of `refs/sweeping-parallel-bands.tex` Corollary 2) with $\operatorname{cost}(b_{\varepsilon, \delta}) \le C L/\log L$ and*
     $$
     \int_0^1 \int_{\mathbb T^2} \big|\lambda_2\big(D_x b_{\varepsilon, \delta}(t, z)\big)\big|\,dz\,dt \ <\ \delta,
     \tag{9.8}
     $$
     *even though on every smooth quarter turn $Q_I$ (and half turn in $E_I$) every particle $u$ in the active zone $\{\alpha \le H_p \le \beta\}$ satisfies $|D_u X_1(u) - I|_F \ge 2$ and triggers $m(u) \ge 1$ in Proposition 7.4(2).*

*Proof.*
1. Writing $v(x) = \bar v + \nabla^\perp\psi_{\mathrm{per}}(x)$ with $\psi_{\mathrm{per}} \in C^\infty(\mathbb T^2)$ and $\psi(\hat x) := (\bar v_2 \hat x_1 - \bar v_1 \hat x_2) + \psi_{\mathrm{per}}(\hat x)$, $D^2\psi = D^2\psi_{\mathrm{per}}$ is $\mathbb Z^2$-periodic. Since $J n = e$ and $J e = -n$, $e\otimes n - n\otimes e = J$, so $D_x v = J(\lambda_1 n\otimes n + \lambda_2 e\otimes e) = \lambda_1 e\otimes n - \lambda_2 n\otimes e = (\lambda_1 - \lambda_2) e\otimes n + \lambda_2 J$, proving (9.4).
   On $\{|\lambda_1| > |\lambda_2|\}$, $\lambda_1 \ne \lambda_2$ are simple eigenvalues of $D^2\psi$, so $\lambda_1, \lambda_2, \theta$ are locally smooth, with $\partial_i e = (\partial_i\theta) n$, $\partial_i n = -(\partial_i\theta) e$, and $[e, n] = -(e\cdot\nabla\theta) e - (n\cdot\nabla\theta) n$. Using $(n\cdot\nabla)\nabla\psi = \lambda_1 n$ and $(e\cdot\nabla)\nabla\psi = \lambda_2 e$, the commutator identity $([e, n]\cdot\nabla)\nabla\psi = (e\cdot\nabla)(\lambda_1 n) - (n\cdot\nabla)(\lambda_2 e)$ expands to
   $$
   -\lambda_2(e\cdot\nabla\theta) e - \lambda_1(n\cdot\nabla\theta) n \ =\ \big(-\lambda_1(e\cdot\nabla\theta) - n\cdot\nabla\lambda_2\big) e + \big(e\cdot\nabla\lambda_1 - \lambda_2(n\cdot\nabla\theta)\big) n,
   $$
   and equating $e$- and $n$-components yields (9.5).
   Now assume $\det D_x v = \lambda_1\lambda_2 \equiv 0$ on $\mathbb R^2$, so $\lambda_2 \equiv 0$, and suppose $D^2\psi(x_0) \ne 0$ ($\lambda_1(x_0) \ne 0$). On any maximal open interval $(-S_-, S_+)$ around $0$ on which $\gamma(s) := x_0 + s e(x_0)$ stays in $\{D^2\psi \ne 0\}$, (9.5) gives $e\cdot\nabla\theta = 0$, so $e(\gamma(s)) \equiv e(x_0) = \gamma'(s)$. Putting $\kappa(s) := (n\cdot\nabla\theta)(\gamma(s))$, since $[e, n] = -\kappa n$ along $\gamma$, we have $\kappa'(s) = (e\cdot\nabla)(n\cdot\nabla\theta) = (n\cdot\nabla)(e\cdot\nabla\theta) + ([e, n]\cdot\nabla)\theta = -\kappa(s)^2$ and $\frac{d}{ds}\lambda_1(\gamma(s)) = -\lambda_1(\gamma(s))\kappa(s)$ by (9.5). Thus $\lambda_1(\gamma(s)) = \frac{\lambda_1(x_0)}{1 + \kappa(0) s}$ on $(-S_-, S_+)$. Since $|\lambda_1(\gamma(s))| \le \|D^2\psi\|_{L^\infty(\mathbb T^2)} < \infty$ cannot blow up and $\frac{|\lambda_1(x_0)|}{1 + \kappa(0) s}$ cannot approach $0$ at any finite $s$, we must have $\kappa(0) = 0$, $S_- = S_+ = +\infty$, and $D^2\psi(x_0 + s e(x_0)) \equiv D^2\psi(x_0) \ne 0$ for all $s \in \mathbb R$. Any two non-parallel lines in $\mathbb R^2$ intersect, where the kernel $\mathbb R e$ of $D^2\psi \ne 0$ is unique; hence $e(x) \equiv \pm e_0$ is constant on $\{D^2\psi \ne 0\}$. If $e_0$ had irrational slope, $\{x_0 + s e_0 \bmod\mathbb Z^2 : s\in\mathbb R\}$ would be dense in $\mathbb T^2$, forcing $D_x v$ to be a nonzero constant and contradicting $\int_{\mathbb T^2} D_x v = 0$. Thus $n_0 = \pm k/|k|$ for a primitive $k \in \mathbb Z^2\setminus\{0\}$, and $(e_0\cdot\nabla)(v - \bar v) = (D_x v) e_0 \equiv 0$ implies $v(x) - \bar v = g(k\cdot x)\,e_0$.

2. *(a)* In polar coordinates $r = |z| \in (r_0 - \mu, r_0 + \mu)$, $\omega(r) := \omega_0\varphi(\frac{r - r_0}{\mu})$ gives $D_x v_\mu = (\omega + r\omega') e_\theta\otimes e_r - \omega e_r\otimes e_\theta$, so $|\lambda_2(D_x v_\mu)| = \min(|\omega + r\omega'|, |\omega|) \le |\omega(r)| \le \omega_0$ and $\int_{\mathbb T^2}|\lambda_2(D_x v_\mu)|\,dz \le \int_{r_0-\mu}^{r_0+\mu} \omega_0\cdot 2\pi r\,dr = 4\pi r_0\mu\omega_0$. Meanwhile, $|D_x v_\mu|_F \ge |\omega + r\omega'| = \frac{1}{r}|(r^2\omega)'|$, so $\operatorname{cost}(v_\mu) \ge 2\pi\int_{r_0-\mu}^{r_0+\mu} |(r^2\omega(r))'|\,dr \ge 2\pi\big(\max_{[r_0-\mu,r_0+\mu]} r^2\omega - 0\big)\cdot 2 \ge 4\pi r_0^2\omega_0 > 2\pi r_0^2\omega_0$, giving (9.6).
   *(b)* Since $H_p$ is $2$-homogeneous, Euler's identities give $z\cdot\nabla H_p(z) = 2 H_p(z)$ and $(D^2 H_p(z))\,z = \nabla H_p(z)$. Writing $D w_p = J M_p$ with $M_p := \chi(H_p) D^2 H_p + \chi'(H_p)\nabla H_p\otimes\nabla H_p$, we have $M_p(z)\,z = (\chi(H_p(z)) + 2 H_p(z)\chi'(H_p(z)))\nabla H_p(z)$. On $\operatorname{supp}(w_p) \subset \{\alpha_0 \le H_p \le \beta_0\}$, $\|z\|_{2p} = \sqrt{2 H_p} \in [\sqrt{2\alpha_0}, 1]$, $|z| \ge 2^{-1/2}\|z\|_{2p} \ge \sqrt{\alpha_0}$, and $|\nabla H_p(z)| = (z_1^{4p-2} + z_2^{4p-2})^{1/2}/\|z\|_{2p}^{2p-2} \le \|z\|_{2p} \le 1$, so $|\lambda_2(D w_p(z))| = \min_{|u|=1}|M_p(z) u| \le |M_p(z) z|/|z| \le C_\chi$ everywhere.
   Put $\delta_p := \frac{2\log p}{p}$ ($p \ge 8$, so $\delta_p < \frac34$). The diagonal region $D_{\mathrm{diag}} := \{z\in(-1, 1)^2 : (1 - \delta_p)|z_1| < |z_2| \text{ and } (1 - \delta_p)|z_2| < |z_1|\}$ consists of $8$ congruent triangles of base $1$ and height $\delta_p$, so $|D_{\mathrm{diag}}| = 8\cdot\frac12\delta_p = \frac{8\log p}{p}$. On $\operatorname{supp}(w_p)\cap\{|z_2| \le (1 - \delta_p)|z_1|\}$, putting $\rho := |z_2/z_1| \le 1 - \delta_p$ and $S := 1 + \rho^{2p} \in [1, 2]$ (and noting $2p - 2 \ge \frac32 p$ gives $\rho^{2p-2} \le (1 - \frac{2\log p}{p})^{\frac32 p} \le e^{-3\log p} = p^{-3}$), direct differentiation yields $|\partial_2 H_p| = |z_1| S^{\frac1p - 1}\rho^{2p-1} \le p^{-3}$, $|\partial_{22} H_p| = S^{\frac1p - 2}\rho^{2p-2}(\rho^{2p} + 2p - 1) \le 2p\cdot p^{-3} < p^{-1}$, and $|\partial_{12} H_p| = (2p - 2) S^{\frac1p - 2}\rho^{2p-1} < p^{-1}$. Testing $u = e_2$ gives $|\lambda_2(D w_p(z))| \le |M_p(z) e_2| \le \frac{\sqrt{2} + \|\chi'\|_{L^\infty}}{p}$, and symmetrically on $\{|z_1| \le (1 - \delta_p)|z_2|\}$. Integrating over $D_{\mathrm{diag}}$ and $(-1, 1)^2\setminus D_{\mathrm{diag}}$ yields (9.7).
   Under the affine rectangle map $A(z) = (\frac{s_1}{2} z_1, \frac{s_2}{2} z_2) + c$ ($s_1, s_2 \in \{\ell, 2\ell\}$, so $\|A\|_{\mathrm{op}}\|A^{-1}\|_{\mathrm{op}} \le 2$) and period scaling $\le 8$ in `refs/sweeping-parallel-bands.tex` Lemma 3, the transformed field $\tilde w_p$ has $|\lambda_2(D_x\tilde w_p(A z))| = s_2(A(D w_p(z)) A^{-1})\cdot T_{\mathrm{rot}} \le 16|\lambda_2(D w_p(z))|$ and Jacobian $\det D A = \frac{s_1 s_2}{4} \le \frac12\ell^2$. In Theorem 1 / Corollary 2 of `refs/sweeping-parallel-bands.tex`, all smooth maps act on pairwise disjoint time intervals, vertical shears have $\lambda_2 \equiv 0$, and increasing $p$ only enlarges $G_p = \{H_p < \frac12\} \uparrow (-1, 1)^2$ while keeping $\operatorname{cost}(b) \le C(B + J)$ unchanged; choosing $p$ large after fixing $B, J, \alpha, \beta$ yields (9.8). Finally, on $\{\alpha \le H_p \le \beta\}$, $X_1$ is a quarter turn ($|{\pm J} - I|_F = 2$) or half turn ($|{-I} - I|_F = 2\sqrt{2}$), forcing $m(u) \ge 1$ in Proposition 7.4(2). $\square$

Finally, we verify rigorously that the sharp-shear + nearby-strain configuration of §7.4 item 2 satisfies weak-$(1, 1)$ decay of $|E_\Lambda^{\mathrm{conc}}(b)|$ and $O(1)$ pair stretching uniformly in shear sharpness:

**Proposition 9.4 ($O(1/\Lambda)$ oscillation decay and $O(1)$ pair stretching for sharp shears coupled to fiber-preserving strains).** *Let $b(t, z) = v(t, z) + (0, G(t, z_1))$ be smooth and divergence-free on $[0, 1]\times\mathbb T^2$, where $v(t, z) = (v_1(t, z_1), v_2(t, z_1, z_2))$ satisfies $\|D_x v\|_{L^\infty([0,1]\times\mathbb T^2)} \le M_{\mathrm{str}}$ and $A_{\mathrm{sh}} := \int_0^1 \int_{\mathbb T} |\partial_1 G(t, x_1)|\,dx_1\,dt < \infty$. Then $\|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)} \le C_{\mathrm{str}}(M_{\mathrm{str}} + A_{\mathrm{sh}})$ for $C_{\mathrm{str}} := 4 e^{2 M_{\mathrm{str}}}$; consequently, $|E_\Lambda^{\mathrm{conc}}(b)| \le |E_{\Lambda/8}(b)| \le \frac{C'_{\mathrm{str}}(M_{\mathrm{str}} + A_{\mathrm{sh}})}{\Lambda}$ for all $\Lambda > 0$ (when $\int_{\mathbb T^2} b(t,\cdot) = 0$) and Theorem 7.1 bounds $\varepsilon$-pair stretching uniformly in $\varepsilon > 0$.*

*Proof.* Since $\partial_2 b_1 \equiv 0$, $\widehat X_{t, 1}(u_1)$ solves $\partial_t\widehat X_{t, 1}(u_1) = v_1(t, \widehat X_{t, 1}(u_1))$, giving $e^{-M_{\mathrm{str}} t} \le \partial_{u_1}\widehat X_{t, 1}(u_1) \le e^{M_{\mathrm{str}} t}$ and $|\partial_{u_1}\widehat X_{1, 1}(u_1) - 1| \le M_{\mathrm{str}} e^{M_{\mathrm{str}}}$. Since $\operatorname{div}_x v = \partial_1 v_1 + \partial_2 v_2 = 0$, $\partial_2 v_2(t, z) = -\partial_1 v_1(t, z_1)$, so $\partial_{u_2}\widehat X_{t, 2}(u_1, u_2) = (\partial_{u_1}\widehat X_{t, 1}(u_1))^{-1}$ and $|\partial_{u_2}\widehat X_{1, 2} - 1| \le M_{\mathrm{str}} e^{M_{\mathrm{str}}}$. Finally, $\partial_t(\partial_{u_1}\widehat X_{t, 2}) - (\partial_2 v_2)(\partial_{u_1}\widehat X_{t, 2}) = (\partial_1 v_2(t, \widehat X_t u) + \partial_1 G(t, \widehat X_{t, 1}(u_1)))\,\partial_{u_1}\widehat X_{t, 1}(u_1)$; Duhamel's formula and the change of variable $\xi = \widehat X_{s, 1}(u_1)$ ($d\xi = \partial_{u_1}\widehat X_{s, 1}(u_1)\,du_1$ on $\mathbb T$) cancel the Jacobian factor identically:
$$
\int_{\mathbb T^2} |\partial_{u_1}\widehat X_{1, 2}(u)|\,du \ \le\ e^{M_{\mathrm{str}}}\int_0^1 \Big(M_{\mathrm{str}} e^{M_{\mathrm{str}} s} + \int_{\mathbb T}|\partial_1 G(s, \xi)|\,d\xi\Big)\,ds \ \le\ M_{\mathrm{str}} e^{2 M_{\mathrm{str}}} + e^{M_{\mathrm{str}}} A_{\mathrm{sh}},
$$
giving $\|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)} \le 4 e^{2 M_{\mathrm{str}}}(M_{\mathrm{str}} + A_{\mathrm{sh}})$. On every disk $B_\rho(\hat u)$, Poincaré's inequality $\frac{1}{\rho}\fint_{B_\rho(\hat u)}|D - (D)_{B_\rho}| \le 2\fint_{B_\rho(\hat u)}|D_u D|_F \le 2 M_2(|D_u D|_F)(u)$ together with Proposition 6.1 Step 1 and Theorem 8.1(1) yields $|E_\Lambda^{\mathrm{conc}}(b)| \le |E_{\Lambda/8}(b)| \le \frac{3600\|D_u\widehat X_1 - I\|_{L^1}}{\Lambda}$. $\square$

---

### 9.4 Diagnostic Synthesis: Exact Status of Oscillation and Shear-Turning Routes [HEURISTIC]

Combining Theorems 8.1 and 9.1–9.3 clarifies which routes toward general-flow bounds above $\log^*(1/\varepsilon)$ are closed and which remain viable:
1. **Closed routes:**
   - *Raw $L^1$-mean Poincaré oscillation $\eta^*(\Lambda)$ (Theorem 7.2(2)):* Closed completely by Theorem 9.1 ($\eta^*(\Lambda) \equiv 1$).
   - *Pointwise $L^1$ rank-2 gradient mass $\iint |\lambda_2(D_x b)|$ as a proxy for shear-direction turn cost:* Closed by Theorem 9.3(2b) ($\iint |\lambda_2| < \delta$ on `sweeping-parallel-bands.tex` as $p \to \infty$, because $90^\circ$ corner turns can be realized by diagonal rank-1 vortex sheets crossed transversely by $b$).
2. **Surviving routes and exact targets:**
   - *Unit-cost $7/8$-concentration-radius tail $\eta_{\mathrm{conc}}^*(\Lambda)$ (Theorem 8.1):* Immune to Theorem 9.1, bounded below by $\eta_{\mathrm{conc}}^*(\Lambda) \ge c_0\frac{\log\log\Lambda}{\log\Lambda}$ (Theorem 9.2), and satisfying $\Lambda^*(\varepsilon) \le 8 + 2\int_1^L \eta_{\mathrm{conc}}^*(e^x)\,dx$. Proving **any** decay rate $\eta_{\mathrm{conc}}^*(\Lambda) \to 0$ (even $(\log\log\Lambda)^{-\gamma} \implies M(\varepsilon) \gtrsim (\log L)^\gamma$, up to the sharp ceiling $\frac{\log\log\Lambda}{\log\Lambda} \implies M(\varepsilon) \gtrsim \frac{L}{(\log L)^2}$) remains open and unrefuted across all testbeds (dipole spikes, single-column sweeping bands, annular vortices, and shears with nearby strains).
   - *Fixed-flow concentration integral toward the full $\Omega(L/\log L)$ bound:* Proving uniformly over unit-cost smooth divergence-free flows $b$ that $\int_{\mathbb T^2}\min(L, \log(1 + 12\max(1, \mathcal M_{\mathrm{conc}}(D)(u))))\,du \le C(1 + \log L)$ avoids the supremum superposition loss of Theorem 9.2 and remains consistent with the full sharp rate $M(\varepsilon) \gtrsim L/\log L$.

---

### 9.5 Numerical Verification of Theorems 9.1–9.3 and Proposition 9.4 [NUMERICAL]

Verified in `scripts/verify_oscillation_and_shear_turning.c` (`clang -O2 -lm`, all assertions passing):
1. **Theorem 9.1 (`test_theorem_9_1_dipole_oscillation`):** Quadrature on $B_2(0)$ gave $C_\phi = 39.8480$ with machine-zero core velocity error ($0.00\times 10^0$). On dense-bullet displacements across $N \in \{16, 32, 64, 128\}$ ($w = 0.28 N^{-1.30}$, $\rho = 2/N$), $|\{\mathcal M_{\mathrm{osc}} > 0.008 N^{0.4}\}| \in [0.973, 1.000]$ while $|\{\mathcal R_{\mathrm{conc}}(\rho) > 0\}|$ fell monotonically $0.290 \to 0.175 \to 0.113 \to 0.080$; for the exact 3-stage construction at $m = 10^{20}$, $\operatorname{cost}(b) \le 0.1482$, $|\{D\ne 0\}| \le 2.0\times 10^{-22}$, and $\mathcal M_{\mathrm{osc}}(D) \ge 2.5\times 10^9$ on area $\ge 1 - 4.0\times 10^{-22}$.
2. **Theorem 9.2 (`test_theorem_9_2_single_column_bands`):** On the single-column sweeping-bands map $W_*$ across $B \in \{4, 8, 12\}$ ($J = 4$, $h = B^{-4}$), exact stripe refinement $\mathbf 1_{A_1}(W_* z) = \mathbf 1_{A_h}(z)$ held at $100\%$ of interior sample points, concentration exceedance occupied $87.3\%\text{–}91.3\%$ of $I_*$ (area $\approx 0.9/B$), and the fixed-flow concentration integral stayed $\in [0.631, 0.805] \ll L \in [6.93, 11.33]$.
3. **Theorem 9.3(2a) (`test_theorem_9_3_vortices`):** Across $\mu \in \{0.06, 0.03, 0.015, 0.0075\}$ ($r_0 = 0.18, \omega_0 = 2\pi$), the solid-core vortex maintained $\int|\lambda_2|/\operatorname{cost} \in [0.3002, 0.3312]$, whereas the thin annular jet maintained $\operatorname{cost}(v_\mu) \in [2.5658, 2.7578]$ while $\int|\lambda_2|\,dz$ dropped linearly $0.3960 \to 0.2030 \to 0.1031 \to 0.0521$ ($\int|\lambda_2|/(\operatorname{cost}\cdot\mu) \approx 2.71$).
4. **Theorem 9.3(2b,c) (`test_theorem_9_3_sweeping_turn_p_limit`):** On `refs/sweeping-parallel-bands.tex` Lemma 3's field $w_p = \chi(H_p)\nabla^\perp H_p$ across $p \in \{2, 4, 8, 16, 32, 64, 128\}$, $\int|D w_p|_F$ stabilized near $11.91$, the pointwise Euler bound ratio stayed $\le 1.0000$ everywhere, $\int|\lambda_2(D w_p)|\,dz$ fell $1.1951 \to 0.0901$ with $\frac{p}{\log p}\int|\lambda_2|\,dz \to 2.38$ (confirming the exact $\Theta(\frac{\log p}{p})$ rate), and RK4 integration on $\{H_p = 0.25\}$ gave $|D_u X_1 - I|_F = 2.0000 \ge 1$ for every $p$.
5. **Proposition 9.4 / §7.4 item 2 (`test_shear_with_nearby_strain`):** On the coupled smooth hyperbolic strain + sharp vertical shear across $\mu \in \{2^{-5}, 2^{-7}, 2^{-9}, 2^{-11}\}$, $|E_4^{\mathrm{conc}}| \le 0.083$, $|E_{16}^{\mathrm{conc}}| \le 0.022$, and $\int_{\mathbb T^2}\min(L, \log(1 + 12\tilde m))\,du \in [2.7499, 2.8542]$ remained uniformly $O(1)$.

---

## 10. Integral-Geometric Favard Severing Dichotomy for $\eta_{\mathrm{conc}}^*(\Lambda)$ and Exact Control of the Fixed-Flow Concentration Integral Across All Four Benchmark Classes (2026-11-26 18:18 EST)

Following §9.4, two open general-flow targets survive all counterexamples constructed so far: proving quantitative decay $\eta_{\mathrm{conc}}^*(\Lambda) \to 0$ as $\Lambda \to \infty$, or proving the fixed-flow concentration inequality
$$
\mathcal I_{\mathrm{conc}}(b; L) \ :=\ \int_{\mathbb T^2} \min\!\Big(L,\ \log\big(1 + 12\max(1, \mathcal M_{\mathrm{conc}}(D)(u))\big)\Big)\,du \ \le\ C\,(1 + \log L)
$$
uniformly over unit-cost smooth divergence-free velocity fields $b$ ($\operatorname{cost}(b) \le 1$), which by the proof of Theorem 8.1(1) satisfies $\Lambda^*(\varepsilon) \le 2\sup_{\operatorname{cost}(b)\le 1} \mathcal I_{\mathrm{conc}}(b; L)$ and would establish the full sharp bound $M(\varepsilon) \ge c\frac{L}{\log L}$. We prove two unconditional results isolating the mechanisms governing $\eta_{\mathrm{conc}}^*(\Lambda)$ and $\mathcal I_{\mathrm{conc}}(b; L)$:
1. **Exact bulk-vs.-severing Favard $1$-content & coarea dichotomy inside every Vitali ball (**Theorem 10.1**):** Upgrading §8.2 from heuristics to an explicit theorem for **every** smooth divergence-free flow $b$, whenever $\mathcal R_{\mathrm{conc}}(D; B_*) > \Lambda\rho$ ($\Lambda \ge 9$, $B_* = \overline{B_\rho(\hat u_0)}$), either $g_{\mathrm{Lag}}(u) = \int_0^1 |D_x b(t, X_t u)|_F\,dt$ exceeds $\log(\Lambda/8)$ on at least $\frac{1}{64}|B_*|$ (which on Theorem 8.1(3)'s low-budget ball forces $|E_\Lambda^{\mathrm{conc}}(b)| \le \frac{640\,\operatorname{cost}(b)}{\log(\Lambda/8)}$, i.e. $O(1/\log\Lambda)$ decay directly), or **every** level set $\{g_{\mathrm{Lag}} = \gamma\} \cap B_*$ for $\gamma \in (\log\frac{\Lambda}{8}, \log\frac{\Lambda}{7})$ severs $B_*$ with $1$-dimensional Favard projection content and $\mathcal H^1$-length $\ge \frac{\rho}{3500}$ and coarea band integral $\int_{\{\log(\Lambda/8)<g_{\mathrm{Lag}}<\log(\Lambda/7)\}\cap B_*} |\nabla_u g_{\mathrm{Lag}}| \ge \frac{\rho}{27000}$.
2. **General active-strip concentration principle and exact $O(1 + \log L)$ verification across all four benchmark classes (**Theorem 10.2**):** We prove a general two-value active-set bound for $\mathcal M_{\mathrm{conc}}(D)$ and $\mathcal I_{\mathrm{conc}}(b; L)$ and deduce rigorous `[PROVED]` bounds $\mathcal I_{\mathrm{conc}}(b; L) \le C(1 + \log L)$ across all four unit-cost testbeds: (a) **every** unit-cost time slice of `refs/sweeping-parallel-bands.tex` Corollary 2 (accounting for both the active column strip and the periodic shear return jump at $x = 0 \equiv 1$); (b) **every** steady circular / multi-ring / thin-annular-jet vortex (via a sharp thickness-independent bound $\|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)} \le 3\,\operatorname{cost}(b)$); (c) sharp time-dependent shears coupled to fiber-preserving smooth strains; and (d) the three-stage dipole gather–swap–ungather flows of Theorem 9.1.

---

### 10.1 Integral-Geometric Favard Severing Dichotomy Inside Concentration-Exceedance Balls [PROVED]

For any compact set $K \subset \mathbb R^2$, write $\pi_{\theta^\perp}(z) := z\cdot e_\theta^\perp$ ($e_\theta = (\cos\theta, \sin\theta)$, $e_\theta^\perp = (-\sin\theta, \cos\theta)$) and define its **Favard $1$-content** (mean orthogonal projection width) by
$$
\mathcal P_1(K) \ :=\ \frac{1}{2\pi}\int_0^{2\pi} \mathcal L^1\big(\pi_{\theta^\perp}(K)\big)\,d\theta \ \le\ \mathcal H^1(K)
$$
(since $\pi_{\theta^\perp}$ is $1$-Lipschitz, $\mathcal L^1(\pi_{\theta^\perp}(K)) = \mathcal H^1(\pi_{\theta^\perp}(K)) \le \mathcal H^1(K)$ for every $\theta$).

**Theorem 10.1 (Bulk-vs.-severing Favard $1$-content and coarea dichotomy).** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$, with lifted displacement $D(\hat u) = \widehat X_1(\hat u) - \hat u$ and Lagrangian gradient integral $g_{\mathrm{Lag}}(\hat u) := \int_0^1 |D_x b(t, X_t u)|_F\,dt$. Let $\Lambda \ge 9$ and let $B_* = \overline{B_\rho(\hat u_0)} \subset \mathbb R^2$ ($0 < \rho \le 1/8$) satisfy $\mathcal R_{\mathrm{conc}}(D; B_*) > \Lambda\rho$. Put $C_* := \{\zeta \in B_* : g_{\mathrm{Lag}}(\zeta) \ge \log(\Lambda/8)\}$. Then at least one of the following two alternatives holds:*
1. *(Bulk Lagrangian cost in $B_*$)* $|C_*| \ge \frac{1}{64}|B_*|$, *and consequently*
   $$
   \fint_{B_*} g_{\mathrm{Lag}}(\zeta)\,d\zeta \ \ge\ \frac{1}{64}\log\frac{\Lambda}{8}.
   \tag{10.1}
   $$
   *(In particular, if this alternative holds on the low-budget Vitali ball $B_*$ of Theorem 8.1(3), then (8.4) immediately yields $|E_\Lambda^{\mathrm{conc}}(b)| \le \frac{640\,\operatorname{cost}(b)}{\log(\Lambda/8)}$.)*
2. *(Thin-collar severing across $B_*$)* $|C_*| < \frac{1}{64}|B_*|$, *and for **every** threshold $\gamma \in (\log\frac{\Lambda}{8},\, \log\frac{\Lambda}{7})$, the compact level set $L_\gamma := \{\zeta \in B_* : g_{\mathrm{Lag}}(\zeta) = \gamma\}$ satisfies*
   $$
   \mathcal H^1(L_\gamma) \ \ge\ \mathcal P_1(L_\gamma) \ \ge\ \frac{\rho}{3500},
   \tag{10.2}
   $$
   *and the Lipschitz function $g_{\mathrm{Lag}}$ satisfies the coarea band lower bound*
   $$
   \int_{\{\zeta \in B_* : \log(\Lambda/8) < g_{\mathrm{Lag}}(\zeta) < \log(\Lambda/7)\}} \big|\nabla_u g_{\mathrm{Lag}}(\zeta)\big|\,d\zeta \ \ge\ \frac{\rho}{27000}.
   \tag{10.3}
   $$

*Proof.* By the single-disk median argument in the proof of Theorem 8.1(3) (which uses only $\mathcal R_{\mathrm{conc}}(D; B_*) > \Lambda\rho$ and $\Lambda \ge 6$), there exist $i \in \{1, 2\}$ and measurable subsets $A_+, A_- \subset B_*$ with $|A_+|, |A_-| \ge \frac{1}{32}|B_*|$ such that $|\widehat X_1(y) - \widehat X_1(x)| \ge \widehat X_{1, i}(y) - \widehat X_{1, i}(x) \ge \frac{\Lambda}{3}\rho$ for all $x \in A_-, y \in A_+$.
Along $\partial_t D_u\widehat X_t(\zeta) = D_x b(t, X_t\zeta) D_u\widehat X_t(\zeta)$ with $\|D_u\widehat X_0(\zeta)\|_{\mathrm{op}} = \|I\|_{\mathrm{op}} = 1$, Gronwall's inequality gives $\|D_u\widehat X_1(\zeta)\|_{\mathrm{op}} \le \exp(g_{\mathrm{Lag}}(\zeta))$ for every $\zeta \in \mathbb R^2$. For any $x \in A_-$ and $y \in A_+$, if $\max_{z\in[x, y]} g_{\mathrm{Lag}}(z) \le \log(\Lambda/7)$, then integrating along the segment $[x, y] \subset B_*$ ($|y - x| \le 2\rho$) would give $|\widehat X_1(y) - \widehat X_1(x)| \le 2\rho\cdot\frac{\Lambda}{7} < \frac{\Lambda}{3}\rho$, a contradiction. Thus $\max_{z\in[x, y]} g_{\mathrm{Lag}}(z) > \log(\Lambda/7)$ for all $(x, y) \in A_- \times A_+$.

If $|C_*| \ge \frac{1}{64}|B_*|$, then $g_{\mathrm{Lag}} \ge \log(\Lambda/8) > 0$ on $C_*$ gives (10.1). Assume now that $|C_*| < \frac{1}{64}|B_*|$, and put $\widetilde A_- := A_-\setminus C_*$ and $\widetilde A_+ := A_+\setminus C_*$, so $|\widetilde A_-|, |\widetilde A_+| \ge \frac{1}{64}|B_*| = \frac{\pi}{64}\rho^2$. Fix any $\gamma \in (\log\frac{\Lambda}{8}, \log\frac{\Lambda}{7})$. Since $(t, z) \mapsto |D_x b(t, z)|_F$ is Lipschitz in $z$ (with constant $\|D_x^2 b\|_{L^\infty}$) and $\zeta \mapsto \widehat X_t(\zeta)$ is smooth, $g_{\mathrm{Lag}}$ is Lipschitz on $B_*$; hence $L_\gamma$ is compact, and for every $x \in \widetilde A_-$ and $y \in \widetilde A_+$, $g_{\mathrm{Lag}}(x) < \log(\Lambda/8) < \gamma < \log(\Lambda/7) < \max_{z\in[x,y]} g_{\mathrm{Lag}}(z)$ implies $[x, y] \cap L_\gamma \ne \emptyset$ by the Intermediate Value Theorem.
Evaluating $I := \iint_{B_*\times B_*} \mathbf 1_{\widetilde A_-}(x)\,\mathbf 1_{\widetilde A_+}(y)\,dx\,dy = |\widetilde A_-|\,|\widetilde A_+| \ge \frac{\pi^2}{4096}\rho^4$ in polar coordinates $y = x + r e_\theta$ ($r \in (0, 2\rho)$, $\theta \in [0, 2\pi)$) and writing $x = \hat u_0 + s e_\theta^\perp + u e_\theta$, $y = \hat u_0 + s e_\theta^\perp + v e_\theta$ ($s \in [-\rho, \rho]$, $-\rho \le u < v \le \rho$, $r = v - u$) gives
$$
\frac{\pi^2}{4096}\,\rho^4 \ \le\ \int_0^{2\pi}\int_{-\rho}^\rho \left(\iint_{-\rho \le u < v \le \rho} \mathbf 1_{\widetilde A_-}(x)\,\mathbf 1_{\widetilde A_+}(y)\,(v - u)\,dv\,du\right) ds\,d\theta.
$$
Whenever the inner integrand is nonzero at $(s, u, v)$, $[x, y] \cap L_\gamma \ne \emptyset$ forces $s + \hat u_0\cdot e_\theta^\perp \in \pi_{\theta^\perp}(L_\gamma)$ (a compact, hence measurable, subset of $\mathbb R$), while $\iint_{-\rho \le u < v \le \rho} (v - u)\,dv\,du = \frac43\rho^3$. Hence
$$
\frac{\pi^2}{4096}\,\rho^4 \ \le\ \frac43\rho^3 \int_0^{2\pi} \mathcal L^1\big(\pi_{\theta^\perp}(L_\gamma)\big)\,d\theta \ =\ \frac{8\pi}{3}\rho^3\,\mathcal P_1(L_\gamma),
$$
so $\mathcal H^1(L_\gamma) \ge \mathcal P_1(L_\gamma) \ge \frac{3\pi}{32768}\rho > \frac{\rho}{3500}$, proving (10.2). Applying Federer's coarea formula to the Lipschitz function $g_{\mathrm{Lag}}$ on $B_*$ over $\gamma \in (\log\frac{\Lambda}{8}, \log\frac{\Lambda}{7})$ yields $\int_{\{\log(\Lambda/8)<g_{\mathrm{Lag}}<\log(\Lambda/7)\}\cap B_*} |\nabla_u g_{\mathrm{Lag}}| = \int_{\log(\Lambda/8)}^{\log(\Lambda/7)} \mathcal H^1(L_\gamma)\,d\gamma \ge \frac{\log(8/7)}{3500}\rho > \frac{\rho}{27000}$, proving (10.3). $\square$

---

### 10.2 Active-Strip Concentration Principle and Exact $O(1 + \log L)$ Verification Across All Four Benchmark Classes [PROVED]

We now establish a general active-region inequality for $\mathcal M_{\mathrm{conc}}(D)$ and $\mathcal I_{\mathrm{conc}}(b; L)$, and prove unconditionally that $\mathcal I_{\mathrm{conc}}(b; L) \le C(1 + \log L)$ holds across every unit-cost flow in all four benchmark families:

**Theorem 10.2 (Active-set concentration principle and uniform $O(1 + \log L)$ control across all four unit-cost benchmark classes).**
1. *(General two-value active-set principle)* *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$, with lifted displacement $D(\hat u) = \widehat X_1(\hat u) - \hat u$. Suppose $S \subset \mathbb T^2$ is a closed subset ($\hat S := S + \mathbb Z^2 \subset \mathbb R^2$) and $c_1, c_2 \in \mathbb R^2$ satisfy $|c_1 - c_2| \le \Delta_0$ such that $D(\hat u) \in \{c_1, c_2\}$ for all $\hat u \in \mathbb R^2\setminus\hat S$. Write $d_S(u) := \operatorname{dist}_{\mathbb T^2}(u, S)$. Whenever $d_S(u) > 0$ and every $\rho \in [d_S(u), 1/8]$ satisfies $|B_\rho(u)\cap S| \le \frac18|B_\rho|$, one has*
   $$
   \mathcal M_{\mathrm{conc}}(D)(u) \ \le\ \frac{\Delta_0}{2\,d_S(u)}.
   \tag{10.4}
   $$
   *In particular, if $S = \bigcup_{j=1}^k I_j \times \mathbb T$ (or $\mathbb T \times \bigcup_{j=1}^k I_j$) is a union of at most $k \ge 1$ closed vertical (or horizontal) strips of total area $W := |S| \in (0, \frac{1}{32}]$, then for every $L \ge 1$,*
   $$
   \mathcal I_{\mathrm{conc}}(b; L)
   \ :=\ \int_{\mathbb T^2} \min\!\Big(L,\ \log\big(1 + 12\max(1, \mathcal M_{\mathrm{conc}}(D)(u))\big)\Big)\,du
   \ \le\ \log 13 + (12 k + 1)\,W\,L + 4 k\,\Delta_0.
   \tag{10.5}
   $$
2. *(Rigorous $O(1 + \log L)$ bounds across all four unit-cost benchmark classes)* *Let $L = \log(1/\varepsilon) \ge 2$. For every smooth divergence-free flow with $\operatorname{cost}(b) \le 1$ in each of the following four classes:*
   - *(a) Every unit-cost time slice of the construction (`refs/sweeping-parallel-bands.tex` Corollary 2, with $B = J = n$, $h = n^{-n}$, $\tau = h/4$, strip shears smoothed at width $\mu = \tau/8$, and $[0, 1]$ partitioned into $M = \lceil\operatorname{cost}(b_\varepsilon)\rceil$ subintervals on each of which the time-rescaled slice $b_m$ satisfies $\operatorname{cost}(b_m) \le 1$):* *there exists an absolute constant $C_0 > 0$ such that*
     $$
     \mathcal I_{\mathrm{conc}}(b_m; L) \ \le\ C_0\,(1 + \log L) \qquad \forall\, m \in \{1, \dots, M\};
     \tag{10.6}
     $$
   - *(b) Every steady circular / multi-ring / thin-annular-jet vortex $b(z) = \omega(|z|) J z$ on $(-1/2, 1/2)^2 \simeq \mathbb T^2$ ($\omega \in C_c^\infty([0, 1/2))$, constant near $0$, $\operatorname{cost}(b) \le 1$):* *one has the thickness-independent $W^{1,1}$ displacement bound $\|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)} \le 3\,\operatorname{cost}(b) \le 3$, and consequently $|E_\Lambda^{\mathrm{conc}}(b)| \le \frac{10800}{\Lambda}$ and $\mathcal I_{\mathrm{conc}}(b; L) \le 14$ for all $L \ge 2$;*
   - *(c) Sharp time-dependent shears coupled to fiber-preserving smooth strains (`Proposition 9.4`, $\|D_x v\|_{L^\infty} \le M_{\mathrm{str}}$, $\operatorname{cost}(b) \le 1$):* *one has $\mathcal I_{\mathrm{conc}}(b; L) \le \log 13 + \log(1 + 14400 e^{2 M_{\mathrm{str}}}(M_{\mathrm{str}} + 1)) + 1$ uniformly in $L \ge 2$ and shear thickness $\mu > 0$;*
   - *(d) Three-stage dipole gather–swap–ungather flows (`Theorem 9.1` with parameter $m \ge 10^{12}$ even):* *one has $\mathcal I_{\mathrm{conc}}(b; L) \le \log 13 + 3.6\times 10^6 m^{-5/4} L$ (so at $m \ge \varepsilon^{-2}$ where the raw $\mathcal M_{\mathrm{osc}}$ integral is $(1 - o(1))L$, $\mathcal I_{\mathrm{conc}}(b; L) = \log 13 + O(\varepsilon^{5/2} L) \to \log 13$).*

*Proof.*
1. Fix $u \in \mathbb T^2$ with $r := d_S(u) > 0$. For every $\rho \in (0, r)$, the connected disk $\overline{B_\rho(\hat u)}$ is disjoint from the closed set $\hat S$, and since $D \in C^\infty(\mathbb R^2; \mathbb R^2)$ takes values in the discrete two-point set $\{c_1, c_2\}$ on $\mathbb R^2\setminus\hat S$, $D$ is constant on $\overline{B_\rho(\hat u)}$, giving $\mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u)}) = 0$. For every $\rho \in [r, 1/8]$ (if $r \le 1/8$), $|\overline{B_\rho(\hat u)}\cap\hat S| = |B_\rho(u)\cap S| \le \frac18|B_\rho|$ implies that $|\overline{B_\rho(\hat u)}\setminus\hat S| \ge \frac78|\overline{B_\rho(\hat u)}|$; testing $c := \frac12(c_1 + c_2)$ gives $|D(\zeta) - c| \le \frac12|c_1 - c_2| \le \frac{\Delta_0}{2}$ on $\overline{B_\rho(\hat u)}\setminus\hat S$, so $\mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u)}) \le \frac{\Delta_0}{2}$ and $\mathcal R_{\mathrm{conc}}/\rho \le \frac{\Delta_0}{2\rho} \le \frac{\Delta_0}{2 r}$, proving (10.4).
   Now assume $S = \bigcup_{j=1}^k [a_j, a_j + w_j]\times\mathbb T$ ($W = \sum_{j=1}^k w_j \le \frac{1}{32}$). Set $U_{\mathrm{near}} := \{u\in\mathbb T^2 : d_S(u) < 6 W\}$, which lies in $\bigcup_{j=1}^k (a_j - 6 W, a_j + w_j + 6 W)\times\mathbb T$ and hence has measure $|U_{\mathrm{near}}| \le \sum_{j=1}^k (w_j + 12 W) = (12 k + 1) W$. For every $u \in \mathbb T^2\setminus U_{\mathrm{near}}$ and $\rho \in [d_S(u), 1/8]$, $\rho \ge 6 W$ implies $|B_\rho(u)\cap S| \le \sum_{j=1}^k 2\rho w_j = 2\rho W \le \frac13\rho^2 < \frac{\pi}{8}\rho^2 = \frac18|B_\rho|$, so (10.4) applies. Writing $F(u) := \min(L, \log(1 + 12\max(1, \mathcal M_{\mathrm{conc}}(D)(u)))) \le \log 13 + (F(u) - \log 13)_+$, note that $(F(u) - \log 13)_+ \le L$ on $U_{\mathrm{near}}$, whereas on $\mathbb T^2\setminus U_{\mathrm{near}}$ we have $(F(u) - \log 13)_+ = 0$ whenever $d_S(u) \ge \frac{\Delta_0}{2}$ (including all of $\mathbb T^2\setminus U_{\mathrm{near}}$ if $\Delta_0 = 0$) and $(F(u) - \log 13)_+ \le \log(1 + \frac{6\Delta_0}{d_S(u)})$ whenever $6 W \le d_S(u) < \frac{\Delta_0}{2}$. Since $\mathbb T\setminus\bigcup_{j=1}^k [a_j, a_j + w_j]$ is a union of $k' \le k$ disjoint open intervals $(\alpha_r, \beta_r)$ on $\mathbb T$, bounding $\mathbf 1_{\{d_S < \Delta_0/2\}}\log(1 + \frac{6\Delta_0}{d_S})$ on each $(\alpha_r, \beta_r)$ by the sum of the two endpoint terms $\mathbf 1_{\{0 < x - \alpha_r < \Delta_0/2\}}\log(1 + \frac{6\Delta_0}{x - \alpha_r}) + \mathbf 1_{\{0 < \beta_r - x < \Delta_0/2\}}\log(1 + \frac{6\Delta_0}{\beta_r - x})$ and substituting $x - \alpha_r = \frac{\Delta_0}{2}\sigma$ ($\int_0^1 \log(1 + \frac{12}{\sigma})\,d\sigma = 13\log 13 - 12\log 12 < 4$) bounds the integral over $\mathbb T^2\setminus U_{\mathrm{near}}$ by $2 k' \cdot \frac{\Delta_0}{2}\cdot 4 \le 4 k\Delta_0$, proving (10.5).

2. *(a)* In `refs/sweeping-parallel-bands.tex` Corollary 2, if $n < 192$ then $L \le 191\log 192$ is bounded and $\mathcal I_{\mathrm{conc}}(b_m; L) \le L \le C_0$. Assume $n \ge 192$ ($B = J = n$, $L \le (n - 1)\log n < n\log n$). Because $b_\varepsilon(t, z) = -g(1 - t, z)$, the time-one map $\Phi_m$ of $b_m$ is $Y_m^{-1}$, where $Y_m$ is the flow over the corresponding unit-cost subinterval $[u_1, u_2] \subset [0, 1]$ of $g$. In `refs/sweeping-parallel-bands.tex` §3–§4, $g$ executes the smoothed maps $f_1, \dots, f_N$ in nondecreasing order of their labels. Smoothing each strip translation $S_s = T_{(s, 1)\times\mathbb T}(B\tau)$ ($s = (q + \frac12)\tau$, $0 \le q < \frac{1}{\tau}$) by periodic convolution in $x$ with $\rho_\mu$ ($\operatorname{supp}\rho_\mu \subset (-\mu, \mu)$, $\mu = \frac{\tau}{8} < \frac{\tau}{4}$) gives exact cost $2 B\tau$, derivative supported in $[s - \mu, s + \mu]\cup[-\mu, \mu] \bmod 1$, identity on $[\mu, s - \mu]\times\mathbb T$, and vertical translation on $[s + \mu, 1 - \mu]\times\mathbb T$. Let $f_{i_1}, \dots, f_{i_2}$ be the maps whose time intervals meet $(u_1, u_2)$, with labels $s_{\min} \le \dots \le s_{\max}$. Every shear $S_s$ with $s \in (s_{\min}, s_{\max})$ satisfies $i_1 < i < i_2$ and is fully executed in $(u_1, u_2)$; since $(s_{\min}, s_{\max})$ contains at least $\frac{s_{\max} - s_{\min}}{\tau} - 2$ midpoint labels $(q + \frac12)\tau$, $\operatorname{cost}(b_m) \le 1$ forces $(\frac{s_{\max} - s_{\min}}{\tau} - 2)\cdot 2 B\tau \le 1$, so $s_{\max} - s_{\min} \le \frac{1}{2 B} + 2\tau < \frac{1}{B}$. Every column map $f_i$ ($i_1 \le i \le i_2$, width $\ell \le \frac{1}{B}$, label $s \in \{e + \frac\ell4, e + \frac{3\ell}4\} \subset [s_{\min}, s_{\max}]$) is supported in $[e - \ell - \mu, e + \frac{3\ell}{2} + \mu]\times\mathbb T \subset [s_{\min} - \frac{2}{B}, s_{\max} + \frac{2}{B}]\times\mathbb T$. Hence outside the $k = 2$ closed strips $S_{m, 1} := [s_{\min} - \frac{2}{B}, s_{\max} + \frac{2}{B}]\times\mathbb T \bmod\mathbb Z^2$ (width $< \frac{5}{B}$) and $S_{m, 2} := [-\frac{1}{2 B}, \frac{1}{2 B}]\times\mathbb T \bmod\mathbb Z^2$ (width $\frac{1}{B}$; combined width $W < \frac{6}{n} \le \frac{1}{32}$), $Y_m$ (and hence $\Phi_m = Y_m^{-1}$, since vertical strips are invariant under vertical translations) acts as the identity on one complementary strip and as vertical translation by $(0, -\Delta_m)$ ($|\Delta_m| \le \frac12\operatorname{cost}(b_m) \le \frac12$) on the other. Applying (10.5) with $k = 2$, $W \le \frac{6}{n}$, $\Delta_0 \le \frac12$, and $L < n\log n$ yields $\mathcal I_{\mathrm{conc}}(b_m; L) \le \log 13 + 25\cdot\frac{6}{n}\cdot n\log n + 4 \le C_0(1 + \log L)$.
   *(b)* On $(-1/2, 1/2)^2$, $\widehat X_1(z) = R_{\omega(|z|)} z$ ($r = |z| \in (0, 1/2)$), so $D_z\widehat X_1(z) - I = (R_{\omega(r)} - I) + r\omega'(r)(J R_{\omega(r)} e_r)\otimes e_r$. Using $|R_\theta - I|_F = 2\sqrt{2}|\sin(\theta/2)| \le \sqrt{2}|\theta|$, $r|\omega'| \le |\omega + r\omega'| + |\omega|$, and $\sqrt{1 + (1 + \sqrt{2})^2} = \sqrt{4 + 2\sqrt{2}} < 3$,
   $$
   \big|D_z\widehat X_1(z) - I\big|_F \ \le\ \sqrt{2}|\omega(r)| + r|\omega'(r)| \ \le\ |\omega + r\omega'| + (1 + \sqrt{2})|\omega| \ <\ 3\,\sqrt{(\omega + r\omega')^2 + \omega^2} \ =\ 3\,|D_x b(z)|_F.
   $$
   Integrating gives $a := \|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)} \le 3\,\operatorname{cost}(b) \le 3$. By disk Poincaré ($\mathcal M_{\mathrm{osc}}(D) \le 2 M_2(|D_u D|_F)$) and Theorem 8.1(1) ($\mathcal M_{\mathrm{conc}}(D) \le 8\,\mathcal M_{\mathrm{osc}}(D) \le 16 M_2(|D_u D|_F)$), Proposition 6.1 Step 1 gives $|E_\Lambda^{\mathrm{conc}}(b)| \le \frac{3600 a}{\Lambda} \le \frac{10800}{\Lambda}$, and $1 + 12\max(1, \mathcal M_{\mathrm{conc}}) \le 13(1 + 16 M_2(|D_u D|_F))$ together with (7.1)'s layer-cake bound gives $\mathcal I_{\mathrm{conc}}(b; L) \le \log 13 + \log(1 + 3600 a) + 1 \le \log 13 + \log 10801 + 1 < 14$.
   *(c)* Follows identically from Proposition 9.4 ($a \le 4 e^{2 M_{\mathrm{str}}}(M_{\mathrm{str}} + 1)$) and $\mathcal I_{\mathrm{conc}}(b; L) \le \log 13 + \log(1 + 3600 a) + 1$.
   *(d)* By Theorem 9.1(1), $|\{D\ne 0\}| < 2000 m^{-5/4}$ gives $|\{\mathcal M_{\mathrm{conc}}(D) > 0\}| \le 1800\cdot 2000 m^{-5/4} = 3.6\times 10^6 m^{-5/4}$, outside which $\max(1, \mathcal M_{\mathrm{conc}}(D)) = 1$. $\square$

---

### 10.3 Action-Angle Cancellation on Rescaled Steady Saddles and Synthesis of the General Mechanism [HEURISTIC]

Testing whether localized non-radial rank-2 steady flows of small radius $r_0 \ll 1$ and unit cost can blow up $\|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)}$ or $\mathcal I_{\mathrm{conc}}(b; L)$ uncovered an instructive cancellation:
1. **Action-angle cancellation on tiny unit-cost four-lobe saddles:** For $\psi_{r_0}(z) = A\,\Psi_0(z/r_0)$ ($\Psi_0(y) = \vartheta(|y|) y_1 y_2$, compactly supported in $B_2(0)$), unit cost $\int |D_z\nabla^\perp\psi_{r_0}|_F\,dz = A\,c_{\Psi_0} = 1$ fixes $A = 1/c_{\Psi_0}$ independent of $r_0$, so $X_1^{(r_0)}(z) = r_0\,Y_T(z/r_0)$ at rescaled time $T = 1/r_0^2 \to \infty$ ($V_0 = \frac{1}{c_{\Psi_0}}\nabla^\perp\Psi_0$). Because 2D steady Hamiltonian shearing on closed action-angle lobes grows **linearly** in $T$ ($\int_{B_2(0)}|D_y Y_T(y) - I|_F\,dy = O(T)$, with the separatrix integral $\int_0^{I_{\max}} \frac{|\widetilde T'(I)|}{\widetilde T(I)^2}\,dI < \infty$ converging at the hyperbolic origin since the period $\widetilde T(I) \to \infty$ as $I \downarrow 0$), the spatial area factor $r_0^2 = 1/T$ cancels $T$ identically, keeping $\|D_u\widehat X_1^{(r_0)} - I\|_{L^1(\mathbb T^2)} = O(1)$ and $\mathcal I_{\mathrm{conc}}(b_{r_0}; L) = O(1)$ uniformly as $r_0 \downarrow 0$.
2. **Unifying mechanism across all four classes and the remaining general-flow step:** Across all tested unit-cost flows, $\mathcal I_{\mathrm{conc}}(b; L) \le C(1 + \log L)$ holds for a combination of two reasons:
   - whenever deformation does **not** compound multiplicatively across time-switched turns (shears, moving fronts, circular/annular vortices, localized steady saddles, shears + strains), $\|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)} = O(1)$ (modulo negligible-area dipole wakes ignored by $\mathcal M_{\mathrm{conc}}$), giving $|E_\Lambda^{\mathrm{conc}}(b)| = O(1/\Lambda)$ and $\mathcal I_{\mathrm{conc}}(b; L) = O(1)$;
   - whenever multi-stage turns and exchanges **do** compound multiplicatively across $k$ stages inside an active region $S$ (single-column sweeping bands, localized linked-twist mixers), each stage of turns/exchanges on $S$ consumes $\Omega(|S|)$ of the unit $L^1$ gradient budget ($\int_S m(u)\,du \le 2\,\operatorname{cost}(b) \le 2$, Proposition 7.4(2)), forcing $k\,|S| \lesssim 1$ while per-stage shear amplification $B$ costs $\Omega(|S|\,B) \lesssim 1$, so $|S|\,\log\mathcal M_{\mathrm{conc}} \lesssim |S|\,k\log B \lesssim \log(1/|S|) \lesssim \log L$.
   Turning this into an unconditional general theorem requires bridging Case 2 of Theorem 10.1 (where $B_*$ is severed along a thin high-$g_{\mathrm{Lag}}$ collar $C_*$ of Favard $1$-content $\ge \rho/3500$, after which subsequent shears act across the ambient gap between $X_t(A_+)$ and $X_t(A_-)$ rather than inside $X_t(B_*)$).

---

### 10.4 Numerical Verification of Theorems 10.1–10.2 and Steady Saddle Cancellation [NUMERICAL]

Verified in `scripts/verify_favard_coarea_and_fixed_flow_conc.c` (`clang -O2 -lm`, all assertions passing):
1. **Theorem 10.1 (`test_theorem_10_1_favard_coarea`):** On a unit-cost vertical shear across $\mu \in \{2\times 10^{-4}, 10^{-4}, 5\times 10^{-5}\}$ inside $B_* = B_{0.02}(0)$ ($\Lambda = 9$, $|C_*|/|B_*| \in \{0.01269, 0.00635, 0.00318\} < \frac{1}{64}$), Case 2 held with $\mathcal P_1(L_\gamma)/\rho = 1.2732 \ge \frac{1}{3500}$ and $\frac{1}{\rho}\int_{\{\log(9/8)<g_{\mathrm{Lag}}<\log(9/7)\}\cap B_*} |\nabla g_{\mathrm{Lag}}| \in [0.3364, 0.4750] \ge \frac{1}{27000}$.
2. **Theorem 10.2(2b) (`test_theorem_10_2_circular_vortices`):** On a superposition of a solid vortex core and counter-rotating thin annular jets across $\mu \in \{0.04, 0.01, 0.0025, 0.000625\}$, $\|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)} / \operatorname{cost}(b) \in [0.9715, 0.9800] \le 3.0000$ stayed strictly bounded independently of $\mu$.
3. **Rescaled unit-cost four-lobe hyperbolic saddle (`test_tiny_saddle_lobe_flow`):** Across $r_0 \in \{0.14, 0.08, 0.04, 0.02\}$ (rescaled rate $\alpha \in \{1.32, 4.05, 16.18, 64.73\}$), action-angle cancellation kept $\|D_u\widehat X_1 - I\|_{L^1(\mathbb T^2)} \in \{0.971, 0.963, 0.946, 0.948\}$ and $\mathcal I_{\mathrm{conc}}(b; 10) \in [2.5796, 2.7676]$ uniformly $O(1)$.
4. **Theorem 10.2(2a) (`test_theorem_10_2_periodic_slice_bands`):** Across $B \in \{64, 256, 1024, 4096\}$ ($L = B\log B \in [266.2, 34069.6]$) including the periodic return jump collar at $x = 0$, the upper-envelope ratio $\mathcal I_{\mathrm{conc}}(b_m; L) / (1 + \log L) \in \{32.06, 46.06, 48.25, 49.86\}$ converged cleanly to $O(1)$.

---

## 11. Testing Theorem 10.1 on Neon's Single-Shift Tail $\omega_*(R)$: Sharp $\frac{\log\log R}{\log R}$ Lower Bound, Exact 1D Sweep-Map Coarea Identity, Fine-Comb Obstruction, and Disjoint-Doubling $L^p$ Absorption (2026-11-26 18:36 EST)

In `refs/neon-notes.md` §7.5 (**Theorem 7.3**), Neon eliminates both $\sup_{0 < \rho \le 1/8}$ and Vitali coverings by reducing general-flow lower bounds to the **single-shift unit-cost tail**
$$
\Omega_{R, h}(b) \ :=\ \left\{u \in \mathbb T^2 : \frac{\big|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)\big|}{|h|} > R\right\},
\qquad
\omega_*(R) \ :=\ \sup\Big\{\big|\Omega_{R, h}(b)\big| : b\text{ smooth, }\operatorname{div}_x b = 0,\ \operatorname{cost}(b) \le 1,\ 0 < |h| \le \tfrac18\Big\},
$$
proving that any quantitative decay $\omega_*(R) \to 0$ yields an unconditional lower bound on $M(\varepsilon)$ (up to $\sqrt{L/\log L}$ at $\omega_*(R) \lesssim \frac{\log\log R}{\log R}$). We test directly whether our Theorem 10.1 dichotomy controls $\omega_*(R)$ and establish three sharp results on $\omega_*(R)$:
1. **Comparison, dipole immunity, sharp $\Omega(\frac{\log\log R}{\log R})$ lower bound, and $\sqrt{L/\log L}$ convexity ceiling (**Theorem 11.1**):** $\omega_*(R)$ bounds the single-radius concentration tail $\eta_{\mathrm{single}}^*(R + 1) \le 8\,\omega_*(R)$ and is completely immune to Theorem 9.1's dipole gather–swap–ungather flows ($|\Omega_{R, h}(b)| \le 2|\{D\ne 0\}| \to 0$). Conversely, combining our single-column `sweeping-parallel-bands` flow $W_*$ (Theorem 9.2) with Neon's bridge-point induction proves **$\omega_*(R) \ge c_0\frac{\log\log R}{\log R}$** for all $R \ge R_0$, establishing that $\frac{\log\log R}{\log R}$ is the optimal decay rate of $\omega_*(R)$ and (by strict convexity of $x \mapsto \frac{\log x}{x}$ on $[e^{3/2}, \infty)$) that $\sqrt{L/\log L}$ is the exact ceiling of Neon's single-shift reduction (even with slab-dependent thresholds $R_1, \dots, R_N$).
2. **Exact 1D sweep-map / coarea transfer of Theorem 10.1 to $\Omega_{R, h}(b)$ and fine-comb obstruction (**Theorem 11.2**):** Without any Vitali covering, Theorem 10.1's line-segment mechanism yields the exact constant-$1$ sweep bound $|\Omega_{R, h}(b)| \le \frac{2\,\operatorname{cost}(b)}{\log R - 1} + |h|\int_{\{\tilde g = \gamma\}} |e_h\cdot\nu_\gamma|\,d\mathcal H^1$ for almost every $\gamma \in (\frac12(\log R - 1), \log R - 1)$. However, we prove an explicit unit-cost **fine-comb obstruction**: a benign $1/M$-periodic vertical shear ($M = \lceil 1/|h|\rceil$) with jump $\frac{1}{4 M} \le \frac14|h|$ has $\Omega_{R, h}(b) = \emptyset$ (zero shift stretching), yet forces $|h|\int_{\{\tilde g = \gamma\}}|e_h\cdot\nu_\gamma|\,d\mathcal H^1 \ge 4$. Thus Theorem 10.1's $g_{\mathrm{Lag}}$-level-set length alone **cannot** prove $\omega_*(R) \to 0$.
3. **Medium-shift $L^2$ elimination down to $|h| \asymp \frac{1}{R}\sqrt{\frac{\log R}{\log\log R}}$ and disjoint-doubling Riesz $L^p$ absorption on ultra-fine shifts (**Proposition 11.3**):** Using $\|D\|_{L^2(\mathbb T^2)} \le \sqrt{2}\,\operatorname{cost}(b)$, we prove $|\Omega_{R, h}(b)| \le \frac{32\,\operatorname{cost}(b)^2}{R^2|h|^2}$ for **all** $h \ne 0$ and $R \ge 2$ (strengthening Neon Theorem 7.4(3)'s $|h| \ge 1$ threshold at unit cost all the way down to $|h| \ge \frac{8}{R}\sqrt{\frac{\log R}{\log\log R}}$), and on the remaining ultra-fine regime $0 < |h| \le \frac{1}{8 R}$ we prove that disjoint dyadic doubling sets $S_1(t), \dots, S_K(t) \subset X_t(\Omega_{R, h}(b))$ absorb **any** $L^1_t L^p_x$ ($p > 1$) component $\phi$ of $|D_x b|_F$ with $K^{-(1 - 1/p)}$ decay, isolating the singular near-rank-1 residual $E$ as the sole remaining term.

---

### 11.1 Comparison, Dipole Immunity, and Sharp $\Omega(\frac{\log\log R}{\log R})$ Lower Bound for $\omega_*(R)$ [PROVED]

**Theorem 11.1 (Properties and sharp lower bound of $\omega_*(R)$).**
1. *(Single-radius concentration domination and dipole immunity)* *For every $R \ge 1$ and every $\rho \in (0, 1/8]$,*
   $$
   \sup_{\operatorname{cost}(b)\le 1} \left|\left\{u \in \mathbb T^2 : \frac{\mathcal R_{\mathrm{conc}}(D; \overline{B_\rho(\hat u)})}{\rho} > R + 1\right\}\right| \ \le\ 8\,\omega_*(R),
   \tag{11.1}
   $$
   *and for any smooth divergence-free flow $b$ and any $h \ne 0$, $|\Omega_{R, h}(b)| \le 2\,|\{u \in \mathbb T^2 : D(u) \ne 0\}|$ (in particular, $|\Omega_{R, h}(b)| < 4000 m^{-5/4} \to 0$ on the counterexample flows of Theorem 9.1).*
2. *(Sharp lower bound $\omega_*(R) \ge c_0\frac{\log\log R}{\log R}$ and $\sqrt{L/\log L}$ Jensen ceiling — obtained independently in Neon's Proposition 7.5(2))* *There exist absolute constants $c_0 > 0$ and $R_0 > e^2$ such that*
   $$
   \omega_*(R) \ \ge\ c_0\,\frac{\log\log R}{\log R} \qquad \forall\, R \ge R_0.
   \tag{11.2}
   $$
   *Consequently, for any variable-threshold extension of `refs/neon-notes.md` Theorem 7.3 choosing $R_1, \dots, R_N \ge R_1^* := \max(R_0, \exp(e^{3/2}))$ across $N$ unit-cost slabs subject to $\sum_{m=1}^N \omega_*(R_m) \le c_1$ and $\sum_{m=1}^N \log(4 R_m) > \log\frac{1}{32\varepsilon}$, strict convexity of $x \mapsto \frac{\log x}{x}$ on $[e^{3/2}, \infty)$ forces $N$ to yield at best $M(\varepsilon) \gtrsim \sqrt{L/\log L}$ from $\omega_*$ alone.*

*Proof.*
1. Fix $b$ with $\operatorname{cost}(b) \le 1$ and $\rho \in (0, 1/8]$. Whenever $h \in \overline{B_\rho(0)}\setminus\{0\}$ satisfies $|D(\hat u + h) - D(\hat u)| > (R + 1)\rho$, $|h| \le \rho$ gives $|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)| \ge |D(\hat u + h) - D(\hat u)| - |h| > R\rho \ge R|h|$. Averaging over $h \in \overline{B_\rho(0)}$ via Fubini gives $\int_{\mathbb T^2}\frac{|\{\zeta\in\overline{B_\rho(\hat u)} : |D(\zeta) - D(\hat u)| > (R + 1)\rho\}|}{|\overline{B_\rho}|}\,du \le \omega_*(R)$; testing $c = D(\hat u)$ and applying Markov's inequality at level $\frac18$ proves (11.1). For $R \ge 1$, if $u \notin \{D\ne 0\}$ and $u + h \bmod\mathbb Z^2 \notin \{D\ne 0\}$, then $\widehat X_1(\hat u + h) - \widehat X_1(\hat u) = h$, so $u \notin \Omega_{R, h}(b)$, giving $|\Omega_{R, h}(b)| \le 2|\{D\ne 0\}|$.
2. Let $B \ge 16$ be a multiple of $4$, set $J := B$, $h_B := B^{-B}$, $\rho := 4 h_B$, and let $g$ ($Y = F_{M_*}\circ\dots\circ F_1$ with $M_* = \lceil C_*\rceil$ unit-cost slices, $I_*^\circ, G_{\mathrm{blue}}, G_{\mathrm{white}}$) be the single-column flow constructed in the proof of Theorem 9.2. Fix any $R \ge 1$ with $(4 R)^{M_*}\cdot 8 B^{-B} < \frac{1}{64}$, and define $r_m := (4 R)^m \cdot 2\rho = (4 R)^m \cdot 8 B^{-B}$ ($0 \le m \le M_*$), so $2 r_{m-1} = \frac{r_m}{2 R} \le \frac{r_{M_*}}{2} < \frac{1}{128} < \frac18$. Put $E_m := \{x \in \mathbb T^2 : |\{z\in B_{2 r_{m-1}}(\hat x) : |\widehat F_m(z) - \widehat F_m(\hat x)| > 2 R r_{m-1}\}| > \frac18|B_{2 r_{m-1}}|\}$; averaging over $h = z - \hat x \in B_{2 r_{m-1}}(0)$ and applying Markov gives $|E_m| \le 8\,\omega_*(R)$, so $\mathcal E_R := \bigcup_{m=1}^{M_*} (F_{m-1}\circ\dots\circ F_1)^{-1}(E_m)$ satisfies $|\mathcal E_R| \le 8 M_*\omega_*(R)$.
   If $8 M_*\omega_*(R) \le \frac{1}{64 B}$, then exactly as in Theorem 9.2 there exist $u \in I_*^\circ$, $\zeta_+ \in B_\rho(u)\cap(G_{\mathrm{blue}}\setminus\mathcal E_R)$, and $\zeta_- \in B_\rho(u)\cap(G_{\mathrm{white}}\setminus\mathcal E_R)$ with $d(\zeta_+, \zeta_-) \le 2\rho = r_0$. By the bridge-point induction of `refs/neon-notes.md` Theorem 7.3 (`|B_{2 r_{m-1}}(\hat x)\cap B_{2 r_{m-1}}(\hat y)| \ge \frac{9}{16}|B_{2 r_{m-1}}| > \frac14|B_{2 r_{m-1}}|` whenever $d(x, y) \le r_{m-1}$), $d(Y\zeta_+, Y\zeta_-) \le r_{M_*} < \frac{1}{64}$, contradicting $\operatorname{dist}_{\mathbb R/\mathbb Z}(Y_2\zeta_+, Y_2\zeta_-) \ge \frac{1}{64}$. Thus $\omega_*(R) > \frac{1}{512 M_* B}$ whenever $(4 R)^{M_*} < \frac{1}{512} B^B$, and choosing the minimal multiple of $4$, $B \ge 16$, with $\frac{1}{512} B^B > (4 R)^{M_*}$ yields (11.2) as in Theorem 9.2.
   Finally, $f(x) := \frac{\log x}{x}$ satisfies $f''(x) = \frac{2\log x - 3}{x^3} > 0$ on $[e^{3/2}, \infty)$. Putting $x_m := \log R_m \ge e^{3/2}$ and $\bar x := \frac{1}{N}\sum_{m=1}^N x_m$, Jensen's inequality gives $c_1 \ge \sum_{m=1}^N \omega_*(R_m) \ge c_0 N\,\frac{\log\bar x}{\bar x}$, so if $\bar x \asymp L/N \ge e^{3/2}$ then $N^2\log(L/N) \lesssim \frac{c_1}{c_0} L$, which is satisfied already at $N \asymp \sqrt{L/\log L}$. $\square$

---

### 11.2 Exact 1D Sweep-Map Transfer of Theorem 10.1 to $\Omega_{R, h}(b)$ and the Fine-Comb Obstruction [PROVED]

We now answer directly whether Theorem 10.1's $g_{\mathrm{Lag}}$-severing dichotomy controls $\Omega_{R, h}(b)$:

**Theorem 11.2 (1D sweep-map coarea bound on $\Omega_{R, h}(b)$ and fine-comb obstruction).**
1. *(Exact constant-$1$ sweep-map bound without Vitali covering)* *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$, let $h \in \mathbb R^2\setminus\{0\}$ ($e_h := h/|h|$), and let $R > e^2$. Define the smooth regularized Lagrangian gradient*
   $$
   \tilde g(u) \ :=\ \int_0^1 \sqrt{|D_x b(t, X_t u)|_F^2 + 1}\,dt - 1 \ \in\ C^\infty(\mathbb T^2).
   $$
   *Then every $u \in \Omega_{R, h}(b)$ satisfies $\int_0^1 \mathbf 1_{\{g_{\mathrm{Lag}}(\hat u + \theta h) > \log(R/2)\}} |\partial_{e_h}\widehat X_1(\hat u + \theta h)|\,d\theta > \frac{R}{2}$, and for almost every $\gamma \in (\frac12(\log R - 1),\, \log R - 1)$ (every regular value of $\tilde g$), the smooth compact $1$-manifold $\Sigma_\gamma := \{w \in \mathbb T^2 : \tilde g(w) = \gamma\}$ (with unit normal $\nu_\gamma = \nabla\tilde g / |\nabla\tilde g|$) satisfies*
   $$
   \big|\Omega_{R, h}(b)\big|
   \ \le\ \frac{2\,\operatorname{cost}(b)}{\log R - 1} \ +\ |h|\int_{\Sigma_\gamma} \big|e_h\cdot\nu_\gamma(w)\big|\,d\mathcal H^1(w),
   \tag{11.3a}
   $$
   *and averaging over $\gamma \in (\frac12(\log R - 1),\, \log R - 1)$ gives*
   $$
   \big|\Omega_{R, h}(b)\big|
   \ \le\ \frac{2\,\operatorname{cost}(b)}{\log R - 1} \ +\ \frac{2\,|h|}{\log R - 1}\int_{\{\frac12(\log R - 1) < \tilde g(u) < \log R - 1\}} \big|e_h\cdot\nabla_u\tilde g(u)\big|\,du.
   \tag{11.3b}
   $$
2. *(Fine-comb obstruction to controlling $\omega_*(R)$ via (11.3a)–(11.3b) alone)* *For every $R > e^2$ and every $h = (|h|, 0)$ with $0 < |h| \le 1/8$, there exists a steady smooth zero-mean vertical shear $b(z) = (0, G(z_1))$ on $\mathbb T^2$ with $\operatorname{cost}(b) = \frac12 \le 1$ such that $\Omega_{R, h}(b) = \emptyset$, while **every** $\gamma \in (\frac12(\log R - 1),\, \log R - 1)$ is a regular value of $\tilde g$ satisfying $|h|\int_{\Sigma_\gamma} |e_h\cdot\nu_\gamma|\,d\mathcal H^1 \ge 4$.*

*Proof.*
1. For every $u \in \Omega_{R, h}(b)$, $R|h| < |\widehat X_1(\hat u + h) - \widehat X_1(\hat u)| \le |h|\int_0^1 |\partial_{e_h}\widehat X_1(\hat u + \theta h)|\,d\theta$. Since $|\partial_{e_h}\widehat X_1(z)| \le \|D_u\widehat X_1(z)\|_{\mathrm{op}} \le e^{g_{\mathrm{Lag}}(z)} \le \frac{R}{2}$ wherever $g_{\mathrm{Lag}}(z) \le \log(R/2)$, subtracting $\frac{R}{2}$ gives $\int_0^1 \mathbf 1_{\{g_{\mathrm{Lag}}(\hat u + \theta h) > \log(R/2)\}} |\partial_{e_h}\widehat X_1(\hat u + \theta h)|\,d\theta > \frac{R}{2}$, and $\max_{\theta\in[0,1]} e^{g_{\mathrm{Lag}}(\hat u + \theta h)} > R$, i.e. $\max_{\theta\in[0,1]} g_{\mathrm{Lag}}(\hat u + \theta h) > \log R$.
   For every $a \ge 0$, $a - 1 \le \sqrt{a^2 + 1} - 1 \le a$, so $g_{\mathrm{Lag}}(u) - 1 \le \tilde g(u) \le g_{\mathrm{Lag}}(u)$ everywhere on $\mathbb T^2$, and $\int_{\mathbb T^2}\tilde g(u)\,du \le \int_{\mathbb T^2} g_{\mathrm{Lag}}(u)\,du = \operatorname{cost}(b)$ (with $\tilde g \ge 0$). Put $B_{\mathrm{bulk}} := \{u\in\mathbb T^2 : \tilde g(u) \ge \frac12(\log R - 1)\}$; Markov's inequality gives $|B_{\mathrm{bulk}}| \le \frac{2\,\operatorname{cost}(b)}{\log R - 1}$.
   By Sard's theorem, almost every $\gamma \in (\frac12(\log R - 1),\, \log R - 1)$ is a regular value of $\tilde g \in C^\infty(\mathbb T^2)$, so $\Sigma_\gamma$ is a finite union of smooth closed curves in $\mathbb T^2$. For every $u \in \Omega_{R, h}(b)\setminus B_{\mathrm{bulk}}$, we have $\tilde g(\hat u) < \frac12(\log R - 1) < \gamma < \log R - 1 < \max_{\theta\in[0,1]} \tilde g(\hat u + \theta h)$, so by the Intermediate Value Theorem there exists $\tau = \theta_* |h| \in (0, |h|)$ such that $w := u + \tau e_h \bmod\mathbb Z^2 \in \Sigma_\gamma$, i.e. $u = \Psi(w, \tau)$ where $\Psi : \Sigma_\gamma\times(0, |h|) \to \mathbb T^2$ is $\Psi(w, \tau) := w - \tau e_h \bmod\mathbb Z^2$. Along $\Sigma_\gamma$ (unit tangent $t_\gamma$, normal $\nu_\gamma = -J t_\gamma$), $|\det D\Psi(w, \tau)| = |\det(t_\gamma(w), -e_h)| = |e_h\cdot\nu_\gamma(w)|$, so the area formula gives $|\Omega_{R, h}(b)\setminus B_{\mathrm{bulk}}| \le |\Psi(\Sigma_\gamma\times(0, |h|))| \le |h|\int_{\Sigma_\gamma}|e_h\cdot\nu_\gamma|\,d\mathcal H^1$, proving (11.3a). Integrating (11.3a) over $\gamma \in (\frac12(\log R - 1),\, \log R - 1)$ via the coarea formula proves (11.3b).
2. Let $M := \lceil 1/|h|\rceil \ge 8$, $\mu := \frac{1}{16 M\log R} < \frac{1}{64 M}$, and fix an odd smooth nondecreasing profile $\chi \in C^\infty(\mathbb R; [-1/2, 1/2])$ with $\chi(s) = -\frac12$ for $s \le -1$, $\chi(s) = +\frac12$ for $s \ge 1$, $\chi(0) = 0$, and $\chi'$ strictly unimodal on $(-1, 1)$ ($\chi'(0) = 1$, $\chi''(s) > 0$ on $(-1, 0)$, $\chi''(s) < 0$ on $(0, 1)$). Define the $1/M$-periodic odd-shifted profile $G \in C^\infty(\mathbb T)$ by $G(x_1) := \frac{1}{4 M}\chi(\frac{x_1 - j/M}{\mu})$ on $[\frac{j}{M} - \frac{1}{4M}, \frac{j}{M} + \frac{1}{4M}]$ and $G(x_1) := -\frac{1}{4 M}\chi(\frac{x_1 - (j + 1/2)/M}{\mu})$ on $[\frac{j}{M} + \frac{1}{4M}, \frac{j + 1}{M} - \frac{1}{4M}]$ ($0 \le j < M$). Then $b(z) := (0, G(z_1))$ has $\int_{\mathbb T^2} b = 0$, $\operatorname{cost}(b) = 2 M\cdot\frac{1}{4 M} = \frac12$, and $|D(\hat u + h) - D(\hat u)| \le 2\|G\|_{L^\infty} = \frac{1}{4 M} \le \frac14|h|$, so $|\widehat X_1(\hat u + h) - \widehat X_1(\hat u)| \le \frac54|h| < R|h|$ everywhere ($\Omega_{R, h}(b) = \emptyset$). Meanwhile, $\tilde g(z_1, z_2) = \sqrt{G'(z_1)^2 + 1} - 1$ attains $\sqrt{(4\log R)^2 + 1} - 1 > \log R - 1$ at the center of each of the $2 M$ transition layers and $0$ outside them, with $\partial_1\tilde g \ne 0$ at every level $\gamma \in (0, \log R - 1]$; thus $\Sigma_\gamma$ consists of $4 M$ vertical circles $\{z_1 = \text{const}\}\times\mathbb T$ with $\nu_\gamma = \pm e_1$, giving $|h|\int_{\Sigma_\gamma}|e_h\cdot\nu_\gamma|\,d\mathcal H^1 = 4 M |h| \ge 4$. $\square$

---

### 11.3 Medium-Shift $L^2$ Elimination and Disjoint-Doubling Riesz $L^p$ Absorption on Ultra-Fine Shifts [PROVED]

While `refs/neon-notes.md` Theorem 7.4(3) eliminates shifts $|h| \ge \sqrt{c}$ ($= 1$ at unit cost $c = 1$), $L^2$-displacement control eliminates **all** shifts down to $|h| \asymp \frac{1}{R}\sqrt{\frac{\log R}{\log\log R}}$, and on the remaining ultra-fine regime $0 < |h| \le \frac{1}{8 R}$ disjoint doubling times absorb any $L^p$ ($p > 1$) velocity-gradient component:

**Proposition 11.3 (Medium-shift $L^2$ elimination and ultra-fine disjoint-doubling $L^p$ bound).** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$, with $\Omega_{R, h}(b) = \{u\in\mathbb T^2 : |\widehat X_1(\hat u + h) - \widehat X_1(\hat u)| > R|h|\}$.*
1. *(Universal $L^2$ shift-tail bound)* *For every $h \in \mathbb R^2\setminus\{0\}$ and every $R \ge 2$,*
   $$
   \big|\Omega_{R, h}(b)\big| \ \le\ \frac{32\,\operatorname{cost}(b)^2}{R^2\,|h|^2}.
   \tag{11.4}
   $$
   *In particular, for $\operatorname{cost}(b) \le 1$, $|\Omega_{R, h}(b)| \le \frac{\log\log R}{2\log R}$ for all $|h| \ge \frac{8}{R}\sqrt{\frac{\log R}{\log\log R}}$.*
2. *(Disjoint-doubling Riesz $L^p$ absorption on ultra-fine shifts)* *Let $R \ge 4$, put $K := \lfloor\log_2 R\rfloor \ge 2$, and let $0 < |h| \le \frac{1}{8 R}$. Set $\alpha := |\Omega_{R, h}(b)|$. Then for every $p \in (1, \infty]$ and every measurable decomposition $|D_x b(t, \zeta)|_F \le \phi(t, \zeta) + E(t, \zeta)$ ($\phi, E \ge 0$) on $[0, 1]\times\mathbb T^2$,*
   $$
   \alpha\,K\,\ln 2 \ \le\ 16\,\alpha^{1 - 1/p}\,K^{1/p}\int_0^1 \|\phi(t)\|_{L^p(\mathbb T^2)}\,dt \ +\ 16 K\int_0^1 \|E(t)\|_{L^1(\mathbb T^2)}\,dt
   \tag{11.5}
   $$
   *(with $1/p = 0$ for $p = \infty$).*

*Proof.*
1. Passing to the zero-mean frame $\tilde b(t, z) = b(t, z + \int_0^t\bar v(s)\,ds) - \bar v(t)$ leaves both $\operatorname{cost}(b)$ and $\widehat X_1(\hat u + h) - \widehat X_1(\hat u)$ unchanged, with $\|D\|_{L^2(\mathbb T^2)} \le \sqrt{2}\,\operatorname{cost}(b)$ (Theorem 7.2(3)), hence $\|D(\cdot + h) - D(\cdot)\|_{L^2(\mathbb T^2)} \le 2\sqrt{2}\,\operatorname{cost}(b)$. For $R \ge 2$, $u \in \Omega_{R, h}(b)$ implies $|D(\hat u + h) - D(\hat u)| > (R - 1)|h| \ge \frac12 R|h|$, so Chebyshev's inequality gives $|\Omega_{R, h}(b)| \le \frac{8\,\operatorname{cost}(b)^2}{(R|h|/2)^2} = \frac{32\,\operatorname{cost}(b)^2}{R^2|h|^2}$.
2. Put $w_h(t, \hat u) := \widehat X_t(\hat u + h) - \widehat X_t(\hat u)$ and $r_k := 2^k|h|$ ($0 \le k \le K$; note $r_K \le R|h| \le \frac18$). For each $u \in \Omega_{R, h}(b)$, $|w_h(0, \hat u)| = r_0$ and $|w_h(1, \hat u)| > r_K$; defining $\sigma_k(u) := \inf\{t\in[0, 1] : |w_h(t, \hat u)| \ge r_k\}$ and $\alpha_k(u) := \sup\{t\in[0, \sigma_k(u)) : |w_h(t, \hat u)| \le r_{k-1}\}$ ($1 \le k \le K$) produces pairwise disjoint open intervals $I_k(u) := (\alpha_k(u), \sigma_k(u))$ ($0 \le \alpha_1 < \sigma_1 \le \dots \le \alpha_K < \sigma_K < 1$) on which $r_{k-1} < |w_h(t, \hat u)| < r_k$ and $\int_{I_k(u)} \partial_t\log|w_h(t, \hat u)|\,dt = \ln 2$.
   For $t \in I_k(u)$, the disk-ray estimate of `refs/neon-notes.md` Proposition 4.1 (at $|z - z'| \le r_k$) gives
   $$
   \partial_t\log|w_h(t, \hat u)| \ \le\ \frac{|b(t, X_t(u + h)) - b(t, X_t u)|}{r_{k-1}} \ \le\ \frac{4}{\pi r_k}\left(\int_{B_{r_k}(X_t u)}\frac{|D_x b(t, \zeta)|_F}{|\zeta - X_t u|}\,d\zeta + \int_{B_{r_k}(X_t(u + h))}\frac{|D_x b(t, \zeta)|_F}{|\zeta - X_t(u + h)|}\,d\zeta\right).
   $$
   Summing over $k = 1, \dots, K$ and integrating over $u \in \Omega_{R, h}(b)$ gives $\alpha K\ln 2 \le \int_0^1\int_{\mathbb T^2} |D_x b(t, \zeta)|_F (W(t, \zeta) + W'(t, \zeta))\,d\zeta\,dt$, where $W(t, \zeta) := \frac{4}{\pi}\sum_{k=1}^K \frac{1}{r_k}\int_{S_k(t)\cap B_{r_k}(\zeta)} |\zeta - x|^{-1}\,dx$ for $S_k(t) := \{X_t u : u\in\Omega_{R, h}(b),\ t\in I_k(u)\}$ (and $W'(t, \zeta)$ with $S'_k(t) := \{X_t(u + h) : u\in\Omega_{R, h}(b),\ t\in I_k(u)\}$). Because $I_1(u), \dots, I_K(u)$ are disjoint and $u \mapsto X_t u$ preserves area, $S_1(t), \dots, S_K(t) \subset X_t(\Omega_{R, h}(b))$ are pairwise disjoint at every $t$, with $\sum_{k=1}^K |S_k(t)| \le \alpha$. Since $\int_{B_{r_k}(0)} |y|^{-1}\,dy = 2\pi r_k$ and $r_k \le \frac18 < \frac12$, we have $\|W(t)\|_{L^\infty(\mathbb T^2)} \le \frac{4}{\pi}\sum_{k=1}^K \frac{2\pi r_k}{r_k} = 8 K$ and $\|W(t)\|_{L^1(\mathbb T^2)} = 8\sum_{k=1}^K |S_k(t)| \le 8\alpha$ (and identically for $W'$). For $\frac1p + \frac1q = 1$ ($1 \le q < \infty$), $\|W(t)\|_{L^q} \le \|W(t)\|_{L^1}^{1/q}\|W(t)\|_{L^\infty}^{1 - 1/q} \le 8\,\alpha^{1 - 1/p} K^{1/p}$; applying Hölder's inequality to $\phi(t)$ and the $L^\infty$ bound $16 K$ to $E(t)$ yields (11.5). $\square$

---

### 11.4 Numerical Verification of Theorems 11.1–11.2 and Proposition 11.3 [NUMERICAL]

Verified in `scripts/verify_single_shift_omega.c` (`clang -O2 -Wall -Wextra -lm`, zero warnings, all assertions passing):
1. **Theorem 11.1 (`test_theorem_11_1_lower_bound_and_dipoles`):** On the single-column `sweeping-parallel-bands` map $W_*$ across $B \in \{4, 8, 12\}$ ($J = 4$, $h = (0, \frac12 B^{-4})$, $R = \frac14 B^4 \in \{64, 1024, 5184\}$), $|\Omega_{R, h}| = \{0.2305, 0.1158, 0.0777\} \approx 0.93/B \asymp \frac{\log\log R}{\log R}$; on the dipole displacements across $N \in \{16, 64, 256\}$, $|\Omega_{4, h}|$ decayed $0.1648 \to 0.0590 \to 0.0220 \le 2|\{D\ne 0\}|$.
2. **Theorem 11.2 (`test_theorem_11_2_sweep_and_comb`):** On a unit-cost vertical shear ($R = 12, h = (0.004, 0.002)$), $|\Omega_{12, h}| = 0.00860 \le 4 h_1 = 0.01600 \le \mathrm{RHS}(11.3\mathrm{a}) = 0.6894$; on the fine-comb shear ($M = 250$ teeth of jump $0.001$), $|\Omega_{12, h}| = 0.00000$ while $|h|\int_{\Sigma_\gamma}|e_h\cdot\nu_\gamma|\,d\mathcal H^1 = 4.000$.
3. **Proposition 11.3 (`test_proposition_11_3_l2_and_riesz_lp`):** At $R = 256$ across $|h| \in \{0.04, 0.08, 0.12\}$, (11.4) bounded $|\Omega_{256, h}| \le \{0.3052, 0.0763, 0.0339\}$; on a smooth cellular hyperbolic strain at ultra-fine shift $|h| = 10^{-5}$, $R = 8$ ($K = 3$), $\alpha = |\Omega_{8, h}| = 0.045$ satisfied $\mathrm{LHS}(11.5) = 0.0936 \le \mathrm{RHS}(11.5) = 20.3156$.

---

## 12. Tower-Free Scale-Invariant Spatial Reduction of $\omega_*(R)$: Anisotropic Shear Suppression, Harnack Elimination of Rank-2 $\sigma^{-2}$ Blowup, and Isolation of Misaligned Near-Rank-1 Encounters (2026-11-26 19:03 EST)

Proposition 11.3(1) eliminates all shifts $|h| \ge \frac{8}{R}\sqrt{\frac{\log R}{\log\log R}}$ at the optimal $O(\frac{\log\log R}{\log R})$ rate, while Proposition 11.3(2) absorbs global $L^1_t L^p_x$ ($p > 1$) velocity-gradient components on $0 < |h| \le \frac{1}{8 R}$ — but applying `refs/explicit-lower-bound.tex` Lemma 4 naively to (11.5) still incurs $\|\phi(t)\|_{L^\infty} \lesssim \sigma^{-2}\|D_x b(t)\|_{L^1}$ (which blows up as $\sigma \le R|h| \to 0$ on ultra-fine shifts), and in `refs/explicit-lower-bound.tex` / `refs/neon-notes.md` Theorem 6.2 the Eulerian commutator method requires time smoothing $\tau_k$ and incurs the partition-of-unity switching flux $\Sigma_{\mathrm{sw}}^*(\tau_k, \sigma_k)$.

We now prove that on the Lagrangian doubling intervals $I_k(u)$ of $\Omega_{R, h}(b)$, **all four non-shear / aligned obstructions vanish scale-invariantly with zero exponential tower**:
1. **Anisotropic bridge-rectangle kernel bound (**Lemma 12.1**):** For any velocity field with $D v = f\,e\otimes n + \widetilde E$ ($f \ge 0$, $n = e^\perp$) and any pair $(\hat z_0, \hat z'_0)$ with $|(\hat z'_0 - \hat z_0)\cdot e| \le r$ and $|(\hat z'_0 - \hat z_0)\cdot n| \le \eta_0 r$, averaging over an $(r \times \eta_0 r)$ bridge rectangle centered at $\frac12(\hat z_0 + \hat z'_0)$ bounds $|v(\hat z'_0) - v(\hat z_0)|$ by fixed translation-invariant kernels $K_{\mathrm{sh}}, K_{\mathrm{err}}$ with $\|K_{\mathrm{sh}}\|_{L^1} = \frac{81}{32}\eta_0 r < 3\eta_0 r$ and $\|K_{\mathrm{err}}\|_{L^1} < 5 r$, suppressing shear-aligned doubling steps by $\eta_0$.
2. **Tower-free spatial-only multiscale reduction of $\omega_*(R)$ (**Theorem 12.2**):** Using the **spatial-only** monotone functional $\mathcal M_{\mathrm{sp}}(\sigma) := \int_0^1 \|D_x b(t, \cdot) *_x p_{\sigma^2}\|_{L^1(\mathbb T^2)}\,dt \in [0, \operatorname{cost}(b)]$ (with **no** time scale $\tau$, **no** $\sup_t \|D_x b(t)\|_{L^1}$ hypothesis, and **no** partition-of-unity derivatives because $1 = \int_{\mathbb T^2}\bar p(X_t u - x)\,dx$ is inserted directly into the pair difference), we combine:
   - geometric-series cancellation $\sum_{k\in\mathcal K_*} \frac{4\sigma'}{r_{k-1}} c \le \frac{8 c}{M_0}$ of sub-$\sigma'$ velocity error $b - b_{\sigma'}$;
   - `refs/explicit-lower-bound.tex` Lemma 4 + `refs/neon-notes.md` Lemma 6.1(1, 2a–b) Harnack weight $\Phi_{\tilde\sigma}^{\mathrm{per}}$ + **pairwise time-disjointness** of $\{I_k(u)\}_{k\in\mathcal K_*}$ for each $u$, which bounds the **entire** Rank-2 bounded piece across $K_*$ scales by $\frac{2\cdot 10^6(\beta + 2)^2}{\gamma^{5/2}}\,c$ (**free of both $\sigma^{-2}$ and $K_*$**); and
   - Lemma 12.1 on $Z_{\mathrm{r1}}(t)$, which absorbs all shear-aligned steps $|w_h(t, \hat u)\cdot n(t, x)| \le \eta_0 r_k$.
   Consequently, for any unit-cost flow, either $|\Omega_{R, h}(b)| < 10^6(\log R)^{-1/51}$ or on a scale-stable block $\mathcal K_*$ of $K_* \asymp \alpha^{-7/2}(\log\frac{e}{\alpha})^2$ dyadic scales, at least half of $\alpha K_*\ln 2$ comes exclusively from the **misaligned near-rank-1 integral** $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ ($|w_h(t, \hat u)\cdot n(t, x)| > \frac{\alpha}{1000} r_k$). Any bound $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) < \frac12\alpha K_*\ln 2$ therefore immediately yields $M(\varepsilon) \ge c\,L^{1/52}$ for all smooth divergence-free flows via `refs/neon-notes.md` Theorem 7.3(3).

---

### 12.1 Anisotropic Bridge-Rectangle Kernel Bound for Near-Rank-1 Velocity Differences [PROVED]

**Lemma 12.1 (Anisotropic bridge-rectangle bound).** *Let $e \in \mathbb S^1$, $n := e^\perp$, $r > 0$, and $\eta_0 \in (0, 1]$, and set $\widetilde{\mathcal R}_0 := \{\xi \in \mathbb R^2 : |\xi\cdot e| \le \frac32 r,\ |\xi\cdot n| \le \frac32\eta_0 r\} \subset B_{3 r}(0)$ and $\vartheta_{\min}(\xi) := \max\!\left(\frac{|\xi\cdot e|}{3 r / 2},\, \frac{|\xi\cdot n|}{3\eta_0 r / 2}\right)$ for $\xi \in \mathbb R^2\setminus\{0\}$. Then the nonnegative kernels*
$$
K_{\mathrm{sh}}(\xi) \ :=\ \frac{|\xi\cdot n|}{8\eta_0 r^2\,\vartheta_{\min}(\xi)^2}\,\mathbf 1_{\widetilde{\mathcal R}_0\setminus\{0\}}(\xi),
\qquad
K_{\mathrm{err}}(\xi) \ :=\ \frac{|\xi|}{8\eta_0 r^2\,\vartheta_{\min}(\xi)^2}\,\mathbf 1_{\widetilde{\mathcal R}_0\setminus\{0\}}(\xi)
$$
*satisfy*
$$
\|K_{\mathrm{sh}}\|_{L^1(\mathbb R^2)} \ =\ \frac{81}{32}\,\eta_0\,r \ <\ 3\,\eta_0\,r,
\qquad
\|K_{\mathrm{err}}\|_{L^1(\mathbb R^2)} \ \le\ \frac{27\sqrt{2}}{8}\,r \ <\ 5\,r,
\tag{12.1}
$$
*and for every $v \in C^1(\mathbb R^2; \mathbb R^2)$, every decomposition $D v(\zeta) = f(\zeta)\,e\otimes n + \widetilde E(\zeta)$ on $\mathbb R^2$ with $f \ge 0$ measurable, and every $\hat z_0, \hat z'_0 \in \mathbb R^2$ satisfying $|(\hat z'_0 - \hat z_0)\cdot e| \le r$ and $|(\hat z'_0 - \hat z_0)\cdot n| \le \eta_0 r$,*
$$
\big|v(\hat z'_0) - v(\hat z_0)\big|
\ \le\ \sum_{\hat p \in \{\hat z_0, \hat z'_0\}} \int_{\mathbb R^2} \Big(f(\zeta)\,K_{\mathrm{sh}}(\zeta - \hat p) \ +\ |\widetilde E(\zeta)|_F\,K_{\mathrm{err}}(\zeta - \hat p)\Big)\,d\zeta.
\tag{12.2}
$$

*Proof.* Put $m := \frac12(\hat z_0 + \hat z'_0)$ and $\mathcal R := \{z\in\mathbb R^2 : |(z - m)\cdot e| \le r,\ |(z - m)\cdot n| \le \eta_0 r\}$, so $|\mathcal R| = 4\eta_0 r^2$ and $|v(\hat z'_0) - v(\hat z_0)| \le \fint_{\mathcal R} |v(z) - v(\hat z_0)|\,dz + \fint_{\mathcal R} |v(z) - v(\hat z'_0)|\,dz$. For every $z \in \mathcal R$ and $\hat p \in \{\hat z_0, \hat z'_0\}$, writing $z - \hat p = (z - m) \pm \frac12(\hat z'_0 - \hat z_0)$ gives $|(z - \hat p)\cdot e| \le \frac32 r$ and $|(z - \hat p)\cdot n| \le \frac32\eta_0 r$, so $\mathcal R \subset \hat p + \widetilde{\mathcal R}_0$ (and $|\xi|^2 \le \frac94 r^2(1 + \eta_0^2) \le \frac92 r^2 < 9 r^2$ on $\widetilde{\mathcal R}_0$). Since $|D v(\zeta)(z - \hat p)| \le f(\zeta)|(z - \hat p)\cdot n| + |\widetilde E(\zeta)|_F |z - \hat p|$, enlarging $\mathcal R$ to $\hat p + \widetilde{\mathcal R}_0$ inside $\frac{1}{4\eta_0 r^2}\int_{\mathcal R}\int_0^1 |D v(\hat p + \vartheta(z - \hat p))(z - \hat p)|\,d\vartheta\,dz$ and substituting $\zeta = \hat p + \vartheta(z - \hat p)$ ($dz = \vartheta^{-2}\,d\zeta$, $z - \hat p = \vartheta^{-1}(\zeta - \hat p) \in \widetilde{\mathcal R}_0 \iff \vartheta \in [\vartheta_{\min}(\zeta - \hat p), 1]$) with $\int_{\vartheta_{\min}}^1 \vartheta^{-3}\,d\vartheta \le \frac{1}{2\vartheta_{\min}^2}$ proves (12.2).

Finally, substituting $\xi = (\frac32 r\,y_1)e + (\frac32\eta_0 r\,y_2)n$ on $[-1, 1]^2$ ($d\xi = \frac94\eta_0 r^2\,dy_1\,dy_2$, $\vartheta_{\min}(\xi) = \max(|y_1|, |y_2|)$) gives $|\xi\cdot n| = \frac32\eta_0 r |y_2|$ and $|\xi| = \frac32 r\sqrt{y_1^2 + \eta_0^2 y_2^2} \le \frac32\sqrt{2}\,r\max(|y_1|, |y_2|)$. Since $\int_{[-1,1]^2}\frac{|y_2|}{\max(|y_1|,|y_2|)^2}\,dy_1\,dy_2 = 4\int_0^1\int_0^{y_1}\frac{y_2}{y_1^2}\,dy_2\,dy_1 + 4\int_0^1\int_0^{y_2}\frac{1}{y_2}\,dy_1\,dy_2 = 6$ and $\int_{[-1,1]^2}\frac{1}{\max(|y_1|,|y_2|)}\,dy_1\,dy_2 = 8\int_0^1\int_0^{y_1}\frac{1}{y_1}\,dy_2\,dy_1 = 8$, we obtain $\|K_{\mathrm{sh}}\|_{L^1} = \frac{27}{64}\eta_0 r\cdot 6 = \frac{81}{32}\eta_0 r < 3\eta_0 r$ and $\|K_{\mathrm{err}}\|_{L^1} \le \frac{27\sqrt{2}}{64} r\cdot 8 = \frac{27\sqrt{2}}{8} r < 5 r$, proving (12.1). $\square$

---

### 12.2 Tower-Free Scale-Invariant Spatial Reduction of $\omega_*(R)$ to Misaligned Near-Rank-1 Encounters [PROVED]

For any smooth divergence-free $b$ on $[0, 1]\times\mathbb T^2$, define the **spatial-only Gaussian gradient norm** $\mathcal M_{\mathrm{sp}}(s) := \int_0^1\int_{\mathbb T^2} |(D_x b(t, \cdot) *_x p_{s^2})(x)|_F\,dx\,dt \in [0, \operatorname{cost}(b)]$. For any $0 < \sigma' \le \frac12\sigma$, put $b_{\sigma'}(t, \cdot) := b(t, \cdot) *_x p_{\sigma'^2}$, $F(t, \cdot) := D_x b_{\sigma'}(t, \cdot)$, $\bar p := p_{\sigma^2 - \sigma'^2}$, $\bar F(t, \cdot) := F(t, \cdot) *_x \bar p = D_x b(t, \cdot) *_x p_{\sigma^2}$, and $U(t, x) := \bar F(t, x)/|\bar F(t, x)|_F$ on $\{\bar F\ne 0\}$ ($0$ on $\{\bar F = 0\}$). For $\gamma \in (0, \frac14]$, let $Z_{\mathrm{r1}}(t) := \{x\in\mathbb T^2 : \bar F(t, x)\ne 0,\ |\det U(t, x)| < \gamma\}$, and on $Z_{\mathrm{r1}}(t)$ choose Borel unit vectors $e(t, x) \in \mathbb S^1$, $n(t, x) := e(t, x)^\perp$ satisfying $|U(t, x) - e(t, x)\otimes n(t, x)|_F < 5\gamma$ (by the singular-value construction in the proof of `refs/explicit-lower-bound.tex` Lemma 3).

**Theorem 12.2 (Tower-free scale-invariant reduction of $\omega_*(R)$).** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$ and $\operatorname{cost}(b) = c \in (0, 1]$, let $R \ge 2^{40}$, let $0 < |h| < \frac{8}{R}\sqrt{\frac{\log R}{\log\log R}}$, and set $\alpha := |\Omega_{R, h}(b)|$, $R_1 := \lfloor\sqrt{R}\rfloor \ge 2^{20}$, $K_1 := \lfloor\log_2 R_1\rfloor$, and $r_k := 2^k |h|$ ($0 \le k \le K_1$).*
1. *(General parametric inequality)* *Let $\gamma \in (0, \frac14]$, $\eta_0 \in (0, 1]$, $\Lambda_0 \ge e^{25}$, $\beta := 2(\log\Lambda_0)^{1/2} \ge 10$, $c_0 := \min(\frac{\gamma}{96}, \frac{1}{30\beta})$, $M_0 \ge 2$, $m_{\mathrm{pad}} := \lceil\log_2(M_0/c_0)\rceil + 1$, $m_{\mathrm{top}} := \lceil\log_2(\frac{125(\beta + 2)}{c_0})\rceil$, and integers $K_* \ge 1, J \ge 1$ satisfy*
   $$
   K_1 \ \ge\ m_{\mathrm{top}} \ +\ J\,(K_* + m_{\mathrm{pad}}).
   \tag{12.3}
   $$
   *Then there exist $0 < \sigma' \le \frac12\sigma \le \frac{1}{2000(\beta + 2)}$ with $\mathcal M_{\mathrm{sp}}(\sigma') - \mathcal M_{\mathrm{sp}}(\sigma) \le \frac{c}{J}$ and a block $\mathcal K_* \subset \{1, \dots, K_1\}$ of $|\mathcal K_*| = K_*$ consecutive indices with $M_0\sigma' \le r_{k-1} < r_k \le c_0\sigma$ ($\forall\, k\in\mathcal K_*$) such that*
   $$
   \alpha\,K_*\,\ln 2
   \ \le\ c\left[\frac{8}{M_0} + \frac{16 K_*}{\Lambda_0} + \frac{64 K_*}{J} + \frac{2\cdot 10^6(\beta + 2)^2}{\gamma^{5/2}} + \frac{4\cdot 10^7 K_*\Lambda_0^2}{\gamma^{3/2} J^{1/4}} + 48\eta_0 K_* + 80 K_*\!\left(\frac{\sqrt{2}}{\sqrt{J}} + 5\gamma\right)\right]
   \ +\ \mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*),
   \tag{12.4}
   $$
   *where $\{I_k(u)\}_{k=1}^{K_1}$ are the pairwise disjoint doubling intervals of Proposition 11.3(2) on $\Omega_{R_1, h}(b) \supset \Omega_{R, h}(b)$ and*
   $$
   \mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)
   \ :=\ \int_0^1 \int_{Z_{\mathrm{r1}}(t)} \sum_{k\in\mathcal K_*} \int_{\{u\in\Omega_{R, h}(b) : t\in I_k(u),\ d(x, X_t u)\le\beta\sigma,\ |w_h(t,\hat u)\cdot n(t, x)| > \eta_0 r_k\}} \bar p(X_t u - x)\,\frac{\big|b_{\sigma'}(t, \widehat X_t(\hat u + h)) - b_{\sigma'}(t, \widehat X_t u)\big|}{r_{k-1}}\,du\,dx\,dt.
   \tag{12.5}
   $$
2. *(Polynomial-scale specialization)* *In particular, if $\alpha \ge 10^6\,(\log R)^{-1/51}$, then choosing $\eta_0 = 10^{-3}\alpha$, $\gamma = 10^{-4}\alpha$, $M_0 = \frac{200}{\alpha}$, $K_* = \lceil 10^{21}\alpha^{-7/2}(\log\frac{e}{\alpha})^2\rceil$, $\Lambda_0 = \max(e^{25}, \frac{400 K_*}{\alpha})$, and $J = \lceil 10^{256}\alpha^{-46}(\log\frac{e}{\alpha})^{16}\rceil$ satisfies (12.3) and forces*
   $$
   \mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) \ >\ \frac12\,\alpha\,K_*\,\ln 2.
   \tag{12.6}
   $$

*Proof.*
1. Since $R \ge 2^{40}$, we have $\frac{8}{R}\sqrt{\frac{\log R}{\log\log R}} < \frac{1}{8\sqrt{R}} \le \frac{1}{8 R_1}$, so $|h| < \frac{1}{8 R_1}$, $r_{K_1} \le R_1 |h| < \frac18$, and $\Omega_{R, h}(b) \subset \Omega_{R_1, h}(b)$. Put $k_{\max} := K_1 - m_{\mathrm{top}} \ge J(K_* + m_{\mathrm{pad}})$, and for $j \in \{1, \dots, J\}$ set $\mathcal K_j := \{k_{\max} - j(K_* + m_{\mathrm{pad}}) + m_{\mathrm{pad}} + 1, \dots, k_{\max} - (j - 1)(K_* + m_{\mathrm{pad}})\}$ ($|\mathcal K_j| = K_*$, $\min\mathcal K_J \ge m_{\mathrm{pad}} + 1 \ge 2$), $\sigma'_j := M_0^{-1} r_{\min\mathcal K_j - 1}$, and $\sigma_j := c_0^{-1} r_{\max\mathcal K_j}$. Then $\sigma_j/\sigma'_j = \frac{M_0}{c_0} 2^{K_*} \ge 1200 \ge 2$, $\sigma'_j / \sigma_{j+1} = \frac{c_0}{M_0} 2^{m_{\mathrm{pad}}} \ge 2$ (so $\sigma_1 > \sigma'_1 > \dots > \sigma_J > \sigma'_J > 0$), and $\sigma_1 = c_0^{-1} 2^{-m_{\mathrm{top}}} r_{K_1} \le c_0^{-1}\frac{c_0}{125(\beta+2)}\cdot\frac18 = \frac{1}{1000(\beta + 2)}$. Since $p_{s_2^2} = p_{s_1^2} *_x p_{s_2^2 - s_1^2}$ implies $0 \le \mathcal M_{\mathrm{sp}}(s_2) \le \mathcal M_{\mathrm{sp}}(s_1) \le c$ for $0 < s_1 < s_2$, summing $\mathcal M_{\mathrm{sp}}(\sigma'_j) - \mathcal M_{\mathrm{sp}}(\sigma_j)$ over $j = 1, \dots, J$ yields $j^*$ with $\mathcal M_{\mathrm{sp}}(\sigma') - \mathcal M_{\mathrm{sp}}(\sigma) \le \frac{c}{J}$ for $(\sigma', \sigma, \mathcal K_*) := (\sigma'_{j^*}, \sigma_{j^*}, \mathcal K_{j^*})$.

   Define $f_{t, x}(z) := \langle F(t, z), U(t, x)\rangle_+ \ge 0$ and $E_{t, x}(z) := F(t, z) - f_{t, x}(z) U(t, x)$. Exactly as in `refs/explicit-lower-bound.tex` eq. (10), Cauchy–Schwarz for $\bar p(z - x)\,dz\,dx\,dt$ gives $\int_0^1\iint |E_{t, x}(z)|_F \bar p(z - x)\,dz\,dx\,dt \le \sqrt{2\mathcal M_{\mathrm{sp}}(\sigma')(\mathcal M_{\mathrm{sp}}(\sigma') - \mathcal M_{\mathrm{sp}}(\sigma))} \le \frac{\sqrt{2}\,c}{\sqrt{J}}$. Moreover, $s_0 := \sigma^2 - \sigma'^2 \in [\frac34\sigma^2, \sigma^2]$ and $(\beta + 2)\sigma \le 10^{-3}$; hence `refs/explicit-lower-bound.tex` Section 6.5 gives $G_{s_0}(y) \le \bar p(y) \le 2 G_{s_0}(y)$ for $|y| \le (\beta + 2)\sigma$, and for every $|y| \le \beta\sigma$ and $|y_1| \le 4 r_k \le 4 c_0\sigma \le \frac{2\sigma}{15\beta}$ we have $\frac{G_{s_0}(y)}{G_{s_0}(y + y_1)} \le \exp(\frac{2|y||y_1| + |y_1|^2}{3\sigma^2}) < 2$, so $\bar p(y) \le 4\,\bar p(y + y_1)$.

   As in Proposition 11.3(2), $\alpha K_*\ln 2 \le \int_{\Omega_{R, h}(b)}\sum_{k\in\mathcal K_*}\int_{I_k(u)} \frac{|b(t, \widehat X_t(\hat u + h)) - b(t, \widehat X_t u)|}{r_{k-1}}\,dt\,du$. Split $b = (b - b_{\sigma'}) + b_{\sigma'}$:
   - *Sub-$\sigma'$ velocity error:* Since $\|b(t) - b_{\sigma'}(t)\|_{L^1(\mathbb T^2)} \le \sqrt{\pi}\,\sigma'\|D_x b(t)\|_{L^1(\mathbb T^2)} < 2\sigma'\|D_x b(t)\|_{L^1(\mathbb T^2)}$ and $X_t$ preserves area, the $b - b_{\sigma'}$ term contributes at most $\sum_{k\in\mathcal K_*}\frac{4\sigma'}{r_{k-1}} c \le \frac{8 c}{M_0}$ (as $r_{k-1} \ge M_0\sigma'$ doubles with $k$).
   - *Inserting $1 = \int_{\mathbb T^2}\bar p(X_t u - x)\,dx$ into the $b_{\sigma'}$ term:*
     1. *Gaussian tail $d(x, X_t u) > \beta\sigma$:* Since $\int_{d(x, z_0) > \beta\sigma}\bar p(z_0 - x)\,dx \le e^{-\beta^2/4} = \Lambda_0^{-1}$, integrating $x$ out first and applying Proposition 11.3(2) ($\|W(t)\|_{L^\infty} + \|W'(t)\|_{L^\infty} \le 16 K_*$, $\|F(t)\|_{L^1} \le \|D_x b(t)\|_{L^1}$) gives at most $\frac{16 K_* c}{\Lambda_0}$.
     2. *$Z_{\mathrm{zero}}(t) = \{\bar F(t, \cdot) = 0\}$, $d(x, X_t u) \le \beta\sigma$:* For $\zeta \in B_{r_k}(X_t u)\cup B_{r_k}(X_t(u+h))$ we have $|\zeta - X_t u| < 2 r_k < 4 r_k$, so $\bar p(X_t u - x) \le 4\bar p(\zeta - x)$; Proposition 11.3(2) bounds this piece by $64 K_*\int_0^1\int_{Z_{\mathrm{zero}}(t)} (|F(t)|_F *_x \bar p - |\bar F(t)|_F)(x)\,dx\,dt \le \frac{64 K_* c}{J}$.
     3. *$Z_{\mathrm{two}}(t) = \{\bar F(t, \cdot)\ne 0,\ |\det U(t, \cdot)| \ge \gamma\}$, $d(x, X_t u) \le \beta\sigma$:* Put $\tilde\sigma := (\beta + 2)\sigma \le 10^{-3}$. For each $(t, x) \in [0, 1]\times Z_{\mathrm{two}}(t)$, let $P$ ($\det P = \pm 1$, $\|P\|, \|P^{-1}\| \le 2\gamma^{-1/2}$), $\lambda := \frac{\sqrt{\gamma}\,\sigma}{8}$, and $\{\mathcal E_{i, s}\}$ be the cover of $B_{\beta\sigma}(x)$ from `refs/explicit-lower-bound.tex` Section 6.5 ($\bigcup_i\mathcal E_{i, \lambda/2} \supset B_{\beta\sigma}(x)$, $\mathcal E_{i, 4\lambda} \subset B_{\tilde\sigma}(x)$, $\sum_i \mathbf 1_{\mathcal E_{i, 4\lambda}} \le 315$), and partition $B_{\beta\sigma}(x)$ into disjoint Borel sets $B_i^* \subset \mathcal E_{i, \lambda/2}$. Whenever $X_t u \in B_i^*$ and $\zeta \in B_{r_k}(X_t u)\cup B_{r_k}(X_t(u+h))$, we have $|\zeta - X_t u| < 2 r_k \le 2 c_0\sigma \le \frac{\gamma\sigma}{48}$, so $|P^{-1}(\zeta - X_t u)| < \frac{\sqrt{\gamma}\,\sigma}{24} < \frac{\lambda}{2}$ and $\zeta \in \mathcal E_{i, \lambda}$. Applying `refs/explicit-lower-bound.tex` Lemma 4 to $b_{\sigma'}(t, \cdot)$ on $\mathcal E_{i, 4\lambda}$ gives $\phi_{t, x, i}$ on $\mathcal E_{i, 2\lambda}$ with $|F(t, \zeta)|_F \le |\phi_{t, x, i}(\zeta)| + |f_{t, x}(\zeta) - \phi_{t, x, i}(\zeta)| + |E_{t, x}(\zeta)|_F$:
        - *Bounded part $|\phi_{t, x, i}|$:* As in `refs/neon-notes.md` Theorem 6.2 Step 3, for every $\zeta, w \in B_{\tilde\sigma}(x)$ we have $\Phi_{\tilde\sigma}^{\mathrm{per}}(\zeta - w) \ge \frac{1}{25\pi\tilde\sigma^2}$, and Lemma 6.1(2b) of `refs/neon-notes.md` ($8\sigma'^2/\tilde\sigma^2 < \ln 2$) gives $(|F(t)|_F *_x \Phi_{\tilde\sigma}^{\mathrm{per}})(\zeta) \le 2(|D_x b(t)|_F *_x \Phi_{\tilde\sigma}^{\mathrm{per}})(\zeta)$, whence $|\phi_{t, x, i}(\zeta)| \le \frac{80}{\gamma^{5/2}\sigma^2}\int_{B_{\tilde\sigma}(x)}|F(t, w)|_F\,dw \le \frac{4000\pi(\beta + 2)^2}{\gamma^{5/2}}(|D_x b(t)|_F *_x \Phi_{\tilde\sigma}^{\mathrm{per}})(\zeta) =: \bar\phi(t, \zeta)$, **independently of $x$ and $i$**. Integrating $x$ out first ($\sum_i \mathbf 1_{B_i^*}(X_t u) = \mathbf 1_{B_{\beta\sigma}(x)}(X_t u)$, $\int\bar p(X_t u - x)\,dx = 1$), applying `refs/neon-notes.md` Lemma 6.1(2a) ($\bar\phi(t, \zeta) \le e^{2 r_k/\tilde\sigma}\bar\phi(t, p) < 8\bar\phi(t, p)$ on $B_{r_k}(p)$ as $r_k < \tilde\sigma$), and using **pairwise disjointness** of $\{I_k(u)\}_{k\in\mathcal K_*}$ in $[0, 1]$ together with area preservation of $X_t$ bounds this entire piece by $128\int_0^1\int_{\mathbb T^2}\bar\phi(t, \zeta)\,d\zeta\,dt = \frac{512000\pi(\beta + 2)^2}{\gamma^{5/2}}\,c < \frac{2\cdot 10^6(\beta + 2)^2}{\gamma^{5/2}}\,c$.
        - *Residual $|f_{t, x} - \phi_{t, x, i}| + |E_{t, x}|_F$:* Using $\bar p(X_t u - x) \le \frac{2}{3\pi\sigma^2}$ on $B_{\beta\sigma}(x)$, $\|W(t)\|_{L^\infty}, \|W'(t)\|_{L^\infty} \le 8 K_*$, $(\beta + 2)^2/3 < 2\log\Lambda_0$ ($e^{(\beta+2)^2/3} \le \Lambda_0^2$, as $\beta \ge 10$), and the concave perspective / Jensen estimate of `refs/explicit-lower-bound.tex` Section 6.5 (lines 502–508) bounds this piece by $\frac{32 K_*}{3\pi\sigma^2}\cdot\frac{581}{\gamma^{3/2}}\cdot 315\cdot 4\pi\sigma^2\Lambda_0^2\cdot\frac{3\sqrt{2}\,c}{J^{1/4}} < \frac{4\cdot 10^7 K_*\Lambda_0^2}{\gamma^{3/2} J^{1/4}}\,c$.
     4. *$Z_{\mathrm{r1}}(t)$, $d(x, X_t u) \le \beta\sigma$:* On the misaligned subset $|w_h(t, \hat u)\cdot n(t, x)| > \eta_0 r_k$ we obtain $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$. On the aligned subset $|w_h(t, \hat u)\cdot n(t, x)| \le \eta_0 r_k$, since $|w_h(t, \hat u)| < r_k$, Lemma 12.1 applied at $(e(t, x), n(t, x), r_k, \eta_0)$ to $b_{\sigma'}(t, \cdot)$ with $F(t, \zeta) = f_{t, x}(\zeta)\,e(t, x)\otimes n(t, x) + \widetilde E_{t, x}(\zeta)$ ($|\widetilde E_{t, x}|_F \le |E_{t, x}|_F + 5\gamma|F|_F$) has kernel supports within distance $3 r_k + r_k = 4 r_k$ of $\widehat X_t u$, where $\bar p(X_t u - x) \le 4\bar p(\zeta - x)$. For fixed $(t, x)$, disjointness of $\{I_k(u)\}_{k\in\mathcal K_*}$, area preservation of $X_t$, $r_{k-1} = \frac12 r_k$, and (12.1) bound the summed kernel weights by $4\sum_{k\in\mathcal K_*}\frac{2}{r_k}\cdot 2\cdot 3\eta_0 r_k = 48\eta_0 K_*$ on $f_{t, x} \le |F|_F$ and $4\sum_{k\in\mathcal K_*}\frac{2}{r_k}\cdot 2\cdot 5 r_k = 80 K_*$ on $|\widetilde E_{t, x}|_F$, contributing at most $48\eta_0 K_* c + 80 K_*(\frac{\sqrt{2}}{\sqrt{J}} + 5\gamma) c$. Combining all bounds proves (12.4).
2. With $\eta_0 = 10^{-3}\alpha$, $\gamma = 10^{-4}\alpha$, $M_0 = \frac{200}{\alpha}$, $K_* = \lceil 10^{21}\alpha^{-7/2}(\log\frac{e}{\alpha})^2\rceil$, $\Lambda_0 = \max(e^{25}, \frac{400 K_*}{\alpha}) \le 10^{24}\alpha^{-9/2}(\log\frac{e}{\alpha})^2$, and $J = \lceil 10^{256}\alpha^{-46}(\log\frac{e}{\alpha})^{16}\rceil$: we have $\log\Lambda_0 < 63\log\frac{e}{\alpha}$ and $(\beta + 2)^2 \le 5.76\log\Lambda_0 < 365\log\frac{e}{\alpha}$, so $\frac{2\cdot 10^6(\beta+2)^2}{\gamma^{5/2}} < 7.3\cdot 10^{18}\alpha^{-5/2}(\log\frac{e}{\alpha})^2 < 0.008\alpha K_*$, $\frac{4\cdot 10^7 K_*\Lambda_0^2}{\gamma^{3/2} J^{1/4}} \le 0.004\alpha K_*$, and the bracket in (12.4) (with $c \le 1$) is $< (0.04 + 0.04 + 10^{-100} + 0.008 + 0.004 + 0.048 + 0.04)\alpha K_* < 0.19\alpha K_* < \frac12\alpha K_*\ln 2$, giving (12.6). Moreover, since $\max_{\alpha\in(0,1]} \alpha^{3/2}(\log\frac{e}{\alpha})^{18} = e^{-16.5}\cdot 12^{18} < 2\cdot 10^{12}$, we have $m_{\mathrm{top}} + J(K_* + m_{\mathrm{pad}}) \le 2 J K_* \le 8\cdot 10^{277}\alpha^{-49.5}(\log\frac{e}{\alpha})^{18} < 1.6\cdot 10^{290}\alpha^{-51} < 0.72\cdot 10^{306}\alpha^{-51} - 1 \le \frac12\log_2 R - 1 \le K_1$ whenever $\alpha \ge 10^6(\log R)^{-1/51}$. $\square$

---

### 12.3 Structural Diagnosis of the Surviving Term $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ [HEURISTIC]

Theorem 12.2 shows that no exponential tower arises anywhere in Lagrangian single-shift stretching from Rank-2 vortices/saddles, sub-scale velocity errors, partition-of-unity gluing, or shear-aligned encounters: **closing Bressan's problem at polynomial rate $M(\varepsilon) \ge c\,L^{1/52}$ now reduces to showing $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) < \frac12\alpha K_*\ln 2$**. Testing $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ against our benchmark adversaries reveals the exact mechanism keeping it $O(\operatorname{cost}(b))$ (without $K_*$ growth):
1. **Why `sweeping-parallel-bands` satisfies (12.4) without violating $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}} = O(c)$:** At $\alpha = |\Omega_{R, h}| \asymp \frac{1}{B} \asymp \frac{\log\log R}{\log R}$, between two consecutive turn scales $B^{-(j+1)}$ and $B^{-j}$ ($K_{\mathrm{sub}} \approx \log_2 B$ dyadic scales), the pair's horizontal offset stays frozen at $|w_\perp| \approx \frac32 B^{-(j+1)}$, so $|w_\perp|/r_k \approx \frac32\cdot 2^{-m}$ decays geometrically across the window: at most $\log_2(2/\eta_0)$ scales are misaligned, and summing over the active sub-column gives $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}} \le 4 c = O(1)$ (which exceeds $\frac12\alpha K_{\mathrm{sub}}\ln 2 \asymp \frac{\log B}{B} \ll 1$ only because $\alpha K_{\mathrm{sub}} \ll 1$ at $\alpha \asymp \frac{\log\log R}{\log R}$). Conversely, if $\alpha \ge 10^6(\log R)^{-1/51} \gg \frac{\log\log R}{\log R}$, then $\alpha K_* \asymp \alpha^{-5/2}(\log\frac{e}{\alpha})^2 \gg 1$, so any $K_*$-free bound $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) \le C\,\operatorname{cost}(b)$ immediately contradicts (12.6).
2. **Dwell-time vs. normal-feeding constraint on $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$:** At any fixed time $t$, an unsigned spatial Riesz bound on $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ can still lose $K_*$ if disjoint sets $S_k^{\mathrm{mis}}(t)$ simultaneously pack the dyadic strips $\{\frac12 r_k < |(z - z_{\mathrm{sheet}})\cdot n| \le r_k\}$ around a shear sheet. Dynamically, however, under $D_x b_{\sigma'} \approx f\,e\otimes n$, the normal pair component $w_h\cdot n$ is nearly invariant while $|w_h\cdot e|$ grows at speed $\Delta v_{\mathrm{jump}}$, limiting the dwell time in $I_k(u)$ to $|I_k(u)| \lesssim r_k / \Delta v_{\mathrm{jump}}$ unless transverse velocity across $n$ continuously replenishes $S_k^{\mathrm{mis}}(t)$. Turning this Lagrangian dwell-time / flux identity on $I_k(u)$ into a rigorous $o(K_*)$ bound on $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ is the exact next step toward an unconditional power-of-$L$ (and ultimately $\sqrt{L/\log L}$ / $L/\log L$) lower bound.

---

### 12.4 Numerical Verification of Lemma 12.1 and Theorem 12.2 [NUMERICAL]

Verified in `scripts/verify_anisotropic_rank2_reduction.c` (`clang -O2 -Wall -Wextra -lm`, zero warnings, all assertions passing):
1. **Lemma 12.1 (`test_anisotropic_bridge_kernel`):** Midpoint quadrature on $[-1, 1]^2$ reproduced $I_{\mathrm{sh}} = 6.0049$ ($\|K_{\mathrm{sh}}\|_{L^1}/(\eta_0 r_k) = 2.5333 < 3$) and $I_{\mathrm{err}} = 8.0000$ ($\|K_{\mathrm{err}}\|_{L^1}/r_k = 4.7730 < 5$). On an ultra-thin smooth shear ($\mu = 2\cdot 10^{-4} \ll r_k = 0.02$) across $\eta_0 \in \{0.20, 0.05, 0.01, 0.002\}$, $\int |b(z + w) - b(z)|/r_{k-1}\,dz$ scaled linearly with $\eta_0$ at ratio $0.130\text{–}0.133 \le 1$ of $12\eta_0\|D_x b\|_{L^1}$.
2. **Scale-invariant Rank-2 Harnack absorption (`test_rank2_harnack_disjoint_doubling`):** On rescaled localized hyperbolic saddles of radius $\rho_0 \in \{0.16, 0.08, 0.04, 0.02\}$ and fixed cost $2.4175$ ($\|D_x b\|_{L^\infty} \propto \rho_0^{-2}$ growing $64\times$), $|\Omega_{256, h}| \in [0.006, 1.434]\,\rho_0^2 \to 0$ and the Riesz sum across $K_* = 8$ disjoint doubling intervals stayed $\in [0.0854, 1.0831] \le 64\,\operatorname{cost}(b) = 154.72$, with zero $\rho_0^{-2}$ or $K_*$ blowup.
3. **Alternating $V/H$ fine combs & `sweeping-parallel-bands` sub-window (`test_adversary1_vh_switching_and_misaligned`):** On unit-cost alternating $V/H$ combs ($J_{\mathrm{teeth}} = 200$ scale-matched teeth, $M \in \{8, 32, 128, 512\}$ switches), $|\Omega_{16, h}| = 0.00000$ and the misaligned near-rank-1 integral stayed flat at $\{0.3085, 0.4094, 0.3700, 0.3576\} = O(\operatorname{cost}(b))$ independently of $M$; on the `sweeping-parallel-bands` sub-window ($B \in \{16, 64, 256\}$, $K_* \in \{4, 6, 8\}$), the aligned sum vanished while the misaligned sum converged to $3.750, 3.938, 3.984 \le 4 = O(\operatorname{cost})$.

---

## 13. Signed Doubling-Interval Upgrade, Full-Time Rank-2 Replenishment Control, and Rotating-Sheet / Multiscale-Comb Tests on $\widetilde{\mathcal I}_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ (2026-11-26 19:58 EST)

Directly attacking the sole remaining term $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ of Theorem 12.2 via the dwell-time and normal-feeding mechanism of §12.3 item 2 uncovers two crucial structural refinements — both proved rigorously below — together with exact analytical and numerical behavior on rotating shear sheets and multiscale alternating $V/H$ combs:
1. **High-frequency sign-reversal obstruction to unsigned `(12.5)`, exact signed upgrade $\widetilde{\mathcal I}_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$, and $\Omega_{\mathrm{core}}$ extraction (**Theorem 13.1**):** Because `(12.5)` placed $|\cdot|$ *inside* $\int_{I_k(u)} dt$, a smooth zero-net-displacement wiggling shear $b_M(t, z) = (0, \frac12\sin(2\pi M t) G(z_1))$ ($\operatorname{cost}(b_M) = \frac{2}{\pi} < 1$, $M \to \infty$) keeps pairs trapped inside $(r_{k-1}, r_k)$ across $K_*$ dyadic strips of arbitrarily tiny total area $< 0.30 r_{K_*}$ while making the unsigned integral $\ge 0.047 K_*$ (exceeding $\frac12\alpha K_*\ln 2$ whenever $\alpha < 0.13$). Replacing $\int_{I_k(u)} \partial_t\log|w_h|\,dt = \ln 2$ by the **signed vector doubling identity** $1 \le \frac{|w_h(\sigma_k, \hat u) - w_h(\alpha_k, \hat u)|}{r_{k-1}} \le 3$ upgrades Theorem 12.2 verbatim to the **signed** misaligned integral $\widetilde{\mathcal I}_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) > \frac34\alpha K_*$ (annihilating $b_M$ at $O(1/M) \to 0$) and — via the pointwise cap $\le 3$ per visit — forces a core $\Omega_{\mathrm{core}} \subset \Omega_{R, h}(b)$ of measure **$|\Omega_{\mathrm{core}}| > \frac13\alpha$** on which **every** $u \in \Omega_{\mathrm{core}}$ personally undergoes $> \frac14 K_*$ genuinely misaligned-driven doublings.
2. **Full-time Rank-2 & non-misaligned rotation/replenishment control outside $\bigcup_k I_k(u)$ and corotating Hamiltonian integrability of rotating shear sheets (**Theorem 13.2**):**
   - Integrating only over $t \in \bigcup_{k\in\mathcal K_*} I_k(u)$ misses isometric $90^\circ$ Rank-2 rotations performed at constant $|w_h(t, \hat u)| = r_k$ strictly between $\sigma_k(u)$ and $\alpha_{k+1}(u)$. Because the level sets $\widetilde S_k(t) = \{X_t u : u\in\Omega_{R,h},\ r_{k-1} \le |w_h(t,\hat u)| < r_k\}$ ($k\in\mathcal K_*$) remain **pairwise disjoint at every $t \in [0, 1]$** and $\sum_{k\in\mathcal K_*} \mathbf 1_{[r_{k-1}, r_k)}(|w_h|) \le 1$, Theorem 12.2's bound $< 0.19\alpha K_*$ holds over the **entire full-time window** $T_{\mathcal K_*}(u) := \{t\in[0, 1] : r_{\min\mathcal K_*-1} \le |w_h(t, \hat u)| < r_{\max\mathcal K_*}\}$ — ruling out unpaid Rank-2 pair-angle replenishment outside $\bigcup_k I_k(u)$.
   - For a straight shear sheet $b(t, z) = g(z\cdot n(t))\,e(t)$ rotating in time at angular speed $\Omega \ne 0$ ($\det D_z b \equiv 0$, zero spatial gradient cost for turning $e(t)$), passing to corotating coordinates $(\xi, \eta) = (X_t u\cdot e(t), X_t u\cdot n(t))$ yields the **exact autonomous integrable Hamiltonian system** $H(\xi, \eta) = \frac12\Omega(\xi^2 + \eta^2) + \int_0^\eta g(s)\,ds$, confining every trajectory radially to $\big||X_t u| - |u|\big| \le \frac{2\|g\|_{L^\infty}}{|\Omega|} \to 0$ as $|\Omega| \to \infty$.

---

### 13.1 Sign-Oscillation Obstruction to Unsigned `(12.5)`, Exact Signed Vector Upgrade, and $\Omega_{\mathrm{core}}$ Extraction [PROVED]

**Theorem 13.1 (Obstruction to unsigned misaligned integral, signed upgrade $\widetilde{\mathcal I}_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$, and $\Omega_{\mathrm{core}}$ core).**
1. *(Zero-displacement wiggling-shear obstruction to unsigned integrals)* *Let $K_* \ge 2$, $r_0 \in (0, 2^{-K_* - 6}]$, $r_k := 2^k r_0$ ($1 \le k \le K_*$), $\sigma := 100 r_{K_*}$, $\sigma' := 10^{-3} r_0$, $\bar p := p_{\sigma^2 - \sigma'^2}$, and $\eta_0 \in (0, \frac12]$. For every integer $M > \frac{10}{\pi r_0}$, there exists a zero-mean smooth divergence-free vertical shear $b_M(t, z) = (0, \frac12\sin(2\pi M t)\,G(z_1))$ on $[0, 1]\times\mathbb T^2$ with $\operatorname{cost}(b_M) = \frac{2}{\pi} < 1$ and $\widehat X_1 \equiv \mathrm{Id}$ such that on $K_*$ pairwise disjoint strips $A_k := [0.55 r_k, 0.70 r_k]\times\mathbb T$ (total area $\sum_{k=1}^{K_*}|A_k| < 0.30 r_{K_*}$), setting $\hat u'_k(\hat u) := \hat u - (0.75 r_k, 0)$ for $\hat u \in A_k$ gives $w_k(t, \hat u) := \widehat X_t(\hat u'_k(\hat u)) - \widehat X_t(\hat u) \in \{w : r_{k-1} < |w| < r_k\}$ for all $t \in [0, 1]$, while*
   $$
   \sum_{k=1}^{K_*} \int_0^1 \int_{Z_{\mathrm{r1}}(t)} \int_{\{u\in A_k : d(x, X_t u)\le 10\sigma,\ |w_k(t,\hat u)\cdot n(t,x)| > \eta_0 r_k\}} \bar p(X_t u - x)\,\frac{|b_{M,\sigma'}(t, \widehat X_t(\hat u'_k)) - b_{M,\sigma'}(t, \widehat X_t u)|}{r_{k-1}}\,du\,dx\,dt
   \ >\ 0.04\,K_*,
   \tag{13.1}
   $$
   *whereas for every $k$ and $\hat u \in A_k$, the signed integral $\int_0^1 \big(b_{M,\sigma'}(t, \widehat X_t(\hat u'_k)) - b_{M,\sigma'}(t, \widehat X_t u)\big)\,dt = 0$ vanishes identically. (See also `refs/neon-notes.md` Theorem 7.8 and §14 below for a full single-shift realization via isochronous nested-ellipse flips closing both the unsigned and positive-part routes within `(12.5)` itself.)*
2. *(Exact signed upgrade of Theorem 12.2 and $\Omega_{\mathrm{core}}$ extraction)* *Under all hypotheses and notation of Theorem 12.2(1), writing $\mathcal B := \frac{8}{M_0} + \frac{16 K_*}{\Lambda_0} + \frac{64 K_*}{J} + \frac{2\cdot 10^6(\beta + 2)^2}{\gamma^{5/2}} + \frac{4\cdot 10^7 K_*\Lambda_0^2}{\gamma^{3/2} J^{1/4}} + 48\eta_0 K_* + 80 K_*(\frac{\sqrt{2}}{\sqrt{J}} + 5\gamma)$ and $\mu_{\mathrm{mis}}(t, k, u) := \int_{\{x\in Z_{\mathrm{r1}}(t) : d(x, X_t u)\le\beta\sigma,\ |w_h(t,\hat u)\cdot n(t, x)| > \eta_0 r_k\}} \bar p(X_t u - x)\,dx \in [0, 1]$, one has*
   $$
   \alpha\,K_* \ \le\ c\,\mathcal B \ +\ \widetilde{\mathcal I}_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*),
   \qquad
   \widetilde{\mathcal I}_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) \ :=\ \int_{\Omega_{R, h}(b)} \sum_{k\in\mathcal K_*} \frac{1}{r_{k-1}} \left|\int_{I_k(u)} \mu_{\mathrm{mis}}(t, k, u)\,\Big(b_{\sigma'}\big(t, \widehat X_t(\hat u + h)\big) - b_{\sigma'}\big(t, \widehat X_t u\big)\Big)\,dt\right| du.
   \tag{13.2}
   $$
   *In particular, under the parameter choices of Theorem 12.2(2) ($\alpha \ge 10^6(\log R)^{-1/51}$, $c \le 1$), we have $\widetilde{\mathcal I}_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) > \frac34\,\alpha\,K_*$, and there exists a measurable core $\Omega_{\mathrm{core}} \subset \Omega_{R, h}(b)$ with $|\Omega_{\mathrm{core}}| > \frac13\,\alpha$ such that **every** $u \in \Omega_{\mathrm{core}}$ has at least $\frac14\,K_*$ indices $k \in \mathcal K_*$ satisfying $\frac{1}{r_{k-1}}\left|\int_{I_k(u)} \mu_{\mathrm{mis}}(t, k, u)(b_{\sigma'}(t, \widehat X_t(\hat u+h)) - b_{\sigma'}(t, \widehat X_t u))\,dt\right| > \frac12$.*

*Proof.*
1. Put $\mu := 10^{-3}\sigma'$, fix an odd smooth nondecreasing $\chi \in C^\infty(\mathbb R; [-1/2, 1/2])$ with $\chi(s) = -\frac12$ for $s \le -1$ and $\chi(s) = +\frac12$ for $s \ge 1$, and define the $1$-periodic profile $G \in C^\infty(\mathbb T; [-1/2, 1/2])$ by $G(z_1) := \chi(z_1/\mu)$ on $[-1/4, 1/4]$ and $G(z_1) := -\chi((z_1 - 1/2)/\mu)$ on $[1/4, 3/4]$ ($\int_{\mathbb T} G = 0$, $\int_{\mathbb T}|G'| = 2$). Then $b_M(t, z) := (0, \frac12\sin(2\pi M t) G(z_1))$ has $\operatorname{cost}(b_M) = \frac{2}{\pi} < 1$ and $\widehat X_t(\hat u) = (\hat u_1, \hat u_2 + \frac{1 - \cos(2\pi M t)}{4\pi M} G(\hat u_1))$ ($\widehat X_1 = \mathrm{Id}$). For $\hat u \in A_k$, $w_{k, 1}(t, \hat u) \equiv -0.75 r_k$ and $|w_{k, 2}(t, \hat u)| \le \frac{1}{2\pi M} < 0.05 r_0 \le 0.025 r_k$, so $0.75 r_k \le |w_k(t, \hat u)| < 0.76 r_k$, hence $r_{k-1} < |w_k(t, \hat u)| < r_k$ and $|w_k(t, \hat u)\cdot e_1| = 0.75 r_k > \eta_0 r_k$. Since $\hat u_1 \in [0.55 r_k, 0.70 r_k] \subset [1100\sigma', \frac18]$ and $\hat u'_{k, 1} \in [-0.20 r_k, -0.05 r_k] \subset [-\frac18, -100\sigma']$, Gaussian tail bounds give $(G *_x p_{\sigma'^2})(\hat u_1) - (G *_x p_{\sigma'^2})(\hat u'_{k,1}) > 0.99$, while for every $t$ with $\sin(2\pi M t) \ne 0$ and every $x$ with $|x_1| \le 2\sigma < \frac18$, $\bar F_M(t, x) = \frac12\sin(2\pi M t)(G' *_x p_{\sigma^2})(x)\,e_2\otimes e_1 \ne 0$ (since $G' \ge 0$ on $[-1/4, 1/4]$ and $2\sigma + \mu < \frac14$ makes the negative transition at $z_1 = \frac12$ contribute $< e^{-(1/4)^2/(4\sigma^2)}$ vs. $\ge (4\pi\sigma^2)^{-1}e^{-1}$ from $z_1 = 0$), so $x \in Z_{\mathrm{r1}}(t)$ with $n(t, x) = \pm e_1$, and $\int_{|x_1|\le 2\sigma}\bar p(X_t u - x)\,dx > \frac12$ for $u \in A_k$ ($|u_1| \le 0.007\sigma$). Integrating over $t \in [0, 1]$ and $u \in A_k$ gives $> \sum_{k=1}^{K_*}(0.15 r_k)\cdot\frac12\cdot\frac{\frac12(2/\pi)\cdot 0.99}{\frac12 r_k} > 0.04 K_*$, while $\int_0^1 \sin(2\pi M t)\,dt = 0$ makes the signed integral $0$.
2. For every $u \in \Omega_{R, h}(b) \subset \Omega_{R_1, h}(b)$ and $k \in \mathcal K_*$, $|w_h(\alpha_k(u), \hat u)| = r_{k-1}$ and $|w_h(\sigma_k(u), \hat u)| = r_k = 2 r_{k-1}$, so $1 = \frac{r_k - r_{k-1}}{r_{k-1}} \le \frac{|w_h(\sigma_k(u), \hat u) - w_h(\alpha_k(u), \hat u)|}{r_{k-1}} \le \frac{r_k + r_{k-1}}{r_{k-1}} = 3$. Writing $b(t, \widehat X_t(\hat u+h)) - b(t, \widehat X_t u) = V_{u, k}^{\mathrm{good}}(t) + V_{u, k}^{\mathrm{mis}}(t)$ on $I_k(u)$ with $V_{u, k}^{\mathrm{mis}}(t) := \mu_{\mathrm{mis}}(t, k, u)(b_{\sigma'}(t, \widehat X_t(\hat u+h)) - b_{\sigma'}(t, \widehat X_t u))$, the triangle inequality gives $1 \le g_{u, k} + m_{u, k}$ where $g_{u, k} := \frac{1}{r_{k-1}}\int_{I_k(u)}|V_{u, k}^{\mathrm{good}}(t)|\,dt$ and $m_{u, k} := \frac{1}{r_{k-1}}\left|\int_{I_k(u)} V_{u, k}^{\mathrm{mis}}(t)\,dt\right|$. By the proof of Theorem 12.2(1), $\int_{\Omega_{R, h}(b)}\sum_{k\in\mathcal K_*} g_{u, k}\,du \le c\,\mathcal B$, proving (13.2). Under Theorem 12.2(2)'s parameters ($c \le 1$, $\alpha \ge 10^6(\log R)^{-1/51}$), $c\,\mathcal B < 0.19\,\alpha K_* < \frac14\,\alpha K_*$, so $\widetilde{\mathcal I}_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*) > \frac34\,\alpha K_*$. Putting $N_{\mathrm{mis}}(u) := \#\{k\in\mathcal K_* : g_{u, k} < \frac12\} \le K_*$ (note $g_{u, k} < \frac12 \implies m_{u, k} > \frac12$), Markov's inequality gives $\int_{\Omega_{R, h}(b)}(K_* - N_{\mathrm{mis}}(u))\,du \le 2 c\,\mathcal B < \frac12\alpha K_*$, so $\int_{\Omega_{R, h}(b)} N_{\mathrm{mis}}(u)\,du > \frac12\alpha K_*$. For $\Omega_{\mathrm{core}} := \{u\in\Omega_{R, h}(b) : N_{\mathrm{mis}}(u) > \frac14 K_*\}$, $\frac12\alpha K_* < |\Omega_{\mathrm{core}}|K_* + (\alpha - |\Omega_{\mathrm{core}}|)\frac14 K_*$, yielding $|\Omega_{\mathrm{core}}| > \frac13\alpha$. $\square$

---

### 13.2 Full-Time Non-Misaligned Pair-Rotation Control Outside $\bigcup_k I_k(u)$ and Corotating Hamiltonian Integrability of Rotating Shear Sheets [PROVED]

**Theorem 13.2 (Full-time pair-rotation control and corotating Hamiltonian integrability of rotating shear sheets).**
1. *(Full-time Rank-2 and non-misaligned rotation/stretch bound across $T_{\mathcal K_*}(u)$)* *Under all hypotheses and notation of Theorem 12.2(1) and Theorem 13.1(2), define the full-time scale-window set $T_{\mathcal K_*}(u) := \{t\in[0, 1] : r_{\min\mathcal K_* - 1} \le |w_h(t, \hat u)| < r_{\max\mathcal K_*}\}$ and let $k(t, u) \in \mathcal K_*$ be the unique index with $r_{k-1} \le |w_h(t, \hat u)| < r_k$ for $t \in T_{\mathcal K_*}(u)$. Then the pair unit direction $\hat e_w(t, u) := w_h(t, \hat u)/|w_h(t, \hat u)|$ satisfies $\max(|\dot{\hat e}_w(t, u)|, |\partial_t\log|w_h(t, \hat u)||) \le \frac{|\dot w_h(t, \hat u)|}{|w_h(t, \hat u)|}$, and the non-misaligned velocity difference $V_{u, k}^{\mathrm{good}}(t) = \big(b(t, \widehat X_t(\hat u+h)) - b(t, \widehat X_t u)\big) - \mu_{\mathrm{mis}}(t, k, u)\big(b_{\sigma'}(t, \widehat X_t(\hat u+h)) - b_{\sigma'}(t, \widehat X_t u)\big)$ satisfies*
   $$
   \int_{\Omega_{R, h}(b)} \int_{T_{\mathcal K_*}(u)} \frac{\big|V_{u, k(t, u)}^{\mathrm{good}}(t)\big|}{|w_h(t, \hat u)|}\,dt\,du \ \le\ c\,\mathcal B.
   \tag{13.3}
   $$
   *In particular, for $\alpha \ge 10^6(\log R)^{-1/51}$ and $c \le 1$, all Rank-2 rotations (including isometric $90^\circ$ turns at constant $|w_h(t, \hat u)| = r_k$ outside $\bigcup_{k\in\mathcal K_*} I_k(u)$), curved-sheet rotation parts, sub-$\sigma'$ velocity errors, and shear-aligned steps contribute $< 0.19\,\alpha K_*$ in total over all of $T_{\mathcal K_*}(u)$.*
2. *(Corotating autonomous Hamiltonian structure and radial confinement of time-rotating straight shear sheets)* *Let $g \in C^\infty(\mathbb R)$ be bounded ($M_g := \|g\|_{L^\infty(\mathbb R)}$), let $\Omega \in \mathbb R\setminus\{0\}$, let $e(t) := (\cos\Omega t, \sin\Omega t)$ and $n(t) := (-\sin\Omega t, \cos\Omega t)$, and let $X_t : \mathbb R^2 \to \mathbb R^2$ be the flow of the pure rank-1 time-rotating shear $b(t, z) := g(z\cdot n(t))\,e(t)$ ($\operatorname{div}_z b \equiv 0$, $\det D_z b \equiv 0$). Then the corotating coordinates $(\xi(t), \eta(t)) := (X_t(u)\cdot e(t),\, X_t(u)\cdot n(t))$ solve the autonomous Hamiltonian system*
   $$
   \dot\xi \ =\ g(\eta) + \Omega\,\eta \ =\ \partial_\eta H(\xi, \eta), \qquad \dot\eta \ =\ -\Omega\,\xi \ =\ -\partial_\xi H(\xi, \eta), \qquad H(\xi, \eta) \ :=\ \frac12\,\Omega(\xi^2 + \eta^2) + \int_0^\eta g(s)\,ds,
   \tag{13.4}
   $$
   *and every trajectory satisfies the uniform radial confinement bound*
   $$
   \Big||X_t(u)| - |u|\Big| \ \le\ \frac{2 M_g}{|\Omega|} \qquad \forall\, t \in \mathbb R,\ \forall\, u \in \mathbb R^2.
   \tag{13.5}
   $$

*Proof.*
1. Differentiating $w = |w|\hat e_w$ gives $|\dot w|^2 = (\partial_t|w|)^2 + |w|^2|\dot{\hat e}_w|^2$, whence $\max(|\dot{\hat e}_w|, |\partial_t\log|w||) \le |\dot w|/|w| \le |\dot w|/r_{k(t,u)-1}$ on $T_{\mathcal K_*}(u)$. At every fixed $t \in [0, 1]$, the sets $\widetilde S_k(t) := \{X_t u : u\in\Omega_{R, h}(b),\ r_{k-1} \le |w_h(t, \hat u)| < r_k\}$ ($k\in\mathcal K_*$) are pairwise disjoint subsets of $X_t(\Omega_{R, h}(b))$ with $\sum_{k\in\mathcal K_*}|\widetilde S_k(t)| \le \alpha$ (and identically for $\widetilde S'_k(t)$), while on the bounded Rank-2 piece $\bar\phi(t, \zeta)$ we have $\sum_{k\in\mathcal K_*}\mathbf 1_{\{r_{k-1}\le |w_h(t,\hat u)| < r_k\}} = \mathbf 1_{T_{\mathcal K_*}(u)}(t) \le 1$. Repeating every step of the proof of Theorem 12.2(1) with $\mathbf 1_{I_k(u)}(t)$ replaced by $\mathbf 1_{\{r_{k-1}\le |w_h(t,\hat u)| < r_k\}}(t)$ therefore yields (13.3) with the identical bound $c\,\mathcal B$ ($< 0.19\,\alpha K_*$ under Theorem 12.2(2)).
2. Since $\dot X_t(u) = g(\eta(t))\,e(t)$, $\dot e(t) = \Omega\,n(t)$, and $\dot n(t) = -\Omega\,e(t)$ with $e(t)\cdot n(t) = 0$, differentiating $\xi = X_t(u)\cdot e(t)$ and $\eta = X_t(u)\cdot n(t)$ gives (13.4), so $\frac{d}{dt} H(\xi(t), \eta(t)) = 0$. Since $\xi(t)^2 + \eta(t)^2 = |X_t(u)|^2$ and $|\eta(t) - \eta(0)| \le |X_t(u)| + |u|$, conservation $H(\xi(t), \eta(t)) = H(\xi(0), \eta(0))$ yields $\big||X_t(u)|^2 - |u|^2\big| = \frac{2}{|\Omega|}\left|\int_{\eta(0)}^{\eta(t)} g(s)\,ds\right| \le \frac{2 M_g}{|\Omega|}(|X_t(u)| + |u|)$; dividing by $|X_t(u)| + |u|$ when nonzero (trivial if $|X_t(u)| = |u| = 0$) gives (13.5). $\square$

---

### 13.3 Numerical Verification of Theorems 13.1–13.2 and Benchmark Tests [NUMERICAL]

Verified in `scripts/verify_signed_misaligned_and_lighthouse.c` (`clang -O2 -Wall -Wextra -lm`, zero warnings, all assertions passing):
1. **Theorem 13.1(1)–(2) (`test_unsigned_obstruction_vs_signed_collapse`):** On the wiggling zero-net-displacement shear ($K_* = 6$, $r_0 = 10^{-4}$, strip area $5.04\cdot 10^{-3} \ll 1$) across $M \in \{4000, 8000, 16000, 32000\}$, the unsigned integral stayed flat at $2.4446 = 0.407\,K_*$, while the signed doubling integral decayed strictly as $O(1/M)$: $1.918\cdot 10^{-4} \to 9.588\cdot 10^{-5} \to 4.794\cdot 10^{-5} \to 2.397\cdot 10^{-5}$.
2. **Theorem 13.2(1) (`test_isometric_turn_outside_doubling_intervals`):** On a shear $\to$ isometric $90^\circ$ turn $\to$ shear trajectory ($I_1 = [0, \frac13]$, $I_2 = [\frac23, 0.918]$), integrating Rank-2 gradient over $I_1 \cup I_2$ gave $0.00000$ (missing $100\%$ of the turn), whereas the full-time $T_{\mathcal K_*}(u)$ integral captured the exact turn norm $\frac{\pi}{\sqrt{2}} = 2.22144$.
3. **Time-rotating lighthouse shear sheets & staggered multiscale $V/H$ cascades (`test_rotating_lighthouse_shear_sheets`, `test_staggered_multiscale_vh_cascade`):** Across $\Omega \in \{2\pi, 8\pi, 32\pi, 128\pi\}$ ($\mu = 10^{-3}$), $|\Omega_{8, h}| \in [0.0000, 0.0008]$ remained localized near the pivot uniformly in $\Omega$; on unit-cost $10$-phase scale-matched staggered $V/H$ combs targeting $\alpha_{\mathrm{tg}} \in \{0.20, 0.10, 0.05, 0.02\}$, $|\Omega_{32, h}| = 0.0000$ and the per-step misaligned sum stayed $\in [0.459, 1.855] < 2.0 = O(\operatorname{cost}(b))$.

---

## 14. Verification of Neon's Theorem 7.8, Stopping-Time-Free Global Radial-Signed Reduction, and $2^{K_*}$-Free Local Monotone-Shear Projection (2026-11-26 20:08 EST)

We independently checked `refs/neon-notes.md` Theorem 7.8 (§7.10, 19:55 EST) and §7.12 item 3:
1. **Verification of Neon's Theorem 7.8:** Every step of Theorem 7.8 holds. Near $\lambda = 0$, $g(\lambda) = g(0) + \pi(\frac{X^2}{4 a_{\min}} + a_{\min} Y^2)$ is $C^\infty$ quadratic; on $\Omega_{3/4}\setminus\{0\}$, $g'(\lambda) = \frac12 A'(\lambda)$ gives exact period $T(\lambda) \equiv 2$ and central symmetry gives exact half-turn $(X(1), Y(1)) = (-X(0), -Y(0))$ with $|X(\tau)| \le a(\lambda) < 1.31 X(0)$ (zero overshoot past $r_k$); tiling $N = 1/s$ stacked squares of side $s$ along $\{x_1 = 0\}$ scales $\int_{\mathbb T^2}|D_x^2\psi_1|_F = s\,C_1(R) \to 0$ and confines $\Omega_{R, h}(b) \subset [-\frac{s}{2}, \frac{s}{2}]\times\mathbb T$ ($\alpha \le s \le \alpha_{\max} \to 0$) while placing $[\frac13, \frac23] \subset I_k(u)$ on core strips $S_k \subset \Omega_{R, h}(b)$ ($|S_k| \ge \frac{1}{250} r_{k-1}$). Thus **both** the unsigned integral $\mathcal I_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ of (12.5) **and** its positive-part radial version $\mathcal I_{\mathrm{r1}}^{\mathrm{mis, +}}(\mathcal K_*)$ satisfy $\ge c_0 K_* \gg \frac12\alpha K_*\ln 2$, ruling out every universal bound on the unsigned or positive-part integrals valid across all unit-cost flows (note that because $C_1(R) \gtrsim \sqrt{R}$ forces $\alpha \le s \lesssim R^{-1/2}$, Theorem 7.8 lies in the small-$\alpha$ regime rather than $\alpha \ge 10^6(\log R)^{-1/51}$, as also noted in `referee.md` Entry 14 item 57; switching to the full signed integral eliminates the obstruction across all $\alpha$).
2. **Survival of both signed formulations — and two further structural simplifications (**Lemma 14.1** and **Theorem 14.2**):**
   - On Neon's Theorem 7.8 flow, **both** our vector-signed integral $\widetilde{\mathcal I}_{\mathrm{r1}}^{\mathrm{mis}}(\mathcal K_*)$ of Theorem 13.1(2) **and** the exact radial-signed integral cancel Stage 2 ($[\frac13, \frac23]$) identically to $0$. Even better, replacing $I_k(u)$ and $\mathbf 1_{\Omega_{R, h}(b)}(u)$ by the **global smooth truncated log-distance** $\varphi_{\mathcal K_*}(s) := \log\frac{\min(\max(s, r_{\mathrm{lo}}), r_{\mathrm{hi}})}{r_{\mathrm{lo}}}$ integrated over **all** $u \in \mathbb T^2$ (**Theorem 14.2(1)**) eliminates **both** the future-dependent indicator $\mathbf 1_{\Omega_{R, h}(b)}$ **and** all trajectory stopping times $I_k(u)$ from the right-hand side (since every non-misaligned bound in Theorem 12.2 used only $\sum_{k\in\mathcal K_*}\mathbf 1_{\widetilde S_k(t)} \le 1$ on $\mathbb T^2$!).
   - In `refs/neon-notes.md` §7.12 item 3, Neon noted that stripping the alignment residual $\widetilde E_{t, x} = F(t, \cdot) - f_{t, x}\,e\otimes n$ inside a signed integral by projecting $b_{\sigma'}$ onto a 1D shear at the coarse scale $\tilde\sigma$ loses $\frac{\tilde\sigma}{\delta} \sim 2^{K_*}$. **Lemma 14.1** resolves this $2^{K_*}$ obstacle completely for pair differences: averaging over shifts $\omega \in [0, 4 r_k)^2$ of a $(n(t, x), e(t, x))$-aligned grid of side $4 r_k$ projects $b_{\sigma'}(t, \hat z'_0) - b_{\sigma'}(t, \hat z_0)$ **inside the signed dot product** onto an exact 1D monotone shear difference $\Delta_{\mathrm{sh}}^{(e, r_k)}[b_{\sigma'}](\hat z_0, \hat z'_0) \parallel e(t, x)$ ($G'_Q \ge 0$, using Clairaut cancellation $\partial_e(b_{\sigma'}\cdot e) = e\cdot\widetilde E_{t,x} e$ and $\nabla(b_{\sigma'}\cdot n) = \widetilde E_{t,x}^T n$) with $L^1$ error $\le 400 K_*(\frac{\sqrt{2}}{\sqrt{J}} + 5\gamma) c$ — **completely free of $2^{K_*}$** (**Theorem 14.2(2)**).

---

### 14.1 $2^{K_*}$-Free Shifted-Grid Monotone Shear Projection at Scale $4 r$ [PROVED]

**Lemma 14.1 (Local $4 r$-grid monotone shear projection without absolute values).** *Let $e \in \mathbb S^1$, $n := e^\perp$, and $r > 0$, and let $v \in C^1(\mathbb R^2; \mathbb R^2)$ satisfy $D v(\zeta) = f(\zeta)\,e\otimes n + \widetilde E(\zeta)$ on $\mathbb R^2$ with $f \ge 0$ measurable. For each grid shift $\omega = \omega_1 n + \omega_2 e \in \Omega_r := [0, 4 r)n + [0, 4 r)e$ ($|\Omega_r| = 16 r^2$) and $m = (m_1, m_2) \in \mathbb Z^2$, let $Q_{m, \omega} := \{z\in\mathbb R^2 : z\cdot n - \omega_1 \in [4 r m_1, 4 r(m_1 + 1)),\ z\cdot e - \omega_2 \in [4 r m_2, 4 r(m_2 + 1))\}$, and on $Q = Q_{m, \omega}$ ($a_i := \omega_i + 4 r m_i$) define the nondecreasing 1D profile*
$$
G_Q(s) \ :=\ \int_{a_1}^s \left(\frac{1}{4 r}\int_{a_2}^{a_2 + 4 r} f(\tau n + \xi e)\,d\xi\right) d\tau \qquad \big(s \in [a_1, a_1 + 4 r),\ G'_Q \ge 0\big).
$$
*For every $\hat z_0, \hat z'_0 \in \mathbb R^2$ with $|\hat z'_0 - \hat z_0| < r$, let $\Omega_{\mathrm{same}}(\hat z_0, \hat z'_0) := \{\omega\in\Omega_r : \exists\, m\in\mathbb Z^2,\ \{\hat z_0, \hat z'_0\}\subset Q_{m, \omega}\}$ (writing $Q_\omega(\hat z_0)$ for that common cell), and define*
$$
\Delta_{\mathrm{sh}}^{(e, r)}[v](\hat z_0, \hat z'_0) \ :=\ \left(\frac{1}{|\Omega_{\mathrm{same}}(\hat z_0, \hat z'_0)|}\int_{\Omega_{\mathrm{same}}(\hat z_0, \hat z'_0)} \Big(G_{Q_\omega(\hat z_0)}(\hat z'_0\cdot n) - G_{Q_\omega(\hat z_0)}(\hat z_0\cdot n)\Big)\,d\omega\right) e.
\tag{14.1}
$$
*Then:*
1. $|\Omega_{\mathrm{same}}(\hat z_0, \hat z'_0)| = (4 r - |(\hat z'_0 - \hat z_0)\cdot n|)(4 r - |(\hat z'_0 - \hat z_0)\cdot e|) \in (9 r^2, 16 r^2]$, $\Delta_{\mathrm{sh}}^{(e, r)}[v](\hat z_0, \hat z'_0)\cdot n = 0$, and $\big(\Delta_{\mathrm{sh}}^{(e, r)}[v](\hat z_0, \hat z'_0)\cdot e\big)\big((\hat z'_0 - \hat z_0)\cdot n\big) \ge 0$;
2. *on every cell $Q = Q_{m, \omega}$, there exists a constant vector $c_Q \in \mathbb R^2$ such that $v_Q^{\mathrm{sh}}(z) := c_Q + G_Q(z\cdot n)\,e$ satisfies*
   $$
   \int_Q \big|v(z) - v_Q^{\mathrm{sh}}(z)\big|\,dz \ <\ 14\,r \int_Q |\widetilde E(\zeta)|_F\,d\zeta,
   \tag{14.2}
   $$
   *and pointwise for all $|\hat z'_0 - \hat z_0| < r$,*
   $$
   \Big|\big(v(\hat z'_0) - v(\hat z_0)\big) - \Delta_{\mathrm{sh}}^{(e, r)}[v](\hat z_0, \hat z'_0)\Big|
   \ \le\ \frac{1}{9 r^2}\int_{\Omega_{\mathrm{same}}(\hat z_0, \hat z'_0)} \Big(\big|v(\hat z_0) - v_{Q_\omega(\hat z_0)}^{\mathrm{sh}}(\hat z_0)\big| + \big|v(\hat z'_0) - v_{Q_\omega(\hat z_0)}^{\mathrm{sh}}(\hat z'_0)\big|\Big)\,d\omega.
   \tag{14.3}
   $$

*Proof.* Claim 1 is immediate from $|\hat z'_0 - \hat z_0| < r$ and $G'_Q \ge 0$. For Claim 2, fix $Q = Q_{m, \omega}$ ($s \in [a_1, a_1 + 4 r)$, $\xi \in [a_2, a_2 + 4 r)$), put $\widetilde G_Q(s) := \frac{1}{4 r}\int_{a_2}^{a_2 + 4 r}(v(s n + \xi e)\cdot e)\,d\xi$ and $h(z) := v(z)\cdot n$, and set $c_Q := \widetilde G_Q(a_1)\,e + (\fint_Q h)\,n$. Since $D v = f\,e\otimes n + \widetilde E$ and $e\cdot n = 0$, we have:
- $\widetilde G'_Q(s) - G'_Q(s) = \frac{1}{4 r}\int_{a_2}^{a_2 + 4 r} e\cdot\widetilde E(s n + \xi e) n\,d\xi$, so $|\widetilde G_Q(s) - \widetilde G_Q(a_1) - G_Q(s)| \le \frac{1}{4 r}\int_Q |\widetilde E|_F$ on $[a_1, a_1 + 4 r)$, integrating over $Q$ ($|Q| = 16 r^2$) to $\le 4 r\int_Q |\widetilde E|_F$;
- $\partial_\xi(v(s n + \xi e)\cdot e) = e\cdot(D v\,e) = e\cdot\widetilde E(s n + \xi e) e$, so $|v(s n + \xi e)\cdot e - \widetilde G_Q(s)| \le \int_{a_2}^{a_2 + 4 r}|\widetilde E(s n + \xi' e)|_F\,d\xi'$, integrating over $Q$ to $\le 4 r\int_Q |\widetilde E|_F$;
- $\nabla h(z) = (D v(z))^T n = \widetilde E(z)^T n$, so $|\nabla h| \le |\widetilde E|_F$ and $\int_Q |h(z) - \fint_Q h|\,dz \le 4 r\int_Q(|\partial_s h| + |\partial_\xi h|) \le 4\sqrt{2}\,r\int_Q |\widetilde E|_F$.
Summing via $8 + 4\sqrt{2} < 14$ proves (14.2). Finally, for $\omega \in \Omega_{\mathrm{same}}(\hat z_0, \hat z'_0)$ ($Q := Q_\omega(\hat z_0)$), $c_Q$ cancels in $v_Q^{\mathrm{sh}}(\hat z'_0) - v_Q^{\mathrm{sh}}(\hat z_0) = (G_Q(\hat z'_0\cdot n) - G_Q(\hat z_0\cdot n))\,e$; averaging over $\omega \in \Omega_{\mathrm{same}}(\hat z_0, \hat z'_0)$ and using $|\Omega_{\mathrm{same}}| > 9 r^2$ gives (14.3). $\square$

---

### 14.2 Stopping-Time-Free Global Radial-Signed Reduction of $\omega_*(R)$ with Pure Monotone-Shear Integrand [PROVED]

**Theorem 14.2 (Global stopping-time-free signed reduction and $2^{K_*}$-free monotone-shear isolation).** *Under all hypotheses and notation of Theorem 12.2(1) and Theorem 13.1(2), set $r_{\mathrm{lo}} := r_{\min\mathcal K_* - 1}$, $r_{\mathrm{hi}} := r_{\max\mathcal K_*} = 2^{K_*} r_{\mathrm{lo}}$, and $\varphi_{\mathcal K_*}(s) := \log\frac{\min(\max(s, r_{\mathrm{lo}}), r_{\mathrm{hi}})}{r_{\mathrm{lo}}} \in [0, K_*\ln 2]$.*
1. *(Stopping-time-free global radial-signed reduction)* *Integrating over **all** $u \in \mathbb T^2$ (with no restriction to $\Omega_{R, h}(b)$ and no stopping times $I_k(u)$), one has*
   $$
   \alpha\,K_*\,\ln 2
   \ \le\ \int_{\mathbb T^2} \varphi_{\mathcal K_*}\big(|w_h(1, \hat u)|\big)\,du
   \ \le\ c\,\mathcal B \ +\ \mathcal I_{\mathrm{r1, glob}}^{\mathrm{mis, sgn}}(\mathcal K_*),
   \tag{14.4}
   $$
   *where $\mathcal B$ is the bracket of Theorem 12.2(1) and*
   $$
   \mathcal I_{\mathrm{r1, glob}}^{\mathrm{mis, sgn}}(\mathcal K_*)
   \ :=\ \int_0^1 \int_{Z_{\mathrm{r1}}(t)} \sum_{k\in\mathcal K_*} \int_{\{u\in\mathbb T^2 : r_{k-1}\le |w_h(t,\hat u)| < r_k,\ d(x, X_t u)\le\beta\sigma,\ |w_h(t,\hat u)\cdot n(t,x)| > \eta_0 r_k\}} \bar p(X_t u - x)\,\frac{w_h(t, \hat u)\cdot\big(b_{\sigma'}(t, \widehat X_t(\hat u + h)) - b_{\sigma'}(t, \widehat X_t u)\big)}{|w_h(t, \hat u)|^2}\,du\,dx\,dt.
   \tag{14.5}
   $$
2. *($2^{K_*}$-free replacement of $\Delta b_{\sigma'}$ by $\Delta_{\mathrm{sh}}^{(e(t, x), r_k)}[b_{\sigma'}(t)]$ inside the signed dot product)* *For each $(t, x) \in [0, 1]\times Z_{\mathrm{r1}}(t)$, pick a lift $\hat x \in \mathbb R^2$, and for each $u \in \mathbb T^2$ with $d(x, X_t u) \le \beta\sigma$ let $\hat z_0(u) \in B_{\beta\sigma}(\hat x)$ be the unique lift of $X_t u$ in $B_{\beta\sigma}(\hat x)$ and $\hat z'_0(u) := \hat z_0(u) + w_h(t, \hat u)$. Then*
   $$
   \Big|\mathcal I_{\mathrm{r1, glob}}^{\mathrm{mis, sgn}}(\mathcal K_*) - \mathcal I_{\mathrm{r1, sh}}^{\mathrm{mis, sgn}}(\mathcal K_*)\Big|
   \ \le\ 400\,K_*\left(\frac{\sqrt{2}}{\sqrt{J}} + 5\gamma\right) c,
   \tag{14.6}
   $$
   *where $\mathcal I_{\mathrm{r1, sh}}^{\mathrm{mis, sgn}}(\mathcal K_*)$ replaces $b_{\sigma'}(t, \widehat X_t(\hat u + h)) - b_{\sigma'}(t, \widehat X_t u)$ in (14.5) by the **pure 1D monotone-shear vector** $\Delta_{\mathrm{sh}}^{(e(t, x), r_k)}[b_{\sigma'}(t, \cdot)](\hat z_0(u), \hat z'_0(u))$ of Lemma 14.1. In particular, taking $\gamma = 2\cdot 10^{-5}\alpha$, $K_* = \lceil 10^{23}\alpha^{-7/2}(\log\frac{e}{\alpha})^2\rceil$, $\Lambda_0 = \max(e^{25}, \frac{400 K_*}{\alpha})$, and $J = \lceil 10^{276}\alpha^{-46}(\log\frac{e}{\alpha})^{16}\rceil$ (with $\eta_0 = 10^{-3}\alpha$, $M_0 = \frac{200}{\alpha}$), every unit-cost flow with $\alpha \ge 10^7(\log R)^{-1/51}$ satisfies $\mathcal I_{\mathrm{r1, sh}}^{\mathrm{mis, sgn}}(\mathcal K_*) > \frac12\alpha K_*\ln 2$.*

*Proof.*
1. Since $|w_h(0, \hat u)| = |h| \le r_{\mathrm{lo}}$, $\varphi_{\mathcal K_*}(|w_h(0, \hat u)|) \equiv 0$ on $\mathbb T^2$, while at $t = 1$, $\varphi_{\mathcal K_*} \ge 0$ everywhere on $\mathbb T^2$ and $\varphi_{\mathcal K_*}(|w_h(1, \hat u)|) = K_*\ln 2$ on $\Omega_{R, h}(b)$ (where $|w_h(1, \hat u)| > R|h| \ge r_{\mathrm{hi}}$). Since $\varphi_{\mathcal K_*}$ is Lipschitz on $[r_{\mathrm{lo}}/2, \infty)$ with $\varphi'_{\mathcal K_*}(s) = s^{-1}\mathbf 1_{(r_{\mathrm{lo}}, r_{\mathrm{hi}})}(s)$ a.e., integrating $\partial_t\varphi_{\mathcal K_*}(|w_h(t, \hat u)|)$ over $[0, 1]\times\mathbb T^2$ gives $\alpha K_*\ln 2 \le \int_{\mathbb T^2}\varphi_{\mathcal K_*}(|w_h(1, \hat u)|)\,du = \int_0^1\int_{\mathbb T^2} \mathbf 1_{\{r_{\mathrm{lo}} < |w_h(t, \hat u)| < r_{\mathrm{hi}}\}}\frac{w_h(t, \hat u)\cdot(b(t, \widehat X_t(\hat u+h)) - b(t, \widehat X_t u))}{|w_h(t, \hat u)|^2}\,du\,dt$. At every fixed $t \in [0, 1]$, the global dyadic shells $\widetilde S_k^{\mathrm{glob}}(t) := \{X_t u : u\in\mathbb T^2,\ r_{k-1} \le |w_h(t, \hat u)| < r_k\}$ ($k\in\mathcal K_*$) are pairwise disjoint subsets of $\mathbb T^2$ ($\sum_{k\in\mathcal K_*}\mathbf 1_{\widetilde S_k^{\mathrm{glob}}(t)} \le 1$, hence $\|\widetilde W_{\mathrm{glob}}(t)\|_{L^\infty} \le 8 K_*$), and $\sum_{k\in\mathcal K_*}\mathbf 1_{\{r_{k-1}\le |w_h(t,\hat u)| < r_k\}} \le 1$. Because no step in the proof of Theorem 12.2(1) used $|\bigcup_k S_k(t)| \le \alpha$ (every step used only $\sum_{k\in\mathcal K_*}\mathbf 1_{S_k(t)} \le 1$ and area preservation of $X_t$ on $\mathbb T^2$), all 7 non-misaligned pieces are bounded in absolute value by $c\,\mathcal B$, leaving (14.4)–(14.5).
2. Fix $(t, x) \in [0, 1]\times Z_{\mathrm{r1}}(t)$ with lift $\hat x \in \mathbb R^2$, so $F(t, \zeta) = f_{t, x}(\zeta)\,e(t, x)\otimes n(t, x) + \widetilde E_{t, x}(\zeta)$ ($f_{t, x} \ge 0$, $|\widetilde E_{t, x}|_F \le |E_{t, x}|_F + 5\gamma|F|_F$). Since $(\beta + 2)\sigma \le 10^{-3} < \frac14$, $B_{(\beta + 2)\sigma}(\hat x)$ projects injectively and isometrically onto $\{z\in\mathbb T^2 : d(x, z) \le (\beta + 2)\sigma\}$, and both $u \mapsto \hat z_0(u) \in B_{\beta\sigma}(\hat x)$ and $u \mapsto \hat z'_0(u) \in B_{\beta\sigma + r_k}(\hat x) \subset B_{(\beta + 1)\sigma}(\hat x)$ push Lebesgue measure on $\{u\in\mathbb T^2 : d(x, X_t u) \le \beta\sigma,\ r_{k-1} \le |w_h(t, \hat u)| < r_k\}$ forward to subsets of $B_{(\beta + 1)\sigma}(\hat x)$ of density $\le 1$. For any $\omega \in \Omega_{r_k}$ and any cell $Q_{m, \omega}$ meeting $B_{(\beta + 1)\sigma}(\hat x)$, every $z, \zeta \in Q_{m, \omega}$ satisfies $|\zeta - z| < 4\sqrt{2}\,r_k < 6 c_0\sigma \le \frac{\sigma}{5\beta}$ and $|\zeta - \hat x| < (\beta + 2)\sigma$, so $\frac{G_{s_0}(z - \hat x)}{G_{s_0}(\zeta - \hat x)} \le \exp(\frac{\frac25\sigma^2 + \frac{1}{2500}\sigma^2}{3\sigma^2}) < 2$ and $\bar p(z - \hat x) \le 4\,\bar p(\zeta - \hat x)$. Applying Lemma 14.1 (14.2)–(14.3) at $r = r_k$ ($|w_h| \ge r_{k-1} = \frac12 r_k$), summing over the disjoint cells $Q_{m, \omega}$ meeting $B_{(\beta + 1)\sigma}(\hat x)$ for both $\hat z_0(u)$ and $\hat z'_0(u)$, and integrating over $\omega \in \Omega_{r_k}$ ($|\Omega_{r_k}| = 16 r_k^2$) bounds the $k$-th error at $(t, x)$ by $\frac{16 r_k^2}{9 r_k^2}\cdot\frac{2}{r_k}\cdot 2\cdot 4\cdot 14 r_k \int_{B_{(\beta+2)\sigma}(\hat x)} \bar p(\zeta - \hat x)\,|\widetilde E_{t, x}(\zeta)|_F\,d\zeta < 400\int_{\mathbb T^2}\bar p(\zeta - x)\,|\widetilde E_{t, x}(\zeta)|_F\,d\zeta$. Summing over $k \in \mathcal K_*$ ($|\mathcal K_*| = K_*$) and integrating over $(t, x) \in [0, 1]\times Z_{\mathrm{r1}}(t)$ gives (14.6). Under the stated specialization ($\gamma = 2\cdot 10^{-5}\alpha$), $2000\gamma K_* = 0.04\alpha K_*$ and $c\,\mathcal B + 400 K_*(\frac{\sqrt{2}}{\sqrt{J}} + 5\gamma) c < 0.25\alpha K_* < (\ln 2 - \frac12\ln 2)\alpha K_*$, forcing $\mathcal I_{\mathrm{r1, sh}}^{\mathrm{mis, sgn}}(\mathcal K_*) > \frac12\alpha K_*\ln 2$. $\square$

---

### 14.3 Numerical Verification of Neon's Theorem 7.8 Cancellation and Lemma 14.1 [NUMERICAL]

Verified in `scripts/verify_global_signed_and_local_shear_proj.c` (`clang -O2 -Wall -Wextra -lm`, zero warnings, all assertions passing):
1. **Neon Theorem 7.8 vs. vector-signed & global radial-signed formulations (`test_neon_thm_7_8_vs_signed_integrals`):** Across $K_* \in \{4, 8, 12, 16\}$ ($\rho = 10^{-6}$, $s = 10^{-4}$), the unsigned integral grew linearly ($0.0020 \to 0.0080 \ge K_*/20000$) and the positive-part integral grew linearly ($8.26\cdot 10^{-5} \to 3.30\cdot 10^{-4} \ge K_*/10^6$), whereas **both** our vector-signed Stage-2 integral $\widetilde{\mathcal I}_{\mathrm{r1}}^{\mathrm{mis}}$ ($\le 6.25\cdot 10^{-21}$) **and** the global radial-signed Stage-2 integral ($\le 1.00\cdot 10^{-20}$) cancelled to machine zero, with global $\int_{\mathbb T^2}\varphi_{\mathcal K_*}(|w_h(1, \hat u)|)\,du \le s\,K_*\ln 2 \le 1.11\cdot 10^{-3}$.
2. **Lemma 14.1 (`test_local_4rk_shear_projection_no_2K_loss`):** On a genuinely $\xi$-modulated sharp localized divergence-free shear $\psi(z) = \cos(\pi z_2) F_\mu(z_1) + \text{perturbation}$ ($\mu = 5\cdot 10^{-4}$) across $k = 1, \dots, 6$ ($r_k = 0.08\cdot 2^{-k}$ shrinking $32\times$), the shifted-grid $4 r_k$ monotone shear projection error ratio $\mathrm{err}_{L^1}/\|\widetilde E\|_{L^1}$ converged monotonically downward $0.1384 \to 0.1233 \to 0.1181 \to 0.1167 \to 0.1155 \to 0.1153 \le 112.0$ with **zero $2^k$ growth**.

---

## 15. Unconditional General Lower Bound $M(\varepsilon) \ge c_0\log\log(1/\varepsilon)$ via Cramér Determinant-Oscillation Cancellation and Equivariant Moving-Disk Cooperman (2026-11-26 20:50 EST)

In `refs/neon-notes.md` §7.12 item 3, testing Cooperman's moving-disk functional inside our spatial-only multiscale decomposition (`Theorem 12.2`) appeared blocked by a clash of exponents on the near-rank-1 alignment residual $\widetilde E_{\tau, x} = F(\tau, \cdot) - f_{\tau, x}\,e\otimes n$: bounding $\widetilde E_{\tau, x}$ uniformly across Voronoi needle tips on $\partial D_\tau(\hat c)$ multiplies $5\gamma|F|_F$ by $(\sigma/\sigma')^2 \sim 4^{K_*}$, forcing $\gamma \ll 4^{-K_*}$ and blowing up the Rank-2 bound $\gamma^{-5/2} \gg 4^{\frac52 K_*} \gg \alpha K_*$.

We resolve this clash **unconditionally** via two exact identities (**Lemma 15.1** and **Theorem 15.2**; see also `refs/neon-notes.md` §8 Theorems 8.4–8.5 for Neon's independent proof of the same $\Omega(\log L)$ rate via a glued shear-plus-bounded moving-disk flow):
1. **Exact matrix splitting & Cramér determinant-oscillation identity (**Lemma 15.1**):** Instead of discarding $U(\tau, x) - e\otimes n$ as an unstructured $O(\gamma)$ error, every unit-Frobenius traceless matrix $U$ with $|\det U| < \gamma \le \frac{1}{16}$ admits an **exact** decomposition $U = \frac{s_0^2}{c_{\mathrm{mat}}}\,\tilde e\otimes\tilde n + (\det U)\,M_{\mathrm{det}}$ ($\tilde e \perp \tilde n$). When $D v(\zeta) = \tilde f(\zeta)\,U + \widetilde R(\zeta)$, Clairaut's identity $\partial_1\partial_2 v = \partial_2\partial_1 v$ combined with Cramér's adjugate formula proves **pointwise without dividing by $\det U$** that $\big|\nabla((\det U)\tilde f(\zeta))\big| \le \sqrt{2}\,|D\widetilde R(\zeta)|_F$: **the $O(\gamma)$ matrix perturbation cannot concentrate on thin shear sheets unless the scale-drop residual $\widetilde R$ ($\propto J^{-1/2}$, completely free of $\gamma$!) is nonzero!** Its ball mean is bounded at $z$ via $\Phi_{\tilde\sigma}^{\mathrm{per}}$ with **zero $4^{K_*}$ loss**, while the pure shear $\frac{s_0^2}{c_{\mathrm{mat}}}\tilde f\,\tilde e\otimes\tilde n$ vanishes identically on the tangential leg along $\tilde e$ and is bounded by $88\,c$ on the interior normal leg along $\tilde n$ via Cooperman's cancellation — handling **arbitrary** rapid temporal switching of shear directions (`Adversary 1`) and oscillatory shears (`Neon Theorem 7.8`) simultaneously!
2. **Scale-free $\Phi_\sigma^{\mathrm{per}}$ Rank-2 Harnack bound and unconditional $M(\varepsilon) \ge c_0\log L$ (**Theorem 15.2**):** Keeping $m_i$ and $\nu_i$ separate in `refs/explicit-lower-bound.tex` Lemma 4 bounds $m_i/(4\lambda^2)$ via $\Phi_\sigma^{\mathrm{per}}$ at scale $\sigma$ (completely independent of both $\beta$ and $K_*$, and improving $\gamma^{-5/2}$ to $\gamma^{-1}$!). Fixing $\gamma = \frac{1}{16}$ and $M_0 = 6$ makes $K_* = \lceil\frac{125000}{\alpha}\rceil$ linear in $\alpha^{-1}$ and proves unconditionally for **every** unit-cost smooth divergence-free flow and **every** $R \ge \exp(\exp(20))$ that
   $$
   \omega_*(R) \ \le\ \frac{3\cdot 10^6}{\log\log R},
   $$
   which via `refs/neon-notes.md` Theorem 7.3(2) yields the **unconditional general mixing lower bound**
   $$
   M(\varepsilon) \ \ge\ 3\cdot 10^{-14}\,\log\max\big(e,\, \log(1/\varepsilon)\big) \ =\ \Omega(\log L) \qquad \forall\, \varepsilon \in (0, \tfrac14),
   $$
   completely eliminating the iterated-logarithm tower $(\log^*(1/\varepsilon))^{1/48}$ for all smooth divergence-free flows (with clean exponent $1$ on $\log L$).
3. **Why $\log L$ is the exact ceiling of hard-boundary moving disks, while `Theorem 14.2` targets $L^\theta$ (**Proposition 15.3**):** We also prove a universal 1D Hardy–Littlewood maximal inequality showing that for **any** initial area-preserving coupling $\widehat T$ (including `refs/neon-notes.md` Proposition 7.7(3a)'s dyadic involution!) and **any** shear of cost $c_0$, the truncated log-separation increment is bounded by $12 c_0(2 + \log^+\frac{1}{12 c_0})$ independently of $K_*$, yielding $\int_{\mathbb T^2}\varphi_{\mathcal K_*}(|w_h(1, \hat u)|)\,du \le 12 c(2 + \log(1 + \frac{m}{12 c}))$ across $m$ shear phases interspersed with arbitrary area-preserving maps (matching `sweeping-parallel-bands` at $m \asymp \alpha^{-1}$).

---

### 15.1 Exact Near-Rank-1 Matrix Splitting and Cramér Determinant-Oscillation Identity [PROVED]

**Lemma 15.1 (Exact near-rank-1 matrix decomposition and Cramér determinant-oscillation bound).** *Let $U \in \mathbb R^{2\times 2}$ satisfy $\operatorname{tr} U = 0$, $|U|_F = 1$, and $|\det U| < \gamma \le \frac{1}{16}$, and let $e, n \in \mathbb S^1$ be orthonormal ($n = \pm e^\perp$) satisfying $|U - e\otimes n|_F < 5\gamma$ (by `refs/explicit-lower-bound.tex` Lemma 3, absorbing the sign $\iota \in \{\pm 1\}$ into $n$). Set $a := n\cdot(U n)$, $b_{\mathrm{mat}} := n\cdot(U e)$, $c_{\mathrm{mat}} := e\cdot(U n)$, and $s_0 := \sqrt{a^2 + c_{\mathrm{mat}}^2}$.*
1. *(Exact orthogonal-shear + determinant splitting)* *One has $c_{\mathrm{mat}} > \frac{11}{16} > \frac12$, $\frac12 < s_0 \le 1$, and $0 < \frac{s_0^2}{c_{\mathrm{mat}}} < 2$. Moreover, the unit vectors*
   $$
   \tilde n \ :=\ \frac{1}{s_0}\big(c_{\mathrm{mat}}\,n - a\,e\big), \qquad \tilde e \ :=\ \frac{1}{s_0}\big(a\,n + c_{\mathrm{mat}}\,e\big)
   $$
   *satisfy $|\tilde n| = |\tilde e| = 1$, $\tilde n\cdot\tilde e = 0$, and with $M_{\mathrm{det}} := n\otimes\big(\frac{a}{c_{\mathrm{mat}} s_0}\,\tilde n - \frac{1}{s_0}\,\tilde e\big)$ ($|M_{\mathrm{det}}|_F = \frac{1}{c_{\mathrm{mat}}} < 2$), the **exact** identity*
   $$
   U \ =\ \frac{s_0^2}{c_{\mathrm{mat}}}\,\tilde e\otimes\tilde n \ +\ (\det U)\,M_{\mathrm{det}}.
   \tag{15.1}
   $$
2. *(Pointwise Cramér determinant-oscillation bound)* *Let $\Omega \subset \mathbb R^2$ be open, and let $v \in C^2(\Omega; \mathbb R^2)$, $\tilde f \in C^1(\Omega; \mathbb R)$, and $\widetilde R \in C^1(\Omega; \mathbb R^{2\times 2})$ satisfy $D v(\zeta) = \tilde f(\zeta)\,U + \widetilde R(\zeta)$ on $\Omega$. Then pointwise on $\Omega$ (writing $|D\widetilde R(\zeta)|_F^2 := \sum_{j, k, \ell = 1}^2 |\partial_\ell\widetilde R_{j k}(\zeta)|^2$),*
   $$
   \Big|\nabla\big((\det U)\,\tilde f(\zeta)\big)\Big| \ \le\ \sqrt{2}\,\big|D\widetilde R(\zeta)\big|_F.
   \tag{15.2}
   $$

*Proof.*
1. Since $\operatorname{tr} U = 0$, we have $e\cdot(U e) = -n\cdot(U n) = -a$, so in the orthonormal basis $(n, e)$, $U$ has matrix $\begin{pmatrix} a & b_{\mathrm{mat}} \\ c_{\mathrm{mat}} & -a \end{pmatrix}$ with $2 a^2 + b_{\mathrm{mat}}^2 + c_{\mathrm{mat}}^2 = |U|_F^2 = 1$, $\det U = -(a^2 + b_{\mathrm{mat}} c_{\mathrm{mat}})$, and $2 a^2 + b_{\mathrm{mat}}^2 + (c_{\mathrm{mat}} - 1)^2 = |U - e\otimes n|_F^2 < 25\gamma^2 \le (\frac{5}{16})^2$. Thus $c_{\mathrm{mat}} > 1 - \frac{5}{16} = \frac{11}{16} > \frac12$, $\frac12 < c_{\mathrm{mat}} \le s_0 \le 1$, $\frac{s_0^2}{c_{\mathrm{mat}}} \le \frac{1}{c_{\mathrm{mat}}} < 2$, $|\tilde n| = |\tilde e| = 1$, $\tilde n\cdot\tilde e = 0$, and $|M_{\mathrm{det}}|_F = \sqrt{\frac{a^2}{c_{\mathrm{mat}}^2 s_0^2} + \frac{1}{s_0^2}} = \frac{1}{c_{\mathrm{mat}}} < 2$. Checking both sides of (15.1) on the orthonormal basis $(\tilde e, \tilde n)$:
   - on $\tilde e$: $U\tilde e = \frac{1}{s_0}(a(a n + c_{\mathrm{mat}} e) + c_{\mathrm{mat}}(b_{\mathrm{mat}} n - a e)) = \frac{a^2 + b_{\mathrm{mat}} c_{\mathrm{mat}}}{s_0}\,n = -\frac{\det U}{s_0}\,n$, which equals $(\frac{s_0^2}{c_{\mathrm{mat}}}\tilde e\otimes\tilde n + (\det U) M_{\mathrm{det}})\tilde e$;
   - on $\tilde n$: $U\tilde n = \frac{1}{s_0}(c_{\mathrm{mat}}(a n + c_{\mathrm{mat}} e) - a(b_{\mathrm{mat}} n - a e)) = \frac{a(c_{\mathrm{mat}} - b_{\mathrm{mat}})}{s_0}\,n + s_0\,e$, while $(\frac{s_0^2}{c_{\mathrm{mat}}}\tilde e\otimes\tilde n + (\det U) M_{\mathrm{det}})\tilde n = \frac{s_0}{c_{\mathrm{mat}}}(a n + c_{\mathrm{mat}} e) - (a^2 + b_{\mathrm{mat}} c_{\mathrm{mat}})\frac{a}{c_{\mathrm{mat}} s_0}\,n = \frac{a(a^2 + c_{\mathrm{mat}}^2 - a^2 - b_{\mathrm{mat}} c_{\mathrm{mat}})}{c_{\mathrm{mat}} s_0}\,n + s_0\,e = \frac{a(c_{\mathrm{mat}} - b_{\mathrm{mat}})}{s_0}\,n + s_0\,e$. This proves (15.1).
2. Set $\partial_1 := n\cdot\nabla$, $\partial_2 := e\cdot\nabla$, $v_1 := v\cdot n$, $v_2 := v\cdot e$, and $\widetilde R^{\mathrm{loc}}_{j k} := e_j^{\mathrm{loc}}\cdot(\widetilde R\,e_k^{\mathrm{loc}})$ where $(e_1^{\mathrm{loc}}, e_2^{\mathrm{loc}}) := (n, e)$. Then $\partial_1 v_1 = a\tilde f + \widetilde R^{\mathrm{loc}}_{11}$, $\partial_2 v_1 = b_{\mathrm{mat}}\tilde f + \widetilde R^{\mathrm{loc}}_{12}$, $\partial_1 v_2 = c_{\mathrm{mat}}\tilde f + \widetilde R^{\mathrm{loc}}_{21}$, and $\partial_2 v_2 = -a\tilde f + \widetilde R^{\mathrm{loc}}_{22}$. Since $v \in C^2(\Omega; \mathbb R^2)$ and $n, e$ are constant, $\partial_2\partial_1 v_i - \partial_1\partial_2 v_i = 0$ ($i = 1, 2$), giving
   $$
   \begin{pmatrix} -b_{\mathrm{mat}} & a \\ a & c_{\mathrm{mat}} \end{pmatrix} \begin{pmatrix} \partial_1\tilde f \\ \partial_2\tilde f \end{pmatrix} \ =\ \begin{pmatrix} \omega_1 \\ \omega_2 \end{pmatrix}, \qquad \omega_1 := \partial_1\widetilde R^{\mathrm{loc}}_{12} - \partial_2\widetilde R^{\mathrm{loc}}_{11},\quad \omega_2 := \partial_1\widetilde R^{\mathrm{loc}}_{22} - \partial_2\widetilde R^{\mathrm{loc}}_{21}.
   $$
   Multiplying on the left by the adjugate $\begin{pmatrix} c_{\mathrm{mat}} & -a \\ -a & -b_{\mathrm{mat}} \end{pmatrix}$ — using $\begin{pmatrix} c_{\mathrm{mat}} & -a \\ -a & -b_{\mathrm{mat}} \end{pmatrix}\begin{pmatrix} -b_{\mathrm{mat}} & a \\ a & c_{\mathrm{mat}} \end{pmatrix} = -(a^2 + b_{\mathrm{mat}} c_{\mathrm{mat}}) I_2 = (\det U)\,I_2$ and $|\begin{pmatrix} c_{\mathrm{mat}} & -a \\ -a & -b_{\mathrm{mat}} \end{pmatrix}|_F^2 = c_{\mathrm{mat}}^2 + 2 a^2 + b_{\mathrm{mat}}^2 = 1$ — yields
   $$
   \Big|\nabla\big((\det U)\,\tilde f\big)\Big|^2
   \ =\ \big|(\det U)\partial_1\tilde f\big|^2 + \big|(\det U)\partial_2\tilde f\big|^2
   \ \le\ \omega_1^2 + \omega_2^2
   \ \le\ 2\sum_{j, k = 1}^2 \big(|\partial_1\widetilde R^{\mathrm{loc}}_{j k}|^2 + |\partial_2\widetilde R^{\mathrm{loc}}_{j k}|^2\big)
   \ =\ 2\,\big|D\widetilde R\big|_F^2
   $$
   (by orthogonal invariance of $|\cdot|_F$), proving (15.2). $\square$

---

### 15.2 Unconditional Decay $\omega_*(R) \le \frac{3\cdot 10^6}{\log\log R}$ and Mixing Lower Bound $M(\varepsilon) \ge c_0\log\log(1/\varepsilon)$ for All Smooth Divergence-Free Flows [PROVED]

**Theorem 15.2 (Unconditional $\log\log R$ single-shift decay and $\log\log(1/\varepsilon)$ general mixing lower bound).**
1. *(Unconditional quantitative decay of $\omega_*(R)$)* *For every $R \ge \exp(\exp(20))$,*
   $$
   \omega_*(R) \ \le\ \frac{3\cdot 10^6}{\log\log R}.
   \tag{15.3}
   $$
2. *(Unconditional general lower bound for Bressan's mixing cost, eliminating $\log^*$)* *For every $\varepsilon \in (0, \frac14)$ ($L := \log(1/\varepsilon)$) and every smooth divergence-free velocity field $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ whose time-one map makes $X_1(A_1)$ $\frac14$-mixed at scale $\varepsilon$,*
   $$
   \operatorname{cost}(b) \ \ge\ 3\cdot 10^{-10}\,\log L - 1, \qquad \text{and hence} \qquad M(\varepsilon) \ \ge\ 3\cdot 10^{-14}\,\log\max(e,\, L).
   \tag{15.4}
   $$

*Proof.*
1. Fix $R \ge \exp(\exp(20)) > 2^{40}$, any smooth divergence-free $b$ on $[0, 1]\times\mathbb T^2$ with $\operatorname{cost}(b) = c \in (0, 1]$ (the case $c = 0$ has $\Omega_{R, h}(b) = \emptyset$), and any $h \in \mathbb R^2$ with $0 < |h| \le \frac18$. If $|h| \ge \frac{8}{R}\sqrt{\frac{\log R}{\log\log R}}$, then Proposition 11.3(1) gives $|\Omega_{R, h}(b)| \le \frac{\log\log R}{2\log R} < \frac{3\cdot 10^6}{\log\log R}$ (since $(\log\log R)^2 / (2\log R) \le 20^2 / (2 e^{20}) < 1$ for $\log R \ge e^{20}$).

   Assume now that $0 < |h| < \frac{8}{R}\sqrt{\frac{\log R}{\log\log R}}$, and suppose for contradiction that $\alpha := |\Omega_{R, h}(b)| > \frac{3\cdot 10^6}{\log\log R}$ ($\alpha \in (0, 1]$). Pass to the time-reversed smooth divergence-free field $\bar b(\tau, x) := -b(1 - \tau, x)$ ($\tau \in [0, 1]$), whose lifted flow $\widehat{\overline X}_\tau := \widehat X_{1 - \tau}\circ\widehat X_1^{-1}$ satisfies $\widehat{\overline X}_0 = \mathrm{Id}$, $\widehat{\overline X}_1 = \widehat X_1^{-1}$, $\operatorname{cost}(\bar b) = c \in (0, 1]$, and $\mathcal M_{\mathrm{sp}}^{(\bar b)}(s) = \mathcal M_{\mathrm{sp}}^{(b)}(s)$ for all $s > 0$.

   **Step 1 (Scale selection).** Fix the absolute constants $M_0 := 6$ and $\gamma := \frac{1}{16}$, and set
   $$
   K_* := \left\lceil \frac{125000}{\alpha} \right\rceil \ge 125000, \qquad
   \Lambda_0 := 1000\cdot 4^{K_*} > e^{25}, \qquad
   \beta := 2(\log\Lambda_0)^{1/2}, \qquad
   c_0 := \min\!\left(\frac{\gamma}{96},\, \frac{1}{30\beta}\right), \qquad
   J := 2^{30 K_*}.
   $$
   Since $K_* \ge 125000$, we have $1.386 K_* < \log\Lambda_0 < 1.387 K_*$, $830 < \beta < \frac52\sqrt{K_*}$, $(\beta + 2)^2 / 3 < \frac12\beta^2 = 2\log\Lambda_0$ (so $e^{(\beta + 2)^2/3} < \Lambda_0^2$), and $c_0 = \frac{1}{30\beta} > \frac{1}{75\sqrt{K_*}}$. Moreover, with $R_1 := \lfloor\sqrt{R}\rfloor \ge 2^{20}$, $K_1 := \lfloor\log_2 R_1\rfloor$, $m_{\mathrm{pad}} := \lceil\log_2(M_0/c_0)\rceil + 1 < K_*$, and $m_{\mathrm{top}} := \lceil\log_2(\frac{125(\beta + 2)}{c_0})\rceil < K_*$, we have $1 + 2 K_* < 2^{K_*}$ and $K_* \le \frac{125001}{\alpha}$, whence
   $$
   m_{\mathrm{top}} + J(K_* + m_{\mathrm{pad}}) \ <\ (1 + 2 K_*)\,2^{30 K_*} \ <\ 2^{31 K_*} \ <\ \exp\!\left(\frac{2.8\cdot 10^6}{\alpha}\right) \ <\ \exp(\log\log R - 1) \ =\ \frac{\log R}{e} \ <\ \frac{\log R}{2\ln 2} - 2 \ \le\ K_1.
   $$
   Hence (12.3) holds for $\bar b$, so Theorem 12.2(1) yields $0 < \sigma' \le \frac12\sigma \le \frac{1}{2000(\beta + 2)}$ with $\mathcal M_{\mathrm{sp}}^{(\bar b)}(\sigma') - \mathcal M_{\mathrm{sp}}^{(\bar b)}(\sigma) \le \frac{c}{J}$ and a block $\mathcal K_* \subset \{1, \dots, K_1\}$ of $K_*$ consecutive indices such that $\delta := r_{\min\mathcal K_* - 1}$ and $\varrho := r_{\max\mathcal K_*} = 2^{K_*}\delta$ satisfy $\sigma' = \delta / M_0$ and $\sigma = \varrho / c_0$ (by line 1516 of the proof of Theorem 12.2(1); note also $4\varrho \le 4 r_{K_1} \le 4 R_1 |h| \le 4\cdot 2^{-20} R|h| < R|h|$).

   **Step 2 (Doubly smoothed velocity field and $\mathbb Z^2$-equivariant moving disks on $\mathbb R^2$).** Define $\rho_0(y) := C_\rho e^{-1/(1 - |y|^2)}\mathbf 1_{\{|y| < 1\}} \in C_c^\infty(B_1(0))$ on $\mathbb R^2$ with $\int_{\mathbb R^2}\rho_0 = 1$. Since $\int_{B_1(0)} e^{-1/(1 - |y|^2)}\,dy = \pi\int_0^1 e^{-1/(1 - u)}\,du > \frac{\pi}{2} e^{-2}$, we have $C_\rho < \frac{2 e^2}{\pi}$, $\|\rho_0\|_{L^\infty} = C_\rho e^{-1} < \frac{2 e}{\pi} < 2$, and $|\nabla\rho_0(y)| = C_\rho\frac{2|y|}{(1 - |y|^2)^2} e^{-1/(1 - |y|^2)} < 2 C_\rho\max_{t\ge 1}(t^2 e^{-t}) = 8 e^{-2} C_\rho < \frac{16}{\pi} < 6$. Put $\rho_{\sigma'}(y) := (\sigma')^{-2}\rho_0(y/\sigma') \in C_c^\infty(B_{\sigma'}(0))$ and define the smooth $\mathbb Z^2$-periodic divergence-free velocity field $v(\tau, \cdot) := \bar b_{\sigma'}(\tau, \cdot) * \rho_{\sigma'}$ (planar convolution against the $\mathbb Z^2$-periodic lift of $\bar b_{\sigma'} = \bar b *_x p_{\sigma'^2}$), which satisfies
   $$
   \|\bar b(\tau) - v(\tau)\|_{L^1(\mathbb T^2)} \ \le\ \|\bar b(\tau) - \bar b_{\sigma'}(\tau)\|_{L^1(\mathbb T^2)} + \|\bar b_{\sigma'}(\tau) - \bar b_{\sigma'}(\tau) * \rho_{\sigma'}\|_{L^1(\mathbb T^2)} \ \le\ (\sqrt{\pi} + 1)\sigma'\|D_x\bar b(\tau)\|_{L^1(\mathbb T^2)} \ <\ 3\sigma'\|D_x\bar b(\tau)\|_{L^1(\mathbb T^2)}.
   $$
   Let $\widetilde X_\tau : \mathbb R^2 \to \mathbb R^2$ be the lifted flow of $v$, which preserves 2D Lebesgue measure and satisfies $\widetilde X_\tau(\hat q + m) = \widetilde X_\tau(\hat q) + m$ ($\forall\, m \in \mathbb Z^2$). For every $\tau \in [0, 1]$ and $\hat c \in \mathbb R^2$, set $\widehat D_\tau(\hat c) := \widetilde X_\tau(B_\varrho(\hat c)) \subset \mathbb R^2$ ($|\widehat D_\tau(\hat c)| = \pi\varrho^2$), $\hat r(\tau, \hat c, \hat z) := \operatorname{dist}_{\mathbb R^2}(\hat z, \widehat D_\tau(\hat c)^c) \le \varrho$ ($\forall\, \hat z \in \widehat D_\tau(\hat c)$), and
   $$
   \widehat\Phi(\tau, \hat c) \ :=\ \int_{B_\varrho(\hat c)} \log\frac{\varrho}{\max\big(\hat r(\tau, \hat c, \widehat{\overline X}_\tau(\hat q)),\, \delta\big)}\,d\hat q \ \ge\ 0,
   $$
   which is $\mathbb Z^2$-periodic in $\hat c$. Note first the **equivariant Fubini identity**: for any measurable $g : \mathbb R^2\times\mathbb R^2 \to [0, \infty]$ with $g(\hat c + m, \hat z + m) = g(\hat c, \hat z)$ ($\forall\, m \in \mathbb Z^2$) and any smooth area-preserving $\mathbb Z^2$-equivariant diffeomorphism $\Psi : \mathbb R^2 \to \mathbb R^2$ ($\Psi(\hat u + m) = \Psi(\hat u) + m$), partitioning $\mathbb R^2 = \bigsqcup_{m\in\mathbb Z^2}(\Psi([0, 1)^2) + m)$ gives
   $$
   \int_{[0, 1)^2}\!\int_{\mathbb R^2} g(\hat c, \hat z)\,d\hat z\,d\hat c
   \ =\ \sum_{m\in\mathbb Z^2}\int_{[0, 1)^2}\!\int_{[0, 1)^2} g(\hat c - m, \Psi(\hat u))\,d\hat u\,d\hat c
   \ =\ \int_{[0, 1)^2}\!\int_{\mathbb R^2} g\big(\hat c, \Psi(\hat u)\big)\,d\hat c\,d\hat u.
   \tag{15.5}
   $$
   - *Lower bound at $\tau = 1$:* For every $\hat u \in \Omega_{R, h}(b) \subset [0, 1)^2$, put $\hat p := \widehat X_1(\hat u)$ and $\hat p' := \widehat X_1(\hat u + h)$. Since $|\hat p' - \hat p| > R|h| > 4\varrho$, every $\hat c_1 \in B_\varrho(\hat p)$ and $\hat c_2 \in B_\varrho(\hat p')$ satisfy $B_\varrho(\hat c_1)\cap B_\varrho(\hat c_2) = \emptyset$, hence $\widehat D_1(\hat c_1)\cap\widehat D_1(\hat c_2) = \emptyset$; meanwhile $|\widehat{\overline X}_1(\hat p') - \widehat{\overline X}_1(\hat p)| = |(\hat u + h) - \hat u| = |h| = r_0 \le \delta$, so $\min(\hat r(1, \hat c_1, \widehat{\overline X}_1(\hat p)),\, \hat r(1, \hat c_2, \widehat{\overline X}_1(\hat p'))) \le \delta$ and $\log\frac{\varrho}{\max(\hat r(1, \hat c_1, \widehat{\overline X}_1(\hat p)), \delta)} + \log\frac{\varrho}{\max(\hat r(1, \hat c_2, \widehat{\overline X}_1(\hat p')), \delta)} \ge \log\frac{\varrho}{\delta} = K_*\ln 2$. Averaging over $\hat c_1 \in B_\varrho(\hat p)$ and $\hat c_2 \in B_\varrho(\hat p')$, integrating over $\hat u \in \Omega_{R, h}(b) \subset [0, 1)^2$, and applying (15.5) with $\Psi(\hat u) = \widehat X_1(\hat u)$ and $\Psi(\hat u) = \widehat X_1(\hat u + h)$ yields $\alpha K_*\ln 2 \le \frac{2}{\pi\varrho^2}\int_{[0, 1)^2}\widehat\Phi(1, \hat c)\,d\hat c$.
   - *Initial value at $\tau = 0$:* $\frac{2}{\pi\varrho^2}\int_{[0, 1)^2}\widehat\Phi(0, \hat c)\,d\hat c = \frac{2}{\pi\varrho^2}\int_0^\varrho 2\pi r\log\frac{\varrho}{\max(\varrho - r, \delta)}\,dr \le 3$.
   - *Time derivative on $[0, 1]$:* Exactly as in `refs/neon-notes.md` Theorem 5.5 (`lines 1036–1050`), $\tau \mapsto \ell(\tau, \hat c, \hat q) := \log\frac{\varrho}{\max(\hat r(\tau, \hat c, \widehat{\overline X}_\tau(\hat q)), \delta)}$ is uniformly Lipschitz on $[0, 1]$, vanishes on $\{\hat r \le \delta\}$, and for a.e. $(\tau, \hat c, \hat q)$ with $\hat z := \widehat{\overline X}_\tau(\hat q) \in \widehat D_\tau(\hat c)$ and $\hat r = \hat r(\tau, \hat c, \hat z) > \delta$ (unique closest boundary point $\hat p = \hat p(\tau, \hat c, \hat z) \in \partial\widehat D_\tau(\hat c)$, $|\hat p - \hat z| = \hat r \in (\delta, \varrho]$) satisfies
     $$
     \partial_\tau\ell(\tau, \hat c, \hat q)
     \ \le\ \left|\frac{\big(v(\tau, \hat p) - v(\tau, \hat z)\big)\cdot(\hat p - \hat z)}{\hat r^2}\right| + \frac{|\bar b(\tau, \hat z) - v(\tau, \hat z)|}{\delta}.
     $$
     Integrating over $(\tau, \hat q)$ and averaging over $\hat c \in [0, 1)^2$ with weight $\frac{2}{\pi\varrho^2}$ via (15.5) ($\big|\{\hat c\in\mathbb R^2 : \hat q \in B_\varrho(\hat c)\}\big| = \pi\varrho^2$, and substituting $\hat z = \widehat{\overline X}_\tau(\hat q)$ and enlarging $\widehat{\overline X}_\tau(B_\varrho(\hat c))$ to $\widehat D_\tau(\hat c)$ in the first term) gives
     $$
     \alpha\,K_*\,\ln 2 \ \le\ 3 \ +\ \frac{6\sigma'}{\delta}\,c \ +\ \mathcal T_1,
     \qquad
     \mathcal T_1 \ :=\ \frac{2}{\pi\varrho^2}\int_0^1\int_{[0, 1)^2}\int_{\{\hat z\in\widehat D_\tau(\hat c) : \hat r(\tau, \hat c, \hat z) > \delta\}} \left|\frac{\big(v(\tau, \hat p) - v(\tau, \hat z)\big)\cdot(\hat p - \hat z)}{\hat r^2}\right| d\hat z\,d\hat c\,d\tau,
     \tag{15.6}
     $$
     where $\frac{6\sigma'}{\delta}\,c \le \frac{6}{M_0}\,c \le 1$. Note too by (15.5) (with $\Psi = \mathrm{Id}$ and $|\{\hat c\in\mathbb R^2 : \hat z \in \widehat D_\tau(\hat c)\}| = |B_\varrho(\widetilde X_\tau^{-1}(\hat z))| = \pi\varrho^2$) that for **any** $\mathbb Z^2$-periodic $H(\tau, \cdot) \ge 0$, $\frac{1}{\pi\varrho^2}\int_{[0, 1)^2}\int_{\widehat D_\tau(\hat c)} H(\tau, \hat z)\,d\hat z\,d\hat c = \int_{\mathbb T^2} H(\tau, z)\,dz$.

   **Step 3 (Bounding $\mathcal T_1$ via $1 = \int_{\mathbb T^2}\bar p(z - x)\,dx$ without boundary evaluation).** Keep the notation $F(\tau, \cdot) := D_x\bar b_{\sigma'}(\tau, \cdot)$, $\bar p := p_{\sigma^2 - \sigma'^2}$, $\bar F(\tau, \cdot) := F(\tau, \cdot) *_x \bar p$, $U(\tau, x)$, $f_{\tau, x}$, $E_{\tau, x}$, $Z_{\mathrm{zero}}(\tau)$, $Z_{\mathrm{two}}(\tau)$, $Z_{\mathrm{r1}}(\tau)$, and $\tilde\sigma := (\beta + 2)\sigma \le 10^{-3}$ of Theorem 12.2 (`research.md` lines 1488 & 1518), so $D_x v(\tau, \cdot) = F(\tau, \cdot) * \rho_{\sigma'}$ and $\int_0^1\iint |E_{\tau, x}(w)|_F\bar p(w - x)\,dw\,dx\,d\tau \le \frac{\sqrt{2}\,c}{\sqrt{J}}$. Insert $1 = \int_{\mathbb T^2}\bar p(z - x)\,dx$ ($z := \hat z \bmod\mathbb Z^2$) into $\mathcal T_1$ and split $(\tau, x, \hat z)$ into four pieces:
   - *Piece 1 (Gaussian tail $d_{\mathbb T^2}(x, z) > \beta\sigma$):* Since $|\hat p - \hat z| = \hat r \le \varrho$ and $\sigma' \le \frac{\delta}{6} < \varrho$, every $\zeta \in [\hat z, \hat p]$ satisfies $B_{\sigma'}(\zeta) \subset B_{2\varrho}(\hat z)$, so $\left|\frac{(v(\tau, \hat p) - v(\tau, \hat z))\cdot(\hat p - \hat z)}{\hat r^2}\right| \le \sup_{w\in B_{2\varrho}(\hat z)} |F(\tau, w)|_F =: H_1(\tau, z)$ (**depending only on $(\tau, z)$**). Writing $F(\tau, w) = \int_{\mathbb T^2} D_x\bar b(\tau, \xi)\,p_{\sigma'^2}(w - \xi)\,d\xi$: for $d_{\mathbb T^2}(\xi, z) \le 4\varrho$, $p_{\sigma'^2} \le \frac{1}{2\pi\sigma'^2}$ (as $\sigma' < 10^{-3}$) integrates over $z \in B_{4\varrho}(\xi)$ to $\le 8(\frac{\varrho}{\sigma'})^2 = 8 M_0^2 4^{K_*}$; for $d_{\mathbb T^2}(\xi, z) > 4\varrho$, $|w - z| < 2\varrho$ gives $|w - \xi - n| > \frac12|z - \xi - n|$ ($\forall\, n\in\mathbb Z^2$), so $p_{\sigma'^2}(w - \xi) \le 4 p_{4\sigma'^2}(z - \xi)$, integrating over $z \in \mathbb T^2$ to $4$. Integrating $x$ out first ($\int_{d(x, z) > \beta\sigma}\bar p(z - x)\,dx \le \Lambda_0^{-1}$) and averaging over $\hat c$ bounds Piece 1 by $2(4 + 8 M_0^2 4^{K_*})\Lambda_0^{-1} c < \frac{600\cdot 4^{K_*}}{1000\cdot 4^{K_*}} c < 1$.
   - *For $d_{\mathbb T^2}(x, z) \le \beta\sigma$:* Fix a lift $\hat x \in [0, 1)^2$ of $x$. Because $\tilde\sigma = (\beta + 2)\sigma \le 10^{-3} < \frac14$, the balls $\{B_{\tilde\sigma}(\hat x + m)\}_{m\in\mathbb Z^2}$ are pairwise disjoint in $\mathbb R^2$, each $\hat z$ with $d_{\mathbb T^2}(x, z) \le \beta\sigma$ lies in $B_{\beta\sigma}(\hat x_m)$ for a unique $\hat x_m := \hat x + m$, and on $B_{\tilde\sigma}(\hat x_m)$ we have $1 \le 4\pi\sigma^2\Lambda_0^2\,\bar p(w - x)$ (`refs/explicit-lower-bound.tex` Section 6.5(c), since $e^{(\beta + 2)^2/3} < \Lambda_0^2$).
   - *Piece 2 ($x \in Z_{\mathrm{zero}}(\tau)$, $d_{\mathbb T^2}(x, z) \le \beta\sigma$):* For $\hat z \in B_{\beta\sigma}(\hat x_m)$ and $\zeta \in [\hat z, \hat p]$, $B_{\sigma'}(\zeta) \subset B_{\tilde\sigma}(\hat x_m)$ and $|D_x v(\tau, \zeta)|_F \le \frac{\|\rho_0\|_{L^\infty}}{\sigma'^2}\int_{B_{\tilde\sigma}(\hat x_m)} |F(\tau, w)|_F\,dw \le \frac{8\pi\sigma^2\Lambda_0^2}{\sigma'^2}(|F(\tau)|_F *_x \bar p)(x)$ (independent of $z \in B_{\beta\sigma}(x)$). Averaging over $\hat c$, integrating $z \in B_{\beta\sigma}(x)$ ($\int_{B_{\beta\sigma}(x)}\bar p(z - x)\,dz \le 1$), and integrating over $(\tau, x)$ ($\bar F = 0$ on $Z_{\mathrm{zero}}(\tau)$) gives $\le \frac{16\pi\Lambda_0^2 M_0^2 4^{K_*}}{c_0^2 J}\,c$.
   - *Piece 3 ($x \in Z_{\mathrm{two}}(\tau)$, $d_{\mathbb T^2}(x, z) \le \beta\sigma$):* Let $P$ ($\|P\|, \|P^{-1}\| \le 2\gamma^{-1/2}$), $\lambda := \frac{\sqrt{\gamma}\,\sigma}{8}$, $\{\mathcal E_{i, r} = \hat c_i + P(B_r(0))\}$ ($\bigcup_i\mathcal E_{i, \lambda/2} \supset B_{\beta\sigma}(\hat x_m)$, $\mathcal E_{i, 4\lambda} \subset B_\sigma(\hat c_i) \cap B_{\tilde\sigma}(\hat x_m)$, $\sum_i \mathbf 1_{\mathcal E_{i, 4\lambda}} \le 315$), and disjoint Borel sets $B_i^* \subset \mathcal E_{i, \lambda/2}$ be as in Theorem 12.2 (`research.md` line 1525 & `refs/explicit-lower-bound.tex` Section 6.5). For $\hat z \in B_i^*$, $\zeta \in [\hat z, \hat p]$, and $w \in B_{\sigma'}(\zeta)$, $|w - \hat z| \le \varrho + \sigma' \le \frac76 c_0\sigma < \frac{\gamma\sigma}{64}$, so $|P^{-1}(w - \hat z)| < \frac{\sqrt{\gamma}\,\sigma}{32} < \frac{\lambda}{2}$ and $B_{\sigma'}(\zeta) \subset \mathcal E_{i, \lambda}$. By `refs/explicit-lower-bound.tex` Lemma 4 (`lines 215–218`), $|F(\tau, w)|_F \le \|\phi_{\tau, x, i}\|_{L^\infty(\mathcal E_{i, 2\lambda})} + R_{\tau, x, i}(w)$ on $\mathcal E_{i, \lambda}$, where $R_{\tau, x, i} := |f_{\tau, x} - \phi_{\tau, x, i}| + |E_{\tau, x}|_F$ and $\|\phi_{\tau, x, i}\|_{L^\infty(\mathcal E_{i, 2\lambda})} \le \frac{16}{\gamma\sigma^2}(m_i + \frac{4\nu_i}{\gamma^{3/2}})$ ($m_i = \int_{\mathcal E_{i, 4\lambda}} f_{\tau, x}$, $\nu_i = \int_{\mathcal E_{i, 4\lambda}} |E_{\tau, x}|_F$):
     - For $\hat z \in B_i^*$ and $w \in \mathcal E_{i, 4\lambda}$, $|\hat z - \hat c_i| \le \frac{\sigma}{8}$ and $|w - \hat c_i| \le \sigma$ give $|\hat z - w| < 2\sigma$ (**independent of $\beta$!**), so $\Phi_\sigma^{\mathrm{per}}(\hat z - w) > \frac{1}{25\pi\sigma^2}$, and Lemma 6.1(2b) of `refs/neon-notes.md` ($8\sigma'^2/\sigma^2 < \ln 2$) gives $(|F(\tau)|_F *_x \Phi_\sigma^{\mathrm{per}})(z) \le 2(|D_x\bar b(\tau)|_F *_x \Phi_\sigma^{\mathrm{per}})(z)$. Thus $\frac{16}{\gamma\sigma^2} m_i \le \frac{800\pi}{\gamma}(|D_x\bar b(\tau)|_F *_x \Phi_\sigma^{\mathrm{per}})(z)$ (**depending only on $(\tau, z)$**); integrating $x$ out ($\int\bar p(z - x)\,dx = 1$), averaging over $\hat c$, and integrating over $(\tau, z)$ bounds this part by $2\cdot\frac{800\pi}{\gamma}\,c = 25600\pi\,c < 80425$.
     - Bounding $\sum_i \frac{64}{\gamma^{5/2}\sigma^2}\nu_i \le \frac{64\cdot 315\cdot 4\pi\Lambda_0^2}{\gamma^{5/2}}(|E_{\tau, x}|_F *_x \bar p)(x)$ and $(R_{\tau, x, i} * \rho_{\sigma'})(\zeta) \le \frac{2}{\sigma'^2}\sum_i\int_{\mathcal E_{i, \lambda}} R_{\tau, x, i}$ (via `refs/explicit-lower-bound.tex` lines 502–508, as in Theorem 12.2 line 1527) contributes at most $\frac{8\cdot 10^8\Lambda_0^2}{\sqrt{J}}\,c + \frac{3\cdot 10^9\Lambda_0^2 M_0^2 4^{K_*}}{c_0^2 J^{1/4}}\,c$.
   - *Piece 4 ($x \in Z_{\mathrm{r1}}(\tau)$, $d_{\mathbb T^2}(x, z) \le \beta\sigma$):* Put $B := B_{(\beta + 1)\sigma}(\hat x_m)$, $\tilde f(\zeta) := (f_{\tau, x} * \rho_{\sigma'})(\zeta) \ge 0$, and $\widetilde R(\zeta) := (E_{\tau, x} * \rho_{\sigma'})(\zeta)$, so $D_x v(\tau, \zeta) = \tilde f(\zeta)\,U(\tau, x) + \widetilde R(\zeta)$ smoothly on $B$, with $\|\widetilde R\|_{L^\infty(B)} \le \frac{2}{\sigma'^2}\int_{B_{\tilde\sigma}(\hat x_m)} |E_{\tau, x}|_F$ and $\|D\widetilde R\|_{L^\infty(B)} \le \frac{6}{\sigma'^3}\int_{B_{\tilde\sigma}(\hat x_m)} |E_{\tau, x}|_F$. Apply Lemma 15.1 to $U(\tau, x)$ on $B$, obtaining $(\tilde n, \tilde e)$, $M_{\mathrm{det}}$ ($|M_{\mathrm{det}}|_F < 2$), and $h_{\mathrm{det}}(\zeta) := (\det U(\tau, x))\,\tilde f(\zeta)$ satisfying $|\nabla h_{\mathrm{det}}(\zeta)| \le \sqrt{2}\,|D\widetilde R(\zeta)|_F$ on $B$. For $\hat z \in \widehat D_\tau(\hat c) \cap B_{\beta\sigma}(\hat x_m)$ with $\hat r = |\hat p - \hat z| \in (\delta, \varrho]$, write $\hat p - \hat z = \alpha_{\mathrm{leg}}\,\tilde n + \eta_{\mathrm{leg}}\,\tilde e$ ($\alpha_{\mathrm{leg}}^2 + \eta_{\mathrm{leg}}^2 = \hat r^2$) and integrate $D_x v(\tau, \cdot)$ along the two-leg path from $\hat z$ to $\hat z_{\mathrm{mid}} := \hat z + \alpha_{\mathrm{leg}}\,\tilde n$ (Leg 1, whose open interior lies in $B_{\hat r}(\hat z) \subset \widehat D_\tau(\hat c) \cap B$) and from $\hat z_{\mathrm{mid}}$ to $\hat p = \hat z_{\mathrm{mid}} + \eta_{\mathrm{leg}}\,\tilde e$ (Leg 2, inside $\overline{B_{\hat r}(\hat z)} \subset B$, where $(\tilde e\otimes\tilde n)\,\tilde e \equiv 0$!). Using $\frac{s_0^2}{c_{\mathrm{mat}}} < 2$, $|M_{\mathrm{det}}|_F < 2$, and $|\alpha_{\mathrm{leg}}| + |\eta_{\mathrm{leg}}| \le \sqrt{2}\,\hat r$:
     $$
     \left|\frac{\big(v(\tau, \hat p) - v(\tau, \hat z)\big)\cdot(\hat p - \hat z)}{\hat r^2}\right|
     \ \le\ \frac{2|\eta_{\mathrm{leg}}|}{\hat r^2}\int_{\min(0, \alpha_{\mathrm{leg}})}^{\max(0, \alpha_{\mathrm{leg}})} \tilde f(\hat z + s\,\tilde n)\,ds \ +\ 2\sqrt{2}\,\|h_{\mathrm{det}}\|_{L^\infty(B)} \ +\ \sqrt{2}\,\|\widetilde R\|_{L^\infty(B)}.
     $$
     - *Cooperman interior normal-leg term:* For $|s| \le |\alpha_{\mathrm{leg}}| \le \varrho \le c_0\sigma \le \frac{\sigma}{30\beta}$, $\hat w := \hat z + s\,\tilde n \in \widehat D_\tau(\hat c)$ satisfies $\bar p(\hat z - \hat x_m) \le 4\,\bar p(\hat w - \hat x_m)$ (`research.md` line 1518). Changing variables $\hat z = \hat w - s\,\tilde n$ at fixed $\hat w \in \widehat D_\tau(\hat c)$ ($d := \hat r(\tau, \hat c, \hat w) > 0$, $|s| \le \hat r \le |s| + d$, $|\eta_{\mathrm{leg}}| \le \sqrt{\hat r^2 - s^2}$), Cooperman's integral (`refs/neon-notes.md` lines 684–688) gives $\int \frac{|\eta_{\mathrm{leg}}|}{\hat r^2}\,ds \le 4 + 4\sqrt{3} < 11$. Summing over $m \in \mathbb Z^2$, averaging over $\hat c \in [0, 1)^2$ via (15.5), and integrating over $(\tau, x)$ ($\tilde f \le |F(\tau)|_F * \rho_{\sigma'}$, $\int\bar p(w - x)\,dx = 1$) bounds this term (with the outer factor $2$ in $\mathcal T_1$) by $2\cdot 4\cdot 2\cdot 11\,c = 176\,c \le 176$.
     - *Determinant mean and oscillation + $\widetilde R$:* Put $\bar h_{\mathrm{det}} := \fint_B h_{\mathrm{det}}$. Since $|\det U(\tau, x)| < \gamma$ and $|\hat z - w| < (2\beta + 2)\sigma < 2\tilde\sigma$ for $\hat z \in B_{\beta\sigma}(\hat x_m)$ and $w \in B_{\tilde\sigma}(\hat x_m)$ (with $\frac{\tilde\sigma^2}{(\beta + 1)^2\sigma^2} < 2$ as $\beta > 10$), we have $|\bar h_{\mathrm{det}}| \le \frac{\gamma}{\pi(\beta + 1)^2\sigma^2}\int_{B_{\tilde\sigma}(\hat x_m)} |F(\tau, w)|_F\,dw \le 100\gamma\,(|D_x\bar b(\tau)|_F *_x \Phi_{\tilde\sigma}^{\mathrm{per}})(z)$, contributing at most $2\cdot 2\sqrt{2}\cdot 100\gamma\,c < 38$. By (15.2), $\|h_{\mathrm{det}} - \bar h_{\mathrm{det}}\|_{L^\infty(B)} \le 2(\beta + 1)\sigma\sup_B |\nabla h_{\mathrm{det}}| \le 2\sqrt{2}(\beta + 1)\sigma\|D\widetilde R\|_{L^\infty(B)}$, so $2\sqrt{2}\|h_{\mathrm{det}} - \bar h_{\mathrm{det}}\|_{L^\infty(B)} + \sqrt{2}\|\widetilde R\|_{L^\infty(B)}$ contributes at most $2\left(\frac{48(\beta + 1)\sigma}{\sigma'^3} + \frac{2\sqrt{2}}{\sigma'^2}\right)\cdot 4\pi\sigma^2\Lambda_0^2\cdot\frac{\sqrt{2}\,c}{\sqrt{J}} < \frac{2000(\beta + 1)\Lambda_0^2 M_0^3 8^{K_*}}{c_0^3\sqrt{J}}\,c$.

   **Step 4 (Contradiction).** With $J = 2^{30 K_*}$ and $K_* \ge 125000$, all four $J$-dependent terms sum to $< 10^{-100} < 1$, so (15.6) yields
   $$
   86643 \ <\ 125000\ln 2 \ \le\ \alpha\,K_*\,\ln 2 \ <\ 3 + 1 + 1 + 80425 + 176 + 38 + 1 \ =\ 80645,
   $$
   a contradiction. Thus $|\Omega_{R, h}(b)| \le \frac{3\cdot 10^6}{\log\log R}$, proving (15.3).

2. Let $\varepsilon \in (0, \frac14)$, $L := \log(1/\varepsilon)$, and let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be divergence-free with $M := \operatorname{cost}(b)$ making $X_1(A_1)$ $\frac14$-mixed at scale $\varepsilon$. Passing to the zero-mean frame of `refs/explicit-lower-bound.tex` Lemma 1 and applying lines 292–296 of `refs/explicit-lower-bound.tex` gives $M > 5\cdot 10^{-5}$ for all $\varepsilon \in (0, \frac14)$. If $\log L \ge 1.5\cdot 10^9$ (so $\varepsilon < \frac{1}{64}$), put $N := \lceil M\rceil \ge 1$ and $R := \exp(\exp(6\cdot 10^8 N)) > \exp(\exp(20))$; by (15.3), $\omega_*(R) \le \frac{3\cdot 10^6}{6\cdot 10^8 N} = \frac{1}{200 N}$, so `refs/neon-notes.md` Theorem 7.3 (`eq. (7.6)`) gives $L - \log 32 < N\log(4 R) < \exp(7\cdot 10^8 N)$. Since $\log L \ge 1.5\cdot 10^9$ implies $L - \log 32 > \sqrt{L}$, taking logarithms yields $N > \frac{\log L}{1.4\cdot 10^9} > 1$ ($N \ge 2$), whence $M > N - 1 \ge \frac12 N > 3\cdot 10^{-10}\log L$. If $\log L < 1.5\cdot 10^9$, both inequalities in (15.4) follow immediately from $M > 5\cdot 10^{-5} > 3\cdot 10^{-14}\log\max(e, L)$ and $3\cdot 10^{-10}\log L - 1 < 0 < M$. $\square$

---

### 15.3 Universal Hardy–Littlewood Maximal Shear-Increment Bound and Diagnosis of the $\log L \to L^\theta$ Gap [PROVED]

**Proposition 15.3 (Universal 1D shear log-separation increment under arbitrary area-preserving couplings).** *Let $\widehat T : \mathbb R^2 \to \mathbb R^2$ be any measurable bijection preserving 2D Lebesgue measure with $\widehat T(\hat z + m) = \widehat T(\hat z) + m$ ($\forall\, m \in \mathbb Z^2$), let $k_q \in \mathbb Z^2\setminus\{0\}$ be primitive with $e_q := k_q^\perp / |k_q|$, let $\overline G \in C^1(\mathbb T)$ with $c_0 := |k_q|\int_{\mathbb T}|\overline G'(s)|\,ds$, and set $S(\hat z) := \hat z + \overline G(k_q\cdot\hat z)\,e_q$. Then for **every** $0 < r_{\mathrm{lo}} < r_{\mathrm{hi}} < \infty$, with $\varphi(r) := \log\frac{\min(\max(r, r_{\mathrm{lo}}), r_{\mathrm{hi}})}{r_{\mathrm{lo}}}$,*
$$
\int_{\mathbb T^2} \Big(\varphi\big(|S(\widehat T\hat z) - S(\hat z)|\big) - \varphi\big(|\widehat T\hat z - \hat z|\big)\Big)\,dz \ \le\ 12\,c_0\left(2 + \log^+\frac{1}{12 c_0}\right),
\tag{15.7}
$$
*with constants completely independent of $r_{\mathrm{lo}}, r_{\mathrm{hi}}, k_q$, and $\widehat T$. Consequently, if $\widehat X_1$ is any finite composition of $m \ge 1$ smooth arbitrary-direction shear flows (costs $c_1, \dots, c_m$, $\sum_{j=1}^m c_j = c$) interleaved with arbitrary $\mathbb Z^2$-equivariant area-preserving maps that are isometric outside collars of areas $\eta_1, \dots, \eta_m$ ($\eta_{\mathrm{tot}} := \sum_{j=1}^m \eta_j$), then $\int_{\mathbb T^2}\varphi(|w_h(1, \hat u)|)\,du \le 12 c\,\big(2 + \log(1 + \frac{m}{12 c})\big) + 2\eta_{\mathrm{tot}}\log\frac{r_{\mathrm{hi}}}{r_{\mathrm{lo}}}$.*

*Proof.* Put $w(\hat z) := \widehat T\hat z - \hat z$ and $s(\hat z) := k_q\cdot\hat z \bmod 1 \in \mathbb T$. For every $\hat z \in [0, 1)^2$, $|S(\widehat T\hat z) - S(\hat z)| \le |w(\hat z)| + |\overline G(s(\hat z) + k_q\cdot w(\hat z)) - \overline G(s(\hat z))|$, so monotonicity of $\varphi$ gives $\varphi(|S(\widehat T\hat z) - S(\hat z)|) - \varphi(|w(\hat z)|) \le \log\big(1 + \frac{|\overline G(s(\hat z) + k_q\cdot w(\hat z)) - \overline G(s(\hat z))|}{|w(\hat z)|}\big)$ (with $0$ if $w(\hat z) = 0$). Define $M_{\mathbb T} f(s) := \sup_{0 < r \le 1/2}\frac{1}{2 r}\int_{s - r}^{s + r}|f(\xi)|\,d\xi$. If $0 < |k_q\cdot w| \le \frac12$, then $|w| \ge |k_q|^{-1}|k_q\cdot w|$ gives $\frac{|\overline G(s + k_q\cdot w) - \overline G(s)|}{|w|} \le 2|k_q| M_{\mathbb T}(|\overline G'|)(s)$; if $|k_q\cdot w| > \frac12$, then $|w| > (2|k_q|)^{-1}$ and $|\overline G(s') - \overline G(s)| \le \frac12\int_{\mathbb T}|\overline G'|$ give $\frac{|\Delta\overline G|}{|w|} \le |k_q|\int_{\mathbb T}|\overline G'| \le 2|k_q| M_{\mathbb T}(|\overline G'|)(s)$ (at $r = \frac12$). Since $z \mapsto k_q\cdot z \bmod 1$ pushes 2D Lebesgue measure on $\mathbb T^2$ to 1D Lebesgue measure on $\mathbb T$, and $M_{\mathbb T} f(s) \le M_{\mathbb R}(|f|\mathbf 1_{(-1/2, 3/2)})(s)$ has $|\{s\in[0, 1) : 2|k_q| M_{\mathbb T}(|\overline G'|)(s) > \lambda\}| \le \min(1,\, \frac{3}{\lambda}\cdot 2|k_q|\cdot 2\|\overline G'\|_{L^1(\mathbb T)}) = \min(1, \frac{12 c_0}{\lambda})$, layer-cake integration yields $\int_{\mathbb T}\log(1 + 2|k_q| M_{\mathbb T}(|\overline G'|)(s))\,ds \le \int_0^\infty \frac{\min(1, 12 c_0/\lambda)}{1 + \lambda}\,d\lambda \le 12 c_0(2 + \log^+\frac{1}{12 c_0})$ (splitting at $\lambda = 12 c_0$ and $\lambda = 1$ when $12 c_0 \le 1$, and at $\lambda = 12 c_0$ when $12 c_0 > 1$), proving (15.7). Since $12 x(2 + \log^+\frac{1}{12 x}) \le h(x) := 12 x(2 + \log(1 + \frac{1}{12 x}))$ and $h''(x) = -\frac{1}{x(1 + 12 x)^2} < 0$ on $(0, \infty)$, summing $h(c_j)$ over $j = 1, \dots, m$ by Jensen's inequality ($\sum_{j=1}^m h(c_j) \le m\,h(c/m)$) and noting that at step $j$ the set of pairs with either endpoint in the $j$-th collar has measure $\le 2\eta_j$ (each contributing $\le \log\frac{r_{\mathrm{hi}}}{r_{\mathrm{lo}}}$) gives the second claim. $\square$

*Remark [HEURISTIC] (Exact diagnosis of the remaining gap from $\log L$ to $L^\theta$).* Theorem 15.2 proves $M(\varepsilon) \ge c_0\log L$ unconditionally because inside hard-boundary moving disks $\widehat D_\tau(\hat c)$, Voronoi needle tips (`refs/neon-notes.md` §5.4 item 5) force $E_{\tau, x}$ to be estimated in $L^\infty$ on $B_{\tilde\sigma}$, costing $(\sigma/\sigma')^3 \sim 8^{K_*}$ and requiring $\log J \asymp K_* \asymp \alpha^{-1}$. By contrast, **Theorem 14.2** (sharpened $\gamma$-free in **Section 16** below) evaluates velocities strictly along area-preserving pair maps $(\widehat X_t u, \widehat X_t(u + h))$ with **zero $2^{K_*}$ loss** ($J \asymp \operatorname{Poly}(1/\alpha)$); proving a universal $o(K_*)$ bound at fixed $\alpha$ on the signed monotone-shear integral upgrades $M(\varepsilon) \ge c_0\log L$ directly to a power of $L$.

---

### 15.4 Numerical Verification of Lemma 15.1, Theorem 15.2, and Proposition 15.3 [NUMERICAL]

Verified in `scripts/verify_log_L_breakthrough.c` (`clang -O2 -Wall -Wextra -Werror -lm`, zero warnings, all assertions passing):
1. **Lemma 15.1 (`test_lemma_15_1_matrix_and_cramer_identity`):** Across $8$ rotated elliptic, hyperbolic, and exact rank-1 traceless unit-Frobenius matrices ($|\det U| < \frac{1}{16}$), $|U - (\frac{s_0^2}{c_{\mathrm{mat}}}\tilde e\otimes\tilde n + (\det U) M_{\mathrm{det}})|_F \le 4.71\cdot 10^{-16}$; on sharp localized divergence-free shear sheets across $\sigma' \in \{0.04, 0.02, 0.01, 0.005\}$, $\max|\nabla\tilde f|$ blew up $485.2 \to 29667.6$ while $\max|\nabla((\det U)\tilde f)| / (\sqrt{2}|D\widetilde R|_F) \in [0.3916, 0.5262] \le 1$ held pointwise everywhere.
2. **Moving-disk Cooperman uniformity across $K_*$ (`test_equivariant_moving_disk_near_rank1_uniform_in_K`):** Across round disks, $6:1$ tilted ellipses, and nonconvex pinched domains for $K_* \in \{2, 4, 6, 8\}$ ($\delta = \varrho\,2^{-K_*}$ shrinking $64\times$), the boundary-distance integral ratio $I / \|D v\|_{L^1}$ stayed completely flat ($\{0.0114, 0.0173, 0.0183, 0.0183\}$, $\{0.0178, 0.0388, 0.0425, 0.0425\}$, $\{0.0053, 0.0088, 0.0096, 0.0096\} \ll 88$).
3. **Theorem 15.2 explicit constant audit (`test_theorem_15_2_explicit_constants`):** Across $\alpha \in \{1, 10^{-1}, 10^{-2}, 10^{-4}, 10^{-6}\}$, $\mathrm{LHS} = 86643.4 > \mathrm{RHS} = 80640.7$ with $\max\log(\text{$J$-terms}) \le -129905.6$.
4. **Proposition 15.3 (`test_prop_15_3_hl_maximal_shear_increment`):** On Neon's Proposition 7.7(3a) dyadic involution across $K_* \in \{4, 8, 12, 16\}$, the instantaneous dot-product rate grew linearly as $K_*/3 \in \{1.33333, 2.66667, 4.00000, 5.33333\}$, while the integrated $\Delta\varphi$ stayed $\le 2.27\cdot 10^{-2}$ (single jump) and saturated at $0.7031 \le 48.00$ ($2000$-jump periodic square wave).

---

## 16. $\gamma$-Free Two-Scale Spatial Signed Reduction (Upgrading Target Exponent $L^{1/52} \to L^{1/6}$) and the Projective Angle-Potential Identity on $\mathcal I_{\mathrm{sh}}^{\mathrm{mis, sgn}}(\mathcal K_*)$ (2026-11-26 21:42 EST)

Following the division of labor toward a polynomial lower bound $M(\varepsilon) \ge c\,L^\theta$ (`Section 15` having unconditionally settled $M(\varepsilon) \ge c_0\log\log(1/\varepsilon)$), we take the **signed-integral pair route** and establish three new results (**Lemma 16.1**, **Theorem 16.2**, and **Theorem 16.3**):
1. **$\gamma$-Free Two-Scale Monotone-Shear + $\tilde\phi_2$-Bounded Projection (**Lemma 16.1**):** Directly inserting Steps 3–4 of `refs/neon-notes.md` Lemma 8.2 at the coarse scale $r = \sigma$ into a signed integral loses $\frac{\sigma}{r_k} \sim 2^{K_*}$ on $\|v_{\mathrm{err}}\|_{L^1}$, whereas applying Lemma 8.2 at the fine scale $r = r_k$ puts $M_{\le 64 r_k}(|F|)$ onto $v_{\mathrm{bd}}$ and loses $K_*$ on traveling waves (`refs/neon-notes.md` Proposition 7.7(3b)). **Lemma 16.1** avoids both losses simultaneously by combining **Steps 1–2** of `refs/neon-notes.md` Lemma 8.2 at coarse scale $\sigma$ ($U = s_1\hat e\otimes\hat n + \tilde\sigma_2 s_2\hat n\otimes\hat e$, smooth $\tilde\phi_2$ with $\|s_2 f - \tilde\phi_2\|_{L^1(B_{\sigma/2})} \le 145\,\nu(1 + \log^+\frac{m}{\nu})$) with our **$4 r_k$-shifted-grid projection** (`Lemma 14.1`): because $(\hat n\otimes\hat e)\hat n = 0$ and $\hat e\cdot(\hat n\otimes\hat e) = 0$, $\tilde\phi_2$ never enters $v\cdot\hat e$ (whose monotone shear $G_Q$ depends **only on $(U, f, Q)$**, not on the ball center $\hat y_i$!), while subtracting $h_Q^{\mathrm{bd}}(z) := \tilde\sigma_2\int_{a_2}^{z\cdot\hat e}\tilde\phi_2((z\cdot\hat n)\hat n + \xi'\hat e)\,d\xi'$ on each $4 r_k\times 4 r_k$ cell cancels $\partial_{\hat e}(v\cdot\hat n)$ identically, keeps $|\nabla h_Q^{\mathrm{bd}}| < \frac{3 m}{\sigma^2}$, and leaves $|\partial_{\hat n} h_Q^{\mathrm{bd}}| \le \frac{16\sqrt{2}\,r_k m}{\sigma^3}$ whose extra $\frac{r_k}{\sigma}$ factor sums geometrically over $k \in \mathcal K_*$ ($\sum_{k\in\mathcal K_*}\frac{r_k}{\sigma} < 2 c_0$) to an **absolute constant**!
2. **Complete Elimination of $\gamma \to 0$ and Upgrade of Target Polynomial Rate from $L^{1/52}$ to $L^{1/6}$ (**Theorem 16.2**):** Furthermore, wherever $|\det U(t, x)| = s_1 s_2 \ge \frac{1}{16}$, $\frac{s_1}{s_2} \le 16$ bounds $s_1 f \le 16\tilde\phi_{2, i} + 16|s_2 f - \tilde\phi_{2, i}|$ directly via Step 2 of Lemma 8.2 (requiring neither `refs/explicit-lower-bound.tex` Lemma 4 nor any small $\gamma$!). Preserving $\bar p_i = \sup_{B_{\sigma/2}(\hat y_i)}\bar p(\cdot - \hat x) \le \Lambda_0^{0.4}\bar p(w - \hat x)$ on $B_{2\sigma}(\hat y_i)$ with $1 + \log^+ x \le 5 x^{1/10}$ reduces the block length to $K_* = \lceil\frac{2\cdot 10^6}{\alpha}\rceil$ (purely $\alpha^{-1}$!) and the band count to $J = \lceil 10^{60}\alpha^{-4}\rceil$, so $2 J K_* < 5\cdot 10^{66}\alpha^{-5}$: **proving $\mathcal I_{\mathrm{sh}}^{\mathrm{mis, sgn}}(\mathcal K_*) \le \frac12\alpha K_*\ln 2$ at $K_* = \lceil\frac{2\cdot 10^6}{\alpha}\rceil$ now immediately yields $\omega_*(R) \le 10^{14}(\log R)^{-1/5}$ and $M(\varepsilon) \ge c\,L^{1/6}$** (upgraded from $L^{1/52}$!).
3. **Exact $\mathbb{RP}^1$-Projective Angle-Potential Identity (**Theorem 16.3**):** Defining $\Lambda_{\eta_0}(w, [\hat n]) := \log\frac{|w|}{\max(\eta_0 |w|, |w\cdot\hat n|)} \in [0, \log\frac{1}{\eta_0}]$, we prove that for every vector $V_{\mathrm{sh}} \perp \hat n$, $\nabla_w\Lambda_{\eta_0}(w, [\hat n])\cdot V_{\mathrm{sh}} = \mathbf 1_{\{|w\cdot\hat n| > \eta_0 |w|\}}\frac{w\cdot V_{\mathrm{sh}}}{|w|^2}$ holds **identically** (for both signs of $V_{\mathrm{sh}}$ and invariant under $\hat n \mapsto -\hat n$). Combining this with the $\gamma$-free full-time `Theorem 13.2(1)` bound (`Theorem 16.2(2)`) closes **all** flows whose active near-rank-1 projective normal $[\hat n(t, x)] \in \mathbb{RP}^1$ switches or rotates at most $o(\alpha K_*) = o(1)$ (or $\operatorname{Poly}(\log R)$) times along $I_{\mathcal K_*}(u)$ — simultaneously allowing arbitrary Rank-2 vortices/saddles, sub-scale collars, and $M \to \infty$ temporal sign reversals (`Neon Theorem 7.8`, where $[\pm e_1] \in \mathbb{RP}^1$ has $m = 0$ projective switches!) — and isolates $m = \infty$ rapid switching of the **projective axis** $[\hat n] \in \mathbb{RP}^1$ itself (`Adversary 1`) as the single remaining obstacle.

---

### 16.1 $\gamma$-Free Two-Scale Monotone-Shear + $\tilde\phi_2$-Bounded Projection at Scale $4 r$ [PROVED]

**Lemma 16.1 ($\gamma$-free two-scale local monotone-shear + bounded-gradient projection).** *Let $\sigma > 0$, $\hat y \in \mathbb R^2$, $v \in C^\infty(\overline{B_{2\sigma}(\hat y)}; \mathbb R^2)$ satisfy $\operatorname{div} v \equiv 0$, and $U \in \mathbb R^{2\times 2}$ satisfy $\operatorname{tr} U = 0$ and $|U|_F = 1$ (with no lower bound on $|\det U|$). Put $f(z) := \langle D v(z), U\rangle_+ \ge 0$, $E(z) := D v(z) - f(z) U$, $m := \int_{B_{2\sigma}(\hat y)} |D v|_F$, and $\nu := \int_{B_{2\sigma}(\hat y)} |E|_F \le m$.*
1. *(Coarse-scale $SO(2)$ normal form and $\tilde\phi_2$ harmonic extraction)* *Depending **only on $U$**, there exist orthonormal unit vectors $\hat e, \hat n \in \mathbb S^1$ ($\hat e \perp \hat n$), $s_1 \ge s_2 \ge 0$ ($s_1^2 + s_2^2 = 1$, $s_1 \ge 2^{-1/2}$, $|\det U| = s_1 s_2$), and $\tilde\sigma_2 \in \{\pm 1\}$ such that $U = s_1\,\hat e\otimes\hat n + \tilde\sigma_2 s_2\,\hat n\otimes\hat e$. Moreover, on $B_\sigma(\hat y)$ there exists $\tilde\phi_2 \in C^\infty(B_\sigma(\hat y); \mathbb R)$ with $\|\tilde\phi_2\|_{L^\infty(B_\sigma(\hat y))} \le \frac{2 m}{\sigma^2}$ and $\|\nabla\tilde\phi_2\|_{L^\infty(B_\sigma(\hat y))} \le \frac{4\sqrt{2}\,m}{\sigma^3}$ such that $\widehat E(z) := D v(z) - s_1 f(z)\,\hat e\otimes\hat n - \tilde\sigma_2\tilde\phi_2(z)\,\hat n\otimes\hat e$ satisfies*
   $$
   \int_{B_{\sigma/2}(\hat y)} \big|\widehat E(z)\big|_F\,dz \ \le\ 146\,\nu\left(1 + \log^+\frac{m}{\nu}\right)
   \tag{16.1}
   $$
   *(interpreted as $0$ when $\nu = 0$).*
2. *(Fine-scale $4 r$-grid projection without $2^{K_*}$ or $\gamma^{-1}$ loss)* *Fix any $0 < r \le \frac{\sigma}{32}$. Let $\Omega_r := [0, 4 r)\hat n + [0, 4 r)\hat e$ ($|\Omega_r| = 16 r^2$), and for each $\omega = \omega_1\hat n + \omega_2\hat e \in \Omega_r$ and $m_{\mathrm{gr}} = (m_1, m_2) \in \mathbb Z^2$ with $Q = Q_{m_{\mathrm{gr}}, \omega} := \{z\in\mathbb R^2 : z\cdot\hat n \in [a_1, a_1 + 4 r),\ z\cdot\hat e \in [a_2, a_2 + 4 r)\} \subset B_{\sigma/2}(\hat y)$ ($a_j := \omega_j + 4 r m_j$), define*
   $$
   G_Q(\tau) \ :=\ \int_{a_1}^\tau \left(\frac{s_1}{4 r}\int_{a_2}^{a_2 + 4 r} f(\tau'\hat n + \xi\hat e)\,d\xi\right) d\tau' \quad (G'_Q \ge 0), \qquad
   h_Q^{\mathrm{bd}}(z) \ :=\ \tilde\sigma_2\int_{a_2}^{z\cdot\hat e} \tilde\phi_2\big((z\cdot\hat n)\hat n + \xi'\hat e\big)\,d\xi'.
   \tag{16.2}
   $$
   *Note that $G_Q$ depends **only on $(U, f, Q)$** (and is independent of $\hat y$ and $\tilde\phi_2$). Then on $Q$, $|\nabla h_Q^{\mathrm{bd}}(z)| < \frac{3 m}{\sigma^2}$, and there exists a constant vector $c_Q \in \mathbb R^2$ such that $v_Q^{\mathrm{mod}}(z) := c_Q + G_Q(z\cdot\hat n)\,\hat e + h_Q^{\mathrm{bd}}(z)\,\hat n$ satisfies*
   $$
   \int_Q \big|v(z) - v_Q^{\mathrm{mod}}(z)\big|\,dz \ <\ 14\,r\int_Q \big|\widehat E(\zeta)\big|_F\,d\zeta \ +\ 91\,\frac{r^2 m}{\sigma^3}\,|Q| \qquad \big(|Q| = 16 r^2\big).
   \tag{16.3}
   $$
   *Consequently, for every $\hat z_0, \hat z'_0 \in \mathbb R^2$ with $|\hat z'_0 - \hat z_0| < r$ whose common cells $Q_\omega(\hat z_0)$ ($\omega \in \Omega_{\mathrm{same}}(\hat z_0, \hat z'_0)$) all lie in $B_{\sigma/2}(\hat y)$, defining $\Delta_{\mathrm{sh}}^{(U, r)}[v](\hat z_0, \hat z'_0) := \big(\fint_{\Omega_{\mathrm{same}}(\hat z_0, \hat z'_0)}(G_{Q_\omega(\hat z_0)}(\hat z'_0\cdot\hat n) - G_{Q_\omega(\hat z_0)}(\hat z_0\cdot\hat n))\,d\omega\big)\hat e$ and $\Delta_{\mathrm{bd}}^{(\hat y, U, r)}[v](\hat z_0, \hat z'_0) := \big(\fint_{\Omega_{\mathrm{same}}(\hat z_0, \hat z'_0)}(h_{Q_\omega(\hat z_0)}^{\mathrm{bd}}(\hat z'_0) - h_{Q_\omega(\hat z_0)}^{\mathrm{bd}}(\hat z_0))\,d\omega\big)\hat n$, one has $|\Delta_{\mathrm{bd}}^{(\hat y, U, r)}[v](\hat z_0, \hat z'_0)| \le \frac{3 m}{\sigma^2}|\hat z'_0 - \hat z_0|$ and*
   $$
   \Big|\big(v(\hat z'_0) - v(\hat z_0)\big) - \Delta_{\mathrm{sh}}^{(U, r)}[v](\hat z_0, \hat z'_0) - \Delta_{\mathrm{bd}}^{(\hat y, U, r)}[v](\hat z_0, \hat z'_0)\Big|
   \ \le\ \frac{1}{9 r^2}\int_{\Omega_{\mathrm{same}}(\hat z_0, \hat z'_0)}\Big(\big|v(\hat z_0) - v_{Q_\omega(\hat z_0)}^{\mathrm{mod}}(\hat z_0)\big| + \big|v(\hat z'_0) - v_{Q_\omega(\hat z_0)}^{\mathrm{mod}}(\hat z'_0)\big|\Big)\,d\omega.
   \tag{16.4}
   $$

*Proof.*
1. By Step 1 of `refs/neon-notes.md` Lemma 8.2 (`lines 2484–2487`), there exist $O = [e, n] \in SO(2)$ ($n = e^\perp$), $s_1 \ge s_2 \ge 0$ ($s_1^2 + s_2^2 = 1$, $s_1 \ge 2^{-1/2}$), and $\sigma_1, \sigma_2 \in \{\pm 1\}$ (all determined canonically by $U$ alone) such that $U = \sigma_1 s_1\,e\otimes n + \sigma_2 s_2\,n\otimes e$; setting $\hat e := \sigma_1 e$, $\hat n := n$, and $\tilde\sigma_2 := \sigma_1\sigma_2 \in \{\pm 1\}$ gives $U = s_1\,\hat e\otimes\hat n + \tilde\sigma_2 s_2\,\hat n\otimes\hat e$ and $|\det U| = s_1 s_2$. Applying Step 2 of `refs/neon-notes.md` Lemma 8.2 (`lines 2494–2523`, with radius $\sigma$ in place of $r$) to $v$ on $B_{2\sigma}(\hat y)$ and pulling $\phi_2(x_1, x_2)$ back to $\tilde\phi_2(z) := \phi_2((z - \hat y)\cdot e, (z - \hat y)\cdot n) \in C^\infty(B_\sigma(\hat y))$ yields $\|\tilde\phi_2\|_{L^\infty(B_\sigma(\hat y))} \le \frac{2 m}{\sigma^2}$, $|\nabla\tilde\phi_2| = \sqrt{(\partial_1\phi_2)^2 + (\partial_2\phi_2)^2} \le \frac{4\sqrt{2}\,m}{\sigma^3}$ on $B_\sigma(\hat y)$, and $\int_{B_{\sigma/2}(\hat y)} |s_2 f - \tilde\phi_2| \le 145\,\nu(1 + \log^+\frac{m}{\nu})$. Since $\widehat E = E + \tilde\sigma_2(s_2 f - \tilde\phi_2)\,\hat n\otimes\hat e$ has $|\widehat E|_F \le |E|_F + |s_2 f - \tilde\phi_2|$ and $\int_{B_{\sigma/2}(\hat y)}|E|_F \le \nu$, (16.1) follows.
2. Fix $Q = Q_{m_{\mathrm{gr}}, \omega} \subset B_{\sigma/2}(\hat y)$ ($\tau := z\cdot\hat n \in [a_1, a_1 + 4 r)$, $\xi := z\cdot\hat e \in [a_2, a_2 + 4 r)$, $r \le \frac{\sigma}{32}$). On $Q$, $|\partial_\xi h_Q^{\mathrm{bd}}(z)| = |\tilde\phi_2(z)| \le \frac{2 m}{\sigma^2}$ and $|\partial_\tau h_Q^{\mathrm{bd}}(z)| = |\int_{a_2}^\xi (\hat n\cdot\nabla\tilde\phi_2)(\tau\hat n + \xi'\hat e)\,d\xi'| \le 4 r\cdot\frac{4\sqrt{2}\,m}{\sigma^3} = \frac{16\sqrt{2}\,r m}{\sigma^3} \le \frac{\sqrt{2}\,m}{2\sigma^2}$, so $|\nabla h_Q^{\mathrm{bd}}(z)| \le \sqrt{4 + \frac12}\,\frac{m}{\sigma^2} < \frac{3 m}{\sigma^2}$ (giving $|\Delta_{\mathrm{bd}}^{(\hat y, U, r)}[v](\hat z_0, \hat z'_0)| \le \frac{3 m}{\sigma^2}|\hat z'_0 - \hat z_0|$ by convexity of $Q$). Put $\widetilde G_Q(\tau) := \frac{1}{4 r}\int_{a_2}^{a_2 + 4 r}(v(\tau\hat n + \xi\hat e)\cdot\hat e)\,d\xi$, $\tilde h(z) := v(z)\cdot\hat n - h_Q^{\mathrm{bd}}(z)$, and $c_Q := \widetilde G_Q(a_1)\,\hat e + (\fint_Q \tilde h)\,\hat n$:
   - *Component along $\hat e$:* Since $\hat e\cdot(D v\,\hat n) = s_1 f + \hat e\cdot(\widehat E\,\hat n)$ and $\hat e\cdot(D v\,\hat e) = \hat e\cdot(\widehat E\,\hat e)$ (as $\hat e\cdot\hat n = 0$), the proof of Lemma 14.1 (`lines 1656–1657`) gives $\int_Q |v(z)\cdot\hat e - \widetilde G_Q(a_1) - G_Q(z\cdot\hat n)|\,dz \le 8 r\int_Q |\widehat E(\zeta)|_F\,d\zeta$.
   - *Component along $\hat n$:* Since $\partial_\xi(v\cdot\hat n) = \hat n\cdot(D v\,\hat e) = \tilde\sigma_2\tilde\phi_2 + \hat n\cdot(\widehat E\,\hat e)$, subtracting $\partial_\xi h_Q^{\mathrm{bd}} = \tilde\sigma_2\tilde\phi_2$ cancels $\tilde\sigma_2\tilde\phi_2$ identically, leaving $|\partial_\xi\tilde h| = |\hat n\cdot(\widehat E\,\hat e)|$ and $|\partial_\tau\tilde h| \le |\hat n\cdot(\widehat E\,\hat n)| + |\partial_\tau h_Q^{\mathrm{bd}}| \le |\hat n\cdot(\widehat E\,\hat n)| + \frac{16\sqrt{2}\,r m}{\sigma^3}$. Using $|\hat n\cdot(\widehat E\,\hat e)| + |\hat n\cdot(\widehat E\,\hat n)| \le \sqrt{2}\,|\widehat E|_F$ and $\int_Q |\tilde h - \fint_Q \tilde h| \le 4 r\int_Q(|\partial_\tau\tilde h| + |\partial_\xi\tilde h|)$ yields $\int_Q |\tilde h - \fint_Q\tilde h|\,dz \le 4\sqrt{2}\,r\int_Q |\widehat E|_F + 64\sqrt{2}\,\frac{r^2 m}{\sigma^3}|Q|$.
   Combining $8 + 4\sqrt{2} < 14$ and $64\sqrt{2} < 91$ gives (16.3), and averaging over $\omega \in \Omega_{\mathrm{same}}(\hat z_0, \hat z'_0)$ ($|\Omega_{\mathrm{same}}| > 9 r^2$ by Lemma 14.1(1)) proves (16.4). $\square$

---

### 16.2 $\gamma$-Free Spatial-Only Signed Reduction and Upgrade of Target Polynomial Rate to $L^{1/6}$ [PROVED]

For any $(t, x)$ with $\bar F(t, x) \ne 0$, let $U(t, x) := \bar F(t, x)/|\bar F(t, x)|_F$ and let $(\hat e(t, x), \hat n(t, x), s_1(t, x), s_2(t, x), \tilde\sigma_2(t, x))$ be the canonical Borel-measurable normal form of Lemma 16.1(1). Put $Z_{\mathrm{r1}, 1/16}(t) := \{x\in\mathbb T^2 : \bar F(t, x)\ne 0,\ |\det U(t, x)| < \frac{1}{16}\}$.

**Theorem 16.2 ($\gamma$-free global signed reduction, full-time non-misaligned control, and $L^{1/6}$ target upgrade).** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$ and $\operatorname{cost}(b) = c \in (0, 1]$, let $R \ge 2^{40}$, let $0 < |h| < \frac{8}{R}\sqrt{\frac{\log R}{\log\log R}}$, and set $\alpha := |\Omega_{R, h}(b)|$, $R_1 := \lfloor\sqrt{R}\rfloor \ge 2^{20}$, $K_1 := \lfloor\log_2 R_1\rfloor$, and $r_k := 2^k |h|$ ($0 \le k \le K_1$).*
1. *(General $\gamma$-free global signed inequality)* *Let $\eta_0 \in (0, 1]$, $\Lambda_0 \ge e^{100}$, $\beta := 2(\log\Lambda_0)^{1/2} \ge 20$, $c_0 := \frac{1}{30\beta} \le \frac{1}{600} < \frac{1}{32}$, $M_0 \ge 2$, $m_{\mathrm{pad}} := \lceil\log_2(M_0/c_0)\rceil + 1$, $m_{\mathrm{top}} := \lceil\log_2(\frac{250(\beta + 4)}{c_0})\rceil$, and integers $K_* \ge 1, J \ge 1$ satisfy $K_1 \ge m_{\mathrm{top}} + J(K_* + m_{\mathrm{pad}})$. Then there exist $0 < \sigma' \le \frac12\sigma \le \frac{1}{4000(\beta + 4)}$ with $\mathcal M_{\mathrm{sp}}(\sigma') - \mathcal M_{\mathrm{sp}}(\sigma) \le \frac{c}{J}$ and a block $\mathcal K_* \subset \{1, \dots, K_1\}$ of $|\mathcal K_*| = K_*$ consecutive indices ($\sigma' = r_{\mathrm{lo}}/M_0$, $\sigma = r_{\mathrm{hi}}/c_0$, $r_{\mathrm{lo}} := r_{\min\mathcal K_* - 1}$, $r_{\mathrm{hi}} := r_{\max\mathcal K_*} = 2^{K_*} r_{\mathrm{lo}}$) such that, with $\varphi_{\mathcal K_*}(s) := \log\frac{\min(\max(s, r_{\mathrm{lo}}), r_{\mathrm{hi}})}{r_{\mathrm{lo}}}$,*
   $$
   \alpha\,K_*\,\ln 2 \ \le\ \int_{\mathbb T^2} \varphi_{\mathcal K_*}\big(|w_h(1, \hat u)|\big)\,du \ \le\ c\,\mathcal B_{\text{no-}\gamma} \ +\ \mathcal I_{\mathrm{sh}}^{\mathrm{mis, sgn}}(\mathcal K_*),
   \tag{16.5}
   $$
   *where*
   $$
   \mathcal B_{\text{no-}\gamma} \ :=\ \frac{8}{M_0} + \frac{16 K_*}{\Lambda_0} + \frac{64 K_*}{J} + 66000 + \frac{4\cdot 10^8 K_*\,\Lambda_0^{0.4}}{J^{9/20}} + 29\,\eta_0 K_*,
   \tag{16.6}
   $$
   *and (writing $\hat z_0(u) \in B_{\beta\sigma}(\hat x)$ for the unique lift of $X_t u$ near a lift $\hat x$ of $x$, and $\hat z'_0(u) := \hat z_0(u) + w_h(t, \hat u)$)*
   $$
   \mathcal I_{\mathrm{sh}}^{\mathrm{mis, sgn}}(\mathcal K_*)
   \ :=\ \int_0^1 \int_{Z_{\mathrm{r1}, 1/16}(t)} \sum_{k\in\mathcal K_*} \int_{\{u\in\mathbb T^2 : r_{k-1}\le |w_h(t,\hat u)| < r_k,\ d(x, X_t u)\le\beta\sigma,\ |w_h(t,\hat u)\cdot\hat n(t,x)| > \eta_0 |w_h(t,\hat u)|\}} \bar p(X_t u - x)\,\frac{w_h(t, \hat u)\cdot\Delta_{\mathrm{sh}}^{(U(t, x), r_k)}[b_{\sigma'}(t)](\hat z_0(u), \hat z'_0(u))}{|w_h(t, \hat u)|^2}\,du\,dx\,dt.
   \tag{16.7}
   $$
2. *($\gamma$-free full-time non-misaligned trajectory bound across $T_{\mathcal K_*}(u)$)* *On $T_{\mathcal K_*}(u) := \{t\in[0, 1] : r_{\mathrm{lo}} \le |w_h(t, \hat u)| < r_{\mathrm{hi}}\}$ (with unique $k(t, u) \in \mathcal K_*$ satisfying $r_{k-1} \le |w_h(t, \hat u)| < r_k$), decomposing $\dot w_h(t, \hat u) = b(t, \widehat X_t(\hat u + h)) - b(t, \widehat X_t u) = V_u^{\mathrm{good}}(t) + V_u^{\mathrm{mis, sh}}(t)$ where $V_u^{\mathrm{mis, sh}}(t) := \int_{\{x\in Z_{\mathrm{r1}, 1/16}(t) : d(x, X_t u)\le\beta\sigma,\ |w_h(t,\hat u)\cdot\hat n(t,x)| > \eta_0 |w_h(t,\hat u)|\}} \bar p(X_t u - x)\,\Delta_{\mathrm{sh}}^{(U(t,x), r_{k(t,u)})}[b_{\sigma'}(t)](\hat z_0(u), \hat z'_0(u))\,dx$, one has*
   $$
   \int_{\mathbb T^2} \int_{T_{\mathcal K_*}(u)} \frac{\big|V_u^{\mathrm{good}}(t)\big|}{|w_h(t, \hat u)|}\,dt\,du \ \le\ c\,\mathcal B_{\text{no-}\gamma}.
   \tag{16.8}
   $$
3. *(Polynomial-rate specialization: $L^{1/52} \to L^{1/6}$)* *Choosing $M_0 = \frac{200}{\alpha}$, $\eta_0 = 10^{-3}\alpha$, $K_* = \lceil\frac{2\cdot 10^6}{\alpha}\rceil$, $\Lambda_0 = \max(e^{100}, \frac{400 K_*}{\alpha})$, and $J = \lceil 10^{60}\alpha^{-4}\rceil$ gives $c\,\mathcal B_{\text{no-}\gamma} < 0.25\,\alpha K_* < (\ln 2 - \frac12\ln 2)\alpha K_*$ for all $\alpha \in (0, 1]$ and $c \le 1$, while $m_{\mathrm{top}} + J(K_* + m_{\mathrm{pad}}) < 5\cdot 10^{66}\alpha^{-5}$. Consequently, for $\alpha \ge 10^{14}(\log R)^{-1/5}$ and $R \ge 2^{10^{70}}$, (16.5) forces $\mathcal I_{\mathrm{sh}}^{\mathrm{mis, sgn}}(\mathcal K_*) > \frac12\alpha K_*\ln 2$; hence proving $\mathcal I_{\mathrm{sh}}^{\mathrm{mis, sgn}}(\mathcal K_*) \le \frac12\alpha K_*\ln 2$ at $K_* = \lceil\frac{2\cdot 10^6}{\alpha}\rceil$ for unit-cost flows immediately implies $\omega_*(R) \le 10^{14}(\log R)^{-1/5}$ and (by `refs/neon-notes.md` Theorem 7.3(3)) **$M(\varepsilon) \ge c_1\,L^{1/6}$**.*

*Proof.*
1 & 2. Scale selection is identical to Theorem 12.2(1) (`line 1516`), with $m_{\mathrm{top}} = \lceil\log_2(\frac{250(\beta + 4)}{c_0})\rceil$ giving $\hat\sigma := (\beta + 4)\sigma \le \frac{1}{2000} < 10^{-3}$. Clearly $\int_{\mathbb T^2}\int_{T_{\mathcal K_*}(u)} \frac{|V_u^{\mathrm{good}}(t)|}{|w_h(t, \hat u)|}\,dt\,du$ dominates the difference between $\int_{\mathbb T^2}\varphi_{\mathcal K_*}(|w_h(1, \hat u)|)\,du$ and $\mathcal I_{\mathrm{sh}}^{\mathrm{mis, sgn}}(\mathcal K_*)$, so proving (16.8) simultaneously proves (16.5). Exactly as in Theorem 12.2(1) and Theorem 14.2(1), the sub-$\sigma'$ error $b - b_{\sigma'}$, the Gaussian tail $d(x, X_t u) > \beta\sigma$, and $Z_{\mathrm{zero}}(t) = \{\bar F(t, \cdot) = 0\}$ contribute at most $(\frac{8}{M_0} + \frac{16 K_*}{\Lambda_0} + \frac{64 K_*}{J}) c$.

   Now fix any $(t, x)$ with $\bar F(t, x) \ne 0$ and lift $x$ to $\hat x \in \mathbb R^2$. Let $\{\hat y_i\}_{i=1}^{N_{\mathrm{cov}}}$ be the points of $\hat x + \frac{\sigma}{4}\mathbb Z^2$ whose half-open square $S_i := \hat y_i + [-\frac{\sigma}{8}, \frac{\sigma}{8})^2$ meets $B_{(\beta + 1)\sigma}(\hat x)$. Then $\{B_{\beta\sigma}(\hat x)\cap S_i\}_{i=1}^{N_{\mathrm{cov}}}$ partitions $B_{\beta\sigma}(\hat x)$, every $z \in S_i$ has $|z - \hat y_i| \le \frac{\sqrt{2}}{8}\sigma < 0.18\sigma$, every $B_{2\sigma}(\hat y_i) \subset B_{\hat\sigma}(\hat x)$ (which embeds isometrically in $\mathbb T^2$ since $\hat\sigma < 10^{-3}$), and disjointness of $S_i$ inside balls gives pointwise overlaps $\sum_{i=1}^{N_{\mathrm{cov}}}\mathbf 1_{B_{\sigma/2}(\hat y_i)} \le 16\pi(0.5 + 0.18)^2 < 24$ and $\sum_{i=1}^{N_{\mathrm{cov}}}\mathbf 1_{B_{2\sigma}(\hat y_i)} \le 16\pi(2 + 0.18)^2 < 240$. Apply Lemma 16.1 to the $\mathbb Z^2$-periodic lift of $b_{\sigma'}(t, \cdot)$ on each $B_{2\sigma}(\hat y_i)$ with $U = U(t, x)$ ($m_i := \int_{B_{2\sigma}(\hat y_i)}|F(t, w)|_F\,dw$, $\nu_i := \int_{B_{2\sigma}(\hat y_i)}|E_{t, x}(w)|_F\,dw$). For any $\hat z_0 \in B_{\beta\sigma}(\hat x)\cap S_i$, $|\hat z'_0 - \hat z_0| < r_k \le c_0\sigma < \frac{\sigma}{32}$, and $\omega \in \Omega_{\mathrm{same}}(\hat z_0, \hat z'_0)$, every $\zeta \in Q_\omega(\hat z_0)$ satisfies $|\zeta - \hat y_i| \le 4\sqrt{2}\,r_k + |\hat z_0 - \hat y_i| \le \frac{\sqrt{2}}{4}\sigma < \frac{\sigma}{2}$, so $Q_\omega(\hat z_0) \subset B_{\sigma/2}(\hat y_i)$ and $\bar p(\hat z_0 - \hat x) \le 4\,\bar p(\zeta - \hat x)$.
   - *Pointwise $\Phi_\sigma^{\mathrm{per}}$ control of $\frac{m_i}{\sigma^2}$:* For any $z \in B_{\sigma/2}(\hat y_i)$ and $w \in B_{2\sigma}(\hat y_i)$, $|z - w| < 2.5\sigma$, so $\Phi_\sigma^{\mathrm{per}}(z - w) \ge \Phi_\sigma(z - w) = \frac{1}{\pi\sigma^2(1 + |z - w|^2/\sigma^2)^2} > \frac{1}{53\pi\sigma^2}$ (and for $z \in S_i$, $|z - w| < 2.18\sigma$ gives $> \frac{1}{35\pi\sigma^2}$). Since $8\sigma'^2/\sigma^2 < 10^{-5} < \ln 2$, `refs/neon-notes.md` Lemma 6.1(2b) gives $(|F(t)|_F *_x \Phi_\sigma^{\mathrm{per}})(z) \le 2(|D_x b(t)|_F *_x \Phi_\sigma^{\mathrm{per}})(z)$, whence $\frac{m_i}{\sigma^2} < 220(|D_x b(t)|_F *_x \Phi_\sigma^{\mathrm{per}})(z)$ on $S_i$ and $\frac{m_i}{\sigma^2} < 335(|D_x b(t)|_F *_x \Phi_\sigma^{\mathrm{per}})(z)$ on $B_{\sigma/2}(\hat y_i)$ (**independent of $x, i, \beta, K_*$**).
   - *Bounded part $\Delta_{\mathrm{bd}}^{(\hat y_i, U, r_k)}$:* Pointwise $|\Delta_{\mathrm{bd}}|/|w_h| \le \frac{3 m_i}{\sigma^2} < 660(|D_x b(t)|_F *_x \Phi_\sigma^{\mathrm{per}})(X_t u)$ on $S_i$. Summing over $i$ and $k \in \mathcal K_*$ ($\sum_{k\in\mathcal K_*}\mathbf 1_{[r_{k-1}, r_k)}(|w_h|) \le 1$) and integrating $x$ out first ($\int_{\mathbb T^2}\bar p(X_t u - x)\,dx = 1$) then $u \in \mathbb T^2$ gives $\le 660\,c$.
   - *Cell projection error (16.3)–(16.4):* On $\{u\in\mathbb T^2 : \hat z_0(u) \in B_{\beta\sigma}(\hat x)\cap S_i,\ r_{k-1}\le |w_h(t, \hat u)| < r_k\}$, both $u \mapsto \hat z_0(u)$ and $u \mapsto \hat z'_0(u)$ (which projects mod $\mathbb Z^2$ to the area-preserving bijection $X_t(u + h)$) are area-preserving embeddings into $B_{\sigma/2}(\hat y_i)$. In (16.3), the $91\frac{r_k^2 m_i}{\sigma^3}|Q| = 91\frac{r_k^2}{\sigma}\int_Q\frac{m_i}{\sigma^2}\,dz$ term contributes at scale $k$ at most $\frac{16 r_k^2}{9 r_k^2}\cdot\frac{2}{r_k}\cdot 2\cdot 4\cdot 91\frac{r_k^2}{\sigma}\cdot 24\cdot 335\,c < 2.1\cdot 10^7\frac{r_k}{\sigma}\,c$, which sums over $k \in \mathcal K_*$ ($\sum_{k\in\mathcal K_*}\frac{r_k}{\sigma} < 2 c_0 \le \frac{1}{300}$ as $\beta \ge 20$) to $< 58000\,c$. For the $14 r_k\int_Q |\widehat E_{t, x, i}|_F$ term, put $\bar p_i := \sup_{\zeta\in B_{\sigma/2}(\hat y_i)}\bar p(\zeta - \hat x)$. For any $\zeta \in B_{\sigma/2}(\hat y_i)$ and $w \in B_{2\sigma}(\hat y_i)$, $|\zeta - w| \le 2.5\sigma$ and $|\zeta - \hat x| \le (\beta + 2)\sigma$, so $|w - \hat x|^2 - |\zeta - \hat x|^2 \le (5\beta + 16.25)\sigma^2$; since $G_{s_0} \le \bar p \le 2 G_{s_0}$ on $B_{\hat\sigma}(0)$ and $4 s_0 \ge 3\sigma^2$, $\frac{\bar p_i}{\bar p(w - \hat x)} \le 2\exp(\frac{5\beta + 16.25}{3}) < \Lambda_0^{0.4}$ (as $\frac{5\beta + 16.25}{3} + \ln 2 \le 39.45 < 40 = 0.4\log\Lambda_0$ at $\beta = 20$, with derivative $0.4 - \frac{5}{3\sqrt{\log\Lambda_0}} > 0$ for $\log\Lambda_0 \ge 100$). Using (16.1) and $1 + \log^+ x \le (1 + \frac{10}{e}) x^{1/10} < 5 x^{1/10}$ ($x \ge 1$), we get $\bar p_i\int_{B_{\sigma/2}(\hat y_i)}|\widehat E_{t, x, i}|_F \le 730\,(\bar p_i\nu_i)^{9/10}(\bar p_i m_i)^{1/10}$, where $\sum_{i=1}^{N_{\mathrm{cov}}}\bar p_i\nu_i \le 240\Lambda_0^{0.4}(|E_{t, x}|_F *_x \bar p)(x)$ and $\sum_{i=1}^{N_{\mathrm{cov}}}\bar p_i m_i \le 240\Lambda_0^{0.4}(|F(t)|_F *_x \bar p)(x)$. Multiplying by $\frac{16}{9}\cdot\frac{2}{r_k}\cdot 2\cdot 4\cdot 14 r_k < 400$, summing over $k \in \mathcal K_*$, and applying Hölder's inequality with exponents $(\frac{10}{9}, 10)$ over $(t, x, i)$ gives $< 400 K_*\cdot 730\cdot 240\Lambda_0^{0.4}(\frac{\sqrt{2}\,c}{\sqrt{J}})^{9/10} c^{1/10} < 10^8\frac{K_*\Lambda_0^{0.4}}{J^{9/20}}\,c$.
   - *Absorbing $\{|\det U(t, x)| \ge \frac{1}{16}\}$ without $\gamma$:* Whenever $|\det U(t, x)| = s_1 s_2 \ge \frac{1}{16}$, $s_1 \le 1$ gives $s_2 \ge \frac{1}{16}$ and $\frac{s_1}{s_2} \le 16$, so $s_1 f_{t, x} \le 16|\tilde\phi_{2, i}| + 16|s_2 f_{t, x} - \tilde\phi_{2, i}| \le \frac{32 m_i}{\sigma^2} + 16|\widehat E_{t, x, i}|_F$. Hence on $Q = Q_\omega(\hat z_0) \subset B_{\sigma/2}(\hat y_i)$, $|G_Q(\hat z'_0\cdot\hat n) - G_Q(\hat z_0\cdot\hat n)| \le \frac{32 m_i}{\sigma^2}|w_h| + \frac{4}{r_k}\int_Q |\widehat E_{t, x, i}|_F$ (integrating over $\hat z_0 \in Q$ to $\frac{32 m_i}{\sigma^2}|w_h||Q| + 64 r_k\int_Q |\widehat E_{t, x, i}|_F$). By the identical $\Phi_\sigma^{\mathrm{per}}$ and $\bar p_i$ estimates, this contributes $< 32\cdot 220\,c + 911 K_*\cdot 2.4\cdot 10^5\frac{\Lambda_0^{0.4}}{J^{9/20}}\,c < 7040\,c + 2.3\cdot 10^8\frac{K_*\Lambda_0^{0.4}}{J^{9/20}}\,c$ (noting $660 + 58000 + 7040 = 65700 < 66000$ and $(1 + 2.3)\cdot 10^8 < 4\cdot 10^8$).
   - *Aligned subset $|w_h(t, \hat u)\cdot\hat n(t, x)| \le \eta_0 |w_h(t, \hat u)|$ on $Z_{\mathrm{r1}, 1/16}(t)$:* Since $|w_h\cdot\hat n| < \eta_0 r_k$, on each cell $Q = Q_{m_{\mathrm{gr}}, \omega}$ we have $\int_Q |G_Q(\hat z'_0\cdot\hat n) - G_Q(\hat z_0\cdot\hat n)|\,d\hat z_0 \le 4 r_k\cdot 2\eta_0 r_k\int_{a_1}^{a_1 + 4 r_k} G'_Q(\tau')\,d\tau' \le 2\eta_0 r_k\int_Q |F(t, \zeta)|_F\,d\zeta$. Multiplying by $\frac{16}{9}\cdot\frac{2}{r_k}\cdot 4 < 29$ and summing over $k \in \mathcal K_*$ contributes $< 29\eta_0 K_* c$. Combining all pieces proves (16.8) and (16.5).
3. Under the stated specialization ($c \le 1$), $\frac{8}{M_0} = 0.04\alpha$, $\frac{16 K_*}{\Lambda_0} \le 0.04\alpha$, $66000 \le 0.033\alpha K_*$, $29\eta_0 K_* = 0.029\alpha K_*$, and $J^{9/20} \ge 10^{27}\alpha^{-1.8}$ while $\Lambda_0^{0.4} = \max(e^{40}, (\frac{400 K_*}{\alpha})^{0.4}) < \max(2.4\cdot 10^{17}, 4000\alpha^{-0.8})$, so $\frac{4\cdot 10^8 K_*\Lambda_0^{0.4}}{J^{9/20}} < 0.095\alpha K_*$ and $\mathcal B_{\text{no-}\gamma} < 0.25\alpha K_* < (\ln 2 - \frac12\ln 2)\alpha K_*$. Finally, $m_{\mathrm{pad}} + m_{\mathrm{top}} < \frac{60}{\alpha} \ll K_*$, so $m_{\mathrm{top}} + J(K_* + m_{\mathrm{pad}}) < 2 J K_* < 5\cdot 10^{66}\alpha^{-5} \le K_1$ for $\alpha \ge 10^{14}(\log R)^{-1/5}$ and $R \ge 2^{10^{70}}$. $\square$

---

### 16.3 Exact $\mathbb{RP}^1$-Projective Angle-Potential Identity on $\mathcal I_{\mathrm{sh}}^{\mathrm{mis, sgn}}(\mathcal K_*)$ [PROVED]

For $\eta_0 \in (0, 1)$, $w \in \mathbb R^2\setminus\{0\}$, and any projective line $[\hat n] = \{\pm\hat n\} \in \mathbb{RP}^1$ ($\hat n \in \mathbb S^1$), define the bounded scale-invariant **projective angle potential**
$$
\Lambda_{\eta_0}\big(w, [\hat n]\big) \ :=\ \log\frac{|w|}{\max\big(\eta_0 |w|,\, |w\cdot\hat n|\big)} \ \in\ \left[0,\, \log\frac{1}{\eta_0}\right].
\tag{16.9}
$$

**Theorem 16.3 (Exact projective angle-potential identity and closure under bounded/sub-exponential projective switching).**
1. *(Exact trajectory identity with temporal sign-reversal immunity)* *Let $[a, b] \subset \mathbb R$, let $w \in C^1([a, b]; \mathbb R^2\setminus\{0\})$, and let $[\hat n] : [a, b] \to \mathbb{RP}^1$ admit piecewise-$W^{1,1}$ unit-vector lifts on $m + 1$ subintervals partitioning $[a, b]$ ($m \ge 0$ projective jumps, with smooth angular variation $\Theta_{\mathrm{tot}} := \sum_{\ell=0}^m \int_{a_\ell}^{b_\ell}|\dot{\hat n}(t)|\,dt$). Decompose $\dot w(t) = V_{\mathrm{sh}}(t) + V_{\mathrm{rem}}(t)$ where $V_{\mathrm{sh}}(t)\cdot\hat n(t) = 0$ for a.e. $t \in [a, b]$ (allowing arbitrary measurable sign oscillations of $V_{\mathrm{sh}}(t)$!). On each smooth subinterval $[a_\ell, b_\ell]$, $\Lambda_{\eta_0}(w(t), [\hat n(t)]) \in W^{1,1}([a_\ell, b_\ell])$ satisfies for a.e. $t \in [a_\ell, b_\ell]$:*
   $$
   \mathbf 1_{\{|w(t)\cdot\hat n(t)| > \eta_0 |w(t)|\}}\,\frac{w(t)\cdot V_{\mathrm{sh}}(t)}{|w(t)|^2}
   \ =\ \frac{d}{dt}\Lambda_{\eta_0}\big(w(t), [\hat n(t)]\big) \ +\ \mathbf 1_{\{|w(t)\cdot\hat n(t)| > \eta_0 |w(t)|\}}\left(\frac{V_{\mathrm{rem}}(t)\cdot\hat n(t) + w(t)\cdot\dot{\hat n}(t)}{w(t)\cdot\hat n(t)} - \frac{w(t)\cdot V_{\mathrm{rem}}(t)}{|w(t)|^2}\right).
   \tag{16.10}
   $$
   *Consequently, summing over $\ell = 0, \dots, m$,*
   $$
   \int_a^b \mathbf 1_{\{|w(t)\cdot\hat n(t)| > \eta_0 |w(t)|\}}\,\frac{w(t)\cdot V_{\mathrm{sh}}(t)}{|w(t)|^2}\,dt
   \ \le\ (m + 1)\log\frac{1}{\eta_0} \ +\ \frac{\Theta_{\mathrm{tot}}}{\eta_0} \ +\ \frac{1}{\eta_0}\int_a^b \frac{|V_{\mathrm{rem}}(t)|}{|w(t)|}\,dt.
   \tag{16.11}
   $$
2. *(Application via Theorem 16.2(2) along the contiguous crossing interval $I_{\mathcal K_*}(u)$)* *Under the setup of Theorem 16.2(1)–(2), for each $u \in \Omega_{R, h}(b)$ let $\tau_{\mathrm{hi}}(u) := \inf\{t\in[0, 1] : |w_h(t, \hat u)| \ge r_{\mathrm{hi}}\}$ and $\tau_{\mathrm{lo}}(u) := \sup\{t\in[0, \tau_{\mathrm{hi}}(u)] : |w_h(t, \hat u)| \le r_{\mathrm{lo}}\}$, so $I_{\mathcal K_*}(u) := (\tau_{\mathrm{lo}}(u), \tau_{\mathrm{hi}}(u)) \subset T_{\mathcal K_*}(u)$ and $\int_{I_{\mathcal K_*}(u)}\frac{w_h\cdot\dot w_h}{|w_h|^2}\,dt = K_*\ln 2$. Suppose that along $t \in I_{\mathcal K_*}(u)$ there exists a piecewise-$W^{1,1}$ projective axis $[\hat n_*(t, u)] \in \mathbb{RP}^1$ ($m(u)$ jumps, angular variation $\Theta_{\mathrm{tot}}(u)$) such that $[\hat n(t, x)] = [\hat n_*(t, u)]$ for all $x \in Z_{\mathrm{r1}, 1/16}(t)\cap B_{\beta\sigma}(X_t u)$ (or, more generally, absorbing any discrepancy set $E_{\mathrm{disc}}(t, u)$ into $V_u^{\mathrm{non\text{-}sh}}$). Then, splitting $V_u^{\mathrm{good}}(t) = V_u^{\mathrm{non\text{-}sh}}(t) + \mathbf 1_{\{|w_h(t,\hat u)\cdot\hat n_*(t,u)|\le\eta_0|w_h(t,\hat u)|\}} V_u^{\mathrm{sh}}(t)$ where $\mathcal B_{\mathrm{non\text{-}sh}} := \mathcal B_{\text{no-}\gamma} - 29\eta_0 K_*$,*
   $$
   \alpha\,K_*\,\ln 2 \ \le\ \int_{\Omega_{R, h}(b)}\!\left((m(u) + 1)\log\frac{1}{\eta_0} + \frac{\Theta_{\mathrm{tot}}(u)}{\eta_0}\right) du \ +\ 29\,\eta_0 K_*\,c \ +\ \left(1 + \frac{1}{\eta_0}\right) c\,\mathcal B_{\mathrm{non\text{-}sh}}.
   \tag{16.12}
   $$
   *In particular, on any unit-cost smooth divergence-free flow whose near-rank-1 regions $Z_{\mathrm{r1}, 1/16}(t)$ satisfy $[\hat n(t, x)] = [\hat n_*(t, u)]$ on $B_{\beta\sigma}(X_t u)$ with $m(u) \le m_{\max}$ and $\Theta_{\mathrm{tot}}(u) \le \Theta_{\max}$ (simultaneously allowing arbitrary Rank-2 vortex/saddle regions $|\det U| \ge \frac{1}{16}$ and arbitrary $M \to \infty$ temporal sign oscillations as in `refs/neon-notes.md` Theorem 7.8, where $m_{\max} = \Theta_{\max} = 0$!), choosing $\eta_0 = 10^{-3}\alpha$, $M_0 = 4\cdot 10^5\alpha^{-2}$, $K_* = \lceil 2\cdot 10^9\alpha^{-2} + 10(m_{\max} + 1)\log\frac{1000}{\alpha} + 10^4\alpha^{-1}\Theta_{\max}\rceil$, $\Lambda_0 = \max(e^{100}, \frac{10^6 K_*}{\alpha^2})$, and $J = \lceil 10^{70}(\Lambda_0^{0.4}\alpha^{-2})^{20/9}\rceil$ makes the right-hand side of (16.12) $< 0.31\,\alpha K_* < \alpha K_*\ln 2$, yielding polynomial decay $|\Omega_{R, h}(b)| \le C(\log R)^{-c'}$ whenever $m_{\max} + \Theta_{\max} \le (\log R)^{c''}$ ($c'' < 1$, exponentially improving the $(\log\log R)^{-c}$ bound of `refs/neon-notes.md` Corollary 6.3).*

*Proof.*
1. On $[a_\ell, b_\ell]$, both $p(t) := |w(t)| > 0$ and $q(t) := |w(t)\cdot\hat n(t)|$ lie in $W^{1,1}([a_\ell, b_\ell])$, with $\dot p = \frac{w\cdot\dot w}{|w|}$ and (by Stampacchia's chain rule for $|w\cdot\hat n|$) $\dot q = \operatorname{sign}(w\cdot\hat n)(\dot w\cdot\hat n + w\cdot\dot{\hat n})$ a.e. (and $0$ a.e. on $\{q = 0\}$). Hence $r_{\max}(t) := \max(\eta_0 p(t), q(t)) = \eta_0 p(t) + (q(t) - \eta_0 p(t))_+ \in W^{1,1}([a_\ell, b_\ell])$ satisfies $\dot r_{\max} = \eta_0\dot p$ a.e. on $\{q \le \eta_0 p\}$ and $\dot r_{\max} = \dot q$ a.e. on $\{q > \eta_0 p\}$. Differentiating $\Lambda_{\eta_0}(w(t), [\hat n(t)]) = \log p(t) - \log r_{\max}(t)$ gives $0$ a.e. on $\{q \le \eta_0 p\}$, while on $\{q > \eta_0 p\}$, substituting $\dot w = V_{\mathrm{sh}} + V_{\mathrm{rem}}$ and using $V_{\mathrm{sh}}\cdot\hat n = 0$ yields (16.10). On $\{|w\cdot\hat n| > \eta_0 |w|\}$, writing $\hat e := \hat n^\perp$ gives $\frac{V_{\mathrm{rem}}\cdot\hat n}{w\cdot\hat n} - \frac{w\cdot V_{\mathrm{rem}}}{|w|^2} = \frac{(w\cdot\hat e)((w\cdot\hat e)(V_{\mathrm{rem}}\cdot\hat n) - (w\cdot\hat n)(V_{\mathrm{rem}}\cdot\hat e))}{(w\cdot\hat n)|w|^2}$, which has modulus $\le \frac{|w|\cdot |w||V_{\mathrm{rem}}|}{\eta_0 |w|\cdot |w|^2} = \frac{|V_{\mathrm{rem}}|}{\eta_0 |w|}$, while $\hat n\cdot\dot{\hat n} = 0$ gives $\frac{|w\cdot\dot{\hat n}|}{|w\cdot\hat n|} \le \frac{|w||\dot{\hat n}|}{\eta_0 |w|} = \frac{|\dot{\hat n}|}{\eta_0}$. Integrating (16.10) over $[a_\ell, b_\ell]$ (using $\Lambda_{\eta_0}(w(b_\ell), [\hat n(b_\ell^-)]) - \Lambda_{\eta_0}(w(a_\ell), [\hat n(a_\ell^+)]) \le \log\frac{1}{\eta_0}$) and summing over $\ell = 0, \dots, m$ proves (16.11).
2. On $I_{\mathcal K_*}(u) \subset T_{\mathcal K_*}(u)$, $[\hat n(t, x)] = [\hat n_*(t, u)]$ on $Z_{\mathrm{r1}, 1/16}(t)\cap B_{\beta\sigma}(X_t u)$ implies that the full shear vector $V_u^{\mathrm{sh}}(t) := \int_{Z_{\mathrm{r1}, 1/16}(t)\cap B_{\beta\sigma}(X_t u)} \bar p(X_t u - x)\,\Delta_{\mathrm{sh}}^{(U(t,x), r_{k(t,u)})}[b_{\sigma'}(t)](\hat z_0(u), \hat z'_0(u))\,dx$ satisfies $V_u^{\mathrm{sh}}(t)\cdot\hat n_*(t, u) = 0$ everywhere on $I_{\mathcal K_*}(u)$, with $\dot w_h(t, \hat u) = V_u^{\mathrm{sh}}(t) + V_u^{\mathrm{non\text{-}sh}}(t)$. Applying (16.11) on $I_{\mathcal K_*}(u)$ with $V_{\mathrm{sh}} := V_u^{\mathrm{sh}}$ and $V_{\mathrm{rem}} := V_u^{\mathrm{non\text{-}sh}}$ (so the aligned part $\mathbf 1_{\{|w_h\cdot\hat n_*|\le\eta_0|w_h|\}} V_u^{\mathrm{sh}}$ is **not** inside $V_{\mathrm{rem}}$!), adding $\int_{I_{\mathcal K_*}(u)}\mathbf 1_{\{|w_h\cdot\hat n_*|\le\eta_0|w_h|\}}\frac{w_h\cdot V_u^{\mathrm{sh}}}{|w_h|^2}\,dt + \int_{I_{\mathcal K_*}(u)}\frac{w_h\cdot V_u^{\mathrm{non\text{-}sh}}}{|w_h|^2}\,dt$, integrating over $u \in \Omega_{R, h}(b)$, and invoking the proof of Theorem 16.2(2) ($\int_{\mathbb T^2}\int_{T_{\mathcal K_*}(u)}\frac{|V_u^{\mathrm{non\text{-}sh}}|}{|w_h|} \le c\,\mathcal B_{\mathrm{non\text{-}sh}}$ and aligned part $\le 29\eta_0 K_* c$) proves (16.12). Under the stated specialization ($c \le 1$), $1 + \eta_0^{-1} \le 1001\alpha^{-1}$ gives $(1 + \eta_0^{-1})\mathcal B_{\mathrm{non\text{-}sh}} < (0.021 + 0.017 + 10^{-50} + 0.034 + 10^{-19})\alpha K_* < 0.075\alpha K_*$, $29\eta_0 K_* = 0.029\alpha K_*$, and $\alpha((m_{\max} + 1)\log\frac{1000}{\alpha} + 1000\alpha^{-1}\Theta_{\max}) \le 0.20\alpha K_*$, totaling $< 0.31\alpha K_* < \alpha K_*\ln 2$. $\square$

---

### 16.4 Numerical Verification of Lemma 16.1, Theorem 16.2, and Theorem 16.3 [NUMERICAL]

Verified in `scripts/verify_gamma_free_signed_reduction.c` (`clang -O2 -Wall -Wextra -Werror -lm`, zero warnings, all assertions passing):
1. **Lemma 16.1 (`test_lemma_16_1_gamma_free_two_scale_projection`):** Tested across $6$ traceless unit-Frobenius coarse gradients from pure vortex/saddle ($|\det U| = 0.499898$) through near-rank-1 ($|\det U| \in \{0.192308, 2\cdot 10^{-3}, 2\cdot 10^{-6}\}$) down to pure sharp shear ($\det U = 0$) across shrinking scales $r_k = \sigma\,2^{-(k + 5)}$ ($k = 1, \dots, 5$): exact normal-form reconstruction error $< 10^{-14}$ and cell $L^1$ error / RHS ratio $\in [0.0006, 0.0285] \le 1$ with **zero $\gamma^{-1}$ or $2^k$ blowup**.
2. **Theorem 16.2 (`test_theorem_16_2_explicit_constants`):** Across $\alpha \in \{1, 10^{-1}, 10^{-2}, 10^{-4}, 10^{-6}\}$, $\mathcal B_{\text{no-}\gamma}/(\alpha K_*) \in [0.0620, 0.1562] < 0.25$ and $\log_{10}(2 J K_* / \alpha^{-5}) = 66.60 < 66.70$ (`5e66`), confirming the $L^{1/6}$ target specialization.
3. **Theorem 16.3 (`test_theorem_16_3_projective_angle_potential_identity`):** On Neon's Theorem 7.8 oscillatory Stage 2 + steady Stage 3 across $M \in \{50, 200, 800\}$ ($\eta_0 = 0.02$), the misaligned signed integral agreed with $\Delta\Lambda_{\eta_0} = 3.904874 \le \log(1/\eta_0) = 3.9120$ to $|{\mathrm{err}}| \le 4.78\cdot 10^{-12}$ independently of $M$; on smoothly rotating and rapidly sign-reversing shear sheets across $\Omega \in \{1, 4, 16\}$, the misaligned signed integral remained $\in [2.9746, 4.3044] \le \log(1/\eta_0) + \Omega/\eta_0$.

---

## Changelog of Revisions Following `referee.md`

- **2026-11-26 15:15 EST (`referee.md` Entry 1, item 12):** Revised the heading of §3 and the heading and introductory scope statement of §3.2 to state accurately that Proposition 3.3 and Theorem 3.4 address decompositions at a single spatial scale $\rho$ with fixed shear count $K$ (and do not exclude multiscale decompositions across regions of varying sizes or $K = K(\rho) \to \infty$); also moved the heuristic rate remark formerly at the end of §3.2 into its own subsection §3.4 `[HEURISTIC]`.
- **2026-11-26 15:25 EST (`referee.md` Entry 2, items 17 & 19):**
  1. Clarified the introductory descriptions in §2 (line 160) and §4 (line 478) to state *elliptic vortices with smooth radial profile (comparable to the obstruction vortices of `refs/elliptic-vortex-approximation.pdf`)*, since the fields in `refs/elliptic-vortex-approximation.pdf` are spatially mollified across the ellipse boundary.
  2. In Theorem 5.1 Step 1 (line 634), replaced the $L^1(\mathbb R)$ section bound on $H_0$ by $H_0(u_\perp\frac{k}{|k|} + s e_k) \le \frac{1}{2\pi}\min(m^{-2}, s^{-2}) \implies \|H_0(u_\perp\frac{k}{|k|} + \cdot e_k)\|_{L^1(\mathbb R)} \le \frac{2}{\pi m}$ ($m = \max(|u_\perp|,\varepsilon)$), inserting the factor $\frac{4}{\pi}$ in (5.2) and $\frac{96}{\pi} c_0$ in the $S_{G_2}$ bound of Step 3.
- **2026-11-26 15:35 EST (`referee.md` Entry 4, item 23):** Replaced "monotone convergence" by "Fatou's lemma" for the limit $\varepsilon\downarrow 0^+$ at the end of Proposition 6.1 Step 3.
- **2026-11-26 17:00 EST (`referee.md` Entry 6, items 27 & 30):** Updated the Lemma 2.4 citation in Proposition 7.5(2) from $36$ to the displayed bound $48$ at $c_0 = 1$, and noted that Theorem 7.2(1)–(2) now includes the layer-cake form (7.2b)–(7.3) ($\Lambda^*(\varepsilon) \le 9 + 2\int_1^L \eta^*(e^x)\,dx$), removing the $\sqrt{L/\log L}$ single-cutoff ceiling noted in Entry 6 item 27.
- **2026-11-26 17:44 EST (`referee.md` Entry 8, item 35 Scope 2–3):** Updated the heading of §8 and §8.1 and the label of Theorem 8.1(3) from "scale-invariant single-radius rigidity / dichotomy" to "threshold-one single-radius bound / slab-separation witness" (reflecting that (8.3) is proved at threshold $1$ and Part 3 is a conjunction of (8.4) and (8.5) in a single disk).
- **2026-11-26 18:18 EST (`referee.md` Entry 9, items 37 & 39):** Added an explicit note at §7.4 item 1 marking that Theorem 9.1 refutes uniform $O(\log L)$ control of (7.2b) for $\mathcal M_{\mathrm{osc}}(D)$ (replaced by $\mathcal M_{\mathrm{conc}}(D)$ in Theorems 8.1 and 10.2), cited Hartman and Nirenberg (1959) in Theorem 9.3(1), and tightened the constant in (9.6) from $\frac{2\mu}{r_0}$ to $\frac{\mu}{r_0}$.
- **2026-11-26 19:03 EST (`referee.md` Entry 11, item 46):** Added a citation in Theorem 11.1(2) noting that Neon's Proposition 7.5(2) independently obtained the same $\Omega(\frac{\log\log R}{\log R})$ lower bound on $\omega_*(R)$.
- **2026-11-26 19:58 EST (`referee.md` Entry 12, item 51):** Updated the constants in Theorem 12.2(2) to $K_* = \lceil 10^{21}\alpha^{-7/2}(\log\frac{e}{\alpha})^2\rceil$ and $J = \lceil 10^{256}\alpha^{-46}(\log\frac{e}{\alpha})^{16}\rceil$ and bounded $\alpha^{3/2}(\log\frac{e}{\alpha})^{18} < 2\cdot 10^{12}$ explicitly so $2 J K_* < 1.6\cdot 10^{290}\alpha^{-51} < K_1$.
- **2026-11-26 20:09 EST (`referee.md` Entry 13, item 54):** Added a cross-citation to Neon's Theorem 7.8 in Theorem 13.1(1) (alongside full verification and global radial-signed upgrade in §14).
- **2026-11-26 20:50 EST (`referee.md` Entry 14, item 57):** Clarified in the §14 introduction that in Neon's Theorem 7.8, $C_1(R) \gtrsim \sqrt{R}$ restricts $\alpha \le s \lesssim R^{-1/2}$ (ruling out universal small-$\alpha$ bounds while leaving the large-$\alpha$ regime logically open for unsigned integrals, whereas §14's signed reduction and §15's unconditional $M(\varepsilon) \ge c_0\log\log(1/\varepsilon)$ theorem bypass the obstruction completely).

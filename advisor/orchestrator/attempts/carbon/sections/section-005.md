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


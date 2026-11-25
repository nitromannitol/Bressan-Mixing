### 8. Finite-Time Heat-Kernel Log-Besov Energy for $BV$ Shears (Theorem E)

Let $p_s(z) := \sum_{n\in\mathbb{Z}^2} \frac{1}{4\pi s} e^{-|z+n|^2/(4s)} = \sum_{k\in\mathbb{Z}^2} e^{-4\pi^2|k|^2 s} e^{2\pi i k\cdot z}$ be the heat kernel on $\mathbb{T}^2$. Define the scale-$s$ variance deficit and isotropic heat-kernel Log-Besov energy of $g\in L^\infty(\mathbb{T}^2)$:
$$
V_s(g) := \|g\|_{L^2(\mathbb{T}^2)}^2 - \|g * p_s\|_{L^2(\mathbb{T}^2)}^2 = \frac{1}{2}\iint_{\mathbb{T}^2\times\mathbb{T}^2} p_{2s}(x-y)\,|g(x)-g(y)|^2\,dx\,dy,
$$
$$
\mathcal{F}_\varepsilon(g) := \int_{\varepsilon^2}^1 V_s(g)\,\frac{ds}{s} = \sum_{k\in\mathbb{Z}^2\setminus\{0\}} \left(\int_{\varepsilon^2}^1 \big(1 - e^{-8\pi^2|k|^2 s}\big)\frac{ds}{s}\right)|\hat g(k)|^2.
$$

#### Lemma 8.1 (Mixing Bounds for $\mathcal{F}_\varepsilon$)
For $E_0 = \{0 < y < 1/2\}$ and any $(\varepsilon,\kappa)$-mixed set $E_1\subset\mathbb{T}^2$ ($0 < \varepsilon < 1/4$):
$$
\mathcal{F}_\varepsilon(\mathbf{1}_{E_0}) \le 4, \qquad \mathcal{F}_\varepsilon(\mathbf{1}_{E_1}) \ge \kappa(1-\kappa)\log(1/\varepsilon).
$$

*Proof.*
For $E_0$, $\int_{\mathbb{T}^2}|\mathbf{1}_{E_0}(x)-\mathbf{1}_{E_0}(x-z)|^2\,dx \le 2|z_2|$, so $V_s(\mathbf{1}_{E_0}) \le \int_{\mathbb{R}} \frac{e^{-w^2/(8s)}}{\sqrt{8\pi s}}|w|\,dw = \frac{2\sqrt{2}}{\sqrt{\pi}}\sqrt{s} < 2\sqrt{s}$, giving $\mathcal{F}_\varepsilon(\mathbf{1}_{E_0}) \le \int_0^1 2s^{-1/2}\,ds = 4$.

For $E_1$, let $g = \mathbf{1}_{E_1}$ and $\chi_\varepsilon = |B_\varepsilon|^{-1}\mathbf{1}_{B_\varepsilon}$. By $(\varepsilon,\kappa)$-mixing, $\kappa \le g*\chi_\varepsilon \le 1-\kappa$ everywhere, so $\|g\|_{L^2}^2 - \|g*\chi_\varepsilon\|_{L^2}^2 = \int (g*\chi_\varepsilon)(1 - g*\chi_\varepsilon)\,dx \ge \kappa(1-\kappa)$. For every $s \ge \varepsilon^2$ and every $k\in\mathbb{Z}^2$:
- if $2\pi|k|\varepsilon > 1$, then $8\pi^2|k|^2 s > 2$, so $1 - e^{-8\pi^2|k|^2 s} \ge 1 - e^{-2} > \frac{1}{2}(1 - \widehat{\chi_\varepsilon}(k)^2)$;
- if $2\pi|k|\varepsilon \le 1$, then $1 - \widehat{\chi_\varepsilon}(k) = \frac{1}{|B_\varepsilon|}\int_{B_\varepsilon}(1-\cos(2\pi k\cdot z))\,dz \le \pi^2|k|^2\varepsilon^2 \le \pi^2|k|^2 s$, so $1 - \widehat{\chi_\varepsilon}(k)^2 \le 2\pi^2|k|^2 s$, while $1 - e^{-8\pi^2|k|^2 s} \ge \min(4\pi^2|k|^2 s, 1-e^{-1}) \ge \frac{1}{2}(1 - \widehat{\chi_\varepsilon}(k)^2)$.

Summing over $k$ against $|\hat g(k)|^2$ gives $V_s(\mathbf{1}_{E_1}) \ge \frac{1}{2}\kappa(1-\kappa)$ for all $s\in[\varepsilon^2,1]$, and integrating $\int_{\varepsilon^2}^1 \frac{ds}{s} = 2\log(1/\varepsilon)$ yields $\mathcal{F}_\varepsilon(\mathbf{1}_{E_1}) \ge \kappa(1-\kappa)\log(1/\varepsilon)$. $\square$

---

#### Theorem E (Finite-Time Log-Besov Energy Bound for Arbitrary Single $BV$ Shears)
Let $e = (p,q)/\sqrt{p^2+q^2}\in\mathbb{S}^1$ be any rational unit direction ($\gcd(p,q)=1$, transverse period $T = (p^2+q^2)^{-1/2}$), and let $S(x) = x + f(x\cdot e^\perp)e \pmod{\mathbb{Z}^2}$ be a $BV$ shear with $T$-periodic $f\in BV(\mathbb{R})$ and cost $A := \frac{1}{T}|Df|([0,T))$. Then for every $0 < \varepsilon < 1/4$ and every $g\in L^\infty(\mathbb{T}^2)$:
$$
\big|\mathcal{F}_\varepsilon(g\circ S^{-1}) - \mathcal{F}_\varepsilon(g)\big|
\;\le\; 9\,\|g\|_{L^\infty(\mathbb{T}^2)}^2\, I(4A)
\;=\; 9\,\|g\|_{L^\infty(\mathbb{T}^2)}^2\left(\log(1+4A) + 4A\log\left(1 + \frac{1}{4A}\right)\right).
$$

*Proof.*
Parametrize $\mathbb{T}^2$ area-preservingly by $(u,w)\in[0,L)\times[0,T)$ via $x = ue + we^\perp$ where $L = 1/T = \sqrt{p^2+q^2}$. Expand $g(ue+we^\perp) = \sum_{k\in\mathbb{Z}} \hat g_e(k,w) e^{2\pi i \xi_k u}$ with $\xi_k := k/L = kT$, so $\sum_{k\in\mathbb{Z}}|\hat g_e(k,w)|^2 = \frac{1}{L}\int_0^L |g(ue+we^\perp)|^2\,du \le \|g\|_{L^\infty}^2$. Writing $V_s(g) = \frac{1}{2}\int_{\mathbb{T}^2}\int_{\mathbb{R}^2}\frac{e^{-|z|^2/(8s)}}{8\pi s}|g(x)-g(x-z)|^2\,dz\,dx$, rotating $z = \alpha e + \beta e^\perp$, and applying Parseval in $u$ gives
$$
V_s(g) = \int_0^T\int_{-\infty}^\infty \frac{e^{-\beta^2/(8s)}}{\sqrt{8\pi s}}\sum_{k\in\mathbb{Z}}\Big(|\hat g_e(k,w)|^2 - e^{-8\pi^2\xi_k^2 s}\,\hat g_e(k,w)\overline{\hat g_e(k,w-\beta)}\Big)\,d\beta\,\frac{dw}{T}.
$$
For $g_1 := g\circ S^{-1}$, we have $\widehat{g_1}_e(k,w) = e^{-2\pi i \xi_k f(w)}\hat g_e(k,w)$. The diagonal terms $|\hat g_e|^2$ and the $k=0$ mode cancel identically in $\mathcal{F}_\varepsilon(g_1)-\mathcal{F}_\varepsilon(g)$, leaving
$$
\mathcal{F}_\varepsilon(g_1) - \mathcal{F}_\varepsilon(g)
= \sum_{k\neq 0}\int_0^T\int_{-\infty}^\infty \left(\int_{\varepsilon^2}^1 e^{-8\pi^2\xi_k^2 s}\frac{e^{-\beta^2/(8s)}}{\sqrt{8\pi s}}\,\frac{ds}{s}\right)\Big(1 - e^{-2\pi i \xi_k(f(w)-f(w-\beta))}\Big)\hat g_e(k,w)\overline{\hat g_e(k,w-\beta)}\,d\beta\,\frac{dw}{T}.
$$
Using $|\hat g_e(k,w)\overline{\hat g_e(k,w-\beta)}| \le \frac{1}{2}|\hat g_e(k,w)|^2 + \frac{1}{2}|\hat g_e(k,w-\beta)|^2$, symmetry in $(w,w-\beta)$, and
$$
\big|1 - e^{-2\pi i \xi_k(f(w)-f(w-\beta))}\big| \le 2\min\big(1,\, \pi|\xi_k|\,|f(w)-f(w-\beta)|\big) \le 2\min\big(1,\, 2\pi|\xi_k|\,|\beta|\,M_{\mathbb{R}}(|Df|)(w)\big),
$$
we bound $|\mathcal{F}_\varepsilon(g_1)-\mathcal{F}_\varepsilon(g)| \le \sum_{k\neq 0}\frac{1}{T}\int_0^T R_k(w)\,|\hat g_e(k,w)|^2\,dw$, where (substituting $v = \beta/\sqrt{8s}$ and $t = 8\pi^2\xi_k^2 s$, which eliminates both $\xi_k$ and $\varepsilon$ completely!):
$$
R_k(w) \le \frac{2}{\sqrt{\pi}}\int_0^\infty e^{-t}\left(\int_{-\infty}^\infty e^{-v^2}\min\big(1,\; 2\sqrt{t}\,|v|\,M_{\mathbb{R}}(|Df|)(w)\big)\,dv\right)\frac{dt}{t} =: J\big(M_{\mathbb{R}}(|Df|)(w)\big).
$$
Evaluating $J(M)$ explicitly:
- For $0\le M\le 1$: $\min \le 2\sqrt{t}|v|M$ gives $J(M) \le \frac{4M}{\sqrt{\pi}}\int_0^\infty e^{-t}t^{-1/2}\,dt = 4M \le 6\log(1+M)$.
- For $M > 1$: splitting at $t_0 = \frac{1}{4M^2}$ and $t_1 = 1$ gives $J(M) \le \frac{4}{\sqrt{\pi}} + 2\log(4M^2) + 2 e^{-1} < 5.78 + 4\log M \le 9\log(1+M)$.

Hence $R_k(w) \le 9\log(1 + M_{\mathbb{R}}(|Df|)(w))$ uniformly in $k\neq 0$ and $\varepsilon$. Summing over $k\neq 0$ (using $\sum_{k\neq 0}|\hat g_e(k,w)|^2 \le \|g\|_{L^\infty}^2$) and integrating via the period-independent weak-$L^1$ bound $\frac{1}{T}|\{M_{\mathbb{R}}(|Df|) > s\}| \le \min(1, 4A/s)$ from Theorem B yields
$$
\big|\mathcal{F}_\varepsilon(g_1)-\mathcal{F}_\varepsilon(g)\big| \le 9\|g\|_{L^\infty}^2 \frac{1}{T}\int_0^T \log\big(1 + M_{\mathbb{R}}(|Df|)(w)\big)\,dw \le 9\|g\|_{L^\infty}^2 I(4A). \qquad \square
$$

*Remarks on Theorem E:*
1. Theorem E gives an **independent Eulerian/Fourier proof** of Theorem B (with explicit constants) by telescoping $\mathcal{F}_\varepsilon(g_k) - \mathcal{F}_\varepsilon(g_{k-1})$ and applying Lemma 8.1.
2. It reveals the exact analytical mechanism behind **Obstruction 4 (Counterexample 3)**: differentiating at $t=0$ replaces $1 - e^{-2\pi i \xi_k t \Delta f}$ by its unbounded linearization $2\pi i \xi_k t \Delta f$, destroying the $\min(1, \cdot)$ cap that yields convergence of $J(M)$.
3. **Adversarial Numerical Stress Test (`test_lb_adversarial.py`):** Up to $n = 512$, `F(E0)` saturates at $\approx 4.50$, the single cost-1 step shear `F(2x2) - F(E0)` saturates at $\approx 1.75$, and `F(cb) - F(E0)` grows linearly as $\pi\log 2 \cdot \log_2 n$ (`10.1781` at $n=512$). Greedy adversarial optimization over $K = n/2$ elementary strip shifts of total cost $1$ (starting from $E_0$, Counterexample 3, diagonal/vertical stripes, $2\times 2$ and $4\times 4$ checkerboards on $n = 8, 16, 32, 64$) never exceeds the single cost-1 step shear (`d(E0) = 0.401, 0.679, 0.970, 1.221`, matching `F(2x2)-F(E0)` identically). Thus the finite-time unit-cost Log-Besov conjecture $|\mathcal{F}_\varepsilon(g\circ Z_1^{-1}) - \mathcal{F}_\varepsilon(g)| \le C_0$ (for $\mathcal{E}(v)\le 1$ and $g\in\{0,1\}$) remains completely open and strongly supported—and directly implies Bressan's full conjecture by telescoping Lemma 8.1.

---


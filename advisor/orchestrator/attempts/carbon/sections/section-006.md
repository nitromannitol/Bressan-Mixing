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

On each disk $B(p_j, \delta)$, write $y = x - p_j = (\rho \cos\theta, \rho \sin\theta)$ and set $b(x) := \omega(\rho) (-y_2, y_1)$, and $b(x) := 0$ outside $\bigsqcup_{j=0}^{M-1} B(p_j, \delta)$. Since $b$ is smooth and purely azimuthal around each $p_j$, $\operatorname{div} b \equiv 0$ everywhere. Computing $D_y b(y)$ explicitly for $b(y) = \omega(|y|)(-y_2, y_1)$ gives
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


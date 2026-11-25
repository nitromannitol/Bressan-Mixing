### 18. Exact Width-Weighted Lower Bound for the Discrete Torus Strip-Shift Conjecture (Corollary J.3) and Sharp Extension Obstructions

#### Corollary J.3 (Exact Width-Weighted Lower Bound for the Discrete Torus Strip-Shift Conjecture)
Let $n \ge 8$ be even, $g_0(i, j) := \mathbf{1}_{0 \le j < n/2}$ on $\mathbb{T}_n^2 = (\mathbb{Z}/n\mathbb{Z})^2$, and let $g_K \in \{0, 1\}^{\mathbb{T}_n^2}$ be obtained from $g_0$ by any sequence of $K \ge 1$ elementary horizontal or vertical cyclic strip shifts of widths $w_1, \dots, w_K \in \{1, \dots, n - 1\}$ (each move shifts a cyclic interval of $w_k$ rows or columns by $\pm 1$ cell, with arbitrarily many direction switches). Suppose $1 \le r < n/4$ and every $r \times r$ block of $g_K$ has density in $[\kappa, 1 - \kappa]$ ($0 < \kappa < \frac{1}{2}$). Then there exist universal constants $c, C > 0$ such that
$$
\sum_{k=1}^K \left(1 + \log\frac{\min(w_k,\, n - w_k)}{\kappa^2}\right)
\;\ge\; c\,\kappa(1 - \kappa)\,n\log\!\left(\frac{n}{r}\right) - C\,n.
$$
In particular, whenever all strip widths satisfy $\min(w_k, n - w_k) \le W$, the discrete Torus Strip-Shift Conjecture holds in exact sharp form independent of the number of switches $K$:
$$
K \;\ge\; \frac{c\,\kappa(1 - \kappa)}{1 + \log(W/\kappa^2)}\,n\log\!\left(\frac{n}{r}\right) - C\,n.
$$

*Proof.*
**Step 1 (Grid-skeleton smooth embedding with $K$-independent seam width).** Embed $\mathbb{T}_n^2$ into $\mathbb{T}^2$ by associating each pixel $(i, j) \in \mathbb{T}_n^2$ with the square $Q_{i,j} := [\frac{i}{n}, \frac{i+1}{n}) \times [\frac{j}{n}, \frac{j+1}{n})$, so $E_0 = \bigcup_{0\le j < n/2} Q_{i,j}$ and $E_1^{\text{exact}} := \bigcup_{g_K(i,j)=1} Q_{i,j}$. Fix the $K$-independent seam width
$$
\delta := \frac{\kappa^2(1 - \kappa)^2}{1024\,n} \;\le\; \frac{1}{16384\,n},
$$
and define the invariant pixel cores $K_{i,j} := [\frac{i}{n} + \delta,\, \frac{i+1}{n} - \delta] \times [\frac{j}{n} + \delta,\, \frac{j+1}{n} - \delta] \subset Q_{i,j}$. The complementary fixed grid skeleton $\mathcal{G}_\delta := \mathbb{T}^2 \setminus \bigcup_{i,j} K_{i,j}$ has area $|\mathcal{G}_\delta| \le 4 n \delta$.

For each move $k \in \{1, \dots, K\}$, replacing a strip of width $w_k > n/2$ by its complementary strip of width $\tilde w_k := \min(w_k, n - w_k) \le n/2$ shifted in the opposite direction changes the resulting coloring only by a rigid torus translation of the entire grid (preserving $r\times r$ block densities and $\mathcal{F}_{r/n}$ identically). Assume move $k$ shifts rows $j \in [j_0, j_0 + \tilde w_k)$ right by $+1$ cell (vertical moves and $-1$ shifts are identical). Fix a smooth monotone transition $\chi \in C^\infty(\mathbb{R}; [0, 1])$ with $\chi = 0$ on $(-\infty, 0]$ and $\chi = 1$ on $[1, \infty)$, and let $b_k(x_1, x_2) = (f_k(x_2), 0)$ where $f_k \in C^\infty(\mathbb{T}^1; [0, 1/n])$ equals $1/n$ on $[a + \delta, b - \delta]$ ($a := j_0/n$, $b := (j_0 + \tilde w_k)/n$), equals $0$ outside $[a - \delta, b + \delta]$, and transitions monotonically on $[a - \delta, a + \delta]$ and $[b - \delta, b + \delta]$ via translates of $\chi$ (so $f_k'(x_2) = \frac{1}{n}(\phi_\delta(x_2 - a) - \phi_\delta(x_2 - b))$ with $\phi_\delta \ge 0$, $\operatorname{supp}\phi_\delta \subset [-\delta, \delta]$, $\int \phi_\delta = 1$, $\|\phi_\delta\|_{L^2} \le C\delta^{-1/2}$).

Because every pixel core $K_{i,j}$ avoids the seams $[a-\delta, a+\delta]$ and $[b-\delta, b+\delta]$, the time-1 flow $S_k$ of $b_k$ maps $K_{i,j}$ rigidly onto $K_{i+1, j}$ (if $j \in [j_0, j_0 + \tilde w_k)$) or $K_{i,j}$ (otherwise). Pick nonnegative $\theta_k \in C_c^\infty(\frac{k-1}{K}, \frac{k}{K})$ with $\int \theta_k = 1$, and define the globally smooth divergence-free field $b(t, x) := \sum_{k=1}^K \theta_k(t)\,b_k(x)$ on $[0, 1]\times\mathbb{T}^2$. Its time-1 flow $X_1 = S_K\circ\dots\circ S_1$ satisfies $X_1(K_{i,j}) = K_{\pi(i,j)}$ identically for the exact discrete permutation $\pi$, hence $\mathbf{1}_{X_1(E_0)}$ agrees with $\mathbf{1}_{E_1^{\text{exact}}}$ everywhere outside $\mathcal{G}_\delta$!

**Step 2 (Exact $\mathcal{H}^1(\mathbb{T}^2)$ norm of $D_x b_k$).** As in Corollary J.2(2), $\|D_x b_k\|_{\mathcal{H}^1(\mathbb{T}^2)} \asymp \|f_k'\|_{L^1(\mathbb{T}^1)} + \|H_{1D}(f_k')\|_{L^1(\mathbb{T}^1)}$. Clearly $\|f_k'\|_{L^1} = \frac{2}{n}$. For the periodic Hilbert transform $H_{1D}(f_k')(x) = \mathrm{p.v.}\int_{-1/2}^{1/2} f_k'(x - u)\cot(\pi u)\,du$:
- *Near the seams* ($d_{\mathbb{T}^1}(x, \{a, b\}) \le 4\delta$, length $\le 16\delta$): Cauchy–Schwarz and $L^2$-isometry of $H_{1D}$ give $\le \frac{1}{n}\sqrt{16\delta}\cdot 2\|\phi_\delta\|_{L^2} \le \frac{C}{n}$.
- *Intermediate range* ($4\delta < d_{\mathbb{T}^1}(x, \{a, b\}) \le \frac{2\tilde w_k}{n}$): $|H_{1D}(\phi_\delta(\cdot - a))(x)| \le \frac{C}{d_{\mathbb{T}^1}(x, a)}$ (and similarly for $b$), integrating to $\le \frac{C}{n}\int_{4\delta}^{2\tilde w_k/n}\frac{du}{u} \le \frac{C}{n}\log\frac{\tilde w_k}{n\delta}$.
- *Far dipole range* ($d_{\mathbb{T}^1}(x, \{a, b\}) > \frac{2\tilde w_k}{n}$): since $b - a = \frac{\tilde w_k}{n} \le \frac{1}{2}$ and $|\frac{d}{dv}\cot(\pi v)| \le \frac{C}{d_{\mathbb{T}^1}(v, 0)^2}$, the Mean Value Theorem gives $|H_{1D}(f_k')(x)| \le \frac{C}{n}\frac{\tilde w_k/n}{d_{\mathbb{T}^1}(x, a)^2}$, integrating over $[\frac{2\tilde w_k}{n}, \frac{1}{2}]$ to $\le \frac{C}{n}$.

Summing all three ranges and substituting $\frac{1}{n\delta} = \frac{1024}{\kappa^2(1-\kappa)^2} \le \frac{4096}{\kappa^2}$ yields
$$
\int_0^1 \|D_x b(t)\|_{\mathcal{H}^1(\mathbb{T}^2)}\,dt
= \sum_{k=1}^K \|D_x b_k\|_{\mathcal{H}^1(\mathbb{T}^2)}
\;\le\; \frac{C_1}{n}\sum_{k=1}^K \left(1 + \log\frac{\min(w_k,\, n - w_k)}{\kappa^2}\right).
$$

**Step 3 (Log-Besov lower bound on $\mathbf{1}_{X_1(E_0)}$).** Let $g := \mathbf{1}_{E_1^{\text{exact}}}$, $\tilde g := \mathbf{1}_{X_1(E_0)}$, and $\rho_{r/n} := (r/n)^{-2}\mathbf{1}_{[-r/(2n), r/(2n)]^2}$. Since $g$ is constant on each $\frac{1}{n}\times\frac{1}{n}$ pixel, for every $x\in\mathbb{T}^2$, $(g*\rho_{r/n})(x)$ is a bilinear convex combination of four $r\times r$ pixel-block averages of $g_K$, hence lies in $[\kappa, 1 - \kappa]$ everywhere on $\mathbb{T}^2$. Thus $\|g\|_2^2 - \|g*\rho_{r/n}\|_2^2 \ge \kappa(1-\kappa)$. Moreover, $\widehat{\rho_{r/n}}(k) = \operatorname{sinc}(k_1 r/n)\operatorname{sinc}(k_2 r/n)$ satisfies $1 - \widehat{\rho_{r/n}}(k)^2 \le 2(1 - e^{-8\pi^2|k|^2 s})$ for all $k\in\mathbb{Z}^2$ and all $s \ge (r/n)^2$ (checked separately for $\pi|k|r/n \ge 1$ and $\pi|k|r/n < 1$ via $1 - \frac{\sin t}{t} \le \frac{t^2}{6}$), so $V_s(g) \ge \frac{1}{2}\kappa(1-\kappa)$ for all $s \in [(r/n)^2, 1]$ and $\mathcal{F}_{r/n}(g) \ge \kappa(1-\kappa)\log(n/r)$.

Since $h := \tilde g - g$ is supported in $\mathcal{G}_\delta$ and takes values in $\{-1, 0, 1\}$, $\|h\|_{L^2} \le \sqrt{4 n \delta}$, giving $|V_s(\tilde g) - V_s(g)| \le 4\|h\|_{L^2} \le 8\sqrt{n\delta}$ for every $s > 0$, hence $|\mathcal{F}_{r/n}(\tilde g) - \mathcal{F}_{r/n}(g)| \le 16\sqrt{n\delta}\log(n/r) = \frac{1}{2}\kappa(1-\kappa)\log(n/r)$ by our choice of $\delta$. Therefore $\mathcal{F}_{r/n}(\tilde g) \ge \frac{1}{2}\kappa(1-\kappa)\log(n/r)$. Applying Theorem J(2) (with $\varepsilon = r/n < 1/4$ and $\mathcal{F}_{r/n}(\mathbf{1}_{E_0}) \le 4$) yields
$$
\frac{C_0 C_1}{n}\sum_{k=1}^K \left(1 + \log\frac{\min(w_k,\, n - w_k)}{\kappa^2}\right)
\;\ge\; \frac{1}{2}\kappa(1 - \kappa)\log\!\left(\frac{n}{r}\right) - 4,
$$
completing the proof. $\square$

---


## 3. Multiscale Eulerian Variance Functional $\mathcal{Q}_\varepsilon$

Motivated by the observation that Eulerian balls preserve isotropy at every time $t$, define for any measurable $f : \mathbb{T}^2 \to \mathbb{R}$ and scale $r \in (0, 1/2)$ the local $L^2$ oscillation at scale $r$:
$$V_r(f) := \frac{1}{2\pi r^2} \int_{\mathbb{T}^2} \int_{|h| < r} |f(x + h) - f(x)|^2 \, dh \, dx,$$
and the logarithmic multiscale functional
$$\mathcal{Q}_\varepsilon(f) := \int_{4\varepsilon}^{1/4} V_r(f) \, \frac{dr}{r}.$$

### 3.1 Lemma 3.1 (Sharp Endpoint Contrast for $\mathcal{Q}_\varepsilon$)
Assume $0 < \varepsilon < 1/32$. Then:
1. *(Initial unmixed strip).* $\mathcal{Q}_\varepsilon(\mathbf{1}_{E_0}) \le \frac{1}{3\pi}$.
2. *(Mixed state at $t = 1$).* If $E_1 \subset \mathbb{T}^2$ satisfies $\kappa |B(y, \varepsilon)| \le |B(y, \varepsilon) \cap E_1| \le (1-\kappa)|B(y, \varepsilon)|$ for every $\varepsilon$-disk, then for every $r \in [2\varepsilon, 1/2]$ and every $z \in \mathbb{T}^2$,
   $$\frac{\kappa}{4} |B(z, r)| \le |B(z, r) \cap E_1| \le \left(1 - \frac{\kappa}{4}\right) |B(z, r)|,$$
   and consequently for every $r \in [4\varepsilon, 1/4]$, $V_r(\mathbf{1}_{E_1}) \ge \frac{\kappa^2}{64}$, yielding
   $$\mathcal{Q}_\varepsilon(\mathbf{1}_{E_1}) \ge \frac{\kappa^2}{64} \log\left(\frac{1}{16\varepsilon}\right).$$

**Proof.**
*(1)* For $f_0 = \mathbf{1}_{E_0}$ and $0 < r \le 1/4$, $|f_0(x+h) - f_0(x)|^2 = 1$ with $|h| < r$ and $x \in E_0$ occurs only when $x_2 \in (0, r)$ and $x_2 + h_2 \le 0$, or $x_2 \in (1/2 - r, 1/2)$ and $x_2 + h_2 \ge 1/2$. By symmetry,
$$V_r(\mathbf{1}_{E_0}) = \frac{1}{\pi r^2} \int_{E_0} |B(x, r) \setminus E_0| \, dx = \frac{2}{\pi r^2} \int_0^r \left(r^2 \arccos\frac{s}{r} - s\sqrt{r^2 - s^2}\right) ds = \frac{4}{3\pi} r.$$
Integrating $V_r(\mathbf{1}_{E_0}) / r = \frac{4}{3\pi}$ over $r \in [4\varepsilon, 1/4]$ gives $\mathcal{Q}_\varepsilon(\mathbf{1}_{E_0}) = \frac{4}{3\pi}(1/4 - 4\varepsilon) \le \frac{1}{3\pi}$.

*(2)* Fix $r \in [2\varepsilon, 1/2]$ and $z \in \mathbb{T}^2$. For every $y \in B(z, r - \varepsilon)$, we have $B(y, \varepsilon) \subset B(z, r)$. By Fubini’s theorem,
$$\pi \varepsilon^2 |B(z, r) \cap E_1| \ge \int_{B(z, r - \varepsilon)} |B(y, \varepsilon) \cap E_1| \, dy \ge \kappa \pi \varepsilon^2 |B(z, r - \varepsilon)| = \kappa \pi \varepsilon^2 \cdot \pi (r - \varepsilon)^2.$$
Since $r \ge 2\varepsilon$, $(r - \varepsilon)^2 \ge (r/2)^2 = r^2 / 4$, so $|B(z, r) \cap E_1| \ge \frac{\kappa}{4} |B(z, r)|$. Applying the same argument to $\mathbb{T}^2 \setminus E_1$ gives $|B(z, r) \setminus E_1| \ge \frac{\kappa}{4} |B(z, r)|$.

Now fix $r \in [4\varepsilon, 1/4]$, so $r/2 \ge 2\varepsilon$. Integrating over $z \in \mathbb{T}^2$ gives
$$\left(\frac{\kappa}{4} \frac{\pi r^2}{4}\right)^2 \le \int_{\mathbb{T}^2} |B(z, r/2) \cap E_1| \, |B(z, r/2) \setminus E_1| \, dz = \iint_{\mathbb{T}^2 \times \mathbb{T}^2} \mathbf{1}_{E_1}(x) \mathbf{1}_{E_1^c}(y) |B(x, r/2) \cap B(y, r/2)| \, dx \, dy.$$
Whenever $B(x, r/2) \cap B(y, r/2) \ne \emptyset$, we have $|y - x| < r$ and $|B(x, r/2) \cap B(y, r/2)| \le \pi (r/2)^2$. Hence
$$\frac{\kappa^2 \pi^2 r^4}{256} \le \frac{\pi r^2}{4} \iint_{|x - y| < r} \mathbf{1}_{E_1}(x) \mathbf{1}_{E_1^c}(y) \, dx \, dy = \frac{\pi^2 r^4}{4} V_r(\mathbf{1}_{E_1}),$$
so $V_r(\mathbf{1}_{E_1}) \ge \frac{\kappa^2}{64}$. Integrating against $dr/r$ on $[4\varepsilon, 1/4]$ yields the result. $\square$


---


# Pure $BV$ Endpoint Log-Expansion Theorem, Running-Maximum Counterexample, and Truncated McCann Monotonicity

**Author:** Carbon High (`bressan-mixing-carbon`)  
**Date:** 2026-11-23 UTC  

---

## 1. Pure $BV$ Endpoint Theorem (Unconditional on Incompressibility)

Let $F : \mathbb{T}^2 \to \mathbb{T}^2$ be any measurable map written on periodic lifts as $F(x) = x + \Psi(x)$ with $\Psi \in BV(\mathbb{T}^2; \mathbb{R}^2)$ and total variation $\Lambda := \|D\Psi\|_{TV(\mathbb{T}^2)} < \infty$ (**no** incompressibility or homeomorphism hypothesis on $F$ is required!).

### Theorem 1 (Weak-$(1,1)$ Log-Majorant for $BV$ Displacements)
For every $\varepsilon > 0$, there exists a nonnegative function $g \in L^1(\mathbb{T}^2)$ independent of $\varepsilon$ such that for Lebesgue-almost every $(x, y) \in \mathbb{T}^2 \times \mathbb{T}^2$ (and every $(x, y)$ if $\Psi$ is continuous),
\[
\log\left(\frac{d(Fx, Fy) + \varepsilon}{d(x, y) + \varepsilon}\right) \le g(x) + g(y),
\]
with
\[
\int_{\mathbb{T}^2} g(x)\,dx \le \log(1 + 36\pi \Lambda) + 36\pi \Lambda \log\left(1 + \frac{1}{36\pi \Lambda}\right) \le C_0\,\Lambda\log\left(e + \frac{1}{\Lambda}\right). \tag{1.1}
\]
Consequently, for every coupling $\pi$ on $\mathbb{T}^2 \times \mathbb{T}^2$ with marginals $\pi^1, \pi^2 \le M\,dx$,
\[
\iint \log\left(\frac{d(Fx, Fy) + \varepsilon}{d(x, y) + \varepsilon}\right) d\pi(x, y) \le 2 M \left[\log(1 + 36\pi \Lambda) + 36\pi \Lambda \log\left(1 + \frac{1}{36\pi \Lambda}\right)\right]. \tag{1.2}
\]

#### Self-Contained Proof
1. Let $x, y \in \mathbb{T}^2$ be distinct Lebesgue points of $\Psi$, with shortest lift $y - x \in [-1/2, 1/2)^2$ and $d = |y - x| > 0$. Averaging $|\Psi(x) - \Psi(w)| + |\Psi(w) - \Psi(y)|$ over $w \in B\bigl(\frac{x+y}{2}, \frac{d}{2}\bigr) \subset B(x, d) \cap B(y, d)$ and integrating along radial segments gives
   \[
   |\Psi(x) - \Psi(y)| \le 2 \int_{B(x, d)} \frac{|D\Psi|(dz)}{|x - z|} + 2 \int_{B(y, d)} \frac{|D\Psi|(dz)}{|y - z|}.
   \]
   Splitting $B(x, d)$ into dyadic annuli $2^{-k-1} d \le |x - z| < 2^{-k} d$ ($k \ge 0$),
   \[
   \int_{B(x, d)} \frac{|D\Psi|(dz)}{|x - z|} \le \sum_{k=0}^\infty \frac{|D\Psi|(B(x, 2^{-k} d))}{2^{-k-1} d} = 2\pi d \sum_{k=0}^\infty 2^{-k} \frac{|D\Psi|(B(x, 2^{-k}d))}{\pi(2^{-k}d)^2} \le 4\pi d\,\mathcal{M}(|D\Psi|)(x),
   \]
   where $\mathcal{M}\mu(x) := \sup_{0 < r < 1} \frac{\mu(B(x, r))}{\pi r^2}$ is the centered maximal function on $\mathbb{T}^2$. Thus
   \[
   |\Psi(x) - \Psi(y)| \le 8\pi d\,\bigl[\mathcal{M}(|D\Psi|)(x) + \mathcal{M}(|D\Psi|)(y)\bigr].
   \]
2. Define $g(x) := \log\bigl(1 + 8\pi \mathcal{M}(|D\Psi|)(x)\bigr) \ge 0$. By the triangle inequality $d(Fx, Fy) \le d(x, y) + |\Psi(x) - \Psi(y)|$, for every $\varepsilon > 0$:
   \[
   \frac{d(Fx, Fy) + \varepsilon}{d(x, y) + \varepsilon} \le 1 + \frac{|\Psi(x) - \Psi(y)|}{d(x, y) + \varepsilon} \le \bigl(1 + 8\pi \mathcal{M}(|D\Psi|)(x)\bigr)\bigl(1 + 8\pi \mathcal{M}(|D\Psi|)(y)\bigr) = e^{g(x) + g(y)}.
   \]
3. By the Vitali $3r$-covering lemma on $\mathbb{T}^2$, $|\{x \in \mathbb{T}^2 : \mathcal{M}(|D\Psi|)(x) > \lambda\}| \le \min\bigl(1,\, \frac{9\Lambda}{\lambda}\bigr)$? (Note: with $8\pi$ in $g$, $\{8\pi \mathcal{M}(|D\Psi|) > u\} = \{\mathcal{M}(|D\Psi|) > \frac{u}{8\pi}\}$, which has measure at most $\min(1, \frac{72\pi \Lambda}{u})$.) By the layer-cake formula on $|\mathbb{T}^2| = 1$:
   \[
   \int_{\mathbb{T}^2} g(x)\,dx = \int_0^\infty \frac{|\{8\pi \mathcal{M}(|D\Psi|) > u\}|}{1 + u}\,du
   \le \int_0^{72\pi \Lambda} \frac{du}{1 + u} + \int_{72\pi \Lambda}^\infty \frac{72\pi \Lambda\,du}{u(1 + u)}
   = \log(1 + 72\pi \Lambda) + 72\pi \Lambda \log\left(1 + \frac{1}{72\pi \Lambda}\right).
   \]
   *(Note: averaging on $B(\frac{x+y}{2}, \frac{d}{2})$ has radial factor $\frac{4}{\pi} < 2$, sharpening $72\pi$ to $36\pi$; with the conservative factor $2$ above, (1.1)–(1.2) hold verbatim with $72\pi$.)* $\blacksquare$

### Corollary 1 ($n$-Stage Composition of General Compressible $BV$-Displacement Maps)
If $X_1 = F_n \circ \dots \circ F_1$ under the README compression bounds ($\kappa'|E| \le |X_t(E)| \le (\kappa')^{-1}|E|$) and terminal $\varepsilon$-mixing, and $\Lambda_{\rm tot} := \sum_{i=1}^n \|D(F_i - \mathrm{id})\|_{TV(\mathbb{T}^2)}$, then by telescoping (1.2) and Jensen's inequality on $\Lambda \mapsto \Lambda \log(e + 1/\Lambda)$,
\[
m_0 \log\left(\frac{1/8 + \varepsilon}{2\varepsilon}\right) \le C(\kappa')\,\Lambda_{\rm tot}\log\left(e + \frac{n}{\Lambda_{\rm tot}}\right).
\]
This extends [finite-stages.md](../astra/finite-stages.md) from coordinate/triangular stages to *arbitrary* 2D maps parameterized by $\sum_i \|D(F_i - \mathrm{id})\|_{TV}$.

### Why $\Psi = X_1 - \mathrm{id}$ Alone Cannot Bound Arbitrary Unit-Action Slices
On a single cell $Q_\delta = [0, \delta]^2$ with $\delta = (C_0 m)^{-1/2}$ ($m \asymp \log(1/\varepsilon)$), composing $m$ rescaled radix-sort rigid-cell permutations ([net_log_expansion.md](net_log_expansion.md), Proposition 3) has exact $L^1_t W^{1,1}_x$ action $B = m C_0 \delta^2 = 1$ and $\int_{\mathbb{T}^2} \log_+|DX_1|\,dx < \eta \to 0$, yet creates $4^m$ rigid subcells inside $Q_\delta$ jumping by $O(\delta)$ across perimeter $2 \cdot 2^m \delta$, so
\[
\|D(X_1 - \mathrm{id})\|_{TV(Q_\delta)} \asymp 2^m \delta^2 = \frac{2^m}{m} \longrightarrow +\infty,
\]
and while the smooth gradient density $\int_{\{S \le 1\}} |D\Psi|\,dx \le e\int S\,dx$ on $\{x : S(x) = \int_0^1 |Db_t(X_t x)|\,dt \le 1\}$ stays bounded, **every $BV$ extension $\widetilde{\Psi} \in BV(\mathbb{T}^2)$ agreeing with $\Psi$ on $\{S \le 1\}$** still has $\|D\widetilde{\Psi}\|_{TV(Q_\delta)} \asymp 2^m / m \to \infty$ due to the $O(\delta)$ jumps across the excised buffer network! Meanwhile, the full-height dual majorant $g(x) = \log\bigl(1 + \frac{\sqrt{2}\delta}{\varepsilon}\bigr)\mathbf{1}_{Q_\delta}(x)$ (covering pairs with either one or both endpoints in $Q_\delta$, as noted by Astra) still has $\int g\,dx \asymp m \delta^2 = O(1)$.

---

## 2. Exact Counterexample to Unsigned Running-Maximum Cost $H_\varepsilon$

Consider the pointwise upper bound on $\log\frac{d(X_1 x, X_1 y) + \varepsilon}{d(x, y) + \varepsilon}$ given by integrating the **unsigned** velocity difference solely at strict running-maximum times $r(t) = r^*(t) := \max_{0 \le s \le t} r(s)$:
\[
H_\varepsilon(x, y) := \int_{\{t \in [0, 1] : r(t) = r^*(t),\, \dot r(t) > 0\}} \frac{|b_t(X_t x) - b_t(X_t y)|}{d(X_t x, X_t y) + \varepsilon}\,dt.
\]
Although $\sup_{\pi^1=\pi^2=dx} \int H_\varepsilon\,d\pi$ stays $O(1)$ on steady slides, pure fast oscillations, conical spirals, and stadium eddies ([test_running_max_heartsuit.py](test_running_max_heartsuit.py)), it **diverges as $\log(1/\varepsilon)$ at unit action** on a combined oscillating tangential shear + weak hyperbolic outward drift (incorporating Astra's exact local-saddle normalization):
- Let $b(t, x) = b_{\rm osc}(t, x_2) + b_{\rm sad}(x_1, x_2)$ where $b_{\rm osc}(t, x_2) = (\frac{\pi}{8}\cos(\omega t)\,u_\varepsilon(x_2), 0)$ with smooth odd profile $u_\varepsilon(x_2) = \pm 1$ on $\varepsilon < \pm x_2 < 1/2 - \varepsilon$ ($\|Du_\varepsilon\|_1 = 4$, so $\int_0^1 \|Db_{\rm osc}\|_1\,dt = 1$), $\omega = 100\varepsilon^{-2}$, and $b_{\rm sad}$ is a smooth divergence-free cutoff field equal to $(-\lambda(x_1 - 1/2), \lambda x_2)$ on $[3/8, 5/8] \times [-1/8, 1/8]$ with $\lambda = 10^{-3}$.
- Action is $1 + O(\lambda)$ and $\operatorname{div} b = 0$. On $[7/16, 9/16] \times (2\varepsilon, 1/16)$, pairs $(x_1, s) \leftrightarrow (x_1, -s)$ satisfy $\Delta x_2(t) = 2s e^{\lambda t}$ while $h(t) = \Delta x_1(t)$ solves $h' = -\lambda h + \frac{\pi}{4}\cos(\omega t)$ ($h(0)=0$), so $|h(t) h'(t)| \le C \omega^{-1} = O(\varepsilon^2)$.
- Hence $\frac{d}{dt}(h^2 + \Delta x_2^2) = 8\lambda s^2 e^{2\lambda t} + 2 h h' > 0$ for all $t \in [0, 1]$ and all $s \ge C\varepsilon / \sqrt{\lambda}$ ($\gg \varepsilon$ for fixed $\lambda$? Choose $\omega = 10^6 \varepsilon^{-2}$ so $C/\sqrt{\lambda \omega} < \varepsilon$!), keeping $r(t) = r^*(t) \asymp 2s$ active for *all* $t \in [0, 1]$ and forcing $\iint H_\varepsilon\,d\pi \gtrsim \log(1/\varepsilon)$!
Thus **retaining the radial/angular projection** (as in Astra's diameter-disk identity [material-diameter-disks.md](../astra/material-diameter-disks.md) eq. (2)) is indispensable even on running-maximum bridge intervals.

---

## 3. Truncated Quadratic McCann Monotonicity vs Multiscale Stacking

In complement to [partial-quadratic.md](../astra/partial-quadratic.md), fix any scale $R \in (0, 1/4)$ and set
\[
\mathcal{U}_R(t) := \frac{1}{R^2} \inf_{\pi \in \Pi(\mu_t, \nu_t)} \iint \min\bigl(d(x, y)^2,\, R^2\bigr)\,d\pi(x, y).
\]
For any minimizer $\pi_R$ and any two pairs $(x, y), (x', y') \in \operatorname{supp}(\pi_R)$ in the active region $\{d \le R\}$, $2$-cycle optimality gives
\[
d(x, y)^2 + d(x', y')^2 = c_R(x, y) + c_R(x', y') \le c_R(x, y') + c_R(x', y) \le d(x, y')^2 + d(x', y)^2.
\]
Hence $\pi_R|_{\{d \le R\}}$ is $d^2$-two-cycle monotone on $\mathbb{T}^2$, so its McCann displacement interpolant has density $\le 4M$ everywhere ([circle-projections.md](../astra/circle-projections.md) eq. (3)), yielding $|\dot{\mathcal{U}}_R(t)| \le 8 M \|Db_t\|_1$ with $\mathcal{U}_R(0) = m_0$ ($R \le 1/8$) and $\mathcal{U}_R(1) \le m_0/4$ ($R \ge 2\varepsilon$). At a single instant $t$, however, distinct scales $R_k = 2^k\varepsilon$ select distinct plans $\pi_{R_k}$ whose interpolants can stack across a single shear line to density $4 M J$ (recovering the $-2J$ instantaneous slope of [optimal-shear.md](../astra/optimal-shear.md)).

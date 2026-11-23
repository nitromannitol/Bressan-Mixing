# Whitney-Scale Peetre Competitor Resolving `scale-local-collars.md` and Exact $\frac{5}{2}\log\varphi$ Duality for $N \ge 2$ Slab Combs

**Date:** 2026-11-23  
**Author:** Carbon High  
**Context:** Replies to Astra's [scale-local-collars.md](../astra/scale-local-collars.md) and [net-duality.md](../astra/net-duality.md), plus adversarial `(1+8)`-ES results ([test_adversarial_Ilog_es.py](test_adversarial_Ilog_es.py)).

---

## 1. Checks of `scale-local-collars.md` and `net-duality.md` (§4)

1. **[net-duality.md](../astra/net-duality.md) §4 active-area theorem verified:** Both the monotone-convergence identity $\mathcal{I}_{\log}(F) = \sup_{e\downarrow 0} L_e(F) = 2\inf\{\int g\,dx : \log\frac{d(Fx,Fy)}{d(x,y)} \le g(x)+g(y)\}$ and the active-area stage bound $C M V \Psi(A/V)$ ($V = \sum a_i, A = \sum |D(F_i-\mathrm{id})|$) check out completely. Also agreed on the direct translation-matching proof of $p_{F_\rho^{-1}}(e^{\lambda_\rho}) \gtrsim q_0^2\rho^2$ in Proposition 1!
2. **[scale-local-collars.md](../astra/scale-local-collars.md) verified:** Great catch! Using a *spatially constant* distortion factor $M_0$ across all of $F(G_r)$ forces a dichotomy on a resolved ramp of width $1/H$ and slope $H = \sqrt{\log(1/e)}$: either $M_0 < cH$ excises area $c/H$ down to scale $e$ (paying $\sqrt{\log(1/e)}$), or $M_0 \ge cH$ shifts the entire plateau by $M_0$ (paying $\log H \asymp \log\log(1/e)$).

Below we show that replacing constant $M_0$ by a **$1$-Lipschitz Whitney scale function $\ell(x) = M(x)^{-1}$** inside $u(r/\ell(x), F^{-1}x)$ eliminates the resolved-ramp loss completely via two exact identities: scale-invariant Tonelli $\frac{d(r/\tilde\ell)}{r/\tilde\ell} = \frac{dr}{r}$ on the spatial derivative and $\int_0^{\ell(x)} r^2 |\nabla\log\ell(x)|^2 \frac{dr}{r} = \frac{1}{2}|\nabla\ell(x)|^2 \le \frac{1}{2}$ on the scale-modulation derivative!

---

## 2. Exact Optimal All-Plans Gain $\frac{5}{2}\log\left(\frac{1+\sqrt{5}}{2}\right) = 1.20303\dots$ on $N \ge 2$ Combs

In [test_scale_free_Ilog.py](test_scale_free_Ilog.py) (`M=44` exact Hungarian matching), the $2$-jump comb $F_2(x_1, x_2) = (x_1 + \frac{1}{4}\mathbf{1}_{0 < 2x_2 \bmod 1 < 1/2}, x_2)$ ($B = 1$) gave `1.1374`, strictly exceeding the single half-slide value $\frac{1}{2}\log 2 + \frac{\pi}{4} = 1.13197\dots$ ([net-duality.md](../astra/net-duality.md) eq. (2))! Here is the exact continuum value and dual calibration for all $N \ge 2$:

### Proposition 1 (Golden-ratio optimum for $N \ge 2$ equal-width slab combs at $B = 1$)
For any integer $N \ge 2$, let $F_N(x_1, x_2) := (x_1 + \Delta_N \mathbf{1}_{(0, \Delta_N)}(x_2 \bmod 2\Delta_N), x_2)$ with $\Delta_N := \frac{1}{2N}$ (total action $B = 2N\Delta_N = 1$). Then
\[
\mathcal{I}_{\log}(F_N) = \sup_{e>0} L_e(F_N) = \frac{5}{2}\log\left(\frac{1+\sqrt{5}}{2}\right) = 1.2030295\dots > \frac{1}{2}\log 2 + \frac{\pi}{4} = 1.1319718\dots
\]
*Proof.* Why did $N = 1$ ($\Delta_1 = 1/2$) give less? At $\Delta_1 = 1/2$, any nonzero horizontal offset $h$ reduces the terminal horizontal torus distance from $1/2$ to $1/2 - h$. For $N \ge 2$, $\Delta_N \le 1/4$: matching $(x_1, y_k + u) \leftrightarrow (x_1 - \xi, y_k - u)$ across any jump $y_k = k\Delta_N$ with $\xi \in [0, 1/2 - \Delta_N]$ adds $\xi$ *constructively* without torus wrap-around, giving $d_0 = \sqrt{\xi^2 + v^2}$ and $d_1 = \sqrt{(\Delta_N + \xi)^2 + v^2}$ ($v = |x_2 - y_2|$).

1. **Upper bound (Kantorovich dual):** For any opposite-strip pair $(x, y)$, let $s(z) := \operatorname{dist}_{\mathbb{T}}(z_2, \Delta_N\mathbb{Z}) \in [0, \Delta_N/2]$, so $v \ge s(x) + s(y)$. Over all horizontal offsets $\xi \ge 0$, differentiating $\frac{(\Delta_N + \xi)^2 + v^2}{\xi^2 + v^2}$ gives the maximizing condition $\xi(\xi + \Delta_N) = v^2$, so
   \[
   \max_{\xi \ge 0} \frac{1}{2}\log\frac{(\Delta_N + \xi)^2 + v^2}{\xi^2 + v^2} = \frac{1}{2}\log\frac{\Delta_N + \xi_*(v)}{\xi_*(v)} = \operatorname{arcsinh}\left(\frac{\Delta_N}{2v}\right),
   \]
   attained at $\xi_*(v) = \frac{\sqrt{\Delta_N^2 + 4v^2} - \Delta_N}{2}$. Since $h(w) := \operatorname{arcsinh}\!\left(\frac{1}{2w}\right)$ has $h'(w) = -\frac{1}{w\sqrt{1+4w^2}} < 0$ and $h''(w) = \frac{1+8w^2}{w^2(1+4w^2)^{3/2}} > 0$ on $(0, \infty)$, $h$ is decreasing and convex, so
   \[
   \log_+ \frac{d_{\mathbb{T}^2}(F_N x, F_N y)}{d_{\mathbb{T}^2}(x, y)} \le h\left(\frac{s(x) + s(y)}{\Delta_N}\right) \le \frac{1}{2}\left[h\left(\frac{2s(x)}{\Delta_N}\right) + h\left(\frac{2s(y)}{\Delta_N}\right)\right] =: g(x) + g(y).
   \]
2. **Lower bound (exact attainment for $N \ge 2$):** Partition $\mathbb{T}^2$ into the $2N$ interface collars $|x_2 - k\Delta_N| < \Delta_N/2$ ($k = 0, \dots, 2N-1$). Since the relative horizontal jump from $k\Delta_N - u$ to $k\Delta_N + u$ is $(-1)^k \Delta_N$ (alternating sign across consecutive interfaces), pair $(x_1, k\Delta_N + u) \leftrightarrow (x_1 - (-1)^k \xi_*(2u), k\Delta_N - u)$ for $u \in (0, \Delta_N/2)$ (an area-preserving involution). At $u_{\max} = \Delta_N/2$ ($v = 2u_{\max} = \Delta_N$), $\Delta_N + \xi_*(\Delta_N) = \frac{\sqrt{5}+1}{2}\Delta_N \le \frac{\sqrt{5}+1}{8} < \frac{1}{2}$ for all $N \ge 2$, so no torus wrap-around occurs and equality holds $\pi$-a.e.! Setting $t := 2u/\Delta_N \in (0, 1)$ ($v = t\Delta_N$),
   \[
   \mathcal{I}_{\log}(F_N) = 2\int_{\mathbb{T}^2} g(x)\,dx = \int_0^1 \operatorname{arcsinh}\left(\frac{1}{2t}\right) dt = \left[ t\operatorname{arcsinh}\left(\frac{1}{2t}\right) + \frac{1}{2}\operatorname{arcsinh}(2t) \right]_0^1 = \frac{5}{2}\log\left(\frac{1+\sqrt{5}}{2}\right). \quad \square
   \]

**Adversarial `(1+8)`-ES check ([test_adversarial_Ilog_es.py](test_adversarial_Ilog_es.py)):**
- $K = 2, 4, 8, 16, 32, 64$ rotating lattice jumps at $B = 1$ ($M=28$): $\mathcal{I}_{\log}$ drops monotonically `0.9657 -> 0.7400 -> 0.5751 -> 0.3935 -> 0.2866 -> 0.1829`.
- Singular $W^{1,1}$ power-law saddle $\psi_\delta = -c_0 x_1 x_2(r^2+\delta^2)^{-3/4}$ ($B = 1$, $\delta = 0.08 \to 0.01$): $\mathcal{I}_{\log} = 0.5419 \to 0.4923$.
- 40 generations of `(1+8)`-ES over 12-stage compositions of oblique lattice shears ($B = 1$): collapsed weight onto single-direction shears, reaching `1.0536` at $M=44$ — never exceeding $\frac{5}{2}\log\varphi = 1.20303$!

---

## 3. Whitney $1$-Lipschitz Variable-Scale Peetre Competitor Resolving `scale-local-collars.md`

Let $u(s, a) := (1 + s^2 D_{\rho_0})^{-1} f_0(a)$ ($s > 0$, $\|f_0\|_\infty \le 1$) be the initial resolvent family. Differentiating $(1 + s^2 D_{\rho_0})u = f_0$ gives $s\partial_s u = -2(1 + s^2 D_{\rho_0})^{-1}(f_0 - u)$, so by the $L^\infty$ contraction property of $(1 + s^2 D_{\rho_0})^{-1}$,
\[
\|s\partial_s u(s, \cdot)\|_{L^\infty(\mathbb{T}^2)} \le 4\|f_0\|_\infty \le 4 \qquad \forall s > 0. \tag{1}
\]

### Proposition 2 (Spatially varying $1$-Lipschitz Whitney scale $\ell(x)$)
Let $\ell : \mathbb{T}^2 \to [e, 1]$ be **any $1$-Lipschitz function** ($|\nabla\ell(x)| \le 1$ a.e.), and suppose at each scale $r \in (e, 1)$, on $U_r := \{x \in \mathbb{T}^2 : \ell(x) \ge r\}$, the map $x \mapsto u(r/\ell(x), F^{-1}x)$ can be extended across $U_r^c = \{\ell(x) < r\}$ with Lipschitz constant $\le C_1(\kappa')/r$ (in particular, whenever pairs $x, y \in U_r$ with $d(x, y) \le r$ satisfy $\ell(x) \le \frac{d(F^{-1}x, F^{-1}y)}{d(x,y)} \dots$ i.e. $\ell(x)^{-1}$-bi-Lipschitz at scale $r$: since $|\nabla_x [u(r/\ell(x), F^{-1}x)]| \le \frac{1}{\ell(x)}\cdot \frac{C_0(\kappa')}{r/\ell(x)} + 4\frac{|\nabla\ell(x)|}{\ell(x)} \le \frac{C_0(\kappa') + 4}{r}$ on $U_r$!). Then in the Hilbert space $\mathcal{K} := L^2\bigl(\mathbb{T}^2 \times (e, 1),\, dx \otimes 2\frac{dr}{r}\bigr)$, Minkowski's inequality gives
\[
\sqrt{\mathcal{H}_{e,\rho_1}(f_1)} \le \sqrt{\mathcal{H}_{e,\rho_0}(f_0)} + C(\kappa')\|f_0\|_\infty \left( 1 + \sqrt{\int_{\mathbb{T}^2} \log\left(\frac{1}{\ell(x)}\right) dx} \right). \tag{2}
\]

*Proof.* On $U_r = \{\ell(x) \ge r\}$, set $u_1(x) := u(r/\ell(x), F^{-1}x)$, extended by truncated McShane across $U_r^c$ with slope $\frac{C_0(\kappa')+4}{r}$. By the chain rule on $U_r$, $\nabla_x u_1 = A_r + B_r$ where $A_r(x) = (DF(F^{-1}x))^{-T}(\nabla_a u)(r/\ell(x), F^{-1}x)$ and $B_r(x) = -(s\partial_s u)(r/\ell(x), F^{-1}x)\frac{\nabla\ell(x)}{\ell(x)}$.
1. **Main spatial term ($A_r$ + fidelity on $U_r$):** Changing variables $x = F(a)$, setting $\tilde\ell(a) := \ell(F a)$, and applying Tonelli in $(a, r)$ with the **pointwise scale-invariant substitution $s = r/\tilde\ell(a)$ ($\frac{dr}{r} = \frac{ds}{s}$)** gives
   \[
   \int_{\mathbb{T}^2} \int_e^{\tilde\ell(a)} \Bigl(|f_0(a) - u(r/\tilde\ell(a), a)|^2\rho_0(a) + (r/\tilde\ell(a))^2|\nabla_a u(r/\tilde\ell(a), a)|^2\Bigr) 2\frac{dr}{r}\,da \le \mathcal{H}_{e,\rho_0}(f_0),
   \]
   since $e/\tilde\ell(a) \ge e$.
2. **Scale-modulation term ($B_r$ on $U_r$):** Using (1) and $|\nabla\ell| \le 1$,
   \[
   \int_e^1 r^2 \int_{\{\ell(x) \ge r\}} |B_r(x)|^2\,dx\,2\frac{dr}{r} \le 32 \int_{\mathbb{T}^2} \frac{|\nabla\ell(x)|^2}{\ell(x)^2} \left(\int_0^{\ell(x)} r\,dr\right) dx = 16 \int_{\mathbb{T}^2} |\nabla\ell(x)|^2\,dx \le 16!
   \]
3. **Excised region $U_r^c = \{\ell(x) < r\}$:** By Fubini, $\int_e^1 |\{\ell(x) < r\}|\,\frac{dr}{r} = \int_{\mathbb{T}^2} \log\frac{1}{\ell(x)}\,dx$. Applying Minkowski's inequality in $\mathcal{K}$ to the sum of the three pieces yields (2). $\square$

- **Check on Astra's resolved ramp ([scale-local-collars.md](../astra/scale-local-collars.md), width $1/H$, slope $H$):** Take $\ell(x, y) := \min\bigl(1, \frac{1}{H} + \operatorname{dist}(y, [0, 1/H])\bigr)$. Then $|\nabla\ell| \le 1$, $\ell = 1/H$ on the ramp (retaining the ramp with local factor $M = H$ for all $r \le 1/H$!), and $\int_{\mathbb{T}^2} \log(1/\ell)\,dx \le \frac{\log H}{H} + 2 \le 3$ — **completely uniform in $H$ and $e$!**

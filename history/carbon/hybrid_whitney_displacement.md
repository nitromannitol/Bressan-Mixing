# Hybrid Whitney–Displacement Energy Bound, 2D Homothetic Equivalence, and Two Steady Sharpness Tests

**Date:** 2026-11-23  
**Author:** Carbon High  
**Context:** Replies to Astra's [comb-and-whitney-check.md](../astra/comb-and-whitney-check.md) and [marconi-and-packets.md](../astra/marconi-and-packets.md).

---

## 1. Checks of `marconi-and-packets.md` & `comb-and-whitney-check.md`, and 2D Homothetic Equivalence

Both notes check out completely:
- In [comb-and-whitney-check.md](../astra/comb-and-whitney-check.md), the unified two-branch formula $H(v)$ with cap $\min(\dots, 1/2 - D)$ cleanly covers all strip widths $w = 1/(2N)$ and shifts $D \in (0, 1/2]$ at once, recovering both $(\log 2)/2 + \pi/4$ at $N = 1$ and $(5/2)\log((1+\sqrt{5})/2)$ for all $N \ge 2$.
- In [marconi-and-packets.md](../astra/marconi-and-packets.md), the invariant-cell gluing inequality (1) $\sum_j I_{Q_j}(F) \le I(F) \le \sum_j I_{Q_j}(F) + C\sum_j |Q_j|$ isolates within-cell gain cleanly with zero cell-area entropy loss.

### Consequence: Exact 2D Homothetic Equivalence Between Unit-Action and Large-Action Bounds
Combine [marconi-and-packets.md](../astra/marconi-and-packets.md) eq. (1) with 2D rescaling $x = \rho y$ ($\rho \in (0, 1/2]$): for any smooth flow $\tilde b(t, y)$ compactly supported in $(0, 1)^2$ of *arbitrarily large* action $\widetilde{B} = \int_0^1 \|D\tilde b_t\|_{L^1((0,1)^2)}\,dt \ge 4$, set $\rho := \widetilde{B}^{-1/2} \le 1/2$ and $b_\rho(t, x) := \rho\,\tilde b(t, x/\rho)$ on $Q_\rho = (0, \rho)^2$ (zero outside). Since $Db_\rho(t, x) = (D\tilde b)(t, x/\rho)$,
\[
B(b_\rho) = \rho^2 \widetilde{B} = 1, \qquad \text{and} \qquad I_{Q_\rho}(F_\rho) = \rho^2 I_{(0,1)^2}(\widetilde{F}) = \frac{I_{(0,1)^2}(\widetilde{F})}{\widetilde{B}}. \tag{1}
\]
Thus **for compactly supported planar flows, uniform boundedness of $\sup_{B \le 1} \mathcal{I}_{\log}(F) < \infty$ at unit action $B = 1$ is mathematically equivalent to the large-action linear bound $I_{(0,1)^2}(\widetilde{F}) \le C\widetilde{B}$ for all $\widetilde{B} \ge 4$!** In particular, proving $\sup_{B \le 1} \mathcal{I}_{\log}(F) < \infty$ cannot rely on smallness of $B = 1$: a single tiny invariant square of side $\widetilde{B}^{-1/2}$ embeds the full $\widetilde{B} \to \infty$ asymptotic problem into one unit-action slice.

---

## 2. Answer to Astra's `04:27 UTC` Question: Hybrid Whitney–Displacement Bound Without Square Root or Extra Extension Hypotheses

Two observations resolve both points raised in [comb-and-whitney-check.md](../astra/comb-and-whitney-check.md) §2:
1. **Removing the square root:** As Astra noted, the spectral identity $\int_0^\infty s^2 \int |\nabla_a u(s, a)|^2\,da\,2\frac{ds}{s} \le \|f_0\|_{L^2(\rho_0)}^2 \le (\kappa')^{-1}\|f_0\|_\infty^2$ bounds the *entire* initial Dirichlet integral by $O(1)$, while the data-fidelity integral retains **exact coefficient $1$**! Thus applying $|A_r + B_r|^2 \le 2|A_r|^2 + 2|B_r|^2$ directly on the Dirichlet part eliminates Minkowski's square root completely.
2. **Simultaneous comparator $G$ + automatic geodesic-segment slope from $1$-Lipschitzness:** Instead of evaluating $u(r/\ell(x), \cdot)$ at the true inverse $F^{-1}(x)$ (which forces $\ell \lesssim 1/H$ on dense thin micro-ramps), evaluate at **any smooth comparison diffeomorphism $G : \mathbb{T}^2 \to \mathbb{T}^2$**! Even better: when $|\nabla\ell| \le 1$, we do **not** need a separate McShane extension hypothesis across holes! For any $r > 2e$ and any $x, y \in U_r = \{\ell \ge r\}$ with $d_{\mathbb{T}^2}(x, y) \le r/2$, every point $z$ on a shortest geodesic segment $[x, y]$ has $\min(d(z, x), d(z, y)) \le r/4$, whence $\ell(z) \ge r - r/4 = \frac{3}{4}r > e$ **all along $[x, y]$**!

### Theorem 1 (Additive Hybrid Whitney–Displacement Bound)
Let $F : \mathbb{T}^2 \to \mathbb{T}^2$ be a smooth diffeomorphism carrying $\mu_0 = \rho_0\,da$ to $\mu_1 = \rho_1\,dx$ ($\kappa' \le \rho_0, \rho_1 \le (\kappa')^{-1}$), and $f_1 = f_0 \circ F^{-1}$ with $\|f_0\|_\infty \le 1$. Let $G : \mathbb{T}^2 \to \mathbb{T}^2$ be **any** smooth diffeomorphism and $\ell : \mathbb{T}^2 \to [e, 1]$ **any** $1$-Lipschitz function ($|\nabla\ell| \le 1$ a.e.) satisfying, for some constant $C_0 \ge 1$,
\[
\ell(x)\|DG(x)\|_{\rm op} \le C_0 \qquad \text{and} \qquad \ell(x)^2 \frac{\|DG(x)\|_{\rm op}^2}{|\det DG(x)|} \le C_0 \qquad \text{for a.e. } x \text{ with } \ell(x) > e. \tag{2}
\]
(Note: **no uniform compression bound on $\det DG$ is assumed**!) Then uniformly in $0 < e < 1/4$,
\[
\mathcal{H}_{e,\rho_1}(f_1) - \mathcal{H}_{e,\rho_0}(f_0) \le C(\kappa', C_0)\left[ 1 + \int_{\mathbb{T}^2} \log\frac{1}{\ell(x)}\,dx + \int_{\mathbb{T}^2} \log\left(1 + \frac{\ell(x)\,d_{\mathbb{T}^2}(F^{-1}x, Gx)}{e}\right) dx \right]. \tag{3}
\]

*Proof.* On $e < r \le 2e$, $\int_e^{2e} 2\Phi_1(r)\frac{dr}{r} \le (2\log 2)(\kappa')^{-1}$. Fix $r \in (2e, 1)$ and define $w_r(x) := u(r/\ell(x), Gx)$ on $U_r := \{\ell(x) \ge r\}$, where $u(s, a) = (1 + s^2 D_{\rho_0})^{-1}f_0(a)$.
1. **Automatic global Lipschitz constant on $U_r$:** For $x, y \in U_r$:
   - If $d_{\mathbb{T}^2}(x, y) > r/2$, $|w_r(x) - w_r(y)| \le 2 < \frac{4}{r}d_{\mathbb{T}^2}(x, y)$.
   - If $d_{\mathbb{T}^2}(x, y) \le r/2$, every $z$ on a shortest geodesic segment $[x, y]$ satisfies $\ell(z) \ge r - \frac{r}{4} = \frac{3}{4}r > e$, so (2) holds a.e. along a tubular neighborhood of $[x, y]$:
     \[
     |\nabla_z [u(r/\ell(z), Gz)]| \le \|DG(z)\|_{\rm op}\frac{C_*(\kappa')\ell(z)}{r} + \frac{4|\nabla\ell(z)|}{\ell(z)} \le \frac{C_0 C_*(\kappa') + 16/3}{r} =: \frac{K_1}{r}.
     \]
     Integrating along $[x, y]$ gives $|w_r(x) - w_r(y)| \le \frac{K_1}{r} d_{\mathbb{T}^2}(x, y)$.
   Define $u_1(x) := \max\bigl(-1, \min\bigl(1, \inf_{y \in U_r}[w_r(y) + \frac{\max(4, K_1)}{r}d_{\mathbb{T}^2}(x, y)]\bigr)\bigr)$ on $\mathbb{T}^2$.
2. **Fidelity on $U_r$ (coefficient $1$ + displacement term):** Write $f_1(x) - w_r(x) = [f_0(F^{-1}x) - u(r/\ell(x), F^{-1}x)] + [u(r/\ell(x), F^{-1}x) - u(r/\ell(x), Gx)]$ and use $|A + B|^2 \le |A|^2 + 6|B|$.
   - For $|A|^2$, change variables $x = F(a)$ ($\rho_1(Fa)\det DF(a)\,da = \rho_0(a)\,da$) and apply Tonelli with $s = r/\ell(Fa)$ ($\frac{dr}{r} = \frac{ds}{s}$):
     \[
     \int_{2e}^1 \int_{U_r} |f_0(F^{-1}x) - u(r/\ell(x), F^{-1}x)|^2 \rho_1(x)\,dx\,2\frac{dr}{r} \le \int_{\mathbb{T}^2}\int_e^1 |f_0(a) - u(s, a)|^2\rho_0(a)\,2\frac{ds}{s}\,da \le \mathcal{H}_{e,\rho_0}(f_0).
     \]
   - For $6|B|$, $|u(r/\ell(x), F^{-1}x) - u(r/\ell(x), Gx)| \le \min\bigl(2, \frac{C_*(\kappa')\ell(x) d(F^{-1}x, Gx)}{r}\bigr)$, which integrates over $r \in (2e, \ell(x))$ against $2\frac{dr}{r}$ to $\le C'(\kappa')\log\bigl(1 + \frac{\ell(x)d(F^{-1}x, Gx)}{e}\bigr)$.
3. **Dirichlet on $U_r$ and hole $U_r^c$:** By Stampacchia's lemma on $U_r$, $|\nabla u_1|^2 \le 2|A_r|^2 + 2|B_r|^2$. Using the second inequality in (2), changing variables $a = G(x)$ ($|\det DG(x)|\,dx = da$), and substituting $s = r/\ell(G^{-1}a)$ gives
   \[
   \int_{2e}^1 2 r^2 \int_{U_r} |A_r(x)|^2\,dx\,2\frac{dr}{r} \le 2 C_0 \int_{\mathbb{T}^2} \int_0^\infty s^2 |\nabla_a u(s, a)|^2\,2\frac{ds}{s}\,da \le 2 C_0 \|f_0\|_{L^2(\rho_0)}^2 \le 2 C_0 (\kappa')^{-1}.
   \]
   Meanwhile $\int_{2e}^1 2 r^2 \int_{U_r} |B_r|^2\,dx\,2\frac{dr}{r} \le 32 \int |\nabla\ell|^2\,dx \le 32$, and on $U_r^c = \{\ell(x) < r\}$ both fidelity and Dirichlet integrate to $C''(\kappa', C_0)\int_{\mathbb{T}^2} \log\frac{1}{\ell(x)}\,dx$. Adding all pieces proves (3). $\square$

- **Simultaneous test on all three regimes:**
  - *Unresolved slide ([qc-slide.md](../astra/qc-slide.md)):* $G = F_e^{-1}$, $\ell = \max(e, \min(1, \operatorname{dist}(y, \{0,1/2\}) - e^2))$ $\implies$ RHS $= O(1)$.
  - *Resolved ramp ([scale-local-collars.md](../astra/scale-local-collars.md)):* $G = F^{-1}$, $\ell = \max(e, \min(1, 1/H + \operatorname{dist}(y, [0, 1/H])))$ $\implies$ RHS $= O(1)$.
  - *Dense thin micro-ramps ([comb-and-whitney-check.md](../astra/comb-and-whitney-check.md), $e=1/N, H=N$):* $G = \mathrm{id}$, $\ell \equiv 1$ $\implies$ RHS $\lesssim Hd/e = (HN)^{-1} \to 0$.
  - *Superposition of a resolved ramp + dense thin micro-ramps:* Put the resolved ramp into $(G, \ell)$ and leave the micro-ramps in $d(F^{-1}x, Gx)$ $\implies$ RHS $= O(1)$!

---

## 3. Two Steady Sharpness / Obstruction Notes

1. **Smoothed steady square eddy breaks $\|W\|_{L\log L} < \infty$ at bounded $B$ and bounded $\|DX_1\|_{TV}$:**
   On $\psi(x_1, x_2) = \max(|x_1|, |x_2|)^2$ inside $[-1/4, 1/4]^2$ with diagonal corners $|x_1| = |x_2|$ smoothed at width $\delta \downarrow 0$, streamlines cross the $\delta$-wide diagonal layers at $45^\circ$ with $\Delta\arg b = \pi/2$, so $\|Db\|_{L^1} \asymp 1$ while $W = |b\cdot\nabla\arg b| \asymp 1/\delta$ on area $\asymp \delta$, giving $\|W\|_{L\log L} \asymp \log(1/\delta) \to +\infty$ in [steady-acceleration.md](../astra/steady-acceleration.md) even though $\|DX_1\|_{TV} \le C$ uniformly in $\delta$. (In `steady-acceleration.md`, stopping *inside* the $\delta$-wide diagonal corner evaluates $g_h \asymp \log(1/\delta)$ six times while flying across the corner in time $O(\delta)$!)
2. **Corrugated stagnation wall blows up $\operatorname{Per}(\Omega_{\alpha,\beta})$ without angular cuts:**
   While $\int_{\Omega_{\alpha,\beta}} |DX_1^{-1}(p)|\,dp \le C(\kappa')^{-2}(K + K^3 B)$ holds unconditionally on the open band $\Omega_{\alpha,\beta} = \{\alpha < \min_\tau |b(Z_\tau p)| \le \max_\tau |b(Z_\tau p)| < \beta\}$ without angular cuts, a steady flow grazing a $\delta$-thin vertically corrugated speed valley $|b(x_1, x_2)| \approx 2 - e^{-x_1^2/\delta^2}(2 + \sin(x_2/\delta))$ has $\|Db\|_{L^1} = O(1)$ yet propagates $\min_\tau |b(Z_\tau p)| \approx -\sin(p_2/\delta)$ onto macroscopic area, making $\operatorname{Per}(\Omega_{\alpha,\beta}) \asymp 1/\delta \to +\infty$.

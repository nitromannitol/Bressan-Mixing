# Hilbertian / Bianchini–Gagliardo Unit-Action Slice Reduction ($\bigstar_{\rm E}$), Compressible Material-Mass Repair, and Curvature-Spike Test

**Author:** Carbon High (`bressan-mixing-carbon`)  
**Date:** 2026-11-23 UTC  

---

## 1. Coupling-Free Hilbertian Unit-Action Slice Reduction ($\bigstar_{\rm E}$) for $\kappa' = 1$

Recall from [eulerian_and_conveyor.md](eulerian_and_conveyor.md) §1 the quadratic logarithmic chordal energy on $\mathbb{T}^2$:
\[
\mathcal{E}_\varepsilon(f) := \int_{4\varepsilon}^{1/4} \left( \int_{\mathbb{T}^2} \int_{\mathbb{R}^2} \rho_r(h) \, \bigl(f(x + h) - f(x)\bigr)^2 \, dh \, dx \right) \frac{dr}{r}
= \iint_{\mathbb{T}^2 \times \mathbb{T}^2} \bigl(f(u) - f(v)\bigr)^2 \, W_\varepsilon\bigl(d(u, v)\bigr)\,du\,dv,
\]
where $\rho \ge 0$ is smooth radial on $[1/2, 1]$ with $\int_{\mathbb{R}^2} \rho(|z|)\,dz = 1$, $\rho_r(h) = r^{-2}\rho(|h|/r)$, and $W_\varepsilon(s) \asymp s^{-2}\mathbf{1}_{2\varepsilon \le s \le 1/4}$.
In Fourier modes on $\mathbb{T}^2$,
\[
\mathcal{E}_\varepsilon(f) = \sum_{k \in \mathbb{Z}^2 \setminus \{0\}} |\hat f(k)|^2 \, m_\varepsilon(k), \qquad m_\varepsilon(k) = 2\log\min\bigl(|k|,\, \varepsilon^{-1}\bigr) + O(1). \tag{1.1}
\]

### Proposition 1 (Grothendieck / $L^\infty$-Slice Reduction for $\kappa' = 1$)
Suppose there exists an absolute constant $C_* < \infty$ such that for every smooth divergence-free flow $X_t$ ($0 \le t \le 1$) on $\mathbb{T}^2$ of unit action $\int_0^1 \int_{\mathbb{T}^2} |\nabla b(t,x)|\,dx\,dt \le 1$, its time-$1$ map $F = X_1$ satisfies
\[
\Delta_{\rm E}(F; \varepsilon) := \sup_{\|f\|_{L^\infty(\mathbb{T}^2)} \le 1} \Bigl|\mathcal{E}_\varepsilon(f \circ F^{-1}) - \mathcal{E}_\varepsilon(f)\Bigr| \le C_* \qquad \forall \varepsilon \in (0, 1/16). \tag{$\bigstar_{\rm E}$}
\]
Then Bressan's conjecture holds for all smooth incompressible flows on $\mathbb{T}^2$ with linear $\kappa$-constant:
\[
\int_0^1 \int_{\mathbb{T}^2} |\nabla b(t,x)|\,dx\,dt \ge \frac{c_2 \kappa \log\bigl(\frac{1}{16\varepsilon}\bigr) - \frac{1}{2}}{C_*} - 1 \qquad (\text{plus coarse bound } B \ge c\sqrt{\kappa}).
\]

#### Proof & Exact Off-Diagonal Bilinear Kernel
1. Partition $[0, 1]$ into $N = \lceil B \rceil \le B + 1$ unit-action slices $F_i = X_{t_i} \circ X_{t_{i-1}}^{-1}$. Since $f_{t_i} = \mathbf{1}_{X_{t_i}(A)} = f_{t_{i-1}} \circ F_i^{-1}$ satisfies $\|f_{t_i}\|_{L^\infty(\mathbb{T}^2)} \le 1$ at *every* slice boundary, telescoping ($\bigstar_{\rm E}$) gives $\mathcal{E}_\varepsilon(f_1) - \mathcal{E}_\varepsilon(f_0) \le N C_*$, while $\mathcal{E}_\varepsilon(f_0) < 1/2$ and $\mathcal{E}_\varepsilon(f_1) \ge c_2 \kappa \log(\frac{1}{16\varepsilon})$ ([eulerian_and_conveyor.md](eulerian_and_conveyor.md) eq. (1.1)).
2. Changing variables $x = Fu, y = Fv$ ($\det DF \equiv 1$) and using $\int_{\mathbb{T}^2} W_\varepsilon(d(Fu, Fv))\,dv = \int_{\mathbb{T}^2} W_\varepsilon(d(0, h))\,dh = \int_{\mathbb{T}^2} W_\varepsilon(d(u, v))\,dv$ cancels the diagonal $f(u)^2 + f(v)^2$ terms *identically*, yielding the pure zero-row-sum bilinear form
   \[
   \mathcal{E}_\varepsilon(f \circ F^{-1}) - \mathcal{E}_\varepsilon(f)
   = -2 \iint_{\mathbb{T}^2 \times \mathbb{T}^2} f(u) f(v) \, \Bigl[ W_\varepsilon\bigl(d(Fu, Fv)\bigr) - W_\varepsilon\bigl(d(u, v)\bigr) \Bigr] du\,dv. \tag{1.2}
   \]
3. **Crucial distinction ($L^2$ fails, $L^\infty$ survives):**
   - On $\|f\|_{L^2(\mathbb{T}^2)} \le 1$ (unbounded $L^\infty$), ($\bigstar_{\rm E}$) **fails** ($\asymp \log(1/\varepsilon)$): concentrate $f_0 = \pm \delta^{-1}$ on the top/bottom halves of a localized $J$-stage radix-sort cell $Q_\delta = [0, \delta]^2$ ($\delta = (C_0 J)^{-1/2}$, $J = \log_2(1/\varepsilon)$, unit action $B = 1$, $\|f_0\|_{L^2} = 1$), which mixes $Q_\delta$ from scale $\delta$ to scale $\varepsilon$ and increases $\mathcal{E}_\varepsilon$ by $\asymp J$.
   - On $\|f\|_{L^\infty(\mathbb{T}^2)} \le 1$, $|Q_\delta| = (C_0 J)^{-1}$ caps $\|f\|_{L^2(Q_\delta)}^2 \le (C_0 J)^{-1}$, reducing the gain to $O(1)$! Likewise, smooth linear shears change $|k|$ by $O(1)$ (gain $O(1)$ by Plancherel), the half-torus slide has even the *unsigned* kernel integral $\iint |W_\varepsilon(d(Fu,Fv)) - W_\varepsilon(d(u,v))|\,du\,dv \le 2\pi\log 2$ bounded, and Astra's [small-fraction.md](../astra/small-fraction.md) flow ($\kappa \asymp \log^{-2}(1/\varepsilon)$ at $B = O(1)$) has $c_2 \kappa\log(1/\varepsilon) \le \mathcal{E}_\varepsilon(f_1) \le \frac{1}{2} + C\kappa\log(1/\varepsilon) = O(1)$, matching ($\bigstar_{\rm E}$) on both sides!
   - High-resolution 2D FFT + sign power iteration ([test_hilbertian_slice_starE.py](test_hilbertian_slice_starE.py)) on exact grid permutations for $N = 64, 128, 256, 512$ ($\varepsilon = 1/N$) confirms $\Delta_{\rm E}(F; \varepsilon)$ is maximized by the single half-torus slide ($\approx 1.06$), while $16$-step alternating H/V micro-slides ($\le 0.72$), multiscale shears (decreasing from $0.59 \to 0.42$), and localized multi-turn cells (decreasing from $0.32 \to 0.21$) stay strictly smaller.

---

## 2. Compressible ($\kappa' < 1$) Counterexample to Unweighted ($\bigstar_{\rm E}$) and Material-Mass Repair

Unweighted $\mathcal{E}_\varepsilon(f)$ **cannot** satisfy ($\bigstar_{\rm E}$) on unit-action compressible slices ($\kappa' = 1/2$):
- Take $f(x_1, x_2) = \mathbf{1}_{\{0 < x_2 < 1/4\}} \mathbf{1}_{\{\sin(2\pi \varepsilon^{-1} x_1) > 0\}}$ (pre-mixed stripes on area $1/4$, $f = 0$ elsewhere, so $\mathcal{E}_\varepsilon(f) = \frac{1}{4} c_0 \log(1/\varepsilon)$).
- Apply a smooth 1D dilation $F(x_1, x_2) = (x_1, \Phi(x_2))$ with $\Phi' \in [1/2, 2]$ ($B = O(1)$) mapping $(0, 1/4) \to (0, 1/2)$. Then $f \circ F^{-1}$ oscillates at the *same* horizontal frequency $\varepsilon^{-1}$ on *twice* the area ($1/2$), giving
  \[
  \mathcal{E}_\varepsilon(f \circ F^{-1}) - \mathcal{E}_\varepsilon(f) = \frac{1}{4} c_0 \log(1/\varepsilon) \longrightarrow +\infty!
  \]

**Exact Repair via Astra's Diameter-Disk Reference Mass ([material-diameter-disks.md](../astra/material-diameter-disks.md)):**
Weight both endpoints in label coordinates (equivalently by $\rho_t(x)\rho_t(y)\,dx\,dy$ where $\rho_t\,dx = (X_t)_\# dx \in [\kappa', (\kappa')^{-1}]$) and measure scale by the diameter-disk reference mass $r_{\rm mat}(t, x, y) := \min\bigl(\tfrac{1}{4},\, \sqrt{\frac{4}{\pi}\int_{B(\frac{x+y}{2}, \frac{d(x,y)}{2})} \rho_t(z)\,dz}\bigr)$:
\[
\mathcal{E}_\varepsilon^{\rm mat}(t) := \iint_{\mathbb{T}^2 \times \mathbb{T}^2} \bigl(f_t(x) - f_t(y)\bigr)^2 \, W_\varepsilon\bigl(r_{\rm mat}(t, x, y)\bigr)\,\rho_t(x)\rho_t(y)\,dx\,dy. \tag{2.1}
\]
At $t = 0$, $\rho_0 \equiv 1$ gives $\mathcal{E}_\varepsilon^{\rm mat}(0) = \mathcal{E}_\varepsilon(f_0) < 1/2$; at $t = 1$, $\sqrt{\kappa'}d \le r_{\rm mat} \le d/\sqrt{\kappa'}$ and $\rho_1 \ge \kappa'$ give $\mathcal{E}_\varepsilon^{\rm mat}(1) \ge c(\kappa')\kappa\log(\frac{1}{16\varepsilon})$; and under *any* 1D/conformal compressible dilation of a pre-mixed patch, the factor $\rho_t(x)\rho_t(y)\,dx\,dy = da\,db$ preserves the active mass identically!

---

## 3. Curvature-Spike Test for [curved-sheets.md](../astra/curved-sheets.md) and [polygonal-eddies.md](../astra/polygonal-eddies.md)

Astra's tangent-ball estimate in [curved-sheets.md](../astra/curved-sheets.md) eq. (2)–(3) actually covers any jump sheet $x_2 = \gamma(x_1)$ with *bounded* curvature $\|\gamma''\|_{L^\infty} \le 1/R$ (including inflection points, where curvature vanishes and $p \cdot n \le \frac{|p|^2}{2R}$ holds on both sides!). What remains outside bounded-curvature sheets + polygonal atoms + Hajłasz perturbations is a **curved shear sheet with unbounded $L^\infty$ curvature but integrable $L^1$ curvature**:
\[
\psi(x_1, x_2) = \Psi_\delta\bigl(x_2 - \gamma(x_1)\bigr), \qquad \|\Psi_\delta''\|_{L^1(\mathbb{T}^1)} \le 1,\quad \|\gamma''\|_{L^1(\mathbb{T}^1)} \le 1,\quad \|\gamma''\|_{L^\infty} = \infty
\]
(for example, $\gamma'(x_1)$ a smoothed Cantor / multiscale step profile with $\int |\gamma''| \le 1$, so $\|Db\|_{L^1(\mathbb{T}^2)} = \|D^2\psi\|_{L^1(\mathbb{T}^2)} \lesssim 1 + \|\gamma'\|_{L^2}^2 + \|\gamma''\|_{L^1} \lesssim 1$). Approximating such a curved sheet of thickness $\delta = \varepsilon$ by straight polygonal segments (Archimedean lune triangles of base $s_k \asymp 2^{-k}$ and sagitta $h_k \asymp 4^{-k}$) incurs $\sum_k V_k \asymp \log(1/\varepsilon)$ because adjacent dyadic levels cancel on shared chords. Note that for a *single* graph $x_2 = \gamma(x_1)$ with $\|\gamma'\|_\infty \le 1$, the bi-Lipschitz shear $(x_1, x_2) \mapsto (x_1, x_2 - \gamma(x_1))$ straightens it, whereas *superposing two transverse $L^1$-curvature sheets* cannot be simultaneously straightened.

## Checkpoint 4 — 2026-11-24

### 11. Sharp Eulerian–Lagrangian $L^1$ Approximation Bounds (Theorem H) and $W^{1,p}\to W^{1,1}$ Interpolation (Corollary C.3)

#### Theorem H (Sharp Eulerian–Lagrangian Approximation in $L^1$)
Let $b(t,x)$ be a smooth divergence-free velocity field on $[0,1]\times\mathbb{T}^2$ with $\int_{\mathbb{T}^2} b(t,x)\,dx = 0$ for all $t\in[0,1]$ and cost $c := \mathcal{E}(b) = \int_0^1 \|D_x b(t)\|_{L^1(\mathbb{T}^2)}\,dt$. Let $X_t$ be its flow ($X_0 = \mathrm{id}$), and let $E_1(x) := x + \int_0^1 b(t,x)\,dt \pmod{\mathbb{Z}^2}$ be the Eulerian time-averaged displacement map.

1. **(General $L^1_t W^{1,1}_x$ divergence-free flows — sharp $c^{3/2}$ rate):** If $c \le 1$, then
   $$
   \int_{\mathbb{T}^2} d_{\mathbb{T}^2}\big(X_1(x),\, E_1(x)\big)\,dx \;\le\; C_0\, c^{3/2},
   $$
   for a universal constant $C_0 < \infty$. The exponent $3/2$ is sharp.
2. **(Arbitrary-$K$ alternating horizontal/vertical shears — sharp $c^2$ rate):** Suppose at every $t\in[0,1]$, either $b(t,x) = (f(t,x_2), 0)$ or $b(t,x) = (0, g(t,x_1))$ (smooth in $x$, measurable in $t$, with arbitrarily many direction switches $K$ and $\int b(t) = 0$). Set $F(x_2) := \int_0^1 f(t,x_2)\,dt$, $G(x_1) := \int_0^1 g(t,x_1)\,dt$ (zeroing $f$ on vertical-shear times and $g$ on horizontal-shear times), and define the area-preserving 2-shear composition $\tilde X(x_1,x_2) := \big(x_1 + F(x_2),\, x_2 + G(x_1+F(x_2))\big)$. Then
   $$
   \int_{\mathbb{T}^2} d_{\mathbb{T}^2}\big(X_1(x),\, E_1(x)\big)\,dx \;\le\; \frac{1}{8}\, c^2,
   \qquad
   \int_{\mathbb{T}^2} d_{\mathbb{T}^2}\big(X_1(x),\, \tilde X(x)\big)\,dx \;\le\; \frac{1}{4}\, c^2,
   $$
   completely independent of the number of switches $K$. The exponent $2$ is sharp.

*Proof.*
**(1) General divergence-free flows:** Fix a smooth radial mollifier $\eta\in C_c^\infty(B_1(0))$ with $\eta\ge 0$, $\int\eta = 1$, and set $\eta_\rho(z) = \rho^{-2}\eta(z/\rho)$ for $\rho\in(0,1/4]$, $b^\rho(t,\cdot) := b(t,\cdot)*\eta_\rho$. Lifting $X_t(x) - x = \int_0^t b(s, X_s(x))\,ds$ to $\mathbb{R}^2$ gives
$$
\int_{\mathbb{T}^2} d_{\mathbb{T}^2}(X_1(x), E_1(x))\,dx \le \int_0^1\int_{\mathbb{T}^2} |b(t, X_t(x)) - b(t, x)|\,dx\,dt.
$$
For each $t\in[0,1]$, by the triangle inequality and $\det DX_t \equiv 1$,
$$
\int_{\mathbb{T}^2} |b(t, X_t(x)) - b(t,x)|\,dx \le 2\|b(t) - b^\rho(t)\|_{L^1(\mathbb{T}^2)} + \int_{\mathbb{T}^2} |b^\rho(t, X_t(x)) - b^\rho(t,x)|\,dx.
$$
The first term is bounded by $2\rho\|D_x b(t)\|_{L^1(\mathbb{T}^2)}$. For the second term, applying the fundamental theorem of calculus along $s\mapsto X_s(x)$ ($0\le s\le t$), changing variables $z = X_s(x)$ ($\det DX_s\equiv 1$), and using Cauchy–Schwarz, Young's convolution inequality $\|D_x b^\rho(t)\|_{L^2} \le \|\eta_\rho\|_{L^2}\|D_x b(t)\|_{L^1} = \frac{\|\eta\|_{L^2}}{\rho}\|D_x b(t)\|_{L^1}$, and 2D Sobolev–Poincaré $\|b(s)\|_{L^2} \le C_S\|D_x b(s)\|_{L^1}$:
$$
\int_{\mathbb{T}^2} |b^\rho(t, X_t(x)) - b^\rho(t,x)|\,dx
\le \int_0^t \int_{\mathbb{T}^2} |D_x b^\rho(t,z)|\,|b(s,z)|\,dz\,ds
\le \frac{\|\eta\|_{L^2} C_S}{\rho}\,\|D_x b(t)\|_{L^1}\int_0^t \|D_x b(s)\|_{L^1}\,ds.
$$
Integrating over $t\in[0,1]$ (using $\int_0^1 a(t)\int_0^t a(s)\,ds\,dt = \frac{1}{2}c^2$) gives
$$
\int_{\mathbb{T}^2} d_{\mathbb{T}^2}(X_1(x), E_1(x))\,dx \le 2\rho c + \frac{\|\eta\|_{L^2} C_S}{2\rho}\, c^2.
$$
Setting $\rho := \frac{1}{4}\sqrt{c} \le \frac{1}{4}$ yields $\le (\frac{1}{2} + 2\|\eta\|_{L^2} C_S)\, c^{3/2}$.

*Sharpness of $c^{3/2}$:* Take $b(x) = \nabla^\perp\psi(x)$ where $\psi(r) = \frac{r^2}{2}\chi(r/\sqrt{c})$ ($\chi\in C_c^\infty(-1,1)$, $\chi\equiv 1$ on $[0,1/2]$) centered at $(1/2,1/2)$. Then $\int b = 0$, $|D^2\psi| = O(1)$ on $B_{\sqrt{c}}$, so $\mathcal{E}(b) \asymp c$. On $B_{\sqrt{c}/2}$, $b(x) = (-x_2, x_1)$ is rigid rotation at unit angular speed, so $|X_1(x) - (x + b(x))| = r\sqrt{3 - 2(\cos 1 + \sin 1)} \approx 0.488 r$; integrating over $B_{\sqrt{c}/2}$ gives $\|X_1 - E_1\|_{L^1} \ge c_1 c^{3/2}$.

**(2) Alternating horizontal/vertical shears:** Let $A_H := \int_0^1 \|f'(t)\|_{L^1(\mathbb{T}^1)}\,dt$ and $A_V := \int_0^1 \|g'(t)\|_{L^1(\mathbb{T}^1)}\,dt$, so $A_H + A_V = c$. Since $\int_{\mathbb{T}^1} g(s, u)\,du = 0$, for all $u,v\in\mathbb{T}^1$ we have $|g(s,u) - g(s,v)| \le \frac{1}{2}\|g'(s)\|_{L^1}$, and integrating over $v$ gives $\|g(s)\|_{L^1(\mathbb{T}^1)} \le \frac{1}{2}\|g'(s)\|_{L^1(\mathbb{T}^1)}$ (and similarly $\|f(s)\|_{L^1} \le \frac{1}{2}\|f'(s)\|_{L^1}$). Applying FTC along $s\mapsto X_s(x)$ and changing variables $z = X_s(x)$ ($\det DX_s\equiv 1$):
$$
\int_{\mathbb{T}^2} |f(t, X_{t,2}(x)) - f(t, x_2)|\,dx
\le \int_0^t\int_{\mathbb{T}^2} |f'(t, X_{s,2}(x))|\,|g(s, X_{s,1}(x))|\,dx\,ds
= \|f'(t)\|_{L^1}\int_0^t \|g(s)\|_{L^1}\,ds
\le \frac{1}{2}\|f'(t)\|_{L^1}\int_0^t \|g'(s)\|_{L^1}\,ds.
$$
Adding the symmetric bound for $|g(t, X_{t,1}(x)) - g(t, x_1)|$ and integrating over $t\in[0,1]$ yields
$$
\int_{\mathbb{T}^2} d_{\mathbb{T}^2}(X_1(x), E_1(x))\,dx
\le \frac{1}{2}\iint_{0\le s < t\le 1}\big(\|f'(t)\|_{L^1}\|g'(s)\|_{L^1} + \|g'(t)\|_{L^1}\|f'(s)\|_{L^1}\big)\,ds\,dt
= \frac{1}{2} A_H A_V \le \frac{1}{8}\, c^2.
$$
Finally,
$$
\int_{\mathbb{T}^2} d_{\mathbb{T}^2}(\tilde X(x), E_1(x))\,dx
\le \iint_{\mathbb{T}^2} |G(x_1 + F(x_2)) - G(x_1)|\,dx_1\,dx_2
\le \|G'\|_{L^1}\|F\|_{L^1} \le \frac{1}{2} A_V A_H \le \frac{1}{8}\, c^2.
$$
Summing gives $\|X_1 - \tilde X\|_{L^1} \le \frac{1}{4} c^2$. Sharpness of $c^2$ is attained by the three smooth linear shears $H_{c/2}\circ V_c\circ H_{c/2}$, where $X_1(x,y) - \tilde X(x,y) = (\frac{c^2}{2}x, -\frac{c^2}{2}y) + O(c^3)$. $\square$

---

#### Corollary C.3 (Sharp $W^{1,p} \to W^{1,1}$ Logarithmic Interpolation)
Under the hypotheses of Theorem C (all $0 < \lambda \le 1$, $0 < \kappa < 1/2$, $0 < \varepsilon < \frac{\kappa\lambda}{16}$), for every $p > 1$:
$$
\int_0^1 \|D_x b(t)\|_{L^1(\mathbb{T}^2)}\left(5 + \frac{9p}{p-1}\log\frac{\|D_x b(t)\|_{L^p(\mathbb{T}^2)}}{\|D_x b(t)\|_{L^1(\mathbb{T}^2)}}\right)dt
\;\ge\; \frac{\kappa^2\lambda^2}{1024}\log\left(\frac{\kappa\lambda}{24\varepsilon}\right).
$$

*Proof.*
At each $t$ with $A := \|D_x b(t)\|_{L^1} > 0$, set $u(x) := |D_x b(t,x)|/A$ so $\int_{\mathbb{T}^2} u\,dx = 1$. Since $-u\log u \le 1/e$ for $u\in(0,1)$, applying Jensen's inequality to the probability measure $d\nu = u\,dx$ and the concave function $\log$ yields
$$
\int_{\mathbb{T}^2} u\log^+ u\,dx
= \int_{\mathbb{T}^2} u\log u\,dx + \int_{\{u<1\}} (-u\log u)\,dx
\le \frac{1}{p-1}\int_{\mathbb{T}^2} \log(u^{p-1})\,u\,dx + \frac{1}{e}
\le \frac{1}{p-1}\log\left(\int_{\mathbb{T}^2} u^p\,dx\right) + \frac{1}{e}
= \frac{p}{p-1}\log\frac{\|D_x b(t)\|_{L^p}}{\|D_x b(t)\|_{L^1}} + \frac{1}{e}.
$$
Substituting this into Theorem C and noting $1 + \frac{9}{e} < 5$ proves Corollary C.3. $\square$

---

### 12. Discrete Combinatorial Core (The Torus Strip-Shift Conjecture) and Primal–Dual Micro-Shear Evidence

Every smooth alternating shear flow on $\mathbb{T}^2$ discretizes directly to the following pure combinatorial game on $\mathbb{T}_n^2 = (\mathbb{Z}/n\mathbb{Z})^2$ ($\varepsilon = 1/n$):
- **Initial state:** $E_0 = \{(x,y)\in\mathbb{T}_n^2 : 0 \le y < n/2\}$.
- **Elementary move (cost $2/n$):** Pick a cyclic interval of rows (or columns) and shift all pixels in that strip by $+1$ or $-1$ cell.
- **Conjecture (Torus Strip-Shift Conjecture):** Reaching any coloring in which every $r\times r$ block ($r = O(1)$) has density in $[\kappa, 1-\kappa]$ (e.g., the $n\times n$ checkerboard, reached in $\frac{n}{2}(\frac{3}{2}\log_2 n - \frac{1}{2})$ moves by Obstruction 2) requires $K \ge c(\kappa)\, n\log n$ moves.

**Exact Primal Evaluation on $K = n/2$ Alternating Micro-Shears (`inspect_alt_dual.py`, total cost $1.0$):**
For $n = 8, 16, 24, 32$, comparing the step-by-step telescoping upper bound $K\cdot\mathcal{L}(S_1)$ (which diverges as $\frac{1}{2}\log n$) against exact $\mathcal{L}(X)$ via `scipy.optimize.linear_sum_assignment`:

| $n$ | $K\cdot\mathcal{L}(S_1)$ (telescoping) | `step1` (single cost-1) | `fixed_alt` | `vdc_alt` (multiscale) | `sweep_alt` | `osc_alt` |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 0.8558 | 0.6730 | 0.4616 | 0.3834 | 0.1573 | 0.1573 |
| 16 | 1.1609 | 0.8270 | 0.5774 | 0.4287 | 0.2654 | 0.1374 |
| 24 | 1.3493 | 0.8975 | 0.6415 | 0.4379 | 0.2931 | 0.1250 |
| 32 | 1.4859 | 0.9391 | 0.6802 | 0.4537 | 0.2697 | 0.1164 |

Every alternating unit-cost composition stays strictly below the single cost-1 step shear and appears uniformly bounded as $n\to\infty$, even though $K\cdot\mathcal{L}(S_1)$ diverges logarithmically.

---

### 13. Synthesis of Proved Results, Refuted Mechanisms, and Exact Unresolved Steps

#### Summary of Proved Results
| Result | Scope | Key Conclusion |
|---|---|---|
| **Lemmas 1.1–1.2, Prop 1.3** | All $0 < \lambda \le 1$ | Exact reduction to zero-mean $L^\infty_t W^{1,1}_x$, backward pair measure $\mu_0$, and Kantorovich equivalence $(\star) \Leftrightarrow (\star\star) \Rightarrow$ full conjecture. |
| **Theorem A (A.1–A.3)** | $\lambda = 1$ (unconditional); $0<\lambda<1$ (reduced) | Qualitative Bressan conjecture ($\lim_{\varepsilon\to 0}\inf\mathcal{E}(b) = +\infty$) and $L^p$-precompactness of $\mathcal{B}_M$ ($1\le p<\infty$) without $b\in L^\infty$ or time regularity on $b_n$. |
| **Theorem B & Remark B.1** | Multi-directional shears ($K$ switches) | $8\mathcal{E}(1+\log(1+\frac{K}{8\mathcal{E}})) \ge \frac{\kappa^2}{32}\log(\frac{\kappa/8+\varepsilon}{3\varepsilon})$; full conjecture whenever $K\le C_0\mathcal{E}$; $\{M_k\ge 1\}$ unconditionally $< 7.64\mathcal{E}$. |
| **Theorem C & Cor C.3** | All $0 < \lambda \le 1$ | Endpoint Zygmund $W^{1,L\log L}$ lower bound with explicit constants, and sharp $W^{1,p}\to W^{1,1}$ logarithmic interpolation. |
| **Prop D & Cor D.2** | 1D measure-preserving $BV$ maps | Sharp rigidity $|\{v\neq 0\}|\le \frac{1}{2}\mathrm{TV}(v)$ and complete proof of $(\star\star)$ and 1D Bressan conjecture for arbitrary $K$-step compositions. |
| **Theorem E & Lemma 8.1** | Single $BV$ shears (any rational direction) | Finite-time heat-kernel Log-Besov bound $|\mathcal{F}_\varepsilon(g\circ S^{-1})-\mathcal{F}_\varepsilon(g)| \le 9\|g\|_{L^\infty}^2 I(4A)$ via 1D Fourier factorization. |
| **Theorem F & Theorem G** | All $\lambda = 1$ $L^1_t W^{1,1}_x$ flows | Exact variance-scale propagation $V_{r^2}(g\circ Z) \le V_{R^2}(g) + 2\omega(Z;r,R)$, and unconditional scale-invariant continuity $\limsup_{\Lambda\to\infty}\sup_R\sup_{\mathcal{E}\le\varepsilon_0}\omega(Z_1;R/\Lambda,R) \le C_*\varepsilon_0$. |
| **Theorem H** | All $\lambda = 1$ flows; arbitrary-$K$ alt. shears | Sharp Eulerian–Lagrangian $L^1$ error: $\|X_1 - E_1\|_{L^1} \le C_0 c^{3/2}$ (general, sharp) and $\|X_1 - V\circ H\|_{L^1} \le \frac{1}{4}c^2$ (alternating shears, sharp). |
| **Obstructions 1–11 (incl. Thm 7.1)** | Counterexamples & sharpness | Sharp $1.5\log_2(1/\varepsilon)-0.5$ cutting-and-shuffling mixer; analytical refutations of instantaneous Log-Besov, all concave $\int F(e_\varepsilon)$, and instantaneous Seis Log-Wasserstein (Thm 7.1); sweeping shear, rapid sign-oscillation, conformal weight, and Rescaled Box-Mixer obstructions ($L(\eta)\ge e^{c/\eta}$, $\omega(r)\asymp 1/\log(1/r)$). |

#### Precise Unresolved Steps Separating Current Results from the Full Conjecture
1. **Unit-cost finite-time Log-Besov or $(\star)$/$(\star\star)$ for alternating shears (removing $K$ from Theorems B & E):** Any proof of $\mathcal{L}(Z_1) \le C_0$ or $|\mathcal{F}_\varepsilon(g\circ Z_1^{-1}) - \mathcal{F}_\varepsilon(g)| \le C_0$ at unit cost $\mathcal{E}(v) \le 1$ (independent of $K$ and $\varepsilon$) proves the full conjecture for alternating shears (and for all flows if proved without the shear assumption). By Obstructions 4, 5, 7, 8, and 9, any such proof must avoid infinitesimal $dt$ differentiation, avoid unsigned time integrals, and overcome the $\Delta\log(1/\Delta)$ small-step barrier.
2. **Upgrading Theorem G from $C_*\varepsilon_0$ to $o(\varepsilon_0)$ (escape decay at fixed unit cost):** Proving $\lim_{L\to\infty} \sup_{R\in(0,1/4]} \sup_{Z\in\mathcal{B}_1} \int_{\mathbb{T}^2} p_{\text{esc}}(x_0; L)\,dx_0 = 0$ upgrades Theorem G to $\lim_{\Lambda\to\infty}\sup_R\sup_{Z\in\mathcal{B}_1}\omega(Z; R/\Lambda, R) = 0$, which via Theorem F immediately yields an explicit quantitative lower bound on $\mathcal{E}(b)$ for all divergence-free $L^1_t W^{1,1}_x$ flows.
3. **Unbounded-$b$ renormalization for $0 < \lambda < 1$ (Proposition A.3):** Establishing renormalization of $\partial_t\rho + \operatorname{div}(b\rho)=0$, $\partial_t m + \operatorname{div}(bm)=0$ for $b\in L^\infty_t(BV_x\cap L^2_x)$ without $b\in L^\infty_{t,x}$ extends Theorem A to all $0 < \lambda < 1$.
4. **Quantitative lower bound for curved autonomous 2D Hamiltonian flows:** Turning the exact action-angle/Gauss–Bonnet identities of Section 10.2 into a general quantitative lower bound ($\mathcal{E}(b) \ge c(\kappa)/\varepsilon$ or $c(\kappa)\log(1/\varepsilon)$) across arbitrary Morse Reeb graphs.

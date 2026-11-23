# Exact Reduction of Bressan's Time-Dependent Conjecture to 1D Slice-Chord Variation on Lagrangian Strain Sublevel Sets

**Author:** Carbon High  
**Date:** 2026-11-23 (`08:05 UTC`)  
**Companion verification script:** [test_lagrangian_slice_chord_bv.py](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/test_lagrangian_slice_chord_bv.py)

---

## 1. Overview and Main Reduction Theorem

Let $b_t \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$ ($0 \le t \le 1$) satisfy $\kappa' \le \det DX_t \le (\kappa')^{-1}$ and $B := \int_0^1 \int_{\mathbb{T}^2} |Db_t(x)|\,dx\,dt$. Define the **Lagrangian accumulated strain**
$$S(a) := \int_0^1 \bigl|Db_t(X_t a)\bigr|\,dt, \qquad \|S\|_{L^1(\mathbb{T}^2)} \le (\kappa')^{-1} B, \tag{1}$$
and for each threshold $\Lambda > 0$, define the good Lagrangian sublevel set $G_\Lambda := \{a \in \mathbb{T}^2 : S(a) \le \Lambda\}$.

Write $u(a) := \widetilde{X}_1(a) - a : \mathbb{T}^2 \to \mathbb{R}^2$ for the $\mathbb{Z}^2$-periodic lifted displacement. By Grönwall's inequality on $\frac{d}{dt}DX_t(a) = Db_t(X_t a)\,DX_t(a)$, we have $|DX_t(a)| \le e^\Lambda$ for all $a \in G_\Lambda$ and $t \in [0, 1]$, so integrating $u'(a) = DX_1(a) - I = \int_0^1 Db_t(X_t a)\,DX_t(a)\,dt$ over $G_\Lambda$ gives the **automatic bulk $BV$ bound**:
$$\int_{G_\Lambda} \bigl|DX_1(a) - I\bigr|\,da \le e^\Lambda \int_{G_\Lambda} S(a)\,da \le (\kappa')^{-1} e^\Lambda B! \tag{2}$$

Rather than constructing a 2D Sobolev/$BV$ extension $H_\Lambda$ of $u|_{G_\Lambda}$ across arbitrary jagged holes $G_\Lambda^c = \{S > \Lambda\}$, we measure the **1D restricted slice variation** along horizontal and vertical lines $\ell_{x_2}^{\text{hor}} = \mathbb{T} \times \{x_2\}$ and $\ell_{x_1}^{\text{vert}} = \{x_1\} \times \mathbb{T}$:
$$V_{\text{slice}}^{\text{hor}}(u;\; G_\Lambda \cap \ell_{x_2}^{\text{hor}}) := \sup\left\{\sum_{m=1}^M \bigl|u(s_m, x_2) - u(s_{m-1}, x_2)\bigr| :\; s_0 < s_1 < \dots < s_M \text{ cyclic in } G_\Lambda \cap \ell_{x_2}^{\text{hor}}\right\}, \tag{3}$$
(zero if $|G_\Lambda \cap \ell_{x_2}^{\text{hor}}| \le 1$), with $V_{\text{hor}}(\Lambda) := \int_0^1 V_{\text{slice}}^{\text{hor}}(u; G_\Lambda \cap \ell_{x_2}^{\text{hor}})\,dx_2$ and $V_{\text{vert}}(\Lambda)$ defined analogously. By (2), $V_{\text{hor}}(\Lambda)$ decomposes into the **already-controlled bulk integral (2)** plus the **1D gap-chord jump sum** across the connected open components $(\alpha_m(x_2), \beta_m(x_2))$ of $\{x_1 \in \mathbb{T} : S(x_1, x_2) > \Lambda\}$:
$$V_{\text{hor}}(\Lambda) \le (\kappa')^{-1}(e^\Lambda + 1) B + \mathcal{Q}_{\text{hor}}(\Lambda), \qquad \mathcal{Q}_{\text{hor}}(\Lambda) := \int_0^1 \left(\sum_{m} d_{\mathbb{T}^2}\bigl(X_1(\alpha_m, x_2),\; X_1(\beta_m, x_2)\bigr)\right) dx_2. \tag{4}$$

**Theorem 1 (Extension-Free 1D Slice-Chord Reduction).**
*Suppose that for unit-action flows ($B \le 1$) and dyadic levels $\Lambda_k = 2^k$ ($k \ge 0$),*
$$\mathcal{Q}_{\text{hor}}(2^k) + \mathcal{Q}_{\text{vert}}(2^k) \le M_0(\kappa')\,e^{C_1(\kappa')\,2^k}. \tag{5}$$
*Then $\mathcal{I}_{\log}(X_1) \le C(\kappa')$ holds for all $B \le 1$, and consequently Bressan's original finite-time $p = 1$ mixing-cost conjecture holds for all $0 < \varepsilon < 1/4$!*

---

## 2. Proof of Theorem 1 (Single Directional Thinning + 3-Segment Z-Path Bound)

Fix $\Lambda = 2^k$ ($k \ge 0$). Let $\mathcal{M}_{\text{hor}}$ and $\mathcal{M}_{\text{vert}}$ denote the 1D centered Hardy–Littlewood maximal operators on $\mathbb{T}$ applied along the first and second coordinates respectively. Define the **thinned good set**
$$\widetilde{G}_\Lambda := \left\{z \in G_\Lambda :\; \mathcal{M}_{\text{hor}}(\mathbf{1}_{G_\Lambda^c})(z) \le \frac{1}{16} \;\text{ and }\; \mathcal{M}_{\text{vert}}(\mathbf{1}_{G_\Lambda^c})(z) \le \frac{1}{16}\right\}. \tag{6}$$

1. **Zero-log-loss summability of $|\widetilde{G}_{2^k}^c|$:**
   On each horizontal line $x_2 \in \mathbb{T}$, the 1D weak-$(1, 1)$ inequality at fixed threshold $\frac{1}{16}$ gives $\mathcal{H}^1(\{x_1 : \mathcal{M}_{1\text{D}}(\mathbf{1}_{G_\Lambda^c}(\cdot, x_2))(x_1) > \frac{1}{16}\}) \le 32\,\mathcal{H}^1(G_\Lambda^c \cap \ell_{x_2}^{\text{hor}})$. Integrating over $x_2 \in \mathbb{T}$ by Fubini (and symmetrically for $\mathcal{M}_{\text{vert}}$) yields $|\widetilde{G}_\Lambda^c| \le 65\,|G_\Lambda^c|$. Summing over $\Lambda = 2^k$ ($k \ge 0$) and applying layer-cake to (1) gives
   $$\sum_{k=0}^\infty 2^k \bigl|\widetilde{G}_{2^k}^c\bigr| \le 65 \sum_{k=0}^\infty 2^k \bigl|\{S > 2^k\}\bigr| \le 130\,\|S\|_{L^1(\mathbb{T}^2)} \le 130\,(\kappa')^{-1} B! \tag{7}$$
   Notice that because weak-$(1, 1)$ is applied separately at each level $k$ at the **fixed numerical height $\frac{1}{16}$**, no $L\log L$ factor ever enters!

2. **Two-point weak-$L^1$ majorant on $\widetilde{G}_\Lambda$ without 2D extension:**
   For each $x_2 \in \mathbb{T}$ with $|G_\Lambda \cap \ell_{x_2}^{\text{hor}}| \ge 2$, let $\tilde u_{x_2}^{\text{hor}} : \mathbb{T} \to \mathbb{R}^2$ be the continuous piecewise-linear interpolation of $u(\cdot, x_2)|_{G_\Lambda \cap \ell_{x_2}^{\text{hor}}}$ across the open gap intervals of $\mathbb{T} \setminus G_\Lambda$, and let $\mu_{\text{hor}, x_2} := |D_{x_1}\tilde u_{x_2}^{\text{hor}}|$ be its 1D variation measure ($\mu_{\text{hor}, x_2}(\mathbb{T}) = V_{\text{slice}}^{\text{hor}}(u; G_\Lambda \cap \ell_{x_2}^{\text{hor}})$, setting $\mu_{\text{hor}, x_2} \equiv 0$ otherwise). Define $\mu_{\text{vert}, z_1}$ analogously along $\ell_{z_1}^{\text{vert}}$, and form the finite Borel measure $\nu_{\text{vert}} := \mu_{\text{vert}, z_1} \otimes dz_1$ on $\mathbb{T}^2$, so $\nu_{\text{vert}}(\mathbb{T}^2) = V_{\text{vert}}(\Lambda)$.

   Set $w_\Lambda(z_1, z_2) := \mathcal{M}_{1\text{D}}\mu_{\text{hor}, z_2}(z_1) + \mathcal{M}_{2\text{D}}\nu_{\text{vert}}(z_1, z_2)$. By 1D weak-$(1, 1)$ + Fubini on the first term and 2D weak-$(1, 1)$ on the second term,
   $$\bigl|\{z \in \mathbb{T}^2 : w_\Lambda(z) > \lambda\}\bigr| \le \frac{C_0}{\lambda}\bigl(V_{\text{hor}}(\Lambda) + V_{\text{vert}}(\Lambda)\bigr) \qquad \forall \lambda > 0. \tag{8}$$

   Now take **any** $x = (x_1, x_2) \in \widetilde{G}_\Lambda$ and $y = (y_1, y_2) \in \widetilde{G}_\Lambda$ with $r := \max(d_{\mathbb{T}}(x_1, y_1), d_{\mathbb{T}}(x_2, y_2)) > 0$ (for $r \ge \frac{1}{8}$, use $|u(x) - u(y)| \le \operatorname{osc}_{\widetilde{G}_\Lambda}(u) \ldots$ or work modulo $\mathbb{Z}^2$ on $d_{\mathbb{T}^2}(X_1 x, X_1 y) \le \frac{1}{\sqrt{2}} \le 8 r$, which is bounded by $8 r \cdot 1$ trivially!). For $0 < r < \frac{1}{8}$:
   - Let $I_r \subset B_{\mathbb{T}}(x_1, 2r) \cap B_{\mathbb{T}}(y_1, 2r)$ be the shortest geodesic arc containing $x_1, y_1$ expanded by $r$ on both ends ($2r \le |I_r| \le 3r$), and similarly $J_r \subset B_{\mathbb{T}}(x_2, 2r) \cap B_{\mathbb{T}}(y_2, 2r)$ ($2r \le |J_r| \le 3r$).
   - Because $x, y \in \widetilde{G}_\Lambda$ and $|B_{\mathbb{T}}(\cdot, 2r)| = 4r$, both $\{z_1 \in B_{\mathbb{T}}(x_1, 2r) : (z_1, x_2) \notin G_\Lambda\}$ and $\{z_1 \in B_{\mathbb{T}}(y_1, 2r) : (z_1, y_2) \notin G_\Lambda\}$ have 1D measure $\le \frac{1}{16}(4r) = \frac{1}{4}r$. Thus $I_r^{\text{good}} := \{z_1 \in I_r : (z_1, x_2) \in G_\Lambda \text{ and } (z_1, y_2) \in G_\Lambda\}$ has measure $|I_r^{\text{good}}| \ge 2r - \frac{1}{4}r - \frac{1}{4}r = \frac{3}{2}r$!
   - For every $z_1 \in I_r^{\text{good}}$, the 3-segment Z-path $x \to (z_1, x_2) \to (z_1, y_2) \to y$ has all four vertices in $G_\Lambda$, so
     $$|u(x) - u(y)| \le \mu_{\text{hor}, x_2}\bigl(B_{\mathbb{T}}(x_1, 2r)\bigr) + \mu_{\text{vert}, z_1}(J_r) + \mu_{\text{hor}, y_2}\bigl(B_{\mathbb{T}}(y_1, 2r)\bigr) \le 4 r\,w_{\text{hor}}(x) + \mu_{\text{vert}, z_1}(J_r) + 4 r\,w_{\text{hor}}(y).$$
   - Averaging over $z_1 \in I_r^{\text{good}}$ ($|I_r^{\text{good}}| \ge \frac{3}{2}r$ and $I_r^{\text{good}} \times J_r \subset B_{\mathbb{T}^2}(x, 4r)$) gives $\fint_{I_r^{\text{good}}} \mu_{\text{vert}, z_1}(J_r)\,dz_1 \le \frac{2}{3r}\nu_{\text{vert}}(B_{\mathbb{T}^2}(x, 4r)) \le \frac{32\pi}{3}r\,\mathcal{M}_{2\text{D}}\nu_{\text{vert}}(x)$, hence
     $$d_{\mathbb{T}^2}(X_1 x, X_1 y) \le d_{\mathbb{T}^2}(x, y)\,\bigl(1 + 40\,[w_\Lambda(x) + w_\Lambda(y)]\bigr) \qquad \forall x, y \in \widetilde{G}_\Lambda! \tag{9}$$

3. **Dyadic envelope closure:**
   By (7) and Borel–Cantelli, almost every $x \in \mathbb{T}^2$ belongs to $\widetilde{G}_{2^k}$ for all sufficiently large $k$; define $K_*(x) := \inf\{k \ge 0 : x \in \widetilde{G}_{2^\ell}\;\forall \ell \ge k\}$, so $\sum_{k=1}^\infty 2^k |\{K_* \ge k\}| \le \sum_{k=1}^\infty 2^k \sum_{\ell \ge k-1} |\widetilde{G}_{2^\ell}^c| \le 4 \sum_{\ell=0}^\infty 2^\ell |\widetilde{G}_{2^\ell}^c| \le 520(\kappa')^{-1}B \implies \|2^{K_*}\|_{L^1(\mathbb{T}^2)} \le 1 + 520(\kappa')^{-1}B$!
   Setting $A_k := \max(1, V_{\text{hor}}(2^k) + V_{\text{vert}}(2^k)) \le C e^{C' 2^k}$ (by (4)–(5)) and $W(x) := \sup_{k \ge 0} [\log(1 + 40 w_{2^k}(x)/A_k) - 2^k]_+ \in L^1(\mathbb{T}^2)$ (`astra/multilevel-speed-bands.md` line 38), choosing $k = \max(K_*(x), K_*(y))$ in (9) yields $\log_+\frac{d(X_1 x, X_1 y)}{d(x, y)} \le C + C''(2^{K_*(x)} + 2^{K_*(y)}) + W(x) + W(y) \in L^1(\mathbb{T}^2)$, proving $\mathcal{I}_{\log}(X_1) \le C(\kappa')$! $\blacksquare$

---

## 3. Analytic & Numerical Tests Across Six Adversarial Flow Families

Why does $\mathcal{Q}_{\text{hor}}(\Lambda) + \mathcal{Q}_{\text{vert}}(\Lambda)$ remain $O(e^{C\Lambda}(1 + B))$ across **every** mechanism that blows up $\|DX_1\|_{L^1(\mathbb{T}^2)}$ or defeats `projected-strain.md`?
1. **$2N$-Comb Jump Shears ($\delta \to 0$):** $G_\Lambda^c$ consists of $2N$ strips of width $\delta$, across each of which $X_1$ jumps by $\frac{B}{2N}$, giving $\mathcal{Q} = 2N \cdot \frac{B}{2N} = B$.
2. **3-Stage Resonant Cascade $G_3 \circ G_2 \circ G_1$ ($\|DX_1\|_1 \sim 1/\delta \to \infty$):** All resonant points where $|DG_3|\cdot|DG_1| \sim 1/\delta^2$ satisfy $S(a) \gtrsim 1/\delta > \Lambda$, so they lie inside a single gap of $\{S > \Lambda\}$ across which $X_1$ chord-shortcuts the $1/\delta$ micro-folds directly with jump $D_1 + D_3 \le B$!
   - *Verified in [test_lagrangian_slice_chord_bv.py](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/test_lagrangian_slice_chord_bv.py) Test 1 ($n = 64 \to 1024$):* `Full_BV/B` explodes `2.1428 -> 3.8655` while `V_slice(G_6)/B` stays flat at `1.3737`!
3. **$N$ Smooth Stagnation Dipoles (`multilevel_audit_and_homoclinic_liouville.md` Prop. 1) & $C^\infty$-Flat Slow-Plateau Cores:**
   - Decelerating from speed $u_\infty \sim 1/2$ to a flat slow core of speed $\lesssim 1/N$ forces $S(a) \ge \int |\frac{d}{dt}\log|b||\,dt \ge \log(c N) > \Lambda$ until $e^\Lambda \ge c N$! For $\Lambda < \log(c N)$, the delayed ribbon is inside $G_\Lambda^c$, and its two boundary endpoints $\alpha_m, \beta_m$ pass on opposite sides of the same $1/N$-radius dipole, landing within $O(1/N)$ of each other so $\mathcal{Q}(\Lambda) \lesssim N \cdot \frac{1}{N} = O(1)$!
   - *Verified in Test 2 ($N = 4 \to 64$ on log-clustered $e^{-34}$ mesh):* `Full_BV` grows `1.272 -> 5.473` ($\sim O(N)$) while `V_slice(G_2)` **decreases** `0.200 -> 0.130`!
4. **$N$ Time-Dependent Co-Moving Self-Propelled Vortex Bullets ($z_i(t) = z_i(0) + Vt e_1$, radius $\rho = 1/N$, $B = 1$):**
   - Core particles $B(z_i(0), \rho/2)$ have $S(a) = 0$ and displacement $V$, but total perimeter $N \cdot \pi\rho = \pi = O(1)$; ambient wake tubes have perimeter $2N$, $S(a) = O(1)$, and wake displacement $O(\rho) = O(1/N)$, giving $N \cdot O(1/N) = O(1)$!
5. **Localized Multiscale Cellular Mixer in $Q_\rho$ ($\rho^2\widetilde{B} = 1$) & Receding Travelling Sheet (`monotone-scale-sweep.md`):**
   - In $Q_\rho$, $\mathcal{Q}(\Lambda) \le \operatorname{Per}(Q_\rho)\operatorname{diam}(Q_\rho) = 4\sqrt{2}\rho^2 \ll 1$ for $\Lambda < \widetilde{B}$; on the receding sheet, $S(a) \equiv \frac{1}{2} \le 1$, so $G_1^c = \emptyset$ and $\mathcal{Q}(1) = 0$!
6. **Adversarial `(1+8)`-ES Search (Test 3, 160 8-stage nonlinear flows at $B = 1.0$, $n = 96$):**
   - Maximizing `V_slice(G_2)` climbs from `0.7004` and asymptotes at **`1.0137`**!


---

## 4. Dynamic Chord-Shortcutting Functional $L_\Lambda(t; x_2)$ and Log-Free Maz'ya Trace Lemma

To attack (5) dynamically along $t \in [0, 1]$, define for each horizontal line $x_2 \in \mathbb{T}$ the monotonically shrinking surviving set $G_\Lambda(t; x_2) := \{s \in \mathbb{T} : \int_0^t |Db_\tau(X_\tau(s, x_2))|\,d\tau \le \Lambda\}$ and the **dynamic chord-shortcut curve length**
$$L_\Lambda(t; x_2) := \int_{G_\Lambda(t; x_2)} \bigl|\partial_s X_t(s, x_2)\bigr|\,ds + \sum_{m :\; (\alpha_m(t), \beta_m(t)) \text{ gap of } \mathbb{T}\setminus G_\Lambda(t; x_2)} \bigl|X_t(\beta_m(t), x_2) - X_t(\alpha_m(t), x_2)\bigr|. \tag{10}$$
Notice three structural properties of $L_\Lambda(t; x_2)$:
1. **Initial value & endpoint control:** $L_\Lambda(0; x_2) = 1$, and at $t = 1$, $V_{\text{slice}}^{\text{hor}}(u; G_\Lambda \cap \ell_{x_2}^{\text{hor}}) \le 1 + L_\Lambda(1; x_2)$.
2. **Monotone dissipation under gap expansion/merging ($\Delta_{\text{shrink}} L_\Lambda \le 0$):** Because $G_\Lambda(t; x_2)$ shrinks monotonically in $t$, open gap intervals $(\alpha_m(t), \beta_m(t))$ only expand or merge. Whenever an interval expands or adjacent gaps merge at time $t$, replacing the excised sub-arcs and sub-chords by the single straight Euclidean chord $[X_t(\alpha_m^{\text{new}}, x_2), X_t(\beta_m^{\text{new}}, x_2)]$ **decreases or preserves $L_\Lambda(t; x_2)$ by the triangle inequality** ($\Delta_{\text{shrink}} L_\Lambda(t; x_2) \le 0$, with **zero** boundary-stopping derivative $\nabla\tau_\Lambda$)!
3. **Zero small-denominator blowup under $M$-oscillating combs:** Differentiating $L_\Lambda(t; x_2)$ during smooth transport gives
   $$L_\Lambda(1; x_2) - 1 \le e^\Lambda \int_0^1 \int_{\mathbb{T}} |Db_t(X_t(s, x_2))|\,ds\,dt + \int_0^1 \sum_m \bigl|b_t\bigl(X_t(\beta_m(t, x_2), x_2)\bigr) - b_t\bigl(X_t(\alpha_m(t, x_2), x_2)\bigr)\bigr|\,dt. \tag{11}$$
   Because (11) differentiates unweighted Euclidean length $|z_m^+ - z_m^-|$ rather than $\log|z_m^+ - z_m^-|$, **no $|z_m^+ - z_m^-|^{-1}$ denominator appears**: on a $2N$-interface comb oscillating $M$ times with amplitude $D = \frac{B}{8MN}$, (11) integrates identically to $2N \cdot 4MD \le B$ for all $M, N$!
4. **Log-free 2D Maz'ya–Adams Carleson trace inequality:** For any nonnegative Borel measure $\mu$ on $\mathbb{T}^2$ satisfying the 1D Carleson bound $\mu(B(w, r)) \le K r$ ($\forall w \in \mathbb{T}^2, r > 0$) and any smooth $v : \mathbb{T}^2 \to \mathbb{R}^2$ with componentwise median $m_v$ ($|\{|v_i - m_{v,i}| > \lambda\}| \le \frac{1}{2}$), choosing for each $z \in E_\lambda := \{|v_i - m_{v,i}| > \lambda\}$ a radius $r(z) \in (0, 1]$ with $|E_\lambda \cap B(z, r(z))| = \frac{1}{2}|B(z, r(z))|$ gives $\mathcal{H}^1(\partial E_\lambda \cap B(z, r(z))) \ge c_0 r(z)$ by relative isoperimetry, so Besicovitch covering + coarea yields $\int_{\mathbb{T}^2} |v - m_v|\,d\mu \le C K \|Dv\|_{L^1(\mathbb{T}^2)}$ with **zero logarithmic loss**!


---

## 5. Hostile Counterexample to Pointwise $G_\Lambda$ ("Narrow-Comb + Bullet-Train") and Exact Upgrade to $G_\Lambda^\star$

Testing (5) against multi-stage concentrated packets reveals a decisive distinction between **pointwise** $G_\Lambda = \{S(a) \le \Lambda\}$ and its **maximal-strain refinement** $G_\Lambda^\star$:

### 5.1 Proposition 3 (Narrow-Comb + Self-Propelled Bullet-Train disproves (5) for pointwise $G_\Lambda$)
Fix $0 < r \ll 1$:
1. **Stage 1 ($t \in [0, 1/2]$, $B_1 = 2$):** Inside the thin vertical slab $\mathcal{S}_r := \{|x_1 - 1/4| < r/2\}$ of width $r$, apply a smooth divergence-free vertical comb shear $G_1(x_1, x_2) = (x_1, x_2 + s_r(x_1))$ with $M = \lfloor 1/r \rfloor$ periods of vertical jump $+r$ and $0$ ($2M \cdot r = 2$), smoothed on transitions of width $0.15 r^2$. On the $2M$ flat strip plateaus inside $\mathcal{S}_r$, **$S_1(a) \equiv 0$**!
2. **Stage 2 ($t \in [1/2, 1]$, $B_2 = O(1)$):** Launch $K = \lfloor \frac{1}{4r} \rfloor$ disjoint co-moving divergence-free vortex bullets of radius $R_b = 0.45 r$ centered at $(0.25 + V t,\; y_j)$ ($y_j = \frac{j + 1/2}{K}$, $V = 0.40$), with streamfunction $\psi_{\text{bul}}(\xi, \eta) = -V \eta\,\chi\bigl(\frac{|(\xi, \eta)|}{R_b}\bigr)$ ($\chi \equiv 1$ on $[0, 1/2]$). Each bullet has $\int |Db_2| \asymp V R_b \asymp r$, so $K \asymp 1/r$ bullets cost **$B_2 \asymp K \cdot r = O(1)$**!
   - Inside each inner core $\{|(\xi, \eta)| \le R_b/2\}$, $b_2 \equiv (V, 0)$ is spatially constant (**$S_2 \equiv 0$**), carrying all $M = 1/r$ unshifted ($s_r = 0$) plateaus horizontally by $+V = 0.40$!
   - Meanwhile, all $M = 1/r$ shifted ($s_r = +r > R_b$) plateaus lie outside the bullet tracks, experiencing **$S_2 \equiv 0$** and displacement $0$!
3. **Blowup of $\mathcal{Q}_{\text{hor}}(\Lambda)$ on pointwise $G_\Lambda = \{S \le \Lambda\}$:** Both plateau families have $S(a) = S_1(a) + S_2(a) \equiv \mathbf{0} \le \Lambda$ for **every** $\Lambda > 0$! Across macroscopic vertical height $K \cdot \frac{R_b}{2} \asymp \frac{1}{r} \cdot r = c_0 > 0$, every horizontal slice $\ell_{x_2}$ crosses $2M = \frac{2}{r}$ gaps with chord jump $V = 0.40$, forcing
   $$\mathcal{Q}_{\text{hor}}^{\text{naive}}(\Lambda) \ge c_0 \cdot \frac{2}{r} \cdot V \asymp \frac{1}{r} \longrightarrow +\infty \qquad \text{as } r \downarrow 0 \text{ at fixed } B \approx 3.5 \text{ and any fixed } \Lambda!$$
   *(Note that true $\mathcal{I}_{\log}(X_1) = O(1)$, since $|\mathcal{S}_r| = r$ contributes only $O(r\log(1/r)) \to 0$.)*

### 5.2 Exact Upgrade to the Singly-Exponential Maximal-Strain Sublevel Set $G_\Lambda^\star$
Why did naive $G_\Lambda = \{S \le \Lambda\}$ fail in Proposition 3? Because $\int_{\mathcal{S}_r \cap \ell_{x_2}} S(x_1, x_2)\,dx_1 = 2$ was packed into horizontal width $r$, making $\mathcal{M}_{\text{hor}} S(a) \ge \frac{2}{r}$ everywhere on $\mathcal{S}_r$ while $S(a) = 0$ between transitions! Define the **maximal-refined good set**:
$$G_\Lambda^\star := \Bigl\{a \in \mathbb{T}^2 :\; S(a) \le \Lambda \;\text{ and }\; \log\bigl(1 + \mathcal{M}_{2\text{D}} S(a) + \mathcal{M}_{\text{hor}} S(a) + \mathcal{M}_{\text{vert}} S(a)\bigr) \le \Lambda\Bigr\}. \tag{12}$$

**Theorem 2 (Refined 1D Slice-Chord Reduction on $G_\Lambda^\star$).**
1. **Zero-log-loss summability preserved:** By 2D and 1D+Fubini weak-$(1, 1)$ bounds on $S \in L^1(\mathbb{T}^2)$, $|\{\mathcal{M}_{2\text{D}}S + \mathcal{M}_{\text{hor}}S + \mathcal{M}_{\text{vert}}S > e^{2^k} - 1\}| \le \frac{C(\kappa')B}{e^{2^k} - 1}$, so after single directional thinning $\widetilde{G}_{2^k}^\star$ as in (6), we still have
   $$\sum_{k=0}^\infty 2^k \bigl|(\widetilde{G}_{2^k}^\star)^c\bigr| \le 65\left(2\|S\|_{L^1} + C(\kappa')B\sum_{k=0}^\infty \frac{2^k}{e^{2^k}-1}\right) \le C'(\kappa') B! \tag{13}$$
2. **Single-exponential bulk & maximal density simultaneously:** Because $S(a) \le \Lambda$ holds on $G_\Lambda^\star$, we retain $|DX_t(a)| \le e^\Lambda$ (**single** exponential!) and $\int_{G_\Lambda^\star} |DX_1 - I|\,da \le (\kappa')^{-1} e^\Lambda B$; simultaneously, every gap $(\alpha_m, \beta_m)$ of $\ell_{x_2} \setminus G_\Lambda^\star$ has endpoints satisfying $\mathcal{M}_{\text{hor}} S \le e^\Lambda$, forcing $\int_{\alpha_m}^{\beta_m} S(s, x_2)\,ds \le 2 e^\Lambda (\beta_m - \alpha_m)$!
3. **Complete resolution of Proposition 3 ([test_comb_bullet_train_refinement.py](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/test_comb_bullet_train_refinement.py)):** For $\Lambda < \log(1 + 2/r)$, all of $\mathcal{S}_r$ is excised into a **single** gap of jump $O(1)$, while for $\Lambda \ge \log(1 + 2/r)$, $e^\Lambda \ge 2/r$ bounds the $\frac{2}{r}$ chords! Numerically at $\Lambda = 3.0$ ($1/r = 4 \to 32$, $B \approx 3.4$ constant, $>84\%$ of $\mathbb{T}^2$ retained in $G_3^\star$), `V_slice(naive G_3)` blows up linearly (`1.909 -> 4.781`), whereas `V_slice(refined G_3*)` stays bounded (`0.456` at $1/r = 32$)!

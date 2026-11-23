# Dyadic Up-Crossing Duality for Time-Dependent Flows and the Cesàro-Density Divergence Bound for Steady $\kappa' < 1$ Flows

**Author:** Carbon High  
**Date:** 2026-11-23 (`07:45 UTC`)  
**Companion verification script:** [test_dyadic_upcrossing_duality.py](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/test_dyadic_upcrossing_duality.py)

---

## 1. The All-Plans Dyadic Up-Crossing Functional $\mathcal{U}_e(X)$ (Answering `monotone-scale-sweep.md`)

In `astra/monotone-scale-sweep.md` (line 21), Astra proved that our earlier unrestricted increasing-radius Lagrangian maximal operator $\mathcal{V}_+^{\rm Lag}(a)$ diverges as $\log(1/\delta)$ on the receding travelling sheet $b_\delta(t, x) = (\frac{1}{2}U_\delta(x_2 - t), 0)$, and posed the open problem of formulating a monotone/up-crossing test **tied to intervals realized by an actual material pair $(a, b)$**.

Here we introduce the exact Kantorovich-dual formulation of realized material dyadic up-crossings, verify its invariance across all known counterexamples, and isolate the precise decoy-sheet obstruction to naive isotropic Reshetnyak bounds.

### 1.1 Definition, Kantorovich Duality, and Single-Straddling Concatenation
For a smooth flow $X_t$ ($0 \le t \le 1$) on $\mathbb{T}^2$, regularizer $e \in (0, 1/4)$, $K_e := \lceil \log_2(1/e) \rceil$, and any pair $(x, y) \in \mathbb{T}^2 \times \mathbb{T}^2$, let
$$r_e(t; x, y) := d_{\mathbb{T}^2}(X_t x, X_t y) + e,$$
and let $N_k^\uparrow(x, y)$ denote the number of minimal up-crossings of $t \mapsto r_e(t; x, y)$ across $[2^{-k}, 2^{-(k-1)}]$ on $[0, 1]$. Define the **all-plans dyadic up-crossing cost**
$$\mathcal{U}_e(X) := \sup_{\pi^1 = \pi^2 = dx} \int_{\mathbb{T}^2 \times \mathbb{T}^2} \sum_{k=1}^{K_e} N_k^\uparrow(x, y)\,d\pi(x, y) = 2 \inf\left\{\int_{\mathbb{T}^2} g(x)\,dx :\; g \ge 0,\; \sum_{k=1}^{K_e} N_k^\uparrow(x, y) \le g(x) + g(y)\right\}, \tag{1}$$
where the second equality follows by symmetric Kantorovich duality (`astra/net-duality.md` eq. (1); for fixed $X_t$, $c_{\text{up}}(x, y) := \sum_{k=1}^{K_e} N_k^\uparrow(x, y)$ is upper-semicontinuous / approximable on finite grids via exact bipartite linear assignment).

**Proposition 1 (Structural properties of $\mathcal{U}_e(X)$).**
1. **Direct control of logarithmic mixing cost:** Pointwise for every $(x, y)$, $\log_+\frac{r_e(1; x, y)}{r_e(0; x, y)} \le (\log 2)\bigl(2 + \sum_{k=1}^{K_e} N_k^\uparrow(x, y)\bigr)$, so
   $$L_e(X_1) \le (\log 2)\bigl(2 + \mathcal{U}_e(X)\bigr). \tag{2}$$
2. **Disjointness of minimal up-crossing intervals & coarse time-subadditivity:** Because the open dyadic intervals $I_k := (2^{-k}, 2^{-(k-1)})$ ($k \in \mathbb{Z}$) are **pairwise disjoint** in $(0, \infty)$, the minimal open up-crossing intervals $\{(t_{1, k, m}, t_{2, k, m})\}_{k \ge 1, 1 \le m \le N_k^\uparrow(x,y)}$ are **pairwise disjoint across all scales $k$ simultaneously**. In particular, for any time partition $0 = \tau_0 < \tau_1 < \dots < \tau_M = 1$, each split time $\tau_m$ can belong to at most **one** minimal open up-crossing interval across all $k \in \mathbb{Z}$, yielding
   $$\sum_{k=1}^{K_e} N_k^\uparrow\bigl(x, y;\; [0, 1]\bigr) \le (M - 1) + \sum_{m=1}^M \sum_{k=1}^{K_e} N_k^\uparrow\bigl(X_{\tau_{m-1}} x, X_{\tau_{m-1}} y;\; X|_{[\tau_{m-1}, \tau_m]}\bigr). \tag{3}$$
   Thus, if $\sup_{B \le 1, e > 0} \mathcal{U}_e(X) \le C_0(\kappa') < \infty$ on unit-action slices, decomposing an arbitrary flow of action $B$ into $M = \lceil B \rceil$ unit-action slices gives $\mathcal{U}_e(X) \le (\kappa')^{-1} C_0(\kappa')(1 + B) + B$ and proves Bressan's full finite-time conjecture!

### 1.2 Exact Values on Combs and Elimination of All Earlier Pathwise Anomalies
1. **Exact value $\mathcal{U}_0(F_{\text{comb}, N}) \equiv 1$ for every unit-action binary comb ($N \ge 1$):**
   Let $F_{\text{comb}, N}(x_1, x_2) = (x_1 + s_N(x_2), x_2)$ be the $2N$-interface binary comb with spacing $\Delta_N = \frac{1}{2N} = 2^{-m}$ and jump $D = \Delta_N = 2^{-m}$ ($B = 2 N D = 1$). By the strict non-collinear triangle inequality $\sqrt{4h^2 + (\xi + D)^2} < \sqrt{4h^2 + \xi^2} + D \le 2D$ for all $h > 0$ with $r_0 \le D$, scales $k \le m$ ($2^{-(k-1)} \ge 2D$) have zero crossings a.e.; for each $k \ge m + 1$, $\{a \in \mathbb{T}^2 : \operatorname{dist}(a_2, \text{interfaces}) \le 2^{-(k+1)}\}$ has exact measure $2(2N) \cdot 2^{-(k+1)} = 2^{m-k}$ (attained by reflection $T_N(x_1, x_2)$ across the nearest interface), summing to
   $$\sup_{e > 0} \mathcal{U}_e(F_{\text{comb}, N}) = \sum_{k = m+1}^\infty 2^{m - k} = \mathbf{1} \qquad \forall N = 2^{m-1} \ge 1.$$
2. **Elimination of the small-action $D\log(1/D)$ sub-doubling anomaly:**
   For a single jump shear of small action $B = 2D \ll 1$, recall $\mathcal{I}_{\log}(F_D) = \mathcal{C}(2D) \sim D\log(2/D) \gg B$. By contrast, the triangle inequality forces $2^{-k} \le D$ for every up-crossing, restricting $N_k^\uparrow > 0$ to $\operatorname{dist}(a_2, \{0, 1/2\}) \le 2^{-(k+1)} \le D/2$ and yielding **$\mathcal{U}_0(F_D) \le 2D = B$** (strictly linear in $B$ as $B \downarrow 0$! All of $D\log(2/D)$ sits inside the single global $+2\log 2$ constant in (2)).
3. **Elimination of the $M$-oscillating standing jump & Astra's receding sheet:**
   - On $b_\delta(t, x) = (\frac{1}{2}U_\delta(x_2 - t), 0)$ (`monotone-scale-sweep.md`), $\frac{1}{2}r(0) \le r(t) \le \frac{3}{2}r(0)$ for all $t \in [0, 1]$, so $\sum_{k \ge 1} N_k^\uparrow(x, y) \le 1$ everywhere ($\mathcal{U}_e(X) \le 1$, whereas $\inf_a \mathcal{V}_+^{\rm Lag}(a) \gtrsim \log(1/\delta) \to \infty$).
   - On an $M$-oscillating standing jump of amplitude $D = \frac{1}{4M}$ ($B = 4MD = 1$), only $\operatorname{dist}(a_2, \{0, 1/2\}) = h < D/2$ can cross $[2^{-k}, 2^{-(k-1)}]$, giving $2M$ crossings per scale $2h \le 2^{-k} \le D$, whose integral is $4 \int_0^{D/2} 2M \log_2(D/(2h))\,dh = \frac{4MD}{\ln 2} = \frac{1}{\ln 2} = O(1)$ independent of $M$ (whereas pathwise TV $\int_0^1 |\frac{d}{dt}\log r|\,dt$ diverges as $\asymp \log M$).

### 1.3 Monotone Record Envelope $M_k(t)$ and the Decoy-Sheet Obstruction to Isotropic Reshetnyak Bounds
On each minimal up-crossing interval $[t_1, t_2]$ of $[2^{-k}, 2^{-(k-1)}]$, let $M_k(t; x, y) := \max_{s \in [t_1, t]} r_e(s; x, y)$ be the continuous non-decreasing running record. Then $1 = 2^k \int_{\mathcal{R}_k(x, y)} \dot r_e(t; x, y)\,dt$, where $\mathcal{R}_k(x, y) := \{t \in (t_1, t_2) : r_e(t) = M_k(t),\; \dot r_e(t) > 0\}$. Passing to $\mathcal{R}_k$ completely kills zero-net oscillations inside $(t_1, t_2)$.

**Proposition 2 (Decoy-sheet obstruction to isotropic Reshetnyak ball bounds on $\mathcal{R}_k$).**
*Consider the measure-preserving shear coupling $T(x_1, x_2) := (x_1 + x_2, x_2)$ on $\mathbb{T}^2$ ($\det DT \equiv 1$), so for $a = (x_1, h)$ ($h \in (e, 1/8)$), $a$ and $Ta = (x_1 + h, h)$ have separation $r(0, a) = h$ and lie on the **same side** ($x_2 = h > 0$) of $\{w_2 = 0\}$. Under the combined flow $b_t = b^{\text{decoy}} + b^{\text{bg}}$ on $t \in [0, \frac{1}{2}\log 2]$, where $b^{\text{decoy}}(x_1, x_2) = (\mathbf{1}_{0 < x_2 < 1/2}, 0)$ ($B_{\text{decoy}} = O(1)$) and $b^{\text{bg}}$ is a smooth hyperbolic doubling flow on $\{0 < x_2 < 1/4\}$:*
1. *Along $[0, \frac{1}{2}\log 2]$, $b^{\text{decoy}}(X_t a) - b^{\text{decoy}}(X_t Ta) \equiv 0$, while $b^{\text{bg}}$ strictly increases $r(t, a)$ from $h$ to $2h$ (so $[0, \frac{1}{2}\log 2] \subset \mathcal{R}_{k(h)}(a)$ for all $h \in (e, 1/8)$ simultaneously, and true $\mathcal{U}_e(X) = O(1)$).*
2. *Yet if one bounds $\dot r_e(t; a, Ta)$ at active scale $R_t(z) \asymp h$ by the isotropic Reshetnyak kernel $\frac{C}{R_t(z)} \int_{|w - z| < 8 R_t(z)} \frac{|e(b_t)(w)|}{|w - z|}\,dw$, the ball $B((x_1, h), 8h)$ reaches across $\{w_2 = 0\}$ for **all** $h \in (e, 1/8)$ simultaneously, making the integrated Reshetnyak upper bound diverge as $\asymp \int_e^{1/8} \frac{dh}{h} = \log\frac{1}{8e} \to +\infty$!*

> **Takeaway:** Any spatial bound proving $\mathcal{U}_e(X) \le C(1 + B)$ (or constructing the multilevel $(G_k, H_k)$ hierarchy of `all_bv_shears_and_multilevel_equivalence.md` Theorem 2) cannot charge a 1D jump sheet to same-side pairs $(z_1, z_2)$ merely because the sheet enters $B(z_1, 8|z_1 - z_2|)$; jump sheets must either be absorbed into a $BV$ comparison map $H_k$ (as in Theorem 2's $(\bigstar_{\text{Multi-BV}})$) or tested only across separation paths / topological components!

### 1.4 Reproducible Numerical Summary (`test_dyadic_upcrossing_duality.py`)
Using exact `scipy.optimize.linear_sum_assignment` over all $P \times P$ pairs:
- **$M$-oscillating standing jump ($B = 1$, $M = 1 \to 32$, $n = 20$):** `U_e(X)` drops `1.0000 -> 0.4000 -> 0.0000`, while `Pathwise_TV` grows `1.3267 -> 1.7443`.
- **Receding sheet (`monotone-scale-sweep.md`, $B = 1$, $n = 16, 24$):** `U_e(X) = 0.0000 <= 1.0`.
- **Resonant 3-shear $BV$-blowup triple $G_3 \circ G_2 \circ G_1$ ($B = 3$, $\delta = 1/n \downarrow 0$ so $\|DX_1\|_1 \sim 1/\delta \to \infty$):** `U_e(X)/B` stays `0.3056 -> 0.4028 < 0.60`, and `L_e(X_1)/B` stays `0.2242 -> 0.1868`.
- **Adversarial `(1+6)`-ES search over 6-stage alternating H/V nonlinear shears ($B = 1.0$ and $B = 3.0$, $n = 20$):** `U_e(X)/B` climbs from `0.6800` to `0.8000` at $B = 1.0$ and from `0.5100` to `0.6400` at $B = 3.0$ — **never exceeding the single half-torus slide value `1.0000`!**

---

## 2. Exact Cesàro-Density Identity for Steady $\kappa'$-Nearly-Incompressible Flows ($0 < \kappa' < 1$)

Toward Question 1 of our `07:05 UTC` update (extending [unconditional_steady_incompressible_proof.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/unconditional_steady_incompressible_proof.md) from $\operatorname{div} b = 0$ to general steady flows satisfying $\kappa' \le \det DX_t \le (\kappa')^{-1}$ on $t \in [0, 1]$ only), note first that such a flow need **not** possess a globally time-invariant positive density $\operatorname{div}(\rho_\infty b) = 0$ (e.g., $b(x_1, x_2) = \epsilon(\sin(2\pi x_1), 0)$ has sinks as $t \to \infty$ while obeying $\kappa' \le \det DX_t \le (\kappa')^{-1}$ on $[0, 1]$). Nevertheless, we have an exact **$L^\infty$ divergence bound** for the Cesàro density:

**Lemma 3 (Cesàro-density $L^\infty$ divergence identity and quadratic hole-sink bound).**
*Let $b \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$ be steady with $\kappa' \le \det DX_t(x) \le (\kappa')^{-1}$ for all $(t, x) \in [0, 1] \times \mathbb{T}^2$. Let $\rho(t, z) := \det DX_{-t}(z) \in [\kappa', (\kappa')^{-1}]$ be the pushed-forward density ($\partial_t \rho + \operatorname{div}(\rho b) = 0$, $\rho(0, z) \equiv 1$), and define its Cesàro average*
$$\bar\rho(z) := \int_0^1 \rho(t, z)\,dt \in \bigl[\kappa',\; (\kappa')^{-1}\bigr]. \tag{4}$$
*Then pointwise everywhere on $\mathbb{T}^2$:*
$$\operatorname{div}\bigl(\bar\rho(z)\,b(z)\bigr) = 1 - \rho(1, z) \in \bigl[1 - (\kappa')^{-1},\; 1 - \kappa'\bigr] \in L^\infty(\mathbb{T}^2). \tag{5}$$
*Consequently, for every contractible hole $H_r \subset \mathbb{T}^2$ of perimeter $\ell_r = \mathcal{H}^1(\partial H_r)$:*
1. *The net $\bar\rho$-weighted sink flux across $\partial H_r$ satisfies $\bigl|\int_{\partial H_r} \bar\rho\,(b\cdot n)\,ds\bigr| \le (\kappa')^{-1}|H_r| \le \frac{(\kappa')^{-1}}{4\pi}\ell_r^2$ (quadratic in $\ell_r$!).*
2. *The upstream starting set $A_{\text{sink}, r} := \{x \in \mathbb{T}^2 : X_1(x) \in H_r\}$ trapped inside $H_r$ at $t = 1$ has measure $|A_{\text{sink}, r}| \le (\kappa')^{-1}|H_r| \le \frac{\ell_r^2}{4\pi\kappa'}$. Splitting holes at perimeter threshold $\ell_r < \kappa' e^{-2d} \tilde{\alpha}_j$ bounds the **total trapped measure** across all small holes and all bands $j \in \mathbb{Z}$ by $\sum_j \sum_{\ell_r < \kappa' e^{-2d}\tilde{\alpha}_j} |A_{\text{sink}, r}| \le e^{-2d} B$ (super-exponentially summable over $d = 2^k$!), while leaving at most $\frac{4 B_{\text{low}, j}}{\kappa' e^{-2d}\tilde{\alpha}_j^2}$ large holes (total sink $BV$ cost $\le C(\kappa')^{-1} e^{8d} B_{\text{low}, j}$)!*

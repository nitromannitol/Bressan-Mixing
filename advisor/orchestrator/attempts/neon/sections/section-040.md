### 40. Exact $L^1_t L^\infty_w$ Primal–Dual Space-Time Tube Capacity $\mathcal{C}_{\text{Sob}}^{\text{cont}}(X)$ (Theorem Y.1, All $0 < \lambda \le 1$) and Multi-Scale Vitali / Truncation Barriers

Taking the exact Hahn–Banach / Lagrange dual of Theorem W.2's teleportation-free capacity system **(1) + (2)** isolates the sharp $L^1_t L^\infty_w$ fractional tube packing norm strictly strengthening Theorem R.4, while auditing multi-scale inner Vitali iterations inside Theorem S.2 and $K_0$-Lipschitz velocity truncations yields two crisp structural barriers:

1. **Theorem Y.1 (Exact $L^1_t L^\infty_w$ Primal–Dual Characterization of Teleportation-Free $L^2$-Sobolev Capacity $\mathcal{C}_{\text{Sob}}^{\text{cont}}(X)$ — All $0 < \lambda \le 1$):**
   For any smooth flow $X_t$ ($0 \le t \le 1$, $\lambda \le \det DX_t \le \lambda^{-1}$) reparametrized in time by cost arc-length ($\|D_x b(t)\|_{L^1(\mathbb{T}^2)} \equiv \mathcal{E}(b)$), define the **$L^1_t L^\infty_w$-packed $L^2$-Sobolev moving-tube capacity**
   $$
   \mathcal{C}_{\text{Sob}}^{\text{cont}}(X)
   \;:=\; \sup\left\{ \sum_i y_i\, R_i\,\sqrt{\big|A_{\text{esc}}(\widetilde{Q}_i)\big|} \;:\; y_i \ge 0,\;\;
   \int_0^1 \left( \sup_{w \in \mathbb{T}^2} \sum_i y_i\,\mathbf{1}_{\widetilde{Q}_i}(t, w) \right) dt \;\le\; 1 \right\},
   $$
   where each $\widetilde{Q}_i = \widetilde{Q}_{[s_i, t_i]}(c_i, 4 R_i)$ ($\dot c_i = \bar b_{Q_{4 R_i}(c_i)}$) and $A_{\text{esc}}(\widetilde{Q}_i) := \{x \in B_{R_i/4}(c_i(s_i)) : \sup_{\tau \in [s_i, t_i]} d(X_{\tau, s_i}(x), c_i(\tau)) \ge R_i\}$.
   - **(i) 3-line upper bound & exact two-sided equivalence with $L^1_t W^{1, 1}_x / BD_x$ (all $0 < \lambda \le 1$):**
     Let $\Lambda(t) := \sup_{w \in \mathbb{T}^2} \sum_i y_i \mathbf{1}_{\widetilde{Q}_i}(t, w)$ with $\int_0^1 \Lambda(t)\,dt \le 1$. Applying Theorem W.2 to each tube $\widetilde{Q}_i$, summing against $y_i$, and using $\|D_x b(t)\|_{L^1} \equiv \mathcal{E}(b)$ gives
     $$
     \frac{3\lambda^3}{4 C_S} \sum_i y_i\, R_i\,\sqrt{|A_{\text{esc}}(\widetilde{Q}_i)|}
     \;\le\; \int_0^1 \int_{\mathbb{T}^2} \left(\sum_i y_i\,\mathbf{1}_{\widetilde{Q}_i}(t, w)\right) |D_x b(t, w)|\,dw\,dt
     \;\le\; \mathcal{E}(b) \int_0^1 \Lambda(t)\,dt
     \;\le\; \mathcal{E}(b).
     $$
     Combined with Theorem R.4 (since $R_i \sqrt{|A_{\text{esc}}|} \ge \pi^{-1/2}|A_{\text{esc}}|$ and $L^1_t L^\infty_w \le L^\infty_{t, w}$),
     $$
     c_0\lambda \int_0^1 \|S_x b(t)\|_{L^1(\mathbb{T}^2)}\,dt
     \;\le\; \mathcal{C}_{\text{TV}}(X)
     \;\le\; C\,\mathcal{C}_{\text{Sob}}^{\text{cont}}(X)
     \;\le\; \frac{4 C C_S}{3\lambda^3}\,\mathcal{E}(b).
     $$
   - **(ii) Exact Hahn–Banach duality with Theorem W.2 & elimination of all burst/teleportation barriers:**
     By Hahn–Banach, $\mathcal{C}_{\text{Sob}}^{\text{cont}}(X)$ is the exact primal dual of minimizing $M$ over Borel measures $\mu \ge 0$ on $[0, 1] \times \mathbb{T}^2$ satisfying Theorem W.2's **(1)** $\mu([s, t]\times\mathbb{T}^2) \le M(t - s)$ and **(2)** $\mu(\widetilde{Q}_i) \ge R_i\sqrt{|A_{\text{esc}}(\widetilde{Q}_i)|}$. Replacing Theorem R.4's $L^\infty_{t, w}$ packing bound by the strictly weaker **$L^1_t L^\infty_w$ packing bound** $\int_0^1 \Lambda(t)\,dt \le 1$ allows concentrating weight $y_i \sim (\Delta t)^{-1}$ on short burst intervals of duration $\Delta t$:
     - On **Simultaneous Droplet-Swap** at $t = t_0$, a single tube $[t_0 - \Delta t, t_0 + \Delta t] \times \mathbb{T}^2$ with weight $y = \frac{1}{2\Delta t}$ obeys $\int_0^1 \Lambda(t)\,dt = 1$ and yields $\mathcal{C}_{\text{Sob}}^{\text{cont}} \ge \frac{c}{2\Delta t} \to +\infty$ (and likewise blows up on Staggered Asynchronous Droplet-Swap, Sweeping Teleportation, and $\text{SDS}_{\varepsilon_0}$);
     - On **Static Step Shears** applied to nested scale valleys, the multi-scale overlap $\Lambda(t) = \log_2(1/t)$ (which blew up in $L^\infty_{t, w}$) is **integrable in $L^1_t L^\infty_w$** ($\int_0^1 \log_2(1/t)\,dt = \frac{1}{\log 2} = O(1)$!);
     - On **Baker's map**, **Conveyor-Belt Baker**, and **Asynchronous Sub-Box Mixers**, simple $y \equiv 1$ active-scale packings immediately achieve $\mathcal{C}_{\text{Sob}}^{\text{cont}}(X) \ge c(\kappa, \lambda)\log(1/\varepsilon)$.
   - **(iii) Exact disconnected-time upgrade (defeating interleaved idle oscillating shears):** By the identical 3-line proof of Theorem W.2, each moving tube $\widetilde{Q}_{E_i}(c_i, 4 R_i) := \{(\tau, w) : \tau \in E_i,\; w \in Q_{4 R_i}(c_i(\tau))\}$ may be supported on an **arbitrary measurable (possibly disconnected) time subset** $E_i = \bigcup_m [a_{i, m}, b_{i, m}] \subset [0, 1]$, yielding
     $$
     \frac{\lambda^3}{C_S} \sum_i y_i\,|A_i|^{-1/2} \int_{A_i} \sum_m \big|\Delta_{i, m}(x)\big|\,dx
     \;\le\; \mathcal{E}(b)\,\int_0^1 \left(\sup_{w \in \mathbb{T}^2} \sum_i y_i\,\mathbf{1}_{\widetilde{Q}_{E_i}}(t, w)\right) dt,
     $$
     where $\Delta_{i, m}(x) := (X_{b_{i, m}}(x) - c_i(b_{i, m})) - (X_{a_{i, m}}(x) - c_i(a_{i, m}))$ is the net co-moving displacement on $[a_{i, m}, b_{i, m}]$. Thus interleaved idle oscillating shears (where $\Delta_{\text{idle}} = 0$) are excluded cleanly from $E_i$ with zero penalty.

2. **Exact Structural Barriers Audited (Multi-Scale Vitali Nesting in Theorem S.2 & $K_0$-Lipschitz Velocity Truncation):**
   - *(Constant-factor cancellation in nested Theorem S.2 Vitali extractions):* Attempting to upgrade $|\mathcal{B}_{11}| \le C_*(\lambda) M_S$ inside Theorem S.2 by zooming into each disjoint bad tube $\widetilde{Q}_i$ ($E_{\text{BD}}(\widetilde{Q}_i) = \delta_{\text{outer}}$) and re-applying Theorem S.2 at inner threshold $\delta_{\text{inner}}$ yields $|\mathcal{B}_i^{(2)}| \le \frac{C}{\delta_{\text{inner}}}(\delta_{\text{outer}} r_i^2)$ and $\sum_i |\mathcal{B}_i^{(2)}| \le \frac{C\delta_{\text{outer}}}{\delta_{\text{inner}}}\cdot\frac{M_S}{\delta_{\text{outer}}} = \frac{C}{\delta_{\text{inner}}} M_S$ (exact cancellation of $\delta_{\text{outer}}$); likewise, slicing $[0, 1]$ inside $\widetilde{Q}_i$ into $K > 7250\pi$ subintervals cancels $K$ via the union bound (consistent with $\text{SDS}_{\varepsilon_0}$ satisfying single-scale $E_{\text{BD}}$).
   - *(Exponential $e^{K_0}/K_0$ amplification in $K_0$-Lipschitz velocity truncation):* Splitting $b = b_{\text{good}} + b_{\text{bad}}$ at maximal-function height $K_0 = \frac{1}{10}\log(1/\varepsilon)$ gives $\int_0^1 |E_{\text{bad}}(t)|\,dt \le 10 C_2 \delta_0 \ll 1$ and $\|b_{\text{bad}}(t)\|_{L^1} \sim \frac{1}{K_0}$ on step shears, yet both Lagrangian Grönwall ($\|X_1 - X_1^{\text{good}}\|_{L^1} \le \lambda^{-1} e^{K_0}\int_0^1 \|b_{\text{bad}}\|_{L^1}\,dt$) and Eulerian advection comparison ($\|\theta(1) - \theta^{\text{good}}(1)\|_{L^1} \le \iint |b_{\text{bad}}\cdot\nabla\theta^{\text{good}}|$) amplify the $1/K_0$ truncation defect by $e^{K_0}$, blowing up as $e^{K_0}/K_0 \gg 1$.

**Status of the Original Conjecture (After Checkpoint 29):**
Bressan's original conjecture in `PROBLEM.md` remains **OPEN**. Theorem Y.1 delivers the exact $L^1_t L^\infty_w$ primal–dual characterization $\mathcal{C}_{\text{Sob}}^{\text{cont}}(X) \asymp_\lambda \mathcal{E}(b)$ (all $0 < \lambda \le 1$) that eliminates every known teleporting mock-flow and integrates $\log(1/t)$ static-shear multi-scale overlaps cleanly, standing alongside **Theorem U.3(iv)** / **Theorem X.1** (fixed-cost decay $|\{\mathcal{M}_{Z_1}^{\text{pair}} > \Lambda\}| \le \omega(\Lambda)$) and **Corollary X.2b** ($\alpha_* = 0$) as the sharpest active proof routes for the full original conjecture.



---

## Checkpoint 30 — 2026-11-24


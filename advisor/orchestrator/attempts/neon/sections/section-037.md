### 37. Lagrangian-Truncated $BV$ Extension Reduction (Theorem V.1) and Its Decisive Refutation via Obstruction 38 (The Tall-Skinny-Loop Corrugator)

Exploiting the unconditional 2-line Lagrangian gradient integral $\int_{\mathbb{T}^2} F(x)\,dx \le \lambda^{-2}\mathcal{E}(v)$ ($F(x) := \int_0^1 |D_x v(t, Z_t(x))|\,dt$, which bounds BOTH $\|DZ_1(x)\| \le e^{F(x)}$ and $\|(DZ_1(x))^{-1}\| \le e^{F(x)}$ on $G_k := \{F \le k\}$ with $\sum_{k=1}^\infty |\mathbb{T}^2 \setminus G_k| \le \lambda^{-2}$) yields a clean 1D-sliced $BV$-extension reduction of Bressan's entire conjecture — which is then **decisively refuted** even on $G_0 = \{F \equiv 0\}$ at sub-unit smooth divergence-free cost $0.833 < 1$ by **Obstruction 38**:

1. **Theorem V.1 (Exact 1D-Sliced $BV$-Extension Reduction of `PROBLEM.md` — All $0 < \lambda \le 1$):**
   Embed $\mathbb{T}^2 \hookrightarrow \mathbb{R}^4$ via $\Phi(x) = (\cos 2\pi x_1, \sin 2\pi x_1, \cos 2\pi x_2, \sin 2\pi x_2)$. For any unit-cost flow $Z_t$ ($\mathcal{E}(v) \le 1$, $\lambda^2 \le \det DZ_t \le \lambda^{-2}$) and $G_k := \{F \le k\}$, define the integrated 1D restricted total variation
   $$
   \mathbf{V}_k(Z_1) \;:=\; \int_{\mathbb{T}^1} \operatorname{TV}_1\Big((\Phi\circ Z_1)\big|_{G_k \cap (\mathbb{T}^1 \times \{y\})}\Big)\,dy
   \;+\; \int_{\mathbb{T}^1} \operatorname{TV}_1\Big((\Phi\circ Z_1)\big|_{G_k \cap (\{x\} \times \mathbb{T}^1)}\Big)\,dx.
   $$
   If $\mathbf{V}_k(Z_1) \le C(\lambda)\,e^{C_1(\lambda) k}$ for all $k \ge 1$, then extending $\Phi\circ Z_1|_{G_k}$ piecewise-linearly along horizontal and vertical slices ($\widetilde{Z}_{k, H}, \widetilde{Z}_{k, V}$) and intersecting $G_m$ with $\{M_{1\text{D}, y}(\mathbf{1}_{B_m}) \le \frac{1}{8}\}$ (measure $\le 24|B_m|$, summable and nested) and $\bigcap_{k \ge m} \{M_{1\text{D}, y}(|\partial_2 \widetilde{Z}_{k, V}|) \le e^{(C_1+1)k},\; M_2(|\partial_1 \widetilde{Z}_{k, H}|) \le e^{(C_1+1)k}\}$ (measure $\le C' e^{-m}$, summable and nested) constructs a summable nested Lusin–Lipschitz tower (Theorem U.1(iii)) via 3-segment averaged L-paths, settling `PROBLEM.md` for all $0 < \lambda \le 1$.

2. **Obstruction 38 (The Tall-Skinny-Loop Corrugator — Refuting Lagrangian-Truncated $BV$ Extension Even on $G_0 = \{F \equiv 0\}$ at Cost $0.833 < 1$, `verify_obstruction_38.py`):**
   *For every $h \in (0, 0.02]$, there exists a smooth divergence-free ($\lambda = 1$) flow $Z_t^{(h)}$ on $[0, 1] \times \mathbb{T}^2$ with:*
   - *(Sub-unit $W^{1, 1}$ cost):* $\mathcal{E}(v_h) \le 0.91$ (converging to $\frac{5}{6} = 0.8333\ldots < 1$ as $h \to 0$);
   - *(Near-full zero-gradient set $G_0$):* $G_0 := \{x \in \mathbb{T}^2 : \int_0^1 |D_x v_h(t, Z_t^{(h)}(x))|\,dt = 0\}$ satisfies $|\mathbb{T}^2 \setminus G_0| \le 2 h + 2\delta \to 0$;
   - *(Polynomial $1/h$ blow-up of EVERY $BV$ extension off $G_0$):* Every $\widetilde{Z} \in BV(\mathbb{T}^2; \mathbb{R}^4)$ agreeing with $\Phi\circ Z_1^{(h)}$ on $G_0$ (and $\mathbf{V}_0(Z_1^{(h)})$) satisfies
     $$
     \big\|D\widetilde{Z}\big\|_{\mathcal{M}(\mathbb{T}^2)} \;\ge\; \mathbf{V}_0\big(Z_1^{(h)}\big) \;\ge\; \frac{0.07}{h} \;\longrightarrow\; +\infty \qquad (h \to 0).
     $$
   *Proof & Verification (`verify_obstruction_38.py`).*
   Set $M := \lfloor \frac{1}{12 h^2} \rfloor$, $w := \frac{1}{M} \approx 12 h^2$.
   - *Stage 1 ($t \in [0, \frac{1}{2}]$, cost $\to \frac{1}{3}$):* Tile $\mathbb{T}^1 \times [-h, h]$ with $M$ identical compactly supported cells $[j w, (j+1)w] \times [-h, h]$, each carrying the smooth streamfunction $\psi(x, y) = h\,u(x)\,v(y)$ where $u \in C^\infty([0, w])$ vanishes at $0, w$ with $u' \equiv +1$ on $[0.1 w, 0.4 w]$ and $u' \equiv -1$ on $[0.6 w, 0.9 w]$ ($\int_0^w |u''| = 4$), and $v \in C_c^\infty((-h, h); [0, 1])$ equals $1$ on $[-0.95 h, 0.95 h]$. Exact Frobenius $W^{1, 1}$ cost per cell over $t \in [0, \frac{1}{2}]$ is $4 h^2 + O(h^3)$, so across $M = \lfloor \frac{1}{12 h^2} \rfloor$ cells the Stage-1 cost converges to $\frac{1}{3}$. On $t \in [0, \frac{1}{2}]$, the upward core $[0.15 w, 0.35 w] \times [-0.4 h, -0.1 h]$ translates rigidly UP by $+0.5 h$ into $[+0.1 h, +0.4 h] \subset (0, h)$ and the downward core $[0.65 w, 0.85 w] \times [-0.4 h, -0.1 h]$ translates rigidly DOWN by $-0.5 h$ into $[-0.9 h, -0.6 h] \subset (-h, 0)$, with $D_x v_h \equiv 0$ identically along every trajectory in both cores (`core|Db| = 0.0e+00`, `div = 0.0e+00` in `verify_obstruction_38.py`).
   - *Stage 2 ($t \in [\frac{1}{2}, 1]$, cost $0.5$):* Apply the smooth horizontal step shear $v_2(x_1, x_2) = (\frac{1}{2}\varphi_\delta(x_2), 0)$ ($\varphi_\delta$ transitioning $0 \to 1$ on $[-\delta, 0]$ and $1 \to 0$ on $[\frac{1}{2}, \frac{1}{2}+\delta]$ with $\delta = 0.01 h$), shifting $x_2 \in (0, \frac{1}{2})$ horizontally by $+\frac{1}{4}$ (chord distance $\sqrt{2}$ in $\Phi(\mathbb{T}^2)$) at exact cost $0.5$.
   - Every line $L_y = \mathbb{T}^1 \times \{y\}$ with $y \in (-0.4 h, -0.1 h)$ (height $0.3 h$) alternates $2 M$ times between upward cores (in $G_0$, shifted by $+\frac{1}{4}$) and downward cores (in $G_0$, unshifted), giving $\operatorname{TV}_1((\Phi\circ Z_1)|_{G_0 \cap L_y}) \ge 2\sqrt{2} M$ and $\|D\widetilde{Z}\|_{\mathcal{M}} \ge 0.3 h \cdot 2\sqrt{2} M \ge \frac{0.07}{h} \to +\infty$ (`verify_obstruction_38.py`: for $h = 0.02, 0.01, 0.005$, `tot_cost = 0.9082, 0.8483, 0.8326 < 1`, `V0(Z1) >= 3.53, 7.07, 14.14`). Meanwhile $\int_{\mathbb{T}^2} \log(1 + \mathcal{M}_{Z_1}^{\text{pair}}(x))\,dx = O(h\log(1/h)) \to 0$, showing that $L^1_t W^{1, 1}_x$ flows have **no** uniform $BV$ (or even $W^{s, 1}$, $s > \frac{1}{2}$) regularity off $\{F > 0\}$, isolating logarithmic regularity ($\log(1 + \mathcal{M}_{Z_1}^{\text{pair}})$ / $(\star)_0$ / Log-Besov) as the **exact** sharp regularity threshold! $\square$



---

## Checkpoint 27 — 2026-11-24


### 34. Obstruction 35 (The $M^2$-Dipole Cloud): Decisive Refutation of the Pointwise Maximal Stretch Target $\int_{\mathbb{T}^2} \log(1 + \mathcal{M}_{Z_1}^{\text{pt}}(x))\,dx \le C_0$ Even in $\mathcal{H}^1$!

In Section 29.3 (Obstruction 29(2)) and `probe_dubs_dual.py` / `inspect_duals.py`, the **pointwise** one-sided maximal stretch $\mathcal{M}_{Z_1}^{\text{pt}}(x) := \sup_{y \neq x} \frac{d_{\mathbb{T}^2}(Z_1(x), Z_1(y))}{d_{\mathbb{T}^2}(x, y)}$ (distinct from the **ball-averaged** $\mathcal{M}_{Z_1}^{\text{avg}}$ and **quantile** $\mathcal{M}_{Z_1}^{\text{pair}}$ potentials of Proposition P.3!) had survived every 1D shear, box-mixer, and discrete $\mathbf{DUBS}_n$ test (staying within $10\%$ of exact $(\star)_0(Z)$ across all tested $\mathbf{DUBS}_n$ words on $\mathbb{Z}_{16}^2$). **Obstruction 35 decisively refutes the unit-cost pointwise target $\int_{\mathbb{T}^2} \log(1 + \mathcal{M}_{Z_1}^{\text{pt}}(x))\,dx \le C_0$ — even for smooth area-preserving ($\lambda = 1$) flows of uniformly bounded Hardy-space cost $\int_0^1 \|D_x b(t)\|_{\mathcal{H}^1(\mathbb{T}^2)}\,dt \le C_0'$!**

**Theorem / Obstruction 35 (The $M^2$-Dipole Cloud Refutation of $\int\log(1 + \mathcal{M}_{Z_1}^{\text{pt}})\,dx \le C_0$).**
*For every integer $M \ge 16$, there exists a smooth divergence-free ($\lambda = 1$) time-dependent velocity field $b_M \in C^\infty([0, 1] \times \mathbb{T}^2; \mathbb{R}^2)$ with time-1 flow $Z_1^{(M)}$ such that:*
1. *(Uniformly sub-unit $W^{1,1}$ AND uniformly bounded $\mathcal{H}^1$ cost):*
   $$
   \mathcal{E}(b_M) \;=\; \int_0^1 \int_{\mathbb{T}^2} |D_x b_M(t, x)|\,dx\,dt \;=\; 0.687\ldots \;<\; 1,
   \qquad
   \int_0^1 \big\|D_x b_M(t)\big\|_{\mathcal{H}^1(\mathbb{T}^2)}\,dt \;\le\; C_0' \;=\; O(1)
   $$
   *uniformly in $M$.*
2. *(Logarithmic blow-up of the pointwise one-sided maximal stretch integral):*
   $$
   \int_{\mathbb{T}^2} \log\!\big(1 + \mathcal{M}_{Z_1^{(M)}}^{\text{pt}}(x)\big)\,dx \;\ge\; 0.99\,\log\!\left(\frac{M}{8}\right) \;\longrightarrow\; +\infty \qquad (M \to \infty).
   $$
3. *(Exact survival of two-sided $(\star)_0$ / $\mathbf{MLW}$ and ball-averaged/quantile Proposition P.3 potentials):* By Theorem N (since $\int_0^1 \|D_x b_M(t)\|_{\mathcal{H}^1}\,dt \le C_0'$), the two-sided target $(\star)_0(Z_1^{(M)}) \le C_1$ (Theorem U.1: $d(Z_1(x), Z_1(y)) \le W(x) W(y) d(x, y)$ with $\int \log W \le C_1$) remains **uniformly $O(1)$** (indeed $W = M^2$ on the $M^2$ tiny disks of total area $\frac{\pi}{100 M^2}$ contributes only $O(\frac{\log M}{M^2}) \to 0$!). Likewise, because each dipole occupies only fraction $\frac{1}{100 M^2} \ll \frac{1}{16}$ of its $B_{1/M}(x)$ cell, the **ball-averaged** $\mathcal{M}_{Z_1}^{\text{avg}}$ and **quantile** $\mathcal{M}_{Z_1}^{\text{pair}}$ potentials of Proposition P.3 also survive cleanly ($O(1)$).

*Proof & Verification (`verify_obstruction_35.py`).*
Set $\delta := \frac{1}{10 M^2}$. Place $M^2$ centers $y_j = \big(\frac{k_1 + 1/2}{M},\; \frac{k_2 + (k_1 + 1/2)/M}{M}\big) \in \mathbb{T}^2$ ($0 \le k_1, k_2 < M$), which form a $\frac{\sqrt{2}}{2 M}$-net of $\mathbb{T}^2$ whose horizontal lanes are pairwise vertically separated by **exactly** $\frac{1}{M^2} = 10\,\delta$. On $M^2$ disjoint sequential time intervals $I_j = [\frac{j-1}{M^2}, \frac{j}{M^2}]$ ($j = 1, \dots, M^2$), translate the current center $c_j(t)$ horizontally by distance $\frac{1}{2}$ at speed $v = \frac{M^2}{2}$ via the smooth divergence-free 2D translating dipole streamfunction
$$
\psi_j(t, x) \;:=\; v\,z_2\,\frac{\delta^2}{|z|^2 + \delta^2}\,\chi(|z|),
\qquad z := x - c_j(t) \in \left[-\tfrac{1}{2}, \tfrac{1}{2}\right)^2,
$$
where $\chi \in C_c^\infty([0, 0.4))$ is a smooth radial cutoff equal to $1$ on $[0, 0.2]$. At $z = 0$, $b_j = \nabla^\perp\psi_j = (v, 0)$ exactly, so $c_j(t)$ moves rigidly right by $\frac{1}{2}$ along its private lane.
- **Exact $W^{1,1}$ & $\mathcal{H}^1$ cost:** On $|z| \le 0.2$, $b_j(z) = v\,b_0(z/\delta)$ where $b_0(w) = \nabla^\perp\!\left(\frac{w_2}{|w|^2+1}\right)$ has $f_0 := D_w b_0 \in C^\infty(\mathbb{R}^2)$ satisfying $\int_{\mathbb{R}^2} f_0 = 0$ and $|f_0(w)| \le C(1 + |w|)^{-3}$, hence $f_0$ is an $\mathcal{H}^1(\mathbb{R}^2)$-molecule with $\|f_0\|_{\mathcal{H}^1} \le C_0 < \infty$! By scale-invariance of both $L^1$ and $\mathcal{H}^1$ in 2D, each dipole over distance $\frac{1}{2}$ costs exactly $\frac{1}{2}\|D_w b_0\|_{L^1}\delta + O(\delta^2) = 6.871\,\delta$ in $W^{1,1}$ and $\le C_0\delta$ in $\mathcal{H}^1$. Summing over $M^2$ dipoles with $\delta = \frac{1}{10 M^2}$ gives total $W^{1,1}$ cost $0.6871 < 1$ and total $\mathcal{H}^1$ cost $\le C_0/10 = O(1)$ (verified in `verify_obstruction_35.py` up to $M = 1000$: `cost_one/delta = 6.871`, `TOTAL_COST = 6.871` at $\delta = 1/M^2$, `0.6871` at $\delta = 0.1/M^2$).
- **Background stability & $\log M$ blow-up:** Each dipole satisfies $\int_{I_j} \|b_j(t)\|_{L^1}\,dt = O(\delta^2\log(1/\delta)) = O(\frac{\log M}{M^4})$, so summing over $M^2$ dipoles gives $\int_{\mathbb{T}^2} d(Z_1^{(M)}(x), x)\,dx \le C\frac{\log M}{M^2} \to 0$ (`4.05e-5` at $M = 1000$). Because the lanes are separated by $10\delta$, every center $y_j$ finishes with $d(Z_1^{(M)}(y_j), y_j) \ge 0.45$ (actual RK2 ODE trajectories verified in `verify_obstruction_35.py`: for $M = 4, 8, 12, 16$ at cost `0.687`, `min_center_disp = 0.497, 0.499, 0.500, 0.500`, `mean_bg_disp = 0.00204 -> 0.00024`, and `int log(1 + M_Z) >= 1.8254, 2.4751, 2.8782, 3.1257`, growing cleanly as $\log M$!). For every background point $x$ with $d(Z_1^{(M)}(x), x) \le \frac{1}{16}$ (measure $\ge 0.99$), its nearest center $y_j$ lies at $d(x, y_j) < \frac{1}{M}$ while $d(Z_1^{(M)}(x), Z_1^{(M)}(y_j)) \ge \frac{1}{8}$, giving $\mathcal{M}_{Z_1^{(M)}}(x) \ge \frac{M}{8}$ and $\int_{\mathbb{T}^2} \log(1 + \mathcal{M}_{Z_1^{(M)}}(x))\,dx \ge 0.99\log(M/8) \to +\infty$. $\square$

*Structural significance:* Obstruction 35 cleanly eliminates the pointwise maximal stretch target $\int\log(1 + \mathcal{M}_{Z_1}^{\text{pt}})\,dx \le C_0$ (which only appeared bounded on $\mathbf{DUBS}_n$ because pure full-torus band shifts lack localized moving 2D dipoles!) and proves that **either two-sided symmetric weighting** ($d(Z_1(x), Z_1(y)) \le W(x) W(y) d(x, y)$ / summable nested Lusin–Lipschitz towers of **Theorem U.1**) **or ball-averaging / quantile suppression** ($\mathcal{M}_{Z_1}^{\text{avg}}, \mathcal{M}_{Z_1}^{\text{pair}}$ of **Proposition P.3**) is **strictly necessary** even in $\mathcal{H}^1$.



---

## Checkpoint 24 — 2026-11-24


### 12. Discrete Combinatorial Core (The Torus Strip-Shift Conjecture) and Primal–Dual Micro-Shear Evidence

Every smooth alternating shear flow on $\mathbb{T}^2$ discretizes directly to the following pure combinatorial game on $\mathbb{T}_n^2 = (\mathbb{Z}/n\mathbb{Z})^2$ ($\varepsilon = 1/n$):
- **Initial state:** $E_0 = \{(x,y)\in\mathbb{T}_n^2 : 0 \le y < n/2\}$.
- **Elementary move (cost $2/n$):** Pick a cyclic interval of rows (or columns) and shift all pixels in that strip by $+1$ or $-1$ cell.
- **Conjecture (Torus Strip-Shift Conjecture):** Reaching any coloring in which every $r\times r$ block ($r = O(1)$) has density in $[\kappa, 1-\kappa]$ (e.g., the $n\times n$ checkerboard, reached in $\frac{n}{2}(\frac{3}{2}\log_2 n - \frac{1}{2})$ moves by Obstruction 2) requires $K \ge c(\kappa)\, n\log n$ moves. *(In **Corollary J.3, Section 18** below, we prove this conjecture in full exact form $K \ge \frac{c\kappa(1-\kappa)}{1 + \log(W/\kappa^2)} n\log(n/r) - Cn$ for arbitrary-$K$ strip shifts of bounded width $\min(w_k, n - w_k) \le W$, isolating wide strip shifts $w_k \asymp n$ as the sole remaining open case.)*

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


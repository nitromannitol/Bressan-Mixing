### 16. Obstruction 12 (Alternating-Shear Commutator Obstruction: Quadratic $L^1$ Error vs Linear $\mathcal{L}_\varepsilon$ Stretch)

In light of Theorem H(2) ($\|X_1 - \tilde X\|_{L^1} \le \frac{1}{4} c^2$ for arbitrary-$K$ alternating shears of cost $c$ and Eulerian 2-shear $\tilde X = V\circ H$), a natural strategy to remove $K$ from Theorem B is to decompose $X_1 = E\circ\tilde X$ with commutator $E := X_1\circ\tilde X^{-1}$ and prove $\mathcal{L}_\varepsilon(E) \le C c^{1+\theta}\log(1/\varepsilon)$ for some $\theta > 0$ (which at $c = (\log(1/\varepsilon))^{-1/\theta}$ would immediately imply $\mathcal{E}(b) \ge c(\kappa)\frac{\log(1/\varepsilon)}{\log\log(1/\varepsilon)}$). **This strategy fails sharply:**

**Analytical Counterexample:** Let $b(t, x)$ alternate rapidly between the horizontal step shear $H_{\text{step}}$ (shifting $y\in[0,1/2)$ right by $c/2$) and vertical step shear $V_{\text{step}}$ (shifting $x\in[0,1/2)$ up by $c/2$), of total cost $2c \ll 1$.
1. On the thin strip $S := [0, 1/2] \times [\frac{1}{2} - \frac{c}{4}, \frac{1}{2}]$ (area $\frac{c}{8}$), a particle starting at $(x_1, \frac{1}{2} - s)$ ($0 < s < c/4$) rises vertically at speed $c/4$, crosses $y = 1/2$ at $t_* = \frac{4s}{c} \in (0, 1)$, and stops moving right, yielding $X_1(x_1, \frac{1}{2} - s) = (x_1 + s,\, \frac{1}{2} - s + \frac{c}{4})$ with exact Jacobian $\begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$.
2. Meanwhile $\tilde X = V\circ H$ translates $S$ rigidly with Jacobian $I$. Hence $E = X_1\circ\tilde X^{-1}$ has Jacobian $\begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$ across the entire strip $S$ of area $\frac{c}{8}$, giving $\|E - \mathrm{id}\|_{L^1} \asymp c^2$ (area $\frac{c}{8}$ times displacement $\frac{c}{4}$), **yet $\mathcal{L}_\varepsilon(E) \ge c_0\, c$ (strictly linear in $c$, never $o(c)$)**!
3. Even for $K = 3$ shears ($H_{c/4}\circ V_{c/2}\circ H_{c/4}$), $E$ retains a step discontinuity of amplitude $c/4$ along a segment of length $1/2$, giving $\mathcal{L}_\varepsilon(E) \asymp c\log(1/c)$.

**Numerical Confirmation (`test_commutator_L.py`, $n = 16, 24, 32$):** For $K = 4$ (`fixed_alt`, $c = 8/n = 0.500, 0.333, 0.250$), the support fraction $|\{E \neq \mathrm{id}\}|/n^2$ equals $0.245\,c$ (`0.121, 0.082, 0.062`) and $\mathcal{L}_\varepsilon(E)$ equals $0.155\,c$ (`0.0787, 0.0513, 0.0380`) — linear in $c$, not quadratic. On random alternating shears at fixed $c = 0.500$, $|\{E \neq \mathrm{id}\}|/n^2$ grows from $0.145$ ($n=16$) to $0.386$ ($n=32$) as distinct cuts cross everywhere, while $\mathcal{L}_\varepsilon(E) = 0.227$ remains $O(c)$.

---

## Checkpoint 7 — 2026-11-24


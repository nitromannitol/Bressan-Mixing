# Scratch Notes: Long-Run Exclusion & Alternating V/H Audit

## 1. Wavevector Invariance Audit on Alternating / Recycled Steepened Staircases
Consider a steepened shear $T(y_1, y_2) = (y_1, y_2 + 2^L y_1)$ (`vertical jump slope 2^L`, action $2^L$ across unit area):
- If $E$ consists of stripes with wavevector $k = R^{-1}(\cos\theta, \sin\theta)$, then $T(E)$ has wavevector
  $$(D T)^{-\top} k = R^{-1}\begin{pmatrix} \cos\theta - 2^L\sin\theta \\ \sin\theta \end{pmatrix}.$$
- Although choosing $\tan\theta = 2^{-L}$ reduces $|(D T)^{-\top} k|$ by $2^{-L}$, achieving coherent tilted stripes of horizontal period $2^L R$ across width $2^L R$ starting from $2^L$ cells of width $R$ cannot be done by local $R \times R$ rotations: along every vertical line $y_1 = c$, $T$ acts as a rigid vertical translation $y_2 \mapsto y_2 + 2^L c$, which preserves 1D vertical slice period!
- Thus if vertical slices $y_1 = c$ have period $R_{q_{J-1}}$, after ANY vertical shear $y_2 \mapsto y_2 + V(y_1)$ they still have vertical slice period $R_{q_{J-1}}$. Merging $2^L$ layers into period $2^L R_{q_{J-1}}$ still costs $\Omega(L)$ per stage (`so \Omega(J L) = \Omega(\log_2(1/\varepsilon))` total).

## 2. Non-Circular Triangular Tower Gate $G_q(y; s, \ell, \tau, \nu)$
In `Theorem 4.5(2)`, set $\Lambda^{(0)} := \Lambda_1 \ge 3680\lambda^{-2}$, $\theta_m := \exp(-\frac{\ln 2}{26880}\lambda^2\Lambda^{(m)})$, $\Lambda^{(m+1)} := \theta_m^{-1/2}\Lambda^{(m)}$, and at shell $q \in \{12, \dots, Q_\varepsilon\}$ define:
$$W_{s, [q_\nu, q - 1]}^{\mathrm{lo}}(y) \;:=\; \sum_{p = q_\nu}^{q - 1} (K_p * \nu_{s, p}^{\mathrm{lo}})(y),$$
$$G_q(y; s, \ell, \tau, \nu) \;:=\; \mathbf{1}_{\{\widehat{U}_{s, \le q - 1}^{\mathrm{lo}}(y) \le \Lambda_1\}} \;\lor\; \mathbf{1}_{\{\forall m \ge 0,\; \mathcal{H}^1(\partial U_\nu \cap \{W_{s, [q_\nu, q - 1]}^{\mathrm{lo}} > \frac{1}{2}\Lambda^{(m)}\}) \le \theta_m \mathcal{H}^1(\partial U_\nu)\}}.$$
Because $W_{s, [q_\nu, q - 1]}^{\mathrm{lo}}$ depends solely on $p \le q - 1$, the induction in $q$ is strictly triangular (`zero circularity`). Moreover, letting $q_{\max} \in \{11, \dots, Q_\varepsilon\}$ be the largest index where the second indicator holds on $(s, \ell, \tau, \nu)$, we have $\widehat{U}_{s, \le q_{\max} - 1}^{\mathrm{lo}}(y) \le W_{s, [q_\nu, q_{\max} - 1]}^{\mathrm{lo}}(y)$, so
$$\int_{\partial U_\nu} \sum_{q = 12}^{Q_\varepsilon} \widehat{w}_{s, q}^{\mathrm{lo}}(y)\,G_q(y; s, \ell, \tau, \nu)\,d\mathcal{H}^1(y) \;\le\; \Big(\tfrac{1}{2}\Lambda_1 + \tfrac{1}{2}\sum_{m=0}^\infty \theta_m^{1/2}\Lambda^{(m)} + 2\pi\lambda_0^{-1} + \Lambda_1 + 2\pi\lambda_0^{-1}\Big)\mathcal{H}^1(\partial U_\nu) \;\le\; (2\Lambda_1 + 4\pi\lambda_0^{-1})\mathcal{H}^1(\partial U_\nu).$$
Consequently, **every** slice $(s, \ell, \tau, \nu)$ contributing to $\dot{b}_q^{\mathrm{hi}}$ violates the tower bound at some $m \ge 0$:
$$\mathcal{H}^1\Big(\partial U_\nu \cap \big\{W_{s, [q_\nu, q - 1]}^{\mathrm{lo}} > \tfrac{1}{2}\Lambda^{(m)}\big\}\Big) \;>\; \theta_m\,\mathcal{H}^1(\partial U_\nu),$$
while in every square $Q$ of side $\ell_\nu = R_{q_\nu}$, $|\{y \in Q : W_{s, [q_\nu, q - 1]}^{\mathrm{lo}}(y) > \frac{1}{2}\Lambda^{(m)}\}| < 7\theta_m^4 \ell_\nu^2$.

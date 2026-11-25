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

## 3. Exact Resolution of the $90^\circ$-Square-Rotation Steepened Recycling Test
Let $n := \log_2(1/\varepsilon)$, fix run length $L \ge 1$, and consider recycling pairs across $J \approx n / L$ steepened staircase levels:
1. Ramp cost across unit area is $\mathbf{B}_{\mathrm{ramp}} \gtrsim 2^L$.
2. At the end of level $j + 1$, each pair has vertical separation $\Delta y_2^{(j+1)}$ inside a strip $I_{j, b}$ of horizontal width $\frac{1}{2} R_j$. Rotating squares $Q_m$ of side $\frac{1}{2} R_j \times \frac{1}{2} R_j$ by $90^\circ$ (`cost O(R_j) per node = O(J) total`) breaks a fraction $\gtrsim \frac{\Delta y_2^{(j+1)}}{R_j}$ of pairs straddling horizontal cell boundaries $\partial Q_m$.
   - For a macroscopic fraction $(1 - \frac{\Delta y_2^{(j+1)}}{R_j})^J \ge c_0$ of pairs to survive $J$ levels, one needs $\frac{\Delta y_2^{(j+1)}}{R_j} \lesssim \frac{1}{J}$.
   - Stretching $|\Delta x_1'|$ from $\Delta y_2^{(j+1)} \lesssim \frac{R_j}{J}$ up to $\sim R_j$ before level $j$'s ramp requires $\ge \log_2(c J)$ gap octaves per level (`total gap shell-mass \gtrsim J \log_2 J`!).
3. Minimizing total cost over ALL $L \ge 1$:
   $$\min_{L \ge 1}\!\left(2^L + \frac{n}{L}\log_2\!\left(\frac{n}{L} + 2\right)\right) \;\gtrsim\; n \;=\; \log_2\!\left(\frac{1}{\varepsilon}\right)$$
   with **zero $\log\log$ loss**, because for $L \le \log_2 n$ we have $\frac{n}{L}\log_2(\frac{n}{L}) \ge \frac{n}{\log_2 n}(\log_2 n - \log_2\log_2 n) \sim n$, while for $L > \log_2 n$ we have $2^L > n$!
4. Moreover, for sets (`X_{1-s}(E_0)`), $90^\circ$ cell rotations without Baker coarsening leave stripe thickness at $\le R_{q_J} \sim \varepsilon$, which cannot match the macroscopic half-band $E_0$ (`perimeter 2`) at $s = 1$.

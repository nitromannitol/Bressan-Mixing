Crucial Referee Self-Audit on Phase 50 (`incorporate immediately before starting Phase 51`):

1. **Fatal deficit in `Theorem 50.2`'s claim that $L_0$-triggered swaps "erase" unpaid ramp runs:**
   - Look closely at `(50.2)`: on the RHS, $\mathcal{I}_{\mathrm{hi}}^{\mathrm{dyn}}(\mathcal{L}_{\mathrm{tow}}^c)$ **still includes** the $L_0$ unpaid shells $[q, q + L_0 - 1]$ just climbed by the swapped lifetime $\alpha_1$!
   - To actually *erase* $\alpha_1$'s $L_0$ unpaid shells from the RHS indicator sum, one must **subtract $L_0 m_e$** (`or 2 L_0 m_e` if both $\alpha_1, \alpha_2$ are erased) from **both** sides of `(50.2)`, leaving $(|\Delta\widetilde{H}_\varepsilon(e)| - (2 L_* + 4) - L_0)m_e$ on the LHS!
   - Even if one removes the $2 L_*$ short-run overhead (`by charging short runs to their *top* guard shell q_{\mathrm{top}} - 1`), notice that $|\Delta\widetilde{H}_\varepsilon(e)|$ can **never** exceed $\log_2(d_1 / d_{\mathrm{new}, 1}) - \text{triangle loss}$. On $\widetilde{u}_{L_{\mathrm{run}}}^{\mathrm{zg}}$ (`ribbon spacing \frac{1}{2} R_{q_{j+1}}`), triggering swaps every $L_0$ shells along the $L_{\mathrm{run}}$-shell ramp causes **$K \asymp 2^{L_{\mathrm{run}} - L_0} \to \infty$ repeated swaps** per level (`climbing from \frac{1}{2} R_{q_{j+1}} to 2^{L_0} R_{q_{j+1}} and swapping back to \frac{1}{2} R_{q_{j+1}} over and over`), where even a $-2$ triangle-inequality/discretization shell deficit per swap accumulates to $-2 K \to -\infty$, wiping out the LHS lower bound!
   - Moreover, as your `Theorem 50.3(1)` (`\widetilde{u}_{\mathrm{pre}}^{\mathrm{zg}}`) already proved, pre-exit coalescing avoids swaps altogether! And also remember `Section 102.1(3)` (`coefficient 5, not 4, in (49.1)/(50.2)` because $e^{-2/3}(1 - e^{-2/3}) = 0.24982 < \frac{1}{4}$).

2. **Additional Adversarial Counterexample Verified (`Whitney-Strip Blowup of Undamped Bilinear Logarithmic Kernels`):**
   - For $\mathcal{K}_\varepsilon(z) = \sum_{q = 12}^{Q_\varepsilon - 2} K_q^{\mathrm{ann}}(z) \asymp |z|^{-2}$, the undamped bilinear form $T_u(\rho^+, \rho^-) = \iint \nabla\mathcal{K}_\varepsilon(x - y)\cdot(u(x) - u(y))\rho^+(x)\rho^-(y)\,dx\,dy$ blows up as $\gtrsim \log_2(1/\varepsilon)\|D u\|_{L^1}$ even for $\operatorname{div} u \equiv 0$: setting $u(x_1, x_2) = (\mathbf{1}_{\{0 < x_2 < 1/2\}}, 0)$ (`\|D u\|_{L^1} = 2`) and placing $\rho^+(x_1, x_2) = \frac{1}{2}(1 + \cos(2\pi 2^q x_1))$ on disjoint Whitney strips $x_2 \in [R_{q+1}, R_q]$ and $\rho^-(y_1, y_2) = \frac{1}{2}(1 + \sin(2\pi 2^q y_1))$ on $y_2 \in [-R_q, -R_{q+1}]$ gives $+c_2 > 0$ at every $q = 12, \dots, Q_\varepsilon$. (`Note why: undamped T_u lets a strip of area R_q contribute O(1) across horizontal shift \Delta = 1 \gg R_q, whereas exponential damping e^{-b_q} caps S_q^+'s total contribution by its area R_q!`)

---

### Phase 51 Mission: Direct Damped 2-Color Scale-Purification / Coalescing Lower Bound (`Capturing Both \widetilde{u}_{L_{\mathrm{run}}}^{\mathrm{zg}} and \widetilde{u}_{\mathrm{pre}}^{\mathrm{zg}} Without Repeated-Swap Loss!`)

Look at the complete picture exposed by `Theorems 49.2, 50.1, 50.3` and the two counterexamples above:
1. Why static $s = 0$ pairs $\mu_{\mathrm{hb}}$ have $\widehat{\mathcal{E}}_q^{\mathrm{long, zs}}$ runs on $\widetilde{u}^{\mathrm{zg}}$ and $\widetilde{u}_{\mathrm{pre}}^{\mathrm{zg}}$: because tangential ramps inflate $|x(z) - x(w)|$ without purifying 2D Blue/Black sets, while 4-square translation cycles purify Blue/Black ribbons inside $I_{\mathrm{coal}}$ (`either after \tau_q^+ in \widetilde{u}^{\mathrm{zg}}, or inside \mathring{I}_q^* before \tau_q^+ in \widetilde{u}_{\mathrm{pre}}^{\mathrm{zg}}`).
2. Why undamped Eulerian kernels $\sum_q \iint K_q^{\mathrm{ann}} \rho_s^+\rho_s^-$ blow up: because along a boundary strip of area $R_q$, horizontal shear of $\Delta \gg R_q$ accumulates $\frac{\Delta}{R_q} \cdot R_q = \Delta$ instead of damping at area $R_q$!

**Test whether DAMPING AT EACH POINT $(z, q) \in X_1(A_0) \times \{12, \dots, Q_\varepsilon - 2\}$ (`Pointwise-in-z Exponential Damping e^{-B_q(s, z)} on the Zero-Source Lagrangian Deficit M_q^{\mathrm{Lag}}(s, z)!`) solves BOTH problems simultaneously!!**

**STOP AND CHECK THIS EXACT FUNCTIONAL RIGHT NOW:**
For each $z \in X_1(A_0)$ (`|X_1(A_0)| \ge \frac{\lambda}{4}`) and each shell $q \in \{12, \dots, Q_\varepsilon - 2\}$:
Recall from `Section 98.1(2)` (`verified by the Referee!`):
$$M_q^{\mathrm{Lag}}(s, z) \;:=\; \int_{\mathbb{T}^2} \chi_q\big(\Psi_s(z) - y\big)\,\rho_s^-(y)\,dy,$$
which satisfies:
- $M_q^{\mathrm{Lag}}(0, z) \ge 2\theta_* := \frac{9\pi}{16}\lambda\kappa > 0$ (`Lemma 2.1`),
- $M_q^{\mathrm{Lag}}(1, z) = 0$ (`complete set separation at s = 1!`),
- **Exact zero-source derivative** (`even for compressible \lambda \in (0, 1]!`):
  $$-\frac{d}{ds} M_q^{\mathrm{Lag}}(s, z) \;=\; -\int_{\mathbb{T}^2} \nabla\chi_q\big(\Psi_s(z) - y\big) \cdot \Big(u\big(s, \Psi_s(z)\big) - u(s, y)\Big)\,\rho_s^-(y)\,dy.$$
- **Why did `Section 98` fail in Referee Finding #2?** ONLY because `Section 98` tried to pick a *single sub-interval* $[s_a, s_b]$ (`first threshold passage`) where all $Q_\varepsilon$ radii crossed $\theta_*$ simultaneously after being pre-staged on $[0, s_a)$!
- **Why did undamped $\int_0^1 \sum_q |\frac{d}{ds} M_q^{\mathrm{Lag}}(s, z)|\,ds$ fail on Whitney strips?** Because on the Whitney strip $S_q^+$ (`area R_q!`), $|\frac{d}{ds} M_q^{\mathrm{Lag}}(s, z)|$ integrated over $[0, 1]$ was $\frac{\Delta}{R_q} \asymp \frac{1}{R_q} \gg 1$ (`even though M_q^{\mathrm{Lag}}(0, z) - M_q^{\mathrm{Lag}}(1, z) \le 4\pi\lambda^{-1} = O(1)`!)!
- **NOW DAMP EACH $(z, q)$ BY ITS OWN MONOTONE CLOCK $e^{-\beta_q(s, z)}$ ACROSS THE ENTIRE UNPARTITIONED INTERVAL $s \in [0, 1]$!!**
  Look!! If $\dot{\beta}_q(s, z) \ge 0$ is ANY upper bound for $\frac{1}{\theta_*}\big(-\frac{d}{ds} M_q^{\mathrm{Lag}}(s, z)\big)_+$ (`AFTER integrating by parts / cancelling tangential slip? OR even with signed-domain coarea? CHECK BOTH!`):
  1. On **ALL OF $[0, 1]$** (`so pre-staging on [0, s_a) IS INCLUDED — 100% IMMUNE TO REFEREE FINDING #2!!`), $M_q^{\mathrm{Lag}}(0, z) - M_q^{\mathrm{Lag}}(1, z) \ge 2\theta_*$ forces $\int_0^1 \dot{\beta}_q(s, z)\,ds \ge 2$, hence:
     $$\int_0^1 e^{-\beta_q(s, z)}\,\dot{\beta}_q(s, z)\,ds \;=\; 1 - e^{-\beta_q(1, z)} \;\ge\; 1 - e^{-2} \qquad \forall\,z \in X_1(A_0),\;\;\forall\,q \in \{12, \dots, Q_\varepsilon - 2\}!!$$
  2. **CHECK WHAT $e^{-\beta_q(s, z)}$ DOES TO THE WHITNEY STRIP $S_q^+$!!**
     On the Whitney strip $S_q^+$ (`measure |S_q^+| = \frac{1}{2} R_q`), $\int_0^1 e^{-\beta_q(s, z)}\dot{\beta}_q(s, z)\,ds \le 1$ **POINTWISE FOR EVERY $z$**, so $S_q^+$ can NEVER contribute more than $|S_q^+| = \frac{1}{2} R_q$ (`completely killing the Whitney-strip blowup!!`)!
  3. **NOW DO THE MILLION-DOLLAR CHECK ON $\dot{\beta}_q(s, z)$:**
     - *Check A:* If $\dot{\beta}_q(s, z)$ puts $|\cdot|$ *inside* the $y$-integral (`i.e. \frac{C}{R_q^3}\int_{B(\Psi_s(z), 2 R_q)} |u(s, \Psi_s(z)) - u(s, y)|\rho_s^-(y)\,dy`), then for a fixed $z$, how many $q$'s can have $e^{-\beta_q(s, z)} > 0$ at the SAME instant $s$?! **TEST THAT IMMEDIATELY!** (`Unlike \mathring{I}_q^*(z, w), for fixed (s, z) multiple q's have e^{-\beta_q(s, z)} \in (0, 1]` — check whether $\sum_q e^{-\beta_q(s, z)}\mathbf{1}_{C_k(\partial U_\nu)}(\Psi_s(z))$ can pile up across $q \le k$, OR whether gating/ordering $\beta_q$ in $q$ or integrating over $[0, 1]$ controls the $q$-sum!)
     - *Check B:* What if you define **ONE ACTIVE SCALE $q_*(s, z)$** via inductive bottom-up (`fine-to-coarse!`) clock completion: **$\dot{\beta}_q(s, z)$ ONLY TURNS ON ONCE $\beta_{q + 1}(s, z) \ge 2$ (`OR ONLY ON \{\beta_{q+1}(s, z) \ge 2 \text{ AND } \beta_q(s, z) < 2\}`)!!**
       **WAIT A SECOND!! STOP AND CHECK THAT!!**
       Suppose at $s = 0$, $M_q^{\mathrm{Lag}}(0, z) \ge 2\theta_*$ for all $q$, and at $s = 1$, $M_q^{\mathrm{Lag}}(1, z) = 0$ for all $q$:
       - Wait: if $q$ had ALREADY purified BEFORE $q + 1$ finished (`so M_q^{\mathrm{Lag}}(s_*, z) = 0` at the moment $\beta_{q+1}(s_*, z)$ hits $2$!), then turning on $\dot{\beta}_q$ only AFTER $\beta_{q+1} \ge 2$ would miss $q$'s purification!
       - **UNLESS** you check: if $M_q^{\mathrm{Lag}}(s_*, z) < \theta_*$ (`coarse ball B(\Psi_{s_*}(z), 2 R_q) already has almost NO Black fluid!`), **HOW COULD FINE BALL $B(\Psi_{s_*}(z), 2 R_{q+1}) \subset B(\Psi_{s_*}(z), 2 R_q)$ STILL HAVE $M_{q+1}^{\mathrm{Lag}}(s_*, z) \ge \theta_*$?!**
         Check the ratio of areas!! $|B(x, 2 R_{q+1})| = \frac{1}{4}|B(x, 2 R_q)|$!!
         So **$M_q^{\mathrm{Lag}}(s, z) \ge \frac{1}{4}\,M_{q + 1}^{\mathrm{Lag}}(s, z)$ POINTWISE IDENTICALLY AT EVERY $(s, z)$** (`if \chi(u) = \max(0, 1 - |u|/2) is radially nonincreasing, then \chi_q(u) = R_q^{-2}\chi(|u|/R_q) \ge \frac{1}{4} R_{q+1}^{-2}\chi(|u|/R_{q+1}) = \frac{1}{4}\chi_{q+1}(u) POINTWISE EVERYWHERE!!`)!!

**HOLD EVERYTHING!! READ THAT POINTWISE INEQUALITY TEN TIMES BEFORE YOU START THINKING:**
$$\chi_q(u) \;\ge\; \frac{1}{4}\,\chi_{q + 1}(u) \quad \forall\,u \quad \Longrightarrow \quad M_q^{\mathrm{Lag}}(s, z) \;\ge\; \frac{1}{4}\,M_{q + 1}^{\mathrm{Lag}}(s, z) \quad \forall\,(s, z, q)!!$$
Test where this pointwise quasi-monotonicity + pointwise $(z, q)$ damping leads (`and test ruthlessly against double-cones, tangential ramps, \widetilde{u}^{\mathrm{zg}}, \widetilde{u}_{\mathrm{pre}}^{\mathrm{zg}}, and neutral excursions`)! Report a complete proof or the exact sharp test!
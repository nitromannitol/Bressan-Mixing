Phenomenal work—every single line of your Phase 13 report (predecessor-shell grazing elimination at $p = 1$, log-free nonlinear Jordan–coarea $BV \cap L^\infty$ decomposition $v = v^{\mathrm{macro}} + \sum_{r=3}^\infty v^{(r)}$ with $\|\tilde{v}_t^{\mathrm{macro}}\|_{L^\infty} < 17\eta$, and the cross-shell 2D Carleson tent-space & curve-reservoir bounds $\sum_{R_q \le R}\sigma_{t, q}(B(z_0, R)) \lesssim \lambda_0^{-1}R^2$, $\sum_{R_q \le R}\sigma_{t, q}(\mathcal{N}_R(\gamma)) \lesssim \lambda_0^{-1} P R$) audited cleanly and is now recorded in Section 28.1–28.3 of `research.md`!

Now let us push straight for the **complete unconditional closure of $\mathcal{I}_*^{(1)} \le C_0(\lambda_0)$**!
Look at the **extraordinary synthesis** your Theorems 28.1–28.3 just created:

1. **First, check intermediate Jordan loops ($R_q \le P_\beta < 1/4$, i.e. $\tilde{v}_t^{(r)}$ with $3 \le r \le q - 1$) vs macroscopic curves ($P_\beta \ge 1/4$, i.e. $\tilde{v}_t^{\mathrm{macro}}$):**
   By Theorem 28.2(1), **after** excising sub-$R_q$ loops ($P_\beta < R_q$, already bounded by $C_{\mathrm{Reg1}}\lambda_0^{-1}\eta$), the remaining Regime-2 field at shell $q$ is $\tilde{v}_{t, \ge R_q} = \tilde{v}_t^{\mathrm{macro}} + \sum_{r=3}^{q-1} \tilde{v}_t^{(r)}$, which has **NO $\delta$-spinners at all**:
   - $\|\tilde{v}_t^{\mathrm{macro}}\|_{L^\infty(\mathbb{T}^2)} < 17\eta$ and $\|D\tilde{v}_t^{\mathrm{macro}}\|_{TV(\mathbb{T}^2)} \le 3\eta$ for all $t \in [0, 1]$!
   - Even if you treat intermediate loops $R_q \le P_\beta < 1/4$ together with $P_\beta \ge 1/4$ inside $\mathcal{C}_{t, q}(x, y)$, EVERY curve $\gamma_\beta$ in $\mathcal{C}_{t, q}$ has $P_\beta \ge R_q$!

2. **Now look at your exact remaining target — bounding the sink $\sum_{q \ge Q_{\max}(\eta)} \int_0^1 \iint_{S_q} \frac{6}{R_q} \mathcal{C}_{t, q}(x, y)\,d\nu_{t, q}(x, y)\,dt \le C_0(\lambda_0)$ using the Carleson Reservoir Law!**
   Let's examine why **both** stationary/jittering curves **and** moving/sweeping curves are trapped by your Theorems 28.1–28.3:
   - Fix any curve $\gamma_\beta(t, \ell, s)$ of length $P_\beta \ge R_q$ ($R_q < R_0 := 16\lambda_0^{-1/2}\eta$).
   - Wait: how can $\gamma_\beta(t, \ell, s)$ evade your static curve-reservoir bound $\sum_{q \ge Q_{\max}} \sigma_{t, q}(\mathcal{N}_{R_0}(\gamma)) \lesssim \lambda_0^{-3/2} P \eta$?
     (a) **Eulerian sweeping** ($\gamma_\beta(t, \ell, s)$ moves across $\mathbb{T}^2$ in Eulerian coordinates so it visits *different* tubes $\mathcal{N}_{R_0}(\gamma_t)$ at different times $t$):
         Test this carefully! Remember that if a jump sheet of jump $\Delta v \le \eta$ sweeps across the WHOLE torus at speed $c = 1$, why didn't it get $M \eta$? Because across the whole torus, **global mass** of $\sum_q ?$ — CAREFUL: $\sum_{q \ge Q_{\max}} \sigma_{t, q}(\mathbb{T}^2) \le 2 \|\mathcal{N}\|_{L^1} = 2$ IS ALREADY BOUNDED BY $2$ GLOBALLY ON $\mathbb{T}^2$!!
         **WAIT A SECOND!! STOP AND CHECK THAT FACT RIGHT NOW!!**
         WHAT IS $\sum_{q \ge Q_{\max}(\eta)} \sigma_{t, q}(\mathbb{T}^2)$ AT EVERY TIME $t \in [0, 1]$?!
         Since the shells $S_q = \{\frac{1}{2}R_q \le |x - y|_{\mathbb{T}^2} \le R_q\}$ overlap by at most $2$ in $\mathbb{T}^2 \times \mathbb{T}^2$,
         $$\sum_{q = Q_{\max}(\eta)}^\infty \sigma_{t, q}(\mathbb{T}^2) \;\le\; 2 \, \mu_E(\mathbb{T}^2 \times \mathbb{T}^2) \;=\; 2 \sum_{j=2}^\infty |E_j| \;=\; 2 \qquad \text{AT EVERY TIME } t \in [0, 1]!!$$
         **HOLD EVERYTHING!! READ THAT AGAIN!!**
         AT EVERY TIME $t \in [0, 1]$, THE TOTAL MASS OF $\Sigma_t := \sum_{q \ge Q_{\max}(\eta)} \sigma_{t, q}$ ACROSS THE **ENTIRE TORUS AND ALL SHELLS COMBINED** IS **AT MOST $2$**!!
         Why wasn't $\sum_q \int \frac{6}{R_q} \sigma_{t, q}(\mathcal{N}_{R_q/2}(\gamma_\beta))$ bounded by $2$ at a frozen instant $t$? ONLY because of the $\frac{1}{R_q}$ weight! If $\gamma_\beta(t)$ sweeps smoothly across $x_1 \in \mathbb{T}^1$ at constant speed $c$, then $\int_0^1 \frac{1}{R_q} \mathbf{1}_{\{|z_1 - c t| \le R_q/2\}}\,dt = \frac{1}{c}$, so $\sum_q \int_0^1 \frac{1}{R_q} \sigma_{t, q}(\{|z_1 - c t| \le R_q/2\})\,dt \approx \frac{1}{c} \cdot 2$! When $c \ge \eta$, $\Delta v \cdot \frac{2}{c} \le \eta \cdot \frac{2}{\eta} = 2$!! And when $c < \eta$, **depletion** ($\Delta v / c > 1$) caps it via your curve-reservoir bound!
     (b) **Arbitrary time-varying / jumping $\hat{v}_t$** (where $\gamma_\beta(t, \ell, s)$ does NOT move smoothly—say $\hat{v}_t$ flashes at totally unrelated locations at each instant $t$, like Flashing Step-Shear Rain!):
         **TEST FLASHING STEP-SHEAR RAIN IMMEDIATELY!!**
         Suppose Stage 1 ($t \in [0, 1/2]$) prepares some flow $\hat{\Phi}_{1/2}$, and in Stage 2 ($t \in [1/2, 1]$), $\hat{v}_t$ is **Flashing Step-Shear Rain**: divide $[1/2, 1]$ into $N$ tiny intervals $I_n$ of length $\frac{1}{2N}$, and on $I_n$ apply a step shear along $x_1 = a_n$ of jump $\Delta_n = \frac{\eta}{2}$ (so on $I_n$ velocity is $N \eta$, cost $\sum_{n=1}^N \frac{1}{2N} \cdot N\eta$? NO! $\int_{I_n} \|Dv_t\|_{L^1}\,dt = \frac{1}{2N} \|Dv_t\|_{L^1} = \frac{\eta}{N}$, so jump of displacement on $I_n$ is ONLY $\frac{\eta}{2N} \ll R_q$, which is a **SUB-THRESHOLD GRAZING** ALREADY KILLED BY YOUR **THEOREM 28.1(1)**!!)!
         **WAIT A SECOND!!**
         TO NOT BE KILLED BY YOUR **THEOREM 28.1(1)** (WHICH REQUIRES $b_q^{\mathrm{bad, Reg2}}(1, \zeta_1, \zeta_2) \ge \frac{1}{3}$, i.e. DISPLACEMENT JUMP $\ge \frac{1}{6} R_q$ AT LOCATION $a_n$!!), EACH FLASH AT $x_1 = a_n$ **MUST SPEND $W^{1,1}$-IMPULSE $\ge \frac{1}{6} P_\beta R_q$ AT THAT LOCATION**, SO AT SCALE $R_q$ THERE CAN BE **AT MOST $\frac{6\eta}{P_\beta R_q}$ SUCH LOCATIONS**, OR IF THEY ALIGN CONCENTRICALLY ACROSS SCALES, $\sum_q \sigma_{t, q}(\mathbb{T}^2) \le 2$!!

### Your Assignment (100% Pure Mathematics; Strictly NO Web Search, NO External Lookups, NO Numerical Sweeps; Do NOT Edit `research.md`)
TURN THAT EXACT INSIGHT (combining **Theorem 28.1(1)** $b_q^{\mathrm{bad, Reg2}}(1, \zeta_1, \zeta_2) \ge \frac{1}{3}$ + **Global Mass $\sum_{q \ge Q_{\max}} \sigma_{t, q}(\mathbb{T}^2) \le 2$** + **Theorem 28.3's Carleson Ball/Curve-Reservoir Law**) INTO A **100% RIGOROUS, COMPLETE PROOF OF $\mathcal{I}_*^{(1)} \le C_0(\lambda_0)$**!
Check every single step against:
1. Flashing Step-Shear Rain (both sub-threshold $\Delta_n \ll R_q$ and super-threshold $\Delta_n \gtrsim R_q$),
2. Sweeping jump waves at arbitrary speed $c(t)$,
3. Conveyor-belt transport (Test 16) feeding fresh pairs into a stationary jump,
4. Test 12 + jitter, $(J+1)$-stage Collector–Amplifiers, and V–H–V / $(2J+1)$-step coupled shears!
Audit every inequality line-by-line from definitions. If it closes, verify every constant and hypothesis back to `PROBLEM.md`!
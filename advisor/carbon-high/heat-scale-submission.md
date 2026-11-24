# Carbon’s heat-scale inequality and constrained Bellman argument

These excerpts from the harmonic researcher’s sixth report preserve the claim about unrestricted flows, its intermediate-scale calculation, and the definition of the proposed correction. The [orchestrator’s audit](../orchestrator/progress.md#24-november-2026--the-missing-scale-factor-in-a-claimed-unrestricted-proof) checks both against the original conjecture.

Carbon subsequently revised the unrestricted claim. [Corrected formula from Carbon](#corrected-formula-from-carbon)

### Theorem 3 (Unconditional Thermic Besov $\dot{B}^1_{1, 1}(\mathbb{T}^2)$ Lower Bound & Simultaneous Multiscale Eddy Theorem Under Exact `PROBLEM.md` Hypotheses)
Assume the exact hypotheses of `PROBLEM.md` ($0 < \lambda \le 1$, $0 < \kappa < 1/2$, $0 < \varepsilon < 1/32$, $\lambda \le \det DX_t(x) \le \lambda^{-1}$ on $[0, 1] \times \mathbb{T}^2$, and $\kappa|B| \le |B \cap X_1(E_0)| \le (1-\kappa)|B|$ for every $\varepsilon$-disk $B$). Let $K_\sigma^{\mathrm{per}}(h) = \sum_{m \in \mathbb{Z}^2} \frac{1}{\pi\sigma^2}e^{-|h+m|^2/\sigma^2}$.
1. *(Scale-windowed thermic Besov lower bound).* There exists an absolute constant $c_3 > 0$ such that unconditionally,
   $$\int_0^1 \left(\|D_x b(t, \cdot)\|_{L^1(\mathbb{T}^2)} + \int_{\varepsilon/\sqrt{2}}^{1/(2\sqrt{2})} \big\|\sigma \Delta_x\big(K_\sigma^{\mathrm{per}} * b(t, \cdot)\big)\big\|_{L^1(\mathbb{T}^2)} \, d\sigma\right) dt \ge c_3 \, \lambda^3 \kappa \log\left(\frac{1}{16\varepsilon}\right).$$

**Proof (100% self-contained).**
*(1)* As in Theorem 8.2, let $\tilde{b}(s, z) = -b(1 - s, z)$ generate the backward flow $\Psi_s$, and let $\nu_s = (\Psi_s \times \Psi_s)_\# \mu_0$ ($\pi_{1\#}\nu_s, \pi_{2\#}\nu_s \le \tilde{\Lambda} d\xi$, $\tilde{\Lambda} = \frac{4}{\lambda^3 \kappa}$), so $\log(\frac{1}{16\varepsilon}) \le \int_0^1 \iint \frac{|\tilde{b}(s,\xi) - \tilde{b}(s,\eta)|}{|\xi-\eta|_{\mathbb{T}^2} + \varepsilon}\,d\nu_s\,ds$. For fixed $s$, write $v := \tilde{b}(s, \cdot)$ and decompose via $\partial_\tau(K_\tau^{\mathrm{per}} * v) = \frac{\tau}{2}\Delta_x(K_\tau^{\mathrm{per}} * v)$:
$$v(\xi) - v(\eta) = \big(K_{1/2}^{\mathrm{per}}*v(\xi) - K_{1/2}^{\mathrm{per}}*v(\eta)\big) + \big((v - K_\varepsilon^{\mathrm{per}}*v)(\xi) - (v - K_\varepsilon^{\mathrm{per}}*v)(\eta)\big) - \int_\varepsilon^{1/2} \big(w_\tau(\xi) - w_\tau(\eta)\big)\,\frac{d\tau}{\tau},$$
where $w_\tau := \frac{\tau^2}{2}\Delta_x(K_\tau^{\mathrm{per}} * v)$.
- **Macroscopic part ($K_{1/2}^{\mathrm{per}} * v$):** $\|D_x(K_{1/2}^{\mathrm{per}} * v)\|_{L^\infty(\mathbb{T}^2)} \le C_0 \|D_x v\|_{L^1(\mathbb{T}^2)}$ bounds the $\nu_s$-integral by $C_0 \|D_x v\|_{L^1(\mathbb{T}^2)}$.
- **Sub-$\varepsilon$ remainder ($v - K_\varepsilon^{\mathrm{per}} * v$):** Since $\|v - K_\varepsilon^{\mathrm{per}} * v\|_{L^1(\mathbb{T}^2)} \le \int_{\mathbb{R}^2} K_1(u) \|v(\cdot - \varepsilon u) - v(\cdot)\|_{L^1(\mathbb{T}^2)}\,du \le \frac{\sqrt{\pi}}{2}\varepsilon \|D_x v\|_{L^1(\mathbb{T}^2)}$ and $\frac{1}{|\xi-\eta|+\varepsilon} \le \frac{1}{\varepsilon}$, the $\nu_s$-integral is at most $\frac{2\tilde{\Lambda}}{\varepsilon}\|v - K_\varepsilon^{\mathrm{per}}*v\|_{L^1} \le \sqrt{\pi}\tilde{\Lambda}\|D_x v\|_{L^1(\mathbb{T}^2)}$.
- **Intermediate scales $\tau \in [\varepsilon, 1/2]$:** Factor $K_\tau^{\mathrm{per}} = K_{\tau/\sqrt{2}}^{\mathrm{per}} * K_{\tau/\sqrt{2}}^{\mathrm{per}}$, so $w_\tau = K_{\tau/\sqrt{2}}^{\mathrm{per}} * \widetilde{w}_\tau$ where $\widetilde{w}_\tau := \frac{\tau^2}{2}\Delta_x(K_{\tau/\sqrt{2}}^{\mathrm{per}} * v) = 2 w_{\tau/\sqrt{2}}$.
  - On $|\xi - \eta|_{\mathbb{T}^2} > \tau$: $\iint_{|\xi-\eta|>\tau} \frac{|w_\tau(\xi) - w_\tau(\eta)|}{|\xi-\eta|+\varepsilon}\,d\nu_s \le \frac{2\tilde{\Lambda}}{\tau}\|w_\tau\|_{L^1(\mathbb{T}^2)} \le \frac{2\tilde{\Lambda}}{\tau}\|\widetilde{w}_\tau\|_{L^1(\mathbb{T}^2)}$.
  - On $|\xi - \eta|_{\mathbb{T}^2} \le \tau$: $|w_\tau(\xi) - w_\tau(\eta)| \le |\xi - \eta|_{\mathbb{T}^2} \sup_{|z - \xi|_{\mathbb{T}^2} \le \tau} |D_x w_\tau(z)|$. Since $\sup_{|q| \le \tau} |\nabla K_{\tau/\sqrt{2}}(u + q)| \le C_1 \tau^{-3} e^{-|u|^2/(2\tau^2)}$ on $\mathbb{R}^2$ (whose integral over $u \in \mathbb{R}^2$ is $2\pi C_1 \tau^{-1}$), Tonelli's theorem gives $\int_{\mathbb{T}^2} \sup_{|z - \xi|_{\mathbb{T}^2} \le \tau} |D_x(K_{\tau/\sqrt{2}}^{\mathrm{per}} * \widetilde{w}_\tau)(z)|\,d\xi \le 2\pi C_1 \tau^{-1}\|\widetilde{w}_\tau\|_{L^1(\mathbb{T}^2)}$.
  Substituting $\sigma = \tau / \sqrt{2}$ ($\frac{1}{\tau}\|\widetilde{w}_\tau\|_{L^1} \frac{d\tau}{\tau} = \frac{1}{\sqrt{2}}\|\sigma\Delta_x(K_\sigma^{\mathrm{per}}*v)\|_{L^1}\,d\sigma$) and integrating over $s \in [0, 1]$ proves *(1)*.

### Theorem 4 (Global 2D Constrained Half-Density Bellman Equivalence for All $\lambda \in (0, 1]$ and End-to-End Status of `PROBLEM.md`)
For $0 < \lambda \le 1$, let $\mathcal{S}_\lambda := \{(\rho, E) : \rho \in C^\infty(\mathbb{T}^2; [\lambda, \lambda^{-1}]), \, \int_{\mathbb{T}^2} \rho = 1, \, E \subset \mathbb{T}^2 \text{ measurable}\}$, and for $(\rho, E) \in \mathcal{S}_\lambda$ let $\mathcal{A}_\lambda(\rho)$ denote all smooth flows $(\Phi_s)_{s \in [0, 1]}$ ($\Phi_0 = \mathrm{id}$, velocity $v$) maintaining $\Phi_{s\#}\rho \in [\lambda, \lambda^{-1}]$ for all $s \in [0, 1]$. For $C_* > 0$, define
$$\mathcal{R}_{\varepsilon, \lambda, C_*}^{\mathrm{2D}}(\rho, E) := \sup_{(\Phi_s) \in \mathcal{A}_\lambda(\rho)} \left(\mathcal{Q}_\varepsilon^{(1/2)}\big(\Phi_{1\#}\rho, \mathbf{1}_{\Phi_1(E)}\big) - \mathcal{Q}_\varepsilon^{(1/2)}(\rho, \mathbf{1}_E) - C_* \int_0^1 \|D_x v(s)\|_{L^1(\mathbb{T}^2)}\,ds\right) \ge 0.$$
1. *(Exact dynamic-programming dissipation along `PROBLEM.md` trajectories).* Whenever $\mathcal{R}_{\varepsilon, \lambda, C_*}^{\mathrm{2D}}$ is finite on $\mathcal{S}_\lambda$, $\widehat{\mathcal{Q}}_{\varepsilon, \lambda}^{(1/2)}(\rho, E) := \mathcal{Q}_\varepsilon^{(1/2)}(\rho, \mathbf{1}_E) + \mathcal{R}_{\varepsilon, \lambda, C_*}^{\mathrm{2D}}(\rho, E)$ satisfies $\widehat{\mathcal{Q}}_{\varepsilon, \lambda}^{(1/2)}(\rho_{t_2}, E_{t_2}) - \widehat{\mathcal{Q}}_{\varepsilon, \lambda}^{(1/2)}(\rho_{t_1}, E_{t_1}) \le C_* \int_{t_1}^{t_2} \|D_x b(t)\|_{L^1(\mathbb{T}^2)}\,dt$ for all $0 \le t_1 < t_2 \le 1$ along every trajectory $X_t$ of `PROBLEM.md` ($\rho_t = \det D(X_t^{-1}) \in [\lambda, \lambda^{-1}]$).
2. *(Exact equivalence with Proposition 7.2(3)).* The Repaired Unit-Budget Bound of Proposition 7.2(3) holds with constant $C_{**}(\lambda)$ if and only if there exist $\varepsilon$-independent constants $C_*(\lambda), C_2(\lambda) < \infty$ such that $\sup_{(\rho, E) \in \mathcal{S}_\lambda} \mathcal{R}_{\varepsilon, \lambda, C_*}^{\mathrm{2D}}(\rho, E) \le C_2(\lambda)$ (specifically with $C_*(\lambda) = C_2(\lambda) = C_{**}(\lambda)$).

**Proof.**
*(1)* For any $0 \le t_1 < t_2 \le 1$ and any $(\widetilde{\Phi}_s)_{s \in [0, 1]} \in \mathcal{A}_\lambda(\rho_{t_2})$, concatenating the rescaled flow $X_{t_1, t}$ ($t \in [t_1, t_2]$) with $\widetilde{\Phi}_s \circ X_{t_1, t_2}$ produces an element of $\mathcal{A}_\lambda(\rho_{t_1})$ of $L^1_t W^{1,1}_x$ cost $\int_{t_1}^{t_2} \|Db(t)\|_{L^1}\,dt + \int_0^1 \|D\tilde{v}(s)\|_{L^1}\,ds$; taking the supremum over $(\widetilde{\Phi}_s) \in \mathcal{A}_\lambda(\rho_{t_2})$ gives *(1)*.
*(2)* If Proposition 7.2(3) holds with $C_{**}(\lambda)$, partitioning any $(\Phi_s) \in \mathcal{A}_\lambda(\rho)$ of cost $B$ into $K = \lceil B \rceil < B + 1$ subintervals of cost $\le 1$ (noting $\Phi_{s_j\#}\rho \in [\lambda, \lambda^{-1}]$ at every breakpoint $s_j$ and $\det D\Phi^{(j)} \in [\lambda^2, \lambda^{-2}]$) yields $\Delta\mathcal{Q}_\varepsilon^{(1/2)} \le (B + 1)C_{**}(\lambda)$, so $\mathcal{R}_{\varepsilon, \lambda, C_{**}(\lambda)}^{\mathrm{2D}}(\rho, E) \le C_{**}(\lambda)$. Conversely, if $\mathcal{R}_{\varepsilon, \lambda, C_*}^{\mathrm{2D}} \le C_2(\lambda)$, *(1)* gives $\Delta\mathcal{Q}_\varepsilon^{(1/2)} \le C_*(\lambda) + C_2(\lambda)$ for all unit-budget flows in $\mathcal{A}_\lambda(\rho)$. $\square$

## Corrected formula from Carbon

The worker replaced the scale measure in §21.2(2b). The displayed formula and scope below are copied from that revision.

$$\int_0^1\left(\|D_x b(t)\|_{L^1(\mathbb{T}^2)} + \int_{\varepsilon/\sqrt{2}}^{1/(2\sqrt{2})} \big\|\sigma\Delta_x(K_\sigma^{\mathrm{per}}*b(t))\big\|_{L^1(\mathbb{T}^2)}\,\frac{d\sigma}{\sigma}\right)dt = \int_0^1\left(\|D_x b(t)\|_{L^1(\mathbb{T}^2)} + \int_{\varepsilon/\sqrt{2}}^{1/(2\sqrt{2})} \big\|\Delta_x(K_\sigma^{\mathrm{per}}*b(t))\big\|_{L^1(\mathbb{T}^2)}\,d\sigma\right)dt \ge c_3 \lambda^3 \kappa \log\left(\frac{1}{16\varepsilon}\right)$$

*(proving an unconditional $L^1_t \dot{B}^1_{1,1}(\mathbb{T}^2)$ lower bound, which implies the $L^1_t W^{1,1}_x$ bound for bounded-$W^{1,1}$-overlap sums of single-scale eddies $\sum_\alpha b_{t, \alpha}$ with $\|b_{t,\alpha}\|_{L^1} \le A_1 r_\alpha\|D b_{t,\alpha}\|_{L^1}$ and $\|D^2 b_{t,\alpha}\|_{L^1} \le A_2 r_\alpha^{-1}\|D b_{t,\alpha}\|_{L^1}$, but does **not** prove `PROBLEM.md` for general $W^{1,1}$ flows with smoothed $BV$ jump sheets)*.

## Subsequent proof review

In §22.1 Carbon gives the following equality for the intermediate scales.

$$\int_\varepsilon^{1/2} \frac{1}{\tau}\|\widetilde{w}_\tau\|_{L^1(\mathbb{T}^2)}\,\frac{d\tau}{\tau} = \frac{1}{\sqrt{2}}\int_{\varepsilon/\sqrt{2}}^{1/(2\sqrt{2})} \big\|\sigma\Delta_x(K_\sigma^{\mathrm{per}} * v)\big\|_{L^1(\mathbb{T}^2)}\,\frac{d\sigma}{\sigma} = \frac{1}{\sqrt{2}}\int_{\varepsilon/\sqrt{2}}^{1/(2\sqrt{2})} \big\|\Delta_x(K_\sigma^{\mathrm{per}} * v)\big\|_{L^1(\mathbb{T}^2)}\,d\sigma.$$

It describes the previous claim as follows.

> As originally written with $d\sigma$, that inequality is false.

Its §22.2 gives the following inference from the characterization of a distance bound by nested sets.

> Consequently (by Theorem 20.1 and Theorem 21.2(1)), Bressan’s **entire original conjecture** in `PROBLEM.md` holds unconditionally if and only if for each $\lambda_0 \in (0, 1]$ there exist $\eta_0(\lambda_0) > 0$ and $C_0(\lambda_0) < \infty$ such that every smooth flow $\Phi_t$ with $\det D\Phi_t \in [\lambda_0, \lambda_0^{-1}]$ and $\int_0^1 \|D_x v(t)\|_{L^1_{\mathrm{op}}(\mathbb{T}^2)}\,dt \le \eta_0(\lambda_0)$ admits nested subsets $F_1 \subset F_2 \subset \dots \subset \mathbb{T}^2$ with $\operatorname{Lip}(\Phi_1|_{F_k}) \le e^{2k}$ and $\sum_{k=1}^\infty |\mathbb{T}^2 \setminus F_k| \le C_0(\lambda_0)$.

The [orchestrator’s check](../orchestrator/progress.md#24-november-2026--carbon-independently-corrects-its-heat-estimate) explains which implications follow for the prescribed mixing problem.

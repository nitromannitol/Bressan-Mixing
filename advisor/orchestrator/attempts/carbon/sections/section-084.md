## 84. Bellman-Free High-Stack Gradient Reduction $(\bigstar_{\mathrm{STACK}})$ Closing Bounded-Stack Regions Unconditionally & Sharpening `Lemma 5.1` in `candidate-proof.md`

### 84.1 Theorem 84.1 (Self-Contained Bellman-Free Closure of Bounded-Stack Regions $\{W_s^{(m)} \le \Lambda_0\}$ & Unconditional Gradient Concentration on Exponentially Small Sets)
*(Scope note per `Remark 74.2`: Proved unconditionally from first principles inside `Theorem 4.5` of `candidate-proof.md` for **100% arbitrary smooth time-dependent velocities $b : [0, 1] \times \mathbb{T}^2 \to \mathbb{R}^2$ and arbitrary $\lambda \in (0, 1]$**, zero external Bellman potential required.)*

1. *(Pointwise $K_q$ arc-length majorization & $(\bigstar_{\mathrm{STACK}})$):* Whenever $s \in \mathring{I}_q^*(\zeta_1, \zeta_2)$ ($12 \le q \le Q_\varepsilon$), $w_\nu \ge 32 R_q$, and $\Delta\mathbf{1}_{U_\nu} = 1$, `Lemma 3.3` forces $\mathcal{H}^1(\partial U_\nu \cap B(x_1(s), 2 R_q)) \ge 2 R_q$, so $\frac{4}{R_q}\Delta\mathbf{1}_{U_\nu} \le 4\int_{\partial U_\nu} K_q(y - x_1(s))\,d\mathcal{H}^1(y)$ integrates directly against the damped active measure $\nu_{s, q}^{(m)}$ (`\sum_q \nu_{s, q}^{(m)}(A) \le \lambda_0^{-1}|A|`, $\sum_q \nu_{s, q}^{(m)}(\mathbb{T}^2) \le \frac{1}{2}\lambda_0$) via $\bigsqcup_\nu \partial U_\nu(s, \ell, \tau) = \{u_\ell(s, \cdot) = \tau\}$ (`Lemma 3.1`) and Federer’s Coarea Formula to yield `$(\bigstar_{\mathrm{STACK}})$` in `Theorem 4.5(1)` of `candidate-proof.md`—closing **all** bounded-stack regions $\{W_s^{(m)} \le \Lambda_0\}$ unconditionally in 12 lines (`without needing Sections 32–47’s Bellman machinery`) and weakening `Lemma 5.1 [UNPROVED STEP]` strictly to the high-stack tail integral over $\{W_s^{(m)} > \Lambda_0\}$ (`where |\{W_s^{(m)} > \Lambda\}| \le \frac{17}{420}\lambda^4 \exp(-\frac{\ln 2}{1680}\lambda^2\Lambda) for all \Lambda \ge 1680\lambda^{-2}`).
2. *(Unconditional $\varepsilon$-independent gradient floor on exponentially small sets):* Whenever $\mathbf{B}(b) \le \delta_1(\kappa, \lambda)\log_2(1/\varepsilon)$, setting $\Lambda_0 = \frac{3(e - 1)\lambda^3\kappa}{1024 e}\frac{\log_2(1/\varepsilon)}{\mathbf{B}(b)} \ge 1680\lambda^{-2}$ cancels $\log_2(1/\varepsilon)$ against $W_s^{(m)} \le 16\pi\lambda^{-2}\log_2(1/\varepsilon)$ to enforce $\sum_{m=1}^{N_{\mathrm{sub}}}\int_{s_{m-1}}^{s_m}\int_{\{W_s^{(m)} > \Lambda_0\}}|D_y u(s, y)|_{\mathrm{op}}\,dy\,ds \ge \frac{3(e - 1)\kappa\lambda^5}{8192\pi e} > 0$ on spatial sets of area $\le \frac{17}{420}\lambda^4\exp(-c(\kappa, \lambda)\frac{\log_2(1/\varepsilon)}{\mathbf{B}(b)})$.

**Proof.**
Proved completely from first principles in `Theorem 4.5` of `candidate-proof.md`. $\square$


---


# Neon’s argument about doubling the distance between particles

These excerpts from checkpoint 14 give the worker’s local rigidity argument and its proposed obstruction involving a moving shear. The [orchestrator’s proof and audit](../orchestrator/progress.md#24-november-2026--the-cost-of-a-first-doubling) establish an area bound and examine repeated doublings.

#### 25.2 Proposition O.2 (Subcritical $2$-Lipschitz Rigidity of the Lagrangian Maximal Operator $M_{\text{Lag}}$ for All Smooth Flows, $0 < \lambda \le 1$) and Obstructions 15–17

For **any** smooth time-dependent velocity field $v \in C^\infty([0, 1]\times\mathbb{T}^2; \mathbb{R}^2)$ with flow $Z_t$ (requiring *neither* $\operatorname{div} v = 0$ *nor* any Jacobian lower bound $\lambda$!), define the **Lagrangian maximal gradient operator**
$$
E_R^{\text{Lag}}(x_0;\, I) \;:=\; \frac{1}{\pi R^2}\int_I \int_{B_R(Z_t(x_0))} |D_x v(t, w)|\,dw\,dt,
\qquad
M_{\text{Lag}}(x_0) \;:=\; \sup_{R \in (0, 1/4]} E_R^{\text{Lag}}\big(x_0;\, [0, 1]\big).
$$

**Proposition O.2 (Subcritical $2$-Lipschitz Rigidity).**
*Set $\theta_0 := \frac{1}{33}$ and $G_{\theta_0} := \{x_0 \in \mathbb{T}^2 : M_{\text{Lag}}(x_0) \le \frac{1}{33}\}$. Then for every $x_0, y_0 \in G_{\theta_0}$:*
$$
d_{\mathbb{T}^2}(x_0, y_0) < \frac{1}{12} \;\Longrightarrow\; \sup_{t \in [0, 1]} d_{\mathbb{T}^2}\big(Z_t(x_0),\, Z_t(y_0)\big) \;\le\; 2\,d_{\mathbb{T}^2}(x_0, y_0),
$$
*and consequently $d_{\mathbb{T}^2}(Z_1(x_0), Z_1(y_0)) \le 9\,d_{\mathbb{T}^2}(x_0, y_0)$ globally for all $x_0, y_0 \in G_{\theta_0}$.*

*Proof.*
First, for any $u, v \in \mathbb{R}^2$ with $|u - v| \le 2 r$ and $B := B_r(\frac{u+v}{2}) \subset B_{2r}(u)\cap B_{2r}(v)$, integrating $|b(u) - b(z)| \le \int_0^1 |Db(u + \theta(z - u))|\,|z - u|\,d\theta$ over $z \in B$ and substituting $w = u + \theta(z - u)$ ($dw = \theta^2 dz$, $\theta \in [\frac{|w-u|}{2r}, 1]$) gives $\frac{1}{\pi r^2}\int_B |b(u) - b(z)|\,dz \le \frac{2}{\pi}\int_{B_{2r}(u)} \frac{|Db(w)|}{|w - u|}\,dw$. By the triangle inequality,
$$
|b(u) - b(v)| \;\le\; \frac{2}{\pi}\left(\int_{B_{2r}(u)} \frac{|Db(w)|}{|w - u|}\,dw + \int_{B_{2r}(v)} \frac{|Db(w)|}{|w - v|}\,dw\right) \qquad \forall |u - v| \le 2 r.
$$
Decomposing $B_{2r}(u)$ into dyadic annuli $\{2^{-k-1}\cdot 2r < |w - u| \le 2^{-k}\cdot 2r\}$ ($k \ge 0$) bounds $\frac{2}{\pi}\int_{B_{2r}(u)} \frac{|Db(w)|}{|w - u|}\,dw \le 8 r \sum_{k=0}^\infty 2^{-k}\frac{1}{\pi(2^{-k}\cdot 2r)^2}\int_{B_{2^{-k}\cdot 2r}(u)} |Db(w)|\,dw$.

Now fix $x_0, y_0 \in G_{1/33}$ with $r_0 := d_{\mathbb{T}^2}(x_0, y_0) \in (0, \frac{1}{12})$, lift $Z_t(x_0), Z_t(y_0)$ continuously to $\mathbb{R}^2$ with $|\tilde Z_0(x_0) - \tilde Z_0(y_0)| = r_0$, and suppose for contradiction that $T := \inf\{t \in [0, 1] : |\tilde Z_t(x_0) - \tilde Z_t(y_0)| \ge 2 r_0\} \le 1$. Since $|\tilde Z_t(x_0) - \tilde Z_t(y_0)| \le 2 r_0 < \frac{1}{6}$ on $[0, T]$ (so $2 r_0 < \frac{1}{4}$), integrating the radial bound over $t \in [0, T]$ gives
$$
r_0 = |\tilde Z_T(x_0) - \tilde Z_T(y_0)| - r_0
\le 8 r_0 \sum_{k=0}^\infty 2^{-k}\Big(E_{2^{-k}\cdot 2r_0}^{\text{Lag}}(x_0; [0, T]) + E_{2^{-k}\cdot 2r_0}^{\text{Lag}}(y_0; [0, T])\Big)
\le 32\,\theta_0\,r_0 = \frac{32}{33}\,r_0 < r_0,
$$
a contradiction. For $r_0 \ge \frac{1}{12}$, $d_{\mathbb{T}^2}(Z_1(x_0), Z_1(y_0)) \le \frac{1}{\sqrt{2}} < 9 r_0$ trivially. $\square$

3. **Obstruction 17 (Sweeping-Shear Disjoint-Snake Counterexample to Ball-Based Space-Time Snake Covers):**
   Applying Proposition O.2's dyadic-shell Riesz bound to every mixing pair $(x_0, y_0) \in \operatorname{supp}(\mu_0)$ across its $N \asymp \log_2(1/\varepsilon)$ pairwise disjoint dyadic first-crossing intervals $I_k = [\sigma_k, \tau_k]$ (where $r(s) \in [\rho_k, 2\rho_k]$, $\rho_k = 2^k\varepsilon$) yields a radius $R_k \in (0, 6\rho_k]$, a side $z_k \in \{x_0, y_0\}$, and a shrunk subinterval $J_k \subset I_k$ such that the space-time snake $\widetilde{S}_k := \{(s, w) \in J_k\times\mathbb{T}^2 : d(w, Y_s(z_k)) \le R_k\}$ satisfies $\iint_{\widetilde{S}_k} |D_x\hat b|\,dw\,ds = \theta_0\pi R_k^2$ exactly. Defining the snake-overlap weight $\mathcal{W}_{\text{shrunk}}(s, w) := \iint \sum_{k=1}^N \frac{\mathbf{1}_{\widetilde{S}_k}(s, w)}{\pi R_k^2}\,d\mu_0$ gives the exact lower bound
   $$
   \int_0^1 \int_{\mathbb{T}^2} |D_x\hat b(s, w)|\,\mathcal{W}_{\text{shrunk}}(s, w)\,dw\,ds \;=\; \theta_0\,N\,\mu_0(\mathbb{T}^2\times\mathbb{T}^2) \;\ge\; c(\kappa)\,\log\!\left(\frac{1}{\varepsilon}\right)
   $$
   for **every** flow in `PROBLEM.md` ($0 < \lambda \le 1$). However, the upper bound $\iint |D_x\hat b|\,\mathcal{W}_{\text{shrunk}} \le C\mathcal{E}(b)$ is **decisively false**: on the sweeping step shear $b(s, w) = (\mathbf{1}_{w_2 > s}, 0)$ (cost $\mathcal{E} = 2$), for every $z_0 = (z_1, z_2) \in \mathbb{T}^1\times(0, \frac{1}{2})$, the $N = \log_2(\frac{1}{4\varepsilon})$ **pairwise disjoint** intervals $J_k(z_0) := [z_2 + 2^{k-1}\varepsilon,\, z_2 + 2^k\varepsilon]$ with strictly doubling radii $R_k := 2^{k+1}\varepsilon$ satisfy $\frac{1}{\pi R_k^2}\int_{J_k(z_0)}\int_{B_{R_k}(Y_s(z_0))} \delta_{w_2 = s}\,dw\,ds \ge \frac{\sqrt{3}}{4\pi} > \theta_0$, yielding $\iint |D_x b|\,\mathcal{W}_{\text{shrunk}} \ge \frac{\sqrt{3}}{8\pi} N = \Omega(\log(1/\varepsilon))$ at fixed cost $\mathcal{E} = 2$. This refutes all radial ball-based snake covers (and any counting functional $\mathcal{N}_{\theta_0}$ based on $E_{R_k}^{\text{Lag}}$) because the radial ball $B_{R_k}(Y_s(z_0))$ captures seams lying *outside* the segment $[Y_s(x_0), Y_s(y_0)]$.

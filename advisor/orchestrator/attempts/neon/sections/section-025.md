### 25. Full-Conjecture Assault: Divergence-Free Whitney $C^{1,1}$ Truncation, Subcritical $M_{\text{Lag}}$ Rigidity, Exact Geodesic-Ribbon Identity, Adversarial Counterexample Stress-Tests, and Decisive Calculations (Propositions O.1–O.2 & Obstructions 15–18)

In this research interval we attacked the **entire** original conjecture under `PROBLEM.md` directly — attempting both complete proofs (via five independent full-generality mechanisms: divergence-free Whitney $C^{1,1}$ truncation, Lagrangian maximal $M_{\text{Lag}}$ renormalization & disjoint space-time snakes, running-maximum / dyadic crossing intervals, exact Fourier Schur-test & advection-diffusion estimates, and the exact geodesic-ribbon / Cauchy–Pompeiu identities) and genuine counterexample constructions (via adversarial optimization of wide-strip alternating shears, compressible travelling shock-sheet cascades, and discrete strip-shift perimeter growth). Every full-generality attempt either yielded a new unconditional theorem or terminated in an explicit, sharp, decisive calculation recorded in full detail below.

---

#### 25.1 Proposition O.1 (Constructive Divergence-Free Whitney $C^{1,1}$ Streamfunction Truncation & Exact $\Lambda = \varepsilon^{-2}$ Barrier)

Let $b \in C^\infty([0, 1]\times\mathbb{T}^2; \mathbb{R}^2)$ be **any** smooth divergence-free velocity field ($\lambda = 1$) with cost $\mathcal{E} := \mathcal{E}(b) > 0$. Reparametrize time and subtract spatial mean via Lemma 1.1 so that $\int_{\mathbb{T}^2} b(t, x)\,dx = 0$ and $\|D_x b(t)\|_{L^1(\mathbb{T}^2)} \equiv \mathcal{E}$ for all $t \in [0, 1]$, and let $\psi(t, \cdot) \in C^\infty(\mathbb{T}^2)$ be its unique zero-mean streamfunction ($b = \nabla^\perp\psi$, $\|D^2\psi(t)\|_{L^1} = \mathcal{E}$).

1. *(Exact periodic divergence-free $\Lambda$-Lipschitz truncation):* There exist universal constants $C_0, C_1, C_2 < \infty$ such that for every $\Lambda \ge 100 C_0 \mathcal{E}$ and every $\sigma > 0$, there exists a smooth divergence-free vector field $b_\Lambda(t, \cdot) = \nabla^\perp \psi_\Lambda(t, \cdot) \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$ obeying for all $t \in [0, 1]$:
   $$
   \|D_x b_\Lambda(t)\|_{L^\infty(\mathbb{T}^2)} \le C_0 \Lambda, \qquad
   \|D_x b_\Lambda(t)\|_{L^1(\mathbb{T}^2)} \le C_0 \mathcal{E}, \qquad
   \|b(t) - b_\Lambda(t)\|_{L^1(\mathbb{T}^2)} \le \frac{C_2\,\mathcal{E}^{3/2}}{\Lambda^{1/2}} + \sigma\mathcal{E}.
   $$
2. *(Exact Lagrangian Gronwall comparison & constructive small-cost polynomial modulus):* Let $X_t^\Lambda$ be the area-preserving flow of $b_\Lambda$. For every $x_0 \in \mathbb{T}^2$,
   $$
   d_{\mathbb{T}^2}\big(X_1(x_0),\, X_1^\Lambda(x_0)\big) \;\le\; e^{\Phi_\Lambda(x_0)}\,F_\Lambda(x_0),
   $$
   where $\Phi_\Lambda(x_0) := C\int_0^1 \big(M(|D_x b_\Lambda(t)|)(X_t(x_0)) + M(|D_x b_\Lambda(t)|)(X_t^\Lambda(x_0))\big)\,dt$ and $F_\Lambda(x_0) := \int_0^1 |b(t, X_t(x_0)) - b_\Lambda(t, X_t(x_0))|\,dt$ obey
   $$
   \int_{\mathbb{T}^2} \Phi_\Lambda(x_0)\,dx_0 \;\le\; 2 C_1\,\mathcal{E}\,\log\!\left(2 + \frac{\Lambda}{\mathcal{E}}\right), \qquad
   \int_{\mathbb{T}^2} F_\Lambda(x_0)\,dx_0 \;\le\; \frac{C_2\,\mathcal{E}^{3/2}}{\Lambda^{1/2}} + \sigma\mathcal{E}.
   $$
   In particular, for every $\eta \in (0, 1)$, whenever $\mathcal{E} \le \frac{\eta}{16 C_1}$, letting $\sigma \downarrow 0$ and setting $\Lambda := r^{-4/3}$ produces a completely constructive (non-compactness!) $L^1$-modulus of continuity:
   $$
   \frac{1}{|B_r|}\int_{\mathbb{T}^2}\int_{B_r(x)} d_{\mathbb{T}^2}\big(X_1(x),\, X_1(y)\big)\,dy\,dx \;\le\; 2\eta \;+\; C(\eta)\,r^{1/3} \qquad \forall r \in (0, 1/4),
   $$
   (and analogously gives an explicit polynomial rate $\Lambda_0^{-1/3}$ inside Theorem G's small-cost continuity bound on $\mathbb{T}_{20}^2$).
3. *(Decisive calculation — why Whitney $C^{1,1}$ truncation caps at a constant lower bound on $\mathcal{E}$):* Combining $d(X_1(x), X_1(y)) \le d(X_1(x), X_1^\Lambda(x)) + d(X_1^\Lambda(x), X_1^\Lambda(y)) + d(X_1^\Lambda(y), X_1(y))$ with $\log(1 + e^\Phi F/\varepsilon) \le \Phi + \log(1 + F/\varepsilon)$ and Jensen's inequality gives, for every $\Lambda \ge 100 C_0 \mathcal{E}$ and every $(\varepsilon, \kappa)$-mixing divergence-free flow $X_t$:
   $$
   c(\kappa)\,\log\!\left(\frac{1}{\varepsilon}\right)
   \;\le\; \log 3 \;+\; 4 C_1\,\mathcal{E}\,\log\!\left(2 + \frac{\Lambda}{\mathcal{E}}\right) \;+\; 2\log\!\left(1 + \frac{C_2\,\mathcal{E}^{3/2}}{\varepsilon\,\Lambda^{1/2}}\right).
   $$
   On a sweeping step shear $b(t, x) = (\mathbf{1}_{x_2 > t}, 0)$ (cost $2$), $F_\Lambda(x_0) \equiv \frac{2}{\Lambda}$ is uniformly spread across all of $\mathbb{T}^2$, so Jensen's bound $\int \log(1 + F_\Lambda/\varepsilon) \asymp \log(1 + \frac{1}{\varepsilon\Lambda})$ is sharp and forces $\Lambda \gtrsim \varepsilon^{-1}$ (or $\varepsilon^{-2}$ via the sharp $W^{1,1}\hookrightarrow L^2$ error $\Lambda^{-1/2}$ achieved on Rescaled Box-Mixers). Minimizing $f(t) = 4 C_1\mathcal{E}\,t + 2(\log(1/\varepsilon) - \frac{1}{2} t)_+$ over $t = \log\Lambda$ yields $8 C_1\mathcal{E}\log(1/\varepsilon)$ when $4 C_1\mathcal{E} < 1$ (proving constructively $\mathcal{E} \ge \frac{c(\kappa)}{8 C_1}$) and the trivial bound $2\log(1/\varepsilon)$ once $4 C_1\mathcal{E} \ge 1$. Thus the $L\log L$ factor $\mathcal{E}\log\Lambda$ from $\|M(|D_x b_\Lambda|)\|_{L^1}$ cancels the mixing logarithm $\log(1/\varepsilon)$ identically.

*Proof of (1)–(2).*
At each fixed $t$, define the closed $\mathbb{Z}^2$-periodic set $F_\Lambda := \{x \in \mathbb{R}^2 : M(|D^2\psi|)(x) \le \Lambda\}$. By weak-$L^1$ of the Hardy–Littlewood maximal operator, $|U_\Lambda \cap [0, 1)^2| \le \frac{C_{HL}\mathcal{E}}{\Lambda} < \frac{1}{100}$ where $U_\Lambda := \mathbb{R}^2 \setminus F_\Lambda$. On $F_\Lambda$, standard radial averaging on $B_r(x)$ ($r = |x - y|$) gives both $|\nabla\psi(x) - \nabla\psi(y)| \le C\Lambda|x - y|$ and $|\psi(y) - \psi(x) - \nabla\psi(x)\cdot(y - x)| \le C\Lambda|x - y|^2$. Decomposing $U_\Lambda$ into a $\mathbb{Z}^2$-periodic Whitney cube covering $\{Q_k\}$ (all cubes of side $\le \frac{1}{8}$) with $\mathbb{Z}^2$-equivariant partition of unity $\{\eta_k\}$ and nearest boundary points $p_k \in F_\Lambda$, the Whitney $C^{1,1}$ extension $\tilde\psi_\Lambda(z) := \sum_k \eta_k(z)(\psi(p_k) + \nabla\psi(p_k)\cdot(z - p_k))$ on $U_\Lambda$ (and $\psi$ on $F_\Lambda$) is $\mathbb{Z}^2$-periodic, obeys $|D^2\tilde\psi_\Lambda| \le C\Lambda$ a.e., agrees with $(\psi, \nabla\psi)$ on $F_\Lambda$, and satisfies
$$
\|D^2\tilde\psi_\Lambda\|_{L^1(\mathbb{T}^2)}
= \int_{F_\Lambda\cap\mathbb{T}^2} |D^2\psi| + \int_{U_\Lambda\cap\mathbb{T}^2} |D^2\tilde\psi_\Lambda|
\le \mathcal{E} + C\Lambda|U_\Lambda\cap\mathbb{T}^2| \le C_0\mathcal{E}.
$$
Since $e := \nabla^\perp(\psi - \tilde\psi_\Lambda)$ vanishes on $F_\Lambda$ (measure $\ge \frac{99}{100}$), 2D Sobolev–Poincaré and Cauchy–Schwarz on $U_\Lambda\cap\mathbb{T}^2$ give $\|e\|_{L^1(\mathbb{T}^2)} \le |U_\Lambda\cap\mathbb{T}^2|^{1/2} C_S\|De\|_{L^1(\mathbb{T}^2)} \le C_2\mathcal{E}^{3/2}\Lambda^{-1/2}$. Convolving $\tilde\psi_\Lambda$ with a spatial mollifier $\rho_\sigma$ ($\sigma > 0$) yields smooth periodic $b_\Lambda = \nabla^\perp(\tilde\psi_\Lambda * \rho_\sigma)$ proving (1).

For (2), lifting $X_t(x_0), X_t^\Lambda(x_0)$ continuously to $\mathbb{R}^2$ from the same initial point $x_0$, the periodic Hajłasz–Sobolev inequality $|\tilde b_\Lambda(t, u) - \tilde b_\Lambda(t, v)| \le C|u - v|(M_{\mathbb{R}^2}(|D\tilde b_\Lambda(t)|)(u) + M_{\mathbb{R}^2}(|D\tilde b_\Lambda(t)|)(v))$ (where $M_{\mathbb{R}^2}(|D\tilde b_\Lambda|) \le M_{\le 1/2}(|D_x b_\Lambda|) + C\mathcal{E}$) yields $\frac{d}{dt}|\tilde X_t(x_0) - \tilde X_t^\Lambda(x_0)| \le a(t, x_0)|\tilde X_t(x_0) - \tilde X_t^\Lambda(x_0)| + |b(t, X_t(x_0)) - b_\Lambda(t, X_t(x_0))|$. Integrating by Gronwall gives $d_{\mathbb{T}^2}(X_1(x_0), X_1^\Lambda(x_0)) \le e^{\Phi_\Lambda(x_0)} F_\Lambda(x_0)$. Since both $X_t$ and $X_t^\Lambda$ are area-preserving, Stein's $L\log L \to L^1$ theorem applied to $|D_x b_\Lambda(t)|$ (which has $L^1$ norm $\le C_0\mathcal{E}$ and $L^\infty$ norm $\le C_0\Lambda$) bounds $\int \Phi_\Lambda \le 2C_1\mathcal{E}\log(2 + \Lambda/\mathcal{E})$, and Fubini bounds $\int F_\Lambda \le C_2\mathcal{E}^{3/2}\Lambda^{-1/2} + \sigma\mathcal{E}$. Applying Markov at level $\eta/2$ to both $\Phi_\Lambda$ and $F_\Lambda$ when $\mathcal{E} \le \frac{\eta}{16 C_1}$ gives $d(X_1(x), X_1(y)) \le C(\eta)(\Lambda^{1/2} d(x, y) + \Lambda^{-1/4})$ on a set $G_\eta$ with $|G_\eta^c| \le \eta$; setting $\Lambda = r^{-4/3}$ proves the constructive $r^{1/3}$ modulus. $\square$

---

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

**Three Decisive Obstructions Closing the $M_{\text{Lag}}$ / Space-Time Snake Renormalization Route:**

1. **Obstruction 15 (Sharp Supercritical Phase Transition of $M_{\text{Lag}}$ — Exact 4-Adic Annular Zoom-Out Flow):**
   One might hope to upgrade Proposition O.2 to $d(Z_1(x_0), Z_1(y_0)) \le e^{C\theta} d(x_0, y_0)$ whenever $M_{\text{Lag}}(x_0), M_{\text{Lag}}(y_0) \le \theta$ for large $\theta > \theta_0$ (which, together with weak-$L^1$ for $M_{\text{Lag}}$, would prove $(\text{WLL})$ and settle `PROBLEM.md` completely!). **This fails sharply above threshold:** fix a smooth radial cutoff $\chi_{\text{ann}} \in C_c^\infty((0.25, 6.0); [0, 1])$ with $\chi_{\text{ann}} \equiv 1$ on $[0.5, 4.5]$, and define the unit-scale divergence-free annular pusher $\psi(x, y) := 3 x\,\chi_{\text{ann}}(|(x, y)|)$ (so $v = \nabla^\perp\psi \equiv (0, 3)$ with $Dv \equiv 0$ identically on $\{0.5 \le r \le 4.5\}$, and $v \equiv 0$ identically on $\{r \le 0.25\} \cup \{r \ge 6.0\}$, with cost $C_{\text{ann}} := \|D^2\psi\|_{L^1(\mathbb{R}^2)} < \infty$). For any $K \ge 1$, set $R_k := 4^{k - K - 2}$ ($k = 1, \dots, K$, so $6 R_K = \frac{3}{8} < \frac{1}{2}$), and run the rescaled flow $v_k(t, z) := K R_k\,v(z/R_k)$ sequentially on $t \in [\frac{k-1}{K}, \frac{k}{K}]$. Then:
   - Total cost $\mathcal{E}(v) = \sum_{k=1}^K C_{\text{ann}} R_k^2 \le \frac{16}{15} C_{\text{ann}} 4^{-4} = O(1)$ independent of $K$;
   - $x_0 := (0, 0)$ stays fixed ($Z_t(0) \equiv 0$), while $y_0 := (0, R_1)$ is pushed radially straight up from $(0, R_k)$ to $(0, 4 R_k) = (0, R_{k+1})$ during step $k$, achieving **unbounded stretching** $\frac{d(Z_1(y_0), Z_1(0))}{d(y_0, 0)} = 4^K \to +\infty$;
   - Yet for every $R > 0$: $B_R(0)$ intersects $\operatorname{supp}(Dv_k)$ only if $R > 0.25 R_k$, and during step $k$, $y(t) \in [R_k, 4 R_k]$ has $\operatorname{dist}(y(t), \operatorname{supp}(Dv_k)) \ge 0.5 R_k$, so $B_R(y(t))$ intersects $\operatorname{supp}(Dv_k)$ only if $R > 0.5 R_k$. Hence **both** $M_{\text{Lag}}(0) \le \frac{18 C_{\text{ann}}}{\pi}$ **and** $M_{\text{Lag}}(y_0) \le \frac{5 C_{\text{ann}}}{\pi}$ remain **uniformly $O(1)$ independent of $K$** (numerically verified in `verify_checkpoint14.py` for $K = 10$ and $K = 30$: $\mathcal{E} = 3.727$, $M_{\text{Lag}}(0) \le 4859$, $M_{\text{Lag}}(y_0) \le 1211$ identically while stretching grows from $4^{10}$ to $4^{30}$!).

2. **Obstruction 16 (Correlated Weak-$L^1$ Blow-Up $H_K/\theta$ for Arbitrary Flow-Advected Maximal Functions):**
   Even for $M_{\text{Lag}}[f](x_0) = \sup_{R > 0} \frac{1}{\pi R^2}\int_0^1 \int_{B_R(Z_t(x_0))} f(t, w)\,dw\,dt$ with a general nonnegative space-time density $f$ ($\iint f = 1$) and general area-preserving maps $Z_t$, weak-$L^1$ fails sharply by $\log K$: take $f(t, w) = \frac{1}{K}\sum_{k=1}^K \delta_{t = t_k}\delta_{w = 0}$ and set $U_k(x_0) := \pi d(Z_{t_k}(x_0), 0)^2 \sim \mathrm{Unif}(0, 1)$. While i.i.d. mixing maps obey $\mathbb{P}(\max_m \frac{m/K}{U_{(m)}} > \theta) = \frac{1}{\theta}$ exactly by Daniels's theorem, partitioning $\mathbb{T}^2$ into pairwise disjoint sets $C_1, \dots, C_K$ of measures $|C_m| = \frac{1}{m\theta}$ (for $\theta > H_K$) where on $C_m$ exactly $m$ uniformly chosen indices $k$ place $U_k \in (\frac{m-1}{K\theta}, \frac{m}{K\theta}]$ preserves exact $\mathrm{Unif}(0, 1)$ marginals for every $U_k$ (since $\frac{m}{K}\cdot\frac{1}{m\theta} = \frac{1}{K\theta}$) while achieving $|\{M_{\text{Lag}}[f] > \theta\}| = \frac{H_K}{\theta} \sim \frac{\log K}{\theta} \to +\infty$ (verified in `verify_checkpoint14.py`). Thus any weak-$L^1$ bound on $M_{\text{Lag}}[|D_x v|]$ would have to exploit that $Z_t$ is generated by $v$ itself, and by Obstruction 15 still cannot alone yield exponential Lusin–Lipschitz $(\text{WLL})$.

3. **Obstruction 17 (Sweeping-Shear Disjoint-Snake Counterexample to Ball-Based Space-Time Snake Covers):**
   Applying Proposition O.2's dyadic-shell Riesz bound to every mixing pair $(x_0, y_0) \in \operatorname{supp}(\mu_0)$ across its $N \asymp \log_2(1/\varepsilon)$ pairwise disjoint dyadic first-crossing intervals $I_k = [\sigma_k, \tau_k]$ (where $r(s) \in [\rho_k, 2\rho_k]$, $\rho_k = 2^k\varepsilon$) yields a radius $R_k \in (0, 6\rho_k]$, a side $z_k \in \{x_0, y_0\}$, and a shrunk subinterval $J_k \subset I_k$ such that the space-time snake $\widetilde{S}_k := \{(s, w) \in J_k\times\mathbb{T}^2 : d(w, Y_s(z_k)) \le R_k\}$ satisfies $\iint_{\widetilde{S}_k} |D_x\hat b|\,dw\,ds = \theta_0\pi R_k^2$ exactly. Defining the snake-overlap weight $\mathcal{W}_{\text{shrunk}}(s, w) := \iint \sum_{k=1}^N \frac{\mathbf{1}_{\widetilde{S}_k}(s, w)}{\pi R_k^2}\,d\mu_0$ gives the exact lower bound
   $$
   \int_0^1 \int_{\mathbb{T}^2} |D_x\hat b(s, w)|\,\mathcal{W}_{\text{shrunk}}(s, w)\,dw\,ds \;=\; \theta_0\,N\,\mu_0(\mathbb{T}^2\times\mathbb{T}^2) \;\ge\; c(\kappa)\,\log\!\left(\frac{1}{\varepsilon}\right)
   $$
   for **every** flow in `PROBLEM.md` ($0 < \lambda \le 1$). However, the upper bound $\iint |D_x\hat b|\,\mathcal{W}_{\text{shrunk}} \le C\mathcal{E}(b)$ is **decisively false**: on the sweeping step shear $b(s, w) = (\mathbf{1}_{w_2 > s}, 0)$ (cost $\mathcal{E} = 2$), for every $z_0 = (z_1, z_2) \in \mathbb{T}^1\times(0, \frac{1}{2})$, the $N = \log_2(\frac{1}{4\varepsilon})$ **pairwise disjoint** intervals $J_k(z_0) := [z_2 + 2^{k-1}\varepsilon,\, z_2 + 2^k\varepsilon]$ with strictly doubling radii $R_k := 2^{k+1}\varepsilon$ satisfy $\frac{1}{\pi R_k^2}\int_{J_k(z_0)}\int_{B_{R_k}(Y_s(z_0))} \delta_{w_2 = s}\,dw\,ds \ge \frac{\sqrt{3}}{4\pi} > \theta_0$, yielding $\iint |D_x b|\,\mathcal{W}_{\text{shrunk}} \ge \frac{\sqrt{3}}{8\pi} N = \Omega(\log(1/\varepsilon))$ at fixed cost $\mathcal{E} = 2$. This refutes all radial ball-based snake covers (and any counting functional $\mathcal{N}_{\theta_0}$ based on $E_{R_k}^{\text{Lag}}$) because the radial ball $B_{R_k}(Y_s(z_0))$ captures seams lying *outside* the segment $[Y_s(x_0), Y_s(y_0)]$.

---

#### 25.3 Exact Geodesic-Ribbon Tensor Identity, Fourier Schur-Test Decomposition, Advection-Diffusion Impossibility, Discrete Strip-Shift Perimeter Counterexample, and Adversarial Stress-Tests (Obstruction 18)

1. **Exact Geodesic-Ribbon Tensor & Complex Cauchy–Pompeiu Identities (ALL $0 < \lambda \le 1$):**
   Stopping each pair trajectory $(X_t(x), X_t(y))$ at $\tau_{x,y} := \inf\{t : r(t) \ge \frac{1}{4}\}$ so the shortest geodesic segment $\sigma_{x,y}(t, s) := (1-s)X_t(x) + s X_t(y)$ is unique, FTC along $\sigma_{x,y}(t, \cdot)$ gives the zero-approximation space-time identity
   $$
   \iint \log\!\left(\frac{r(\tau_{x,y}\wedge 1)}{r(0)}\right) d\mu_0(x, y)
   \;=\; \int_0^1 \int_{\mathbb{T}^2} \big\langle D_x b(t, w),\; \mathbf{M}(t, w) \big\rangle\,dw\,dt,
   $$
   where $\mathbf{M}(t, w) := \iint \mathbf{1}_{t < \tau_{x,y}}\big(\int_0^1 \delta_{\sigma_{x,y}(t,s)}(w)\,ds\big)\,e_{x,y}(t)\otimes e_{x,y}(t)\,d\mu_0(x, y)$ (and its complex Cauchy–Pompeiu counterpart pairs $\partial_{\bar\zeta} b(t, \zeta)$ against $\mathbf{K}(t, \zeta) = \iint \frac{d\mu_t(z,w)}{(\zeta - z)(\zeta - w)}$). Unlike the radial ball kernel of Obstruction 17, the geodesic ribbon $\sigma_{x,y}(t, \cdot)$ completely avoids the sweeping-shear false trigger (a sweeping seam crosses $\sigma_{x,y}$ only once, for duration $r_0$); however, at a single instant $t$, $\mathbf{M}(t, (w_1, 0))$ still reaches $\frac{1}{2}\log(1/\varepsilon)$ on Obstruction 7's $45^\circ$ coupling (and $\operatorname{tr}\mathbf{M}(w) = \frac{1}{4|w|} - 1 \notin L^2$ on antipodal couplings).

2. **Exact Single-Step Fourier Schur-Test Bound for Log-Besov & Extremizer Cancellation:**
   For any horizontal step shear $S_k(x_1, x_2) = (x_1 + A_k\mathbf{1}_{x_2 \in (y_k, y_k + w_k)}, x_2)$ and $g(x_1, x_2) = \sum_{k_1} g_{k_1}(x_2) e^{2\pi i k_1 x_1}$, exact 1D Fourier factorization and Schur's test on the kernel $K_{\varepsilon, k_1}(r_1 + r_2) \asymp (r_1 + r_2)^{-1} e^{-c|k_1|(r_1 + r_2)}$ with weight $(r_1/r_2)^{1/2}$ yield
   $$
   \big|\mathcal{F}_\varepsilon(g\circ S_k^{-1}) - \mathcal{F}_\varepsilon(g)\big|
   \;\le\; C\sum_{k_1 \neq 0} \min\!\big(1,\, |k_1| A_k\big) \int_{\mathbb{T}^1} |g_{k_1}(y)|^2\,e^{-c|k_1|\,|y - y_k|}\,dy.
   $$
   This identifies the exact frequency-band extremizer $g^*$ (dyadic bands $|y - y_k| \sim 2^{-m}$ carrying frequency $k_1 = 2^m$ with $90^\circ$ phase shift across $y_k$, $L^2$ energy $E_m = 2^{-m}$) and explicitly exhibits the finite-time phase cancellation $\int_0^T \cos(2\pi k_1 t)\,dt = O(1/k_1)$ for $|k_1| \gg 1/T$.

3. **Obstruction 18 (Convex Advection-Diffusion Gradient Impossibility & Discrete Strip-Shift Perimeter Super-Linearity):**
   - *(Advection-diffusion convex-gradient impossibility):* For $\partial_t\theta_\nu + b\cdot\nabla\theta_\nu = \nu\Delta\theta_\nu$ ($\operatorname{div} b = 0$), testing $\partial_t g + (b\cdot\nabla) g + (Db)^T g = \nu\Delta g$ ($g = \nabla\theta_\nu$) against $\nabla\psi(g)$ for a radially symmetric function $\psi(g) = f(|g|)$ yields diffusion term $-\nu\int\sum_k (\partial_k g)^T D^2\psi(g)(\partial_k g)\,dx$ and stretching term $-\int f'(|g|)|g|^{-1} g^T (Db)^T g\,dx$. Non-positivity of the diffusion term requires convexity of $\psi$ (so $f'$ is non-decreasing), which forces $|g| f'(|g|) \ge f'(1)|g| \to \infty$ (ruling out $O(|D_x b|)$ control of the stretching term), whereas $f(s) = \log(\delta^2 + s^2)$ gives exact stretching bound $2\|D_x b\|_{L^1}$ but is strictly radially concave ($g^T D^2\psi(g) g < 0$ for $|g| > \delta$).
   - *(Discrete Strip-Shift Perimeter Counterexample):* Even inside the pure discrete $n\times n$ Torus Strip-Shift Game (where sub-grid Obstruction 3(1) tendrils do not exist!), raw perimeter growth $\mathrm{Per}(E_K) \le 2 n e^{C K / n}$ fails: choosing $s = 2^q$ maximal with $2 s q \le n$ and applying $q$ levels of alternating V/H strip shifts of block size $b = s/2^j$ inside $[0, 2s)\times[\frac{n}{2}-s, \frac{n}{2}+s)$ uses $K = 2 s q \le n$ moves (cost $\mathcal{E} \le 2$) yet creates excess perimeter $\mathrm{Per}(E_K) - 2n \ge 2\cdot 3^q = \Omega\big((n/\log_2 n)^{\log_2 3}\big) \gg n$ (verified in `verify_checkpoint14.py` up to $n = 1024$: $K = 768 \le 1024$ yields excess perimeter $2068 > 2n$, with $\text{excess}/3^q \approx 2.84$–$3.11$).

4. **Adversarial Numerical Stress-Tests of $(\star)$ and $(\clubsuit)$ (`inspect_alt_dual.py`, `stress_test_conjecture.py`):**
   - *Exact primal–dual $(\star)$ on continuous alternating shears ($\mathcal{E} = 1$, $n = 12, 16, 24$, $\varepsilon = \frac{1}{2n}$):* Single step shear `1_H_step` achieves `0.871 -> 0.919 -> 0.974`; every multi-step alternating shear (`2_stage_VH`, `trotter_K=4n`, `drifting_K=4n`, `rand_half_K=4n`, `rand_sign_K=4n`, `multiscale_dyadic`, `baker_like`) and simulated-annealing search over $K = 4n$ arbitrary-width/weight alternating shears stay strictly below `1_H_step`. On $n = 24$, as $K$ increases $1 \to 32$ ($A = \frac{1}{2K}$), the step-by-step telescoping sum $K\cdot(\star)(S_1)$ grows monotonically `1.020 -> 1.691` ($\sim\log K$), while the exact composition value decreases monotonically (`alt_fixed`: `1.020 -> 0.747`; `alt_rand`: `1.020 -> 0.372`).
   - *Exact adversarial FFT maximization of $(\clubsuit)$ ($\mathcal{E} = 2$, $K = n$ moves, $n = 16, 32, 64$):* Alternating Frank–Wolfe/sign maximization over $g \in [-1, 1]^{n\times n}$ + simulated annealing over $K = n$ wide half-torus shifts stays strictly below the proved `2_stage_VH` baseline (`1.553` at $n = 64$; SA best `0.855`, with `best/log(n)` dropping `0.241 -> 0.205` from $n = 32$ to $n = 64$).
   - *Compressible shock/compression flows ($\det DX_t \in [0.5, 2.0]$, $\mathcal{E} \le 1$, $n = 12, 16, 24$):* Supersonic travelling shock waves (`0.234 -> 0.249`), alternating shock+shears (`0.078 -> 0.087`), and alternating 2D compressions/expansions+shears (`0.586 -> 0.701`) all stay strictly below `1_H_step`.
   - *Multi-scale & rotating shears (`inspect_dual_structure.py`, $\mathcal{E} = 1$, $n = 12, 16, 24$):* Alternating scaled-down Baker's map (`0.314 -> 0.273 -> 0.319`) and continuously rotating step shears (`0.261 -> 0.285 -> 0.332`) remain 3× below `1_H_step`; the exact optimal dual potential $\phi(x, y)$ for `trotter_K=4n` peaks sharply at the four seam intersections (`1.01`) and decays smoothly to `0.05–0.15` inside the four quadrants.

---

#### 25.4 Exact Peano–Baker Bessel Inequality for Separable Alternating Shears and the 5-Shear Rotated-Seam Obstruction (Obstruction 19)

For any separable alternating-shear velocity field $b(t, x_1, x_2) = \big(f(t, x_2),\, h(t, x_1)\big)$ (automatically divergence-free, covering all arbitrary-$K$ alternating H/V shears with $\mathcal{E}(b) = \int_0^1 (\|f'(t)\|_{L^1} + \|h'(t)\|_{L^1})\,dt$), the coordinate separations $u(t) := x_1(t) - y_1(t)$ and $v(t) := x_2(t) - y_2(t)$ obey the exact off-diagonal coupled ODE
$$
|\dot u(t)| \;\le\; \tilde a(t)\,|v(t)|, \qquad |\dot v(t)| \;\le\; \tilde b(t)\,|u(t)|,
$$
where $\tilde a(t) := \frac{|f(t, x_2(t)) - f(t, y_2(t))|}{|x_2(t) - y_2(t)|}$ and $\tilde b(t) := \frac{|h(t, x_1(t)) - h(t, y_1(t))|}{|x_1(t) - y_1(t)|}$. Expanding the Peano–Baker series of the comparison system $\dot U = \tilde a V$, $\dot V = \tilde b U$ ($U(0) = V(0) = 1$) and dropping the interleaving constraints between the $\tilde a$-times and $\tilde b$-times (setting $\widetilde{A} := \int_0^1 \tilde a(t)\,dt$ and $\widetilde{B} := \int_0^1 \tilde b(t)\,dt$) bounds every $2m$-th iterate by $\frac{\widetilde{A}^m}{m!}\frac{\widetilde{B}^m}{m!}$, yielding via $\sum_{m\ge 0} \frac{z^{2m}}{(m!)^2} = I_0(2z) \le \cosh(2z) \le e^{2z}$ the exact arbitrary-$K$ pointwise inequality
$$
\log\!\left(\frac{|X_1(x_0) - X_1(y_0)|_1}{|x_0 - y_0|_1}\right)
\;\le\; 2\sqrt{\widetilde{A}\,\widetilde{B}} \;+\; \log\!\big(2 + \widetilde{A} + \widetilde{B}\big).
$$
Remarkably, this single inequality yields an $O(1)$ $L^1(d\nu)$ bound — with **zero** $\log K$ loss and **without** sign cancellation — simultaneously on single step shears ($\widetilde{B} = 0 \implies \log(2 + 1/u) \in L^1$), sweeping step shears ($\widetilde{A} = \widetilde{B} = 1$), `trotter_K` ($\sqrt{\widetilde{A}\widetilde{B}} \le (u v)^{-1/2} \in L^1([0,1]^2)$), `rand_half_K`, and fixed-seam oscillating shears (Obstruction 9)!

**Obstruction 19 (5-Shear Rotated-Seam Counterexample):**
Despite passing all of those tests, $\iint \sqrt{\widetilde{A}\widetilde{B}}\,d\nu \le C$ fails decisively on a **non-oscillating 5-shear flow of cost $4$**:
1. On $t \in [0, \frac{1}{4}]$: apply a horizontal step shear $f(x_2) = \mathbf{1}_{x_2 > 0}$ (cost $\frac{1}{2}$). Every pair $(x_1, -u) \leftrightarrow (x_1 + 2u, +u)$ ($u \in (\varepsilon, \frac{1}{4})$, area $2u$) keeps $x_2(t) - y_2(t) \equiv -2u$, accumulating $\widetilde{A} = \int_0^{1/4} \frac{dt}{2u} = \frac{1}{8u}$.
2. On $t \in [\frac{1}{4}, \frac{3}{4}]$: apply the exact $90^\circ$ rotation $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}\begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$ via 3 linear H/V shears (total cost $3$). This rotates the horizontal seam $x_2 = 0$ directly onto the vertical seam $x_1 = 0$, sending $x_2(\frac{1}{4}) - y_2(\frac{1}{4}) = -2u$ to $x_1(\frac{3}{4}) - y_1(\frac{3}{4}) = +2u$ straddling $x_1 = 0$ for all $x_1 \in [0, 1]$.
3. On $t \in [\frac{3}{4}, 1]$: apply a vertical step shear $h(x_1) = \mathbf{1}_{x_1 > 0}$ (cost $\frac{1}{2}$). The exact same pairs keep $x_1(t) - y_1(t) \equiv 2u$, accumulating $\widetilde{B} = \int_{3/4}^1 \frac{dt}{2u} = \frac{1}{8u}$.

Integrating over $u \in (\varepsilon, \frac{1}{4})$ gives $\iint \sqrt{\widetilde{A}\widetilde{B}}\,d\nu = \int_\varepsilon^{1/4} \frac{du}{8u} = \frac{1}{8}\log(\frac{1}{4\varepsilon}) \to +\infty$ at fixed cost $\mathcal{E} = 4$ (because dropping the Peano–Baker time-ordering treats the non-interleaved steps 1 and 3 as if they alternated infinitely many times along the aligned seam).

**Status of the Original Conjecture:** The full original conjecture under `PROBLEM.md` remains **OPEN**. Every numerical test and every analytical probe continues to confirm that $(\star) \Leftrightarrow (\star\star)$ and $(\clubsuit)$ hold uniformly at unit cost, while Obstructions 15–19 decisively eliminate Whitney $C^{1,1}$ truncation, $M_{\text{Lag}}$ weak-$L^1$/renormalization, ball-based space-time snakes, convex advection-diffusion gradient functionals, discrete strip-shift perimeter bounds, and unordered Peano–Baker Bessel estimates as standalone closure routes.


---

## Checkpoint 15 — 2026-11-24


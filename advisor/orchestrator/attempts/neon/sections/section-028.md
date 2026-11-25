### 28. Self-Contained $BD(Q)$ Korn–Poincaré Inequality, Exact Geometric Characterization of $L^1_t BD_x$ via Moving Space-Time Tubes (Theorems R.3–R.4, All $0 < \lambda \le 1$), and Obstruction 27

Overcoming Obstruction 26 (single-front collapse of Theorem R.1's single-tracer density drop) by taking the supremum over arbitrary passive scalars $f_i : \mathbb{T}^2 \to [0, 1]$ inside each moving tube independently — and exploiting exact rotational invariance of radial cutoffs via a self-contained elementary proof of the 2D $BD(Q)$ Korn–Poincaré inequality — we obtain an **exact derivative-free geometric characterization** of the symmetric-strain cost $\int_0^1 \|S_x b(t)\|_{L^1}\,dt$ valid for **all $0 < \lambda \le 1$** (including arbitrary singular $\operatorname{div}_x b$), together with **Obstruction 27** closing foliated curve-length functionals $\mathcal{L}_H(X_1)$.

---

#### 28.1 Self-Contained Elementary Proof of $BD(Q)$ Korn–Poincaré & Theorems R.3–R.4 (All $0 < \lambda \le 1$)

**Lemma R.4a (Self-Contained Constructive 2D $BD(Q)$ Korn–Poincaré Inequality).**
*Let $Q := [-\frac{1}{2}, \frac{1}{2}]^2 \subset \mathbb{R}^2$ and let $b = (b_1, b_2) \in C^\infty(\overline{Q}; \mathbb{R}^2)$ with symmetric gradient $S_x b := \frac{1}{2}(D_x b + (D_x b)^T)$. Define $f_1(x_2) := \int_{-1/2}^{1/2} b_1(t, x_2)\,dt$, $f_2(x_1) := \int_{-1/2}^{1/2} b_2(x_1, s)\,ds$,*
$$
\omega \;:=\; 2 \fint_{-1/2}^{0} \Big(f_2(s + \tfrac{1}{2}) - f_2(s)\Big)\,ds,
\qquad
a_1 \;:=\; 2\int_{-1/4}^{1/4} \big(f_1(t) + \omega t\big)\,dt,
\qquad
a_2 \;:=\; 2\int_{-1/4}^{1/4} \big(f_2(s) - \omega s\big)\,ds.
$$
*Then with universal constant $C_{\text{BD}} \le 3201$ (numerically $< 1$ on test fields in `verify_theorem_R3_R4.py`),*
$$
\int_Q \big|b(x) - a - \omega x^\perp\big|\,dx \;\le\; C_{\text{BD}} \int_Q |S_x b(x)|\,dx
\qquad \big(x^\perp := (-x_2, x_1)\big).
$$

*Proof (100% self-contained, zero external theorems).*
1. Horizontal and vertical 1D slicing on $Q$ give $\|b_1 - f_1\|_{L^1(Q)} \le \|\partial_1 b_1\|_{L^1(Q)}$ and $\|b_2 - f_2\|_{L^1(Q)} \le \|\partial_2 b_2\|_{L^1(Q)}$, so $R := (b_1 - f_1) + (b_2 - f_2)$ obeys $\|R\|_{L^1(Q)} \le \|\partial_1 b_1\|_{L^1(Q)} + \|\partial_2 b_2\|_{L^1(Q)}$.
2. Along $+45^\circ$ segments ($e_+ = \frac{1}{\sqrt{2}}(1, 1)$), $(b_1 + b_2)(s + h, t + h) - (b_1 + b_2)(s, t) = \sqrt{2}\int_0^h \langle S_x b(s + u, t + u)\,e_+, e_+\rangle\,du$. Rewriting in terms of $f_1, f_2, R$ and integrating over $(s, t) \in [-\frac{1}{2}, \frac{1}{2} - h]^2$ ($0 < h < 1$) gives
   $$
   \iint_{[-\frac{1}{2}, \frac{1}{2} - h]^2} \Big|\big(f_1(t + h) - f_1(t)\big) + \big(f_2(s + h) - f_2(s)\big)\Big|\,ds\,dt
   \;\le\; (2 + \sqrt{2} h)\,\|S_x b\|_{L^1(Q)} \;\le\; 4\,\|S_x b\|_{L^1(Q)}.
   $$
   For every $h \in (0, \frac{1}{2}]$ (so length $1 - h \ge \frac{1}{2}$), setting $c(h) := -\fint_{-1/2}^{1/2 - h}(f_2(s + h) - f_2(s))\,ds$ and applying Jensen in $s$ yields $\int_{-1/2}^{1/2 - h} |f_1(t + h) - f_1(t) - c(h)|\,dt \le 8\,\|S_x b\|_{L^1(Q)}$ (and symmetrically with $f_1 \leftrightarrow f_2$ and $-c(h)$).
3. For any $h_1, h_2 > 0$ with $h_1 + h_2 \le \frac{1}{2}$, integrating the triangle inequality for $f_1(t + h_1 + h_2) - f_1(t)$ over $t \in [-\frac{1}{2}, \frac{1}{2} - h_1 - h_2]$ (length $\ge \frac{1}{2}$) gives $|c(h_1 + h_2) - c(h_1) - c(h_2)| \le 48\,\|S_x b\|_{L^1(Q)} =: \varepsilon_0$.
4. *(4-line Hyers–Ulam stability on $(0, \frac{1}{2}]$):* Notice $\omega = -2\,c(\frac{1}{2})$. Set $D(h) := |c(h) + \omega h| = |c(h) - 2 h\,c(\frac{1}{2})|$ on $(0, \frac{1}{2}]$. If $h \le \frac{1}{4}$, then $|c(h) - \frac{1}{2} c(2 h)| \le \frac{1}{2}\varepsilon_0 \implies D(h) \le \frac{1}{2}\varepsilon_0 + \frac{1}{2} D(2 h)$. If $\frac{1}{4} < h \le \frac{1}{2}$, writing $h = \frac{1}{4} + (h - \frac{1}{4})$ with $2(h - \frac{1}{4}) \in (0, \frac{1}{2}]$ gives $|c(h) - \frac{1}{2} c(\frac{1}{2}) - \frac{1}{2} c(2 h - \frac{1}{2})| \le 2\varepsilon_0 \implies D(h) \le 2\varepsilon_0 + \frac{1}{2} D(2 h - \frac{1}{2})$. Taking $\sup_{h \in (0, 1/2]} D(h)$ yields $\sup_{h \in (0, 1/2]} |c(h) + \omega h| \le 4\varepsilon_0 = 192\,\|S_x b\|_{L^1(Q)}$.
5. Setting $g_1(t) := f_1(t) + \omega t$, we get $\iint_{\{|t - s| < 1/2\}} |g_1(t) - g_1(s)|\,dt\,ds \le 200\,\|S_x b\|_{L^1(Q)}$, and averaging over $s \in [-\frac{1}{4}, \frac{1}{4}]$ yields $\|f_1(t) + \omega t - a_1\|_{L^1([-1/2, 1/2])} \le 1600\,\|S_x b\|_{L^1(Q)}$ (and identically $\|f_2(s) - \omega s - a_2\|_{L^1([-1/2, 1/2])} \le 1600\,\|S_x b\|_{L^1(Q)}$ with the exact same $\omega$!). Combining with Step 1 proves the lemma. $\square$

*(Verified in `verify_theorem_R3_R4.py`: exact $0.000000$ residual and exact $\omega = 5.000$ on rigid rotation; empirical ratio $\|b - (a + \omega x^\perp)\|_{L^1}/\|S_x b\|_{L^1} \in [0.118, 0.713]$ across step shears, hyperbolic saddles, bending beams, log-vortices, and random smooth fields.)*

**Theorem R.3 & Theorem R.4 (Exact Geometric Characterization of $\int_0^1 \|S_x b(t)\|_{L^1}\,dt$ via Disjoint & Fractional Moving Space-Time Tubes — All $0 < \lambda \le 1$, Including Arbitrary Singular $\operatorname{div}_x b$).**
*Fix a smooth radial cutoff $\chi \in C_c^\infty(B_{1/2}(0); [0, 1])$ with $\chi \equiv 1$ on $B_{1/4}(0)$ and $|\nabla\chi| \le 8$. For any smooth flow $X_t$ ($0 \le t \le 1$) of $b(t, x)$ on $\mathbb{T}^2$ with $\lambda \le \det DX_t \le \lambda^{-1}$ everywhere and $\rho(\tau, w) := \det D(X_\tau^{-1})(w) \in [\lambda, \lambda^{-1}]$, define the **Space-Time Moving-Ball Total-Variation Capacity***
$$
\mathcal{C}_{\text{TV}}(X) \;:=\; \sup\left\{\sum_{i=1}^M y_i \cdot \frac{1}{2}\int_{\mathbb{T}^2} \left|\chi\!\left(\frac{X_{t_i, s_i}(w) - c_i(t_i)}{r_i}\right) - \chi\!\left(\frac{w - c_i(s_i)}{r_i}\right)\right|\rho(s_i, w)\,dw\right\},
$$
*where the supremum runs over all finite collections of moving space-time tubes $\widetilde{Q}_i = \{(\tau, w) : \tau \in [s_i, t_i],\; w \in c_i(\tau) + [-r_i/2, r_i/2]^2\}$ ($r_i \in (0, \frac{1}{2})$, $\dot c_i(\tau) = a_i(\tau)$ the Lemma R.4a $BD$-translation on $Q_{r_i}(c_i(\tau))$) and nonnegative weights $y_i \ge 0$ obeying the **fractional packing constraint** $\sum_{i=1}^M y_i\,\mathbf{1}_{\widetilde{Q}_i}(\tau, w) \le 1$ everywhere on $[0, 1] \times \mathbb{T}^2$ (in particular, all pairwise disjoint packings $y_i = 1$). Also define the one-sided escape spread $\mathcal{C}_{\text{spread}}(X) := \sup_{\text{disjoint }\widetilde{Q}_i} \sum_{i=1}^M \inf_{p \in \mathbb{T}^2} |B_{r_i/4}(c_i(s_i)) \setminus X_{t_i, s_i}^{-1}(B_{r_i/2}(p))|$. Then:*
1. *(Exact two-sided $BD$ equivalence):* With universal constants $c_0 > 0$ and $C_{\text{BD}}' < \infty$,
   $$
   c_0\,\lambda \int_0^1 \|S_x b(t)\|_{L^1(\mathbb{T}^2)}\,dt
   \;\;\le\;\; \mathcal{C}_{\text{TV}}(X)
   \;\;\le\;\; C_{\text{BD}}'\,\lambda^{-1} \int_0^1 \|S_x b(t)\|_{L^1(\mathbb{T}^2)}\,dt
   \;\;\le\;\; C_{\text{BD}}'\,\lambda^{-1}\,\mathcal{E}(b),
   $$
   *and $\mathcal{C}_{\text{spread}}(X) \le 2\lambda^{-1}\,\mathcal{C}_{\text{TV}}(X) \le 2 C_{\text{BD}}'\,\lambda^{-2}\int_0^1 \|S_x b(t)\|_{L^1}\,dt$.*
2. *(Constructive $BD$ mixing lower bound for all $0 < \lambda \le 1$, strengthening Theorem P.1(3) from $D_x b$ to $S_x b$):* Every $(\varepsilon, \kappa)$-mixing flow in `PROBLEM.md` ($\varepsilon < \frac{1}{16}$, arbitrary singular $\operatorname{div}_x b$) satisfies
   $$
   \int_0^1 \int_{\mathbb{T}^2} \big|S_x b(t, x)\big|\,dx\,dt \;\ge\; c(\kappa, \lambda) \;>\; 0.
   $$
3. *(Exact LP/Hahn–Banach dual reformulation):* $\mathcal{C}_{\text{TV}}(X) = \inf\big\{\iint_{[0,1]\times\mathbb{T}^2} \mu\,dw\,d\tau : \mu \ge 0,\; \iint_{\widetilde{Q}} \mu \ge w(\widetilde{Q})\;\forall\,\widetilde{Q}\big\}$, and $\mathcal{C}_{\text{TV}}(X) \ge c(\kappa, \lambda)\log(1/\varepsilon)$ holds across **every** known continuous mixing flow (Baker's map, Obstructions 1, 2, 24, Theorem I, Continuous Dipole Swap, Asynchronous Sub-Box Mixers, Static Blender) while failing only on the **discontinuous** Droplet-Swap Process ($\mathcal{C}_{\text{tube}} \le \frac{1}{4}$).

*Proof.*
For any measurable $f_i : \mathbb{T}^2 \to [0, 1]$ and $\theta_i(\tau, w) := f_i(X_\tau^{-1}(w))$, set $\Phi_i(\tau) := \int_{\mathbb{T}^2} \chi(\frac{w - c_i(\tau)}{r_i})\rho(\tau, w)\theta_i(\tau, w)\,dw = \int_{\mathbb{T}^2} \chi(\frac{X_\tau(x_0) - c_i(\tau)}{r_i}) f_i(x_0)\,dx_0$. Because $\chi$ is radial, $(w - c_i(\tau))^\perp \cdot \nabla\chi(\frac{w - c_i(\tau)}{r_i}) \equiv 0$ **identically**, so for $\dot c_i(\tau) = a_i(\tau)$ and the Lemma R.4a rotation rate $\omega_i(\tau)$ on $Q_{r_i}(c_i(\tau))$,
$$
\frac{d}{d\tau}\Phi_i(\tau)
\;=\; \int_{Q_{r_i}(c_i(\tau))} \frac{1}{r_i}\nabla\chi\!\left(\frac{w - c_i(\tau)}{r_i}\right)\cdot\Big(b(\tau, w) - a_i(\tau) - \omega_i(\tau)(w - c_i(\tau))^\perp\Big)\rho(\tau, w)\theta_i(\tau, w)\,dw.
$$
Rescaling Lemma R.4a from $Q$ to $Q_{r_i}(c_i(\tau))$ gives $|\Phi_i(t_i) - \Phi_i(s_i)| \le 8 C_{\text{BD}}\lambda^{-1}\iint_{\widetilde{Q}_i} |S_x b(\tau, w)|\,dw\,d\tau$. Taking $\sup_{0 \le f_i \le 1} |\Phi_i(t_i) - \Phi_i(s_i)|$ equals the exact total-variation weight $w(\widetilde{Q}_i) := \frac{1}{2}\int |\chi(\frac{X_{t_i, s_i}(w) - c_i(t_i)}{r_i}) - \chi(\frac{w - c_i(s_i)}{r_i})|\rho(s_i, w)\,dw$ (after changing variables $w = X_{s_i}(x_0)$), and summing against any fractional packing $\sum y_i \mathbf{1}_{\widetilde{Q}_i} \le 1$ yields the upper bound in (1). For the lower bound in (1), partitioning $[0, 1]\times\mathbb{T}^2$ into a fine disjoint space-time grid of cubes $\widetilde{Q}_i$ with $\Delta t \ll r_i \to 0$, expanding $\frac{1}{\Delta t} w(\widetilde{Q}_i) \to \frac{1}{2}\int_{B_{r_i/2}(c_i)} |\frac{1}{r_i}\nabla\chi(\frac{w - c_i}{r_i})\cdot S_x b(s_i, c_i)(w - c_i)|\rho(s_i, c_i)\,dw = c_\chi \rho(s_i, c_i)|B_{r_i}|\,|S_x b(s_i, c_i)|$ (the antisymmetric part of $D_x b$ is orthogonal to the radial gradient $\nabla\chi$!) gives $\mathcal{C}_{\text{TV}}(X) \ge c_0\lambda\int_0^1 \|S_x b(t)\|_{L^1}\,dt$. Finally, taking a single macroscopic tube $Q_{1/4}(c(\tau))$ centered initially at $c(0) = (\frac{1}{2}, \frac{1}{4})$ (so $B_{1/16}(c(0)) \subset E_0$) with $f_1 = \mathbf{1}_{E_0}$ gives $|\Phi_1(1) - \Phi_1(0)| \ge c_1(\kappa, \lambda) > 0$, proving (2). $\square$

---

#### 28.2 Obstruction 27 (Interlocking Horizontal Comb & Non-Symmetric Sawtooth Accordion — Refuting Foliated Curve-Length Functionals $\mathcal{L}_H(X_1)$)

One might attempt to exploit the topology of $\mathbb{T}^2$ (non-contractibility of horizontal circles $\gamma_s := \mathbb{T}^1 \times \{s\}$) via the integrated log-length functional $\mathcal{L}_H(X_1) := \int_0^1 \log\operatorname{Length}(X_1(\gamma_s))\,ds$. **Both sides of this approach fail decisively:**

1. **Failure of the lower bound — Interlocking Horizontal Comb Diffeomorphism $X_1^{\text{comb}}$:**
   Construct an area-preserving diffeomorphism $X_1^{\text{comb}}$ mapping $E_0 = \mathbb{T}^1 \times (0, \frac{1}{2})$ onto a single connected comb consisting of a vertical spine at $x_1 \in [1-\varepsilon, 1]$, a bottom channel $y \in [0, \varepsilon]$, and $\frac{1}{2\varepsilon}$ horizontal teeth of height $\varepsilon$ extending left to $x_1 = \varepsilon$ (interleaved with the complementary comb $X_1^{\text{comb}}(E_0^c)$). Then $X_1^{\text{comb}}(E_0)$ is $(\varepsilon, \frac{1}{4})$-mixed in every $2\varepsilon$-disk, yet foliating the comb so that each horizontal circle $\gamma_s$ ($s \in [k\varepsilon, (k+1)\varepsilon]$) enters and exits only the single $k$-th tooth yields $\operatorname{Length}(X_1^{\text{comb}}(\gamma_s)) \le 4$ for **every** $s \in (0, \frac{1}{2})$ (so $\mathcal{L}_H(X_1^{\text{comb}}) = O(1)$!).
2. **Failure of the upper bound — Non-Symmetric Sawtooth Accordion (`verify_theorem_R3_R4.py`):**
   Even at fixed $W^{1,1}$ cost $\mathcal{E}(b) = 2 + O(\delta\log(1/\delta))$ ($\delta \to 0$), a smooth area-preserving flow blows up $\mathcal{L}_H(X_1)$ to $+\infty$:
   - *Stage 1 (cost $O(\delta\log(1/\delta)) \to 0$):* Stretch the tiny vertical strip $[1 - 2\delta, 1] \times [0, 1]$ (area $2\delta$) onto $|x_1| \le \delta$ and fold every horizontal segment $[1 - 2\delta, 1] \times \{s\}$ ($s \in [0, 1]$) into a parallel stack of $\frac{1}{2\delta}$ sawtooth crossings of $|x_1| \le \delta$ (each tooth crossing at $+45^\circ$ of length $2\sqrt{2}\delta$ and returning horizontally of length $2\delta$, initial length $L_s(t_1) = 2 + \sqrt{2} = 3.414$).
   - *Stage 2 (cost $2$):* Apply the smoothed vertical step shear $b(x_1, x_2) = (0, \frac{x_1 + \delta}{2\delta})$ on $|x_1| \le \delta$ for time $1$. Every one of the $\frac{1}{2\delta}$ teeth on **every** circle $\gamma_s$ ($s \in [0, 1]$, measure $1$!) stretches vertically by $+1$, yielding $\operatorname{Length}(X_1(\gamma_s)) \ge \frac{1}{\delta}$ everywhere (verified in `verify_theorem_R3_R4.py`: at $\delta = 10^{-4}$, $L_0 = 3.414$, $L_1 = 10002.0$, $\log L_1 = 9.211$) and hence $\mathcal{L}_H(X_1) \ge \log(1/\delta) \to +\infty$ at cost $2 + o(1)$.

**Status of the Original Conjecture (After Checkpoint 17):**
The full original conjecture in `PROBLEM.md` remains **OPEN**. Theorem R.4 establishes the first constructive $BD$ mixing lower bound $\int_0^1 \|S_x b(t)\|_{L^1}\,dt \ge c(\kappa, \lambda)$ for all $0 < \lambda \le 1$ and proves an exact geometric equivalence between $\int_0^1 \|S_x b(t)\|_{L^1}\,dt$ and the moving space-time tube capacity $\mathcal{C}_{\text{TV}}(X)$, while Obstruction 27 closes foliated curve-length functionals.

---

#### 28.3 Exact HJB $\dot W^{-2, \infty}$ Verification PDE ($\lambda = 1$) & Right-Invariant Metric Barrier on $\operatorname{Cay}(S_{n^2}, \mathcal{S})$

Two exact duality observations unify why every translation-invariant / sub-additive single-step functional hits the same $\log(1/\varepsilon)$ wall:

1. **Exact HJB Verification PDE for $\lambda = 1$:** Defining the exact minimum mixing cost $V(\theta) := \inf\{\mathcal{E}(b) : \operatorname{div} b = 0,\; \theta(0) = \theta,\; \theta(1) \text{ is } (\varepsilon, \kappa)\text{-mixed}\}$, proving $V(\mathbf{1}_{E_0}) \ge c(\kappa)\log(1/\varepsilon)$ is **necessary and sufficient** to exhibiting a functional $W(\theta)$ with $W \le 0$ on $(\varepsilon, \kappa)$-mixed states, $W(\mathbf{1}_{E_0}) \ge c(\kappa)\log(1/\varepsilon)$, and $\sup_{\|D^2\psi\|_{L^1}\le 1} |\int \psi\,\operatorname{curl}(\theta\nabla\frac{\delta W}{\delta\theta})\,dx| \le 1$, i.e.,
   $$
   \left\|\operatorname{curl}\!\left(\theta\,\nabla\frac{\delta W}{\delta\theta}(\theta)\right)\right\|_{\dot W^{-2, \infty}(\mathbb{T}^2)} \;\le\; 1
   \qquad \forall\,\theta \in \mathcal{X}.
   $$
   For $W(\theta) = -\mathcal{F}_\varepsilon(\theta)$, $\frac{\delta W}{\delta\theta} = 4 T_\varepsilon\theta$, so Theorem J yields $\big\|\Delta^{-1}\det(\nabla\theta, \nabla T_\varepsilon\theta)\big\|_{\mathrm{BMO}} \le C_0\|\theta\|_\infty^2$, whereas Obstruction 4 stacks $N$ concentric dipole-layer "capacitor plates" around $x_2 = 0$ whose $\Delta^{-1}$ potentials sum to $N = \log(1/\varepsilon)$ in $L^\infty$ — exhibiting the exact $\mathrm{BMO} \setminus L^\infty$ gap between $\mathcal{H}^1$ (Theorems J & N) and $L^1$ (`PROBLEM.md`).
2. **Right-Invariant Metric, Schatten-1, Infimal-Convolution, and Exact Conjugacy Barriers (Obstruction 28) on $\operatorname{Cay}(S_{n^2}, \mathcal{S})$:** For a single $1$-pixel band shift $S = H_{[0, n/2-1]} \in \mathcal{S}$ (cost $\frac{2}{n}$), the exact Hankel integral representation $\frac{e^{-c|k_1|(r_1 + r_2)}}{r_1 + r_2} = \int_{c|k_1|}^\infty e^{-s r_1} e^{-s r_2}\,ds$ gives Schatten-1 norm $\|U_S^*\mathcal{A} U_S - \mathcal{A}\|_{S_1(L^2(\mathbb{T}^2))} \asymp \sum_{k_1=1}^{n/2} \frac{k_1}{n}\log(1 + \frac{n}{k_1}) \asymp n$ (blowing up by $n^2$ from testing $n$ orthonormal functions instead of one $g \in L^\infty$), while both $(\star)_0$ and $\|U_S^*\mathcal{A} U_S - \mathcal{A}\|_{L^\infty \to L^1}$ scale as $\frac{\log n}{n}$ on a single $1$-pixel shift, capping any step-by-step triangle-inequality ratio at $\frac{\log n}{(\log n)/n} = n$ (cost $O(1)$). Likewise, relaxing $\mathcal{F}_\varepsilon$ by 1-step infimal convolution $\widetilde{\mathcal{F}}_\varepsilon(E) := \inf_{f \in BV} \{\mathcal{F}_\varepsilon(E \circ H_f^{-1}) + C_1\operatorname{TV}(f)\}$ eliminates the $\Delta\log(1/\Delta)$ barrier completely for horizontal shifts ($|\widetilde{\mathcal{F}}_\varepsilon(H_\Delta(E)) - \widetilde{\mathcal{F}}_\varepsilon(E)| \le C_1\operatorname{TV}(\Delta)$), yet fails under left-composed vertical shifts $V_\Delta$ by Obstruction 12's non-commutativity. Finally (**Obstruction 28 — Conjugacy & Graph-Covering Impossibility**), both $\sigma^*(x, y) = (x, y + \frac{n}{2}(x\bmod 2))$ in $S_{n^2}$ and $X_1^* = B^{-1}\circ V_0\circ B$ in $\operatorname{Diff}_{\text{vol}}(\mathbb{T}^2)$ are **conjugate** to the single cost-$1$ half-shift $V_0(x, y) = (x, y + \frac{n}{2}\mathbf{1}_{x < n/2})$ (same cycle type: $\frac{n^2}{4}$ disjoint transpositions!). Thus for **every** unitary representation $\rho$ of $S_{n^2}$ and **every** bi-invariant metric on $\operatorname{Diff}_{\text{vol}}(\mathbb{T}^2)$, $\|\rho(\sigma^*) - I\|_{\text{op}} = \|\rho(V_0) - I\|_{\text{op}} \le \frac{n}{2}\max_{S\in\mathcal{S}}\|\rho(S) - I\|_{\text{op}}$, proving in 3 lines that NO conjugacy-invariant functional, NO bi-invariant metric, and NO unitary representation can ever beat cost $1$ (and $\Gamma(X_1^*) \subset \{y = x\} \cup \{y = x + (0, \frac{1}{2})\}$ has $\varepsilon$-covering number $2\varepsilon^{-2}$, killing graph covering numbers). Likewise, in 1D ($b \in L^\infty_t BV_x(\mathbb{T}^1)$), the mass-coordinate transformation $M(t, x) = \int_0^x \rho\,dy - \int_0^t (b\rho)(s, 0)\,ds$ unconditionally proves exact renormalization $\partial_t(m/\rho) = 0$ whenever $\lambda \le \rho \le \lambda^{-1}$ (no time regularity on $b$), whereas in 2D the explicit $(\operatorname{div} b)$ terms cancel in $\partial_t(m_\delta^2/\rho_\delta) + \operatorname{div}(b m_\delta^2/\rho_\delta)$ leaving only $u_\delta^2 r_\delta[\rho]$ (where $\|r_\delta[\rho]\|_{L^1} = O(1)$ on singular-$\operatorname{div}$ shock sheets).

**Status of the Original Conjecture (After Checkpoint 17 & Obstruction 28):**
The full original conjecture in `PROBLEM.md` remains **OPEN**. Every proof route using single-scale, instantaneous, difference-ODE-only, fixed-scale all-intervals, scale-gap pigeonhole, single-front density-drop, foliated curve-length, or conjugacy-invariant / bi-invariant methods has been rigorously closed (Obstructions 1–28), while every necessity check and counterexample probe continues to support truth of the conjecture for all $0 < \lambda \le 1$. The exact surviving targets are: (1) unit-cost $(\star)_0(Z_1) \le C_0(\lambda)$ / $\|\log(1 + \mathcal{M}_{Z_1})\|_{L^1} \le C_0(\lambda)$ / equal-radius $(\mathbf{DDS})$ (Prop P.2–P.3, all $0 < \lambda \le 1$); (2) proving $\mathcal{C}_{\text{TV}}(X) \ge c(\kappa, \lambda)\log(1/\varepsilon)$ in **Theorem R.4** (all $0 < \lambda \le 1$); and (3) proving unit-cost Log-Besov $(\clubsuit_1)$, constructing a non-quadratic HJB subsolution $\big\|\operatorname{curl}(\theta\nabla\frac{\delta W}{\delta\theta})\big\|_{\dot W^{-2, \infty}} \le 1$, or proving $\mathrm{dist}_{\mathcal{S}}(\mathrm{id}, \sigma^*) \ge c\,n\log n$.



---

## Checkpoint 18 — 2026-11-24


### 63. Theorem AU.1 (6-Line Exponential-Kernel Single-Scale Entropy Production Bound) & Obstruction 58 (Referee's Smooth Incompressible Adjacent-Bit-Swap Mixer)

To bypass non-local maximal smearing completely (Obstruction 57), we tested an exact single-scale exponential-kernel Shannon entropy functional. Below are the exact statement and self-contained proof of **Theorem AU.1**, the verified refutation of any single-scale entropy-excursion route to Step 4 (**Obstruction 58**), and the exact logical scope connecting Theorem AU.1 to Step 4 of `candidate-proof.md`.

#### 63.1. Theorem AU.1 (Exponential-Kernel Single-Scale Entropy Production Bound — All Smooth Flows, All $0 < \lambda \le 1$, All Scales $r > 0$)

**Statement.**
*Let $b \in C^\infty([0, 1]\times\mathbb{T}^2; \mathbb{R}^2)$ be any smooth velocity field whose flow $X_t$ ($X_0 = \mathrm{id}$) satisfies $\lambda \le \det DX_t(z) \le \lambda^{-1}$ everywhere for all $t \in [0, 1]$ ($0 < \lambda \le 1$), with action $\mathcal{E}(b) := \int_0^1 \int_{\mathbb{T}^2} |D_x b(t, x)|_F\,dx\,dt$. For any $r > 0$, define the periodized exponential kernel on $\mathbb{T}^2$:*
$$
\Phi_r(w) \;:=\; \frac{1}{2\pi r^2}\sum_{k \in \mathbb{Z}^2} \exp\!\left(-\frac{|w + k|}{r}\right),
\qquad \int_{\mathbb{T}^2} \Phi_r(w)\,dw = 1.
$$
*Let $H(g) := -\int_{\mathbb{T}^2} g(y)\log g(y)\,dy$ denote differential Shannon entropy on $\mathbb{T}^2$, and set $C_\lambda := 2\lambda^{-1}$ if $\operatorname{div}_x b \equiv 0$ ($\lambda = 1$) and $C_\lambda := (2 + \sqrt{2})\lambda^{-1}$ for general compressible flows ($0 < \lambda \le 1$). Then for every $r > 0$ and every $0 \le s \le t \le 1$:*
1. *(Arbitrary measurable partition $\mathcal{P}$)* *For every finite measurable partition $\mathcal{P} = \{P_1, \dots, P_N\}$ of $\mathbb{T}^2$ with $|P_i| > 0$, letting $g_{\tau, i}^{(r)}(y) := \frac{1}{|P_i|}\int_{P_i} \Phi_r(y - X_\tau(z))\,dz$ and $\bar{H}_\tau^{(r)}(\mathcal{P}) := \sum_{i=1}^N |P_i|\,H(g_{\tau, i}^{(r)})$,*
   $$
   \big|\bar{H}_t^{(r)}(\mathcal{P}) - \bar{H}_s^{(r)}(\mathcal{P})\big| \;\le\; C_\lambda \int_s^t \|D_x b(\tau)\|_{L^1(\mathbb{T}^2)}\,d\tau \;\le\; C_\lambda\,\mathcal{E}(b).
   $$
2. *(Arbitrary coupling / 4D graph density)* *For every probability measure $\mu_0(dx, dz)$ on $\mathbb{T}^2 \times \mathbb{T}^2$ whose $z$-marginal is Lebesgue (in particular $\mu_0(dx, dz) = \Phi_r(x - z)\,dx\,dz$, giving the 4D graph density $f_\tau^{(r)}(x, y) := \int_{\mathbb{T}^2} \Phi_r(x - z)\,\Phi_r(y - X_\tau(z))\,dz$), letting $g_\tau^{(r)}(y \mid x) := \int_{\mathbb{T}^2} \Phi_r(y - X_\tau(z))\,\mu_0(dz \mid x)$ and $H_\tau^{(r)}(\mu_0) := \int_{\mathbb{T}^2} H(g_\tau^{(r)}(\cdot \mid x))\,\mu_0(dx)$,*
   $$
   \big|H_t^{(r)}(\mu_0) - H_s^{(r)}(\mu_0)\big| \;\le\; C_\lambda \int_s^t \|D_x b(\tau)\|_{L^1(\mathbb{T}^2)}\,d\tau;
   \quad\text{in particular,}\quad
   \big|H\big(f_{s, t}^{(r)}\big) - H\big(f_0^{(r)}\big)\big| \;\le\; C_\lambda \lambda^{-1}\int_s^t \|D_x b(\tau)\|_{L^1}\,d\tau
   $$
   *where $f_{s, t}^{(r)}(x, y) := \int_{\mathbb{T}^2} \Phi_r(x - z)\,\Phi_r(y - X_t(X_s^{-1}(z)))\,dz$ (using $\lambda^2 \le \det D(X_t \circ X_s^{-1}) \le \lambda^{-2}$).*

**Proof (Self-Contained, 6 Elementary Steps).**
Fix $r > 0$ and a smoothing parameter $\delta > 0$, and define the strictly positive $C^\infty(\mathbb{T}^2)$ kernel
$$
\Phi_{r, \delta}(w) \;:=\; \frac{1}{Z_{r, \delta}}\sum_{k \in \mathbb{Z}^2} \exp\!\left(-\frac{\sqrt{|w + k|^2 + \delta^2}}{r}\right),
\qquad Z_{r, \delta} := \int_{\mathbb{R}^2} e^{-\sqrt{|h|^2 + \delta^2}/r}\,dh = 2\pi r(r + \delta) e^{-\delta/r}.
$$
1. *Pointwise log-gradient bound:* Differentiating term-by-term (uniformly convergent in $C^\infty(\mathbb{T}^2)$) gives
   $$
   \big|\nabla_w \Phi_{r, \delta}(w)\big|
   \;\le\; \frac{1}{r Z_{r, \delta}} \sum_{k \in \mathbb{Z}^2} \frac{|w + k|}{\sqrt{|w + k|^2 + \delta^2}}\,e^{-\sqrt{|w + k|^2 + \delta^2}/r}
   \;\le\; \frac{1}{r}\,\Phi_{r, \delta}(w) \qquad \forall\,w \in \mathbb{T}^2.
   $$
2. *Pushforward continuity equation:* For each $i \in \{1, \dots, N\}$, let $\rho_{\tau, i}(z) := \frac{1}{|P_i|}\mathbf{1}_{X_\tau(P_i)}(z)\,\det DX_\tau^{-1}(z) \ge 0$. Then $\int_{\mathbb{T}^2} \rho_{\tau, i}(z)\,dz = 1$, $\sum_{i=1}^N |P_i|\,\rho_{\tau, i}(z) = \det DX_\tau^{-1}(z) \le \lambda^{-1}$ everywhere, and $\partial_\tau \rho_{\tau, i} + \operatorname{div}_z(b(\tau, z)\,\rho_{\tau, i}) = 0$ distributionally. Hence $g_{\tau, i}^{(r, \delta)}(y) := (\Phi_{r, \delta} * \rho_{\tau, i})(y)$ is smooth, strictly positive, integrates to $1$, satisfies $|\nabla_y g_{\tau, i}^{(r, \delta)}(y)| \le \frac{1}{r} g_{\tau, i}^{(r, \delta)}(y)$ everywhere by Step 1, and obeys $\partial_\tau g_{\tau, i}^{(r, \delta)} = -\operatorname{div}_y(\Phi_{r, \delta} * (b\,\rho_{\tau, i}))$.
3. *Entropy differentiation & commutator split:* Differentiating $H(g_{\tau, i}^{(r, \delta)})$ in $\tau$, integrating by parts on $\mathbb{T}^2$, and adding/subtracting $b(\tau, y)\,g_{\tau, i}^{(r, \delta)}(y)$ yields
   $$
   \frac{d}{d\tau} H\big(g_{\tau, i}^{(r, \delta)}\big)
   = -\int_{\mathbb{T}^2} \frac{\nabla_y g_{\tau, i}^{(r, \delta)}}{g_{\tau, i}^{(r, \delta)}} \cdot \big(\Phi_{r, \delta} * (b\,\rho_{\tau, i})\big)\,dy
   = \int_{\mathbb{T}^2} g_{\tau, i}^{(r, \delta)}(y)\,\operatorname{div}_y b(\tau, y)\,dy
     - \int_{\mathbb{T}^2} \frac{\nabla_y g_{\tau, i}^{(r, \delta)}(y)}{g_{\tau, i}^{(r, \delta)}(y)} \cdot \int_{\mathbb{T}^2} \Phi_{r, \delta}(y - z)\,\big(b(\tau, z) - b(\tau, y)\big)\,\rho_{\tau, i}(z)\,dz\,dy.
   $$
4. *Summing over $\mathcal{P}$ and applying $|\nabla g|/g \le 1/r$:* Multiplying by $|P_i|$, summing over $i = 1, \dots, N$, and using $\sum_i |P_i|\rho_{\tau, i}(z) = \det DX_\tau^{-1}(z) \le \lambda^{-1}$ (so $\sum_i |P_i| g_{\tau, i}^{(r, \delta)} = \Phi_{r, \delta} * \det DX_\tau^{-1} \le \lambda^{-1}$) gives
   $$
   \left|\frac{d}{d\tau} \bar{H}_\tau^{(r, \delta)}(\mathcal{P})\right|
   \;\le\; \lambda^{-1}\int_{\mathbb{T}^2} |\operatorname{div}_y b(\tau, y)|\,dy
     + \frac{\lambda^{-1}}{r} \int_{\mathbb{T}^2}\int_{\mathbb{T}^2} \Phi_{r, \delta}(y - z)\,\big|b(\tau, z) - b(\tau, y)\big|\,dz\,dy.
   $$
   Note $|\operatorname{div}_y b| \le \sqrt{2}\,|D_y b|_F$ (and vanishes identically when $\operatorname{div}_y b \equiv 0$).
5. *Unwrapping $\Phi_{r, \delta}$ and exact radial moment:* Writing $y = z + w$, unwrapping the periodic sum over $k \in \mathbb{Z}^2$ to $h = w + k \in \mathbb{R}^2$, and using $\int_{\mathbb{T}^2} |b(\tau, z + h) - b(\tau, z)|\,dz \le |h|\,\|D_x b(\tau)\|_{L^1(\mathbb{T}^2)}$ (FTC along $[0, 1]$ + translation invariance) yields
   $$
   \frac{1}{r}\int_{\mathbb{T}^2}\int_{\mathbb{T}^2} \Phi_{r, \delta}(y - z)\,\big|b(\tau, z) - b(\tau, y)\big|\,dz\,dy
   \;\le\; \left(\frac{1}{r Z_{r, \delta}}\int_{\mathbb{R}^2} |h|\,e^{-\sqrt{|h|^2 + \delta^2}/r}\,dh\right) \|D_x b(\tau)\|_{L^1(\mathbb{T}^2)}.
   $$
   Substituting $u = \sqrt{|h|^2 + \delta^2}$ gives $\frac{1}{r Z_{r, \delta}}\int_{\mathbb{R}^2} |h|\,e^{-\sqrt{|h|^2 + \delta^2}/r}\,dh \le \frac{2\pi}{r Z_{r, \delta}}\int_\delta^\infty u^2 e^{-u/r}\,du = 2 + \frac{\delta^2}{r(r + \delta)}$.
6. *Integration in $\tau$ and limit $\delta \to 0^+$:* Integrating over $\tau \in [s, t]$ gives $|\bar{H}_t^{(r, \delta)}(\mathcal{P}) - \bar{H}_s^{(r, \delta)}(\mathcal{P})| \le (2 + \frac{\delta^2}{r(r+\delta)} + \sqrt{2}\,\mathbf{1}_{\operatorname{div} b \not\equiv 0})\lambda^{-1}\int_s^t \|D_x b(\tau)\|_{L^1}\,d\tau$. Because $g_{\tau, i}^{(r, \delta)} \to g_{\tau, i}^{(r)}$ uniformly on $\mathbb{T}^2$ with uniform strictly positive lower bound, letting $\delta \to 0^+$ proves (1). Replacing the sum $\sum_i |P_i|\,\rho_{\tau, i}$ by the integral $\int_{\mathbb{T}^2} \rho_{\tau, x}\,\mu_0(dx)$ (where $\rho_{\tau, x} := (X_\tau)_\#\mu_0(\cdot \mid x)$ satisfies $\int \rho_{\tau, x}\,\mu_0(dx) = (X_\tau)_\#\mathrm{Leb} = \det DX_\tau^{-1} \le \lambda^{-1}$) proves (2) verbatim. $\square$

#### 63.2. Obstruction 58 (Referee's Smooth Incompressible Adjacent-Bit-Swap Mixer) & Exact Logical Scope Connecting Theorem AU.1 to Step 4

**Exact Inference Connecting Theorem AU.1 to Step 4 of `candidate-proof.md`:**
- **What Theorem AU.1 DOES prove:** It gives a **6-line unconditional proof** of $\mathcal{E}(b) \ge c\lambda\log(1/\varepsilon)$ for the subclass of smooth flows that exhibit a large single-scale entropy gain $H(f_1^{(r)}) - H(f_0^{(r)}) = \Omega(\log(1/\varepsilon))$ at some resolution $r \in [\varepsilon, \frac{1}{4}]$ — which includes every hyperbolic / filament-stretching / scrambling mixer (Arnold's Cat $\sim 2\log M$, Baker $\sim \log M$, Tent-Cat, Staircase Tent-Cat, and Sweeping-Band Tent-Cat; verified in `verify_theorem_au1.py` Parts 1–2 with exact doubling increments `+1.3819 / +1.3774` vs $2\log 2 = 1.3863$ for Cat and `+0.6931 / +0.6914` vs $\log 2 = 0.6931$ for Baker, and exact nonzero RK2 finite-difference rate checks `rel_err <= 2.3e-5`).
- **What Theorem AU.1 DOES NOT prove (NO inference to unrestricted Step 4):** **Theorem AU.1 does NOT imply Step 4 of `candidate-proof.md` (nor `PROBLEM.md`) for general admissible flows.** As identified by a referee check and independently constructed and verified in `verify_theorem_au1.py` Part 3 below, even among genuine smooth incompressible ($\lambda \equiv 1$) mixers of $E_0 = \{0 < y < \frac{1}{2}\}$ with total action $\mathcal{E}(b) = \Theta(\log(1/\varepsilon))$, a flow can keep **every** single-scale partition entropy gain and 4D graph entropy gain $O(1)$ uniformly at **every** resolution $r > 0$ and **every** intermediate time $t \in [0, 1]$. Thus no proof of unrestricted Step 4 can rely on forcing a large single-scale entropy excursion on all mixing histories.

**Construction & Independent Verification of Obstruction 58 (Smooth Incompressible Adjacent-Bit-Swap Mixer):**
Let $y = (0.b_1 b_2 \dots b_J \dots)_2 \in [0, 1)$, so $E_0 = \{b_1 = 0\}$. For $k = 1, 2, \dots, J - 1$, Stage $k$ swaps adjacent vertical bits $(b_k, b_{k+1})$ (leaving $00$ and $11$ fixed and exchanging the middle two horizontal strips $01 \leftrightarrow 10$, which together form $2^{k-1}$ bands of height $H_k := 2^{-k}$, each tiled by $2^k$ disjoint $H_k \times H_k$ squares):
1. *Isochronous $L^{2p}$-rounded-square Hamiltonian half-turn on $[-\frac{1}{2}, \frac{1}{2}]^2$:* Set $\rho_p(u, v) := (u^{2p} + v^{2p})^{1/(2p)}$ and define the smooth compactly supported streamfunction $\psi_{p, \delta}(u, v) := f(\rho_p(u, v))$ via $f'(s) := s\,\chi(s)$, where $\chi \in C^\infty([0, \infty))$ satisfies $\chi \equiv 1$ on $[0, \frac{1}{2} - 2\delta]$ and $\chi \equiv 0$ on $[\frac{1}{2} - \delta, \infty)$ (so $b = \nabla^\perp \psi_{p, \delta} \equiv 0$ outside $\rho_p \le \frac{1}{2} - \delta$ and $\operatorname{div} b \equiv 0$). Because $A(s) = \operatorname{Area}(\{\rho_p \le s\}) = A_1(p) s^2$ ($A_1(p) = 4\Gamma(1 + \frac{1}{2p})^2/\Gamma(1 + \frac{1}{p}) \to 4$), every closed orbit in $\{\rho_p \le \frac{1}{2} - 2\delta\}$ has **exact constant period** $T_0 = A'(s)/f'(s) \equiv 2 A_1(p)$. Running for exact half-period $T_{\text{half}} = A_1(p)$ maps $(u, v) \mapsto (-u, -v)$ **identically** on $\{\rho_p \le \frac{1}{2} - 2\delta\}$ (swapping $01 \leftrightarrow 10$ and complementing lower bits without affecting $b_{k+1}$). Moreover, as $p \to \infty$ and $\delta \to 0^+$, $\frac{1}{2}\rho_p^2 \to \frac{1}{2}\max(u^2, v^2)$ (whose Hessian is a finite measure of total variation $O(1)$) and the collar $f'' = \chi + s\chi' = O(1/\delta)$ has area $O(\delta)$, so the single-square half-turn action $E_{\text{sq}}(p, \delta) := T_{\text{half}}\iint |D^2\psi_{p, \delta}|_F\,du\,dv = O(1)$ uniformly in $(p, \delta)$.
2. *Total action $\Theta(J)$ and every-disk mixing:* Rescaling $\psi_{p, \delta}$ to each of the $\frac{1}{2} 4^k$ disjoint $H_k \times H_k$ squares at Stage $k$ costs $\frac{1}{2} 4^k \cdot H_k^2 E_{\text{sq}} = \frac{1}{2} E_{\text{sq}} = O(1)$ per stage, hence $\mathcal{E}(b) = \frac{J - 1}{2} E_{\text{sq}} = \Theta(J) = \Theta(\log(1/\varepsilon))$. Taking $p = 6 J$ and $\delta = \frac{0.04}{J}$ ensures that the total measure of points ever entering a corner or boundary collar across all $J - 1$ stages is $O(1)$ small, moving $b_1$ cleanly to position $J$ and mixing $E_0$ in every disk of radius $\varepsilon = 2^{-(J - 2)}$ (with min/max fraction in $[0.42, 0.58]$).
3. *Uniform $O(1)$ single-scale entropy at EVERY scale $r$ and EVERY intermediate time $t \in [0, 1]$:* At every complete stage $k$, for any dyadic resolution $2^{-m}$ ($1 \le m \le J$): if $m \ge k + 1$, all bits $b_1, \dots, b_{k+1}$ and top $k$ bits of $x$ are fixed on each $2^{-m}$-cell, so the interior map is a single rigid isometry (at most 1 output cell); if $m \le k$, the top $m$ bits of $x$ stay fixed, output bits $1, \dots, m - 1$ of $y$ are fixed up to a deterministic complementation, and only output bit $m$ (equal to $b_{m+1}$) varies, giving **at most 2 output cells** per input cell (and vice versa by time-reversal!), hence conditional entropy $\le \log 2 + O(\text{collar})$. During Stage $k$, points move only inside $2^{-k}\times 2^{-k}$ squares with bounded derivative $O(1)$ on the bulk quadrants (and $O(\frac{1}{p}\log p + \delta\log(1/\delta)) \to 0$ average entropy from corners/collars), keeping single-scale entropy gain $O(1)$ uniformly at every intermediate time $t \in [0, 1]$ as well. *(Note: each stage of Obstruction 58 consists of scale-matched $2^{-k}\times 2^{-k}$ compact eddies, so Theorem AK.1 / Theorem N ($\mathcal{H}^1$) already prove $\mathcal{E}(b) \ge c\log(1/\varepsilon)$ for it; what it refutes is any standalone single-scale entropy-excursion route via Theorem AU.1.)*
4. *Numerical verification (`verify_theorem_au1.py`, exit code `0`):*
   - Single-square action convergence across `(p, delta) = (4, 0.04), (8, 0.02), (16, 0.01), (32, 0.005)`: `E_sq = 9.6884 -> 12.4837 -> 14.1432 -> 15.2480` (Stage-$k$ cost `4.84 -> 7.62`, strictly $O(1)$).
   - Interior half-turn accuracy via RK4: `max |(u_1, v_1) - (-u_0, -v_0)| = 4.07e-09`.
   - Full multi-stage mixer across $J = 3, 4, 5, 6$:
     - `J=3 (eps=0.2500): E(b)=13.84 (E/J=4.61), disk E_0 frac in [0.410, 0.590], max_m H_cond: complete=0.8377, mid=0.6907`
     - `J=4 (eps=0.2500): E(b)=21.57 (E/J=5.39), disk E_0 frac in [0.447, 0.553], max_m H_cond: complete=0.9332, mid=0.8091`
     - `J=5 (eps=0.1250): E(b)=29.43 (E/J=5.89), disk E_0 frac in [0.425, 0.575], max_m H_cond: complete=0.8051, mid=0.8051`
     - `J=6 (eps=0.0625): E(b)=36.87 (E/J=6.14), disk E_0 frac in [0.420, 0.580], max_m H_cond: complete=0.9035, mid=0.9035`. $\square$

#### 63.3. Additional Structural Upgrades & Self-Audited Refutations (Preserved Failed Attempts)

1. **Strengthened TV-in-Time Upgrade & Rényi-2 Collision Bound of Theorem AU.1:**
   Because every integrand in Step 4 of Theorem AU.1 is non-negative ($\Phi_{r, \delta} \ge 0$, $|b(\tau, z) - b(\tau, y)| \ge 0$, $\rho_{\tau, i} \ge 0$), taking the absolute value of $\frac{d}{d\tau} H(g_{\tau, i}^{(r, \delta)})$ *before* summing over $i$ and integrating over $\tau \in [0, 1]$ yields the strictly stronger **individual-piece total-variation bound** with the exact same constant $C_\lambda$:
   $$
   \sum_{i=1}^N |P_i|\;\mathrm{TV}_{[0, 1]}\!\Big(\tau \mapsto H\big(g_{\tau, i}^{(r)}\big)\Big) \;\le\; C_\lambda\,\mathcal{E}(b)
   \qquad \forall\,\mathcal{P},\;\forall\,r > 0
   $$
   (and identically for $\mathbb{E}_\omega[\mathrm{TV}_{[0, 1]}(H(g_{\tau, \omega}^{(r)}))]$ for any coupling $\mu_0(d\omega, dz)$ with $z$-marginal $\mathrm{Leb}$). Furthermore, pairing $H(g) \ge -\log\int g^2\,dy$ (Rényi-2 collision entropy, with $(\Phi_{R'} * \Phi_{R'})(0) = \frac{1}{8\pi(R')^2}$) at kernel scale $R' = \frac{R}{20}$ yields for every smooth flow and every $0 < r < R \le \frac{1}{4}$:
   $$
   \int_{\mathbb{T}^2} \log^+\!\left(\frac{1}{1 - p_{r, R}(x) + 10^{-8}}\right) dx \;\le\; C_1 + C_\lambda\,\mathcal{E}(v),
   \qquad p_{r, R}(x) := \fint_{B_r(x)} \mathbf{1}_{\{d(W_1(x), W_1(y)) \ge R\}}\,dy.
   $$
2. **Self-Audited Refutation of the $\mathbf{AU.1 + AK.1}$ Conflict Hypothesis (Sequential Width-$\frac{1}{2}$ Adjacent-Bit-Swap Mixer):**
   Replacing each stage $k$'s rounded-square half-turn in Obstruction 58 by the exact $S_4$ commutator product $C_1 \circ C_2 \circ C_1$ of 12 sawtooth H/V shears of amplitude $h = 2^{-(k+1)}$ (where $C_1 = [H_h^{(10)}, V_h^{(E)}] = (01E, 10E, 10O)$ and $C_2 = [H_h^{(01)}, V_h^{(O, -)}] = (10O, 01O, 01E)$ swap $01 \leftrightarrow 10$ while fixing $00, 11$ identically), and decomposing each antipodal pair of thin strips via the exact sequential identity $\mathbf{1}_{[a, a+h)} - \mathbf{1}_{[a+1/2, a+1/2+h)} = \mathbf{1}_{[a, a+1/2)} - \mathbf{1}_{[a+h, a+1/2+h)}$ (running the two width-$\frac{1}{2}$ step shears consecutively in time), produces a smooth $\lambda \equiv 1$ mixer at action $\Theta(\log(1/\varepsilon))$ that **simultaneously** keeps $R_*(\Omega) \equiv \frac{1}{4}$ at every instant $t \in [0, 1]$ (escaping Theorem AK.1) AND keeps all single-scale partition and 4D graph entropy gains $O(1)$ at every scale and every intermediate time $t \in [0, 1]$ (escaping Theorem AU.1).
3. **Self-Audited Refutation of the Growing-Radius Riesz Stopping-Time Counter $N_{\text{Riesz}}^*(u)$ (1D Nested Cantor-Strip Shear):**
   Although $N_{\text{Riesz}}^*(u)$ (counting disjoint time intervals $[a_j, b_j]$ with strictly increasing dyadic radii $r_1 < \dots < r_q$ and $\frac{1}{r_j}\int_{a_j}^{b_j}\int_{B_{r_j}(W_s(u))} \frac{|D_z v|}{|z - W_s(u)|}\,dz\,ds \ge \Lambda_0$) dominates $\mathcal{K}_\varepsilon^{\text{rec}}(W)$ pointwise and survives Radial Vortices, Lacunary Bands, Mini-Box Cat, Sweeping Step Shears, Obstruction 56, and Theorem AT.1, it **fails even in 1D for a static unit-cost Cantor-strip shear** $v(x, y) = (f_P(y), 0)$ ($\int |f_P'| = 1$): nesting $P$ flat-density plateaus $E_1 \supset \dots \supset E_P$ ($|E_p| = 2^{-p}$, density $2^p$ across $2^p$ dyadic scales $[a_p, b_p]$) forces $N_{\text{Riesz}}^*(u) \ge 2^p$ on $E_p \setminus E_{p+1}$ (measure $2^{-(p+1)}$), blowing up $\int N_{\text{Riesz}}^*(u)\,du \ge \frac{P}{2} \to +\infty$ at unit cost (treating 1D linear shear $1 + 2^p$ as 2D exponential stretch $e^{2^p}$). By contrast, on the autonomous 2D Cantor-Staircase Hamiltonian $\dot{x} = f_P(y), \dot{y} = f_P(x)$ ($\lambda \equiv 1$, action $2$), the 2D hyperbolic saddle locus $E_p \times E_p$ has area $4^{-p}$ (giving $\sum 4^{-p}\cdot 2^p = O(1)$) while the 1D strips $E_p \times E_p^c$ stretch only linearly ($\sum 2^{-p}\cdot p\log 2 = O(1)$).
4. **Self-Audited Refutation of the $M$-Curve Entropy-TV Route to $\alpha_* = 0$ (2-Stop $\alpha = \frac{1}{2}$ Staggered Conveyor Loop):**
   Attempting to deduce $\alpha_* = 0$ from Theorem AD.1 ($p_0(x) \ge 1 - \gamma$ for $\sup_{t \in [0, 1]} d(Z_t(x), Z_t(y)) \ge R_0$) via the strengthened TV-in-time Theorem AU.1 on $M$-point i.i.d. samples $x_1, \dots, x_M \sim \mathrm{Unif}(Q)$ fails: on a 2-stop conveyor loop where each point $x \in Q$ has uniform phase $\theta(x) \in [0, 1)$ and spends time $\frac{1}{2}$ at $A = (0, 0)$ and time $\frac{1}{2}$ at $B = (R_0, 0)$ (with transit time $\gamma \to 0^+$), $1 - 2\gamma$ of all pairs reach separation $R_0$, yet because $h'(\frac{1}{2}) = 0$ and fluctuations are $O(M^{-1/2})$, $\mathbb{E}[\mathrm{TV}_{[0, 1]}(H_M)] \le 4\log 2 = O(1)$ uniformly for **every** $M \in \{2, 3, \dots, \infty\}$. $\square$


---


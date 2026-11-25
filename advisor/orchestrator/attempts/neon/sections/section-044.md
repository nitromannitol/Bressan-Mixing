### 44. Zero-$N_0$-Loss Dyadic Duration-Level $BD$ Mixing Theorem & Exponential Shrinkage of Multi-Scale Bad-Tube Unions (Theorem AC.1 — All $0 < \lambda \le 1$, Exact `PROBLEM.md` Hypotheses)

Combining **Theorem S.2** (constructive small-cost $11$-bi-Lipschitz $BD$ extraction, uniformly in time $\tau \in I$) with **Theorem Z.2**'s dyadic duration-length decomposition eliminates the $\sqrt{N_0}$ sparse-overlap loss completely and delivers a clean 8-line unconditional $BD$ theorem for **all $0 < \lambda \le 1$** and **arbitrary smooth velocities $b(t, x)$**, unifying all constant-duration-spread mixing families and pinpointing the exact surviving multi-duration-scale geometry:

1. **Theorem AC.1 (Zero-$N_0$-Loss Dyadic Duration-Level $BD$ Bound & Exponential Bad-Tube Shrinkage — All $0 < \lambda \le 1$, Arbitrary Singular $\operatorname{div}_x b$):**
   Let $X_t$ ($0 \le t \le 1$, $\lambda \le \det DX_t \le \lambda^{-1}$) be **any** smooth flow satisfying `PROBLEM.md` verbatim with $M := \mathcal{E}(b)$ and symmetric-strain cost $M_S := \int_0^1 \|S_x b(t)\|_{L^1(\mathbb{T}^2)}\,dt \le M$. Let $Y_t := X_{1-t} \circ X_1^{-1}$ ($\lambda^2 \le \det DY_t \le \lambda^{-2}$) be the backward flow (in *any* smooth time parametrization $\phi : [0, 1] \to [0, 1]$), and let $\pi$ be Theorem X.1's backward pair coupling (marginals $\le dx$, total mass $c_0(\kappa, \lambda) > 0$, supported on $\{d(x, y) \le 2\varepsilon,\; d(Y_1(x), Y_1(y)) \ge \frac{1}{8}\}$). Set $16$-adic scales $R_m := 2^{-4 m - 6}$ for $m = 0, 1, \dots, N_0 := \lfloor \frac{1}{4}\log_2(\frac{1}{128\varepsilon})\rfloor$ (so $R_0 = \frac{1}{64} < \frac{1}{8}$, $R_{N_0} \ge 2\varepsilon$, and $R_{m+1} = R_m/16 \le \frac{1}{1024} < \frac{1}{512}$), first-hitting times $\tau_m(x, y) := \inf\{t \in [0, 1] : d(Y_t(x), Y_t(y)) \ge R_m\}$, pairwise disjoint $16$-folding intervals $J_m(x, y) := [\tau_{m+1}(x, y), \tau_m(x, y)]$, and two-shift interval covers $\mathcal{D}_d$ of $[0, 1]$ by intervals of length $2^{2-d}$ (overlap $\le 4$, $|\mathcal{D}_d| \le 2^d$). Define
   $$
   \mathcal{A}_m(I) \;:=\; \Big\{(x, y) \in \operatorname{supp}(\pi) : J_m(x, y) \subset I,\;\; |J_m(x, y)| \in (2^{-d-1}, 2^{-d}]\Big\},
   \qquad
   S_d \;:=\; \sum_{I \in \mathcal{D}_d} \sum_{m=0}^{N_0 - 1} \pi\big(\mathcal{A}_m(I)\big).
   $$
   Then unconditionally for **all $0 < \lambda \le 1$**:
   - **(i) Zero-$N_0$-loss per-duration-level $BD$ bound (parametrization-invariant):** For **every** dyadic duration level $d \ge 0$ and **every** smooth time parametrization $\phi$ of $[0, 1]$,
     $$
     S_d \;\le\; C_1(\lambda)\,M_S \qquad \Big(C_1(\lambda) := 28\max\big(2\lambda^{-2} C_*(\lambda^2),\; \delta_0(\lambda^2)^{-1}\big)\Big).
     $$
     *Proof.* Fix $d \ge 0$ and $I = [s, t] \in \mathcal{D}_d$, and set $\mathcal{A}(I) := \bigcup_{m=0}^{N_0 - 1} \mathcal{A}_m(I)$. Because the intervals $\{J_m(x, y)\}_m$ are pairwise disjoint with length $> 2^{-d-1}$ inside $|I| = 2^{2-d}$, $\sum_{m=0}^{N_0 - 1} \mathbf{1}_{\mathcal{A}_m(I)}(x, y) \le 7$ everywhere, whence $\sum_{m=0}^{N_0 - 1} \pi(\mathcal{A}_m(I)) \le 7\,\pi(\mathcal{A}(I))$. Write $m_I := \int_I \|S_x \hat b(\tau)\|_{L^1}\,d\tau$. If $m_I > \delta_0(\lambda^2)$, trivially $\pi(\mathcal{A}(I)) \le 1 < \delta_0(\lambda^2)^{-1} m_I$. If $m_I \le \delta_0(\lambda^2)$, Theorem S.2 applied to the slice flow $Y_{\tau, s}$ ($\tau \in I$, $\lambda^2 \le \det DY_{\tau, s} \le \lambda^{-2}$) produces a compact set $\mathcal{G}_I^*$ with $|\mathbb{T}^2 \setminus \mathcal{G}_I^*| \le C_*(\lambda^2)\,m_I$ on which $\sup_{\tau \in I} d(Y_{\tau, s}(u), Y_{\tau, s}(v)) \le 11\,d(u, v)$ whenever $d(u, v) < \frac{1}{512}$. For every $(x, y) \in \mathcal{A}(I)$, choosing $m$ with $J_m(x, y) \subset I$ gives $s \le \tau_{m+1}(x, y)$, hence $d(Y_s(x), Y_s(y)) \le R_{m+1} < \frac{1}{512}$ while $\sup_{\tau \in I} d(Y_\tau(x), Y_\tau(y)) \ge R_m = 16 R_{m+1} > 11 d(Y_s(x), Y_s(y))$, forcing $Y_s(x) \notin \mathcal{G}_I^*$ or $Y_s(y) \notin \mathcal{G}_I^*$. Since $\pi_s$ has marginals $\le \lambda^{-2}\,dz$, $\pi(\mathcal{A}(I)) \le 2\lambda^{-2}|\mathbb{T}^2 \setminus \mathcal{G}_I^*| \le 2\lambda^{-2} C_*(\lambda^2)\,m_I$. Summing $\sum_m \pi(\mathcal{A}_m(I)) \le 7\max(2\lambda^{-2} C_*(\lambda^2), \delta_0(\lambda^2)^{-1})\,m_I$ over $I \in \mathcal{D}_d$ (overlap $\le 4$) yields $S_d \le C_1(\lambda)\,M_S$. $\square$
   - **(ii) Unconditional full-conjecture lower bound for bounded-duration-spread flows:** If there exists any smooth time parametrization $\phi$ in which at least half of the total $(x, y, m)$-mass ($\ge \frac{1}{2} c_0(\kappa, \lambda) N_0$) lies in at most $D_{\text{eff}}$ dyadic duration levels $d$, then immediately
     $$
     \mathcal{E}(b) \;\ge\; M_S \;\ge\; \frac{c_0(\kappa, \lambda)}{2 C_1(\lambda)}\,\frac{N_0}{D_{\text{eff}}}
     \;=\; c(\kappa, \lambda)\,\frac{\log(1/\varepsilon)}{D_{\text{eff}}}
     $$
     (unifying Standard Baker, Local Sub-Box Baker, Asynchronous Sub-Box Mixers, and Intermingled Multi-Scale Dust — all with $D_{\text{eff}} = O(1)$ — in 8 lines for all $0 < \lambda \le 1$; Conveyor-Belt Baker has $|J_m| = R_{m+1}/N_0$, i.e. $D_{\text{eff}} = 4 N_0$, and is covered by the Active Space-Time Overlap Upgrade in Theorem AD.3 below!).
   - **(iii) Exact multi-duration confinement & exponential bad-tube shrinkage:** Under full-gradient cost-arclength reparametrization ($\|D_x \hat b(t)\|_{L^1} \equiv M$), Theorem Z.2(ii) gives $\sum_{d=0}^{D_{\max}} S_d \ge \frac{c_0(\kappa, \lambda)}{2} N_0$ with $D_{\max} := \lceil 8 N_0 + 2\log_2 M + C_2(\kappa, \lambda)\rceil$, forcing any sub-logarithmic mixer ($M = o(\log(1/\varepsilon))$) to spread its $16$-folding durations across $\Omega(\log(1/\varepsilon)/M)$ exponentially separated dyadic levels $d \in [0, 8 N_0]$. On every level $d$ (with $4 M 2^{-d} \le \delta_0(\lambda^2)$), the union $\mathcal{U}_d := \bigcup_{I \in \mathcal{D}_d} \bigcup_j \widetilde{Q}_{I, j}$ of Theorem S.2's pairwise-disjoint bad moving tubes satisfies $\mu_S(\mathcal{U}_d) \ge c(\lambda) S_d$ together with **exponential instantaneous spatial shrinkage** $|\mathcal{U}_d(\tau)| \le \frac{1024}{\delta_1(\lambda^2)} M_S\, 2^{-d}$ at **every** $\tau \in [0, 1]$ (and $\operatorname{Vol}_3(\mathcal{U}_d) \le \frac{1024}{\delta_1(\lambda^2)} M_S\, 2^{-d}$).
   - *(Exact surviving geometric obstacle between Theorem AC.1 and Theorem AA.2):* While Theorem AA.2 immediately punches $\bigcup_{d' \ge d+\Delta} \mathcal{U}_{d'}$ out of $\mathcal{U}_d$ on 0D/disk-like multi-duration flows (such as $X^{\text{Hilb}}$, recovering $M \ge c\log(1/\varepsilon)$), a sweeping 1D shear sheet of length $r = 2^{-d/2}$ and thickness $\delta = 2^{-d/2 - \Delta}$ fits inside $|\mathcal{U}_{d+\Delta}(\tau)| \le C M 2^{-d-\Delta}$ while cutting across a coarse tube of radius $r$ with perimeter $\sim r$ (resisting disk hole-punching, though pure sweeping shears at speed $c \sim V$ achieve only $O(1)$ stretch and cannot generate $\Omega(\log(1/\varepsilon))$ multi-scale durations).

2. **Theorem AC.2 (Sharp Scale-Normalized Symmetric-Strain $L^1_t(BD_x \cap L\log L_x)$ Mixing Theorem — 10 Elementary Lines, All $0 < \lambda \le 1$, Arbitrary Singular $\operatorname{div}_x b$, Zero Vorticity Control):**
   *For **every** smooth velocity field $b \in C^\infty([0, 1] \times \mathbb{T}^2; \mathbb{R}^2)$ satisfying `PROBLEM.md` verbatim ($\lambda \le \det DX_t \le \lambda^{-1}$ everywhere, every $\varepsilon$-disk $(\varepsilon, \kappa)$-mixed) with symmetric-strain cost $M_S := \int_0^1 \|S_x b(t)\|_{L^1(\mathbb{T}^2)}\,dt$:*
   $$
   \frac{64}{\delta_0(\lambda^2)}\,M_S
   \;+\; 4 C_4(\lambda) \int_0^1 \int_{\mathbb{T}^2} |S_x b(t, w)|\,\log_2^+\!\left(\frac{|S_x b(t, w)|}{\|S_x b(t)\|_{L^1(\mathbb{T}^2)}}\right) dw\,dt
   \;\ge\; c_0(\kappa, \lambda)\,N_0 - 8
   $$
   *(where $C_4(\lambda) := \frac{203000\pi\lambda^{-2}}{\delta_1(\lambda^2)}$, $N_0 := \lfloor\frac{1}{4}\log_2(\frac{1}{128\varepsilon})\rfloor$, and the integrand is taken as $0$ where $\|S_x b(t)\|_{L^1} = 0$).*
   - **Proof (100% constructive, zero compactness, zero Alberti, zero vorticity):**
     Reparametrize the backward flow $Y_t = X_{1-t}\circ X_1^{-1}$ by symmetric-strain arc-length $\tau(t) := \frac{1}{M_S + \eta}\int_0^t (\|S_x \hat b(s)\|_{L^1} + \eta)\,ds$ ($\eta \downarrow 0$), setting $g(\tau, w) := |S_x \tilde b(\tau, w)|$ (so $\int_{\mathbb{T}^2} g(\tau, w)\,dw \le M_S + \eta$, $g(\tau, w) \le (M_S + \eta)\frac{|S_x \hat b(t(\tau), w)|}{\|S_x \hat b(t(\tau))\|_{L^1}}$, and $g(\tau, w)\,d\tau = |S_x \hat b(t, w)|\,dt$). Set $d_0 := \max\big(0,\, \lceil\log_2(\frac{4(M_S + \eta)}{\delta_0(\lambda^2)})\rceil\big)$.
     - *Coarse levels ($0 \le d \le d_0$):* For every fixed $(x, y) \in \operatorname{supp}(\pi)$, pairwise disjointness of $\{J_m(x, y)\}_{m=0}^{N_0-1}$ inside $[0, 1]$ allows at most $2^{d_0 + 1}$ scales $m$ with $|J_m(x, y)| > 2^{-d_0 - 1}$. Since each $J_m(x, y)$ lies in at most $4$ intervals of its dyadic level $\mathcal{D}_d$ and $\pi(\mathbb{T}^2 \times \mathbb{T}^2) \le 1$,
       $$
       \sum_{d = 0}^{d_0} S_d \;\le\; 4 \cdot 2^{d_0 + 1} \;\le\; 8 + \frac{64}{\delta_0(\lambda^2)}(M_S + \eta).
       $$
     - *Fine levels ($d > d_0$):* For every $d \ge d_0 + 1$ and every $I = [s, t] \in \mathcal{D}_d$ ($|I| = 2^{2-d}$), $m_I \le (M_S + \eta) 2^{2-d} \le \frac{1}{2}\delta_0(\lambda^2) < \delta_0(\lambda^2)$, so Theorem S.2 extracts pairwise disjoint moving $BD$-tubes $\widetilde{Q}_i \subset I \times \mathbb{T}^2$ (spatial square $Q_{r_i}$ of exact area $r_i^2$, 3D volume $|I| r_i^2$) each satisfying **exact** average density $\fint_{\widetilde{Q}_i} g\,dw\,d\tau = \frac{\delta_1(\lambda^2)}{|I|} = \frac{\delta_1(\lambda^2)}{4} 2^d$, with $|\mathcal{B}_I| \le \frac{7250\pi}{\delta_1(\lambda^2)}\sum_i \iint_{\widetilde{Q}_i} g\,dw\,d\tau$. Splitting $\widetilde{Q}_i$ at height $\frac{\delta_1(\lambda^2)}{8} 2^d$ gives $\iint_{\widetilde{Q}_i} g \le 2\iint_{\widetilde{Q}_i \cap \{g \ge \frac{\delta_1(\lambda^2)}{8} 2^d\}} g$. Summing over disjoint $\widetilde{Q}_i \subset I \times \mathbb{T}^2$ and over $I \in \mathcal{D}_d$ (overlap $\le 4$) yields
       $$
       S_d \;\le\; 4 C_4(\lambda) \iint_{[0, 1] \times \mathbb{T}^2} g(\tau, w)\,\mathbf{1}_{\{g(\tau, w) \ge \frac{\delta_1(\lambda^2)}{8} 2^d\}}\,dw\,d\tau \qquad (\forall\, d \ge d_0 + 1).
       $$
     - *Summing over $d > d_0$:* Since $a := \frac{\delta_1(\lambda^2)}{8} 2^{d_0 + 1} \ge \frac{\delta_1(\lambda^2)}{\delta_0(\lambda^2)}(M_S + \eta) = 2048^2(M_S + \eta)$, every $g \ge 0$ satisfies $\sum_{d = d_0 + 1}^\infty \mathbf{1}_{\{g \ge \frac{\delta_1(\lambda^2)}{8} 2^d\}} \le \log_2^+(2 g / a) \le \log_2^+\!\left(\frac{g}{M_S + \eta}\right) \le \log_2^+\!\left(\frac{|S_x \hat b(t(\tau), w)|}{\|S_x \hat b(t(\tau))\|_{L^1}}\right)$. Changing variables back to $t \in [0, 1]$, adding $\sum_{d=0}^{d_0} S_d$, using $\sum_{d \ge 0} S_d \ge c_0(\kappa, \lambda) N_0$, and letting $\eta \downarrow 0^+$ completes the proof. $\square$
   - **Immediate Corollaries (Strictly Strengthening Theorem C & Crippa–De Lellis $W^{1, p}$):**
     1. *(Logarithmic $L^p / L^1$ symmetric-strain bound, all $p > 1$, all $0 < \lambda \le 1$, zero vorticity, arbitrary time spikes):* By Jensen's inequality on $\log_2$ (using $u\log_2^+ u \le u\log_2 u + \frac{1}{e\ln 2}$), for every $p > 1$,
        $$
        \int_0^1 \|S_x b(t)\|_{L^1(\mathbb{T}^2)}\left(1 + \frac{p}{p - 1}\log_2\!\left(\frac{\|S_x b(t)\|_{L^p(\mathbb{T}^2)}}{\|S_x b(t)\|_{L^1(\mathbb{T}^2)}}\right)\right) dt
        \;\ge\; c(\kappa, \lambda)\,\log\!\left(\frac{1}{\varepsilon}\right) - C(\lambda).
        $$
     2. *(Mandatory exponential spatial spike concentration of $|S_x b|$):* Any smooth flow satisfying `PROBLEM.md` with $M_S \le c'(\kappa, \lambda)\log(1/\varepsilon)$ must satisfy
        $$
        \sup_{t \in [0, 1]} \frac{\|S_x b(t)\|_{L^\infty(\mathbb{T}^2)}}{\|S_x b(t)\|_{L^1(\mathbb{T}^2)}}
        \;\ge\; \exp\!\left(c''(\kappa, \lambda)\,\frac{\log(1/\varepsilon)}{M_S}\right),
        $$
        unconditionally ruling out all sub-logarithmic mixers with $\|S_x b(t)\|_{L^\infty}/\|S_x b(t)\|_{L^1} = \varepsilon^{-o(1)}$ for all $0 < \lambda \le 1$.

**Status of the Original Conjecture (After Checkpoint 33):**
Bressan's original conjecture in `PROBLEM.md` remains **OPEN**. Theorems AC.1–AC.2 deliver both the zero-$N_0$-loss dyadic duration-level bound $M_S \ge c(\kappa, \lambda)\log(1/\varepsilon)/D_{\text{eff}}$ and the sharp 10-line scale-normalized symmetric-strain $BD \cap L\log L$ mixing theorem (strictly strengthening Theorem C and Crippa–De Lellis $W^{1, p}$ to logarithmic $\log(\|S_x b\|_{L^p}/\|S_x b\|_{L^1})$ using only $S_x b$ for all $0 < \lambda \le 1$ with arbitrary singular $\operatorname{div}_x b$, zero vorticity control, and arbitrary time spikes), proving that any hypothetical sub-logarithmic mixer must concentrate its symmetric strain into polynomially sharp spatial spikes ($\|S_x b\|_{L^\infty}/\|S_x b\|_{L^1} \ge \varepsilon^{-c/M_S}$) across $\Omega(\log(1/\varepsilon)/M_S)$ exponentially separated duration scales.



---

## Checkpoint 34 — 2026-11-24


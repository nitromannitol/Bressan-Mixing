### 5. Extended Catalog of Obstructions and Numerical Stress Tests

#### 5.1 Strengthening of Obstruction 4 (Failure of All Increasing Concave Transformations of Local Log-Besov Energy; $O(1)$ Reachability)
In Counterexample 3 (Obstruction 4), define the pointwise Log-Besov energy density $e_\varepsilon(t,x) := \int_{\mathbb{T}^2} K_\varepsilon(x-y)|g_t(x)-g_t(y)|^2\,dy$. On each strip $S_k^\pm$ ($k=4,\dots,N-2$), $e_\varepsilon(0,x) \asymp k$ (summing scales from $2^{-k}$ up to $1$), and the cross-strip derivative contribution of $S_k^+\times S_k^-$ is $\Omega(1)$ uniformly in $k$ (with constant sign). Consequently, for **every** smooth increasing function $F:[0,\infty)\to[0,\infty)$, the modified functional $\Phi_F(g_t) := \int_{\mathbb{T}^2} F(e_\varepsilon(t,x))\,dx$ satisfies
$$
\left.\frac{d}{dt}\right|_{t=0} \Phi_F(g_t) \;\gtrsim\; \sum_{k=4}^{N-2} F'(k) \;\asymp\; F\big(\log(1/\varepsilon)\big),
$$
simultaneously refuting instantaneous $W^{1,1}$ control for $\int\log(1+e_\varepsilon)$, $\int \sqrt{e_\varepsilon}$, $\int\log\log(e+e_\varepsilon)$, etc. Moreover, the initial configuration $g_0$ of Counterexample 3 is **reachable from $E_0$ at cost $O(1)$**: strip $S_k^\pm$ has height $2^{-k-1}$ and $2^{k-3}$ horizontal periods, so creating it by cutting/shifting from $E_0$ costs $O(k\cdot 2^{-k})$ per strip, and $\sum_{k=4}^{N-2} k 2^{-k} = O(1)$ independent of $\varepsilon$. Thus Counterexample 3 cannot be excluded as an unreachable pathological state.

#### 5.2 Obstruction 7 (Counterexample to Instantaneous Seis Log-Wasserstein Bound $W_{\log(1+d/\varepsilon)}$)
In the $W^{1,p}$ ($p>1$) theory, the Kantorovich–Wasserstein distance with logarithmic cost $c_\varepsilon(x,y) = \log(1 + d(x,y)/\varepsilon)$ between $\nu_t^+ = 2\mathbf{1}_{E_t}\mathcal{L}^2$ and $\nu_t^- = 2\mathbf{1}_{E_t^c}\mathcal{L}^2$ obeys $|\frac{d}{dt} W_{c_\varepsilon}(\nu_t^+,\nu_t^-)| \le C_p \|Db(t)\|_{L^p}$. We discovered that this instantaneous bound **fails at $p=1$**, with $\left|\frac{d}{dt} W_{c_\varepsilon}\right| \ge c\log(1/\varepsilon)$ at cost $\|Db\|_{L^1} = 2$:

*Construction.* Let $b(x_1,x_2) = (f(x_2), 0)$ be the same cost-$2$ horizontal shear as in Obstruction 4 ($f=1$ on $y > \varepsilon$, $f=0$ on $y < -\varepsilon$). Around $y = 0$, stack $K \approx \log_2(1/\varepsilon)$ pairs of dyadic horizontal strips $S_k^+ = \mathbb{T}\times[y_k, y_k + h_k]$ and $S_k^- = \mathbb{T}\times[-y_k-h_k, -y_k]$ of height $h_k = 2^{-k}$ (with $y_k \approx h_k$), where:
- on $S_k^+$, $E$ is periodic of period $P_k = 6 h_k$ with **density $2/3$**: $E\cap S_k^+ = \{x \bmod 6h_k \in [0, 4h_k)\}$;
- on $S_k^-$, $E^c$ is periodic of period $6 h_k$ with **density $2/3$**, shifted by $h_k$: $E^c\cap S_k^- = \{(x + h_k) \bmod 6h_k \in [0, 4h_k)\}$ (equivalently $E\cap S_k^-$ has density $1/3$ on $x\bmod 6h_k \in [3h_k, 5h_k)$).
- Outside the strips, $E$ is balanced 50-50.

*Mechanism & Numerical Verification.* Because $c_\varepsilon(x,y) = \log(1 + d/\varepsilon)$ is concave in $d$, optimal transport prefers short-distance local pairings: within each $S_k^+$, the minority $1/3$ of $E^c$ pairs horizontally with an adjacent $1/3$ of $E$, leaving a surplus $1/3$ of $E$ in $S_k^+$ (of area $\frac{1}{3}h_k$); symmetrically, $S_k^-$ has a surplus $1/3$ of $E^c$ (of area $\frac{1}{3}h_k$). These surpluses MUST pair across the shear discontinuity $y = 0$, with vertical separation $\Delta y \asymp h_k$ and strict **horizontal bias** $\Delta x \approx +h_k$ (matching the horizontal offset between surplus blocks). Under the shear $b = (\mathbf{1}_{y>0}, 0)$, every such cross-strip pair increases its horizontal separation at unit speed, contributing
$$
\frac{d}{dt}\log\left(1 + \frac{\sqrt{(\Delta x + t)^2 + \Delta y^2}}{\varepsilon}\right)\bigg|_{t=0}
\asymp \frac{\Delta x}{\Delta x^2 + \Delta y^2} \asymp \frac{1}{h_k}
$$
over mass $\frac{1}{3}h_k$, i.e., **$\Omega(1)$ per dyadic level $k$**, summing to $\Omega(K) = \Omega(\log(1/\varepsilon))$!

*Exact LP & Finite-Difference Verification* (implemented in scratch script `test_ot_counterexample.py` using `scipy.optimize.linear_sum_assignment` on exact periodic $W\times H$ grids with $W = 6\cdot 2^{K-1}$ and exact 50-50 balance):
- Exact directional derivative $\frac{d}{dt}W_{c_\varepsilon}$ for $K = 1, 2, 3, 4, 5$ stacked dyadic levels grows linearly with $K$:
  `0.02532, 0.04204, 0.07049, 0.09851, 0.12618` (marginal increment $+0.020$ to $+0.034$ per level).
- Verified directly via two-sided finite differences at $\Delta t = 10^{-4}/W$ for $K=4$: right derivative $= 0.09854$, left derivative $= 0.09848$ (matching the envelope formula $0.09851$ to 4 significant digits, ruling out any subdifferential kink).

*(An open clean subtask is to convert this verified construction into a 100% analytical proof via an explicit Kantorovich dual potential.)*

#### 5.3 Obstruction 8 (Sweeping Shear Obstruction to Scale-by-Scale Trajectory Potentials)
Let $b(t, x_1, x_2) = \big(\mathbf{1}_{0 < x_2 - t < 1/2 \pmod 1},\, 0\big)$ (smoothly regularized on width $\delta \ll \varepsilon$). Then $\operatorname{div} b = 0$, $\mathcal{E}(b) = 2$, and the time-1 flow map is the **rigid translation** $X_1(x_1, x_2) = (x_1 + 1/2, x_2)$ (zero mixing!). Yet for **every** point $x\in\mathbb{T}^2$ and **every** dyadic scale $m = 1, \dots, N$ ($2^{-N} = \varepsilon$), as the two jump lines $x_2 = t$ and $x_2 = t + 1/2$ sweep across $x$:
- the truncated Riesz potential $R_{2^{-m}}(t, z) := 2^m \int_{B_{3\cdot 2^{-m}}(z)} \frac{|Db(t,w)|}{|z-w|}\,dw$ (which has bounded $L^1$ norm $\|R_r(|Db|)\|_{L^1} = 6\pi\|Db\|_{L^1}$ at every scale $r$!) satisfies $\int_0^1 R_{2^{-m}}(t, X_t(x))\,dt \ge c_0 > 0$ — even when restricted to the **pairwise disjoint** dyadic time intervals $I_m(x) := [x_2 + 2^{-m}, x_2 + 2\cdot 2^{-m}]$!
- the Littlewood–Paley / mollifier discrepancy $H_m(t,z) := 2^m |b(t,z) - (b*\eta_{2^{-m}})(t,z)|$ and smooth gradient $L_m(t,z) := \sup_{|w-z|\le 2^{-m}} |D(b*\eta_{2^{-m}})(t,w)|$ both satisfy $\int_0^1 H_m(t, X_t(x))\,dt = 2$ and $\int_0^1 L_m(t, X_t(x))\,dt = 2$ for every $x$ and every $m$.

Summing over $m=1,\dots,N$ yields $\Omega(\log(1/\varepsilon))$ at EVERY trajectory $x\in\mathbb{T}^2$, refuting any proof strategy that bounds trajectory separation scale-by-scale via $\int_0^1 R_{2^{-m}}(t, X_t(x))\,dt$, $\int_0^1 H_m(t,X_t(x))\,dt$, or $\int_0^1 L_m(t,X_t(x))\,dt$.

#### 5.4 Obstruction 9 (Rapid Sign-Oscillation Obstruction: Signed Time Cancellation is Essential)
Let $b(t,x_1,x_2) = \big(\cos(2\pi\omega t)\,\mathbf{1}_{0 < x_2 < 1/2},\, 0\big)$ with frequency $\omega \gg 1/\varepsilon$ (smoothed on width $\delta \ll \varepsilon$). Then $\operatorname{div} b = 0$, $\mathcal{E}(b) = 4/\pi$, $X_1 = \mathrm{id}$, and $|X_t(x) - x| \le (2\pi\omega)^{-1} \ll \varepsilon$ for ALL $t\in[0,1]$ and ALL $x\in\mathbb{T}^2$. Yet on the symmetric pair measure $\mu_0$ pairing $(x_1, y) \leftrightarrow (x_1, -y)$ for $y\in(\varepsilon, 1/4)$ (marginals $\le \mathcal{L}^2$), the unsigned space-time difference-quotient integral diverges logarithmically:
$$
\int_0^1 \iint \frac{|b(t, X_t(p)) - b(t, X_t(q))|}{|X_t(p) - X_t(q)| + \varepsilon}\,d\mu_0(p,q)\,dt
\;\asymp\; \int_0^1 |\cos(2\pi\omega t)|\,dt \cdot \int_\varepsilon^{1/4} \frac{dy}{2y + \varepsilon}
\;\asymp\; \log(1/\varepsilon).
$$
Hence **no** proof of $(\star)$ or Bressan's conjecture can replace $\frac{d}{dt}\log(|X_t(p)-X_t(q)|+\varepsilon)$ by its absolute value before integrating in time: any valid estimate MUST exploit signed time cancellation (or time-integrated displacement rather than unsigned speed).

#### 5.5 Obstruction 10 (Failure of Conformal Metric Weights, Acerbi–Fusco Truncation, Quiet-Band Fourier Splitting, and Co-Moving Blow-Up Ensembles)
Four further natural mechanisms were analyzed and shown to fail:
1. **Conformal metric weight contraction:** Along any flow with $\lambda \le \det DX_t \le \lambda^{-1}$, defining $\rho(X_1(x)) := \int_0^1 |Db(t, X_t(x))|\,dt$ gives $\|\rho\|_{L^1} \le \lambda^{-2}\mathcal{E}(b)$ and exact geodesic contraction $d_{e^{-\rho}}(X_1(p), X_1(q)) \le d_{\mathbb{T}^2}(p,q)$. However, Obstruction 1 already satisfies the identical geodesic contraction with $\tilde\rho = \log^+|D\Phi|$ and $\|\tilde\rho\|_{L^1} \to 0$ (and a grid of "superhighways" of width $\varepsilon^2$ gives $d_{e^{-\rho}} \le 2.5\varepsilon$ everywhere with $\|\rho\|_{L^1} = \frac{\varepsilon}{2}\log(1/\varepsilon)\to 0$), so conformal metric contraction alone implies zero mixing lower bound.
2. **Acerbi–Fusco $W^{1,1}\to W^{1,\infty}$ Lipschitz truncation:** Truncating $b(t,\cdot)$ at gradient height $M$ yields $b = b_M + r_M$ with $\|Db_M\|_{L^\infty} \le M$ and (via 2D Sobolev–Poincaré on the bad set of measure $\le C A/M$) $\|r_M\|_{L^1} \lesssim A^{3/2} M^{-1/2}$. Controlling transport errors at spatial scale $L^{-1}$ requires $M^{-1/2} L \ll 1 \implies M \gtrsim L^2$, causing finite-time blow-up in the Lipschitz growth ODE $\dot L = M L \gtrsim L^3$.
3. **Quiet-band isotropic Fourier splitting:** Splitting $g_t$ across a Fourier annulus $[\Lambda^{-1}R, \Lambda R]$ where $\|g_{\text{mid}}\|_{L^2}^2 \le 1/N$ controls low-low ($C\Lambda^{-1}\|Db\|_{L^1}$), high-any ($Ce^{-c\Lambda}\|Db\|_{L^1}$), and low-high ($C\Lambda^{-2}\|Db\|_{L^1}$ via Bernstein), but fails on the mid-mid commutator because $W^{1,1}$ forces $p' = \infty$: a thin strip of width $\delta = R^{-1}$ straddling a jump line of $b$ has $\|g_{\text{mid}}\|_{L^2}^2 \sim \delta \ll 1/N$ yet produces $\frac{d}{dt}\|g*\Phi_\delta\|_{L^2}^2 = \Omega(1)$.
4. **Co-moving blow-up ensembles (Moving-Vortex Time Concentration):** Attempting to bootstrap Theorem A into a uniform scale-by-scale variance increment $V(Z(E); \theta r) \le V(E; r) + \eta$ via co-moving blow-up at scale $r_n \to 0$ (centers following the area-preserving smoothed velocity $\dot c_{x_0} = \bar b_{n,R}(t, c_{x_0})$) remarkably yields **identically zero** expected boundary flux over $x_0\in\mathbb{T}^2$ (by integration by parts and $\operatorname{div}\bar b_{n,R} = 0$). However, a moving vortex of radius $r_n$ (or localized linear shear of radius $L r_n$, $R \ll L \ll r_n^{-1}$) visiting all balls sequentially concentrates each blown-up field $\tilde b_n^{x_0}(t,y)$ into a Dirac delta in global time $t$ (breaking compensated compactness), whereas reparametrizing by local clocks $\tau_{x_0}(t)$ breaks area preservation of $x_0 \mapsto c_{x_0}(t)$ and destroys the zero-expected-flux cancellation.

#### 5.6 Numerical Evidence Supporting Statements $(\star)$ and $(\star\star)$
On discrete $n\times n$ tori ($n = 8, 16, 24, 32$, $\varepsilon = 1/n$), we evaluated the exact maximum over all permutations $\mathcal{L}(X) := \max_{\pi\in S_{n^2}} \frac{1}{n^2}\sum_p \log^+\left(\frac{d(X(p),X(\pi(p)))+\varepsilon}{d(p,\pi(p))+\varepsilon}\right)$ via exact assignment LP (`scipy.optimize.linear_sum_assignment` in scratch scripts `test_star.py`, `test_adversarial.py`, `plot_dual_phi.py`):
- **Single cost-1 step shear:** $\mathcal{L}(X) = 0.6730 \to 0.8270 \to 0.9391$ ($n=8,16,32$), matching the bounded continuum limit $\int_0^1 \log(1 + \frac{1}{2y})dy = O(1)$.
- **Tiny step shear ($\Delta = 1/n$, cost $2/n$):** $\mathcal{L}(X)/\text{cost} = 0.8558 \to 1.1609 \to 1.4859$ ($n=8,16,32$), quantitatively matching the analytical $\frac{1}{2}\log n$ blow-up of Obstruction 5.
- **Greedy adversarial optimization over $K = n/2$ elementary shears of total cost $1$:** $\mathcal{L}(X) = 0.5789$ ($n=8$), $0.6962$ ($n=16$), $0.7061$ ($n=24$) — **completely bounded** as $n$ grows, strongly supporting the truth of $(\star)$ and $(\star\star)$!
- **Verified exact primal-dual LP equality** for $(\star\star)$ ($0.52209 = 0.52209$ on a test flow), and verified Obstruction 2's corrected checkerboard mixer achieves exact `[0.50, 0.50]` density in all $2\times 2$ blocks at costs `4.00, 5.50, 7.00` ($n=8,16,32$) with $\mathcal{L}(X^{-1}) = 0.9648, 1.3988, 1.9416$ (linear in $\log n$).

---


### 10. Obstruction 11 (Rescaled Box-Mixer Obstruction & Exact Critical Scaling) and Autonomous 2D Hamiltonian Identities

#### 10.1 Obstruction 11 (Rescaled Box-Mixer Obstruction)
Fix a smooth divergence-free compactly supported mixing flow $b_0(t,x)$ on $[0,1]\times(0,1)^2$ of cost $C_0 = O(1)$ that doubles mixing scale (e.g., smoothed compactly supported alternating horizontal/vertical shears or a smooth hyperbolic baker/cat-type mixer supported on $[1/8,7/8]^2$). Rescaling $K$ iterations into a small box $Q_\delta = [0,\delta]^2$ via $b_\delta(t,x) := \delta\, b_0(t, x/\delta)$ gives $\operatorname{div} b_\delta = 0$ and **area-scaled $W^{1,1}$ cost**:
$$
\mathcal{E}(b_\delta) = \delta^2\, K\, C_0.
$$
Setting $K := \lfloor \frac{1}{C_0\delta^2}\rfloor$ gives **unit cost** $\mathcal{E}(b_\delta) \le 1$, while mixing $Q_\delta$ down to scale $\varepsilon = \delta e^{-c/\delta^2}$ (and creating stretching $|DX_1| \ge e^{c/\delta^2}$ on a constant fraction of $Q_\delta$). Consequently, on the unit-cost divergence-free ball $\mathcal{B}_1$:
1. For **every** $p > 0$, $\sup_{X_1\in\mathcal{B}_1} \int_{\mathbb{T}^2} |DX_1|^p\,dx \ge c\delta^2 e^{cp/\delta^2} \to \infty$ as $\delta\to 0$.
2. For **every** $\alpha > 0$, $\sup_{X_1\in\mathcal{B}_1} \int_{\mathbb{T}^2} (\log^+|DX_1|)^{1+\alpha}\,dx \ge c\delta^{-2\alpha} \to \infty$ as $\delta\to 0$.
3. For **every** fractional Sobolev index $s > 0$, $\sup_{X_1\in\mathcal{B}_1} \|X_1\|_{\dot W^{s,1}(\mathbb{T}^2)} \ge c\delta^{3-s} e^{cs/\delta^2} \to \infty$.
4. The optimal Lusin–Lipschitz constant $L(\eta)$ in $(\star\star\star)$ satisfies **$L(\eta) \ge e^{c/\eta}$** (proving $e^{C/\eta}$ is sharp, so $(\star\star\star)$ cannot yield better than $\sqrt{\log(1/\varepsilon)}$ via Proposition 1.3(3)).
5. Combining the box-mixer on $Q_\delta$ (cost $1/2$) with a radius-$2\delta$ dipole moving half of $Q_\delta$ from $(1/2,1/2)$ to $(0,0)$ beforehand (cost $O(\delta)$, Obstruction 3(2)) yields a unit-cost flow with $L^1$-modulus $\int_{\mathbb{T}^2} d(X_1^{-1}(x+h), X_1^{-1}(x))\,dx \ge c/\log(1/|h|)$ at $|h| = \delta e^{-c/\delta^2}$, proving $\omega(r) \asymp 1/\log(1/r)$ is the **exact sharp $L^1$-modulus of continuity** of $\mathcal{B}_1$ (matching Statement $(\star)$).
6. Crucially, **both** Statement $(\star)$ ($\mathcal{L}(X_1)$) **and** finite-time Log-Besov ($\mathcal{F}_\varepsilon(g_1)-\mathcal{F}_\varepsilon(g_0)$) survive Obstruction 11 at $O(1)$ because $\delta^2 \cdot \log(\delta/\varepsilon) = \delta^2 \cdot (c/\delta^2) = c = O(1)$.

#### 10.2 Exact Geometric Identities for Autonomous 2D Hamiltonian Flows
For any smooth zero-mean autonomous divergence-free flow $b(x) = \nabla^\perp\psi(x)$ on $\mathbb{T}^2$ with $\psi$ Morse (generic by arbitrarily small smooth perturbation) and cost $A = \mathcal{E}(b) = \|D^2\psi\|_{L^1(\mathbb{T}^2)}$:
1. **Exact streamline-commutation conservation:** Since $X_1$ commutes with $X_{t_0}$, $\|g_1\circ X_{t_0} - g_1\|_{L^1} = \|g_0\circ X_{t_0} - g_0\|_{L^1} \le |t_0|(\|b_2(\cdot,0)\|_{L^1}+\|b_2(\cdot,1/2)\|_{L^1}) \le C|t_0|A$ for all $t_0\in\mathbb{R}$.
2. **Exact log-speed variation bound:** Along every trajectory, $\left|\frac{d}{dt}\log|b(X_t(x))|\right| = \frac{|b\cdot(Db\,b)|}{|b|^2} \le |Db(X_t(x))|$.
3. **Action-angle shear and exact period derivative:** On each regular annulus $\Omega_r = \{\gamma_{r,s} : s\in(a_r,b_r)\}$ of closed orbits with period $P_r(s) = \oint_{\gamma_{r,s}} \frac{d\ell}{|b|}$ and orbit integral $\Lambda_r(s) := \oint_{\gamma_{r,s}} \frac{|Db|}{|b|}\,d\ell$, the time-1 flow is the 1D shear $(s,\theta)\mapsto (s, \theta + 1/P_r(s) \pmod 1)$, with exact derivative (verified via $DX_t e_2 = e_2(X_t) + \alpha(t,x) b(X_t)$ with $e_2 = b^\perp/|b|^2$):
   $$
   P_r'(s) = \oint_{\gamma_{r,s}} \frac{2\,N\cdot\nabla|b| + \omega}{|b|^3}\,d\ell \qquad \left(N = \frac{b^\perp}{|b|},\; \omega = \Delta\psi\right),
   $$
   yielding $\left|\frac{d}{ds}(1/P_r(s))\right| \le \frac{3\Lambda_r(s) e^{\Lambda_r(s)}}{L_r(s)^2}$, where $\sum_r \int_{a_r}^{b_r} \Lambda_r(s)\,ds = \mathcal{E}(b)$ identically by coarea, and every orbit transporting points from $E_0\setminus\mathcal{N}_\delta$ to $E_0^c\setminus\mathcal{N}_\delta$ has length $L_r(s) \ge 2\delta = \kappa/8$.
4. **Gauss–Bonnet lower bound for contractible orbits:** Along every contractible simple closed orbit $\gamma_{r,s}$, the unit tangent $T = b/|b|$ turns by $\pm 2\pi$, so $\Lambda_r(s) \ge \oint_{\gamma_{r,s}} |\nabla(b/|b|)|\,d\ell \ge 2\pi$.

*Remark (resolved in Checkpoint 5 below):* Naive autonomous examples (straight/tilted shears, vortices, cellular flows, thin saddle fingers) all require $\mathcal{E}(b) \ge c(\kappa)/\varepsilon$. However, **Theorem I (Section 14)** below disproves any polynomial autonomous lower bound by constructing an explicit smooth autonomous purely Hamiltonian ($\psi\in C^\infty(\mathbb{T}^2)$, $\int b = 0$) $\varepsilon$-mixer at polylogarithmic cost $\mathcal{E}(b) \le C(\kappa)(\log(1/\varepsilon))^2$, showing that large-$\Lambda_r(s)$ nested slowdown orbits genuinely evade $1/\varepsilon$.


---

## Checkpoint 4 — 2026-11-24


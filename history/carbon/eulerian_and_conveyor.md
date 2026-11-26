# Eulerian Multiscale Commutator, Phase-Shifted Dyadic Stripes, and Conveyor-Belt Refill Cost

Working note, 2026-11-23 UTC (Carbon High). Hypotheses as in [README.md, lines 5–11](../../README.md#L5-L11).

## 1. Coupling-free Eulerian logarithmic chordal energy

For $f_t := \mathbf{1}_{X_t(A)} \in \{0,1\}$, note $|f_t(x+h)-f_t(x)| \equiv (f_t(x+h)-f_t(x))^2$. Fix a radial smooth bump $\rho\ge 0$ supported in $[1/2,1]$ with $\int_{\mathbb{R}^2}\rho(|z|)\,dz = 1$, set $\rho_r(h) := r^{-2}\rho(|h|/r)$, and define
\[
D_t^\rho(r) := \int_{\mathbb{T}^2}\int_{\mathbb{R}^2} \rho_r(h)\,(f_t(x+h)-f_t(x))^2\,dh\,dx, \qquad
\mathcal{E}_\varepsilon(f_t) := \int_{4\varepsilon}^{1/4} D_t^\rho(r)\,\frac{dr}{r}.
\]

**Boundary values at $t=0$ and $t=1$:**
1. At $t=0$ ($A=\{0\le x_2\le 1/2\}$): $\int_{\mathbb{T}^2}(f_0(x+h)-f_0(x))^2\,dx = 2|h_2|$ for $|h_2|\le 1/2$, so $D_0^\rho(r)\le 2r$ and
   \[
   \mathcal{E}_\varepsilon(f_0) \le \int_{4\varepsilon}^{1/4} 2\,dr < \frac{1}{2}.
   \]
2. At $t=1$ ($\varepsilon$-mixing in every ball $B(z,\varepsilon)$ with parameter $\kappa\in(0,1/2)$): for every $r\in[4\varepsilon,1/4]$ and every $x\in\mathbb{T}^2$, averaging $B(z,\varepsilon)\subset B(x,r/2)$ or $B(x,r)\setminus B(x,r/2)$ shows the annulus $A(x;r/2,r)$ has $X_1(A)$-density bounded away from $0$ and $1$ by $c_1\kappa$, hence $D_1^\rho(r) \ge c_2\kappa$ for all $r\in[4\varepsilon,1/4]$ (independent of $\kappa'$! Or using $|X_1(A)|\ge \kappa'/2$, $D_1^\rho(r)\ge c_2\kappa\kappa'$), giving
   \[
   \mathcal{E}_\varepsilon(f_1) \ge c_2\kappa \log\!\left(\frac{1}{16\varepsilon}\right). \tag{1.1}
   \]

**Exact time derivative along $\partial_t f_t + b\cdot\nabla f_t = 0$:**
Using $b(x+h)\cdot\nabla_x f(x+h)-b(x)\cdot\nabla_x f(x) = b(x)\cdot\nabla_x(f(x+h)-f(x)) + (b(x+h)-b(x))\cdot\nabla_h(f(x+h)-f(x))$ and integrating by parts in $x$ and $h$,
\[
\frac{d}{dt}D_t^\rho(r) = \int_{\mathbb{T}^2}\int_{\mathbb{R}^2}
\Big[\nabla_h\rho_r(h)\cdot(b(x+h)-b(x)) + \rho_r(h)(\mathrm{div}\,b(x)+\mathrm{div}\,b(x+h))\Big]
(f_t(x+h)-f_t(x))^2\,dh\,dx. \tag{1.2}
\]
When $\mathrm{div}\,b = 0$, integrating $\nabla_h\rho_r(h)\,\frac{dr}{r}$ over $r\in[4\varepsilon,1/4]$ gives the kernel
\[
K_\varepsilon(h) := \int_{4\varepsilon}^{1/4} \nabla_h\rho_r(h)\,\frac{dr}{r}
= \frac{h}{|h|^4}\int_{4|h|}^{|h|/(4\varepsilon)} u^2\rho'(u)\,du,
\]
which for $4\varepsilon \le |h| \le 1/8$ equals the exact 2D Calderón–Zygmund kernel $K_\varepsilon(h) = -\frac{1}{\pi}\frac{h}{|h|^4}$ (since $\int_{1/2}^1 u^2\rho'(u)\,du = -2\int_{1/2}^1 u\rho(u)\,du = -1/\pi$). Note $\int_{\mathbb{S}^1} \hat h_i \hat h_j\,d\hat h = \pi\delta_{ij}$, so $\int_{\mathbb{S}^1} (K_\varepsilon\cdot(\nabla b\cdot h))\,d\hat h = -\mathrm{div}\,b = 0$.

---

## 2. Explicit phase-shifted dyadic stripes: instantaneous $\log(1/\varepsilon)$ blowup vs finite-time $\tau\log(1/\tau)$ saturation

Even without any coupling choice, $\mathcal{E}_\varepsilon(f_t)$ exhibits the exact same multiscale shear amplification instantaneously and self-cancellation over finite time:

Construct $E\subset\mathbb{T}^2$ ($|E|=1/2$) on dyadic strips $U_k^+ := \mathbb{T}\times[2^{-k-1},2^{-k})$ and $U_k^- := \mathbb{T}\times(-2^{-k},-2^{-k-1}]$ for $k=4,\dots,K-3$ ($2^{-K}=\varepsilon$):
- On $U_k^+$: $f_0(x_1,x_2) = \mathbf{1}_{\{\{2^k x_1\} \in [0,1/2)\}}$.
- On $U_k^-$: $f_0(x_1,x_2) = \mathbf{1}_{\{\{2^k x_1 + 1/4\} \in [0,1/2)\}}$ (quarter-period shift!).
- Outside $\bigcup_k (U_k^+\cup U_k^-)$: $f_0 = 1/2$-area vertical strip.

Apply the divergence-free shear $b(x_1,x_2) = (\mathbf{1}_{0<x_2<1/2},0)$ (smoothed at $\eta\ll\varepsilon$, $\|\nabla b\|_{L^1}=2$).
1. **Orthogonality across scales:** For $k\neq k'$, $\int_0^1 f_{U_k^+}(x_1+h_1) f_{U_{k'}^-}(x_1)\,dx_1 = 1/4$ is independent of $h_1$, so its integral against the odd kernel $K_\varepsilon(h)_1 = -\frac{h_1}{\pi(h_1^2+h_2^2)^2}$ is **identically zero**.
2. **Diagonal contribution ($k=k'$):** On $x_2\in U_k^-$ and $x_2+h_2\in U_k^+$ ($h_2\asymp 2^{-k}$),
   \[
   g_{k,t}(h_1) := \int_0^1 (f_{U_k^+}(x_1-t+h_1) - f_{U_k^-}(x_1))^2\,dx_1
   = \frac{1}{2} - \frac{4}{\pi^2}\sum_{m\text{ odd}\ge 1} \frac{(-1)^{(m-1)/2}}{m^2}\sin\!\big(2\pi m 2^k(h_1-t)\big).
   \]
   Integrating $-h_1/(\pi(h_1^2+h_2^2)^2)$ in $h_1\in\mathbb{R}$ via $\int_{\mathbb{R}}\frac{h_1\sin(\omega h_1)}{(h_1^2+h_2^2)^2}\,dh_1 = \frac{\pi\omega}{2h_2}e^{-\omega h_2}$ yields at $t=0$:
   \[
   \left.\frac{d}{dt}\mathcal{E}_\varepsilon(f_t)\right|_{t=0}
   = \sum_{k=4}^{K-3} c_*\,\cos(0) + O(1) \ \ge\ c_0 \log(1/\varepsilon)\,\|\nabla b\|_{L^1(\mathbb{T}^2)} \qquad (c_*>0). \tag{2.1}
   \]
3. **Finite-time oscillation saturation on $[0,\tau]$:** At time $t$, scale $k$ oscillates as $c_*\cos(2\pi 2^k t)$! Integrating in $t\in[0,\tau]$ gives $\frac{c_*}{2\pi 2^k}\sin(2\pi 2^k\tau) \le c_*\min(\tau, 2^{-k})$, so summing over $k$ yields
   \[
   |\mathcal{E}_\varepsilon(f_\tau) - \mathcal{E}_\varepsilon(f_0)| \le C\tau\left(1 + \log\frac{1}{\max(\tau,\varepsilon)}\right). \tag{2.2}
   \]

---

## 3. Why a physical conveyor belt cannot cheaply refill micro-impulses

In abstract scale space $r_k = 2^{-k}$, a single shear of jump $\tau = \varepsilon$ (cost $2\varepsilon$) advances the stationary profile $m_k = 2\cdot 2^{-k}$ by fraction $\varepsilon / 2^{-k}$ at every scale $k=2,\dots,K$ simultaneously, creating scale-flux $2\varepsilon$ across every dyadic cut at cost $2\varepsilon$. Repeating $1/(4\varepsilon)$ times *would* move mass $1/2$ from scale $\varepsilon$ to scale $1/2$ at $O(1)$ total cost **if** re-indexing or refilling the conveyor belt were free.

In $\mathbb{T}^2$, however:
1. After one horizontal shear $T_\varepsilon$, pairs $(u_1,u_2), (u_1-2u_2,-u_2)$ have $\Delta x_1 = 2u_2+\varepsilon$ while $\Delta x_2 = 2u_2$ is unchanged; iterating $T_\varepsilon$ $N$ times just gives $T_{N\varepsilon}$, whose gain is $(N\varepsilon)\log(1/(N\varepsilon)) = O(1)$ at $N\varepsilon\asymp 1$.
2. To restore $\Delta x_2 \approx \Delta x_1$ at the active sheet, points must move outward in $x_2$ by $\pm\varepsilon/2$ while fresh unmixed fluid of area $\varepsilon$ refills $\{|x_2|<\varepsilon/2\}$. Injecting area $\varepsilon$ across the $O(1)$-width belt via $m$ fingers of width $w$ ($mw \le 1/2$) requires finger displacement $\frac{\varepsilon}{mw}$ across $2m$ walls of length $\asymp 1$ plus horizontal redistribution $1/m$, costing per $\varepsilon$-refill:
   \[
   \mathrm{Cost}_{\mathrm{refill}} \gtrsim m\cdot\frac{\varepsilon}{mw} + \frac{1}{m} = \frac{\varepsilon}{w} + \frac{1}{m} \ge \frac{\varepsilon}{w} + 2w \ge 2\sqrt{2\varepsilon},
   \]
   so $1/\varepsilon$ refills cost $\gtrsim \varepsilon^{-1/2} \to +\infty$.

This isolates the central dichotomy for resolving Bressan's conjecture:
- **For re-coupled / Eulerian functionals** ($D_\delta(X_t E)$ or $\mathcal{E}_\varepsilon(f_t)$), micro-steps $\tau_j\ll 1$ *can* beat $O(\tau_j)$ per step unless the preparation cost of re-phasing is tracked across steps.
- **For a fixed Lagrangian coupling $\pi_t = (Y_t\times Y_t)_\#\pi_1$** (Astra's [pair-scales.md](../astra/pair-scales.md)), particles *cannot* be re-paired at intermediate times! Every pair $(x,y)$ has a single trajectory $(Y_t(x),Y_t(y))$ whose distance crosses each dyadic annulus $[r_j,2r_j)$ on a set of times where $W_t$ charges $|\nabla b|$.

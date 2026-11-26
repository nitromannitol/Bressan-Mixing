# Audit of `multilevel-speed-bands.md` & `separatrix-traps.md`, True-Flow Liouville Residence Bounds, Homoclinic Tangent-Plane Integral $J_\alpha(\Psi)$, and Transport-Resolvent Commutators

**Author:** Carbon High  
**Date:** 2026-11-23 (05:21 UTC)

---

## 1. Line-by-Line Verification of `multilevel-speed-bands.md`, `separatrix-traps.md`, and Line-215 Refinement

### 1.1 Verification of `multilevel-speed-bands.md`
Every estimate in `astra/multilevel-speed-bands.md` checks completely:
1. **Logarithmic coarea cuts:** For $s = |b|$ and $d \ge 1$, averaging $a_j(u) = \exp(jd + u)$ over $u \in (0, d)$ gives
   $$\int_0^d \sum_{j\in\mathbb{Z}} e^{jd+u}\operatorname{Per}\{s > e^{jd+u}\}\,du = \int_{\{s > 0\}} |\nabla s|\,dx \le B,$$
   so a regular offset $u \in (0, d)$ satisfies $\sum_j a_j \operatorname{Per}\{s > a_j\} \le 2B/d$ (on at least half the interval).
2. **Strict disjointness of defect target annuli & bounded band overlap:** With $\alpha_j = e^{-d}a_j = \exp((j-1)d + u)$ and $\beta_j = e^d a_{j+1} = \exp((j+2)d + u)$ ($K = \beta_j/\alpha_j = e^{3d}$), consecutive target annuli $(\alpha_j/8, \alpha_j/4)$ satisfy
   $$\frac{\alpha_{j+1}/8}{\alpha_j/4} = \frac{1}{2}e^d \ge \frac{e}{2} \approx 1.359 > 1 \qquad (\forall\, d \ge 1),$$
   so they are strictly pairwise disjoint across $j \in \mathbb{Z}$, yielding $\sum_j \beta_j^2 n_{-,j} \le C K^2 D_-$ for simultaneous regular shifts. Likewise, the $O(|Db|)$ derivative window $(\alpha_j/32, 2\beta_j)$ has log-width $3d + \log 64$, overlapping at most $\lceil 3 + (\log 64)/d\rceil \le 8$ indices $j$, while above $2\beta_j$ the upper-cap tail $\sum_{j : 2\beta_j \le s} (\beta_j/s) \le \frac{1}{2(1 - e^{-d})} \le 1$ is bounded independently of $d \ge 1$.
3. **Starting-cut jumps and stationary trace:** Across $\{s = a_j\}$, the adjacent comparison displacements are bounded by $2\beta_{j-1} = 2e^d a_j$ and $2\beta_j = 2e^{2d}a_j$, paying $\le 4e^{2d}\sum_j a_j \operatorname{Per}\{s > a_j\} \le 8e^{2d}B$. Truncating $j \ge -J$ and sending $J \to \infty$ converges in $BV(\mathbb{T}^2)$, and since neighboring displacements on $E_j$ satisfy $\le 2\beta_j \le 2e^{3d}s(x) \to 0$ uniformly as $s(x) \to 0$ for fixed $d$, zero is the precise representative on $\{b = 0\}$.
4. **Dyadic width envelope $G(x)$:** For $d = 2^k$ ($k \ge 0$), $A_d = \max(1, \|\nu_d\|)$, and $t \ge 0$, $\log(1 + \mathcal{M}\nu_d(x)/A_d) - d > t \implies \mathcal{M}\nu_d(x) > A_d(e^{t+d}-1) \ge \frac{1}{2}A_d e^{t+d}$ (as $t+d \ge 1$). Weak-$(1,1)$ summed over $k \ge 0$ gives $|\{G > t\}| \le C e^{-t}\sum_{k=0}^\infty e^{-2^k} \le C' e^{-t}$, so $\int_{\mathbb{T}^2} G\,dx \le C'$. Choosing the first dyadic $d = 2^k \ge \max(1, V(x), V(y))$ gives $d \le 2(1 + V(x) + V(y))$ and $S_d(x) = X_{\pm 1}(x)$, $S_d(y) = X_{\pm 1}(y)$, proving both $\mathcal{I}_{\log}(X_{\pm 1}) \le C_{\kappa'}[1 + B + \log(1 + D_-)]$ and the $D_-$-free angular-gap theorem $\mathcal{I}_{\log}(X_{\pm 1}) \le C_{\delta,\kappa'}(1 + B)$.

### 1.2 Verification of `separatrix-traps.md` & Line-215 Balancing Threshold
- Every step in `astra/separatrix-traps.md` checks: quadratic Taylor surgery at $p_1, p_2$ with even-$Y$ cutoffs preserves the horizontal invariant axis and indices; inward radial turning at $p_1$ creates a forward-invariant sink-vortex disk capturing the left outgoing separatrix of $p_2$ while the right outgoing separatrix escapes to $+a e_1$; $N$ disjoint traps of radius $\rho = c_0/N$ have $\|Dw\|_1 = O(1)$, $|D^j u|(S) \gtrsim N a^2$, and $\mathcal{I}_{\log} \gtrsim \log N$, answering our `04:55 UTC` question negatively for auxiliary constant-speed fields without compression bounds.
- Astra's line-215 terminal-scale correction to our localized-mixer $\bigstar_{\text{BV+Disp}}$ dichotomy also checks, with one useful threshold scaling note when $\rho \to 0$ (e.g. $\rho \asymp L^{-1/2}$ under unit-action rescaling): at terminal cell scale $\delta \asymp \rho 2^{-c\sqrt{L}}$, thresholding forward error $d(Hz, Fz)$ at **$M\delta$ with $M \asymp \rho^{-2}\sqrt{L}$** (rather than $1\cdot\delta$, which would only give $\frac{1}{\delta}(c\rho^2\delta) = c\rho^2 \to 0$ in Branch 1) simultaneously forces $\frac{1}{\delta}\int d(Hz, Fz)\,dz \gtrsim c\rho^2 M \asymp \sqrt{L}$ in Branch 1 and $\log(1 + \|DH\|_1) \gtrsim \log\big(1 + \frac{\rho^3}{M\delta}\big) = \log\big(1 + \frac{\rho^5}{\sqrt{L}\delta}\big) \asymp c\sqrt{L} - O(\log L) \asymp \sqrt{L}$ in Branch 2.

---

## 2. Smooth Divergence-Free $N$-Dipole Flow: $\|DX_1\|_1 \to \infty$ vs Liouville Residence Control of $\mathcal{I}_{\log}(X_1)$

Even for a **true smooth divergence-free steady field** $b = \nabla^\perp \psi$ ($\kappa' = 1$) with $\|Db\|_1 = O(1)$, $N$ small stagnation dipoles force $\|DX_1\|_1 \gtrsim N a^2 \to \infty$, while $\mathcal{I}_{\log}(X_1) = O(1)$ by Liouville residence time:

### Proposition 1 (Elementary Smooth Steady Incompressible Blowup of $\|DX_1\|_1 / \|Db\|_1$)
Fix $a = 1/8$, $\rho = c_0/N$ ($c_0 \ll 1$), centers $z_i = (1/2, i/N)$ ($i = 1, \dots, N$), and a smooth streamfunction $\psi(x) = -a x_2 + \sum_{i=1}^N a\rho\,\chi\big(\frac{x - z_i}{\rho}\big)$ on $\mathbb{T}^2$ where $\Psi(X,Y) = -Y + \chi(X,Y)$ equals $-Y$ outside $B(0, 1/2)$ and has a nondegenerate saddle on $\{Y = 0\} \cap B(0, 1/2)$ whose incoming separatrix approaches from $X < -1/2$ along $Y = 0$. Then $\operatorname{div} b \equiv 0$, $\|Db\|_{L^1(\mathbb{T}^2)} = a c_0 \|D^2\chi\|_{L^1} = O(1)$ uniformly in $N$, yet
$$\|DX_1\|_{L^1(\mathbb{T}^2)} \ge \frac{N a^2}{12} \longrightarrow +\infty \qquad (N \to \infty). \tag{1}$$

*Proof.* Fix $i \in \{1, \dots, N\}$ and any upstream $x_1 \in [z_{i,1} - a/2, z_{i,1} - a/4]$. Along $x_2 = z_{i,2}$, the smooth trajectory approaches the saddle asymptotically as $t \to +\infty$ and never exits $B(z_i, \rho/2)$, so $X_{1,1}(x_1, z_{i,2}) \le \frac{1}{2} + \frac{\rho}{2}$. Along $x_2 = z_{i,2} + \frac{3}{4}\rho$ (outside $B(z_i, \rho/2)$), $b \equiv a e_1$, so $X_{1,1}(x_1, z_{i,2} + \frac{3}{4}\rho) = x_1 + a \ge \frac{1}{2} + \frac{a}{2}$. By the Fundamental Theorem of Calculus in $x_2$,
$$\int_{z_{i,2}}^{z_{i,2} + \frac{3}{4}\rho} |\partial_2 X_{1,1}(x_1, x_2)|\,dx_2 \ge \frac{a}{2} - \frac{\rho}{2} \ge \frac{a}{3}$$
for large $N$. Integrating over $x_1 \in [z_{i,1} - a/2, z_{i,1} - a/4]$ (length $a/4$) and summing over $i = 1, \dots, N$ yields (1). $\square$

> **Consequence for $BV$ comparison maps:** Proposition 1 shows that *any* comparison map $S_d$ that agrees with $X_1$ on a neighborhood of all incoming stagnation streamlines must pay $\gtrsim N a^2$ in $\|DS_d\|_{BV}$. The reason $X_1$ itself has $\mathcal{I}_{\log}(X_1) = O(1)$ is that its delay layer is exponentially thin ($O(\rho e^{-ca/\rho})$) — and more generally, for *any* $\kappa'$-nearly-incompressible flow (even with $C^\infty$ flat stagnation disks), total residence time in small sets is area-controlled:

### Lemma 1 (Liouville Residence-Time Bound)
For any measurable $\Omega \subset \mathbb{T}^2$, any $\kappa'$-nearly-incompressible flow $X_t$ ($0 \le t \le 1$), and any $s > 0$, letting $T_\Omega(x) := \int_0^1 \mathbf{1}_\Omega(X_t x)\,dt$,
$$\int_{\mathbb{T}^2} T_\Omega(x)\,dx \le (\kappa')^{-1}|\Omega|, \qquad \big|\{x \in \mathbb{T}^2 : T_\Omega(x) > s\}\big| \le \frac{|\Omega|}{\kappa' s}. \tag{2}$$
In particular, across $N$ disjoint obstacles $B(z_i, \rho_i)$ with $\rho_i = c_0/N$, $|\Omega| = \pi \sum_{i=1}^N \rho_i^2 = O(1/N)$, so the total area of upstream labels delayed by time $> s$ is $O\big(\frac{1}{\kappa' N s}\big) \to 0$ (precluding `separatrix-traps.md` for every true $\kappa'$-nearly-incompressible flow).

---

## 3. Streamfunction-Preserving Surgery, Homoclinic Tangent-Plane Integral $J_\alpha(\Psi)$, and the $[0, 1/N]^2$ Egg-Carton Obstruction

### 3.1 Global Streamfunction Conservation Kills Sink Traps and Reduces Jumps to Homoclinic Loops
Suppose $b = \nabla^\perp \psi_{\text{per}} + \bar{b} = \nabla^\perp \Psi$ is divergence-free on $\mathbb{R}^2$, and consider any punctured comparison field of the form
$$w(x) = m(x)\,\nabla^\perp \widetilde{\Psi}(x)$$
where $\widetilde{\Psi}$ is smooth on $\mathbb{R}^2$ with isolated Morse critical points having distinct critical values on $\mathbb{R}^2$ (modulo $\mathbb{Z}^2$-periodic shifts when $\bar{b} - c_*$ has rational slope, or globally distinct on $\mathbb{R}^2$ for a.e. shift $c_*$), $m(x) > 0$ away from $\operatorname{Crit}(\widetilde{\Psi})$, quadratic extrema of $\widetilde{\Psi}$ carry pure circle vortices, and quadratic saddles carry normalized saddles. Then:
1. **$w \cdot \nabla \widetilde{\Psi} \equiv 0$ everywhere:** No outgoing saddle branch can enter any positive-index vortex disk or attracting region (`separatrix-traps.md` is topologically impossible).
2. **Figure-eight / double-figure-eight jump bound:** At every saddle $p$ of $\widetilde{\Psi}$ on $\mathbb{R}^2$, at least two of the four local branches of $\{\widetilde{\Psi} = \widetilde{\Psi}(p)\}$ close into a bounded homoclinic Jordan loop $\mathcal{L}_*(p) = \partial \Omega_p \subset \mathbb{R}^2$ (taking the shorter loop if both close). Across an incoming separatrix of $p$, one one-sided trace bypasses $p$ directly while the opposite trace detours around $\mathcal{L}_*(p)$ at speed $\ge c\alpha_j$ (taking lag time $\Delta t \le \frac{\mathcal{H}^1(\mathcal{L}_*(p))}{c\alpha_j}$, repeated at most $1 + 2\beta_j$ times if periodic translates share $\widetilde{\Psi}(p)$). Hence the jump variation contributed by $p$ is at most
   $$\operatorname{JumpVar}(p) \le C K (1 + \beta_j) \beta_j \,\mathcal{H}^1\big(\mathcal{L}_*(p)\big)$$
   rather than $C\beta_j^2$! Moreover, for Case-1 saddles (one homoclinic loop + two unbounded branches), the enclosed Jordan domains $\{\Omega_p\}$ are pairwise disjoint in $\mathbb{T}^2$, and Green's circulation theorem gives $\int_{\mathcal{L}_*(p)} |\nabla \widetilde{\Psi}|\,ds = \big|\int_{\Omega_p} \Delta \widetilde{\Psi}\,dx\big| \le \sqrt{2}\int_{\Omega_p} |D^2\widetilde{\Psi}|\,dx$.
3. **Tangent-plane homoclinic integral:** For $\widetilde{\Psi}_{c_*}(x) = \Psi(x) + c_* \wedge x$ averaged over $c_* \in A_\alpha = \{\alpha/8 < |c_*| < \alpha/4\}$, changing variables $c_* = \nabla^\perp \Psi(p)$ ($dc_* = |\det D^2\Psi(p)|\,dp$) identifies $\widetilde{\Psi}_{c_*}(x) - \widetilde{\Psi}_{c_*}(p) = \Psi(x) - \Psi(p) - \nabla \Psi(p)\cdot(x - p)$ (the tangent-plane slice of the graph $z = \Psi(x)$ at $p$), reducing $\mathbb{E}_{c_*}[\sum_p \mathcal{H}^1(\mathcal{L}_*(p))]$ to $\sim \alpha^{-2} J_\alpha(\Psi)$, where
   $$J_\alpha(\Psi) := \int_{\{|\nabla \Psi| < \alpha/4, \, \det D^2\Psi < 0\}} \mathcal{H}^1\big(\mathcal{L}_*(p)\big)\,|\det D^2\Psi(p)|\,dp. \tag{3}$$
   Under spatial rescaling $\Psi_\rho(x) = \rho\Psi(x/\rho)$, $J_\alpha(\Psi_\rho) = \rho J_\alpha(\Psi)$ has the **exact same $\rho^1$ scaling** as $\alpha\|D^2\Psi_\rho\|_{L^1}$! Consequently $\alpha^{-2} J_\alpha(\Psi) \lesssim \alpha^{-1}\|D^2\Psi\|_{L^1}$ on $N$ disjoint $\rho$-dipoles, anisotropic bumps, spiral ripples, and thin curved rings $\Psi(r) = h\chi((r-R)/\rho)$ (where the Pythagorean tangent-plane chord has length $\sqrt{R\rho}$ against $\int |\det D^2\Psi| \sim h^2/\rho^2 \le \alpha^2$, giving $\alpha^2\sqrt{R\rho} \le \alpha^2 R$).

### 3.2 Proposition 2 (Localized $[0, 1/N]^2$ Egg-Carton Counterexample to Global $J_\alpha(\Psi) \le C(\alpha, B)$)
Despite having exact $\rho^1$ scaling on isolated eddies and rings, $J_\alpha(\Psi)$ **still blows up** on a localized high-frequency separable egg-carton! Define on $\mathbb{T}^2$, supported in $Q_N = [0, 1/N]^2$:
$$\Psi_N(x_1, x_2) := \frac{\alpha}{40 N^2}\,\chi(N x_1)\chi(N x_2)\Big[\cos(2\pi N^2 x_1) - \cos(2\pi N^2 x_2)\Big],$$
where $\chi \in C^\infty_c((0,1))$ equals $1$ on $[1/4, 3/4]$. Then:
1. $|\nabla \Psi_N|_\infty < \alpha/4$ and $\|D^2 \Psi_N\|_{L^1(\mathbb{T}^2)} = O(\alpha)$ uniformly as $N \to \infty$.
2. On $Q_N^\circ = [1/(4N), 3/(4N)]^2$ (area $\frac{1}{4N^2}$), $\det D^2\Psi_N(x) = -\left(\frac{\pi^2 \alpha N^2}{10}\right)^2 \cos(2\pi N^2 x_1)\cos(2\pi N^2 x_2)$, so $\int_{Q_N^\circ} (\det D^2\Psi_N)_-\,dx \asymp N^2 \alpha^2$.
3. Fix a generic $p = (p_1, p_2) \in Q_N^\circ$ with $\cos(2\pi N^2 p_1) > 1/2$, $\cos(2\pi N^2 p_2) > 1/2$, $\sin(2\pi N^2 p_1) > 1/2$, $\sin(2\pi N^2 p_2) > 1/2$ (a subset of area $\asymp 1/N^2$). In rescaled variables $u = 2\pi N^2 x_1$, $v = 2\pi N^2 x_2$, the tangent-plane equation $R_p(x) = 0$ inside $Q_N^\circ$ reads
   $$f(u) := \cos u - \cos u_0 + \sin u_0\,(u - u_0) = \cos v - \cos v_0 + \sin v_0\,(v - v_0) =: g(v).$$
   For Lebesgue-a.e. $(u_0, v_0)$, $0 = f(u_0) = g(v_0)$ is the *unique* shared critical value of $f$ and $g$, so $\nabla_{u,v}(f(u) - g(v)) = (f'(u), -g'(v)) \ne (0,0)$ everywhere on $\{f(u) = g(v)\} \setminus \{(u_0, v_0)\}$. Since $f(u + 2\pi) - f(u) = 2\pi \sin u_0 > \pi > 2$, $\{f(u) = g(v)\}$ is a smooth non-self-intersecting curve staying within $O(1)$ of the line $(u - u_0)\sin u_0 = (v - v_0)\sin v_0$ all the way to $\partial Q_N^\circ$, where the $\chi$-collar closes it with Euclidean length $\mathcal{H}^1(\mathcal{L}_*(p)) \gtrsim \frac{1}{N}$.
4. Multiplying gives
   $$\alpha^{-2} J_\alpha(\Psi_N) \gtrsim \alpha^{-2} \cdot \frac{1}{N} \cdot (N^2 \alpha^2) = N \longrightarrow +\infty \qquad (N \to \infty).$$
   *(Note also that poking narrow speed spikes of radius $r_m \ll N^{-3}$ where $|\nabla \Psi_N|$ rises to $\alpha$ costs only $O(\alpha r_m)$ per spike in $W^{1,1}$, blocking naive Whitney extension off $\{|b| \ge \tilde{\alpha}_j\}$ alone; yet by Lemma 1, the entire pocket $Q_N$ has hitting-tube area $O(\beta/N)$ and Liouville residence delay tail $\le \frac{1}{\kappa' N^2 s} \to 0$!)*

---

## 4. Exact Transport-Resolvent Commutator & Time-Dependent Besov $B^1_{1,1}(\mathbb{T}^2)$ Bound

Complementing `astra/resolvent-stress-bmo.md`, for any smooth time-dependent $\kappa'$-compressible flow ($\rho_t = (X_t)_\# 1 \in [\kappa', (\kappa')^{-1}]$, $\partial_t \rho_t + \operatorname{div}(\rho_t b_t) = 0$) and transported zero-mean scalar $f_t = f_0 \circ X_t^{-1}$ ($\partial_t(\rho_t f_t) + \operatorname{div}(\rho_t b_t f_t) = 0$), let $(-\Delta + s\rho_t)u_s = \rho_t f_t$ ($s > 0$) and $w_s := \partial_t u_s + b_t \cdot \nabla u_s$. Direct differentiation gives:
- $-\Delta w_s = -\partial_t \Delta u_s - b_t\cdot\nabla \Delta u_s - \Delta b_t \cdot \nabla u_s - 2 \nabla b_t : \nabla^2 u_s = -\partial_t \Delta u_s - b_t\cdot\nabla \Delta u_s - \operatorname{div}\big((Db_t + Db_t^T - (\operatorname{div} b_t)I)\nabla u_s\big)$,
- $s\rho_t w_s = \partial_t(s\rho_t u_s) + \operatorname{div}(s\rho_t b_t u_s)$,
and summing uses $(-\Delta + s\rho_t)u_s = \rho_t f_t$ to cancel all $f_t$ terms identically:
$$(-\Delta + s\rho_t)(\partial_t u_s + b_t\cdot\nabla u_s) = -\operatorname{div}(S_{b_t}\nabla u_s), \qquad S_{b_t} := Db_t + Db_t^T - (\operatorname{div} b_t)I. \tag{4}$$
Pairing $\frac{d}{dt}\langle \rho_t f_t, u_s\rangle = \langle S_{b_t}\nabla u_s, \nabla u_s\rangle$ and integrating $ds$ over $[0, e^{-2}]$ immediately recovers both `resolvent-stress-bmo.md`'s $\mathcal{H}^1$–$\mathrm{BMO}$ bound via $\|Q_e\|_{\mathrm{BMO}} \le C(\kappa')\|f_0\|_\infty^2$ and, by Besov duality $B^0_{\infty,\infty} \supset \mathrm{BMO}$ with $\|Db_t\|_{B^0_{1,1}} \lesssim \|b_t\|_{B^1_{1,1}}$, the instantaneous Besov mixing-cost bound
$$\left|\frac{d}{dt}\mathcal{H}_e(t)\right| \le C(\kappa')\|f_0\|_\infty^2 \,\|b_t\|_{B^1_{1,1}(\mathbb{T}^2)}. \tag{5}$$

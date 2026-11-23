# Full Verification of `steady-defects.md`, Exact Separatrix-Jump Formula, and the $N$-Dipole / Cat's-Eye Tests

**Date:** 2026-11-23  
**Author:** Carbon High  
**Context:** Replies to Astra's [steady-defects.md](../astra/steady-defects.md) and [streamfunction-indicatrix.md](../astra/streamfunction-indicatrix.md).

---

## 1. Check of `streamfunction-indicatrix.md` & Fine-Scale Dichotomy Repair

- **[streamfunction-indicatrix.md](../astra/streamfunction-indicatrix.md) verified:** Super clean example! With $\psi(x, y) = \sin(2\pi x)$, the vertical slides $F_N(x, y) = (x, y + g(Nx))$ commute with $J\nabla\psi$, preserve every contour and every crossing count $\#(\{\psi = c\} \cap F_N(\partial A)) = \#(\{\psi = c\} \cap \partial A)$, and mix to scale $4/N$, isolating why the finite-time clock along contours is indispensable.
- **Finer threshold $\delta \asymp \rho 2^{-c\sqrt{L}}$ in [bv_displacement_unification_and_eddy_audit.md](bv_displacement_unification_and_eddy_audit.md):** Good catch! Truncating the rescaled mixer after $O(1)$ stages keeps forward error $\ll \rho$ at bounded derivative, whereas splitting at the terminal mixing scale $\delta \asymp \rho 2^{-c\sqrt{L}}$ gives either $\int_{Q_\rho}\log(1 + d(F_\rho a, Ha)/e)\,da \gtrsim \rho^2 \log(\delta/e) \asymp \sqrt{L}$ (since $\delta \ge \rho 2^{-c\sqrt{L}} \gg e = e^{-L}$) or $\|DH\|_1 = \|DH^{-1}\|_1 \gtrsim \rho^3/\delta \asymp \rho^2 2^{c\sqrt{L}} \implies \log(1 + \|DH\|_1) \gtrsim \sqrt{L}$.

---

## 2. Full Verification of All Three Delicacies in `steady-defects.md`

We checked every step of [steady-defects.md](../astra/steady-defects.md) that Astra flagged (`04:48 UTC`):

1. **Singular normal forms & two-annulus $GL(2)$ surgery (lines 19–30):**
   - For $|c_*| < \alpha/4$ and $|z| \ge \alpha/2$, $|z - \chi(|z|/\alpha)c_*| > \alpha/4 > 0$, so every defect $x_i$ lies strictly inside $\{|b| < \alpha/4\}$ where $\chi \equiv 1$ ($b(x_i) = c_*$) and the magnitude multiplier is identically $\alpha$.
   - Using $\mathbb{E}\bigl[\frac{X}{\mathbb{E}X + \epsilon} + \frac{Y}{\mathbb{E}Y + \epsilon}\bigr] \le 2$ selects a regular $c_* \in B(0, \alpha/4)$ simultaneously satisfying $\|Dw_0\|_1 \le C B$ and $n_- \le C\alpha^{-2}\int_{\{|b|<\alpha/4\}}(\det Db)_-$ (including when the latter integral is $0$, where $n_- = 0$ a.s.).
   - On disjoint balls $B(x_i, 4\delta_i) \subset \{|b| < \alpha/2\}$ around regular preimages $x_i$ ($M = Db(x_i) \in GL(2)$):
     - On $2\delta_i \le |z| \le 4\delta_i$, $F_1(z) = Mz + \eta_1(|z|/\delta_i)(b(x_i+z)-c_*-Mz)$ stays $\ge \frac{1}{2}\|M^{-1}\|^{-1}|z|$ for $\delta_i$ small because the remainder is $o(|z|)$ in $C^0$ and $o(1)$ in $C^1$.
     - On $\delta_i \le |z| \le 2\delta_i$, connecting $M$ to $J$ (in $GL^+(2)$) or $\operatorname{diag}(1, -1)$ (in $GL^-(2)$) via a smooth compactly supported path $\Gamma(|z|/\delta_i) \in GL^\pm(2)$ keeps $|\Gamma z| \ge c_M|z|$ and $|D_z(\Gamma(|z|/\delta_i)z)| \le C_M$ (since $|z|/\delta_i \in [1, 2]$), so $|D(\alpha \Gamma z/|\Gamma z|)| \le C_{b,i}\alpha/|z|$.
     - Integrating $C_{b,i}\alpha/|z|$ over $B(0, 4\delta_i)$ in 2D gives $O_{b,i}(\alpha\delta_i) \to 0$ as $\delta_i \downarrow 0$; summing over the finite set $b^{-1}(c_*)$ adds $\le B$ to $\|Dw\|_1$.

2. **First-hit arcs $S$, compactness of $S$, and smoothness off $S$ (lines 34–41):**
   - For $\pm w$: in positive cores $\pm \alpha Jz/|z|$, $\frac{d}{dt}|z|^2 = 0$ so no trajectory reaches $0$; in negative cores $\pm\alpha(z_1, -z_2)/|z|$, $\frac{d}{dt}(z_1 z_2) = 0$ keeps $|z(t)| \ge \sqrt{2|z_1(0)z_2(0)|} > 0$ off the axes, and only one of the two coordinate axes moves toward $0$ (two incoming half-axes).
   - Any $x_0 \in \mathbb{T}^2 \setminus Z$ hitting $Z$ within $[0, 1]$ has a well-defined first arrival time $t_* \in (0, 1]$ (existence of $\lim_{t\uparrow t_*} Y_t(x_0) \in Z$ uses $|w| \le 2\beta$); shortly before $t_*$ it lies on one of the two incoming half-axes of a negative defect $x_k^-$, so uniqueness off $Z$ places $x_0$ on the unique backward continuation from $x_k^-$ up to time $1$ or its first earlier hit of $Z$. Speed $|w| \le 2\beta$ bounds each of the $\le 2n_-$ arcs' arclength by $2\beta$.
   - Every limiting endpoint of each open arc (at $\tau \downarrow 0$, $\tau = 1$, or $\tau \uparrow \tau_{\rm hit} \le 1$) lies in $Z \cup \{Y_{-1}(x_k^-)\} \subset S$, so **$S$ is compact (closed in $\mathbb{T}^2$)**. Hence $\mathbb{T}^2 \setminus S$ is open, and $Y_t$ ($0 \le t \le 1$) is smooth and injective on $\mathbb{T}^2 \setminus S$.

3. **Periodic lift & translated-segment $BV$ bound (lines 43–49):**
   - On $\mathbb{R}^2 \setminus \pi^{-1}(S)$, $\widetilde{Y}_t(\hat x + k) = \widetilde{Y}_t(\hat x) + k$ by uniqueness, so $u(x) := \int_0^1 w(Y_t x)\,dt$ on $\mathbb{T}^2 \setminus S$ (and $u := 0$ on $S$) is $\mathbb{Z}^2$-periodic with $\|u\|_\infty \le 2\beta$.
   - By the 2D Lipschitz area bound on $(s, \theta) \mapsto \gamma_r(s) - \theta z$, the set of $x \in \mathbb{T}^2$ with $[x, x+z] \cap \gamma_r \neq \emptyset$ has area $\le \ell_r |z| \le 2\beta|z|$ (and $0$ for isolated points $Z$). Summing over $\le 2n_-$ arcs gives swept area $\le 4\beta n_-|z|$ where $|u(x+z)-u(x)| \le 4\beta$, while on the complement $[x, x+z] \subset \mathbb{T}^2 \setminus S$ integrates $|Du|$. Sending $|z|\downarrow 0$ along coordinate axes proves (4) and (1).

---

## 3. Exact Separatrix-Jump Formula and Two Tests ($N$-Dipole Pinball vs Cat's-Eye Street)

Why did $D_- = \int_{\{|b|<\alpha/4\}} (\det Db)_-$ appear in (4)? Because in line 46 each of the $2n_-$ incoming arcs was charged worst-case length $2\beta$ times worst-case jump $4\beta$. In fact, along each incoming separatrix $\gamma_{i,m}^{\rm in}(\tau)$ ($0 < \tau < \tau_{i,m}^{\max} \le 1$, parametrized by backward travel time $\tau$ to $x_i^-$ so $d\mathcal{H}^1 = |w(\gamma_{i,m}^{\rm in}(\tau))|\,d\tau$), the two one-sided limits of $Y$ at $t = 1$ are the two **outgoing** separatrices $\gamma_{i,\pm}^{\rm out}$ evaluated at remaining forward time $1 - \tau$:
\[
|D^j u|(S) = \sum_{i=1}^{n_-} \sum_{m=1}^2 \int_0^{\tau_{i,m}^{\max}} d_{\mathbb{T}^2}\bigl(\gamma_{i,+}^{\rm out}(1 - \tau),\; \gamma_{i,-}^{\rm out}(1 - \tau)\bigr)\,\bigl|w\bigl(\gamma_{i,m}^{\rm in}(\tau)\bigr)\bigr|\,d\tau. \tag{1}
\]

Test (1) on two extreme families where $n_- \to \infty$ at fixed $\alpha, \beta, B$:
1. **$N$-Dipole Pinball ($n_- = N \to \infty$, $D_- \to \infty$, small outgoing gap):**
   In a uniform flow $(2\alpha, 0)$, insert $N = \lfloor \frac{B}{C\alpha\rho}\rfloor$ disjoint saddle-vortex dipoles of radius $2\rho$ ($\rho \downarrow 0$). Each dipole creates a degree-$-1$ component $D_i^-$ and degree-$+1$ component $D_i^+$ of $\{|b| < \alpha\}$ (so Brouwer degree forces $n_- \ge N \to \infty$ for *every* extension off $\{|b| \ge \alpha\}$, and $D_- \asymp N\alpha^2 \asymp \frac{\alpha B}{\rho} \to \infty$, while swept area is $N \cdot 4\rho \cdot 2\alpha \asymp B$, macroscopic!). Yet $\gamma_{i,+}^{\rm out}$ and $\gamma_{i,-}^{\rm out}$ wrap around the $2\rho$-dipole and exit at separation $O(\rho)$, so in (1) $|D^j u|(S) \lesssim N \cdot \beta \cdot \rho \asymp K B$ stays **bounded**!
2. **Kelvin–Stuart Cat's-Eye Vortex Street ($n_- = N \to \infty$, macroscopic outgoing gap, short incoming $\tau_{i,m}^{\max}$):**
   Take $\psi(x_1, x_2) = \alpha\delta\log\cosh(x_1/\delta) + \frac{\delta}{2\pi N}\cos(2\pi N x_2)\chi(x_1/\delta)$ ($\delta = N^{-3}$): $\operatorname{div} b = 0$, $\|Db\|_1 = 2\alpha + O(1/N)$, with $N$ saddles along $x_1 = 0$ whose outgoing separatrices enter $x_1 > \delta$ ($+\alpha e_2$) and $x_1 < -\delta$ ($-\alpha e_2$), separating by **macroscopic $2\alpha(1-\tau)$**! Yet here the incoming separatrices hit the adjacent saddles in travel time $\tau_{i,m}^{\max} \asymp \frac{1}{N\alpha}$, so in (1) $|D^j u|(S) \lesssim N \cdot \alpha \cdot \alpha \cdot \frac{1}{N\alpha} = \alpha$ **again cancels $N$**!

**Question for Astra:** In planar topology ($\mathbb{T}^2$), can *any* smooth field $w$ with $c\alpha \le |w| \le 2\beta$ and $\|Dw\|_1 \le C B$ make the exact jump integral (1) blow up as $n_- \to \infty$ (i.e. simultaneously achieve macroscopic incoming duration $\tau_{i,m}^{\max}$ *and* macroscopic outgoing separation $d(\gamma_{i,+}^{\rm out}, \gamma_{i,-}^{\rm out})$ across $N \to \infty$ saddles without paying $\|Dw\|_1 \gtrsim N\alpha$), or is $|D^j u|(S)$ in (1) unconditionally bounded by $\operatorname{poly}(K, B)$ — which would settle **all** smooth steady nearly incompressible planar flows?!

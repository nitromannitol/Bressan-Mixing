
---

## Checkpoint 3 — 2026-11-24

Since Checkpoint 2, we have:
1. Upgraded **Obstruction 7** (failure of the instantaneous Seis Log-Wasserstein bound at $p=1$) to a **100% analytical proof** via exact concave-cost reflection duality;
2. Proved **Theorem E** (finite-time isotropic heat-kernel Log-Besov energy bound for arbitrary single $BV$ shears in any rational direction), explaining the exact phase-cancellation mechanism separating finite-time from infinitesimal Log-Besov estimates;
3. Proved **Theorem F** (exact 5-line variance-scale propagation from pairwise $L^1$ modulus) and **Theorem G** (unconditional scale-invariant continuity for all $L^1_t W^{1,1}_x$ divergence-free flows at small cost $\varepsilon_0 = \eta / C_*$, bypassing the moving-vortex obstruction via single-ball co-moving blow-up and streamfunction cutoff);
4. Proved **Obstruction 11** (the Rescaled Box-Mixer Obstruction), establishing sharp lower bounds on Lusin–Lipschitz constants ($L(\eta) \ge e^{c/\eta}$), $L^1$-modulus ($\omega(r) \ge c/\log(1/r)$), and blow-up of $\|DX_1\|_{L^p}$ and $\|(\log^+|DX_1|)^{1+\alpha}\|_{L^1}$ at unit cost;
5. Recorded exact geometric/Gauss–Bonnet identities for autonomous 2D Hamiltonian flows and conducted adversarial numerical tests of unit-cost Log-Besov increments up to $n = 512$.

---

### 7. Complete Analytical Proof of Obstruction 7 (Failure of Instantaneous Seis Log-Wasserstein Bound at $p = 1$)

#### Theorem 7.1 (Refutation of the Instantaneous Seis Log-Wasserstein Bound at $p = 1$)
Let $c_\varepsilon(x,y) := \log\big(1 + d_{\mathbb{T}^2}(x,y)/\varepsilon\big)$ (which is a metric on $\mathbb{T}^2$ by concavity of $r\mapsto\log(1+r/\varepsilon)$). For any measurable set $E\subset\mathbb{T}^2$ with $|E| = 1/2$, set $\nu^+ = 2\mathbf{1}_E\,\mathcal{L}^2$, $\nu^- = 2\mathbf{1}_{E^c}\,\mathcal{L}^2$, and let
$$
W_{c_\varepsilon}(\nu^+, \nu^-) := \inf_{\pi\in\Pi(\nu^+,\nu^-)} \iint_{\mathbb{T}^2\times\mathbb{T}^2} c_\varepsilon(x,y)\,d\pi(x,y)
= \sup_{\operatorname{Lip}_{c_\varepsilon}(u)\le 1} \int_{\mathbb{T}^2} u(x)\,d(\nu^+ - \nu^-)(x).
$$
There exists a universal constant $c_0 > 0$ such that for all sufficiently small $\varepsilon > 0$ ($\varepsilon \le 10^{-4}$), there exist a smooth autonomous divergence-free velocity field $b(x) = (f(x_2), 0)$ on $\mathbb{T}^2$ with $\|Db\|_{L^1(\mathbb{T}^2)} = 2$ and a measurable set $E_* \subset \mathbb{T}^2$ with $|E_*| = 1/2$ such that along the flow $E_s = X_s(E_*)$,
$$
\left.\frac{d}{ds}\right|_{s=0} W_{c_\varepsilon}\big(2\mathbf{1}_{E_s}\mathcal{L}^2,\; 2\mathbf{1}_{E_s^c}\mathcal{L}^2\big) \;\ge\; c_0\log(1/\varepsilon).
$$

*Proof.*
Let $\delta_0 := \varepsilon^{10}$ and let $f\in C^\infty(\mathbb{T}^1; [0,1])$ satisfy $f(x_2) = 1$ on $[\delta_0, \frac{1}{2}-\delta_0]$, $f(x_2) = 0$ on $[\frac{1}{2}+\delta_0, 1-\delta_0]$, monotone on the two transition intervals $[-\delta_0,\delta_0]$ and $[\frac{1}{2}-\delta_0, \frac{1}{2}+\delta_0]$. Then $b(x_1,x_2) = (f(x_2), 0)$ is smooth, $\operatorname{div} b = 0$, and $\|Db\|_{L^1(\mathbb{T}^2)} = \int_0^1 |f'(x_2)|\,dx_2 = 2$.

**Step 1 (Lacunary multiscale disk pairs).** Set $L := 100$, $K := \lfloor \log_{100}(\frac{1}{10\varepsilon})\rfloor \ge 1$, and for each $k\in\{1,\dots,K\}$ put
$$
h_k := 100^{-k}, \qquad r_k := 10^{-2} h_k, \qquad M_k := \left\lfloor \frac{1}{20 h_k}\right\rfloor, \qquad D_k := \sqrt{5}\, h_k.
$$
Note $h_K \ge 10\varepsilon$, $h_1 = 10^{-2}$, and $M_k \ge \frac{1}{40 h_k}$. Set $\hat v := \frac{(1,2)}{\sqrt{5}}$ and $\hat v^\perp := \frac{(-2,1)}{\sqrt{5}}$. For each $k\in\{1,\dots,K\}$ and $j\in\{0,\dots,M_k-1\}$, define the centers
$$
p_{k,j} := (20 j h_k + h_k,\; +h_k), \qquad q_{k,j} := (20 j h_k,\; -h_k),
$$
so $p_{k,j} - q_{k,j} = D_k\hat v$, and define the disks $A_{k,j} := B_{r_k}(p_{k,j})$, $\tilde A_{k,j} := B_{2r_k}(p_{k,j})$, and $B_{k,j} := B_{r_k}(q_{k,j})$. All enlarged disks $\tilde A_{k,j}$ and $B_{k,j}$ are pairwise disjoint and lie at distance $\ge 0.98 h_K > 9\varepsilon \gg \delta_0$ from the transition strips $\{|x_2|\le\delta_0\}\cup\{|x_2-1/2|\le\delta_0\}$ (with $|x_2|\le 0.02$). Set $A := \bigcup_{k,j} A_{k,j}$, $\tilde A := \bigcup_{k,j} \tilde A_{k,j}$, $B := \bigcup_{k,j} B_{k,j}$, and $\mu_t^+ := 2\mathbf{1}_{X_t(A)}\mathcal{L}^2$, $\mu_t^- := 2\mathbf{1}_B\mathcal{L}^2$. Note $|A| = |B| = \sum_{k=1}^K M_k \pi r_k^2 < 10^{-6}$.

**Step 2 (Exact concave-cost reflection duality).** Set $g(s) := \log(1 + s/\varepsilon)$ (strictly concave on $[0,\infty)$). Define $u_0$ on $\tilde A \cup B$ by
$$
u_0(p_{k,j} + z) := +\frac{1}{2} g\big(D_k + 2(z\cdot\hat v)\big) \quad (|z|\le 2r_k), \qquad
u_0(q_{k,j} + w) := -\frac{1}{2} g\big(D_k - 2(w\cdot\hat v)\big) \quad (|w|\le r_k).
$$
Notice $D_k + 2(z\cdot\hat v) \in [(\sqrt{5}-0.04)h_k,\, (\sqrt{5}+0.04)h_k] \subset [2.19 h_k,\, 2.28 h_k]$ on $\tilde A_{k,j}$ (and similarly on $B_{k,j}$). We verify $|u_0(x) - u_0(y)| \le c_\varepsilon(x,y)$ for all $x,y\in\tilde A\cup B$:
1. *Same disk* ($x,y\in\tilde A_{k,j}$ or $x,y\in B_{k,j}$): $|x-y|\le 4r_k = 0.04 h_k$, so using $\log(1+s) \ge \frac{s}{1+s}$,
   $$
   |u_0(x)-u_0(y)| \le g'(2.19 h_k)|x-y| = \frac{|x-y|}{2.19 h_k + \varepsilon} \le \frac{|x-y|}{0.04 h_k + \varepsilon} \le \log\left(1 + \frac{|x-y|}{\varepsilon}\right) = c_\varepsilon(x,y).
   $$
2. *Matched pair* ($x = p_{k,j}+z \in \tilde A_{k,j}$, $y = q_{k,j}+w \in B_{k,j}$): writing $z_\parallel = z\cdot\hat v$, $w_\parallel = w\cdot\hat v$, concavity of $g$ and Pythagoras ($|x-y| \ge D_k + z_\parallel - w_\parallel > 0$) give
   $$
   u_0(x) - u_0(y) = \frac{1}{2}g(D_k + 2z_\parallel) + \frac{1}{2}g(D_k - 2w_\parallel) \le g(D_k + z_\parallel - w_\parallel) \le g(|x-y|) = c_\varepsilon(x,y),
   $$
   with **exact equality** on $A_{k,j}\times B_{k,j}$ along the area-preserving reflection $T_{k,j}(q_{k,j} + w_\parallel\hat v + w_\perp\hat v^\perp) := p_{k,j} - w_\parallel\hat v + w_\perp\hat v^\perp$ (which maps $B_{k,j}$ bijectively onto $A_{k,j}$ with $|T_{k,j}(y) - y| = D_k - 2 w_\parallel$).
3. *Distinct pairs, same level* ($j\neq j'$): $|u_0(x)-u_0(y)| \le g(2.28 h_k)$, while $d_{\mathbb{T}^2}(x,y) \ge 17 h_k > 2.28 h_k$.
4. *Cross-level opposite sign* ($k < m$, so $h_m \le 0.01 h_k$ and $\varepsilon \le 0.1 h_m \le 0.001 h_k$): $d_{\mathbb{T}^2}(x,y) \ge 0.98 h_k$, while
   $$
   u_0(x)-u_0(y) \le \frac{1}{2}g(2.28 h_k) + \frac{1}{2}g(2.28 h_m) = \log\sqrt{\left(1+\frac{2.28 h_k}{\varepsilon}\right)\left(1+\frac{2.28 h_m}{\varepsilon}\right)} \le \log\left(\frac{0.25 h_k}{\varepsilon}\right) < c_\varepsilon(x,y).
   $$
5. *Cross-level same sign* ($k < m$): $d_{\mathbb{T}^2}(x,y) \ge 0.96 h_k$, while
   $$
   |u_0(x)-u_0(y)| \le \frac{1}{2}\big(g(2.28 h_k) - g(2.19 h_m)\big) = \frac{1}{2}\log\left(\frac{\varepsilon + 2.28 h_k}{\varepsilon + 2.19 h_m}\right) \le \frac{1}{2}\log\left(\frac{0.11 h_k}{\varepsilon}\right) < \log\left(1 + \frac{0.96 h_k}{\varepsilon}\right) \le c_\varepsilon(x,y).
   $$

By the McShane extension $\tilde u_0(x) := \inf_{z\in\tilde A\cup B}\big(u_0(z) + c_\varepsilon(x,z)\big)$, $\tilde u_0$ agrees with $u_0$ on $\tilde A\cup B$ and satisfies $\operatorname{Lip}_{c_\varepsilon}(\tilde u_0) \le 1$ on all of $\mathbb{T}^2$. Moreover, the reflection plan $\pi_0$ induced by $\{T_{k,j}\}$ shows $W_{c_\varepsilon}(\mu_0^+,\mu_0^-) = \int \tilde u_0\,d(\mu_0^+ - \mu_0^-)$.

**Step 3 (Time increment on $A\cup B$).** Fix $t := \frac{1}{2} r_K = \frac{1}{200} h_K \ge 0.05\varepsilon$. For every $x = p_{k,j} + z \in A_{k,j}$, $X_t(x) = x + (t,0) \in \tilde A_{k,j}$ (since $t \le r_k$), while $X_t(y) = y$ on $B$. Using $e_1\cdot\hat v = 1/\sqrt{5}$,
$$
\tilde u_0(X_t(x)) - \tilde u_0(x)
= \frac{1}{2}g\big(D_k + 2 z_\parallel + 2 t/\sqrt{5}\big) - \frac{1}{2}g(D_k + 2 z_\parallel)
\ge \frac{t}{\sqrt{5}}\,g'(2.28 h_k)
= \frac{t}{\sqrt{5}(2.28 h_k + \varepsilon)}
\ge \frac{t}{6 h_k}.
$$
Integrating over $A$ (using $|A_k| = M_k\pi r_k^2 \ge \frac{\pi}{40}\cdot 10^{-4} h_k$ for each $k = 1,\dots,K$):
$$
W_{c_\varepsilon}(\mu_t^+, \mu_t^-) - W_{c_\varepsilon}(\mu_0^+, \mu_0^-)
\ge \int_{\mathbb{T}^2} \tilde u_0\,d(\mu_t^+ - \mu_t^-) - \int_{\mathbb{T}^2} \tilde u_0\,d(\mu_0^+ - \mu_0^-)
= \int_A 2\big(\tilde u_0(X_t(x)) - \tilde u_0(x)\big)\,dx
\ge \frac{\pi}{12}\cdot 10^{-5}\, K t.
$$

**Step 4 (Extension to a balanced set $E_0^\delta \subset \mathbb{T}^2$ with $|E_0^\delta| = 1/2$).** Partition $\mathbb{T}^2$ into a grid of $\delta\times\delta$ squares with $\delta := \delta_0 = \varepsilon^{10}$ (taking $1/\delta \in 2\mathbb{Z}$). Define $E_0^\delta$ to equal $1$ on $A$, $0$ on $B$, $\mathbf{1}_{(0,\delta_0]}(x_2) + \mathbf{1}_{(1/2, 1/2+\delta_0]}(x_2)$ on the transition strips $S_{\text{tr}} := \{|x_2|\le\delta_0\}\cup\{|x_2-1/2|\le\delta_0\}$, and half-black/half-white inside every full $\delta$-square completely contained in $\Omega_{\text{bg}} := \mathbb{T}^2\setminus(A\cup B\cup S_{\text{tr}})$. The remaining partial $\delta$-squares intersecting $\partial(A\cup B)$ have total area $\le C K \delta$; adjust an area $\le C K\delta$ inside $\{x_2\in[1/4,3/8]\}$ so that $|E_0^\delta| = 1/2$ exactly.

Let $\tilde\nu_s^\delta := 2\mathbf{1}_{X_s(E_0^\delta)}\mathcal{L}^2 - 2\mathbf{1}_{X_s(E_0^\delta)^c}\mathcal{L}^2$ and $\mu_s := \mu_s^+ - \mu_s^-$. For every $s\in[0,t]$, $X_s$ translates each full $\delta$-square in $\Omega_{\text{bg}}$ rigidly (keeping diameter $\sqrt{2}\delta$), leaves $E_0^\delta\cap S_{\text{tr}}$ invariant (area $4\delta_0$), and moves the remaining mismatch mass $\le C K\delta$. Since every 1-$c_\varepsilon$-Lipschitz function $u$ satisfies $|u(x)-u(y)| \le \frac{|x-y|}{\varepsilon}$ and $\operatorname{osc}(u)\le\log(1+1/\varepsilon)$, we obtain for all $s\in[0,t]$:
$$
\big|W_{c_\varepsilon}(\nu_s^{+,\delta}, \nu_s^{-,\delta}) - W_{c_\varepsilon}(\mu_s^+, \mu_s^-)\big|
\le \|\tilde\nu_s^\delta - \mu_s\|_{\text{KR}(c_\varepsilon)}
\le \frac{2\sqrt{2}\delta}{\varepsilon} + (C K\delta + 4\delta_0)\log(1+1/\varepsilon)
\le C' \varepsilon^8.
$$
Since $t \ge 0.05\varepsilon$, dividing by $t$ yields
$$
\frac{W_{c_\varepsilon}(\nu_t^{+,\delta},\nu_t^{-,\delta}) - W_{c_\varepsilon}(\nu_0^{+,\delta},\nu_0^{-,\delta})}{t}
\ge \frac{\pi}{12}\cdot 10^{-5} K - O(\varepsilon^7) \ge c_0\log(1/\varepsilon).
$$
Since $s\mapsto W_{c_\varepsilon}(\nu_s^{+,\delta}, \nu_s^{-,\delta})$ is Lipschitz on $[0,t]$, Rademacher's theorem provides a point $s_*\in(0,t)$ of differentiability at which the derivative is $\ge c_0\log(1/\varepsilon)$. Setting $E_* := X_{s_*}(E_0^\delta)$ completes the proof. $\square$

---

### 8. Finite-Time Heat-Kernel Log-Besov Energy for $BV$ Shears (Theorem E)

Let $p_s(z) := \sum_{n\in\mathbb{Z}^2} \frac{1}{4\pi s} e^{-|z+n|^2/(4s)} = \sum_{k\in\mathbb{Z}^2} e^{-4\pi^2|k|^2 s} e^{2\pi i k\cdot z}$ be the heat kernel on $\mathbb{T}^2$. Define the scale-$s$ variance deficit and isotropic heat-kernel Log-Besov energy of $g\in L^\infty(\mathbb{T}^2)$:
$$
V_s(g) := \|g\|_{L^2(\mathbb{T}^2)}^2 - \|g * p_s\|_{L^2(\mathbb{T}^2)}^2 = \frac{1}{2}\iint_{\mathbb{T}^2\times\mathbb{T}^2} p_{2s}(x-y)\,|g(x)-g(y)|^2\,dx\,dy,
$$
$$
\mathcal{F}_\varepsilon(g) := \int_{\varepsilon^2}^1 V_s(g)\,\frac{ds}{s} = \sum_{k\in\mathbb{Z}^2\setminus\{0\}} \left(\int_{\varepsilon^2}^1 \big(1 - e^{-8\pi^2|k|^2 s}\big)\frac{ds}{s}\right)|\hat g(k)|^2.
$$

#### Lemma 8.1 (Mixing Bounds for $\mathcal{F}_\varepsilon$)
For $E_0 = \{0 < y < 1/2\}$ and any $(\varepsilon,\kappa)$-mixed set $E_1\subset\mathbb{T}^2$ ($0 < \varepsilon < 1/4$):
$$
\mathcal{F}_\varepsilon(\mathbf{1}_{E_0}) \le 4, \qquad \mathcal{F}_\varepsilon(\mathbf{1}_{E_1}) \ge \kappa(1-\kappa)\log(1/\varepsilon).
$$

*Proof.*
For $E_0$, $\int_{\mathbb{T}^2}|\mathbf{1}_{E_0}(x)-\mathbf{1}_{E_0}(x-z)|^2\,dx \le 2|z_2|$, so $V_s(\mathbf{1}_{E_0}) \le \int_{\mathbb{R}} \frac{e^{-w^2/(8s)}}{\sqrt{8\pi s}}|w|\,dw = \frac{2\sqrt{2}}{\sqrt{\pi}}\sqrt{s} < 2\sqrt{s}$, giving $\mathcal{F}_\varepsilon(\mathbf{1}_{E_0}) \le \int_0^1 2s^{-1/2}\,ds = 4$.

For $E_1$, let $g = \mathbf{1}_{E_1}$ and $\chi_\varepsilon = |B_\varepsilon|^{-1}\mathbf{1}_{B_\varepsilon}$. By $(\varepsilon,\kappa)$-mixing, $\kappa \le g*\chi_\varepsilon \le 1-\kappa$ everywhere, so $\|g\|_{L^2}^2 - \|g*\chi_\varepsilon\|_{L^2}^2 = \int (g*\chi_\varepsilon)(1 - g*\chi_\varepsilon)\,dx \ge \kappa(1-\kappa)$. For every $s \ge \varepsilon^2$ and every $k\in\mathbb{Z}^2$:
- if $2\pi|k|\varepsilon > 1$, then $8\pi^2|k|^2 s > 2$, so $1 - e^{-8\pi^2|k|^2 s} \ge 1 - e^{-2} > \frac{1}{2}(1 - \widehat{\chi_\varepsilon}(k)^2)$;
- if $2\pi|k|\varepsilon \le 1$, then $1 - \widehat{\chi_\varepsilon}(k) = \frac{1}{|B_\varepsilon|}\int_{B_\varepsilon}(1-\cos(2\pi k\cdot z))\,dz \le \pi^2|k|^2\varepsilon^2 \le \pi^2|k|^2 s$, so $1 - \widehat{\chi_\varepsilon}(k)^2 \le 2\pi^2|k|^2 s$, while $1 - e^{-8\pi^2|k|^2 s} \ge \min(4\pi^2|k|^2 s, 1-e^{-1}) \ge \frac{1}{2}(1 - \widehat{\chi_\varepsilon}(k)^2)$.

Summing over $k$ against $|\hat g(k)|^2$ gives $V_s(\mathbf{1}_{E_1}) \ge \frac{1}{2}\kappa(1-\kappa)$ for all $s\in[\varepsilon^2,1]$, and integrating $\int_{\varepsilon^2}^1 \frac{ds}{s} = 2\log(1/\varepsilon)$ yields $\mathcal{F}_\varepsilon(\mathbf{1}_{E_1}) \ge \kappa(1-\kappa)\log(1/\varepsilon)$. $\square$

---

#### Theorem E (Finite-Time Log-Besov Energy Bound for Arbitrary Single $BV$ Shears)
Let $e = (p,q)/\sqrt{p^2+q^2}\in\mathbb{S}^1$ be any rational unit direction ($\gcd(p,q)=1$, transverse period $T = (p^2+q^2)^{-1/2}$), and let $S(x) = x + f(x\cdot e^\perp)e \pmod{\mathbb{Z}^2}$ be a $BV$ shear with $T$-periodic $f\in BV(\mathbb{R})$ and cost $A := \frac{1}{T}|Df|([0,T))$. Then for every $0 < \varepsilon < 1/4$ and every $g\in L^\infty(\mathbb{T}^2)$:
$$
\big|\mathcal{F}_\varepsilon(g\circ S^{-1}) - \mathcal{F}_\varepsilon(g)\big|
\;\le\; 9\,\|g\|_{L^\infty(\mathbb{T}^2)}^2\, I(4A)
\;=\; 9\,\|g\|_{L^\infty(\mathbb{T}^2)}^2\left(\log(1+4A) + 4A\log\left(1 + \frac{1}{4A}\right)\right).
$$

*Proof.*
Parametrize $\mathbb{T}^2$ area-preservingly by $(u,w)\in[0,L)\times[0,T)$ via $x = ue + we^\perp$ where $L = 1/T = \sqrt{p^2+q^2}$. Expand $g(ue+we^\perp) = \sum_{k\in\mathbb{Z}} \hat g_e(k,w) e^{2\pi i \xi_k u}$ with $\xi_k := k/L = kT$, so $\sum_{k\in\mathbb{Z}}|\hat g_e(k,w)|^2 = \frac{1}{L}\int_0^L |g(ue+we^\perp)|^2\,du \le \|g\|_{L^\infty}^2$. Writing $V_s(g) = \frac{1}{2}\int_{\mathbb{T}^2}\int_{\mathbb{R}^2}\frac{e^{-|z|^2/(8s)}}{8\pi s}|g(x)-g(x-z)|^2\,dz\,dx$, rotating $z = \alpha e + \beta e^\perp$, and applying Parseval in $u$ gives
$$
V_s(g) = \int_0^T\int_{-\infty}^\infty \frac{e^{-\beta^2/(8s)}}{\sqrt{8\pi s}}\sum_{k\in\mathbb{Z}}\Big(|\hat g_e(k,w)|^2 - e^{-8\pi^2\xi_k^2 s}\,\hat g_e(k,w)\overline{\hat g_e(k,w-\beta)}\Big)\,d\beta\,\frac{dw}{T}.
$$
For $g_1 := g\circ S^{-1}$, we have $\widehat{g_1}_e(k,w) = e^{-2\pi i \xi_k f(w)}\hat g_e(k,w)$. The diagonal terms $|\hat g_e|^2$ and the $k=0$ mode cancel identically in $\mathcal{F}_\varepsilon(g_1)-\mathcal{F}_\varepsilon(g)$, leaving
$$
\mathcal{F}_\varepsilon(g_1) - \mathcal{F}_\varepsilon(g)
= \sum_{k\neq 0}\int_0^T\int_{-\infty}^\infty \left(\int_{\varepsilon^2}^1 e^{-8\pi^2\xi_k^2 s}\frac{e^{-\beta^2/(8s)}}{\sqrt{8\pi s}}\,\frac{ds}{s}\right)\Big(1 - e^{-2\pi i \xi_k(f(w)-f(w-\beta))}\Big)\hat g_e(k,w)\overline{\hat g_e(k,w-\beta)}\,d\beta\,\frac{dw}{T}.
$$
Using $|\hat g_e(k,w)\overline{\hat g_e(k,w-\beta)}| \le \frac{1}{2}|\hat g_e(k,w)|^2 + \frac{1}{2}|\hat g_e(k,w-\beta)|^2$, symmetry in $(w,w-\beta)$, and
$$
\big|1 - e^{-2\pi i \xi_k(f(w)-f(w-\beta))}\big| \le 2\min\big(1,\, \pi|\xi_k|\,|f(w)-f(w-\beta)|\big) \le 2\min\big(1,\, 2\pi|\xi_k|\,|\beta|\,M_{\mathbb{R}}(|Df|)(w)\big),
$$
we bound $|\mathcal{F}_\varepsilon(g_1)-\mathcal{F}_\varepsilon(g)| \le \sum_{k\neq 0}\frac{1}{T}\int_0^T R_k(w)\,|\hat g_e(k,w)|^2\,dw$, where (substituting $v = \beta/\sqrt{8s}$ and $t = 8\pi^2\xi_k^2 s$, which eliminates both $\xi_k$ and $\varepsilon$ completely!):
$$
R_k(w) \le \frac{2}{\sqrt{\pi}}\int_0^\infty e^{-t}\left(\int_{-\infty}^\infty e^{-v^2}\min\big(1,\; 2\sqrt{t}\,|v|\,M_{\mathbb{R}}(|Df|)(w)\big)\,dv\right)\frac{dt}{t} =: J\big(M_{\mathbb{R}}(|Df|)(w)\big).
$$
Evaluating $J(M)$ explicitly:
- For $0\le M\le 1$: $\min \le 2\sqrt{t}|v|M$ gives $J(M) \le \frac{4M}{\sqrt{\pi}}\int_0^\infty e^{-t}t^{-1/2}\,dt = 4M \le 6\log(1+M)$.
- For $M > 1$: splitting at $t_0 = \frac{1}{4M^2}$ and $t_1 = 1$ gives $J(M) \le \frac{4}{\sqrt{\pi}} + 2\log(4M^2) + 2 e^{-1} < 5.78 + 4\log M \le 9\log(1+M)$.

Hence $R_k(w) \le 9\log(1 + M_{\mathbb{R}}(|Df|)(w))$ uniformly in $k\neq 0$ and $\varepsilon$. Summing over $k\neq 0$ (using $\sum_{k\neq 0}|\hat g_e(k,w)|^2 \le \|g\|_{L^\infty}^2$) and integrating via the period-independent weak-$L^1$ bound $\frac{1}{T}|\{M_{\mathbb{R}}(|Df|) > s\}| \le \min(1, 4A/s)$ from Theorem B yields
$$
\big|\mathcal{F}_\varepsilon(g_1)-\mathcal{F}_\varepsilon(g)\big| \le 9\|g\|_{L^\infty}^2 \frac{1}{T}\int_0^T \log\big(1 + M_{\mathbb{R}}(|Df|)(w)\big)\,dw \le 9\|g\|_{L^\infty}^2 I(4A). \qquad \square
$$

*Remarks on Theorem E:*
1. Theorem E gives an **independent Eulerian/Fourier proof** of Theorem B (with explicit constants) by telescoping $\mathcal{F}_\varepsilon(g_k) - \mathcal{F}_\varepsilon(g_{k-1})$ and applying Lemma 8.1.
2. It reveals the exact analytical mechanism behind **Obstruction 4 (Counterexample 3)**: differentiating at $t=0$ replaces $1 - e^{-2\pi i \xi_k t \Delta f}$ by its unbounded linearization $2\pi i \xi_k t \Delta f$, destroying the $\min(1, \cdot)$ cap that yields convergence of $J(M)$.
3. **Adversarial Numerical Stress Test (`test_lb_adversarial.py`):** Up to $n = 512$, `F(E0)` saturates at $\approx 4.50$, the single cost-1 step shear `F(2x2) - F(E0)` saturates at $\approx 1.75$, and `F(cb) - F(E0)` grows linearly as $\pi\log 2 \cdot \log_2 n$ (`10.1781` at $n=512$). Greedy adversarial optimization over $K = n/2$ elementary strip shifts of total cost $1$ (starting from $E_0$, Counterexample 3, diagonal/vertical stripes, $2\times 2$ and $4\times 4$ checkerboards on $n = 8, 16, 32, 64$) never exceeds the single cost-1 step shear (`d(E0) = 0.401, 0.679, 0.970, 1.221`, matching `F(2x2)-F(E0)` identically). Thus the finite-time unit-cost Log-Besov conjecture $|\mathcal{F}_\varepsilon(g\circ Z_1^{-1}) - \mathcal{F}_\varepsilon(g)| \le C_0$ (for $\mathcal{E}(v)\le 1$ and $g\in\{0,1\}$) remains completely open and strongly supported—and directly implies Bressan's full conjecture by telescoping Lemma 8.1.

---

### 9. Exact Variance-Scale Propagation (Theorem F) and Scale-Invariant Continuity at Small Cost (Theorem G)

For any area-preserving map $Z : \mathbb{T}^2 \to \mathbb{T}^2$ and scales $r, R > 0$, define the scale-invariant pairwise dispersion modulus
$$
\omega(Z; r, R) := \iint_{\mathbb{T}^2\times\mathbb{T}^2} p_{r^2}(x-y)\,\min\left(1,\; \frac{d_{\mathbb{T}^2}(Z(x), Z(y))}{R}\right) dx\,dy.
$$

#### Theorem F (Exact Variance-Scale Propagation from Pairwise Modulus)
Let $Z : \mathbb{T}^2 \to \mathbb{T}^2$ be any Lebesgue measure-preserving map, $g:\mathbb{T}^2\to[0,1]$ any measurable function, and $r, R > 0$. Then
$$
V_{r^2}(g\circ Z) \;\le\; V_{R^2}(g) \;+\; 2\,\omega(Z; r, R).
$$

*Proof.*
Let $g_S := g * p_S$ ($S := R^2$). Expanding the square confirms $V_{r^2}(g\circ Z) = \iint p_{r^2}(x-y)|g(Z(y)) - ((g\circ Z)*p_{r^2})(x)|^2\,dy\,dx$. Since for each $x$, the constant $c = ((g\circ Z)*p_{r^2})(x)$ minimizes $\int p_{r^2}(x-y)|g(Z(y)) - c|^2\,dy$, replacing $c$ by $g_S(Z(x))$ gives
$$
V_{r^2}(g\circ Z) \le \iint_{\mathbb{T}^2\times\mathbb{T}^2} p_{r^2}(x-y)\,\big|g(Z(y)) - g_S(Z(x))\big|^2\,dy\,dx.
$$
For any $u,v,w\in[0,1]$, $(u-w)^2 - (u-v)^2 = (v-w)(2u-v-w) \le 2|v-w|$. Applying this with $u = g(Z(y))$, $v = g_S(Z(y))$, $w = g_S(Z(x))$ yields
$$
\big|g(Z(y)) - g_S(Z(x))\big|^2 \le \big|g(Z(y)) - g_S(Z(y))\big|^2 + 2\big|g_S(Z(y)) - g_S(Z(x))\big|.
$$
For the first term, measure preservation of $Z$ and $(1-t)^2 \le 1-t^2$ for $t = \widehat{p_S}(k) = e^{-4\pi^2|k|^2 S}\in(0,1]$ give
$$
\int_{\mathbb{T}^2} |g(Z(y)) - g_S(Z(y))|^2\,dy = \sum_{k\in\mathbb{Z}^2} \big(1 - \widehat{p_S}(k)\big)^2|\hat g(k)|^2 \le \sum_{k\in\mathbb{Z}^2} \big(1 - \widehat{p_S}(k)^2\big)|\hat g(k)|^2 = V_{R^2}(g).
$$
For the second term, since $0\le g_S\le 1$ and $\|\nabla p_S\|_{L^1(\mathbb{T}^2)} \le \int_{\mathbb{R}^2}\frac{|w|}{2S}\frac{e^{-|w|^2/(4S)}}{4\pi S}\,dw = \frac{\sqrt{\pi}}{2\sqrt{S}} < \frac{1}{R}$, we have $|g_S(Z(y)) - g_S(Z(x))| \le \min\big(1, d_{\mathbb{T}^2}(Z(x), Z(y))/R\big)$. Integrating against $p_{r^2}(x-y)\,dx\,dy$ proves Theorem F. $\square$

*Immediate Consequence (Reduction to Scale-Invariant Decay at Unit Cost):* If there exists ANY function $\psi(\Lambda) \to 0$ as $\Lambda\to\infty$ such that $\omega(Z_1; R/\Lambda, R) \le \psi(\Lambda)$ for all unit-cost divergence-free flows $Z_1\in\mathcal{B}_1$ and all $R\in(0,1/4]$, then iterating Theorem F across $M = \lceil\mathcal{E}(b)\rceil$ unit-cost steps with geometric scales $R_k = R_0 (\varepsilon/R_0)^{k/M}$ ($R_0 = c\kappa^2$) immediately yields
$$
\frac{1}{4}\kappa(1-\kappa) \;\le\; V_{\varepsilon^2}(\mathbf{1}_{X_1(E_0)}) - V_{R_0^2}(\mathbf{1}_{E_0}) \;\le\; 2 M\,\psi\Big((R_0/\varepsilon)^{1/M}\Big),
$$
giving an **explicit quantitative lower bound** on $\mathcal{E}(b)$ (for example, the critical scaling $\psi(\Lambda) = C/\log\Lambda$ yields $\mathcal{E}(b) \ge c(\kappa)\sqrt{\log(1/\varepsilon)}$).

---

#### Theorem G (Unconditional Scale-Invariant Continuity at Small Cost for All $L^1_t W^{1,1}_x$ Divergence-Free Flows)
There exists a universal constant $C_* < \infty$ such that for every $\varepsilon_0 > 0$,
$$
\limsup_{\Lambda\to\infty} \sup_{R\in(0,1/4]} \sup_{\substack{\operatorname{div}_x v = 0 \\ \mathcal{E}(v) \le \varepsilon_0}} \omega\big(Z_1;\, R/\Lambda,\, R\big) \;\le\; C_*\,\varepsilon_0.
$$
Equivalently, for every $\eta\in(0,1/4)$, setting $\varepsilon_0(\eta) := \eta / (2 C_*)$, there exists $\Lambda(\eta) < \infty$ such that every smooth divergence-free flow $Z_t$ with $\mathcal{E}(v) \le \varepsilon_0(\eta)$ satisfies $\omega(Z_1; R/\Lambda(\eta), R) \le \eta$ and $V_{(R/\Lambda(\eta))^2}(g\circ Z_1) \le V_{R^2}(g) + 2\eta$ uniformly over all $R\in(0,1/4]$ and all measurable $g:\mathbb{T}^2\to[0,1]$.

*Proof.*
Let $C_S$ be the 2D Sobolev–Poincaré constant on the disk $B_{10}(0)$: $\|u\|_{L^2(B_{10})} \le C_S\|Du\|_{L^1(B_{10})}$ whenever $\int_{B_{10}} u = 0$ (scale-invariant in 2D). Set $C_1 := \frac{2 C_S}{7\sqrt{\pi}}$ and $C_* := 800\pi C_1$.

Suppose for contradiction that for some $\varepsilon_0 > 0$ and $\eta > C_*\varepsilon_0$, there exist sequences $\Lambda_n\to\infty$, $R_n\in(0,1/4]$, and smooth divergence-free flows $X_t^{(n)}$ generated by $b_n$ with $\mathcal{E}(b_n)\le\varepsilon_0$, such that $\omega(X_1^{(n)}; r_n, R_n) \ge \eta$ where $r_n := R_n/\Lambda_n$.

If a subsequence has $R_n \ge c_0 > 0$, then $r_n \to 0$ and Theorem A.2(2) ($L^1$-precompactness of $\mathcal{B}_{\varepsilon_0}$) immediately forces $\omega(X_1^{(n)}; r_n, c_0) \to 0$, a contradiction. Thus $R_n \to 0$, and for all large $n$ we have $20 R_n < 1/2$.

**Step 1 (Co-moving ball-averaged blow-up and pointwise trade-off selection).** Define the smoothed velocity $\bar b_{10 R_n}(t, w) := (b_n(t,\cdot) * \chi_{10 R_n})(w)$. Since convolution commutes with divergence, $\operatorname{div}_w \bar b_{10 R_n} = 0$, so the ODE $\dot c_{x_0}(t) = \bar b_{10 R_n}(t, c_{x_0}(t))$, $c_{x_0}(0) = x_0$, defines an **area-preserving** smooth flow $x_0 \mapsto c_{x_0}(t)$ on $\mathbb{T}^2$. For each $x_0\in\mathbb{T}^2$, define the local blown-up cost
$$
E_n(x_0) := \frac{1}{R_n^2}\int_0^1\int_{B_{10 R_n}(c_{x_0}(t))} |D_x b_n(t,w)|\,dw\,dt,
$$
and the ball-averaged dispersion $\bar\omega_n(x_0) := \frac{1}{|B_{R_n}|}\int_{B_{R_n}(x_0)} \omega_n(x)\,dx \in [0,1]$ (where $\omega_n(x) = \int p_{r_n^2}(x-y)\min(1, d(X_1^{(n)}(x),X_1^{(n)}(y))/R_n)\,dy$). By Fubini and $\det Dc_{x_0}(t) \equiv 1$,
$$
\int_{\mathbb{T}^2} \bar\omega_n(x_0)\,dx_0 = \omega(X_1^{(n)}; r_n, R_n) \ge \eta, \qquad
\int_{\mathbb{T}^2} E_n(x_0)\,dx_0 = 100\pi\,\mathcal{E}(b_n) \le 100\pi\,\varepsilon_0.
$$
Consider $F_n(x_0) := \bar\omega_n(x_0) - 4 C_1 E_n(x_0)$. Its integral satisfies $\int_{\mathbb{T}^2} F_n(x_0)\,dx_0 \ge \eta - 400\pi C_1\varepsilon_0 = \eta - \frac{1}{2}C_*\varepsilon_0 > \frac{\eta}{2}$. Hence for each $n$ there exists a single center $x_0^{(n)}\in\mathbb{T}^2$ with $F_n(x_0^{(n)}) \ge \eta/2$, which implies both:
1. $E_n(x_0^{(n)}) \le \frac{1}{4 C_1}$ (since $\bar\omega_n \le 1$), uniformly bounded independent of $n$;
2. $\bar\omega_n(x_0^{(n)}) - 2 C_1 E_n(x_0^{(n)}) = F_n(x_0^{(n)}) + 2 C_1 E_n(x_0^{(n)}) \ge \eta/2$.

**Step 2 (Escape bound for the blown-up flow).** Around $c_n(t) := c_{x_0^{(n)}}(t)$, define the rescaled velocity on $B_{10}(0)$:
$$
\tilde b_n(t, z) := \frac{b_n\big(t,\, c_n(t) + R_n z\big) - \bar b_{10 R_n}\big(t,\, c_n(t)\big)}{R_n}.
$$
Then $\operatorname{div}_z \tilde b_n = 0$, $\int_{B_{10}(0)} \tilde b_n(t,z)\,dz = 0$ for all $t\in[0,1]$, and $\int_0^1 \|D_z \tilde b_n(t)\|_{L^1(B_{10})}\,dt = E_n(x_0^{(n)}) \le \frac{1}{4C_1}$. The rescaled trajectory $\tilde X_t^{(n)}(y) := (X_t^{(n)}(x_0^{(n)} + R_n y) - c_n(t))/R_n$ satisfies $\partial_t \tilde X_t^{(n)}(y) = \tilde b_n(t, \tilde X_t^{(n)}(y))$ as long as $|\tilde X_t^{(n)}(y)| < 10$.

Let $S_n' := \{y\in B_2(0) : \sup_{t\in[0,1]} |\tilde X_t^{(n)}(y)| < 9\}$ and $\sigma(y) := \inf\{t\in[0,1] : |\tilde X_t^{(n)}(y)| \ge 9\}$. Every $y\in B_2(0)\setminus S_n'$ travels distance at least $9 - 2 = 7$, so integrating over $B_2(0)\setminus S_n'$, changing variables $z = \tilde X_t^{(n)}(y) \in \tilde X_t^{(n)}(B_2(0))\cap B_9(0)$ (a set of area $\le |B_2(0)| = 4\pi$ since $\det D\tilde X_t^{(n)} \equiv 1$), and applying Cauchy–Schwarz + Sobolev–Poincaré on $B_{10}(0)$:
$$
7\,|B_2(0)\setminus S_n'|
\le \int_0^1 \int_{\tilde X_t^{(n)}(B_2(0))\cap B_9(0)} |\tilde b_n(t,z)|\,dz\,dt
\le 2\sqrt{\pi}\int_0^1 \|\tilde b_n(t)\|_{L^2(B_{10})}\,dt
\le 2\sqrt{\pi}\, C_S\, E_n(x_0^{(n)}).
$$
Dividing by $7|B_1(0)| = 7\pi$ yields the escape fraction bound
$$
p_{\text{esc}}^{(n)} := \frac{|B_2(0)\setminus S_n'|}{|B_1(0)|} \le \frac{2 C_S}{7\sqrt{\pi}}\,E_n(x_0^{(n)}) = C_1 E_n(x_0^{(n)}).
$$

**Step 3 (Local time reparametrization, streamfunction cutoff, and contradiction with Theorem A.2).** Reparametrize time $t\mapsto\tau_n(t)\in[0,1]$ as in Lemma 1.1 so that the reparametrized velocity $\hat b_n(\tau, z)$ satisfies $\|D_z\hat b_n(\tau)\|_{L^1(B_{10})} \le E_n(x_0^{(n)}) + 1 \le \frac{1}{4C_1} + 1$ for all $\tau\in[0,1]$, keeping $\int_{B_{10}} \hat b_n = 0$, $\operatorname{div}_z\hat b_n = 0$, and the same time-1 map $\hat X_1^{(n)} = \tilde X_1^{(n)}$. Because $B_{10}(0)$ is simply connected, there is a unique smooth streamfunction $\hat\psi_n(\tau,\cdot)$ on $B_{10}(0)$ with $\nabla^\perp\hat\psi_n = \hat b_n$ and $\int_{B_{10}}\hat\psi_n = 0$; by Sobolev–Poincaré and Poincaré on $B_{10}(0)$, $\|\hat b_n(\tau)\|_{L^2(B_{10})}$ and $\|\hat\psi_n(\tau)\|_{L^2(B_{10})}$ are uniformly bounded independent of $n$ and $\tau$.

Fix a smooth cutoff $\chi\in C_c^\infty(B_{10}(0))$ with $\chi\equiv 1$ on $B_9(0)$, and define $\hat b_n^{\text{cut}}(\tau, z) := \nabla^\perp\big(\chi(z)\hat\psi_n(\tau,z)\big)$, extended by $0$ to the torus $\mathbb{T}_{20}^2 := (\mathbb{R}/20\mathbb{Z})^2$. Then:
- $\operatorname{div}_z \hat b_n^{\text{cut}} \equiv 0$ and $\int_{\mathbb{T}_{20}^2} \hat b_n^{\text{cut}} = 0$ (by the divergence theorem);
- $\|D_z \hat b_n^{\text{cut}}(\tau)\|_{L^1(\mathbb{T}_{20}^2)} \le C_0$ uniformly in $n$ and $\tau\in[0,1]$;
- its time-1 flow $\hat X_1^{(n,\text{cut})}$ agrees **identically** with $\hat X_1^{(n)}$ on $S_n'$.

In the integral defining $\bar\omega_n(x_0^{(n)})$, the tail $|y - y'| \ge 1$ (and torus wraparound terms of $p_{r_n^2}$) contributes at most $C e^{-c\Lambda_n^2} \to 0$; the region $\{|y-y'|<1,\; y\notin S_n' \text{ or } y'\notin S_n'\}$ contributes at most $2 p_{\text{esc}}^{(n)}$; and on $y, y'\in S_n'$ we have $d_{\mathbb{T}^2}(X_1^{(n)}(x_0^{(n)}+R_n y), X_1^{(n)}(x_0^{(n)}+R_n y'))/R_n = |\hat X_1^{(n,\text{cut})}(y) - \hat X_1^{(n,\text{cut})}(y')|$ exactly (since $18 R_n < 1/2$). Hence
$$
\frac{1}{|B_1|}\int_{B_1(0)}\int_{\mathbb{R}^2} p_{\Lambda_n^{-2}}(y-y')\,\min\Big(1,\; \big|\hat X_1^{(n,\text{cut})}(y) - \hat X_1^{(n,\text{cut})}(y')\big|\Big)\,dy'\,dy
\ge \bar\omega_n(x_0^{(n)}) - 2 p_{\text{esc}}^{(n)} - C e^{-c\Lambda_n^2}
\ge \frac{\eta}{2} - C e^{-c\Lambda_n^2}.
$$
However, by Theorem A.2(2) (rescaled to $\mathbb{T}_{20}^2$), a subsequence of $\{\hat X_1^{(n,\text{cut})}\}$ converges strongly in $L^1(\mathbb{T}_{20}^2)$ to some $u_*\in L^1(\mathbb{T}_{20}^2)$, which forces the LHS above to converge to $0$ as $\Lambda_n\to\infty$ by $L^1$ translation continuity of $u_*$. Contradiction! $\square$

*Precise Unresolved Step to Quantitative Bounds via Theorems F–G:* Improving the RHS of Theorem G from $C_*\varepsilon_0$ to $o(\varepsilon_0)$ (equivalently, proving that the escape probability $\int_{\mathbb{T}^2} p_{\text{esc}}(x_0; L)\,dx_0 \to 0$ as $L\to\infty$ at fixed unit cost $\mathcal{E}(b)\le 1$) would immediately yield an explicit quantitative lower bound on $\mathcal{E}(b)$ for all divergence-free $L^1_t W^{1,1}_x$ flows via Theorem F. Attempting an un-cut global blow-up on $\mathbb{R}^2$ via dyadic Markov summation yields $E_n(x_0; r) \le \frac{C}{\eta} r^2 \log(2+r)(\log\log(4+r))^2$, which misses the Osgood non-blow-up criterion $\int^\infty \frac{dr}{r\log r} = \infty$ by $(\log\log r)^2$ (and indeed smooth divergence-free $\psi(z_1,z_2) = z_1 z_2 \log(2+|z|)(\log\log(4+|z|))^2$ genuinely blows up all of $B_1(0)$ to $\infty$ in finite time).

---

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

*Unresolved step for autonomous flows:* Every tested autonomous divergence-free flow (straight/tilted shears, vortices, cellular flows, thin saddle fingers) requires $\mathcal{E}(b) \ge c(\kappa)/\varepsilon$, yet converting the action-angle/Gauss–Bonnet identities into a general quantitative lower bound requires controlling mixing across multiple annuli/separatrices and orbits with large $\Lambda_r(s)$.

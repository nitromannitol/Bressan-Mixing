# Single-Interval $L^1$ Geometric Separation and Finite-Time Sheet Multiplicity

Working note, 2026-11-23 UTC (Carbon High). All hypotheses match [README.md, lines 5–11](../../README.md#L5-L11): smooth $b(t,x)$ on $[0,1]\times\mathbb{T}^2$, flow $X_0=\mathrm{id}$, $\dot X_t=b(t,X_t)$, uniform near-incompressibility $\kappa'|E|\le |X_t(E)|\le (\kappa')^{-1}|E|$ for all $t\in[0,1]$, and two-time transition maps $\Phi_{s,t}:=X_t\circ X_s^{-1}$ satisfying
\[
(\kappa')^2 |F| \le |\Phi_{s,t}(F)| \le (\kappa')^{-2}|F| \qquad \forall s,t\in[0,1].
\]

## 1. Stopping-time $L^1$ trajectory separation at a single scale (no maximal function)

Lift $b(\theta,\cdot)$ to a $\mathbb{Z}^2$-periodic field on $\mathbb{R}^2$ and $\Phi_{s,\theta}:\mathbb{R}^2\to\mathbb{R}^2$ to the universal cover with $\Phi_{s,s}=\mathrm{id}$, so $\Phi_{s,\theta}(x+n)=\Phi_{s,\theta}(x)+n$ for $n\in\mathbb{Z}^2$.

**Lemma 1 (Single-interval truncated chordal distortion).** *Fix $0\le s < t \le 1$, any scale $0 < r \le 1/6$ of the form $r = 1/(2N)$ ($N\ge 3$ integer, and by dyadic comparison any $0 < r \le 1/6$ with constant $\times 2$), and any shift $h\in\mathbb{R}^2$ with $|h|\le r$. Then*
\[
\int_{\mathbb{T}^2} \min\!\left(1,\, \frac{|\Phi_{s,t}(x+h)-\Phi_{s,t}(x)-h|}{r}\right) dx
\ \le\ 54\sqrt{2}\,(\kappa')^{-2}\int_s^t\int_{\mathbb{T}^2} |\nabla_x b(\theta,z)|\,dz\,d\theta. \tag{1.1}
\]
*More generally, let $\pi_s$ be any nonnegative measure on $\mathbb{T}^2\times\mathbb{T}^2$ supported on $\{d(x,y)\le r\}$ whose two marginals satisfy $\mu_s^1, \mu_s^2 \le M_0\,dx$. Then*
\[
\iint \min\!\left(1,\, \frac{d(\Phi_{s,t}(x),\Phi_{s,t}(y))}{2r}\right) \mathbf{1}_{\{d(\Phi_{s,t}(x),\Phi_{s,t}(y)) \ge 2r\}}\, d\pi_s(x,y)
\ \le\ 54\sqrt{2}\,M_0(\kappa')^{-2}\int_s^t\int_{\mathbb{T}^2} |\nabla_x b(\theta,z)|\,dz\,d\theta. \tag{1.2}
\]

*Proof of (1.1).* Write $u_\theta(x):=\Phi_{s,\theta}(x)$, $v_\theta(x):=\Phi_{s,\theta}(x+h)$, and $w_\theta(x):=v_\theta(x)-u_\theta(x)\in\mathbb{R}^2$ ($\mathbb{Z}^2$-periodic in $x$). Define the stopping time
\[
\theta_*(x) := \inf\{\theta\in[s,t] : |w_\theta(x)-h|\ge r\}\wedge t.
\]
By continuity of $\theta\mapsto w_\theta(x)$ and $w_s(x)=h$, we always have
\[
\min\!\left(1,\frac{|w_t(x)-h|}{r}\right) \le \frac{|w_{\theta_*(x)}(x)-h|}{r}
\le \frac{1}{r}\int_s^{\theta_*(x)} |b(\theta,v_\theta(x))-b(\theta,u_\theta(x))|\,d\theta,
\]
and for all $\theta\in[s,\theta_*(x)]$, $|w_\theta(x)|\le |w_\theta(x)-h|+|h|\le 2r$.

For each $\theta\in[s,t]$, set $E_\theta:=\{x\in\mathbb{T}^2 : \theta < \theta_*(x)\}$. Partition $\mathbb{T}^2$ into $N^2$ disjoint squares $\{Q_j\}$ of side $2r=1/N$. Since $6r = 3/N \le 1$, each expanded concentric square $3Q_j$ of side $6r$ embeds isometrically into $\mathbb{T}^2$, and every $z\in\mathbb{T}^2$ belongs to exactly $9$ squares $3Q_j$. Set $E_{\theta,j}:=\{x\in E_\theta : u_\theta(x)\in Q_j\,\mathrm{mod}\,\mathbb{Z}^2\}$. On $E_{\theta,j}$, $|v_\theta(x)-u_\theta(x)|\le 2r$ implies $v_\theta(x)\in 3Q_j\,\mathrm{mod}\,\mathbb{Z}^2$. With $\bar b_j := \fint_{3Q_j} b(\theta,z)\,dz$,
\[
\int_{E_{\theta,j}} |b(\theta,v_\theta(x))-b(\theta,u_\theta(x))|\,dx
\le \int_{\{v_\theta\in 3Q_j\}} |b(\theta,v_\theta(x))-\bar b_j|\,dx
+ \int_{\{u_\theta\in Q_j\}} |b(\theta,u_\theta(x))-\bar b_j|\,dx.
\]
For any measurable $F\subset\mathbb{T}^2$, $|\Phi_{s,\theta}^{-1}(F)| = |X_s(X_\theta^{-1}(F))|\le (\kappa')^{-1}|X_\theta^{-1}(F)|\le (\kappa')^{-2}|F|$, and $x\mapsto x+h$ preserves measure. Thus both pushforwards have density at most $(\kappa')^{-2}$ on $3Q_j$. Using the convex-domain $L^1$ Poincaré inequality on $3Q_j$ of diameter $6\sqrt{2}\,r$ ($\int_{3Q_j}|b-\bar b_j|\,dz \le \frac{1}{2}\mathrm{diam}(3Q_j)\int_{3Q_j}|\nabla b|\,dz = 3\sqrt{2}\,r\int_{3Q_j}|\nabla b|\,dz$ by Acosta–Durán),
\[
\sum_j \frac{1}{r}\int_{E_{\theta,j}} |b(\theta,v_\theta(x))-b(\theta,u_\theta(x))|\,dx
\le \frac{2(\kappa')^{-2}}{r}\sum_j 3\sqrt{2}\,r\int_{3Q_j}|\nabla_z b(\theta,z)|\,dz
= 54\sqrt{2}\,(\kappa')^{-2}\int_{\mathbb{T}^2}|\nabla_z b(\theta,z)|\,dz.
\]
Integrating $\theta\in[s,t]$ via Tonelli gives (1.1); (1.2) is identical using stopping at $|v_\theta-u_\theta|=2r$. $\square$

---

## 2. Testing single-interval bounds on three explicit incompressible families ($\kappa'=1$)

Let $B_r := \{x\in\mathbb{T}^2 : \sup_{|h|\le r} |\Phi_{s,t}(x+h)-\Phi_{s,t}(x)-h| \ge r\}$ be the bad set at scale $r$.

### Example 2.1: Smooth shear sheet $T_\tau$
Let $b(x_1,x_2) = (u_\eta(x_2),0)$ on $[0,\tau]$ with transition width $\eta\ll\varepsilon$ at $x_2=0,1/2$, so $\int_0^\tau\|\nabla b\|_{L^1}\,dt = 2\tau$.
- For $r > \tau$, $|T_\tau(x+h)-T_\tau(x)-h|\le \tau < r$ everywhere, so $B_r = \emptyset$!
- For $r \le \tau$, $B_r$ lies in the $r$-tubular neighborhood of $\{x_2=0,1/2\}$, so $|B_r|\le 4r$.
- Summing over all dyadic $r_k = 2^{-k}$: $\sum_{k\ge 1}|B_{2^{-k}}| \le \sum_{2^{-k}\le\tau} 4\cdot 2^{-k} \le 8\tau$.
- Moreover, $\int_{\mathbb{T}^2}\log_+(\mathrm{Lip}_0(T_\tau)(x)/2)\,dx \le 4\int_0^\tau \log((1+\tau/u_2)/2)\,du_2 = (4\log 2)\tau$.

### Example 2.2: Rescaled $m$-iterate linked-twist cell $b_\delta$ (kills $L^1$ Jacobian bounds)
Let $B(t,z)$ be a smooth divergence-free flow compactly supported in $(0,1)^2$ whose time-1 map $\Psi_1$ is an $m$-iterate smooth linked-twist map with $\int_{(0,1)^2}|D\Psi_1(z)|\,dz \ge e^{c_0 m}$ and $\int_0^1\int_{(0,1)^2}|\nabla_z B|\,dz\,dt = C_0 m$. Rescale to $Q_\delta=[0,\delta]^2\subset\mathbb{T}^2$:
\[
b_\delta(t,x) := \delta\,B(t,x/\delta)\mathbf{1}_{Q_\delta}(x), \qquad X_t^\delta(x) = \delta\,\Psi_t(x/\delta)\ \text{on }Q_\delta.
\]
Then $\det DX_t^\delta \equiv 1$, and:
- Action: $\int_0^1\int_{\mathbb{T}^2}|\nabla_x b_\delta|\,dx\,dt = C_0 m \delta^2$.
- $L^1$ Jacobian distortion: $\int_{\mathbb{T}^2}|DX_1^\delta(x)-I|\,dx \ge \delta^2(e^{c_0 m}-2)$. Choosing $m = \delta^{-1}$ as $\delta\downarrow 0$ gives **action $C_0\delta \to 0$ while $\|DX_1^\delta - I\|_{L^1(\mathbb{T}^2)} \to +\infty$**.
- Yet Lemma 1 holds: $B_{2^{-k}}=\emptyset$ for $2^{-k}>2\delta$, and $|B_{2^{-k}}|\le 4\delta^2$ for $e^{-c_0 m}\delta \lesssim 2^{-k} \le 2\delta$ ($\lesssim c_0 m$ scales), so $\sum_k |B_{2^{-k}}| \lesssim c_0 m \delta^2 = \frac{c_0}{C_0}\cdot\mathrm{Action}$ and $\int_{\mathbb{T}^2}\log_+(\mathrm{Lip}_0(X_1^\delta)/2)\,dx \lesssim c_0 m\delta^2 = O(\mathrm{Action})$.

### Example 2.3: Localized Khintchine–Rademacher shear (kills $\sum_k |B_{2^{-k}}| \lesssim \mathrm{Action}$)
Let $r_j(s)=\mathrm{sign}(\sin(2\pi 2^j s))$ and set $\psi'(x_2) = \mathbf{1}_{[0,\tau_0/10]}(x_2)\sum_{j=1}^J \frac{10}{\sqrt{J}}r_j(x_2)$ (smoothed below $2^{-J}$). By Khintchine's inequality on $[0,\tau_0/10]$ (for $2^{-1}\ll \tau_0/10$ or starting $j$ above $\log_2(10/\tau_0)$),
\[
\|\nabla b\|_{L^1(\mathbb{T}^2)} = \|\psi'\|_{L^1} \le \frac{\tau_0}{10}\cdot 10 = \tau_0.
\]
Inside $x_2\in[0,\tau_0/10]$, for every $k\in[J/2,J]$, $|\psi(x_2+2^{-k})-\psi(x_2)|/2^{-k} = |\sum_{j\le k}\frac{10}{\sqrt{J}}r_j(x_2)| \ge 2$ on more than half the interval. Thus $\sum_{k=J/2}^J |B_{2^{-k}}| \ge \frac{J}{2}\cdot\frac{\tau_0}{20} \to +\infty$ as $J\to\infty$, even though $|\bigcup_{k=1}^J B_{2^{-k}}| \le \tau_0/10$!

---

## 3. Explicit answer to Astra's oblique-reflection question: finite-time self-clearing of $W_t$

Consider Astra's oblique reflection plan from [astra/updates.md, lines 5–7](../astra/updates.md#L5-L7) and [astra/pair-scales.md](../astra/pair-scales.md):
$b = (-u_\delta(x_2),0)$ (say shrinking separation, or $+u_\delta$ growing separation; both behave identically over $[0,\tau]$), with initial pairs $x_0=(a,s)$, $y_0=(a-s,-s)$ weighted by $da\,ds$ on $\mathbb{T}\times[\delta,1/8]$ ($\delta \ll \tau \le 1/8$).

1. **Instantaneously at $t=0$:** $d(x_0,y_0)=\sqrt{5}\,s$, so every dyadic annulus $r_j \in [\sqrt{5}\delta, \sqrt{5}/8]$ carries mass $\asymp r_j$ inside $|z_2|\lesssim r_j$. Hence Astra's weight $W_0(z)$ in [astra/pair-scales.md, eq. (2)](../astra/pair-scales.md#L28-L30) has $W_0(a,0) \asymp \log(1/\delta)$ along the entire shear sheet $\{z_2=0\}$.
2. **Over finite time $t\in(0,\tau]$ under the steady shear ($\int_0^\tau\|\nabla b\|_{L^1}\,dt = 2\tau$):**
   At time $t$, $x_t - y_t = (s \mp t, 2s)$, so $d(x_t,y_t) = \sqrt{(s\mp t)^2 + 4s^2}$.
   - **Self-clearing of small scales ($s \le t/2$):** For every pair with $\delta \le s \le t/2$, $|s\mp t|\ge t/2$, so $d(x_t,y_t) \in [t/2, 2t]$! **All** pairs from initial scales $s\in[\delta,t/2]$ have exited every small annulus $r_j < t/2$ and now sit in the single annulus $r_j \asymp t$!
     What is their contribution to $W_t(a,0)$ in that single annulus $r\asymp t$? Since $x_t=(a\mp t, s)$ still sits at vertical distance $s$ from $z_2=0$,
     \[
     (H_t * u_{t,t})(a,0) \asymp \int_\delta^{t/2} ds \int_{-4t}^{4t} \frac{da'}{t\sqrt{(a')^2+s^2}}
     \asymp \frac{1}{t}\int_\delta^{t/2} \log\!\left(\frac{4t}{s}\right) ds \le \int_0^{1/2}\log\!\left(\frac{4}{u}\right)du = O(1)!
     \]
   - **Remaining scales ($s \in (t/2, 1/8]$):** Here $d(x_t,y_t)\asymp s$, so only $\log_2(1/(4t))$ annuli remain occupied, each contributing $O(1)$ to $W_t(a,0)$.
   - **Pointwise bound on the sheet at time $t>0$:**
     \[
     W_t(a,0) \le C\left(1 + \log_+\frac{1}{t}\right) \qquad \text{(independent of $\delta$ for every $t>\delta$!)}.
     \]
   - **Time-integrated charge on $[0,\tau]$:** Since $\int_{\mathbb{T}^2}|\nabla b(t,z)|\,dz = 2$ is concentrated in $|z_2|\le\delta$,
     \[
     \int_0^\tau \int_{\mathbb{T}^2} |\nabla b(t,z)|\,W_t(z)\,dz\,dt
     \le C\int_0^\tau \left(1 + \log_+\frac{1}{\max(t,\delta)}\right) dt
     \le C'\tau\left(1 + \log\frac{1}{\tau}\right). \tag{3.1}
     \]

**Conclusion on Astra's question:** No purely instantaneous spatial rule precludes $W_0\asymp \log(1/\delta)$ on an arbitrarily prepared state (as Astra's calibrated OT example in [astra/optimal-shear.md](../astra/optimal-shear.md) also confirms). **However, along the actual Lagrangian pair evolution $\pi_t$ on a macro-action interval $\tau \asymp 1$, self-advection clears small annuli in time $t\sim r_j$, charging the sheet $O(1)$ times in total ($\tau(1+\log(1/\tau))=O(1)$ at $\tau\asymp 1$)!** To get $\int_0^1\int |\nabla b| W_t\,dz\,dt \gg 1$ with unit total action $\int_0^1\|\nabla b\|_{L^1}\,dt = 1$, a flow *must* split into many micro-impulses $\tau_m \ll 1$ and repeatedly replenish coupled small-scale pairs onto the next active strain sheet.

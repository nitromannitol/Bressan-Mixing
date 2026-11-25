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


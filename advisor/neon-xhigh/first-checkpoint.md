# Research Log: Bressan’s Mixing Conjecture

---

## Checkpoint — 2026-11-24

### 1. Problem Setup and Exact Structural Reductions

Let $\mathbb{T}^2 = \mathbb{R}^2/\mathbb{Z}^2$, $E_0 = \{(x,y)\in\mathbb{T}^2 : 0<y<1/2\}$, and let $X_t$ ($0\le t\le 1$) be the flow of a smooth velocity field $b(t,x)$ starting from $X_0 = \mathrm{id}$, with bounded compression
$$
\lambda \le \det DX_t(x) \le \lambda^{-1} \qquad \forall (t,x)\in [0,1]\times \mathbb{T}^2,
$$
and $(\varepsilon,\kappa)$-mixing at $t=1$:
$$
\kappa |B| \le |B\cap X_1(E_0)| \le (1-\kappa)|B| \qquad \text{for every disk } B\subset\mathbb{T}^2 \text{ of radius } \varepsilon.
$$
Denote the $L^1_t W^{1,1}_x$ cost by
$$
\mathcal{E}(b) := \int_0^1 \int_{\mathbb{T}^2} |D_x b(t,x)| \, dx \, dt.
$$
We seek to prove $\mathcal{E}(b) \ge c(\kappa,\lambda)\log(1/\varepsilon)$ for all sufficiently small $\varepsilon$.

#### Lemma 1.1 (Time Reparametrization and Zero-Mean Reduction)
Without loss of generality, for any $\eta > 0$ we may replace $b$ by a smooth velocity field $\tilde b$ generating a flow $\tilde X_t$ with $\lambda \le \det D\tilde X_t \le \lambda^{-1}$, such that $\tilde X_1(E_0)$ is a rigid translate of $X_1(E_0)$ (hence still $(\varepsilon,\kappa)$-mixed), and:
1. $\|D_x \tilde b(t,\cdot)\|_{L^1(\mathbb{T}^2)} \le \mathcal{E}(b) + \eta$ for all $t\in[0,1]$;
2. $\int_{\mathbb{T}^2} \tilde b(t,x)\,dx = 0$ for all $t\in[0,1]$ (hence $\|\tilde b(t,\cdot)\|_{L^2(\mathbb{T}^2)} \le C_S (\mathcal{E}(b)+\eta)$ by the 2D Sobolev–Poincaré inequality).

*Proof.*
For (1), define the smooth strictly increasing bijection $\tau:[0,1]\to[0,1]$ by
$$
\tau(t) = \frac{1}{\mathcal{E}(b)+\eta}\int_0^t \big(\|D_x b(s,\cdot)\|_{L^1} + \eta\big)\,ds,
$$
and let $t(\tau)$ be its inverse. Setting $X^{(1)}_\tau = X_{t(\tau)}$ yields velocity $b^{(1)}(\tau,x) = t'(\tau)b(t(\tau),x)$, with $\det DX^{(1)}_\tau(x) = \det DX_{t(\tau)}(x)\in[\lambda,\lambda^{-1}]$, $X^{(1)}_1 = X_1$, and
$$
\|D_x b^{(1)}(\tau,\cdot)\|_{L^1} = t'(\tau)\|D_x b(t(\tau),\cdot)\|_{L^1} = \frac{(\mathcal{E}(b)+\eta)\|D_x b(t(\tau),\cdot)\|_{L^1}}{\|D_x b(t(\tau),\cdot)\|_{L^1}+\eta} \le \mathcal{E}(b)+\eta.
$$
For (2), let $a(t) = \int_0^t \int_{\mathbb{T}^2} b^{(1)}(s,y)\,dy\,ds$ and set $\tilde X_t(x) = X^{(1)}_t(x) - a(t)$. Then $\partial_t \tilde X_t(x) = \tilde b(t,\tilde X_t(x))$ with $\tilde b(t,x) = b^{(1)}(t,x+a(t)) - a'(t)$. This preserves $D_x \tilde X_t = D_x X^{(1)}_t$, $\|D_x \tilde b(t,\cdot)\|_{L^1} = \|D_x b^{(1)}(t,\cdot)\|_{L^1}$, enforces $\int_{\mathbb{T}^2}\tilde b(t,x)\,dx = 0$, and translates $X_1(E_0)$ rigidly by $-a(1)$, preserving the mixing condition on all $\varepsilon$-disks. $\square$

---

#### Lemma 1.2 (Backward Flow and Pair-Separation Measure $\mu_0$)
Let $Y_s := X_{1-s}\circ X_1^{-1}$ ($0\le s\le 1$) be the backward flow starting from $Y_0 = \mathrm{id}$ and ending at $Y_1 = X_1^{-1}$. Then:
1. $Y_s$ is the flow of $\hat b(s,x) = -b(1-s,x)$, with $\mathcal{E}(\hat b) = \mathcal{E}(b)$ and $\lambda^2 \le \det DY_s(x) \le \lambda^{-2}$.
2. Setting $\delta := \frac{\kappa\lambda}{16} < \frac{1}{32}$, there exists a nonnegative measure $\mu_0$ on $\mathbb{T}^2\times\mathbb{T}^2$ satisfying:
   - $\pi_1\#\mu_0 \le \mathcal{L}^2$ and $\pi_2\#\mu_0 \le \mathcal{L}^2$;
   - $\mu_0(\mathbb{T}^2\times\mathbb{T}^2) \ge \frac{\kappa^2}{32}$;
   - $|w_1 - w_2| \le 2\varepsilon$ and $|Y_1(w_1) - Y_1(w_2)| \ge 2\delta = \frac{\kappa\lambda}{8}$ for all $(w_1,w_2)\in\operatorname{supp}(\mu_0)$.

*Proof.*
Statement (1) follows from $\det DY_s(x) = \det DX_{1-s}(X_1^{-1}(x)) / \det DX_1(X_1^{-1}(x)) \in [\lambda^2,\lambda^{-2}]$.
For (2), let $\mathcal{N}_\delta = \{z\in\mathbb{T}^2 : \operatorname{dist}(z,\partial E_0) < \delta\}$. Since $\partial E_0 = \{y=0\}\cup\{y=1/2\}$, $|\mathcal{N}_\delta| = 4\delta$. Because $\det DX_1 \le \lambda^{-1}$, the image $B_{\mathrm{bad}} := X_1(\mathcal{N}_\delta)$ satisfies $|B_{\mathrm{bad}}| \le 4\lambda^{-1}\delta = \kappa/4$.
By Fubini's theorem,
$$
\int_{\mathbb{T}^2} \frac{|B_\varepsilon(z)\cap B_{\mathrm{bad}}|}{|B_\varepsilon|}\,dz = |B_{\mathrm{bad}}| \le \frac{\kappa}{4}.
$$
By Markov's inequality, the set $Z_{\mathrm{good}} := \{z\in\mathbb{T}^2 : |B_\varepsilon(z)\cap B_{\mathrm{bad}}| \le \frac{\kappa}{2}|B_\varepsilon|\}$ has measure $|Z_{\mathrm{good}}| \ge 1/2$.
Set $E_1^{\mathrm{int}} := X_1(E_0\setminus\mathcal{N}_\delta)$ and $(E_1^c)^{\mathrm{int}} := X_1(E_0^c\setminus\mathcal{N}_\delta)$. For every $z\in Z_{\mathrm{good}}$, the $(\varepsilon,\kappa)$-mixing condition implies
$$
|B_\varepsilon(z)\cap E_1^{\mathrm{int}}| \ge \frac{\kappa}{2}|B_\varepsilon|, \qquad |B_\varepsilon(z)\cap (E_1^c)^{\mathrm{int}}| \ge \frac{\kappa}{2}|B_\varepsilon|.
$$
Define
$$
d\mu_0(w_1,w_2) := \frac{1}{|B_{2\varepsilon}|}\mathbf{1}_{|w_1-w_2|\le 2\varepsilon}\mathbf{1}_{E_1^{\mathrm{int}}}(w_1)\mathbf{1}_{(E_1^c)^{\mathrm{int}}}(w_2)\,dw_1\,dw_2.
$$
Clearly $\pi_1\#\mu_0 \le \mathcal{L}^2$ and $\pi_2\#\mu_0 \le \mathcal{L}^2$. Integrating over $z\in Z_{\mathrm{good}}$, each pair $(w_1,w_2)$ with $|w_1-w_2|\le 2\varepsilon$ belongs to $B_\varepsilon(z)^2$ for a set of $z$ of measure $|B_\varepsilon(w_1)\cap B_\varepsilon(w_2)| \le |B_\varepsilon|$, hence
$$
\iint_{|w_1-w_2|\le 2\varepsilon} \mathbf{1}_{E_1^{\mathrm{int}}}(w_1)\mathbf{1}_{(E_1^c)^{\mathrm{int}}}(w_2)\,dw_1\,dw_2 \ge \frac{1}{|B_\varepsilon|}\int_{Z_{\mathrm{good}}} \frac{\kappa^2}{4}|B_\varepsilon|^2\,dz \ge \frac{\kappa^2}{8}|B_\varepsilon| = \frac{\kappa^2}{32}|B_{2\varepsilon}|.
$$
Thus $\mu_0(\mathbb{T}^2\times\mathbb{T}^2) \ge \kappa^2/32$. Finally, for $(w_1,w_2)\in\operatorname{supp}(\mu_0)$, we have $Y_1(w_1)\in E_0\setminus\mathcal{N}_\delta = \{\delta \le y \le \frac{1}{2}-\delta\}$ and $Y_1(w_2)\in E_0^c\setminus\mathcal{N}_\delta = \{\frac{1}{2}+\delta \le y \le 1-\delta\}$, so $|Y_1(w_1)-Y_1(w_2)| \ge 2\delta = \frac{\kappa\lambda}{8}$. $\square$

---

#### Proposition 1.3 (Reduction to Unit-Cost Log-Dispersion and Kantorovich Duality)
Consider the following statements for flows $Z_t$ ($0\le t\le 1$) with unit cost $\mathcal{E}(v) \le 1$ and bounded compression $\mu \le \det DZ_t \le \mu^{-1}$:

- **Statement $(\star)$ (Unit-Cost Pairwise Log-Dispersion):** There exists $C_0(\mu) < \infty$ (independent of $\varepsilon>0$ and $v$) such that for every nonnegative measure $\nu$ on $\mathbb{T}^2\times\mathbb{T}^2$ with $\pi_1\#\nu, \pi_2\#\nu \le \mathcal{L}^2$,
  $$
  \iint_{\mathbb{T}^2\times\mathbb{T}^2} \log^+\left(\frac{|Z_1(x)-Z_1(y)|+\varepsilon}{|x-y|+\varepsilon}\right) d\nu(x,y) \le C_0(\mu).
  $$
- **Statement $(\star\star)$ (Strong $L^1$ Exponential Lusin–Lipschitz):** There exists $C_1(\mu) < \infty$ such that for every unit-cost flow $Z_t$, there exists a nonnegative function $\phi\in L^1(\mathbb{T}^2)$ with $\|\phi\|_{L^1(\mathbb{T}^2)} \le C_1(\mu)$ satisfying
  $$
  |Z_1(x)-Z_1(y)| \le |x-y|\, e^{\phi(x)+\phi(y)} \qquad \forall x,y\in\mathbb{T}^2.
  $$
- **Statement $(\star\star\star)$ (Weak Lusin–Lipschitz at Unit Cost):** For every $\eta\in(0,1/2)$, there exists $L(\eta,\mu) < \infty$ such that for every unit-cost flow $Z_t$, there is a measurable set $G\subset\mathbb{T}^2$ with $|G| \ge 1-\eta$ and $\operatorname{Lip}(Z_1|_G) \le L(\eta,\mu)$.

Then:
1. $(\star)$ and $(\star\star)$ are equivalent (with $C_1(\mu) = C_0(\mu)$).
2. $(\star)$ implies Bressan's full conjecture: $\mathcal{E}(b) \ge c(\kappa,\lambda)\log(1/\varepsilon)$.
3. $(\star\star\star)$ implies $M \log L(\eta/M, \lambda^2) \ge \log\left(\frac{\kappa\lambda}{16\varepsilon}\right)$ where $M = \lceil \mathcal{E}(b)\rceil$ and $\eta = c\kappa\lambda^2$. In particular:
   - $L(\eta,\mu) \le e^{C(\mu)/\eta}$ implies $\mathcal{E}(b) \ge c(\kappa,\lambda)\sqrt{\log(1/\varepsilon)}$;
   - any finite $L(\eta,\mu)$ implies $\mathcal{E}(b) \to \infty$ as $\varepsilon \to 0$.

*Proof.*
**(1) Equivalence of $(\star)$ and $(\star\star)$:**
($(\star\star)\Rightarrow(\star)$) If $|Z_1(x)-Z_1(y)| \le |x-y|e^{\phi(x)+\phi(y)}$, then since $e^{\phi(x)+\phi(y)}\ge 1$,
$$
\frac{|Z_1(x)-Z_1(y)|+\varepsilon}{|x-y|+\varepsilon} \le e^{\phi(x)+\phi(y)},
$$
so integrating against any $\nu$ with marginals $\le \mathcal{L}^2$ yields $\iint \log^+\left(\frac{|Z_1(x)-Z_1(y)|+\varepsilon}{|x-y|+\varepsilon}\right)d\nu \le 2\|\phi\|_{L^1}$.

($(\star)\Rightarrow(\star\star)$) For fixed $\varepsilon>0$, let $c_\varepsilon(x,y) := \log^+\left(\frac{|Z_1(x)-Z_1(y)|+\varepsilon}{|x-y|+\varepsilon}\right) \in C(\mathbb{T}^2\times\mathbb{T}^2)$. By Kantorovich duality for the maximization of $\iint c_\varepsilon\,d\nu$ over nonnegative Borel measures $\nu$ with $\pi_1\#\nu \le \mathcal{L}^2$ and $\pi_2\#\nu \le \mathcal{L}^2$:
$$
\sup_{\pi_1\#\nu,\,\pi_2\#\nu \le \mathcal{L}^2} \iint c_\varepsilon\,d\nu = \inf\left\{\int_{\mathbb{T}^2}(\phi+\psi)\,dx : \phi,\psi\in C(\mathbb{T}^2),\; \phi,\psi\ge 0,\; \phi(x)+\psi(y) \ge c_\varepsilon(x,y)\right\}.
$$
By symmetry $c_\varepsilon(x,y) = c_\varepsilon(y,x)$, replacing $(\phi,\psi)$ by $(\frac{\phi+\psi}{2},\frac{\phi+\psi}{2})$ yields a continuous $\phi_\varepsilon \ge 0$ with $\int \phi_\varepsilon\,dx \le \frac{1}{2}C_0(\mu)+\varepsilon$ and $\phi_\varepsilon(x)+\phi_\varepsilon(y) \ge c_\varepsilon(x,y)$.Wait: taking a weak-$\ast$ limit of the bounded measures $\phi_\varepsilon\,dx$ as $\varepsilon\to 0$ only gives a Radon measure (which could have a singular part unless we are careful!). More carefully: $(\star\star)$ with $\phi\in L^1$ is slightly stronger than $(\star)$ unless we check absence of singular part; however, notice that for our smooth diffeomorphism $Z_1$, $\frac{|Z_1(x)-Z_1(y)|}{|x-y|} \le \|DZ_1\|_{L^\infty} < \infty$ is ALREADY bounded and continuous on $\mathbb{T}^2\times\mathbb{T}^2$ (extending continuously to the diagonal by $|DZ_1(x)|$)! Thus we may apply Kantorovich duality directly to the continuous bounded cost $c_0(x,y) := \log^+\left(\frac{|Z_1(x)-Z_1(y)|}{|x-y|}\right)$ (since $(\star)$ for all $\varepsilon>0$ implies $\iint c_0\,d\nu \le C_0(\mu)$ by Fatou's lemma as $\varepsilon\to 0$). This directly produces a continuous nonnegative function $\phi\in C(\mathbb{T}^2)$ with $\|\phi\|_{L^1} \le \frac{1}{2}C_0(\mu) + \eta$ and $\phi(x)+\phi(y) \ge c_0(x,y)$ everywhere! (Since $Z_1$ is smooth, no limit as $\varepsilon\to 0$ of $\phi_\varepsilon$ is needed!)

**(2) $(\star) \Rightarrow$ Bressan's conjecture:**
Let $Y_s = X_{1-s}\circ X_1^{-1}$ ($0\le s\le 1$) and $M = \lceil \mathcal{E}(b)\rceil$. Partition $[0,1]$ into $0=s_0<s_1<\dots<s_M=1$ so that $\int_{s_{k-1}}^{s_k}\|D\hat b(s)\|_{L^1}\,ds \le 1$. Set $Z_k := Y_{s_k}\circ Y_{s_{k-1}}^{-1}$; each $Z_k$ is a flow of cost $\le 1$ with $\det DZ_k(x) = \det DX_{1-s_k}(X_{1-s_{k-1}}^{-1}(x))/\det DX_{1-s_{k-1}}(X_{1-s_{k-1}}^{-1}(x)) \in [\lambda^2,\lambda^{-2}]$. Let $\mu_0$ be as in Lemma 1.2, and define $\mu_k := (Y_{s_k},Y_{s_k})\#\mu_0$. Then $\pi_1\#\mu_k, \pi_2\#\mu_k \le \lambda^{-2}\mathcal{L}^2$. Applying $(\star)$ to $Z_k$ and $\lambda^2\mu_{k-1}$ gives
$$
\iint \log\left(\frac{|Y_{s_k}(w_1)-Y_{s_k}(w_2)|+\varepsilon}{|Y_{s_{k-1}}(w_1)-Y_{s_{k-1}}(w_2)|+\varepsilon}\right)d\mu_0 \le \lambda^{-2} C_0(\lambda^2).
$$
Telescoping over $k=1,\dots,M$ yields
$$
\frac{\kappa^2}{32}\log\left(\frac{\kappa\lambda/8 + \varepsilon}{3\varepsilon}\right) \le \iint \log\left(\frac{|Y_1(w_1)-Y_1(w_2)|+\varepsilon}{|w_1-w_2|+\varepsilon}\right)d\mu_0 \le M\lambda^{-2} C_0(\lambda^2),
$$
so $\mathcal{E}(b) \ge M - 1 \ge c(\kappa,\lambda)\log(1/\varepsilon)$ for sufficiently small $\varepsilon$.

**(3) $(\star\star\star) \Rightarrow$ lower bound:**
Apply $(\star\star\star)$ to each $Z_k$ ($k=1,\dots,M$) with $\eta_k = \frac{\eta}{M}$, obtaining $G_k$ with $|G_k^c|\le \eta/M$ and $\operatorname{Lip}(Z_k|_{G_k}) \le L(\eta/M, \lambda^2)$. Set $G := \bigcap_{k=1}^M Y_{s_{k-1}}^{-1}(G_k)$. Since $\det DY_{s_{k-1}} \ge \lambda^2$, we have $|G^c| \le \sum_{k=1}^M \lambda^{-2}|G_k^c| \le \lambda^{-2}\eta$. On $G$, $Y_1 = Z_M\circ\cdots\circ Z_1$ is $L(\eta/M,\lambda^2)^M$-Lipschitz. Choosing $\eta = \frac{\kappa\lambda^2}{8}$ gives $|G^c| \le \frac{\kappa}{8}$; then by Markov's inequality, for a set of centers $z\in Z_{\mathrm{good}}$ of positive measure we have $|B_\varepsilon(z)\cap G^c| \le \frac{\kappa}{4}|B_\varepsilon|$, leaving points $w_1\in B_\varepsilon(z)\cap G\cap E_1^{\mathrm{int}}$ and $w_2\in B_\varepsilon(z)\cap G\cap (E_1^c)^{\mathrm{int}}$. Hence
$$
\frac{\kappa\lambda}{8} \le |Y_1(w_1)-Y_1(w_2)| \le L(\eta/M,\lambda^2)^M |w_1-w_2| \le 2\varepsilon\, L(\eta/M,\lambda^2)^M. \qquad \square
$$

---

#### Proposition 1.4 (Partial Positive Checks on $(\star\star)$)
1. **Infinitesimal limit ($y\to x$):** For every flow $X_t$ with $\lambda \le \det DX_t \le \lambda^{-1}$,
   $$
   \int_{\mathbb{T}^2} \log^+|DX_1(x)|\,dx \le \lambda^{-1}\mathcal{E}(b).
   $$
   *Proof.* Along each trajectory, $\frac{d}{dt}|DX_t(x)| \le |Db(t,X_t(x))|\,|DX_t(x)|$, so $\log^+|DX_1(x)| \le \int_0^1 |Db(t,X_t(x))|\,dt$. Integrating over $x\in\mathbb{T}^2$ and changing variables $y = X_t(x)$ (with $\det DX_t \ge \lambda$) yields the bound. $\square$
2. **Single autonomous 1D shear:** For $X_1(x_1,x_2) = (x_1 + f(x_2), x_2)$ with $A = \int_0^1 |f'(x_2)|\,dx_2$, $(\star\star)$ holds with $\phi(x_1,x_2) = \log(1 + 2 M(f')(x_2))$ and
   $$
   \|\phi\|_{L^1(\mathbb{T}^2)} \le C A \log\left(2 + \frac{1}{A}\right).
   $$
   *Proof.* By the 1D Hardy–Littlewood maximal inequality, $|f(x_2)-f(y_2)| \le |x_2-y_2|\big(M(f')(x_2)+M(f')(y_2)\big)$, so $|X_1(x)-X_1(y)| \le |x-y|\big(1+M(f')(x_2)+M(f')(y_2)\big) \le |x-y|e^{\phi(x)+\phi(y)}$. Using weak-$L^1$ bound $|\{M(f')>s\}| \le \min(1, 3A/s)$ and layer-cake integration:
   $$
   \int_0^1 \log(1 + 2M(f'))\,dy = \int_0^\infty |\{2M(f') > e^u - 1\}|\,du \le \int_0^\infty \min\left(1, \frac{6A}{e^u - 1}\right)du \le C A\log\left(2 + \frac{1}{A}\right). \qquad \square
   $$

---

### 2. Rigorous Catalog of Obstructions and Counterexamples to Candidate Approaches

The following constructions eliminate several natural classes of functionals and localize the exact mathematical difficulty of $p=1$.

#### Obstruction 1 (Failure of Static $\int \log^+|D\Phi|$ Bounds)
For any $\varepsilon\in(0,1/4)$ and $\eta>0$, there exists an area-preserving smooth diffeomorphism $\Phi:\mathbb{T}^2\to\mathbb{T}^2$ (generated by an autonomous 1D shear $b(x,y) = (0, f(x))$) such that $\Phi^{-1}(E_0)$ is $(\varepsilon, 1/3)$-mixed, yet
$$
\int_{\mathbb{T}^2} \log^+|D\Phi(x)|\,dx < \eta \qquad \text{and} \qquad \int_{\mathbb{T}^2} \log^+|D\Phi^{-1}(x)|\,dx < \eta.
$$
*Construction.* Let $M = \lceil 1/\varepsilon\rceil$ and let $f\in C^\infty(\mathbb{T})$ be a $1/M$-periodic smoothed square wave taking value $0$ on $[\frac{k}{M}+\frac{\delta}{M}, \frac{k+1/2}{M}-\frac{\delta}{M}]$ and value $1/2$ on $[\frac{k+1/2}{M}+\frac{\delta}{M}, \frac{k+1}{M}-\frac{\delta}{M}]$, with smooth transitions of width $2\delta/M$ where $|f'(x)| \le \frac{M}{2\delta}$. Then $\Phi(x,y) = (x, y+f(x))$ has $\det D\Phi \equiv 1$, $|D\Phi| = 1$ on measure $1-4\delta$, and $|D\Phi| \le 1 + \frac{M}{2\delta}$ on measure $4\delta$. Hence $\int \log^+|D\Phi| \le 4\delta\log(1 + \frac{M}{2\delta}) \to 0$ as $\delta\to 0$, while $\Phi^{-1}(E_0)$ forms vertical stripes of width $\approx \frac{1}{2M} \le \frac{\varepsilon}{2}$ (hence $(\varepsilon, 1/3)$-mixed for small $\delta$). Note that $\mathcal{E}(b) = \int_0^1 |f'(x)|\,dx = M \ge 1/\varepsilon$.

#### Obstruction 2 (Pure Cutting-and-Shuffling Realizes Sharp $O(\log(1/\varepsilon))$ Without Stretching)
Bressan's $O(\log(1/\varepsilon))$ rate is achieved by a sequence of $2N$ ($2^{-N}\approx\varepsilon$) smoothed alternating horizontal and vertical piecewise-constant shears (with $DX_t = I$ outside a set of arbitrarily small measure): at scale $k\in\{1,\dots,N\}$, shifting alternating horizontal strips of width $2^{-k}$ by $2^{-(k-1)}$ costs $2^k \cdot 2^{-(k-1)} = 2$ and shifting alternating vertical strips of width $2^{-k}$ by $2^{-k}$ costs $2^k \cdot 2^{-k} = 1$, refining the $2^{k-1}\times 2^{k-1}$ checkerboard to the $2^k\times 2^k$ checkerboard at total cost $3N \approx 3\log_2(1/\varepsilon)$.

#### Obstruction 3 (Thin Tendrils / Boundary Wiggles Kill $\mathrm{Per}(E_t)$ and $\operatorname{dist}(x,\partial E_t)$)
1. For $\psi(x,y) = \delta^2\sin(x/\delta)\chi(y/\delta)$ ($\chi\in C_c^\infty(-1,1)$, $\chi(0)=1$), the divergence-free field $b = \nabla^\perp\psi$ has $|Db| \sim 1$ on $|y|\le\delta$, hence $\|Db\|_{L^1} \sim \delta$. Running this flow for time $T$ winds $\partial E_0$ to length $\sim T$ at cost $\sim T\delta \to 0$ as $\delta\to 0$ for fixed $T$ (even $T \gg 1/\varepsilon$).
2. Translating a localized droplet of radius $\delta$ along a curve of length $L$ via a compactly supported dipole velocity field of radius $2\delta$ ($|b|\sim V$, $|Db|\sim V/\delta$, area $\sim\delta^2$, $\|Db\|_{L^1}\sim \delta V$, duration $L/V$) costs $\sim \delta L$. Taking $L\sim 1/\varepsilon$ (an $\varepsilon$-net curve) and $\delta\ll\varepsilon$, $\operatorname{dist}(x,\partial E_1)\le \varepsilon$ everywhere is achieved at cost $\delta/\varepsilon \to 0$. Hence any valid Lyapunov/mixing functional must genuinely use the volume fraction $\kappa > 0$.

#### Obstruction 4 (Counterexample to Instantaneous $W^{1,1}$ Calderón Commutator / Log-Besov Bound)
Consider the Log-Besov energy $\mathcal{F}_\varepsilon(g) := \iint_{\mathbb{T}^2\times\mathbb{T}^2} K_\varepsilon(x-y)|g(x)-g(y)|^2\,dx\,dy$ with $K_\varepsilon(z) = \chi(|z|)(|z|+\varepsilon)^{-2}$ ($\chi=1$ on $|z|\le 1/4$, $\chi=0$ on $|z|\ge 3/8$). While $\mathcal{F}_\varepsilon(\mathbf{1}_{E_0}) = O(1)$ and $\mathcal{F}_\varepsilon(\mathbf{1}_{E_1}) \ge c(\kappa)\log(1/\varepsilon)$, the instantaneous derivative $\frac{d}{dt}\mathcal{F}_\varepsilon(g_t) = -2\iint \nabla K_\varepsilon(x-y)\cdot(b(x)-b(y)) g_t(x)g_t(y)\,dx\,dy$ is **not** bounded by $C\|Db\|_{L^1}$:

*Explicit Counterexample (Counterexample 3).* Let $2^{-N} = \varepsilon$, and let $b(x_1,x_2) = (f(x_2), 0)$ where $f\in C^\infty(\mathbb{T})$ satisfies $f=1$ on $[\varepsilon, \frac{1}{2}-\varepsilon]$, $f=0$ on $[-\frac{1}{2}+\varepsilon, -\varepsilon]$, monotone on the transitions, so $\operatorname{div} b = 0$ and $\|Db\|_{L^1(\mathbb{T}^2)} = 2$. Define $g:\mathbb{T}^2\to\{0,1\}$ supported in $|x_2|\le 1/16$ by:
- on $S_k^+ = \mathbb{T}\times[2^{-k-1}, 2^{-k}]$ ($k=4,\dots,N-2$): $g(x_1,x_2) = \mathbf{1}_{\cos(2\pi\cdot 2^{k-3} x_1) > 0}$;
- on $S_k^- = \mathbb{T}\times[-2^{-k}, -2^{-k-1}]$ ($k=4,\dots,N-2$): $g(x_1,x_2) = \mathbf{1}_{-\sin(2\pi\cdot 2^{k-3} x_1) > 0}$;
- $g = 0$ elsewhere.

Then $\mathcal{F}_\varepsilon(g) = O(1)$, yet at $t=0$:
- Since $b(x)-b(y)=0$ on $S_k^+\times S_j^+$ and $S_k^-\times S_j^-$, and $b(x)-b(y)=(1,0)$ on $S_k^+\times S_j^-$,
  $$
  \left.\frac{d}{dt}\right|_{t=0}\mathcal{F}_\varepsilon(g_t) = 4\sum_{k,j=4}^{N-2} \iint_{S_k^+\times S_j^-} \psi_\varepsilon(x_1-y_1, x_2-y_2)\, g(x) g(y)\,dx\,dy,
  $$
  where $\psi_\varepsilon(s,w) = -\partial_1 K_\varepsilon(s,w) = \frac{2s}{\sqrt{s^2+w^2}(\sqrt{s^2+w^2}+\varepsilon)^3}$ on $|(s,w)|\le 1/4$.
- Writing $g|_{S_k^+} = \frac{1}{2} + \frac{2}{\pi}\sum_{m\ge 0}\frac{(-1)^m}{2m+1}\cos(2\pi(2m+1)2^{k-3}x_1)$ and $g|_{S_j^-} = \frac{1}{2} - \frac{2}{\pi}\sum_{n\ge 0}\frac{1}{2n+1}\sin(2\pi(2n+1)2^{j-3}y_1)$, oddness of $\psi_\varepsilon(\cdot,w)$ kills the constant $1/2$ terms, and unique 2-adic valuation of $(2m+1)2^{k-3}$ makes **every cross term $k\neq j$ vanish identically**.
- For $k=j$, $w = x_2 - y_2 \in [2^{-k}, 2^{-k+1}] \gg \varepsilon$, and using $\int_{-\infty}^\infty \frac{2s}{(s^2+w^2)^2}\sin(2\pi\xi s)\,ds = \frac{2\pi^2\xi}{w}e^{-2\pi\xi w}$, the fundamental harmonic $m=0$ ($\xi_0 = 2^{k-3}$, $2\pi\xi_0 w\in[\pi/4,\pi/2]$) dominates the alternating tail $m\ge 1$ by a factor $>10$, giving a positive contribution $\ge c_0 \cdot 2^{2k} \cdot |S_k^+|\,|S_k^-| \ge c_0' > 0$ for every $k=4,\dots,N-2$.
- Summing over $k$ yields $\left.\frac{d}{dt}\right|_{t=0}\mathcal{F}_\varepsilon(g_t) \ge c_0' (N-5) \ge c_1 \log(1/\varepsilon)$, even though $\|Db\|_{L^1} = 2$.

Furthermore, the exact same set $g$ and shear $b$ yield $\left.\frac{d}{dt}\right|_{t=0}\int_{\mathbb{T}^2}\log(1/r_{E_t}(x))\,dx \ge c\log(1/\varepsilon)$ for the local volumetric mixing radius $r_E(x) = \inf\{r\ge\varepsilon : \alpha|B_r|\le |B_r(x)\cap E|\le(1-\alpha)|B_r|\}$. Yet under the flow of $b$, $\sup_{t\ge 0}\mathcal{F}_\varepsilon(g_t) = O(1)$: the $k$-th strip only oscillates with amplitude $O(2^{-k})$ on timescale $2^{-k}$.

#### Obstruction 5 (The Infinitesimal $\Delta\log(1/\Delta)$ Barrier)
For a single 1D shear $X_\Delta(x_1,x_2) = (x_1 + \Delta\mathbf{1}_{0<x_2<1/2}, x_2)$ of cost $2\Delta$ ($\Delta\ll 1$), the tilted pairing $\mu$ matching $(x_1+y, y) \leftrightarrow (x_1,-y)$ for $y\in(\Delta,1/4)$ has marginals $\le \mathcal{L}^2$ and satisfies
$$
\iint \log^+\left(\frac{|X_\Delta(p)-X_\Delta(q)|}{|p-q|}\right)d\mu(p,q) \approx \int_\Delta^{1/4} \frac{\Delta}{5y}\,dy = \frac{\Delta}{5}\log\left(\frac{1}{4\Delta}\right).
$$
Thus for small-cost flows of cost $\Delta$, the sharp constant in $(\star)$ scales as $\Delta\log(1/\Delta)$, NOT $C\Delta$. Consequently, $(\star)$ cannot be proved by sub-dividing $[0,1]$ into infinitesimal steps and bounding each step independently via $(\star)$.

#### Obstruction 6 (Contrast with 1D Interval Exchange Transformations)
In the 1D discrete analog where $T_m:\mathbb{T}^1\to\mathbb{T}^1$ are interval exchange transformations with cost $\mathrm{TV}(T_m - \mathrm{id})$, the 1D Log-Besov energy $\mathcal{F}_\varepsilon^{1D}(g) = \iint \frac{|g(x)-g(y)|}{|x-y|+\varepsilon}\,dx\,dy$ avoids the $\Delta\log(1/\Delta)$ barrier for elementary swaps of length $\Delta$ (which change $\mathcal{F}_\varepsilon^{1D}$ by $O(\Delta)$, independent of $\varepsilon$) and swaps of length $\delta$ at distance $d$ (which change $\mathcal{F}_\varepsilon^{1D}$ by $O(\delta\log(d/\delta)) = O(d)$), because 1D mass conservation prevents shifting an interval of length $L\gg\Delta$ by $\Delta$ at cost $\Delta$. In 2D, the tangential shear along a 1D curve of length $L=1$ allows shifting area $1/2$ by $\Delta$ at cost $2\Delta$, generating the $\Delta\log(1/\Delta)$ barrier.

---

### 3. Current Research Hypotheses and Next Steps

1. **Core Open Target 1 (Alternating 2D Shears):** Every obstruction above and the optimal $O(\log(1/\varepsilon))$ mixing construction live entirely inside the class of alternating horizontal and vertical shears $H_k(x,y)=(x+f_k(y),y)$ and $V_k(x,y)=(x,y+g_k(x))$. Understanding why $(\star)$ or Bressan's conjecture holds for alternating shears—and why the $\Delta\log(1/\Delta)$ gains cannot coherently add up across $K=1/\Delta$ steps—is the sharpest diagnostic testbed.
2. **Core Open Target 2 (Precompactness of $\mathcal{B}_1$ and Testing $(\star\star)$):** Investigate whether the unit-cost flow ball $\mathcal{B}_1 = \{X_1 : \mathcal{E}(b)\le 1,\, \lambda\le\det DX_t\le\lambda^{-1}\}$ is precompact in $L^1(\mathbb{T}^2)$ and whether $(\star\star)$ actually holds (test numerically via LP / Kantorovich duality on discrete alternating shears, and analyze theoretically).
3. **Core Open Target 3 (Non-Instantaneous / Space-Time Mechanisms):** Search for a genuinely time-integrated or multiscale mechanism (e.g., multiscale decomposition of the flow / space-time dual matrix field $A(t,x)$ / discrete $2^N\times 2^N$ chessboard potential / parabolic or anisotropic regularization / combinatorial tree-splitting bounds) that bypasses the infinitesimal $\Delta\log(1/\Delta)$ barrier.

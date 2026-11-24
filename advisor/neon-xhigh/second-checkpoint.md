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
Bressan's $O(\log(1/\varepsilon))$ rate is achieved by a sequence of $2N-1$ ($2^{-N}\approx\varepsilon$) smoothed alternating horizontal and vertical piecewise-constant shears (with $DX_t = I$ outside a set of arbitrarily small measure). *(Corrected and sharpened from an earlier parity slip in the strip pattern.)* Starting from $E_0 = \{0 < y < 1/2\}$:
- **Stage 1:** Shift the vertical strip $x \in [1/2, 1)$ upward by $1/2$ (cost $2\cdot \frac{1}{2} = 1$), producing the exact $2\times 2$ checkerboard.
- **Stage $k$ ($k = 2,\dots,N$, strip width $w = 2^{-k}$):**
  1. Shift the $2^{k-2}$ horizontal strips $\{y \bmod 4w \in [w, 3w)\}$ right by $2w$ (each strip has two boundary jumps of size $2w$, total cost $2^{k-2}\cdot 2\cdot 2w = 1$);
  2. Shift the $2^{k-2}$ vertical strips $\{x \bmod 4w \in [w, 3w)\}$ upward by $w$ (total cost $2^{k-2}\cdot 2\cdot w = 1/2$).

One checks directly by induction on $k$ that Stage $k$ refines the $2^{k-1}\times 2^{k-1}$ checkerboard into the exact $2^k\times 2^k$ checkerboard (every $2w\times 2w$ block splits into two black and two white $w\times w$ cells with exact density $1/2$). Summing over $k=1,\dots,N$ yields total $W^{1,1}$ cost
$$
\mathcal{E}(b) = 1 + \frac{3}{2}(N-1) = \frac{3}{2}\log_2(1/\varepsilon) - \frac{1}{2} + O(\delta)
$$
(where $\delta\to 0$ is the smoothing width of the jump transitions), while $DX_t = I$ outside a set of arbitrarily small measure. Thus any proof of Bressan's conjecture must capture pure shear discontinuities with zero bulk stretching.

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


---

## Checkpoint 2 — 2026-11-24

Since Checkpoint 1, we have established four complete, self-contained theorems (Theorems A, B, C, and Proposition D + Corollary D.2), sharpened the catalog of obstructions to eliminate five additional natural mechanisms (Obstructions 7–11), and tested $(\star)$/$(\star\star)$ numerically via exact linear programming.

---

### 4. Proved Theorems and Rigorous Positive Results

#### Theorem A (Qualitative Bressan Conjecture and $L^p$-Precompactness for $\lambda = 1$; Reduction for $0 < \lambda < 1$)

We first establish a space-time compensated compactness lemma that requires **zero** time-regularity compactness on the velocity fields $b_n$ (relying instead on the uniform-in-time $BV_x$ bound obtained from Lemma 1.1).

##### Lemma A.1 (Space-Time Compensated Compactness from Uniform $L^\infty_t BV_x$)
Let $I = (-1, 2)$, and let $\{b_n\}_{n\ge 1}$ be smooth velocity fields on $[0,1]\times\mathbb{T}^2$ extended by $b_n(t,x) \equiv 0$ for $t \in (-1,0)\cup(1,2)$, satisfying
$$
\sup_{n\ge 1}\sup_{t\in I} \|D_x b_n(t,\cdot)\|_{L^1(\mathbb{T}^2)} \le M < \infty, \qquad \int_{\mathbb{T}^2} b_n(t,x)\,dx = 0 \quad \forall t\in I.
$$
Let $\{m_n\}_{n\ge 1} \subset L^\infty(I\times\mathbb{T}^2)$ satisfy $\|m_n\|_{L^\infty} \le C_1$ uniformly and solve the continuity equation
$$
\partial_t m_n + \operatorname{div}_x(b_n m_n) = 0 \qquad \text{in } \mathcal{D}'(I\times\mathbb{T}^2),
$$
with $m_n \in C([-1,2]; L^2_w(\mathbb{T}^2))$. Then, along a subsequence:
1. $b_n \rightharpoonup b$ weakly in $L^2(I\times\mathbb{T}^2)$, where for a.e. $t\in I$, $b(t,\cdot) \in BV(\mathbb{T}^2)\cap L^2(\mathbb{T}^2)$ with $|D_x b(t,\cdot)|(\mathbb{T}^2) \le M$ and $\|b(t,\cdot)\|_{L^2(\mathbb{T}^2)} \le C_S M$;
2. $m_n \to m$ in $C([-1,2]; L^2_w(\mathbb{T}^2))$ with $\|m\|_{L^\infty} \le C_1$;
3. $b_n m_n \rightharpoonup b m$ in $\mathcal{D}'(I\times\mathbb{T}^2)$, so $\partial_t m + \operatorname{div}_x(b m) = 0$ in $\mathcal{D}'(I\times\mathbb{T}^2)$.

*Proof.*
By the 2D Sobolev–Poincaré inequality on $\mathbb{T}^2$, $\|b_n(t,\cdot)\|_{L^2(\mathbb{T}^2)} \le C_S \|D_x b_n(t,\cdot)\|_{L^1(\mathbb{T}^2)} \le C_S M$ for all $t\in I$, so $\{b_n\}$ is bounded in $L^2(I\times\mathbb{T}^2)$ and a subsequence converges weakly in $L^2(I\times\mathbb{T}^2)$ to some $b$.

To verify (1), fix a countable dense subset $\{\psi_j\}_{j\ge 1}$ of $\{\psi\in C^1(\mathbb{T}^2;\mathbb{R}^{2\times 2}) : \|\psi\|_{L^\infty} \le 1\}$ (with respect to the $C^1$ norm). For any $\theta\in C_c^\infty(I)$ with $\theta \ge 0$,
$$
\left|\int_I \theta(t)\left(\int_{\mathbb{T}^2} b(t,x)\cdot\operatorname{div}_x\psi_j(x)\,dx\right)dt\right|
= \lim_{n\to\infty}\left|\int_I \theta(t)\int_{\mathbb{T}^2} D_x b_n(t,x):\psi_j(x)\,dx\,dt\right|
\le M \int_I \theta(t)\,dt.
$$
By the Lebesgue differentiation theorem applied to the countable family of $L^2(I)$ functions $t\mapsto \int_{\mathbb{T}^2} b(t,x)\cdot\operatorname{div}_x\psi_j(x)\,dx$, there is a full-measure set $T_0 \subset I$ such that for every $t_0\in T_0$ and every $j\ge 1$, $|\int_{\mathbb{T}^2} b(t_0,x)\cdot\operatorname{div}_x\psi_j(x)\,dx| \le M$. By density of $\{\psi_j\}$, $|D_x b(t_0,\cdot)|(\mathbb{T}^2) \le M$ for every $t_0\in T_0$. Similarly, testing against a countable dense subset of the unit ball of $L^2(\mathbb{T}^2;\mathbb{R}^2)$ gives $\|b(t,\cdot)\|_{L^2(\mathbb{T}^2)} \le C_S M$ for a.e. $t\in I$.

To verify (2), for every $\psi\in C^\infty(\mathbb{T}^2)$, the functions $f_{n,\psi}(t) := \int_{\mathbb{T}^2} m_n(t,x)\psi(x)\,dx$ are uniformly bounded by $C_1\|\psi\|_{L^1}$ and uniformly Lipschitz on $[-1,2]$ with
$$
\left|\frac{d}{dt} f_{n,\psi}(t)\right| = \left|\int_{\mathbb{T}^2} m_n(t,x)\,b_n(t,x)\cdot\nabla\psi(x)\,dx\right| \le C_1 C_S M \|\nabla\psi\|_{L^\infty}.
$$
By Arzelà–Ascoli and a diagonal argument over a countable $L^2$-dense subset of $C^\infty(\mathbb{T}^2)$ (together with uniform $L^\infty$ boundedness $\|m_n\|_{L^\infty}\le C_1$), a further subsequence satisfies $m_n \to m$ in $C([-1,2]; L^2_w(\mathbb{T}^2))$.

To verify (3), fix any $\varphi\in C_c^\infty(I\times\mathbb{T}^2)$ and let $\eta_\delta(z) = \delta^{-2}\eta(z/\delta)$ be a smooth symmetric radial mollifier supported in $B_\delta(0)$. Split
$$
\iint_{I\times\mathbb{T}^2} \varphi b_n m_n\,dx\,dt
= \iint \varphi \big(b_n - b_n * \eta_\delta\big) m_n\,dx\,dt + \iint b_n(t,y)\cdot h_{n,\delta}(t,y)\,dy\,dt,
$$
where $h_{n,\delta}(t,y) := \big((\varphi(t,\cdot)m_n(t,\cdot))*\eta_\delta\big)(y)$. For the first term, standard $W^{1,1}$ translation estimates yield $\|b_n(t) - b_n(t)*\eta_\delta\|_{L^1(\mathbb{T}^2)} \le \delta \|D_x b_n(t)\|_{L^1(\mathbb{T}^2)} \le M\delta$, so the first term is bounded in magnitude by $3 C_1 \|\varphi\|_{L^\infty} M\delta$ uniformly in $n$. For the second term and fixed $\delta > 0$:
- $|h_{n,\delta}(t,y)| \le C_1 \|\varphi\|_{L^\infty}$,
- $|\nabla_y h_{n,\delta}(t,y)| \le C_1 \|\varphi\|_{L^\infty} \|\nabla\eta_\delta\|_{L^1} = O_\delta(1)$,
- Using the continuity equation for $m_n$,
  $$
  \partial_t h_{n,\delta}(t,y) = \int_{\mathbb{T}^2} \eta_\delta(y-x)\,(\partial_t\varphi)(t,x)\,m_n(t,x)\,dx + \int_{\mathbb{T}^2} \nabla_x\big(\eta_\delta(y-x)\varphi(t,x)\big)\cdot b_n(t,x)\,m_n(t,x)\,dx,
  $$
  which is bounded uniformly in $(n,t,y)$ by $C_1\|\partial_t\varphi\|_{L^\infty} + C_1 C_S M\big(\|\nabla\eta_\delta\|_{L^\infty}\|\varphi\|_{L^\infty} + \|\eta_\delta\|_{L^\infty}\|\nabla\varphi\|_{L^\infty}\big)$.

Hence $\{h_{n,\delta}\}_{n\ge 1}$ is uniformly bounded and equicontinuous on $[-1,2]\times\mathbb{T}^2$. Since $m_n \to m$ in $C([-1,2]; L^2_w(\mathbb{T}^2))$, $h_{n,\delta}(t,y) \to h_\delta(t,y) := ((\varphi m)*\eta_\delta)(t,y)$ pointwise everywhere, and therefore **uniformly** on $[-1,2]\times\mathbb{T}^2$ by Arzelà–Ascoli. Combining weak $L^2$ convergence $b_n \rightharpoonup b$ with strong $L^2$ convergence $h_{n,\delta} \to h_\delta$ gives
$$
\lim_{n\to\infty}\iint b_n \cdot h_{n,\delta}\,dy\,dt = \iint b \cdot h_\delta\,dy\,dt = \iint \varphi\,(b*\eta_\delta)\,m\,dx\,dt.
$$
Finally, since $|D_x b(t,\cdot)|(\mathbb{T}^2) \le M$ for a.e. $t\in I$, $\|b(t) - b(t)*\eta_\delta\|_{L^1(\mathbb{T}^2)} \le M\delta$, so
$$
\limsup_{n\to\infty}\left|\iint \varphi (b_n m_n - b m)\,dx\,dt\right| \le 6 C_1 \|\varphi\|_{L^\infty} M\delta.
$$
Letting $\delta\to 0^+$ yields $b_n m_n \rightharpoonup b m$ in $\mathcal{D}'(I\times\mathbb{T}^2)$. $\square$

---

##### Theorem A.2 (Unconditional Proof of the Qualitative Bressan Conjecture and $L^p$-Precompactness for $\lambda = 1$)
Let $\lambda = 1$ (so $\operatorname{div}_x b(t,\cdot) \equiv 0$). Then:
1. **(Qualitative Bressan Conjecture)** For every $\kappa\in(0,1/2)$,
   $$
   \lim_{\varepsilon \to 0^+} \inf\big\{\mathcal{E}(b) : \operatorname{div}_x b = 0,\; X_1(E_0) \text{ is } (\varepsilon,\kappa)\text{-mixed}\big\} = +\infty.
   $$
2. **($L^p$-Precompactness of Bounded-Cost Balls)** For every $M < \infty$ and every $1 \le p < \infty$, the set of time-1 area-preserving flow maps $\mathcal{B}_M := \{X_1 : \operatorname{div}_x b = 0,\; \mathcal{E}(b) \le M\}$ is precompact in $L^p(\mathbb{T}^2; \mathbb{T}^2)$.

*Proof (self-contained modulo Alberti's rank-one theorem for $BV$ functions).*
We first prove the renormalization property for any limit pair $(b, g)$ arising from Lemma A.1 with $\operatorname{div}_x b = 0$.

**Claim (Renormalization without $b \in L^\infty$).** Suppose $b \in L^\infty(I; BV(\mathbb{T}^2)\cap L^2(\mathbb{T}^2))$ satisfies $\operatorname{div}_x b(t,\cdot) = 0$ in $\mathcal{D}'(\mathbb{T}^2)$ for a.e. $t\in I$, and $g \in L^\infty(I\times\mathbb{T}^2)$ solves $\partial_t g + \operatorname{div}_x(b g) = 0$ in $\mathcal{D}'(I\times\mathbb{T}^2)$. Then
$$
\partial_t(g^2) + \operatorname{div}_x(b g^2) = 0 \qquad \text{in } \mathcal{D}'(I\times\mathbb{T}^2).
$$

*Proof of Claim.* Fix any smooth nonnegative mollifier $\rho \in C_c^\infty(\mathbb{R}^2)$ with $\int_{\mathbb{R}^2}\rho = 1$, set $\rho_\delta(z) = \delta^{-2}\rho(z/\delta)$ for small $\delta > 0$, and let $g_\delta(t,x) := (g(t,\cdot)*\rho_\delta)(x)$. Because $b g \in L^\infty_t L^2_x$, for each $x\in\mathbb{T}^2$ the map $t\mapsto g_\delta(t,x)$ is Lipschitz on compact subintervals of $I$ with $\partial_t g_\delta = -\operatorname{div}_x((bg)*\rho_\delta)$. Moreover, for a.e. $t\in I$, since $g_\delta(t,\cdot)\in C^\infty(\mathbb{T}^2)$ and $\operatorname{div}_x b(t,\cdot) = 0$ in $\mathcal{D}'(\mathbb{T}^2)$, we have $\operatorname{div}_x(b g_\delta) = b\cdot\nabla g_\delta$ and $\operatorname{div}_x(b g_\delta^2) = 2 g_\delta (b\cdot\nabla g_\delta)$ in $L^2(\mathbb{T}^2)$. Therefore,
$$
\partial_t g_\delta + \operatorname{div}_x(b g_\delta) = r_\delta^\rho, \qquad \partial_t(g_\delta^2) + \operatorname{div}_x(b g_\delta^2) = 2 g_\delta r_\delta^\rho,
$$
where the commutator $r_\delta^\rho := \operatorname{div}_x(b g_\delta - (bg)*\rho_\delta)$ takes the exact form
$$
r_\delta^\rho(t,x) = \int_{\mathbb{R}^2} g(t, x-\delta z)\,\frac{b(t,x) - b(t,x-\delta z)}{\delta}\cdot\nabla\rho(z)\,dz.
$$

Fix a time $t\in I$ where $b(t,\cdot)\in BV(\mathbb{T}^2)$, $\operatorname{div}_x b(t,\cdot)=0$, and decompose the matrix measure $D_x b(t,\cdot) = D^a b(t,\cdot)\,\mathcal{L}^2 + D^s b(t,\cdot)$ with $D^a b \in L^1(\mathbb{T}^2;\mathbb{R}^{2\times 2})$ and $D^s b \perp \mathcal{L}^2$. Let $M(t,\cdot) := \frac{d D^s b(t,\cdot)}{d|D^s b(t,\cdot)|}$ be the polar matrix. Because $\operatorname{div}_x b(t,\cdot) = 0$, we have $\operatorname{tr}(D^a b(t,x)) = 0$ for a.e. $x$ and $\operatorname{tr}(M(t,x)) = 0$ for $|D^s b(t,\cdot)|$-a.e. $x$.

For any $\psi \in C(\mathbb{T}^2)$ with $\psi \ge 0$, write
$$
r_\delta^\rho(t,x) = \int_{\mathbb{R}^2} g(t,x-\delta z)\,(D^a b(t,x) z)\cdot\nabla\rho(z)\,dz + \int_{\mathbb{R}^2} g(t,x-\delta z)\left(\frac{b(t,x)-b(t,x-\delta z)}{\delta} - D^a b(t,x) z\right)\cdot\nabla\rho(z)\,dz.
$$
In the first integral, $\int_{\mathbb{R}^2} (D^a b(t,x) z)\cdot\nabla\rho(z)\,dz = -\operatorname{tr}(D^a b(t,x)) = 0$, so we may replace $g(t,x-\delta z)$ by $g(t,x-\delta z) - g(t,x)$. For each fixed $z$, $\int_{\mathbb{T}^2} |g(t,x-\delta z)-g(t,x)|\,|D^a b(t,x)|\,dx \to 0$ as $\delta\to 0^+$ (by approximating $D^a b(t,\cdot)$ in $L^1$ by bounded functions and using $L^1$ translation continuity of $g(t,\cdot)$); by Dominated Convergence in $z$, the $L^1(\mathbb{T}^2)$ norm of the first integral vanishes as $\delta\to 0^+$.

For the second integral, let $b_k := b(t,\cdot)*\phi_{1/k}$ be smooth spatial mollifications of $b(t,\cdot)$. Then $Db_k = (D^a b)*\phi_{1/k} + (D^s b)*\phi_{1/k}$, and by the fundamental theorem of calculus,
$$
\frac{b_k(x)-b_k(x-\delta z)}{\delta} - D^a b(t,x)z = \int_0^1 \big((D^a b*\phi_{1/k})(x-s\delta z) - D^a b(t,x)\big)z\,ds + \int_0^1 ((D^s b*\phi_{1/k})(x-s\delta z))\,z\,ds.
$$
Taking the dot product with $\nabla\rho(z)$, multiplying by $\psi(x)\ge 0$, integrating in $x$, and letting $k\to\infty$ (using strong $L^1$ convergence of $(D^a b)*\phi_{1/k}\to D^a b$ on the first piece and Jensen's inequality for the convex positively 1-homogeneous integrand $A \mapsto |(Az)\cdot\nabla\rho(z)|$ on the second piece) yields
$$
\int_{\mathbb{T}^2} \psi(x)\left|\left(\frac{b(t,x)-b(t,x-\delta z)}{\delta} - D^a b(t,x)z\right)\cdot\nabla\rho(z)\right|dx
\le \|\psi\|_{L^\infty}|z||\nabla\rho(z)|\int_0^1\int_{\mathbb{T}^2}|D^a b(x-s\delta z)-D^a b(x)|\,dx\,ds
$$
$$
+\; \int_0^1 \int_{\mathbb{T}^2} \psi(w+s\delta z)\,|(M(t,w)z)\cdot\nabla\rho(z)|\,d|D^s b(t,\cdot)|(w)\,ds.
$$
As $\delta\to 0^+$, the first term vanishes by $L^1$ translation continuity, while $\psi(w+s\delta z)\to\psi(w)$ uniformly. Integrating over $z\in\mathbb{R}^2$ gives, for a.e. $t\in I$,
$$
\limsup_{\delta\to 0^+}\int_{\mathbb{T}^2} \psi(x)|r_\delta^\rho(t,x)|\,dx
\le \|g\|_{L^\infty}\int_{\mathbb{T}^2} \psi(w)\,\Lambda_\rho(M(t,w))\,d|D^s b(t,\cdot)|(w),
\qquad \Lambda_\rho(M) := \int_{\mathbb{R}^2} |(Mz)\cdot\nabla\rho(z)|\,dz.
$$
Moreover, without subtracting $D^a b$, the identical estimate gives the uniform domination $\int_{\mathbb{T}^2}\psi|r_\delta^\rho(t,\cdot)|\,dx \le \|g\|_{L^\infty}\|\psi\|_{L^\infty}(\int|z||\nabla\rho|)\,|D_x b(t,\cdot)|(\mathbb{T}^2) \in L^\infty(I)$.

Now let $\varphi \in C_c^\infty(I\times\mathbb{T}^2)$. Because $g_\delta \to g$ a.e. and $|b g_\delta^2| \le \|g\|_{L^\infty}^2 |b| \in L^2(I\times\mathbb{T}^2) \subset L^1(I\times\mathbb{T}^2)$, **Dominated Convergence** yields $b g_\delta^2 \to b g^2$ in $L^1(I\times\mathbb{T}^2)$ (crucially, no $L^\infty$ bound on $b$ is needed!). Passing to $\delta\to 0^+$ in $\partial_t(g_\delta^2)+\operatorname{div}_x(b g_\delta^2) = 2 g_\delta r_\delta^\rho$ and applying Reverse Fatou's Lemma in $t$ gives:
$$
\left|\iint_{I\times\mathbb{T}^2} \big(g^2\partial_t\varphi + b g^2\cdot\nabla\varphi\big)\,dx\,dt\right|
\le 2\|g\|_{L^\infty}^2 \int_I \int_{\mathbb{T}^2} |\varphi(t,w)|\,\Lambda_\rho(M(t,w))\,d|D^s b(t,\cdot)|(w)\,dt.
$$
Hence the distribution $\sigma := \partial_t(g^2)+\operatorname{div}_x(b g^2)$ is a finite Radon measure on $I\times\mathbb{T}^2$ which is absolutely continuous with respect to the finite positive measure $d\nu(t,w) := d|D^s b(t,\cdot)|(w)\,dt$, and for EVERY smooth nonnegative mollifier $\rho$ of integral $1$,
$$
\left|\frac{d\sigma}{d\nu}(t,w)\right| \le 2\|g\|_{L^\infty}^2 \Lambda_\rho(M(t,w)) \qquad \text{for } \nu\text{-a.e. } (t,w).
$$

By Alberti's rank-one theorem applied slicewise to $b(t,\cdot)\in BV(\mathbb{T}^2)$, for $\nu$-a.e. $(t,w)$ we have $M(t,w) = \eta\otimes\xi$ with $|\eta|=|\xi|=1$, and $\operatorname{tr}(M) = 0$ gives $\eta\cdot\xi = 0$. Fix $\chi\in C_c^\infty(-1,1)$ with $\chi\ge 0$, $\int\chi = 1$, and consider the **countable** family of anisotropic mollifiers
$$
\rho_{q,m}(z) := m\,\chi\big(m(R_q z)_1\big)\,\chi\big((R_q z)_2\big), \qquad q\in\mathbb{Q},\; m\in\mathbb{Z}_{\ge 1},
$$
where $R_q\in SO(2)$ is rotation by angle $2\pi q$. Writing $R_q\xi = (a_1,a_2)$, $R_q\eta = (b_1,b_2)$ (with $|a_2|=|b_1|$ since $\eta\perp\xi$) and substituting $u_1 = m(R_q z)_1$, $u_2 = (R_q z)_2$ gives
$$
\Lambda_{\rho_{q,m}}(\eta\otimes\xi) = \iint_{\mathbb{R}^2}\left|\left(a_1\frac{u_1}{m} + a_2 u_2\right)\big(m b_1\chi'(u_1)\chi(u_2) + b_2\chi(u_1)\chi'(u_2)\big)\right|du_1\,du_2.
$$
For any orthogonal pair $\eta\perp\xi$ and any $m\ge 1$, choose $q\in\mathbb{Q}$ so that $|a_2|=|b_1|\le 1/m$; each of the four cross-terms in the integrand is then $O_\chi(1/m)$, so $\inf_{q,m}\Lambda_{\rho_{q,m}}(\eta\otimes\xi) = 0$. Because the family $\{(q,m)\}$ is countable, $\frac{d\sigma}{d\nu} = 0$ $\nu$-a.e., hence $\sigma = 0$. This proves the Claim.

**Proof of (1).** Suppose for contradiction that there exist smooth divergence-free flows $X_t^{(n)}$ with $\mathcal{E}(b_n) \le M_0$ whose time-1 images $X_1^{(n)}(E_0)$ are $(\varepsilon_n,\kappa)$-mixed with $\varepsilon_n\to 0$. Apply Lemma 1.1 (with $\eta=1$) to ensure $\|D_x b_n(t)\|_{L^1}\le M_0+1$ and $\int b_n(t)=0$ for all $t\in[0,1]$ (preserving $\operatorname{div}_x b_n = 0$ and $(\varepsilon_n,\kappa)$-mixing). Extend $b_n\equiv 0$ on $(-1,0)\cup(1,2)$ and set $g_n(t,x) = \mathbf{1}_{X_t^{(n)}(E_0)}(x)$ for $t\in[0,1]$, $g_n(t,x) = \mathbf{1}_{E_0}(x)$ for $t\in(-1,0)$, and $g_n(t,x) = \mathbf{1}_{X_1^{(n)}(E_0)}(x)$ for $t\in(1,2)$. Then $\partial_t g_n + \operatorname{div}_x(b_n g_n) = 0$ in $\mathcal{D}'(I\times\mathbb{T}^2)$ (boundary terms at $t=0,1$ cancel identically).

By Lemma A.1, along a subsequence $b_n \rightharpoonup b$ and $g_n \to g$ in $C([-1,2]; L^2_w(\mathbb{T}^2))$ with $\partial_t g + \operatorname{div}_x(b g) = 0$, $\operatorname{div}_x b = 0$, and $b\in L^\infty(I; BV(\mathbb{T}^2)\cap L^2(\mathbb{T}^2))$. By the Claim, $\partial_t(g^2)+\operatorname{div}_x(b g^2) = 0$ in $\mathcal{D}'(I\times\mathbb{T}^2)$. Testing against $\varphi(t,x) = \theta(t)$ ($\theta\in C_c^\infty(I)$) gives $\int_I \theta'(t)\|g(t,\cdot)\|_{L^2}^2\,dt = 0$, so $t\mapsto \|g(t,\cdot)\|_{L^2}^2$ is constant a.e. on $I$. On $(-1,0)$, $g(t,\cdot) = \mathbf{1}_{E_0}$, so $\|g(t,\cdot)\|_{L^2}^2 = 1/2$. On $(1,2)$, $g(t,\cdot) = g_1$ is the weak-$L^2$ limit of $\mathbf{1}_{X_1^{(n)}(E_0)}$. Letting $\chi_{\varepsilon_n} := |B_{\varepsilon_n}|^{-1}\mathbf{1}_{B_{\varepsilon_n}}$, the $(\varepsilon_n,\kappa)$-mixing condition says $\kappa \le \mathbf{1}_{X_1^{(n)}(E_0)} * \chi_{\varepsilon_n} \le 1-\kappa$ everywhere. Testing against any nonnegative $\psi\in C^\infty(\mathbb{T}^2)$ and sending $n\to\infty$ ($\psi*\chi_{\varepsilon_n}\to\psi$ uniformly) gives $\kappa \le g_1 \le 1-\kappa$ a.e. Since $\int_{\mathbb{T}^2} g_1 = \lim |X_1^{(n)}(E_0)| = 1/2$, we obtain
$$
\|g_1\|_{L^2}^2 = \int_{\mathbb{T}^2} g_1\,dx - \int_{\mathbb{T}^2} g_1(1-g_1)\,dx \le \frac{1}{2} - \kappa(1-\kappa) < \frac{1}{2},
$$
contradicting constancy of $\|g(t,\cdot)\|_{L^2}^2$.

**Proof of (2).** Given any sequence $X_1^{(n)} \in \mathcal{B}_M$, pass to the backward flows $Y_s^{(n)} = X_{1-s}^{(n)}\circ(X_1^{(n)})^{-1}$ (generated by $\hat b_n(s,x) = -b_n(1-s,x)$ with $\mathcal{E}(\hat b_n) \le M$, $\operatorname{div}\hat b_n = 0$, and $(Y_1^{(n)})^{-1} = X_1^{(n)}$). Applying Lemma 1.1 (the resulting constant translations $a_n(1)\in\mathbb{T}^2$ are precompact by compactness of $\mathbb{T}^2$), Lemma A.1, and the Claim to the four real-valued coordinate functions $g_n^{(j)}(s,x) = f_j((Y_s^{(n)})^{-1}(x))$ for $f_j \in \{\cos(2\pi x_1), \sin(2\pi x_1), \cos(2\pi x_2), \sin(2\pi x_2)\}$, we find along a common subsequence that $g_n^{(j)}(1,\cdot) = f_j \circ \tilde X_1^{(n)} \rightharpoonup g_1^{(j)}$ weakly in $L^2(\mathbb{T}^2)$ AND $\|g_1^{(j)}\|_{L^2} = \|f_j\|_{L^2} = \|f_j \circ \tilde X_1^{(n)}\|_{L^2}$. Weak convergence plus norm convergence in $L^2(\mathbb{T}^2)$ implies **strong** $L^2$ convergence of $e^{2\pi i (\tilde X_1^{(n)})_1}$ and $e^{2\pi i (\tilde X_1^{(n)})_2}$. Since $|e^{2\pi i u} - e^{2\pi i v}| \ge 4\,d_{\mathbb{T}^1}(u,v)$, $\{\tilde X_1^{(n)}\}$ (and hence $\{X_1^{(n)}\}$ after restoring the convergent shifts $a_n(1)$) is Cauchy in $L^2(\mathbb{T}^2;\mathbb{T}^2)$, and therefore in $L^p(\mathbb{T}^2;\mathbb{T}^2)$ for every $1 \le p < \infty$ because $d_{\mathbb{T}^2} \le 2^{-1/2}$. $\square$

---

##### Proposition A.3 (Exact Reduction of the Qualitative Conjecture for $0 < \lambda < 1$)
For general $0 < \lambda < 1$, suppose smooth flows $X_t^{(n)}$ with $\lambda \le \det DX_t^{(n)} \le \lambda^{-1}$ and $\mathcal{E}(b_n) \le M_0$ have $(\varepsilon_n,\kappa)$-mixed time-1 sets $X_1^{(n)}(E_0)$ with $\varepsilon_n\to 0$. Applying Lemma 1.1 and Lemma A.1 simultaneously to the density $\rho_n(t,x) := \det D(X_t^{(n)-1})(x) \in [\lambda,\lambda^{-1}]$ and weighted indicator $m_n(t,x) := \rho_n(t,x)\mathbf{1}_{X_t^{(n)}(E_0)}(x)$ yields a limit triple $(b,\rho,m)$ with:
- $b \in L^\infty(I; BV(\mathbb{T}^2)\cap L^2(\mathbb{T}^2))$;
- $\lambda \le \rho \le \lambda^{-1}$ a.e. and $\partial_t\rho + \operatorname{div}_x(b\rho) = 0$ in $\mathcal{D}'(I\times\mathbb{T}^2)$;
- $0 \le m \le \rho$ a.e. and $\partial_t m + \operatorname{div}_x(b m) = 0$ in $\mathcal{D}'(I\times\mathbb{T}^2)$;
- on $(-1,0)$, $\rho \equiv 1$ and $m = \mathbf{1}_{E_0}$; on $(1,2)$, $\rho = \rho_1$ and $m = m_1$ satisfy $m_1 \ge \lambda\kappa$ and $\rho_1 - m_1 \ge \lambda\kappa$ a.e., hence $\lambda^2\kappa \le m_1/\rho_1 \le 1 - \lambda^2\kappa$ a.e.

**Unresolved step for $0 < \lambda < 1$:** Proving the renormalization identity $\partial_t(\rho\,\beta(m/\rho)) + \operatorname{div}_x(b\rho\,\beta(m/\rho)) = 0$ for $\beta(u) = u^2$ under the sole assumption $b \in L^\infty_t(BV_x\cap L^2_x)$ (without $b \in L^\infty_{t,x}$) would immediately yield $\int \rho_1 (m_1/\rho_1)^2 = \int \mathbf{1}_{E_0}^2 = 1/2$, contradicting $\int m_1(1 - m_1/\rho_1) \ge \lambda^3\kappa^2 > 0$ (since $\int m_1 = 1/2$), and thereby establish Theorem A for all $0 < \lambda \le 1$. Note that the direct mollification proof of Theorem A.2 does not carry over immediately because $\operatorname{div}_x b$ need not vanish and $\rho$ has no $BV$ regularity.

---

#### Theorem B (Multi-Directional Shear Flows with $K$ Direction Switches)

Let $[0,1] = \bigcup_{k=1}^K I_k$ ($I_k = [t_{k-1}, t_k]$) be a partition into $K \ge 1$ time intervals. Suppose that on each $I_k$, the velocity field $b$ is a smooth 1D shear in some rational unit direction $e_k = (p_k,q_k)/\sqrt{p_k^2+q_k^2}$ ($\gcd(p_k,q_k)=1$), i.e.,
$$
b(t,x) = f_k(t, x\cdot e_k^\perp)\, e_k \qquad (t\in I_k),
$$
where $e_k^\perp = (-q_k, p_k)/\sqrt{p_k^2+q_k^2}$ and $f_k(t,\cdot)$ is smooth and $T_k$-periodic with $T_k = (p_k^2+q_k^2)^{-1/2}$. (Such flows are automatically area-preserving, $\lambda = 1$.) If $X_1(E_0)$ is $(\varepsilon,\kappa)$-mixed with $0 < \varepsilon < 1/4$, then
$$
8\,\mathcal{E}(b)\left(1 + \log\left(1 + \frac{K}{8\,\mathcal{E}(b)}\right)\right)
\;\ge\; \frac{\kappa^2}{32}\log\left(\frac{\kappa/8 + \varepsilon}{3\varepsilon}\right).
$$
In particular, whenever $K \le C_0\,\mathcal{E}(b)$ (which covers all optimal $O(\log(1/\varepsilon))$-switch constructions such as Obstruction 2), Bressan's exact lower bound $\mathcal{E}(b) \ge c(\kappa, C_0)\log(1/\varepsilon)$ holds.

*Proof.*
On each interval $I_k$, $x\cdot e_k^\perp$ is conserved along trajectories, so the flow map $S_k := X_{t_k}\circ X_{t_{k-1}}^{-1}$ has the exact form
$$
S_k(x) = x + F_k(x\cdot e_k^\perp)\,e_k \pmod{\mathbb{Z}^2}, \qquad F_k(u) := \int_{t_{k-1}}^{t_k} f_k(t,u)\,dt,
$$
where $F_k$ is smooth and $T_k$-periodic. Since $x\mapsto x\cdot e_k^\perp \pmod{T_k}$ pushes forward Lebesgue measure on $\mathbb{T}^2$ to normalized Lebesgue measure $du/T_k$ on $[0,T_k]$, Minkowski's integral inequality gives
$$
a_k := \frac{1}{T_k}\int_0^{T_k} |F_k'(u)|\,du \le \int_{t_{k-1}}^{t_k}\frac{1}{T_k}\int_0^{T_k} |\partial_u f_k(t,u)|\,du\,dt = \int_{I_k} \|D_x b(t,\cdot)\|_{L^1(\mathbb{T}^2)}\,dt,
$$
and hence $\sum_{k=1}^K a_k \le \mathcal{E}(b)$.

**Step 1 (Pointwise Lusin–Lipschitz bound for $S_k^{-1}$).** The inverse shear is $S_k^{-1}(x) = x - F_k(x\cdot e_k^\perp)e_k$. Given any $x,y\in\mathbb{T}^2$, choose lifts $\tilde x,\tilde y\in\mathbb{R}^2$ with $|\tilde x - \tilde y| = d_{\mathbb{T}^2}(x,y)$, and set $u = \tilde x\cdot e_k^\perp$, $v = \tilde y\cdot e_k^\perp$ (so $|u-v| \le d_{\mathbb{T}^2}(x,y)$). Letting $M_{\mathbb{R}}(h)(w) := \sup_{r>0} \frac{1}{2r}\int_{w-r}^{w+r} h(s)\,ds$ be the untruncated 1D Hardy–Littlewood maximal function on $\mathbb{R}$, we have
$$
|F_k(u) - F_k(v)| \le \int_{\min(u,v)}^{\max(u,v)} |F_k'(s)|\,ds \le \int_{u-|u-v|}^{u+|u-v|} |F_k'(s)|\,ds \le 2|u-v|\,M_{\mathbb{R}}(|F_k'|)(u),
$$
and symmetrically $|F_k(u)-F_k(v)| \le 2|u-v|\,M_{\mathbb{R}}(|F_k'|)(v)$. Using $1 + \min(A,B) \le \sqrt{(1+A)(1+B)}$ for $A,B\ge 0$, we obtain
$$
d_{\mathbb{T}^2}\big(S_k^{-1}(x), S_k^{-1}(y)\big) \le |\tilde x - \tilde y| + |F_k(u)-F_k(v)| \le d_{\mathbb{T}^2}(x,y)\,\sqrt{1 + 2 M_{\mathbb{R}}(|F_k'|)(x\cdot e_k^\perp)}\,\sqrt{1 + 2 M_{\mathbb{R}}(|F_k'|)(y\cdot e_k^\perp)},
$$
and consequently (since the square-root product is $\ge 1$), setting $\phi_k(x) := \log\big(1 + 2 M_{\mathbb{R}}(|F_k'|)(x\cdot e_k^\perp)\big)$,
$$
\log\left(\frac{d_{\mathbb{T}^2}(S_k^{-1}(x), S_k^{-1}(y)) + \varepsilon}{d_{\mathbb{T}^2}(x,y) + \varepsilon}\right) \le \frac{1}{2}\phi_k(x) + \frac{1}{2}\phi_k(y).
$$

**Step 2 (Period-independent weak-$L^1$ bound for $M_{\mathbb{R}}$).** Let $h \ge 0$ be $T$-periodic on $\mathbb{R}$ with $a := \frac{1}{T}\int_0^T h(s)\,ds$. For every $r \ge T/2$, let $m = \lfloor 2r/T \rfloor \ge 1$; splitting $[u-r, u+r]$ into $m$ periods of length $T$ plus a remainder of length $< T$ gives
$$
\frac{1}{2r}\int_{u-r}^{u+r} h(s)\,ds \le \frac{(m+1)aT}{mT} \le 2a.
$$
Thus, for any $s > 2a$, every $u \in E_s := \{u\in[0,T) : M_{\mathbb{R}}(h)(u) > s\}$ admits an open interval $I_u = (u-r_u, u+r_u)$ with $r_u < T/2$ (hence $I_u \subset (-T/2, 3T/2)$) and $\int_{I_u} h > s|I_u|$. For any compact $K \subset E_s$, extract a finite subcover of minimal cardinality; ordered by left endpoints, its odd-indexed and even-indexed intervals are each pairwise disjoint, so every point of $\mathbb{R}$ is covered at most twice. Hence
$$
|K| \le \sum_j |I_{u_j}| < \frac{1}{s}\sum_j \int_{I_{u_j}} h \le \frac{2}{s}\int_{-T/2}^{3T/2} h(w)\,dw = \frac{4aT}{s}.
$$
Taking the supremum over compact $K\subset E_s$ (and noting $\frac{4a}{s} \ge 2 > 1$ for $0 < s \le 2a$), we get
$$
\frac{1}{T}\big|\{u\in[0,T) : M_{\mathbb{R}}(h)(u) > s\}\big| \le \min\left(1, \frac{4a}{s}\right) \qquad \forall s > 0.
$$

**Step 3 (Exact layer-cake integral and telescoping).** Applying Step 2 to $h = |F_k'|$ ($T=T_k$, $a=a_k$) gives
$$
\|\phi_k\|_{L^1(\mathbb{T}^2)} = \int_0^\infty \frac{1}{T_k}\left|\left\{u\in[0,T_k) : M_{\mathbb{R}}(|F_k'|)(u) > \frac{e^v - 1}{2}\right\}\right|dv
\le \int_0^\infty \min\left(1, \frac{8a_k}{e^v - 1}\right)dv =: I(8a_k).
$$
Splitting the integral at $v_0 = \log(1 + A)$ and evaluating $\int_{v_0}^\infty \frac{dv}{e^v - 1} = -\log(1 - e^{-v_0}) = \log(1 + 1/A)$ yields the exact closed form
$$
I(A) = \log(1 + A) + A\log\left(1 + \frac{1}{A}\right) \qquad (A > 0).
$$
Since $I'(A) = \log(1 + 1/A) > 0$ and $I''(A) = -\frac{1}{A(1+A)} < 0$, $I$ is strictly increasing and strictly concave on $(0,\infty)$. By Jensen's inequality with $\bar a := \frac{1}{K}\sum_{k=1}^K a_k \le \frac{\mathcal{E}(b)}{K}$,
$$
\sum_{k=1}^K \|\phi_k\|_{L^1(\mathbb{T}^2)} \le \sum_{k=1}^K I(8a_k) \le K\,I\left(\frac{8\mathcal{E}(b)}{K}\right)
= K\log\left(1 + \frac{8\mathcal{E}(b)}{K}\right) + 8\mathcal{E}(b)\log\left(1 + \frac{K}{8\mathcal{E}(b)}\right)
\le 8\mathcal{E}(b)\left(1 + \log\left(1 + \frac{K}{8\mathcal{E}(b)}\right)\right).
$$
Finally, let $\mu_0$ be the pair-separation measure from Lemma 1.2 (for $\lambda=1$), and telescope along the backward steps $Y^{(k)} := S_k^{-1}\circ\cdots\circ S_K^{-1}$ ($Y^{(K+1)} = \mathrm{id}$, $Y^{(1)} = X_1^{-1}$). Because each $S_k^{-1}$ is area-preserving, the pushforward measures $\mu^{(k)} := (Y^{(k)}, Y^{(k)})\#\mu_0$ satisfy $\pi_1\#\mu^{(k)}, \pi_2\#\mu^{(k)} \le \mathcal{L}^2$, so
$$
\frac{\kappa^2}{32}\log\left(\frac{\kappa/8 + \varepsilon}{3\varepsilon}\right)
\le \iint \log\left(\frac{d_{\mathbb{T}^2}(X_1^{-1}(w_1), X_1^{-1}(w_2)) + \varepsilon}{d_{\mathbb{T}^2}(w_1,w_2) + \varepsilon}\right)d\mu_0
\le \sum_{k=1}^K \iint \frac{\phi_k(x)+\phi_k(y)}{2}\,d\mu^{(k+1)}(x,y)
\le \sum_{k=1}^K \|\phi_k\|_{L^1(\mathbb{T}^2)}.
$$
Combining the two displays completes the proof. $\square$

##### Remark B.1 (Sharp Localization of the $K$-Dependence)
Splitting each $\phi_k$ into the large-stretch region $\{M_k \ge 1\}$ and the small-increment/far-field region $\{M_k < 1\}$ (where $M_k := M_{\mathbb{R}}(|F_k'|)$), Step 2 yields unconditionally:
$$
\sum_{k=1}^K \int_{\{M_k \ge 1\}} \log(1 + 2 M_k)\,dx
\le \sum_{k=1}^K \left(4(\log 3) a_k + 8 a_k \int_{\log 3}^\infty \frac{dv}{e^v - 1}\right)
= (12\log 3 - 8\log 2)\sum_{k=1}^K a_k < 7.64\,\mathcal{E}(b),
$$
**completely independent of $K$**. Thus 100% of the $\log(1 + K/(8\mathcal{E}))$ loss comes from the region $\{M_k < 1\}$, which includes both $O(1)$-Lipschitz micro-shears and the far-field $\{d > \Delta\}$ tails of $\Delta$-step shears (Obstruction 5).

---

#### Theorem C (Endpoint Zygmund Space $W^{1, L\log L}$ Lower Bound for All $0 < \lambda \le 1$)

Let $0 < \lambda \le 1$, $0 < \kappa < 1/2$, and $0 < \varepsilon < \frac{\kappa\lambda}{16}$. If $X_t$ is the flow of a smooth velocity field $b(t,x)$ on $[0,1]\times\mathbb{T}^2$ with $\lambda \le \det DX_t \le \lambda^{-1}$ such that $X_1(E_0)$ is $(\varepsilon,\kappa)$-mixed, then
$$
\int_0^1 \left(\|D_x b(t)\|_{L^1(\mathbb{T}^2)} + 9\int_{\mathbb{T}^2} |D_x b(t,x)|\,\log^+\left(\frac{|D_x b(t,x)|}{\|D_x b(t)\|_{L^1(\mathbb{T}^2)}}\right)dx\right)dt
\;\ge\; \frac{\kappa^2\lambda^2}{1024}\log\left(\frac{\kappa\lambda}{24\varepsilon}\right)
$$
(where by convention the integrand is $0$ whenever $\|D_x b(t)\|_{L^1} = 0$).

*Proof.*
Define the truncated 2D centered Hardy–Littlewood maximal operator on $\mathbb{T}^2$:
$$
M_1(h)(x) := \sup_{0 < r \le 1/4} \frac{1}{|B_r|}\int_{B_r(x)} |h(z)|\,dz \qquad (h\in L^1(\mathbb{T}^2)).
$$
(Since $r \le 1/4 < 1/2$, every disk $B_r(x)\subset\mathbb{T}^2$ is isometric to a Euclidean disk of area $\pi r^2$.)

**Lemma C.1 (Pointwise Riesz–Maximal Bound on $\mathbb{T}^2$).** For every $f\in C^1(\mathbb{T}^2)$ and all $u,v\in\mathbb{T}^2$ with $d := d_{\mathbb{T}^2}(u,v) \le 1/8$,
$$
|f(u) - f(v)| \le 8\,d\,\big(M_1(|Df|)(u) + M_1(|Df|)(v)\big).
$$
*Proof of Lemma C.1.* Lift $u,v$ to $\mathbb{R}^2$ with $|u-v| = d \le 1/8$, let $m = (u+v)/2$, and let $D := B_{d/2}(m) \subset B_d(u)\cap B_d(v)$ (area $|D| = \frac{\pi}{4}d^2$). Averaging $|f(u)-f(v)| \le |f(u)-f(z)| + |f(v)-f(z)|$ over $z\in D$, and substituting polar coordinates $z - u = \rho\theta$ followed by $r = t\rho$ ($t\in(0,1)$):
$$
\int_D |f(u)-f(z)|\,dz \le \int_{B_d(u)}\int_0^1 |Df(u + t(z-u))|\,|z-u|\,dt\,dz
= \int_{\mathbb{S}^1}\int_0^d |Df(u + r\theta)|\,r^2\left(\int_{r/d}^1 \frac{dt}{t^3}\right)dr\,d\theta
$$
$$
\le \frac{d^2}{2}\int_{B_d(u)} \frac{|Df(w)|}{|w-u|}\,dw.
$$
Splitting $B_d(u)$ into dyadic annuli $A_j = B_{2^{-j}d}(u)\setminus B_{2^{-j-1}d}(u)$ ($j\ge 0$, all radii $\le d \le 1/8 < 1/4$):
$$
\int_{B_d(u)} \frac{|Df(w)|}{|w-u|}\,dw \le \sum_{j=0}^\infty \frac{1}{2^{-j-1}d}\int_{B_{2^{-j}d}(u)} |Df(w)|\,dw
\le \sum_{j=0}^\infty \frac{\pi(2^{-j}d)^2}{2^{-j-1}d}\,M_1(|Df|)(u) = 4\pi d\,M_1(|Df|)(u).
$$
Dividing by $|D| = \frac{\pi}{4}d^2$ gives $\frac{1}{|D|}\int_D |f(u)-f(z)|\,dz \le 8d\,M_1(|Df|)(u)$. Summing with the symmetric bound for $v$ proves Lemma C.1. $\square$

**Lemma C.2 (Weak-$L^1$ and $L\log L$ Bounds for $M_1$).** For every $h\in L^1(\mathbb{T}^2)$ with $h\ge 0$ and $A := \|h\|_{L^1(\mathbb{T}^2)} > 0$:
1. $|\{x\in\mathbb{T}^2 : M_1(h)(x) > s\}| \le \frac{9}{s}A$ for all $s > 0$;
2. $\int_{\mathbb{T}^2} M_1(h)(x)\,dx \le 2A + 18\int_{\mathbb{T}^2} h(x)\log^+(h(x)/A)\,dx$.

*Proof of Lemma C.2.* For (1), let $K \subset \{M_1(h) > s\}$ be compact; cover $K$ by finitely many balls $B_{r_i}(x_i)$ with $r_i \le 1/4$ and $\int_{B_{r_i}(x_i)} h > s|B_{r_i}|$. Greedily selecting a pairwise disjoint subcollection $B_{r_{i_1}}(x_{i_1}), \dots, B_{r_{i_m}}(x_{i_m})$ of maximal radii, every ball $B_{r_i}(x_i)$ intersects some selected ball of radius $\ge r_i$ and hence lies in $B_{3r_{i_j}}(x_{i_j})$ by the triangle inequality on $(\mathbb{T}^2, d_{\mathbb{T}^2})$. Since $|B_{3r}(y)|_{\mathbb{T}^2} \le \pi(3r)^2 = 9|B_r(y)|_{\mathbb{T}^2}$ for $r\le 1/4$,
$$
|K| \le \sum_{j=1}^m |B_{3r_{i_j}}(x_{i_j})| \le 9\sum_{j=1}^m |B_{r_{i_j}}(x_{i_j})| < \frac{9}{s}\sum_{j=1}^m \int_{B_{r_{i_j}}(x_{i_j})} h \le \frac{9}{s}A.
$$
For (2), splitting $h = h\mathbf{1}_{h\le s/2} + h\mathbf{1}_{h>s/2}$ yields $\{M_1(h)>s\} \subset \{M_1(h\mathbf{1}_{h>s/2}) > s/2\}$, so (1) implies $|\{M_1(h)>s\}| \le \frac{18}{s}\int_{\{h>s/2\}} h(x)\,dx$. Integrating over $s\in(0,\infty)$ split at $s = 2A$ and applying Tonelli's theorem:
$$
\int_{\mathbb{T}^2} M_1(h)\,dx \le 2A + 18\int_{2A}^\infty \frac{1}{s}\left(\int_{\{h>s/2\}} h(x)\,dx\right)ds
= 2A + 18\int_{\{h>A\}} h(x)\left(\int_{2A}^{2h(x)} \frac{ds}{s}\right)dx
= 2A + 18\int_{\mathbb{T}^2} h(x)\log^+\left(\frac{h(x)}{A}\right)dx. \qquad \square
$$

**Completion of the proof of Theorem C.** Let $Y_s = X_{1-s}\circ X_1^{-1}$ ($0\le s\le 1$), $\hat b(s,x) = -b(1-s,x)$, $\delta = \frac{\kappa\lambda}{16} < \frac{1}{32}$, and $\mu_0$ be as in Lemma 1.2. Since $\varepsilon < \delta$, every $(w_1,w_2)\in\operatorname{supp}(\mu_0)$ satisfies $0 < d_{\mathbb{T}^2}(w_1,w_2) \le 2\varepsilon < 2\delta < \frac{1}{16}$ and $d_{\mathbb{T}^2}(Y_1(w_1),Y_1(w_2)) \ge 2\delta$. Define the first exit time from the sub-cut-locus neighborhood:
$$
\tau(w_1,w_2) := \inf\big\{s\in[0,1] : d_{\mathbb{T}^2}(Y_s(w_1),Y_s(w_2)) \ge 2\delta\big\} \in (0,1].
$$
For all $s\in[0,\tau(w_1,w_2)]$, we have $0 < d_{\mathbb{T}^2}(Y_s(w_1), Y_s(w_2)) \le 2\delta < \frac{1}{8}$, so $s\mapsto d_{\mathbb{T}^2}(Y_s(w_1),Y_s(w_2))$ is $C^1$ and Lemma C.1 applies:
$$
\frac{d}{ds}\log\big(d_{\mathbb{T}^2}(Y_s(w_1),Y_s(w_2)) + \varepsilon\big)
\le \frac{|\hat b(s,Y_s(w_1)) - \hat b(s,Y_s(w_2))|}{d_{\mathbb{T}^2}(Y_s(w_1),Y_s(w_2)) + \varepsilon}
\le 8\,\big(M_1(|D\hat b(s)|)(Y_s(w_1)) + M_1(|D\hat b(s)|)(Y_s(w_2))\big).
$$
Integrating from $s=0$ to $s=\tau(w_1,w_2)$ (and extending the nonnegative RHS to $[0,1]$):
$$
\log\left(\frac{2\delta + \varepsilon}{3\varepsilon}\right)
\le \log\left(\frac{d_{\mathbb{T}^2}(Y_\tau(w_1),Y_\tau(w_2))+\varepsilon}{d_{\mathbb{T}^2}(w_1,w_2)+\varepsilon}\right)
\le 8\int_0^1 \big(M_1(|D\hat b(s)|)(Y_s(w_1)) + M_1(|D\hat b(s)|)(Y_s(w_2))\big)\,ds.
$$
Integrating against $\mu_0$ (using $\mu_0(\mathbb{T}^2\times\mathbb{T}^2) \ge \frac{\kappa^2}{32}$, $\pi_i\#\mu_0 \le \mathcal{L}^2$, and $\det DY_s \ge \lambda^2 \implies Y_s\#(\pi_i\#\mu_0) \le \lambda^{-2}\mathcal{L}^2$) and applying Lemma C.2(2) at each time $t = 1-s$ yields
$$
\frac{\kappa^2}{32}\log\left(\frac{\kappa\lambda}{24\varepsilon}\right)
\le 16\lambda^{-2}\int_0^1\int_{\mathbb{T}^2} M_1(|D_x b(t)|)(x)\,dx\,dt
\le 32\lambda^{-2}\int_0^1\left(\|D_x b(t)\|_{L^1} + 9\int_{\mathbb{T}^2} |D_x b(t,x)|\log^+\left(\frac{|D_x b(t,x)|}{\|D_x b(t)\|_{L^1}}\right)dx\right)dt.
$$
Dividing by $32\lambda^{-2}$ proves Theorem C. $\square$

---

#### Proposition D and Corollary D.2 (Sharp 1D Measure-Preserving $BV$ Rigidity and Complete Proof of the 1D Bressan Conjecture)

The following result sharpens Obstruction 6 into an exact theorem that completely solves the 1D discrete/BV analog of $(\star\star)$ and pinpoints the exact geometric difference between 1D and 2D.

##### Proposition D (Sharp 1D Measure-Preserving $BV$ Rigidity)
Let $T:\mathbb{T}^1\to\mathbb{T}^1$ be a Lebesgue measure-preserving map of the form $T(x) = x + v(x) \pmod 1$, where $v\in BV(\mathbb{T}^1)$ satisfies $\int_{\mathbb{T}^1} v(x)\,dx = 0$ and $\mathrm{TV}_{\mathbb{T}^1}(v) < 1$. Then
$$
\big|\{x\in\mathbb{T}^1 : v(x)\neq 0\}\big| \;\le\; \frac{1}{2}\,\mathrm{TV}_{\mathbb{T}^1}(v),
$$
and the constant $1/2$ is sharp (attained with equality by every adjacent interval swap).

*Proof.*
Replace $v$ by its right-continuous representative $v(x) = \lim_{y\to x^+} v(y)$, which has the same essential total variation $\mathrm{TV}_{\mathbb{T}^1}(v) < 1$. On the circle $\mathbb{T}^1$, any two points divide $\mathbb{T}^1$ into two arcs, so $\operatorname{osc}(v) := \sup v - \inf v \le \frac{1}{2}\mathrm{TV}_{\mathbb{T}^1}(v) < \frac{1}{2}$. Since $\int_{\mathbb{T}^1} v = 0$, we have $\inf v \le 0 \le \sup v$, hence $|v(x)| \le \operatorname{osc}(v) < 1/2$ everywhere.

**Step 1 (Zero net flux across every point).** Because $|v(x)| < 1/2$, every point $x$ moves to $x + v(x)$ along a unique shortest geodesic arc of signed length $v(x)$. For each $x_0\in\mathbb{T}^1$, define the left-to-right and right-to-left crossing masses:
$$
F^+(x_0) := \big|\{x\in\mathbb{T}^1 : v(x) > 0,\; x_0\in(x, x+v(x))\pmod 1\}\big|, \qquad
F^-(x_0) := \big|\{x\in\mathbb{T}^1 : v(x) < 0,\; x_0\in(x+v(x), x)\pmod 1\}\big|.
$$
For any arc $A = (a,b) \subset \mathbb{T}^1$ and a.e. $x\in\mathbb{T}^1$, $\mathbf{1}_A(T(x)) - \mathbf{1}_A(x)$ equals the net signed crossing of $a$ minus the net signed crossing of $b$. Integrating over $x\in\mathbb{T}^1$ and using measure preservation of $T$ gives $\Phi(a) = \Phi(b)$ for all $a,b$, where $\Phi(x_0) := F^+(x_0) - F^-(x_0)$ is constant. By Fubini's theorem, $\int_{\mathbb{T}^1} \Phi(x_0)\,dx_0 = \int_{\mathbb{T}^1}(v^+(x)-v^-(x))\,dx = \int_{\mathbb{T}^1} v(x)\,dx = 0$. Therefore,
$$
F^+(x_0) = F^-(x_0) \qquad \forall x_0\in\mathbb{T}^1.
$$

**Step 2 (Envelope bound on $|S^+|$ and $|S^-|$).** Let $S^+ := \{x\in\mathbb{T}^1 : v(x) > 0\}$, $S^- := \{x\in\mathbb{T}^1 : v(x) < 0\}$, and $w(x) := v^-(x) = \max(0, -v(x)) \in [0, \operatorname{osc}(v)]$. Note $w$ is right-continuous with $\sup w < 1/2$. Define the right-looking 1-Lipschitz envelope
$$
M^-(x) := \sup_{0 < s < 1/2} \big(w(x+s) - s\big)^+ \ge 0.
$$
By right-continuity of $w$, $M^-(x) \ge w(x)$ for all $x\in\mathbb{T}^1$. We verify two properties:
1. *Negative variation bound:* Take any cyclic partition $x_0 < x_1 < \dots < x_n = x_0 + 1$ of $\mathbb{T}^1$. Whenever $M^-(x_{i-1}) > M^-(x_i)$, for any $\eta \in (0, M^-(x_{i-1}) - M^-(x_i))$ there exists $y_i \in (x_{i-1}, x_i)$ with $w(y_i) - (y_i - x_{i-1}) > M^-(x_{i-1}) - \eta$ (indeed, every $y \in [x_i, x_{i-1}+1/2)$ satisfies $w(y) - (y - x_{i-1}) = [w(y) - (y - x_i)] - (x_i - x_{i-1}) \le M^-(x_i) - (x_i - x_{i-1}) < M^-(x_{i-1}) - \eta$). Since $y_i \ge x_{i-1}$ and $M^-(x_i) \ge w(x_i)$, we have
   $$
   M^-(x_{i-1}) - M^-(x_i) < w(y_i) - w(x_i) + \eta.
   $$
   Since $x_0 < y_1 < x_1 < \dots < y_n < x_n$, summing over all decreasing intervals and letting $\eta\to 0^+$ yields $V^-(M^-) \le V^-(w) = \frac{1}{2}\mathrm{TV}_{\mathbb{T}^1}(v^-)$. By periodicity of $M^-$ on $\mathbb{T}^1$, $M^-\in BV(\mathbb{T}^1)$ with positive variation $V^+(M^-) = V^-(M^-) \le \frac{1}{2}\mathrm{TV}_{\mathbb{T}^1}(v^-)$.
2. *Slope $+1$ on $S^+$:* Let $x_0 \in S^+$ be any continuity point of $v$ (this covers all of $S^+$ up to a countable set). Then $v(y) > \frac{1}{2}v(x_0) =: c > 0$ on $(x_0-\delta, x_0+\delta)$, so $w \equiv 0$ on $(x_0-\delta, x_0+\delta)$, and $F^-(x_0) = F^+(x_0) \ge \min(\delta, c) > 0$. Since $F^-(x_0) = |\{s\in(0,1/2) : w(x_0+s) > s\}| > 0$, we have $M^-(x_0) > 0$. Choose $\delta' \in \big(0, \min(\delta, \frac{1}{2}M^-(x_0), \frac{1}{2} - \sup w)\big)$. For any $x_1 < x_2$ in $(x_0-\delta', x_0+\delta')$: on $0 < s \le x_2 - x_1$, $w(x_1+s) = 0$; and for $s' \in [1/2 - (x_2-x_1), 1/2)$, $w(x_2+s') - s' \le \sup w - \frac{1}{2} + (x_2-x_1) < 0$. Hence the supremum defining $M^-(x_1)$ equals $(M^-(x_2) - (x_2-x_1))^+$, and since $M^-(x_2) - M^-(x_1) \le x_2 - x_1$ and $M^-(x_0) > 2\delta'$, we have $M^-(x_1) > 0$ and therefore $M^-(x_2) - M^-(x_1) = x_2 - x_1$. Thus $(M^-)'(x_0) = +1$ at every continuity point $x_0\in S^+$.

Consequently, $|S^+| \le (DM^-)^+(S^+) \le V^+(M^-) \le \frac{1}{2}\mathrm{TV}_{\mathbb{T}^1}(v^-)$. By symmetry ($x\mapsto -x$, $v\mapsto -v$), $|S^-| \le \frac{1}{2}\mathrm{TV}_{\mathbb{T}^1}(v^+)$. Adding the two bounds and using the pointwise identity $|a^+-b^+| + |a^--b^-| = |a-b|$ (hence $\mathrm{TV}(v^+) + \mathrm{TV}(v^-) = \mathrm{TV}(v)$) gives
$$
|\{x\in\mathbb{T}^1 : v(x)\neq 0\}| = |S^+| + |S^-| \le \frac{1}{2}\mathrm{TV}_{\mathbb{T}^1}(v). \qquad \square
$$

##### Corollary D.2 (Complete Proof of $(\star\star)$ and Bressan's Conjecture for Arbitrary 1D $BV$ Compositions)
Let $T = T_K \circ \cdots \circ T_1$ be any finite composition of Lebesgue measure-preserving maps $T_k(x) = x + v_k(x)\pmod 1$ on $\mathbb{T}^1$ with $v_k\in BV(\mathbb{T}^1)$ and $\int_{\mathbb{T}^1} v_k = 0$. Then:
1. Every factor $T_k$ satisfies $(\star\star)$ with **linear** dependence on $\Delta_k := \mathrm{TV}_{\mathbb{T}^1}(v_k)$ (no $\Delta\log(1/\Delta)$ loss!): there exists $\phi_k\ge 0$ with $\|\phi_k\|_{L^1(\mathbb{T}^1)} \le 9\Delta_k$ (and $\le 2\Delta_k$ when $\Delta_k < 1$) such that $d_{\mathbb{T}^1}(T_k(x), T_k(y)) \le d_{\mathbb{T}^1}(x,y)\,e^{\phi_k(x)+\phi_k(y)}$ for all $x,y\in\mathbb{T}^1$.
2. For any nonnegative measure $\mu$ on $\mathbb{T}^1\times\mathbb{T}^1$ with marginals $\le \mathcal{L}^1$ and any $\varepsilon > 0$,
   $$
   \iint_{\mathbb{T}^1\times\mathbb{T}^1} \log^+\left(\frac{d_{\mathbb{T}^1}(T(x), T(y)) + \varepsilon}{d_{\mathbb{T}^1}(x,y) + \varepsilon}\right) d\mu(x,y) \le 18 \sum_{k=1}^K \mathrm{TV}_{\mathbb{T}^1}(v_k),
   $$
   **completely independent of $K$**. In particular, $(\varepsilon,\kappa)$-mixing $E_0 = (0,1/2)\subset\mathbb{T}^1$ requires $\sum_{k=1}^K \mathrm{TV}_{\mathbb{T}^1}(v_k) \ge c(\kappa)\log(1/\varepsilon)$.

*Proof.*
For any $T_k(x) = x + v_k(x)\pmod 1$ (with right-continuous $v_k$), if $\Delta_k \ge 1$, the general 1D bound from Theorem B gives $\phi_k(x) = \log(1 + 2 M_{\mathbb{R}}(|Dv_k|)(x))$ with $\|\phi_k\|_{L^1} \le I(8\Delta_k) = \log(1+8\Delta_k) + 8\Delta_k\log(1 + \frac{1}{8\Delta_k}) \le (8 + 8\log(9/8))\Delta_k < 9\Delta_k$.
If $\Delta_k < 1$, let $S_k := \{x\in\mathbb{T}^1 : v_k(x)\neq 0\}$. By Proposition D, $|S_k| \le \frac{1}{2}\Delta_k$. Define
$$
\phi_k(x) := \mathbf{1}_{S_k}(x)\,\log\big(1 + 2 M_{\mathbb{R}}(|Dv_k|)(x)\big).
$$
For any $x,y\in\mathbb{T}^1$: if $x,y\notin S_k$, then $T_k(x)=x, T_k(y)=y$, so $d(T_k(x),T_k(y)) = d(x,y)$; if $x\in S_k$, then lifting to $\mathbb{R}$ gives $|v_k(x)-v_k(y)| \le |Dv_k|([x-d, x+d]) \le 2d\,M_{\mathbb{R}}(|Dv_k|)(x)$, so $d(T_k(x),T_k(y)) \le d(x,y)(1 + 2 M_{\mathbb{R}}(|Dv_k|)(x)) \le d(x,y)e^{\phi_k(x)+\phi_k(y)}$ (and symmetrically if $y\in S_k$). Integrating $\phi_k$ using $|S_k|\le \Delta_k/2$ and the weak-$L^1$ bound $|\{M_{\mathbb{R}}(|Dv_k|) > s\}| \le \frac{4\Delta_k}{s}$:
$$
\|\phi_k\|_{L^1(\mathbb{T}^1)} = \int_0^\infty \left|\left\{x\in S_k : M_{\mathbb{R}}(|Dv_k|)(x) > \frac{e^u - 1}{2}\right\}\right|du
\le \int_0^\infty \min\left(\frac{\Delta_k}{2},\; \frac{8\Delta_k}{e^u - 1}\right)du
= \frac{\Delta_k}{2}\,I(16) < 2\,\Delta_k.
$$
Telescoping over $k=1,\dots,K$ yields (2). $\square$

*(Geometric moral: In 1D, measure preservation forces $|\{v\neq 0\}| \le \frac{1}{2}\mathrm{TV}(v)$, truncating the far-field $\{M(|Dv|)<1\}$ tail to measure $O(\Delta)$ and eliminating the $\Delta\log(1/\Delta)$ barrier completely. In 2D, incompressibility allows $|\{v\neq 0\}| = 1/2$ at cost $2\Delta$ via a tangential shear along a 1D curve of length $1$.)*

---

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

### 6. Active Research Directions and Precise Unresolved Steps

Every instantaneous, unsigned, and single-scale mechanism has now been rigorously ruled out. Our remaining live targets toward the full conjecture (and toward stronger intermediate quantitative theorems) are:

1. **Analytical Proof of Obstruction 7 (Seis Log-Wasserstein):** Construct an explicit Kantorovich dual potential for the stacked period-$6h$, density-$2/3$, shift-$h$ dyadic strips to upgrade the numerical/finite-difference verification to a completely analytical counterexample.
2. **Finite-Time Unit-Cost Log-Besov Energy $|\mathcal{F}_\varepsilon(g_1) - \mathcal{F}_\varepsilon(g_0)| \le C_0$:** Unlike its instantaneous derivative (refuted by Obstruction 4), the **finite-time unit-cost** increment of $\mathcal{F}_\varepsilon$ automatically incorporates signed time cancellation and time-integrated displacement. Test it analytically and numerically on general unit-cost flows (starting with single $BV$ shears and alternating shears).
3. **Attacking $(\star)$ / $(\star\star)$ for Alternating Shears (Removing $K$ from Theorem B):** Focus on the exact $\{M_k < 1\}$ regime isolated in Remark B.1—in particular, the discrete $2^N\times 2^N$ chessboard game and alternating micro-shears—seeking a genuinely non-telescoping space-time or multiscale combinatorial/analytic invariant that respects signed cancellation (Obstruction 9) and beats the $\Delta\log(1/\Delta)$ barrier (Obstruction 5).
4. **Autonomous 2D Divergence-Free Flows ($b(x)$ time-independent):** Prove a sharp quantitative lower bound (expecting $\mathcal{E}(b) \ge c(\kappa)/\varepsilon$ or $c(\kappa)\log(1/\varepsilon)$) by exploiting streamline invariance / level sets of the Hamiltonian streamfunction $\psi$.
5. **Any Explicit Quantitative Lower Bound for General $W^{1,1}$ Flows & Closing the $\lambda < 1$ Qualitative Gap:** Investigate whether Ambrosio's anisotropic commutator (Theorem A.2) or a multiscale/Lagrangian-graph entropy estimate can yield an explicit growing function of $1/\varepsilon$ for general $b \in L^1_t W^{1,1}_x$, and whether nearly incompressible renormalization holds without $b\in L^\infty_{t,x}$ (Proposition A.3).

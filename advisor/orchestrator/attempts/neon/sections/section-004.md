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


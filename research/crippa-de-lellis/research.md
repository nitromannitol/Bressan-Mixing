# Research Log: Degeneration of the Crippa–De Lellis Constant as $p \downarrow 1$

## 1. Verification of Known Upper and Lower Bounds (2026-11-26 10:08 EST)

### 1.1 Setting and Notation
On the flat unit torus $\mathbb T^2 = (\mathbb R/\mathbb Z)^2$ with torus distance $d(\cdot,\cdot)$, let $A_1 = \{(x,y)\in\mathbb T^2 : 0 \le y < 1/2\}$. For a smooth velocity field $b$ on $[0,1]\times\mathbb T^2$ with flow $X_t$, compression constant $\kappa'\in(0,1]$ means $\kappa'|\Omega|\le |X_t(\Omega)|\le |\Omega|/\kappa'$ for all measurable $\Omega$ and $t\in[0,1]$. A measurable set $E$ is $\kappa$-mixed at scale $\varepsilon$ if every disk $K$ of radius $\varepsilon$ satisfies $\kappa|K|\le |K\cap E|\le (1-\kappa)|K|$. Write $L=\log(1/\varepsilon)$ and
$$
\mathcal A_p(b) := \int_0^1 \|D_x b(t,\cdot)\|_{L^p(\mathbb T^2)}\,dt, \qquad \mathcal A(b) := \mathcal A_1(b),
$$
with $|D_x b|$ the Frobenius norm. Let $c^*(\kappa,\kappa',p)$ be the largest constant such that $\mathcal A_p(b)\ge c^*(\kappa,\kappa',p)L$ whenever $X_1(A_1)$ is $\kappa$-mixed at scale $\varepsilon\in(0,1/4)$. Unless stated otherwise, fix $\kappa=1/4$, $\kappa'=1$, and write $c^*(p)=c^*(1/4,1,p)$.

---

### 1.2 Verification of Item 1: Upper bound $c^*(p) \le C/\log(1/(p-1))$ [PROVED]

**Proposition 1.1.** *There is an absolute constant $C>0$ such that for every $\theta\in(0,1/4]$ and $p=1+\theta$,*
$$
c^*(1/4, 1, 1+\theta) \le \frac{C}{\log(1/\theta)}.
$$

*Proof (checking `refs/stronger-gradient-norms.md` and Hölder + Jensen).*
Let $n\ge 8$ be a multiple of $4$, and put $h = n^{-n}$. In `refs/sweeping-parallel-bands.tex` (Theorem 1 with $B=J=n$), the piecewise isometry $W = f_N \circ \cdots \circ f_1$ satisfies $W^{-1}(A_1) = A_h$ and consists of:
- at most $\sum_{j=0}^{n-1} (n^j h)^{-2} \le 2h^{-2}$ quarter turns of squares of side $\ell \in \{h, nh, \dots, 1/n\}$;
- at most $8\sum_{j=0}^{n-1} (n^j h)^{-2} \le 9h^{-2}$ half-turns of rectangles of sides $2\ell\times\ell$, $\ell\times\ell$, and $(\ell/2)\times\ell$ (aspect ratio $\le 2$);
- $4/h$ shears $S_t$ of vertical displacement $n\tau = nh/4 \le 1/2$, and $2n$ direct vertical strip translations $T_{R_I}(\Delta)$ with $\Delta = n\ell/2 \le 1/2$.

Thus $N \le 11 h^{-2} + 4h^{-1} + 2n \le 12 h^{-2}$ (since $h \le 8^{-8}$). Every strip in the vertical translations has width and complement width at least $h/8$.

Set $\mu = h^8$ and $q = \lceil 1/\mu \rceil$.
1. *Smooth rotations:* On $(-1,1)^2$, let $H(z) = \frac12\|z\|_{2q}^2$ and $G=\{H<1/2\}$.
   - Homogeneity of $D^2H$ of degree $0$ lets us evaluate on $\|z\|_{2q}=1$: $\partial_i H = \|z\|_{2q}^{2-2q}z_i^{2q-1}$, so
     $$
     \partial_i^2 H = (2q-1)z_i^{2q-2} - (2q-2)z_i^{4q-2} \in [0, 2q-1], \qquad
     |\partial_1\partial_2 H| = (2q-2)|z_1|^{2q-1}|z_2|^{2q-1} \le 2q-2.
     $$
     Hence $|D^2 H| \le 4q$ away from $0$.
   - On $G$, writing $u_i = |z_i|/\|z\|_{2q}$ gives $u_1^{4q-2}+u_2^{4q-2} \le u_1^{2q}+u_2^{2q}=1$, so $|\nabla H| \le \|z\|_{2q} \le 1$.
   - $G \supset (-2^{-1/(2q)}, 2^{-1/(2q)})^2$, so $|(-1,1)^2\setminus G| \le 4(1-2^{-1/q}) \le 4\mu$.
   - Choosing $\chi\in C_c^\infty(0,1/2)$ with $0\le\chi\le 1$, $\chi\equiv 1$ on $[\mu, 1/2-\mu]$, $\int|\chi'|=2$, and $|\chi'|\le 2/\mu$, the exceptional set in $(-1,1)^2$ has area $\le 4\mu + 4\mu|G| \le 20\mu$. On $G$,
     $$
     |D(\chi(H)\nabla^\perp H)| \le |\chi'(H)|\,|\nabla H|^2 + |\chi(H)|\,|D^2H| \le \frac{2}{\mu} + 4q \le \frac{10}{\mu}.
     $$
   - Scaling to a rectangle $Z$ of sides $s_1, s_2$ (aspect ratio $\le 2$) by $T=\operatorname{diag}(s_1/2, s_2/2)$ conjugates $Dw$ to $T (Dw\circ T^{-1}) T^{-1}$, multiplying the pointwise Frobenius norm by at most $\max(s_1,s_2)/\min(s_1,s_2)\le 2$, while multiplying the $L^1$ cost by at most $\frac14\max(s_1,s_2)^2$. Multiplying velocity by the quarter/half period ($\le |G|\le 4$) keeps $|D_x w| \le C_1/\mu$ and exceptional area $\le 5\mu s_1 s_2 \le 5\mu$.
2. *Smooth vertical translations:* For $T_U(s)$ with $|s|\le 1/2$ and strip/complement width $\ge h/8 \gg 2\mu$, smoothing $\mathbf 1_U(x)$ across collars of width $\mu$ at each of the two edges gives a divergence-free field $(0, s\psi(x))$ with $|\psi'|\le 2/\mu$, $\int|\psi'|=2$, hence $L^1$ cost $2|s|$, pointwise gradient $\le 2|s|/\mu \le 1/\mu$, and exceptional area $2\mu$.
3. *Concatenation:* The sum of all exceptional areas is at most $N\cdot 5\mu \le 60 h^{-2}\cdot h^8 = 60 h^6 < h^2$ (for $h\le 8^{-8}$). Placing the $N$ smooth flows on consecutive equal subintervals of $[0,1]$ with a fixed smooth time-change flat at endpoints (derivative $\le 2$) and reversing time preserves $\mathcal A(b)\le C_0 n$, gives $|X_1(A_1)\triangle A_h|<h^2$, and yields
   $$
   M := \max\Big(1, \sup_{t,z}|D_x b(t,z)|\Big) \le 2N \cdot \frac{C_1}{\mu} \le C_2 h^{-10} \le h^{-11}
   $$
   (for $n\ge 8$ sufficiently large, or $M\le C_3 h^{-10}$ for all $n\ge 8$).

Now let $\theta\in(0,1/4]$ and set $\varepsilon = e^{-1/\theta} \in (0, e^{-4}] \subset (0,1/4)$, so $L = 1/\theta \ge 4$. Let $n\ge 8$ be the least multiple of $4$ with $h = n^{-n} \le \varepsilon^2$.
- *Mixing:* Integrating $\mathbf 1_{A_h}-\frac12$ along vertical chords of any disk $K$ of radius $\varepsilon$ gives
  $$
  \left|\frac{|K\cap X_1(A_1)|}{|K|} - \frac12\right| \le \frac{h}{2\pi\varepsilon} + \frac{h^2}{\pi\varepsilon^2} \le \frac{\varepsilon}{2\pi} + \frac{\varepsilon^2}{\pi} < \frac14,
  $$
  so $X_1(A_1)$ is $1/4$-mixed at scale $\varepsilon$.
- *Parameter bounds:* If $n=8$, then $n\le 8$, $\log(1/h)=8\log 8\le 24$, and $M\le C_3 8^{80}$ is an absolute constant, so $M\le C_5\varepsilon^{-40}$ holds automatically. If $n\ge 12$, minimality gives $(n-4)\log(n-4) < 2L$. Since $n\ge 12$ implies $n-4\ge \frac23 n$ and $\log(n-4)\ge \frac{\log 8}{\log 12}\log n > \frac45\log n$, we obtain
  $$
  \log(1/h) = n\log n \le \frac{15}{8}(n-4)\log(n-4) < 4L \implies h^{-1} \le \varepsilon^{-4}.
  $$
  Moreover, since $x\mapsto x\log x$ is increasing on $[1,\infty)$ and for $L\ge 4$ we have $\frac{4L}{\log L} \ge \sqrt{L}$ (so $\log\frac{4L}{\log L} \ge \frac12\log L$), it follows that $n-4 < \frac{4L}{\log L}$, hence $n \le 4 + \frac{4L}{\log L} \le C_4 \frac{L}{\log L}$. Thus $M \le C_5 \varepsilon^{-K}$ with $K=40$ (or $M\le \varepsilon^{-44}$ for small $\varepsilon$).
- *Hölder + Jensen:* For $p=1+\theta$, at each fixed $t\in[0,1]$,
  $$
  \|D_x b(t,\cdot)\|_{L^p(\mathbb T^2)} \le \|D_x b(t,\cdot)\|_{L^1}^{1/p}\|D_x b(t,\cdot)\|_{L^\infty}^{1-1/p} \le M^{\theta/(1+\theta)}\|D_x b(t,\cdot)\|_{L^1}^{1/p}.
  $$
  Since $u\mapsto u^{1/p}$ is concave on $[0,\infty)$, Jensen's inequality in $t\in[0,1]$ yields
  $$
  \mathcal A_p(b) \le M^{\theta/(1+\theta)} \left(\int_0^1 \|D_x b(t,\cdot)\|_{L^1}\,dt\right)^{1/p} = M^{\theta/(1+\theta)} \mathcal A(b)^{1/p} \le M^\theta (1 + \mathcal A(b)).
  $$
  With $L=1/\theta$, $M^\theta \le C_5^\theta e^{K} = O(1)$, and therefore
  $$
  \frac{\mathcal A_p(b)}{L} \le C_6\left(\frac{1}{L} + \frac{1}{\log L}\right) = C_6\left(\theta + \frac{1}{\log(1/\theta)}\right) \le \frac{C}{\log(1/\theta)}.
  $$
  Since $c^*(1+\theta) \le \mathcal A_p(b)/L$, this proves Proposition 1.1. $\square$

*Remark [HEURISTIC, revised 2026-11-26 11:34 EST] (on sequential vs. parallel smooth moves for this realization).* Notice that $\mathcal A_p(b)$ is invariant under time reparametrization, so we can also evaluate $\mathcal A_p$ move-by-move without introducing the global $N$-factor from sequential time-slicing. If each of the $4/h$ shears $S_t$ is smoothed separately over a collar of width $\mu \le h/4$ (disjoint from the strips $R_I, P_I$ at the finest scale $h$), then each shear of jump $Bh/4$ has $\|D_x S_t\|_{L^p} \gtrsim (h/4)^{1/p} B$, so summing over all $4/h$ shears gives $\gtrsim B h^{-(p-1)/p} = B e^{\frac{\theta}{1+\theta}\log(1/h)}$. (Merging adjacent shears that have no intervening map only changes this by a bounded factor, since at most $O(1)$ shears lie between consecutive finest-scale labels; note however that this remark applies to the stated smooth realization of $W$ and is not by itself a lower bound over all smooth approximations — for a rigorous lower bound within the discrete model see Theorem 5.1 below.)

---

### 1.3 Verification of Item 3: Exact $p$-dependence in Crippa–De Lellis and Scale-Restricted Bound [PROVED]

**Observation on Crippa–De Lellis (2008, Theorem 6.2).**
In `refs/crippa-de-lellis.pdf`, Theorem 6.2 invokes Proposition 3.4 / Theorem 2.1, which controls the $L^p$ norm of $\sup_{0<r<2R} Q(t,x,r)$. In equation (14) (Section 2.1, p. 6), the Hardy–Littlewood maximal operator $M$ is applied *twice* (first inside Lemma A.3 to $Db$, then to $\sup_{0<r<2R}\fint_{B_r(x)} (M_{\tilde R}Db)\circ X_t$). Since $\|M\|_{L^p\to L^p} \asymp \frac{1}{p-1}$ as $p\downarrow 1$, a literal reading of Theorem 2.1 + Proposition 2.3 + Theorem 6.2 gives $\beta \asymp (p-1)^{-2}$, i.e., $c(p) \gtrsim (p-1)^2$.

Dropping $\sup_{0<r<2R}$ and working at the single scale $r=\varepsilon$ (analogous to Section 4 / Theorem 4.1 of Crippa–De Lellis and De Lellis's simplified mixing proof) eliminates the second maximal operator and improves the bound to $c^*(p) \gtrsim p-1$, and restricting the maximal function to scales $[\varepsilon,2]$ via mollification yields $\max((p-1)L, 1)$ directly without compactness.

**Proposition 1.2 (Scale-restricted Crippa–De Lellis estimate).** *Let $\kappa\in(0,1/2)$, $\kappa'\in(0,1]$, $\varepsilon\in(0,1/4)$, and $p > 1$. Let $b$ be a smooth velocity field on $[0,1]\times\mathbb T^2$ with flow $X_t$ of compression constant $\kappa'$ such that $X_1(A_1)$ is $\kappa$-mixed at scale $\varepsilon$. Then*
$$
\mathcal A_p(b) \ge c(\kappa,\kappa') \max\Big( \min(p-1, 1)\, L, \ 1 \Big),
$$
*where $c(\kappa,\kappa')>0$ depends only on $\kappa$ and $\kappa'$. In particular, $c^*(\kappa,\kappa',p) \ge c_1(\kappa,\kappa')\min(p-1,1)$ for all $p>1$.*

*Proof.*
**Step 1 (Uniform lower bound $\mathcal A_1(b) \ge c_0(\kappa,\kappa')$ for all $\varepsilon\in(0,1/4)$).**
Subtract the spatial average $\bar v(t)=\int_{\mathbb T^2} b(t,z)\,dz$: set $c(t) := \int_0^t \bar v(s)\,ds$, $\tilde X_t(x) := X_t(x) - c(t)$, and $\hat b(t,z) := b(t, z + c(t)) - \bar v(t)$ (corrected 2026-11-26 11:34 EST per `referee.md` #5: $\tilde X_t$ is the flow of the translated zero-mean field $\hat b$, since $\partial_t \tilde X_t(x) = b(t, X_t(x)) - \bar v(t) = \hat b(t, \tilde X_t(x))$). By translation invariance of Lebesgue measure, $\|\hat b(t,\cdot)\|_{L^1} = \|b(t,\cdot)-\bar v(t)\|_{L^1}$ and $D_x \hat b(t,z) = D_x b(t, z+c(t))$; moreover $\tilde X_1(A_1)$ is a rigid translate of $X_1(A_1)$ and hence still $\kappa$-mixed at scale $\varepsilon$, and $\tilde X_t$ has compression constant $\kappa'$. By the Poincaré–Wirtinger inequality on $\mathbb T^2$,
$$
\int_{\mathbb T^2} d(\tilde X_1(x), x)\,dx \le \int_0^1 \int_{\mathbb T^2} |\hat b(t, \tilde X_t(x))|\,dx\,dt \le \frac{1}{\kappa'} \int_0^1 \|\hat b(t,\cdot)\|_{L^1}\,dt \le \frac{C_{\mathrm{PW}}}{\kappa'} \mathcal A_1(b).
$$
On the other hand, consider the disk $K = B_{\varepsilon}(0, 1/4) \subset A_1$. By $\kappa$-mixing, $|K \cap \tilde X_1(A_1^c)| \ge \kappa \pi \varepsilon^2$. Every point $z\in K\cap \tilde X_1(A_1^c)$ has $\tilde X_1^{-1}(z) \in A_1^c$, so $d(z, \tilde X_1^{-1}(z)) \ge \operatorname{dist}(z, A_1^c)$.
- If $\varepsilon \in [1/16, 1/4)$, the subset of $K$ within distance $r$ of $\partial A_1 = \{y=0\}\cup\{y=1/2\}$ has area at most $2\cdot(2\varepsilon)\cdot r = 4\varepsilon r$. Choosing $r = \frac{\kappa\pi\varepsilon}{8}$ gives a subset of $K\cap\tilde X_1(A_1^c)$ of area $\ge \frac12\kappa\pi\varepsilon^2$ on which $d(z, \tilde X_1^{-1}(z))\ge r$. Hence
  $$
  \int_{\mathbb T^2} d(\tilde X_1(x),x)\,dx \ge \kappa'\int_{\mathbb T^2} d(z,\tilde X_1^{-1}(z))\,dz \ge \kappa'\cdot \frac{\kappa\pi\varepsilon^2}{2}\cdot \frac{\kappa\pi\varepsilon}{8} \ge \frac{\kappa'\kappa^2\pi^2}{16\cdot 16^3}.
  $$
- If $\varepsilon\in(0,1/16)$, let $S=[0,1)\times[1/8,3/8]\subset A_1$ (at distance $\ge 1/8$ from $A_1^c$). Averaging $|B_\varepsilon(z)\cap \tilde X_1(A_1^c)|\ge \kappa |B_\varepsilon|$ over $z\in [0,1)\times[3/16,5/16]$ (so $B_\varepsilon(z)\subset S$) gives $|S\cap \tilde X_1(A_1^c)| \ge \frac{\kappa}{8}$, whence $\int_{\mathbb T^2} d(\tilde X_1(x),x)\,dx \ge \kappa' \cdot \frac{\kappa}{8}\cdot\frac{1}{8} = \frac{\kappa\kappa'}{64}$.

Since $\mathcal A_p(b)\ge \mathcal A_1(b)$, this proves $\mathcal A_p(b) \ge c_0(\kappa,\kappa')$ for all $\varepsilon\in(0,1/4)$ and $p\ge 1$.

**Step 2 (Single-scale logarithmic functional for $\varepsilon < 1/16$).**
Assume $\varepsilon\in(0,1/16)$ (for $\varepsilon\in[1/16,1/4)$, $L\le \log 16$ so Step 1 already yields the desired bound). Define the symmetric measure $\mu$ on $\mathbb T^2\times\mathbb T^2$ by
$$
d\mu(x,y) := \frac{\mathbf 1_{\{d(X_1(x), X_1(y)) < \varepsilon\}}}{|B_\varepsilon|}\,dx\,dy.
$$
By the compression bound, both marginals of $\mu$ are bounded above by $\frac{1}{\kappa'}\,dx$: for every $x\in\mathbb T^2$,
$$
\int_{\mathbb T^2} \frac{\mathbf 1_{\{d(X_1(x), X_1(y))<\varepsilon\}}}{|B_\varepsilon|}\,dy = \frac{|X_1^{-1}(B_\varepsilon(X_1(x)))|}{|B_\varepsilon|} \le \frac{1}{\kappa'}.
$$
Let $\phi_\varepsilon(r) := \log^+ (r/\varepsilon) = \log(\max(r,\varepsilon)/\varepsilon)$ and set
$$
J(t) := \int_{\mathbb T^2\times\mathbb T^2} \phi_\varepsilon\big(d(X_t(x), X_t(y))\big)\,d\mu(x,y).
$$
- At $t=1$: $d(X_1(x), X_1(y))<\varepsilon$ on $\operatorname{supp}(\mu)$, so $J(1)=0$.
- At $t=0$: for every $x\in S=[0,1)\times[1/8,3/8]$ (area $1/4$), $\kappa$-mixing gives $|B_\varepsilon(X_1(x))\cap X_1(A_1^c)|\ge \kappa|B_\varepsilon|$, so $|X_1^{-1}(B_\varepsilon(X_1(x))\cap X_1(A_1^c))| \ge \kappa'\kappa|B_\varepsilon|$. Every $y$ in this set belongs to $A_1^c$, so $d(x,y)\ge 1/8$. Hence
  $$
  J(0) \ge \frac{\kappa\kappa'}{4} \log\frac{1}{8\varepsilon} \ge \frac{\kappa\kappa'}{16} L \qquad (\text{since } \varepsilon < 1/16 \implies 8\varepsilon < \varepsilon^{1/4}).
  $$

**Step 3 (Mollification and scale-restricted maximal function bound).**
For $r>0$ a.e., $0 \le \phi'_\varepsilon(r) = r^{-1}\mathbf 1_{r>\varepsilon} \le \frac{2}{r+\varepsilon}$, and $\phi_\varepsilon$ is $\varepsilon^{-1}$-Lipschitz. Thus for a.e. $t\in[0,1]$,
$$
-\frac{d}{dt} J(t) \le \int_{\mathbb T^2\times\mathbb T^2} \frac{2|b(t, X_t(x)) - b(t, X_t(y))|}{d(X_t(x), X_t(y)) + \varepsilon}\,d\mu(x,y).
$$
Fix $t$ and write $v(\cdot)=b(t,\cdot)$ (lifted to a $\mathbb Z^2$-periodic smooth field on $\mathbb R^2$). Let $\rho_\varepsilon(y) = \varepsilon^{-2}\rho(y/\varepsilon)$ be a smooth radial probability kernel supported in $B_\varepsilon(0)$ with $\|\rho\|_\infty \le 2$, and set $\tilde v = v*\rho_\varepsilon$. Define the scale-restricted maximal function on $\mathbb T^2$ using Euclidean balls $B_s(x)\subset\mathbb R^2$ applied to the $\mathbb Z^2$-periodic lift of $g$:
$$
M_{\varepsilon,2} g(x) := \sup_{\varepsilon \le s \le 2} \fint_{B_s(x)} |g(w)|\,dw.
$$
We claim that for all $u,u'\in\mathbb T^2$,
$$
\frac{|v(u)-v(u')|}{d(u,u')+\varepsilon} \le C\big(M_{\varepsilon,2} Dv(u) + M_{\varepsilon,2} Dv(u')\big) + \frac{|v(u)-\tilde v(u)|}{\varepsilon} + \frac{|v(u')-\tilde v(u')|}{\varepsilon},
$$
for an absolute constant $C$. Indeed, by the triangle inequality it suffices to bound $\frac{|\tilde v(u)-\tilde v(u')|}{d(u,u')+\varepsilon}$ by $C(M_{\varepsilon,2}Dv(u) + M_{\varepsilon,2}Dv(u'))$. Choose lifts $\hat u,\hat u'\in\mathbb R^2$ with $r=|\hat u-\hat u'|=d(u,u')\le 1/\sqrt{2}$.
- If $r\le \varepsilon$, the fundamental theorem of calculus along $[\hat u,\hat u']$ gives $|\tilde v(\hat u)-\tilde v(\hat u')| \le r\sup_{w\in B_\varepsilon(\hat u)}|D\tilde v(w)|$. For $w\in B_\varepsilon(\hat u)$,
  $$
  |D\tilde v(w)| \le \int_{B_\varepsilon(0)}\rho_\varepsilon(y)|Dv(w-y)|\,dy \le 2\varepsilon^{-2}\int_{B_{2\varepsilon}(\hat u)}|Dv| = 8\pi\fint_{B_{2\varepsilon}(\hat u)}|Dv| \le 8\pi M_{\varepsilon,2}Dv(u).
  $$
- If $\varepsilon < r \le 1/\sqrt{2}$, let $B = B_{r/2}((\hat u+\hat u')/2)\subset B_r(\hat u)\cap B_r(\hat u')$. Integrating along rays from $\hat u$ to $w\in B$ and changing variables $z=\hat u + s(w-\hat u)$ ($dw = s^{-2}dz$, $s\in[|z-\hat u|/r, 1]$) yields
  $$
  \left|\tilde v(\hat u) - \fint_B \tilde v\right| \le \frac{2}{\pi}\int_{B_r(\hat u)} \frac{|D\tilde v(z)|}{|z-\hat u|}\,dz.
  $$
  Decomposing $B_r(\hat u)$ into dyadic annuli $2^{-k-1}r < |z-\hat u| \le 2^{-k}r$ ($k\ge 0$) gives
  $$
  \frac{2}{\pi}\int_{B_r(\hat u)} \frac{|D\tilde v(z)|}{|z-\hat u|}\,dz \le 4r\sum_{k=0}^\infty 2^{-k}\fint_{B_{2^{-k}r}(\hat u)} |D\tilde v| \le 8r \sup_{0<s\le r}\fint_{B_s(\hat u)}|D\tilde v|.
  $$
  For $0<s\le\varepsilon$, $\fint_{B_s(\hat u)}|D\tilde v| \le \sup_{B_\varepsilon(\hat u)}|D\tilde v| \le 8\pi M_{\varepsilon,2}Dv(u)$. For $\varepsilon<s\le r\le 1/\sqrt{2}$, Fubini gives $\fint_{B_s(\hat u)}|D\tilde v| \le \frac{1}{|B_s|}\int_{B_{s+\varepsilon}(\hat u)}|Dv| \le 4\fint_{B_{2s}(\hat u)}|Dv| \le 4 M_{\varepsilon,2}Dv(u)$ since $2s\le\sqrt{2}<2$. Adding the symmetric bound for $\hat u'$ and dividing by $r+\varepsilon > r$ proves the claim.

Substituting into $-\frac{d}{dt}J(t)$, using that both marginals of $\mu$ are $\le \frac{1}{\kappa'}dx$ and that $|X_t(\Omega)|\ge\kappa'|\Omega|$ (so $\int_{\mathbb T^2} g(X_t(x))\,dx \le \frac{1}{\kappa'}\int_{\mathbb T^2} g$), and noting $\int_{\mathbb T^2}|v-\tilde v|\,dx \le \varepsilon\|Dv\|_{L^1(\mathbb T^2)}$, we obtain
$$
-\frac{d}{dt}J(t) \le \frac{C}{(\kappa')^2}\Big(\|M_{\varepsilon,2} D_x b(t)\|_{L^1(\mathbb T^2)} + \|D_x b(t)\|_{L^1(\mathbb T^2)}\Big).
$$

**Step 4 (Exact $L^p\to L^1$ and truncated-scale $L^1\to L^1$ bounds for $M_{\varepsilon,2}$).**
For any $g\in L^p(\mathbb T^2)$ ($1<p\le 2$), let $\tilde g = g\cdot \mathbf 1_{[-2,3]^2}$ on $\mathbb R^2$. For every $x\in[0,1)^2$ and $s\in[\varepsilon,2]$, $B_s(x)\subset[-2,3]^2$, so $M_{\varepsilon,2}g(x)\le M\tilde g(x)$. Splitting $\tilde g$ at $\lambda/2$ and applying the Vitali weak-$(1,1)$ inequality on $\mathbb R^2$ (constant $9$) gives, for every $\lambda>0$,
$$
|\{x\in\mathbb T^2 : M_{\varepsilon,2}g(x) > \lambda\}| \le \frac{18}{\lambda}\int_{[-2,3]^2} |g|\mathbf 1_{\{|g|>\lambda/2\}} = \frac{450}{\lambda}\int_{\mathbb T^2}|g|\mathbf 1_{\{|g|>\lambda/2\}} \le \frac{450\cdot 2^{p-1}}{\lambda^p}\|g\|_{L^p(\mathbb T^2)}^p.
$$
Integrating $\lambda$ over $[0,\infty)$, using the trivial bound $1$ on $[0,\lambda_0]$ and the tail bound on $[\lambda_0,\infty)$ with $\lambda_0=\|g\|_{L^p(\mathbb T^2)}$, yields
$$
\|M_{\varepsilon,2} g\|_{L^1(\mathbb T^2)} \le \|g\|_{L^p} + \int_{\|g\|_{L^p}}^\infty \frac{450\cdot 2^{p-1}}{\lambda^p}\|g\|_{L^p}^p\,d\lambda = \left(1 + \frac{450\cdot 2^{p-1}}{p-1}\right)\|g\|_{L^p(\mathbb T^2)}.
$$
(For $p>2$, apply the $p=2$ bound and $\|g\|_{L^2}\le \|g\|_{L^p}$.)
Alternatively, for $p=1$ (any $\varepsilon<1/4$), note that $M_{\varepsilon,2}g(x) \le \Lambda := \frac{100}{\pi\varepsilon^2}\|g\|_{L^1}$ everywhere on $\mathbb T^2$. Using the weak-$(1,1)$ tail $\frac{450}{\lambda}\|g\|_{L^1}$ on $[\|g\|_{L^1}, \Lambda]$ yields
$$
\|M_{\varepsilon,2}g\|_{L^1(\mathbb T^2)} \le \|g\|_{L^1}\left(1 + 450\log\frac{100}{\pi\varepsilon^2}\right) \le C(1+L)\|g\|_{L^1(\mathbb T^2)}.
$$
Integrating $-\frac{d}{dt}J(t)$ over $t\in[0,1]$ and combining with $J(0)-J(1) \ge \frac{\kappa\kappa'}{16}L$ gives
$$
\frac{\kappa\kappa'}{16} L \le \frac{C'}{(\kappa')^2} \frac{1}{\min(p-1,1)} \mathcal A_p(b),
$$
and also (with the $L^1$ bound) $\mathcal A_1(b)\ge c'(\kappa,\kappa')$, which together with Step 1 proves Proposition 1.2. $\square$

*Remark (Entropic/Orlicz corollary — known, cf. Crippa–De Lellis Remark 2.4 / H. Koch; Luxemburg conversion completed 2026-11-26 11:34 EST).* The exact same weak-$(1,1)$ integration gives, with $A=\|g\|_{L^1}$,
$$
\|M_{\varepsilon,2} g\|_{L^1(\mathbb T^2)} \le A + 450\int_{\mathbb T^2}|g(x)|\log^+\min\!\left(\frac{2|g(x)|}{A},\frac{100}{\pi\varepsilon^2}\right)dx.
$$
To convert to the Luxemburg norm $\|g\|_{L^\Phi}$ for $\Phi(s) = s\log^+ s$ (or any Young function $\Phi(s)\ge s\log^+ s$), let $\lambda := \|g\|_{L^\Phi}$ (so $\int_{\mathbb T^2}\Phi(|g|/\lambda)\,dx \le 1$; trivial if $\lambda=0$). Since $s \le e + \Phi(s)$ for all $s\ge 0$, we have $A \le (1+e)\lambda$. Using $\log^+(ab)\le\log^+ a + \log^+ b$ and $t\log^+(1/t)\le 1/e$ for $t = A/(2\lambda)$,
$$
\int_{\mathbb T^2}|g|\log^+\frac{2|g|}{A}\,dx \le \lambda\int_{\mathbb T^2}\Phi\!\left(\frac{|g|}{\lambda}\right)dx + A\log^+\frac{2\lambda}{A} \le \lambda + \frac{2\lambda}{e},
$$
so $\|M_{\varepsilon,2}g\|_{L^1} \le \big(1+e + 450(1+2/e)\big)\lambda \le 785\,\|g\|_{L^\Phi}$. Substituting this and $\|D_x b\|_{L^1}\le (1+e)\|D_x b\|_{L^\Phi}$ into Step 3 yields $\int_0^1 \|D_x b(t)\|_{L^\Phi}\,dt \ge c(\kappa,\kappa') L$ for $\varepsilon<1/16$ (and Step 1 covers $[1/16,1/4)$). *(Heuristic analogy: note the informal parallel between the $L^p$ gap ($p-1$ vs. $1/\log\frac{1}{p-1}$) and the Orlicz gap ($s\log s$ vs. $s\log\log s$).) *

---

### 1.4 Diagnostic: Why the Single-Scale Maximal Inequality Loses $1/(p-1)$ [HEURISTIC / TEST EXAMPLES]

Testing the inequality in Step 3–4 on explicit flows reveals two very different mechanisms:
1. **Localized vortex ($b$ supported in $B_\varepsilon(0)$ with $\|Db\|_{L^1}=1$, $|Db|\sim \varepsilon^{-2}$ on $B_\varepsilon$).**
   - Here $\|Db\|_{L^p} \sim \varepsilon^{-2(1-1/p)}$, while $\|M_{\varepsilon,2}Db\|_{L^1} \sim L$, saturating $\|M_{\varepsilon,2}\|_{L^p\to L^1} \asymp \min(\frac{1}{p-1}, L)$ at $L\asymp \frac{1}{p-1}$.
   - *However*, the actual rate $-J'(t)$ is only $O(1)$ (not $O(L)$!), because $b(u)-b(u')=0$ whenever both $u,u'\notin B_\varepsilon(0)$, whereas $M_{\varepsilon,2}Db(u)$ decays like $|u|^{-2}$ outside $B_\varepsilon(0)$ and integrates to $L$.
2. **Sharp vertical shear ($S = T_U(s)$ translating a strip $U$ vertically by $s$, smoothed across collars of width $\mu\le\varepsilon$).**
   - Here $\|Db\|_{L^1}=2|s|$, $\|Db\|_{L^p} \sim |s|\mu^{-(1-1/p)}$, and $\|M_{\varepsilon,2}Db\|_{L^1} \sim |s|\log(1/\varepsilon) = |s|L$, again saturating $\|M_{\varepsilon,2}\|_{L^p\to L^1}$ at $\mu=\varepsilon$, $L\asymp\frac{1}{p-1}$.
   - **Crucially**, unlike the vortex, the *instantaneous* derivative $-J'(t)$ *can* be $\sim |s|L$ (e.g. if $\mu$ pairs $u=(x_1,x_2)$ with its reflection $(-x_1,x_2)$ across an edge of $U$), **AND** even the *integrated* finite-time change across a single discrete strip translation $S = T_U(s)$ can be $\sim |s|\log(1/|s|)$!
   - Specifically, for any bounded-marginal pairing $\pi$ on $\mathbb T^2\times\mathbb T^2$ and a vertical translation $S = T_U(s)$ of a strip of width $w \in (0,1/2]$ (following Step 3 of Theorem 2.1, since any crossing pair $(u,u')$ with $u\in U, u'\notin U$ has $d(u,u')\ge \ell_x(u)\in(0,w/2]$, corrected 2026-11-26 11:35 EST):
     $$
     \int \log^+\frac{d(Su,Su')}{d(u,u')}\,d\pi(u,u') \le 4\int_0^{w/2} \log\!\left(1+\frac{|s|}{x}\right)dx = 2w\log\!\left(1+\frac{2|s|}{w}\right) + 4|s|\log\!\left(1+\frac{w}{2|s|}\right).
     $$
   - In `refs/sweeping-parallel-bands.tex`, each of the $4/h$ shears $S_t$ has strip width $w=1-t\in(0,1)$ and shift $|s|=Bh/4$, giving $\Delta J \lesssim |s|\log(1/|s|) \sim \frac{Bh}{4}L$ per shear, hence $\sim B L$ summed over all $4/h$ shears — while their total $L^1$ cost is only $2B$!
   - Thus any proof that merely bounds the sum over moves of the worst-case single-move increment of $J$ (with an arbitrary pairing $\pi$) *cannot* beat cost $\ge c$ (constant $1$) for vertical translations + rectangle half-turns, because $1/\varepsilon$ tiny shears of shift $\varepsilon$ have total cost $2$ yet sum of worst-case $\Delta J$ equal to $O(L)$!

This immediately focuses Q1 and Q2: **to beat $(p-1)$ in Q2 or beat $O(1)$ in Q1, one must exploit the interaction/incompatibility between shears and rotations (or time-coherence of the geometry), rather than bounding each time slice independently against worst-case pairings.**

---

## 2. Q1: Sharp $L/\log L$ Lower Bound for the Discrete Model (2026-11-26 10:31 EST)

### 2.1 Model Specification
Consider finite compositions $F = f_N \circ \cdots \circ f_1$ of area-preserving maps on $\mathbb T^2 = (\mathbb R/\mathbb Z)^2$ of two types:
1. **Type R (rectangle turns, $i\in\mathcal R$):** Either a half-turn of an injectively embedded axis-parallel open rectangle $R_i = I_i \times J_i \subset \mathbb T^2$ (sides $w_i = |I_i|, h_i = |J_i| \in (0,1]$) about its center, or a $\pm 90^\circ$ quarter-turn of an axis-parallel open square $R_i$ about its center, fixing $\mathbb T^2 \setminus R_i$ pointwise. Its cost is $D(R_i)^2 := \max(w_i, h_i)^2$.
2. **Type S (vertical shears, $j\in\mathcal S$):** A vertical shear $(x,y) \mapsto (x, y + g_j(x) \bmod 1)$, where $g_j : \mathbb T \to \mathbb R$ has bounded variation, at cost $\operatorname{TV}(g_j) = |Dg_j|(\mathbb T)$. (In particular, a vertical translation $T_U(s)$ of a vertical strip $U$ by $s\in[-1/2,1/2]$ has cost $2|s|$.)

Write
$$
A_R := \sum_{i\in\mathcal R} D(R_i)^2, \qquad A_S := \sum_{j\in\mathcal S} \operatorname{TV}(g_j), \qquad A := A_R + A_S.
$$
Recall that `refs/sweeping-parallel-bands.tex` constructs such a composition (in fact, even using only half-turns and vertical strip translations, since turning a vertical half-square into a horizontal half-square takes $3$ half-turns of cost $\le 3\ell^2$) carrying $A_1$ to $A_h$ with $h=B^{-J}$ at cost $A_R \asymp J$, $A_S \asymp B$, hence $A = O(L/\log L)$ where $L = \log(1/\varepsilon)$.

---

### 2.2 Sharp Lower Bound $A \ge c_\kappa L/\log L$ [PROVED]

**Theorem 2.1 (Sharp lower bound for Q1).** *Let $\kappa\in(0,1/2)$, $0\le\delta\le\kappa/8$, and $0<\varepsilon<\kappa/16$. Suppose $F = f_N \circ \cdots \circ f_1$ is a finite composition of Type R and Type S moves such that $|F(A_1)\triangle E| \le \delta$ for a set $E\subset\mathbb T^2$ that is $\kappa$-mixed at scale $\varepsilon$. Setting $K_\varepsilon := \lceil\log_2(1/\varepsilon)\rceil$, we have*
$$
\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \ \le\ 10 A_R + 2(1 + A_R)\left(1 + \log\!\left(1 + \frac{4(2 + 4 K_\varepsilon) A_S}{1 + A_R}\right)\right).
$$
*In particular, for $\varepsilon < (\kappa/16)^2$ (with $L=\log(1/\varepsilon)$),*
$$
A_R + A_S \ \ge\ \frac{\kappa L}{16\big(12 + 2\log(1 + 32 L)\big)} - 1 \ =\ \Omega_\kappa\!\left(\frac{L}{\log L}\right).
$$
*When $F(A_1)$ is within area $\delta \le 1/32$ of the stripes $A_h$ ($h = 1/m < 1/128$), since $A_h$ is $1/4$-mixed at scale $\varepsilon = 2h < 1/64$, Theorem 2.1 applies directly (and for $h < 1/8192$ yields $A_R + A_S \ge c \frac{\log(1/h)}{\log\log(1/h)} - 1$).*

*Proof.*
Reverse the composition: put $\Psi := F^{-1} = \psi_N \circ \cdots \circ \psi_1$, where $\psi_k = f_{N+1-k}^{-1}$. The inverse of a Type R move is a Type R move on the same rectangle $R_i$ with the same cost $D(R_i)^2$, and the inverse of $(x,y)\mapsto(x, y+g_j(x))$ is $(x,y)\mapsto(x, y-g_j(x))$ with the same total variation $\operatorname{TV}(g_j)$. Keep the symbols $\mathcal R,\mathcal S \subset \{1,\dots,N\}$ for the reversed indices. For $u\in\mathbb T^2$, define the trajectory $u_0 := u$ and $u_k := \psi_k(u_{k-1})$ for $k=1,\dots,N$, so $u_N = F^{-1}(u)$.

**Step 1 (Null set and small-scale matching).**
Let $\mathcal N_0 \subset \mathbb T^2$ be the union of $\partial R_i$ over $i\in\mathcal R$ and of the vertical lines $\{x\}\times\mathbb T$ where $x$ is a discontinuity point of $g_j$ for some $j\in\mathcal S$ (at most countable, since each $g_j\in BV(\mathbb T)$). Then $|\mathcal N_0|=0$, so $\mathcal N := \bigcup_{k=0}^N (\psi_k\circ\cdots\circ\psi_1)^{-1}(\mathcal N_0)$ has measure $0$.

Set $F_1 := F(A_1)$ and define on $\mathbb T^2\times\mathbb T^2$:
$$
d\pi_0(u,v) := \frac{\mathbf 1_{\{u\in E,\, v\in E^c,\, d(u,v)<\varepsilon\}}}{|B_\varepsilon|}\,du\,dv.
$$
Both marginals of $\pi_0$ are bounded above by Lebesgue measure on $\mathbb T^2$. Since $|E|\ge |F_1|-\delta = \frac12-\delta$ and $|B_\varepsilon(u)\cap E^c|\ge\kappa|B_\varepsilon|$ for all $u\in E$, we have $\pi_0(\mathbb T^2\times\mathbb T^2) \ge \kappa(\frac12-\delta)$. Restrict $\pi_0$ to the set of pairs $(u,v)$ satisfying:
- $u\in F_1 \setminus \mathcal N$ and $v\in F_1^c \setminus \mathcal N$, and
- $u_N = F^{-1}(u) \in S := \{(x,y)\in A_1 : \operatorname{dist}((x,y), A_1^c) \ge r_0\}$, where $r_0 := \frac{\kappa}{16}$.

Call this restricted measure $\pi$. The discarded mass with $u\in E\setminus F_1$ or $v\in F_1\setminus E$ is at most $|E\setminus F_1| + |F_1\setminus E| = |E\triangle F_1| \le \delta$, and the discarded mass with $u_N \in A_1\setminus S$ is at most $|F(A_1\setminus S)| = |A_1\setminus S| = 2r_0 = \frac{\kappa}{8}$. Since $\delta \le \frac{\kappa}{8}$ and $\kappa < \frac12$,
$$
\pi(\mathbb T^2\times\mathbb T^2) \ge \kappa\left(\frac12 - \frac{\kappa}{8}\right) - \frac{\kappa}{8} - \frac{\kappa}{8} = \kappa\left(\frac14 - \frac{\kappa}{8}\right) > \frac{\kappa}{8}.
$$
Both marginals of $\pi$ remain bounded by Lebesgue measure, and every $(u,v)\in\operatorname{supp}(\pi)$ satisfies $u,v\notin\mathcal N$, $d(u_0,v_0) < \varepsilon$, and $d(u_N,v_N) \ge r_0 = \frac{\kappa}{16}$.

**Step 2 (Trajectory decomposition into pure-shear segments).**
For each $u\in\mathbb T^2\setminus\mathcal N$, let $0 < \tau_1(u) < \cdots < \tau_{m(u)}(u) \le N$ be the exact list of indices $i\in\mathcal R$ such that $u_{i-1}\in R_i$ (equivalently $u_i\in R_i$). Set $\tau_0(u) := 0$ and $\tau_{m(u)+1}(u) := N+1$. For each $r\in\{0,1,\dots,m(u)\}$, define the discrete time interval
$$
I_r(u) := \{\tau_r(u)+1, \dots, \tau_{r+1}(u)-1\} \subset \{1,\dots,N\}.
$$
During $I_r(u)$, $u$ enters no rectangle turn (so every $k\in I_r(u)\cap\mathcal R$ fixes $u_{k-1}$, and every $k\in I_r(u)\cap\mathcal S$ preserves the $x$-coordinate). Hence the $x$-coordinate of $u_k$ is constant for all $k\in \{\tau_r(u), \dots, \tau_{r+1}(u)-1\}$:
$$
x(u_k) = x(u_{\tau_r(u)}) =: x_r(u).
$$

For a pair $(u,v)\in\operatorname{supp}(\pi)$, let $0 = t_0 < t_1 < \cdots < t_M \le N$ be the sorted union $\{\tau_1(u),\dots,\tau_{m(u)}(u)\} \cup \{\tau_1(v),\dots,\tau_{m(v)}(v)\}$, and set $t_{M+1}:=N+1$. Define the truncated distance $d_\varepsilon(z,w) := \max(d(z,w),\varepsilon)$. Since $d_\varepsilon(u_0,v_0)=\varepsilon$ and $d_\varepsilon(u_N,v_N)\ge r_0$, telescoping gives
$$
\log\frac{r_0}{\varepsilon} \le \log\frac{d_\varepsilon(u_N,v_N)}{d_\varepsilon(u_0,v_0)}
= \sum_{a=1}^M \log\frac{d_\varepsilon(u_{t_a},v_{t_a})}{d_\varepsilon(u_{t_a-1},v_{t_a-1})}
+ \sum_{a=0}^M \log\frac{d_\varepsilon(u_{t_{a+1}-1},v_{t_{a+1}-1})}{d_\varepsilon(u_{t_a},v_{t_a})}.
\tag{2.1}
$$

**Step 3 (Bounding the Type R sum).**
For every $a,b>0$, $\log^+\frac{\max(b,\varepsilon)}{\max(a,\varepsilon)} \le \log^+\frac{b}{a}$. Hence the first sum in (2.1) is bounded by $\sum_{i\in\mathcal R}\log^+\frac{d(\psi_i u_{i-1},\psi_i v_{i-1})}{d(u_{i-1},v_{i-1})}$.
We recall the single-rectangle bound (cf. `refs/rectangle-rearrangements-and-mixing.tex`, eq. (2)): fix $i\in\mathcal R$ with rectangle $R_i$ of sides $s_1 \ge s_2$ ($D_i = s_1$). Since $\psi_i|_{R_i}$ (half-turn or quarter-turn) extends to a global isometry of $\mathbb T^2$, we have $d(\psi_i z, \psi_i w) = d(z,w)$ whenever both $z,w\in R_i$ or both $z,w\notin R_i$. If $z\in R_i$ and $w\notin R_i$, letting $\ell(z):=\operatorname{dist}(z,\partial R_i) \le s_2/2$, we have $d(z,w)\ge\ell(z)$ and $d(\psi_i z, z)\le\sqrt{2}D_i$, so $\log^+\frac{d(\psi_i z,w)}{d(z,w)} \le \log(1 + \frac{\sqrt{2}D_i}{\ell(z)})$. Since the pushed-forward measure $\pi_{i-1}$ still has both marginals $\le\mathrm{Leb}$ and $|\{z\in R_i : \ell(z) < t\}| \le 4 D_i t$ for $t\in(0,s_2/2]$,
$$
\int \log^+\frac{d(\psi_i z,\psi_i w)}{d(z,w)}\,d\pi_{i-1}(z,w)
\le 2\int_{R_i}\log\!\left(1+\frac{\sqrt{2}D_i}{\ell(z)}\right)dz
$$
$$
\le 2\int_0^{s_2/2}\frac{\sqrt{2}D_i}{t(t+\sqrt{2}D_i)}\cdot 4D_i t\,dt + 2D_i s_2\log\!\left(1+\frac{2\sqrt{2}D_i}{s_2}\right)
\le 4 D_i s_2 + 2 D_i^2 \cdot \frac{s_2}{D_i}\log\!\left(1+\frac{3 D_i}{s_2}\right) \le 10 D_i^2
$$
(using $v\log(1+3/v) \le 3$ for $v=s_2/D_i\in(0,1]$). Summing over $i\in\mathcal R$ yields
$$
\int \left(\sum_{a=1}^M \log\frac{d_\varepsilon(u_{t_a},v_{t_a})}{d_\varepsilon(u_{t_a-1},v_{t_a-1})}\right) d\pi(u,v) \le 10 A_R.
\tag{2.2}
$$

**Step 4 (Dyadic maximal bound and charging for the Type S sum).**
For $k=0$, set $\mathcal D_0 := \{\mathbb T\}$ and $\mathcal D'_0 := \emptyset$. For $1\le k \le K_\varepsilon$, define two partitions of $\mathbb T$ into intervals of length $2^{-k}$:
$$
\mathcal D_k := \big\{[m 2^{-k}, (m+1)2^{-k}) : 0\le m < 2^k\big\}, \qquad
\mathcal D'_k := \big\{[(m+\tfrac12)2^{-k}, (m+\tfrac32)2^{-k}) : 0\le m < 2^k\big\}.
$$
For any discrete time interval $I \subset \{1,\dots,N\}$ and Borel $J\subset\mathbb T$, write $\mu_I(J) := \sum_{j\in I\cap\mathcal S} |Dg_j|(J)$, and for $(u,r)$ with $0\le r\le m(u)$, define
$$
Y_\varepsilon(u,r) := \max_{0\le k\le K_\varepsilon}\ \max_{\substack{J\in\mathcal D_k\cup\mathcal D'_k \\ x_r(u)\in J}} \frac{\mu_{I_r(u)}(J)}{|J|}.
$$

Now examine the $a$-th pure-shear interval $T_a := \{t_a+1,\dots,t_{a+1}-1\}$ in (2.1). Throughout $T_a$, $x(u_k)\equiv x_a$ and $x(v_k)\equiv x'_a$ are constant, and neither $x_a$ nor $x'_a$ is a discontinuity point of any $g_j$ (since $u,v\notin\mathcal N$). Let $\delta_a := d_{\mathbb T}(x_a,x'_a)\in[0,1/2]$ and $r_a := \max(\delta_a,\varepsilon)\in[\varepsilon,1/2]$.
- If $\delta_a = 0$, the vertical shifts on $u$ and $v$ are identical, so $d_\varepsilon(u_{t_{a+1}-1},v_{t_{a+1}-1}) = d_\varepsilon(u_{t_a},v_{t_a})$.
- If $\delta_a > 0$, let $\gamma_a\subset\mathbb T$ be a shortest open arc between $x_a$ and $x'_a$ (of length $\delta_a$). Then the net relative vertical displacement satisfies
  $$
  \Delta y_a = \left|\sum_{j\in T_a\cap\mathcal S}\big(g_j(x_a)-g_j(x'_a)\big)\right| \le \sum_{j\in T_a\cap\mathcal S}|Dg_j|(\gamma_a) = \mu_{T_a}(\gamma_a).
  $$
  We claim there exists $k\in\{0,\dots,K_\varepsilon\}$ and $J\in\mathcal D_k\cup\mathcal D'_k$ with $|J|\le 4 r_a$ such that $\{x_a,x'_a\}\cup\gamma_a \subset J$. Indeed, if $r_a\ge 1/4$, take $k=0$ and $J=\mathbb T$ ($|J|=1\le 4r_a$). If $r_a<1/4$, pick $k\ge 1$ with $2^{-(k+2)}\le r_a < 2^{-(k+1)}$; since $r_a\ge\varepsilon\ge 2^{-K_\varepsilon}$, we have $k < K_\varepsilon$. Since $\delta_a\le r_a < 2^{-(k+1)}$, writing $\gamma_a = (a_0, a_0+\delta_a)\bmod 1$, either $a_0\bmod 2^{-k} \in [0,2^{-(k+1)})$ (in which case $\{a_0,a_0+\delta_a\}\cup\gamma_a\subset J\in\mathcal D_k$) or $a_0\bmod 2^{-k} \in [2^{-(k+1)},2^{-k})$ (in which case $\{a_0,a_0+\delta_a\}\cup\gamma_a\subset J\in\mathcal D'_k$), with $|J|=2^{-k}\le 4r_a$.

Since $d_\varepsilon(u_{t_a},v_{t_a}) \ge \max(d_{\mathbb T}(x_a,x'_a),\varepsilon) = r_a$ and $d_\varepsilon(u_{t_{a+1}-1},v_{t_{a+1}-1}) \le d_\varepsilon(u_{t_a},v_{t_a}) + \Delta y_a$,
$$
\log\frac{d_\varepsilon(u_{t_{a+1}-1},v_{t_{a+1}-1})}{d_\varepsilon(u_{t_a},v_{t_a})}
\le \log\!\left(1 + \frac{\mu_{T_a}(J)}{r_a}\right)
\le \log\!\left(1 + 4\frac{\mu_{T_a}(J)}{|J|}\right).
$$
Now charge each $a\in\{0,\dots,M\}$ to a segment of $u$ or $v$:
- If $a=0$, then $T_0 \subset I_0(u)$ and $x_0 = x_0(u)\in J$; charge $a$ to $(u,0)$.
- If $a\ge 1$ and $t_a = \tau_r(u)$ for (a unique) $r\in\{1,\dots,m(u)\}$, then $T_a \subset I_r(u)$ and $x_a = x_r(u)\in J$; charge $a$ to $(u,r)$.
- Otherwise $a\ge 1$ and $t_a = \tau_{r'}(v)$ for a unique $r'\in\{1,\dots,m(v)\}$, so $T_a\subset I_{r'}(v)$ and $x'_a = x_{r'}(v)\in J$; charge $a$ to $(v,r')$.

Because $t_0 < t_1 < \cdots < t_M$ are strictly increasing, each $(u,r)$ is charged at most once and each $(v,r')$ is charged at most once. By monotonicity $\mu_{T_a}(J) \le \mu_{I_r(u)}(J)$ (resp. $\mu_{I_{r'}(v)}(J)$), setting
$$
\widetilde F_S(u) := \sum_{r=0}^{m(u)} \log\big(1 + 4 Y_\varepsilon(u,r)\big),
$$
we obtain for every $(u,v)\in\operatorname{supp}(\pi)$:
$$
\sum_{a=0}^M \log\frac{d_\varepsilon(u_{t_{a+1}-1},v_{t_{a+1}-1})}{d_\varepsilon(u_{t_a},v_{t_a})} \le \widetilde F_S(u) + \widetilde F_S(v).
\tag{2.3}
$$

**Step 5 (Checkpoint weak-$(1,1)$ estimate on the space of segments).**
Let $\mathcal P := \{(u,r) : u\in\mathbb T^2\setminus\mathcal N,\ 0\le r\le m(u)\}$ with measure $d\nu(u,r) = du \otimes d(\text{counting})$. By Tonelli's theorem and area preservation of $\psi_k$,
$$
M_R := \nu(\mathcal P) = \int_{\mathbb T^2} (1 + m(u))\,du = 1 + \sum_{i\in\mathcal R}|R_i| \le 1 + A_R.
$$
Fix $k\in\{0,\dots,K_\varepsilon\}$, $J\in\mathcal D_k\cup\mathcal D'_k$, and $\lambda>0$, and let
$$
\mathcal C(J,\lambda) := \big\{(u,r)\in\mathcal P : x_r(u)\in J\ \text{and}\ \mu_{I_r(u)}(J) > \lambda|J|\big\}.
$$
Define the cumulative mass $W_J(t) := \sum_{j\in\mathcal S,\, 1\le j\le t} |Dg_j|(J)$ for $t=0,1,\dots,N$ ($W_J(0)=0$, $W_J(N)=\mu_{\mathrm{all}}(J)$). Construct greedy checkpoint times $0 = s_0 < s_1 < \cdots < s_p \le N$ inductively by
$$
s_m := \min\left\{t\in\{s_{m-1}+1,\dots,N\} : W_J(t) - W_J(s_{m-1}) > \frac{\lambda|J|}{2}\right\},
$$
stopping at $p\ge 0$ when $W_J(N)-W_J(s_p) \le \frac{\lambda|J|}{2}$.
1. *Count of checkpoints:* Summing $W_J(s_m)-W_J(s_{m-1}) > \frac{\lambda|J|}{2}$ over $m=1,\dots,p$ gives $p\frac{\lambda|J|}{2} \le W_J(s_p) \le \mu_{\mathrm{all}}(J)$, so $p \le \frac{2\mu_{\mathrm{all}}(J)}{\lambda|J|}$.
2. *Every segment in $\mathcal C(J,\lambda)$ hits a checkpoint:* Take $(u,r)\in\mathcal C(J,\lambda)$ with $I_r(u) = \{a+1,\dots,b-1\}$ ($0\le a < b\le N+1$), so $W_J(b-1)-W_J(a) = \mu_{I_r(u)}(J) > \lambda|J|$. Let $m\in\{0,\dots,p\}$ be the largest index with $s_m \le a$. If $I_r(u)$ contained no checkpoint, then either $m=p$ (so $W_J(b-1)-W_J(s_p) \le W_J(N)-W_J(s_p) \le \frac{\lambda|J|}{2}$) or $m<p$ and $s_{m+1}\ge b$ (so $b-1 < s_{m+1}$, whence by minimality of $s_{m+1}$, $W_J(b-1)-W_J(s_m) \le \frac{\lambda|J|}{2}$). In both cases, since $W_J(a)\ge W_J(s_m)$, we get $W_J(b-1)-W_J(a)\le \frac{\lambda|J|}{2} < \lambda|J|$, a contradiction. Hence $s_m\in I_r(u)$ for some $m\in\{1,\dots,p\}$.

For each fixed checkpoint $s_m\in\{1,\dots,N\}$, the intervals $I_0(u),\dots,I_{m(u)}(u)$ are disjoint for each $u$, so each $u\in\mathbb T^2$ has at most one $r$ with $s_m\in I_r(u)$; for that $r$, $x(u_{s_m})=x_r(u)\in J$, i.e., $u_{s_m}\in J\times\mathbb T$. By area preservation of $u\mapsto u_{s_m}$,
$$
\nu\big(\{(u,r)\in\mathcal P : s_m\in I_r(u)\ \text{and}\ x_r(u)\in J\}\big) \le |J\times\mathbb T| = |J|.
$$
Summing over $m=1,\dots,p$ gives
$$
\nu\big(\mathcal C(J,\lambda)\big) \le p\,|J| \le \frac{2\mu_{\mathrm{all}}(J)}{\lambda}.
$$
Summing over all $J\in\mathcal D_k\cup\mathcal D'_k$ and all $k=0,\dots,K_\varepsilon$, since $\mathcal D_0$ covers $\mathbb T$ once and each $\mathcal D_k\cup\mathcal D'_k$ ($k\ge 1$) covers $\mathbb T$ twice,
$$
\nu\big(\{(u,r)\in\mathcal P : Y_\varepsilon(u,r) > \lambda\}\big) \le \frac{(2 + 4K_\varepsilon)\mu_{\mathrm{all}}(\mathbb T)}{\lambda} = \frac{B_S}{\lambda},
$$
where $B_S := (2 + 4K_\varepsilon)A_S$.

**Step 6 (Integration and conclusion).**
Since $\nu(\{Y_\varepsilon > \lambda\}) \le \min(M_R, B_S/\lambda)$, setting $\lambda_0 := B_S/M_R$ (when $B_S>0$; the integral is $0$ when $B_S=0$) gives
$$
\int_{\mathbb T^2}\widetilde F_S(u)\,du = \int_0^\infty \frac{4}{1+4\lambda}\nu(\{Y_\varepsilon > \lambda\})\,d\lambda
\le \int_0^{\lambda_0}\frac{4M_R}{1+4\lambda}\,d\lambda + \int_{\lambda_0}^\infty \frac{4B_S}{\lambda(1+4\lambda)}\,d\lambda
$$
$$
= M_R\log(1+4\lambda_0) + 4B_S\log\!\left(1+\frac{1}{4\lambda_0}\right) \le M_R\left(1 + \log\!\left(1 + \frac{4B_S}{M_R}\right)\right).
$$
Since $x\mapsto x(1+\log(1+c/x))$ is increasing on $(0,\infty)$ and $M_R \le 1+A_R$, we may replace $M_R$ by $1+A_R$. Finally, integrating (2.1) against $\pi$, using (2.2), (2.3), and the fact that both marginals of $\pi$ are $\le\mathrm{Leb}$,
$$
\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \le 10 A_R + 2(1+A_R)\left(1 + \log\!\left(1 + \frac{4(2+4K_\varepsilon)A_S}{1+A_R}\right)\right).
$$
Since $A = A_R+A_S$ satisfies $1+A_R \le 1+A$ and $\frac{A_S}{1+A} \le 1$, monotonicity in $x=1+A_R$ gives
$$
\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \le (1+A)\Big(12 + 2\log\big(1 + 4(2+4K_\varepsilon)\big)\Big).
$$
For $\varepsilon < (\kappa/16)^2$, we have $\log\frac{\kappa}{16\varepsilon} > \frac12 L$ and $4(2+4K_\varepsilon) \le 32 L$, yielding $A \ge \frac{\kappa L}{16(12 + 2\log(1+32L))} - 1$. $\square$

*Remark (reusable mixing-free inequality, added 2026-11-26 11:35 EST).* Steps 2–6 never use mixing: for any composition $\Psi=\psi_N\circ\cdots\circ\psi_1$ of Type R and Type S moves, any $\varepsilon\in(0,1/4)$, and any positive measure $\pi$ supported off $\mathcal N$ with both marginals $\le\mathrm{Leb}$,
$$
\iint \log\frac{d_\varepsilon(\Psi(u),\Psi(v))}{d_\varepsilon(u,v)}\,d\pi(u,v) \ \le\ 10 A_R + 2 M_R\left(1 + \log\!\left(1 + \frac{4(2+4K_\varepsilon)A_S}{M_R}\right)\right), \qquad M_R = 1 + \sum_{i\in\mathcal R}|R_i|.
$$

---

### 2.3 Companion Structural Result: Visit-Area / BMO Congestion Lemma [PROVED]

Before discovering the time-checkpoint argument of Step 5, we proved an independent geometric congestion theorem (which heuristically motivates a $\sqrt{L}$-type bound when combined with the static measure $\mu_{\mathrm{all}}$) that may be useful for Q2.

**Lemma 2.2 (1D BMO bound for $\log(1/m_B)$; special case of Coifman–Rochberg 1980).** *For any measurable $B\subset\mathbb T$ with $|B|=w\in(0,1)$, define $m_B(x) := \sup_{0<r\le 1/2} \frac{|B\cap(x-r,x+r)|}{2r}$ and $\phi(x):=\log\frac{1}{m_B(x)}$. Then $\phi$ is finite everywhere (since $m_B\ge |B|>0$ via $r=1/2$), $\phi\ge 0$, $\phi=0$ a.e. on $B$, and $\|\phi\|_{\mathrm{BMO}(\mathbb T)} := \sup_{I\subset\mathbb T}\fint_I|\phi-\bar\phi_I|\,dx < 10$.*

*Proof.* By Lebesgue differentiation, $m_B=1$ a.e. on $B$. Fix any interval $I\subset\mathbb T$ and let $3I$ be the concentric interval of length $\min(3|I|,1)$. Write $B_1 = B\cap 3I$, $B_2 = B\setminus 3I$, and $c_I := \inf_{y\in I} m_{B_2}(y)$. For any $x\in I$ and $r\in(0,1/2]$ with $(x-r,x+r)\cap B_2\ne\emptyset$, we have $r\ge |I|$, so for every $y\in I$, either $2r\le 1/2$ (giving $(x-r,x+r)\subset(y-2r,y+2r)$, hence $\frac{|B_2\cap(x-r,x+r)|}{2r}\le 2m_{B_2}(y)$) or $r>1/4$ (giving $\frac{|B_2\cap(x-r,x+r)|}{2r}\le 2|B_2|\le 2m_{B_2}(y)$). Thus $c_I \le m_{B_2}(x) \le 2c_I$ on $I$. Set $\lambda_I := \max(c_I, |B_1|/|I|) > 0$.
- *Lower bound:* Taking $r=\min(2|I|,1/2)$ gives $(x-r,x+r)\supset 3I\supset B_1$ (if $2|I|\le 1/2$) or $\mathbb T\supset B_1$ (if $|I|>1/4$), so $m_B(x) \ge \frac{|B_1|}{4|I|}$ and $m_B(x)\ge m_{B_2}(x)\ge c_I$, hence $m_B(x)\ge \frac14\lambda_I$ everywhere on $I$.
- *Upper tail:* Since $m_B(x)\le m_{B_1}(x)+2\lambda_I$, whenever $m_B(x)>t\lambda_I$ ($t\ge 4$) we have $m_{B_1}(x) > \frac{t}{2}\lambda_I \ge \frac{t}{2}\frac{|B_1|}{|I|}$. Lifting $B_1$ to $[-1,2]$ and applying the 1D Besicovitch weak-$(1,1)$ inequality (constant $2$, multiplicity $3$ from $[-1,2]$) gives $|\{x\in I : m_B(x)>t\lambda_I\}| \le \frac{12|I|}{t}$. Integrating $\frac{1}{t}$ from $1$ to $\infty$ yields $\fint_I\log^+(m_B/\lambda_I)\,dx \le \log 12 + 1$.

Combining both bounds gives $\fint_I|\phi-\bar\phi_I|\,dx \le 2\fint_I|\phi-\log(1/\lambda_I)|\,dx \le 2(\log 4 + \log 12 + 1) < 10$. $\square$

**Theorem 2.3 (Visit-Area Lemma).** *Let $B\subset\mathbb T$ be measurable with $|B|=w\in(0,1)$, and let $f_1,\dots,f_N$ be area-preserving maps on $\mathbb T^2$, each either a vertical shear or an arbitrary area-preserving map fixing $\mathbb T^2\setminus R_i$ pointwise for an axis-parallel rectangle $R_i=I_i\times J_i$. Write $u_0:=u$ and $u_k:=(f_k\circ\cdots\circ f_1)(u)$ for $k=1,\dots,N$, and let $V(B):=\{u\in\mathbb T^2 : \exists k\in\{0,\dots,N\}\text{ with }x(u_k)\in B\}$. Then*
$$
|V(B)|\log^+\frac{|V(B)|}{24|B|} \ \le\ 14\sum_{i\in\mathcal R}|R_i|.
$$
*This is sharp up to constants: a recursive binary tree of half-turns of squares of widths $2w,4w,\dots,1$ has $\sum D(R_i)^2 = \log_2(1/w)$ and moves the entire torus through $B=[0,w)$.*

*Proof.* Set $V_0 := B\times\mathbb T$ and $V_k := f_k(V_{k-1})\cup(B\times\mathbb T)$, with 1D marginals $\rho_k(x) := |V_k\cap(\{x\}\times\mathbb T)|\in[0,1]$, so $|V_N|=|V(B)|=\int_{\mathbb T}\rho_N$. Let $\phi(x)=\log(1/m_B(x))$ from Lemma 2.2 and track $\mathcal F_k := \int_{\mathbb T}\phi\rho_k$.
- $\mathcal F_0 = \int_B \phi = 0$.
- Vertical shears preserve every fiber $\{x\}\times\mathbb T$, so $\rho_k\equiv\rho_{k-1}$ and $\mathcal F_k = \mathcal F_{k-1}$.
- For $f_k$ supported in $R_k = I_k\times J_k$, letting $\tilde\rho(x)=|f_k(V_{k-1})\cap(\{x\}\times\mathbb T)|$, we have $\tilde\rho=\rho_{k-1}$ outside $I_k$, $|\tilde\rho-\rho_{k-1}|\le |J_k|$ on $I_k$, and $\int_{I_k}(\tilde\rho-\rho_{k-1})=0$ by area preservation. Hence
  $$
  \int_{\mathbb T}\phi(\tilde\rho-\rho_{k-1}) = \int_{I_k}(\phi-\bar\phi_{I_k})(\tilde\rho-\rho_{k-1}) \le |J_k|\int_{I_k}|\phi-\bar\phi_{I_k}| \le |R_k|\,\|\phi\|_{\mathrm{BMO}} \le 10|R_k|.
  $$
  Taking the union with $B\times\mathbb T$ modifies $\tilde\rho$ only on $B$, where $\phi=0$ a.e., so $\mathcal F_k - \mathcal F_{k-1} \le 10|R_k|$.

Summing gives $\int_{\mathbb T}\phi\rho_N \le 10\sum_{i\in\mathcal R}|R_i|$. By the weak-$(1,1)$ bound $|\{m_B > \frac{24w}{a}\}| \le \frac{6w}{24w/a} = \frac{a}{4}$ where $a=|V(B)|$, we have $\int_{\{m_B\le 24w/a\}}\rho_N \ge \frac{3a}{4}$, whence $\frac{3a}{4}\log^+\frac{a}{24w} \le 10\sum|R_i|$. $\square$

---

### 2.4 Failed Ideas and Test Counterexamples Recorded for Q1 [HEURISTIC / NUMERICAL EVIDENCE]

1. **Strip counterexample $W_\Sigma$ (rules out unbounded-scale $\int\log^+(\text{stretch})\,d\pi$ bounds at $p=1$ and proves the $\log K_\varepsilon$ factor in Theorem 2.1's mixing-free inequality is necessary):**
   Running `refs/sweeping-parallel-bands.tex` strictly inside the narrow vertical strip $\Sigma = [0,w)\times\mathbb T$ ($w=1/n$, $B=J=n$, $h=wB^{-J}=n^{-(n+1)}$) has shear cost $A_S = 2Bw = 2$, rectangle cost $A_R = CJw = C$ (both $O(1)$ independently of $w$!), yet maps $A_1\cap\Sigma$ to $A_h\cap\Sigma$. A matching $\pi$ supported on $\Sigma\times\Sigma$ at scale $h$ has $\int\log^+\frac{d(W_\Sigma u,W_\Sigma u')}{d(u,u')}\,d\pi \gtrsim w\log(1/h) \sim \log(1/w)\to\infty$ at constant cost $A=O(1)$. This matches the right-hand side $\asymp \log K_\varepsilon \asymp \log n$ of Theorem 2.1's mixing-free inequality and proves that the $\log K_\varepsilon$ factor cannot be dropped there.
2. **Cooperman's distance-to-boundary energy $E(F)=\int_F \log(1/\operatorname{dist}(z,F^c))\,dz$ fails for rectangle turns [HEURISTIC + NUMERICAL EVIDENCE; see Proposition 5.3 for a full proof for smooth flows]:**
   - Heuristic mechanism: moving a white boundary wall or dot inside a square $R$ of side $D$ (cost $D^2$) reduces $\operatorname{dist}(z,F^c)$ in the *exterior* region at distance $r\in[D, 1/4]$ by $\sim D$, increasing $E(F)$ by $\sim D$ (or $D\log(1/D)$ for a vertical wall; proved rigorously for smooth turns in Proposition 5.3 below).
   - Numerical evidence (`scripts/sim_spb2.c`, copied into the repository 2026-11-26 11:34 EST; exact $N\times N$ periodic grid simulation of $W^{-1}$ from `refs/sweeping-parallel-bands.tex` with $0$ pixel error against $A_h$, measuring discrete Euclidean distance between pixel centers in $F$ and $F^c$ clamped below at $0.5/N$):
     - For $J=1$ and $B=8,16,32,64$ ($N=8B$): the shears $S$ contribute $\Delta E_S = 0.0000$, while the quarter-turns $Q$ contribute $\Delta E_Q = 0.3118, 0.4716, 0.6369, 0.8055$ and exchanges $E$ contribute $\Delta E_E = 0.2697, 0.4480, 0.6305, 0.8121$ — each growing by $\approx \frac14\log 2 \approx 0.1733$ per doubling of $B$, matching $\frac14\log B$.
     - For $B=12, J=2$ ($N=1152 = 8/h$, $1/h=144$, $4$ pixels per half-stripe, $\text{err}=0$): $\Delta E_S = 0.0000$, $\Delta E_Q = 0.9743$ ($L_0: 0.4583$, $L_1: 0.5159$), $\Delta E_E = 0.9560$ ($L_0: 0.4801$, $L_1: 0.4759$), $\Delta E_T = 0.2345$ (total discrete $\Delta E = 2.1648$ vs. continuum value $E(A_{1/144})-E(A_1)=\frac12\log 144 = 2.4849$, the $0.32$ offset coming from pixel-center discretization with $4$ pixels per half-stripe).
   - Hence Cooperman's energy increases by $\Theta(\log B)$ per unit cost of rectangle turns and cannot control Type R moves.

---

## 3. Main Goal & Q2: Obstructions to Improving $c^*(p) \gtrsim p-1$, Continuous Extensions, and Finite-Time Reduction (2026-11-26 10:58 EST)

### 3.1 Extension of Theorem 2.1 to Bi-Lipschitz Rectangle Maps (Discrete Compositions) [PROVED]

*(Title and metric clarification revised 2026-11-26 11:36 EST per `referee.md` #10.)* The proof of Theorem 2.1 does not require the localized moves to be rigid rotations; it extends directly to finite compositions of BV vertical shears and arbitrary bi-Lipschitz area-preserving maps supported in rectangles (measured with respect to the torus distance $d$).

**Corollary 3.1 (Bi-Lipschitz-rectangle + vertical-shear compositions).** *Let $\kappa\in(0,1/2)$, $0\le\delta\le\kappa/8$, and $0<\varepsilon<\kappa/16$. Suppose $F = f_N \circ \cdots \circ f_1$ is a finite composition of:*
1. *vertical shears $(x,y)\mapsto(x, y+g_j(x)\bmod 1)$ ($j\in\mathcal S$) with total cost $A_S := \sum_{j\in\mathcal S}\operatorname{TV}(g_j)$, and*
2. *area-preserving bi-Lipschitz maps $f_i$ ($i\in\mathcal R$) fixing $\mathbb T^2\setminus R_i$ pointwise for injectively embedded open axis-parallel rectangles $R_i$, with cost $c(f_i) := 10 D(R_i)^2 + |R_i|\log^+\operatorname{Lip}_d(f_i^{-1}|_{R_i})$ (where $\operatorname{Lip}_d(f_i^{-1}|_{R_i}) := \sup_{z,w\in R_i,\, z\ne w} \frac{d(f_i^{-1}z, f_i^{-1}w)}{d(z,w)}$ is taken with respect to the torus distance $d$ restricted to $R_i$) and total cost $\widetilde A_R := \sum_{i\in\mathcal R} c(f_i)$.*

*If $|F(A_1)\triangle E|\le\delta$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon$, then with $K_\varepsilon=\lceil\log_2(1/\varepsilon)\rceil$,*
$$
\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \ \le\ \widetilde A_R + 2\left(1 + \sum_{i\in\mathcal R}|R_i|\right)\left(1 + \log\!\left(1 + \frac{4(2+4K_\varepsilon)A_S}{1 + \sum_{i\in\mathcal R}|R_i|}\right)\right).
$$
*In particular, $\widetilde A_R + A_S \ge c_\kappa \frac{L}{\log L} - 1$ for $\varepsilon < (\kappa/16)^2$.*

*Proof.* Identical to Theorem 2.1, except in Step 3 for $\psi_i = f_{N+1-i}^{-1}$: pairs $(z,w)$ with both $z,w\notin R_i$ contribute $0$; crossing pairs ($z\in R_i, w\notin R_i$ or vice versa) satisfy $d(z,w)\ge\ell(z)$ and $d(\psi_i z,z)\le\sqrt{2}D(R_i)$, contributing at most $10 D(R_i)^2$ as in Theorem 2.1; and interior pairs (both $z,w\in R_i$) satisfy $\log^+\frac{d(\psi_i z,\psi_i w)}{d(z,w)} \le \log^+\operatorname{Lip}_d(\psi_i|_{R_i})$, which integrated against $\pi_{i-1}$ (first marginal $\le\mathrm{Leb}$) contributes at most $|R_i|\log^+\operatorname{Lip}_d(\psi_i|_{R_i})$. Note that $M_R = 1 + \sum_{i\in\mathcal R}|R_i| \le 1 + \frac{1}{10}\widetilde A_R$. $\square$

---

### 3.2 Four No-Go Barriers Showing Why Single-Time-Slice Methods Stall at $c^*(p)\gtrsim p-1$ [PROVED / HEURISTIC]

To beat $c^*(1+\theta)\gtrsim\theta$ (equivalently $\mathcal A_{1+1/L}(b) \gg 1$), it is essential to know which analytical mechanisms *cannot* improve upon $\theta$. We establish four explicit barriers.

#### Barrier 1: Lagrangian time-integral of the maximal function [PROVED]
**Proposition 3.2.** *Let $0<\varepsilon<1/16$, $L=\log(1/\varepsilon)$, $\theta = 1/L$, and $B\ge 1$. There exists a smooth divergence-free velocity field $b$ on $[0,1]\times\mathbb T^2$ (a pure moving vertical shear) such that:*
1. *$\mathcal A_{1+\theta}(b) \le C B$,*
2. *its time-one map $X_1$ stretches distances by at most $O(B)$ (mixing scale $\gtrsim 1/B$, NOT $\varepsilon$), yet*
3. *for every $x\in\mathbb T^2$, the Crippa–De Lellis Lagrangian maximal integral satisfies*
   $$
   \int_0^1 M_{\varepsilon,2} D_x b\big(t, X_t(x)\big)\,dt \ \ge\ c B L \ \ge\ \frac{c'}{\theta}\,\mathcal A_{1+\theta}(b).
   $$

*Proof.* Let $\psi_\varepsilon : \mathbb T \to [0,1]$ be smooth, rising monotonically from $0$ to $1$ on $[-\varepsilon,\varepsilon]$ with $\int_{-\varepsilon}^\varepsilon \psi'_\varepsilon = 1$ and $0\le\psi'_\varepsilon\le 1/\varepsilon$, and returning smoothly from $1$ to $0$ on $[1/2-1/8, 1/2+1/8]$ with $|\psi'_\varepsilon|\le 8$. Define the pure vertical shear
$$
b(t, x_1, x_2) := \big(0,\ B\psi_\varepsilon(x_1 - t)\big).
$$
Then $\operatorname{div} b = 0$, and at every $t\in[0,1]$,
$$
\|D_x b(t,\cdot)\|_{L^{1+\theta}(\mathbb T^2)} = B\|\psi'_\varepsilon\|_{L^{1+\theta}(\mathbb T)} \le B\Big(2\varepsilon\cdot\varepsilon^{-(1+\theta)} + 8^{1+\theta}\Big)^{\frac{1}{1+\theta}} \le C B
$$
since $\varepsilon^{-\theta} = e$. For the flow, $x_1(X_t(x)) \equiv x_1$ is constant, so $X_1(x_1,x_2) = (x_1, x_2 + B\int_0^1 \psi_\varepsilon(x_1-t)\,dt)$ is a pure vertical translation (constant in $x_1$! Indeed $\int_0^1 \psi_\varepsilon(x_1-t)\,dt = \int_{\mathbb T}\psi_\varepsilon$ is *independent* of $x_1$, so $X_1$ is literally a rigid vertical translation — zero mixing at all!). Yet for every $x=(x_1,x_2)\in\mathbb T^2$ and every $t\in[0,1]$ with $r := d_{\mathbb T}(x_1, t) \in [2\varepsilon, 1/4]$ (range restricted to $r\ge 2\varepsilon$ and ball centered at $X_t(x)$, corrected 2026-11-26 11:36 EST per `referee.md` #11), every point in the strip $|y_1 - t|\le\varepsilon$ has horizontal offset at most $r+\varepsilon \le \frac32 r$ from $X_t(x)$ (which has first coordinate $x_1$), so its vertical chord inside $B_{2r}(X_t(x))$ has length at least $2\sqrt{4r^2 - (3r/2)^2} = \sqrt{7}\,r > 2r$. Hence
$$
M_{\varepsilon,2} D_x b(t, X_t(x)) \ge \fint_{B_{2r}(X_t(x))} B|\psi'_\varepsilon(y_1 - t)|\,dy \ge \frac{2r \cdot B}{4\pi r^2} = \frac{B}{2\pi r}.
$$
Integrating over $t\in[0,1]$ with $d_{\mathbb T}(x_1,t)\in[2\varepsilon,1/4]$ gives
$$
\int_0^1 M_{\varepsilon,2} D_x b(t, X_t(x))\,dt \ge 2\int_{2\varepsilon}^{1/4}\frac{B}{2\pi r}\,dr = \frac{B}{\pi}\log\frac{1}{8\varepsilon} \ge c B L \qquad (\text{for }\varepsilon < 1/16). \qquad \square
$$

*Consequence:* No estimate passing through $\int_0^1 M_{\varepsilon,2} D_x b(t, X_t(x))\,dt$ — in *any* spatial norm ($L^1$, $L^p$, weak-$L^1$, Lorentz $L^{p,\infty}$, median, Orlicz) — can beat $c^*(1+\theta)\gtrsim\theta$, even for a flow whose time-one map is a rigid translation!

#### Barrier 2: Instantaneous Crippa–De Lellis derivative with dot product [PROVED]
For the single time-independent sharp vertical shear $b(x_1,x_2)=(0,\psi_\varepsilon(x_1))$ above (with $B=1$, $\|D_x b\|_{L^{1+1/L}}\le C$), consider the area-preserving $45^\circ$ pairing $v(x_1,x_2) := (-x_1, x_2 - 2x_1)$ on $(x_1,x_2)\in[\varepsilon,1/8]\times\mathbb T$ (Jacobian determinant $-1$, so both marginals are $\le\mathrm{Leb}$). Then $x - v = (2x_1, 2x_1)$, $|x-v|=2\sqrt{2}x_1$, and $b(x)-b(v)=(0,1)$, so the exact directional time derivative satisfies
$$
\int_{[\varepsilon,1/8]\times\mathbb T} \frac{(b(x)-b(v))\cdot(x-v)}{|x-v|(|x-v|+\varepsilon)}\,dx
= \int_\varepsilon^{1/8}\frac{1/\sqrt{2}}{2\sqrt{2}x_1 + \varepsilon}\,dx_1 \ge \frac{1}{8}\log\frac{1}{8\varepsilon} \ge c L \|D_x b\|_{L^{1+1/L}}.
$$

#### Barrier 3: Instantaneous Bruè–Nguyen Eulerian derivative with $\operatorname{div} b = 0$ [PROVED]
Consider the Bruè–Nguyen $H^{\log}$ / Gagliardo functional for $f(t,x) = \mathbf 1_{X_t(A_1)}(x) - \frac12$ solving $\partial_t f + b\cdot\nabla f = 0$:
$$
Q_\varepsilon(f) := \iint_{\mathbb T^2\times\mathbb T^2} \frac{|f(x)-f(y)|^2}{(d(x,y)+\varepsilon)^2}\,dx\,dy,
$$
which satisfies $Q_\varepsilon(\mathbf 1_{A_1}-\frac12)=O(1)$ and $Q_\varepsilon(\mathbf 1_E-\frac12)\ge c_\kappa L$ whenever $E$ is $\kappa$-mixed at scale $\varepsilon$ (proof: for any $r\in[\varepsilon,1/2]$, covering $B_r(x)$ by a grid or averaging $|B_\varepsilon(z)\cap E^c|\ge\kappa|B_\varepsilon|$ over $z\in B_{r-\varepsilon}(x)$ for $r\ge 2\varepsilon$, or directly for $r\in[\varepsilon,2\varepsilon]$, gives $\iint_{d(x,y)<r}|f(x)-f(y)|^2\,dx\,dy \ge c'_\kappa r^2$, and layer-cake integration $Q_\varepsilon(f) = \int_0^{1/\sqrt{2}} \frac{2}{(r+\varepsilon)^3}\big(\iint_{d(x,y)<r}|f(x)-f(y)|^2\big)\,dr + \text{bdry} \ge c_\kappa\int_\varepsilon^{1/2}\frac{r^2}{(r+\varepsilon)^3}\,dr \ge c''_\kappa L$), and whose exact time derivative under a divergence-free field $b$ is
$$
\frac{d}{dt} Q_\varepsilon(f\circ X_t^{-1})\Big|_{t=0} = \iint_{\mathbb T^2\times\mathbb T^2} \nabla K_\varepsilon(x-y)\cdot\big(b(x)-b(y)\big)\,|f(x)-f(y)|^2\,dx\,dy,
$$
where $K_\varepsilon(h) = (|h|+\varepsilon)^{-2}$ on $[-1/2,1/2)^2$ (with torus identification; note $\nabla K_\varepsilon(h) = -\frac{2h}{(|h|+\varepsilon)^3|h|}$).

**Proposition 3.3 (Multiscale 2-adic counterexample to improving instantaneous Bruè–Nguyen; sign corrected 2026-11-26 11:36 EST per `referee.md` #13).** *For every sufficiently small $\varepsilon > 0$ ($L=\log(1/\varepsilon)$, $\theta=1/L$), there exist a measurable set $E\subset\mathbb T^2$ of area $1/2$ and a smooth divergence-free vertical shear $b(x_1,x_2)=(0,-g(x_1))$ with $\|D_x b\|_{L^{1+\theta}(\mathbb T^2)} \le 25$ such that, for $f = \mathbf 1_E - \frac12$,*
$$
\frac{d}{dt} Q_\varepsilon(f\circ X_t^{-1})\Big|_{t=0} \ \ge\ c_0 L - C_1,
$$
*for absolute constants $c_0>0$ and $C_1$.*

*Proof.* *(Correction note, 2026-11-26 11:36 EST: an earlier draft used $b=(0,+g(x_1))$, which aligned the upward-shifted stripes on $S_j^-$ and gave $\frac{d}{dt}Q_\varepsilon = -\sum_j \mathrm{Term}_j \le -(c_0 L - C_1)$; reversing to $b=(0,-g(x_1))$ flips the sign of $b_2(x_1)-b_2(y_1)$ from $+1$ to $-1$ on $S_j^+\times S_j^-$ and gives $+\sum_j\mathrm{Term}_j \ge c_0 L - C_1$.)* Take $g=\psi_\varepsilon$ as in Barrier 1: $g(x_1)=1$ on $[\varepsilon, 3/8]$, $g(x_1)=0$ on $[-3/8,-\varepsilon]$, $0\le g'\le 1/\varepsilon$ on $[-\varepsilon,\varepsilon]$, and $|g'|\le 8$ on $[3/8,5/8]$, so $\|D_x b\|_{L^{1+1/L}}\le (2e+16) < 25$.
Let $J := \lfloor\log_2(1/\varepsilon)\rfloor - 4$ (assuming $\varepsilon < 2^{-12}$, so $J \ge 8$). For each integer $j\in\{7,\dots,J\}$, set $P_j := 32\cdot 2^{-j} = 2^{5-j} \le 1/4$ and define the dyadic strips $S_j^+ := [2^{-j}, 2^{-j+1})\times\mathbb T$ and $S_j^- := [-2^{-j+1}, -2^{-j})\times\mathbb T$ (all contained in $\{16\varepsilon \le |x_1| < 2^{-6}\}$, where $g\equiv 1$ on $S_j^+$ and $g\equiv 0$ on $S_j^-$). Define $f = \mathbf 1_E - \frac12 \in \{-\frac12,+\frac12\}$ by:
- on $S_j^+$ ($7\le j\le J$): $f(x_1,x_2) = +\frac12$ if $(x_2\bmod P_j)\in[0, P_j/2)$, and $-\frac12$ otherwise;
- on $S_j^-$ ($7\le j\le J$): $f(x_1,x_2) = +\frac12$ if $((x_2 - P_j/4)\bmod P_j)\in[0, P_j/2)$, and $-\frac12$ otherwise;
- on $S_0 := \mathbb T^2 \setminus \bigcup_{j=7}^J (S_j^+\cup S_j^-)$: $f(x_1,x_2) = \mathbf 1_{[0,1/2)}(x_2) - \frac12$ (period $1$).

Clearly $\int_{\mathbb T^2} f = 0$, so $|E|=1/2$. Write $|f(x)-f(y)|^2 = \frac12 - 2f(x)f(y)$. By oddness of $\frac{x_2-y_2}{(|x-y|+\varepsilon)^3|x-y|}$ in $h_2=x_2-y_2$, the constant $\frac12$ integrates to $0$. Expanding $f(x_1,\cdot)$ in Fourier series in $x_2$:
- On $S_j^\pm$ ($7\le j\le J$), the nonzero vertical Fourier modes $m\in\mathbb Z$ are odd multiples of $2^{j-5}$ (so $v_2(m) = j-5 \ge 2$).
- On $S_0$, the nonzero vertical Fourier modes $m\in\mathbb Z$ are odd integers ($v_2(m) = 0$).

Hence the vertical Fourier supports of $S_0, S_7^\pm, \dots, S_J^\pm$ are *pairwise disjoint*! By Parseval in $x_2$ (for fixed $x_1, y_1, h_2$), $\int_{\mathbb T} f(x_1, x_2) f(y_1, x_2 - h_2)\,dx_2 \equiv 0$ whenever $x$ and $y$ lie in different blocks among $S_0, S_7^\pm, \dots, S_J^\pm$!
Therefore the entire double integral splits into an exact sum of diagonal terms:
1. **The $S_0\times S_0$ term:** On $S_0$, $f$ does not depend on $x_1$, so $\int_{\mathbb T} f(x_2)f(x_2-h_2)\,dx_2 = \frac14 - |h_2|$ is even in $h_2$, hence by oddness of $h_2$ the $S_0\times S_0$ term is identically zero.
2. **The $S_j^+\times S_j^+$ and $S_j^-\times S_j^-$ terms:** On each of these, $b_2(x_1)-b_2(y_1) = 0$ identically.
3. **The $S_j^+\times S_j^-$ (and symmetric $S_j^-\times S_j^+$) terms ($7\le j\le J$):**
   Here $b_2(x_1)-b_2(y_1) = -g(x_1)+g(y_1) = -1$, and $\int_{\mathbb T} f(x_1,x_2)f(y_1,x_2-h_2)\,dx_2 = C_0(h_2/P_j + 1/4)$, where $C_0(u) = \frac14 - |u|$ for $u\in[-1/2,1/2]$ extended $1$-periodically. Its odd part $C_0^{\mathrm{odd}}(v) = \frac12(C_0(v+1/4)-C_0(-v+1/4))$ satisfies $-C_0^{\mathrm{odd}}(v) = v$ on $[0,1/4]$, $\frac12 - v$ on $[1/4,1/2]$, and $-C_0^{\mathrm{odd}}(v+1/2) = C_0^{\mathrm{odd}}(v)$.
   Carrying every sign carefully: the integrand has $(-2f(x)f(y))\cdot\left(-\frac{2h_2}{(|h|+\varepsilon)^3|h|}\right)\cdot(b_2(x_1)-b_2(y_1)) = -4 f(x)f(y)\frac{h_2}{(|h|+\varepsilon)^3|h|}$ on $S_j^+\times S_j^-$. Integrating over $h_2\in[-1/2,1/2]$ picks out $2\int_0^{1/2}\dots(-4 C_0^{\mathrm{odd}}(h_2/P_j)) = 8\int_0^{1/2}\dots(-C_0^{\mathrm{odd}}(h_2/P_j))$; adding the equal contribution of $S_j^-\times S_j^+$ doubles this to $+16$:
   $$
   \mathrm{Term}_j = 16 \int_{2^{-j}}^{2^{-j+1}}\!\!dx_1 \int_{-2^{-j+1}}^{-2^{-j}}\!\!dy_1 \int_0^{1/2} \frac{h_2}{(|h|+\varepsilon)^3|h|} \big(-C_0^{\mathrm{odd}}(h_2/P_j)\big)\,dh_2.
   $$
   Substitute $x_1=2^{-j}s_1$, $y_1=-2^{-j}s_2$ ($s_1,s_2\in[1,2]$, so $u_1:=s_1+s_2\in[2,4]$) and $h_2=2^{-j}u_2$ ($u_2\in[0, 2^{j-1}]$, with $P_j = 32\cdot 2^{-j}$ so $2^{j-1} = 16\cdot 2^{j-5}$ is an integer multiple of $32$ since $j\ge 7$!). Putting $\alpha_j := \varepsilon 2^j \le 1/16$ and $g_{u_1}(u_2) := \frac{u_2}{(r+\alpha_j)^3 r}$ where $r=\sqrt{u_1^2+u_2^2}$, the powers of $2^j$ cancel ($2^{-2j}\cdot 2^{-j}\cdot 2^{3j}=1$):
   $$
   \mathrm{Term}_j = 16 \int_1^2\int_1^2 \left(\int_0^{2^{j-1}} g_{u_1}(u_2)\big(-C_0^{\mathrm{odd}}(u_2/32)\big)\,du_2\right) ds_1\,ds_2.
   $$
   For every $u_1\in[2,4]$ and $\alpha_j\in[0,1/16]$, since $r+\alpha_j < 2r$,
   $$
   \frac{g'_{u_1}(u_2)}{g_{u_1}(u_2)} = \frac{1}{u_2} - \frac{3u_2}{(r+\alpha_j)r} - \frac{u_2}{r^2} \le \frac{1}{u_2} - \frac{5u_2}{2r^2} = \frac{u_1^2 - \frac32 u_2^2}{u_2 r^2} < 0 \qquad \forall\, u_2 \ge 4 \ge u_1.
   $$
   Thus $g_{u_1}$ is strictly decreasing on $[16,\infty)$. Since $[16, 2^{j-1}]$ is an odd number of half-periods of length $16$ with alternating signs $-,+,-,\dots$, the alternating-series bound gives
   $$
   \int_{16}^{2^{j-1}} g_{u_1}(u_2)\big(-C_0^{\mathrm{odd}}(u_2/32)\big)\,du_2 \ge -\int_{16}^{32} g_{u_1}(u_2) C_0^{\mathrm{odd}}(u_2/32)\,du_2 \ge -\frac14\int_{16}^{32}\frac{du_2}{u_2^3} = -\frac{3}{8192} > -0.00037.
   $$
   On the positive half-period $[0,16]$: on $[2,4]$, $r\le\sqrt{32}<5.7$, $r+\alpha_j<5.8$, $-C_0^{\mathrm{odd}}(u_2/32)\ge\frac{1}{16}$, so $\int_2^4 \ge 2\cdot\frac{2}{5.8^3\cdot 5.7}\cdot\frac{1}{16} > 0.00022$; on $[4,8]$, $r\le\sqrt{80}<9$, $r+\alpha_j<9.1$, $-C_0^{\mathrm{odd}}(u_2/32)\ge\frac18$, so $\int_4^8 \ge 4\cdot\frac{4}{9.1^3\cdot 9}\cdot\frac18 > 0.00029$. Together $\int_0^{16} > 0.00051$, so the inner integral exceeds $0.00014$ for every $(s_1,s_2)\in[1,2]^2$, giving $\mathrm{Term}_j \ge 16\cdot 0.00014 > 0.0022$.
   Summing over all $j=7,\dots,J$ gives $\frac{d}{dt}Q_\varepsilon|_{t=0} = \sum_{j=7}^J \mathrm{Term}_j \ge 0.0022(J-6) \ge c_0 L - C_1$. $\square$

*(Remark [HEURISTIC]: Even though $\frac{d}{dt}Q_\varepsilon|_{t=0} \gtrsim L$, integrating the same time-independent shear $b$ over unit time $t\in[0,1]$ yields only $Q_\varepsilon(1)-Q_\varepsilon(0) = O(1)$, because frequency $2^{j-5}$ oscillates with period $P_j$ and integrates to $O(2^{-j})$, summing to $O(1)$!)*

#### Barrier 4: Seis's optimal partial transport functional $W_{\varepsilon,a}(E)$ [PROVED + HEURISTIC]
Define for $a=\kappa/4$ the partial logarithmic optimal transport cost
$$
W_{\varepsilon,a}(E) := \inf_{\substack{\gamma\in\mathcal M_+(E\times E^c) \\ \gamma_1,\gamma_2\le\mathrm{Leb},\ \gamma(E\times E^c)=a}} \iint_{\mathbb T^2\times\mathbb T^2} \log\!\left(\frac{d(x,y)}{\varepsilon}+1\right)d\gamma(x,y).
$$
- **[PROVED] (expanded 2026-11-26 11:36 EST per `referee.md` #14):** Every Type R rectangle turn $R_i$ satisfies $|W_{\varepsilon,a}(R_i(E)) - W_{\varepsilon,a}(E)| \le 10 D(R_i)^2$ for *every* set $E$ (pushing forward a near-optimal plan $\gamma$ for $E$, using $\log\frac{d'/\varepsilon+1}{d/\varepsilon+1}\le\log^+\frac{d'}{d}$ and Step 3 of Theorem 2.1, and applying the same to $R_i^{-1}$). For $A_1$, any admissible $\gamma$ of mass $a$ has at most $a/2$ mass starting within distance $a/4$ of $\partial A_1$ (strip area $\le a/2$), so $W_{\varepsilon,a}(A_1) \ge \frac{a}{2}\log(\frac{a}{4\varepsilon}+1)$; for $A_h$, vertically pairing $(x,y)\in A_h$ with $(x, y+h/2)\in A_h^c$ on a subset of area $a$ gives $W_{\varepsilon,a}(A_h) \le a\log(\frac{h}{2\varepsilon}+1)$. Applying this to `refs/sweeping-parallel-bands.tex` with $B=J=n$ and $\varepsilon = h = n^{-n}$ ($A_R\asymp n$, $A_S\asymp n$, $W_{\varepsilon,a}(A_1) - W_{\varepsilon,a}(A_h) \ge c n\log n$ for $n$ large), the rectangle moves account for at most $10 A_R = O(n)$, so by averaging over the shears $S_t$ of total variation $O(n)$, we obtain $\sup_{E,S} \frac{|W_{\varepsilon,a}(S(E))-W_{\varepsilon,a}(E)|}{\operatorname{TV}(S)} \ge c\log n \asymp \log L$.
- **[HEURISTIC]:** On the multiscale offset-stripes set $E$ of Proposition 3.3, an infinitesimal shift $\delta$ across $x_1=0$ moves mass $\sim 2^{-j}\delta$ per period at scale $2^{-j}$ from vertical matches of length $4\cdot 2^{-j}$ to horizontal matches of length $2\cdot 2^{-j}$ across all $j=7,\dots,J$, heuristically giving $|\frac{d}{dt}W_{\varepsilon,a}| \gtrsim L\cdot\|D_x b\|_{L^{1+1/L}}$ as well.

---

### 3.3 Failed Attempt on Q2: Lipschitz Truncation + Littlewood–Paley Energy Increment [HEURISTIC / FAILED ATTEMPT]

*(Label corrected from `[PROVED LIMITATION]` to `[HEURISTIC / FAILED ATTEMPT]` 2026-11-26 11:36 EST per `referee.md` #15, since the Plancherel derivation of the displayed heuristic estimate below was not written out in full.)* We tested quantifying Ambrosio's (2004) $BV$ renormalization proof (which underlies Item 4: $\mathcal A_1(b)\to\infty$ as $\varepsilon\to 0$ by compactness) via the mollified $L^2$ energy $\mathcal E_\delta(t) := \int_{\mathbb T^2} (u(t)*\rho_\delta)^2\,dx$ for $u(t)=\mathbf 1_{X_t(A_1)}$.
- For every dyadic scale $\delta = 2^{-k} \in [\varepsilon, c\kappa]$, $\mathcal E_{2^{-k}}(0) - \mathcal E_{2^{-k}}(T) \ge \kappa/4$, where we reparametrize time so $\|D_x b(t)\|_{L^{1+\theta}} \equiv 1$ on $[0,T]$ ($T=\mathcal A_{1+\theta}(b)$).
- Splitting $b(t) = b_{\le\Lambda}(t) + r_\Lambda(t)$ by Lipschitz truncation at height $\Lambda$ gives $\operatorname{Lip}(b_{\le\Lambda}) \le C\Lambda$, $|E_\Lambda(t)| \le C\Lambda^{-(1+\theta)}$, $\|D_x r_\Lambda\|_{L^1}\le C\Lambda^{-\theta}$, $\|\operatorname{div} b_{\le\Lambda}\|_{L^1}\le C\Lambda^{-\theta}$, and (by 2D Sobolev embedding $\|b\|_{L^2}\le C\|D_x b\|_{L^1}$) $\|r_\Lambda\|_{L^1}\le C\Lambda^{-1/2}$.
- Using Plancherel orthogonality of the traceless band-pass kernels $\mathbf\Phi_{2^{-k}}$ and $\|D b_{\le\Lambda}\|_{L^2}\le C\sqrt{\Lambda}$, summing over $K_0$ scales $k=5,\dots,K_0$ heuristically yields:
  $$
  \frac{\kappa}{4} \ \lesssim\ T \left( \min\!\left(\Lambda^{-\theta},\ \frac{2^{K_0}}{K_0\sqrt{\Lambda}}\right) + \sqrt{\frac{\Lambda}{K_0}} \right).
  $$
- **Why it stalls at $O(1)$:**
  1. Using the $\Lambda^{-\theta}$ branch with $K_0=L$: optimizing $\Lambda^{-\theta} = \sqrt{\Lambda/L}$ gives $\Lambda = L^{\frac{1}{1+2\theta}}$ and $T \ge c_\kappa L^{\frac{\theta}{1+2\theta}}$, which is $O(1)$ at $L=1/\theta$ (and weaker than $\theta L$ for $L\gg 1/\theta$).
  2. Using the $\frac{2^{K_0}}{K_0\sqrt{\Lambda}}$ branch: even if $\sqrt{\Lambda/K_0}$ were sharpened to the best possible $(\log\Lambda)/K_0$ (sharp for $b_{\le\Lambda}$ equal to a shear smoothed at $1/\Lambda$), making $2^{K_0}/\sqrt{\Lambda}\ll 1$ requires $\Lambda \ge 4^{K_0}$, at which point $(\log\Lambda)/K_0 \ge \log 4 = O(1)$.

---

### 3.4 Finite-Time Reduction for Q2: The Unit-Cost Stretch Conjecture [PROVED REDUCTION + TEST SUITE]

All four barriers in Section 3.2 exploit *infinitesimal* ($dt\to 0$) derivatives, whereas over a *unit-cost* time interval $\mathcal A_{1+\theta}(b)\le 1$ every test flow exhibits far smaller net stretching.

**Proposition 3.4 (Finite-time chunk reduction).** *For $\theta\in(0,1/2]$, define*
$$
\Phi^*(\theta) := \sup\left\{ \int_{\mathbb T^2\times\mathbb T^2}\log^+\frac{d(X_1 u, X_1 v)}{d(u,v)}\,d\pi(u,v) \right\},
$$
*where the supremum ranges over all smooth area-preserving flows $X_t$ on $[0,1]\times\mathbb T^2$ with $\mathcal A_{1+\theta}(b)\le 1$ and all positive measures $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le\mathrm{Leb}$. Then for all $\varepsilon\in(0,1/64)$ and every smooth area-preserving flow mixing $A_1$ at scale $\varepsilon$ ($\kappa=1/4$),*
$$
\mathcal A_{1+\theta}(b) \ \ge\ \frac{\frac{1}{32}\log\frac{1}{64\varepsilon}}{\Phi^*(\theta)} - 1, \qquad \text{and for all }\varepsilon\in(0,1/4),\qquad c^*(1/4, 1, 1+\theta) \ \ge\ \frac{c_1}{\Phi^*(\theta)}.
$$
*Moreover, $c_2\log(2/\theta) \le \Phi^*(\theta) \le C_2/\theta$ for all $\theta\in(0,1/4]$.*

*Proof.* Set $M := \max(1, \lceil \mathcal A_{1+\theta}(b)\rceil)$ and partition $[0,1]$ into $0 = t_0 < t_1 < \cdots < t_M = 1$ with $\int_{t_{m-1}}^{t_m}\|D_x b(t)\|_{L^{1+\theta}}\,dt \le 1$ for each $m=1,\dots,M$. For $\varepsilon<1/64$, take the scale-$\varepsilon$ matching $\pi$ from Step 1 of Theorem 2.1 (with $\kappa=1/4, \delta=0$: mass $\ge \frac{7}{128} > \frac{1}{32}$, $d(u,v)<\varepsilon$ and $d(X_1^{-1}u, X_1^{-1}v)\ge r_0 = 1/64$, working with the reversed flow $\Psi_t = X_{1-t}\circ X_1^{-1}$). Telescoping $\log\frac{d(\Psi_1 u,\Psi_1 v)}{d(u,v)} \le \sum_{m=1}^M \log^+\frac{d(\Psi_{t_m}u,\Psi_{t_m}v)}{d(\Psi_{t_{m-1}}u,\Psi_{t_{m-1}}v)}$ and integrating against $\pi$ (whose pushforward at each $t_{m-1}$ still has marginals $\le\mathrm{Leb}$, and each reversed chunk reparametrized to $[0,1]$ has $\mathcal A_{1+\theta}\le 1$) yields
$$
\frac{1}{32}\log\frac{1}{64\varepsilon} \ \le\ M\,\Phi^*(\theta) \ \le\ \big(1 + \mathcal A_{1+\theta}(b)\big)\Phi^*(\theta).
$$
For $\varepsilon < 64^{-2}$, $\log\frac{1}{64\varepsilon} > \frac12 L$; combined with the uniform lower bound $\mathcal A_{1+\theta}(b)\ge c_0$ from Proposition 1.2 Step 1 (which covers both the $-1$ offset and the bounded range $\varepsilon\in[64^{-2}, 1/4)$, since $\Phi^*(\theta)\ge c_3 > 0$ via the smooth periodic shear $b(x_1,x_2) = (0, \frac{1}{20}\sin(2\pi x_1))$ with $\|D_x b\|_{L^\infty} = \frac{\pi}{10} < 1$, paired via $v = u + (\frac{1}{100}, 0)$ on $u\in[-\frac18,\frac18]\times\mathbb T$, where $|\Delta y|\ge \frac{1}{10}\cdot\frac{1}{100}$ gives $\Phi^*(\theta)\ge \frac{1}{4}\log\sqrt{1.01} > 0$; fixed 2026-11-26 11:51 EST per `referee.md` #25), this yields $c^*(1/4,1,1+\theta)\ge c_1/\Phi^*(\theta)$. Combining with Proposition 1.1 immediately proves $\Phi^*(\theta) \ge c_1 / c^*(1/4,1,1+\theta) \ge c_2\log(2/\theta)$, while the untruncated maximal-function argument of Proposition 1.2 gives $\Phi^*(\theta) \le C_2/\theta$. $\square$

**Heuristic test suite for $\Phi^*(\theta)$ (all flows normalized to $\mathcal A_{1+\theta}(b)\le 1$ [HEURISTIC except item 2 which is PROVED]):**
1. *Single sharp shear $T_U(s)$ smoothed on collar $\mu$:* $|s|\asymp\mu^{\frac{\theta}{1+\theta}}$, $\mathcal S \asymp |s|\log(1/|s|) \le 1/e = O(1)$.
2. *Arbitrary sequence of parallel vertical shears [PROVED]:* composes to one vertical shear $(x_1,x_2)\mapsto(x_1, x_2 + g(x_1))$ with $\|g'\|_{L^1}\le \mathcal A_1(b)\le 1$, so $\frac{d(X_1 u,X_1 v)}{d(u,v)} \le 1 + \frac{|g(u_1)-g(v_1)|}{|u_1-v_1|} \le 1 + 2 M_{\mathbb T}(g')(u_1)$ (using $\min(|u_1-v_1|, 1-|u_1-v_1|)\le 1/2$ and $M_{\mathbb T}$ from Theorem 5.1 below), whence $\mathcal S \le \int_{\mathbb T}\log(1 + 2 M_{\mathbb T}(g')(x))\,dx \le \int_0^\infty \frac{2}{1+2\lambda}\min(1, 12/\lambda)\,d\lambda = O(1)$ by the 1D weak-$(1,1)$ bound!
3. *Singular 1D shear $g'(x) = c|x|^{-(1-2\theta)}$:* normalization gives $c\asymp\theta$, $\operatorname{TV}(g)\asymp 1$, $\mathcal S = O(1)$.
4. *Localized radial vortex on $B_r(0)$ with angular speed $\Omega$:* $\Omega \asymp r^{-\frac{2}{1+\theta}}$, $\mathcal S \asymp r^2\log\Omega \lesssim r^2\log(1/r) = O(1)$.
5. *Singular radial vortex $f(\rho) = c\rho^{-(2-4\theta)}$:* $c\asymp\theta$, $\mathcal S \asymp \int_0^{\sqrt{\theta}}\log(\theta/\rho^2)\rho\,d\rho = O(\theta)$.
6. *Localized hyperbolic saddle on $B_r(0)$:* particles staying in $B_r$ have area $r^2 e^{-\Omega}$ and log-stretch $\Omega$ (product $\le r^2$); exiting particles integrate to $r^2 = O(1)$.
7. *Localized exponential mixer (cat map / ACM) in square $Q_r$ for time $T$:* $\mathcal A_{1+\theta} \asymp T r^{\frac{2}{1+\theta}} = 1 \implies \mathcal S \asymp T r^2 = r^{\frac{2\theta}{1+\theta}} \le 1$.
8. *Strip construction $W_\Sigma$ (`sweeping-parallel-bands` on $[0,w)\times\mathbb T$, $B=J=1/w$, heuristic sketch):* $\mathcal A_{1+\theta} \asymp e^{K\theta\frac{1}{w}\log(1/w)} = O(1)$ forces $\frac{1}{w}\log(1/w)\lesssim 1/\theta$, giving $\mathcal S \asymp w\cdot\frac{1}{w}\log(1/w) = \log(1/w) \asymp \log(1/\theta)$.
9. *Square-rescaled `sweeping-parallel-bands` in $Q_r$ ($B=J=n$):* $\mathcal A_{1+\theta} \asymp r^{\frac{2}{1+\theta}} n h_0^{-K\theta} = 1$, giving $\mathcal S \asymp r^2 n\log n \le n^{-\theta}\log n \le \log(1/\theta)$.

Thus we have **proved** $c_2\log(2/\theta) \le \Phi^*(\theta) \le C_2/\theta$ (via Propositions 1.1, 1.2, and 3.4), while every tested flow heuristically satisfies $\mathcal S \le C\log(2/\theta)$. Proving $\Phi^*(\theta) \ll 1/\theta$ (even $\theta^{-\alpha}$ with $\alpha<1$) remains the sharpest open reduction for Q2.

---

## 4. Main Goal (Sharpness Direction) & Q3: Attempts to Beat $L/\log L$ or Achieve $c^*(1+\theta) \le C\theta$ (2026-11-26 10:58 EST)

We investigated both ways to get $c^*(1+\theta) = o(1/\log(1/\theta))$: (a) beating $L/\log L$ in $L^1$ (Q3), and (b) keeping $L^1$ cost $O(L/\log L)$ at scale $L = e^{1/\theta}$ (where $L/\log L = \theta L$) while keeping $\|D_x b(t)\|_{L^{1+\theta}} \lesssim \|D_x b(t)\|_{L^1}$ (as outlined in the Main Goal of `brief.md`).

### 4.1 Exponential-TV Shears via Hyperbolic Conjugation — Corrections and Heuristics [PROVED ALGEBRAIC IDENTITY; CAT-MAP CLAIM WITHDRAWN]

*(Corrections recorded 2026-11-26 11:38 EST per `referee.md` #17–#18:)*
1. **Withdrawn claim (cat map):** An earlier draft of Proposition 4.1 claimed that powers $C^B$ of the Arnold cat map $C = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ are realized as time-one maps of smooth divergence-free flows on $\mathbb T^2$ with $\mathcal A_p \le 2B$. **This is false and is withdrawn:** $C^B$ acts nontrivially on $H_1(\mathbb T^2)=\mathbb Z^2$, so it is not isotopic to the identity and cannot be the time-one map of any smooth periodic velocity field on $\mathbb T^2$ (the generating fields $(0,x)$ and $(y,0)$ are not periodic).
2. **Baker-map algebraic identity [PROVED] (cost of realizing $T_B$ remains heuristic/unproved):** Let $T_B(x,y) := (\{2^B x\}, (y + \lfloor 2^B x\rfloor)/2^B)$ on $[0,1)^2$ (area-preserving bijection of $[0,1)^2$), and let $S(x',y') := (x', y' + \frac{1}{10\cdot 2^B} x' \bmod 1)$ (vertical shear of $\operatorname{TV} = \frac{2}{10\cdot 2^B}$). Then for all $(x,y)\in[0,1)\times[0,9/10)$, writing $k = \lfloor 2^B x\rfloor$ and $u = \{2^B x\}\in[0,1)$, we have $y' = (y+k)/2^B$ and $y' + \frac{1}{10\cdot 2^B}u = (y + \frac{1}{10}u + k)/2^B$ with $y + \frac{1}{10}u \in [0, 1)$, so $\lfloor 2^B(y' + \frac{1}{10\cdot 2^B}u)\rfloor = k$ and
   $$
   (T_B^{-1}\circ S\circ T_B)(x,y) = \left(x,\ y + \frac{1}{10}\{2^B x\}\right).
   $$
   The resulting sawtooth profile $g(x) = \frac{1}{10}\{2^B x\}$ has total variation $2^B \cdot \frac{2}{10} = \frac{2^B}{5}$ (corrected from $2^B/10$: each of the $2^B$ teeth rises by $1/10$ and drops by $1/10$). *(Note: realizing $T_B$ itself up to small area by a smooth divergence-free flow on $\mathbb T^2$ at $L^1$ cost $O(B)$ — e.g. via an Alberti–Crippa–Mazzucato-type doubling construction — is heuristic here and not proved in this log.)*
3. **Why Baker-type conjugation heuristically fails to beat $L/\log L$ in Q3 [HEURISTIC]:**
   Trying to replace the sweeping shear of slope $B$ in `refs/sweeping-parallel-bands.tex` by a conjugated $2^B$-periodic shear $\widetilde S_t = T_B^{-1}\circ S_t^{\mathrm{tiny}}\circ T_B$ faces an apparent dichotomy:
   - *Running $Q_I, E_I$ inside the conjugation:* $T_B$ maps an $\ell\times\ell$ square to a $(2^B\ell)\times(2^{-B}\ell)$ rectangle, whose half-turn costs $\sim (2^B\ell)^2$, giving $\sim 2^{2B}$ per level.
   - *Running $Q_I, E_I$ outside the conjugation with $K$ slices of $\widetilde S_t$:* conjugating $K$ times heuristically costs $O(KB)$, while the mesh spacing of $K$ jumps in $\{2^B x\}$ is $\frac{1}{2^B K}$, forcing $h \gtrsim \frac{1}{2^B K}$, hence $\log(1/h) = O(KB)$.
4. **Strip-exchange lower bound for general smooth flows [WITHDRAWN AS PROVED; NOW OPEN / HEURISTIC]:**
   An earlier draft claimed that any smooth flow performing the horizontal strip exchange $E_I$ (moving a vertical strip $R_I$ of width $\ell/2$ and height $1$ horizontally by distance $d$) has $\mathcal A_1(b)\ge 2d$. **That argument had a gap and is withdrawn** (it assumed trajectories stay on horizontal lines and equated Lagrangian displacement with the Eulerian field). For general smooth flows, the Poincaré–Wirtinger argument of Proposition 1.2 Step 1 gives only $\mathcal A_1(b) \gtrsim \ell d$ ($\asymp \ell^2$ when $d\asymp \ell$). Whether general smooth flows must pay $\gtrsim d$ for $E_I$ remains open.

---

### 4.2 Attempting to Spread the Gradient of `sweeping-parallel-bands` at $L = e^{1/\theta}$ [HEURISTIC / COST-MODEL COMPUTATION]

*(Labels refined 2026-11-26 11:38 EST per `referee.md` #19; note that Theorem 5.1 below now provides a rigorous $\frac{L}{\log(1/\theta)}$ lower bound for ALL vertical-shear + bi-Lipschitz-rectangle compositions!)*

As noted in `brief.md`, at scale $L = e^{1/\theta}$, `sweeping-parallel-bands` already has $\mathcal A_1(b) \le C L/\log L = C\theta L$; to prove $c^*(1+\theta)\le C\theta$, it would suffice to keep the $L^{1+\theta}$ norm comparable to the $L^1$ norm, which heuristically only requires active gradient area fraction $a \ge L^{-K} = e^{-K/\theta}$.

1. **Smoothing collar error $\mu_0$ [HEURISTIC — CLEANUP FLOW NOT CONSTRUCTED]:** At $L=e^{1/\theta}$, relative smoothing $\mu_0 = L^{-3}$ gives $\mu_0^{-\theta} = e^3 = O(1)$ and total exceptional area $\le n L^{-3} \le L^{-2}$. However, since $L^{-2} \gg \varepsilon^2$, this exceptional set can fill whole $\varepsilon$-disks; whether a low-cost cleanup flow exists to mix thin collars of area $L^{-2}$ at scale $\varepsilon$ is not constructed here.
2. **Multi-stage parallel sweeps [COMPUTATION WITHIN COST MODEL]:**
   Assuming the active-area scaling $\|D_x b\|_{L^{1+\theta}} \approx \|D_x b\|_{L^1} a^{-\frac{\theta}{1+\theta}}$ with active area fraction $a = B^{-K}$ for $m$ sequential stages (stage $s$ running $M_s$ parallel copies of `sweeping-parallel-bands` with parameters $(B,K)$ in zones of width $W_s = 1/M_s$):
   - Total log-scale: $L = m K \log B$.
   - Model $L^{1+\theta}$ cost: $m \cdot C(B+K) B^{\frac{K\theta}{1+\theta}}$.
   - Ratio:
     $$
     \frac{\mathcal A_{1+\theta}}{L} = C\,\frac{B+K}{K\log B}\exp\!\left(\frac{\theta}{1+\theta} K\log B\right) \ge \frac{C}{\log X}\exp\!\left(\frac{\theta}{1+\theta}X\right) \qquad (X:=K\log B),
     $$
     where $m$ cancels identically and the minimum over $X>1$ remains $\asymp \frac{1}{\log(1/\theta)}$.
3. **Smearing a single front to a continuous linear ramp shear [HEURISTIC]:**
   For a uniform linear ramp shear $S_{\mathrm{lin}}(t)(x,y)=(x, y + Bt\,x)$ ($\|D_x b\|_{L^p}\equiv B$ for all $p$), conjugating by $E^{(j)}$ for duration $\Delta t$ gives vertical shift $\frac32 B\ell_j \Delta t$. Because $Q^{(j+1)}$ must act after level-$j$'s shifts complete, splitting $[0,1]$ into $J$ disjoint time slices cuts the per-level slope to $B/J$, giving $L=J\log(B/J)$ at cost $B+J$ (no better than $O(L)$). *(Note [PROVED]: ANY composition of rectangle turns of $L^1$ cost $A_R$ and Lipschitz flows of $L^\infty$ cost $A_\infty := \int \|D_x b_L(t)\|_{L^\infty}\,dt$ satisfies $\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \le 10 A_R + A_\infty$, hence $\frac{\kappa}{16} L \le 10 A_R + A_\infty$ for $\varepsilon<(\kappa/16)^2$, since a Lipschitz flow multiplies torus distances by at most $e^{A_\infty}$ and Step 3 of Theorem 2.1 bounds each rectangle turn by $10 D_i^2$.)*

---

## 5. Sharp $\frac{L}{\log(1/\theta)}$ Lower Bound for Q1-$\theta$, Radial-Kernel Meta-Barrier, and Cooperman Barrier 5 (2026-11-26 11:38 EST)

### 5.1 Theorem 5.1 (Q1-$\theta$): Sharp $\frac{L}{\log(1/\theta)}$ Lower Bound for Bi-Lipschitz Rectangle Maps ($L^1$) + $W^{1,1+\theta}$ Vertical Shears [PROVED]

In Section 2.2 (Theorem 2.1), the $L^1$ lower bound $A_R + A_S \ge c_\kappa L/\log L$ lost a factor of $\log L$ because the greedy checkpoint weak-$(1,1)$ estimate summed over $K_\varepsilon \asymp L$ dyadic scales, multiplying $A_S$ by $K_\varepsilon$ inside the logarithm. When the vertical shears are measured in $L^{1+\theta}$ (while the rectangle turns are still measured *only* in $L^1$!), we can eliminate the checkpoints and the factor $K_\varepsilon$ completely by bounding the segment maximal function $Y_\varepsilon(u,r)$ directly by a time-sum of 1D Hardy–Littlewood maximal functions $M_{\mathbb T}(g'_j)(x(u_j))$, moving the $O(1/\theta)$ maximal-function blowup *inside* the logarithm via Jensen's inequality. This yields the **sharp** $c_\kappa / \log(2/\theta)$ dependence matching Proposition 1.1!

**Lemma 5.0 (Explicit 1D Hardy–Littlewood maximal bound on $\mathbb T$).** *For $f\in L^1(\mathbb T)$ (extended $1$-periodically to $\mathbb R$), define*
$$
M_{\mathbb T} f(x) := \sup_{0 < r \le 1/2} \frac{1}{2r}\int_{x-r}^{x+r} |f(z)|\,dz \qquad (x\in\mathbb T).
$$
*Then:*
1. *For every $k\ge 0$, every $J\in\mathcal D_k\cup\mathcal D'_k$ (from Theorem 2.1 Step 4), and every $x\in J$, $\frac{1}{|J|}\int_J |f(z)|\,dz \le 2 M_{\mathbb T} f(x)$.*
2. *For every $\lambda > 0$, $|\{x\in\mathbb T : M_{\mathbb T} f(x) > \lambda\}| \le \frac{12}{\lambda}\int_{\{z\in\mathbb T : |f(z)|>\lambda/2\}} |f(z)|\,dz$.*
3. *For every $\theta\in(0,1]$ and every $f\in L^{1+\theta}(\mathbb T)$,*
   $$
   \int_{\mathbb T} M_{\mathbb T} f(x)\,dx \ \le\ \frac{25}{\theta}\,\|f\|_{L^{1+\theta}(\mathbb T)}.
   $$

*Proof.*
1. If $k=0$, $J=\mathbb T$ and $\int_{\mathbb T}|f| = \frac{1}{2(1/2)}\int_{x-1/2}^{x+1/2}|f| \le M_{\mathbb T}f(x)$. If $k=1$, $|J|=1/2$, so $\frac{1}{|J|}\int_J|f| \le 2\int_{\mathbb T}|f| \le 2 M_{\mathbb T}f(x)$. If $k\ge 2$, $|J|=2^{-k}\le 1/4 < 1/2$; lifting $J$ to an interval of length $r:=|J|$ in $\mathbb R$ containing a lift of $x$, we have $J\subset[x-r, x+r]$, so $\frac{1}{|J|}\int_J|f| \le 2\cdot\frac{1}{2r}\int_{x-r}^{x+r}|f| \le 2 M_{\mathbb T}f(x)$.
2. Split $|f| = f_1 + f_2$ with $f_1 := |f|\mathbf 1_{\{|f|\le\lambda/2\}}$ and $f_2 := |f|\mathbf 1_{\{|f|>\lambda/2\}}$. Since $M_{\mathbb T}f_1 \le \lambda/2$ everywhere, $\{M_{\mathbb T}f > \lambda\}\subset\{M_{\mathbb T}f_2 > \lambda/2\}$. Identify $\mathbb T$ with $[0,1)$ and let $K\subset [0,1)$ be any compact subset of $\{M_{\mathbb T}f_2 > \lambda/2\}$. For each $x\in K$, pick $r_x\in(0,1/2]$ such that $\frac{1}{2r_x}\int_{x-r_x}^{x+r_x} f_2 > \lambda/2$, and note $(x-r_x, x+r_x)\subset(-1/2, 3/2)$. Covering $K$ by finitely many such open intervals and extracting a pairwise disjoint Vitali subcollection $I_1,\dots,I_s$ whose concentric $3$-fold dilates cover $K$, we get
   $$
   |K| \le 3\sum_{q=1}^s |I_q| < \frac{6}{\lambda}\sum_{q=1}^s \int_{I_q} f_2(z)\,dz \le \frac{6}{\lambda}\int_{-1/2}^{3/2} f_2(z)\,dz = \frac{12}{\lambda}\int_{\mathbb T} f_2(z)\,dz,
   $$
   since $(-1/2,3/2)$ covers $\mathbb T$ exactly twice. Taking the supremum over compact $K$ proves (2).
3. If $\|f\|_{L^{1+\theta}}=0$, both sides vanish. Otherwise put $\lambda_0 := \|f\|_{L^{1+\theta}(\mathbb T)} > 0$. By layer-cake integration and (2),
   $$
   \int_{\mathbb T} M_{\mathbb T} f(x)\,dx \le \lambda_0 + \int_{\lambda_0}^\infty \frac{12}{\lambda}\left(\int_{\{|f|>\lambda/2\}} |f(z)|\,dz\right)d\lambda = \lambda_0 + 12\int_{\mathbb T}|f(z)|\log^+\!\left(\frac{2|f(z)|}{\lambda_0}\right)dz.
   $$
   Since $e^{\theta\log u} = u^\theta \ge 1 + \theta\log u > \theta\log u$ for all $u\ge 1$ and $\theta > 0$, we have $\log^+(u) \le u^\theta/\theta$ for all $u>0$, whence
   $$
   12\int_{\mathbb T}|f(z)|\log^+\!\left(\frac{2|f(z)|}{\lambda_0}\right)dz \le \frac{12\cdot 2^\theta}{\theta\lambda_0^\theta}\int_{\mathbb T}|f(z)|^{1+\theta}\,dz = \frac{12\cdot 2^\theta}{\theta}\lambda_0 \le \frac{24}{\theta}\lambda_0
   $$
   for $\theta\in(0,1]$. Adding $\lambda_0 \le \lambda_0/\theta$ gives $\int_{\mathbb T} M_{\mathbb T}f \le \frac{25}{\theta}\|f\|_{L^{1+\theta}(\mathbb T)}$. $\square$

**Theorem 5.1 (Sharp $\frac{L}{\log(1/\theta)}$ bound for Q1-$\theta$).** *Let $\kappa\in(0,1/2)$, $0\le\delta\le\kappa/8$, $0<\varepsilon<\kappa/16$, and $\theta\in(0,1]$. Consider a finite composition $F = f_N \circ \cdots \circ f_1$ of area-preserving bijections on $\mathbb T^2$ of two types:*
1. ***Type R' ($i\in\mathcal R$):*** *area-preserving bi-Lipschitz maps $f_i$ fixing $\mathbb T^2\setminus R_i$ pointwise for injectively embedded open axis-parallel rectangles $R_i$ of sides $w_i,h_i\in(0,1]$ ($D_i=\max(w_i,h_i)$), with torus-metric cost $c_i := 10 D_i^2 + |R_i|\log^+\operatorname{Lip}_d(f_i^{-1}|_{R_i})$ (so $c_i = 10 D_i^2$ for rectangle half-turns and square quarter-turns), total cost $\widetilde A_R := \sum_{i\in\mathcal R} c_i$, and $M_R := 1 + \sum_{i\in\mathcal R}|R_i| \le 1 + \widetilde A_R/10$.*
2. ***Type S$_\theta$ ($j\in\mathcal S$):*** *vertical shears $(x,y)\mapsto(x, y + g_j(x)\bmod 1)$ with $g_j\in W^{1,1+\theta}(\mathbb T)$ (continuous representative), with total $L^{1+\theta}$ shear cost $A_{S,1+\theta} := \sum_{j\in\mathcal S}\|g'_j\|_{L^{1+\theta}(\mathbb T)}$. (Equivalently, continuous-time smooth vertical shear flows $b_S(t,x)=(0, v(t,x_1))$ between Type R' moves compose over each contiguous shear interval $[t_a,t_b]$ to $g(x_1)=\int_{t_a}^{t_b} v(t,x_1)\,dt$ satisfying $\|g'\|_{L^{1+\theta}(\mathbb T)} \le \int_{t_a}^{t_b}\|\partial_{x_1}v(t,\cdot)\|_{L^{1+\theta}(\mathbb T)}\,dt$ by Minkowski's integral inequality.)*

*Then:*
- *(a) (Mixing-free pair-stretching bound)* *For the reversed composition $\Psi = F^{-1} = \psi_N\circ\cdots\circ\psi_1$, any $\varepsilon\in(0,1/4)$, and any positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ supported off $\mathcal N = \bigcup_{k=0}^N (\psi_k\circ\cdots\circ\psi_1)^{-1}(\bigcup_{i\in\mathcal R}\partial R_i)$ with both marginals $\le\mathrm{Leb}$,*
  $$
  \iint_{\mathbb T^2\times\mathbb T^2} \log\frac{d_\varepsilon(\Psi(u),\Psi(v))}{d_\varepsilon(u,v)}\,d\pi(u,v) \ \le\ \widetilde A_R + 2 M_R\log\!\left(1 + \frac{200\,A_{S,1+\theta}}{\theta M_R}\right).
  $$
- *(b) (Mixing lower bound)* *If $|F(A_1)\triangle E|\le\delta\le\kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon<\kappa/16$, then*
  $$
  \frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \ \le\ \widetilde A_R + 2\left(1 + \frac{\widetilde A_R}{10}\right)\log\!\left(1 + \frac{200\,A_{S,1+\theta}}{\theta(1 + \widetilde A_R/10)}\right).
  $$
  *In particular, for rectangle half-turns / square quarter-turns ($\widetilde A_R = 10 A_R$) and $\varepsilon < (\kappa/16)^2$ ($L=\log(1/\varepsilon)$),*
  $$
  A_R + A_{S,1+\theta} \ \ge\ \frac{\kappa L}{16\big(10 + 2\log(1 + 200/\theta)\big)} - 1 \ =\ \Omega_\kappa\!\left(\frac{L}{\log(2/\theta)}\right).
  $$

*Proof.*
Reverse to $\Psi = F^{-1} = \psi_N\circ\cdots\circ\psi_1$ (keeping $\mathcal R,\mathcal S\subset\{1,\dots,N\}$ for the reversed indices; note $\psi_j(x,y) = (x, y - g_j(x)\bmod 1)$ preserves area and has the same $\|g'_j\|_{L^{1+\theta}}$). Since each $g_j\in W^{1,1+\theta}(\mathbb T)$ is absolutely continuous on $\mathbb T$, $|g_j(x_a)-g_j(x'_a)| \le \int_{\gamma_a}|g'_j(z)|\,dz$ holds for all $x_a,x'_a\in\mathbb T$ and either arc $\gamma_a$ between them.

Following Steps 2–4 of Theorem 2.1 and Corollary 3.1 verbatim, for every $(u,v)$ off $\mathcal N$:
- the Type R' sum integrates against $\pi$ to at most $\widetilde A_R$;
- the Type S$_\theta$ sum is bounded pointwise by $\widetilde F_S(u) + \widetilde F_S(v)$, where $\widetilde F_S(u) = \sum_{r=0}^{m(u)}\log(1 + 4 Y_\varepsilon(u,r))$ and
  $$
  Y_\varepsilon(u,r) = \max_{0\le k\le K_\varepsilon}\ \max_{\substack{J\in\mathcal D_k\cup\mathcal D'_k \\ x_r(u)\in J}} \frac{1}{|J|}\sum_{j\in I_r(u)\cap\mathcal S} \int_J |g'_j(z)|\,dz.
  $$

Now apply Lemma 5.0(1) to each summand $j\in I_r(u)\cap\mathcal S$: since $x_r(u)\in J$,
$$
Y_\varepsilon(u,r) \ \le\ 2 \sum_{j\in I_r(u)\cap\mathcal S} M_{\mathbb T}(g'_j)\big(x_r(u)\big).
$$
Recall that for each $u\in\mathbb T^2\setminus\mathcal N$, the discrete intervals $I_0(u),\dots,I_{m(u)}(u)$ partition $\{1,\dots,N\}\setminus\{\tau_1(u),\dots,\tau_{m(u)}(u)\}$; since $\mathcal S\cap\mathcal R = \emptyset$, every $j\in\mathcal S$ belongs to a unique $I_r(u)$, and for that $r$ we have $x_r(u) = x(u_j)$ (since $j\in\{\tau_r(u)+1,\dots,\tau_{r+1}(u)-1\}$). Summing over $r=0,\dots,m(u)$ therefore gives, for every $u\in\mathbb T^2\setminus\mathcal N$,
$$
\sum_{r=0}^{m(u)} Y_\varepsilon(u,r) \ \le\ 2 \sum_{j\in\mathcal S} M_{\mathbb T}(g'_j)\big(x(u_j)\big).
$$
Integrating over $u\in\mathbb T^2$ on the segment space $(\mathcal P, d\nu)$ (with $\nu(\mathcal P) = M_R = 1 + \sum_{i\in\mathcal R}|R_i|$), using Tonelli's theorem, area preservation of $u\mapsto u_j$, and Lemma 5.0(3), we obtain
$$
\int_{\mathcal P} Y_\varepsilon(u,r)\,d\nu(u,r) \ \le\ 2\sum_{j\in\mathcal S}\int_{\mathbb T^2} M_{\mathbb T}(g'_j)\big(x(u_j)\big)\,du \ =\ 2\sum_{j\in\mathcal S}\int_{\mathbb T} M_{\mathbb T}(g'_j)(x)\,dx \ \le\ \frac{50}{\theta}\,A_{S,1+\theta}.
$$
Since $t\mapsto\log(1 + 4t)$ is concave on $[0,\infty)$, Jensen's inequality on the probability space $(\mathcal P, d\nu/M_R)$ gives
$$
\int_{\mathbb T^2}\widetilde F_S(u)\,du \ =\ \int_{\mathcal P} \log\big(1 + 4 Y_\varepsilon(u,r)\big)\,d\nu(u,r) \ \le\ M_R \log\!\left(1 + \frac{4}{M_R}\int_{\mathcal P} Y_\varepsilon\,d\nu\right) \ \le\ M_R\log\!\left(1 + \frac{200\,A_{S,1+\theta}}{\theta M_R}\right).
$$
Since both marginals of $\pi$ are $\le\mathrm{Leb}$, combining the Type R' and Type S$_\theta$ bounds yields part (a).

For part (b), apply part (a) to the scale-$\varepsilon$ matching $\pi$ from Step 1 of Theorem 2.1 (mass $> \kappa/8$, $d_\varepsilon(u_0,v_0)=\varepsilon$, $d_\varepsilon(u_N,v_N)\ge\kappa/16$), and use that $x\mapsto x\log(1+C/x)$ is strictly increasing on $(0,\infty)$ (derivative $\log(1+u)-\frac{u}{1+u}>0$ for $u=C/x>0$) together with $M_R \le 1 + \widetilde A_R/10$.
Finally, for $\widetilde A_R = 10 A_R$, set $x := 1 + A_R \ge 1$, $y := A_{S,1+\theta}\ge 0$, and $K := 200/\theta \ge 200$. We claim
$$
x\log\!\left(1 + K\frac{y}{x}\right) \ \le\ \max(x,y)\log(1+K) \ \le\ (x+y)\log(1+K).
$$
Indeed, if $y\le x$ then $1+Ky/x\le 1+K$; if $y>x$, set $t=y/x > 1$ and $h(t) := (1+K)^t - 1 - Kt$: we have $h(1)=0$, $h'(1)=(1+K)\log(1+K)-K > 0$ (since $\log(1+K) > \frac{K}{1+K}$ for $K>0$), and $h''(t)=(1+K)^t(\log(1+K))^2 > 0$, so $h(t)>0$, hence $\log(1+Kt) \le t\log(1+K)$ and $x\log(1+Ky/x)\le y\log(1+K)$. Thus
$$
\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \ \le\ 10 A_R + 2(1 + A_R + A_{S,1+\theta})\log\!\left(1 + \frac{200}{\theta}\right) \ \le\ \left(10 + 2\log\!\left(1+\frac{200}{\theta}\right)\right)(1 + A_R + A_{S,1+\theta}).
$$
For $\varepsilon < (\kappa/16)^2$, $\log\frac{\kappa}{16\varepsilon} > \frac12 L$, completing the proof. $\square$

*Sharpness within the Q1-$\theta$ model and scope (expanded 2026-11-26 11:51 EST per `referee.md` #22):*
- *Sharpness [PROVED]:* Fix $\theta\in(0,1/4]$ and choose $n\ge 8$ as in Proposition 1.1 with $h_0 = n^{-n} \le e^{-2/\theta}$ (so $L_0 := \log(1/h_0) \asymp 1/\theta$ and $n \asymp L_0/\log L_0 \asymp \frac{1}{\theta\log(2/\theta)}$). In the composition $W$ of `refs/sweeping-parallel-bands.tex` with $B=J=n$, keep all rectangle half-turns and square quarter-turns exact ($A_R \le C n$), and replace each of the $N_{\mathrm{sh}} \le 5/h_0$ discontinuous vertical strip translations $T_U(s_j)$ by its smooth $W^{1,1+\theta}(\mathbb T)$ collar approximation of collar width $\mu := h_0^8$ (as in Proposition 1.1, item 2). Each smoothed shear has $\|g'_j\|_{L^{1+\theta}(\mathbb T)} \le 2|s_j|\mu^{-\frac{\theta}{1+\theta}} \le C_1 |s_j|$ (since $\mu^{-\theta} = h_0^{-8\theta} = O(1)$), so $A_{S,1+\theta} \le C_2 n$, while the total exceptional area of all shears is at most $2 N_{\mathrm{sh}}\mu \le 10 h_0^7 < h_0^2 \le \kappa/8$. Hence $F = W^{-1}$ satisfies $|F(A_1)\triangle A_{h_0}| < h_0^2$ (with $A_{h_0}$ being $1/4$-mixed at scale $\varepsilon = 2h_0$) and $A_R + A_{S,1+\theta} \le C_3 n \asymp \frac{\log(1/\varepsilon)}{\log(2/\theta)}$, matching Theorem 5.1 up to absolute constants!
  *(Periodic tiling to larger scales $L \in [1/\theta, \frac{1}{\theta}e^{1/\theta}]$: for any integer $1\le m\le e^{1/\theta}$, compose $m$ stages where stage $q\in\{1,\dots,m\}$ tiles the $B=J=n$ composition periodically at period $h_0^{q-1}$, refining $A_{h_0^{q-1}}$ to $A_{h_0^q}$, with relative shear collar width $\tilde\mu := \frac{\delta h_0}{20 m}$. Periodic rescaling $x\mapsto h_0^{q-1} g(x/h_0^{q-1})$ preserves both $A_R$ and $\|g'\|_{L^{1+\theta}(\mathbb T)}$, while $m^\theta \le e$ keeps $\|g'_j\|_{L^{1+\theta}} \le C_4 |s_j|$ and keeps total exceptional area $\le m\cdot\frac{10\tilde\mu}{h_0} = \frac{\delta}{2} < \delta$, giving $A_R + A_{S,1+\theta} \le C_5 m n \asymp \frac{L}{\log(2/\theta)}$.)*
- *Scope:* Theorem 5.1 and Corollary 5.1b settle the discrete model under the charge $c_i = 10 D_i^2 + |R_i|\log^+\operatorname{Lip}_d(f_i^{-1}|_{R_i})$ on localized moves and $L^{1+\theta}$ on vertical/alternating shears. They do *not* automatically rule out smooth flows whose localized rectangle deformations have small $L^{1+\theta}$ cost but large $\log\operatorname{Lip}_d$, nor hypothetical smooth realizations of rigid turns costing less than $D^2$.

**Corollary 5.1b (Alternating phases of vertical and horizontal $W^{1,1+\theta}$ shears + bi-Lipschitz rectangle maps) [PROVED].** *Let $\kappa\in(0,1/2)$, $0\le\delta\le\kappa/8$, $0<\varepsilon<(\kappa/16)^2$ ($L=\log(1/\varepsilon)$), and $\theta\in(0,1]$. Suppose $F = F_m \circ F_{m-1} \circ \cdots \circ F_1$ consists of $m\ge 1$ phases, where each phase $F_q$ is a finite composition of Type R' bi-Lipschitz rectangle maps ($i\in\mathcal R_q$, cost $\widetilde A_{R,q}$) and Type S$_\theta$ $W^{1,1+\theta}$ shears that are either all vertical or all horizontal within phase $q$ (cost $A_{S,q,1+\theta}$). Put $\widetilde A_R := \sum_{q=1}^m \widetilde A_{R,q}$ and $A_{S,1+\theta} := \sum_{q=1}^m A_{S,q,1+\theta}$. If $|F(A_1)\triangle E|\le\delta$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon$, then*
$$
\frac{\kappa}{16} L \ \le\ \widetilde A_R + 2\left(m + \frac{\widetilde A_R}{10}\right)\log\!\left(1 + \frac{200\,A_{S,1+\theta}}{\theta(m + \widetilde A_R/10)}\right).
$$
*In particular, for rectangle half-turns / square quarter-turns ($\widetilde A_R = 10 A_R$),*
$$
m + A_R + A_{S,1+\theta} \ \ge\ \frac{\kappa L}{16\big(10 + 2\log(1 + 200/\theta)\big)}.
$$

*Proof.* By $(x,y)\leftrightarrow(y,x)$ symmetry (which preserves torus distance $d$, axis-parallel rectangles, and $\operatorname{Lip}_d$), Theorem 5.1(a) applies verbatim to horizontal-shear phases as well as vertical-shear phases. Let $\Psi_q := F_q^{-1}$ so $\Psi := F^{-1} = \Psi_1\circ\cdots\circ\Psi_m$, and let $\pi$ be the scale-$\varepsilon$ matching from Step 1 of Theorem 2.1 (discarding the measure-zero union $\mathcal N$ of all preimages of $\partial R_i$ across all phases). Telescoping $\log\frac{d_\varepsilon(\Psi u,\Psi v)}{d_\varepsilon(u,v)}$ across the $m$ phases and applying Theorem 5.1(a) to each $\Psi_q$ with the area-preserving pushforward of $\pi$ (whose marginals remain $\le\mathrm{Leb}$) gives, with $M_{R,q} := 1 + \sum_{i\in\mathcal R_q}|R_i|$ and $M_R := \sum_{q=1}^m M_{R,q} = m + \sum_{i\in\mathcal R}|R_i| \le m + \widetilde A_R/10$,
$$
\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \ \le\ \sum_{q=1}^m \widetilde A_{R,q} + 2\sum_{q=1}^m M_{R,q}\log\!\left(1 + \frac{200\,A_{S,q,1+\theta}}{\theta M_{R,q}}\right).
$$
By Jensen's inequality for the concave function $t\mapsto\log(1 + \frac{200}{\theta}t)$ with weights $w_q := M_{R,q}/M_R$ ($\sum_{q=1}^m w_q = 1$) and $t_q := A_{S,q,1+\theta}/M_{R,q}$, the second sum is bounded above by $2 M_R\log\big(1 + \frac{200\,A_{S,1+\theta}}{\theta M_R}\big)$. Using monotonicity in $M_R \le m + \widetilde A_R/10$, $\log\frac{\kappa}{16\varepsilon} > \frac12 L$ for $\varepsilon<(\kappa/16)^2$, and the Bernoulli inequality $x\log(1+Ky/x)\le (x+y)\log(1+K)$ from Theorem 5.1 (with $x = m+A_R\ge 1$, $y=A_{S,1+\theta}$, $K=200/\theta$) completes the proof. $\square$

---

### 5.2 Log-Damped Maximal Operator and Meta-Barrier for Arbitrary Radial Kernels [PROVED]

We investigated Jabin's (2010) damping-weight method with $K_\varepsilon(h) = \log\frac{1}{|h|+\varepsilon}$ and general radial kernels $\psi(\log\frac{1}{|h|+\varepsilon})$. This uncovered both a sharp logarithmic maximal inequality and a universal meta-barrier showing that *no* single-time-slice radial-kernel inequality can beat $c^*(1+\theta)\gtrsim\theta$.

**Proposition 5.2 (Log-damped maximal bound and radial-kernel meta-barrier).**
1. *(Log-damped maximal operator)* *For $g\in L^{1+\theta}(\mathbb T^2)$ ($\theta\in(0,1]$, extended $\mathbb Z^2$-periodically to $\mathbb R^2$), define*
   $$
   M^{\log} g(x) := \sup_{0 < r \le 1/4} \frac{1}{\log(1/r)} \fint_{B_r(x)} |g(z)|\,dz.
   $$
   *Then*
   $$
   \|M^{\log} g\|_{L^1(\mathbb T^2)} \ \le\ 1100\,\log\!\left(\frac{2}{\theta}\right) \|g\|_{L^{1+\theta}(\mathbb T^2)}.
   $$
2. *(Meta-barrier for arbitrary radial kernels)* *Let $\psi:[0,\infty)\to[0,\infty)$ be any $C^1$ strictly increasing function with $\psi(0)=0$. Suppose a single-time-slice inequality holds of the form:*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} \psi'\!\left(\log\frac{1}{d(x,y)+\varepsilon}\right) \frac{\big(b(x)-b(y)\big)\cdot(x-y)}{d(x,y)\big(d(x,y)+\varepsilon\big)}\,d\pi(x,y) \ \le\ C(\theta,\varepsilon)\,\|D_x b\|_{L^{1+\theta}(\mathbb T^2)}
   $$
   *for every smooth divergence-free $b$ on $\mathbb T^2$ and every positive measure $\pi$ supported on $\{d(x,y)<1/4\}$ with both marginals $\le\mathrm{Leb}$. Then for every $\theta\in(0,1/16]$ and every $\varepsilon\in(0,1/16]$ with $L=\log(1/\varepsilon)$,*
   $$
   C(\theta,\varepsilon) \ \ge\ \frac{1}{160}\Big(\psi\!\big(\min(L,1/\theta)-\log 2\big) - \psi(\log(4\sqrt{2}))\Big).
   $$
   *In particular, at $\varepsilon = e^{-1/\theta}$ ($L=1/\theta\ge 16$), whenever $\psi(L-\log 2)\ge 2\psi(\log(4\sqrt{2}))$, we have $C(\theta,\varepsilon)\ge \frac{1}{320}\psi(L-\log 2)$, so any mixing bound $\mathcal A_{1+\theta}(b) \ge \frac{c\psi(L-\log 2)}{C(\theta,\varepsilon)}$ derived by integrating this inequality in time yields at most $\frac{c\psi(L-\log 2)}{C(\theta,\varepsilon)} \le 320\,c = 320\,c\,\theta L$ at $L=1/\theta$ (hence cannot beat $c^*(1+\theta)\gtrsim\theta$). (Note: this covers single-time-slice bounds with a fixed pairing $\pi$; time-integrated maximal bounds are ruled out separately by Barrier 1.)*

*Proof.*
**Part 1.** Normalize $\|g\|_{L^{1+\theta}(\mathbb T^2)}=1$ (trivial if $g=0$). Let $M_{1/4}g(x) := \sup_{0<r\le 1/4}\fint_{B_r(x)}|g(z)|\,dz$.
- *Pointwise inclusion:* Fix $\lambda \ge e^4$ and $x\in\mathbb T^2$ with $M^{\log}g(x) > \lambda$. Choose $r\in(0,1/4]$ with $\fint_{B_r(x)}|g| > \lambda\log(1/r)$. Since $r\le 1/4$, $B_r(x)$ lies inside a unit square of side $1$, so by Hölder's inequality and $\mathbb Z^2$-periodicity,
  $$
  \lambda < \lambda\log(1/r) < \fint_{B_r(x)}|g| \le (\pi r^2)^{-\frac{1}{1+\theta}}\|g\|_{L^{1+\theta}(\mathbb T^2)} = (\pi r^2)^{-\frac{1}{1+\theta}}
  $$
  (using $\log(1/r)\ge\log 4 > 1$). Hence $\pi r^2 < \lambda^{-(1+\theta)}$, so $r < \pi^{-1/2}\lambda^{-\frac{1+\theta}{2}} < \lambda^{-1/2}$, giving $\log(1/r) > \frac12\log\lambda$ and therefore $M_{1/4}g(x) > \frac12\lambda\log\lambda$.
- *Weak-$(1+\theta,1+\theta)$ bound with explicit constant:* For any $t>0$ and compact $K\subset [0,1)^2\cap\{M_{1/4}g > t\}$, each $x\in K$ has $r_x\in(0,1/4]$ with $|B_{r_x}| < t^{-(1+\theta)}\int_{B_{r_x}(x)}|g|^{1+\theta}$ (by Hölder). By the 2D Vitali covering lemma (5-fold dilates, area factor $25$), finitely many pairwise disjoint balls $B_{r_{x_q}}(x_q) \subset [-1/4,5/4]^2$ satisfy $K\subset\bigcup_q 5 B_{r_{x_q}}(x_q)$. Every point of $\mathbb T^2$ has at most $2\times 2 = 4$ lifts in $[-1/4,5/4]^2$ (side length $3/2 < 2$), so
  $$
  |K| \le 25\sum_q |B_{r_{x_q}}| \le \frac{25}{t^{1+\theta}}\int_{[-1/4,5/4]^2}|g|^{1+\theta} \le \frac{100}{t^{1+\theta}}\|g\|_{L^{1+\theta}(\mathbb T^2)}^{1+\theta} = \frac{100}{t^{1+\theta}}.
  $$
- *Layer-cake integration:* Splitting at $\lambda = e^4$ and substituting $u = \log\lambda$ ($2^{1+\theta}\le 4$),
  $$
  \int_{\mathbb T^2} M^{\log}g(x)\,dx \le e^4 + \int_{e^4}^\infty \frac{100\cdot 2^{1+\theta}}{(\lambda\log\lambda)^{1+\theta}}\,d\lambda \le e^4 + 400\int_4^\infty \frac{e^{-\theta u}}{u}\,du.
  $$
  If $\theta\ge 1/4$, $\int_4^\infty \frac{e^{-\theta u}}{u}\,du \le \frac14\int_4^\infty e^{-\theta u}\,du \le 1$. If $\theta < 1/4$, splitting at $u=1/\theta$ gives $\int_4^{1/\theta}\frac{du}{u} + \theta\int_{1/\theta}^\infty e^{-\theta u}\,du = \log\frac{1}{4\theta} + e^{-1}$. In both cases $\int_4^\infty \frac{e^{-\theta u}}{u}\,du \le \log(2/\theta) + 1$, so $\|M^{\log}g\|_{L^1}\le e^4 + 400 + 400\log(2/\theta) < 1100\log(2/\theta)$ (since $\log(2/\theta)\ge\log 2 > 0.693$).

**Part 2.** Fix $\theta\in(0,1/16]$ and $\varepsilon\in(0,1/16]$, and set $s_0 := \max(\varepsilon, e^{-1/\theta}) \le 1/16$ and $\mu := s_0/4 \le 1/64$. Take the smooth vertical shear $b(x_1,x_2) = (0, \psi_\mu(x_1))$ from Barrier 1 (rising from $0$ to $1$ on $[-\mu,\mu]$ with $0\le \psi'_\mu\le 1/\mu$, returning on $[3/8,5/8]$ with $|\psi'_\mu|\le 8$). Since $\mu \ge \frac14 e^{-1/\theta}$, we have $\mu^{-\frac{\theta}{1+\theta}} \le \mu^{-\theta} \le 4^\theta e \le 4e$, so
$$
\|D_x b\|_{L^{1+\theta}(\mathbb T^2)} \le \left(2\mu\cdot\mu^{-(1+\theta)}\right)^{\frac{1}{1+\theta}} + 16 \le 2\cdot 4e + 16 < 40.
$$
Take the Barrier 2 area-preserving pairing $v(x) = (-x_1, x_2 - 2x_1)$ on $x\in[\mu, 1/16]\times\mathbb T$ ($d(x,v) = 2\sqrt{2}x_1 < 1/4$, $b(x)-b(v)=(0,1)$, $(b(x)-b(v))\cdot(x-v) = 2x_1$). Substituting $s = \log\frac{1}{2\sqrt{2}x_1 + \varepsilon}$ ($ds = -\frac{2\sqrt{2}}{2\sqrt{2}x_1+\varepsilon}\,dx_1$),
$$
\iint \psi'\!\left(\log\frac{1}{d+\varepsilon}\right)\frac{(b(x)-b(v))\cdot(x-v)}{d(d+\varepsilon)}\,d\pi = \int_\mu^{1/16}\psi'\!\left(\log\frac{1}{2\sqrt{2}x_1+\varepsilon}\right)\frac{dx_1}{\sqrt{2}(2\sqrt{2}x_1+\varepsilon)} = \frac14\left[\psi\!\left(\log\frac{1}{2\sqrt{2}\mu+\varepsilon}\right) - \psi\!\left(\log\frac{1}{\frac{\sqrt{2}}{8}+\varepsilon}\right)\right].
$$
Since $\varepsilon \le s_0$ and $\mu = s_0/4$, we have $2\sqrt{2}\mu + \varepsilon \le (1 + \frac{\sqrt{2}}{2})s_0 < 2 s_0$ (so $\log\frac{1}{2\sqrt{2}\mu+\varepsilon} > \log\frac{1}{2s_0} = \min(L,1/\theta)-\log 2$) and $\frac{\sqrt{2}}{8}+\varepsilon \ge \frac{\sqrt{2}}{8}$ (so $\log\frac{1}{\frac{\sqrt{2}}{8}+\varepsilon} \le \log\frac{8}{\sqrt{2}} = \log(4\sqrt{2})$; direction fixed 2026-11-26 11:51 EST per `referee.md` #23). Monotonicity of $\psi$ gives LHS $\ge \frac14\big(\psi(\min(L,1/\theta)-\log 2) - \psi(\log(4\sqrt{2}))\big)$. Dividing by $\|D_x b\|_{L^{1+\theta}} < 40$ proves $C(\theta,\varepsilon)\ge \frac{1}{160}\big(\psi(\min(L,1/\theta)-\log 2)-\psi(\log(4\sqrt{2}))\big)$, and at $\varepsilon=e^{-1/\theta}$ when $\psi(L-\log 2)\ge 2\psi(\log(4\sqrt{2}))$ this exceeds $\frac{1}{320}\psi(L-\log 2)$. $\square$

*(Remark [HEURISTIC, relabelled 2026-11-26 11:51 EST per `referee.md` #23]: Combining Part 1 with Jabin's damping weight $w(t,u)=\exp(-\lambda\int_0^t M^{\log}D_x b(s,X_s u)\,ds)$ and $K_\varepsilon(h)=\log\frac{1}{|h|+\varepsilon}$ heuristically yields $\mathcal A_{1+\theta}(b)\gtrsim \frac{\log L}{\log(2/\theta)}$ — illustrating Part 2 at $\psi(s)=\log s$: the gain from $1/\theta$ to $\log(2/\theta)$ in the maximal operator is offset by dropping $L$ to $\log L$, which never beats $\max(\theta L,1)$.)*

---

### 5.3 Barrier 5: Symmetrized Cooperman Energy $E_{\mathrm{sym}}$ Also Loses $1/\theta$ [PROVED]

**Proposition 5.3 (Barrier 5 for symmetrized Cooperman energy).** *Define $E_{\mathrm{sym}}(F) := \int_{\mathbb T^2}\log\frac{1}{\operatorname{dist}(x,\partial F)}\,dx$ and $F_0 := [0,1/2)\times\mathbb T$. There exist absolute constants $C_0, c_1 > 0$ such that for every $\theta\in(0, 1/64]$, there exists a smooth divergence-free velocity field $b$ on $[0,1]\times\mathbb T^2$ with $|D_x b|\le C_0$ pointwise everywhere, whose flow $X_t$ satisfies*
$$
\frac{E_{\mathrm{sym}}(X_1(F_0)) - E_{\mathrm{sym}}(F_0)}{\mathcal A_{1+\theta}(b)} \ \ge\ \frac{c_1}{\theta}.
$$

*Proof.* Set $M := \lceil \frac12 e^{1/\theta}\rceil$ and $\ell := \frac{1}{2M}$, so $\frac12 e^{-1/\theta} \le \ell \le e^{-1/\theta} \le e^{-64}$. Tile the vertical strip $[\frac12-\ell, \frac12+\ell)\times\mathbb T$ by $M$ disjoint squares $Q_k := [\frac12-\ell, \frac12+\ell)\times[2k\ell, 2(k+1)\ell)$ ($k=0,\dots,M-1$) of side $2\ell$.

On the reference square $(-1,1)^2$, take the smooth quarter-turn Hamiltonian $H(z)=\frac12\|z\|_{2q}^2$ of `refs/sweeping-parallel-bands.tex` Lemma 4 with fixed $q=10$, and choose a fixed cutoff $\chi\in C_c^\infty(0,1/2)$ with $0\le\chi\le 1$ and $\chi\equiv 1$ on $[1/8, 3/8]$. Let $w = \frac{2|G|}{4}\chi(H)\nabla^\perp H$ (running for a quarter period in time $1$), which is smooth, divergence-free, compactly supported in $(-1,1)^2$, and satisfies $|Dw|\le C_0$ for an absolute constant $C_0$. Transport $w$ affinely onto each square $Q_k$ simultaneously for $t\in[0,1]$ (preserving $|D_x b|\le C_0$ since each $Q_k$ is a square!). Since $b$ is supported in $\bigcup_{k=0}^{M-1} Q_k$ of total area $M(2\ell)^2 = 2\ell$, we have
$$
\mathcal A_{1+\theta}(b) \ \le\ C_0 (2\ell)^{\frac{1}{1+\theta}}.
$$

To lower-bound $E_{\mathrm{sym}}(X_1(F_0)) - E_{\mathrm{sym}}(F_0)$:
1. *Exact interior rotated points:* On $(-1,1)^2$, $F_0$ corresponds to $\{z_1<0\}$ and $F_0^c$ to $\{z_1>0\}$. Under the counterclockwise quarter-turn $(z_1,z_2)\mapsto(-z_2,z_1)$, the point $q_w = (1/4, 3/4)\in F_0^c$ maps to $p_w = (-3/4, 1/4)$, and $q_b = (-1/4, -3/4)\in F_0$ maps to $p_b = (3/4, -1/4)$. For $q=10$, $H(q_w)=H(q_b)=\frac12\big((1/4)^{20}+(3/4)^{20}\big)^{1/10} \in [0.28, 0.29] \subset [1/8, 3/8]$, where $\chi\equiv 1$. Hence the time-one flow maps $q_w\mapsto p_w$ and $q_b\mapsto p_b$ exactly. Scaling to $Q_k$, the open complement $X_1(F_0^c)$ contains the point $p_w^{(k)} = (\frac12 - \frac34\ell, (2k+1)\ell + \frac14\ell)$, and the interior of $X_1(F_0)$ contains $p_b^{(k)} = (\frac12 + \frac34\ell, (2k+1)\ell - \frac14\ell)$.
2. *No loss on $[0,1/4)\cup(3/4,1)$:* Outside $[\frac12-\ell,\frac12+\ell]$, $X_1=\mathrm{id}$, so the line $\{x_1=0\}\subset\partial X_1(F_0)$. For $x_1\in[0,1/4)\cup(3/4,1)$, $\operatorname{dist}(x,\partial X_1(F_0))\le\min(x_1,1-x_1)=\operatorname{dist}(x,\partial F_0)$, giving nonnegative contribution to $\Delta E_{\mathrm{sym}}$.
3. *Gain on $[1/4, 1/2-5\ell]\cup[1/2+5\ell, 3/4]$:* Take $x=(x_1,x_2)$ with $s := \frac12 - x_1 \in [5\ell, 1/4]$, and pick $k$ with $x_2\in[2k\ell, 2(k+1)\ell)$. Then $x$ lies in the interior of $X_1(F_0)$ while $p_w^{(k)}\in X_1(F_0^c)$, so the straight segment from $x$ to $p_w^{(k)}$ meets $\partial X_1(F_0)$. Since $|x_2 - ((2k+1)\ell+\frac14\ell)|\le \frac54\ell$,
   $$
   \operatorname{dist}(x,\partial X_1(F_0))^2 \le \left(s - \frac34\ell\right)^2 + \left(\frac54\ell\right)^2 = s^2 - \frac32\ell s + \frac{34}{16}\ell^2 \le s^2 - \ell s = s^2\left(1-\frac{\ell}{s}\right)
   $$
   (using $\frac{34}{16}\ell^2 = 2.125\ell^2 < 2.5\ell^2 \le \frac12\ell s$ for $s\ge 5\ell$). Hence $\log\frac{\operatorname{dist}(x,\partial F_0)}{\operatorname{dist}(x,\partial X_1(F_0))} \ge \frac12\log\frac{1}{1-\ell/s} \ge \frac{\ell}{2s}$. By symmetry, the same lower bound holds for $s := x_1 - \frac12 \in [5\ell, 1/4]$ using $p_b^{(k)}\in X_1(F_0)$. Integrating over both intervals gives gain at least
   $$
   2\int_{5\ell}^{1/4}\frac{\ell}{2s}\,ds = \ell\log\frac{1}{20\ell}.
   $$
4. *Bounded loss on $[1/2-5\ell, 1/2+5\ell]$:* Before the flow, $\int_{1/2-5\ell}^{1/2+5\ell}\log\frac{1}{|x_1-1/2|}\,dx_1 = 10\ell(\log\frac{1}{5\ell}+1)$. After the flow, every $x\in[\frac12-5\ell,\frac12+5\ell]\times\mathbb T$ lies within distance $\sqrt{(5\ell+\frac34\ell)^2 + (\frac54\ell)^2} < 7\ell$ of both $p_w^{(k)}$ and $p_b^{(k)}$ (for the $k$ with $x_2\in[2k\ell,2(k+1)\ell)$), hence $\operatorname{dist}(x,\partial X_1(F_0)) < 7\ell$ and $\log\frac{1}{\operatorname{dist}(x,\partial X_1(F_0))} > \log\frac{1}{7\ell}$. Thus the loss on this strip is at most $10\ell(\log\frac{7}{5}+1) < 14\ell$.

Combining (2)–(4), since $\ell\le e^{-64}$,
$$
E_{\mathrm{sym}}(X_1(F_0)) - E_{\mathrm{sym}}(F_0) \ \ge\ \ell\log\frac{1}{20\ell} - 14\ell \ >\ \ell\big(\log(1/\ell) - 17\big) \ \ge\ \frac12\ell\log(1/\ell).
$$
Dividing by $\mathcal A_{1+\theta}(b) \le C_0(2\ell)^{\frac{1}{1+\theta}}$ and using $(2\ell)^{\frac{\theta}{1+\theta}} \ge e^{-\frac{1}{1+\theta}} \ge e^{-1}$ and $\log(1/\ell)\ge 1/\theta$ gives
$$
\frac{E_{\mathrm{sym}}(X_1(F_0)) - E_{\mathrm{sym}}(F_0)}{\mathcal A_{1+\theta}(b)} \ \ge\ \frac{(2\ell)^{\frac{\theta}{1+\theta}}\log(1/\ell)}{4 C_0} \ \ge\ \frac{1}{4 e C_0\,\theta}. \qquad \square
$$

---

### 5.4 Quadtree-Blob Strip Exchange: Asymptotically Beating $\Omega(d)$ for $d \gg \ell$ [PROVED + NUMERICAL VERIFICATION]

*(Framing refined 2026-11-26 12:02 EST per `referee.md` #29.)* The withdrawn argument in §4.1 claimed that exchanging two vertical strips $R_0 = [0,\ell)\times\mathbb T$ and $P_0 = [d,d+\ell)\times\mathbb T$ at distance $d$ must cost at least $2d$. We refute that $\Omega(d)$ bound asymptotically as $\ell/d \to 0$: even using *only* axis-parallel rectangle half-turns (hence also smooth divergence-free flows of $L^1$ cost at most $C$ times as much, by Lemma 4 of `refs/sweeping-parallel-bands.tex`, up to arbitrarily small exceptional area), the exact strip exchange costs at most $108\sqrt{d\ell} = o(d)$ once $\ell/d < 108^{-2}$. *(Note: in `refs/sweeping-parallel-bands.tex`, exchanges have $d\asymp\ell$, where Proposition 5.4 gives $O(\ell)$ — the same order as row-wise half-turns — so this does not reduce the cost of $W$ and leaves open whether general smooth flows must pay $\gtrsim\ell$ when $d\asymp\ell$.)*

**Proposition 5.4 (Quadtree-Blob Strip Exchange).** *Let $\ell = 2^{-a}$ and $d = 2^{-b}$ with integers $2 \le b < a$ (so $2\ell \le d \le 1/4$). Let $E : \mathbb T^2 \to \mathbb T^2$ be the exact strip exchange mapping $(x,y)\mapsto (x+d,y)$ on $R_0 = [0,\ell)\times\mathbb T$, $(x,y)\mapsto (x-d,y)$ on $P_0 = [d,d+\ell)\times\mathbb T$, and $(x,y)\mapsto (x,y)$ on $\mathbb T^2\setminus(R_0\cup P_0)$. Then:*
1. *(Upper bound)* *$E$ can be realized (up to boundaries of measure zero) as a finite composition of axis-parallel rectangle half-turns with total cost $\sum D(R_i)^2 \le 108\sqrt{d\ell}$.*
2. *(Lower bound)* *Every finite composition of axis-parallel rectangle half-turns realizing $E$ a.e. has total cost $\sum D(R_i)^2 \ge \frac{1}{10}\,\ell\big(\log\frac{d}{2\ell} + 1\big)$.*

*Proof.*
**Part 1 (Upper bound).**
*Elementary square swaps:* For two adjacent axis-parallel squares $Q_1=[x_1,x_1+s)\times[y_0,y_0+s)$ and $Q_2=[x_1+s,x_1+2s)\times[y_0,y_0+s)$ ($s\le 1/4$), the half-turn of $[x_1,x_1+2s)\times[y_0,y_0+s)$ followed by half-turns of $Q_1$ and $Q_2$ swaps $Q_1\leftrightarrow Q_2$ by pure translation $\pm(s,0)$, fixing $\mathbb T^2\setminus(Q_1\cup Q_2)$ pointwise, at cost $(2s)^2 + s^2 + s^2 = 6s^2$. For two squares on the same row at distance $m s \le 1/2$ ($m\ge 1$), applying $m$ adjacent swaps right-to-left (walking $Q_1$ to $Q_2$) followed by $m-1$ adjacent swaps back (walking $Q_2$ to $Q_1$ and restoring all $m-1$ intermediate squares pointwise) swaps $Q_1\leftrightarrow Q_2$ by translation at cost $(2m-1)\cdot 6s^2 \le 12 s\cdot m s$. The identical vertical construction swaps two squares on the same column at distance $m s$ for cost $\le 12 s\cdot m s$. For two general $s$-grid squares $Q_1=[x_1,x_1+s)\times[y_1,y_1+s)$ and $Q_2=[x_2,x_2+s)\times[y_2,y_2+s)$ with $x_1\ne x_2$ and $y_1\ne y_2$, setting $Q_{\mathrm{mid}}:=[x_2,x_2+s)\times[y_1,y_1+s)$ and composing $\mathrm{Swap}(Q_1,Q_{\mathrm{mid}})\circ\mathrm{Swap}(Q_{\mathrm{mid}},Q_2)\circ\mathrm{Swap}(Q_1,Q_{\mathrm{mid}})$ swaps $Q_1\leftrightarrow Q_2$ by pure translation and fixes $\mathbb T^2\setminus(Q_1\cup Q_2)$ pointwise (restoring $Q_{\mathrm{mid}}$), at cost at most $24 s|x_2-x_1| + 12 s|y_2-y_1|$.

*Quadtree packing $\Pi_0$:* Set $K := \lfloor (a-b)/2 \rfloor \ge 0$, $s := 2^K \ell$, and $H := 4^K \ell$. Note that $H\in\{d/2, d\}$ divides $1$, $s = \sqrt{H\ell} \le \sqrt{d\ell} < d$ (since $d\ge 2\ell$), and $s$ divides $d$ (since $K\le a-b$). Partition $[0,s)\times\mathbb T$ into $1/H$ horizontal bands $B_r := [0,s)\times[rH, (r+1)H)$ ($r=0,\dots,1/H-1$). Within each band $B_r$, we construct a composition $\Pi_{0,r}$ of rectangle half-turns supported in $B_r$ mapping $[0,\ell)\times[rH,(r+1)H)$ bijectively onto the bottom square $S_{0,r} := [0,s)\times[rH, rH+s)$ by induction on $k=0,1,\dots,K$ so that after step $k$ the strip occupies the $4^{K-k}$ squares of side $s_k := 2^k\ell$:
$$
U_k := \bigcup_{q=0}^{4^{K-k}-1} [0, s_k) \times [rH + q\cdot 4^k\ell,\ rH + q\cdot 4^k\ell + s_k).
$$
For $k=0$, $U_0 = [0,\ell)\times[rH,(r+1)H)$; for $k=K$, $U_K = S_{0,r}$. For each $k\in\{0,\dots,K-1\}$, group the $4^{K-k}$ squares into $4^{K-k-1}$ groups of $4$ consecutive squares starting at $y_p := rH + p\cdot 4^{k+1}\ell$:
- If $k=0$ ($s_0=\ell$): the first two squares $[0,\ell)\times[y_p,y_p+\ell)$ and $[0,\ell)\times[y_p+\ell,y_p+2\ell)$ are already in place; swap $[0,\ell)\times[y_p+2\ell,y_p+3\ell)\leftrightarrow[\ell,2\ell)\times[y_p,y_p+\ell)$ and $[0,\ell)\times[y_p+3\ell,y_p+4\ell)\leftrightarrow[\ell,2\ell)\times[y_p+\ell,y_p+2\ell)$. Each L-swap has $|x_2-x_1|=\ell, |y_2-y_1|=2\ell$, costing at most $48\ell^2$; total per group $\le 96\ell^2$.
- If $k\ge 1$: since $2s_k = 2^{k+1}\ell \le 4^k\ell$, the target squares $B_1=[s_k,2s_k)\times[y_p,y_p+s_k)$, $B_2=[0,s_k)\times[y_p+s_k,y_p+2s_k)$, and $B_3=[s_k,2s_k)\times[y_p+s_k,y_p+2s_k)$ lie strictly below $y_p+4^k\ell$ and are pairwise disjoint from the source squares $A_m = [0,s_k)\times[y_p+m\cdot 4^k\ell, y_p+m\cdot 4^k\ell+s_k)$ ($m=1,2,3$). Swapping $A_1\leftrightarrow B_1$ (cost $\le 24 s_k^2 + 12 s_k 4^k\ell \le 24 s_k 4^k\ell$), $A_2\leftrightarrow B_2$ (vertical, cost $\le 24 s_k 4^k\ell$), and $A_3\leftrightarrow B_3$ (cost $\le 24 s_k^2 + 36 s_k 4^k\ell \le 48 s_k 4^k\ell$) merges the $4$ squares into $[0,2s_k)\times[y_p,y_p+2s_k)$ at cost $\le 96 s_k 4^k\ell = 96\cdot 8^k\ell^2$ per group.

All swaps stay inside $B_r$. Summing over $4^{K-k-1}$ groups, $k=0,\dots,K-1$, and $1/H$ bands gives the packing map $\Pi_0$ supported in $[0,s)\times\mathbb T$ with
$$
\operatorname{Cost}(\Pi_0) \le \frac{1}{H}\sum_{k=0}^{K-1} 4^{K-k-1}\cdot 96\cdot 8^k\ell^2 = \sum_{k=0}^{K-1} 24\cdot 2^k\ell = 24\ell(2^K-1) < 24 s.
$$
Let $\Pi_d$ be the horizontal translate of $\Pi_0$ by $+d$, supported in $[d,d+s)\times\mathbb T$ (disjoint from $[0,s)\times\mathbb T$ since $s<d$). Let $\mathrm{Swap}(S_0,S_d)$ horizontally translate-swap $S_{0,r}\leftrightarrow S_{d,r} := [d,d+s)\times[rH,rH+s)$ for all $r=0,\dots,1/H-1$, at total cost $\le \frac{1}{H}\cdot 12 s d$. Define
$$
E := \Pi_d^{-1}\circ\Pi_0^{-1}\circ\mathrm{Swap}(S_0,S_d)\circ\Pi_d\circ\Pi_0
$$
(each inverse is the reversed sequence of half-turns, with identical cost). For $z\in R_0$, $\Pi_0(z)\in S_0$, $\Pi_d$ fixes it, $\mathrm{Swap}(S_0,S_d)$ translates it by $+(d,0)$ into $S_d$, $\Pi_d^{-1}$ maps $\Pi_0(z)+(d,0)$ to $z+(d,0)\in P_0$, and $\Pi_0^{-1}$ fixes it. Symmetrically $z\in P_0$ maps to $z-(d,0)\in R_0$. For $z\in([0,s)\times\mathbb T)\setminus R_0$, $\Pi_0(z)\notin S_0$, so $\Pi_d$, $\mathrm{Swap}(S_0,S_d)$, and $\Pi_d^{-1}$ all fix $\Pi_0(z)$, and $\Pi_0^{-1}(\Pi_0(z))=z$; symmetrically every point in $([d,d+s)\times\mathbb T)\setminus P_0$ and outside both strips is fixed pointwise! The total cost is
$$
\operatorname{Cost}(E) \le 4\cdot 24 s + \frac{12 s d}{H} = \left(96 + \frac{12 d}{H}\right) s \le 108\sqrt{d\ell}
$$
(when $H=d$, $s=\sqrt{d\ell}$, factor $108$; when $H=d/2$, $s=\sqrt{d\ell/2}$, factor $120/\sqrt{2} < 85$).

**Part 2 (Lower bound).** Define a bounded-marginal pairing $\pi$ by pairing $(x,y)\in(0,\ell/2)\times\mathbb T$ with $(-x,y)$ and $(\ell-x,y)\in(\ell/2,\ell)\times\mathbb T$ with $(\ell+x,y)$ (using Lebesgue measure on $(0,\ell/2)\times\mathbb T$). Both marginals are $\le\mathrm{Leb}$, the second marginal is supported in $((-\ell/2,0)\cup(\ell,3\ell/2))\times\mathbb T$ (disjoint from $R_0\cup P_0$ since $2\ell\le d\le 1/4$), and for every pair $d(u,v)=2x$, while $d(Eu,Ev)\in\{d+2x, d-2x\}$, both $\ge d-\ell \ge d/2$. By Step 3 of Theorem 2.1,
$$
10\sum D(R_i)^2 \ge \iint \log^+\frac{d(Eu,Ev)}{d(u,v)}\,d\pi \ge 2\int_0^{\ell/2}\log\frac{d}{4x}\,dx = \ell\left(\log\frac{d}{2\ell}+1\right). \qquad \square
$$

*Numerical verification (`scripts/quadtree_exchange_test.py`):* Tested on dyadic grids up to $128\times 128$ ($\ell=2^{-a}, d=2^{-b}$ for $(a,b)\in\{(3,2),(4,2),(5,2),(6,2),(7,2),(7,3)\}$); every run produced **0 pixel errors** across the entire torus, with exact ratios $\operatorname{Cost}(E)/\sqrt{d\ell} \in [12.73, 57.00] < 108$.

---

### 5.5 Five Gradient-Spreading Attempts on `sweeping-parallel-bands` — All Hitting $\frac{1}{\log(1/\theta)}$ [HEURISTIC / COST-MODEL RECORD]

Before proving Theorem 5.1, we tested five genuinely different ways to spread the spatial support of the gradient in `sweeping-parallel-bands` to beat $c^*(1+\theta)\le C/\log(1/\theta)$ (remembering that in $L^1_t L^{1+\theta}_x$, concentrating in *time* is free — only spatial concentration hurts!):
1. **Multi-front sweeps ($M = B/(4H_0)$ parallel fronts per stage, $m$ stages):** Reduces active area of a $(B,K)$-stage from $B^{-K}$ to $\frac14 B^{-(K-1)}$ at identical $L^1$ cost $C(B+K)$, but $m$ cancels in $\frac{B+K}{K\log B}B^{\frac{\theta(K-1)}{1+\theta}} \gtrsim \frac{1}{\log(1/\theta)}$.
2. **$K$-class recursive pipelining ($K$ residue classes mod $K$ per level):** Active spatial area improves dramatically from $B^{-J}$ to $\frac{1}{2}K^{-(J-1)}$ (independent of $B$!), with additive drain recurrence $C(J) = C(J-1) + \frac{1}{2K} = \frac12 + \frac{J-1}{2K}$, total $L^1$ cost $B(1+J/K)+J$. Yet $\frac{B(1+J/K)+J}{J\log B}K^{\theta J}\le\delta$ forces $B\ge e^{1/\delta}$, $J,K\ge \frac{B}{\delta\log B}$, hence $\theta J\log K \ge \theta e^{1/\delta}$, again giving $\delta \gtrsim \frac{1}{\log(1/\theta)}$.
3. **Wide-gap $(M/(M+2))$ pipelining (open $1$ column out of $M+2$ so active fraction per level is $1-\frac{2}{M+2}$):** Active area improves to $\approx e^{-2J/M}$, but exchange cost grows to $M J$, and $\frac{B+MJ}{J\log B}e^{2\theta J/M}\le\delta$ forces $M\le\delta\log B$, $B\ge e^{1/\delta}$, $J\ge\frac{B}{\delta\log B}$, so $\frac{\theta J}{M}\ge \frac{\theta e^{1/\delta}}{\delta^2(\log B)^2}$, again forcing $\delta\gtrsim\frac{1}{\log(1/\theta)}$.
4. **Bressan binary merge-sort unshuffling of $K$ columns into contiguous $L_{\mathrm{blk}}, R_{\mathrm{blk}}$ + wide-gap sweep ($M$ blocks):** Cuts shear cost from $B$ to $B/K$ at unshuffle cost $C J\log(2K)$ and exchange cost $C J M$, with active area $\approx e^{-2J/M}$; the exact same optimization gives $2K\le B^\delta$, $M\le\delta\log B$, $J\ge\frac{2B^{1-\delta}}{\delta\log B}$, still forcing $\delta\gtrsim\frac{1}{\log(1/\theta)}$.
5. **Unbalanced scaling $J = e^{1/\theta^2}$, $B = e^{1/\theta}$ (spending extra $L^{1+\theta}$ shear budget up to $J$):** Even allowing $B a^{-\theta}\le MJ$ with $a=e^{-2J/M}$ and $B = e^{M/\theta}$ hits the AM-GM impossibility $\frac{M}{\theta} + \frac{2\theta J}{M} \ge 2\sqrt{2J} \gg \log(MJ)$.

Theorem 5.1 now explains *why* every single one of these five attempts hit the exact same $\frac{1}{\log(1/\theta)}$ wall: within the discrete-model charge $10 D_i^2 + |R_i|\log^+\operatorname{Lip}_d$ on bi-Lipschitz rectangle moves and $L^{1+\theta}$ on vertical shears, $\frac{L}{\log(2/\theta)}$ is a **rigorous lower bound**.

---

### 5.6 Dated Referee Corrections Log (updated 2026-11-26 12:02 EST, responding to `referee.md` Entries 1–4)

| Referee Item | Section | Action Taken |
|---|---|---|
| #1 (Thm 2.1) | §2.2 | Added reusable mixing-free inequality remark (`h<1/128` already fixed earlier). |
| #2 (Prop 1.1) | §1.2 | Renamed scaling matrix `L` $\to$ `T`; clarified $n=8$ case in $M\le C_5\varepsilon^{-40}$. |
| #3 (Prop 1.1 rem) | §1.2 | Relabelled remark explicitly as `[HEURISTIC]` for the stated realization. |
| #5 (Prop 1.2) | §1.3 | Fixed $\tilde X_t$ generator to $\hat b(t,z)=b(t,z+c(t))-\bar v(t)$; clarified periodic-lift Euclidean balls in $M_{\varepsilon,2}$. |
| #6 ($L\log L$ rem) | §1.3 | Added full Luxemburg-norm conversion ($\|M_{\varepsilon,2}g\|_{L^1}\le 785\|g\|_{L^\Phi}$); cited CdL Rem. 2.4 / Koch. |
| #7–#8 (Lem 2.2, Thm 2.3) | §2.3 | Cited Coifman–Rochberg; noted $\phi<\infty$ everywhere; defined $u_k$ explicitly in Thm 2.3; marked $\sqrt{L}$ comment heuristic. |
| #9 (§1.4, §2.4) | §1.4, §2.4 | Fixed strip-translation constant to $4\int_0^{w/2}$; fixed $w=1-t$; noted $W_\Sigma$ sharpness of $\log K_\varepsilon$; copied `scripts/sim_spb2.c` into repo and stated grid size + discrete metric. |
| #10 (Cor 3.1) | §3.1 | Renamed to discrete compositions; fixed $\operatorname{Lip}_d$ to torus distance restricted to $R_i$. |
| #11 (Prop 3.2) | §3.2 | Restricted to $r\ge 2\varepsilon$ and centered ball at $X_t(x)$. |
| #13 (Prop 3.3) | §3.2 | **Fixed sign error:** changed $b=(0,+g(x_1))$ to $b=(0,-g(x_1))$; added 2-line proof of $Q_\varepsilon\ge c_\kappa L$; marked remark heuristic. |
| #14 (Barrier 4) | §3.2 | Spelled out $W_{\varepsilon,a}(A_1)$ lower bound and $W_{\varepsilon,a}(A_h)$ upper bound explicitly. |
| #15 (§3.3) | §3.3 | Relabelled from `[PROVED LIMITATION]` to `[HEURISTIC / FAILED ATTEMPT]`. |
| #16, #25 (Prop 3.4) | §3.4 | Restricted display to $\varepsilon<1/64$, covered $[64^{-2},1/4)$ via Prop. 1.2 Step 1 and smooth periodic shear $b=(0,\frac{1}{20}\sin(2\pi x_1))$ (replacing non-periodic linear shear); cited Props. 1.1+3.4 for $\Phi^*\ge c\log(2/\theta)$; proved test item 2 rigorously. |
| #17–#18 (Prop 4.1) | §4.1, §5.4 | **Withdrew false cat-map claim**; corrected Baker TV to $2^B/5$; kept Baker identity as `[PROVED]` and downgraded $O(B)$ realization cost, dichotomy, and strip-exchange lower bound to `[HEURISTIC / OPEN]` — and proved Prop. 5.4 ($\le 108\sqrt{d\ell}$ for $d\gg\ell$). |
| #19, #26 (§4.2) | §4.2 | Relabelled Items 1–3 as `[HEURISTIC / COST-MODEL COMPUTATION]`; made Lipschitz+rectangle bound explicit ($\frac{\kappa}{16}L\le 10A_R+A_\infty$). |
| #22 (Thm 5.1) | §5.1, §5.7, §6.3 | Added explicit sharpness proof within Q1-$\theta$; qualified scope to discrete-model charge on localized moves; proved Prop. 6.3 ($\mathcal A_1(b|_R)\ge \frac18 D(R)^2$ for smooth localized half-turns). |
| #23 (Prop 5.2) | §5.2 | **Fixed wrong-direction bound:** replaced $\psi(\log 4)$ by $\psi(\log(4\sqrt{2}))$; relabelled Jabin-weight remark `[HEURISTIC]`; clarified single-time-slice scope. |
| #29 (Prop 5.4) | §5.4 | Refined framing to state asymptotic regime $\ell/d < 108^{-2}$, distinguish $d\gg\ell$ from $d\asymp\ell$, and state "$C$ times" for smooth flows. |

---

### 5.7 Summary of Current Status (2026-11-26 11:51 EST)

| Question | Status | Result |
|---|---|---|
| Brief Item 1 ($c^*(p)\le C/\log\frac{1}{p-1}$) | **PROVED** (Prop. 1.1) | Verified via `stronger-gradient-norms.md` + Hölder + Jensen (referee: Correct). |
| Brief Item 3 ($c^*(p)\gtrsim p-1$, $\max((p-1)L,1)$) | **PROVED** (Prop. 1.2) | Fixed-scale $J(t)$ + mollification + $M_{\varepsilon,2}$ gives exact $\max(\min(p-1,1)L, 1)$ + $L\log L$ Luxemburg bound (referee: Correct). |
| **Q1** (Discrete model: rect turns + vertical shears, $L^1$) | **SOLVED IN MODEL** (Thm. 2.1, Cor. 3.1) | Sharp lower bound $A_R + A_S \ge c_\kappa L/\log L$ (referee: Correct). |
| **Q1-$\theta$** (Bi-Lip rect maps in $L^1$ + vertical/alternating shears in $L^{1+\theta}$) | **SOLVED SHARPLY IN MODEL** (Thm. 5.1, Cor. 5.1b) | Sharp lower bound $A_R + A_{S,1+\theta} \ge \frac{c_\kappa L}{\log(2/\theta)} - 1$ (referee: Correct) and $m+A_R+A_{S,1+\theta}\ge \frac{c_\kappa L}{\log(2/\theta)}$ for $m$ vertical/horizontal phases; sharp within the model's charge. |
| **Strip exchange cost** (Question from `referee.md` #18) | **PROVED** (Prop. 5.4) | Quadtree-Blob Strip Exchange beats naive $\Omega(d)$ to $\le 108\sqrt{d\ell}$ (0-error verified in `scripts/quadtree_exchange_test.py`), with lower bound $\ge \frac{1}{10}\ell(\log\frac{d}{2\ell}+1)$. |
| **Main Goal / Q2** ($c^*(1+\theta)\gg\theta$ for general flows?) | **OPEN** (sharp reduction + 6 proved barriers) | Proved 6 barriers (Lagrangian $M_{\varepsilon,2}$, directional CdL, Eulerian Bruè–Nguyen $Q_\varepsilon$, Seis $W_{\varepsilon,a}$, symmetrized Cooperman $E_{\mathrm{sym}}$, and Meta-Barrier for all radial kernels $\psi(\log\frac{1}{d+\varepsilon})$); proved $c_2\log(2/\theta)\le\Phi^*(\theta)\le C_2/\theta$. |
| **Main Goal (sharpness) / Q3** ($o(L/\log L)$ or $c^*(1+\theta)\le C\theta$?) | **OPEN** (narrowed tightly) | Within the discrete-model charge on localized moves, Theorem 5.1 + Cor. 5.1b rule out beating $c/\log(2/\theta)$. Any sharpness construction for general smooth flows must escape that model (e.g., localized flows with small $L^{1+\theta}$ cost and large $\log\operatorname{Lip}_d$, or unboundedly many rapid shear-direction switches). |

---

## 6. Further Structural Results Toward the Main Goal: Height-Band Localization, Scale-Invariant Blow-Up, and Localized Turn Lower Bound (2026-11-26 12:01 EST)

Continuing the attack on the Main Goal for general smooth divergence-free flows, we investigated both non-Q1 sharpness constructions (moving high-gradient fronts, simultaneous orthogonal shears, localized exponential amplifiers) and multi-time lower-bound mechanisms (Lagrangian blow-up, Ambrosio compactness, advection-diffusion, and distortion). We record three clean proved structural results and the exact remaining obstruction.

### 6.1 Height-Band Localization of the $1/\theta$ Maximal Budget [PROVED]

**Proposition 6.1 (Height-band localization).** *Let $\theta\in(0,1/4]$ and $g\in L^{1+\theta}(\mathbb T^2)$ with $\|g\|_{L^{1+\theta}(\mathbb T^2)}=1$. Define $M_{1/4}g(x) := \sup_{0<r\le 1/4}\fint_{B_r(x)}|g(z)|\,dz$ (Euclidean balls on the $\mathbb Z^2$-periodic lift of $g$). For any $\delta\in(0,1/2)$ and $K\ge 1$, split $g = g_{\mathrm{low}} + g_{\mathrm{band}} + g_{\mathrm{high}}$ where*
$$
g_{\mathrm{low}} := g\mathbf 1_{\{|g|\le e^{\delta/\theta}\}}, \qquad
g_{\mathrm{band}} := g\mathbf 1_{\{e^{\delta/\theta} < |g| < e^{K/\theta}\}}, \qquad
g_{\mathrm{high}} := g\mathbf 1_{\{|g|\ge e^{K/\theta}\}}.
$$
*Then*
$$
\|M_{1/4} g_{\mathrm{low}}\|_{L^1(\mathbb T^2)} \ \le\ 140 + \frac{200\,\delta}{\theta}, \qquad
\|M_{1/4} g_{\mathrm{high}}\|_{L^1(\mathbb T^2)} \ \le\ \frac{401\,K e^{-K}}{\theta},
$$
*while the remaining band $E := \{e^{\delta/\theta} < |g| < e^{K/\theta}\}$ has measure $|E|\le e^{-\delta/\theta}$.*

*Proof.* First establish the explicit good-$\lambda$ weak-$(1,1)$ bound for $M_{1/4}$: for any $h\in L^1(\mathbb T^2)$ and $\lambda>0$, splitting $|h| = h_1 + h_2$ at $\lambda/2$ gives $\{M_{1/4}h > \lambda\}\subset\{M_{1/4}h_2 > \lambda/2\}$. For any compact $K_0\subset [0,1)^2\cap\{M_{1/4}h_2 > \lambda/2\}$, 2D Vitali covering (5-fold dilates, area factor $25$) produces pairwise disjoint balls $B_{r_q}(x_q)\subset [-1/4,5/4]^2$ (covering $\mathbb T^2$ at most $4$ times) with $|K_0|\le 25\sum_q |B_{r_q}| < \frac{50}{\lambda}\int_{[-1/4,5/4]^2}h_2 \le \frac{200}{\lambda}\int_{\mathbb T^2}|h|\mathbf 1_{\{|h|>\lambda/2\}}$. Layer-cake integration split at any $\lambda_0>0$ yields
$$
\int_{\mathbb T^2} M_{1/4}h(x)\,dx \ \le\ \lambda_0 + 200\int_{\mathbb T^2}|h(z)|\log^+\!\left(\frac{2|h(z)|}{\lambda_0}\right)dz.
$$
1. *Low part:* Taking $h = g_{\mathrm{low}}$ and $\lambda_0 = 1$, using $|g_{\mathrm{low}}|\le e^{\delta/\theta}$ and $\|g_{\mathrm{low}}\|_{L^1}\le\|g\|_{L^{1+\theta}}=1$,
   $$
   \|M_{1/4}g_{\mathrm{low}}\|_{L^1} \le 1 + 200\log\!\big(2 e^{\delta/\theta}\big) = 1 + 200\log 2 + \frac{200\,\delta}{\theta} \le 140 + \frac{200\,\delta}{\theta}.
   $$
2. *High part:* Taking $h = g_{\mathrm{high}}$ and $\lambda_0 = e^{-K}$, put $F(u) := u^{-\theta}(\log(2u) + K)$ for $u\ge e^{K/\theta}$. Its derivative $F'(u) = u^{-\theta-1}\big(1 - \theta(\log(2u)+K)\big)$ is strictly negative on $[e^{K/\theta},\infty)$ because $\theta(\log(2u)+K) > \theta(K/\theta) = K \ge 1$. Hence for all $u\ge e^{K/\theta}$, since $\theta\le 1/4$ and $K\ge 1$ imply $\theta(\log 2 + K) < K$,
   $$
   F(u) \le F(e^{K/\theta}) = e^{-K}\!\left(\frac{K}{\theta} + K + \log 2\right) < \frac{2 K e^{-K}}{\theta}.
   $$
   Multiplying by $u^{1+\theta}$ and integrating over $\{|g|\ge e^{K/\theta}\}$ gives
   $$
   \|M_{1/4}g_{\mathrm{high}}\|_{L^1} \le e^{-K} + 200\cdot\frac{2 K e^{-K}}{\theta}\int_{\mathbb T^2}|g|^{1+\theta}\,dz \le \frac{401\,K e^{-K}}{\theta}.
   $$
Finally, Chebyshev's inequality gives $|E|\le e^{-\delta(1+\theta)/\theta}\le e^{-\delta/\theta}$. $\square$

*Diagnostic consequence:* Any unit-cost flow $\mathcal A_{1+\theta}(b)=1$ attaining $\Phi^*(\theta)\ge c_0/\theta$ must derive almost all of its Crippa–De Lellis maximal budget from the single exponential band $e^{\delta/\theta} < |D_x b(t,x)| < e^{K/\theta}$ of tiny spatial area $\le e^{-\delta/\theta}$.

---

### 6.2 Scale-Invariant Lagrangian Blow-Up Identity [PROVED]

**Proposition 6.2 (Scale-invariant co-moving $W^{1,p}$ bound).** *Let $b$ be a smooth divergence-free velocity field on $[0,1]\times\mathbb T^2$ with flow $X_t$ (lifted $\mathbb Z^2$-periodically to $\mathbb R^2$). For any base point $u\in\mathbb T^2$ and scale $r > 0$, define the co-moving rescaled velocity field on $[0,1]\times\mathbb R^2$:*
$$
B^{(u,r)}(t,y) := \frac{b\big(t, X_t(u) + r y\big) - b\big(t, X_t(u)\big)}{r},
$$
*so that $Y_t^{(u,r)}(z) := \frac{X_t(u+rz)-X_t(u)}{r}$ satisfies $\partial_t Y_t^{(u,r)}(z) = B^{(u,r)}(t, Y_t^{(u,r)}(z))$, $\operatorname{div}_y B^{(u,r)} \equiv 0$, and $B^{(u,r)}(t,0)\equiv 0$. Then for every $r > 0$, every radius $R > 0$, and every $p \ge 1$:*
$$
\int_{\mathbb T^2}\int_0^1 \|D_y B^{(u,r)}(t,\cdot)\|_{L^p(B_R(0))}\,dt\,du \ \le\ (\pi R^2)^{1/p}\,\mathcal A_p(b) \qquad (\text{equality at } p=1),
$$
*and*
$$
\int_{\mathbb T^2}\int_0^1 \|B^{(u,r)}(t,\cdot)\|_{L^p(B_R(0))}\,dt\,du \ \le\ \left(\frac{2\pi}{2+p}\right)^{1/p} R^{1 + 2/p}\,\mathcal A_p(b).
$$

*Proof.* Since $D_y B^{(u,r)}(t,y) = D_x b(t, X_t(u) + r y)$, Jensen's inequality in $u\in\mathbb T^2$ (probability space) followed by Tonelli's theorem and area preservation of $u\mapsto X_t(u) + r y$ gives
$$
\int_{\mathbb T^2}\|D_y B^{(u,r)}(t,\cdot)\|_{L^p(B_R(0))}\,du \le \left(\int_{B_R(0)}\int_{\mathbb T^2}|D_x b(t, X_t(u)+ry)|^p\,du\,dy\right)^{1/p} = (\pi R^2)^{1/p}\|D_x b(t)\|_{L^p(\mathbb T^2)},
$$
with equality at $p=1$; integrating over $t\in[0,1]$ proves the first bound. For the second, by the fundamental theorem of calculus along $[0,y]$, $|B^{(u,r)}(t,y)| \le |y|\int_0^1 |D_x b(t, X_t(u)+sry)|\,ds$. Applying Minkowski's integral inequality in $s\in[0,1]$ on $L^p(\mathbb T^2\times B_R(0))$ (and Jensen in $u$) yields
$$
\int_{\mathbb T^2}\|B^{(u,r)}(t,\cdot)\|_{L^p(B_R(0))}\,du \le \int_0^1 \left(\int_{B_R(0)} |y|^p\int_{\mathbb T^2}|D_x b(t, X_t(u)+sry)|^p\,du\,dy\right)^{1/p} ds = \left(\int_{B_R(0)}|y|^p\,dy\right)^{1/p}\|D_x b(t)\|_{L^p(\mathbb T^2)},
$$
and $\int_{B_R(0)}|y|^p\,dy = 2\pi\int_0^R \rho^{p+1}\,d\rho = \frac{2\pi}{2+p} R^{2+p}$. Integrating over $t\in[0,1]$ completes the proof. $\square$

*(Remark [HEURISTIC / OPEN DIRECTION]: Proposition 6.2 shows that rescaling a unit-cost flow to any scale $r>0$ along a typical Lagrangian trajectory preserves the $L^1_t W^{1,p}_y(B_R)$ norm completely independently of $r$. At the macroscopic scale $r=1$, Ambrosio's compactness/renormalization theorem for $L^\infty_t BV_x$ prevents any unit-cost flow from stretching a positive fraction of pairs from $o(1)$ to $\Omega(1)$ — which already implies $\mathcal A_{1+\theta}(b) \ge \Omega_1(1/\theta) \gg 1 = \theta L$ at the single scale $L = 1/\theta$. The exact remaining bottleneck to upgrading this via unit-cost chunks to $c^*(1+\theta)\gg\theta$ at all scales $L\gg 1/\theta$ is controlling the tail $\pi(\{d(X_1 u, X_1 v) > \Lambda d(u,v)\})$ at exponentially small scales $r\to 0$ with decay faster than $O(1/\Lambda)$, or bounding the multi-scale overlap of $B^{(u,r)}$ without falling back to the single-time maximal operator.)*

---

### 6.3 Exact $L^1$ Lower Bound for Localized Smooth Rectangle Half-Turns [PROVED]

To address the second scope point of `referee.md` #22 (whether a smooth realization of a rigid rectangle half-turn supported inside $R$ can cost less than $D(R)^2$), we record the short Poincaré lower bound.

**Proposition 6.3 (Localized rectangle half-turns cost $\ge \frac18 D(R)^2$).** *Let $R = (x_0, x_0+s_1)\times(y_0, y_0+s_2)\subset\mathbb T^2$ be an injectively embedded open axis-parallel rectangle with $s_1\ge s_2$ ($D(R)=s_1$). Let $b$ be a smooth divergence-free velocity field on $[0,1]\times\mathbb T^2$, compactly supported in $R$ at every $t\in[0,1]$, whose time-one map $X_1$ agrees with the half-turn $H_R$ of $R$ about its center outside a measurable set $E\subset R$ of area $|E|\le\frac18|R|$. Then*
$$
\mathcal A_1(b) \ \ge\ \frac{1}{8}\,D(R)^2.
$$

*Proof.* Set $S := (x_0, x_0 + s_1/4)\times(y_0, y_0+s_2)\subset R$, so $|S|=\frac14|R|$ and $|S\setminus E|\ge \frac18|R|$. Because $b$ vanishes outside $R$, every trajectory starting in $R$ stays in $R$. For each $z=(x,y)\in S\setminus E$, $H_R(z) = (2x_0+s_1-x, 2y_0+s_2-y)$ has first coordinate $\ge x_0 + \frac34 s_1$, so $|X_1(z)-z|\ge \frac12 s_1$. By area preservation of $X_t$,
$$
\frac{1}{16} s_1^2 s_2 = \frac{1}{8}|R|\cdot\frac{s_1}{2} \le \int_{S\setminus E}|X_1(z)-z|\,dz \le \int_0^1\int_R |b(t, X_t(z))|\,dz\,dt = \int_0^1\int_R |b(t,w)|\,dw\,dt.
$$
Since $b(t,x,y)=0$ at $y=y_0$ and $y=y_0+s_2$, averaging the fundamental theorem of calculus from both vertical endpoints gives $|b(t,x,y)|\le\frac12\int_{y_0}^{y_0+s_2}|\partial_y b(t,x,\eta)|\,d\eta$ for every $(x,y)\in R$. Integrating over $y\in(y_0,y_0+s_2)$, $x\in(x_0,x_0+s_1)$, and $t\in[0,1]$ yields
$$
\int_0^1\int_R |b(t,w)|\,dw\,dt \le \frac{s_2}{2}\int_0^1\int_R |\partial_y b(t,w)|\,dw\,dt \le \frac{s_2}{2}\mathcal A_1(b).
$$
Comparing the two inequalities gives $\mathcal A_1(b) \ge \frac{1}{8} s_1^2 = \frac{1}{8} D(R)^2$. $\square$

---

### 6.4 Additional Failed Directions Logged (2026-11-26 12:01 EST) [HEURISTIC]

1. **Moving high-gradient exponential mixer $\Omega(t) = [t, t+w]\times\mathbb T$ ($w=e^{-1/\theta}$, $|D_x b|=B/w$, $\mathcal A_{1+\theta}\le e B$):** Even allowing particles to hop forward to ride inside $\Omega(t)$ for duration $\Delta t\gg w$, the exact Liouville identity $\int_{\mathbb T^2}\log|D_x X_1(u)|\,du \le \int_{\mathbb T^2}\int_0^1 |D_x b(t,X_t u)|\,dt\,du = \mathcal A_1(b) = B$ prevents infinitesimal Jacobian stretching from ever beating $O(L)$.
2. **Simultaneous orthogonal shears $b(t,x)=(\phi(x_2), B\psi_\varepsilon(x_1-t))$ ($\operatorname{div}b=0$, trying to keep a pair riding on opposite sides of the moving wall $x_1=t$):** Pairs can only straddle both the horizontal interface of $\phi$ and the moving vertical wall on initial area $O(\varepsilon)$ (or $O(N\varepsilon)$ with $N$ interfaces costing $2N$ in $L^1$), giving $\mathcal S = O(1)$.
3. **Exponential distortion $\|\log|D_x X_1|\|_{L^{1+\theta}} \le \mathcal A_{1+\theta}(b)$:** Holds with constant $1$, but cannot by itself lower-bound mixing: smoothing any piecewise isometry on collars of width $\mu\to 0$ drives $\|\log|D_x X_1|\|_{L^p}\to 0$ for every finite $p<\infty$.
4. **Advection-diffusion regularization $\partial_t v + b\cdot\nabla v = \nu\Delta v$ with $\int\log(\delta^2+|\nabla v|^2)\,dx$:** Integration by parts yields $+\nu\int\frac{|\nabla w|^2}{(\delta^2+w)^2}\,dx - 2\nu\int\frac{|D^2 v|^2}{\delta^2+w}\,dx$, which has the wrong (positive) sign for $s < 1/2$ in $(\delta^2+w)^s$ (for $s\ge 1/2$ one recovers perimeter, which grows exponentially in $\|D_x b\|_{L^\infty}$).
5. **Anisotropic alternating vertical + horizontal shears at $p=1$ (Model Problem M1):** Even with $M_1, M_2$ teeth of periods $w_1,w_2$ and amplitudes $s_1,s_2$ at total $L^1$ cost $1$, the area-weighted log-stretch satisfies $\mathcal S \le \frac14\sqrt{M_1 w_1 M_2 w_2}\sqrt{\frac{w_1 w_2}{s_1 s_2}}\log\frac{s_1 s_2}{w_1 w_2} \le \frac{1}{2e} = O(1)$.

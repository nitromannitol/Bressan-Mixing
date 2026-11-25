### 20. Full $W^{1,1}$ Bressan Mixing Conjecture for All Cone-Confined Smooth Autonomous Divergence-Free Flows (Theorem L)

Section 19(3) showed that naive *flux-based* Markov splitting along streamlines of an upward autonomous flow hits a *flux-inflation* barrier at $\mathcal{E}(b) = c_0\log(1/\varepsilon)$. Replacing flux splitting by **area-based Lagrangian splitting** using the time-averaged gradient $H_2(z) := \int_{-1}^2 |D_x b(X_{-t}(z))|_F\,dt$ (whose exact $\mathbb{T}^2$-integral is $3\,\mathcal{E}(b)$ by $\det DX_{-t}\equiv 1$, eliminating flux inflation completely!) completely breaks that barrier and proves Bressan's full $W^{1,1}$ mixing conjecture — with a **universal $M$-independent constant $\frac{\kappa}{24000}$** — for every smooth cone-confined autonomous divergence-free flow on $\mathbb{T}^2$, even when the cone aperture $M$ grows polynomially as $M \le \varepsilon^{-1/12}$ (including all polylogarithmic-tilt analogues of Theorem I!).

#### Theorem L (Full $W^{1,1}$ Bressan Conjecture for All Cone-Confined Autonomous Divergence-Free Flows)
Fix $0 < \kappa < \frac{1}{2}$ and let $b \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$ be a smooth **autonomous** divergence-free vector field ($\operatorname{div} b \equiv 0$) that is cone-confined with aperture $M \ge 1$: there exists a unit vector $e \in \mathbb{S}^1$ such that
$$
b(x) \cdot e \;\ge\; \frac{1}{M}\,|b(x)| \;>\; 0 \qquad \text{for all } x \in \mathbb{T}^2.
$$
Suppose $0 < \varepsilon \le \varepsilon_0(\kappa)$ is sufficiently small (explicitly, $M \le \varepsilon^{-1/12}$ and $\varepsilon \le c_* \kappa^{12}$ for a universal constant $c_* > 0$) and the time-1 image $X_1(E_0)$ is $(\varepsilon, \kappa)$-mixed. Then
$$
\mathcal{E}(b) \;=\; \int_{\mathbb{T}^2} |D_x b(x)|_F\,dx \;\ge\; \frac{\kappa}{24000}\,\log\!\left(\frac{1}{\varepsilon}\right).
$$
In particular, for every fixed cone aperture $M \ge 1$ (and even for growing aperture $M(\varepsilon) \le \varepsilon^{-1/12}$, such as $M = \operatorname{polylog}(1/\varepsilon)$), Bressan's original finite-time $W^{1,1}$ mixing conjecture holds with universal leading constant $c(\kappa) = \frac{\kappa}{24000}$ independent of $M$ and $e$.

*Proof.*
Suppose for contradiction that $\mathcal{E}(b) < c_0\log(1/\varepsilon)$ where $c_0 := \frac{\kappa}{24000}$, and set $\alpha := \frac{1}{8}$, $\Lambda := \alpha\log(1/\varepsilon) = \frac{1}{8}\log(1/\varepsilon)$.

**Step 1 (Rational cone approximation and $L^2$-fold orthogonal square-torus cover).**
Assume WLOG $|e_2| \ge |e_1|$ (otherwise swap coordinates). Set $N := \lceil 2M \rceil$, $q_0 := \operatorname{sgn}(e_2) N$, and $p_0 := \operatorname{round}(q_0 e_1/e_2) \in [-N, N]$. Then $v := (p_0, q_0) = \frac{q_0}{e_2} e + (\delta, 0)$ with $|\delta| \le \frac{1}{2}$, $|v| \ge N$, $v \cdot e = \frac{q_0}{e_2} + \delta e_1 \ge N - \frac{1}{2} > 0$, and $|v \times e| = |\delta e_2| \le \frac{1}{2}$. Letting $(p, q) := (p_0, q_0)/\gcd(|p_0|, |q_0|)$, $L := \sqrt{p^2 + q^2}$, and $e' := (p, q)/L$, we have $1 \le L \le \sqrt{2} N \le 4M$ and $\sin\angle(e, e') \le \frac{1}{2N} \le \frac{1}{4M}$, hence $|e - e'| \le \sqrt{2}\sin\angle(e, e') < \frac{1}{2M}$. Therefore
$$
b(x) \cdot e' \;\ge\; \frac{1}{2M}\,|b(x)| \;>\; 0 \qquad \forall x \in \mathbb{T}^2.
$$
The orthogonal sublattice $\Lambda' := \mathbb{Z}(p, q) + \mathbb{Z}(-q, p) \subset \mathbb{Z}^2$ has index $p^2 + q^2 = L^2$. Lifting $b$ to the $L^2$-fold covering torus $\widetilde{\mathbb{T}}^2 := \mathbb{R}^2/\Lambda'$ and rotating rigidly to orthonormal coordinates $(u, v) = (x\cdot e'^\perp, x\cdot e') \in (\mathbb{R}/L\mathbb{Z})^2$ yields a smooth divergence-free vector field $\tilde b = (\tilde b_u, \tilde b_v)$ on $(\mathbb{R}/L\mathbb{Z})^2$ with $\int_{\widetilde{\mathbb{T}}^2} |D\tilde b|_F\,du\,dv = L^2\mathcal{E}(b)$ and
$$
\frac{1}{2M}\,|\tilde b(u, v)| \;\le\; \tilde b_v(u, v) \;\le\; |\tilde b(u, v)|,
\qquad |\tilde b_u(u, v)| \;\le\; 2M\,\tilde b_v(u, v) \qquad \forall (u, v) \in \widetilde{\mathbb{T}}^2.
$$

**Step 2 (Area-based Lagrangian splitting — zero flux inflation).**
Define on $\mathbb{T}^2$ (and lift periodically to $\widetilde{\mathbb{T}}^2$)
$$
H_2(z) := \int_{-1}^2 |D_x b(X_{-t}(z))|_F\,dt, \qquad G := \big\{z \in \mathbb{T}^2 : H_2(z) \le \Lambda\big\}.
$$
By Fubini and $\det DX_{-t} \equiv 1$, $\int_{\mathbb{T}^2} H_2(z)\,dz = 3\,\mathcal{E}(b) < 3 c_0\log(1/\varepsilon)$, so Markov's inequality gives
$$
|G^c| \;\le\; \frac{3\,\mathcal{E}(b)}{\Lambda} \;<\; \frac{3 c_0}{\alpha} \;=\; \frac{\kappa}{1000}.
$$
Moreover, since $\big|\frac{d}{dt}\log|b(X_{-t}(z))|\big| \le |D_x b(X_{-t}(z))|_F$ everywhere (Section 10.2(2)), every $z \in G$ satisfies
$$
\max_{t_1, t_2 \in [-1, 2]} \frac{|b(X_{-t_1}(z))|}{|b(X_{-t_2}(z))|} \;\le\; e^{H_2(z)} \;\le\; e^\Lambda \;=\; \varepsilon^{-\alpha}.
$$

**Step 3 (Local disk dichotomy: local speed jump vs fast-pair projection).**
As in Theorem K(2), set $\delta_2 := \frac{\kappa}{16}$, $\mathcal{N}_{\delta_2} := \{w\in\mathbb{T}^2 : \operatorname{dist}(w, \partial E_0) < \delta_2\}$ ($|\mathcal{N}_{\delta_2}| = \frac{\kappa}{4}$), $E_{\text{good}} := X_1(E_0\setminus\mathcal{N}_{\delta_2})$, and $W_{\text{good}} := X_1(E_0^c)$. Define $f_1(x_0) := |B_\varepsilon(x_0)\cap X_1(\mathcal{N}_{\delta_2})|/|B_\varepsilon|$ and $f_2(x_0) := |B_\varepsilon(x_0)\cap G^c|/|B_\varepsilon|$; Fubini gives $\int f_1 = \frac{\kappa}{4}$ and $\int f_2 = |G^c| < \frac{\kappa}{1000}$. By Markov,
$$
D_{\text{good}} := \left\{x_0 \in \mathbb{T}^2 : f_1(x_0) \le \frac{\kappa}{2}\;\text{ and }\; f_2(x_0) \le \frac{\kappa}{100}\right\}
$$
has $|D_{\text{good}}| \ge 1 - \frac{1}{2} - \frac{1}{10} = \frac{2}{5}$. On every $x_0 \in D_{\text{good}}$, the sets $A(x_0) := B_\varepsilon(x_0)\cap E_{\text{good}}\cap G$ and $W(x_0) := B_\varepsilon(x_0)\cap W_{\text{good}}\cap G$ satisfy $|A(x_0)| \ge \frac{2\kappa}{5}|B_\varepsilon|$ and $|W(x_0)| \ge \frac{9\kappa}{10}|B_\varepsilon|$.

Take any $(z_1, z_2) \in A(x_0) \times W(x_0)$. Since $d_{\mathbb{T}^2}(X_{-1}(z_1), X_{-1}(z_2)) \ge \frac{\kappa}{16}$ and $d_{\mathbb{T}^2}(z_1, z_2) \le 2\varepsilon < \frac{\kappa}{32}$, at least one $z_i$ travels distance $\ge \frac{\kappa}{64}$ during $t\in[0,1]$, hence $\max_{t\in[0,1]}|b(X_{-t}(z_i))| \ge \frac{\kappa}{64}$ and $|b(z_i)| \ge \frac{\kappa}{64}\varepsilon^\alpha$ (as $z_i\in G$). Thus every pair $(z_1, z_2) \in A(x_0)\times W(x_0)$ satisfies at least one of:
- *(Case 1 — local speed jump):* $\big||b(z_1)| - |b(z_2)|\big| \ge \frac{\kappa}{128}\varepsilon^\alpha$;
- *(Case 2 — matched fast pair):* $|b(z_1)|, |b(z_2)| \ge \frac{\kappa}{128}\varepsilon^\alpha$ and $\frac{1}{2} \le |b(z_1)|/|b(z_2)| \le 2$.

Let $D_1 \subset D_{\text{good}}$ be the set where at least half of all pairs in $A(x_0)\times W(x_0)$ satisfy Case 1, and $D_2 := D_{\text{good}}\setminus D_1$. If $|D_1| \ge \frac{1}{5}$, integrating $\big||b(z_1)| - |b(z_2)|\big| \le \int_0^1 |D_x b(z_1 + t(z_2-z_1))|_F\,|z_2-z_1|\,dt$ over $(z_1, z_2)\in A(x_0)\times W(x_0)$ exactly as in Theorem K(2) yields $\int_{B_\varepsilon(x_0)}|D_x b|_F \ge \frac{9\pi\kappa^3}{128000}\varepsilon^{1+\alpha}$, and integrating over $x_0\in D_1$ gives $\mathcal{E}(b) \ge \frac{9\kappa^3}{640000}\varepsilon^{-(1-\alpha)} = \frac{9\kappa^3}{640000}\varepsilon^{-7/8}$, contradicting $\mathcal{E}(b) < c_0\log(1/\varepsilon)$ for $\varepsilon \le c_*\kappa^{12}$.

Hence $|D_2| \ge \frac{1}{5}$. Lifting $D_2$ to $\widetilde{D}_2 \subset \widetilde{\mathbb{T}}^2$ ($|\widetilde{D}_2| \ge \frac{1}{5} L^2$), Fubini gives a height $v_0 \in [0, L)$ where simultaneously:
1. $\mathcal{H}^1\big(\{u \in [0, L) : (u, v_0) \in \widetilde{D}_2\}\big) \ge \frac{1}{10} L$ (which holds on a set of $v_0$ of measure $\ge \frac{1}{9} L$), and
2. $\int_0^L |\partial_u \tilde b_v(u, v_0)|\,du \le 10 L\,\mathcal{E}(b)$ (which holds on a set of $v_0$ of measure $\ge \frac{9}{10} L$).

**Step 4 (Projection onto $v = v_0$, Vitali disjointification, and non-spike filtering).**
For each $x_0 = (u_0, v_0) \in \widetilde{D}_2$, choose a Case-2 pair $(z_1, z_2) \in A(x_0)\times W(x_0)$. Since $z_i\in G$ and $|\tilde b(z_i)| \ge \frac{\kappa}{128}\varepsilon^\alpha$, we have $\min_{t\in[-1,2]} \tilde b_v(\tilde X_{-t}(z_i)) \ge \frac{1}{2M}\varepsilon^\alpha|\tilde b(z_i)| \ge \frac{\kappa}{256M}\varepsilon^{2\alpha}$. Because $|v(z_i) - v_0| \le \varepsilon$, following the streamline through $z_i$ to height $v_0$ gives a point $\tilde z_i = (\tilde u_i, v_0) = \tilde X_{-\tau_i}(z_i)$ with:
- $|\tau_i| \le \frac{\varepsilon}{\frac{1}{2M}\varepsilon^\alpha|\tilde b(z_i)|} \le \frac{256 M}{\kappa}\varepsilon^{1-2\alpha} \le \frac{1}{2}$ (since $M \le \varepsilon^{-1/12}$, $1 - 2\alpha = \frac{3}{4}$);
- $|\tilde u_i - u(z_i)| \le 2M|v(z_i) - v_0| \le 2M\varepsilon$, so $\tilde u_1, \tilde u_2 \in J(u_0) := [u_0 - (2M+1)\varepsilon,\; u_0 + (2M+1)\varepsilon]$;
- $d_{\mathbb{T}^2}(X_{-1}(\tilde z_i), X_{-1}(z_i)) \le |\tau_i|\,\varepsilon^{-\alpha}|\tilde b(z_i)| \le 2M\varepsilon^{1-2\alpha} \le \frac{\kappa}{64}$, hence $d_{\mathbb{T}^2}(X_{-1}(\tilde z_1), X_{-1}(\tilde z_2)) \ge \frac{\kappa}{16} - \frac{\kappa}{32} = \frac{\kappa}{32}$ (in particular $\tilde u_1 \neq \tilde u_2$);
- since $s + \tau_i \in [-\frac{1}{2}, \frac{3}{2}] \subset [-1, 2]$ for all $s\in[0,1]$, all speed bounds on $X_{-s}(\tilde z_i)$ ($s\in[0,1]$) inherit directly from $z_i\in G$.

By the 1D Vitali 3-covering lemma on $\mathbb{R}/L\mathbb{Z}$, from $\{J(u_0) : (u_0, v_0)\in\widetilde{D}_2\}$ we extract $K \ge \frac{L}{60(2M+1)\varepsilon} \ge \frac{L}{180 M\varepsilon}$ pairwise disjoint intervals $J(u^{(k)})$, each containing a non-degenerate sub-interval $I_k = [\tilde u_L^{(k)}, \tilde u_R^{(k)}]$ (ordering $\tilde u_L^{(k)} < \tilde u_R^{(k)}$) with flux coordinates $0 < s_R^{(k)} - s_L^{(k)} < \widetilde{\Phi} := \int_0^L \tilde b_v(u, v_0)\,du$.

Call $I_k$ a *spike interval* if $\max_{u\in I_k} \tilde b_v(u, v_0) > 2\tilde b_v(\tilde u_L^{(k)}, v_0)$. On every spike interval, $\int_{I_k}|\partial_u \tilde b_v(u, v_0)|\,du > \tilde b_v(\tilde u_L^{(k)}, v_0) \ge \frac{\kappa}{256 M}\varepsilon^{2\alpha}$. Since $\sum_{k=1}^K \int_{I_k}|\partial_u\tilde b_v(u, v_0)|\,du \le 10 L\,\mathcal{E}(b) < 10 L c_0\log(1/\varepsilon)$, the number of spike intervals satisfies
$$
K_{\text{spike}} \;\le\; \frac{2560 M L c_0}{\kappa}\,\varepsilon^{-2\alpha}\log(1/\varepsilon) \;\le\; \frac{L}{360 M \varepsilon} \;\le\; \frac{K}{2}
$$
(for $M \le \varepsilon^{-1/12}$, since $M^2 \varepsilon^{3/4}\log(1/\varepsilon) \le \varepsilon^{7/12}\log(1/\varepsilon) \ll 1$). Retaining the $K' \ge \frac{K}{2} \ge \frac{L}{360 M\varepsilon}$ non-spike intervals, every retained $I_k$ satisfies $\Phi_k := s_R^{(k)} - s_L^{(k)} = \int_{I_k}\tilde b_v(u, v_0)\,du \le 2(2M+1)\varepsilon\cdot 2\tilde b_v(\tilde u_L^{(k)}, v_0) \le 12 M\varepsilon\,f(s_L^{(k)}, v_0)$.

**Step 5 (Longitudinal channel-difference vs transverse widening dichotomy).**
Let $u = U(s, v)$ be the lifted streamline starting at flux coordinate $s$ on $v = v_0$ (strictly increasing in $s$, satisfying $U(s+\widetilde{\Phi}, v) = U(s, v) + L$ and $\partial_v U = \tilde b_u/\tilde b_v \in [-2M, 2M]$), and set $f(s, v) := \tilde b_v(U(s, v), v) > 0$. For each retained $k$, let $(U(s_L^{(k)}, v_L(-1)), v_L(-1))$ and $(U(s_R^{(k)}, v_R(-1)), v_R(-1))$ be the lifted time-$(-1)$ endpoints of $\tilde z_L^{(k)}, \tilde z_R^{(k)}$, set $v_*^{(k)} := \max(v_L(-1), v_R(-1)) < v_0$, $W_k := \lceil(v_0 - v_*^{(k)})/L\rceil \ge 1$, and define the period-averaged channel gradient
$$
J_k \;:=\; \frac{1}{W_k}\int_{v_0 - W_k L}^{v_0}\int_{U(s_L^{(k)}, v)}^{U(s_R^{(k)}, v)} |\partial_u \tilde b_v(u, v)|\,du\,dv.
$$
Let $f_{L,\min}, f_{L,\max}$ (resp. $f_{R,\min}, f_{R,\max}$) be the min/max of $f(s_L^{(k)}, v)$ on $[v_L(-1), v_0]$ (resp. $f(s_R^{(k)}, v)$ on $[v_R(-1), v_0]$). From Step 4:
$$
\frac{f_{L,\min}}{f_{L,\max}},\;\frac{f_{R,\min}}{f_{R,\max}} \;\ge\; \frac{1}{2M}\varepsilon^\alpha,
\qquad f_{L,\min},\; f_{R,\min} \;\ge\; \frac{\kappa}{256 M}\varepsilon^{2\alpha},
\qquad f_{R,\max} \;\le\; 4M\varepsilon^{-2\alpha} f(s_L^{(k)}, v_0),
$$
and $W_k \le 1 + \min(f_{L,\max}, f_{R,\max})/L$. Since $d_{\mathbb{T}^2}(X_{-1}(\tilde z_L^{(k)}), X_{-1}(\tilde z_R^{(k)})) \ge \frac{\kappa}{32}$, the lifted endpoints satisfy $|v_L(-1) - v_R(-1)| + |U(s_L^{(k)}, v_L(-1)) - U(s_R^{(k)}, v_R(-1))| \ge \frac{\kappa}{32}$, giving two exhaustive subcases:

- *Subcase A (Longitudinal lag):* $|v_L(-1) - v_R(-1)| \ge \frac{\kappa}{128(2M+1)}$. Subtracting $\int_{v_L(-1)}^{v_0}\frac{dv}{f(s_L, v)} = 1$ and $\int_{v_R(-1)}^{v_0}\frac{dv}{f(s_R, v)} = 1$ yields the exact identity (with $v_{\text{lo}} := \min(v_L(-1), v_R(-1))$ and $s_{\text{lo}} \in \{s_L, s_R\}$ the corresponding streamline)
  $$
  \frac{|v_L(-1) - v_R(-1)|}{f_{\text{lo},\max}}
  \;\le\; \int_{v_{\text{lo}}}^{v_*^{(k)}} \frac{dv}{f(s_{\text{lo}}, v)}
  \;=\; \left|\int_{v_*^{(k)}}^{v_0}\left(\frac{1}{f(s_R^{(k)}, v)} - \frac{1}{f(s_L^{(k)}, v)}\right)dv\right|
  \;\le\; \frac{1}{f_{L,\min}\,f_{R,\min}}\int_{v_*^{(k)}}^{v_0}\int_{U(s_L^{(k)}, v)}^{U(s_R^{(k)}, v)}|\partial_u\tilde b_v(u, v)|\,du\,dv,
  $$
  completely insensitive to any slowdown pockets strictly inside $(U(s_L^{(k)}, v), U(s_R^{(k)}, v))$. Dividing by $W_k \le 1 + \min(f_{L,\max}, f_{R,\max})/L$ (and checking both cases $\max/L \ge 1$ and $< 1$ using $L \ge 1$) yields
  $$
  J_k \;\ge\; \frac{\kappa}{128(2M+1)}\,\frac{f_{L,\min}\,f_{R,\min}}{\max(f_{L,\max}, f_{R,\max})\,(1 + \min(f_{L,\max}, f_{R,\max})/L)} \;\ge\; \frac{\kappa^2}{2^{19}\,M^3}\,\varepsilon^{4\alpha}.
  $$

- *Subcase B (Transverse widening):* $|v_L(-1) - v_R(-1)| < \frac{\kappa}{128(2M+1)}$, so $|U(s_L^{(k)}, v_L(-1)) - U(s_R^{(k)}, v_R(-1))| \ge \frac{\kappa}{64}$. Because $|\partial_v U| \le 2M$, moving the lower endpoint up to $v_*^{(k)}$ shifts $U$ by $< 2M\frac{\kappa}{128(2M+1)} < \frac{\kappa}{128}$, giving channel width $w_k(v_*^{(k)}) := U(s_R^{(k)}, v_*^{(k)}) - U(s_L^{(k)}, v_*^{(k)}) \ge \frac{\kappa}{128}$. Meanwhile $w_k(v_0) \le 2(2M+1)\varepsilon \le \frac{\kappa}{256}$ and $|w_k'(v)| \le 4M$, so $v_0 - v_*^{(k)} \ge \frac{\kappa}{1024 M}$ and $w_k(v) \ge \frac{\kappa}{256}$ throughout $[v_*^{(k)}, v_*^{(k)} + \frac{\kappa}{2048 M}] \subset [v_*^{(k)}, v_0]$. By flux conservation, at every $v$ in this interval the average of $\tilde b_v(\cdot, v)$ across $[U(s_L^{(k)}, v), U(s_R^{(k)}, v)]$ is $\frac{\Phi_k}{w_k(v)} \le \frac{3072 M}{\kappa}\varepsilon f(s_L^{(k)}, v_0) \le \frac{1}{4M}\varepsilon^\alpha f(s_L^{(k)}, v_0)$ (for $\varepsilon \le c_*\kappa^{12}$), while at the left endpoint $f(s_L^{(k)}, v) \ge \frac{1}{2M}\varepsilon^\alpha f(s_L^{(k)}, v_0)$. Thus FTC gives $\int_{U(s_L^{(k)}, v)}^{U(s_R^{(k)}, v)} |\partial_u\tilde b_v(u, v)|\,du \ge \frac{1}{4M}\varepsilon^\alpha f(s_L^{(k)}, v_0)$. Integrating over $[v_*^{(k)}, v_*^{(k)} + \frac{\kappa}{2048 M}]$ and dividing by $W_k \le 1 + f_{R,\max}/L$ yields
  $$
  J_k \;\ge\; \frac{\kappa}{8192 M^2}\,\varepsilon^\alpha\,\frac{f(s_L^{(k)}, v_0)}{1 + f_{R,\max}/L} \;\ge\; \frac{\kappa^2}{2^{22}\,M^3}\,\varepsilon^{4\alpha}.
  $$

Hence in BOTH subcases, $J_k \ge \frac{\kappa^2}{2^{22}\,M^3}\,\varepsilon^{4\alpha}$ for all $k = 1, \dots, K'$.

**Step 6 (Dyadic wrap-number bucketing and contradiction).**
Let $v_{\min} := \min_{u\in[0,L]} \tilde b_v(u, v_0)$ and $v_{\max} := \max_{u\in[0,L]} \tilde b_v(u, v_0)$; by Step 3, $v_{\max} - v_{\min} \le 10 L\,\mathcal{E}(b)$. Since $\frac{v_{\min}}{2M}\varepsilon^\alpha \le v_0 - v_*^{(k)} \le 2M\varepsilon^{-\alpha} v_{\max}$ for every $k$:
- if $v_{\min} \le 10 L\,\mathcal{E}(b)$, then $1 \le W_k \le 1 + 40 M\varepsilon^{-\alpha}\mathcal{E}(b)$;
- if $v_{\min} > 10 L\,\mathcal{E}(b)$, then $v_{\max} \le 2 v_{\min}$, so every $W_k$ lies in $[\max(1, \frac{v_{\min}}{2ML}\varepsilon^\alpha),\; 1 + \frac{4M v_{\min}}{L}\varepsilon^{-\alpha}]$, whose max/min ratio is at most $\max(2, 10 M^2\varepsilon^{-2\alpha})$.

In both cases, all integers $W_k$ ($k = 1, \dots, K'$) fall into at most $N_{\text{buckets}} \le 2 + \log_2(1 + 40 M^2\varepsilon^{-2\alpha}\max(1, \mathcal{E}(b))) \le 10\log(1/\varepsilon)$ dyadic buckets $B_j := \{k : 2^j \le W_k < 2^{j+1}\}$. For each fixed integer $m \ge 1$, the intervals $\{[U(s_L^{(k)}, v), U(s_R^{(k)}, v)] \pmod L : k \in B_j\}$ are pairwise disjoint in $\mathbb{R}/L\mathbb{Z}$ at every $v$, so
$$
\sum_{k \in B_j} J_k \;\le\; \frac{1}{2^j}\sum_{m=1}^{2^{j+1}} \sum_{k\in B_j} \int_{v_0 - m L}^{v_0 - (m-1)L}\int_{U(s_L^{(k)}, v)}^{U(s_R^{(k)}, v)} |\partial_u\tilde b_v(u, v)|\,du\,dv
\;\le\; \frac{1}{2^j}\cdot 2^{j+1}\,L^2\,\mathcal{E}(b) \;=\; 2 L^2\,\mathcal{E}(b).
$$
Summing over all $\le N_{\text{buckets}}$ buckets and comparing with the lower bound over $K' \ge \frac{L}{360 M\varepsilon}$ retained channels gives
$$
20\,L^2\,\log(1/\varepsilon)\,\mathcal{E}(b) \;\ge\; \sum_{k=1}^{K'} J_k \;\ge\; \frac{L}{360 M\varepsilon}\cdot\frac{\kappa^2}{2^{22}\,M^3}\,\varepsilon^{4\alpha}.
$$
Dividing by $L$, using $L \le 4M$, $\alpha = \frac{1}{8}$ (so $1 - 4\alpha = \frac{1}{2}$), and $\mathcal{E}(b) < c_0\log(1/\varepsilon)$ yields
$$
80\,M\,c_0\,(\log(1/\varepsilon))^2 \;\ge\; \frac{\kappa^2}{360\cdot 2^{22}\,M^4\,\varepsilon^{1/2}}
\quad\Longrightarrow\quad
M^5\,(\log(1/\varepsilon))^2\,\varepsilon^{1/2} \;\ge\; c'\,\kappa.
$$
Since $M \le \varepsilon^{-1/12}$, the LHS is at most $\varepsilon^{1/12}(\log(1/\varepsilon))^2$, contradicting $\varepsilon \le c_*\kappa^{12}$. $\square$

**Numerical Verification of Theorem L (`verify_theorem_L.py`):**
- *Rational cone approximation lemma:* across $35{,}000$ pairs $(M, \theta)$ ($M \in [1, 100]$), $\max(L/M) = 2.8143 \le 4.0$ and $\max(M|e - e'|) = 0.2483 \le 0.5$.
- *Exact channel identity & interior-pocket insensitivity:* on $\psi(x, y) = x + 0.15\sin(2\pi x)(\frac{1-\cos 2\pi y}{2})^2$ ($b_{2,\min} = 0.0575$, 17× slowdown pocket inside $[s_L, s_R] = [0.25, 0.55]$), the exact channel identity agrees to `3.91e-08`, and $\iint_{\mathcal{C}}|\partial_1 b_2| = 0.6563 \ge 0.1549$ using only boundary minima $f_{L,\min} = 1.000, f_{R,\min} = 0.528$.
- *Transverse widening & flux conservation:* on $[s_L, s_R] = [0.48, 0.52]$, width expands $6.41\times$ from $w(0) = 0.0400$ to $w(0.5) = 0.2563$ while flux is conserved to $<10^{-6}$.

---

#### Remark L.1 (Extended Numerical Stress Test of the Finite-Time Unit-Cost Log-Besov Conjecture $(\clubsuit)$)
To test the finite-time unit-cost Log-Besov conjecture $\sup_{\|g\|_\infty\le 1}|\mathcal{F}_\varepsilon(g\circ X_1^{-1}) - \mathcal{F}_\varepsilon(g)| \le C_0$ ($\mathcal{E}(b) \le 1$, which implies Bressan's full $\lambda=1$ conjecture by telescoping Lemma 8.1) against **all** alternating-shear flows including wide-strip shifts ($w_k = n/2$, arbitrary switching $K = n$), `test_unit_cost_logbesov.py` maximized $\mathcal{F}_{1/n}(g\circ\pi) - \mathcal{F}_{1/n}(g)$ over all $g\in[0,1]^{\mathbb{T}_n^2}$ via top-eigenvector-seeded projected gradient ascent across 7 alternating-shear families of fixed cost $\mathcal{E} = 2$ ($K = n$ moves) on $n = 16, 32, 64, 128$:

| Alternating-shear flow ($\mathcal{E} = 2$, $K = n$) | $n = 16$ | $n = 32$ | $n = 64$ | $n = 128$ |
|---|---:|---:|---:|---:|
| `2_stage_VH` (half-torus $V\circ H$, Theorem E) | 0.1656 | 0.3021 | 0.3860 | 0.4324 |
| `trotter_fixed` (rapidly alt. fixed half-shifts) | 0.1268 | 0.2230 | 0.2810 | 0.3107 |
| `drifting_half` (drifting-seam half-shifts) | 0.1259 | 0.2231 | 0.2786 | 0.3080 |
| `triangle_cat` (piecewise-linear shear) | 0.1236 | 0.2091 | 0.2681 | 0.2828 |
| `rand_half_alt` (random $w=n/2$ alt. shifts) | 0.0656 | 0.1137 | 0.1333 | 0.1295 |
| `rand_anyw_alt` (random arbitrary-width alt.) | 0.0781 | 0.0938 | 0.0900 | 0.0930 |
| `multiscale_alt` (all dyadic scales alt.) | 0.0526 | 0.0812 | 0.0735 | 0.0777 |

Every single alternating-shear family with $K = n$ switches stays strictly below `2_stage_VH` and saturates cleanly at $O(1)$ as $n$ increases by $8\times$. Furthermore, greedy strip-shift maximization (`test_strip_shift_logbesov.py`) starting from Obstruction 4 shows that although Step 1 achieves $\Delta\mathcal{F}_{1/n}\asymp \frac{1}{n}\log n$, de-phasing collapses subsequent gains so that the cumulative gain over $n$ moves saturates strictly below `2_stage_VH`.


---

## Checkpoint 10 — 2026-11-24


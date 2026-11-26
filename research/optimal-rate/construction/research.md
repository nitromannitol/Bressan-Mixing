# Research Log: Searching for $o(L/\log L)$ Mixing Flows and Proving Sharp Obstructions

**Started:** 2026-11-26 17:02 EST

## 0. Setting and Notation

On the flat unit torus $\mathbb T^2 = (\mathbb R/\mathbb Z)^2$ with geodesic distance $d(\cdot,\cdot)$, let $A_1 := \{(x,y)\in\mathbb T^2 : 0 \le y < 1/2\}$. For a smooth divergence-free velocity field $b \in C^\infty([0,1]\times\mathbb T^2; \mathbb R^2)$ with time-$t$ flow $X_t$ ($\partial_t X_t = b(t, X_t)$, $X_0 = \mathrm{id}$), write
$$
\operatorname{cost}(b) \ :=\ \int_0^1 \int_{\mathbb T^2} |D_x b(t, z)|_F\,dz\,dt,
$$
where $|M|_F = (\operatorname{tr}(M^T M))^{1/2}$ is the Frobenius norm. For $\kappa\in(0,1/2)$ and $\varepsilon\in(0,1/4)$, a measurable set $E\subset\mathbb T^2$ is **$\kappa$-mixed at scale $\varepsilon$** if every torus disk $K$ of radius $\varepsilon$ satisfies $\kappa|K|\le |K\cap E|\le (1-\kappa)|K|$. Write $L := \log(1/\varepsilon)$, $d_\varepsilon(z, w) := \max(d(z, w), \varepsilon)$, and $J := \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ for counterclockwise $90^\circ$ rotation on $\mathbb R^2$. For $h > 0$ with $1/h \in \mathbb N$, $A_h := \{(x,y)\in\mathbb T^2 : 0 \le y\bmod h < h/2\}$.

---

## 1. Exact Constructions and Fundamental Obstructions in the Search for $o(L/\log L)$ (2026-11-26 17:02 EST)

Our primary goal is to construct smooth divergence-free flows mixing $A_1$ at scale $\varepsilon$ at cost $o(L/\log L)$ (improving on the $O(L/\log L)$ sweeping-parallel-bands flow of `refs/sweeping-parallel-bands.tex`), or else prove sharp lower bounds explaining why candidate mechanisms fail. In this section we record two exact proved structural results emerging from our construction attempts—an exact $O(1)$-cost smooth realization of Baker's map and its exact exponential shear conjugates, and a sharp horizontal-flux trace and moving-front crossing-count obstruction—together with a systematic analysis of candidate $o(L/\log L)$ mechanisms.

### 1.1 Exact 3-Turn Smooth Baker's Map at Cost $O(1)$ and Exponential Shear Conjugation [PROVED]

In `refs/neon-notes.md` §4.2 (item 3), Baker's map $\beta(x, y) := (2x\bmod 1,\ \frac{y + \lfloor 2x\rfloor}{2})$ was analyzed heuristically as a candidate $O(1)$-cost conjugator for compressing large shears. We first prove that $\beta$ is indeed realized outside arbitrarily small area $\eta$ by a smooth divergence-free flow of uniformly bounded cost $\le 36$ (via $3$ affine-conjugated smooth quarter turns and $1$ zero-cost translation), and we compute the exact closed form of the conjugated shear $F_s := \beta^{-s}\circ S_{2^{-s}}\circ \beta^s$ of cost $O(s)$, explaining precisely why conjugating shears by $\beta^s$ produces exact slope-$2^s$ vertical shearing everywhere yet still cannot beat $O(L/\log L)$ without a cheaper turn-interleaving mechanism.

**Proposition 1.1 (Exact 3-turn smooth realization of $\beta$ and exact formula for $F_s$).**
1. *For every $\eta > 0$, there exists a smooth divergence-free velocity field $b_\eta$ on $[0,1]\times\mathbb T^2$ with time-one map $\tilde\beta_\eta$ such that*
   $$
   \big|\{z\in\mathbb T^2 : \tilde\beta_\eta(z) \ne \beta(z)\}\big| \ <\ \eta \qquad \text{and} \qquad \operatorname{cost}(b_\eta) \ \le\ 36.
   $$
2. *For every integer $s \ge 1$, let $S_{2^{-s}}(u, v) := (u,\ (v + 2^{-s} u)\bmod 1)$ on $[0, 1)^2$ and define $F_s := \beta^{-s}\circ S_{2^{-s}}\circ \beta^s$. Then for a.e. $(x, y)\in[0, 1)^2$, writing $k := \lfloor 2^s x\rfloor\in\{0,\dots,2^s-1\}$, $\operatorname{rev}_s(k)$ for the $s$-bit reversal of $k$, and $c := \lfloor y + \{2^s x\}\rfloor\in\{0, 1\}$, we have the exact closed form*
   $$
   F_s(x, y) \ =\ \left(\frac{\operatorname{rev}_s\big((\operatorname{rev}_s(k) + c)\bmod 2^s\big) + \{2^s x\}}{2^s},\ \{y + 2^s x\}\right).
   \tag{1.1}
   $$
   *Moreover, for every $\eta > 0$, $F_s$ is realized outside a set of area $< \eta$ by a smooth divergence-free velocity field on $[0,1]\times\mathbb T^2$ of cost at most $72 s + 2^{1-s}$.*

*Proof.*
**Part 1.** Identify $\mathbb T^2$ with $[0,1)^2$ and define four area-preserving maps (off the measure-zero set $\{x\in\{0, 1/2\}\}\cup\{y\in\{0, 1/2\}\}$):
- $T_1(x, y) := (y, 1 - x)$ on $Z_1 := (0,1)^2$ (clockwise quarter turn of $(0,1)^2$ about $(1/2, 1/2)$);
- $T_2(u, v) := (2 - 2v,\ \frac{u+1}{2})$ on $Z_{\mathrm{top}} := (0,1)\times(1/2,1)$ and $\mathrm{id}$ outside $Z_{\mathrm{top}}$;
- $T_3(u, v) := (1 - 2v,\ \frac{u}{2})$ on $Z_{\mathrm{bot}} := (0,1)\times(0,1/2)$ and $\mathrm{id}$ outside $Z_{\mathrm{bot}}$;
- $T_4(x, y) := (x,\ (y + 1/2)\bmod 1)$ (rigid vertical translation of $\mathbb T^2$).

Let $(x, y)\in((0, 1/2)\cup(1/2, 1))\times(0, 1)$.
- If $x\in(0, 1/2)$, then $T_1(x, y) = (y, 1 - x)\in Z_{\mathrm{top}}$, so $T_2(T_1(x, y)) = (2x, \frac{y+1}{2})\in Z_{\mathrm{top}}$, $T_3$ fixes it, and $T_4$ sends it to $(2x, \frac{y}{2}) = \beta(x, y)$.
- If $x\in(1/2, 1)$, then $T_1(x, y) = (y, 1 - x)\in Z_{\mathrm{bot}}$, $T_2$ fixes it, $T_3(T_1(x, y)) = (2x - 1, \frac{y}{2})\in Z_{\mathrm{bot}}$, and $T_4$ sends it to $(2x - 1, \frac{y+1}{2}) = \beta(x, y)$.

Thus $\beta = T_4\circ T_3\circ T_2\circ T_1$ a.e. on $\mathbb T^2$.

Next, let $R_{\pi/2}(\xi, \eta) := (-\eta, \xi)$ be the counterclockwise quarter turn on $(-1,1)^2$. With the affine diffeomorphisms $A_{\mathrm{top}}(u, v) := (2u - 1, 4v - 3) : Z_{\mathrm{top}}\to (-1,1)^2$ and $A_{\mathrm{bot}}(u, v) := (2u - 1, 4v - 1) : Z_{\mathrm{bot}}\to (-1,1)^2$, direct calculation gives
$$
A_{\mathrm{top}}^{-1}\circ R_{\pi/2}\circ A_{\mathrm{top}}(u, v)
= A_{\mathrm{top}}^{-1}(3 - 4v,\ 2u - 1)
= \left(2 - 2v,\ \frac{u + 1}{2}\right) = T_2(u, v),
$$
and similarly $A_{\mathrm{bot}}^{-1}\circ R_{\pi/2}\circ A_{\mathrm{bot}} = T_3$. Likewise $T_1$ is conjugate via $A_1(x, y) := (2x - 1, 2y - 1)$ to $R_{-\pi/2} = R_{\pi/2}^{-1}$ on $(-1,1)^2$.

We now realize any affine conjugate $A^{-1}\circ R_{\pm\pi/2}\circ A$ on an open axis-parallel rectangle $Z\subset(0,1)^2$ of side lengths $s_1, s_2\in(0, 1]$ by a smooth divergence-free velocity field compactly supported in $Z$ of cost $\le 12\max(s_1, s_2)^2$, following the Hamiltonian construction of `refs/sweeping-parallel-bands.tex` Lemma 4. For an integer $p\ge 1$, set $H(\xi) := \frac{1}{2}\|\xi\|_{2p}^2 = \frac{1}{2}(\xi_1^{2p}+\xi_2^{2p})^{1/p}$ on $(-1,1)^2$ and $G := \{H < 1/2\}$. Since $4p - 2 \ge 2p$, $|\nabla H(\xi)|^2 = \|\xi\|_{2p}^{4-4p}(\xi_1^{4p-2} + \xi_2^{4p-2}) \le \|\xi\|_{2p}^2 < 1$ on $G$. By homogeneity, $|\{H < \lambda\}| = 2\lambda|G|$ for $\lambda\in(0, 1/2)$, so the Hamiltonian field $\nabla^\perp H = (-\partial_2 H, \partial_1 H)$ flows counterclockwise around each level curve $\{H = \lambda\}$ with constant period $\int_{\{H=\lambda\}}\frac{d\mathcal H^1}{|\nabla H|} = \frac{d}{d\lambda}|\{H < \lambda\}| = 2|G|$, and by 4-fold symmetry of $H$, time $T_q := \frac{1}{2}|G| \le 2$ realizes $R_{\pi/2}$. Choose smooth $\chi\in C_c^\infty((0, 1/2); [0, 1])$ equal to $1$ on $[\alpha, \beta]\subset(0, 1/2)$ and monotone on $(0, \alpha)$ and $(\beta, 1/2)$, so $\int_0^{1/2}|\chi'(\lambda)|\,d\lambda = 2$, and set $v_0 := \pm T_q\,\chi(H)\nabla^\perp H \in C_c^\infty((-1,1)^2; \mathbb R^2)$. Every level curve $\{H = \lambda\}$ encloses a convex subset of $[-1,1]^2$, so $\mathcal H^1(\{H = \lambda\}) \le \mathcal H^1(\partial[-1,1]^2) = 8$. Since $H$ is convex and smooth on $\operatorname{supp}(\chi(H))\subset G\setminus\{0\}$, $|D(\nabla^\perp H)|_F = |D^2 H|_F \le \operatorname{tr}(D^2 H) = \Delta H$, so by the divergence theorem on $\{\alpha' < H < \beta'\}$ containing $\operatorname{supp}(\chi(H))$,
$$
\int_G \chi(H)\,|D^2 H|_F \ \le\ \int_{\{H=\beta'\}} |\nabla H|\,d\mathcal H^1 - \int_{\{H=\alpha'\}} |\nabla H|\,d\mathcal H^1 \ \le\ 8,
$$
and by the coarea formula,
$$
\int_G |\chi'(H)|\,|\nabla H|^2 \ =\ \int_0^{1/2} |\chi'(\lambda)|\left(\int_{\{H=\lambda\}} |\nabla H|\,d\mathcal H^1\right) d\lambda \ \le\ 16.
$$
Hence $\int_{(-1,1)^2}|Dv_0|_F \le T_q(8 + 16) \le 48$. Pushing $v_0$ forward by $A^{-1}(\xi) = c_Z + L\xi$ ($L = \operatorname{diag}(s_1/2, s_2/2)$) gives the smooth divergence-free vector field $v(z) := L v_0(A(z)) \in C_c^\infty(Z; \mathbb R^2)$ with $D_z v(z) = L(Dv_0)(A(z))L^{-1}$, $|L M L^{-1}|_F \le \frac{\max(s_1, s_2)}{\min(s_1, s_2)}|M|_F$, and
$$
\int_Z |D_z v(z)|_F\,dz \ \le\ \frac{s_1 s_2}{4}\cdot\frac{\max(s_1, s_2)}{\min(s_1, s_2)}\cdot 48 \ =\ 12\max(s_1, s_2)^2.
$$
Taking $p$ large, $\alpha$ small, and $\beta$ close to $1/2$ makes the exceptional set in $Z$ have area $< \eta/3$. Applying this to $Z_1$ ($s_1 = s_2 = 1$), $Z_{\mathrm{top}}$ ($s_1 = 1, s_2 = 1/2$), and $Z_{\mathrm{bot}}$ ($s_1 = 1, s_2 = 1/2$), together with the constant velocity field $(0, 1/2)$ of cost $0$ for $T_4$, and concatenating the smooth fields with flat time-reparametrizations (as in `refs/sweeping-parallel-bands.tex` Theorem 1) yields a smooth divergence-free field $b_\eta$ of cost $\le 12 + 12 + 12 + 0 = 36$ whose time-one map agrees with $\beta$ off a set of area $< \eta$.

**Part 2.** For $(x, y)\in[0,1)^2$ with $x = \sum_{j=1}^\infty x_j 2^{-j}$ non-dyadic ($x_j\in\{0,1\}$) and $y + \{2^s x\} \ne 1$, put $k := \lfloor 2^s x\rfloor = \sum_{j=1}^s x_j 2^{s-j}$ and $\operatorname{rev}_s(k) := \sum_{j=1}^s x_j 2^{j-1}$. Induction on $s \ge 1$ immediately gives
$$
\beta^s(x, y) \ =\ \left(\{2^s x\},\ \frac{\operatorname{rev}_s(k) + y}{2^s}\right):
$$
this is the definition of $\beta$ for $s = 1$, and applying $\beta$ to $(\{2^s x\}, (\operatorname{rev}_s(k)+y)/2^s)$ shifts $\{2^s x\}$ to $\{2^{s+1} x\}$ and adds $x_{s+1} = \lfloor 2\{2^s x\}\rfloor$ in the most significant bit of the second coordinate, yielding $(\operatorname{rev}_{s+1}(2k + x_{s+1}) + y)/2^{s+1}$. Applying $S_{2^{-s}}$ adds $2^{-s}\{2^s x\}$ to the second coordinate modulo $1$:
$$
S_{2^{-s}}(\beta^s(x, y)) \ =\ \left(\{2^s x\},\ \frac{\operatorname{rev}_s(k) + y + \{2^s x\}}{2^s}\bmod 1\right)
\ =\ \left(\{2^s x\},\ \frac{m + \{y + 2^s x\}}{2^s}\right),
$$
where $c := \lfloor y + \{2^s x\}\rfloor\in\{0,1\}$, $\{y + \{2^s x\}\} = \{y + 2^s x\}\in[0,1)$, and $m := (\operatorname{rev}_s(k) + c)\bmod 2^s\in\{0,\dots,2^s-1\}$. Applying $\beta^{-s}$ reads $k_{\mathrm{new}} = \operatorname{rev}_s(m)$ from the $s$ leading bits of the second coordinate and recovers $y_{\mathrm{new}} = \{y + 2^s x\}$, establishing (1.1).

Finally, smoothing the sawtooth shear $S_{2^{-s}}(u, v) = (u, (v + 2^{-s} u)\bmod 1)$ via periodic convolution of $u\mapsto 2^{-s}(u\bmod 1)$ (total variation $2\cdot 2^{-s} = 2^{1-s}$) gives a smooth vertical shear field of cost $\le 2^{1-s}$ agreeing with $S_{2^{-s}}$ off a set of area $< \eta/(2s+1)$. Composing $s$ smooth realizations of $\beta$ (cost $\le 36 s$), this smoothed shear (cost $\le 2^{1-s}$), and $s$ smooth realizations of $\beta^{-1}$ (cost $\le 36 s$, via time reversal), each with exceptional area $< \eta/(2s+1)$, yields a smooth divergence-free flow agreeing with $F_s$ off a set of area $< \eta$ at total cost $\le 72 s + 2^{1-s}$. $\square$

*(Structural remark on $F_s$: Notice that $F_s$ produces the exact slope-$2^s$ vertical shearing $y \mapsto \{y + 2^s x\}$ globally at cost $O(s)$—exponentially cheaper than a single vertical shear of slope $2^s$, which costs $2^{s+1}$—while perturbing $x$ only by a dyadic carry permutation of columns of width $2^{-s}$. However, as a standalone mixing mechanism, $F_s$ cannot beat $O(L/\log L)$: interleaving turns outside $\beta^s$ pays $O(s)$ per conjugation batch, while conjugating a square turn inside $\beta^s$ stretches the square into a $2^s\times 2^{-s}$ rectangle of aspect ratio $4^s$, whose smooth turn cost is $O(4^s)$.)*

---

### 1.2 Sharp Horizontal-Flux Trace Bound and Essential Crossing-Count Obstruction Across Moving Fronts [PROVED]

In `refs/sweeping-parallel-bands.tex`, a single moving shear front $x = x_0(t)$ sweeps once across the torus at cost $O(B)$, while strip exchanges $E_I$ push each half-column across the front and back once at each of $J$ scales, costing $O(J)$ in total. A natural strategy to beat $O(L/\log L)$ is to replace the strip exchanges $E_I$ with a cheaper horizontal transport mechanism (such as tiny-angle circular vortices, horizontal shears, or curved smooth flows) that reuses the same moving shear front $x = x_0(t)$ across $J$ scales at total non-front cost $o(J)$. The following theorem proves that **no smooth divergence-free flow of any kind** can cross a moving vertical curve $x = x_0(t)\bmod 1$ more than $O(1 + \operatorname{cost})$ times on average.

**Theorem 1.2 (Horizontal-flux trace bound and moving-front crossing-count obstruction).**
1. *(Sharp mean-zero trace bound)* *For every smooth $f \in C^\infty(\mathbb T^2; \mathbb R)$ with $\int_{\mathbb T^2} f(x, y)\,dx\,dy = 0$ and every $a\in\mathbb T$,*
   $$
   \int_{\mathbb T} |f(a, y)|\,dy \ \le\ \frac{1}{2}\int_{\mathbb T^2} |\partial_x f(x, y)|\,dx\,dy + \frac{1}{4}\int_{\mathbb T^2} |\partial_y f(x, y)|\,dx\,dy \ \le\ \frac{\sqrt{5}}{4}\int_{\mathbb T^2} |\nabla f(x, y)|\,dx\,dy.
   \tag{1.2}
   $$
   *If $b = (b_1, b_2) \in C^\infty(\mathbb T^2; \mathbb R^2)$ is divergence-free with $\int_{\mathbb T^2} b_1 = 0$, then*
   $$
   \int_{\mathbb T} |b_1(a, y)|\,dy \ \le\ \frac{\sqrt{3}}{4}\int_{\mathbb T^2} |D_x b(x, y)|_F\,dx\,dy.
   \tag{1.3}
   $$
2. *(Essential crossing-count bound)* *Let $b \in C^\infty([0,1]\times\mathbb T^2; \mathbb R^2)$ be divergence-free with flow $X_t$, continuous lift $\widetilde X_t : [0,1)^2\to\mathbb R^2$ ($\widetilde X_0(z) = z$), and mean horizontal velocity $\bar v_1(t) := \int_{\mathbb T^2} b_1(t, z)\,dz$. Let $x_0 \in C^1([0,1]; \mathbb R)$, and set $h_z(t) := \widetilde X_{t, 1}(z) - x_0(t)$. Define the Borel-measurable essential crossing count*
   $$
   N_{\mathrm{cross}}(z) \ :=\ \sup\Big\{k \ge 0 : \exists\, 0 < s_0 < s_1 < \cdots < s_k < 1 \text{ with } h_z(s_j)\notin\mathbb Z \ \forall j \text{ and } \lfloor h_z(s_j)\rfloor \ne \lfloor h_z(s_{j-1})\rfloor \ \forall j \ge 1\Big\}.
   $$
   *Then*
   $$
   \int_{\mathbb T^2} N_{\mathrm{cross}}(z)\,dz \ \le\ \int_0^1 \int_{\mathbb T} \big|b_1(t, x_0(t)\bmod 1, y) - x'_0(t)\big|\,dy\,dt \ \le\ \int_0^1 |x'_0(t) - \bar v_1(t)|\,dt \ +\ \frac{\sqrt{3}}{4}\operatorname{cost}(b).
   \tag{1.4}
   $$
   *In particular, if $b = b_{\mathrm{front}} + b_{\mathrm{rest}}$ where $b_{\mathrm{front}}(t, x, y) = (0, u_{\mathrm{front}}(t, x))$ is any vertical shear field and $b_{\mathrm{rest}}$ is any smooth divergence-free field with mean horizontal velocity $\bar v_1(t)$, then*
   $$
   \int_{\mathbb T^2} N_{\mathrm{cross}}(z)\,dz \ \le\ \int_0^1 |x'_0(t) - \bar v_1(t)|\,dt \ +\ \frac{\sqrt{3}}{4}\operatorname{cost}(b_{\mathrm{rest}}).
   \tag{1.5}
   $$

*Proof.*
**Part 1.** Set $\bar f(y) := \int_{\mathbb T} f(x, y)\,dx \in C^\infty(\mathbb T)$, so $\int_{\mathbb T}\bar f(y)\,dy = 0$. For each fixed $y\in\mathbb T$, integrating by parts on $s\in[0, 1]$ gives
$$
f(a, y) - \bar f(y) \ =\ \int_0^1 \big(f(a, y) - f(a + s, y)\big)\,ds \ =\ \int_0^1 \left(s - \frac{1}{2}\right)\partial_x f(a + s, y)\,ds,
$$
so $|f(a, y) - \bar f(y)| \le \frac{1}{2}\int_{\mathbb T} |\partial_x f(x, y)|\,dx$. Integrating over $y\in\mathbb T$ gives
$$
\int_{\mathbb T}|f(a, y) - \bar f(y)|\,dy \ \le\ \frac{1}{2}\int_{\mathbb T^2}|\partial_x f(x, y)|\,dx\,dy.
$$
For $\bar f$, set $M_+ := \max_{\mathbb T}\bar f \ge 0$ and $M_- := -\min_{\mathbb T}\bar f \ge 0$, attained at $y_+, y_- \in \mathbb T$. The two complementary arcs of $\mathbb T$ joining $y_-$ to $y_+$ each contribute at least $M_+ + M_-$ to the variation of $\bar f$, so $\int_{\mathbb T} |\bar f'(y)|\,dy \ge 2(M_+ + M_-)$. If $M_+ = 0$ or $M_- = 0$, then $\bar f \equiv 0$ since $\int_{\mathbb T}\bar f = 0$. Otherwise, putting $p := |\{\bar f > 0\}|\in(0, 1)$, we have
$$
\frac{1}{2}\int_{\mathbb T}|\bar f| \ =\ \int_{\{\bar f > 0\}} \bar f \ \le\ p M_+ \qquad\text{and}\qquad \frac{1}{2}\int_{\mathbb T}|\bar f| \ =\ \int_{\{\bar f < 0\}} (-\bar f) \ \le\ (1 - p) M_-.
$$
Taking the convex combination with weights $\frac{M_-}{M_+ + M_-}$ and $\frac{M_+}{M_+ + M_-}$ and applying AM–GM yields
$$
\frac{1}{2}\int_{\mathbb T}|\bar f| \ \le\ \frac{M_+ M_-}{M_+ + M_-} \ \le\ \frac{M_+ + M_-}{4} \ \le\ \frac{1}{8}\int_{\mathbb T}|\bar f'(y)|\,dy,
$$
whence $\int_{\mathbb T}|\bar f(y)|\,dy \le \frac{1}{4}\int_{\mathbb T}|\bar f'(y)|\,dy \le \frac{1}{4}\int_{\mathbb T^2}|\partial_y f(x, y)|\,dx\,dy$. Summing the two estimates and applying Cauchy–Schwarz ($\frac{1}{2} u + \frac{1}{4} v \le \frac{\sqrt{5}}{4}\sqrt{u^2 + v^2}$) proves (1.2). If $b = (b_1, b_2)$ is divergence-free with $\int_{\mathbb T^2} b_1 = 0$, then $\partial_y b_2 = -\partial_x b_1$, so $|D_x b|_F^2 \ge 2(\partial_x b_1)^2 + (\partial_y b_1)^2$, and Cauchy–Schwarz gives $\frac{1}{2}|\partial_x b_1| + \frac{1}{4}|\partial_y b_1| \le \sqrt{\frac{1}{8} + \frac{1}{16}}\sqrt{2(\partial_x b_1)^2 + (\partial_y b_1)^2} \le \frac{\sqrt{3}}{4}|D_x b|_F$, proving (1.3).

**Part 2.** Since $h_z$ is continuous on $[0, 1]$, the supremum defining $N_{\mathrm{cross}}(z)$ may be restricted to rational tuples $0 < s_0 < \cdots < s_k < 1$, so $N_{\mathrm{cross}}$ is Borel measurable. Fix a smooth bump $\rho \in C_c^\infty((-1/4, 1/4))$ with $\rho \ge 0$ and $\int_{\mathbb R}\rho = 1$, and for $\eta\in(0, 1)$ put $\rho_\eta(u) := \eta^{-1}\rho(u/\eta)$ and its $1$-periodization $\delta_\eta(u) := \sum_{n\in\mathbb Z}\rho_\eta(u - n)$. For $z\in[0,1)^2$ and $s\in\mathbb R$, write $N(z; s) := \#\{t\in[0, 1] : h_z(t) - s \in \mathbb Z\}$.

Fix $z\in[0,1)^2$ and any integer $k \le N_{\mathrm{cross}}(z)$, with $0 < s_0 < \cdots < s_k < 1$ satisfying $h_z(s_j)\notin\mathbb Z$ and $\lfloor h_z(s_j)\rfloor \ne \lfloor h_z(s_{j-1})\rfloor$ for $j = 1,\dots,k$. For each $j\in\{1,\dots,k\}$, setting $n_j := \max(\lfloor h_z(s_{j-1})\rfloor, \lfloor h_z(s_j)\rfloor)\in\mathbb Z$, $n_j$ lies strictly between $h_z(s_{j-1})$ and $h_z(s_j)$. Set $\delta_0 := \min_{0\le j\le k}\operatorname{dist}(h_z(s_j), \mathbb Z) > 0$. Then for every $s\in(-\delta_0, \delta_0)$, $n_j + s$ still lies strictly between $h_z(s_{j-1})$ and $h_z(s_j)$, so by the Intermediate Value Theorem each open interval $(s_{j-1}, s_j)$ contains a time $t_j$ with $h_z(t_j) - s = n_j \in \mathbb Z$. Because these intervals are pairwise disjoint, $N(z; s) \ge k$ for all $|s| < \delta_0$. By the 1D area formula (Banach indicatrix theorem) applied to $h_z \in C^1([0, 1])$,
$$
\int_0^1 \delta_\eta(h_z(t))\,|h'_z(t)|\,dt \ =\ \int_{\mathbb R} \delta_\eta(u)\,\#\{t\in[0, 1] : h_z(t) = u\}\,du \ =\ \int_{-1/4}^{1/4} \rho(v)\,N(z; \eta v)\,dv.
$$
For $0 < \eta < 4\delta_0$, the right-hand side is $\ge k$. Taking $\liminf_{\eta\downarrow 0}$ and then $\sup$ over $k \le N_{\mathrm{cross}}(z)$ gives
$$
N_{\mathrm{cross}}(z) \ \le\ \liminf_{\eta\downarrow 0}\int_0^1 \delta_\eta(h_z(t))\,|h'_z(t)|\,dt \qquad \forall\,z\in[0, 1)^2.
$$
Now integrate over $z\in\mathbb T^2$ and apply Fatou's lemma. Since $h_z(t)\bmod 1 = X_{t,1}(z) - x_0(t)\bmod 1$, $h'_z(t) = b_1(t, X_t(z)) - x'_0(t)$, and $X_t : \mathbb T^2\to\mathbb T^2$ preserves area for every $t\in[0, 1]$, changing variables $w = (w_1, w_2) = X_t(z)$ yields
$$
\int_{\mathbb T^2} \int_0^1 \delta_\eta(h_z(t))\,|h'_z(t)|\,dt\,dz
\ =\ \int_0^1 \int_{\mathbb T^2} \delta_\eta\big(w_1 - x_0(t)\big)\,\big|b_1(t, w_1, w_2) - x'_0(t)\big|\,dw_1\,dw_2\,dt.
$$
As $\eta\downarrow 0$, uniform continuity of $(t, w)\mapsto |b_1(t, w) - x'_0(t)|$ on the compact set $[0,1]\times\mathbb T^2$ gives the exact limit $\int_0^1 \int_{\mathbb T} |b_1(t, x_0(t)\bmod 1, y) - x'_0(t)|\,dy\,dt$. Applying the triangle inequality $|b_1(t, w) - x'_0(t)| \le |x'_0(t) - \bar v_1(t)| + |b_1(t, w) - \bar v_1(t)|$ and (1.3) to $b(t, \cdot) - (\bar v_1(t), 0)$ proves (1.4). Finally, if $b = b_{\mathrm{front}} + b_{\mathrm{rest}}$ with $b_{\mathrm{front}, 1} \equiv 0$, then $b_1 = b_{\mathrm{rest}, 1}$ and (1.3) applied to $b_{\mathrm{rest}}$ gives (1.5). $\square$

*(Consequence: In any sweeping scheme where a single shear front $x = x_0(t)$ sweeps once across $\mathbb T$ ($\int_0^1|x'_0(t) - \bar v_1(t)|\,dt = 1$), forcing a positive fraction $c_0$ of the fluid to cross the moving front $J$ times in reverse—regardless of whether those crossings are executed by rectangle half-turns, tiny-angle vortices, horizontal shears, or arbitrary smooth flows—requires $\operatorname{cost}(b_{\mathrm{rest}}) \ge \frac{4}{\sqrt{3}}(c_0 J - 1) = \Omega(J)$.)*

---

### 1.3 Systematic Analysis of Candidate $o(L/\log L)$ Mechanisms and Why Each Stalls [HEURISTIC]

Before turning to new lower-bound theorems, we catalog the five main candidate mechanisms outside `refs/turns-and-shears.tex` that we investigated in attempting to beat $O(L/\log L)$, together with the exact quantitative obstruction encountered in each:

1. **Alternating $V + H$ sweeping without $Q_I$ (replacing quarter turns by perpendicular shears):**
   - At a single level ($J = 1$), $A_1 \to V_{1/B} \to A_{1/B^2}$ can be realized with pure $S_V + S_H$ (no $Q_I$): a vertical shear shifts half-columns of width $1/B$ by $1/2$, and a horizontal shear shifts half-rows of height $1/B$ by $1/2$ (and in fact the commutator $[H_\ell, S_{\mathrm{stair},\ell}]$ of `refs/neon-notes.md` §5.4 item 6 refines by $B^2$ at cost $4B$).
   - Attempting to run horizontal exchanges $E_{I'}^H$ (supported on horizontal strips of height $\ell$ spanning all of $x\in\mathbb T$) inside the idle gaps $[e, e+\ell)\times\mathbb T$ of vertical exchanges $E_I^V$ fails because $E_{I'}^H$ is global in $x$ and fails to commute with $E_I^V$ (which is global in $y$). Restricting $E_{I'}^H$ to individual boxes reintroduces localized turns of total area $\Omega(1)$ per scale, returning to cost $O(B + J) = O(L/\log L)$.
2. **Tiny-angle circular vortices ($\theta \ll 1$, cost $\sim\theta$ per layer) + vertical shears:**
   - A full layer of $\ell^{-2}$ circular vortices of radius $\ell/2$ rotating by tiny angle $\theta \ll 1$ has total smooth flow cost $O(\theta)$ (far below $O(1)$ per scale!). Could $J$ layers of tiny-angle vortices interleaved with vertical shears of cost $B$ give cost $B + J\theta = o(L/\log L)$?
   - *Without front sweeping:* A vertical shear of slope $B/J$ per stage followed by rotation by $\theta$ multiplies wavevectors by at most $1 + O(B\theta/J)$, giving $L \lesssim J\log(1 + B\theta/J)$. Maximizing $J\log(B\theta/J)$ subject to $B + J\theta = C$ gives $L \le C/e$ (degrading to $O(L)$).
   - *With a single moving shear front:* By Theorem 1.2 (1.5), any flow pushing area $\frac{1}{2}$ across the moving front $J$ times must pay $\operatorname{cost}(b_{\mathrm{rest}}) = \Omega(J)$, regardless of the rotation angle $\theta$.
   - *With $K \approx 1/\theta$ simultaneous fronts:* A large circular vortex of radius $1/4$ and angle $\theta$ rotates points rigidly together unless separated vertically by distance $\gtrsim \delta/\theta$, so nearby pairs experience differential horizontal shift only of order $\theta$ times vertical separation, yielding the same $1 + O(B\theta)$ per-step stretch.
3. **Differential-rotation smooth vortices ($\Omega(r)$) replacing quarter turns:**
   - To refine horizontal stripes $A_{B\ell}$ to $A_\ell$ inside a disk of radius $\sim B\ell$ by differential rotation $\Theta(r)$, radial shear must wind circles by $\Delta\Theta \sim B$, requiring $r|\Theta'(r)| \sim B$ on an annulus of area $\sim (B\ell)^2$. Summing over $\sim (B\ell)^{-2}$ disks gives cost $\ge \frac{1}{\sqrt{2}}\sum \int_{B_{R_i}} r|\Theta'_i(r)|\,dw \asymp B$ at *each* scale, far worse than $O(1)$ per scale.
   - Attempting a singular $W^{1,1}$ point vortex $u(r) \sim \frac{B}{r(\log(1/r))^2}$ (which has finite $L^1$ gradient cost $O(B)$) fails because area preservation bounds the time a fluid parcel of area $a$ can dwell in $B_r$ by $O(r^2 / a)$, cancelling the $r^{-2}$ local shear rate.
4. **Exact $3$-turn Baker conjugation $F_s = \beta^{-s}\circ S_{2^{-s}}\circ\beta^s$:**
   - By Proposition 1.1, $F_s$ achieves slope-$2^s$ vertical shearing at cost $O(s)$, resolving the open realization question of `refs/neon-notes.md` §4.2 item 3. However, because $\beta^s$ maps squares of side $2^{-s}$ to $1\times 2^{-2s}$ strips, conjugating any turn inside $\beta^s$ inflates its cost by $4^s$, while interleaving turns outside $\beta^s$ pays $O(s)$ per batch of $F_s$, reducing back to $O(L/\log L)$ or $O(L)$.
5. **Localized $S_V + S_H$ stretching (Mini-Problem M, targeting the $[\sqrt{L}, L/\log L]$ gap of `refs/neon-notes.md` Theorem 5.8):**
   - Suppose $F = s_N\circ\cdots\circ s_1$ is a composition of pure vertical and horizontal shears of total cost $c = \sum_k \operatorname{TV}(g_k)$, acting on a pair measure $\pi$ of total mass $m \ll 1$ (marginals $\le \mathrm{Leb}$). Analytical estimates and numerical tests (§1.4) support the localized Loomis–Whitney conjecture
     $$
     E(\pi, F) \ :=\ \iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(Fu, Fv)}{d_\varepsilon(u, v)}\,d\pi(u, v)
     \ \lesssim\ m\log\!\left(1 + \frac{c}{m}\right) + c\sqrt{m}.
     \tag{1.6}
     $$
     Notice that a single global jump shear saturates $m\log(1 + c/m)$, while a local $\sqrt{m}\times\sqrt{m}$ checkerboard cat map saturates $c\sqrt{m}$. Summing (1.6) over $1/\ell_j$ columns ($m = \ell_j$, $c = B\ell_j$) across geometric scales $\ell_j = R^{-j}$ ($j = 1,\dots,J$) gives $\sum_j (\ell_j\log(1 + B) + B\ell_j^{3/2})\cdot \ell_j^{-1} = J\log(1+B) + B\sum_j R^{-j/2} = O(J\log B + B)$—matching $O(L/\log L)$ and showing no asymptotic advantage over single-direction sweeping.

---

### 1.4 Numerical Verification of Section 1 and Mini-Problem M [NUMERICAL]

All computations were performed with compiled C (`clang -O2 -lm`) in `scripts/verify_wave1.c` and `scripts/explore_mini_m.c`.

1. **Proposition 1.1 (3-turn Baker map $\beta$ and exact closed form $F_s$ — `scripts/verify_wave1.c`, Tests 1a–1b):**
   - Across $10{,}000$ random points in $(0,1)^2$ away from $x = 1/2$, $\max|T_4\circ T_3\circ T_2\circ T_1(x,y) - \beta(x,y)| = 1.944\times 10^{-16}$.
   - Across $s \in \{1, 2, 3, 4, 5, 6\}$ ($2{,}000$ random points each, avoiding dyadic cuts), comparing $\beta^{-s}\circ S_{2^{-s}}\circ\beta^s$ with (1.1) gave $\max\text{err}_x = 0.000\times 10^{0}$ and $\max\text{err}_y = 1.421\times 10^{-14}$.
2. **Theorem 1.2 (Sharp trace bound $\frac{\sqrt{3}}{4}$ and moving-front crossing bound — `scripts/verify_wave1.c`, Tests 2a–2b):**
   - Tested (1.3) on a $256\times 256$ grid over four mean-zero divergence-free fields: cellular flow $\psi = \frac{1}{2\pi}\sin(2\pi x)\sin(2\pi y)$ (ratio $0.24421$), sharp horizontal shear $b_1 = \tanh(20\sin(2\pi y))$ (ratio $0.56479$, approaching $\frac{1/4}{\sqrt{3}/4} = \frac{1}{\sqrt{3}} \approx 0.57735$), sharp vertical-spike cellular flow (ratio $0.14146$), and mixed spike + shear (ratio $0.17891$). All satisfied $\max_a\int_{\mathbb T}|b_1(a,y)|\,dy \le \frac{\sqrt{3}}{4}\|D_x b\|_{L^1}$.
   - Tested (1.4) on the steady cellular flow $b = 0.8(\sin(2\pi x)\cos(2\pi y), -\cos(2\pi x)\sin(2\pi y))$ with moving front $x_0(t) = 0.7 t$ ($64\times 64$ RK2 trajectories, $200$ time steps): average crossing count $= 0.70654 \le 0.7 + \frac{\sqrt{3}}{4}\operatorname{cost}(b) = 2.78534$ (ratio $0.2537$).
3. **Mini-Problem M conjecture (1.6) (`scripts/explore_mini_m.c` and `scripts/verify_wave1.c`, Test 5):**
   - Across $400$ random interleaved $S_V + S_H$ shear compositions and $4$ structured families (single-jump vertical shear, local checkerboard cat maps on $\sqrt{m}\times\sqrt{m}$ squares, alternating sawtooths, and continuous global cat maps $C^5, C^7, C^9$ on thin strips of mass $m\in\{2^{-6}, 2^{-8}, 2^{-10}\}$), every case satisfied $E(\pi, F) \le m\log(1 + c/m) + c\sqrt{m}$: single vertical jump saturated $m\log(1 + c/m)$ at ratio $0.996$, local checkerboard tracked $c\sqrt{m}$, and continuous global cat maps gave ratios $0.0538$ ($C^5$), $0.0283$ ($C^7$), and $0.0145$ ($C^9$).

---

## 2. Sharp $\Omega(L/\log L)$ Lower Bound for $m$-Phase Rational Shears and Arbitrary Localized $L\log L$ / $W^{1,p}$ ($p>1$) Smooth Flows (2026-11-26 17:02 EST)

In `refs/turns-and-shears.tex` Theorem 1 and `refs/neon-notes.md` Theorem 3.3 / Corollary 3.4, localized moves inside convex domains $\Omega_i$ were charged by $6 D_i^2 + |\Omega_i|\log^+\operatorname{Lip}_d(f_i^{-1}|_{\Omega_i})$, which diverges for smooth localized flows with unbounded gradient strain. Meanwhile, `refs/carbon-notes.md` Theorems 2.4 and 4.3–4.4 removed $\operatorname{Lip}_d$ only for radially/elliptically/convex-gauge symmetric vortices, and `refs/neon-notes.md` Theorem 5.10 handled non-symmetric localized flows only in $W^{1,p}$ for $p > 2$ (where Cooperman's functional hits the sharp Morrey threshold $p = 2$).

Here we prove a self-contained localized pair-stretching estimate (Lemma 2.2) valid for **completely arbitrary, non-symmetric smooth divergence-free flows** compactly supported in convex domains $\Omega_i$ of diameter $D_i \le 1/2$, controlled in **any $W^{1,p}$ ($p > 1$)** or in the borderline Orlicz space **$L\log L$**—breaking the $p = 2$ barrier—and derive the resulting sharp $\Omega(L/\log L)$ lower bound with $m$ phases of arbitrary primitive rational BV shears (Theorem 2.3).

### 2.1 Explicit Hardy–Littlewood Maximal Function and Localized Pair-Stretching Bounds [PROVED]

For a nonnegative $g \in L^1(\mathbb R^2)$, let $Mg(x) := \sup_{r > 0} \fint_{B_r(x)} g(y)\,dy$ be the centered Euclidean Hardy–Littlewood maximal function on $\mathbb R^2$.

**Lemma 2.1 (Explicit $L^p$ and localized $L\log L$ maximal bounds on $\mathbb R^2$).** *Let $g \in L^1(\mathbb R^2)$ be nonnegative.*
1. *(Weak-$(1,1)$ with truncation)* *For every $\lambda > 0$,*
   $$
   \big|\{x\in\mathbb R^2 : Mg(x) > \lambda\}\big| \ \le\ \frac{9}{\lambda}\|g\|_{L^1(\mathbb R^2)}
   \qquad \text{and} \qquad
   \big|\{x\in\mathbb R^2 : Mg(x) > \lambda\}\big| \ \le\ \frac{18}{\lambda}\int_{\{g > \lambda/2\}} g(y)\,dy.
   \tag{2.1}
   $$
2. *($L^p$ bound, $p > 1$)* *For every $p > 1$ and every measurable $E\subset\mathbb R^2$ with $|E| < \infty$,*
   $$
   \|Mg\|_{L^p(\mathbb R^2)} \ \le\ 2\left(\frac{9 p}{p - 1}\right)^{1/p}\|g\|_{L^p(\mathbb R^2)},
   \qquad
   \int_E Mg(x)\,dx \ \le\ 2\left(\frac{9 p}{p - 1}\right)^{1/p}|E|^{1 - 1/p}\|g\|_{L^p(\mathbb R^2)}.
   \tag{2.2}
   $$
3. *(Localized $L\log L$ bound)* *For every measurable $E\subset\mathbb R^2$ with $0 < |E| < \infty$,*
   $$
   \int_E Mg(x)\,dx \ \le\ 2\|g\|_{L^1(\mathbb R^2)} + 18\int_{\mathbb R^2} g(y)\log^+\!\left(\frac{|E|\,g(y)}{\|g\|_{L^1(\mathbb R^2)}}\right) dy
   \tag{2.3}
   $$
   *(with the right-hand side interpreted as $0$ when $\|g\|_{L^1(\mathbb R^2)} = 0$).*

*Proof.*
1. For any $\lambda > 0$, $U_\lambda := \{x\in\mathbb R^2 : Mg(x) > \lambda\}$ is open. Let $K\subset U_\lambda$ be compact; each $x\in K$ lies in an open ball $B_{r_x}(x)$ with $\int_{B_{r_x}(x)} g > \lambda|B_{r_x}(x)|$. Extract a finite subcover $B_{r_1}(x_1),\dots,B_{r_m}(x_m)$ sorted with $r_1 \ge r_2 \ge \cdots \ge r_m > 0$. Select indices $i_1 < i_2 < \cdots < i_q$ greedily ($i_1 = 1$, and $i_{k+1}$ is the smallest index $> i_k$ whose ball is disjoint from $B_{r_{i_1}}(x_{i_1}),\dots,B_{r_{i_k}}(x_{i_k})$). Every $B_{r_j}(x_j)$ meets some $B_{r_{i_k}}(x_{i_k})$ with $r_{i_k} \ge r_j$, so $B_{r_j}(x_j) \subset B_{3 r_{i_k}}(x_{i_k})$ by the triangle inequality. Thus $K \subset \bigcup_{k=1}^q B_{3 r_{i_k}}(x_{i_k})$, giving
   $$
   |K| \ \le\ \sum_{k=1}^q |B_{3 r_{i_k}}(x_{i_k})| \ =\ 9\sum_{k=1}^q |B_{r_{i_k}}(x_{i_k})| \ <\ \frac{9}{\lambda}\sum_{k=1}^q \int_{B_{r_{i_k}}(x_{i_k})} g \ \le\ \frac{9}{\lambda}\|g\|_{L^1(\mathbb R^2)}.
   $$
   Inner regularity gives $|U_\lambda| \le \frac{9}{\lambda}\|g\|_1$. Splitting $g = g\mathbf 1_{\{g\le\lambda/2\}} + g\mathbf 1_{\{g > \lambda/2\}}$ gives $M(g\mathbf 1_{\{g\le\lambda/2\}}) \le \lambda/2$ everywhere, so $\{Mg > \lambda\} \subset \{M(g\mathbf 1_{\{g > \lambda/2\}}) > \lambda/2\}$; applying the first inequality at level $\lambda/2$ gives the second inequality of (2.1).
2. By layer-cake integration, (2.1), and Tonelli's theorem,
   $$
   \int_{\mathbb R^2} (Mg)^p \ =\ \int_0^\infty p\lambda^{p-1}|U_\lambda|\,d\lambda \ \le\ 18 p\int_{\mathbb R^2} g(y)\left(\int_0^{2g(y)}\lambda^{p-2}\,d\lambda\right) dy \ =\ \frac{18 p}{p - 1}\,2^{p-1}\|g\|_{L^p(\mathbb R^2)}^p.
   $$
   Taking $p$-th roots (noting $(18\cdot 2^{p-1})^{1/p} = 2\cdot 9^{1/p}$) yields the first inequality of (2.2), and Hölder's inequality on $E$ gives the second.
3. If $\|g\|_1 = 0$ then $Mg \equiv 0$. Otherwise set $\lambda_0 := \frac{2\|g\|_1}{|E|} > 0$. By layer-cake integration and (2.1),
   $$
   \int_E Mg \ \le\ \lambda_0|E| + \int_{\lambda_0}^\infty |U_\lambda|\,d\lambda
   \ \le\ 2\|g\|_1 + 18\int_{\mathbb R^2} g(y)\left(\int_{\lambda_0}^{\max(\lambda_0, 2g(y))}\frac{d\lambda}{\lambda}\right) dy,
   $$
   which equals (2.3) since $\frac{2 g(y)}{\lambda_0} = \frac{|E|\,g(y)}{\|g\|_1}$. $\square$

**Lemma 2.2 (Localized pair-stretching for arbitrary smooth divergence-free flows on convex domains).** *Let $\Omega\subset\mathbb T^2$ be the injective projection of an open bounded convex set $\widehat\Omega\subset\mathbb R^2$ of Euclidean diameter $D \le 1/2$. Let $w\in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ be divergence-free with $\operatorname{supp}(w(t, \cdot))\subset\Omega$ for all $t\in[0,1]$, let $\Phi$ be its time-one map, and set $\Psi := \Phi^{-1}$. Define the localized $L\log L$ and $W^{1,p}$ ($p > 1$) charges*
$$
\mathcal C_{L\log L}(w, \Omega) \ :=\ 32\,\operatorname{cost}(w) + 288\int_0^1 \int_\Omega |D_x w(t, z)|_F\log^+\!\left(\frac{|\Omega|\,|D_x w(t, z)|_F}{\|D_x w(t)\|_{L^1(\Omega)}}\right) dz\,dt,
$$
$$
\mathcal C_p(w, \Omega) \ :=\ 32\left(\frac{9 p}{p - 1}\right)^{1/p}|\Omega|^{1 - 1/p}\int_0^1 \|D_x w(t)\|_{L^p(\Omega)}\,dt \qquad (p > 1).
$$
*Then for every $\varepsilon \ge 0$ ($d_0 := d$) and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\pi_1, \pi_2 \le \mathrm{Leb}$,*
$$
\iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(\Psi u, \Psi v)}{d_\varepsilon(u, v)}\,d\pi(u, v)
\ \le\ 6 D^2 + \min\!\left\{\mathcal C_{L\log L}(w, \Omega),\ \inf_{p > 1}\mathcal C_p(w, \Omega)\right\}.
\tag{2.4}
$$

*Proof.* Since $D \le 1/2$, any $\hat u, \hat v\in\widehat\Omega$ satisfy $|\hat u - \hat v + n| \ge |n| - |\hat u - \hat v| \ge 1 - 1/2 \ge |\hat u - \hat v|$ for all $n\in\mathbb Z^2\setminus\{0\}$, so $\widehat\Omega$ embeds isometrically into $(\mathbb T^2, d)$. Also $\log^+\frac{\max(b,\varepsilon)}{\max(a,\varepsilon)} \le \log^+\frac{b}{a}$ for all $a, b > 0$ and $\varepsilon \ge 0$, so it suffices to bound $\log^+\frac{d(\Psi u, \Psi v)}{d(u, v)}$ (interpreted as $0$ when $u = v$). Split $\mathbb T^2\times\mathbb T^2$ into three parts:

1. *Both outside ($u, v\notin\Omega$):* $\Psi u = u$ and $\Psi v = v$, contributing $0$.
2. *Crossing pairs ($u\in\Omega, v\notin\Omega$ or $u\notin\Omega, v\in\Omega$):* Suppose $u\in\Omega$ and $v\notin\Omega$, and put $\ell(u) := \operatorname{dist}(u, \partial\Omega) = \operatorname{dist}(\hat u, \partial\widehat\Omega) \in (0, D/2]$. Since $\Psi u\in\Omega$ and $\Psi v = v$, we have $d(\Psi u, u) \le D$ and $d(u, v) \ge \ell(u)$, so by the triangle inequality
   $$
   \log^+\frac{d(\Psi u, \Psi v)}{d(u, v)} \ \le\ \log\!\left(1 + \frac{D}{d(u, v)}\right) \ \le\ \log\!\left(1 + \frac{D}{\ell(u)}\right).
   $$
   For each $s\in(0, D/2)$, the inner parallel set $\widehat\Omega_s := \{x\in\widehat\Omega : \ell(x) > s\}$ is convex and contained in $\widehat\Omega$, so its perimeter satisfies $\mathcal H^1(\partial\widehat\Omega_s) \le \mathcal H^1(\partial\widehat\Omega) \le \pi D$ (by Cauchy's projection formula, $\mathcal H^1(\partial\widehat\Omega) = \frac{1}{2}\int_0^{2\pi}\operatorname{width}_\theta(\widehat\Omega)\,d\theta \le \pi D$). Since $|\nabla\ell| = 1$ a.e. on $\widehat\Omega$, the coarea formula yields $|\{\ell < r\}| = \int_0^r \mathcal H^1(\{\ell = s\})\,ds \le \pi D r$ for all $r\in(0, D/2]$, and in particular $|\widehat\Omega| = |\{\ell < D/2\}| \le \frac{\pi}{2} D^2$. Writing $\log(1 + D/\ell) = \log 3 + \int_\ell^{D/2}\frac{D}{r(D + r)}\,dr$ and applying Tonelli gives
   $$
   \int_{\widehat\Omega} \log\!\left(1 + \frac{D}{\ell(x)}\right) dx
   \ =\ |\widehat\Omega|\log 3 + \int_0^{D/2}\frac{D}{r(D + r)}|\{\ell < r\}|\,dr
   \ \le\ \pi D^2\left(\frac{1}{2}\log 3 + \log\frac{3}{2}\right)
   \ <\ 3 D^2.
   $$
   Since $\pi_1, \pi_2 \le \mathrm{Leb}$, summing $\{u\in\Omega, v\notin\Omega\}$ and $\{u\notin\Omega, v\in\Omega\}$ contributes at most $6 D^2$.
3. *Both inside ($u, v\in\Omega$, $u \ne v$):* Let $\hat w(t, \cdot) \in C_c^\infty(\widehat\Omega; \mathbb R^2)$ be the zero-extended lift of the reversed field $-w(1 - t, \cdot)$, with flow $\widehat\Psi_t : \mathbb R^2\to\mathbb R^2$ ($\widehat\Psi_t(\widehat\Omega) = \widehat\Omega$, area-preserving, and $\widehat\Psi_1$ lifts $\Psi|_\Omega$). First we establish the elementary Crippa–De Lellis pointwise difference bound: for any $v\in C_c^\infty(\mathbb R^2; \mathbb R^2)$ and distinct $x, y\in\mathbb R^2$ with $r := |x - y| > 0$, setting $m := (x + y)/2$ (so $B_{r/2}(m)\subset B_r(x)\cap B_r(y)$) and averaging $|v(x) - v(y)| \le |v(\zeta) - v(x)| + |v(\zeta) - v(y)|$ over $\zeta\in B_{r/2}(m)$ gives, via $z = x + s(\zeta - x)$ ($d\zeta = s^{-2}\,dz$, $s > |z - x|/r$, $z\in B_r(x)$),
   $$
   \frac{4}{\pi r^2}\int_{B_{r/2}(m)} |v(\zeta) - v(x)|\,d\zeta
   \ \le\ \frac{4}{\pi r^2}\int_{B_r(x)} |Dv(z)|_F\,|z - x|\left(\int_{|z-x|/r}^1 s^{-3}\,ds\right) dz
   \ \le\ \frac{2}{\pi}\int_{B_r(x)} \frac{|Dv(z)|_F}{|z - x|}\,dz.
   $$
   Splitting $B_r(x)$ into dyadic annuli $A_k := B_{2^{-k} r}(x)\setminus B_{2^{-k-1} r}(x)$ ($k\ge 0$) gives
   $$
   \int_{B_r(x)}\frac{|Dv(z)|_F}{|z - x|}\,dz
   \ \le\ \sum_{k=0}^\infty \frac{\pi(2^{-k} r)^2}{2^{-k-1} r}\,M(|Dv|_F)(x)
   \ =\ 4\pi r\,M(|Dv|_F)(x),
   $$
   so adding the symmetric $y$ estimate yields $|v(x) - v(y)| \le 8|x - y|(M(|Dv|_F)(x) + M(|Dv|_F)(y))$.

   Now put $r(t) := |\widehat\Psi_t(\hat u) - \widehat\Psi_t(\hat v)| > 0$ for $t\in[0, 1]$. By the above bound at $v = \hat w(t, \cdot)$,
   $$
   \log^+\frac{d(\Psi u, \Psi v)}{d(u, v)} \ =\ \log^+\frac{r(1)}{r(0)}
   \ \le\ \int_0^1 \frac{|\hat w(t, \widehat\Psi_t\hat u) - \hat w(t, \widehat\Psi_t\hat v)|}{r(t)}\,dt
   \ \le\ 8\int_0^1 \Big(M(|D_x\hat w(t)|_F)(\widehat\Psi_t\hat u) + M(|D_x\hat w(t)|_F)(\widehat\Psi_t\hat v)\Big)\,dt.
   $$
   Integrating over $(u, v)\in\Omega\times\Omega$ against $\pi$, using $\pi_1, \pi_2 \le \mathrm{Leb}$, area preservation of $\widehat\Psi_t$ on $\widehat\Omega$, and the time change $t \mapsto 1 - t$ yields
   $$
   \iint_{\Omega\times\Omega} \log^+\frac{d(\Psi u, \Psi v)}{d(u, v)}\,d\pi(u, v)
   \ \le\ 16\int_0^1 \int_{\widehat\Omega} M\big(|D_x\hat w(1 - t)|_F\big)(x)\,dx\,dt.
   $$
   Applying Lemma 2.1 (2.2) and (2.3) with $E = \widehat\Omega$ at each $t\in[0, 1]$ (since $\operatorname{supp}(|D_x\hat w(1-t)|_F)\subset\widehat\Omega$) and adding Step 2 proves (2.4). $\square$

---

### 2.2 Sharp $\Omega(L/\log L)$ Lower Bound for $m$-Phase Rational BV Shears + Localized $L\log L$/$W^{1,p}$ Flows [PROVED]

**Theorem 2.3 (Multi-phase rational BV shears + arbitrary localized $L\log L$/$W^{1,p}$ smooth flows, circular vortices, and convex bi-Lipschitz maps).** *Let $\kappa\in(0, 1/2)$, $0\le\eta\le\kappa/8$, and $0 < \varepsilon < \kappa/16$ ($L := \log(1/\varepsilon)$). Suppose $F = F_m\circ\cdots\circ F_1$ ($m\ge 1$) is a composition of $m$ phases, where each phase $F_q$ is a finite composition of area-preserving bijections on $\mathbb T^2$ of two classes:*
- ***Rational BV shears in a single phase direction $k_q\in\mathbb Z^2\setminus\{0\}$ (primitive), $e_q := k_q^\perp/|k_q|$:*** *$f_j(z) = z + e_q\,g_j(k_q\cdot z)\bmod\mathbb Z^2$ with $g_j \in BV(\mathbb T)$ and cost $a_j := |k_q|\operatorname{TV}(g_j)$; let $A_{S, q}$ be the sum of $a_j$ in phase $q$ and $A_S := \sum_{q=1}^m A_{S, q}$.*
- ***Localized convex-domain moves ($i\in\mathcal L_q$):*** *each $f_i$ fixes $\mathbb T^2\setminus\Omega_i$ pointwise, where $\Omega_i\subset\mathbb T^2$ is the injective projection of an open bounded convex set $\widehat\Omega_i\subset\mathbb R^2$ of diameter $D_i \le 1/2$, and $f_i$ is one of:*
  1. *the time-one map of an arbitrary smooth divergence-free velocity field $w_i$ compactly supported in $\Omega_i$, with charge $c(f_i) := 6 D_i^2 + \min\{\mathcal C_{L\log L}(w_i, \Omega_i),\ \inf_{p > 1}\mathcal C_p(w_i, \Omega_i)\}$;*
  2. *the time-one map of a smooth circular vortex $b_i$ supported in an open disk $\Omega_i = B_{R_i}(c_i)$ ($R_i \le 1/4$), with charge $c(f_i) := 7 R_i^2 + 19\operatorname{cost}(b_i)$ (pure $L^1$ flow cost);*
  3. *an area-preserving bi-Lipschitz map on $\Omega_i$, with charge $c(f_i) := 6 D_i^2 + |\Omega_i|\log^+\operatorname{Lip}_d(f_i^{-1}|_{\Omega_i})$.*

*Set $\widetilde A_{\mathrm{loc}, q} := \sum_{i\in\mathcal L_q} c(f_i)$, $\widetilde A_{\mathrm{loc}} := \sum_{q=1}^m \widetilde A_{\mathrm{loc}, q}$, $A_{\mathrm{area}} := \sum_{q=1}^m \sum_{i\in\mathcal L_q} |\Omega_i| \le \frac{1}{2}\widetilde A_{\mathrm{loc}}$, and $M := m + A_{\mathrm{area}}$. If $|F(A_1)\triangle E| \le \eta$ for a set $E\subset\mathbb T^2$ that is $\kappa$-mixed at scale $\varepsilon$, then*
$$
\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon}
\ \le\ \widetilde A_{\mathrm{loc}} + 2 M\left(1 + \log\!\left(1 + \frac{4(1 + 3 L) A_S}{M}\right)\right).
\tag{2.5}
$$
*If moreover $\varepsilon < (\kappa/16)^2$, then*
$$
m + \widetilde A_{\mathrm{loc}} + A_S \ >\ \frac{\kappa L}{16\big(3 + 2\log(1 + 16 L)\big)},
\tag{2.6}
$$
*with all constants completely independent of the shear vectors $k_1,\dots,k_m$.*

*Proof.*
**Step 1 (Scale-$\varepsilon$ pair measure).** Exactly as in `refs/turns-and-shears.tex` (proof of Theorem 1), let $B_\kappa := (\mathbb R/\mathbb Z)\times[\kappa/16,\, 1/2 - \kappa/16]\subset A_1$ and define the measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with density $(\pi\varepsilon^2)^{-1}$ on $\{(u, v) : d(u, v) < \varepsilon,\ u\in E\cap F(A_1),\ F^{-1}(u)\in B_\kappa,\ v\notin E\cup F(A_1)\}$ and $0$ elsewhere. Then $\pi_1, \pi_2 \le \mathrm{Leb}$, $\pi(\mathbb T^2\times\mathbb T^2) \ge \kappa(\frac{1}{2} - \eta) - \eta - \frac{\kappa}{8} > \frac{\kappa}{8}$, and on $\operatorname{supp}(\pi)$ we have $d_\varepsilon(u, v) = \varepsilon$ and $d_\varepsilon(F^{-1} u, F^{-1} v) \ge \kappa/16 > \varepsilon$.

**Step 2 (Single-phase pair-stretching bound).** Fix a phase $q\in\{1,\dots,m\}$ with direction $k := k_q\in\mathbb Z^2\setminus\{0\}$ ($|k|\ge 1$) and $e := k^\perp/|k|$, and write $F_q^{-1} = \phi_N\circ\cdots\circ\phi_1$ where each $\phi_r$ is either the inverse of a localized move in $\mathcal L_q$ (supported in $\Omega_r$, with charge $c_r$) or a shear $z\mapsto z + e\,\tilde g_r(k\cdot z)\bmod\mathbb Z^2$ ($\tilde g_r = -g_r$, variation measure $\omega_r(\Gamma) := |k|\,|D\tilde g_r|(\Gamma)$, $\omega_r(\mathbb T) \le a_r$). Let $\mu$ be any positive Borel measure on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le\mathrm{Leb}$.

Set $s(z) := k\cdot z\bmod 1\in\mathbb T$. Because $k$ is primitive, there exists $U\in\mathrm{SL}_2(\mathbb Z)$ with first row $k$, so $z\mapsto s(z)$ pushes Lebesgue measure on $\mathbb T^2$ forward to Lebesgue measure on $\mathbb T$. Let $\Sigma\subset\mathbb T$ be the countable set of discontinuity points of all $\tilde g_r$; since each $\phi_r$ preserves area, the set $\mathcal N$ of points $z\in\mathbb T^2$ whose trajectory $z_0 = z$, $z_r = \phi_r(z_{r-1})$ ever satisfies $s(z_r)\in\Sigma$ has measure zero, so $\mu((\mathcal N\times\mathbb T^2)\cup(\mathbb T^2\times\mathcal N)) = 0$.

For each $z\in\mathbb T^2$, let $\Lambda(z) := \{r\in\{1,\dots,N\} : \phi_r\text{ is localized and } z_{r-1}\in\Omega_r\}$. Splitting the steps $1,\dots,N$ into $\Lambda(z)\cup\Lambda(w)$ and the shear-only intervals strictly between consecutive elements $a_1 < a_2$ of $\{0\}\cup\Lambda(z)\cup\Lambda(w)\cup\{N+1\}$ gives
$$
\log\frac{d_\varepsilon(z_N, w_N)}{d_\varepsilon(z_0, w_0)}
\ =\ \sum_{r\in\Lambda(z)\cup\Lambda(w)} \log\frac{d_\varepsilon(z_r, w_r)}{d_\varepsilon(z_{r-1}, w_{r-1})}
\ +\ \sum_{a_1 < a_2} \log\frac{d_\varepsilon(z_{a_2-1}, w_{a_2-1})}{d_\varepsilon(z_{a_1}, w_{a_1})}.
\tag{2.7}
$$
- *First sum (localized moves):* For each localized step $r$, the integrand vanishes off $\{r\in\Lambda(z)\cup\Lambda(w)\}$, and the pushforward $\mu_{r-1}$ of $\mu$ under $(z, w)\mapsto(z_{r-1}, w_{r-1})$ has both marginals $\le\mathrm{Leb}$. Applying Lemma 2.2 (type 1), `refs/carbon-notes.md` Lemma 2.2 (type 2), or `refs/neon-notes.md` Theorem 3.1 (type 3; note also Lemma 2.2 Step 2 gives $6 D_r^2$ for crossing pairs and $|\Omega_r|\log^+\operatorname{Lip}_d$ for interior pairs) bounds the integral of the $r$-th term by $c_r$. Summing over $r$ yields at most $\widetilde A_{\mathrm{loc}, q}$.
- *Second sum (rational shears with $|k|$-cancellation):* Let $\mathcal D$ consist of $\mathbb T$ together with, for every integer $j\ge 1$ with $2^{-j} > 2\varepsilon$, the shifted dyadic arcs $[i 2^{-j}, (i+1)2^{-j})$ and $[(i + 1/2)2^{-j}, (i + 3/2)2^{-j})$ ($0\le i < 2^j$). There are fewer than $\log_2(1/\varepsilon) = L/\log 2 < \frac{3}{2} L$ such $j$, so $\mathcal D$ consists of $\mathbb T$ and fewer than $3 L$ partitions of $\mathbb T$. For $0\le a_1 < a_2\le N+1$, set $\omega(a_1, a_2; \Gamma) := \sum_{a_1 < r < a_2, \text{ shear}}\omega_r(\Gamma)$ and $\omega^*(a_1, a_2; s_0) := \max_{\Gamma\in\mathcal D,\, s_0\in\Gamma}\frac{\omega(a_1, a_2; \Gamma)}{|\Gamma|}$.

  Fix $z, w\notin\mathcal N$ and consecutive elements $a_1 < a_2$ of $\{0\}\cup\Lambda(z)\cup\Lambda(w)\cup\{N+1\}$. Assume first $a_1\in\{0\}\cup\Lambda(z)$, and let $a_3$ be the least element of $\Lambda(z)\cup\{N+1\}$ larger than $a_1$ (so $a_2 \le a_3$). On steps $a_1 < r < a_2$, every $\phi_r$ is a shear along $e\perp k$ or a localized map fixing $z_{r-1}, w_{r-1}$, so $s_1 := s(z_{a_1})$ and $s_2 := s(w_{a_1})$ stay constant and the net relative shift along $e$ is $\Delta := \big|\sum_{a_1 < r < a_2}(\tilde g_r(s_1) - \tilde g_r(s_2))\big|$. Lifting $z_{a_1}, w_{a_1}$ at Euclidean distance $d(z_{a_1}, w_{a_1})$ gives $\delta := d_{\mathbb T}(s_1, s_2) \le |k|\,d(z_{a_1}, w_{a_1}) \le |k|\,d_\varepsilon(z_{a_1}, w_{a_1})$. Set $\tilde r := \max(\delta, \min(|k|\varepsilon, 1/4))$, so $\tilde r \le |k|\,d_\varepsilon(z_{a_1}, w_{a_1})$. Let $\gamma\subset\mathbb T$ be a shortest open arc between $s_1$ and $s_2$ (empty if $s_1 = s_2$), so $\Delta \le \frac{1}{|k|}\omega(a_1, a_2; \gamma)$.
  - If $\tilde r \ge 1/4$, put $\Gamma := \mathbb T\in\mathcal D$ ($|\Gamma| = 1 \le 4\tilde r$).
  - If $\tilde r < 1/4$, then $|k|\varepsilon < 1/4$, so $\tilde r \ge |k|\varepsilon \ge \varepsilon$. Choosing $j\ge 1$ with $2^{-j-2} \le \tilde r < 2^{-j-1}$ gives $2^{-j} > 2\varepsilon$ and $|\gamma| = \delta \le \tilde r < 2^{-j-1}$, so $\overline{\gamma}$ lies inside some shifted dyadic arc $\Gamma\in\mathcal D$ of length $|\Gamma| = 2^{-j} \le 4\tilde r$.

  In both cases $s_1\in\Gamma$, $\gamma\subset\Gamma$, and the factor $|k|$ cancels identically:
  $$
  \frac{\Delta}{d_\varepsilon(z_{a_1}, w_{a_1})} \ \le\ \frac{\frac{1}{|k|}\omega(a_1, a_3; \Gamma)}{\tilde r / |k|} \ \le\ 4\,\frac{\omega(a_1, a_3; \Gamma)}{|\Gamma|} \ \le\ 4\,\omega^*(a_1, a_3; s(z_{a_1})).
  $$
  Hence $\log\frac{d_\varepsilon(z_{a_2-1}, w_{a_2-1})}{d_\varepsilon(z_{a_1}, w_{a_1})} \le \log(1 + 4\omega^*(a_1, a_3; s(z_{a_1})))$, and symmetrically for $w$ if $a_1\in\Lambda(w)\setminus\Lambda(z)$. Defining $\Theta(z) := \sum_{a_1 < a_3}\log(1 + 4\omega^*(a_1, a_3; s(z_{a_1})))$ over consecutive elements of $\{0\}\cup\Lambda(z)\cup\{N+1\}$, the second sum in (2.7) is bounded pointwise by $\Theta(z) + \Theta(w)$, whose $\mu$-integral is at most $2\int_{\mathbb T^2}\Theta(z)\,dz$.

  Now apply the greedy checkpoint bound of `refs/turns-and-shears.tex` Step 3: for each fixed $\Gamma\in\mathcal D$ and $\lambda > 0$, define $k_0 := 0$ and recursively let $k_n$ be the least $r > k_{n-1}$ with $\omega(k_{n-1}, r + 1; \Gamma) > \lambda|\Gamma|$ (at most $\frac{\omega(0, N+1; \Gamma)}{\lambda|\Gamma|}$ checkpoints). Every consecutive pair $a_1 < a_3$ with $\omega(a_1, a_3; \Gamma) > \lambda|\Gamma|$ must contain some $k_n$ strictly between $a_1$ and $a_3$, and at that checkpoint $s(z_{k_n}) = s(z_{a_1})$. Since $z\mapsto z_{k_n}$ preserves area and $s_\#\mathrm{Leb}_{\mathbb T^2} = \mathrm{Leb}_{\mathbb T}$, $|\{z\in\mathbb T^2 : s(z_{k_n})\in\Gamma\}| = |\Gamma|$. Summing over $n$ and over $\Gamma\in\mathcal D$ yields
  $$
  \int_{\mathbb T^2} \#\big\{a_1 : \omega^*(a_1, a_3; s(z_{a_1})) > \lambda\big\}\,dz \ \le\ \frac{(1 + 3 L) A_{S, q}}{\lambda} \qquad \forall\,\lambda > 0.
  $$
  Set $M_q := 1 + \sum_{i\in\mathcal L_q}|\Omega_i| = \int_{\mathbb T^2}(1 + \#\Lambda(z))\,dz$. Writing $\log(1 + 4 y) = \int_0^y \frac{4}{1 + 4\lambda}\,d\lambda$ and splitting at $\lambda_0 := \frac{(1 + 3 L) A_{S, q}}{M_q}$ (trivial if $A_{S, q} = 0$) yields
  $$
  \int_{\mathbb T^2}\Theta(z)\,dz
  \ \le\ \int_0^{\lambda_0}\frac{4 M_q}{1 + 4\lambda}\,d\lambda + \int_{\lambda_0}^\infty \frac{4(1 + 3 L) A_{S, q}}{\lambda(1 + 4\lambda)}\,d\lambda
  \ \le\ M_q\left(1 + \log\!\left(1 + \frac{4(1 + 3 L) A_{S, q}}{M_q}\right)\right).
  $$

**Step 3 (Telescoping across $m$ phases and explicit inversion).** Telescope $\log\frac{d_\varepsilon(F^{-1}u, F^{-1}v)}{d_\varepsilon(u, v)}$ across $F^{-1} = F_1^{-1}\circ\cdots\circ F_m^{-1}$ with the area-preserving pushforwards of $\pi$ from Step 1, apply Step 2 to each phase $q = 1,\dots,m$, and apply Jensen's inequality with weights $M_q / M$ ($M = \sum_{q=1}^m M_q = m + A_{\mathrm{area}}$) to the concave function $t\mapsto \log(1 + 4(1 + 3 L) t)$:
$$
\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon}
\ <\ \widetilde A_{\mathrm{loc}} + 2 M\left(1 + \log\!\left(1 + \frac{4(1 + 3 L) A_S}{M}\right)\right),
$$
proving (2.5). Note that for every convex $\Omega_i$ of diameter $D_i$, $\widehat\Omega_i$ lies in an axis-parallel square of side $D_i$, so $|\Omega_i| \le D_i^2 \le \frac{1}{6} c(f_i)$ for types 1 and 3, while for type 2, $|B_{R_i}| = \pi R_i^2 < \frac{1}{2}\cdot 7 R_i^2 \le \frac{1}{2} c(f_i)$; hence $A_{\mathrm{area}} \le \frac{1}{2}\widetilde A_{\mathrm{loc}}$. Setting $S := m + \widetilde A_{\mathrm{loc}} + A_S \ge 1$, we have $M \le m + \frac{1}{2}\widetilde A_{\mathrm{loc}} \le S$ and $A_S \le S$. Since $\theta\mapsto\theta(1 + \log(1 + \theta_0/\theta))$ is increasing on $(0,\infty)$, when $\varepsilon < (\kappa/16)^2$ (so $\log\frac{\kappa}{16\varepsilon} > \frac{1}{2} L$ and $L > 2\log 32 > 1$, hence $5 + 12 L < 1 + 16 L$) we obtain
$$
\frac{\kappa}{16} L \ <\ \widetilde A_{\mathrm{loc}} + 2 S\big(1 + \log(5 + 12 L)\big) \ <\ S\big(3 + 2\log(1 + 16 L)\big),
$$
proving (2.6). $\square$

### 2.3 Numerical Verification of Lemma 2.2 [NUMERICAL]

In `scripts/verify_wave1.c` (Test 3), we tested Lemma 2.2 on a genuinely non-symmetric smooth dual-vortex velocity field $w = \nabla^\perp\psi$ compactly supported in a square $\Omega = (-L_{\mathrm{box}}/2, L_{\mathrm{box}}/2)^2$ ($L_{\mathrm{box}} = 0.25$, $D = 0.25\sqrt{2}$), with stream function $\psi(u, v) = 0.35\,L_{\mathrm{box}}^2 (1 - u^2)^3 (1 - v^2)^3 (u + 0.4 v^2)$ ($u = 2x/L_{\mathrm{box}}, v = 2y/L_{\mathrm{box}}$). Evaluating $|D_x w|_F$ on a $128\times 128$ grid and the pair-stretching integral by Monte Carlo ($6{,}000$ pairs at separation $h_0 = 0.002$, $40$ RK2 time steps) gave:
- $\mathrm{LHS} = 0.03019$, well below all three bounds of (2.4): $6 D^2 + \mathcal C_{L\log L} = 18.392$, $6 D^2 + \mathcal C_{1.5} = 45.265$, and $6 D^2 + \mathcal C_{2.0} = 23.221$.

---

## 3. Unconditional Continuous-Time $\Omega(\log L)$ Lower Bound for Simultaneous Moving Smooth Circular Vortices, $K$-Shears, and $W^{1,p}$ ($p > 2$) Flows (2026-11-26 17:02 EST; citation note added 2026-11-26 17:20 EST)

*(Citation note, 2026-11-26 17:20 EST, per `referee.md` Entry 1, item 7: For circular vortices alone, a lower bound of order $\log\log(1/\varepsilon) = \log L$ for all radii was already recorded in `refs/earlier-attempts.md` ("Integrating over all scales the speed that a coarser approximation of the velocity discards gives a lower bound of order $\log\log(1/\varepsilon)$ for circular vortices at all radii"). The structural hypotheses listed below refer specifically to the sharper $\Omega(L)$ and $\Omega(\sqrt{L})$ bounds in `refs/carbon-notes.md` and `refs/neon-notes.md`; what is new in Theorem 3.2 is extending the unconditional $\Omega(\log L)$ bound to arbitrary simultaneous continuous-time superpositions of all-radii moving circular vortices with $K$-shears and $W^{1,p}$ ($p>2$) flows, together with the explicit interpolation (3.5) that continuously recovers $\Omega(L)$ as $A_V\to 0$.)*

Among sharper bounds for multi-scale smooth circular vortices in `refs/carbon-notes.md` and `refs/neon-notes.md`, each required additional structural hypotheses:
- `refs/carbon-notes.md` Theorem 2.5 required bounding the number $N$ of discrete vortex/shear steps;
- `refs/carbon-notes.md` Corollary 3.2 allowed arbitrary continuous-time simultaneous moving vortices and $K$-shears, but required either a uniform minimum core radius $r_{\min} > 0$ or a small-radius variation decay bound $\rho\,\sigma((0, \rho]) \le C_*(1 + A_V)$;
- `refs/neon-notes.md` Theorem 5.9 required a uniform core radius cutoff $r_0 > 0$, while Theorem 5.10 treated discrete sequential vortices with a fixed inner core ratio $\alpha \in (0, 1]$ and charged both flow cost $A_V$ and swept area $A_{\mathrm{area}}$.

By combining an exact $C^\infty$ integral radial split (Lemma 3.1, which decomposes every smooth circular vortex at any radius $r_*$ into an outer macroscopic-core vortex and an inner $L^1$-small vortex with **zero cutoff-derivative penalty**) with a $Q$-band Push-vs-Freeze optimization of Cooperman's moving-disk functional (`refs/neon-notes.md` Theorem 5.5 and Lemmas 5.9a–5.9b), we eliminate **every** core-radius, inner-core-ratio, small-radius-decay, swept-area, and switching-count hypothesis simultaneously, obtaining an **unconditional** $\Omega(\log L) = \Omega(\log\log(1/\varepsilon))$ lower bound in pure continuous-time $L^1$ flow cost (which also recovers the full $\Omega(L)$ rate continuously as $A_V\to 0$).

### 3.1 Exact $C^\infty$ Integral Radial Split and Unconditional Continuous-Time $\Omega(\log L)$ Theorem [PROVED]

**Lemma 3.1 ($C^\infty$ integral radial split with zero cutoff-derivative cost).** *Fix a smooth nondecreasing cutoff $\chi\in C^\infty(\mathbb R; [0, 1])$ with $\chi(u) = 0$ for $u\le 1/2$ and $\chi(u) = 1$ for $u \ge 1$. Let $v(t, z) = \Omega(t, |\hat z - \hat c(t)|)\,J(\hat z - \hat c(t))$ be a smooth divergence-free moving circular vortex on $[0, 1]\times\mathbb T^2$, meaning $c\in C^\infty([0, 1]; \mathbb T^2)$ and $(t, x)\mapsto \Omega(t, |x|) J x$ belongs to $C^\infty([0, 1]\times\mathbb R^2; \mathbb R^2)$ and vanishes for $|x| \ge 1/4$ (with $v(t, z) = 0$ for $d(z, c(t))\ge 1/4$). For any $r_*\in(0, 1/4]$, define for $r\in[0, 1/4]$*
$$
\Omega_{\mathrm{out}}(t, r) \ :=\ -\int_r^{1/4} \chi\!\left(\frac{s}{r_*}\right)\partial_s\Omega(t, s)\,ds,
\qquad
\Omega_{\mathrm{in}}(t, r) \ :=\ \Omega(t, r) - \Omega_{\mathrm{out}}(t, r),
\tag{3.1}
$$
*and set $v_{\mathrm{out}}(t, z) := \Omega_{\mathrm{out}}(t, |\hat z - \hat c(t)|)\,J(\hat z - \hat c(t))$ and $v_{\mathrm{in}}(t, z) := \Omega_{\mathrm{in}}(t, |\hat z - \hat c(t)|)\,J(\hat z - \hat c(t))$ inside $B_{1/4}(c(t))$ ($0$ outside). Then:*
1. *$v_{\mathrm{out}}$ and $v_{\mathrm{in}}$ are smooth divergence-free velocity fields on $[0, 1]\times\mathbb T^2$ with $v = v_{\mathrm{out}} + v_{\mathrm{in}}$ and $\operatorname{supp}(v_{\mathrm{out}}(t, \cdot))\subset B_{1/4}(c(t))$, $\operatorname{supp}(v_{\mathrm{in}}(t, \cdot))\subset B_{r_*}(c(t))$.*
2. *For all $(t, r)\in[0, 1]\times(0, 1/4]$,*
   $$
   \partial_r\Omega_{\mathrm{out}}(t, r) \ =\ \chi\!\left(\frac{r}{r_*}\right)\partial_r\Omega(t, r)
   \qquad \text{and} \qquad
   \partial_r\Omega_{\mathrm{in}}(t, r) \ =\ \left(1 - \chi\!\left(\frac{r}{r_*}\right)\right)\partial_r\Omega(t, r).
   \tag{3.2}
   $$
   *In particular, $\partial_r\Omega_{\mathrm{out}}(t, r) = 0$ for $r \le r_*/2$, and $|\partial_r\Omega_{\mathrm{out}}(t, r)| \le \mathbf 1_{\{r > r_*/2\}}|\partial_r\Omega(t, r)|$.*
3. *For every $t\in[0, 1]$,*
   $$
   \|v_{\mathrm{in}}(t)\|_{L^1(\mathbb T^2)} \ \le\ \frac{2\pi}{3}\int_0^{r_*} s^3\,|\partial_s\Omega(t, s)|\,ds.
   \tag{3.3}
   $$

*Proof.*
1. Since $(t, x)\mapsto \Omega(t, |x|) J x$ is $C^\infty$ on $[0,1]\times\mathbb R^2$ and vanishes for $|x|\ge 1/4$, on $[0,1]\times[r_*/4, \infty)$ we have $\Omega(t, s) = s^{-1}\,v(t, c(t) + (s, 0))\cdot(0, 1) \in C^\infty$, with $\Omega(t, s) = 0$ for $s\ge 1/4$. For $|x| < r_*/2$, $\chi(s/r_*) = 0$ on $[0, r_*/2]$, so $\Omega_{\mathrm{out}}(t, |x|) = -\int_{r_*/2}^{1/4}\chi(s/r_*)\partial_s\Omega(t, s)\,ds =: \alpha(t) \in C^\infty([0,1])$ is independent of $x$, whence $v_{\mathrm{out}}(t, x) = \alpha(t) J x$ is $C^\infty$ on $[0,1]\times\{|x| < r_*/2\}$. On $[0,1]\times\{|x| > r_*/4\}$, $|x|$ is smooth and $\chi(s/r_*)\partial_s\Omega(t, s)$ is smooth and vanishes for $s\ge 1/4$, so $v_{\mathrm{out}}$ is $C^\infty$ on $[0,1]\times\mathbb T^2$ and supported in $B_{1/4}(c(t))$. Since $\Omega(t, 1/4) = 0$, for $r\ge r_*$ we have $\chi(s/r_*) \equiv 1$ on $[r, 1/4]$, giving $\Omega_{\mathrm{out}}(t, r) = -\int_r^{1/4}\partial_s\Omega(t, s)\,ds = \Omega(t, r)$ and hence $\Omega_{\mathrm{in}}(t, r) = 0$. Thus $v_{\mathrm{in}} = v - v_{\mathrm{out}}$ is $C^\infty$ and supported in $B_{r_*}(c(t))$. Both fields are radial rotations of the form $\tilde\Omega(t, |x|) J x$, so $\operatorname{div}_x(\tilde\Omega(t, |x|) J x) = \partial_r\tilde\Omega\cdot\frac{x}{|x|}\cdot J x + \tilde\Omega\operatorname{div}(J x) = 0$.
2. Differentiating (3.1) in $r\in(0, 1/4]$ directly yields (3.2).
3. Since $\Omega_{\mathrm{in}}(t, r_*) = 0$ and $0 \le 1 - \chi \le 1$, integrating (3.2) gives $|\Omega_{\mathrm{in}}(t, r)| \le \int_r^{r_*}|\partial_s\Omega(t, s)|\,ds$ for $r\in(0, r_*)$. Integrating $|v_{\mathrm{in}}(t, z)| = r|\Omega_{\mathrm{in}}(t, r)|$ in polar coordinates around $c(t)$ and applying Tonelli's theorem gives
   $$
   \|v_{\mathrm{in}}(t)\|_{L^1(\mathbb T^2)}
   \ =\ \int_0^{r_*} 2\pi r^2 |\Omega_{\mathrm{in}}(t, r)|\,dr
   \ \le\ \int_0^{r_*} |\partial_s\Omega(t, s)|\left(\int_0^s 2\pi r^2\,dr\right) ds
   \ =\ \frac{2\pi}{3}\int_0^{r_*} s^3 |\partial_s\Omega(t, s)|\,ds. \quad\square
   $$

**Theorem 3.2 (Unconditional continuous-time $\Omega(\log L)$ lower bound for simultaneous moving circular vortices + $K$-shears + $W^{1,p}$ ($p > 2$) flows).** *Let $K\ge 1$ and $M\ge 0$ be integers, let $p > 2$, and let $b\in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ be a smooth divergence-free velocity field with flow $X_t$ of the form*
$$
b(t, z) \ =\ \bar v(t) + b_K^{\mathrm{shear}}(t, z) + \sum_{i=1}^M b_i^{\mathrm{vort}}(t, z) + w(t, z),
$$
*where:*
- *$\bar v\in C^\infty([0,1];\mathbb R^2)$;*
- *$b_K^{\mathrm{shear}}$ is a smooth $K$-shear velocity field (at each $t$, a sum of at most $K$ periodic shears in arbitrary time-varying rational directions, as in `refs/neon-notes.md` Theorem 3.5), with $A_S := \operatorname{cost}(b_K^{\mathrm{shear}})$;*
- *each $b_i^{\mathrm{vort}}(t, z) = \Omega_i(t, |\hat z - \hat c_i(t)|)\,J(\hat z - \hat c_i(t))$ ($1\le i\le M$) is an arbitrary smooth moving circular vortex supported in $B_{1/4}(c_i(t))$ as in Lemma 3.1 (arbitrary moving/overlapping centers, arbitrary radii $\le 1/4$, no core-radius or decay restrictions), with $A_V := \sum_{i=1}^M \operatorname{cost}(b_i^{\mathrm{vort}})$;*
- *$w\in C^\infty([0,1]\times\mathbb T^2;\mathbb R^2)$ is an arbitrary smooth divergence-free field, with $A_{W, p} := \int_0^1 \|D_x w(t)\|_{L^p(\mathbb T^2)}\,dt$.*

*Set $X := 3 + 22 K A_S + 114 A_V + \frac{68 p}{p - 2} A_{W, p}$. If $|X_1(A_1)\triangle E| \le \eta \le \kappa/8$ for a set $E\subset\mathbb T^2$ that is $\kappa$-mixed at scale $\varepsilon$ ($\kappa\in(0, 1/2)$) with $L_0 := \log\frac{\kappa}{64\varepsilon} \ge 4$, then:*
1. *(Multi-band inequality)* *For every integer $Q\ge 1$ with $L_0 / Q \ge \log 4$,*
   $$
   \frac{\kappa}{8} L_0 \ \le\ Q X + 24\, e^{\frac{L_0}{2 Q}}\, A_V.
   \tag{3.4}
   $$
2. *(Interpolated and unconditional lower bounds)*
   $$
   X \ >\ \min\!\left\{\frac{\kappa}{26} L_0,\ \frac{\kappa}{16}\log\!\left(\frac{\kappa L_0}{384 A_V}\right)\right\}
   \qquad \text{and unconditionally} \qquad
   X \ >\ \frac{\kappa}{32}\log L_0 \ =\ \frac{\kappa}{32}\log\!\left(\log\frac{\kappa}{64\varepsilon}\right),
   \tag{3.5}
   $$
   *(interpreting $\log(+\infty) = +\infty$ when $A_V = 0$).*

*Proof.*
**Step 1 (Single-band Push-vs-Freeze inequality).** Fix any $\rho\in(0, \kappa/64]\subset(0, 1/8]$, $\delta\in(0, \rho]$, and $r_* := \sqrt{\rho\delta} \in (\delta, \rho]\subset(0, 1/8]$. Apply Lemma 3.1 to each $b_i^{\mathrm{vort}}$ at radius $r_*$, writing $b_i^{\mathrm{vort}} = v_{i,\mathrm{out}} + v_{i,\mathrm{in}}$, and split $b = v_{\mathrm{ref}} + v_{\mathrm{in}}$ with
$$
v_{\mathrm{ref}}(t, z) := \bar v(t) + b_K^{\mathrm{shear}}(t, z) + \sum_{i=1}^M v_{i,\mathrm{out}}(t, z) + w(t, z),
\qquad
v_{\mathrm{in}}(t, z) := \sum_{i=1}^M v_{i,\mathrm{in}}(t, z).
$$
Both $v_{\mathrm{ref}}$ and $v_{\mathrm{in}}$ are smooth and divergence-free on $[0,1]\times\mathbb T^2$. Let $\widetilde X_t$ be the flow of $v_{\mathrm{ref}}$, set $D_t(c) := \widetilde X_t(B_\rho(c))$, $r(t, c, u) := \operatorname{dist}(X_t(u), D_t(c)^c) \le \rho$, and $\Phi(t, c) := \int_{B_\rho(c)}\log\frac{\rho}{\max(r(t, c, u), \delta)}\,du$, so $\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\Phi(0, c)\,dc \le \frac{3}{2}$.

Following `refs/neon-notes.md` Theorem 5.5 (lines 1036–1056), $t\mapsto h(t, c, u) := \log\max(r(t, c, u), \delta)$ is Lipschitz on $[0, 1]$, and for a.e. $(t, c, u)$ with $r(t, c, u) > \delta$ (so $z = X_t(u)\in D_t(c)$ and $p = p(t, c, z)\in\partial D_t(c)$ is the unique closest boundary point at distance $r = d(z, p)\in(\delta, \rho]$), we have $r'(t) = \frac{(v_{\mathrm{ref}}(t, p) - b(t, z))\cdot(p - z)}{r}$. Splitting $b(t, z) = v_{\mathrm{ref}}(t, z) + v_{\mathrm{in}}(t, z)$ gives
$$
-\partial_t h(t, c, u)
\ \le\ \frac{\big|\big(v_{\mathrm{ref}}(t, p) - v_{\mathrm{ref}}(t, z)\big)\cdot(p - z)\big|}{r^2} + \frac{|v_{\mathrm{in}}(t, z)|}{\delta}.
$$
Integrate over $t\in[0, 1]$, $u\in B_\rho(c)$, and average over $c\in\mathbb T^2$ with weight $\frac{1}{\pi\rho^2}$. For the $v_{\mathrm{ref}}$ term, changing variables $z = X_t(u)$ maps $\{u\in B_\rho(c) : r(t, c, u) > \delta\}$ injectively into $D_t(c)$, and dropping the restriction to $X_t(B_\rho(c))$ while using $|\{c : y\in D_t(c)\}| = \pi\rho^2$ (area preservation of $\widetilde X_t$) bounds each summand of $v_{\mathrm{ref}}(t, p) - v_{\mathrm{ref}}(t, z)$ separately:
- $\bar v(t)$ contributes $0$;
- $b_K^{\mathrm{shear}}(t)$ contributes at most $11 K\|D_x b_K^{\mathrm{shear}}(t)\|_{L^1}$ (`refs/neon-notes.md` Theorem 3.5 Case A);
- each $v_{i,\mathrm{out}}(t)$ contributes, by `refs/neon-notes.md` Lemma 5.9a (eq. (5.15), using $\sup_{z\in D_t(c)}\operatorname{dist}(z, \partial D_t(c)) \le \rho \le 1/8$ and Lemma 3.1 (3.2)), at most
  $$
  \int_{B_{1/4}(c_i(t))} |\partial_r\Omega_i(t, d(y, c_i(t)))|\,\Big(40\,d(y, c_i(t)) + 3\rho\,\mathbf 1_{\{r_*/2 < d(y, c_i(t)) < 2\rho\}}\Big)\,dy;
  $$
- $w(t)$ contributes at most $\frac{34 p}{p - 2}\|D_x w(t)\|_{L^p(\mathbb T^2)}$ (`refs/neon-notes.md` Lemma 5.9b, eqs. (5.17)–(5.18) with $E = \mathbb T^2$).

For the $v_{\mathrm{in}}$ term, Tonelli's theorem ($|\{c : u\in B_\rho(c)\}| = \pi\rho^2$), area preservation of $X_t$, and Lemma 3.1 (3.3) give at most $\frac{2\pi}{3\delta}\sum_{i=1}^M\int_0^{r_*} s^3|\partial_s\Omega_i(t, s)|\,ds$.

Define the nonnegative Borel measure $\mu_V$ on $(0, 1/4]$ by
$$
d\mu_V(s) \ :=\ \left(\int_0^1 \sum_{i=1}^M 2\pi s^2 |\partial_s\Omega_i(t, s)|\,dt\right) ds.
$$
In polar coordinates around $c_i(t)$, $|D_x b_i^{\mathrm{vort}}|_F^2 = (\Omega_i + s\partial_s\Omega_i)^2 + \Omega_i^2 = 2(\Omega_i + \frac{1}{2}s\partial_s\Omega_i)^2 + \frac{1}{2}(s\partial_s\Omega_i)^2 \ge \frac{1}{2}(s\partial_s\Omega_i)^2$, so $\mu_V((0, 1/4]) \le \sqrt{2}\,A_V$. In particular, $40\mu_V((0, 1/4]) \le 40\sqrt{2}\,A_V < 57 A_V$. Substituting into the integrated bound on $\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\Phi(1, c)\,dc$ and applying the two-disk disjointness argument of `refs/neon-notes.md` Theorem 5.1/5.5 (which multiplies the right-hand side by $2$) to the scale-$\varepsilon$ matching $\pi$ of Theorem 2.3 Step 1 (with $\pi(\mathbb T^2\times\mathbb T^2) > \kappa/8$, $d(u, v) \ge \kappa/16 \ge 4\rho$, $d(X_1 u, X_1 v) < \varepsilon \le \delta$) gives, for every $\varepsilon \le \delta \le \rho \le \kappa/64$,
$$
\frac{\kappa}{8}\log\frac{\rho}{\delta}
\ \le\ X + \int_{(r_*/2,\, \min(2\rho, 1/4))} 6\,\frac{\rho}{s}\,d\mu_V(s) + \int_{(0,\, r_*)} \frac{2}{3}\,\frac{s}{\delta}\,d\mu_V(s).
\tag{3.6}
$$

**Step 2 (Summing over $Q$ bands).** Let $Q\ge 1$ be any integer with $L_0 / Q \ge \log 4$, and put $R_{\mathrm{b}} := \exp(L_0 / Q) \ge 4$. For $q = 1,\dots,Q$, set $\delta_q := \varepsilon R_{\mathrm{b}}^{q-1}$, $\rho_q := \varepsilon R_{\mathrm{b}}^q$, and $r_{*, q} := \sqrt{\rho_q\delta_q} = \varepsilon R_{\mathrm{b}}^{q - 1/2}$ (note $\delta_1 = \varepsilon$ and $\rho_Q = \kappa/64$). Summing (3.6) over $q = 1,\dots,Q$ gives $\frac{\kappa}{8} L_0$ on the left and $Q X$ plus two $\mu_V$-integrals on the right. Fix any $s\in(0, 1/4]$:
- If $S_1(s) := \{q\in\{1,\dots,Q\} : r_{*, q}/2 < s < 2\rho_q\} \ne \emptyset$, let $q_{\max} := \max S_1(s)$. Then $\rho_{q_{\max}} = \sqrt{R_{\mathrm{b}}}\,r_{*, q_{\max}} < 2\sqrt{R_{\mathrm{b}}}\,s$, and for $q = q_{\max} - j \in S_1(s)$ ($j\ge 0$) we have $\rho_q / s < 2\sqrt{R_{\mathrm{b}}}\,R_{\mathrm{b}}^{-j}$. Hence
  $$
  \sum_{q\in S_1(s)} 6\,\frac{\rho_q}{s} \ <\ 12\sqrt{R_{\mathrm{b}}}\sum_{j=0}^\infty R_{\mathrm{b}}^{-j} \ =\ \frac{12\sqrt{R_{\mathrm{b}}}}{1 - R_{\mathrm{b}}^{-1}} \ \le\ 16\sqrt{R_{\mathrm{b}}} \qquad (R_{\mathrm{b}} \ge 4).
  $$
- If $S_2(s) := \{q\in\{1,\dots,Q\} : s < r_{*, q}\} \ne \emptyset$, let $q_{\min} := \min S_2(s)$. Then $s / \delta_{q_{\min}} < r_{*, q_{\min}}/\delta_{q_{\min}} = \sqrt{R_{\mathrm{b}}}$, and for $q = q_{\min} + j \in S_2(s)$ ($j\ge 0$) we have $s/\delta_q < \sqrt{R_{\mathrm{b}}}\,R_{\mathrm{b}}^{-j}$. Hence
  $$
  \sum_{q\in S_2(s)} \frac{2}{3}\,\frac{s}{\delta_q} \ <\ \frac{2}{3}\sqrt{R_{\mathrm{b}}}\sum_{j=0}^\infty R_{\mathrm{b}}^{-j} \ \le\ \frac{8}{9}\sqrt{R_{\mathrm{b}}} \qquad (R_{\mathrm{b}} \ge 4).
  $$

Since $(16 + \frac{8}{9})\sqrt{2} = \frac{152\sqrt{2}}{9} < 23.89 < 24$ and $\mu_V((0, 1/4]) \le \sqrt{2}\,A_V$, integrating over $s\in(0, 1/4]$ yields (3.4).

**Step 3 (Optimization over $Q$).** Assume $L_0 \ge 4 > \log 4$.
- *Case 1 ($A_V = 0$):* Take $Q = 1$ in (3.4); this gives $X \ge \frac{\kappa}{8} L_0 > \frac{\kappa}{26} L_0$.
- *Case 2 ($A_V \ge \frac{\kappa L_0}{384 e^2}$):* Since $384 e^2 < 2838 < 26\cdot 114 = 2964$, we have $X \ge 114 A_V > \frac{\kappa}{26} L_0$.
- *Case 3 ($0 < A_V < \frac{\kappa L_0}{384 e^2}$):* Set $Y := \log\frac{\kappa L_0}{384 A_V} > 2$ and $Q := \lceil L_0 / (2 Y)\rceil \ge 1$.
  - If $Q = 1$, then $L_0 / Q = L_0 \ge 4 > \log 4$. If $Q \ge 2$, then $L_0 / (2 Y) > Q - 1 \ge 1$, so $Q < L_0 / (2 Y) + 1 < L_0 / Y$, giving $L_0 / Q > Y > 2 > \log 4$. Thus (3.4) applies to this $Q$.
  - Because $Q \ge L_0 / (2 Y)$, we have $24\,e^{\frac{L_0}{2 Q}} A_V \le 24\,e^Y A_V = \frac{\kappa}{16} L_0$. Subtracting $\frac{\kappa}{16} L_0$ from (3.4) leaves $\frac{\kappa}{16} L_0 \le Q X$.
  - If $Q = 1$, then $X \ge \frac{\kappa}{16} L_0 > \frac{\kappa}{26} L_0$. If $Q \ge 2$, then $Q < L_0 / Y$ gives $X > \frac{\kappa}{16} Y = \frac{\kappa}{16}\log\frac{\kappa L_0}{384 A_V}$.

This proves the first inequality in (3.5). For the unconditional bound $X > \frac{\kappa}{32}\log L_0$: if $X \ge \frac{\kappa}{26} L_0$, then since $\frac{4}{26} > \frac{\log 4}{32}$ and $\frac{d}{dL_0}(\frac{L_0}{26} - \frac{\log L_0}{32}) > 0$ on $[4, \infty)$, we have $X > \frac{\kappa}{32}\log L_0$. Otherwise, Case 3 ($Q \ge 2$) applies; since $A_V \le X / 114$ and $384/114 < 4$, we obtain $X > \frac{\kappa}{16}\log\frac{\kappa L_0}{4 X}$. If we had $X \le \frac{\kappa}{32}\log L_0$, then $\frac{\kappa L_0}{4 X} \ge \frac{8 L_0}{\log L_0} > \sqrt{L_0}$ (because $\log L_0 = 2\log\sqrt{L_0} < 2\sqrt{L_0}$ for all $L_0 > 0$), which would imply $X > \frac{\kappa}{16}\log\sqrt{L_0} = \frac{\kappa}{32}\log L_0$, a contradiction. $\square$

### 3.2 Numerical Verification of Lemma 3.1 and Theorem 3.2 [NUMERICAL]

In `scripts/verify_wave1.c` (Tests 4 and 4b):
- **Lemma 3.1 radial split:** Tested on the singular-core power-law circular vortex $\Omega(r) = ((r^2 + \delta^2)^{-0.7} - (R_0^2 + \delta^2)^{-0.7})_+$ ($R_0 = 0.20$, $\delta = 0.002$) using a stretched $20{,}000$-point trapezoid quadrature across $r_* \in \{0.08, 0.04, 0.01, 0.003\}$. The identity $\Omega_{\mathrm{in}} + \Omega_{\mathrm{out}} = \Omega$ held to relative error $1.29\times 10^{-7}$, and $\|v_{\mathrm{in}}\|_{L^1} / \big(\frac{2\pi}{3}\int_0^{r_*} s^3|\Omega'(s)|\,ds\big)$ equalled $0.6313$, $0.6236$, $0.5621$, and $0.4091$ respectively (all $\le 1$).
- **Theorem 3.2 $Q$-band geometric weights:** Tested across $Q = 12$ bands and $2{,}000$ log-spaced radii $s$ for $R_{\mathrm{b}}\in\{4, 10, 100\}$:
  - $R_{\mathrm{b}} = 4$: $\max\text{push weight} = 29.917 \le 32.000 = 16\sqrt{R_{\mathrm{b}}}$, $\max\text{freeze weight} = 1.773 \le 1.778 = \frac{8}{9}\sqrt{R_{\mathrm{b}}}$.
  - $R_{\mathrm{b}} = 10$: $\max\text{push weight} = 41.643 \le 50.596$, $\max\text{freeze weight} = 2.332 \le 2.811$.
  - $R_{\mathrm{b}} = 100$: $\max\text{push weight} = 119.716 \le 160.000$, $\max\text{freeze weight} = 6.672 \le 8.889$.

---

## 4. Wave 2 Results: Removing $+m$ from Multi-Phase Bounds, Breaking the $p = 2$ Critical-Enstrophy Barrier, and Removing Core-Ratio Hypotheses (2026-11-26 17:20 EST)

In this section we prove three sharp new lower-bound theorems closing major gaps in §§2–3 and `refs/neon-notes.md` §§5.6–5.7, and record our Wave 2 exact-grid and structural construction investigation:
1. **Theorem 4.1 (`+m`-free multi-phase bound):** Responding to `referee.md` Entry 1, item 5, we remove the additive $+m$ penalty from Theorem 2.3 using the 1D maximal function of the full phase variation on each phase's initial segment, preserving the sharp $\Omega(L/(K\log L))$ bound up to $m \le L^K$ arbitrary rational direction switches (and $\Omega(L^\alpha)$ up to $m \le \exp(L^{1-\alpha})$) for arbitrary localized $L\log L$/$W^{1,p}$ ($p>1$) flows, circular vortices, and convex bi-Lipschitz maps.
2. **Lemma 4.2 & Theorem 4.3 (Breaking the $p = 2$ critical-enstrophy barrier for simultaneous continuous-time flows):** `refs/neon-notes.md` Theorem 5.9 handled simultaneous $K$-shears + $W^{1,p}$ flows only for $p > 2$ and showed (§5.4 item 5) that $p = 2$ is sharp for Cooperman's raw moving-disk functional. By splitting $w = w_{\mathrm{low}} + w_{\mathrm{high}}$ at scale $\delta$ ($w_{\mathrm{low}} = w *_x \phi_\delta$), both $r$ and $\delta$ cancel identically on the inner balls $B_\delta(\tilde z), B_\delta(\tilde p)$, yielding the sharp $\sqrt{\log(\rho/\delta)}$ bound at the critical enstrophy exponent $p = 2$ (Lemma 4.2) and proving an unconditional **$\Omega(\sqrt{L})$** lower bound for simultaneous continuous-time $K$-shears + macroscopic-core radial vortices + $W^{1,2}$ flows (and **$\Omega(\sqrt{\log L})$** even with all-radii moving circular vortices, Theorem 4.3).
3. **Theorem 4.4 (Core-free $\Omega(\sqrt{L})$ and critical-$W^{1,2}$ $\Omega(L^{1/3})$ for multi-scale disk flows):** Combining Lemma 3.1's radial split at $r_* = \rho_q$ (factoring each coarse circular vortex as $f_k = f_{k,\mathrm{in}}\circ f_{k,\mathrm{out}}$) with Lemma 4.2 simultaneously removes the uniform inner-core-ratio hypothesis $\alpha > 0$ from `refs/neon-notes.md` Theorem 5.10 (retaining $\Omega(\sqrt{L})$ in $K A_S + A_V + A_{\mathrm{area}}$ and the bilinear tradeoff $(1 + A_{\mathrm{area}})(1 + A_V) = \Omega(\kappa^2 L_0)$ for bounded $K A_S$) and extends multi-scale disk flows down to the critical exponent $p = 2$ at rate $\Omega(L^{1/3})$. *(Revised 2026-11-26 17:45 EST per `referee.md` Entry 2, item 13.)*

---

### 4.1 Removing the Additive $+m$ Term from Theorem 2.3 [PROVED]

**Theorem 4.1 ($+m$-free multi-phase rational BV shears + localized $L\log L$/$W^{1,p}$ ($p>1$) flows, circular vortices, and convex bi-Lipschitz maps).** *Under the exact hypotheses and notation of Theorem 2.3 ($\kappa\in(0, 1/2)$, $0\le\eta\le\kappa/8$, $0 < \varepsilon < \kappa/16$, $L := \log(1/\varepsilon)$, $m \ge 1$ phases of rational BV shears with total cost $A_S$, localized convex-domain moves of types 1–3 with total charge $\widetilde A_{\mathrm{loc}}$ and total area $A_{\mathrm{area}} \le \frac{1}{2}\widetilde A_{\mathrm{loc}}$),*
$$
\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon}
\ \le\ \widetilde A_{\mathrm{loc}}
\ +\ 2 A_{\mathrm{area}}\left(1 + \log\!\left(1 + \frac{4(1 + 3 L) A_S}{A_{\mathrm{area}}}\right)\right)
\ +\ 32 A_S\left(1 + \log\!\left(1 + \frac{m}{A_S}\right)\right),
\tag{4.1}
$$
*(with the continuous convention $0\log(1 + c/0) := 0$). If moreover $\varepsilon < (\kappa/16)^2$, then*
$$
\widetilde A_{\mathrm{loc}} + A_S \ >\ \frac{\kappa L}{96\Big(35 + 2\log(1 + 16 L) + 32\log\!\left(1 + \frac{16 m}{\kappa L}\right)\Big)}.
\tag{4.2}
$$
*In particular, $\widetilde A_{\mathrm{loc}} + A_S = \Omega\big(\frac{L}{K\log L}\big)$ whenever $m \le L^K$ ($K\ge 1$), and $\widetilde A_{\mathrm{loc}} + A_S = \Omega(L^\alpha)$ whenever $m \le \exp(L^{1-\alpha})$ ($\alpha\in(0, 1)$).*

*Proof.*
**Step 1 (1D weak-$(1,1)$ maximal inequality on $\mathbb T$).** For any finite nonnegative Borel measure $\nu$ on $\mathbb T = \mathbb R/\mathbb Z$, define
$$
M_{\mathbb T}\nu(s) \ :=\ \sup\left\{\frac{\nu(\Gamma)}{|\Gamma|} : \Gamma\subset\mathbb T \text{ is either } \mathbb T \text{ or a half-open arc } [a, b)\text{ with } s\in\Gamma,\ |\Gamma| > 0\right\}.
$$
We show that $|\{s\in\mathbb T : M_{\mathbb T}\nu(s) > \lambda\}| \le \frac{4}{\lambda}\nu(\mathbb T)$ for every $\lambda > 0$. If $\lambda \le 2\nu(\mathbb T)$, then $|\{M_{\mathbb T}\nu > \lambda\}| \le 1 \le \frac{2\nu(\mathbb T)}{\lambda} < \frac{4\nu(\mathbb T)}{\lambda}$. Assume now $\lambda > 2\nu(\mathbb T)$, and let $K \subset \{M_{\mathbb T}\nu > \lambda\}$ be compact. For each $s\in K$, pick a half-open arc $\Gamma_s = [a_s, b_s)$ containing $s$ with $\nu(\Gamma_s) > \lambda|\Gamma_s|$ (necessarily $|\Gamma_s| < \frac{\nu(\mathbb T)}{\lambda} < \frac{1}{2}$). Choosing $\eta_s > 0$ small enough, the open arc $U_s := (a_s - \eta_s, b_s)\subset\mathbb T$ contains $s$ and satisfies $|U_s| < 1/2$ and $\nu(U_s) \ge \nu(\Gamma_s) > \lambda|U_s|$. Set $\widetilde K := \{x\in[0, 1] : x\bmod 1 \in K\}$ (compact, $|\widetilde K| = |K|$), and let $\tilde\nu$ be the $1$-periodic lift of $\nu$ on $\mathbb R$. For each $x\in\widetilde K$, lift $U_{x\bmod 1}$ to the unique open interval $I_x = (\alpha_x, \beta_x) \subset (-1/2, 3/2)$ of length $< 1/2$ containing $x$, so $\tilde\nu(I_x) > \lambda|I_x|$. Extract a finite subcover $I_1,\dots,I_r$ of $\widetilde K$, discard any interval contained in another (retaining one copy of duplicates), and re-index as $I'_1,\dots,I'_t$ with $\alpha'_1 < \cdots < \alpha'_t$ and $\beta'_1 < \cdots < \beta'_t$. Select $i_1 < \cdots < i_p$ greedily: $i_1 := 1$; given $i_\ell < t$, if $\{j > i_\ell : \alpha'_j < \beta'_{i_\ell}\} \ne \emptyset$ let $i_{\ell+1}$ be its maximum, else $i_{\ell+1} := i_\ell + 1$. Then every $I'_j$ lies in $I'_{i_\ell}\cup I'_{i_{\ell+1}}$ for some $\ell$, so $\widetilde K \subset \bigcup_{\ell=1}^p I'_{i_\ell}$, while for $\ell \le p - 2$ we have $\alpha'_{i_{\ell+2}} \ge \beta'_{i_\ell}$, so $\sum_{\ell=1}^p \mathbf 1_{I'_{i_\ell}} \le 2$ everywhere on $(-1/2, 3/2)$. Thus
$$
|K| \ =\ |\widetilde K| \ \le\ \sum_{\ell=1}^p |I'_{i_\ell}| \ <\ \frac{1}{\lambda}\sum_{\ell=1}^p \tilde\nu(I'_{i_\ell}) \ \le\ \frac{2}{\lambda}\,\tilde\nu((-1/2, 3/2)) \ =\ \frac{4}{\lambda}\,\nu(\mathbb T).
$$
Inner regularity completes Step 1.

**Step 2 (Splitting the initial segment in each phase $q$).** In Theorem 2.3 Step 2, split $\Theta(z) = \Theta_0(z) + \Theta_+(z)$, where $\Theta_0(z) := \log(1 + 4\omega^*(0, a_3(z); s(z)))$ is the single initial segment ($a_1 = 0$, $z_{a_1} = z$) and $\Theta_+(z)$ is the sum over all subsequent segments $a_1 \in \Lambda(z)$.
- *Initial segment $\Theta_0$:* Let $\omega_{\mathrm{all}, q}(\Gamma) := \sum_{r\in\mathcal S_q} \omega_r(\Gamma)$ on $\mathbb T$, with $\omega_{\mathrm{all}, q}(\mathbb T) \le A_{S, q}$. For every $\Gamma\in\mathcal D$ containing $s(z)$, $\frac{\omega(0, a_3(z); \Gamma)}{|\Gamma|} \le \frac{\omega_{\mathrm{all}, q}(\Gamma)}{|\Gamma|} \le M_{\mathbb T}\omega_{\mathrm{all}, q}(s(z))$, so $\Theta_0(z) \le \log(1 + 4 M_{\mathbb T}\omega_{\mathrm{all}, q}(s(z)))$. If $A_{S, q} = 0$, then $\Theta_0 \equiv 0$. Otherwise, putting $a := A_{S, q} > 0$, using $s_\#\mathrm{Leb}_{\mathbb T^2} = \mathrm{Leb}_{\mathbb T}$ and Step 1, and splitting at $\lambda_0 := 4 a$ yields
  $$
  \int_{\mathbb T^2}\Theta_0(z)\,dz
  \ \le\ \int_0^{4a}\frac{4}{1 + 4\lambda}\,d\lambda + \int_{4a}^\infty \frac{16 a}{\lambda(1 + 4\lambda)}\,d\lambda
  \ =\ \log(1 + 16 a) + 16 a\log\!\left(1 + \frac{1}{16 a}\right)
  \ \le\ 16 a\left(1 + \log\!\left(1 + \frac{1}{a}\right)\right).
  $$
- *Subsequent segments $\Theta_+$:* The number of terms in $\Theta_+(z)$ is $\#\Lambda(z)$, with $\int_{\mathbb T^2}\#\Lambda(z)\,dz = A_{\mathrm{area}, q} := \sum_{i\in\mathcal L_q}|\Omega_i|$. If $A_{\mathrm{area}, q} = 0$ then $\Theta_+ = 0$ a.e.; if $A_{\mathrm{area}, q} > 0$ and $A_{S, q} > 0$, splitting the exact same weak-$(1,1)$ checkpoint bound $\frac{(1+3L)A_{S,q}}{\lambda}$ at $\lambda_0 := \frac{(1+3L)A_{S,q}}{A_{\mathrm{area}, q}}$ yields
  $$
  \int_{\mathbb T^2}\Theta_+(z)\,dz \ \le\ A_{\mathrm{area}, q}\left(1 + \log\!\left(1 + \frac{4(1 + 3 L) A_{S, q}}{A_{\mathrm{area}, q}}\right)\right).
  $$

**Step 3 (Jensen across phases and inversion).** Summing $\widetilde A_{\mathrm{loc}, q} + 2\int\Theta_{+, q} + 2\int\Theta_{0, q}$ over $q = 1,\dots,m$ and applying Jensen's inequality separately over $\{q : A_{\mathrm{area}, q} > 0\}$ (with weights $A_{\mathrm{area}, q}/A_{\mathrm{area}}$) and over $\{q : A_{S, q} > 0\}$ (with weights $A_{S, q}/A_S$, noting $\#\{q : A_{S, q} > 0\} \le m$) yields (4.1).

Now assume $\varepsilon < (\kappa/16)^2$, so $\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} > \frac{\kappa}{16} L =: B_0$ and $L > 2\log 32 > 6$, whence $5 + 12 L < 1 + 16 L$. Put $S := \widetilde A_{\mathrm{loc}} + A_S > 0$. Since $A_{\mathrm{area}} \le \frac{1}{2}\widetilde A_{\mathrm{loc}} \le S$ and $A_S \le S$, monotonicity of $\theta\mapsto\theta(1 + \log(1 + \theta_0/\theta))$ on $(0, \infty)$ turns (4.1) into
$$
B_0 \ <\ S\left(35 + 2\log(1 + 16 L) + 32\log\!\left(1 + \frac{m}{S}\right)\right) \ =:\ f(S).
$$
Set $u := 35 + 2\log(1 + 16 L) + 32\log(1 + m/B_0) \ge 35$ and $S_0 := \frac{B_0}{6 u}$. Then $1 + \frac{m}{S_0} = 1 + \frac{6 u m}{B_0} \le 6 u(1 + \frac{m}{B_0})$, so $f(S_0) \le \frac{B_0}{6 u}(u + 32\log(6 u))$. Since $32\log(6\cdot 35) < 171.2 < 175 = 5\cdot 35$ and $\frac{d}{du}(5 u - 32\log(6 u)) = 5 - 32/u > 0$ on $[35, \infty)$, we have $u + 32\log(6 u) < 6 u$ and hence $f(S_0) < B_0 < f(S)$. Because $f'(S) = 35 + 2\log(1 + 16 L) + 32\log(1 + m/S) - \frac{32 m}{S + m} > 3 > 0$ on $(0, \infty)$, it follows that $S > S_0$, proving (4.2). $\square$

---

### 4.2 Critical-Enstrophy $W^{1,2}$ Splitting and Simultaneous Continuous-Time Bounds [PROVED]

Fix the nonnegative radial bump $\phi := \frac{4}{\pi}\mathbf 1_{B_{1/2}(0)} * \rho_{1/2} \in C_c^\infty(B_1(0))$ on $\mathbb R^2$ (as in `refs/carbon-notes.md` §1.3), where $\rho_{1/2}\in C_c^\infty(B_{1/2}(0))$ is a nonnegative radial mollifier with $\int_{\mathbb R^2}\rho_{1/2} = 1$. Then $\phi \ge 0$, $\operatorname{supp}(\phi)\subset B_1(0)$, $\int_{\mathbb R^2}\phi = 1$, $\|\phi\|_{L^\infty(\mathbb R^2)} \le \frac{4}{\pi}$, and hence $\|\phi\|_{L^2(\mathbb R^2)} \le (\|\phi\|_\infty\int\phi)^{1/2} \le \frac{2}{\sqrt{\pi}}$. For $\delta > 0$, put $\phi_\delta(y) := \delta^{-2}\phi(y/\delta)$, so $\|\phi_\delta\|_{L^2(\mathbb R^2)} \le \frac{2}{\sqrt{\pi}\,\delta}$. Recall the truncated maximal operator $M_{\le 1/4}(g)(z) := \sup_{0 < R \le 1/4}\fint_{B_R(z)} g(y)\,dy$ on $\mathbb T^2$.

**Lemma 4.2 (Critical $W^{1,2}$ static + high-frequency Cooperman splitting).** *Let $w\in C^\infty(\mathbb T^2; \mathbb R^2)$ be divergence-free, let $D\subset\mathbb T^2$ be a nonempty open set with $\sup_{z\in D}\operatorname{dist}(z, \partial D) \le \rho \le 1/12$, and let $\delta\in(0, \rho]$. Split $w = w_{\mathrm{low}} + w_{\mathrm{high}}$ where $w_{\mathrm{low}} := w *_x \phi_\delta$ and $w_{\mathrm{high}} := w - w_{\mathrm{low}}$. Then both $w_{\mathrm{low}}, w_{\mathrm{high}}$ are smooth and divergence-free, and:*
1. *(High-frequency $L^1$ bound)*
   $$
   \|w_{\mathrm{high}}\|_{L^1(\mathbb T^2)} \ \le\ \delta\,\|D_x w\|_{L^1(\mathbb T^2)} \ \le\ \delta\,\|D_x w\|_{L^2(\mathbb T^2)},
   \tag{4.3}
   $$
   *and if $\operatorname{supp}(w)\subset B_{r_0}(c_0)$ ($0 < r_0 \le 1/4$), then $\|w_{\mathrm{high}}\|_{L^1(\mathbb T^2)} \le \delta\,|B_{r_0}|^{1/2}\|D_x w\|_{L^2(B_{r_0}(c_0))}$.*
2. *(Low-frequency pointwise critical-$W^{1,2}$ bound)* *For a.e. $z\in D$ with $r(z) := \operatorname{dist}(z, \partial D) \in (\delta, \rho]$ and unique closest boundary point $p(z)\in\partial D$,*
   $$
   \frac{|w_{\mathrm{low}}(p(z)) - w_{\mathrm{low}}(z)|}{r(z)}
   \ \le\ \left(40 + 10\sqrt{2}\,\sqrt{\log\frac{\rho}{\delta}}\right)\Big(M_{\le 1/4}\big(|D_x w|_F^2\big)(z)\Big)^{1/2}.
   \tag{4.4}
   $$
3. *(Integrated bounds)* *For every measurable $E\subset\mathbb T^2$,*
   $$
   \int_E \Big(M_{\le 1/4}\big(|D_x w|_F^2\big)(z)\Big)^{1/2}\,dz \ \le\ 6\,|E|^{1/2}\,\|D_x w\|_{L^2(\mathbb T^2)}.
   \tag{4.5}
   $$
   *Consequently, for $E = \mathbb T^2$, the integral of (4.4) over $\mathbb T^2$ is at most $\big(240 + 60\sqrt{2}\sqrt{\log(\rho/\delta)}\big)\|D_x w\|_{L^2(\mathbb T^2)}$. Moreover, if $\operatorname{supp}(w)\subset B_{r_0}(c_0)$ with $\rho \le r_0 \le 1/4$, then $w_{\mathrm{low}}(p(z)) - w_{\mathrm{low}}(z) = 0$ for all $z\in D\setminus B_{3 r_0}(c_0)$, and taking $E = B_{3 r_0}(c_0)$ ($|E|\le 9|B_{r_0}|$) bounds the integral of (4.4) over $E$ by $\big(720 + 180\sqrt{2}\sqrt{\log(\rho/\delta)}\big)|B_{r_0}|^{1/2}\|D_x w\|_{L^2(B_{r_0}(c_0))}$.*

*Proof.*
1. Writing $w(z) - w_{\mathrm{low}}(z) = \int_{B_\delta(0)}\phi_\delta(y)\int_0^1 D_x w(z - \tau y)\,y\,d\tau\,dy$, using $|M y| \le |M|_F |y| \le \delta|M|_F$ on $B_\delta(0)$, integrating over $z\in\mathbb T^2$, and applying translation invariance gives $\|w_{\mathrm{high}}\|_{L^1(\mathbb T^2)} \le \delta\|D_x w\|_{L^1(\mathbb T^2)}$. Cauchy–Schwarz on $\mathbb T^2$ (or on $B_{r_0}(c_0)$) yields (4.3).
2. Fix $z\in D$ with $r := r(z) \in (\delta, \rho]\subset(0, 1/12]$ and closest boundary point $p(z)\in\partial D$. Lift $w, w_{\mathrm{low}}$ to $\mathbb Z^2$-periodic smooth fields $\tilde w, \tilde w_{\mathrm{low}}$ on $\mathbb R^2$ and pick lifts $\tilde z, \tilde p\in\mathbb R^2$ with $|\tilde p - \tilde z| = r$. Exactly as in Lemma 2.2 Step 3 (averaging over $B_{r/2}((\tilde z + \tilde p)/2)$),
   $$
   \frac{|\tilde w_{\mathrm{low}}(\tilde p) - \tilde w_{\mathrm{low}}(\tilde z)|}{r}
   \ \le\ \frac{2}{\pi r}\int_{B_r(\tilde z)}\frac{|D\tilde w_{\mathrm{low}}(y)|_F}{|y - \tilde z|}\,dy
   \ +\ \frac{2}{\pi r}\int_{B_r(\tilde p)}\frac{|D\tilde w_{\mathrm{low}}(y)|_F}{|y - \tilde p|}\,dy.
   $$
   Because $r > \delta$, we split each ball into its inner ball of radius $\delta$ and its outer annulus $\delta < |\cdot| < r$. Note that $3 r \le 3\rho \le 1/4$, so $B_{3r}(z)$ embeds isometrically in $\mathbb T^2$, and similarly $B_{2r}(z)$ embeds isometrically in $\mathbb T^2$.
   - *Inner ball $B_\delta(\tilde p)$:* For every $y\in B_\delta(\tilde p)$ and $\xi\in B_\delta(y)$, $|\xi - \tilde z| < \delta + \delta + r < 3 r$, so $B_\delta(y)\subset B_{3r}(\tilde z)$. By Cauchy–Schwarz on $D\tilde w_{\mathrm{low}}(y) = \int_{B_\delta(y)} D\tilde w(\xi)\,\phi_\delta(y - \xi)\,d\xi$,
     $$
     |D\tilde w_{\mathrm{low}}(y)|_F \ \le\ \|\phi_\delta\|_{L^2(\mathbb R^2)}\,\|D\tilde w\|_{L^2(B_{3r}(\tilde z))}
     \ \le\ \frac{2}{\sqrt{\pi}\,\delta}\,\sqrt{9\pi r^2\fint_{B_{3r}(z)}|D_x w|_F^2}
     \ \le\ \frac{6 r}{\delta}\Big(M_{\le 1/4}(|D_x w|_F^2)(z)\Big)^{1/2}.
     $$
     Since $\int_{B_\delta(0)}|u|^{-1}\,du = 2\pi\delta$, both $r$ and $\delta$ cancel identically:
     $$
     \frac{2}{\pi r}\int_{B_\delta(\tilde p)}\frac{|D\tilde w_{\mathrm{low}}(y)|_F}{|y - \tilde p|}\,dy
     \ \le\ \frac{2}{\pi r}\cdot 2\pi\delta\cdot\frac{6 r}{\delta}\Big(M_{\le 1/4}(|D_x w|_F^2)(z)\Big)^{1/2}
     \ =\ 24\Big(M_{\le 1/4}(|D_x w|_F^2)(z)\Big)^{1/2}.
     $$
   - *Inner ball $B_\delta(\tilde z)$:* For $y\in B_\delta(\tilde z)$ and $\xi\in B_\delta(y)$, $|\xi - \tilde z| < 2\delta < 2r$, so $B_\delta(y)\subset B_{2r}(\tilde z)$, replacing $9\pi r^2$ by $4\pi r^2$ and giving $\le 16\big(M_{\le 1/4}(|D_x w|_F^2)(z)\big)^{1/2}$.
   - *Outer annulus $B_r(\tilde p)\setminus B_\delta(\tilde p)$:* By Cauchy–Schwarz,
     $$
     \frac{2}{\pi r}\int_{\delta < |y - \tilde p| < r}\frac{|D\tilde w_{\mathrm{low}}(y)|_F}{|y - \tilde p|}\,dy
     \ \le\ \frac{2}{\pi r}\left(\int_{\delta < |u| < r}\frac{du}{|u|^2}\right)^{1/2}\left(\int_{B_r(\tilde p)} |D\tilde w_{\mathrm{low}}(y)|_F^2\,dy\right)^{1/2}.
     $$
     Here $\left(\int_{\delta < |u| < r}|u|^{-2}\,du\right)^{1/2} = \sqrt{2\pi\log(r/\delta)} \le \sqrt{2\pi\log(\rho/\delta)}$. By Jensen's inequality on $|D\tilde w_{\mathrm{low}}(y)|_F^2 \le \int_{B_\delta(0)} |D\tilde w(y - u)|_F^2\phi_\delta(u)\,du$ and Tonelli (since $y\in B_r(\tilde p)$ and $|u| < \delta \implies y - u\in B_{r+\delta}(\tilde p)\subset B_{3r}(\tilde z)$),
     $$
     \int_{B_r(\tilde p)}|D\tilde w_{\mathrm{low}}(y)|_F^2\,dy \ \le\ \int_{B_{3r}(\tilde z)}|D\tilde w(\xi)|_F^2\,d\xi \ \le\ 9\pi r^2\,M_{\le 1/4}(|D_x w|_F^2)(z).
     $$
     Multiplying gives $\le \frac{2}{\pi r}\cdot\sqrt{2\pi\log(\rho/\delta)}\cdot 3\sqrt{\pi}\,r\,M_{\le 1/4}(|D_x w|_F^2)(z)^{1/2} = 6\sqrt{2}\sqrt{\log(\rho/\delta)}\,M_{\le 1/4}(|D_x w|_F^2)(z)^{1/2}$.
   - *Outer annulus $B_r(\tilde z)\setminus B_\delta(\tilde z)$:* Similarly $y - u\in B_{r+\delta}(\tilde z)\subset B_{2r}(\tilde z)$, giving $\le 4\sqrt{2}\sqrt{\log(\rho/\delta)}\,M_{\le 1/4}(|D_x w|_F^2)(z)^{1/2}$.

   Summing the four pieces gives $16 + 24 = 40$ and $(4 + 6)\sqrt{2} = 10\sqrt{2}$, proving (4.4).
3. Putting $g := |D_x w|_F^2$, Vitali covering on $\mathbb T^2$ gives $|\{M_{\le 1/4}(g) > \lambda\}| \le \frac{9}{\lambda}\|g\|_{L^1(\mathbb T^2)}$ for all $\lambda > 0$ (`refs/neon-notes.md` Lemma 5.9b, line 1325). With $\lambda_0 := (9\|g\|_1/|E|)^{1/2}$ (trivial if $\|g\|_1 = 0$ or $|E| = 0$),
   $$
   \int_E (M_{\le 1/4}(g))^{1/2}\,dz \ =\ \int_0^\infty |E\cap\{M_{\le 1/4}(g) > t^2\}|\,dt
   \ \le\ \lambda_0|E| + \int_{\lambda_0}^\infty \frac{9\|g\|_1}{t^2}\,dt \ =\ 6\,|E|^{1/2}\|D_x w\|_{L^2(\mathbb T^2)},
   $$
   proving (4.5). Finally, if $\operatorname{supp}(w)\subset B_{r_0}(c_0)$ with $\rho \le r_0 \le 1/4$, then $\operatorname{supp}(w_{\mathrm{low}})\subset B_{r_0+\delta}(c_0)\subset B_{2 r_0}(c_0)$; any $z\in D\setminus B_{3 r_0}(c_0)$ satisfies $d(z, c_0)\ge 3 r_0$ and $d(p(z), c_0)\ge 3 r_0 - r(z) \ge 2 r_0$, so $w_{\mathrm{low}}(z) = w_{\mathrm{low}}(p(z)) = 0$. Since $|B_{3 r_0}(c_0)| \le 9\pi r_0^2 = 9|B_{r_0}|$, (4.5) yields the final claim. $\square$

**Theorem 4.3 (Simultaneous continuous-time $K$-shears + circular vortices + critical $W^{1,2}$ flows).** *Let $K\ge 1$, $M\ge 0$, and let $b(t, z) = \bar v(t) + b_K^{\mathrm{shear}}(t, z) + \sum_{i=1}^M b_i^{\mathrm{vort}}(t, z) + w(t, z)$ be a smooth divergence-free velocity field on $[0, 1]\times\mathbb T^2$ as in Theorem 3.2, except with $w$ measured at the critical enstrophy exponent $p = 2$: $A_{W, 2} := \int_0^1 \|D_x w(t)\|_{L^2(\mathbb T^2)}\,dt$. Suppose $|X_1(A_1)\triangle E| \le \eta \le \kappa/8$ for a set $E\subset\mathbb T^2$ that is $\kappa$-mixed at scale $\varepsilon$ ($\kappa\in(0, 1/2)$) with $L_0 := \log\frac{\kappa}{64\varepsilon} \ge 4$.*
1. *(Macroscopic-core vortices or $M = 0$: unconditional $\Omega(\sqrt{L})$)* *If either $M = 0$ (simultaneous $K$-shears + arbitrary $W^{1,2}$ flow) or every vortex satisfies $\partial_r\Omega_i(t, r) = 0$ for all $r\in(0, \kappa/128)$ and $t\in[0, 1]$, then*
   $$
   \frac{\kappa}{8} L_0 \ \le\ 3 + 22 K A_S + 132 A_V + \left(482 + 170\sqrt{L_0}\right) A_{W, 2},
   \tag{4.6}
   $$
   *and hence $1 + K A_S + A_V + A_{W, 2} \ge \frac{\kappa}{3288}\sqrt{L_0}$.*
2. *(Arbitrary all-radii moving circular vortices: unconditional $\Omega(\sqrt{\log L})$)* *With no core-radius or decay restrictions on $b_1^{\mathrm{vort}},\dots,b_M^{\mathrm{vort}}$, putting $Y_2 := 3 + 22 K A_S + 114 A_V + 482 A_{W, 2}$,*
   $$
   Y_2 \ >\ \min\!\left\{\frac{\kappa}{26} L_0,\ \frac{\kappa}{16}\sqrt{L_0},\ \frac{\kappa}{32}\sqrt{\log\frac{\kappa L_0}{384 A_V}}\right\}
   \qquad \text{and unconditionally} \qquad
   Y_2 \ >\ \frac{\kappa}{46}\sqrt{\log L_0}.
   \tag{4.7}
   $$

*Proof.*
**Part 1.** Set $\rho := \kappa/64 < 1/128 < 1/12$ and $\delta := \varepsilon$, so $\log(\rho/\delta) = L_0$. Apply Lemma 4.2 at each $t\in[0, 1]$ to split $w = w_{\mathrm{low}} + w_{\mathrm{high}}$ at scale $\delta$, and set $v_{\mathrm{ref}} := \bar v + b_K^{\mathrm{shear}} + \sum_{i=1}^M b_i^{\mathrm{vort}} + w_{\mathrm{low}}$ so $b = v_{\mathrm{ref}} + w_{\mathrm{high}}$. Running the exact reference-flow moving-disk argument of Theorem 3.2 Step 1 (with `refs/neon-notes.md` Theorem 3.5 Case A for $b_K^{\mathrm{shear}}$, Lemma 5.9a eq. (5.16) at $\varrho_0 = \kappa/128 = \rho/2$ giving $46\sqrt{2} A_V < 66 A_V$, Lemma 4.2 (4.4)–(4.5) for $w_{\mathrm{low}}$ giving $(240 + 60\sqrt{2}\sqrt{L_0}) A_{W, 2}$, and Lemma 4.2 (4.3) for $w_{\mathrm{high}}$ giving $\|w_{\mathrm{high}}\|_{L^1}/\delta \le A_{W, 2}$), multiplying by $2$ via two-disk disjointness (noting $2\cdot 241 = 482$ and $120\sqrt{2} < 170$) yields (4.6). Since $L_0 \ge 4$, $482 + 170\sqrt{L_0} \le (241 + 170)\sqrt{L_0} = 411\sqrt{L_0}$ and $3 + 22 K A_S + 132 A_V + 411\sqrt{L_0} A_{W, 2} \le 411\sqrt{L_0}(1 + K A_S + A_V + A_{W, 2})$, giving $1 + K A_S + A_V + A_{W, 2} \ge \frac{\kappa}{3288}\sqrt{L_0}$.

**Part 2.** For any integer $Q\ge 1$ with $L_0 / Q \ge \log 4$ ($R_{\mathrm{b}} := e^{L_0/Q} \ge 4$), on each band $q\in\{1,\dots,Q\}$ ($\delta_q = \varepsilon R_{\mathrm{b}}^{q-1}$, $\rho_q = \varepsilon R_{\mathrm{b}}^q \le \kappa/64 < 1/12$, $r_{*,q} = \sqrt{\rho_q\delta_q}$), apply Lemma 3.1 to each $b_i^{\mathrm{vort}}$ at $r_{*,q}$ and Lemma 4.2 to $w$ at $\delta_q$, setting $v_{\mathrm{ref}}^{(q)} := \bar v + b_K^{\mathrm{shear}} + \sum_i v_{i,\mathrm{out}}^{(q)} + w_{\mathrm{low}}^{(q)}$ and $v_{\mathrm{err}}^{(q)} := \sum_i v_{i,\mathrm{in}}^{(q)} + w_{\mathrm{high}}^{(q)}$. Proceeding identically to Theorem 3.2 Steps 1–2 adds $(482 + 170\sqrt{L_0/Q}) A_{W, 2}$ per band, so summing over $q = 1,\dots,Q$ gives
$$
\frac{\kappa}{8} L_0 \ \le\ Q Y_2 + 170\sqrt{Q L_0}\, A_{W, 2} + 24\, e^{\frac{L_0}{2 Q}}\, A_V.
\tag{4.8}
$$
Now optimize $Q$ exactly as in Theorem 3.2 Step 3:
- If $A_V = 0$, taking $Q = 1$ gives Part 1 ($\frac{\kappa}{8} L_0 \le Y_2 + 170\sqrt{L_0} A_{W,2} \le Y_2\sqrt{L_0}$ since $L_0\ge 4$ and $1/2 + 170/482 < 1$, so $Y_2 > \frac{\kappa}{16}\sqrt{L_0}$).
- If $A_V \ge \frac{\kappa L_0}{384 e^2}$, then $Y_2 \ge 114 A_V > \frac{\kappa}{26} L_0$.
- If $0 < A_V < \frac{\kappa L_0}{384 e^2}$, set $Y := \log\frac{\kappa L_0}{384 A_V} > 2$ and $Q := \lceil L_0 / (2 Y)\rceil \ge 1$. As in Theorem 3.2 Step 3, $L_0/Q > 2 > \log 4$ and $24 e^{\frac{L_0}{2 Q}} A_V \le \frac{\kappa}{16} L_0$, leaving $\frac{\kappa}{16} L_0 \le Q Y_2 + 170\sqrt{Q L_0}\, A_{W, 2}$.
  - If $Q = 1$, then $Y_2 + 170\sqrt{L_0} A_{W, 2} \le (1/\sqrt{L_0} + 170/482)\sqrt{L_0}\, Y_2 < \sqrt{L_0}\, Y_2$, giving $Y_2 > \frac{\kappa}{16}\sqrt{L_0}$.
  - If $Q \ge 2$, then $Q < L_0 / Y$, so $\frac{\kappa}{16} L_0 < L_0\left(\frac{1}{Y} + \frac{170}{482\sqrt{Y}}\right) Y_2 < \frac{2 L_0}{\sqrt{Y}}\, Y_2$ (since $Y > 2 \implies \frac{1}{\sqrt{2}} + \frac{170}{482} < 1.06 < 2$), giving $Y_2 > \frac{\kappa}{32}\sqrt{Y}$.

This establishes the first inequality of (4.7). For the unconditional bound, suppose $Y_2 \le \frac{\kappa}{46}\sqrt{\log L_0}$. Since $L_0\ge 4$ implies $\frac{L_0}{26} > \frac{\sqrt{L_0}}{16} > \frac{\sqrt{\log L_0}}{46}$, only the third branch applies, with $A_V \le Y_2 / 114$ and $384/114 < 4$: then $\frac{\kappa L_0}{384 A_V} > \frac{\kappa L_0}{4 Y_2} \ge \frac{46 L_0}{4\sqrt{\log L_0}} > \sqrt{L_0}$ (since $\sqrt{\log L_0} < 11.5\sqrt{L_0}$ for all $L_0 \ge 4$), whence $Y_2 > \frac{\kappa}{32}\sqrt{\frac{1}{2}\log L_0} > \frac{\kappa}{46}\sqrt{\log L_0}$ (using $32\sqrt{2} < 45.3 < 46$), a contradiction. $\square$

---

### 4.3 Core-Free Multi-Scale Smooth Circular Vortices and Critical $W^{1,2}$ Disk Flows [PROVED]

**Theorem 4.4 (Core-free $\Omega(\sqrt{L})$ and critical-$W^{1,2}$ $\Omega(L^{1/3})$ for multi-scale disk flows, $K$-shears, and convex bi-Lipschitz maps).** *Let $F = f_N\circ\cdots\circ f_1$ be any finite composition of area-preserving bijections on $\mathbb T^2$ of up to five types:*
1. ***Smooth $K$-shears ($k\in\mathcal S$):*** *time-one maps of smooth $K$-shears $b_k$, with $A_S := \sum_{k\in\mathcal S}\operatorname{cost}(b_k)$.*
2. ***Arbitrary (core-free) multi-scale smooth circular vortices ($k\in\mathcal V$):*** *each $f_k$ is the time-one map of a smooth circular vortex $v_k(t, z) = \Omega_k(t, |\hat z - \hat c_k|)\,J(\hat z - \hat c_k)$ supported in $B_{r_k}(c_k)$ ($0 < r_k \le 1/4$, fixed center $c_k$, **no inner-core-ratio hypothesis**), with $A_V := \sum_{k\in\mathcal V}\operatorname{cost}(v_k)$ and $A_{\mathrm{area}}(\mathcal V) := \sum_{k\in\mathcal V}|B_{r_k}|$.*
3. ***Multi-scale smooth $W^{1,p}$ ($p > 2$) disk flows ($k\in\mathcal D_p$):*** *compactly supported in $B_{r_k}(c_k)$ ($0 < r_k\le 1/4$), with $A_{D, p} := \sum_{k\in\mathcal D_p}|B_{r_k}|^{1-1/p}\int_0^1\|D_x w_k(t)\|_{L^p(B_{r_k})}\,dt$, $A_D(\mathcal D_p) := \sum_{k\in\mathcal D_p}\operatorname{cost}(w_k)$, and $A_{\mathrm{area}}(\mathcal D_p) := \sum_{k\in\mathcal D_p}|B_{r_k}|$.*
4. ***Multi-scale smooth critical $W^{1,2}$ disk flows ($k\in\mathcal D_2$):*** *compactly supported in $B_{r_k}(c_k)$ ($0 < r_k\le 1/4$), with $A_{D, 2} := \sum_{k\in\mathcal D_2}|B_{r_k}|^{1/2}\int_0^1\|D_x w_k(t)\|_{L^2(B_{r_k})}\,dt$, $A_D(\mathcal D_2) := \sum_{k\in\mathcal D_2}\operatorname{cost}(w_k) \le A_{D, 2}$, and $A_{\mathrm{area}}(\mathcal D_2) := \sum_{k\in\mathcal D_2}|B_{r_k}|$.*
5. ***Convex bi-Lipschitz maps ($k\in\mathcal C$):*** *as in `refs/neon-notes.md` Theorem 5.10, with $A_C := \sum_{k\in\mathcal C} D_k^2$, $A_{\mathrm{Lip}} := \sum_{k\in\mathcal C}|\Omega_k|\log^+\operatorname{Lip}_d(f_k^{-1}|_{\Omega_k})$, and $A_{\mathrm{area}}(\mathcal C) := \sum_{k\in\mathcal C}|\Omega_k|$.*

*Put $A_{\mathrm{area}} := A_{\mathrm{area}}(\mathcal V) + A_{\mathrm{area}}(\mathcal D_p) + A_{\mathrm{area}}(\mathcal D_2) + A_{\mathrm{area}}(\mathcal C)$ and $Q_* := 1 + \frac{80 A_{\mathrm{area}}}{\kappa}$. If $|F(A_1)\triangle E| \le \eta \le \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon < \kappa/64$ ($\kappa\in(0, 1/2)$, $L_0 := \log\frac{\kappa}{64\varepsilon} > 0$), then*
$$
\frac{\kappa}{16} L_0
\ \le\ Q_*\!\left(3 + 22 K A_S + 132 A_V + \frac{136 p}{p - 2} A_{D, p} + 1442 A_{D, 2} + 2 A_{\mathrm{Lip}}\right)
\ +\ 510\sqrt{Q_* L_0}\, A_{D, 2}
\ +\ 90 A_C + 4\big(A_V + A_D(\mathcal D_p) + A_D(\mathcal D_2)\big) + 6\big(A_{\mathrm{area}}(\mathcal V) + A_{\mathrm{area}}(\mathcal D_p) + A_{\mathrm{area}}(\mathcal D_2)\big).
\tag{4.9}
$$
*(As in `refs/neon-notes.md` Corollary 5.3, (4.9) also holds with $K = 1$ when $k\in\mathcal S$ are discrete BV shears in arbitrary rational directions and $\eta < \kappa/8$.) In particular:*
- *(Core-free $\Omega(\sqrt{L})$)* *For arbitrary multi-scale interleavings of $K$-shears and **arbitrary core-free smooth circular vortices** ($A_{D,p} = A_{D,2} = A_C = 0$),*
  $$
  1 + K A_S + A_V + A_{\mathrm{area}} \ >\ \frac{\kappa}{412}\sqrt{L_0},
  \tag{4.10}
  $$
  *and for any bounded shear budget $K A_S = O(1)$, (4.9) gives the bilinear bound $(1 + A_{\mathrm{area}})(1 + A_V) = \Omega(\kappa^2 L_0)$ (so $A_V = \Omega(L_0)$ when $A_{\mathrm{area}} = O(1)$, and $A_{\mathrm{area}} = \Omega(\kappa^2 L_0)$ when $A_V = O(1)$). (Corrected 2026-11-26 17:45 EST per `referee.md` Entry 2, item 13; an earlier wording overstated this as $A_V + A_{\mathrm{area}} = \Omega(L_0)$.)*
- *(Critical $W^{1,2}$ $\Omega(L^{1/3})$)* *For $L_0 \ge 1$ and $A_{D,p} = A_{\mathrm{Lip}} = 0$ (including arbitrary multi-scale critical-$W^{1,2}$ disk flows + core-free circular vortices + $K$-shears + convex isometries),*
  $$
  1 + K A_S + A_V + A_{D, 2} + A_{\mathrm{area}} + A_C \ >\ \frac{\kappa}{2773}\, L_0^{1/3}.
  \tag{4.11}
  $$

*Proof.* Fix any $\rho\in(0, \kappa/64]\subset(0, 1/12]$ and $\delta\in(0, \rho]$. Starting from $D_0(c) := B_\rho(c)$, define open moving reference sets $D_k(c)$ inductively (maintaining $|D_k(c)| = \pi\rho^2$, $\sup_{z\in D_k(c)}\operatorname{dist}(z, \partial D_k(c)) \le \rho < 1/12$, $|\{c : w\in D_k(c)\}| = \pi\rho^2$, and $D_k(c_1)\cap D_k(c_2) = \emptyset$ whenever $d(c_1, c_2) > 2\rho$), and bound $\Delta_k := \frac{1}{\pi\rho^2}\int_{\mathbb T^2}(\Phi_k(c) - \Phi_{k-1}(c))\,dc$ where $\Phi_k(c) := \int_{B_\rho(c)}\log\frac{\rho}{\max(\operatorname{dist}(F_k(u), D_k(c)^c), \delta)}\,du$:
- *$k\in\mathcal S$, $k\in\mathcal D_p$, $k\in\mathcal C$, and fine $k\in\mathcal V\cup\mathcal D_2$ ($r_k < \rho$):* Handled verbatim as in `refs/neon-notes.md` Theorem 5.10 (lines 1391–1397).
- *$k\in\mathcal V$ with $r_k \ge \rho$ (coarse core-free circular vortex):* Apply Lemma 3.1 to $v_k$ at radius $r_* := \rho$, decomposing $v_k = v_{k,\mathrm{out}} + v_{k,\mathrm{in}}$. Because $v_k$ is purely tangential to concentric circles centered at the fixed point $c_k$, every trajectory preserves $|z - c_k| = r$ and rotates by net angle $\Theta_k(r) := \int_0^1\Omega_k(t, r)\,dt = \Theta_{k,\mathrm{out}}(r) + \Theta_{k,\mathrm{in}}(r)$, so the time-one maps satisfy the exact factorization $f_k = f_{k,\mathrm{in}}\circ f_{k,\mathrm{out}}$. Push the reference set across $f_{k,\mathrm{out}}$ by setting $D_k(c) := f_{k,\mathrm{out}}(D_{k-1}(c))$, and freeze $D_k(c)$ across $f_{k,\mathrm{in}}$:
  - By Lemma 3.1 (3.2), $\partial_r\Omega_{k,\mathrm{out}}(t, r) = 0$ for $r \le \rho/2$ and $|\partial_r\Omega_{k,\mathrm{out}}| \le |\partial_r\Omega_k|$, so `refs/neon-notes.md` Lemma 5.9a eq. (5.16) (with $\varrho_0 = \rho/2$, $40 + 3\frac{\rho}{\varrho_0} = 46$) gives $\Delta_{k,\mathrm{out}} \le 46\sqrt{2}\operatorname{cost}(v_k) < 66\operatorname{cost}(v_k)$.
  - Since $f_{k,\mathrm{in}}$ fixes $\mathbb T^2\setminus B_\rho(c_k)$ and moves points of $B_\rho(c_k)$ by at most $2\rho$, $1$-Lipschitzness of $\operatorname{dist}(\cdot, D_k(c)^c)$ gives $\Delta_{k,\mathrm{in}} \le |B_\rho(c_k)|\log(1 + \frac{2\rho}{\delta}) = \pi\rho^2\log(1 + \frac{2\rho}{\delta})$.
- *$k\in\mathcal D_2$ with $r_k \ge \rho$ (coarse critical $W^{1,2}$ disk flow):* Apply Lemma 4.2 at scale $\delta$ to write $w_k = w_{k,\mathrm{low}} + w_{k,\mathrm{high}}$; let $\widetilde\Phi_t^{(k)}$ be the flow of $w_{k,\mathrm{low}}$ and set $D_k(c) := \widetilde\Phi_1^{(k)}(D_{k-1}(c))$. Following the actual flow $\Phi_t^{(k)}(F_{k-1} u)$ inside $\widetilde\Phi_t^{(k)}(D_{k-1}(c))$ exactly as in `refs/neon-notes.md` Theorem 5.5 (noting that for each $t$, $u\mapsto \Phi_t^{(k)}(F_{k-1} u)$ is an area-preserving bijection mapping $\{u\in B_\rho(c) : r(t, c, u) > \delta\}$ injectively into $\widetilde\Phi_t^{(k)}(D_{k-1}(c))$) and applying Lemma 4.2 (4.3)–(4.5) with $E = B_{3 r_k}(c_k)$ gives
  $$
  \Delta_k \ \le\ \left(721 + 180\sqrt{2}\,\sqrt{\log\frac{\rho}{\delta}}\right) A_{D, 2}(w_k).
  $$

Applying two-disk disjointness (multiplying all terms by $2$, noting $2\cdot 721 = 1442$ and $360\sqrt{2} < 510$) to the scale-$\varepsilon$ matching $\pi$ gives, for every $\varepsilon \le \delta \le \rho \le \kappa/64$,
$$
\frac{\kappa}{8}\log\frac{\rho}{\delta}
\ \le\ 3 + 22 K A_S + 132 A_V + \frac{136 p}{p - 2} A_{D, p} + \left(1442 + 510\sqrt{\log\frac{\rho}{\delta}}\right) A_{D, 2} + 2 A_{\mathrm{Lip}}
$$
$$
+\ 24\sum_{\substack{k\in\mathcal C\\ D_k\ge\rho}} D_k\rho\!\left(1 + \log\frac{D_k}{\rho}\right)
+ 2\sum_{\substack{k\in\mathcal C\\ D_k < \rho}} |\Omega_k|\log\!\left(1 + \frac{D_k}{\delta}\right)
+ 2\sum_{\substack{k\in\mathcal V\\ r_k\ge\rho}} \pi\rho^2\log\!\left(1 + \frac{2\rho}{\delta}\right)
+ 2\sum_{\substack{k\in\mathcal V\cup\mathcal D_p\cup\mathcal D_2\\ r_k < \rho}} \min\!\left(\frac{r_k}{\delta}\operatorname{cost}_k,\ |B_{r_k}|\log\!\left(1 + \frac{2 r_k}{\delta}\right)\right).
\tag{4.12}
$$
Now set $Q := \max(1, \lceil 80 A_{\mathrm{area}} / \kappa\rceil) \le Q_*$ and $R_{\mathrm{b}} := \exp(L_0 / Q) > 1$.
- If $R_{\mathrm{b}} < 2$, then $\frac{\kappa}{16} L_0 < \frac{\kappa\log 2}{16} + 5(\log 2) A_{\mathrm{area}} < 3 + 4 A_{\mathrm{area}}$, which immediately implies (4.9) (since $A_{\mathrm{area}}(\mathcal C) \le A_C$).
- If $R_{\mathrm{b}} \ge 2$, set $\delta_q := \varepsilon R_{\mathrm{b}}^{q-1}$, $\rho_q := \varepsilon R_{\mathrm{b}}^q$ ($q = 1,\dots,Q$) and sum (4.12) over $q = 1,\dots,Q$:
  - The $\mathcal C$ terms and fine $\mathcal V\cup\mathcal D_p\cup\mathcal D_2$ terms sum exactly as in `refs/neon-notes.md` Theorem 5.10 to at most $90 A_C + 4(A_V + A_D(\mathcal D_p) + A_D(\mathcal D_2)) + 2(\log 3)(A_{\mathrm{area}}(\mathcal V) + A_{\mathrm{area}}(\mathcal D_p) + A_{\mathrm{area}}(\mathcal D_2)) + \frac{2 A_{\mathrm{area}}}{Q} L_0$.
  - For each $k\in\mathcal V$ with $\{q : \rho_q \le r_k\} \ne \emptyset$, letting $q_{\max} := \max\{q : \rho_q \le r_k\}$, we have $\rho_{q_{\max} - j} \le r_k R_{\mathrm{b}}^{-j}$ ($j \ge 0$), so (using $1 + 2 R_{\mathrm{b}} < 3 R_{\mathrm{b}}$ and $R_{\mathrm{b}} \ge 2$)
    $$
    2\sum_{\substack{1\le q\le Q \\ \rho_q \le r_k}} \pi\rho_q^2\log(1 + 2 R_{\mathrm{b}})
    \ \le\ 2|B_{r_k}|(\log 3 + \log R_{\mathrm{b}})\sum_{j=0}^\infty R_{\mathrm{b}}^{-2j}
    \ =\ \frac{2}{1 - R_{\mathrm{b}}^{-2}}|B_{r_k}|(\log 3 + \log R_{\mathrm{b}})
    \ \le\ \frac{8}{3}|B_{r_k}|\log 3 + \frac{8}{3}\frac{|B_{r_k}|}{Q} L_0.
    $$
  - Summing over $k\in\mathcal V$, the total $L_0 / Q$ coefficient is at most $(2 + \frac{8}{3}) A_{\mathrm{area}}(\mathcal V) + 2(A_{\mathrm{area}} - A_{\mathrm{area}}(\mathcal V)) < 5 A_{\mathrm{area}}$, so $\frac{5 A_{\mathrm{area}}}{Q} L_0 \le \frac{\kappa}{16} L_0$. Meanwhile, $(2 + \frac{8}{3})\log 3 = \frac{14}{3}\log 3 < 5.13 < 6$, and $\sum_{q=1}^Q 510\sqrt{L_0/Q}\, A_{D, 2} = 510\sqrt{Q L_0}\, A_{D, 2} \le 510\sqrt{Q_* L_0}\, A_{D, 2}$.

Subtracting $\frac{\kappa}{16} L_0$ proves (4.9). For (4.10), put $Z := K A_S + A_V + A_{\mathrm{area}}$ ($\kappa < 1/2$, $Q_* \le \frac{80}{\kappa}(Z + 1)$): (4.9) gives $\frac{\kappa}{16} L_0 \le \frac{80}{\kappa}(Z + 1)\cdot 132(Z + 1) + 6 Z < \frac{10563}{\kappa}(Z + 1)^2$, whence $Z + 1 > \frac{\kappa}{\sqrt{169008}}\sqrt{L_0} > \frac{\kappa}{412}\sqrt{L_0}$. For (4.11), put $W := 1 + K A_S + A_V + A_{D, 2} + A_{\mathrm{area}} + A_C$ ($L_0\ge 1$, $\kappa < 1/2$, $Q_* \le \frac{80}{\kappa} W$, $510\sqrt{80} < 4562$): (4.9) gives $\frac{\kappa}{16} L_0 \le \frac{115405}{\kappa} W^2 + \frac{4562}{\sqrt{\kappa}} W^{3/2}\sqrt{L_0}$. At least one summand exceeds $\frac{\kappa}{32} L_0$, giving either $W \ge \frac{\kappa}{\sqrt{3692960}}\sqrt{L_0} > \frac{\kappa}{1922}\sqrt{L_0}$ or $W \ge \frac{\kappa}{(32\cdot 4562)^{2/3}} L_0^{1/3} > \frac{\kappa}{2773} L_0^{1/3}$; since $L_0 \ge 1$, both yield (4.11). $\square$

---

### 4.4 Numerical Verification of Wave 2 Theorems and Exact-Grid Search in $S_V + S_H + R$ [NUMERICAL]

All Wave 2 computations were executed in compiled C (`clang -O2 -lm`) in `scripts/verify_wave2.c` and `scripts/search_sv_sh_r.c`.

1. **Lemma 4.2 on the adversarial needle-tip logarithmic spike (`scripts/verify_wave2.c`):**
   - Constructed the divergence-free logarithmic dipole $w = \nabla^\perp(y\, g(r))$ with $g(r) = \frac{\log((R^2 + s_0^2)/(r^2 + s_0^2))}{2\log(R/s_0)}\,\text{bump}(r/R)$ ($R = 0.12$, $|w(0.5, 0.5)| = 1$) on a $256\times 256$ periodic grid, and evaluated the exact periodic 2D Euclidean distance transform (Felzenszwalb–Huttenlocher algorithm) on $6\times 6$ shifted slit disks $D(c)$ of radius $\rho = 0.08$ with a needle slit poking to the center.
   - Across $(\delta, s_0) \in \{(0.020, 0.015), (0.010, 0.008), (0.005, 0.004)\}$: $\|D_x w\|_{L^2}$ decreased from $3.4474 \to 2.8445 \to 2.3865$ while $\mathrm{Coop}(w_{\mathrm{low}})$ increased from $0.0860 \to 0.1313 \to 0.1316$, confirming that $\mathrm{Coop}(w_{\mathrm{low}})/\|D_x w\|_{L^2}$ grows as $\delta\downarrow 0$ while staying well below the proved bounds:
     - $\|w_{\mathrm{high}}\|_{L^1} / (\delta\|D_x w\|_{L^2}) \in \{0.013, 0.007, 0.003\}$ (all $\le 1$);
     - $\mathrm{Coop}(w_{\mathrm{low}}) / \big((240 + 60\sqrt{2}\sqrt{\log(\rho/\delta)})\|D_x w\|_{L^2}\big) \in \{7\times 10^{-5}, 1.3\times 10^{-4}, 1.4\times 10^{-4}\}$ (all $\le 1$).
2. **Theorem 4.4 coarse-vortex inner-split geometric sum (`scripts/verify_wave2.c`):**
   - Across $Q = 15$ bands and $500$ log-spaced vortex radii $r_k$, $\max \big(\sum_{\rho_q\le r_k} 2\pi\rho_q^2\log(1 + 2 R_{\mathrm{b}})\big) / \big(\frac{8}{3}\pi r_k^2(\log 3 + \log R_{\mathrm{b}})\big)$ equalled $0.89824$ ($R_{\mathrm{b}} = 2$), $0.70738$ ($R_{\mathrm{b}} = 4$), $0.67813$ ($R_{\mathrm{b}} = 10$), and $0.69741$ ($R_{\mathrm{b}} = 100$) (all $\le 1$).
3. **Exact-grid search and structured comparisons in $S_V + S_H + R$ (`scripts/search_sv_sh_r.c`):**
   - Tested exact cell permutations on $(\mathbb Z/N\mathbb Z)^2$ ($N\in\{8, 16, 32, 64\}$) comparing periodic $V + H$ combs, discrete Arnold cat maps $C^k$, and stochastic greedy search ($30$ trials $\times$ $400$ candidate moves/step over vertical/horizontal strip shears, periodic combs, square quarter turns, and rectangle half turns) for $2\times 2$-box $\frac{1}{4}$-mixing.
   - At small $N\in\{8, 16, 32\}$, $1$-step combs (cost $N/2 - 1 = 3, 7, 15$) and $C^k$ (cost $8, 8, 12, 16$ for $N = 8, 16, 32, 64$) dominate because sweeping overhead only wins asymptotically at large $B^J$; no non-standard low-cost $S_V + S_H + R$ mechanism emerged.

---

### 4.5 Structural Analysis of "A Second Level of Sharing" and Skinny Elliptic Vortices [HEURISTIC]

We record two further structural obstructions from Wave 2 addressing `brief.md` Leads #2–#3 and Item 4:

1. **Why sharing quarter turns $Q_I$ across scales fails ("second level of sharing"):**
   - At a single refinement level $A_{B\ell}\to A_\ell$, the $O(1)$-cost local quarter-turn layer $Q_\ell$ can indeed be replaced by **one** global $90^\circ$ rotation $R_0$ of $(0, 1)^2$ (cost $1$) plus a tiny vertical correction shear $U_\ell$ of cost $1/B$: shifting odd half-columns of width $\ell/2$ by $B\ell/2$ produces $A_{B\ell}\oplus V_\ell$; applying $R_0$ gives $V_{B\ell}\oplus A_\ell$; and shifting odd columns of width $B\ell/2$ vertically by $\ell/2$ (cost $\frac{2}{B\ell}\cdot\frac{\ell}{2} = \frac{1}{B}$) produces $A_\ell$ exactly.
   - However, attempting to apply all $J$ vertical combs *before* a single shared global rotation $R_0$ fails: without rotating the horizontal stripes of period $\ell_j$ before applying the $(\ell_{j-1})$-comb, the vertical period remains $1$ instead of $\ell_j$, forcing vertical shifts of size $1/2$ on $\ell_{j-1}^{-1}$ columns and inflating the shear cost from $B$ to $B^j$. Thus, while vertical *translations* commute across scales and can be shared via one sweeping front, *rotations* must rotate the stripe orientation by $\Theta(1)$ between consecutive scales, preventing a second level of sharing below $\Omega(J)$.
2. **Skinny elliptic vortices (`refs/elliptic-vortex-approximation.pdf`) as local horizontal shears:**
   - On a horizontal ellipse $E_{a, b}$ of semi-axes $a \gg b$, rotating by tiny angle $\theta = k b/a$ generates an approximate local horizontal shear $(x, y)\mapsto (x - k y,\, y + O(k b^2/a^2) x)$ of horizontal displacement $\Delta x \sim k b$ at smooth flow cost $\Theta(k a b) = \Theta(a\,\Delta x)$, whereas a rigid half-turn costs $\Theta(a^2)$.
   - While this shows why elliptic vortices cannot be approximated by circular vortices + straight shears without losing $\log(a/b)$, it does **not** beat $O(L/\log L)$ for sweeping exchanges: pushing a vertical strip of width $\ell/2$ across a front by $\Delta x = \frac{3}{2}\ell$ requires flux $\Phi \sim \ell$ across the vertical midline, and any skinny ellipse of length $2\ell$ and height $L_y$ has cost-to-flux ratio $\sim (2\ell\Delta x)/(L_y\Delta x) = 2\ell/L_y$, which is minimized at $O(1)$ aspect ratio ($L_y \sim \ell$, matching the $2\ell\times\ell$ rectangle half-turn) and is globally capped by Theorem 1.2 (1.5).

---

## 5. Focused Investigation of the HSSS $S_V + S_H + R$ Model: Adaptive Scale Bounds, Exact Resolution of (1.6), Cooperman Obstructions, and Construction Attempts (2026-11-26 17:45 EST)

Following the supervisor's directive, we narrow all further work strictly to the discrete problem of Hadžić–Seeger–Smart–Street (§6.3 + §7): compositions $F = f_N\circ\cdots\circ f_1$ of vertical BV shears ($S_V$), horizontal BV shears ($S_H$), and rectangle half-turns / square quarter-turns ($R$, or more generally convex isometries/bi-Lipschitz maps), where `refs/neon-notes.md` Theorem 5.8 leaves the optimal cost between $\Omega(\sqrt{L})$ and $O(L/\log L)$.

In this section we establish three new rigorous results directly in $S_V + S_H + R$:
1. **Theorem 5.1 (Adaptive dyadic-scale strengthening of `refs/neon-notes.md` Theorem 5.8):** Replaces $A_{\mathrm{area}}$ in the bilinear product $A_{\mathrm{area}} A_S$ by the strictly smaller effective scale-area count $S_{\mathrm{eff}} := \sum_{j=1}^{K_0}\min(1, \frac{32 a_j}{\kappa}) \le \min(J_{\mathrm{occ}}, \frac{32 A_{\mathrm{area}}}{\kappa})$. Together with Theorem 4.1, this narrows the open $o(L/\log L)$ window further: any $o(L/\log L)$ composition in $S_V + S_H + R$ must simultaneously have $A_S = \omega(\log L)$, $A_{\mathrm{area}} = \omega(\log L)$, $J_{\mathrm{occ}} = \omega(\log L)$ occupied dyadic turn scales with $J_{\mathrm{occ}} A_S = \Omega(L)$, super-polynomially many $S_V\leftrightarrow S_H$ phase switches $m = L^{\omega(1)}$, and $N_C \ge \varepsilon^{-2+o(1)}$ turns.
2. **Proposition 5.2 (Refutation of raw (1.6) when $c \ll m$, and sharp corrected single-shear localized inequality):** Proves via an explicit $45^\circ$-tilted pair measure on a single vertical jump shear that raw eq. (1.6) ($m\log(1+c/m) + c\sqrt{m}$) fails by an unbounded factor $\Omega(\log(m/c))$ as $c/m\to 0$, and proves the exact two-sided corrected single-shear bound $m\log(1 + \frac{4 c}{m}) + 4 c\log(1 + \frac{m}{4 c})$.
3. **Proposition 5.3 (Sharpness of the signed $D\rho$ puncture loss in Cooperman's functional):** Proves via an explicit area-preserving slit involution $X$ that pushing a tiny turn $\Omega$ of diameter $D \ll \rho$ through Cooperman's moving-disk energy incurs $\ge \frac{1}{250} D\rho \gg D^2$ even for the **signed** averaged increment $\frac{1}{\pi\rho^2}\int_{\mathbb T^2}(E(f(X(B_\rho(c)))) - E(X(B_\rho(c))))\,dc$, establishing rigorously why Cooperman's moving-disk functional cannot break $\Omega(\sqrt{L})$ in $S_V + S_H + R$.

We also record our exact-grid commutator tests ($T_2, T_3$) and our systematic construction / summation diagnostics in §§5.4–5.5.

---

### 5.1 Adaptive Dyadic-Scale Strengthening of Theorem 5.8 in $S_V + S_H + R$ [PROVED]

**Theorem 5.1 (Adaptive dyadic-scale bilinear lower bound in $S_V + S_H + R$).** *Let $F = f_N\circ\cdots\circ f_1$ be a finite composition of smooth $K$-shears ($k\in\mathcal S$, total cost $A_S$) and convex bi-Lipschitz maps ($k\in\mathcal C$, total diameter-squared cost $A_C := \sum_{i\in\mathcal C} D_i^2$, $A_{\mathrm{Lip}} := \sum_{i\in\mathcal C}|\Omega_i|\log^+\operatorname{Lip}_d(f_i^{-1}|_{\Omega_i})$, $A_{\mathrm{area}} := \sum_{i\in\mathcal C}|\Omega_i|$), such that $|F(A_1)\triangle E| \le \eta \le \kappa/8$ for a set $E\subset\mathbb T^2$ that is $\kappa$-mixed at scale $\varepsilon < \kappa/64$ ($\kappa\in(0, 1/2)$, $L_0 := \log\frac{\kappa}{64\varepsilon} > 0$). Let $K_0 := \lfloor\log_2\frac{\kappa}{64\varepsilon}\rfloor \ge 0$. For $j = 1,\dots,K_0$, define the dyadic diameter shell $I_j := (\varepsilon 2^{j-1},\, \varepsilon 2^j]$, the shell turn area $a_j := \sum_{i\in\mathcal C,\, D_i\in I_j}|\Omega_i|$, and the effective scale-area count*
$$
S_{\mathrm{eff}} \ :=\ \sum_{j=1}^{K_0} \min\!\left(1,\ \frac{32 a_j}{\kappa}\right) \ \le\ \min\!\left(J_{\mathrm{occ}},\ \frac{32 A_{\mathrm{area}}}{\kappa}\right),
$$
*where $J_{\mathrm{occ}} := \#\{j\in\{1,\dots,K_0\} : a_j > 0\}$. Then*
$$
\frac{\kappa}{16}\log\frac{\kappa}{64\varepsilon}
\ \le\ \big(1 + 2 S_{\mathrm{eff}}\big)\big(4 + 22 K A_S + 2 A_{\mathrm{Lip}}\big) + 90 A_C.
\tag{5.1}
$$
*By the mollification argument of `refs/neon-notes.md` Corollary 5.3, (5.1) also holds with $K = 1$ for arbitrary finite compositions of discrete vertical and horizontal BV shears (or arbitrary rational BV shears) and convex bi-Lipschitz maps/turns ($A_{\mathrm{Lip}} = 0$ for $R$) whenever $\eta < \kappa/8$. In particular, for $S_V + S_H + R$, any composition of cost $o(L/\log L)$ must occupy $J_{\mathrm{occ}} = \omega(\log L)$ dyadic scales with $J_{\mathrm{occ}} A_S = \Omega(L)$.*

*Proof.* If $K_0 = 0$, then $L_0 < \log 2$, so $\frac{\kappa}{16} L_0 < \frac{\kappa\log 2}{16} < 4 \le (1 + 2 S_{\mathrm{eff}})\cdot 4$, and (5.1) holds trivially. Assume now $K_0 \ge 1$, so $K_0\log 2 > L_0 - \log 2$.

Call $j\in\{1,\dots,K_0\}$ **heavy** if $a_j > \frac{\kappa}{32}$ and **light** if $a_j \le \frac{\kappa}{32}$. Let $J_{\mathrm{heavy}} := \#\{j : a_j > \frac{\kappa}{32}\} \le S_{\mathrm{eff}}$. If $J_{\mathrm{heavy}} = K_0$ (no light scales), then $L_0 < (K_0 + 1)\log 2 = (J_{\mathrm{heavy}} + 1)\log 2 \le (1 + S_{\mathrm{eff}})\log 2$, so $\frac{\kappa}{16} L_0 < 4(1 + 2 S_{\mathrm{eff}})$ trivially.

Assume now that at least one scale is light. Removing the $J_{\mathrm{heavy}}$ heavy indices from $\{1,\dots,K_0\}$ leaves $r \in \{1,\dots,J_{\mathrm{heavy}} + 1\}$ maximal contiguous runs of light indices. Partition each light run $\{u_\ell,\dots,v_\ell\}$ ($\ell = 1,\dots,r$) greedily from left to right into consecutive nonempty blocks $B_{\ell, 1},\dots,B_{\ell, q_\ell}$ by placing as many consecutive indices into each block as possible subject to $\sum_{j\in B_{\ell, s}} a_j \le \frac{\kappa}{32}$. By maximality of each block, every adjacent pair $(B_{\ell, 2t-1}, B_{\ell, 2t})$ within run $\ell$ has combined area $> \frac{\kappa}{32}$, so $\lfloor q_\ell/2\rfloor\cdot\frac{\kappa}{32} < A_\ell := \sum_{j=u_\ell}^{v_\ell} a_j$, giving $q_\ell \le 2\lfloor q_\ell/2\rfloor + 1 \le 1 + \frac{64 A_\ell}{\kappa}$. Summing over $\ell = 1,\dots,r$ gives the total block count
$$
Q \ :=\ \sum_{\ell=1}^r q_\ell \ \le\ r + \frac{64}{\kappa}\sum_{j\text{ light}} a_j
\ \le\ 1 + J_{\mathrm{heavy}} + 2\sum_{j\text{ light}} \frac{32 a_j}{\kappa}
\ \le\ 1 + 2\sum_{j=1}^{K_0}\min\!\left(1,\ \frac{32 a_j}{\kappa}\right) \ =\ 1 + 2 S_{\mathrm{eff}}.
$$

List all $Q$ blocks in increasing order as $B_q = \{u'_q,\dots,v'_q\}$ ($q = 1,\dots,Q$, with $u'_q \le v'_q < u'_{q+1}$), and set $\delta_q := \varepsilon 2^{u'_q - 1}$, $\rho_q := \varepsilon 2^{v'_q}$. Then $\varepsilon \le \delta_1 < \rho_1 \le \delta_2 < \cdots < \rho_Q \le \kappa/64$, each band has ratio $R_q := \rho_q/\delta_q = 2^{v'_q - u'_q + 1} \ge 2$ (whence $\rho_{q+1} \ge 2\delta_{q+1} \ge 2\rho_q$ and $\delta_{q+1} \ge \rho_q \ge 2\delta_q$ for every $q < Q$), and
$$
\sum_{q=1}^Q \log\frac{\rho_q}{\delta_q} \ =\ (K_0 - J_{\mathrm{heavy}})\log 2 \ >\ L_0 - (J_{\mathrm{heavy}} + 1)\log 2,
\qquad
\sum_{\substack{i\in\mathcal C \\ \delta_q < D_i < \rho_q}} |\Omega_i| \ \le\ \sum_{j\in B_q} a_j \ \le\ \frac{\kappa}{32}.
$$
Apply eq. (5.14) of `refs/neon-notes.md` Theorem 5.8 at $(\rho_q, \delta_q)$ on the scale-$\varepsilon$ matching $\pi$ and sum over $q = 1,\dots,Q$:
1. *Coarse-turn sum ($\rho_q \le D_i$):* Since $\rho_{q+1} \ge 2\rho_q$, for each $i\in\mathcal C$ with $q_{\max} := \max\{q : \rho_q \le D_i\}$, $\rho_{q_{\max}-s}/D_i \le 2^{-s}$ ($s\ge 0$). Exactly as in `refs/neon-notes.md` lines 1213–1216 (with $t = 1/2$), $24\sum_{\rho_q\le D_i} D_i\rho_q(1 + \log(D_i/\rho_q)) \le 24(2 + 4/e) D_i^2 < 84 D_i^2$, totalling $\le 84 A_C$.
2. *Tiny-turn sum ($D_i \le \delta_q$):* Since $\delta_{q+1} \ge 2\delta_q$, for each $i\in\mathcal C$ with $q_{\min} := \min\{q : \delta_q \ge D_i\}$, $D_i/\delta_{q_{\min}+s} \le 2^{-s}$, so $2\sum_{\delta_q\ge D_i}|\Omega_i|\log(1 + D_i/\delta_q) \le 2|\Omega_i|\sum_{s=0}^\infty 2^{-s} = 4|\Omega_i|$, totalling $\le 4 A_{\mathrm{area}}$.
3. *In-band sum ($\delta_q < D_i < \rho_q$):* Since $R_q \ge 2$, $\log(1 + D_i/\delta_q) < \log(1 + R_q) < \log 2 + \log R_q$, so on band $q$ this sum is at most $2(\log 2)\sum_{\delta_q < D_i < \rho_q}|\Omega_i| + 2\cdot\frac{\kappa}{32}\log\frac{\rho_q}{\delta_q}$. Summing over disjoint bands gives $\le 2(\log 2) A_{\mathrm{area}} + \sum_{q=1}^Q \frac{\kappa}{16}\log\frac{\rho_q}{\delta_q}$.

Combining all terms (noting $84 A_C + (4 + 2\log 2) A_{\mathrm{area}} < 90 A_C$) and subtracting $\sum_{q=1}^Q \frac{\kappa}{16}\log\frac{\rho_q}{\delta_q}$ from the left-hand side $\sum_{q=1}^Q \frac{\kappa}{8}\log\frac{\rho_q}{\delta_q}$ yields
$$
\frac{\kappa}{16}\big(L_0 - (J_{\mathrm{heavy}} + 1)\log 2\big)
\ <\ Q\big(3 + 22 K A_S + 2 A_{\mathrm{Lip}}\big) + 90 A_C.
$$
Because $\frac{\kappa\log 2}{16} < 0.022 < 1$ and $J_{\mathrm{heavy}} + 1 \le 1 + S_{\mathrm{eff}} \le 1 + 2 S_{\mathrm{eff}}$, moving $\frac{\kappa\log 2}{16}(J_{\mathrm{heavy}} + 1)$ to the right-hand side and using $Q \le 1 + 2 S_{\mathrm{eff}}$ proves (5.1). $\square$

---

### 5.2 Exact Resolution of (1.6) for Single-Direction Shears: Counterexample for $c \ll m$ and Sharp Corrected Bound [PROVED]

**Proposition 5.2 (Refutation of raw (1.6) when $c \ll m$, and exact localized single-shear bound).**
1. *(Counterexample to raw eq. (1.6))* *For every $0 < c < m/4 \le 1/16$ and every $\varepsilon\in(0, c)$, let $F(x, y) := (x,\, (y + \frac{c}{2}\mathbf 1_{[0, 1/2)}(x))\bmod 1)$ be the single vertical jump shear of cost $\operatorname{TV}(\frac{c}{2}\mathbf 1_{[0, 1/2)}) = c$. Then there exists a positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ of total mass $\frac{m}{2} - c < m$ with both marginals $\pi_1, \pi_2 \le \mathrm{Leb}$ such that*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(Fu, Fv)}{d_\varepsilon(u, v)}\,d\pi(u, v) \ >\ \frac{c}{16}\log\frac{m}{2 c},
   \tag{5.2}
   $$
   *so the ratio of the left-hand side to $m\log(1 + c/m) + c\sqrt{m}$ exceeds $\frac{1}{20}\log\frac{m}{2 c} \to +\infty$ as $c/m\to 0$.*
2. *(Sharp corrected single-shear localized bound)* *Let $F(z) = z + e\,g(k\cdot z)\bmod\mathbb Z^2$ be any rational BV shear ($k\in\mathbb Z^2\setminus\{0\}$ primitive, $e := k^\perp/|k|$, cost $c := |k|\operatorname{TV}(g) > 0$). For every $\varepsilon \ge 0$ ($d_0 := d$) and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ of total mass $m := \pi(\mathbb T^2\times\mathbb T^2) \in (0, 1]$ with $\pi_1, \pi_2 \le \mathrm{Leb}$, supported off the measure-zero union of discontinuity lines of $F$,*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(Fu, Fv)}{d_\varepsilon(u, v)}\,d\pi(u, v)
   \ \le\ m\log\!\left(1 + \frac{4 c}{m}\right) + 4 c\log\!\left(1 + \frac{m}{4 c}\right).
   \tag{5.3}
   $$

*Proof.*
**Part 1.** Define $\pi$ as the pushforward of Lebesgue measure on $(-m/2, -c)\times\mathbb T$ under $(x, y)\mapsto \big((x, y),\, (-x,\, y - 2 x)\big)\in\mathbb T^2\times\mathbb T^2$ (identifying $\mathbb T$ with $[-1/2, 1/2)$). Clearly $\pi(\mathbb T^2\times\mathbb T^2) = \frac{m}{2} - c < m$, $\pi_1 = \mathbf 1_{(-m/2, -c)\times\mathbb T}\mathrm{Leb}\le\mathrm{Leb}$, and $(x, y)\mapsto(-x, y - 2 x)$ is a bijection $(-m/2, -c)\times\mathbb T \to (c, m/2)\times\mathbb T$ of Jacobian determinant $-1$, so $\pi_2 = \mathbf 1_{(c, m/2)\times\mathbb T}\mathrm{Leb}\le\mathrm{Leb}$. For $s := -x \in (c, m/2)$, $u = (-s, y)\in(-1/2, 0)\times\mathbb T$ is fixed by $F$ while $v = (s, y + 2 s)\in(0, 1/2)\times\mathbb T$ shifts vertically by $+c/2$. Since $2 s < m \le 1/4$ and $2 s + c/2 < 5 m/4 \le 5/16 < 1/2$, we have $d(u, v)^2 = 8 s^2 > 8\varepsilon^2$ and $d(Fu, Fv)^2 = (2 s)^2 + (2 s + c/2)^2 = 8 s^2 + 2 c s + c^2/4 > 8 s^2(1 + \frac{c}{4 s})$. Because $\frac{c}{4 s} \in (0, 1/4)$ and $\log(1 + t) > t/2$ on $(0, 1)$, we obtain $\log\frac{d_\varepsilon(Fu, Fv)}{d_\varepsilon(u, v)} = \frac{1}{2}\log\frac{d(Fu, Fv)^2}{d(u, v)^2} > \frac{c}{16 s}$. Integrating over $s\in(c, m/2)$ yields (5.2). Meanwhile, $m\log(1 + c/m) + c\sqrt{m} \le c(1 + \sqrt{m}) \le \frac{5}{4} c$, so the ratio exceeds $\frac{1}{20}\log\frac{m}{2 c}$.

**Part 2.** Put $s(z) := k\cdot z\bmod 1\in\mathbb T$, $\nu := |k|\,|Dg|$ on $\mathbb T$ ($\nu(\mathbb T) \le c$), and define the 1D open-arc maximal function $M_{\mathbb T}^{\mathrm{open}}\nu(s_0) := \sup\{\frac{\nu(U)}{|U|} : U\subset\mathbb T\text{ open arc with } s_0\in U\}$. By the exact proof of Theorem 4.1 Step 1 (which already passes to open arcs $U_s$ of length $< 1/2$), $|\{s_0\in\mathbb T : M_{\mathbb T}^{\mathrm{open}}\nu(s_0) > \lambda\}| \le \frac{4 c}{\lambda}$ for every $\lambda > 0$.

Fix $(u, v)\in\operatorname{supp}(\pi)$. If $s(u) = s(v)$ then $d(Fu, Fv) = d(u, v)$ and the integrand is $0$. Otherwise, let $\gamma\subset\mathbb T$ be a shortest open arc between $s(u)$ and $s(v)$ of length $\delta := d_{\mathbb T}(s(u), s(v)) \in (0, 1/2]$, so $\delta \le |k|\,d(u, v)$. Extending $\gamma$ past $s(u)$ by any $\eta > 0$ yields an open arc $U_\eta\subset\mathbb T$ containing $s(u)$ and $\gamma$ of length $\delta + \eta$, whence $\frac{\nu(\gamma)}{\delta} = \lim_{\eta\downarrow 0}\frac{\nu(\gamma)}{\delta + \eta} \le M_{\mathbb T}^{\mathrm{open}}\nu(s(u))$. Thus
$$
\big|g(s(u)) - g(s(v))\big| \ \le\ \frac{1}{|k|}\nu(\gamma) \ \le\ \frac{\delta}{|k|}\,M_{\mathbb T}^{\mathrm{open}}\nu(s(u)) \ \le\ d(u, v)\,M_{\mathbb T}^{\mathrm{open}}\nu(s(u)),
$$
giving $\log^+\frac{d_\varepsilon(Fu, Fv)}{d_\varepsilon(u, v)} \le \log^+\frac{d(Fu, Fv)}{d(u, v)} \le \log(1 + M_{\mathbb T}^{\mathrm{open}}\nu(s(u)))$. Put $\mu_1 := s_\#\pi_1$ on $\mathbb T$; since $s_\#\mathrm{Leb}_{\mathbb T^2} = \mathrm{Leb}_{\mathbb T}$ and $\pi_1 \le \mathrm{Leb}_{\mathbb T^2}$, we have $\mu_1 \le \mathrm{Leb}_{\mathbb T}$ and $\mu_1(\mathbb T) = m$, so $\mu_1(\{M_{\mathbb T}^{\mathrm{open}}\nu > \lambda\}) \le \min(m,\, 4 c/\lambda)$. Writing $\log(1 + y) = \int_0^y \frac{d\lambda}{1 + \lambda}$ and splitting at $\lambda_0 := 4 c / m$ gives
$$
\iint \log^+\frac{d_\varepsilon(Fu, Fv)}{d_\varepsilon(u, v)}\,d\pi
\ \le\ \int_0^{4 c/m} \frac{m}{1 + \lambda}\,d\lambda + \int_{4 c/m}^\infty \frac{4 c}{\lambda(1 + \lambda)}\,d\lambda
\ =\ m\log\!\left(1 + \frac{4 c}{m}\right) + 4 c\log\!\left(1 + \frac{m}{4 c}\right). \quad\square
$$

---

### 5.3 Exact Sharpness of the Signed $D\rho$ Puncture Loss in Cooperman's Functional [PROVED]

In `refs/neon-notes.md` Theorem 3.5 Case B and Theorem 5.8, pushing Cooperman's moving-disk energy $E(D) := \int_D \log\frac{1}{\operatorname{dist}(z, \partial D)}\,dz$ through a small turn $f$ of diameter $D \ll \rho$ incurs an upper bound $O(D\rho)$ instead of $O(D^2)$, forcing the $Q$-band splitting that stalls at $\Omega(\sqrt{L})$. One might hope that keeping the **signed** difference $E(f(D(c))) - E(D(c))$ (instead of taking $\log^+$ pointwise) cancels the $D\rho$ term down to $O(D^2)$. We prove this is false: the $D\rho$ puncture loss is sharp even for the signed averaged increment.

**Proposition 5.3 (Sharp signed $D\rho$ puncture lower bound for Cooperman's moving-disk energy).** *Let $\rho\in(0, 1/16]$ and $a\in(0, \rho/16000]$, so the open square $\Omega := (-a/2, a/2)^2\subset\mathbb T^2$ has diameter $D := a\sqrt{2}$. Let $f : \mathbb T^2\to\mathbb T^2$ be the $180^\circ$ half-turn of $\Omega$ about $(0, 0)$ (fixing $\mathbb T^2\setminus\Omega$). Then there exists an explicit area-preserving involution $X : \mathbb T^2\to\mathbb T^2$ such that, setting $D(c) := \operatorname{int}(X(B_\rho(c)))$ and $D'(c) := \operatorname{int}(f(D(c)))$,*
$$
\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\Big(E(D'(c)) - E(D(c))\Big)\,dc \ >\ \frac{1}{250}\,D\rho.
\tag{5.4}
$$

*Proof.* Identify $\mathbb T^2$ with $[-1/2, 1/2)^2$ and set $\delta := a/16$. Define the two disjoint open rectangles of area $2\rho\delta$
$$
S_{\mathrm{in}} := (0, 2\rho)\times(-\delta/2, \delta/2), \qquad
S_{\mathrm{out}} := (0, 2\rho)\times\left(\frac{1}{2} - \frac{\delta}{2},\ \frac{1}{2} + \frac{\delta}{2}\right)\pmod 1,
$$
and let $X$ swap $S_{\mathrm{in}}$ and $S_{\mathrm{out}}$ by vertical translation $(x, y)\mapsto(x, (y + 1/2)\bmod 1)$ while fixing $\mathbb T^2\setminus(S_{\mathrm{in}}\cup S_{\mathrm{out}})$. For every $c\in\mathbb T^2$, $D(c)$ and $D'(c)$ are open sets of area $\pi\rho^2$; write $r(z) := \operatorname{dist}(z, D(c)^c)$ and $r'(z) := \operatorname{dist}(z, D'(c)^c)$. Split $c = (c_1, c_2)\in[-1/2, 1/2)^2$ into two regions:

**Region B ($|c_2| > 1/4$).** Since $\rho \le 1/16$, $B_\rho(c)$ is strictly disjoint from $\overline{S_{\mathrm{in}}}\cup\overline{\Omega}$, so $D(c) = (B_\rho(c)\setminus\overline{S_{\mathrm{out}}}) \cup P(c)$ where $P(c) := X(B_\rho(c)\cap S_{\mathrm{out}}) \subset S_{\mathrm{in}}$. Every point of $B_\rho(c)\setminus\overline{S_{\mathrm{out}}}$ lies at distance $> 1/8 = 2\rho$ from $\overline{\Omega}$ while having $r(z) \le \rho$, so $f$ leaves $r(z)$ unchanged there. On $P(c)\subset S_{\mathrm{in}}$, every point has $r(z) \le \delta/2$, and $D'(c)\cap B_{2\rho}(0) = (P(c)\setminus\overline{\Omega})\cup f(P(c)\cap\Omega)$ separates $P(c)\setminus\overline{\Omega}\subset(a/2, 2\rho)\times(-\delta/2, \delta/2)$ from $f(P(c)\cap\Omega)\subset(-a/2, 0)\times(-\delta/2, \delta/2)$ by distance $\ge a/2 > \delta$. Hence $r'(z) \le r(z)$ on $P(c)\setminus\overline{\Omega}$ and $r'(f(z)) \le \operatorname{dist}(f(z), \partial(f(P(c)\cap\Omega))) = \operatorname{dist}(z, \partial(P(c)\cap\Omega)) \le r(z)$ on $P(c)\cap\Omega$. Thus $E(D'(c)) - E(D(c)) \ge 0$ for every $c$ in Region B.

**Region A ($|c_2| \le 1/4$).** Here $B_\rho(c)\cap\overline{S_{\mathrm{out}}} = \emptyset$, so $D(c) = B_\rho(c)\setminus\overline{S_{\mathrm{in}}}$.
1. *If $|c| \ge \rho + a$:* Then $B_\rho(c)\cap\Omega = \emptyset$, so $D'(c) = D(c)$ and $E(D'(c)) - E(D(c)) = 0$.
2. *If $|c| < \rho - a$:* Then $\overline{\Omega}\subset B_\rho(c)$, so $D'(c) = B_\rho(c)\setminus S'$ where $S' := ([-a/2, 0]\cup[a/2, 2\rho])\times[-\delta/2, \delta/2]$.
   - *Negative part on $D(c)\cap\Omega$:* Let $p(z)\in D(c)^c$ be closest to $z\in D(c)\cap\Omega$. If $p(z)\in\overline{\Omega}$, then $f(p(z))\in D'(c)^c$ and isometry of $f|_{\overline{\Omega}}$ gives $r'(f(z)) \le r(z)$. If $p(z)\notin\overline{\Omega}$, then $p(z)\in D'(c)^c$, $r(z) \ge \operatorname{dist}(z, \partial\Omega)$, and $r'(f(z)) \le d(f(z), z) + r(z) \le D + r(z)$. Hence $\int_{D(c)\cap\Omega}\log^+\frac{r'(f(z))}{r(z)}\,dz \le \int_\Omega\log(1 + \frac{D}{\operatorname{dist}(z, \partial\Omega)})\,dz < 3 D^2 = 6 a^2$ (Lemma 2.2 Step 2).
   - *Negative part on $D(c)\setminus\Omega$ ($f(z) = z$):* Since $D(c)^c\setminus D'(c)^c = (0, a/2)\times[-\delta/2, \delta/2]$, $r'(z) > r(z)$ requires $p(z)\in(0, a/2)\times[-\delta/2, \delta/2]$. If $x \le 0$ or $x \ge a/2$, the projection $(0, v)$ or $(a/2, v)$ lies in $S'\subset D'(c)^c$ and is closer to $z$ than $(u, v)$ for $u\in(0, a/2)$, so $r'(z) \le r(z)$. Thus $r'(z) > r(z)$ only on $x\in(0, a/2)$, $|y|\ge a/2$, where $r(z) = |y| - \delta/2 \ge \frac{15}{32} a > \frac{a}{3}$ and $r'(z) \le |z - (a/2, \operatorname{sgn}(y)\delta/2)| \le \sqrt{r(z)^2 + a^2/4}$, giving $\log\frac{r'(z)}{r(z)} \le \frac{a^2}{8 r(z)^2}$. Integrating over $x\in(0, a/2)$ and $r\ge a/3$ contributes at most $2\cdot\frac{a}{2}\int_{a/3}^\infty \frac{a^2}{8 r^2}\,dr = \frac{3}{8} a^2$. Thus the total negative part for every $|c| < \rho - a$ is $< 7 a^2$.
   - *Positive part for $c\in B_{\rho/2}(0)$ (area $\frac{1}{4}\pi\rho^2$):* Consider the left quarter-annulus $L_- := \{(r\cos\theta, r\sin\theta) : a \le r \le \rho/4,\ 3\pi/4 \le \theta \le 5\pi/4\}\subset D(c)\setminus\Omega$. For $z\in L_-$, $\operatorname{dist}(z, \partial B_\rho(c)) > \rho/4 \ge r$, and every $(u, v)\in\overline{S_{\mathrm{in}}}$ ($u\ge 0$, $|v|\le\delta/2$) satisfies $|z - (u, v)| \ge |z - (u, 0)| - \delta/2 \ge r - a/32$, so $r(z) \ge r - a/32$. Meanwhile $(-a/2, 0)\in S'\subset D'(c)^c$, so $r'(z)^2 \le r^2 + a r\cos\theta + a^2/4 \le r^2 - \frac{a r}{\sqrt{2}} + \frac{a^2}{4} < (r - a/4)^2$ (since $r \ge a$ and $\frac{1}{\sqrt{2}} - \frac{1}{2} > \frac{3}{16}$), giving $r'(z) < r - a/4$. Hence $\frac{r(z)}{r'(z)} > 1 + \frac{7 a}{32 r}$ and $\log\frac{r(z)}{r'(z)} > \frac{7 a}{64 r} > \frac{a}{10 r}$ (as $\log(1 + t) > t/2$ on $(0, 1)$). Integrating over $L_-$ gives
     $$
     \int_{L_-}\log\frac{r(z)}{r'(z)}\,dz \ >\ \frac{\pi}{2}\int_a^{\rho/4} \frac{a}{10 r}\,r\,dr \ =\ \frac{\pi}{20} a\left(\frac{\rho}{4} - a\right) \ >\ 0.039\,a\rho.
     $$
3. *If $\rho - a \le |c| < \rho + a$ (annulus of area $4\pi\rho a$):* Using $f = f^{-1}$, we bound $E(D(c)) - E(D'(c)) = \int_{D'(c)}\log\frac{r'(w)}{r(f(w))}\,dw$ pointwise. On $w\in D'(c)\cap\Omega$, if the closest point $q\in D(c)^c$ to $f(w)$ lies in $\Omega$ then $r'(w) \le r(f(w))$; otherwise $r(f(w)) \ge \operatorname{dist}(f(w), \partial\Omega)$ and $r'(w) \le r(f(w)) + D$, integrating to $< 3 D^2 = 6 a^2$. On $w\in D'(c)\setminus\Omega$, $r'(w) > r(w)$ requires $q\in\Omega$, so $d(w, \Omega) \le r(w) \le \rho$ and $r'(w) \le r(w) + D$, integrating via Steiner's formula ($\mathcal H^1(\partial\Omega) = 4 a < \pi D$) to at most $\int_0^\rho (\pi D + 2\pi s)\log(1 + D/s)\,ds \le \pi D^2(1 + \log(1 + \rho/D)) + 2\pi D\rho$. Multiplying by the annulus weight $\frac{4\pi\rho a}{\pi\rho^2} = \frac{4 a}{\rho}$ yields at worst
   $$
   -\frac{4 a}{\rho}\Big(6 a^2 + 2\pi a^2\big(1 + \log(1 + \rho/D)\big) + 2\pi\sqrt{2}\,a\rho\Big) \ >\ -40 a^2
   $$
   (since $8\pi\sqrt{2} < 35.6$ and $a/\rho \le 1/16000$).

Summing all regions over $c\in\mathbb T^2$ with weight $\frac{1}{\pi\rho^2}$ gives
$$
\frac{1}{\pi\rho^2}\int_{\mathbb T^2}\Big(E(D'(c)) - E(D(c))\Big)\,dc
\ >\ \frac{1}{4}\cdot 0.039\,a\rho - 7 a^2 - 40 a^2
\ =\ 0.00975\,a\rho - 47 a^2 \ >\ 0.0068\,a\rho \ >\ \frac{1}{250}\,D\rho,
$$
since $a \le \rho/16000$ and $0.0068/\sqrt{2} > 0.0048 > 1/250$. $\square$

---

### 5.4 Numerical Verification of Section 5 and Exact-Grid Commutator Checks [NUMERICAL]

All tests were compiled and run with `clang -O2 -lm` in `scripts/test_mini_m_sharp.c` and `scripts/verify_sec5.c`:
1. **Theorem 5.1 (adaptive dyadic-scale partition — `scripts/verify_sec5.c`):** Tested across $500$ random $60$-scale turn-area profiles mixing empty, light, and heavy scales ($\kappa = 1/4$): $0$ violations of $Q \le 1 + 2 S_{\mathrm{eff}}$ ($\max Q/(1 + 2 S_{\mathrm{eff}}) = 0.6499$), $\max\text{coarse}/(84 D^2) = 0.9659 \le 1$, $\max\text{tiny}/4 = 0.7809 \le 1$.
2. **Proposition 5.2 (counterexample to raw (1.6) & sharpness of corrected bound — `scripts/test_mini_m_sharp.c`, `scripts/verify_sec5.c`):**
   - For $m = 0.25$ and $c \in \{10^{-2}, 10^{-3}, 10^{-4}, 10^{-5}, 10^{-6}\}$, the $45^\circ$-tilted pair integral $E(\pi, F)$ had ratio $E/(m\log(1 + c/m) + c\sqrt{m}) \in \{0.213, 0.403, 0.594, 0.786, 0.978\}$ (growing linearly by $+0.192$ per decade of $1/c$), while the ratio to the proved bound (5.3) stayed $\le 0.3466$ across all $12$ $(m, c)$ pairs tested.
   - Across $15$ $(m, c)$ regimes spanning $c \ll m$, $m < c < \sqrt{m}$, and $c \gg \sqrt{m}$ on square local cat maps, anisotropic local cat maps ($4:1$ aspect ratio), and $45^\circ$-tilted jumps, the corrected conjecture $m\log(1 + c/m) + c\log(1 + m/c) + c\sqrt{m}$ held everywhere with $\max\text{ratio} = 0.3226$.
3. **Proposition 5.3 (signed slit-disk Cooperman puncture — `scripts/verify_sec5.c`):** Exact $256\times 256$ periodic 2D EDT averaged over $5\times 5$ centers in $B_{\rho/2}(0)$ ($\rho = 0.16$) gave:
   - $a = 0.040$ ($D = 0.0566$): $\Delta E = +0.002591$, $\Delta E/(D\rho) = 0.2863$, $\Delta E/D^2 = 0.81$;
   - $a = 0.025$ ($D = 0.0354$): $\Delta E = +0.001666$, $\Delta E/(D\rho) = 0.2945$ (constant in $D$), $\Delta E/D^2 = 1.33$ (growing as $\rho/D$).
4. **Exact-grid verification of iterated shear commutators $T_2, T_3$ (`scripts/test_mini_m_sharp.c`):**
   - $T_2 = S_{\mathrm{stair}}^{-1}\circ H_\ell^{-1}\circ S_{\mathrm{stair}}\circ H_\ell$ ($B = 4$, $N = 32$, $\ell = 1/16$, cost $6 B = 24$): $0 / 1{,}024$ cell mismatches against exact shift $N/2$ on odd half-rows.
   - $T_3 = (S_{\mathrm{stair}}^V)^{-1}\circ (T_2^H)^{-1}\circ S_{\mathrm{stair}}^V\circ T_2^H$ ($B = 4$, $N = 128$, $\ell = 1/64$, cost $16 B = 64$): $0 / 16{,}384$ cell mismatches against exact shift $N/2$ on odd half-columns.

---

### 5.5 Structural Diagnostics in $S_V + S_H + R$: Why Both $o(L/\log L)$ Constructions and Naive (1.6) Summation Stall [HEURISTIC]

1. **Why naive summation of the corrected localized inequality $E(\pi, F) \lesssim m\log(1 + c/m) + c\log(1 + m/c) + c\sqrt{m}$ does not immediately close $\Omega(L/\log L)$ in $S_V + S_H + R$:**
   - Partitioning $[0, 1]$ into $K$ epochs of shear cost $c_r = A_S / K$ and merging all turn-hitting pairs inside epoch $I_r$ into a single application of the localized bound gives a false $O(M)$ upper bound on `sweeping-parallel-bands` ($A_S = A_{\mathrm{area}} = M$, $L = M\log M$) because inside epoch $I_r$ of width $1/M$, the $M^{j-1}$ columns of width $\ell_j = M^{-j}$ experience $M^{j-1}$ *distinct* sub-intervals $[t_1, t_2]\subset I_r$ of shear cost $M^{1-j}$ (each with $c/m = M$, summing to $M\log M$ across epochs).
   - Conversely, applying the localized bound separately to each individual turn $\Omega_k$ of area $m_k$ without grouping simultaneous turns overcounts $\sum_k c_k\sqrt{m_k}$ by $\varepsilon^{-1}$ when $N_C = \varepsilon^{-2}$ tiny turns are followed by a global cat map $C^B$.
   - Meanwhile, on the Cooperman side, Proposition 5.3 + the sheared-strip freeze example + Arnold's cat map $C^B$ show that all three losses in Theorem 5.1 / Theorem 5.8 ($D_k\rho$ when pushing, $|\Omega_k|\log(D_k/\delta)$ when freezing, and $Q A_S$ across $Q$ bands) are sharp for Cooperman's functional.
2. **Why iterated commutators and 2D sweeps fail to beat $O(L/\log L)$ in $S_V + S_H + R$:**
   - Exact $K$-fold commutators $T_K$ (verified for $K = 2, 3$ in §5.4) refine by $B^K$ with zero turns, but satisfy $C_K = 2 C_{K-1} + 4 B = \Theta(2^K B)$ (and any pure $S_V + S_H$ gadget is bounded below by $\Omega(L)$ via Cooperman [2023]).
   - Attempting to share $S_V + S_H$ shears of cost $B$ across $J$ scales faces a dichotomy: (i) if swapped strips experience only rigid translations inside quadrants (as in the 2D sweep $b = (B\mathbf 1_{\{y>t\}}, B\mathbf 1_{\{x>t\}})$), $V$ and $H$ translations commute and add linearly, giving at most factor $B$ per scale ($O(B + J) = O(L/\log L)$); (ii) if swapped strips undergo internal alternating $V+H$ stretching to gain $e^{cB}$, continuous stretching is globally capped at $\int\log|D^{\mathrm{ac}} F|_{\mathrm{op}}\,dz \le A_S = B$ regardless of arbitrary interleaving with turns, while crossing a jump front of strength $B$ at horizontal shear speed $v$ gives $v$ crossings of factor $1 + B/v$, yielding $v\log(1 + B/v) \le B$.
   - Replacing the quarter-turn layer $Q_I$ (cost $1$ per scale) with an asymmetric horizontal comb $H_j$ of row height $h_j = h_{j-1}/\sqrt{B}$ and shift $w_j = h_{j-1}/B$ drops the refinement shear cost to $1/\sqrt{B} \ll 1$, **but** $H_j$ is global in $x$ and breaks commutation with coarser vertical exchanges $E_{I'}$, while multi-front ($M$-front) sweeping still forces $M \le B/(2 h_0) = B$ and horizontal cost $\ge 1/(M h_j) \gg 1$.

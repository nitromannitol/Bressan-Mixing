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
2. **Proposition 5.2 (Refutation of raw (1.6) when $c \ll m$, and corrected single-shear localized inequality):** Proves via an explicit $45^\circ$-tilted pair measure on a single vertical jump shear that raw eq. (1.6) ($m\log(1+c/m) + c\sqrt{m}$) fails by an unbounded factor $\Omega(\log(m/c))$ as $c/m\to 0$, and proves the corrected single-shear upper bound $m\log(1 + \frac{4 c}{m}) + 4 c\log(1 + \frac{m}{4 c})$ (matching the lower bound up to constants when $c \ll m$). *(Wording refined 2026-11-26 18:16 EST per `referee.md` Entry 3, item 17.)*
3. **Proposition 5.3 (Sharpness of the signed $D\rho$ puncture loss in Cooperman's functional):** Proves via an explicit area-preserving slit involution $X$ that pushing a tiny turn $\Omega$ of diameter $D \ll \rho$ through Cooperman's moving-disk energy incurs $\ge \frac{1}{250} D\rho \gg D^2$ even for the **signed** averaged increment $\frac{1}{\pi\rho^2}\int_{\mathbb T^2}(E(f(X(B_\rho(c)))) - E(X(B_\rho(c))))\,dc$, showing that the $O(D\rho)$ per-turn estimate of `refs/neon-notes.md` Theorem 3.5 Case B and Theorem 5.8 is sharp even for signed averaged increments. *(Wording refined 2026-11-26 18:16 EST per `referee.md` Entry 3, item 18.)*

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
   *so the ratio of the left-hand side to $m\log(1 + c/m) + c\sqrt{m}$ exceeds $\frac{1}{24}\log\frac{m}{2 c} \to +\infty$ as $c/m\to 0$. (Constant corrected from $\frac{1}{20}$ to $\frac{1}{24}$ on 2026-11-26 18:16 EST per `referee.md` Entry 3, item 17.)*
2. *(Sharp corrected single-shear localized bound)* *Let $F(z) = z + e\,g(k\cdot z)\bmod\mathbb Z^2$ be any rational BV shear ($k\in\mathbb Z^2\setminus\{0\}$ primitive, $e := k^\perp/|k|$, cost $c := |k|\operatorname{TV}(g) > 0$). For every $\varepsilon \ge 0$ ($d_0 := d$) and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ of total mass $m := \pi(\mathbb T^2\times\mathbb T^2) \in (0, 1]$ with $\pi_1, \pi_2 \le \mathrm{Leb}$, supported off the measure-zero union of discontinuity lines of $F$,*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(Fu, Fv)}{d_\varepsilon(u, v)}\,d\pi(u, v)
   \ \le\ m\log\!\left(1 + \frac{4 c}{m}\right) + 4 c\log\!\left(1 + \frac{m}{4 c}\right).
   \tag{5.3}
   $$

*Proof.*
**Part 1.** Define $\pi$ as the pushforward of Lebesgue measure on $(-m/2, -c)\times\mathbb T$ under $(x, y)\mapsto \big((x, y),\, (-x,\, y - 2 x)\big)\in\mathbb T^2\times\mathbb T^2$ (identifying $\mathbb T$ with $[-1/2, 1/2)$). Clearly $\pi(\mathbb T^2\times\mathbb T^2) = \frac{m}{2} - c < m$, $\pi_1 = \mathbf 1_{(-m/2, -c)\times\mathbb T}\mathrm{Leb}\le\mathrm{Leb}$, and $(x, y)\mapsto(-x, y - 2 x)$ is a bijection $(-m/2, -c)\times\mathbb T \to (c, m/2)\times\mathbb T$ of Jacobian determinant $-1$, so $\pi_2 = \mathbf 1_{(c, m/2)\times\mathbb T}\mathrm{Leb}\le\mathrm{Leb}$. For $s := -x \in (c, m/2)$, $u = (-s, y)\in(-1/2, 0)\times\mathbb T$ is fixed by $F$ while $v = (s, y + 2 s)\in(0, 1/2)\times\mathbb T$ shifts vertically by $+c/2$. Since $2 s < m \le 1/4$ and $2 s + c/2 < 5 m/4 \le 5/16 < 1/2$, we have $d(u, v)^2 = 8 s^2 > 8\varepsilon^2$ and $d(Fu, Fv)^2 = (2 s)^2 + (2 s + c/2)^2 = 8 s^2 + 2 c s + c^2/4 > 8 s^2(1 + \frac{c}{4 s})$. Because $\frac{c}{4 s} \in (0, 1/4)$ and $\log(1 + t) > t/2$ on $(0, 1)$, we obtain $\log\frac{d_\varepsilon(Fu, Fv)}{d_\varepsilon(u, v)} = \frac{1}{2}\log\frac{d(Fu, Fv)^2}{d(u, v)^2} > \frac{c}{16 s}$. Integrating over $s\in(c, m/2)$ yields (5.2). Meanwhile, since $m \le 1/4$ (hence $\sqrt{m} \le 1/2$), $m\log(1 + c/m) + c\sqrt{m} \le c(1 + \sqrt{m}) \le \frac{3}{2} c$, so the ratio exceeds $\frac{1}{24}\log\frac{m}{2 c}$. *(Corrected 2026-11-26 18:16 EST per `referee.md` Entry 3, item 17.)*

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

**Region A ($|c_2| \le 1/4$).** Here $B_\rho(c)\cap\overline{S_{\mathrm{out}}} = \emptyset$, so $D(c) = (B_\rho(c)\setminus\overline{S_{\mathrm{in}}}) \cup Q(c)$ where $Q(c) := X(B_\rho(c)\cap S_{\mathrm{in}})\subset S_{\mathrm{out}}$ *(omitted piece $Q(c)$ added 2026-11-26 18:16 EST per `referee.md` Entry 3, item 18)*. Because every point of $Q(c)\subset S_{\mathrm{out}}$ lies at distance $> 1/8 = 2\rho$ from $\overline{\Omega}$ while $r(z) \le \rho$, $f$ fixes $Q(c)$ and leaves $r(z)$ unchanged on $Q(c)$ (so $Q(c)$ contributes $0$ to $E(D'(c)) - E(D(c))$, and $D(c)\cap B_{2\rho}(0) = B_\rho(c)\setminus\overline{S_{\mathrm{in}}}$).
1. *If $|c| \ge \rho + a$:* Then $B_\rho(c)\cap\Omega = \emptyset$, so $D'(c) = D(c)$ and $E(D'(c)) - E(D(c)) = 0$.
2. *If $|c| < \rho - a$:* Then $\overline{\Omega}\subset B_\rho(c)$, so $D'(c) = (B_\rho(c)\setminus S') \cup Q(c)$ where $S' := ([-a/2, 0]\cup[a/2, 2\rho])\times[-\delta/2, \delta/2]$.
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


---

## 6. Anisotropic Moving-Disk Theory in $S_V + S_H + R$: Exact Characterization of Pure $S_V + S_H$, Breaking $\Omega(\sqrt{L})$ to $\Omega(L^{2/3})$ for Unbalanced $S_V + S_H + R_{\mathrm{half}}$ with $m = \infty$ Switches, and Single-Scale Pure-$S_V + S_H$ Localization (2026-11-26 18:17 EST)

Staying strictly within the HSSS $S_V + S_H + R$ model, we introduce area-preserving anisotropic rescalings $T_\lambda(x, y) := (\lambda x, \lambda^{-1} y)$ to the flat rectangular torus $\mathbb T^2_\lambda := (\mathbb R/\lambda\mathbb Z)\times(\mathbb R/\lambda^{-1}\mathbb Z)$ ($u := \lambda^2 > 0$). Because vertical shears rescale by $u^{-1}$, horizontal shears rescale by $u$, and **axis-parallel rectangle half-turns remain exact $d_\lambda$-isometries** for every $u > 0$, this yields three new rigorous results with **arbitrary ($m = \infty$) direction switches**:
1. **Lemma 6.1 & Theorem 6.2 (Sharp anisotropic characterization of pure $S_V + S_H$):** Refines Cooperman [2023] to the exact two-sided tradeoff $\log(1/\varepsilon) \asymp \sqrt{c_V c_H} + \log(1 + \max(c_V, c_H))$ across the entire $(c_V, c_H)$ quadrant (simultaneously recovering Cooperman's $\Omega(L)$ for $c_V\sim c_H$ and the exact $\Omega(1/\varepsilon)$ for $c_H = 0$), matched to the exact functional form by the explicit unbalanced cat-map family $T_k^r := (H_{1/k}\circ V_k)^r$ ($c_V = 2kr$, $c_H = 2r/k$).
2. **Theorem 6.3 (Breaking $\Omega(\sqrt{L})$ to $\Omega(L^{2/3})$ in unbalanced $S_V + S_H + R$ with $m = \infty$ switches):** Proves a closed-form anisotropic bilinear bound in the full $S_V + S_H + R$ model. In particular, for arbitrary interleavings of vertical shears, horizontal shears, and rectangle half-turns ($A_{\mathrm{qtr}} = 0$, arbitrary $m = \infty$ switches!), total cost $M$ satisfies $M > \frac{\kappa^{4/3}}{876}\,L_0^{2/3}/(1 + c_H)^{1/3}$, strictly beating $\Omega(\sqrt{L})$ whenever $c_H = o(\sqrt{L})$ (and reaching $\Omega(L^{2/3})$ for bounded $c_H = O(1)$). (For $c_H = 0$, `refs/turns-and-shears.tex` Theorem 1 already gives $\Omega(L/\log L)$, and for $m \le L^K$ switches, Theorem 4.1 / `refs/neon-notes.md` Theorem 5.11 already give $\Omega(L/(K\log L))$; the new range is $0 < \min(c_V, c_H) = o(\sqrt{L})$ with arbitrarily many switches and no quarter-turns, where previously only $\Omega(\sqrt{L})$ was known.) In full $S_V + S_H + R$, any composition of cost $M$ must satisfy either $1 + \min(c_V, c_H) = \Omega_\kappa(L_0^2 / M^3)$ or $A_{\mathrm{qtr}} = \Omega_\kappa(L_0/(M\log(1 + M)))$ (narrowing the open $O(\sqrt{L})$ window to require $\min(c_V, c_H) = \Omega(\sqrt{L})$ or $A_{\mathrm{qtr}} = \Omega(\sqrt{L}/\log L)$). *(Refined 2026-11-26 18:23 EST per `referee.md` Entry 5, item 24.)*
3. **Theorem 6.4 (Single-scale localized pair-stretching bound for arbitrary pure $S_V + S_H$ with $m = \infty$ switches):** Using weighted-marginal moving disks on $\mathbb T^2_\lambda$, advances Conjecture M' to arbitrary pure $S_V + S_H$ compositions ($m = \infty$ switches) on any fixed initial/final dyadic scale shell, obtaining $m(50 + \log(1 + \max(c_V, c_H)/m)) + 44\sqrt{c_V c_H}$.

---

### 6.1 Anisotropic Moving-Disk Estimates on $\mathbb T^2_\lambda$ and Sharp Characterization of Pure $S_V + S_H$ [PROVED]

**Lemma 6.1 (Anisotropic moving-disk estimates on $\mathbb T^2_\lambda$).** *Fix $u > 0$, put $\lambda := \sqrt{u} > 0$ and $M_\lambda := \max(\lambda, \lambda^{-1}) = e^{\frac{1}{2}|\log u|} \ge 1$, and let $\mathbb T^2_\lambda := (\mathbb R/\lambda\mathbb Z)\times(\mathbb R/\lambda^{-1}\mathbb Z)$ carry the flat Euclidean quotient metric $d_\lambda$ and unit area Lebesgue measure. Let $T_\lambda : \mathbb T^2 \to \mathbb T^2_\lambda$, $T_\lambda(x, y) := (\lambda x \bmod \lambda,\, \lambda^{-1} y \bmod \lambda^{-1})$, be the area-preserving rescaling. Let $F = f_N\circ\cdots\circ f_1$ be a finite composition of:*
- *smooth vertical shear flows ($k\in\mathcal S_V$, $b_k(t, x, y) = (0, g_k(t, x))$, total cost $c_V := \sum_{k\in\mathcal S_V}\operatorname{cost}(b_k)$);*
- *smooth horizontal shear flows ($k\in\mathcal S_H$, $b_k(t, x, y) = (h_k(t, y), 0)$, total cost $c_H := \sum_{k\in\mathcal S_H}\operatorname{cost}(b_k)$);*
- *axis-parallel rectangle half-turns ($k\in\mathcal R_{\mathrm{half}}$, open rectangle $Z_k$ of width $w_k$ and height $h_k$);*
- *axis-parallel square quarter-turns ($k\in\mathcal R_{\mathrm{qtr}}$, open square $Z_k$ of side $s_k\in(0, 1]$).*

*Write $\widetilde F := T_\lambda F T_\lambda^{-1}$ on $\mathbb T^2_\lambda$, $\Omega_{k,\lambda} := T_\lambda(Z_k)$ ($|\Omega_{k,\lambda}| = |Z_k|$), $D_{k,\lambda} := \sqrt{u w_k^2 + u^{-1} h_k^2}$ for $k\in\mathcal R_{\mathrm{half}}$, $D_{k,\lambda} := \sqrt{u + u^{-1}}\,s_k$ for $k\in\mathcal R_{\mathrm{qtr}}$, and $A_{\mathrm{qtr}} := \sum_{k\in\mathcal R_{\mathrm{qtr}}} s_k^2$. Then for every $0 < \delta \le \rho \le \frac{1}{4 M_\lambda}$ and every positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ of total mass $m := \pi(\mathbb T^2\times\mathbb T^2)\in(0, 1]$ with $\pi_1, \pi_2 \le \mathrm{Leb}$ (supported off the measure-zero union of preimages of $\partial Z_k$):*
1. *(General $S_V + S_H + R$ on $\mathbb T^2_\lambda$)*
   $$
   \iint_{\{d_\lambda(T_\lambda z, T_\lambda w)\ge 4\rho\}} \log^+\frac{\rho}{\max(d_\lambda(T_\lambda Fz, T_\lambda Fw),\, \delta)}\,d\pi(z, w)
   $$
   $$
   \le\ 3 + 22\left(\frac{c_V}{u} + c_H u\right) + 2 A_{\mathrm{qtr}}|\log u|
   + 24\sum_{\substack{k\in\mathcal R \\ D_{k,\lambda}\ge\rho}} D_{k,\lambda}\rho\left(1 + \log\frac{D_{k,\lambda}}{\rho}\right)
   + 2\sum_{\substack{k\in\mathcal R \\ D_{k,\lambda}<\rho}} |Z_k|\log\!\left(1 + \frac{D_{k,\lambda}}{\delta}\right),
   \tag{6.1}
   $$
   *where $\mathcal R := \mathcal R_{\mathrm{half}}\cup\mathcal R_{\mathrm{qtr}}$.*
2. *(Weighted-marginal pure $S_V + S_H$ on $\mathbb T^2_\lambda$)* *If $\mathcal R = \emptyset$, then the additive constant $3$ in (6.1) sharpens to $3 m$:*
   $$
   \iint_{\{d_\lambda(T_\lambda z, T_\lambda w)\ge 4\rho\}} \log^+\frac{\rho}{\max(d_\lambda(T_\lambda Fz, T_\lambda Fw),\, \delta)}\,d\pi(z, w)
   \ \le\ 3 m + 22\left(\frac{c_V}{u} + c_H u\right).
   \tag{6.2}
   $$

*Proof.* The injectivity radius of $\mathbb T^2_\lambda$ is $\operatorname{inj}(\mathbb T^2_\lambda) = \frac{1}{2}\min(\lambda, \lambda^{-1}) = \frac{1}{2 M_\lambda}$. Since $\rho \le \frac{1}{4 M_\lambda} = \frac{1}{2}\operatorname{inj}(\mathbb T^2_\lambda)$, every open $d_\lambda$-ball $B_\rho^\lambda(c)\subset\mathbb T^2_\lambda$ embeds isometrically in $\mathbb T^2_\lambda$ with area $\pi\rho^2$. Moreover, any open set $D\subset\mathbb T^2_\lambda$ of area $\pi\rho^2$ satisfies $\sup_{z\in D}\operatorname{dist}_\lambda(z, D^c) \le \rho$: if $B_r^\lambda(z)\subset D$ with $r > \rho$, then $r' := \min(r, \frac{1}{2 M_\lambda}) > \rho$ gives an isometrically embedded ball $B_{r'}^\lambda(z)\subset D$ of area $\pi(r')^2 > \pi\rho^2$, a contradiction.

For each $c\in\mathbb T^2_\lambda$, construct the moving open reference sets $D_0(c) := B_\rho^\lambda(c)$, $D_1(c), \dots, D_N(c)\subset\mathbb T^2_\lambda$ inductively as in `refs/neon-notes.md` Theorem 5.1/5.8 (pushing $D_k(c) = \tilde f_k(D_{k-1}(c))$ on shears, $D_k(c) = \operatorname{int}(\tilde f_k(D_{k-1}(c)))$ on coarse turns $D_{k,\lambda}\ge\rho$, and freezing $D_k(c) = D_{k-1}(c)$ on tiny turns $D_{k,\lambda} < \rho$), maintaining $|D_k(c)| = \pi\rho^2$, $\operatorname{dist}_\lambda(z, D_k(c)^c)\le\rho$, $|\{c : w\in D_k(c)\}| = \pi\rho^2$, and $D_k(c_1)\cap D_k(c_2) = \emptyset$ whenever $d_\lambda(c_1, c_2) > 2\rho$. Put $\Phi_k(c) := \int_{B_\rho^\lambda(c)}\log\frac{\rho}{\max(\operatorname{dist}_\lambda(\widetilde F_k(w), D_k(c)^c), \delta)}\,dw$ (so $\frac{1}{\pi\rho^2}\int_{\mathbb T^2_\lambda}\Phi_0(c)\,dc \le \frac{3}{2}$). We check each step type on $\mathbb T^2_\lambda$:
- *$k\in\mathcal S_V$:* The pushed-forward velocity $\tilde b_k(t, X, Y) = (0,\, \lambda^{-1} g_k(t, \lambda^{-1} X))$ satisfies $|D_{(X,Y)}\tilde b_k|_F = \lambda^{-2}|g'_k(t, \lambda^{-1} X)|$, so $\int_0^1\int_{\mathbb T^2_\lambda}|D_{(X,Y)}\tilde b_k|_F\,dX\,dY\,dt = u^{-1}\operatorname{cost}(b_k)$. At every $w\in D_t(c)$ with $r = \operatorname{dist}_\lambda(w, D_t(c)^c)\le\rho \le \frac{1}{4 M_\lambda} < \frac{\lambda}{2}$, $B_r^\lambda(w)$ embeds isometrically in $\mathbb T^2_\lambda$ and $s\mapsto w - s e_1$ is injective on $(-r, r)$, so Cooperman's slice calculation (`refs/neon-notes.md` lines 679–696) applies verbatim on $\mathbb T^2_\lambda$ and gives $\Delta_k \le \frac{11}{u}\operatorname{cost}(b_k)$.
- *$k\in\mathcal S_H$:* Symmetrically, $\tilde b_k(t, X, Y) = (\lambda h_k(t, \lambda Y),\, 0)$ has $\mathbb T^2_\lambda$-cost $u\operatorname{cost}(b_k)$, and $r \le \rho \le \frac{1}{4 M_\lambda} < \frac{1}{2\lambda} = \frac{1}{2}\operatorname{period}_Y(\mathbb T^2_\lambda)$ ensures $s\mapsto w - s e_2$ is injective on $(-r, r)$, giving $\Delta_k \le 11 u\operatorname{cost}(b_k)$.
- *$k\in\mathcal R_{\mathrm{half}}$:* $\Omega_{k,\lambda} = T_\lambda(Z_k)$ is the injective projection of an open axis-parallel rectangle $\widehat\Omega_{k,\lambda}\subset\mathbb R^2$ of sides $\lambda w_k\times\lambda^{-1} h_k$, Euclidean diameter $D_{k,\lambda} = \sqrt{u w_k^2 + u^{-1} h_k^2}$, and perimeter $2(\lambda w_k + \lambda^{-1} h_k)\le 2\sqrt{2}\,D_{k,\lambda} < \pi D_{k,\lambda}$. Because $w\mapsto 2 p_\lambda - w$ preserves $\lambda\mathbb Z\times\lambda^{-1}\mathbb Z$, $\tilde f_k|_{\Omega_{k,\lambda}}$ is an exact $d_\lambda$-isometry ($\operatorname{Lip}_{d_\lambda}(\tilde f_k^{-1}|_{\Omega_{k,\lambda}}) = 1$).
- *$k\in\mathcal R_{\mathrm{qtr}}$:* $\Omega_{k,\lambda}$ has sides $\lambda s_k\times\lambda^{-1} s_k$, Euclidean diameter $D_{k,\lambda} = \sqrt{u + u^{-1}}\,s_k$, and perimeter $< \pi D_{k,\lambda}$. Since $f_k^{-1}|_{Z_k}$ agrees with a global $\pm 90^\circ$ rotation of $\mathbb T^2$ about the center of $Z_k$, every $z, w\in Z_k$ satisfies
  $$
  d_\lambda(T_\lambda f_k^{-1} z,\, T_\lambda f_k^{-1} w)^2
  = u\,d_{\mathbb T}(z_2, w_2)^2 + u^{-1} d_{\mathbb T}(z_1, w_1)^2
  \le M_\lambda^4\big(u\,d_{\mathbb T}(z_1, w_1)^2 + u^{-1} d_{\mathbb T}(z_2, w_2)^2\big)
  = M_\lambda^4\,d_\lambda(T_\lambda z, T_\lambda w)^2,
  $$
  so $\operatorname{Lip}_{d_\lambda}(\tilde f_k^{-1}|_{\Omega_{k,\lambda}}) \le M_\lambda^2 = e^{|\log u|}$ and $|\Omega_{k,\lambda}|\log^+\operatorname{Lip}_{d_\lambda}(\tilde f_k^{-1}|_{\Omega_{k,\lambda}}) \le s_k^2|\log u|$.
- *Coarse and tiny turn bounds on $\mathbb T^2_\lambda$:* For $D_{k,\lambda}\ge\rho$, the Region 1 + Region 2 bounds of `refs/neon-notes.md` Theorem 3.5 Case B and Theorem 5.8 (lines 706–728, 1196–1200) hold verbatim on $\mathbb T^2_\lambda$: in Region 1, any shortest geodesic from $z\in\Omega_{k,\lambda}$ to $p\notin\Omega_{k,\lambda}$ exits $\widehat\Omega_{k,\lambda}$ and has length $\ge\operatorname{dist}_{\mathbb R^2}(\hat z, \partial\widehat\Omega_{k,\lambda})$; in Region 2, $\operatorname{diam}_{d_\lambda}(\overline{\Omega_{k,\lambda}})\le D_{k,\lambda}$ and the projection $\mathbb R^2\to\mathbb T^2_\lambda$ is measure-nonincreasing, so $|\{w\in\mathbb T^2_\lambda\setminus\overline{\Omega_{k,\lambda}} : \operatorname{dist}_\lambda(w, \Omega_{k,\lambda}) < t\}| \le \pi D_{k,\lambda} t + \pi t^2$. This gives $\Delta_k \le |\Omega_{k,\lambda}|\log^+\operatorname{Lip}_{d_\lambda}(\tilde f_k^{-1}|_{\Omega_{k,\lambda}}) + 12 D_{k,\lambda}\rho(1 + \log(D_{k,\lambda}/\rho))$. For $D_{k,\lambda} < \rho$, freezing gives $\Delta_k \le |Z_k|\log(1 + D_{k,\lambda}/\delta)$ since $d_\lambda(\tilde f_k(w), w)\le D_{k,\lambda}$ on $\Omega_{k,\lambda}$.

Applying two-disk disjointness on $\mathbb T^2_\lambda$ (multiplying by $2$) yields (6.1).

For Part 2 ($\mathcal R = \emptyset$), let $\tilde\pi := (T_\lambda\times T_\lambda)_\#\pi$ with marginal densities $f_1, f_2\in L^\infty(\mathbb T^2_\lambda)$ satisfying $0\le f_i\le 1$ and $\int_{\mathbb T^2_\lambda} f_i = m$. Define the weighted moving-disk energies
$$
\mathcal E_{f_i}(k) \ :=\ \frac{1}{\pi\rho^2}\int_{\mathbb T^2_\lambda}\int_{B_\rho^\lambda(c)} f_i(w)\,\log\frac{\rho}{\max(\operatorname{dist}_\lambda(\widetilde F_k(w), D_k(c)^c),\, \delta)}\,dw\,dc \qquad (i = 1, 2).
$$
At $k = 0$, Tonelli's theorem gives $\mathcal E_{f_i}(0) \le (\int_{\mathbb T^2_\lambda} f_i)\cdot\frac{1}{\pi\rho^2}\int_{B_\rho^\lambda(0)}\log\frac{\rho}{\rho - |y|}\,dy = \frac{3}{2} m$. At each shear step $k$, bounding $f_i(w)\le 1$ inside the nonnegative derivative integrand $\mathbf 1_{\{r > \delta\}}|(b(p) - b(z))\cdot(p - z)|/r^2$ gives $\mathcal E_{f_i}(k) - \mathcal E_{f_i}(k - 1) \le 11 c_{V, k}/u$ (for $k\in\mathcal S_V$) or $11 u c_{H, k}$ (for $k\in\mathcal S_H$). Finally, for $\tilde\pi$-a.e. $(w_1, w_2)$ with $d_\lambda(w_1, w_2) \ge 4\rho$ and all $(c_1, c_2)\in B_\rho^\lambda(w_1)\times B_\rho^\lambda(w_2)$, disjointness of $D_N(c_1)$ and $D_N(c_2)$ gives
$$
\log^+\frac{\rho}{\max(d_\lambda(\widetilde F w_1, \widetilde F w_2), \delta)}
\ \le\ \log\frac{\rho}{\max(\operatorname{dist}_\lambda(\widetilde F w_1, D_N(c_1)^c), \delta)}
+ \log\frac{\rho}{\max(\operatorname{dist}_\lambda(\widetilde F w_2, D_N(c_2)^c), \delta)}.
$$
Averaging over $(c_1, c_2)\in B_\rho^\lambda(w_1)\times B_\rho^\lambda(w_2)$ and integrating against $d\tilde\pi(w_1, w_2)$ yields $\mathcal E_{f_1}(N) + \mathcal E_{f_2}(N) \le 3 m + 22(c_V/u + c_H u)$, proving (6.2). $\square$

---

**Theorem 6.2 (Sharp anisotropic characterization of pure $S_V + S_H$ mixing).**
1. *(Lower bound across the full $(c_V, c_H)$ quadrant)* *Let $\kappa\in(0, 1/2)$, $\varepsilon\in(0, \kappa/64)$, and $L_0 := \log\frac{\kappa}{64\varepsilon} > 0$. Let $F = f_N\circ\cdots\circ f_1$ be a finite composition of smooth vertical shear flows (total cost $c_V$) and smooth horizontal shear flows (total cost $c_H$) with $|F(A_1)\triangle E| \le \eta \le \kappa/8$ — or of discrete vertical BV shears (total cost $c_V$) and discrete horizontal BV shears (total cost $c_H$) with $|F(A_1)\triangle E| \le \eta < \kappa/8$ — where $E\subset\mathbb T^2$ is $\kappa$-mixed at scale $\varepsilon$. Then for every $u > 0$,*
   $$
   \frac{\kappa}{8}\big(L_0 - |\log u|\big) \ \le\ 3 + 22\left(\frac{c_V}{u} + c_H u\right),
   \tag{6.3}
   $$
   *and optimizing over $u > 0$ gives*
   $$
   \frac{\kappa}{8}\log\frac{\kappa}{64\varepsilon}
   \ \le\ 47 + 44\sqrt{c_V\,c_H} + \frac{\kappa}{8}\log\!\big(1 + \max(c_V, c_H)\big).
   \tag{6.4}
   $$
   *In particular, $c_V \ge \frac{\kappa}{64\varepsilon} e^{-376/\kappa} - 1 = \Omega_\kappa(1/\varepsilon)$ when $c_H = 0$, $c_V + c_H = \Omega_\kappa(L_0)$ when $c_V \sim c_H$ (recovering Cooperman [2023]), and $\max(c_V, c_H) = \Omega_\kappa(L_0^2 / \min(c_V, c_H))$ whenever $1 \le \min(c_V, c_H) \ll L_0$.*
2. *(Exact matching construction across the entire $(c_V, c_H)$ quadrant)* *Let $F_0 = 0, F_1 = 1, F_{n+1} = F_n + F_{n-1}$ be the Fibonacci sequence and $\phi := (1 + \sqrt{5})/2$. For any integer $k \ge 1$, define the exact discrete BV shears $V_k(x, y) := (x,\, (y + k x)\bmod 1)$ (vertical cost $2k$) and $H_{1/k}(x, y) := ((x + \frac{1}{k} y)\bmod 1,\, y)$ (horizontal cost $2/k$) on $[0, 1)^2\cong\mathbb T^2$, and set $T_k := H_{1/k}\circ V_k$.*
   - *For $k \ge 4$, $V_k(A_1) = \{(x, y) : 0 \le (y - k x)\bmod 1 < 1/2\}$ (costs $c_V = 2k$, $c_H = 0$) is $\frac{1}{4}$-mixed at scale $\varepsilon = (k^2 + 1)^{-1/2} < 1/4$ (matching $\log(1 + c_V)$).*
   - *For every $k \ge 1$ and $r \ge 1$ with $k^2 F_{2r}^2 + F_{2r+1}^2 > 16$ (in particular all $r \ge 2, k \ge 1$ and all $r \ge 1, k \ge 4$), the pure $S_V + S_H$ composition $T_k^r$ has exact shear costs $c_V = 2 k r$ and $c_H = 2 r / k$ (so $\sqrt{c_V c_H} = 2 r$), satisfies the exact set identity*
     $$
     T_k^r(A_1) \ =\ \Big\{(x, y)\in\mathbb T^2 : 0 \le \big(-k F_{2r} x + F_{2r+1} y\big)\bmod 1 < \frac{1}{2}\Big\},
     \tag{6.5}
     $$
     *and is $\frac{1}{4}$-mixed at scale $\varepsilon_{k, r} := (k^2 F_{2r}^2 + F_{2r+1}^2)^{-1/2} < 1/4$, with*
     $$
     \log\frac{1}{\varepsilon_{k, r}} \ >\ \log k + (\log\phi)\sqrt{c_V\,c_H} - \log 3,
     \tag{6.6}
     $$
     *matching both terms of (6.4) simultaneously. Moreover, periodic mollification of $V_k$ and $H_{1/k}$ realizes smooth divergence-free shear flows with costs $\le 2 k r$ and $\le 2 r / k$ that $\frac{1}{4}$-mix $A_1$ at the same scale $\varepsilon_{k, r}$.*

*Proof.*
**Part 1.** For discrete BV shears with $\eta < \kappa/8$, mollify each vertical shear profile $g_j$ and horizontal shear profile $h_j$ by a smooth 1D periodic kernel $\rho_\mu$ (preserving vertical/horizontal directions and not increasing $\operatorname{TV}$); since $F_\mu\to F$ in measure on $\mathbb T^2$, $|F_\mu(A_1)\triangle E| \le \eta + |F_\mu(A_1)\triangle F(A_1)| \le \kappa/8$ for sufficiently small $\mu > 0$. Thus it suffices to prove (6.3) for smooth shear flows with $\eta \le \kappa/8$.

Let $\pi$ be the scale-$\varepsilon$ matching of `refs/neon-notes.md` Corollary 5.2 (mass $> \kappa/8$, $\pi_1, \pi_2 \le \mathrm{Leb}$, $d(z, w) \ge \kappa/16$ and $d(Fz, Fw) < \varepsilon$ for $\pi$-a.e. $(z, w)$). Fix $u > 0$, put $\lambda := \sqrt{u}$, $M_\lambda := \max(\lambda, \lambda^{-1}) = e^{\frac{1}{2}|\log u|}$, $\rho := \frac{\kappa}{64 M_\lambda} < \frac{1}{4 M_\lambda}$, and $\delta := M_\lambda\varepsilon$. If $\delta \ge \rho$, then $M_\lambda^2 = e^{|\log u|} \ge \frac{\kappa}{64\varepsilon}$, so $L_0 \le |\log u|$ and (6.3) holds trivially. If $\delta < \rho$, then $\pi$-a.e. $(z, w)$ satisfies $d_\lambda(T_\lambda z, T_\lambda w) \ge \frac{\kappa}{16 M_\lambda} = 4\rho$ and $d_\lambda(T_\lambda Fz, T_\lambda Fw) < M_\lambda\varepsilon = \delta$, so Lemma 6.1 (6.1) (with $\mathcal R = \emptyset$) gives $\frac{\kappa}{8}\log\frac{\rho}{\delta} \le 3 + 22(c_V/u + c_H u)$. Since $\log\frac{\rho}{\delta} = \log\frac{\kappa}{64 M_\lambda^2\varepsilon} = L_0 - |\log u|$, this is (6.3).

For (6.4), assume without loss of generality $c_V \ge c_H \ge 0$ (otherwise swap $c_V, c_H$ and replace $u$ by $u^{-1}$), and choose $u := \frac{c_V + 1}{\sqrt{c_V c_H + 1}} \ge 1$ (indeed $(c_V + 1)^2 - (c_V c_H + 1) = c_V^2 + 2 c_V - c_V c_H \ge c_V^2 + c_V \ge 0$). Then:
- $\frac{c_V}{u} = \frac{c_V\sqrt{c_V c_H + 1}}{c_V + 1} \le \frac{c_V(\sqrt{c_V c_H} + 1)}{c_V + 1} < \sqrt{c_V c_H} + 1$;
- $c_H u = \frac{c_V c_H + c_H}{\sqrt{c_V c_H + 1}} \le \sqrt{c_V c_H} + \frac{c_H}{\sqrt{c_V c_H + 1}} \le \sqrt{c_V c_H} + 1$ (since $c_H^2 \le c_V c_H < c_V c_H + 1$);
- $0 \le \log u = \log\frac{c_V + 1}{\sqrt{c_V c_H + 1}} \le \log(1 + c_V)$.

Substituting into (6.3) yields $3 + 22(2\sqrt{c_V c_H} + 2) = 47 + 44\sqrt{c_V c_H}$ and proves (6.4).

**Part 2.** On $\mathbb T = \mathbb R/\mathbb Z$, $g_k(x) := k x$ ($x\in[0, 1)$) rises linearly from $0$ to $k$ and jumps by $-k$ at $0$, so $\operatorname{TV}(g_k) = 2 k$; likewise $h_{1/k}(y) := \frac{1}{k} y$ ($y\in[0, 1)$) has $\operatorname{TV}(h_{1/k}) = \frac{2}{k}$. Thus $T_k^r$ has exact costs $c_V = 2 k r$ and $c_H = 2 r / k$.

Define the $k$-fold covering map $\Pi_k : \mathbb T^2 \to \mathbb T^2$, $\Pi_k(x, y) := (k x\bmod 1,\, y)$, and Arnold's cat map $C(X, Y) := ((2 X + Y)\bmod 1,\, (X + Y)\bmod 1)$. For every $(x, y)\in[0, 1)^2$, writing $\{t\} := t - \lfloor t\rfloor \in [0, 1)$, we have $V_k(x, y) = (x, \{y + k x\})$ and $T_k(x, y) = (\{x + \frac{1}{k}\{y + k x\}\},\, \{y + k x\})$. Since $k\in\mathbb Z$ implies $k\{t\} \equiv k t \pmod 1$,
$$
\Pi_k\big(T_k(x, y)\big)
\ =\ \Big(\big(k x + \{y + k x\}\big)\bmod 1,\ (k x + y)\bmod 1\Big)
\ =\ \Big((2 k x + y)\bmod 1,\ (k x + y)\bmod 1\Big)
\ =\ C\big(\Pi_k(x, y)\big)
$$
identically everywhere on $\mathbb T^2$. By induction, $\Pi_k \circ T_k^r = C^r \circ \Pi_k$. Since $A_1 = \Pi_k^{-1}(A_1)$ and both $T_k^r$ and $C^r$ are bijections of $\mathbb T^2$, we have $T_k^r(A_1) = \Pi_k^{-1}(C^r(A_1))$. Direct induction on $C^{-1} = \begin{pmatrix} 1 & -1 \\ -1 & 2 \end{pmatrix}$ gives $C^{-r} = \begin{pmatrix} F_{2r-1} & -F_{2r} \\ -F_{2r} & F_{2r+1} \end{pmatrix}$ for all $r\ge 1$, so $C^r(A_1) = \{(X, Y) : 0 \le (-F_{2r} X + F_{2r+1} Y)\bmod 1 < 1/2\}$, and pulling back by $\Pi_k$ gives (6.5) identically.

For any parallel-stripe set $E_v := \{z\in\mathbb T^2 : 0 \le (v\cdot z)\bmod 1 < 1/2\}$ ($v\in\mathbb Z^2\setminus\{0\}$, period $p := |v|^{-1} < 1/4$), rotating into the orthonormal frame $\{v/|v|, v^\perp/|v|\}$, the 1D periodic function $\psi(s) := \mathbf 1_{[0, p/2)}(s\bmod p) - \frac{1}{2}$ has a $p$-periodic primitive taking values in $[0, p/4]$, so its integral over any segment has magnitude $\le p/4$. Integrating along chords parallel to $v$ over any disk $K$ of radius $\varepsilon \in [p, 1/4)$ gives $||K\cap E_v| - |K|/2| \le 2\varepsilon\cdot(p/4) = \varepsilon p / 2$, hence $\left|\frac{|K\cap E_v|}{|K|} - \frac{1}{2}\right| \le \frac{p}{2\pi\varepsilon} \le \frac{1}{2\pi} < 0.16 < \frac{1}{4}$. Thus $E_v$ is $\frac{1}{4}$-mixed at scale $\varepsilon = p$. For $v = (-k, 1)$ ($V_k(A_1)$, $k\ge 4$), $p = (k^2 + 1)^{-1/2} < 1/4$. For $v = (-k F_{2r}, F_{2r+1})$, $p = \varepsilon_{k, r} < 1/4$ whenever $k^2 F_{2r}^2 + F_{2r+1}^2 > 16$, and using $F_{2r} = \frac{\phi^{2r} - \phi^{-2r}}{\sqrt{5}} \ge \frac{1 - \phi^{-4}}{\sqrt{5}}\phi^{2r} > \frac{1}{3}\phi^{2r}$ ($r\ge 1$) yields $\varepsilon_{k, r}^{-1} > k F_{2r} > \frac{1}{3} k \phi^{2r}$, proving (6.6). Finally, mollifying $g_k$ and $h_{1/k}$ so the composed smooth flow $X_1$ satisfies $|X_1(A_1)\triangle T_k^r(A_1)| < (\frac{1}{4} - \frac{1}{2\pi})\pi\varepsilon_{k, r}^2$ preserves $\frac{1}{4}$-mixing at scale $\varepsilon_{k, r}$ at vertical cost $\le 2 k r$ and horizontal cost $\le 2 r / k$. $\square$

---

### 6.2 Breaking $\Omega(\sqrt{L})$ to $\Omega(L^{2/3})$ in Unbalanced $S_V + S_H + R$ with Arbitrary $m = \infty$ Switches [PROVED]

**Theorem 6.3 (Anisotropic lower bound in $S_V + S_H + R$ and $\Omega(L^{2/3})$ for unbalanced shears + half-turns).** *Let $\kappa\in(0, 1/2)$, $\varepsilon\in(0, \kappa/64)$, and $L_0 := \log\frac{\kappa}{64\varepsilon} > 0$. Let $F = f_N\circ\cdots\circ f_1$ be any finite composition of smooth vertical shear flows (total cost $c_V$), smooth horizontal shear flows (total cost $c_H$), axis-parallel rectangle half-turns ($k\in\mathcal R_{\mathrm{half}}$, sides $w_k\times h_k$), and axis-parallel square quarter-turns ($k\in\mathcal R_{\mathrm{qtr}}$, side $s_k$) — or discrete vertical/horizontal BV shears + turns with $\eta < \kappa/8$ — such that $|F(A_1)\triangle E| \le \eta \le \kappa/8$ for a set $E\subset\mathbb T^2$ that is $\kappa$-mixed at scale $\varepsilon$. Define*
$$
A_{H,\mathrm{half}} := \sum_{k\in\mathcal R_{\mathrm{half}}} w_k^2, \quad
A_{V,\mathrm{half}} := \sum_{k\in\mathcal R_{\mathrm{half}}} h_k^2, \quad
A_{\mathrm{qtr}} := \sum_{k\in\mathcal R_{\mathrm{qtr}}} s_k^2, \quad
A_{\mathrm{area}} := \sum_{k\in\mathcal R_{\mathrm{half}}} w_k h_k + A_{\mathrm{qtr}}, \quad
Q_* := 1 + \frac{32 A_{\mathrm{area}}}{\kappa}.
$$
*Then for every $u > 0$,*
$$
\frac{\kappa}{16}\big(L_0 - |\log u|\big)
\ \le\ Q_*\left(3 + 22\left(\frac{c_V}{u} + c_H u\right) + 2 A_{\mathrm{qtr}}|\log u|\right)
\ +\ 90\left(u A_{H,\mathrm{half}} + \frac{1}{u} A_{V,\mathrm{half}} + \left(u + \frac{1}{u}\right) A_{\mathrm{qtr}}\right).
\tag{6.7}
$$
*(Equivalently, $Q_*$ and $3$ may be replaced by $1 + 2 S_{\mathrm{eff}}(u)$ and $4$ as in Theorem 5.1.) Setting $P := 22 Q_* c_V + 90(A_{V,\mathrm{half}} + A_{\mathrm{qtr}})$ and $R := 22 Q_* c_H + 90(A_{H,\mathrm{half}} + A_{\mathrm{qtr}})$, optimizing over $u > 0$ yields*
$$
\frac{\kappa}{16} L_0
\ \le\ 3 Q_* + 2\sqrt{(P + 1)(R + 1)} + \left(\frac{\kappa}{32} + Q_* A_{\mathrm{qtr}}\right)\log\!\big(1 + \max(P, R)\big).
\tag{6.8}
$$
*In particular:*
1. *(Breaking $\Omega(\sqrt{L})$ to $\Omega(L^{2/3})$ for $S_V + S_H + R_{\mathrm{half}}$ with $m = \infty$ switches)* *Whenever $A_{\mathrm{qtr}} = 0$, putting $M := 1 + c_V + A_{V,\mathrm{half}} + A_{H,\mathrm{half}} + A_{\mathrm{area}}$,*
   $$
   M \ >\ \frac{\kappa^{4/3}}{876}\,\frac{L_0^{2/3}}{(1 + c_H)^{1/3}},
   \tag{6.9}
   $$
   *and symmetrically with $(c_V, c_H)$ swapped. Hence $M = \Omega_\kappa(L_0^{2/3})$ whenever $\min(c_V, c_H) = O(1)$, and $M \gg \sqrt{L_0}$ whenever $\min(c_V, c_H) = o(\sqrt{L_0})$, regardless of the number of direction switches $m$. (For $c_H = 0$, `refs/turns-and-shears.tex` Theorem 1 gives $\Omega(L/\log L)$, and for $m\le L^K$ switches, Theorem 4.1 / `refs/neon-notes.md` Theorem 5.11 give $\Omega(L/(K\log L))$; the new regime is $0 < \min(c_V, c_H) = o(\sqrt{L_0})$ with arbitrary $m = \infty$ switches and $A_{\mathrm{qtr}} = 0$.)*
2. *(Further narrowing of the open window in full $S_V + S_H + R$)* *For any composition in full $S_V + S_H + R$ of total cost $M_{\mathrm{tot}} := 1 + c_V + c_H + A_{V,\mathrm{half}} + A_{H,\mathrm{half}} + A_{\mathrm{qtr}}$, (6.8) forces either $1 + \min(c_V, c_H) = \Omega_\kappa(L_0^2 / M_{\mathrm{tot}}^3)$ or $A_{\mathrm{qtr}} = \Omega_\kappa\big(L_0 / (M_{\mathrm{tot}}\log(1 + M_{\mathrm{tot}}))\big)$. In particular, any $O(\sqrt{L})$ composition must satisfy either $\min(c_V, c_H) = \Omega(\sqrt{L})$ or $A_{\mathrm{qtr}} = \Omega(\sqrt{L}/\log L)$. (Fixed 2026-11-26 18:23 EST per `referee.md` Entry 5, item 24.)*

*Proof.* By the mollification step of Theorem 6.2 Part 1, assume all shears are smooth and $\eta \le \kappa/8$. Fix $u > 0$ ($\lambda := \sqrt{u}$, $M_\lambda := e^{\frac{1}{2}|\log u|}$), let $\pi$ be the scale-$\varepsilon$ matching of mass $> \kappa/8$, and set $L_\lambda := L_0 - |\log u|$. If $L_\lambda \le 0$, then (6.7) holds trivially since its left-hand side is $\le 0$. Assume $L_\lambda > 0$, so $\varepsilon_\lambda := M_\lambda\varepsilon < \frac{\kappa}{64 M_\lambda} =: \rho_{\max}$ and $\log\frac{\rho_{\max}}{\varepsilon_\lambda} = L_\lambda$.

Set $Q := \max(1, \lceil 32 A_{\mathrm{area}}/\kappa\rceil) \le Q_*$ and $R_{\mathrm{b}} := \exp(L_\lambda / Q) > 1$. If $R_{\mathrm{b}} < 2$, then $L_\lambda < Q\log 2 \le Q_*\log 2$, so $\frac{\kappa}{16} L_\lambda < \frac{\kappa\log 2}{16} Q_* < 3 Q_*$, giving (6.7) immediately. Assume now $R_{\mathrm{b}} \ge 2$, and set $\delta_q := \varepsilon_\lambda R_{\mathrm{b}}^{q-1}$, $\rho_q := \varepsilon_\lambda R_{\mathrm{b}}^q$ ($q = 1, \dots, Q$), noting $\rho_q \le \rho_{\max} < \frac{1}{4 M_\lambda}$. On each band $q$, $\pi$-a.e. $(z, w)$ satisfies $d_\lambda(T_\lambda z, T_\lambda w) \ge 4\rho_{\max} \ge 4\rho_q$ and $d_\lambda(T_\lambda Fz, T_\lambda Fw) < \varepsilon_\lambda \le \delta_q$, so Lemma 6.1 (6.1) applies at $(\rho_q, \delta_q)$ with LHS $\ge \frac{\kappa}{8}\log\frac{\rho_q}{\delta_q} = \frac{\kappa}{8}\frac{L_\lambda}{Q}$. Summing over $q = 1, \dots, Q$ verbatim as in `refs/neon-notes.md` Theorem 5.8 (lines 1210–1231) bounds:
- the coarse-turn sum ($\rho_q \le D_{k,\lambda}$) by $84 A_{C,\lambda}$, where $A_{C,\lambda} := \sum_{k\in\mathcal R} D_{k,\lambda}^2 = u A_{H,\mathrm{half}} + u^{-1} A_{V,\mathrm{half}} + (u + u^{-1}) A_{\mathrm{qtr}}$;
- the tiny-turn sum ($D_{k,\lambda} \le \delta_q$) by $4 A_{\mathrm{area}}$;
- the in-band sum ($\delta_q < D_{k,\lambda} < \rho_q$) by $2(\log 2) A_{\mathrm{area}} + \frac{2 A_{\mathrm{area}}}{Q} L_\lambda \le 2(\log 2) A_{\mathrm{area}} + \frac{\kappa}{16} L_\lambda$.

Since every rectangle satisfies $w_k h_k \le \frac{1}{2}(u w_k^2 + u^{-1} h_k^2) = \frac{1}{2} D_{k,\lambda}^2$ and every square satisfies $s_k^2 \le \frac{1}{2}(u + u^{-1}) s_k^2 = \frac{1}{2} D_{k,\lambda}^2$, we have $A_{\mathrm{area}} \le \frac{1}{2} A_{C,\lambda}$, whence $84 A_{C,\lambda} + (4 + 2\log 2) A_{\mathrm{area}} < 87 A_{C,\lambda} < 90 A_{C,\lambda}$. Subtracting $\frac{\kappa}{16} L_\lambda$ from $\frac{\kappa}{8} L_\lambda$ proves (6.7). (Replacing the uniform $Q$-band grid by the adaptive dyadic-scale partition of Theorem 5.1 on $\mathbb T^2_\lambda$ yields the $1 + 2 S_{\mathrm{eff}}(u)$ form identically.)

Rearranging (6.7) gives $\frac{\kappa}{16} L_0 \le 3 Q_* + \frac{P}{u} + R u + (\frac{\kappa}{16} + 2 Q_* A_{\mathrm{qtr}})|\log u|$. Choosing $u := \sqrt{\frac{P + 1}{R + 1}} > 0$ gives $\frac{P}{u} + R u \le 2\sqrt{(P + 1)(R + 1)}$ and $|\log u| \le \frac{1}{2}\log(1 + \max(P, R))$, proving (6.8).

For (6.9), set $A_{\mathrm{qtr}} = 0$ and $M := 1 + c_V + A_{V,\mathrm{half}} + A_{H,\mathrm{half}} + A_{\mathrm{area}} \ge 1$. Using $\kappa < 1/2$ (so $1 < \frac{1}{2\kappa}$): $Q_* = 1 + \frac{32 A_{\mathrm{area}}}{\kappa} \le \frac{32}{\kappa} M$, $P + 1 \le \frac{704}{\kappa} M^2 + 90 M + 1 < \frac{750}{\kappa} M^2$, and $R + 1 \le \frac{704}{\kappa} M c_H + 90 M + 1 < \frac{750}{\kappa} M(1 + c_H)$. Moreover, $\log(1 + x) \le 2\sqrt{x}$ for all $x \ge 0$ (since $2 t - \log(1 + t^2)$ vanishes at $t = 0$ and has derivative $\frac{2(1 - t + t^2)}{1 + t^2} > 0$), so $\log(1 + \max(P, R)) \le \log(1 + P + R) < 2\sqrt{(P + 1)(R + 1)}$, giving $\frac{\kappa}{32}\log(1 + \max(P, R)) < \frac{1}{32}\sqrt{(P + 1)(R + 1)}$. Substituting into (6.8) yields
$$
\frac{\kappa}{16} L_0
\ <\ \frac{96}{\kappa} M + \frac{65}{32}\cdot\frac{750}{\kappa} M^{3/2}\sqrt{1 + c_H}
\ <\ \frac{1620}{\kappa} M^{3/2}\sqrt{1 + c_H},
$$
whence $M > \left(\frac{\kappa^2 L_0}{25920\sqrt{1 + c_H}}\right)^{2/3} > \frac{\kappa^{4/3}}{876}\,L_0^{2/3}/(1 + c_H)^{1/3}$ (since $25920^{2/3} < 875.84 < 876$). Claim 2 follows directly from (6.8) upon assuming WLOG $c_H \le c_V$, since $P + 1 \lesssim_\kappa M_{\mathrm{tot}}^2$, $R + 1 \lesssim_\kappa M_{\mathrm{tot}}(1 + c_H)$, and $Q_* A_{\mathrm{qtr}}\log(1 + \max(P, R)) \lesssim_\kappa M_{\mathrm{tot}} A_{\mathrm{qtr}}\log(1 + M_{\mathrm{tot}})$. $\square$

---

### 6.3 Single-Scale Localized Pair-Stretching Bound for Arbitrary Pure $S_V + S_H$ ($m = \infty$ Switches) [PROVED]

**Theorem 6.4 (Single-scale localized pair-stretching for arbitrary pure $S_V + S_H$).** *Let $F = f_N\circ\cdots\circ f_1$ be any finite composition of vertical BV shears (total cost $c_V$) and horizontal BV shears (total cost $c_H$) — or smooth vertical/horizontal shear flows — with arbitrary $m = \infty$ direction switches. Let $\pi$ be any positive Borel measure on $\mathbb T^2\times\mathbb T^2$ of total mass $m := \pi(\mathbb T^2\times\mathbb T^2)\in(0, 1]$ with $\pi_1, \pi_2 \le \mathrm{Leb}$. Then for every $\rho\in(0, 1/16]$ and every $\varepsilon > 0$:*
1. *(Fixed initial scale)*
   $$
   \iint_{\{d(z, w) \ge 4\rho\}} \log^+\frac{\rho}{\max(d(Fz, Fw),\, \varepsilon)}\,d\pi(z, w)
   \ \le\ m\left(47 + \log\!\left(1 + \frac{\max(c_V, c_H)}{m}\right)\right) + 44\sqrt{c_V\,c_H}.
   \tag{6.10}
   $$
2. *(Fixed final dyadic scale shell)*
   $$
   \iint_{\{4\rho \le d(Fz, Fw) < 8\rho\}} \log^+\frac{d_\varepsilon(Fz, Fw)}{d_\varepsilon(z, w)}\,d\pi(z, w)
   \ \le\ m\left(50 + \log\!\left(1 + \frac{\max(c_V, c_H)}{m}\right)\right) + 44\sqrt{c_V\,c_H}.
   \tag{6.11}
   $$

*Proof.* First assume all shears are smooth. Fix $u > 0$, put $\lambda := \sqrt{u}$, $M_\lambda := e^{\frac{1}{2}|\log u|}$, $\rho_\lambda := \rho / M_\lambda \le \frac{1}{16 M_\lambda} < \frac{1}{4 M_\lambda}$, and $\delta_\lambda := M_\lambda\varepsilon$.
- If $\delta_\lambda \ge \rho_\lambda$, then $\rho/\varepsilon \le M_\lambda^2 = e^{|\log u|}$, so $\log^+\frac{\rho}{\max(d(Fz, Fw), \varepsilon)} \le |\log u|$ everywhere and the left-hand side of (6.10) is at most $m|\log u| \le m(3 + |\log u|) + 22(c_V/u + c_H u)$.
- If $\delta_\lambda < \rho_\lambda$, then $d(z, w) \ge 4\rho \implies d_\lambda(T_\lambda z, T_\lambda w) \ge 4\rho_\lambda$, and $d_\lambda(T_\lambda Fz, T_\lambda Fw) \le M_\lambda d(Fz, Fw)$ gives $\frac{\rho_\lambda}{\max(d_\lambda(T_\lambda Fz, T_\lambda Fw), \delta_\lambda)} \ge e^{-|\log u|}\frac{\rho}{\max(d(Fz, Fw), \varepsilon)}$, whence $\log^+\frac{\rho}{\max(d(Fz, Fw), \varepsilon)} \le |\log u| + \log^+\frac{\rho_\lambda}{\max(d_\lambda(T_\lambda Fz, T_\lambda Fw), \delta_\lambda)}$. Integrating against $d\pi$ and applying Lemma 6.1 (6.2) gives
  $$
  \iint_{\{d(z, w) \ge 4\rho\}} \log^+\frac{\rho}{\max(d(Fz, Fw),\, \varepsilon)}\,d\pi(z, w)
  \ \le\ m\big(3 + |\log u|\big) + 22\left(\frac{c_V}{u} + c_H u\right).
  $$

Assuming WLOG $c_V \ge c_H$ and setting $u := \frac{c_V + m}{\sqrt{c_V c_H + m^2}} \ge 1$ gives $\frac{c_V}{u} = \frac{c_V\sqrt{c_V c_H + m^2}}{c_V + m} \le \sqrt{c_V c_H} + m$, $c_H u = \frac{c_V c_H + c_H m}{\sqrt{c_V c_H + m^2}} \le \sqrt{c_V c_H} + m$ (as $c_H^2 \le c_V c_H < c_V c_H + m^2$), and $|\log u| \le \log(1 + c_V/m)$, proving (6.10) for smooth shears.

For discrete BV shears, mollify each shear profile by $\rho_\mu$ to get smooth shear flows $F_\mu$ with vertical cost $\le c_V$, horizontal cost $\le c_H$, and $F_\mu\to F$ in Lebesgue measure on $\mathbb T^2$. For any $\delta_1 > 0$, putting $E_\mu := \{z : d(F_\mu z, F z) > \delta_1\}$, we have $\pi((E_\mu\times\mathbb T^2)\cup(\mathbb T^2\times E_\mu)) \le 2|E_\mu|\to 0$ because $\pi_1, \pi_2 \le \mathrm{Leb}$. Since $t\mapsto\log^+\frac{\rho}{\max(t, \varepsilon)}$ is bounded by $\log^+\frac{\rho}{\varepsilon}$ and $\varepsilon^{-1}$-Lipschitz, letting $\mu\to 0$ and then $\delta_1\to 0$ passes (6.10) to discrete BV shears.

Finally, for (6.11), if $\varepsilon \ge 8\rho$ then $d_\varepsilon(Fz, Fw) = \varepsilon \le d_\varepsilon(z, w)$ on $\{d(Fz, Fw) < 8\rho\}$ and the integrand vanishes. If $\varepsilon < 8\rho$, then on $\{4\rho \le d(Fz, Fw) < 8\rho\}$ we have $d_\varepsilon(Fz, Fw) < 8\rho$ and hence $\log^+\frac{d_\varepsilon(Fz, Fw)}{d_\varepsilon(z, w)} \le \log 8 + \log^+\frac{\rho}{\max(d(z, w), \varepsilon)}$. Applying (6.10) to the inverse composition $F^{-1}$ (which is also a pure $S_V + S_H$ composition with identical costs $c_V, c_H$) and the pushed-forward measure $\tilde\pi := (F\times F)_\#\pi$ (which still has mass $m$ and marginals $\le\mathrm{Leb}$), and noting $\log 8 < 3$, yields (6.11). $\square$

---

### 6.4 Numerical and Exact-Grid Verification of Section 6 [NUMERICAL]

All checks were executed in `scripts/verify_sec6.c` (`clang -O2 -lm`) and `scripts/verify_unbalanced_cat.py` (exact `fractions.Fraction` arithmetic):
1. **Exact rational verification of Theorem 6.2 Part 2 (`scripts/verify_unbalanced_cat.py`):** Across all $k\in\{1, 2, 3, 5, 8, 16\}$ and $r\in\{1, 2, 3, 4, 5\}$ ($400$ random rational points each, $12{,}000$ checks total): `0` mismatches for $\Pi_k\circ T_k^r = C^r\circ\Pi_k$ and `0` mismatches for the exact stripe formula (6.5).
2. **Exact $512\times 512$ grid verification of discrete unbalanced cat maps (`scripts/verify_sec6.c` Test 1):** Tested the exact discrete permutation $V_k(x, y) = (x, (y + k x)\bmod N)$, $H_{1/k}(x, y) = ((x + \lfloor y/k\rfloor)\bmod N, y)$ across $20$ $(k, r)$ pairs ($k\in\{1, 2, 4, 8, 16\}$, $r\in\{1, 2, 3, 4\}$): `bij=1` on all $20$ pairs; e.g., at $k = 16, r = 3$ ($c_V = 96.0$, $c_H = 0.375$, $\sqrt{c_V c_H} = 6.0$), exact box $\frac{1}{4}$-mixing occurred at box width $3$ ($\varepsilon_{\mathrm{est}} = 0.00293$, $\log(1/\varepsilon_{\mathrm{est}}) = 5.83$, closely tracking $\log k + 2 r\log\phi = 5.66$).
3. **Anisotropic Cooperman energy on $\mathbb T^2_\lambda$ (`scripts/verify_sec6.c` Test 2):** Exact $256\times 256$ periodic 2D EDT in the rescaled metric $g_\lambda = \lambda^2 dx^2 + \lambda^{-2} dy^2$ averaged over $4\times 4$ centers at $\lambda\in\{1, 2, 4\}$ ($u\in\{1, 4, 16\}$) confirmed $\Delta E_V \le 11 c_V/u$ (ratios $0.0293, 0.0228, 0.0087$) and $\Delta E_H \le 11 c_H u$ (ratios $0.0108, 0.0163, -0.0024$).
4. **Algebraic constant verification (`scripts/verify_sec6.c` Test 3):** Across $50{,}000$ random parameter configurations, `0` violations occurred in Theorems 6.2, 6.3 (6.8)–(6.9), and 6.4 ($\max\text{ratios} = 0.999898, 1.000000, 0.111053, 1.000000$; $25920^{2/3} = 875.837 < 876$).
5. **Adversarial stress test of Conjecture M' (`scripts/verify_sec6.c` Test 4):** Across unbalanced cat maps $T_k^r$, $45^\circ$-tilted alternating-jump crosses $E = ([0, m/2]\times\mathbb T)\cup(\mathbb T\times[0, m/2])$, and blinking local sinusoidal shears on $[0, \sqrt{m}]^2$, the ratio $E(\pi, F) / (m\log(1 + c/m) + c\log(1 + m/c) + c\sqrt{m})$ never exceeded $0.3296$ (attained on `cross_alternating_jumps`).

---

### 6.5 Structural Diagnostics in Symmetric $S_V + S_H + R$: Dyadic Time Summation, Single-Start Reference Sets, and Conveyor-Belt Obstructions [HEURISTIC]

We record four concrete structural findings from our Section 6 investigation of the remaining **symmetric** open regime ($c_V \sim c_H \sim A_{\mathrm{qtr}} \in [\sqrt{L}, o(L/\log L)]$, $J_{\mathrm{occ}} = \omega(\log L)$, $m = L^{\omega(1)}$):
1. **Dyadic time-interval summation of Conjecture M' (exact partial cancellation & remaining bottleneck):** Parametrizing time by cumulative shear cost $s\in[0, A_S]$ and decomposing each pair's turn-free segments $(a_1, a_2)$ into maximal dyadic shear-cost intervals $I_{n,\ell}$ ($c_n = 2^{-n} A_S$), every $n\ge 1$ interval assigned to $(u, v)$ must have a turn visit of $u$ or $v$ in its sibling $\mathrm{sib}(I_{n,\ell})$, forcing $\sum_{\ell=0}^{2^n-1} m_{n,\ell} \le 2 A_{\mathrm{area}}$ at every level $n\ge 1$. Consequently, the 2D hyperbolic term $c_I\sqrt{m_I}$ of Conjecture M' sums **geometrically** across all levels $n \ge 0$ via Cauchy–Schwarz:
   $$
   \sum_{n=0}^\infty \sum_{\ell=0}^{2^n-1} 2^{-n} A_S \sqrt{m_{n,\ell}}
   \ \le\ A_S + \sum_{n=1}^\infty 2^{-n/2} A_S \sqrt{2 A_{\mathrm{area}}}
   \ <\ A_S\big(1 + 4\sqrt{A_{\mathrm{area}}}\big)
   $$
   (which by itself would jump $\Omega(\sqrt{L})$ to $\Omega(L^{2/3})$!). However, the 1D terms $\sum_{n,\ell} m_{n,\ell}\log(1 + c_n/m_{n,\ell})$ still blow up by $n_{\max} \sim L$ when $2^{n_{\max}}$ tiny turns of area $2^{-n_{\max}}$ are spread uniformly in $[0, A_S]$ (giving $m_{n,\ell} = 2^{-n}$ and $c_n/m_{n,\ell} = A_S$ at every level $n$), because dyadic time splitting charges the same pair $(u, v)$ at all $n_{\max}$ levels instead of telescoping them.
2. **Single-start multi-scale reference sets $\widetilde A_t^{(1)}, \dots, \widetilde A_t^{(Q)}$:** Replacing the averaged moving disks $D_t^{(q)}(c)$ of Theorem 5.8 by a single complementary pair $(\widetilde A_t^{(q)}, \widetilde B_t^{(q)})$ starting from $(A_1, A_1^c)$ (pushing through shears and coarse turns $D_k \ge \rho_q$, freezing at tiny turns $D_k < \rho_q$) still satisfies two-set disjointness at $t = 1$ and completely eliminates the factor $Q$ on pure shears ($\widetilde A_t^{(1)} = \cdots = \widetilde A_t^{(Q)}$). Nevertheless, even for signed increments, $\sum_{q=1}^Q \Delta\Phi_q$ can still reach $\Theta(Q A_S)$ when scale-$\rho_q$ stripes are prepared in $\widetilde A_t^{(q)}$ and refined simultaneously by a global cat map $C^M$ ($e^{cM} = \rho_q/\delta_q$), showing that removing the $Q$-fold shear multiplicity requires coupling the dynamics across bands rather than treating each band's shear increment statically.
3. **Why no instantaneous derivative bound can prove all-scales Conjecture M' or resetting-disk bounds:** On both the $45^\circ$-tilted measure of Proposition 5.2 Part 1 ($m = 1/4, c\to 0$) and the cross $E = ([0, m/2]\times\mathbb T)\cup(\mathbb T\times[0, m/2])$ ($c\ll m$), the ratio $E(\pi, F)/c$ diverges as $\Omega(\log(m/c))$ and $\frac{d}{dt}\sum_j \mathcal E_j|_{t=0} = \Omega(\log(1/c))$ (mirroring the HSSS §6.2 singular-integral obstruction), ruling out any purely instantaneous $\frac{d}{dt} E \le C\|D_x b\|_1$ or $\le C\sqrt{m}\|D_x b\|_1$ proof of Conjecture M'.
4. **Why conveyor-belt local cat maps and binary checkerboard cascades fail to beat $O(L/\log L)$:** Inside a localized square $Q = [0, s]^2$ of area $a = s^2$, one $e$-folding of a local cat map costs $4 s = 4\sqrt{a}$, i.e., $4/\sqrt{a}$ per unit area — strictly worse than a global cat map ($4$ per unit area) — so pipelining $1/a$ parcels through a localized cat map gives total $(\text{area}\times\text{log-stretch}) \le \frac{\sqrt{a}}{4} A_S \le \frac{1}{4} A_S$. Likewise, the exact checkerboard doubling cascade $C_d\to C_{d/2}$ ($V_d$ of cost $2$ + $H_d$ of cost $1$, total cost $3$ per doubling) requires distinct period-$d/2^r$ shifts at every scale $r$ and cannot be shared across $J$ scales by $O(J)$ exchanges without re-incurring the $4/\sqrt{a}$ local shear cost.

---

## Section 7 — All-Scales Pair-Stretching for Arbitrary Pure $S_V + S_H$ and $K$-Round Balanced $S_V + S_H + R$ Lower Bounds (2026-11-26 18:44 EST)

In Sections 5–6 we narrowed the open window in the discrete Hadžić–Seeger–Smart–Street model $S_V + S_H + R$ (vertical BV shears + horizontal BV shears + axis-parallel rectangle half-turns and square quarter-turns) using single-scale anisotropic moving disks. Here we upgrade the single-scale pure-$S_V + S_H$ estimate (Theorem 6.4) to an **all-scales pair-stretching inequality** for arbitrary pure $S_V + S_H$ compositions with arbitrarily many ($m_{\mathrm{sw}} = \infty$) direction switches, and deduce an explicit **$K$-round lower bound in the full balanced symmetric model $S_V + S_H + R$**:
- **Theorem 7.1 `[PROVED]`:** For every pure $S_V + S_H$ composition ($m_{\mathrm{sw}} = \infty$ switches, costs $c_V, c_H$), every pair measure $\pi$ of mass $m \in (0, 1]$ with $\pi_1, \pi_2 \le \mathrm{Leb}$, and every $\varepsilon \in (0, 1/16)$ ($L = \log(1/\varepsilon)$), we prove both a universal all-scales bound (7.1) of order $m\log(1 + 2 L c_{\max}/m) + \sqrt{m L}\,(c_V c_H)^{1/4}$ (beating the naive $O(L\sqrt{c_V c_H})$ dyadic sum by a square root in $L$ and $\sqrt{c_V c_H}$), and an adaptive greedy shell-partition bound (7.2) that removes $\sqrt{L}$ completely whenever the final-distance shell distribution has $O(1)$ first log-moment $M_1(\pi)$ (such as the exponentially decaying profile of Proposition 5.2 Part 1).
- **Corollary 7.2 `[PROVED]`:** For any $K$-round interleaving $F = R_K\circ S_K\circ\cdots\circ R_1\circ S_1\circ R_0$ ($K \ge 1$) of $K$ arbitrary pure $S_V + S_H$ blocks ($m_{\mathrm{sw}} = \infty$ switches) and $K + 1$ arbitrary turn blocks (multiscale half-turns and quarter-turns, arbitrary $N_C = \infty$ turns, total cost $A_R = \sum D_i^2$), mixing at scale $\varepsilon < (\kappa/16)^2$ forces $A_R + c_V + c_H > \frac{\kappa L}{147{,}456\,K}$ whenever $K \le \frac{L}{4(51 + \log(1 + 16 L/\kappa))}$. In the **full balanced symmetric model** ($c_V \sim c_H \sim A_{\mathrm{qtr}}$, $m_{\mathrm{sw}} = \infty$, $J_{\mathrm{occ}} = \sqrt{L}$), where previously even $K = 2$ rounds ($S_2 \circ R_1 \circ S_1$) only had the $\Omega(\sqrt{L})$ bound of `refs/neon-notes.md` Theorem 5.8, this proves **$\Omega(L)$ for $K = O(1)$**, **$\Omega(L^{2/3})$ for $K \le L^{1/3}$**, and strictly beats $\Omega(\sqrt{L})$ for all $K = o(\sqrt{L})$. Consequently, any $o(L/\log L)$ composition of cost $M$ must have at least $K = \Omega(L/M) = \omega(\log L)$ turn-shear alternations ($K = \Omega(\sqrt{L})$ if $M = O(\sqrt{L})$).

---

### 7.1 All-Scales Pair-Stretching for Arbitrary Pure $S_V + S_H$ ($m_{\mathrm{sw}} = \infty$ Switches) [PROVED]

**Theorem 7.1 (Universal and adaptive all-scales pair-stretching for pure $S_V + S_H$).** *Let $F = f_N\circ\cdots\circ f_1$ be any finite composition of vertical BV shears (total cost $c_V$) and horizontal BV shears (total cost $c_H$) — or smooth vertical/horizontal shear flows — with arbitrary $m_{\mathrm{sw}} = \infty$ direction switches, and set $c_{\max} := \max(c_V, c_H)$. Let $\pi$ be any positive Borel measure on $\mathbb T^2\times\mathbb T^2$ of mass $m := \pi(\mathbb T^2\times\mathbb T^2)\in(0, 1]$ with $\pi_1, \pi_2 \le \mathrm{Leb}$. Then for every $\varepsilon \in (0, 1/16)$ ($L := \log(1/\varepsilon) > \log 16$):*
1. *(Universal all-scales bound)*
   $$
   E_\varepsilon(\pi, F) := \iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(Fz, Fw)}{d_\varepsilon(z, w)}\,d\pi(z, w)
   \ \le\ m\left(51 + \log\!\left(1 + \frac{2 L c_{\max}}{m}\right)\right) + 24\sqrt{m L}\,(c_V\,c_H)^{1/4}.
   \tag{7.1}
   $$
2. *(Adaptive greedy shell-partition bound)* *Set $J_0 := \lceil\log_2(1/(16\varepsilon))\rceil \ge 1$, define the final-distance dyadic shells $S_j := \{(z, w) : 4\varepsilon\,2^{j-1} \le d(Fz, Fw) < \min(1/4,\, 4\varepsilon\,2^j)\}$ and masses $s_j := \pi(S_j)$ for $1\le j\le J_0$, and let $\mathcal J_+ := \{j\in\{1,\dots,J_0\} : s_j > 0\}$, $J_{\mathrm{occ}} := |\mathcal J_+|$. If $J_{\mathrm{occ}} \ge 1$, set $j_{\min} := \min\mathcal J_+$, $j_{\max} := \max\mathcal J_+$, $\Delta_J := j_{\max} - j_{\min}$, and $M_1(\pi) := \sum_{j=j_{\min}}^{j_{\max}} (j - j_{\min}) s_j$; if $J_{\mathrm{occ}} = 0$, set $\Delta_J := 0$ and $M_1(\pi) := 0$. Then*
   $$
   \begin{aligned}
   E_\varepsilon(\pi, F)
   \ \le\ &m\left(50 + \log\!\left(1 + \frac{2 L c_{\max}}{m}\right)\right) \\
   &\ +\ \min\!\Big(44(2 J_{\mathrm{occ}} + 1)\sqrt{c_V\,c_H},\ 132\sqrt{c_V\,c_H} + 2(\log 2) M_1(\pi),\ 132\sqrt{c_V\,c_H} + 12\sqrt{m\,\Delta_J}\,(c_V\,c_H)^{1/4}\Big).
   \end{aligned}
   \tag{7.2}
   $$

*Proof.* Put $X := 44\sqrt{c_V c_H} \ge 0$. Since $d(Fz, Fw) \le 1/\sqrt{2} < 1$ on $\mathbb T^2$, we have $\log^+\frac{d_\varepsilon(Fz, Fw)}{d_\varepsilon(z, w)} \le \log\frac{1}{\sqrt{2}\,\varepsilon} < L$ everywhere, hence $E_\varepsilon(\pi, F) \le m L$.

**Part 1 (Proof of (7.1)).** First fix any integer $Q \ge 1$. Since $\varepsilon < 1/16$, we have $4\varepsilon < 1/4$ and $R := (1/(16\varepsilon))^{1/Q} > 1$. Set $r_q := 4\varepsilon R^q$ ($q = 0, 1, \dots, Q$; so $r_0 = 4\varepsilon$ and $r_Q = 1/4$) and partition $\mathbb T^2\times\mathbb T^2$ according to $d' := d(Fz, Fw)$ into $B_{\mathrm{bot}} := \{d' < 4\varepsilon\}$, $B_q := \{r_{q-1} \le d' < r_q\}$ ($q = 1, \dots, Q$), and $B_{\mathrm{top}} := \{d' \ge 1/4\}$, with masses $m_{\mathrm{bot}} + \sum_{q=1}^Q m_q + m_{\mathrm{top}} = m$.
- On $B_{\mathrm{bot}}$: $d_\varepsilon(Fz, Fw) < 4\varepsilon \le 4 d_\varepsilon(z, w)$, so the contribution is at most $m_{\mathrm{bot}}\log 4 \le 50 m_{\mathrm{bot}}$.
- On $B_q$ ($1 \le q \le Q$): put $\rho_q := \frac{1}{4} r_{q-1} \in [\varepsilon, 1/16)$. Then $4\rho_q \le d(Fz, Fw) < 4 R\rho_q$ and $d_\varepsilon(Fz, Fw) = d(Fz, Fw)$, so
  $$
  \log^+\frac{d_\varepsilon(Fz, Fw)}{d_\varepsilon(z, w)}
  \ \le\ \log(4 R) + \log^+\frac{\rho_q}{\max(d(z, w), \varepsilon)}.
  $$
  Applying Theorem 6.4 (6.10) at scale $\rho_q\in(0, 1/16]$ to the inverse pure-$S_V + S_H$ composition $F^{-1}$ (which has identical costs $c_V, c_H$) and the pushed-forward measure $\tilde\pi_q := (F\times F)_\#(\pi\llcorner B_q)$ (mass $m_q$, marginals $\le\mathrm{Leb}$), and noting $\log 4 + 47 < 50$ and $\log R = \frac{1}{Q}\log\frac{1}{16\varepsilon} < \frac{L}{Q}$, bounds the $B_q$ integral by $m_q\big(50 + L/Q + \log(1 + c_{\max}/m_q)\big) + X$ (with $0\log(1 + c/0) := 0$ when $m_q = 0$).
- On $B_{\mathrm{top}}$: put $\rho_{\mathrm{top}} := 1/16$. Then $d(Fz, Fw) \ge 4\rho_{\mathrm{top}}$ and $d_\varepsilon(Fz, Fw) \le \frac{1}{\sqrt{2}} = 8\sqrt{2}\,\rho_{\mathrm{top}}$. Applying Theorem 6.4 (6.10) to $F^{-1}$ and $\tilde\pi_{\mathrm{top}} := (F\times F)_\#(\pi\llcorner B_{\mathrm{top}})$, and noting $\log(8\sqrt{2}) + 47 < 49.43 < 50$, bounds the $B_{\mathrm{top}}$ integral by $m_{\mathrm{top}}\big(50 + \log(1 + c_{\max}/m_{\mathrm{top}})\big) + X$.

The function $t \mapsto t\log(1 + c_{\max}/t)$ is concave and nondecreasing on $[0, \infty)$, so summing over the $Q + 1$ pieces $m_1, \dots, m_Q, m_{\mathrm{top}}$ (whose sum is $m' \le m$) gives $\sum_{q=1}^Q m_q\log(1 + c_{\max}/m_q) + m_{\mathrm{top}}\log(1 + c_{\max}/m_{\mathrm{top}}) \le m'\log(1 + (Q + 1)c_{\max}/m') \le m\log(1 + (Q + 1)c_{\max}/m)$. Summing all pieces therefore yields, for every integer $Q \ge 1$,
$$
E_\varepsilon(\pi, F)
\ \le\ m\left(50 + \frac{L}{Q} + \log\!\left(1 + \frac{(Q + 1) c_{\max}}{m}\right)\right) + (Q + 1) X.
$$
Now optimize $Q$ in three cases (using $L > \log 16 > 2.77$, whence $\lceil L\rceil \ge 3$ and $\lceil L\rceil + 1 < L + 2 < 2 L$):
- *Case 1 ($X \ge m L$):* The trivial bound gives $E_\varepsilon(\pi, F) \le m L \le \sqrt{m L X} = \sqrt{44}\sqrt{m L}(c_V c_H)^{1/4} < 7\sqrt{m L}(c_V c_H)^{1/4}$, which is strictly smaller than the right-hand side of (7.1).
- *Case 2 ($X = 0$):* Choosing $Q := \lceil L\rceil$ gives $L/Q \le 1$ and $Q + 1 < 2 L$, hence $E_\varepsilon(\pi, F) \le m\big(51 + \log(1 + 2 L c_{\max}/m)\big)$.
- *Case 3 ($0 < X < m L$):* Put $t := \sqrt{m L / X} > 1$ and $Q := \min(\lceil L\rceil, \lceil t\rceil) \ge 2$, so $Q + 1 \le \lceil L\rceil + 1 < 2 L$. If $\lceil t\rceil > \lceil L\rceil$ (so $Q = \lceil L\rceil \ge 3$ and $t > Q$), then $m L / Q \le m$ and $(Q + 1) X \le \frac{4}{3} Q X < \frac{4}{3} t X = \frac{4}{3}\sqrt{44}\sqrt{m L}(c_V c_H)^{1/4} < 9\sqrt{m L}(c_V c_H)^{1/4}$. If instead $\lceil t\rceil \le \lceil L\rceil$ (so $Q = \lceil t\rceil =: k \ge 2$ and $k - 1 < t \le k$), then the convex function $g(t) := \frac{t}{k} + \frac{k + 1}{t}$ on $[k - 1, k]$ attains its supremum at the endpoints: $\max\big(2 + \frac{k + 1}{k(k - 1)},\, 2 + \frac{1}{k}\big) = 2 + \frac{k + 1}{k(k - 1)} \le \frac{7}{2}$ (attained at $k = 2$). Hence (Minor tie-assignment wording fixed 2026-11-26 19:42 EST per `referee.md` Entry 7, item 28.)
  $$
  m\frac{L}{Q} + (Q + 1) X
  \ =\ \sqrt{m L X}\left(\frac{t}{k} + \frac{k + 1}{t}\right)
  \ <\ \frac{7}{2}\sqrt{44}\sqrt{m L}\,(c_V\,c_H)^{1/4}
  \ =\ 7\sqrt{11}\sqrt{m L}\,(c_V\,c_H)^{1/4}
  \ <\ 24\sqrt{m L}\,(c_V\,c_H)^{1/4}.
  $$
Combining the three cases proves (7.1).

**Part 2 (Proof of (7.2)).** Notice first that $J_0 + 1 = \lceil\log_2(1/(16\varepsilon))\rceil + 1 < \frac{L}{\log 2} - 2 < 2 L$ since $\frac{1}{\log 2} < 2$. If $J_{\mathrm{occ}} = 0$, only $B_{\mathrm{bot}}$ and $B_{\mathrm{top}}$ carry mass, so the $B_{\mathrm{bot}}$ and $B_{\mathrm{top}}$ bounds from Part 1 immediately give $E_\varepsilon(\pi, F) \le m\big(50 + \log(1 + c_{\max}/m)\big) + X$, which satisfies (7.2). Similarly, if $X = 0$ and $J_{\mathrm{occ}} \ge 1$, applying Theorem 6.4 (6.11) on each occupied shell $S_j$ ($j \in \mathcal J_+$, $\rho_j = \varepsilon 2^{j-1} < 1/16$) together with $B_{\mathrm{bot}}$ and $B_{\mathrm{top}}$ and concavity over the $J_{\mathrm{occ}} + 1 \le J_0 + 1 < 2 L$ pieces gives $E_\varepsilon(\pi, F) \le m\big(50 + \log(1 + 2 L c_{\max}/m)\big)$, proving (7.2).

Assume now $J_{\mathrm{occ}} \ge 1$ and $X > 0$, and set $\tau := X / \log 2 > 0$. Construct greedy blocks $I_q = \{a_q, a_q + 1, \dots, b_q\}$ ($q = 1, \dots, Q$) inductively as follows: set $a_1 := j_{\min}$; given $a_q \in \mathcal J_+$, let $b_q \in [a_q, j_{\max}]$ be the largest integer satisfying
$$
\sum_{j = a_q}^{b_q} (j - a_q) s_j \ \le\ \tau
$$
(well-defined since the $j = a_q$ term is $0 \le \tau$); if $b_q = j_{\max}$, stop with $Q := q$, otherwise set $a_{q+1} := b_q + 1$. Note that whenever $b_q < j_{\max}$, maximality of $b_q$ forces $s_{b_q + 1} > 0$ (otherwise adding $j = b_q + 1$ would not increase the sum), so $a_{q+1} = b_q + 1 \in \mathcal J_+$ for every $1 \le q \le Q - 1$, and moreover
$$
T_q \ :=\ \sum_{j = a_q + 1}^{a_{q+1}} (j - a_q) s_j \ >\ \tau \qquad (1 \le q \le Q - 1).
$$
Set $B_q := \bigcup_{j = a_q}^{b_q} S_j$ (mass $m_q := \sum_{j = a_q}^{b_q} s_j > 0$) and $\rho_q := \varepsilon 2^{a_q - 1} \in (0, 1/16)$. On every shell $S_j \subset B_q$, we have $4\rho_q \le d(Fz, Fw) < 8\cdot 2^{j - a_q}\rho_q$, so
$$
\log^+\frac{d_\varepsilon(Fz, Fw)}{d_\varepsilon(z, w)}
\ \le\ \log 8 + (j - a_q)\log 2 + \log^+\frac{\rho_q}{\max(d(z, w), \varepsilon)}.
$$
Integrating over $B_q$, applying Theorem 6.4 (6.10) to $F^{-1}$ and $(F\times F)_\#(\pi\llcorner B_q)$ at scale $\rho_q$, and using $\log 8 + 47 < 50$ together with $(\log 2)\sum_{j = a_q}^{b_q}(j - a_q) s_j \le (\log 2)\tau = X$, gives
$$
\iint_{B_q} \log^+\frac{d_\varepsilon(Fz, Fw)}{d_\varepsilon(z, w)}\,d\pi
\ \le\ m_q\left(50 + \log\!\left(1 + \frac{c_{\max}}{m_q}\right)\right) + 2 X.
$$
Summing over $B_{\mathrm{bot}}, B_1, \dots, B_Q, B_{\mathrm{top}}$ and using concavity over the $Q + 1 \le J_{\mathrm{occ}} + 1 \le J_0 + 1 < 2 L$ pieces yields
$$
E_\varepsilon(\pi, F)
\ \le\ m\left(50 + \log\!\left(1 + \frac{2 L c_{\max}}{m}\right)\right) + (2 Q + 1) X.
$$
We now bound $Q$ in three ways:
1. Each $a_q$ is a distinct element of $\mathcal J_+$, so $Q \le J_{\mathrm{occ}}$ and $(2 Q + 1) X \le 44(2 J_{\mathrm{occ}} + 1)\sqrt{c_V c_H}$.
2. The summation ranges $\{a_q + 1, \dots, a_{q+1}\}$ ($1 \le q \le Q - 1$) are **pairwise disjoint** subsets of $\{j_{\min} + 1, \dots, j_{\max}\}$, and on each we have $j - a_q \le j - j_{\min}$, so
   $$
   (Q - 1)\tau \ <\ \sum_{q=1}^{Q-1} T_q \ \le\ \sum_{j = j_{\min} + 1}^{j_{\max}} (j - j_{\min}) s_j \ =\ M_1(\pi),
   $$
   giving $Q \le 1 + M_1(\pi)/\tau$ and $(2 Q + 1) X \le 3 X + 2(\log 2) M_1(\pi) = 132\sqrt{c_V c_H} + 2(\log 2) M_1(\pi)$.
3. Setting $\Delta_q := a_{q+1} - a_q$ and $\tilde m_q := \sum_{j = a_q + 1}^{a_{q+1}} s_j$, we have $T_q \le \Delta_q\,\tilde m_q$, $\sum_{q=1}^{Q-1}\Delta_q = a_Q - a_1 \le \Delta_J$, and $\sum_{q=1}^{Q-1}\tilde m_q \le m$. By Cauchy–Schwarz,
   $$
   (Q - 1)\sqrt{\tau} \ <\ \sum_{q=1}^{Q-1}\sqrt{T_q} \ \le\ \sum_{q=1}^{Q-1}\sqrt{\Delta_q\,\tilde m_q} \ \le\ \sqrt{m\,\Delta_J},
   $$
   giving $Q \le 1 + \sqrt{m\,\Delta_J / \tau}$ and $(2 Q + 1) X \le 3 X + 2\sqrt{X\log 2}\sqrt{m\,\Delta_J} = 132\sqrt{c_V c_H} + \sqrt{176\log 2}\,\sqrt{m\,\Delta_J}\,(c_V c_H)^{1/4}$, where $\sqrt{176\log 2} < 11.05 < 12$.

Taking the minimum of the three bounds establishes (7.2). $\square$

---

### 7.2 $K$-Round Balanced Symmetric $S_V + S_H + R$ Lower Bound [PROVED]

**Corollary 7.2 ($K$-round lower bound in full balanced $S_V + S_H + R$).** *Let $\kappa \in (0, 1/2)$, $0 \le \eta \le \kappa/8$, and $\varepsilon \in (0, (\kappa/16)^2)$ ($L := \log(1/\varepsilon)$). Let*
$$
F \ =\ R_K \circ S_K \circ \cdots \circ R_1 \circ S_1 \circ R_0 \qquad (K \ge 1)
$$
*be an interleaving of $K$ arbitrary finite compositions $S_r$ of vertical and horizontal BV shears (with arbitrary $m_{\mathrm{sw}} = \infty$ direction switches, vertical costs $c_{V, r}$, horizontal costs $c_{H, r}$, totals $c_V := \sum_{r=1}^K c_{V, r}$, $c_H := \sum_{r=1}^K c_{H, r}$, $A_S := c_V + c_H$) and $K + 1$ arbitrary finite compositions $R_r$ of axis-parallel rectangle half-turns and square quarter-turns (arbitrary $N_C = \infty$ turns at arbitrary scales, total squared-diameter cost $A_R := \sum_{r=0}^K \sum_{i\in R_r} D_i^2$). If $|F(A_1)\triangle E| \le \eta$ for a set $E\subset\mathbb T^2$ that is $\kappa$-mixed at scale $\varepsilon$, then*
$$
\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon}
\ \le\ 6 A_R + \frac{\kappa}{8} K\left(51 + \log\!\left(1 + \frac{16 L A_S}{\kappa K}\right)\right) + 6\sqrt{2\kappa K L}\,(c_V\,c_H)^{1/4}.
\tag{7.3}
$$
*In particular, for every $K$ satisfying $1 \le K \le \frac{L}{4\big(51 + \log(1 + 16 L/\kappa)\big)}$,*
$$
A_R + c_V + c_H \ >\ \frac{\kappa L}{147{,}456\, K},
\tag{7.4}
$$
*and more sharply either $A_R + \frac{\kappa}{48}(c_V + c_H) > \frac{\kappa L}{384}$ or $\sqrt{c_V\,c_H} > \frac{\kappa L}{294{,}912\, K}$. (If the turn blocks also include arbitrary localized moves of Lemma 2.2, the same inequalities hold with $6 A_R$ replaced by $\widetilde A_{\mathrm{loc}}$.)*

*Proof.* By the scale-$\varepsilon$ matching construction of Theorem 2.3 Step 1 (`refs/turns-and-shears.tex`, proof of Theorem 1), there exists a positive Borel measure $\pi$ on $\mathbb T^2\times\mathbb T^2$ with $\pi_1, \pi_2 \le \mathrm{Leb}$, $\pi(\mathbb T^2\times\mathbb T^2) > \kappa/8$, and $d_\varepsilon(u, v) = \varepsilon$ while $d_\varepsilon(F^{-1} u, F^{-1} v) \ge \kappa/16 > \varepsilon$ for $\pi$-a.e. $(u, v)$. Rescaling $\tilde\pi := \frac{\kappa/8}{\pi(\mathbb T^2\times\mathbb T^2)}\,\pi$ preserves $\tilde\pi_1, \tilde\pi_2 \le \mathrm{Leb}$, fixes the exact mass $m := \tilde\pi(\mathbb T^2\times\mathbb T^2) = \kappa/8$, and gives
$$
E_\varepsilon(\tilde\pi, F^{-1}) \ \ge\ \frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon}.
$$
Factor $F^{-1} = R_0^{-1}\circ S_1^{-1}\circ R_1^{-1}\circ\cdots\circ S_K^{-1}\circ R_K^{-1}$. Since every map preserves area, pushing $\tilde\pi$ forward step by step maintains mass $m = \kappa/8$ and marginals $\le\mathrm{Leb}$, and subadditivity of $(\sum_j \alpha_j)^+ \le \sum_j \alpha_j^+$ yields
$$
E_\varepsilon(\tilde\pi, F^{-1})
\ \le\ \sum_{r=0}^K \sum_{i\in R_r} E_\varepsilon(\mu_{r, i},\, f_i^{-1}) \ +\ \sum_{r=1}^K E_\varepsilon(\nu_r,\, S_r^{-1}).
$$
For each turn $f_i$ on an open axis-parallel rectangle $Z_i$ of sides $0 < s_2 \le s_1 \le 1$ and diagonal $D_i = \sqrt{s_1^2 + s_2^2}$, $f_i^{-1}$ agrees on $Z_i$ with an exact torus isometry and fixes $\mathbb T^2\setminus Z_i$, so only crossing pairs stretch. For $z\in Z_i$ and $w\notin Z_i$, $d(z, w) \ge \operatorname{dist}(z, \mathbb T^2\setminus Z_i) = \operatorname{dist}_{\mathbb R^2}(z, \partial Z_i)$ and $d(f_i^{-1} z, z) \le D_i$, so $\log^+\frac{d_\varepsilon(f_i^{-1} z, w)}{d_\varepsilon(z, w)} \le \log\big(1 + D_i/\operatorname{dist}_{\mathbb R^2}(z, \partial Z_i)\big)$. Since the inner parallel set $\{\operatorname{dist}_{\mathbb R^2}(z, \partial Z_i) = \ell\}$ ($0 < \ell < s_2/2 \le D_i/2$) has perimeter $2(s_1 + s_2) - 8\ell \le 2\sqrt{2}\,D_i$, the coarea formula gives
$$
\int_{Z_i} \log\!\left(1 + \frac{D_i}{\operatorname{dist}_{\mathbb R^2}(z, \partial Z_i)}\right) dz
\ \le\ 2\sqrt{2}\,D_i \int_0^{D_i/2} \log\!\left(1 + \frac{D_i}{\ell}\right) d\ell
\ =\ 2\sqrt{2}\,D_i^2\left(\frac{1}{2}\log 3 + \log\frac{3}{2}\right)
\ <\ 3 D_i^2.
$$
Doubling for the two crossing orders and using $\mu_{r,i,1}, \mu_{r,i,2} \le \mathrm{Leb}$ gives $E_\varepsilon(\mu_{r,i}, f_i^{-1}) \le 6 D_i^2$, so all turns contribute at most $6 A_R$.

Since $\varepsilon < (\kappa/16)^2 < 1/16$, applying Theorem 7.1 (7.1) with $m = \kappa/8$ to each inverse pure-shear block $S_r^{-1}$ (which has costs $c_{V, r}, c_{H, r}$ and $c_{\max, r} \le c_{V, r} + c_{H, r}$) and noting $24\sqrt{\frac{\kappa}{8} L} = 6\sqrt{2\kappa L}$ yields
$$
\sum_{r=1}^K E_\varepsilon(\nu_r,\, S_r^{-1})
\ \le\ \frac{\kappa}{8}\sum_{r=1}^K \left(51 + \log\!\left(1 + \frac{16 L c_{\max, r}}{\kappa}\right)\right) + 6\sqrt{2\kappa L}\sum_{r=1}^K (c_{V, r}\,c_{H, r})^{1/4}.
$$
By Jensen's inequality (concavity of $t\mapsto\log(1 + \alpha t)$), $\sum_{r=1}^K \log(1 + 16 L c_{\max, r}/\kappa) \le K\log(1 + 16 L A_S / (\kappa K))$. By Hölder's inequality with exponents $(2, 4, 4)$, $\sum_{r=1}^K (c_{V, r} c_{H, r})^{1/4} \le K^{1/2}(\sum c_{V, r})^{1/4}(\sum c_{H, r})^{1/4} = \sqrt{K}\,(c_V c_H)^{1/4}$. Combining these bounds proves (7.3).

Finally, since $\varepsilon < (\kappa/16)^2$, we have $\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} > \frac{\kappa}{16} L$. Using $1 + \frac{16 L}{\kappa}\frac{A_S}{K} \le (1 + \frac{16 L}{\kappa})(1 + \frac{A_S}{K})$ and $\log(1 + x) \le x$ gives $\frac{\kappa}{8} K\log(1 + \frac{16 L A_S}{\kappa K}) \le \frac{\kappa}{8} K\log(1 + \frac{16 L}{\kappa}) + \frac{\kappa}{8} A_S$. For $K \le \frac{L}{4(51 + \log(1 + 16 L/\kappa))}$, the term $\frac{\kappa}{8} K(51 + \log(1 + 16 L/\kappa))$ is at most $\frac{\kappa}{32} L$, so (7.3) implies
$$
\frac{\kappa}{32} L \ <\ 6 A_R + \frac{\kappa}{8} A_S + 6\sqrt{2\kappa K L}\,(c_V\,c_H)^{1/4}.
$$
Hence either $6 A_R + \frac{\kappa}{8} A_S > \frac{\kappa}{64} L$ (giving $A_R + \frac{\kappa}{48} A_S > \frac{\kappa L}{384}$ and $A_R + A_S > \frac{\kappa L}{384} > \frac{\kappa L}{147{,}456 K}$ since $\kappa/8 < 6$ and $K \ge 1$), or $6\sqrt{2\kappa K L}\,(c_V c_H)^{1/4} > \frac{\kappa}{64} L$, which squares to $\sqrt{c_V c_H} > \frac{\kappa L}{294{,}912 K}$ ($72\cdot 4096 = 294{,}912$) and therefore $A_S \ge 2\sqrt{c_V c_H} > \frac{\kappa L}{147{,}456 K}$. This proves (7.4). $\square$

**Complete list of proved necessary conditions for an $o(L/\log L)$ composition in $S_V + S_H + R$.** Combining Theorem 4.1, Theorem 5.1, Theorem 6.3, Corollary 7.2, and `refs/neon-notes.md` Corollary 3.6b, any composition $F \in S_V + S_H + R$ mixing at scale $\varepsilon$ with total cost $M = o(L/\log L)$ must simultaneously satisfy:
1. $c_V + c_H = \omega(\log L)$, $A_{\mathrm{area}} = \omega(\log L)$, $J_{\mathrm{occ}} = \omega(\log L)$, and $S_{\mathrm{eff}}(c_V + c_H) = \Omega(L)$ (Theorem 5.1);
2. $m_{\mathrm{sw}} = L^{\omega(1)}$ shear direction switches (Theorem 4.1);
3. $N_C \ge \varepsilon^{-2 + o(1)}$ tiny turns (`refs/neon-notes.md` Cor 3.6b);
4. Either $1 + \min(c_V, c_H) = \Omega(L^2/M^3)$ or $A_{\mathrm{qtr}} = \Omega(L/(M\log L))$ (Theorem 6.3);
5. At least $K = \Omega(L/M) = \omega(\log L)$ turn-shear alternations ($K = \Omega(\sqrt{L})$ if $M = O(\sqrt{L})$) (Corollary 7.2).

---

### 7.3 Numerical Verification of Section 7 [NUMERICAL]

All checks were executed in `scripts/verify_sec7.c` (`clang -O2 -Wall -Wextra -lm`, zero warnings):
1. **Theorem 7.1 algebraic and greedy-partition checks (`Test 1`):**
   - Across $50{,}000$ random $(m, c_V, c_H, \varepsilon)$ tuples (including $c_V = 0$ and $c_H = 0$ boundary cases): `0` violations of (7.1), $\max\text{ratio} = 0.541550$, and $7\sqrt{11} = 23.216374 < 24$.
   - Across $3{,}000$ random multi-scale dyadic shell profiles (uniform, sparse, exponentially decaying, and clustered bursts): `0` violations of $Q \le \min(J_{\mathrm{occ}},\, 1 + M_1/\tau,\, 1 + \sqrt{m\Delta_J/\tau})$ ($\max\text{ratio} = 1.000000$), `0` violations of total excess $\le Q\tau$ ($\max\text{ratio} = 0.977378$), and $\sqrt{176\log 2} = 11.045085 < 12$.
2. **Corollary 7.2 algebraic and inversion checks (`Test 2`):**
   - Across $50{,}000$ random $K$-round tuples ($L\in[300, 3\cdot 10^6]$, $\kappa\in(0.01, 0.49)$): `0` violations of the Jensen and $(2, 4, 4)$-Hölder sums ($\max\text{ratio} = 1.000000$).
   - Across $16{,}216$ active trials satisfying (7.3) near the critical threshold $M_{\mathrm{crit}} = \frac{\kappa L}{147{,}456 K}$ (shear-dominated, turn-dominated, and mixed): `0` violations of (7.4) or of the refined disjunction ($\max M_{\mathrm{crit}}/M = 0.186209$).
3. **Direct Monte Carlo evaluation of $E_\varepsilon(\pi, F)$ on multi-scale pair measures (`Test 3`, $\varepsilon = 10^{-6}$, $40{,}000$ pairs each):**
   - `Cat^3` ($c_V = c_H = 6$) on $45^\circ$-tilted measure ($m = 1/4$): $E = 0.1337 \le \mathrm{rhs}_{(7.1)} = 123.63$ ($r = 0.00108$), $\mathrm{rhs}_{(7.2)} = 806.72$ ($r = 0.00017$) [$J_{\mathrm{occ}} = 9, M_1 = 0.429$].
   - `Cat^3` on uniform log-scale dust $\pi^*$ ($m = 1$): $E = 2.0148 \le \mathrm{rhs}_{(7.1)} = 274.63$ ($r = 0.00734$), $\mathrm{rhs}_{(7.2)} = 857.44$ ($r = 0.00235$) [$J_{\mathrm{occ}} = 16, M_1 = 7.443$].
   - `T_8^2` ($c_V = 32, c_H = 0.5$) on $45^\circ$-tilted measure ($m = 1/4$): $E = 0.1046 \le \mathrm{rhs}_{(7.1)} = 104.00$ ($r = 0.00101$), $\mathrm{rhs}_{(7.2)} = 543.07$ ($r = 0.00019$) [$J_{\mathrm{occ}} = 9, M_1 = 0.377$].
   - `T_8^2` on uniform log-scale dust $\pi^*$ ($m = 1$): $E = 2.1920 \le \mathrm{rhs}_{(7.1)} = 236.20$ ($r = 0.00928$), $\mathrm{rhs}_{(7.2)} = 595.83$ ($r = 0.00368$) [$J_{\mathrm{occ}} = 16, M_1 = 7.970$].

---

### 7.4 Obstructions Diagnosed While Attacking the Remaining Unconditional Gap [HEURISTIC]

We briefly record two sharp obstructions found while trying to remove the $K$-dependence from Corollary 7.2 and the $\sqrt{L}$-factor from Theorem 7.1:
1. **Complete obstruction for isotropic radial-average functionals $\mathcal F_\phi(A) := \int_\varepsilon^{1/4}\frac{dr}{r}\int_A \phi\!\big(\fint_{B_r(z)}\mathbf 1_{A^c}\big)\,dz$:** On a turn of diameter $D$, the annulus $4\pi r D$ only changes the average by $\lesssim D/r$, so $\phi(\theta) = \theta^p$ with $p > 1/2$ DOES achieve $O(D^2)$ per turn (avoiding the $O(D\rho)$ loss of Proposition 5.3 for $\phi = \mathbf 1_{\{\theta > 0\}}$). However, any $\phi$ with $\phi'(\theta) > 0$ on some $(0, \theta_0)$ (including every $\theta^p$, $p\in(0, 1]$) still loses $\Omega(L)$ on a single jump shear via the Hadžić–Seeger–Smart–Street §6.2 singular-integral mechanism; conversely, hard thresholds $\phi(\theta) = \mathbf 1_{\{\theta \ge \alpha\}}$ ($\alpha > 0$) fail on shears by van der Corput alignment.
2. **Exact obstruction for cost-$r_j$ shear epochs (non-instantaneous dyadic-scale charging):** After removing global translations from each shear ($\|f_k - \mathrm{id}\|_\infty \le \frac{1}{4}\operatorname{cost}(f_k)$) and subdividing each shear to cost $\le \varepsilon$ (leaving the map and cost unchanged while ensuring every distance doubling is gradual: $2 r_j \le d_{\tau_{r+1}} \le \frac{5}{2} r_j$), on any turn-free cost-$r_j$ epoch $B_{j, q}$ every point moves by $\le \frac{1}{2} r_j$ regardless of $m_{\mathrm{sw}} = \infty$, so both coordinates stay inside $B_{4 r_j}$ of their epoch start and a static epoch weight $W_{j, q}(z)\in[0, 2]$ has $\int W_{j, q} = 8 c(B_{j, q})$. The exact remaining obstacle is **non-separating pairs**: a pair $(u, v)$ staying at distance $r_j$ on the same side of a jump at $x = 0$, or aligned vertically ($x(u) = x(v)$) under a linear vertical shear $g(x) = c x$, remains inside $B_{6 r_j}(0)$ and accumulates $W_{j, q} = 1$ on all $c/r_j$ epochs without ever crossing scale $r_j$. Overcoming this requires a charging scheme tied to the *actual separation event* (or directional distance crossing), not merely proximity to high-variation regions.

---

## Section 8 — Refined Single-Shear Cutoff, All-Scales $S_V + S_H + R$ Pair-Stretching, and Hellinger Time-Overlap / Hybrid Decomposition Bounds (2026-11-26 19:43 EST)

Section 7 established the first $\Omega(L/K)$ lower bound for $K$-round balanced $S_V + S_H + R$ compositions ($m_{\mathrm{sw}} = \infty$ switches, arbitrary multiscale quarter-turns), but required strict purity of the alternating blocks: sprinkling arbitrarily tiny turns inside $S_r$ or tiny shears inside $R_r$, or replacing $R_r$ by a `sweeping-parallel-bands` module ($S_V + R$ with $e^L$ alternations), broke Corollary 7.2. Here we remove all three fragilities via three new proved results:
- **Lemma 8.1 `[PROVED]` (Refined single-shear cutoff at scale $\varepsilon$):** Truncating the 1D maximal function at scale $\varepsilon$ improves Proposition 5.2 Part 2 to $E_\varepsilon(\mu, f) \le m\log(1 + \frac{8 c}{m}) + 8 c\log^+\min(1 + \frac{m}{8 c}, \frac{m}{8\varepsilon}) \le 8 c\,L$, eliminating the $c\log(1/c)$ blowup as $c \to 0$ and giving an immediate 3-line proof of $A_R = \Omega(\kappa L)$ whenever $A_S \le \kappa/256$ (arbitrary $m_{\mathrm{sw}} = \infty$ switches and $K = \infty$ turns).
- **Theorem 8.2 `[PROVED]` (All-scales pair-stretching for arbitrary $S_V + S_H + R$ compositions):** Combining a pointwise band-crossing decomposition with weighted coarse-frozen moving disks on $\mathbb T^2_\lambda$ and absorbing $\sum m_q$ into the left-hand side via $\log R_b \ge 6$, we prove for every $G \in S_V + S_H + R$ (arbitrary $m_{\mathrm{sw}} = \infty$, $K = \infty$) and every pair measure $\mu$ of mass $m \in (0, 1]$:
  $$
  E_\varepsilon(\mu, G) \ \le\ 48 m + 200 A_R + 40\sqrt{(m + A_{\mathrm{area}})\,A_S\,L},
  $$
  with an anisotropic $u$-parameterized counterpart (8.3) for $S_V + S_H + R_{\mathrm{half}}$ ($A_{\mathrm{qtr}} = 0$). Crucially, unlike a naive unweighted band sum, the $m\sqrt{L}$ term vanishes completely when $A_S \to 0$.
- **Corollary 8.3 `[PROVED]` (Universal Hellinger time-overlap inequality and master hybrid decomposition):**
  1. For *every* partition $F = G_K \circ \cdots \circ G_1 \in S_V + S_H + R$ into $K$ arbitrary blocks (turn areas $a_r$, shear costs $s_r$), mixing at scale $\varepsilon$ forces $\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \le 6\kappa K + 200 A_R + 10\sqrt{2\kappa K L A_S} + 40\sqrt{L}\sum_{r=1}^K \sqrt{a_r s_r}$. This removes both the $\log L$ from Corollary 7.2's $K$-cap (now $K \le L/192$) and its zero-leakage hypothesis, and proves a **quantitative temporal non-separability law**: in any $o(L/\log L)$ composition of cost $M$, every coarse partition into $K \le \min(L/192,\, \frac{\kappa L}{1{,}843{,}200 M})$ blocks must satisfy $\sum_{r=1}^K \sqrt{a_r s_r} > \frac{\kappa\sqrt{L}}{3{,}840}$ (matching the Cauchy–Schwarz upper bound $\sqrt{A_{\mathrm{area}} A_S}$ up to a constant factor when $M = O(\sqrt{L})$).
  2. Combining Lemma 8.1, Theorem 4.1, Theorem 7.1, and Theorem 8.2 yields a single master hybrid inequality (8.5) simultaneously generalizing `refs/turns-and-shears.tex` Theorem 1, Theorem 4.1, and Corollary 7.2: for instance, interleaving up to $P = L^C$ full `sweeping-parallel-bands` modules ($S_V + R$ or $S_H + R$, each with $e^L$ turn-shear alternations) with $K = o(\sqrt{L})$ arbitrary $m_{\mathrm{sw}} = \infty$ 2D shear blocks still forces $M = \Omega(L/\log L)$ for $K \le \log L$ and $M = \Omega(L/K) \gg \sqrt{L}$ for all $K = o(\sqrt{L})$.

---

### 8.1 Refined Single-Shear Bound at Scale $\varepsilon$ [PROVED]

**Lemma 8.1 (Uniform linear-in-$c$ single-shear cutoff).** *Let $f(z) = z + e\,g(k\cdot z)\bmod\mathbb Z^2$ be a rational BV shear ($k\in\mathbb Z^2\setminus\{0\}$ primitive, $e = k^\perp/|k|$) of cost $c := |k|\operatorname{TV}(g) \ge 0$. Let $\varepsilon \in (0, 1/8)$ ($L := \log(1/\varepsilon) > \log 8$) and let $\mu$ be any positive Borel measure on $\mathbb T^2\times\mathbb T^2$ of mass $m := \mu(\mathbb T^2\times\mathbb T^2)\in(0, 1]$ with $\mu_1, \mu_2 \le \mathrm{Leb}$. Then (with $0\log^+\cdot := 0$ when $c = 0$)*
$$
E_\varepsilon(\mu, f)
\ \le\ m\log\!\left(1 + \frac{8 c}{m}\right) + 8 c\log^+\min\!\left(1 + \frac{m}{8 c},\ \frac{m}{8\varepsilon}\right)
\ \le\ 8 c\left(1 + \log^+\frac{m}{8\varepsilon}\right)
\ \le\ 8 c\,L.
\tag{8.1}
$$

*Proof.* If $c = 0$, $f$ is a translation and $E_\varepsilon(\mu, f) = 0$. Assume $c > 0$. Set $s(z) := k\cdot z\bmod 1\in\mathbb T$, $\nu := |k|\,|Dg|$ on $\mathbb T$ ($\nu(\mathbb T) \le c$), and $\varepsilon_* := \min(|k|\varepsilon, 1/2) \in [\varepsilon, 1/2]$. Define the truncated centered maximal function
$$
M_{\ge \varepsilon_*}\nu(x) \ :=\ \sup_{r\in[\varepsilon_*, 1/2]} \frac{\nu\big((x - r, x + r)\big)}{2 r}
$$
(where $(x - 1/2, x + 1/2) := \mathbb T$ of length $1$). Then $M_{\ge \varepsilon_*}\nu(x) \le \frac{c}{2\varepsilon_*} \le \frac{c}{2\varepsilon} =: \lambda_{\max}$ for every $x\in\mathbb T$, and $M_{\ge \varepsilon_*}\nu \le M_{\mathbb T}\nu$ pointwise, where Theorem 4.1 Step 1 gives $|\{x\in\mathbb T : M_{\mathbb T}\nu(x) > \lambda\}| \le \frac{4 c}{\lambda}$ for all $\lambda > 0$.

For $\mu$-a.e. $(z, w)$ (off the countable discontinuity set $\Sigma$ of $g$), put $x_1 := s(z)$, $x_2 := s(w)$, $\delta := d_{\mathbb T}(x_1, x_2) \le |k|\,d(z, w)$, and $\tilde r := \max(\delta, \varepsilon_*) \in [\varepsilon_*, 1/2]$. Since $\varepsilon_* \le |k|\varepsilon$, we have $\tilde r \le |k|\,d_\varepsilon(z, w)$. If $\delta = 0$, $|g(x_1) - g(x_2)| = 0$. If $0 < \delta < 1/2$, letting $\gamma$ be a shortest open arc between $x_1$ and $x_2$, for every $\eta \in (0, 1/2 - \tilde r)$ the open arc $(x_1 - \tilde r - \eta, x_1 + \tilde r + \eta)$ contains $\gamma$, so $|g(x_1) - g(x_2)| \le \frac{1}{|k|}\nu(\gamma) \le \frac{2(\tilde r + \eta)}{|k|} M_{\ge \varepsilon_*}\nu(x_1)$; letting $\eta\downarrow 0$ gives $|g(x_1) - g(x_2)| \le 2 d_\varepsilon(z, w)\,M_{\ge \varepsilon_*}\nu(x_1)$. If $\delta = 1/2$, then $\tilde r = 1/2$ and $|g(x_1) - g(x_2)| \le \frac{1}{|k|}\nu(\mathbb T) \le 2 d_\varepsilon(z, w)\,M_{\ge \varepsilon_*}\nu(x_1)$ directly. Thus $\log^+\frac{d_\varepsilon(fz, fw)}{d_\varepsilon(z, w)} \le \log\big(1 + 2 M_{\ge \varepsilon_*}\nu(s(z))\big)$ for $\mu$-a.e. $(z, w)$.

Since $\tilde\mu_1 := s_\#\mu_1 \le \mathrm{Leb}_{\mathbb T}$ has mass $m$, layer-cake integration over $\lambda\in[0, \lambda_{\max}]$ with $\tilde\mu_1(\{M_{\ge \varepsilon_*}\nu > \lambda\}) \le \min(m, 4 c/\lambda)$ gives:
- *Case 1 ($m \le 8\varepsilon$, so $\lambda_0 := \frac{4 c}{m} \ge \lambda_{\max}$):*
  $$
  E_\varepsilon(\mu, f)
  \ \le\ \int_0^{\lambda_{\max}} \frac{2 m}{1 + 2\lambda}\,d\lambda
  \ =\ m\log\!\left(1 + \frac{c}{\varepsilon}\right)
  \ \le\ m\log\!\left(1 + \frac{8 c}{m}\right)
  \ \le\ 8 c,
  $$
  establishing (8.1) since $\log^+\frac{m}{8\varepsilon} = 0$ and $1 < \log 8 < L$.
- *Case 2 ($m > 8\varepsilon$, so $\lambda_0 := \frac{4 c}{m} < \lambda_{\max}$):* Splitting at $\lambda_0$ yields
  $$
  E_\varepsilon(\mu, f)
  \ \le\ \int_0^{\lambda_0} \frac{2 m}{1 + 2\lambda}\,d\lambda + \int_{\lambda_0}^{\lambda_{\max}} \frac{8 c}{\lambda(1 + 2\lambda)}\,d\lambda
  \ =\ m\log\!\left(1 + \frac{8 c}{m}\right) + 8 c\log\frac{\lambda_{\max}(1 + 2\lambda_0)}{\lambda_0(1 + 2\lambda_{\max})}.
  $$
  Now $\frac{\lambda_{\max}(1 + 2\lambda_0)}{\lambda_0(1 + 2\lambda_{\max})} = \frac{1 + 1/(2\lambda_0)}{1 + 1/(2\lambda_{\max})} < 1 + \frac{1}{2\lambda_0} = 1 + \frac{m}{8 c}$, and simultaneously $\frac{1 + 2\lambda_0}{1 + 2\lambda_{\max}} < 1$ gives $\frac{\lambda_{\max}(1 + 2\lambda_0)}{\lambda_0(1 + 2\lambda_{\max})} < \frac{\lambda_{\max}}{\lambda_0} = \frac{m}{8\varepsilon}$. Combining these with $m\log(1 + 8 c/m) \le 8 c$ and $1 + \log\frac{m}{8\varepsilon} \le 1 + L - \log 8 < L$ proves (8.1). $\square$

---

### 8.2 All-Scales Pair-Stretching for Arbitrary $S_V + S_H + R$ Compositions [PROVED]

**Theorem 8.2 (All-scales weighted pair-stretching for $S_V + S_H + R$).** *Let $G = f_N\circ\cdots\circ f_1$ be any finite composition of vertical BV shears (total cost $c_V$), horizontal BV shears (total cost $c_H$, $A_S := c_V + c_H$), axis-parallel rectangle half-turns, and square quarter-turns (total squared-diameter cost $A_R := \sum D_i^2$, total area $A_{\mathrm{area}} := \sum |\Omega_i| \le \frac{1}{2} A_R$), with arbitrary $m_{\mathrm{sw}} = \infty$ switches and arbitrary $K = \infty$ alternations. Let $\mu$ be any positive Borel measure on $\mathbb T^2\times\mathbb T^2$ of mass $m := \mu(\mathbb T^2\times\mathbb T^2)\in(0, 1]$ with $\mu_1, \mu_2 \le \mathrm{Leb}$, and let $\varepsilon \in (0, 1/16)$ ($L := \log(1/\varepsilon)$). Then:*
1. *(Full $S_V + S_H + R$, including arbitrary multiscale quarter-turns)*
   $$
   E_\varepsilon(\mu, G)
   \ \le\ 48 m + 200 A_R + 40\sqrt{(m + A_{\mathrm{area}})\,A_S\,L}.
   \tag{8.2}
   $$
2. *(Anisotropic half-turn + 2D shear bound, $A_{\mathrm{qtr}} = 0$)* *If $G$ contains no quarter-turns, with $A_{H,\mathrm{half}} := \sum w_i^2$ and $A_{V,\mathrm{half}} := \sum h_i^2$, then for every $u > 0$,*
   $$
   E_\varepsilon(\mu, G)
   \ \le\ m\big(48 + 3|\log u|\big) + 200\left(u A_{H,\mathrm{half}} + \frac{1}{u} A_{V,\mathrm{half}}\right) + 40\sqrt{(m + A_{\mathrm{area}})\left(\frac{c_V}{u} + c_H u\right) L}.
   \tag{8.3}
   $$

*Proof.* We prove (8.3) for any $u > 0$ when $A_{\mathrm{qtr}} = 0$ and for $u = 1$ (where quarter-turns also have $L_k = 1$ and $A_{C, 1} = A_R$) in the general case, which yields both (8.2) and (8.3) simultaneously. Set $\lambda := \sqrt{u}$, $M_\lambda := e^{\frac{1}{2}|\log u|}$, $\varepsilon_\lambda := M_\lambda \varepsilon$, $\rho_{\max} := \frac{1}{16 M_\lambda} < \frac{1}{4 M_\lambda}$, $A_{C,\lambda} := u A_{H,\mathrm{half}} + u^{-1} A_{V,\mathrm{half}}$ (or $A_R$ when $u = 1$), $S_\lambda := c_V/u + c_H u$, and $L_\lambda := \log\frac{\rho_{\max}}{\varepsilon_\lambda} = L - \log 16 - |\log u|$.

**Case 0 ($L_\lambda < 12$).** Then $L < 12 + \log 16 + |\log u| < 15 + |\log u|$, so the trivial bound $E_\varepsilon(\mu, G) \le m L < m(48 + 3|\log u|)$ gives (8.2)–(8.3) immediately.

**Case 1 ($L_\lambda \ge 12$).** For all $z, w \in \mathbb T^2$, $d_{\lambda, \varepsilon_\lambda}(T_\lambda z, T_\lambda w) := \max(d_\lambda(T_\lambda z, T_\lambda w), \varepsilon_\lambda)$ satisfies $M_\lambda^{-1} d_\varepsilon(z, w) \le d_{\lambda, \varepsilon_\lambda}(T_\lambda z, T_\lambda w) \le M_\lambda d_\varepsilon(z, w)$, so
$$
E_\varepsilon(\mu, G) \ \le\ m|\log u| + E_{\lambda, \varepsilon_\lambda}(\mu, G),
\qquad
E_{\lambda, \varepsilon_\lambda}(\mu, G) := \iint \log^+\frac{d_{\lambda, \varepsilon_\lambda}(T_\lambda Gz, T_\lambda Gw)}{d_{\lambda, \varepsilon_\lambda}(T_\lambda z, T_\lambda w)}\,d\mu(z, w).
$$
Notice also that $d_\lambda(T_\lambda Gz, T_\lambda Gw) \le M_\lambda d(Gz, Gw) \le \frac{1}{\sqrt{2}} M_\lambda$, so $d_1 / d_0 < 1/\varepsilon$ and $E_{\lambda, \varepsilon_\lambda}(\mu, G) \le m L < m(L_\lambda + 3 + |\log u|)$.

Fix any integer $Q$ with $1 \le Q \le Q_{\max} := \lfloor L_\lambda / 6 \rfloor$ (noting $Q_{\max} \ge 2$ since $L_\lambda \ge 12$), and set $R_b := \exp(L_\lambda / Q) \ge e^6 > 2$, $\delta_q := \varepsilon_\lambda R_b^{q-1}$, $\rho_q := \varepsilon_\lambda R_b^q$ ($q = 1, \dots, Q$; so $\delta_1 = \varepsilon_\lambda$ and $\rho_Q = \rho_{\max} = \frac{1}{16 M_\lambda}$).

*Step 1 (Pointwise band-crossing and band-occupancy bounds).* Put $d_0 := d_{\lambda, \varepsilon_\lambda}(T_\lambda z, T_\lambda w) \ge \varepsilon_\lambda$, $d_1 := d_{\lambda, \varepsilon_\lambda}(T_\lambda Gz, T_\lambda Gw) \le \frac{1}{\sqrt{2}} M_\lambda$, and
$$
S_\lambda(z, w) \ :=\ \sum_{q=1}^Q \log^+\frac{\rho_q}{\max(d_\lambda(T_\lambda z, T_\lambda w), \delta_q)}\,\mathbf 1_{\{d_\lambda(T_\lambda Gz, T_\lambda Gw) \ge 4\rho_q\}}.
$$
We verify $\log^+\frac{d_1}{d_0} \le 3 + |\log u| + 2\log R_b + S_\lambda(z, w)$ for every $(z, w)$:
- If $d_0 > \delta_Q = \frac{1}{16 M_\lambda R_b}$, then $\frac{d_1}{d_0} < 8\sqrt{2}\,M_\lambda^2 R_b$, so $\log^+\frac{d_1}{d_0} < \log(8\sqrt{2}) + |\log u| + \log R_b < 3 + |\log u| + 2\log R_b$.
- If $d_1 < 4\rho_1 = 4\varepsilon_\lambda R_b$, then $\frac{d_1}{d_0} < 4 R_b$, so $\log^+\frac{d_1}{d_0} < \log 4 + \log R_b < 3 + 2\log R_b$.
- Otherwise $d_0 \le \delta_Q$ and $d_1 \ge 4\rho_1$. Set $q_1 := \min\{q : \delta_q \ge d_0\}$ (so $\delta_{q_1} < R_b d_0$) and $q_2 := \max\{q : 4\rho_q \le d_1\}$. If $q_2 < Q$ then $4\rho_{q_2} > d_1 / R_b$; if $q_2 = Q$ then $4\rho_Q = \frac{1}{4 M_\lambda} \ge \frac{d_1}{2\sqrt{2} M_\lambda^2}$. In both cases $4\rho_{q_2} \ge \frac{d_1}{2\sqrt{2} M_\lambda^2 R_b}$ (using $R_b \ge 2$ and $M_\lambda \ge 1$), whence $\frac{\rho_{q_2}}{\delta_{q_1}} > \frac{d_1}{8\sqrt{2} M_\lambda^2 R_b^2 d_0}$. If $q_2 < q_1$ then $\frac{\rho_{q_2}}{\delta_{q_1}} = R_b^{q_2 - q_1 + 1} \le 1$, so $\log^+\frac{d_1}{d_0} < \log(8\sqrt{2}) + |\log u| + 2\log R_b$. If $q_2 \ge q_1$, then every $q\in\{q_1,\dots,q_2\}$ contributes $\log\frac{\rho_q}{\delta_q} = \log R_b$ to $S_\lambda(z, w)$, giving $S_\lambda(z, w) \ge (q_2 - q_1 + 1)\log R_b = \log\frac{\rho_{q_2}}{\delta_{q_1}} > \log\frac{d_1}{d_0} - \log(8\sqrt{2}) - |\log u| - 2\log R_b$.

Now for each $q = 1, \dots, Q$, define $\mu_q := \mu\llcorner\{d_\lambda(T_\lambda Gz, T_\lambda Gw) \ge 4\rho_q \text{ and } d_\lambda(T_\lambda z, T_\lambda w) < \rho_q\}$ with mass $m_q := \mu_q(\mathbb T^2\times\mathbb T^2)$. Notice that pairs outside $\operatorname{supp}(\mu_q)$ contribute $0$ to the $q$-th term of $S_\lambda$. Moreover, every $(z, w) \in \operatorname{supp}(\mu_q)$ satisfies $d_0 < \rho_q \le \frac{1}{4} d_1$: if $q_{\min} \le q_{\max}$ are the least and greatest such indices for a given $(z, w)$, then $R_b^{q_{\max} - q_{\min}} < \frac{d_1}{4 d_0}$, so $\#\{q : (z, w)\in\operatorname{supp}(\mu_q)\} \le 1 + \frac{\log^+(d_1/d_0)}{\log R_b}$. Integrating against $d\mu$ gives
$$
\sum_{q=1}^Q m_q \ \le\ m + \frac{E_{\lambda, \varepsilon_\lambda}(\mu, G)}{\log R_b}.
$$

*Step 2 (Weighted single-band moving disks with turns on $\mathbb T^2_\lambda$).* Assume first all shears are smooth. For each $q = 1, \dots, Q$, push $\mu_q$ forward to $\tilde\mu_q := (G\times G)_\#\mu_q$ (mass $m_q$, marginals $f_1, f_2 \le 1$ of integral $m_q$, supported on $\{d_\lambda(T_\lambda z', T_\lambda w') \ge 4\rho_q\}$) and apply the weighted coarse-frozen moving-disk construction on $\mathbb T^2_\lambda$ at scale $(\rho_q, \delta_q)$ to $G^{-1}$ (which has identical costs $c_V, c_H, A_{C,\lambda}, A_{\mathrm{area}}$): namely, for $i = 1, 2$ let $\Phi_k^{(i)}(c) := \int_{B_{\rho_q}^{d_\lambda}(c)} f_i(T_\lambda^{-1} u)\log\frac{\rho_q}{\max(d_\lambda(\widetilde G_k^{-1}(u), D_k(c)^c), \delta_q)}\,du$, pushing $D_k(c)$ forward on shears and coarse turns ($D_{k,\lambda} \ge \rho_q$) and freezing $D_k(c) = D_{k-1}(c)$ on fine turns ($D_{k,\lambda} < \rho_q$). At $k = 0$, $\frac{1}{\pi\rho_q^2}\int \Phi_0^{(i)}(c)\,dc \le \frac{3}{2} m_q$. At every shear, coarse turn (noting $L_k = 1$), or fine turn step, the pointwise increment $(g_k - g_{k-1})^+$ is bounded by a nonnegative expression (zero where $\widetilde G_{k-1}^{-1}(u) \notin D_{k-1}(c)$ on pushforward steps, and zero off $\Omega_k$ on freeze steps), so bounding $f_i \le 1$ recovers the exact unweighted Lemma 6.1 (6.1) step bounds while keeping the initial energy at $3 m_q$. Two-disk disjointness (preserved by both pushforward and freeze steps) and mollification to discrete BV shears (as in Theorem 6.4) therefore yield, for every $q = 1, \dots, Q$,
$$
\iint \log^+\frac{\rho_q}{\max(d_\lambda(T_\lambda z, T_\lambda w), \delta_q)}\,d\mu_q
\ \le\ 3 m_q + 22 S_\lambda
+ 24\sum_{D_{k,\lambda} \ge \rho_q} D_{k,\lambda}\rho_q\!\left(1 + \log\frac{D_{k,\lambda}}{\rho_q}\right)
+ 2\sum_{D_{k,\lambda} < \rho_q} |\Omega_k|\log\!\left(1 + \frac{D_{k,\lambda}}{\delta_q}\right).
$$
Summing over $q = 1, \dots, Q$ (with $R_b \ge e^6 > 2$, bounding the coarse, tiny, and in-band turn sums by $90 A_{C,\lambda} + 2 A_{\mathrm{area}}\frac{L_\lambda}{Q}$ verbatim as in Theorem 6.3, and using $\sum_{q=1}^Q 3 m_q \le 3 m + \frac{3}{\log R_b} E_{\lambda, \varepsilon_\lambda}(\mu, G) \le 3 m + \frac{1}{2} E_{\lambda, \varepsilon_\lambda}(\mu, G)$) and adding $m(3 + |\log u| + 2 L_\lambda / Q)$ from Step 1 gives
$$
E_{\lambda, \varepsilon_\lambda}(\mu, G)
\ \le\ m(6 + |\log u|) + \frac{1}{2} E_{\lambda, \varepsilon_\lambda}(\mu, G) + 90 A_{C,\lambda} + 2(m + A_{\mathrm{area}})\frac{L_\lambda}{Q} + 22 Q S_\lambda.
$$
Subtracting $\frac{1}{2} E_{\lambda, \varepsilon_\lambda}(\mu, G)$ and doubling yields, for every integer $Q \in [1, Q_{\max}]$,
$$
E_{\lambda, \varepsilon_\lambda}(\mu, G)
\ \le\ m(12 + 2|\log u|) + 180 A_{C,\lambda} + A\frac{L_\lambda}{Q} + B Q,
\qquad A := 4(m + A_{\mathrm{area}}),\quad B := 44 S_\lambda.
$$

*Step 3 (Optimization over $Q \in [1, Q_{\max}]$).* Since $Q_{\max} = \lfloor L_\lambda / 6 \rfloor \ge 2$, we have $L_\lambda < 6(Q_{\max} + 1) \le 9 Q_{\max}$, so $\frac{L_\lambda}{Q_{\max}} < 9$, whence $A\frac{L_\lambda}{Q_{\max}} < 36 m + 36 A_{\mathrm{area}} \le 36 m + 18 A_{C,\lambda}$ (using $A_{\mathrm{area}} \le \frac{1}{2} A_{C,\lambda}$). Consider four exhaustive cases:
- *Case A ($B = 0$):* Taking $Q = Q_{\max}$ gives $E_{\lambda, \varepsilon_\lambda} \le m(48 + 2|\log u|) + 198 A_{C,\lambda}$.
- *Case B ($B > 0$ and $\sqrt{A L_\lambda / B} \ge Q_{\max}$):* Taking $Q = Q_{\max}$ gives $A\frac{L_\lambda}{Q_{\max}} + B Q_{\max} < 36 m + 18 A_{C,\lambda} + \sqrt{A B L_\lambda}$, hence $E_{\lambda, \varepsilon_\lambda} \le m(48 + 2|\log u|) + 198 A_{C,\lambda} + \sqrt{A B L_\lambda}$.
- *Case C ($B > 0$ and $1 \le t := \sqrt{A L_\lambda / B} < Q_{\max}$):* Taking $Q := \lceil t \rceil \in [1, Q_{\max}]$ gives $A L_\lambda / Q \le \sqrt{A B L_\lambda}$ and $B Q < B(t + 1) \le 2 B t = 2\sqrt{A B L_\lambda}$, hence $E_{\lambda, \varepsilon_\lambda} \le m(12 + 2|\log u|) + 180 A_{C,\lambda} + 3\sqrt{A B L_\lambda}$.
- *Case D ($B > A L_\lambda$):* Then $B > 4 m L_\lambda$, so the trivial bound gives $E_{\lambda, \varepsilon_\lambda} < m(3 + |\log u|) + m L_\lambda < m(3 + |\log u|) + \frac{1}{2}\sqrt{4 m L_\lambda B} < m(3 + |\log u|) + \sqrt{A B L_\lambda}$.

Since $3\sqrt{A B L_\lambda} = 12\sqrt{11}\sqrt{(m + A_{\mathrm{area}}) S_\lambda L_\lambda} < 40\sqrt{(m + A_{\mathrm{area}}) S_\lambda L}$ and $198 < 200$, adding $m|\log u|$ proves both (8.2) (at $u = 1$) and (8.3). $\square$

---

### 8.3 Hellinger Time-Overlap Inequality and Master Hybrid Decomposition [PROVED]

**Corollary 8.3 (Temporal non-separability and master hybrid decomposition in full $S_V + S_H + R$).** *Let $\kappa\in(0, 1/2)$, $0\le\eta\le\kappa/8$, $\varepsilon\in(0, (\kappa/16)^2)$ ($L := \log(1/\varepsilon)$), and let $F = f_N\circ\cdots\circ f_1\in S_V + S_H + R$ satisfy $|F(A_1)\triangle E|\le\eta$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon$.*
1. *(Universal Hellinger time-overlap inequality)* *For every partition $F = G_K\circ\cdots\circ G_1$ into $K \ge 1$ consecutive blocks with turn costs $A_{R, r}$, turn areas $a_r := A_{\mathrm{area}}(G_r)$, and shear costs $s_r := c_V(G_r) + c_H(G_r)$,*
   $$
   \frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon}
   \ \le\ 6\kappa K + 200 A_R + 10\sqrt{2\kappa K L A_S} + 40\sqrt{L}\sum_{r=1}^K \sqrt{a_r\,s_r}.
   \tag{8.4}
   $$
   *Consequently, for every $K \le \frac{L}{192}$, at least one of the following holds: $A_R > \frac{\kappa L}{19{,}200}$, or $A_S > \frac{\kappa L}{1{,}843{,}200\, K}$, or $\sum_{r=1}^K \sqrt{a_r\,s_r} > \frac{\kappa\sqrt{L}}{3{,}840}$. In particular, any composition of cost $M = A_R + A_S = o(L/\log L)$ must satisfy $\sum_{r=1}^K \sqrt{a_r\,s_r} > \frac{\kappa\sqrt{L}}{3{,}840}$ across every partition into $K \le \min\big(\frac{L}{192},\, \frac{\kappa L}{1{,}843{,}200\,M}\big)$ consecutive blocks.*
2. *(Master hybrid decomposition)* *For every partition $F = B_M\circ\cdots\circ B_1$ into four arbitrary block classes — $P$ single-direction turn-and-shear blocks ($j\in\mathcal P$, each $B_j\in(S_V + R)\cup(S_H + R)$), turn-plus-tiny-shear blocks ($j\in\mathcal T$), $K_1$ pure 2D shear blocks ($j\in\mathcal S_{\mathrm{pure}}$), and $K_2$ mixed 2D shear-and-turn blocks ($j\in\mathcal S_{\mathrm{mix}}$) —*
   $$
   \begin{aligned}
   \frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon}
   \ \le\ & 6 A_R(\mathcal P\cup\mathcal T) + 200 A_R(\mathcal S_{\mathrm{mix}}) + 8 A_S(\mathcal T)\,L \\
   & +\ 32 A_S(\mathcal P)\left(1 + \log\!\left(1 + \frac{P}{A_S(\mathcal P)}\right)\right) + 2 A_{\mathrm{area}}(\mathcal P)\left(1 + \log\!\left(1 + \frac{4(1 + 3 L) A_S(\mathcal P)}{A_{\mathrm{area}}(\mathcal P)}\right)\right) \\
   & +\ \frac{\kappa}{8} K_1\left(51 + \log\!\left(1 + \frac{16 L A_S(\mathcal S_{\mathrm{pure}})}{\kappa K_1}\right)\right) + 6\sqrt{2\kappa K_1 L}\,\big(c_V(\mathcal S_{\mathrm{pure}})\,c_H(\mathcal S_{\mathrm{pure}})\big)^{1/4} \\
   & +\ 6\kappa K_2 + 10\sqrt{2\kappa K_2 L A_S(\mathcal S_{\mathrm{mix}})} + 40\sqrt{L}\sum_{j\in\mathcal S_{\mathrm{mix}}} \sqrt{a_j\,s_j}.
   \end{aligned}
   \tag{8.5}
   $$
   *(with $0\log(1 + \cdot/0) := 0$ whenever a class is empty).*

*Proof.* As in Corollary 7.2, take the rescaled scale-$\varepsilon$ matching $\tilde\pi$ of exact mass $m = \kappa/8$ with $\tilde\pi_1, \tilde\pi_2 \le \mathrm{Leb}$, so $\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \le E_\varepsilon(\tilde\pi, F^{-1})$. Since $\varepsilon < (\kappa/16)^2 < 1/1024 < 1/16$, subadditivity of $E_\varepsilon$ across the blocks of $F^{-1}$ applies.

For (8.4), apply Theorem 8.2 (8.2) with $m = \kappa/8$ to each inverse block $G_r^{-1}$, giving $48 m K = 6\kappa K$, $200\sum A_{R, r} = 200 A_R$, and (via $\sqrt{\kappa/8 + a_r} \le \sqrt{\kappa/8} + \sqrt{a_r}$ and Cauchy–Schwarz $\sum_{r=1}^K \sqrt{s_r} \le \sqrt{K A_S}$)
$$
40\sum_{r=1}^K \sqrt{\left(\frac{\kappa}{8} + a_r\right) s_r L}
\ \le\ 10\sqrt{2\kappa K L A_S} + 40\sqrt{L}\sum_{r=1}^K \sqrt{a_r\,s_r},
$$
proving (8.4). For $\varepsilon < (\kappa/16)^2$ we have $\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} > \frac{\kappa}{16} L$; when $K \le L/192$, $6\kappa K \le \frac{\kappa}{32} L$, so the sum of the remaining three terms exceeds $\frac{\kappa}{32} L$ and at least one exceeds $\frac{\kappa}{96} L$, yielding the three alternatives ($200\cdot 96 = 19{,}200$, $200\cdot 96^2 = 1{,}843{,}200$, $40\cdot 96 = 3{,}840$).

For (8.5), bound each block $B_j^{-1}$ according to its class:
- For $j \in \mathcal P$: in Theorem 2.3 Step 2 and Theorem 4.1 Step 2, the pointwise upper bound $\sum_{r\in\Lambda(z)\cup\Lambda(w)}\log^+\frac{d_\varepsilon(z_r, w_r)}{d_\varepsilon(z_{r-1}, w_{r-1})} + \Theta_0(z) + \Theta_+(z) + \Theta_0(w) + \Theta_+(w)$ on $\log\frac{d_\varepsilon(B_j^{-1} z, B_j^{-1} w)}{d_\varepsilon(z, w)}$ is pointwise nonnegative, hence also bounds $\log^+\frac{d_\varepsilon(B_j^{-1} z, B_j^{-1} w)}{d_\varepsilon(z, w)}$. Integrating against $\mu_j$ (whose marginals are $\le \mathrm{Leb}$), using the $6 D_i^2$ crossing-pair bound of Corollary 7.2 for each turn in $B_j$, and summing over $j \in \mathcal P$ via Jensen as in Theorem 4.1 Step 3 produces the $\mathcal P$-terms of (8.5).
- For $j \in \mathcal T$: telescope step by step, charging each turn by $6 D_i^2$ (Corollary 7.2) and each shear by $8 c_k L$ (Lemma 8.1).
- For $j \in \mathcal S_{\mathrm{pure}}$: apply Theorem 7.1 (7.1) with $m = \kappa/8$ and sum via Jensen and $(2, 4, 4)$-Hölder exactly as in Corollary 7.2.
- For $j \in \mathcal S_{\mathrm{mix}}$: apply Theorem 8.2 (8.2) with $m = \kappa/8$ and sum via (8.4).

Adding the four class sums yields (8.5). $\square$

---

### 8.4 Numerical Verification of Section 8 [NUMERICAL]

All checks were executed in `scripts/verify_sec8.c` (`clang -O2 -Wall -Wextra -lm`):
1. **Lemma 8.1 (`Test 1`):** Across $50{,}000$ random $(m, \varepsilon, c)$ tuples spanning $c\in[10^{-16}, 10^4]$ (from $c \ll \varepsilon$ to $c \gg 1$): `0` violations of all three inequalities in (8.1), $\max\text{exact}/\mathrm{bnd}_1 = 1.000000$, $\max\text{exact}/(8 c L) = 0.958192$. Direct $200{,}000$-panel log-spaced quadrature on the $45^\circ$-tilted measure ($\varepsilon = 10^{-6}, m = 1/4$) under tiny jump shears $c\in\{10^{-10}, 10^{-7}, 10^{-4}, 10^{-1}\}$ gave $E / \mathrm{bnd}_1 \in [0.03518, 0.16243]$ and $E / (8 c L) \in [0.00847, 0.02894]$.
2. **Theorem 8.2 (`Test 2`):** Across $100{,}000$ random $(u, \varepsilon, Q, d_0, d_1)$ tuples: `0` violations of the pointwise band-crossing inequality and `0` violations of the $m_q$ band-occupancy bound. Across $50{,}000$ random parameter tuples for the $Q$-optimization in (8.2)–(8.3): `0` violations, $\max\text{best}/\mathrm{rhs} = 0.670787$, and $12\sqrt{11} = 39.799497 < 40$.
3. **Corollary 8.3 (`Test 3`):** Across $50{,}000$ random $K$-partitions ($L\in[200, 10^5]$, $K\le L/192$): `0` violations of the Hellinger split ($\max\text{ratio} = 1.000000$) and `0` violations of the 3-way disjunction across $49{,}812$ active trials.


---

## 9. Multi-Scale Whitney Disk Packings and Sharp Smooth Jacobian Bounds (2026-11-26 20:04 EST)

This section establishes two structural results toward Conjecture M' and the unconditional lower bound in $S_V + S_H + R$:
1. **Theorem 9.1 (`[PROVED]`):** Removes the $\sqrt{L}$ factor of Theorem 7.1 completely for arbitrary pure $S_V + S_H$ ($m_{\mathrm{sw}} = \infty$) whenever pairs are evaluated at a $\frac{1}{8}$-Lipschitz spatial scale field $\rho : \mathbb T^2 \to [0, 1/4]$ (e.g. $\rho(z) = \frac{1}{8}\operatorname{dist}(z, K)$ for any closed interface, curve, or fractal $K$, even when the scale spread $M_1(\pi)$ in Theorem 7.1(2) is $\Theta(L)$). The proof replaces the single-radius family $\{B_\rho(c)\}$ by **8 pairwise-disjoint multi-scale Whitney disk packings** on the rescaled torus $\mathbb T^2_\lambda$ ($\lambda = 2^n$, $u = 4^n$) and applies Cooperman's unweighted open-set shear bound directly to each color class without averaging over centers.
2. **Theorem 9.2 (`[PROVED]`):** Establishes sharp $L^1$ and $L^2$ smooth Jacobian bounds:
   - *(Part 1, full $S_V + S_H + R$, $K = \infty$, $m_{\mathrm{sw}} = \infty$):* For any composition of $C^1$ shears and arbitrary rectangle half-turns / square quarter-turns, $\int_{\mathbb T^2}\log\|DF(z)\|_{\mathrm{op}}\,dz \le \frac{1}{2}(c_V + c_H)$ (sharp to first order as $c_V + c_H \to 0$). Thus every $o(L)$ mixing mechanism in $S_V + S_H + R$ must rely on cutting/jumps rather than smooth interior stretching.
   - *(Part 2, pure $C^1$ $S_V + S_H$, $m_{\mathrm{sw}} = \infty$):* Pointwise anisotropic bound $\log\|DF(z)\|_{\mathrm{op}} \le 1 + \sqrt{A(z) B(z)} + \log(1 + \max(A(z), B(z)))$ (coefficient $1$ on $\sqrt{c_V c_H}$ matched to within $3.8\%$ by $C^1$ torus automorphisms and attained exactly for piecewise-smooth shears under the absolutely continuous slope convention).
   - *(Part 3, exact 3-switch $L^2$-Jacobian and Infinitesimal Conjecture M'):* For $F = V_2\circ H_1\circ V_1$ or $H_2\circ V_1\circ H_1$, the exact identity $\int_{\mathbb T^2} A(z) B(z)\,dz = c_V c_H$ yields $\int_{\mathbb T^2}(\log\|DF\|_{\mathrm{op}})^2\,dz \le 3 + 3 c_V c_H + 3(c_V + c_H)$ and, for every measurable $E_0 \subset \mathbb T^2$ of area $m \in (0, 1]$, $\int_{E_0}\log\|DF\|_{\mathrm{op}}\,dz \le m\big(1 + \log(1 + \frac{c_V + c_H}{m})\big) + \sqrt{m\, c_V c_H}$.
3. **§9.4 (`[HEURISTIC]`):** Records the **Unit-Cost / $\theta$-Gain Reduction** — showing that improving Theorem 8.2's single-band shear charge from $22 A_S$ to $C m_q^\theta A_S + C m_q\log(1 + A_S/m_q)$ for *any* $\theta \in (0, 1/2]$ immediately yields an unconditional lower bound $M \gtrsim L^{\frac{1}{2-\theta}}$ for full balanced $S_V + S_H + R$ (reaching $L^{2/3}$ at $\theta = 1/2$ via the scale-invariant $L^2$ Cooperman energy) — together with two explicit counterexamples showing why instantaneous time derivatives cannot prove the $L^2$ bounds.

---

### 9.1 All-Scales $\sqrt{L}$-Free Pair-Stretching on Whitney-Lipschitz Scale Fields [PROVED]

**Theorem 9.1 (Multi-scale Whitney disk packing bound for arbitrary pure $S_V + S_H$).** *Let $F = f_N \circ \cdots \circ f_1 \in S_V + S_H$ be any finite composition of vertical and horizontal BV shears ($m_{\mathrm{sw}} = \infty$) with total costs $c_V, c_H \ge 0$, and let $c_{\max} := \max(c_V, c_H)$. Let $\rho : \mathbb T^2 \to [0, 1/4]$ be $\frac{1}{8}$-Lipschitz (i.e. $|\rho(z) - \rho(w)| \le \frac{1}{8} d(z, w)$ for all $z, w \in \mathbb T^2$), let $\varepsilon > 0$, and let $\pi$ be any finite nonnegative measure on $\mathbb T^2 \times \mathbb T^2$ of total mass $m \in (0, 1]$ with marginals $\pi_1, \pi_2 \le \mathrm{Leb}$. Then:*
1. *(Forward Whitney pair-stretching, completely independent of $\varepsilon$ and $L$)*
   $$
   \iint_{\{d(z, w) \ge \rho(z)\}} \log^+\frac{\rho(z)}{\max(d(Fz, Fw),\, \varepsilon)}\,d\pi(z, w)
   \ \le\ m\left(227 + \log\!\left(1 + \frac{c_{\max}}{m}\right)\right) + 220\sqrt{c_V\, c_H}.
   \tag{9.1}
   $$
2. *(Inverted Whitney shell bound)*
   $$
   \iint_{\{\rho(Fz) \le d(Fz, Fw) < 2\rho(Fz)\}} \log^+\frac{d(Fz, Fw)}{\max(d(z, w),\, \varepsilon)}\,d\pi(z, w)
   \ \le\ m\left(228 + \log\!\left(1 + \frac{c_{\max}}{m}\right)\right) + 220\sqrt{c_V\, c_H}.
   \tag{9.2}
   $$

*Proof.* If $\varepsilon \ge 1/4$, then $\rho(z) \le 1/4 \le \varepsilon$ everywhere, so the left-hand side of (9.1) vanishes identically. Assume henceforth that $\varepsilon \in (0, 1/4)$.

**Step 1 (Smooth approximation reduction).** Suppose first that every shear $f_k$ is smooth ($C^\infty(\mathbb T)$), so $F$ is a smooth area-preserving diffeomorphism of $\mathbb T^2$ generated by a piecewise-smooth shear velocity field $b(t, \cdot)$ on $t \in [0, 1]$ with vertical and horizontal costs $c_V, c_H$.

Fix an integer $n \in \mathbb Z$ (to be chosen in Step 4), set $\lambda := 2^n$, $u := \lambda^2 = 4^n$, $M_\lambda := \max(\lambda, \lambda^{-1}) = 2^{|n|}$, and consider the area-preserving rescaling $T_\lambda(x, y) = (\lambda x, \lambda^{-1} y) : \mathbb T^2 \to \mathbb T^2_\lambda = (\mathbb R/\lambda\mathbb Z) \times (\mathbb R/\lambda^{-1}\mathbb Z)$ of Lemma 6.1. Let $F_\lambda := T_\lambda \circ F \circ T_\lambda^{-1}$ (with flow $X_t$ and rescaled shear costs $c_V / u$ and $c_H u$ on $\mathbb T^2_\lambda$), and define the rescaled scale field on $\mathbb T^2_\lambda$:
$$
\rho_\lambda(X) := \frac{\max(\rho(T_\lambda^{-1} X),\, \varepsilon)}{M_\lambda} \in \left[\frac{\varepsilon}{M_\lambda},\, \frac{1}{4 M_\lambda}\right].
$$
Since $d(T_\lambda^{-1} X, T_\lambda^{-1} Y) \le M_\lambda\, d_\lambda(X, Y)$ and $\rho$ is $\frac{1}{8}$-Lipschitz on $\mathbb T^2$, the map $\rho_\lambda$ is $\frac{1}{8}$-Lipschitz on $\mathbb T^2_\lambda$: $|\rho_\lambda(X) - \rho_\lambda(Y)| \le \frac{1}{8} d_\lambda(X, Y)$.

**Step 2 (8-color Whitney disk packing on $\mathbb T^2_\lambda$).** Set $k_0 := |n| + 2$ and $s_0 := 2^{-k_0} = \frac{1}{4 M_\lambda}$. Notice that both periods of $\mathbb T^2_\lambda$ are positive multiples of $4 s_0$:
$$
N_{x, 0} := \frac{\lambda}{s_0} = 2^{n + |n| + 2} \ge 4, \qquad N_{y, 0} := \frac{\lambda^{-1}}{s_0} = 2^{|n| - n + 2} \ge 4,
$$
and for every $k \ge k_0$, the level-$k$ dyadic grid of half-open squares $Q = [i_x 2^{-k}, (i_x + 1)2^{-k}) \times [i_y 2^{-k}, (i_y + 1)2^{-k})$ ($0 \le i_x < N_{x, k}$, $0 \le i_y < N_{y, k}$) has even dimensions $N_{x, k}, N_{y, k} \ge 4$.

Construct a finite dyadic partition $\mathcal W$ of $\mathbb T^2_\lambda$ recursively starting from the level-$k_0$ grid: stop at a square $Q$ of side $s_Q = 2^{-k}$ if and only if
$$
4\sqrt{2}\, s_Q \ \le\ \inf_Q \rho_\lambda,
$$
and otherwise subdivide $Q$ into its four dyadic children of side $2^{-k-1}$. Because $\sup \rho_\lambda \le \frac{1}{4 M_\lambda} < \frac{\sqrt{2}}{M_\lambda} = 4\sqrt{2}\, s_0$, no level-$k_0$ square stops; every $Q \in \mathcal W$ has side $s_Q \le \frac{1}{8 M_\lambda}$ and a dyadic parent $Q^*$ (side $2 s_Q$) failing the stopping criterion. Because $\inf \rho_\lambda \ge \frac{\varepsilon}{M_\lambda} > 0$, the recursion terminates at a finite level, producing a finite partition $\mathcal W$ of $\mathbb T^2_\lambda$.

For each $Q \in \mathcal W$, let $c_Q$ be its center and $r_Q := \frac{3}{4} s_Q$. Then for every $X \in Q$:
1. *Radius comparison:* $4\sqrt{2}\, s_Q \le \rho_\lambda(X)$ gives $r_Q = \frac{3}{4} s_Q \le \frac{3}{16\sqrt{2}}\rho_\lambda(X) < \frac{1}{7}\rho_\lambda(X)$, and also $r_Q \le \frac{3}{32 M_\lambda} < \frac{1}{4 M_\lambda}$. On the other hand, since $Q^*$ did not stop, there exists $Y \in \overline{Q^*}$ with $\rho_\lambda(Y) \le 8\sqrt{2}\, s_Q$; since $d_\lambda(X, Y) \le \operatorname{diam}_\lambda(Q^*) = 2\sqrt{2}\, s_Q$ and $\rho_\lambda$ is $\frac{1}{8}$-Lipschitz,
   $$
   \rho_\lambda(X) \ \le\ \rho_\lambda(Y) + \frac{1}{8}\cdot 2\sqrt{2}\, s_Q \ \le\ \frac{33\sqrt{2}}{4}\, s_Q \ =\ 11\sqrt{2}\, r_Q \ <\ 16\, r_Q.
   $$
   Hence $\frac{1}{16}\rho_\lambda(X) < r_Q < \frac{1}{7}\rho_\lambda(X)$ for every $X \in Q$.
2. *Boundary clearance:* Since $d_\lambda(X, c_Q) \le \frac{\sqrt{2}}{2} s_Q$ for all $X \in Q$, we have $Q \subset B_{r_Q}(c_Q)$ (embedded isometrically in $\mathbb T^2_\lambda$ since $r_Q < \frac{1}{4 M_\lambda}$) with
   $$
   \operatorname{dist}_\lambda\big(X,\, B_{r_Q}(c_Q)^c\big) \ =\ r_Q - d_\lambda(X, c_Q) \ \ge\ \left(\frac{3}{4} - \frac{\sqrt{2}}{2}\right) s_Q \ =\ \frac{3 - 2\sqrt{2}}{3}\, r_Q \ >\ \frac{1}{18}\, r_Q.
   $$
3. *Strict disjointness within each of $8$ color classes:* Partition $\mathcal W = \bigsqcup_{\gamma=1}^8 \mathcal W_\gamma$ according to the triple $(k \bmod 2,\, i_x \bmod 2,\, i_y \bmod 2)$. Take any two distinct squares $Q, Q' \in \mathcal W_\gamma$ of levels $k, k'$.
   - If $k = k'$ ($s_Q = s_{Q'} = s$): since $N_{x, k}, N_{y, k} \ge 8$ are even and $(i_x, i_y) \equiv (i'_x, i'_y) \pmod 2$ with $(i_x, i_y) \ne (i'_x, i'_y)$, at least one coordinate index differs by at least $2$ modulo $N_{x, k}$ or $N_{y, k}$, so $d_\lambda(c_Q, c_{Q'}) \ge 2 s > \frac{3}{2} s = r_Q + r_{Q'}$.
   - If $k' \ne k$, assume without loss of generality $k' > k$: since $k' \equiv k \pmod 2$, we have $k' \ge k + 2$ and $s_{Q'} \le \frac{1}{4} s_Q$. Pick $X \in \overline{Q}$ and $Y \in \overline{Q'}$ attaining $d_\lambda(\overline{Q}, \overline{Q'})$. Then $\rho_\lambda(X) \ge 4\sqrt{2}\, s_Q$ while $\rho_\lambda(Y) \le \frac{33\sqrt{2}}{4} s_{Q'} \le \frac{33\sqrt{2}}{16} s_Q$, so $\frac{1}{8}$-Lipschitzness yields
     $$
     d_\lambda(\overline{Q}, \overline{Q'}) \ =\ d_\lambda(X, Y) \ \ge\ 8\big(\rho_\lambda(X) - \rho_\lambda(Y)\big) \ \ge\ \frac{31\sqrt{2}}{2}\, s_Q \ >\ 21\, s_Q.
     $$
     Every point of $B_{r_Q}(c_Q)$ lies within distance $r_Q = \frac{3}{4} s_Q$ of $\overline{Q}$, and every point of $B_{r_{Q'}}(c_{Q'})$ lies within $r_{Q'} \le \frac{3}{16} s_Q$ of $\overline{Q'}$, so $d_\lambda(B_{r_Q}(c_Q), B_{r_{Q'}}(c_{Q'})) > (21 - \frac{15}{16}) s_Q > 20 s_Q > 0$.

   Thus for each $\gamma \in \{1, \dots, 8\}$, $D_0^{(\gamma)} := \bigsqcup_{Q \in \mathcal W_\gamma} B_{r_Q}(c_Q)$ is a finite disjoint union of open disks in $\mathbb T^2_\lambda$.

**Step 3 (Unweighted Cooperman shear energy on each color class).** For each $\gamma \in \{1, \dots, 8\}$ and $t \in [0, 1]$, set $D_t^{(\gamma)} := X_t(D_0^{(\gamma)})$ and $r^{(\gamma)}(t, Z) := \operatorname{dist}_\lambda(Z, (D_t^{(\gamma)})^c)$ for $Z \in D_t^{(\gamma)}$. Since $X_t$ is an area-preserving diffeomorphism, the connected components of $D_t^{(\gamma)}$ are the disjoint open sets $\{X_t(B_{r_Q}(c_Q))\}_{Q \in \mathcal W_\gamma}$, each of area $\pi r_Q^2 \le \pi(\frac{3}{32 M_\lambda})^2$. Any open torus ball of radius $R < \frac{1}{2 M_\lambda}$ contained in $D_t^{(\gamma)}$ is connected, hence lies inside a single component $X_t(B_{r_Q}(c_Q))$ and has area $\pi R^2 \le \pi r_Q^2$; therefore
$$
r^{(\gamma)}(t, Z) \ \le\ r_Q \ \le\ \frac{3}{32 M_\lambda} \ <\ \frac{1}{4 M_\lambda} \qquad \forall\, Z \in X_t(B_{r_Q}(c_Q)),\ \forall\, t \in [0, 1].
$$
In particular, $\log\frac{r_Q}{r^{(\gamma)}(t, X_t(X))} \ge 0$ everywhere on $B_{r_Q}(c_Q)$, and every open ball $B_{r^{(\gamma)}(t, Z)}(Z) \subset D_t^{(\gamma)}$ embeds isometrically in $\mathbb T^2_\lambda$.

Let $f \in [0, 1]$ be the density of $(T_\lambda)_\# \pi_1 \le \mathrm{Leb}_{\mathbb T^2_\lambda}$ ($\int_{\mathbb T^2_\lambda} f = m$), and decompose $f = \sum_{\gamma=1}^8 f_\gamma$ with $f_\gamma := f\,\mathbf 1_{\bigcup_{Q \in \mathcal W_\gamma} Q}$. For each $\gamma \in \{1, \dots, 8\}$, define
$$
\mathcal E_\gamma(t) := \int_{D_0^{(\gamma)}} f_\gamma(X)\,\log\frac{r_{Q(X)}}{r^{(\gamma)}(t, X_t(X))}\,dX,
$$
where $Q(X) \in \mathcal W_\gamma$ is the unique square with $X \in B_{r_{Q(X)}}(c_{Q(X)})$. At $t = 0$, every $X \in \operatorname{supp}(f_\gamma)$ lies in $Q(X)$ and satisfies $r^{(\gamma)}(0, X) = \operatorname{dist}_\lambda(X, B_{r_{Q(X)}}(c_{Q(X)})^c) > \frac{1}{18} r_{Q(X)}$ (because $\partial B_{r_Q}(c_Q) \subset (D_0^{(\gamma)})^c$ by disjointness of the open balls), so
$$
\sum_{\gamma=1}^8 \mathcal E_\gamma(0) \ \le\ (\log 18)\sum_{\gamma=1}^8 \int_{D_0^{(\gamma)}} f_\gamma(X)\,dX \ =\ m\log 18.
$$
Since $r_{Q(X)}$ is constant in $t$ and $t \mapsto \log r^{(\gamma)}(t, X_t(X))$ is uniformly Lipschitz on $[0, 1]$ for every $X \in D_0^{(\gamma)}$, integrating the derivative in $t$, bounding $f_\gamma \le 1$, changing variables $Z = X_t(X)$, and applying Cooperman's slice estimate on $\mathbb T^2_\lambda$ (Lemma 6.1 and `refs/neon-notes.md` Theorem 3.5 Case A, which uses only $r^{(\gamma)}(t, Z) < \frac{1}{4 M_\lambda}$ and bounds the integral over $D_t^{(\gamma)} \subset \mathbb T^2_\lambda$ directly by $11$ times the shear cost, with no center-averaging needed) gives
$$
\mathcal E_\gamma(1) - \mathcal E_\gamma(0)
\ \le\ \int_0^1 \int_{D_t^{(\gamma)}} \left|\frac{(b_\lambda(t, p) - b_\lambda(t, Z))\cdot(p - Z)}{r^{(\gamma)}(t, Z)^2}\right| dZ\,dt
\ \le\ 11\left(\frac{c_V}{u} + c_H u\right).
$$
Summing over $\gamma = 1, \dots, 8$ gives
$$
\sum_{\gamma=1}^8 \mathcal E_\gamma(1) \ \le\ m\log 18 + 88\left(\frac{c_V}{u} + c_H u\right).
\tag{9.3}
$$

Now take any pair $(z, w) \in \mathbb T^2 \times \mathbb T^2$ with $d(z, w) \ge \rho(z)$. If $\rho(z) < \varepsilon$, then $\log^+\frac{\rho(z)}{\max(d(Fz, Fw), \varepsilon)} = 0$. Suppose $\rho(z) \ge \varepsilon$, write $X = T_\lambda z$, $Y = T_\lambda w$, and let $Q = Q(X) \in \mathcal W_\gamma$ be the unique Whitney square containing $X$. Then $\rho_\lambda(X) = \rho(z)/M_\lambda \le d_\lambda(X, Y)$, while $r_Q < \frac{1}{7}\rho_\lambda(X)$, so
$$
d_\lambda(Y, c_Q) \ \ge\ d_\lambda(X, Y) - d_\lambda(X, c_Q) \ >\ \rho_\lambda(X) - r_Q \ >\ 6\, r_Q \ >\ r_Q,
$$
hence $Y \notin B_{r_Q}(c_Q)$. Because $F_\lambda$ is a homeomorphism of $\mathbb T^2_\lambda$, $F_\lambda(X) \in F_\lambda(B_{r_Q}(c_Q))$ and $F_\lambda(Y) \notin F_\lambda(B_{r_Q}(c_Q))$. Therefore every shortest torus geodesic from $F_\lambda(X)$ to $F_\lambda(Y)$ meets $\partial F_\lambda(B_{r_Q}(c_Q)) = F_\lambda(\partial B_{r_Q}(c_Q)) \subset F_\lambda((D_0^{(\gamma)})^c) = (D_1^{(\gamma)})^c$, which yields
$$
d(Fz, Fw) \ \ge\ \frac{1}{M_\lambda}\, d_\lambda(F_\lambda X, F_\lambda Y) \ \ge\ \frac{1}{M_\lambda}\, r^{(\gamma)}(1, F_\lambda X).
$$
Combining this with $\rho(z) = M_\lambda \rho_\lambda(X) < 16 M_\lambda r_Q$ and $M_\lambda^2 = \max(u, u^{-1})$, we obtain
$$
\log^+\frac{\rho(z)}{\max(d(Fz, Fw), \varepsilon)}
\ \le\ \log 16 + |\log u| + \log\frac{r_{Q(X)}}{r^{(\gamma)}(1, F_\lambda X)}
$$
for *all* $(z, w)$ with $d(z, w) \ge \rho(z)$ (since the right-hand side is nonnegative everywhere on $Q$). Integrating against $\pi(dz, dw)$ (whose first marginal pushes forward to $f\,dX = \sum_{\gamma=1}^8 f_\gamma\,dX$) and substituting (9.3) gives
$$
\iint_{\{d(z, w) \ge \rho(z)\}} \log^+\frac{\rho(z)}{\max(d(Fz, Fw), \varepsilon)}\,d\pi(z, w)
\ \le\ m(\log 16 + \log 18 + |\log u|) + 88\left(\frac{c_V}{u} + c_H u\right).
\tag{9.4}
$$

**Step 4 (Optimization over $u = 4^n$ and extension to BV shears).** Let $c_{\max} := \max(c_V, c_H)$ and $c_{\min} := \min(c_V, c_H)$. Assuming without loss of generality $c_V = c_{\max}$ (if $c_H > c_V$, negate $n$ to swap $u$ and $u^{-1}$), set
$$
u_* := \frac{c_{\max} + m}{\sqrt{c_{\max} c_{\min} + m^2}} \ \ge\ 1,
$$
and choose $n \in \mathbb Z_{\ge 0}$ so that $u = 4^n = \theta u_*$ satisfies $\theta \in [\frac{1}{2}, 2]$ (possible since consecutive powers of $4$ have ratio $4$; if $u_* \in [1, 2)$, $n = 0$ gives $u = 1 = u_*^{-1} u_*$ with $\theta \in (\frac{1}{2}, 1]$). Then $|\log u| = \log(\theta u_*) \le \log 2 + \log(1 + c_{\max}/m)$. For the shear term, write $A := \sqrt{c_{\max} c_{\min}}$, $S := \sqrt{A^2 + m^2}$, and $x := A/m \ge 0$; since $c_{\max}/(c_{\max} + m) \le 1$ and $c_{\min} \le A$,
$$
\frac{c_{\max}}{u} + c_{\min} u
\ =\ \frac{1}{\theta}\frac{c_{\max} S}{c_{\max} + m} + \theta\frac{A^2 + c_{\min} m}{S}
\ \le\ m\left(\frac{1}{\theta}\sqrt{x^2 + 1} + \theta\frac{x^2 + x}{\sqrt{x^2 + 1}}\right)
\ =:\ m\, g(\theta, x).
$$
Because $\theta \mapsto g(\theta, x)$ is convex on $[\frac{1}{2}, 2]$, its maximum occurs at $\theta \in \{\frac{1}{2}, 2\}$:
- At $\theta = \frac{1}{2}$: $25(x + 1)^2(x^2 + 1) - (5x^2 + x + 4)^2 = 40 x^3 + 9 x^2 + 42 x + 9 > 0$, so $g(\frac{1}{2}, x) = \frac{5x^2 + x + 4}{2\sqrt{x^2 + 1}} < \frac{5}{2}(x + 1)$.
- At $\theta = 2$: $25(x + 1)^2(x^2 + 1) - (5x^2 + 4x + 1)^2 = 10 x^3 + 24 x^2 + 42 x + 24 > 0$, so $g(2, x) = \frac{5x^2 + 4x + 1}{2\sqrt{x^2 + 1}} < \frac{5}{2}(x + 1)$.

Hence $88(c_{\max}/u + c_{\min} u) \le 220(\sqrt{c_V c_H} + m)$. Substituting into (9.4) and noting $\log 16 + \log 18 + \log 2 + 220 = \log 576 + 220 = 226.3561\ldots < 227$ proves (9.1) for smooth shears.

For general BV shears, approximate each shear in $L^1(\mathbb T)$ by smooth shears of non-increasing total variation (as in Theorem 6.4); the resulting maps $F^{(j)}$ converge to $F$ in measure on $\mathbb T^2$, hence $F^{(j)} \times F^{(j)} \to F \times F$ in $\pi$-measure (as $\pi_1, \pi_2 \le \mathrm{Leb}$), and the bounded continuous integrand $\mathbf 1_{\{d(z, w) \ge \rho(z)\}}\log^+\frac{\rho(z)}{\max(d(F^{(j)} z, F^{(j)} w), \varepsilon)} \in [0, \log\frac{1}{4\varepsilon}]$ passes to the limit by dominated convergence, establishing (9.1) for all BV $F \in S_V + S_H$.

Finally, for (9.2), define $\tilde\pi := (F \times F)_\#(\pi \llcorner \{\rho(Fz) \le d(Fz, Fw) < 2\rho(Fz)\})$, which has mass $\le m$ and marginals $\le \mathrm{Leb}$ (since $F$ preserves area), and apply (9.1) to $F^{-1} \in S_V + S_H$ (same costs $c_V, c_H$) and $\tilde\pi$, using $\log^+\frac{d(Fz, Fw)}{\max(d(z, w), \varepsilon)} \le \log 2 + \log^+\frac{\rho(Fz)}{\max(d(F^{-1}(Fz), F^{-1}(Fw)), \varepsilon)}$ on the support of $\tilde\pi$ and $226.3561 + \log 2 = 227.0493\ldots < 228$. $\square$

---

### 9.2 Sharp Smooth Jacobian Bounds in $S_V + S_H + R$ and Exact 3-Switch $L^2$ Control [PROVED]

**Theorem 9.2 (Smooth Jacobian bounds for $S_V + S_H + R$ and 3-switch $L^2$-Jacobian / Infinitesimal Conjecture M').** *Let $F = f_N \circ \cdots \circ f_1 \in S_V + S_H + R$ be a finite composition of $C^1$ vertical shears $V_k(x, y) = (x, y + g_k(x))$ (total cost $c_V = \sum_{k \in \mathcal S_V} \int_{\mathbb T} |g'_k|$), $C^1$ horizontal shears $H_k(x, y) = (x + h_k(y), y)$ (total cost $c_H = \sum_{k \in \mathcal S_H} \int_{\mathbb T} |h'_k|$), and arbitrary axis-parallel rectangle half-turns and square quarter-turns. Away from the null set $\mathcal N = \bigcup_k (f_k \circ \cdots \circ f_1)^{-1}(\partial \Omega_k)$, $DF(z) \in \mathrm{SL}_2(\mathbb R)$ is well-defined; let $A(z) := \sum_{k \in \mathcal S_V} |g'_k(x_{k-1}(z))|$ and $B(z) := \sum_{k \in \mathcal S_H} |h'_k(y_{k-1}(z))|$ be the cumulative absolute shear slopes along the orbit $(x_{k-1}(z), y_{k-1}(z)) = f_{k-1}\circ\cdots\circ f_1(z)$.*
1. *(Full $S_V + S_H + R$, arbitrary switches and turns)* *For a.e. $z \in \mathbb T^2$, $\log\|DF(z)\|_{\mathrm{op}} \le \frac{1}{2}(A(z) + B(z))$, and consequently*
   $$
   \int_{\mathbb T^2} \log\|DF(z)\|_{\mathrm{op}}\,dz \ \le\ \frac{1}{2}(c_V + c_H).
   \tag{9.5}
   $$
   *The constant $\frac{1}{2}$ is sharp as $c_V + c_H \to 0$.*
2. *(Pure $C^1$ $S_V + S_H$, arbitrary switches)* *If $F$ contains no turns, then for a.e. $z \in \mathbb T^2$,*
   $$
   \log\|DF(z)\|_{\mathrm{op}} \ \le\ 1 + \sqrt{A(z)\, B(z)} + \log\big(1 + \max(A(z), B(z))\big),
   \tag{9.6}
   $$
   *and hence*
   $$
   \int_{\mathbb T^2} \log\|DF(z)\|_{\mathrm{op}}\,dz \ \le\ 1 + \sqrt{c_V\, c_H} + \log(1 + c_V + c_H).
   \tag{9.7}
   $$
   *The coefficient $1$ on $\sqrt{c_V c_H}$ is sharp up to the factor $2\log\phi = 0.9624\ldots$ for $C^1$ torus automorphisms, and exact ($1$) for piecewise-smooth shears when $c_V, c_H$ measure the absolutely continuous slope integrals $\int |g'|, \int |h'|$ (clarified 2026-11-26 20:30 EST in response to `referee.md` Entry 10, item 37).*
3. *(Exact 3-switch $L^2$-Jacobian and Infinitesimal Conjecture M')* *If $F = V_2 \circ H_1 \circ V_1$ or $F = H_2 \circ V_1 \circ H_1$ is a $C^1$ pure shear composition with at most $3$ direction phases, then $\int_{\mathbb T^2} A(z)\, B(z)\,dz = c_V\, c_H$ identically, and consequently*
   $$
   \int_{\mathbb T^2} \big(\log\|DF(z)\|_{\mathrm{op}}\big)^2\,dz \ \le\ 3 + 3\, c_V\, c_H + 3(c_V + c_H),
   \tag{9.8}
   $$
   *and for every measurable subset $E_0 \subset \mathbb T^2$ of area $m \in (0, 1]$,*
   $$
   \int_{E_0} \log\|DF(z)\|_{\mathrm{op}}\,dz \ \le\ m\left(1 + \log\!\left(1 + \frac{c_V + c_H}{m}\right)\right) + \sqrt{m\, c_V\, c_H}.
   \tag{9.9}
   $$

*Proof.* **Part 1.** For any $J = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb R)$ ($a d - b c = 1$), let $P^2 := a^2 + b^2$, $Q^2 := c^2 + d^2$, and $F := \|J\|_F^2 = P^2 + Q^2 \ge 2$. Its top singular value $\sigma = \|J\|_{\mathrm{op}} \ge 1$ satisfies $\sigma^2 + \sigma^{-2} = F$, i.e. $\log\sigma = \phi(F) := \frac{1}{2}\operatorname{arccosh}(F/2)$, with $\phi'(F) = \frac{1}{2\sqrt{F^2 - 4}}$ for $F > 2$. By Lagrange's identity $(a^2 + b^2)(c^2 + d^2) - (a c + b d)^2 = (a d - b c)^2 = 1$ and AM–GM $P^2 Q^2 \le F^2 / 4$,
$$
2|a c + b d| \ =\ 2\sqrt{P^2 Q^2 - 1} \ \le\ \sqrt{F^2 - 4}.
$$
Along a vertical shear homotopy $J_t = \begin{pmatrix} 1 & 0 \\ t\alpha & 1 \end{pmatrix} J_0$ ($t \in [0, 1]$), we have $\frac{d}{dt} F(t) = 2\alpha(a_t c_t + b_t d_t)$, where $F(t) \ge 2$ is quadratic in $t$ and equals $2$ at most at one point when $\alpha \ne 0$. Hence $t \mapsto \log\|J_t\|_{\mathrm{op}}$ is continuous and piecewise smooth with
$$
\left|\frac{d}{dt}\log\|J_t\|_{\mathrm{op}}\right| \ =\ \frac{2|a_t c_t + b_t d_t|}{2\sqrt{F(t)^2 - 4}}\,|\alpha| \ \le\ \frac{1}{2}|\alpha|
$$
wherever $F(t) > 2$, so $|\log\|J_1\|_{\mathrm{op}} - \log\|J_0\|_{\mathrm{op}}| \le \frac{1}{2}|\alpha|$. By the exact same computation for a horizontal shear $J_t = \begin{pmatrix} 1 & t\beta \\ 0 & 1 \end{pmatrix} J_0$, $|\log\|J_1\|_{\mathrm{op}} - \log\|J_0\|_{\mathrm{op}}| \le \frac{1}{2}|\beta|$. Across any rectangle half-turn ($Df_k \in \{I, -I\}$ a.e.) or square quarter-turn ($Df_k \in \{I, \begin{pmatrix}0 & -1\\ 1 & 0\end{pmatrix}\}$ a.e.), left multiplication by an orthogonal matrix leaves $\|J\|_{\mathrm{op}}$ invariant. Telescoping from $J_0 = I$ ($\log\|I\|_{\mathrm{op}} = 0$) along the orbit of a.e. $z \in \mathbb T^2$ yields $\log\|DF(z)\|_{\mathrm{op}} \le \frac{1}{2}(A(z) + B(z))$. Since each $f_{k-1}\circ\cdots\circ f_1$ preserves area on $\mathbb T^2$, $\int_{\mathbb T^2} A(z)\,dz = c_V$ and $\int_{\mathbb T^2} B(z)\,dz = c_H$, giving (9.5). For a single shear with $\sup|g'| = \eta \to 0$, $\log\left\|\begin{pmatrix} 1 & 0 \\ g' & 1 \end{pmatrix}\right\|_{\mathrm{op}} = \operatorname{arcsinh}(|g'|/2) = \frac{1}{2}|g'| + O(\eta^3)$, proving sharpness of $\frac{1}{2}$.

**Part 2.** For any $\lambda > 0$ ($u = \lambda^2$, $M_\lambda = \max(\lambda, \lambda^{-1})$), conjugating $F$ by $T_\lambda = \operatorname{diag}(\lambda, \lambda^{-1})$ rescales vertical shear slopes by $u^{-1}$ and horizontal shear slopes by $u$, while $\|DF(z)\|_{\mathrm{op}} = \|T_\lambda^{-1} DF_\lambda(T_\lambda z) T_\lambda\|_{\mathrm{op}} \le M_\lambda^2 \|DF_\lambda(T_\lambda z)\|_{\mathrm{op}}$. Applying the pointwise bound of Part 1 to $F_\lambda$ yields, for every $u > 0$ and a.e. $z \in \mathbb T^2$,
$$
\log\|DF(z)\|_{\mathrm{op}} \ \le\ |\log u| + \frac{1}{2}\left(\frac{A(z)}{u} + u\, B(z)\right).
$$
Fix $z$, write $M := \max(A(z), B(z))$, $m_0 := \min(A(z), B(z))$, $r := \sqrt{A(z) B(z)}$, and choose $u_* := \frac{M + 1}{\sqrt{r^2 + 1}} \ge 1$ (setting $u = u_*$ if $A(z) \ge B(z)$ and $u = u_*^{-1}$ otherwise). Then $|\log u| = \log u_* \le \log(1 + M)$, $\frac{M}{u_*} = \frac{M\sqrt{r^2 + 1}}{M + 1} \le \sqrt{r^2 + 1} \le r + 1$, and $m_0 u_* = \frac{r^2 + m_0}{\sqrt{r^2 + 1}} \le \frac{r^2 + r}{\sqrt{r^2 + 1}} \le r + 1$ (since $(r + 1)^2(r^2 + 1) - (r^2 + r)^2 = (r + 1)^2 > 0$). Averaging the two terms gives (9.6). Integrating (9.6) over $\mathbb T^2$ using Cauchy–Schwarz ($\int\sqrt{AB} \le \sqrt{c_V c_H}$) and Jensen ($\int\log(1 + \max(A, B)) \le \log(1 + \int(A + B)) = \log(1 + c_V + c_H)$) yields (9.7). For $C^1$ torus automorphisms $V_1(x, y) = (x, y + x \bmod 1)$ and $H_1(x, y) = (x + y \bmod 1, y)$, the iterate $(H_1 \circ V_1)^r$ has $c_V = c_H = r$ and $\int_{\mathbb T^2}\log\|DF\|_{\mathrm{op}}\,dz = 2 r\log\phi = (2\log\phi)\sqrt{c_V c_H}$ ($2\log\phi = 0.9624\ldots$, within $3.8\%$ of $1$). Moreover, (9.6)–(9.7) remain valid a.e. for piecewise-smooth shears when $c_V, c_H$ count only the absolutely continuous slope integrals $\sum\int |g'_k|, \sum\int |h'_k|$; under that convention, iterating piecewise-linear shears of constant slope $\lambda_0/K$ converges to $DF = \exp(\lambda_0\begin{pmatrix}0 & 1\\ 1 & 0\end{pmatrix})$ a.e. with $\log\|DF\|_{\mathrm{op}} = \lambda_0 = \sqrt{c_V c_H}$, attaining the exact constant $1$ (clarified 2026-11-26 20:30 EST, `referee.md` Entry 10 item 37).

**Part 3.** Assume without loss of generality $F = V_2 \circ H_1 \circ V_1$, writing $(x_0, y_0) \mapsto (x_0, y_1) = V_1(x_0, y_0) \mapsto (x_2, y_1) = H_1(x_0, y_1) \mapsto V_2(x_2, y_1)$. Then $A(z) = |g'_1(x_0)| + |g'_2(x_2)|$ and $B(z) = |h'_1(y_1)|$. Changing variables by the area-preserving diffeomorphisms $V_1 : (x_0, y_0) \mapsto (x_0, y_1)$ on the first term and $H_1 \circ V_1 : (x_0, y_0) \mapsto (x_2, y_1)$ on the second yields the exact identity
$$
\int_{\mathbb T^2} A(z)\, B(z)\,dz
\ =\ \int_{\mathbb T^2} |g'_1(x_0)|\,|h'_1(y_1)|\,dx_0\,dy_1 + \int_{\mathbb T^2} |g'_2(x_2)|\,|h'_1(y_1)|\,dx_2\,dy_1
\ =\ \big(\operatorname{TV}(g_1) + \operatorname{TV}(g_2)\big)\operatorname{TV}(h_1) \ =\ c_V\, c_H.
$$
Squaring (9.6) via $(a + b + c)^2 \le 3(a^2 + b^2 + c^2)$ and using $(\log(1 + t))^2 \le t$ for all $t \ge 0$ (as $\frac{d}{dt}(\sqrt{t} - \log(1 + t)) = \frac{(\sqrt{t} - 1)^2}{2\sqrt{t}(1 + t)} \ge 0$) gives
$$
\int_{\mathbb T^2} \big(\log\|DF\|_{\mathrm{op}}\big)^2\,dz
\ \le\ 3 + 3\int_{\mathbb T^2} A B\,dz + 3\int_{\mathbb T^2} (A + B)\,dz
\ =\ 3 + 3\, c_V\, c_H + 3(c_V + c_H),
$$
which is (9.8). Finally, integrating (9.6) over any measurable $E_0 \subset \mathbb T^2$ of area $m \in (0, 1]$ and applying Cauchy–Schwarz ($\int_{E_0}\sqrt{AB} \le \sqrt{m}(\int_{\mathbb T^2} AB)^{1/2} = \sqrt{m c_V c_H}$) and Jensen ($\int_{E_0}\log(1 + A + B) \le m\log(1 + \frac{1}{m}\int_{E_0}(A + B)) \le m\log(1 + \frac{c_V + c_H}{m})$) yields (9.9). $\square$

---

### 9.3 Numerical Verification of Section 9 and Multi-Switch $L^2$-Jacobian Stress Tests [NUMERICAL]

1. **Verification of Theorems 9.1 and 9.2 (`scripts/verify_sec9.c`, `clang -O2 -Wall -Wextra -lm`, 0 warnings):**
   - *Test 1 (Theorem 9.1 Whitney 8-color disk packing on $\mathbb T^2_\lambda$):* Across $9$ multiscale grids ($\lambda \in \{1, 2, 4\}$, $u \in \{1, 4, 16\}$; vertical interface, diagonal interface, and 9-point dust; totaling $3{,}551{,}718$ Whitney squares): exact area coverage (`viol_area = 0`), exact sweep-line pairwise disjointness within every color class (`viol_disj = 0`, $\min d_\lambda(c_Q, c_{Q'})/(r_Q + r_{Q'}) = 1.33333 = \frac{4}{3} > 1$), radius bounds (`viol_rad = 0`, $r_Q/\rho_\lambda \in [0.06404, 0.13206] \subset (\frac{1}{16}, \frac{1}{7})$), and boundary clearance (`viol_bdy = 0`). Across $50{,}000$ random $(m, c_V, c_H)$ tuples for the $u = 4^n$ optimization: `viol = 0`, $\max \mathrm{val}/\mathrm{rhs} = 0.999962$.
   - *Test 2 (Theorem 9.2):* Exact $\mathrm{SL}_2(\mathbb R)$ identity across $100{,}000$ random shear products: `viol = 0`, $\max 2|ac + bd|/\sqrt{F^2 - 4} = 1.000000$. Part 1 ($12$ smooth sine shears + $6$ square quarter-turns + $6$ rectangle half-turns, $10^5$ Monte Carlo samples): $\int\log\|DF\|_{\mathrm{op}} = 2.6472 \le \frac{1}{2}(c_V + c_H) = 6.1500$ (ratio $0.4304$). Part 3 ($512^2$ midpoint quadrature on $V_2 \circ H_1 \circ V_1$ with $c_V = 5.6, c_H = 1.8$): $\int A B = 10.080141$ vs $c_V c_H = 10.080000$ (relative error $1.40\times 10^{-5}$); $L^2$ integral $6.9909 \le 55.44$ (ratio $0.12610$); on $E_0 = [0, 0.1]^2$ ($m = 0.01$), $\int_{E_0}\log\|DF\|_{\mathrm{op}} = 0.02705 \le 0.39357$ (ratio $0.06874$).
2. **Stress test of multi-switch $L^2$-Jacobian (`L2-Jac`) and Infinitesimal Conjecture M' (`scripts/explore_conjm.c`, $10^5$ samples per flow, $m_{\mathrm{sw}}$ up to $30$):**
   Testing whether (9.8)–(9.9) extend to arbitrary $m_{\mathrm{sw}} = \infty$ (where $\int A B = c_V c_H$ fails at $m_{\mathrm{sw}} = 4$):
   - Localized cat map on $[0, 0.05]^2$, $r = 10$ ($c_V = c_H = 1.00$): $L^2 = 1.257$, $L^2/(1 + c_V c_H + c_{\max}) = 0.4191$, $\max_m r_M = 0.5179$ ($m = 0.100$).
   - Sawtooth-on-strip ($w = 0.01$, $c_V = 3, c_H = 2$): $L^2 = 2.448$, ratio $0.2448$, $\max r_M = 0.3826$ ($m = 0.010$); ($w = 0.002$): $L^2 = 1.294$, ratio $0.1294$, $\max r_M = 0.2280$ ($m = 0.003$).
   - 5-level nested local cat maps ($c_V = c_H = 4.00$): $L^2 = 3.496$, ratio $0.1665$, $\max r_M = 0.2828$.
   - Unbalanced cat map ($k = 16, r = 5$; $c_V = 80, c_H = 0.31$): $L^2 = 17.755$, ratio $0.1675$, $\max r_M = 0.3922$.
   - 10 stacked local cat maps ($s = 0.02$; $c_V = 0.20, c_H = 2.00$): $L^2 = 1.322$, ratio $0.3888$, $\max r_M = 0.4251$.
   - $200$ random sharp $30$-switch flows: worst $L^2/(1 + c_V c_H + c_{\max}) = 0.2039$, worst $r_M = 0.2929$.

---

### 9.4 Strategic Reduction: Unit-Cost $\theta$-Gain Equivalence and Instantaneous Obstructions [HEURISTIC]

1. **Unit-Cost Reduction & $\theta$-Gain Equivalence:** Splitting any mixing map $F \in S_V + S_H + R$ of total cost $M = A_R + A_S$ into $K_0 \le M + 1$ consecutive chunks $G_r$ of cost $\le 2$ each (splitting individual shears as needed; individual turns with $D_i^2 > 1$ already cost $> 1$ and can be handled one per chunk by Corollary 7.2's $6 D_i^2$ bound) reduces the unconditional lower bound problem for $S_V + S_H + R$ to bounding $E_\varepsilon(\mu, G) \le \Psi(L)$ for a *single* unit-cost map $G$ ($A_R(G) \le 2$, $A_S(G) \le 2$): by subadditivity, $M \ge \frac{\kappa L}{16\,\Psi(L)} - 1$. (In `refs/sweeping-parallel-bands.tex`, a unit-cost chunk mixes a strip of area $m \approx \frac{\log L}{L}$ down to scale $\varepsilon$, achieving $\Psi(L) = \Theta(\log L)$.)

   Crucially, inspect the band-crossing proof of Theorem 8.2: across $Q$ bands, the band occupancies satisfy $\sum_{q=1}^Q m_q \le m + \frac{Q E}{L}$, while turns contribute $90 A_R + 2 A_{\mathrm{area}} \frac{L}{Q}$. Currently, each band charges shears by $22 A_S$ (independent of $m_q$), giving $22 Q A_S$ in total and locking optimization over $Q$ at $E \lesssim \sqrt{L}$ ($M \gtrsim \sqrt{L}$). If the single-band pure-shear (or shear-plus-turn) estimate can be improved from $22 A_S$ to **$C\, m_q^\theta A_S + C\, m_q\log(1 + A_S/m_q)$ for ANY exponent $\theta \in (0, \frac{1}{2}]$** (still allowing $Q$ bands and standard turn sums), then Hölder's inequality $\sum_{q=1}^Q m_q^\theta \le Q^{1-\theta}\big(\sum_{q=1}^Q m_q\big)^\theta \le Q^{1-\theta}(m + Q E/L)^\theta$ yields on a unit-cost chunk ($m \le 1$, $A_R, A_S \le 2$):
   $$
   E \ \lesssim\ Q^{1-\theta}\left(1 + \frac{Q E}{L}\right)^\theta + \frac{L}{Q}
   \ \implies\ E \ \lesssim\ L^{\frac{1-\theta}{2-\theta}} \quad \left(\text{at } Q \asymp L^{\frac{1}{2-\theta}}\right)
   \ \implies\ M \ \gtrsim\ L^{\frac{1}{2-\theta}}
   $$
   **unconditionally for full balanced $S_V + S_H + R$!** In particular:
   - $\theta = \frac{1}{2}$ (Conjecture M' at a single fixed scale!) immediately yields **$M \gtrsim L^{2/3}$** unconditionally;
   - even an arbitrarily small $\theta > 0$ breaks the $\Omega(\sqrt{L})$ barrier unconditionally.

2. **Why $p = 2$ is critical, and why instantaneous derivatives fail for $L^2$:** By Cauchy–Schwarz, the sharp $\theta = \frac{1}{2}$ gain ($\sqrt{m}\sqrt{c_V c_H}$) is implied directly by the scale-invariant $L^2$ Cooperman bound $\frac{1}{\pi\rho^2}\iint (\log\frac{\rho}{r_1(z, c)})^2\,dz\,dc \le C(1 + c_V c_H + c_{\max})$ (`L2-Coop`) — whose infinitesimal analogue is `L2-Jac`, $\int_{\mathbb T^2}(\log\|DF\|_{\mathrm{op}})^2\,dz \le C(1 + c_V c_H + c_{\max})$ (proved for $m_{\mathrm{sw}} \le 3$ in Theorem 9.2(3), and supported with ratio $\le 0.42$ up to $m_{\mathrm{sw}} = 30$ in §9.3). Scaling on a localized cat map $[0, s]^2$ shows $p = 2$ is exact: $s^2(c/s)^p = c^p s^{2-p}$ blows up for every $p > 2$ as $s \to 0$.

   However, **no instantaneous time-derivative bound** can prove `L2-Coop` or `L2-Jac`:
   - *Monotone-sawtooth-on-cut (for `L2-Coop`):* Apply a vertical jump shear $g_1$ of height $\frac{1}{2}$ at $x = 0$, followed by the monotone periodic sawtooth $h(y) = \varepsilon\{y/\varepsilon\}$ (cost $2$), followed by a vertical shear $g_2$ with jump at $x = \varepsilon/2$. At $t = 0^+$ of $g_2$, the exact signed derivative $\frac{d}{dt} E_2(t)|_{t=0^+} = +\Omega(\log(1/\varepsilon))$ diverges even though the total cost is $4$.
   - *Sawtooth-on-strip (for `L2-Jac`):* Apply $V_1$ of slope $1/w$ on $[0, w] \times \mathbb T$ (cost $2$), then periodic sawtooth $H_1$ of slope $\pm 1$ and period $w$ (cost $2$), then $V_2$ of slope $1/w$ on $[0, w] \times \mathbb T$ (cost $2$). At the onset of $V_2$, $\frac{d}{dt}\int(\log\|J_t\|_F)^2\,dz = \Omega(\log(1/w)) \to \infty$ as $w \to 0$, even though the final $L^2$ integral is only $O(w(\log(1/w))^2) \to 0$.

   Therefore any proof of `L2-Jac` (for $m_{\mathrm{sw}} \ge 4$), `L2-Coop`, or single-scale $\theta$-gain must be **non-instantaneous**.


---

## 10. Sharp Obstruction to Localized $\theta$-Gain with Quarter-Turns, and Switch-Indexed All-Scales & $L^2$-Jacobian Bounds (2026-11-26 20:30 EST)

This section resolves two structural questions raised by Section 9:
1. **Proposition 10.1 (`[PROVED]`):** Constructs an explicit unit-cost family $F_r \in S_V + R$ ($c_V = 3, c_H = 0, A_R = 1, A_{\mathrm{area}} = \frac{1}{2}$, the *stacked quarter-turn strip map*) on a strip $S = (0, \frac{1}{2 r}) \times \mathbb T$ of area $m = \frac{1}{2 r} \to 0$ that **rigorously refutes** all three localized / $L^2$ bounds when square quarter-turns are present:
   - $\int_{\mathbb T^2}(\log\|DF_r\|_{\mathrm{op}})^2\,dz \ge 2(\log\phi)^2 r \to \infty$ (refuting `L2-Jac` in $S_V + R$ and $S_V + S_H + R$);
   - $\int_S \log\|DF_r\|_{\mathrm{op}}\,dz \ge \log\phi > 0.48$ as $m \to 0$ (refuting Infinitesimal $\theta$-gain in $S_V + R$);
   - For every $\rho \le \frac{m}{100}$ and $\delta \le 4\rho\phi^{-2 r}$, $\iint_{\{d \ge 4\rho\}} \log^+\frac{\rho}{\max(d(F_r z, F_r w), \delta)}\,d\pi > 0.42$ ($r \ge 16$) uniformly as $m \to 0$ and $\rho/m \to 0$, even though the coarse-turn charge is $O(\rho/m) \to 0$ (refuting the single-band $m_q^\theta(A_S + A_R)$ strategy of §9.4 whenever quarter-turns appear inside a band; note this mechanism does *not* exist in pure $S_V + S_H$ or $S_V + S_H + R_{\mathrm{half}}$).
2. **Theorem 10.2 (`[PROVED]`):** Establishes an $\varepsilon$-independent, anisotropic, switch-indexed all-scales pair-stretching bound for arbitrary pure $S_V + S_H$ with $m_{\mathrm{sw}} \le 2 K$ phases (proving **all-scales Conjecture M'** whenever $K = O(\sqrt{c_V c_H})$, strictly improving Theorem 7.1 for all $K = o(L)$, forcing exponential shear cost $\sqrt{c_V c_H} = \Omega(\kappa K e^{L/(12 K)})$ for $K \le L/128$), together with the multi-switch smooth $L^2$-Jacobian and Infinitesimal Conjecture M' bounds extending Theorem 9.2(3) from $m_{\mathrm{sw}} \le 3$ to every fixed $m_{\mathrm{sw}} = 2 K$.
3. **Corollary 10.3 (`[PROVED]`):** Extends the step-by-step exponential lower bound to full $S_V + S_H + R$ with **arbitrarily many** multiscale turns ($N_C = \infty$) and $N_S \le L/128$ shear steps: whenever $A_R \le \frac{\kappa L}{200}$, necessarily $A_S > \frac{\kappa N_S}{32}(e^{L/(4 N_S)} - 1)$.

---

### 10.1 Stacked Quarter-Turn Strip Map: Refutation of `L2-Jac` and Single-Scale $\theta$-Gain in $S_V + R$ [PROVED]

**Proposition 10.1 (Refutation of `L2-Jac` and single-scale $\theta$-gain in $S_V + R$).** *Let $\phi := \frac{1 + \sqrt{5}}{2}$. For every integer $r \ge 4$, set $s := \frac{1}{2 r}$ and define $F_r := (R_{\mathrm{strip}} \circ V)^r \in S_V + R$ on $\mathbb T^2$, where:*
- *$V(x, y) := (x, y + g(x) \bmod 1)$ is the continuous piecewise-linear vertical shear with $g(x) := -3 x$ on $[0, s]$, $g(x) := -3(2 s - x)$ on $[s, 2 s]$, and $g(x) := 0$ on $[2 s, 1]$ (total shear cost $c_V(F_r) = 6 r s = 3$, $c_H(F_r) = 0$);*
- *$R_{\mathrm{strip}}$ is the composition of $2 r$ pairwise-disjoint counterclockwise square quarter-turns on the squares $Q_j := (0, s) \times (j s, (j + 1) s)$ ($j = 0, \dots, 2 r - 1$), mapping $(x, y) \mapsto (s - (y - j s),\, j s + x)$ on $Q_j$ (total turn area $A_{\mathrm{area}}(F_r) = r\cdot 2 r s^2 = \frac{1}{2}$ and total turn cost $A_R(F_r) = r\cdot 2 r\cdot 2 s^2 = 1$).*

*Let $S := (0, s) \times \mathbb T$ (area $m := |S| = s = \frac{1}{2 r}$). Then:*
1. *(Blowup of `L2-Jac` at unit cost)* *Away from a null set of line segments, $DF_r(z) = M^r$ on $S$ with $M = \begin{pmatrix} 3 & -1 \\ 1 & 0 \end{pmatrix}$, giving*
   $$
   \int_{\mathbb T^2} \big(\log\|DF_r(z)\|_{\mathrm{op}}\big)^2\,dz
   \ \ge\ 2(\log\phi)^2\, r \ >\ 0.46\, r \ \to\ +\infty \qquad (r \to \infty).
   $$
2. *(Failure of Infinitesimal $\theta$-gain)* *$\int_S \log\|DF_r(z)\|_{\mathrm{op}}\,dz \ge \log\phi > 0.48$, uniformly as $m = |S| = \frac{1}{2 r} \to 0$.*
3. *(Failure of single-scale finite-scale $\theta$-gain)* *For every $\rho \in (0, \frac{s}{100}]$ and every $\delta \in (0, 4\rho\phi^{-2 r}]$, let $v_- := (1, \phi^2)/\sqrt{1 + \phi^4}$ and let $\pi$ be the pushforward of $\mathrm{Leb}\llcorner S$ under $z \mapsto (z, z + 4\rho v_- \bmod \mathbb Z^2)$ (so $\pi$ has mass $m = s$ and marginals $\pi_1, \pi_2 \le \mathrm{Leb}$). Then*
   $$
   \iint_{\{d(z, w) \ge 4\rho\}} \log^+\frac{\rho}{\max(d(F_r z, F_r w),\, \delta)}\,d\pi(z, w)
   \ >\ 0.97\left(\log\phi - \frac{\log 4}{2 r}\right)
   $$
   *(which exceeds $0.42$ for all $r \ge 16$), even though $c_V = 3, c_H = 0, A_R = 1, A_{\mathrm{area}} = \frac{1}{2}$ are fixed and the coarse-turn charge of Theorem 8.2 is $24\sum_i D_i \rho = 12\sqrt{2}\frac{\rho}{m} \to 0$ as $\rho/m \to 0$.*

*(Remark on $C^\infty$ shears: smoothing the three corners $x \in \{0, s, 2 s\}$ of $g$ on intervals of width $\eta > 0$ preserves monotonicity on $[0, s]$ and $[s, 2 s]$, hence preserves $\operatorname{TV}(g) = 6 s$ and $c_V = 3$ identically, while altering $F_r$ and $DF_r$ on at most $2 r\eta \to 0$ of $S$.)*

*Proof.* Since $2 s = \frac{1}{r} \le \frac{1}{4} < 1$, $g$ is continuous and $1$-periodic with $\operatorname{TV}(g) = 3 s + 3 s = 6 s$, so $c_V(F_r) = 6 r s = 3$. Each $Q_j$ has area $s^2$ and diameter $D = \sqrt{2} s$, so $A_{\mathrm{area}}(F_r) = 2 r^2 s^2 = \frac{1}{2}$ and $A_R(F_r) = 2 r^2 (2 s^2) = 1$.

Both $V$ and $R_{\mathrm{strip}}$ preserve $S = (0, s) \times \mathbb T$ up to null sets. On $S$, $DV = \begin{pmatrix} 1 & 0 \\ -3 & 1 \end{pmatrix}$; on each $Q_j$, $DR_{\mathrm{strip}} = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. Hence for a.e. $z \in S$ (away from the preimages of the finitely many cut lines $\bigcup_{j=0}^{2r-1}([0, s] \times \{j s\})$ under the first $r$ iterates), $DF_r(z) = M^r$ where
$$
M \ =\ \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}\begin{pmatrix} 1 & 0 \\ -3 & 1 \end{pmatrix} \ =\ \begin{pmatrix} 3 & -1 \\ 1 & 0 \end{pmatrix}.
$$
The eigenvalues of $M$ are $\frac{3 \pm \sqrt{5}}{2} = \phi^{\pm 2}$, so $\|M^r\|_{\mathrm{op}} \ge \rho_{\mathrm{spec}}(M^r) = \phi^{2 r}$ and $\log\|DF_r(z)\|_{\mathrm{op}} \ge 2 r\log\phi$ for a.e. $z \in S$. Integrating $(\log\|DF_r\|_{\mathrm{op}})^2$ and $\log\|DF_r\|_{\mathrm{op}}$ over $S$ (area $m = \frac{1}{2 r}$) immediately yields Parts 1 and 2 (using $2(\log\phi)^2 = 0.4631\ldots > 0.46$ and $\log\phi = 0.4812\ldots > 0.48$).

For Part 3, notice that $v_- = (1, \phi^2)/\sqrt{1 + \phi^4}$ is a unit eigenvector of $M$ with $M v_- = \phi^{-2} v_-$ (since $3 - \phi^2 = 2 - \phi = \phi^{-2}$), and $DV\cdot v_- = (1, \phi^2 - 3)/\sqrt{1 + \phi^4} = (1, -\phi^{-2})/\sqrt{1 + \phi^4}$. Since $z \mapsto z + 4\rho v_- \bmod \mathbb Z^2$ is a torus translation, $\pi_1, \pi_2 \le \mathrm{Leb}$, and every pair $(z, w) \in \operatorname{supp}(\pi)$ has $d(z, w) = 4\rho$ (as $4\rho \le \frac{s}{25} < \frac{1}{2}$).

Write $(z_k, w_k) := (R_{\mathrm{strip}} \circ V)^k(z, w)$ for $k = 0, \dots, r$. We say $z \in S$ *survives* if:
- $z_0 = z \in S$ and $w_0 = z + 4\rho v_- \in S$ (which fails only when $z_x \ge s - 4\rho/\sqrt{1 + \phi^4}$, a set $B_{\mathrm{init}} \subset S$ of area $4\rho/\sqrt{1 + \phi^4}$); and
- for every $k = 0, \dots, r - 1$, $V(z_k)$ and $V(w_k)$ lie in the same open square $Q_j$.

By induction on $k$, for any surviving $z$ we have $z_k, w_k \in S$ and $w_k - z_k = M^k(4\rho v_-) = 4\rho\phi^{-2 k} v_-$, so $V(w_k) - V(z_k) = 4\rho\phi^{-2 k}(DV\cdot v_-)$ has vertical component $-\eta_k$ where $\eta_k := \frac{4\rho\phi^{-2 k - 2}}{\sqrt{1 + \phi^4}} \in (0, s)$. Hence, given survival through step $k - 1$, $V(z_k)$ and $V(w_k)$ fail to lie in the same $Q_j$ only if $V(z_k)_y \in \bigcup_{j=0}^{2r-1} [j s, j s + \eta_k] \pmod 1$. Because $T_k := V \circ (R_{\mathrm{strip}} \circ V)^k$ is area-preserving on $S$, the set of $z \in S$ failing at step $k$ has area at most $s \cdot 2 r \cdot \eta_k = \eta_k$. Using the exact identity
$$
\sqrt{1 + \phi^4}\,(1 - \phi^{-2})
\ =\ \sqrt{1 + \phi^4}\,\phi^{-1}
\ =\ \sqrt{\phi^{-2} + \phi^2}
\ =\ \sqrt{3},
$$
the total non-surviving area in $S$ is at most
$$
\frac{4\rho}{\sqrt{1 + \phi^4}} + \sum_{k=0}^{r-1} \frac{4\rho\phi^{-2 k - 2}}{\sqrt{1 + \phi^4}}
\ <\ \frac{4\rho}{\sqrt{1 + \phi^4}\,(1 - \phi^{-2})}
\ =\ \frac{4\rho}{\sqrt{3}}
\ <\ 2.31\,\rho
\ \le\ 0.0231\, s.
$$
Thus the surviving set $S_{\mathrm{ok}} \subset S$ has area $|S_{\mathrm{ok}}| > 0.9769\, s > 0.97\, s$. For every $z \in S_{\mathrm{ok}}$, $d(F_r z, F_r w) = 4\rho\phi^{-2 r} \ge \delta$ and $\log^+\frac{\rho}{\max(d(F_r z, F_r w), \delta)} = 2 r\log\phi - \log 4 > 0$ (for $r \ge 4$). Integrating over $S_{\mathrm{ok}}$ gives
$$
\iint_{\{d(z, w) \ge 4\rho\}} \log^+\frac{\rho}{\max(d(F_r z, F_r w),\, \delta)}\,d\pi(z, w)
\ >\ 0.97\, s\,(2 r\log\phi - \log 4)
\ =\ 0.97\left(\log\phi - \frac{\log 4}{2 r}\right).
$$
Finally, $24\sum_i D_i\rho = 24\cdot r\cdot 2 r\cdot (\sqrt{2} s)\cdot\rho = 12\sqrt{2}\frac{\rho}{m}$, since $2 r s = 1$ and $m = s$. $\square$

---

### 10.2 Switch-Indexed All-Scales Pair-Stretching and Multi-Switch $L^2$-Jacobian in Pure $S_V + S_H$ [PROVED]

**Theorem 10.2 (Anisotropic switch-indexed all-scales pair-stretching and $L^2$-Jacobian for pure $S_V + S_H$).** *Let $K \ge 1$ and let $F = H_K \circ V_K \circ \cdots \circ H_1 \circ V_1 \in S_V + S_H$ be any pure shear composition with at most $2 K$ direction phases (any factor may be $\mathrm{id}$) and total BV shear costs $c_V, c_H \ge 0$, $c_{\max} := \max(c_V, c_H)$. Use the convention $0\log(1 + \cdot/0) := 0$.*
1. *(All-scales BV pair-stretching, independent of $\varepsilon$ and $L$)* *For every $\varepsilon > 0$ and every pair measure $\pi$ on $\mathbb T^2 \times \mathbb T^2$ of mass $m \in (0, 1]$ with $\pi_1, \pi_2 \le \mathrm{Leb}$,*
   $$
   \begin{aligned}
   E_\varepsilon(\pi, F)
   &\ \le\ m\left(2 + 2\log(1 + K) + \log\!\left(1 + \frac{4 c_{\max}}{m}\right)\right)
   + 2 K m\log\!\left(1 + \frac{4\sqrt{c_V c_H}}{K m}\right)
   + 8\sqrt{c_V c_H}\log\!\left(1 + \frac{K m}{4\sqrt{c_V c_H}}\right)
   \end{aligned}
   \tag{10.1}
   $$
   $$
   \ \le\ m\left(2 + 2\log(1 + K) + \log\!\left(1 + \frac{4 c_{\max}}{m}\right)\right)
   + 8\sqrt{K m}\,(c_V c_H)^{1/4}.
   \tag{10.2}
   $$
   *In particular, (10.2) establishes all-scales Conjecture M' whenever $K = O(\sqrt{c_V c_H})$, and strictly improves Theorem 7.1 whenever $K = o(L)$.*
2. *(Exponential mixing lower bound for $K \le L/128$)* *If $\kappa \in (0, 1/2)$, $\varepsilon \in (0, (\kappa/16)^2)$ with $L := \log(1/\varepsilon) \ge 128$, $1 \le K \le L/128$, and $|F(A_1) \triangle E| \le \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon$, then at least one of the following holds:*
   $$
   c_{\max} \ >\ \frac{\kappa}{32}\big(e^{L/6} - 1\big)
   \qquad \text{or} \qquad
   \sqrt{c_V c_H} \ >\ \frac{\kappa K}{32}\big(e^{L/(12 K)} - 1\big).
   $$
3. *(Smooth $m_{\mathrm{sw}} \le 2 K$ $L^2$-Jacobian and Infinitesimal Conjecture M')* *If every shear $V_k, H_k$ is $C^1$, then*
   $$
   \int_{\mathbb T^2} \big(\log\|DF(z)\|_{\mathrm{op}}\big)^2\,dz
   \ \le\ 3\Big(\log\!\big(1 + K c_{\max}\big)\Big)^2 + 6 K\sqrt{c_V c_H} + 6,
   \tag{10.3}
   $$
   *and for every measurable $E_0 \subset \mathbb T^2$ of area $m \in (0, 1]$,*
   $$
   \int_{E_0} \log\|DF(z)\|_{\mathrm{op}}\,dz
   \ \le\ m\left(2 + \log\!\left(1 + \frac{c_{\max}}{m}\right)\right) + 2 K m\log\!\left(1 + \frac{\sqrt{c_V c_H}}{K m}\right)
   \ \le\ m\left(2 + \log\!\left(1 + \frac{c_{\max}}{m}\right)\right) + 2\sqrt{K m}\,(c_V c_H)^{1/4}.
   \tag{10.4}
   $$

*Proof.* **Part 1.** Assume first that all shears $V_k, H_k$ are smooth ($C^\infty(\mathbb T)$). Fix $u > 0$, set $\lambda := \sqrt{u}$, $M_\lambda := \max(\lambda, \lambda^{-1})$, $\varepsilon_\lambda := \varepsilon / M_\lambda$, and conjugate $F$ to $F_\lambda = T_\lambda \circ F \circ T_\lambda^{-1} = H_{K, \lambda} \circ V_{K, \lambda} \circ \cdots \circ H_{1, \lambda} \circ V_{1, \lambda}$ on $\mathbb T^2_\lambda = (\mathbb R/\lambda\mathbb Z) \times (\mathbb R/\lambda^{-1}\mathbb Z)$. Since $d(Fz, Fw) \le M_\lambda d_\lambda(F_\lambda X, F_\lambda Y)$, $d(z, w) \ge M_\lambda^{-1} d_\lambda(X, Y)$, and $\varepsilon = M_\lambda \varepsilon_\lambda \ge M_\lambda^{-1}\varepsilon_\lambda$, we have
$$
\frac{d_\varepsilon(Fz, Fw)}{d_\varepsilon(z, w)}
\ \le\ M_\lambda^2\, \frac{d_{\lambda, \varepsilon_\lambda}(F_\lambda X, F_\lambda Y)}{d_{\lambda, \varepsilon_\lambda}(X, Y)},
$$
where $d_{\lambda, \varepsilon_\lambda}(P, Q) := \max(d_\lambda(P, Q), \varepsilon_\lambda)$. Taking $\log^+$ and integrating against $\pi$ gives $E_\varepsilon(\pi, F) \le m|\log u| + E_{\varepsilon_\lambda}(\pi_\lambda, F_\lambda)$, where $\pi_\lambda := (T_\lambda \times T_\lambda)_\#\pi$ has mass $m$ and marginals $\le \mathrm{Leb}_{\mathbb T^2_\lambda}$.

Now bound a single smooth vertical shear $V_\lambda(X, Y) = (X, Y + \tilde g(X))$ on $\mathbb T^2_\lambda$ with $\tilde g(X) = \lambda^{-1} g(\lambda^{-1} X)$ (cost $c_{V, k} = \int_{\mathbb T}|g'|$, so $\nu := |\tilde g'(X)|\,dX$ has total mass $\lambda^{-1} c_{V, k}$ on $\mathbb R/\lambda\mathbb Z$) against any pair measure $\mu$ of mass $m$ with $\mu_1, \mu_2 \le \mathrm{Leb}_{\mathbb T^2_\lambda}$. For $Z = (X, Y), W = (X', Y') \in \mathbb T^2_\lambda$, letting $\gamma \subset \mathbb R/\lambda\mathbb Z$ be a shortest arc joining $X$ to $X'$ (length $\delta_X = d_{\mathbb R/\lambda\mathbb Z}(X, X') \le d_\lambda(Z, W)$), we have $|\tilde g(X) - \tilde g(X')| \le \nu(\gamma) \le \delta_X\, M^{\mathrm{open}}_{\mathbb R/\lambda\mathbb Z}\nu(X)$, where $M^{\mathrm{open}}_{\mathbb R/\lambda\mathbb Z}\nu(X) := \sup_{I \ni X} \nu(I)/|I|$ over open arcs $I \subset \mathbb R/\lambda\mathbb Z$. Hence $d_\lambda(V_\lambda Z, V_\lambda W) \le (1 + M^{\mathrm{open}}_{\mathbb R/\lambda\mathbb Z}\nu(X))\, d_\lambda(Z, W)$, so
$$
\log^+\frac{d_{\lambda, \varepsilon_\lambda}(V_\lambda Z, V_\lambda W)}{d_{\lambda, \varepsilon_\lambda}(Z, W)}
\ \le\ \log\big(1 + M^{\mathrm{open}}_{\mathbb R/\lambda\mathbb Z}\nu(X)\big).
$$
Rescaling Theorem 4.1 Step 1 from $\mathbb T$ to $\mathbb R/\lambda\mathbb Z$ gives $|\{X \in \mathbb R/\lambda\mathbb Z : M^{\mathrm{open}}_{\mathbb R/\lambda\mathbb Z}\nu(X) > \tau\}| \le \frac{4\nu(\mathbb R/\lambda\mathbb Z)}{\tau} = \frac{4\lambda^{-1} c_{V, k}}{\tau}$ for every $\tau > 0$. Taking the product with $\mathbb R/\lambda^{-1}\mathbb Z$ gives $\mu_1(\{M^{\mathrm{open}}_{\mathbb R/\lambda\mathbb Z}\nu > \tau\}) \le \min\big(m,\, \frac{4 c_{V, k}}{u\tau}\big)$. Splitting the layer-cake integral at $\tau_0 = \frac{4 c_{V, k}}{m u}$ yields $E_{\varepsilon_\lambda}(\mu, V_\lambda) \le \psi_m(\frac{4 c_{V, k}}{u})$, where
$$
\psi_m(t) \ :=\ m\log\!\left(1 + \frac{t}{m}\right) + t\log\!\left(1 + \frac{m}{t}\right) \qquad (t > 0,\ \psi_m(0) := 0).
$$
By symmetry, each horizontal shear $H_{k, \lambda}$ contributes at most $\psi_m(4 u c_{H, k})$. Since $\psi'_m(t) = \log(1 + m/t) > 0$ and $\psi''_m(t) = -\frac{m}{t(t + m)} < 0$, $\psi_m$ is strictly increasing, strictly concave, and subadditive ($\psi_m(a + b) \le \psi_m(a) + \psi_m(b)$). Telescoping $E_{\varepsilon_\lambda}(\pi_\lambda, F_\lambda)$ across the $2 K$ shears and applying Jensen to the $K$ vertical and $K$ horizontal steps gives
$$
E_\varepsilon(\pi, F)
\ \le\ m|\log u| + K\,\psi_m\!\left(\frac{4 c_V}{K u}\right) + K\,\psi_m\!\left(\frac{4 u c_H}{K}\right).
$$
Assume without loss of generality $c_V = c_{\max} \ge c_{\min} = c_H$ (otherwise replace $u$ by $u^{-1}$), and set $u := \frac{4 c_{\max} + m}{\sqrt{16 c_V c_H + m^2}} \ge 1$. Then $|\log u| \le \log(1 + \frac{4 c_{\max}}{m})$, $\frac{4 c_{\max}}{u} \le 4\sqrt{c_V c_H} + m$, and $4 c_{\min} u = \frac{16 c_V c_H + 4 c_{\min} m}{\sqrt{16 c_V c_H + m^2}} \le 4\sqrt{c_V c_H} + m$ (since $(x + y)^2(x^2 + y^2) - (x^2 + x y)^2 = y^2(x + y)^2 \ge 0$ at $x = 4\sqrt{c_V c_H}, y = m$; typo fixed 2026-11-26 21:11 EST per `referee.md` Entry 12 item 41). Monotonicity and subadditivity of $\psi_m$ give
$$
K\,\psi_m\!\left(\frac{4\sqrt{c_V c_H} + m}{K}\right)
\ \le\ K\,\psi_m\!\left(\frac{4\sqrt{c_V c_H}}{K}\right) + K\,\psi_m\!\left(\frac{m}{K}\right),
$$
and $K\psi_m(\frac{m}{K}) = K m\log(1 + \frac{1}{K}) + m\log(1 + K) \le m(1 + \log(1 + K))$. Summing the two directions yields (10.1) for smooth shears; passing to general BV shears by $L^1$ approximation in measure (with bounded continuous integrand $0 \le \log^+\frac{d_\varepsilon(F^{(j)} z, F^{(j)} w)}{d_\varepsilon(z, w)} \le \log\frac{1}{\sqrt{2}\varepsilon}$) proves (10.1) in full generality. Finally, applying $\log(1 + s) \le \sqrt{s}$ at $s = t$ and $s = 1/t$ gives $\log(1 + t) + t\log(1 + 1/t) \le 2\sqrt{t}$ for all $t > 0$; setting $t = \frac{4\sqrt{c_V c_H}}{K m}$ yields $2 K\psi_m(\frac{4\sqrt{c_V c_H}}{K}) \le 8\sqrt{K m}\,(c_V c_H)^{1/4}$, proving (10.2).

**Part 2.** Taking the scale-$\varepsilon$ matching $\tilde\pi$ of mass $m = \kappa/8$ gives $\frac{1}{2} m L = \frac{\kappa}{16} L < \frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \le E_\varepsilon(\tilde\pi, F^{-1})$, and $F^{-1}$ also has at most $2 K$ direction phases with costs $c_V, c_H$. For $L \ge 128$ and $1 \le K \le L/128$:
- $2 + 2\log(1 + K) \le 2 + 2\log(1 + L/128) \le \frac{L}{8}$ (at $L = 128$, $2 + 2\log 2 < 16$, and $\frac{d}{dL}(2 + 2\log(1 + L/128)) < \frac{1}{8}$);
- $8\sqrt{c_V c_H}\log(1 + \frac{K m}{4\sqrt{c_V c_H}}) \le 2 K m \le \frac{1}{64} m L$ (since $\log(1 + y) \le y$).

Subtracting these from (10.1) leaves $m\log(1 + \frac{4 c_{\max}}{m}) + 2 K m\log(1 + \frac{4\sqrt{c_V c_H}}{K m}) > (\frac{1}{2} - \frac{1}{8} - \frac{1}{64}) m L = \frac{23}{64} m L > \frac{1}{3} m L$. Hence one of the two terms exceeds $\frac{1}{6} m L$, yielding the stated dichotomy.

**Part 3.** Conjugating $DF(z)$ by $T_{\sqrt{u}} = \operatorname{diag}(\sqrt{u}, 1/\sqrt{u})$ and using submultiplicativity of $\|\cdot\|_{\mathrm{op}}$ together with $\log\left\|\begin{pmatrix} 1 & 0 \\ s & 1 \end{pmatrix}\right\|_{\mathrm{op}} = \operatorname{arcsinh}(|s|/2) \le \log(1 + |s|)$ gives, for every $u > 0$,
$$
\log\|DF(z)\|_{\mathrm{op}}
\ \le\ |\log u| + \sum_{k=1}^K \log\!\left(1 + \frac{|\alpha_k(z)|}{u}\right) + \sum_{k=1}^K \log\!\big(1 + u\,|\beta_k(z)|\big),
$$
where $\alpha_k(z) = g'_k(x_{k-1}(z))$ and $\beta_k(z) = h'_k(y_k(z))$ satisfy $\int_{\mathbb T^2}|\alpha_k| = c_{V, k}$, $\int_{\mathbb T^2}|\beta_k| = c_{H, k}$.

For (10.3), squaring via $(a + b + c)^2 \le 3(a^2 + b^2 + c^2)$, applying Cauchy–Schwarz to each $K$-term sum, and using $(\log(1 + t))^2 \le t$ gives
$$
\int_{\mathbb T^2} \big(\log\|DF\|_{\mathrm{op}}\big)^2\,dz
\ \le\ 3(\log u)^2 + 3 K\left(\frac{c_V}{u} + u c_H\right).
$$
Choosing $u = \frac{c_{\max} + 1/K}{\sqrt{c_V c_H + 1/K^2}}$ (for $c_V \ge c_H$, else $u^{-1}$) gives $|\log u| \le \log(1 + K c_{\max})$ and $\frac{c_{\max}}{u} + c_{\min} u \le 2\sqrt{c_V c_H} + \frac{2}{K}$, proving (10.3).

For (10.4), integrating over $E_0$ (area $m$) and applying Jensen on each $E_{k-1}', E_k$ (area $m$) and concavity of $\log(1 + t)$ across $k = 1, \dots, K$ gives
$$
\int_{E_0} \log\|DF\|_{\mathrm{op}}\,dz
\ \le\ m|\log u| + K m\log\!\left(1 + \frac{c_V}{K m u}\right) + K m\log\!\left(1 + \frac{u c_H}{K m}\right).
$$
Setting $u = \frac{c_{\max} + m}{\sqrt{c_V c_H + m^2}}$ (for $c_V \ge c_H$, else $u^{-1}$) gives $|\log u| \le \log(1 + c_{\max}/m)$ and $\frac{c_{\max}}{u}, c_{\min} u \le \sqrt{c_V c_H} + m$. Using $\log(1 + a + b) \le \log(1 + a) + \log(1 + b)$ with $b = 1/K$ adds $2 K m\log(1 + 1/K) \le 2 m$, proving the first inequality of (10.4); $\log(1 + s) \le \sqrt{s}$ gives the second. $\square$

---

### 10.3 Exponential Mixing Lower Bound for Arbitrary Turns + Few Shears [PROVED]

**Corollary 10.3 (Arbitrary multiscale turns with $N_S \le L/128$ shear steps).** *Let $\kappa \in (0, 1/2)$, $\varepsilon \in (0, (\kappa/16)^2)$ ($L := \log(1/\varepsilon) \ge 128$), and let $F = f_N \circ \cdots \circ f_1 \in S_V + S_H + R$ consist of arbitrarily many rectangle half-turns and square quarter-turns ($N_C = \infty$, total turn cost $A_R$) interleaved with $N_S \ge 1$ individual BV shear steps (total shear cost $A_S = c_V + c_H$). If $|F(A_1) \triangle E| \le \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon$, then*
$$
\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon}
\ \le\ 6 A_R + \frac{\kappa}{8} N_S\log\!\left(1 + \frac{32 A_S}{\kappa N_S}\right) + 4 A_S\log\!\left(1 + \frac{\kappa N_S}{32 A_S}\right).
\tag{10.5}
$$
*In particular, whenever $1 \le N_S \le L/128$ and $A_R \le \frac{\kappa L}{200}$, necessarily*
$$
A_S \ >\ \frac{\kappa N_S}{32}\Big(e^{L/(4 N_S)} - 1\Big).
\tag{10.6}
$$

*Proof.* Take the scale-$\varepsilon$ matching $\tilde\pi$ of mass $m = \kappa/8$ so $\frac{\kappa}{8}\log\frac{\kappa}{16\varepsilon} \le E_\varepsilon(\tilde\pi, F^{-1})$, and telescope $E_\varepsilon(\tilde\pi, F^{-1})$ step by step across the factors of $F^{-1}$ (at $u = 1$). Each turn factor contributes at most $6 D_i^2$ by the all-scales crossing-pair bound of Corollary 7.2, and each shear factor of cost $c_k$ contributes at most $\psi_m(4 c_k)$ by Proposition 5.2(2). Summing over all $N_S$ shears by concavity of $\psi_m$ yields (10.5). When $\varepsilon < (\kappa/16)^2$, $1 \le N_S \le L/128$, and $A_R \le \frac{\kappa L}{200}$, we have LHS $> \frac{1}{2} m L$, $6 A_R \le \frac{6}{200}\kappa L = 0.24 m L$, and $4 A_S\log(1 + \frac{\kappa N_S}{32 A_S}) \le m N_S \le \frac{1}{128} m L < 0.008 m L$, leaving $m N_S\log(1 + \frac{32 A_S}{\kappa N_S}) > (0.5 - 0.24 - 0.008) m L > \frac{1}{4} m L$, which rearranges to (10.6). $\square$

---

### 10.4 Numerical Verification of Section 10 and Adversarial Search on `L2-Jac` [NUMERICAL]

1. **Verification of Proposition 10.1, Theorem 10.2, and Corollary 10.3 (`scripts/verify_sec10.c`, `clang -O2 -Wall -Wextra -lm`, 0 warnings):**
   - *Test 1 (Proposition 10.1):* Verified $\sqrt{1 + \phi^4}(1 - \phi^{-2}) = \sqrt{3}$ to $4.44\times 10^{-16}$. Across $r \in \{4, 8, 16, 32, 64\}$ ($50{,}000$ random pairs in $S = (0, \frac{1}{2 r}) \times \mathbb T$ at $\rho = s/100$, exact offset-tracked simulation cross-checked against direct 2-point iteration for $r \le 16$): `viol = 0`, survival fractions $0.9766$–$0.9780$ (theoretical lower bound $0.9769$), pair-stretching integrals $E_{\mathrm{ex}} = 0.3007, 0.3858, 0.4279, 0.4494, 0.4599$ (exceeding the theoretical lower bounds $0.2987, 0.3827, 0.4248, 0.4458, 0.4563$; direct 2-point values at $r = 4, 8, 16$: $0.3007, 0.3858, 0.4263$), and $L^2$-Jacobian lower bounds $1.853, 3.705, 7.410, 14.820, 29.640$ at fixed cost $c_V = 3, A_R = 1$.
   - *Test 2 (Theorem 10.2):* Across $50{,}000$ random $(K, m, c_V, c_H)$ tuples: `0` violations of (10.1) ($\max r = 0.999848$), (10.2) ($\max r = 1.000000$), (10.3) ($\max r = 1.000000$), and (10.4) ($\max r = 0.999902$). Across $50{,}000$ mixing-dichotomy trials ($6{,}516$ active): `0` violations.
   - *Test 3 (Corollary 10.3):* Across $50{,}000$ trials ($721$ active): `0` violations of (10.6).
2. **Adversarial hill-climbing on scale-invariant `L2-Jac` (`scripts/opt_l2jac.c` and `scripts/explore_pq.c`):**
   Testing the scale-invariant pure-$S_V + S_H$ conjecture $R_{\mathrm{diag}} := \frac{\int_{\mathbb T^2}(\log^+\max(|a|, |d|))^2\,dz}{c_V c_H} \le C$ (proved with $C = 1$ for $m_{\mathrm{sw}} \le 3$), $R_{\mathrm{op}} := \frac{\int (\log\|DF\|_{\mathrm{op}})^2\,dz}{1 + c_V c_H + c_{\max}}$, and the positive upper-solution ratio $R_{\mathrm{pos}} := \frac{\int (\log\max(\overline P, \overline Q))^2\,dz}{1 + c_V c_H + c_{\max}}$ across invariant signed localized cat maps ($r = 5..30$), 30-round hyperbolic flows, 20-round strip sawtooths, and $15 \times 80 = 1{,}200$ coordinate-ascent hill-climbing steps on 20-switch flows (40k quadrature evaluation): every tested pure $S_V + S_H$ flow remained bounded with $\max R_{\mathrm{diag}} = 0.4102$, $\max R_{\mathrm{op}} = 0.4965$, and $\max R_{\mathrm{pos}} = 0.8474$.


---

## 11. Maximal-in-Time Pair-Stretching, Turn-Footprint Lower Bound, and Synthesis of Necessary Conditions (2026-11-26 20:37 EST)

This section upgrades the moving-disk shear estimates of Sections 6 and 9 to **maximal-in-time** bounds (valid simultaneously over all intermediate steps $0 \le k \le N$, hence under arbitrary pair-dependent stopping times $\tau(z, w)$), halves the single-scale constants of Theorems 6.2 and 6.4 via a single-disk argument, and deduces two universal consequences for full $S_V + S_H + R$ ($K = \infty, m_{\mathrm{sw}} = \infty, N_C = \infty$): the **first-turn-hit contraction barrier** and the **sharp turn-footprint lower bound**.

---

### 11.1 Maximal-in-Time Pure-Shear Bounds and Turn-Footprint Inequality in Full $S_V + S_H + R$ [PROVED]

**Theorem 11.1 (Maximal-in-time pair-stretching and turn-footprint lower bound).**
1. *(Maximal-in-time single-scale bound in pure $S_V + S_H$)* *Let $F = f_N \circ \cdots \circ f_1 \in S_V + S_H$ be any finite composition of vertical and horizontal BV shears ($m_{\mathrm{sw}} = \infty$, costs $c_V, c_H \ge 0$, $c_{\max} := \max(c_V, c_H)$), with partial compositions $F_k := f_k \circ \cdots \circ f_1$ ($F_0 := \mathrm{id}$). For every $\rho \in (0, 1/4]$, every $\varepsilon > 0$, and every pair measure $\pi$ on $\mathbb T^2 \times \mathbb T^2$ of mass $m \in (0, 1]$ with $\pi_1, \pi_2 \le \mathrm{Leb}$,*
   $$
   \iint_{\{d(z, w) \ge 2\rho\}} \max_{0 \le k \le N} \log^+\frac{\rho}{\max(d(F_k z, F_k w),\, \varepsilon)}\,d\pi(z, w)
   \ \le\ m\left(24 + \log\!\left(1 + \frac{c_{\max}}{m}\right)\right) + 22\sqrt{c_V\, c_H}.
   \tag{11.1}
   $$
   *(For smooth shear flows $X_t$, $t \in [0, 1]$, the same bound holds with $\sup_{t \in [0, 1]}$ in place of $\max_{0 \le k \le N}$.)*
2. *(Maximal-in-time Whitney-Lipschitz bound in pure $S_V + S_H$)* *Under the hypotheses of Theorem 9.1 (any $\frac{1}{8}$-Lipschitz $\rho : \mathbb T^2 \to [0, 1/4]$),*
   $$
   \iint_{\{d(z, w) \ge \rho(z)\}} \max_{0 \le k \le N} \log^+\frac{\rho(z)}{\max(d(F_k z, F_k w),\, \varepsilon)}\,d\pi(z, w)
   \ \le\ m\left(227 + \log\!\left(1 + \frac{c_{\max}}{m}\right)\right) + 220\sqrt{c_V\, c_H}.
   \tag{11.2}
   $$
3. *(First-turn-hit contraction barrier and sharp turn-footprint lower bound in full $S_V + S_H + R$)* *Let $\kappa \in (0, 1/2)$, $\varepsilon \in (0, \kappa/32)$, and let $F = f_N \circ \cdots \circ f_1 \in S_V + S_H + R$ (arbitrary $K, m_{\mathrm{sw}}, N_C$, shear costs $c_V, c_H$, partial maps $F_k := f_k \circ \cdots \circ f_1$) satisfy $|F(A_1) \triangle E| \le \kappa/8$ for a set $E$ that is $\kappa$-mixed at scale $\varepsilon$. Let $\pi$ be the scale-$\varepsilon$ matching of mass $\kappa/8$ ($\pi_1, \pi_2 \le \mathrm{Leb}$, $d(z, w) \ge \kappa/16$, $d(Fz, Fw) < \varepsilon$ for $\pi$-a.e. $(z, w)$), and define the first turn-hit time $\tau_1(z, w) := \min(\{k \in \mathcal C : F_{k-1}(z) \in \overline{\Omega_k} \text{ or } F_{k-1}(w) \in \overline{\Omega_k}\} \cup \{N + 1\})$ and the turn-footprint area $A_{\mathrm{foot}}(F) := \big|\bigcup_{k \in \mathcal C} F_{k-1}^{-1}(\overline{\Omega_k})\big| \le \min(1, A_{\mathrm{area}}(F))$.*
   - *(a) First-turn-hit contraction barrier (for arbitrary $A_{\mathrm{foot}} \le 1$):*
     $$
     \iint \max_{0 \le k < \tau_1(z, w)} \log^+\frac{\kappa/32}{\max(d(F_k z, F_k w),\, \varepsilon)}\,d\pi(z, w)
     \ \le\ \frac{\kappa}{8}\left(24 + \log\!\left(1 + \frac{8 c_{\max}}{\kappa}\right)\right) + 22\sqrt{c_V\, c_H}.
     \tag{11.3}
     $$
   - *(b) Sharp turn-footprint lower bound:* *Whenever $A_{\mathrm{foot}}(F) < \frac{\kappa}{16}$, setting $m_* := \frac{\kappa}{8} - 2 A_{\mathrm{foot}}(F) > 0$,*
     $$
     m_*\log\frac{\kappa}{32\varepsilon}
     \ \le\ m_*\left(24 + \log\!\left(1 + \frac{c_{\max}}{m_*}\right)\right) + 22\sqrt{c_V\, c_H},
     \tag{11.4}
     $$
     *independently of $A_R, A_{\mathrm{area}}, N_C, K$, and $m_{\mathrm{sw}}$. In particular, any composition of cost $o_\kappa(L)$ must satisfy $A_{\mathrm{foot}}(F) > \frac{\kappa}{32}$; and at $A_{\mathrm{foot}}(F) = 0$ (pure $S_V + S_H$), (11.4) sharpens Theorem 6.2 (6.4) by a factor of $2$.*

*Proof.*
**Part 1.** Assume first that every $f_k$ is smooth ($C^\infty(\mathbb T)$), realized by a piecewise-smooth shear flow $X_t$ ($t \in [0, 1]$) with $X_{t_k} = F_k$. Fix $u > 0$, set $\lambda := \sqrt{u}$, $M_\lambda := \max(\lambda, \lambda^{-1})$, and rescale to $\mathbb T^2_\lambda$ via $T_\lambda(x, y) = (\lambda x, \lambda^{-1} y)$ with flow $X_t^\lambda := T_\lambda \circ X_t \circ T_\lambda^{-1}$ and radius $\rho_\lambda := \rho / M_\lambda \le \frac{1}{4 M_\lambda}$.

For any $(z, w)$ with $d(z, w) \ge 2\rho$, write $X = T_\lambda z$, $Y = T_\lambda w$; then $d_\lambda(X, Y) \ge \frac{1}{M_\lambda} d(z, w) \ge 2\rho_\lambda$. For every center $c \in B_{\rho_\lambda}(X) \subset \mathbb T^2_\lambda$, $d_\lambda(Y, c) \ge d_\lambda(X, Y) - d_\lambda(X, c) > \rho_\lambda$, so $Y \notin B_{\rho_\lambda}(c) =: D_0(c)$. Since $X_t^\lambda$ is a diffeomorphism of $\mathbb T^2_\lambda$, for every $t \in [0, 1]$ we have $X_t^\lambda(X) \in D_t(c) := X_t^\lambda(B_{\rho_\lambda}(c))$ and $X_t^\lambda(Y) \notin D_t(c)$, hence
$$
d(X_t z, X_t w) \ \ge\ \frac{1}{M_\lambda}\, d_\lambda(X_t^\lambda X, X_t^\lambda Y) \ \ge\ \frac{1}{M_\lambda}\, r_t(X, c),
$$
where $r_t(X, c) := \operatorname{dist}_\lambda(X_t^\lambda X, D_t(c)^c) \le \rho_\lambda$ (since $|D_t(c)| = \pi\rho_\lambda^2$ and $\rho_\lambda \le \frac{1}{4 M_\lambda}$). Because $s \mapsto \log r_s(X, c)$ is uniformly Lipschitz on $[0, 1]$ for a.e. $(X, c)$ with $X \in B_{\rho_\lambda}(c)$,
$$
\log^+\frac{\rho}{\max(d(X_t z, X_t w), \varepsilon)}
\ \le\ \log\frac{M_\lambda\rho_\lambda}{M_\lambda^{-1} r_t(X, c)}
\ =\ |\log u| + \log\frac{\rho_\lambda}{r_0(X, c)} + \int_0^t \left(-\frac{d}{ds}\log r_s(X, c)\right) ds
\ \le\ |\log u| + \log\frac{\rho_\lambda}{r_0(X, c)} + \int_0^1 \left|\frac{d}{ds}\log r_s(X, c)\right| ds.
$$
The right-hand side is independent of $t \in [0, 1]$ and nonnegative. Taking $\sup_{t \in [0, 1]}$ (which dominates $\max_{0 \le k \le N}$), averaging over $c \in B_{\rho_\lambda}(X)$, and integrating against $\mu_1 := (T_\lambda)_\# \pi_1 \le \mathrm{Leb}_{\mathbb T^2_\lambda}$ (density $f \in [0, 1]$, mass $m$) gives
$$
\iint_{\{d(z, w) \ge 2\rho\}} \sup_{t \in [0, 1]} \log^+\frac{\rho}{\max(d(X_t z, X_t w), \varepsilon)}\,d\pi(z, w)
\ \le\ m\left(\frac{3}{2} + |\log u|\right) + \int_0^1 \frac{1}{\pi\rho_\lambda^2}\int_{\mathbb T^2_\lambda} \int_{B_{\rho_\lambda}(c)} \left|\frac{d}{ds}\log r_s(X, c)\right| dX\,dc\,ds,
$$
where we used $2\int_0^1 s\log\frac{1}{1-s}\,ds = \frac{3}{2}$, $f \le 1$, and Tonelli's theorem. Changing variables $Z = X_s^\lambda(X) \in D_s(c)$ and applying Cooperman's slice bound on $\mathbb T^2_\lambda$ (Lemma 6.1 and `refs/neon-notes.md` Theorem 3.5 Case A) bounds the triple integral by $11(c_V / u + u c_H)$. Optimizing at $u = \frac{c_{\max} + m}{\sqrt{c_V c_H + m^2}}$ (for $c_V \ge c_H$, else $u^{-1}$) gives $|\log u| \le \log(1 + c_{\max}/m)$ and $11(c_V / u + u c_H) \le 22(\sqrt{c_V c_H} + m)$; since $\frac{3}{2} + 22 = 23.5 < 24$, this proves (11.1) for smooth shears.

For general BV shears, approximate each $f_k$ in $L^1(\mathbb T)$ by smooth shears $f_k^{(j)}$ of non-increasing total variation. Since $N$ is finite, passing to a subsequence gives $F_k^{(j)}(z) \to F_k(z)$ and $F_k^{(j)}(w) \to F_k(w)$ for $\pi$-a.e. $(z, w)$ and all $k = 0, \dots, N$ simultaneously; dominated convergence on the bounded continuous integrand $\max_{0 \le k \le N} \log^+\frac{\rho}{\max(d(F_k^{(j)} z, F_k^{(j)} w), \varepsilon)} \in [0, \log^+\frac{\rho}{\varepsilon}]$ yields (11.1).

**Part 2.** In Step 3 of Theorem 9.1, for every $t \in [0, 1]$ and $X \in Q \in \mathcal W_\gamma$,
$$
\log\frac{r_{Q(X)}}{r^{(\gamma)}(t, X_t(X))}
\ \le\ \log\frac{r_{Q(X)}}{r^{(\gamma)}(0, X)} + \int_0^1 \left|\frac{d}{ds}\log r^{(\gamma)}(s, X_s(X))\right| ds.
$$
Taking $\sup_{t \in [0, 1]}$ before integrating against $f_\gamma$ leaves (9.3)–(9.4) and the $u = 4^n$ optimization completely unchanged, and the same finite-subsequence dominated convergence argument passes (11.2) to BV shears.

**Part 3.** Let $S_k \in S_V + S_H$ ($k = 0, \dots, N$) denote the pure shear composition obtained from $F_k$ by omitting all turn factors ($j \in \mathcal C$, $j \le k$). By induction on $k < \tau_1(z, w)$, neither $F_{j-1}(z)$ nor $F_{j-1}(w)$ lies in $\overline{\Omega_j}$ for any turn $j \le k$, so $F_k(z) = S_k(z)$ and $F_k(w) = S_k(w)$ for all $0 \le k < \tau_1(z, w)$. Applying (11.1) to the pure shear composition $S_N$ (whose partial compositions include every $S_k$, $0 \le k \le N$, with the same shear costs $c_V, c_H$) with $\rho := \kappa/32 < 1/64$ (so $d(z, w) \ge \kappa/16 = 2\rho$ for $\pi$-a.e. $(z, w)$) immediately yields (11.3).

For (11.4), let $B_{\mathrm{free}} := \{(z, w) : \tau_1(z, w) = N + 1\} = U_{\mathrm{foot}}(F)^c \times U_{\mathrm{foot}}(F)^c$. Since $\pi_1, \pi_2 \le \mathrm{Leb}$, $\pi(B_{\mathrm{free}}^c) \le \pi_1(U_{\mathrm{foot}}) + \pi_2(U_{\mathrm{foot}}) \le 2 A_{\mathrm{foot}}(F)$, so $m_0 := \pi(B_{\mathrm{free}}) \ge \frac{\kappa}{8} - 2 A_{\mathrm{foot}}(F) = m_* > 0$. Setting $\pi_* := \frac{m_*}{m_0}(\pi \llcorner B_{\mathrm{free}})$ yields a pair measure of exact mass $m_*$ with $\pi_{*, 1}, \pi_{*, 2} \le \mathrm{Leb}$ on which $S_N(z) = F(z)$, $S_N(w) = F(w)$, $d(z, w) \ge 2\rho$, and $d(S_N z, S_N w) < \varepsilon$ $\pi_*$-a.e. Applying (11.1) to $S_N$ and $\pi_*$ at $\rho = \kappa/32$ gives (11.4). $\square$

---

### 11.2 Numerical Verification of Section 11 [NUMERICAL]

Executed in `scripts/verify_sec11.c` (`clang -O2 -Wall -Wextra -lm`, 0 warnings):
1. **Test 1 (Constants of (11.1)):** Across $50{,}000$ random $(m, c_V, c_H)$ tuples: `0` violations, $\max\mathrm{val}/\mathrm{rhs} = 1.000000$.
2. **Test 2 (Direct Monte Carlo check of Maximal-in-Time (11.1)):** On a $20$-step oscillatory cat-and-uncat map ($5$ rounds of $H_1 \circ V_1$ followed by $5$ inverse rounds, $c_V = c_H = 10$, $m = 0.25$, $\rho = 0.0625$, pairs separated by $0.25\, v_-$ along the contracting eigenvector of $H_1 \circ V_1$, $50{,}000$ samples): final contraction $E_{\mathrm{final}} = 0.00000$, while peak maximal-in-time contraction $E_{\max} = 0.85646 \le \mathrm{rhs} = 226.93$ (ratio $0.00377$).
3. **Test 3 (First-turn-hit barrier (11.3)):** On a $6$-round hybrid map combining $[0, 0.2]^2$ quarter-turns with $H_1 \circ V_1$ ($\kappa = 0.25, \rho = \kappa/32, m = \kappa/8$, $50{,}000$ samples, $47.8\%$ hit fraction): $E_{\text{before }\tau_1} = 0.03859 \le \mathrm{rhs} = 132.91$ (ratio $0.00029$).

---

### 11.3 Synthesis: Proved Necessary Conditions for $o(L/\log L)$ Mixing in Balanced $S_V + S_H + R$, Sharp Obstructions, and Remaining Open Frontier [PROVED]

Collecting our verified theorems across Sections 4–11, any composition $F \in S_V + S_H + R$ that $\kappa$-mixes $A_1$ to scale $\varepsilon$ ($L = \log(1/\varepsilon)$) at total cost $M = A_R + c_V + c_H = o(L/\log L)$ **must simultaneously satisfy all 8 proved constraints**:

| # | Necessary condition for cost $M = o(L/\log L)$ | Source (all verified in `referee.md` through §9; §§10–11 new) |
|---|---|---|
| 1 | $c_V + c_H = \omega(\log L)$, $A_{\mathrm{area}} = \omega(\log L)$, $J_{\mathrm{occ}} = \omega(\log L)$, and $S_{\mathrm{eff}}(c_V + c_H) = \Omega(L)$ | Theorem 5.1 & `refs/neon-notes.md` Thm 5.8 |
| 2 | $m_{\mathrm{sw}} = L^{\omega(1)}$ shear direction switches (superpolynomial in $L$) | Theorem 4.1 (`refs/neon-notes.md` Thm 5.11) |
| 3 | $N_S > L/128$ individual shear steps (since $N\mapsto N(e^{L/(4N)} - 1)$ is decreasing, for $N_S \le L/128$ and $A_R \le \kappa L/200$, Corollary 10.3 forces $A_S > \frac{\kappa L}{4096}(e^{32}-1) > 10^{10}\kappa L$; strengthened 2026-11-26 21:11 EST per `referee.md` Entry 12 item 42) | Corollary 10.3 |
| 4 | $N_C \ge \varepsilon^{-2 + o(1)}$ tiny turns | `refs/neon-notes.md` Cor 3.6b |
| 5 | Either $1 + \min(c_V, c_H) = \Omega_\kappa(L^2 / M^3)$ or $A_{\mathrm{qtr}} = \Omega_\kappa(L / (M \log L))$ | Theorem 6.3 |
| 6 | At least $K = \Omega_\kappa(L / M)$ turn-shear alternations, and non-separable Hellinger overlap $\sum_{r=1}^K \sqrt{a_r s_r} > \frac{\kappa\sqrt{L}}{3{,}840}$ across *every* coarse partition into $K \le \min\big(\frac{L}{192}, \frac{\kappa L}{1{,}843{,}200 M}\big)$ blocks | Corollary 7.2 & Corollary 8.3 |
| 7 | Turn-footprint area $A_{\mathrm{foot}}(F) > \frac{\kappa}{32}$, and average contraction before first turn hit $\tau_1(z, w)$ is $O(\kappa\log(1 + c_{\max}/\kappa) + \sqrt{c_V c_H}) = o(L)$ | Theorem 11.1 |
| 8 | Smooth interior stretching (for $C^1$ shears) satisfies $\int_{\mathbb T^2}\log\|DF\|_{\mathrm{op}}\,dz \le \frac{1}{2}(c_V + c_H) = o(L)$ (so bulk $C^1$ stretching is exponentially too small to mix to $\varepsilon$; clarified 2026-11-26 21:11 EST per `referee.md` Entry 12 item 44) | Theorem 9.2(1) |

In addition, three **proved sharp obstructions** delineate exactly which proof strategies cannot succeed:
- **Proposition 5.2:** Localized single-shear pair-stretching obeys $m\log(1 + \frac{4 c}{m}) + 4 c\log(1 + \frac{m}{4 c})$ (sharp as $c \ll m$), refuting naive $m\log(1 + c/m) + c\sqrt{m}$.
- **Proposition 5.3:** Pushing a moving disk of radius $\rho$ through a turn of diameter $D \ll \rho$ incurs an unavoidable signed loss $\ge \frac{1}{250} D\rho$.
- **Proposition 10.1:** The stacked quarter-turn strip map $F_r \in S_V + R$ ($c_V = 3, A_R = 1, m = \frac{1}{2 r} \to 0$) refutes `L2-Jac`, infinitesimal $\theta$-gain, and single-scale finite-scale $\theta$-gain whenever quarter-turns appear inside a band.

**Exact remaining frontier:**
1. *Pure $S_V + S_H$ (and $S_V + S_H + R_{\mathrm{half}}$) at $m_{\mathrm{sw}} = \infty$:* Prove the scale-invariant $L^2$-Jacobian inequality $\int_{\mathbb R^2}(\log^+\max(|a|, |d|))^2\,dz \le C c_V c_H$ (proved with $C = 1$ for $m_{\mathrm{sw}} \le 3$ in Theorem 9.2(3), bounded for every fixed $m_{\mathrm{sw}} = O(1)$ in Theorem 10.2(3), and supported with ratio $\le 0.42$ under adversarial hill-climbing in §10.4) and its finite-scale single-band $\theta$-gain counterpart — which by §9.4 would immediately improve Question A below $\sqrt{L}$, Corollary 7.2 to $\Omega(L/\sqrt{K})$, and balanced $S_V + S_H + R_{\mathrm{half}}$ unconditionally to $\Omega(L^{\frac{1}{2-\theta}})$ (up to $L^{2/3}$ at $\theta = \frac{1}{2}$).
2. *Full balanced $S_V + S_H + R$ with quarter-turns:* By Proposition 10.1, breaking $\Omega(\sqrt{L})$ unconditionally when quarter-turns are present cannot pass through a single-band $m_q^\theta$ estimate; it requires a genuinely multi-scale / cross-band charging mechanism (analogous to the turn-hit segment decomposition of `refs/turns-and-shears.tex`, but capable of controlling pure 2D $S_V + S_H$ segments between turn hits).


---

## 12. Isochronous Nested-Ellipse Flows, Exact Small-Case Costs, and $\Omega(J)$ Lower Bounds for Interleaved Multi-Width Smooth Turns & Exchanges (2026-11-26 21:15 EST)

Following the supervisor's new lead — testing whether Neon's smooth isochronous nested-ellipse Hamiltonian flow (`refs/neon-notes.md` §7.10, Theorem 7.8) or any other smooth divergence-free flow can perform the turns ($Q_I$) or exchanges ($E_I$) of $J$ widths simultaneously at total cost $o(J)$ while preserving the interleaving required to bypass `refs/neon-notes.md` Corollary 4.2 — we carry out exact small-case smooth cost computations (§12.1) and prove four complementary structural theorems (§§12.2–12.5):
1. **Exact small-case costs (`scripts/verify_sec12.c`, §12.1 `[NUMERICAL]`):** We compute exact analytic-Hessian smooth costs of (a) Neon's isochronous nested-ellipse flow $\psi_{\mathrm{ell}}$ ($\Theta(\sqrt{J})$ scaling: $9.066$ at $J=2$ to $15.577$ at $J=48$) vs. an improved uniform-$O(1)$ isochronous nested-ellipse flow $\psi_{\mathrm{ell}}^*$ (converging to $7.373$ at $R_1 = 2^{48}$); (b) the rounded-square $H_p$ realization of `refs/sweeping-parallel-bands.tex` for $(B, J) \in \{4, 8\} \times \{1, 2, 3, 4\}$ (matching discrete $\max(s_1, s_2)^2$ cost $15 J$ and exact smooth cost $\approx 152.8 J$ at $p = 16$); and (c) simultaneous multi-scale checkerboard superpositions — where static superposition suffers complete **advective decoherence** ($L^1$ distance $0.0713$ from $T_2$ vs. $0.0300$ from coarse $Q_1$ alone), while the exact comoving pushforward flow $X_t = X_t^{(1)} \circ \cdots \circ X_t^{(J)}$ dips via Khintchine cancellation to $0.765\times$ sequential at $J = 4$ before **exploding exponentially** past sequential cost at $J = 8$ ($1.059\times$, Layer 8 reaching $4.90\times$ Layer 1) due to intermediate non-rigid square distortion ($\|D X_{1/2}^{(\infty)}\|_{\mathrm{op}} = \phi$).
2. **Isochronous nested-ellipse sharpening & steady-flow obstructions (Theorem 12.1 `[PROVED]`):** We prove analytically that $\psi_{\mathrm{ell}}^*$ achieves exact half-turns across arbitrary scale ratio $R_1 = 2^J$ at **uniform $O(1)$ smooth cost** independent of $J$, and simultaneously prove **why** neither $\psi_{\mathrm{ell}}^*$ nor *any* steady autonomous smooth divergence-free flow can perform $J$ widths of area-$\Theta(1)$ turns: every steady flow partitions $\mathbb T^2$ into disjoint orbit-diameter shells ($\sum_{j=1}^J |S_j| \le 1$), and $90^\circ$ isochronous quarter-turns on nested ellipses force $a(\lambda) \equiv b(\lambda)$ (zero aspect-ratio variation).
3. **Exact box-turn and strip-exchange lower bounds (Proposition 12.2 `[PROVED]`):** Any smooth divergence-free flow supported in a $w \times h$ box executing a half-turn costs $\ge (1 - \frac{2\gamma}{w h})\max(w, h)^2$ (matching `refs/sweeping-parallel-bands.tex` Lemma 2 up to an absolute constant and proving $C_1(R) \ge c R_1$ for any smooth realization of Neon's `psi_unit`), a square quarter-turn costs $\ge \frac{2\sqrt{2}}{3}(1 - \frac{3\gamma}{\ell^2})\ell^2$, and *any* strip exchange $E_I$ inside $[0, 2\ell]\times\mathbb T$ — even without cutting into rows of height $\ell$ — costs $\ge 2\sqrt{2}(\ell - \gamma)$.
4. **Unconditional global exchange lower bound across single/multiple fronts (Theorem 12.3 `[PROVED]`):** Upgrading Theorem 1.2, any global smooth divergence-free field $b_{\mathrm{rest}}$ (isochronous, non-local, simultaneous, time-dependent) obeys an instantaneous **bidirectional exchange flux bound** completely invariant under arbitrary oscillating rigid drifts $\bar v_1(t)$ and front speeds $\gamma'(t)$, plus a weighted multi-front crossing bound forcing $\operatorname{cost}(b_{\mathrm{rest}}) \ge \frac{4}{\sqrt{3}}(2 J - 1 - \frac{4}{B - 1} - \eta) = \Omega(J)$ for the exchanges of `refs/sweeping-parallel-bands.tex`.
5. **Space-time localized displacement rigidity & $\Omega(J / M_{\mathrm{ov}})$ lower bound for interleaved smooth schemes (Lemma 12.4, Theorem 12.5, Corollary 12.6 `[PROVED]`):** Generalizing `refs/neon-notes.md` Proposition 4.1 and Corollary 4.2 to **anisotropic space-time tubes** $\mathcal T_{j, \alpha}$ (horizontal halo $\kappa_0\ell_j$, vertical halo $\frac{5}{8}\ell_j$), we prove $\operatorname{cost}(b) \ge c(\theta_0, \kappa_0)\,\frac{J}{M_{\mathrm{ov}}}$ for *arbitrary* interleaved multi-width smooth divergence-free schemes of space-time tube overlap multiplicity $M_{\mathrm{ov}}$. In `refs/sweeping-parallel-bands.tex` (for all $B \ge 8$, $J \ge 1$, and global error $\eta \le \frac{1}{16}$), the interior active column tubes ($2\ell_j \le e \le 1 - 2\ell_j$) have **exact space-time disjointness $M_{\mathrm{ov}} = 1$** and **zero intersection with all smoothed shears $S_t$** (missing both the moving front $x = t$ and the return edge $x = 0 \equiv 1$), yielding unconditional $\Omega(J)$ lower bounds both for the turns alone ($\operatorname{cost}(b_{\mathrm{turns}}) \ge \frac{7}{928} J$) and for the combined turn-and-exchange flow ($\operatorname{cost}(b_{\mathrm{turns+exch}}) \ge \frac{3}{664} J - \frac{3}{1162}$). Thus any smooth divergence-free scheme performing $J$ widths of turns at cost $o(J)$ **must** force space-time tube overlap $M_{\mathrm{ov}} = \omega(1)$ (which §12.1 and §12.6 show collides directly with advective decoherence and non-rigid intermediate distortion).

---

### 12.1 Exact Small-Case Smooth Costs and Multi-Width Superposition Tests [NUMERICAL — 2026-11-26 21:15 EST]

All computations were executed in compiled C (`scripts/verify_sec12.c`, `clang -O2 -Wall -Wextra -lm`, $0$ warnings, exact analytic Hessians with adaptive multi-zone quadrature).

#### 1. Exact smooth cost $\int_{\Omega_1}|D^2\psi|_F\,dX\,dY$ of a single isochronous nested-ellipse half-turn ($R_1 = 2^J$, $J \in \{2,\dots,48\}$)

Using 5-zone adaptive quadrature ($\lambda \in [0,\frac18], [\frac18,\frac14], [\frac14,\frac34], [\frac34,\frac78]$ with cubic clustering near $\lambda = \frac14$ and $\frac{\pi}{2} - \theta = \frac{\pi}{2} s^6$ resolving the top boundary layer down to $r^{-1/2} \sim 2^{-24}$):

| $J$ ($R_1 = 2^J$) | Neon Mode A (`[1/4,3/4]`) | Neon Mode A **TOTAL** | Mode B $b = b_0 + \frac12 a$ (`[1/8,1/4]`) | Mode B (`[1/4,3/4]`) | Mode B **TOTAL** (`XX`, `XY`, `YY`) |
|---|---|---|---|---|---|
| $2$ ($4$) | $2.670$ | **$9.066$** | $1.154$ | $1.484$ | **$6.596$** ($4.65,\ 1.50,\ 2.12$) |
| $4$ ($16$) | $3.627$ | **$10.017$** | $1.112$ | $1.894$ | **$6.904$** ($4.89,\ 1.59,\ 2.12$) |
| $8$ ($256$) | $4.789$ | **$11.178$** | $1.180$ | $2.180$ | **$7.240$** ($5.20,\ 1.61,\ 2.12$) |
| $16$ ($65{,}536$) | $6.172$ | **$12.562$** | $1.220$ | $2.273$ | **$7.371$** ($5.33,\ 1.61,\ 2.12$) |
| $24$ ($1.68\times 10^7$) | $7.147$ | **$13.536$** | $1.223$ | $2.279$ | **$7.380$** ($5.34,\ 1.61,\ 2.12$) |
| $32$ ($4.29\times 10^9$) | $7.929$ | **$14.319$** | $1.215$ | $2.280$ | **$7.372$** ($5.33,\ 1.61,\ 2.12$) |
| $48$ ($2.81\times 10^{14}$) | $9.188$ | **$15.577$** | $1.215$ | $2.280$ | **$7.373$** ($5.33,\ 1.61,\ 2.12$) |

- Neon's Mode A (`[0,1/8]=0.617`, `[1/8,1/4]=0.900`, `[3/4,7/8]=4.872`) grows steadily as $\Theta(\sqrt{J})$ on $[\frac14, \frac34]$, whereas our optimized Mode B (`[0,1/8]=0.617`, `[3/4,7/8]=3.261`) converges uniformly to **$7.373$** even at aspect ratio $R_1 = 2^{48}$.
- Direct adaptive-step RK4 integration of Mode B at $R_1 = 2^{12}$ ($Y_0 = 0.15$, $X_0 = 0.6\cdot 2^{-(k+2)}$, $k \in \{2, 4, 6, 8\}$, $2393\text{–}2638$ steps) confirmed the exact half-turn $(X(1), Y(1)) = (-X_0, -Y_0)$ with relative $X$-error $\le 1.93\times 10^{-8}$, absolute $Y$-error $\le 1.56\times 10^{-8}$, and zero overshoot $\max_{t\in[0,1]} |X(t)|/X_0 \in [1.0809, 1.0909] < 1.31$ ($0$ failures).

#### 2. Exact 3-zone smooth cost of `refs/sweeping-parallel-bands.tex` turns ($Q_I$) and exchanges ($E_I$)

Using exact analytic Hessians of $H_p(z) = \frac{1}{2}\|z\|_{2p}^2$ on $(-1, 1)^2$ with 3-zone radial quadrature separating inner cutoff, core, and outer cutoff $\varepsilon_{\mathrm{out}} = 0.01/p$:

| $p$ | Bad area frac | Isolated Sq Q-turn / $\ell^2$ | Isolated Sq H-turn / $\ell^2$ | Checkerboard Q-turn / $\ell^2$ (no outer cutoff) | $2\ell\times\ell$ H-turn / $\ell^2$ | One Exchange $E_I$ ($4$ H-turns) / $\ell^2$ |
|---|---|---|---|---|---|---|
| $1$ | $0.2319$ | $4.143$ | $8.287$ | $1.745$ | $22.126$ | $41.476$ |
| $2$ | $0.0841$ | $5.517$ | $11.034$ | $2.475$ | $28.679$ | $54.053$ |
| $4$ | $0.0284$ | $6.604$ | $13.209$ | $3.119$ | $33.695$ | $63.751$ |
| $8$ | $0.0103$ | $7.251$ | $14.502$ | $3.515$ | $36.652$ | $69.480$ |
| $16$ | $0.0048$ | $7.604$ | $15.208$ | $3.737$ | $38.250$ | $72.583$ |
| $32$ | $0.0030$ | $7.792$ | $15.583$ | $3.858$ | $39.091$ | $74.219$ |
| $\infty$ (analytic) | $0$ | $8.000$ | $16.000$ | $4.000$ | $\approx 39.9$ | $\approx 75.9$ |

Exact small-case breakdown of `refs/sweeping-parallel-bands.tex` at $p = 16$ ($\varepsilon_{\mathrm{out}} = 5\times 10^{-4}$, bad area $0.45\%$ per turn), compared with the discrete $\max(s_1, s_2)^2$ weight ($1\cdot\ell^2$ per $Q_I$ plus $2\cdot(4 + 2 + 1)\ell^2 = 14\ell^2$ per active column $\to 15 J$):

| $(B, J)$ | Shear $2 B$ | Turns $Q$ | Exchanges $2 E$ | Last 2 cols | **Total Smooth Cost** | $(\text{Total} - \text{Shear})/J$ | Discrete $\max^2$ weight |
|---|---|---|---|---|---|---|---|
| $(4, 1)$ | $8.00$ | $7.61$ | $72.60$ | $2.000$ | **$90.20$** | $82.20$ | $8.00$ |
| $(4, 2)$ | $8.00$ | $15.21$ | $199.65$ | $2.500$ | **$225.36$** | $108.68$ | $21.25$ |
| $(4, 3)$ | $8.00$ | $22.82$ | $340.31$ | $2.625$ | **$373.75$** | $121.92$ | $35.81$ |
| $(4, 4)$ | $8.00$ | $30.42$ | $484.37$ | $2.656$ | **$525.45$** | $129.36$ | $50.70$ |
| $(8, 1)$ | $16.00$ | $7.61$ | $108.90$ | $2.000$ | **$134.50$** | $118.50$ | $11.50$ |
| $(8, 2)$ | $16.00$ | $15.21$ | $249.56$ | $2.250$ | **$283.02$** | $133.51$ | $26.06$ |
| $(8, 3)$ | $16.00$ | $22.82$ | $394.19$ | $2.281$ | **$435.29$** | $139.76$ | $41.01$ |
| $(8, 4)$ | $16.00$ | $30.42$ | $539.32$ | $2.285$ | **$588.03$** | $143.01$ | $56.00$ |

Asymptotically at large $B$, per-width smooth cost at $p = 16$ is $7.61$ (turns $Q$) $+ 145.20$ (exchanges $2 E$) $= 152.80$ per width (matching $15.00$ per width in discrete $\max(s_1, s_2)^2$ units).

#### 3. Testing simultaneous multi-width checkerboard superpositions: Khintchine cancellation vs. advective decoherence & comoving Lyapunov blowup

An alternating checkerboard of $+90^\circ$ and $-90^\circ$ rounded-square turns ($H_p$) has continuous velocity across all square edges (cutting per-width smooth cost in half, from $8$ to $4$, and giving mean-zero $D^2\psi_j$). Evaluating the **static superposition** $\psi_J = \sum_{j=1}^J \psi_{\mathrm{chk}, j}$ ($B = 4$, `explore_multiwidth.c` Part 3a) indeed exhibits sublinear Khintchine cancellation ($p = 8$: $3.591, 5.139, 7.793, 11.734$ at $J = 1, 2, 4, 8$, i.e. $0.409\times$ linear; scaling $\asymp \sqrt{J p}$). However, **both** dynamical realizations of simultaneous multi-width turns fail:
- **Static superposition $b = b_{M=1} + b_{M=4}$ (`verify_sec12.c` Part 3b, $64\times 64$ grid, 160 RK4 steps, $p = 8$):** The coarse velocity ($\sim \ell_1$) sweeps fine cells ($\ell_2 = \ell_1/4$) rapidly across multiple fine vortices, averaging out the fine rotation (*advective decoherence*): $\|X_1^{\mathrm{sup}} - T_2\|_{L^1} = 0.07132$ (worse than the coarse turn $Q_1$ alone, $\|T_2 - Q_1\|_{L^1} = 0.06727$), while $\|X_1^{\mathrm{sup}} - Q_1\|_{L^1} = 0.03000$.
- **Exact comoving pushforward $X_t = X_t^{(1)} \circ \cdots \circ X_t^{(J)}$ (`verify_sec12.c` Part 3a, $B = 2$, $p = 8$, exact leading pushforward gradient $A_j = D F_t^{(j-1)} (D b_j) (D F_t^{(j-1)})^{-1}$, $8$ time slices $\times$ $2000$ Halton points):** Eliminating advective decoherence by pushing fine vortices forward along the coarse flow initially saves $23.5\%$ via Khintchine cancellation at $J = 4$, but because rotating a square inside itself forces intermediate shear $\|D X_{1/2}^{(\infty)}\|_{\mathrm{op}} = \phi \approx 1.618$, the cumulative Jacobian $\|D F_t^{(j-1)}\|_F$ grows geometrically ($\sim 1.092^j$), driving each layer's cost up by $\sim 1.30\times$ per level and overtaking sequential cost by $J = 8$:

| $J$ | $\mathbb E[\|D F_t^{(J-1)}\|_F]$ | Pushforward Layer $J$ cost | Comoving Sum $\int \|\sum_{j=1}^J A_j\|_F$ | Sequential $J \times L_1$ | Ratio Comov / Seq |
|---|---|---|---|---|---|
| $1$ | $1.414$ | $3.536$ | $3.536$ | $3.536$ | $1.0000$ |
| $2$ | $1.574$ | $4.121$ | $5.633$ | $7.073$ | $0.7965$ |
| $3$ | $1.715$ | $5.153$ | $8.281$ | $10.609$ | $0.7805$ |
| $4$ | $1.867$ | $6.395$ | $10.826$ | $14.145$ | **$0.7653$** (min) |
| $5$ | $2.033$ | $7.978$ | $13.943$ | $17.682$ | $0.7886$ |
| $6$ | $2.215$ | $10.202$ | $17.821$ | $21.218$ | $0.8399$ |
| $7$ | $2.414$ | $13.144$ | $23.147$ | $24.754$ | $0.9351$ |
| $8$ | $2.636$ | **$17.319$** ($4.90\times L_1$) | **$29.953$** | $28.291$ | **$1.0588$** (blowup) |

---

### 12.2 Uniform-$O(1)$ Isochronous Nested-Ellipse Flow and Steady-Flow Obstructions [PROVED — 2026-11-26 21:15 EST]

We first sharpen `refs/neon-notes.md` §7.10 Step 1 to uniform $O(1)$ smooth cost across arbitrary exponential aspect ratios, and then prove the exact topological and symmetry obstructions explaining why neither it nor any steady autonomous Hamiltonian flow can perform $J$ widths of area-$\Theta(1)$ turns.

**Theorem 12.1 (Uniform-$O(1)$ isochronous nested-ellipse flow vs. steady-flow & symmetry obstructions).**
1. *(Uniform-$O(1)$ isochronous nested-ellipse Hamiltonian)* *Fix any $R_1 \ge 4$, put $a_{\min} := \frac{1}{4 R_1} \le \frac{1}{16}$, and let $\chi_0, \chi_1, \chi_2$ be the smooth cutoffs of `refs/neon-notes.md` §7.10 Step 1, with $\chi_0$ symmetric about $\lambda = \frac{3}{16}$ (so $\int_{1/8}^{1/4} 2(1 - \chi_0) = \frac{1}{8}$). Keep $a(\lambda) := 4 a_{\min}\lambda\exp(\kappa\int_0^\lambda \chi_1)$ ($\kappa := \frac{1}{I_1}\log(\frac{R_1}{3})$), replace Neon's $b(\lambda)$ by*
   $$
   b_0(\lambda) \ :=\ \int_0^\lambda 2\big(1 - \chi_0(\xi)\big)\,d\xi,
   \qquad
   b(\lambda) \ :=\ b_0(\lambda) + \frac{1}{2} a(\lambda),
   \tag{12.1}
   $$
   *and define $\psi_{\mathrm{ell}}^*(X, Y) := g(\lambda(X, Y))$ on $\Omega_1$ ($0$ outside) with $g(\lambda) := -\frac{1}{2}\int_\lambda^1 \chi_2(\xi)\,A'(\xi)\,d\xi$, $A(\lambda) := \pi a(\lambda) b(\lambda)$. Then $\psi_{\mathrm{ell}}^* \in C_c^\infty((-1/2, 1/2)\times(-1, 1))$, its Hamiltonian flow $\nabla^\perp\psi_{\mathrm{ell}}^*$ has exact period $T \equiv 2$ on $\Omega_{3/4}\setminus\{0\}$, maps every $(X, Y) \in \Omega_{3/4}$ to $(-X, -Y)$ at $\tau = 1$ with no overshoot ($X \le a(\lambda) < 1.19\,X < \frac{1}{4}$ for $X \in (a_{\min}, \frac{1}{8}], |Y| \le \frac{1}{5}$), and satisfies the **$R_1$-independent** smooth cost bound*
   $$
   \int_{\Omega_1} \big|D^2\psi_{\mathrm{ell}}^*(X, Y)\big|_F\,dX\,dY \ \le\ C_0(\chi_0, \chi_2) \ <\ \infty,
   \tag{12.2}
   $$
   *where $C_0(\chi_0, \chi_2)$ depends only on the fixed cutoffs $\chi_0, \chi_2$ and is completely independent of $R_1 = 2^J$ (numerically $\le 7.39$ for all $R_1 \ge 4$).*
2. *(Topological disjointness of orbit-diameter shells for ALL steady flows)* *Let $b(z)$ be **any** steady (time-independent) $C^1$ divergence-free velocity field on $\mathbb T^2$ with flow $X_t$. Define each point's orbit diameter $d_{\mathrm{orb}}(z) := \sup_{s, t \in [0, 1]} d(X_s(z), X_t(z))$. Then for any factor $B \ge 4$ and widths $\ell_j = B^{-j}$ ($j = 1, \dots, J$), the scale shells $S_j := \{z \in \mathbb T^2 : d_{\mathrm{orb}}(z) \in [\frac{1}{2}\ell_j,\, 2\ell_j)\}$ are pairwise disjoint, so*
   $$
   \sum_{j=1}^J |S_j| \ \le\ 1.
   \tag{12.3}
   $$
   *In particular, no steady flow — isochronous or otherwise — can rotate area $\Theta(1)$ at $J$ well-separated widths simultaneously (at most one scale shell can exceed area $\frac{1}{2}$, and the average area across $J$ shells is $\le 1/J$).*
3. *(4-fold symmetry rigidity for nested-ellipse quarter-turns)* *If a nested-ellipse Hamiltonian $\psi(X, Y) = g(\lambda(X, Y))$ (strictly increasing $a, b$, $g' > 0$ on $(\lambda_1, \lambda_2)$) has time-$\tau_0$ map agreeing with a $90^\circ$ rotation $(X, Y) \mapsto (-Y, X)$ on an open annulus $\Omega_{\lambda_2}\setminus\overline{\Omega_{\lambda_1}}$, then $a(\lambda) \equiv b(\lambda)$ on $(\lambda_1, \lambda_2)$ (circles only; zero aspect-ratio variation).*

*Proof.*
**Part 1.** Since $b_0(\lambda) = 2\lambda$ on $[0, \frac{1}{8}]$, $b_0'(\lambda) = 2(1 - \chi_0(\lambda)) \in [0, 2]$ is nonincreasing on $[\frac{1}{8}, \frac{1}{4}]$ with $b_0(\frac{1}{4}) = \frac{1}{4} + \frac{1}{8} = \frac{3}{8}$, and $b_0 \equiv \frac{3}{8}$ on $[\frac{1}{4}, 1]$, we have $a', b' > 0$ on $[0, 1]$, $a(1) = \frac{1}{3} < \frac{1}{2}$, and $b(1) = \frac{3}{8} + \frac{1}{6} = \frac{13}{24} < 1$. On $\Omega_{1/8}$, $a(\lambda) = 4 a_{\min}\lambda$ and $b(\lambda) = 2(1 + a_{\min})\lambda$, so $\psi_{\mathrm{ell}}^*$ is a quadratic polynomial near $0$ and vanishes outside $\Omega_{7/8}$, hence $\psi_{\mathrm{ell}}^* \in C_c^\infty((-1/2, 1/2)\times(-1, 1))$. Exact period $T \equiv 2$ on $\Omega_{3/4}\setminus\{0\}$ and the half-turn at $\tau = 1$ follow verbatim from `refs/neon-notes.md` §7.10 Step 1. For $X \in (a_{\min}, \frac{1}{8}]$ and $|Y| \le \frac{1}{5}$, necessarily $\lambda > \frac{1}{4}$, so $b(\lambda) \ge \frac{3}{8}$, $\frac{Y^2}{b(\lambda)^2} \le \frac{64}{225} < 0.285$, $\frac{X^2}{a(\lambda)^2} > 0.715$, and $X \le a(\lambda) < 1.19\,X < \frac{1}{4} = a(\frac{3}{4})$.

To prove (12.2), we first record four elementary integrals for any $p, q > 0$ and $J_\theta := p\cos^2\theta + q\sin^2\theta$ on $[0, \frac{\pi}{2}]$:
- $\int_0^{\pi/2} \frac{d\theta}{J_\theta} = \frac{\pi}{2\sqrt{p q}}$, $\int_0^{\pi/2}\frac{\cos^2\theta\,d\theta}{J_\theta} \le \frac{\pi}{2 p}$, and $\int_0^{\pi/2}\frac{\sin^2\theta\,d\theta}{J_\theta} \le \frac{\pi}{2\sqrt{p q}}$;
- $\int_0^{\pi/2} \frac{\sin\theta\cos\theta\,d\theta}{J_\theta} = \frac{\log(p/q)}{2(p - q)} \le \frac{1 + |\log(p/q)|}{2\max(p, q)}$ (using $x\log(1/x) \le 1 - x$ for $x = \min(p, q)/\max(p, q) \in (0, 1]$);
- $\int_0^{\pi/2} \frac{\cos^2\theta\sin^2\theta\,d\theta}{J_\theta^2} \le \frac{1}{p}\int_0^{\pi/2}\frac{\sin^2\theta\,d\theta}{J_\theta} \le \frac{\pi}{2 p\sqrt{p q}}$ and $\int_0^{\pi/2}\frac{\sin^4\theta\,d\theta}{J_\theta^2} \le \frac{\pi}{2 q\sqrt{p q}}$;
- $\int_0^{\pi/2} \frac{\cos\theta\sin^3\theta\,d\theta}{J_\theta^2} = \frac{1}{2}\int_0^1 \frac{s\,ds}{(p(1 - s) + q s)^2} \le \frac{1}{2 p q}$ (since for $u = p/q > 0$, $\frac{u - 1 - \log u}{(u - 1)^2} \le \frac{1}{u} \iff 1 - u + u\log u \ge 0$).

In elliptical coordinates $(X, Y) = (a(\lambda)\cos\theta, b(\lambda)\sin\theta)$, $dX\,dY = J\,d\lambda\,d\theta$ with $J := a' b\cos^2\theta + a b'\sin^2\theta =: p\cos^2\theta + q\sin^2\theta$, $\lambda_X = \frac{b\cos\theta}{J}$, $\lambda_Y = \frac{a\sin\theta}{J}$, and implicit differentiation of $F(X, Y, \lambda) = \frac{X^2}{a^2} + \frac{Y^2}{b^2} - 1 = 0$ gives $2\lambda_{XX} J = a b(F_{XX} + 2 F_{X\lambda}\lambda_X + F_{\lambda\lambda}\lambda_X^2)$ (and analogously for $\lambda_{XY}, \lambda_{YY}$), with $\psi_{XX} = g''\lambda_X^2 + g'\lambda_{XX}$, etc. Crucially, whenever $a''(\lambda) \equiv 0$, the leading $a^{-2}$ terms in $F_{XX} + 2 F_{X\lambda}\lambda_X + F_{\lambda\lambda}\lambda_X^2$ factor exactly as
$$
\frac{2}{a^2} - \frac{8 a' b\cos^2\theta}{a^2 J} + \frac{6 a'^2 b^2\cos^4\theta}{a^2 J^2}
\ =\ \frac{2}{a^2}\!\left(1 - \frac{p\cos^2\theta}{J}\right)\!\left(1 - \frac{3 p\cos^2\theta}{J}\right)
\ =\ \frac{2 q\sin^2\theta}{a^2 J}\!\left(1 - \frac{3 p\cos^2\theta}{J}\right),
\tag{12.4}
$$
cancelling one power of $a$ against $q = a b'$. Using $|D^2\psi|_F \le |\psi_{XX}| + \sqrt{2}|\psi_{XY}| + |\psi_{YY}|$ and $4$-quadrant symmetry, we split $\Omega_{7/8}$ into four zones:
- *Zone 1 ($\lambda \in [0, \frac{1}{8}]$):* $\psi_{\mathrm{ell}}^* = g(0) + \frac{\pi}{2}(\frac{b_1}{a_1} X^2 + \frac{a_1}{b_1} Y^2)$ with $a_1 = 4 a_{\min}$, $b_1 = 2(1 + a_{\min}) \le \frac{17}{8}$, so $\int_{\Omega_{1/8}}|D^2\psi_{\mathrm{ell}}^*|_F \le \frac{\pi^2}{64}(b_1^2 + a_1^2) < 0.72$.
- *Zone 4 ($\lambda \in [\frac{3}{4}, \frac{7}{8}]$):* Here $a(\lambda) = \frac{1}{3}\lambda$ and $b(\lambda) = \frac{3}{8} + \frac{1}{6}\lambda$ are completely independent of $R_1$, so $\int_{\Omega_{7/8}\setminus\Omega_{3/4}} |D^2\psi_{\mathrm{ell}}^*|_F = C_4(\chi_2) < \infty$ is independent of $R_1$.
- *Zone 3 ($\lambda \in [\frac{1}{4}, \frac{3}{4}]$):* Here $\chi_2 \equiv 1$ and $b(\lambda) = \frac{3}{8} + \frac{1}{2} a(\lambda)$, so reparametrizing the level curves by $s := a(\lambda) \in [a_{\min}, \frac{1}{4}]$ leaves $\psi_{\mathrm{ell}}^*$ invariant while giving $a(s) = s$ ($a' = 1, a'' = 0$), $b(s) = \frac{3}{8} + \frac{1}{2} s \in [\frac{3}{8}, \frac{1}{2}]$ ($b' = \frac{1}{2}, b'' = 0$), $g'(s) = \frac{\pi}{2}(\frac{3}{8} + s) < 1$, $g''(s) = \frac{\pi}{2}$, $p = b \in [\frac{3}{8}, \frac{1}{2}]$, and $q = \frac{1}{2} s < p$. Applying the four elementary integrals and (12.4) yields, for every $s \in [a_{\min}, \frac{1}{4}]$:
  - $\int_0^{\pi/2} |g''|\big(\lambda_X^2 + \sqrt{2}\lambda_X\lambda_Y + \lambda_Y^2\big) J_s\,d\theta \le \frac{\pi^2}{8} + \frac{\sqrt{2}\pi}{4} s(1 + \log\frac{1}{s}) + \frac{\pi^2}{\sqrt{3}} s^{3/2}$;
  - by (12.4), $|\lambda_{XX} J_s| \le \frac{b\sin^2\theta}{J_s} + \frac{3 s b\cos^2\theta\sin^2\theta}{4 J_s^2}$, so $\int_0^{\pi/2} |\lambda_{XX} J_s|\,d\theta \le \frac{\pi}{\sqrt{2 s}}(\sqrt{b} + \frac{3 s}{4\sqrt{b}}) \le \frac{3}{\sqrt{s}}$;
  - $|\lambda_{XY} J_s| \le (5 b + \frac{5}{2} s)\frac{\cos\theta\sin\theta}{J_s} \le 4\frac{\cos\theta\sin\theta}{J_s}$, so $\int_0^{\pi/2}|\lambda_{XY} J_s|\,d\theta \le 6(1 + \log\frac{1}{s})$;
  - $|\lambda_{YY} J_s| \le \frac{s}{b} + \frac{4 s}{b}\frac{q\sin^2\theta}{J_s} + 6\frac{p\cos^2\theta}{J_s}\frac{q\sin^2\theta}{J_s} + \frac{3 s}{b}(\frac{q\sin^2\theta}{J_s})^2 \le 12$, so $\int_0^{\pi/2}|\lambda_{YY} J_s|\,d\theta \le 6\pi < 19$.
  Since $s^{-1/2}$ and $\log(1/s)$ are integrable on $(0, \frac{1}{4}]$, integrating over $s \in [a_{\min}, \frac{1}{4}]$ and multiplying by $4$ gives $\int_{\Omega_{3/4}\setminus\Omega_{1/4}} |D^2\psi_{\mathrm{ell}}^*|_F < 65$, uniformly in $a_{\min}$.
- *Zone 2 ($\lambda \in [\frac{1}{8}, \frac{1}{4}]$):* Here $a(\lambda) = 4 a_{\min}\lambda \in [\frac{1}{2} a_{\min}, a_{\min}]$ ($a' = 4 a_{\min}, a'' = 0$), $b(\lambda) \in [\frac{1}{4}, \frac{1}{2}]$, $b' = b_0' + 2 a_{\min} \in [2 a_{\min}, 2 + 2 a_{\min}]$ is nonincreasing ($b'' = b_0'' \le 0$), $p = a' b \in [a_{\min}, 2 a_{\min}]$, $q = a b' \in [\frac{1}{2} a_{\min} b', a_{\min} b']$, $g' < 7 a_{\min}$, and $|g''| \le \frac{\pi}{2} a_{\min}(8 b' + |b''|)$. Applying (12.4) and the four elementary integrals gives:
  - the $g''$ terms integrate over $\theta \in [0, \frac{\pi}{2}]$ to at most $C_1(8 b' + |b''| + a_{\min}\frac{8 b' + |b''|}{\sqrt{b'}})$ (using $a_{\min}(1 + \log\frac{2}{a_{\min}}) \le 1$);
  - $g'\int_0^{\pi/2}|\lambda_{XX} J|\,d\theta \le 14\cdot\frac{\pi}{2} + \frac{7\pi\sqrt{2}}{4}\big(3(b')^{3/2} + \frac{|b''|}{2\sqrt{b'}}\big)$;
  - $g'\int_0^{\pi/2}|\lambda_{XY} J|\,d\theta \le 35 a_{\min}(1 + \log\frac{2}{a_{\min}}) + \frac{7}{2} a_{\min}\frac{|b''|}{b'}$;
  - $g'\int_0^{\pi/2}|\lambda_{YY} J|\,d\theta \le 40 + 7\pi\sqrt{2}\,a_{\min}^2\frac{|b''|}{(b')^{3/2}}$.
  Because $b'' \le 0$, integrating every singular term against $d\lambda$ over $[\frac{1}{8}, \frac{1}{4}]$ evaluates purely at the endpoints $b'(\frac{1}{4}) = 2 a_{\min}$ and $b'(\frac{1}{8}) = 2 + 2 a_{\min}$:
  $$
  \int_{1/8}^{1/4} \frac{|b''|}{\sqrt{b'}}\,d\lambda \le 2\sqrt{3}, \qquad
  a_{\min}\int_{1/8}^{1/4} \frac{|b''|}{b'}\,d\lambda = a_{\min}\log\!\left(1 + \frac{1}{a_{\min}}\right) < 1, \qquad
  a_{\min}^2\int_{1/8}^{1/4} \frac{|b''|}{(b')^{3/2}}\,d\lambda < \sqrt{2}\,a_{\min}^{3/2} < 1.
  $$
  Summing all four zones gives (12.2) with an explicit constant completely independent of $R_1$.

**Part 2.** Since $B \ge 4$, $\frac{1}{2}\ell_j = \frac{1}{2} B\ell_{j+1} \ge 2\ell_{j+1}$, so the intervals $[\frac{1}{2}\ell_j, 2\ell_j)$ are pairwise disjoint for $j = 1, \dots, J$. Because $d_{\mathrm{orb}}(z)$ is a single well-defined real number for each $z \in \mathbb T^2$, the preimages $S_j = d_{\mathrm{orb}}^{-1}([\frac{1}{2}\ell_j, 2\ell_j))$ are pairwise disjoint measurable subsets of $\mathbb T^2$, hence $\sum_{j=1}^J |S_j| \le |\mathbb T^2| = 1$.

**Part 3.** Since $\psi$ is conserved along the Hamiltonian flow, the time-$\tau_0$ map carries each level curve $\partial\Omega_\lambda$ ($\lambda \in (\lambda_1, \lambda_2)$) onto itself. If it agrees with $(X, Y) \mapsto (-Y, X)$ on $\partial\Omega_\lambda$, then $(a(\lambda), 0) \in \partial\Omega_\lambda$ maps to $(0, a(\lambda)) \in \partial\Omega_\lambda$, forcing $a(\lambda) = b(\lambda)$. $\square$

---

### 12.3 Exact Box-Turn and Strip-Exchange Lower Bounds for Arbitrary Smooth Flows [PROVED — 2026-11-26 21:15 EST]

The following 4-line exact Poincaré/trace bounds show that `refs/sweeping-parallel-bands.tex` Lemma 2 ($\le C\max(w, h)^2$) is sharp up to an absolute constant for **all** smooth divergence-free flows, and that replacing $4$ row-cut half-turns in $E_I$ by any tall or isochronous flow inside $[0, 2\ell]\times\mathbb T$ still costs $\Omega(\ell)$ per column ($\Omega(1)$ per width).

**Proposition 12.2 (Exact box half-turn, square quarter-turn, and strip-exchange lower bounds).** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be any divergence-free velocity field with time-one map $X_1$, and let $E \subset \mathbb T^2$ be measurable with $|E| \le \gamma$.*
1. *(Box half-turn)* *If $\operatorname{supp}(b(t, \cdot)) \subset Z := [0, w]\times[0, h]$ ($w, h \in (0, 1)$) for all $t \in [0, 1]$, and $X_1(x, y) = (w - x, h - y)$ on $Z \setminus E$, then*
   $$
   \operatorname{cost}(b) \ \ge\ \left(1 - \frac{2\gamma}{w h}\right)\max(w, h)^2.
   \tag{12.5}
   $$
   *(In particular, any smooth divergence-free realization of Neon's stacked-stripe unit $\psi_{\mathrm{unit}}$ of `refs/neon-notes.md` §7.10 Step 2 — $R_1$ disjoint $1\times\delta_0$ half-turns — obeys $C_1(R) \ge c\,R_1$.)*
2. *(Square quarter-turn)* *If $\operatorname{supp}(b(t, \cdot)) \subset Z := [0, \ell]^2$ ($\ell \in (0, 1)$) and $X_1$ agrees on $Z\setminus E$ with either quarter-turn of $Z$ about its center, then*
   $$
   \operatorname{cost}(b) \ \ge\ \frac{2\sqrt{2}}{3}\left(1 - \frac{3\gamma}{\ell^2}\right)\ell^2.
   \tag{12.6}
   $$
3. *(Strip exchange without row-cutting)* *If $\operatorname{supp}(b(t, \cdot)) \subset Z := [0, 2\ell]\times\mathbb T$ ($0 < 2\ell < 1$) and $X_1$ maps $R := [0, \frac{\ell}{2})\times\mathbb T$ into $[\frac{3\ell}{2}, 2\ell)\times\mathbb T$ and $P := [\frac{3\ell}{2}, 2\ell)\times\mathbb T$ into $[0, \frac{\ell}{2})\times\mathbb T$ on $(R\cup P)\setminus E$, then*
   $$
   \operatorname{cost}(b) \ \ge\ 2\sqrt{2}\,(\ell - \gamma).
   \tag{12.7}
   $$

*Proof.*
1. By symmetry assume $w \ge h$. Since $b$ is compactly supported in $Z$, every trajectory starting in $Z$ remains in $Z$, and $b_1(t, x, 0) = b_1(t, x, h) = 0$ for all $(t, x) \in [0, 1]\times[0, w]$. Hence $2|b_1(t, x, y)| \le \int_0^h |\partial_2 b_1(t, x, y')|\,dy'$ for all $y \in [0, h]$. Integrating over $(t, x, y) \in [0, 1]\times Z$, using area preservation of $X_t$, the Fundamental Theorem of Calculus along trajectories, and $\int_0^w |w - 2 u_1|\,du_1 = \frac{1}{2} w^2$ (with $|w - 2 u_1| \le w$ on $E$), we obtain
   $$
   \frac{h}{2}\operatorname{cost}(b)
   \ \ge\ \frac{h}{2}\int_0^1\int_Z |\partial_2 b_1|\,dz\,dt
   \ \ge\ \int_0^1\int_Z |b_1(t, X_t(u))|\,du\,dt
   \ \ge\ \int_{Z\setminus E} |w - 2 u_1|\,du
   \ \ge\ \frac{1}{2} w^2 h - \gamma w,
   $$
   and dividing by $h/2$ gives (12.5).
2. On $Z = [0, \ell]^2$, the same boundary vanishing gives $2|b_1| \le \int_0^\ell |\partial_2 b_1|\,dy'$ and $2|b_2| \le \int_0^\ell |\partial_1 b_2|\,dx'$. Integrating over $[0, 1]\times Z$ and using $|\partial_2 b_1| + |\partial_1 b_2| \le \sqrt{2}|D_x b|_F$ yields $\int_0^1\int_Z (|b_1| + |b_2|)\,dz\,dt \le \frac{\ell}{\sqrt{2}}\operatorname{cost}(b)$. For the counterclockwise quarter-turn $(u_1, u_2) \mapsto (\ell - u_2, u_1)$ (clockwise is symmetric), $\int_0^\ell\int_0^\ell (|\ell - u_2 - u_1| + |u_1 - u_2|)\,du_1\,du_2 = \frac{2}{3}\ell^3$ while $|X_{1,1} - u_1| + |X_{1,2} - u_2| \le 2\ell$ on $Z$, giving $\frac{\ell}{\sqrt{2}}\operatorname{cost}(b) \ge \frac{2}{3}\ell^3 - 2\gamma\ell$, i.e. (12.6).
3. Every $u \in (R \cup P) \setminus E$ starts on one side of the vertical midline $x = \ell$ and ends on the opposite side while remaining in $Z$, so its trajectory crosses $x = \ell$ at least once ($N_{\mathrm{cross}}(u; \ell) \ge 1$). Since $|(R\cup P)\setminus E| \ge \ell - \gamma$, the area-formula crossing bound of Theorem 1.2 Step 2 at fixed $x_0(t) \equiv \ell$ gives $\ell - \gamma \le \int_Z N_{\mathrm{cross}}(u; \ell)\,du \le \int_0^1\int_{\mathbb T}|b_1(t, \ell, y)|\,dy\,dt$. Since $b_1(t, 0, y) = b_1(t, 2\ell, y) = 0$ and $\operatorname{div} b = 0$ ($\partial_2 b_2 = -\partial_1 b_1$, hence $\sqrt{2}|\partial_1 b_1| \le |D_x b|_F$), we have
   $$
   \ell - \gamma
   \ \le\ \frac{1}{2}\int_0^1\int_0^{2\ell}\int_{\mathbb T} |\partial_1 b_1(t, x, y)|\,dy\,dx\,dt
   \ \le\ \frac{1}{2\sqrt{2}}\,\operatorname{cost}(b),
   $$
   proving (12.7). $\square$

---

### 12.4 Unconditional Multi-Front & Bidirectional Exchange Lower Bound for Global Smooth Flows [PROVED — 2026-11-26 21:15 EST]

Dropping all localization assumptions ($\operatorname{supp}(b) \subset Z$) completely, we upgrade Theorem 1.2 to show that **no** global smooth divergence-free flow $b_{\mathrm{rest}}$ (isochronous, simultaneous across all $J$ widths, non-local, or time-dependent) can perform the $J$-width exchanges across a single or multiple moving vertical fronts at cost $o(J)$ — even in the presence of arbitrary zero-cost oscillating rigid horizontal drifts $\bar v_1(t)$.

**Theorem 12.3 (Instantaneous bidirectional exchange flux and multi-front crossing bounds).** *Let $b = b_{\mathrm{front}} + b_{\mathrm{rest}} \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be divergence-free with $b_{\mathrm{front}, 1} \equiv 0$, and put $\bar v_1(t) := \int_{\mathbb T^2} b_{\mathrm{rest}, 1}(t, z)\,dz$.*
1. *(Drift- and speed-invariant bidirectional exchange flux)* *For every $C^1$ front $\gamma : [0, 1] \to \mathbb R$,*
   $$
   2\int_0^1 \min\!\left(\int_{\mathbb T} \big(b_{\mathrm{rest}, 1}(t, \gamma(t)\bmod 1, y) - \gamma'(t)\big)_+\,dy,\ \int_{\mathbb T} \big(b_{\mathrm{rest}, 1}(t, \gamma(t)\bmod 1, y) - \gamma'(t)\big)_-\,dy\right) dt
   \ \le\ \frac{\sqrt{3}}{4}\,\operatorname{cost}(b_{\mathrm{rest}}).
   \tag{12.8}
   $$
2. *(Weighted multi-front crossing bound)* *For any finite family of $C^1$ fronts $\gamma_1, \dots, \gamma_M : [0, 1] \to \mathbb R$ and weights $w_1, \dots, w_M \ge 0$ with $\sum_{m=1}^M w_m = 1$,*
   $$
   \operatorname{cost}(b_{\mathrm{rest}})
   \ \ge\ \frac{4}{\sqrt{3}}\sum_{m=1}^M w_m\left(\int_{\mathbb T^2} N_{\mathrm{cross}}(z; \gamma_m)\,dz - \int_0^1 |\gamma'_m(t) - \bar v_1(t)|\,dt\right).
   \tag{12.9}
   $$
3. *(Consequence for `refs/sweeping-parallel-bands.tex` exchanges)* *In any smooth realization $b = b_{\mathrm{front}} + b_{\mathrm{rest}}$ of the sweeping schedule of `refs/sweeping-parallel-bands.tex` ($B \ge 8$, $J \ge 1$, global error area $\le \eta$) in which the front $x_0(t) = t$ advances across $\mathbb T$ with $\int_0^1 |1 - \bar v_1(t)|\,dt = 1$ (e.g. $\bar v_1 \equiv 0$) and each active column $I$ executes its two strip exchanges across $x = t$ (regardless of how $b_{\mathrm{rest}}$ implements them),*
   $$
   \operatorname{cost}(b_{\mathrm{rest}}) \ \ge\ \frac{4}{\sqrt{3}}\left(2 J - 1 - \frac{4}{B - 1} - \eta\right) \ =\ \Omega(J).
   \tag{12.10}
   $$

*Proof.*
1. Fix $t \in [0, 1]$ and put $f(y) := b_{\mathrm{rest}, 1}(t, \gamma(t)\bmod 1, y) - \gamma'(t)$. Since $\operatorname{div} b_{\mathrm{rest}} = 0$, $\frac{d}{dx}\int_{\mathbb T} b_{\mathrm{rest}, 1}(t, x, y)\,dy = -\int_{\mathbb T}\partial_y b_{\mathrm{rest}, 2}(t, x, y)\,dy = 0$, so $\int_{\mathbb T} b_{\mathrm{rest}, 1}(t, x, y)\,dy = \bar v_1(t)$ for all $x \in \mathbb T$. Hence $\mu := \int_{\mathbb T} f(y)\,dy = \bar v_1(t) - \gamma'(t)$. Writing $a := \int_{\mathbb T} f_+$ and $c := \int_{\mathbb T} f_-$ gives $a + c = \int_{\mathbb T}|f|$ and $a - c = \mu$, so by the reverse triangle inequality and Theorem 1.2(1) applied to $b_{\mathrm{rest}}(t, \cdot) - (\bar v_1(t), 0)$,
   $$
   2\min(a, c)
   \ =\ (a + c) - |a - c|
   \ =\ \int_{\mathbb T}|f(y)|\,dy - |\mu|
   \ \le\ \int_{\mathbb T}|f(y) - \mu|\,dy
   \ =\ \int_{\mathbb T}\big|b_{\mathrm{rest}, 1}(t, \gamma(t)\bmod 1, y) - \bar v_1(t)\big|\,dy
   \ \le\ \frac{\sqrt{3}}{4}\|D_x b_{\mathrm{rest}}(t)\|_{L^1(\mathbb T^2)}.
   $$
   Integrating over $t \in [0, 1]$ gives (12.8).
2. Apply Theorem 1.2(2) eq. (1.5) to each $\gamma_m$ and take the $w_m$-weighted sum.
3. At each width $\ell_j = B^{j-1} h$, each of the $\frac{1}{\ell_j} - 2$ active columns $I$ moves $R_I \cup P_I$ (area $\ell_j$) across $x = t$ twice, on pairwise disjoint exchange bursts of total error area $\le \eta$. Summing crossings over all bursts yields $\int_{\mathbb T^2} N_{\mathrm{cross}}(z; t)\,dz \ge \sum_{j=1}^J 2\ell_j(\frac{1}{\ell_j} - 2) - \eta > 2 J - \frac{4}{B - 1} - \eta$; substituting into (12.9) ($M = 1, \gamma_1(t) = t$) yields (12.10). $\square$

---

### 12.5 Anisotropic Space-Time Localized Displacement Rigidity and $\Omega(J / M_{\mathrm{ov}})$ Lower Bound for Interleaved Smooth Schemes [PROVED — 2026-11-26 21:15 EST]

In `refs/neon-notes.md` §4.1–4.2, Corollary 4.2 proves $\operatorname{cost}(b) \ge J / 512$ only for *uninterleaved* sequential flows that pass globally through $A_{\ell_J}, \dots, A_{\ell_1}$ at distinct times. We now localize `refs/neon-notes.md` Proposition 4.1 **both in space-time and anisotropically** (shrinking the horizontal halo to $\delta_1 = \kappa_0\ell_j$ independently of the vertical shift $h = (0, \ell_j/2)$), extending Corollary 4.2 to **interleaved** multi-width smooth schemes — including `refs/sweeping-parallel-bands.tex`, where the active column tubes are strictly disjoint in space-time ($M_{\mathrm{ov}} = 1$) and miss the sweeping shear front $x = t$ completely.

**Lemma 12.4 (Anisotropic space-time localized $L^1$ displacement rigidity).** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be divergence-free with lifted flow $X_t : \mathbb R^2 \to \mathbb R^2$, and write $X_{a\to t} := X_t \circ X_a^{-1}$ for $0 \le a \le t \le c \le 1$. Fix $h = (h_1, h_2) \in \mathbb R^2\setminus\{0\}$ and $\delta_1, \delta_2 > 0$ such that $L_1 := |h_1| + \delta_1 \le \frac{1}{4}$ and $L_2 := |h_2| + \delta_2 \le \frac{1}{4}$, and put $Q := [-L_1, L_1]\times[-L_2, L_2]$. For any measurable set $E \subset \mathbb T^2$, define $w(t, u) := X_{a\to t}(u + h) - X_{a\to t}(u) - h = (w_1, w_2)$ and the anisotropic stopping time*
$$
\tau(u) \ :=\ \inf\big\{t \in [a, c] : |w_1(t, u)| \ge \delta_1 \text{ or } |w_2(t, u)| \ge \delta_2\big\} \qquad (\inf\emptyset := c).
$$
*Then for **every** measurable space-time set $\mathcal T \subset [a, c]\times\mathbb T^2$ containing the trajectory $Q$-tube*
$$
\mathcal T_{\mathrm{traj}}(E) \ :=\ \Big\{(t, \zeta) \in [a, c]\times\mathbb T^2 : \exists\, u \in E \text{ with } t \le \tau(u) \text{ and } \zeta \in \big(X_{a\to t}(u) + Q\big) \cup \big(X_{a\to t}(u + h) + Q\big)\Big\},
$$
*we have*
$$
\int_E \min\!\left(\frac{|w_1(c, u)|}{\delta_1} + \frac{|w_2(c, u)|}{\delta_2},\ 1\right) du
\ \le\ 4\iint_{\mathcal T} \left(\frac{L_1}{\delta_1}|\partial_1 b_1| + \frac{L_2}{\delta_1}|\partial_2 b_1| + \frac{L_1}{\delta_2}|\partial_1 b_2| + \frac{L_2}{\delta_2}|\partial_2 b_2|\right) d\zeta\,dt
\tag{12.11a}
$$
$$
\ \le\ 4\sqrt{(L_1^2 + L_2^2)\!\left(\frac{1}{\delta_1^2} + \frac{1}{\delta_2^2}\right)}\iint_{\mathcal T} |D_x b(t, \zeta)|_F\,d\zeta\,dt.
\tag{12.11b}
$$
*(In particular, for any compact $K \subset E$, the closed tube $\overline{\mathcal T}(K) := \{(t, \zeta) : \exists\, u \in K,\ \max_{s\in[a,t]}\max(\frac{|w_1(s, u)|}{\delta_1}, \frac{|w_2(s, u)|}{\delta_2}) \le 1,\ \zeta \in (X_{a\to t}(u) + Q)\cup(X_{a\to t}(u+h) + Q)\}$ is compact, hence Borel measurable, and contains $\mathcal T_{\mathrm{traj}}(K)$.)*

*Proof.* By continuity of $t \mapsto w(t, u)$, if $\tau(u) < c$ then $|w_1(\tau(u), u)|/\delta_1 + |w_2(\tau(u), u)|/\delta_2 \ge 1$; hence for every $u \in E$,
$$
\min\!\left(\frac{|w_1(c, u)|}{\delta_1} + \frac{|w_2(c, u)|}{\delta_2},\ 1\right)
\ \le\ \int_a^{\tau(u)} \left(\frac{|b_1(t, z') - b_1(t, z)|}{\delta_1} + \frac{|b_2(t, z') - b_2(t, z)|}{\delta_2}\right) dt,
$$
where $z := X_{a\to t}(u)$ and $z' := X_{a\to t}(u + h)$. For every $t \in [a, \tau(u)]$, we have $|z'_1 - z_1| \le |h_1| + \delta_1 = L_1$ and $|z'_2 - z_2| \le |h_2| + \delta_2 = L_2$. Define the rectangular midpoint box
$$
R(z, z') \ :=\ \left[\frac{z_1 + z'_1}{2} - \frac{L_1}{2},\ \frac{z_1 + z'_1}{2} + \frac{L_1}{2}\right] \times \left[\frac{z_2 + z'_2}{2} - \frac{L_2}{2},\ \frac{z_2 + z'_2}{2} + \frac{L_2}{2}\right],
$$
which has area $L_1 L_2$, contains both $z$ and $z'$, and satisfies $R(z, z') \subset (z + Q) \cap (z' + Q)$ (since $|y_i - z_i| \le \frac{L_i}{2} + \frac{|z'_i - z_i|}{2} \le L_i$). For any smooth $\mathbb Z^2$-periodic scalar function $f$ on $\mathbb R^2$, writing $R(z, z') = z + R_0$ (with $0 \in R_0 \subset Q$, convex), integrating along rays from $z$ to $z + y$ ($y \in R_0$), and changing variables $\xi = s y \in s R_0 \subset R_0 \subset Q$ ($dy = s^{-2}\,d\xi$, $s \in [\max(|\xi_1|/L_1, |\xi_2|/L_2), 1]$) gives
$$
\left|\fint_{R(z, z')} f - f(z)\right|
\ \le\ \frac{1}{L_1 L_2}\int_Q \big(|\xi_1||\partial_1 f(z + \xi)| + |\xi_2||\partial_2 f(z + \xi)|\big)\!\left(\int_{\max(|\xi_1|/L_1,\, |\xi_2|/L_2)}^1 \frac{ds}{s^3}\right) d\xi.
$$
Because $2 L_1, 2 L_2 \le \frac{1}{2} < 1$, $Q$ embeds injectively in $\mathbb T^2$, and for every $u \in E$ with $t \le \tau(u)$ and every $\xi \in Q$, both $(t, z + \xi)$ and $(t, z' + \xi)$ lie in $\mathcal T$. Adding the symmetric bound for $z'$, integrating over $u \in E$ and $t \in [a, c]$, using that $u \mapsto X_{a\to t}(u)$ and $u \mapsto X_{a\to t}(u + h)$ preserve Lebesgue measure on $\mathbb T^2$, and evaluating the exact kernel integrals over $\xi = (L_1 u_1, L_2 u_2) \in Q$ via Tonelli:
$$
\frac{1}{L_1 L_2}\int_Q |\xi_1|\!\left(\int_{\max(|\xi_1|/L_1,\, |\xi_2|/L_2)}^1 \frac{ds}{s^3}\right) d\xi
\ =\ L_1\int_0^1 \frac{ds}{s^3}\!\left(\int_{-s}^s |u_1|\,du_1\right)\!\left(\int_{-s}^s du_2\right)
\ =\ L_1\int_0^1 \frac{2 s^3}{s^3}\,ds \ =\ 2 L_1,
$$
and symmetrically $2 L_2$ for $|\xi_2|$, yields $4 L_1\iint_{\mathcal T}|\partial_1 f| + 4 L_2\iint_{\mathcal T}|\partial_2 f|$ for $|f(z') - f(z)|$. Applying this to $f = b_1$ (divided by $\delta_1$) and $f = b_2$ (divided by $\delta_2$) proves (12.11a), and Cauchy–Schwarz gives (12.11b). $\square$

**Theorem 12.5 ($\Omega(J / M_{\mathrm{ov}})$ lower bound for interleaved multi-width smooth schemes).** *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be any divergence-free velocity field with flow $X_t$. Fix widths $\ell_1, \dots, \ell_J \in (0, \frac{1}{4}]$, a horizontal halo parameter $\kappa_0 \in (0, \frac{1}{8}]$, and for each $j \in \{1, \dots, J\}$ a finite collection of measurable sets $\{E_{j, \alpha}\}_{\alpha \in \mathcal I_j}$ in $\mathbb T^2$ with active time windows $[a_{j, \alpha}, c_{j, \alpha}] \subset [0, 1]$. Put $h_j := (0, \frac{\ell_j}{2})$, $\delta_{1, j} := \kappa_0\ell_j$, $\delta_{2, j} := \frac{\ell_j}{8}$ (so $L_{1, j} = \kappa_0\ell_j \le \frac{1}{32}$, $L_{2, j} = \frac{5}{8}\ell_j \le \frac{5}{32}$), and suppose for each $(j, \alpha)$ there is a measurable space-time set $\mathcal T_{j, \alpha} \subset [a_{j, \alpha}, c_{j, \alpha}]\times\mathbb T^2$ containing $\mathcal T_{\mathrm{traj}}(E_{j, \alpha}; h_j, \delta_{1, j}, \delta_{2, j})$ and a subset $G_{j, \alpha} \subset E_{j, \alpha}$ on which either $|w_1(c_{j, \alpha}, u)| \ge \kappa_0\ell_j$ or $|w_2(c_{j, \alpha}, u)| \ge \frac{\ell_j}{8}$. Define the maximum space-time overlap multiplicity*
$$
M_{\mathrm{ov}} \ :=\ \left\|\sum_{j=1}^J \sum_{\alpha \in \mathcal I_j} \mathbf 1_{\mathcal T_{j, \alpha}}\right\|_{L^\infty([0, 1]\times\mathbb T^2)}.
$$
*Then, on $\mathcal U := \bigcup_{j, \alpha} \mathcal T_{j, \alpha}$,*
$$
\iint_{\mathcal U} |D_x b(t, \zeta)|_F\,d\zeta\,dt
\ \ge\ \frac{1}{4\sqrt{(\kappa_0^2 + \frac{25}{64})(\kappa_0^{-2} + 64)}\,M_{\mathrm{ov}}}\sum_{j=1}^J \sum_{\alpha \in \mathcal I_j} |G_{j, \alpha}|.
\tag{12.12}
$$
*In particular, if $\sum_{\alpha \in \mathcal I_j} |G_{j, \alpha}| \ge \theta_0$ for every $j = 1, \dots, J$, then $\operatorname{cost}(b) \ge \frac{\theta_0}{4\sqrt{(\kappa_0^2 + 25/64)(\kappa_0^{-2} + 64)}}\,\frac{J}{M_{\mathrm{ov}}}$.*

*Proof.* On $G_{j, \alpha} \subset E_{j, \alpha}$, $\min(|w_1(c_{j, \alpha}, u)|/\delta_{1, j} + |w_2(c_{j, \alpha}, u)|/\delta_{2, j}, 1) = 1$. Applying Lemma 12.4 (12.11b) to each $(j, \alpha)$ and summing over all $j, \alpha$ using $\sum_{j, \alpha} \mathbf 1_{\mathcal T_{j, \alpha}} \le M_{\mathrm{ov}}\,\mathbf 1_{\mathcal U}$ yields (12.12). $\square$

**Corollary 12.6 (Unconditional $\Omega(J)$ lower bounds for `refs/sweeping-parallel-bands.tex` — turns alone and full interleaved refinement, completely disjoint from all shears $S_t$).** *Let $B \ge 8$ be a multiple of $4$, $J \ge 1$, $h = B^{-J}$, $\ell_j = B^{j-1} h$, and let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be any smooth realization of the sweeping-bands composition $W$ of `refs/sweeping-parallel-bands.tex` Theorem 1 (or of $W^{-1}$, by time reversal $t \mapsto 1 - t$) with global error set $\mathcal B_0$ of area $|\mathcal B_0| \le \eta \le \frac{1}{16}$ (where each smooth turn $Q_I$ is supported in $I$, each smooth exchange $E_I$ is supported in $[e - \frac{1}{2}\ell_j, e + \frac{3}{2}\ell_j]\times\mathbb T$, and each smoothed shear $S_t$ has convolution width $\sigma_S < \frac{1}{4}\ell_1$).*
1. *(Turns alone, $Q_I$)* *Restricting to the union $\mathcal U_{\mathrm{turns}}$ of the smooth turn intervals $[a_I, a'_I]$ of all $Q_I$,*
   $$
   \operatorname{cost}\big(b|_{\mathcal U_{\mathrm{turns}}}\big) \ \ge\ \frac{1}{29}\left(\frac{11}{32} - 2\eta\right) J \ \ge\ \frac{7}{928}\,J \ >\ \frac{J}{133}.
   \tag{12.13}
   $$
2. *(Full interleaved refinement $F_I$, completely disjoint from $\operatorname{supp}(D_x S_t)$)* *Let $\mathcal U_{\mathrm{ref}}$ be the union of the active space-time tubes $\mathcal T_I$ ($\kappa_0 = \frac{1}{32}$) of all interior active columns $I = [e - \ell_j, e)\times\mathbb T$ ($2\ell_j \le e \le 1 - 2\ell_j$) over their full refinement windows $[a_I, c_I]$ from $Q_I$ through the second $E_I$. Then the tubes $\{\mathcal T_I\}$ are **pairwise disjoint** ($M_{\mathrm{ov}} = 1$) across all $J$ widths and all interior active columns, and are **completely disjoint from $\operatorname{supp}(D_x S_t)$** (missing both the moving front $\{x = t\}$ and the return edge $\{x = 0 \equiv 1\}$), giving*
   $$
   \operatorname{cost}\big(b|_{\mathcal U_{\mathrm{ref}}}\big) \ \ge\ \frac{1}{83}\left(\left(\frac{1}{2} - 2\eta\right) J - \frac{3}{2(B - 1)}\right) \ \ge\ \frac{3}{664}\,J - \frac{3}{1162}.
   \tag{12.14}
   $$

*Proof.* Fix any width $\ell_j$ ($1 \le j \le J$) and any column $I = [e - \ell_j, e)\times\mathbb T$. By `refs/sweeping-parallel-bands.tex` Lemma 1 (Steps 1–4), every finer column $I' \subset I$ of width $r \le \ell_j / B$ ($B \ge 8$) has $e' \le e$ and $t_2(I') = e' + \frac{3 r}{4} \le e + \frac{3\ell_j}{32} < e + \frac{\ell_j}{4} = t_1(I)$, while every shear $S_t$ with $t < e$ and every $T_{P_{I_c}}(-\Delta_c)$ touching $I$ also precedes $t_1(I)$, and every map of coarser columns containing $I$ follows $t_1(I)$. Hence on $I \setminus \mathcal B_I$ ($\mathcal B_I := X_{a_I}(\mathcal B_0)$), the prefix flow $X_{a_I}$ agrees identically with $F_{\ell_{j-1}}\circ\cdots\circ F_{\ell_1}\circ V$, which preserves every column $I$ of width $\ell_j$ and carries $A_h \cap I$ to $A_{\ell_j} \cap I$. Since $X_{a_I}(I \setminus \mathcal B_0) \subset I$ and $X_{a_I}$ preserves area, $|I \cap \mathcal B_I| \le |I \cap \mathcal B_0|$; because $I + h_j = I$ ($h_j = (0, \frac{\ell_j}{2})$), also $|I \cap (\mathcal B_I - h_j)| = |I \cap \mathcal B_I| \le |I \cap \mathcal B_0|$, so summing over all disjoint columns $I$ of width $\ell_j$ gives $\sum_I |I \cap (\mathcal B_I \cup (\mathcal B_I - h_j))| \le 2|\mathcal B_0| \le 2\eta$.

1. *Part 1 (Turns alone):* Set $E_I := I \setminus (\mathcal B_I \cup (\mathcal B_I - h_j))$ on $[a_I, a'_I]$ with $\kappa_0 = \frac{1}{8}$ ($4\sqrt{(\frac{1}{64} + \frac{25}{64})(64 + 64)} = 4\sqrt{52} < 29$). On $E_I$, $X_{a_I \to a'_I} = Q_I$ maps $A_{\ell_j} \cap I$ to $V_{\ell_j}^{(B)} := T_{R_I}(-\Delta_j)(A_{B\ell_j}) \cap I$. Let $S_I^{\mathrm{turn}} := \{z \in I : \operatorname{dist}(z, \partial V_{\ell_j}) \ge \frac{\ell_j}{8}\text{ and }\operatorname{dist}(z, \partial A_{B\ell_j}) \ge \frac{5}{8}\ell_j\}$, which has area $|S_I^{\mathrm{turn}}| \ge \frac{1}{2}(1 - \frac{5}{2 B})\ell_j \ge \frac{11}{32}\ell_j$ (for $B \ge 8$). For every $u \in G_I^{\mathrm{turn}} := \{u \in E_I : Q_I(u) \in S_I^{\mathrm{turn}}\}$, $u$ and $u + h_j$ have opposite colors in $A_{\ell_j}$, whereas $Q_I(u)$ and $Q_I(u) + h_j$ have the same color in $V_{\ell_j}^{(B)}$ and lie at distance $\ge \frac{\ell_j}{8}$ from $\partial V_{\ell_j}^{(B)}$, forcing $\max(|w_1(a'_I, u)|, |w_2(a'_I, u)|) \ge \frac{\ell_j}{8}$. Since $|G_I^{\mathrm{turn}}| \ge \frac{11}{32}\ell_j - 2|I \cap \mathcal B_0|$ and all turn intervals $[a_I, a'_I]$ are pairwise disjoint in time ($M_{\mathrm{ov}} = 1$), Theorem 12.5 gives (12.13).

2. *Part 2 (Full interleaved refinement):* Restrict to interior active columns $I$ ($2\ell_j \le e \le 1 - 2\ell_j$, $\frac{1}{\ell_j} - 3$ columns of total area $1 - 3\ell_j$) and set $\kappa_0 = \frac{1}{32}$ ($4\sqrt{(\frac{1}{1024} + \frac{25}{64})(1024 + 64)} = 4\sqrt{426.0625} < 83$). Define the core $E_I^{\mathrm{core}} := \{(x, y) \in [e - \frac{31}{32}\ell_j, e - \frac{1}{32}\ell_j)\times\mathbb T : \operatorname{dist}(y, \frac{\ell_j}{2}\mathbb Z) \ge \frac{1}{32}\ell_j\}$ (area $\frac{105}{128}\ell_j$, invariant under $+h_j$) and $E_I := E_I^{\mathrm{core}} \setminus (\mathcal B_I \cup (\mathcal B_I - h_j))$. Let $\mathcal T_I$ be the union of:
   - $[a_I, a''_I]\times [e - \frac{33}{32}\ell_j, e + \frac{49}{32}\ell_j]\times\mathbb T$ and $[c''_I, c_I]\times [e - \frac{33}{32}\ell_j, e + \frac{49}{32}\ell_j]\times\mathbb T$ (covering $Q_I$ and both exchanges $E_I$, with horizontal halo $L_{1, j} = \frac{1}{32}\ell_j$);
   - $(a''_I, c''_I)\times \big(([e - \ell_j, e - \frac{1}{2}\ell_j] \cup [e + \ell_j, e + \frac{3}{2}\ell_j])\times\mathbb T\big)$ (covering the dwell period, since $Q_I$ maps $\operatorname{dist}(y, \frac{\ell_j}{2}\mathbb Z) \ge \frac{1}{32}\ell_j$ to $\operatorname{dist}(x, \frac{\ell_j}{2}\mathbb Z) \ge \frac{1}{32}\ell_j$, so adding $L_{1, j} = \frac{1}{32}\ell_j$ stays inside $L_I \cup P_I$).

   Clearly $\mathcal T_I$ is Borel measurable and contains $\mathcal T_{\mathrm{traj}}(E_I)$. Since $2\ell_j \le e \le 1 - 2\ell_j$, every point of $\mathcal T_I$ has $x \in [\frac{31}{32}\ell_j, 1 - \frac{15}{32}\ell_j]$ (at distance $\ge \frac{15}{32}\ell_j > \sigma_S$ from the return edge $x = 0 \equiv 1$); moreover, during $[a_I, a''_I]$ and $[c''_I, c_I]$ the shears $S_t$ are off, and during $(a''_I, c''_I)$ every active shear $S_t$ has front $t \in (e + \frac{\ell_j}{4}, e + \frac{3\ell_j}{4})$ (at distance $\ge \frac{1}{4}\ell_j > \sigma_S$ from $L_I \cup P_I$). Hence $\mathcal T_I \cap \operatorname{supp}(D_x S_t) = \emptyset$. To check $M_{\mathrm{ov}} = 1$: distinct columns of the same width $\ell_j$ have disjoint time windows $[a_I, c_I] \subset (e, e + \ell_j)$; if a finer column $I$ of width $r \le \ell_c / B$ ($B \ge 8$) overlaps in time with a coarser column $I_c = [e_c - \ell_c, e_c)\times\mathbb T$, since $t_1(I_c)$ and $t_2(I_c)$ are integer multiples of $r$ while $[t_1(I), t_2(I)] \subset (e, e + r)$, the entire fine interval lies strictly in $(t_1(I_c), t_2(I_c)) = (e_c + \frac{\ell_c}{4}, e_c + \frac{3\ell_c}{4})$, so its time window lies in $(a''_{I_c}, c''_{I_c})$ while its entire tube $x$-span satisfies
   $$
   e - \frac{33}{32} r \ =\ t_1(I) - \frac{41}{32} r \ >\ e_c + \frac{\ell_c}{4} - \frac{41}{256}\ell_c \ =\ e_c + \frac{23}{256}\ell_c \ >\ e_c,
   $$
   $$
   e + \frac{49}{32} r \ =\ t_1(I) + \frac{41}{32} r \ <\ e_c + \frac{3\ell_c}{4} + \frac{41}{256}\ell_c \ =\ e_c + \frac{233}{256}\ell_c \ <\ e_c + \ell_c,
   $$
   strictly inside the coarse gap $(e_c, e_c + \ell_c)$ and thus disjoint from $\mathcal T_{I_c}$. Finally, on $E_I$, $X_{a_I \to c_I} = F_I$ carries $A_{\ell_j} \cap I$ to $A_{B\ell_j} \cap I$. Setting $S_{B\ell_j} := \{z \in I : \operatorname{dist}(z, \partial A_{B\ell_j}) \ge \frac{5}{8}\ell_j\}$ ($|I \setminus S_{B\ell_j}| = \frac{5}{2 B}\ell_j \le \frac{5}{16}\ell_j$) and $G_I^{\mathrm{ref}} := \{u \in E_I : F_I(u) \in S_{B\ell_j}\}$, every $u \in G_I^{\mathrm{ref}}$ has $|w_2(c_I, u)| \ge \frac{\ell_j}{8}$, with $|G_I^{\mathrm{ref}}| \ge (\frac{105}{128} - \frac{40}{128})\ell_j - 2|I \cap \mathcal B_0| > \frac{1}{2}\ell_j - 2|I \cap \mathcal B_0|$. Summing over interior active columns ($\sum_{j=1}^J (1 - 3\ell_j) > J - \frac{3}{B - 1}$) and applying Theorem 12.5 yields (12.14). $\square$

---

### 12.6 Numerical Stress Verification of Theorems 12.1–12.6 and Structural Takeaway [NUMERICAL / HEURISTIC — 2026-11-26 21:15 EST]

#### 1. Stress verification (`scripts/verify_sec12.c` Part 4 & fixed `scripts/opt_l2jac.c` — `0` violations)
- **Theorem 12.3(1) (Bidirectional exchange flux, Test 4a):** Across $20$ divergence-free flows with huge oscillating rigid drifts $\bar v_1 \in [-15, 42]$ and front speeds $\gamma' \in [-10, 33.7]$, $\max \mathrm{LHS}/\mathrm{RHS} = 0.18778 \le 1.0$ ($0$ violations).
- **Proposition 12.2 (Box half-turn & quarter-turn bounds, Test 4b):** Across $10$ exact $H_p$ realizations ($p \in \{2, 4, 8, 16, 32\}$), $\max \mathrm{LB}/\mathrm{cost} = 0.13182 \le 1.0$ ($0$ violations).
- **Lemma 12.4 (Anisotropic space-time tube rigidity, Test 4c):** Across $16/16$ active trials (cellular vortex and horizontal shear across aspect ratios $\delta_1/\delta_2 \in [1/4, 2]$), exact componentwise bound (12.11a) held with $\max \mathrm{LHS}/\mathrm{RHS} = 0.05127 \le 1.0$ ($0$ violations).
- **Corollary 12.6 (Space-time tube disjointness $M_{\mathrm{ov}} = 1$, Test 4d):** Exhaustive check of all $575$ interior active columns and all $165{,}025$ column pairs of `refs/sweeping-parallel-bands.tex` at $(B, J) = (8, 3)$ verified **`overlaps = 0`**, **`front_hits = 0`** (separating every tube from both $\{x = t\}$ and $\{x = 0 \equiv 1\}$ by $> \frac{1}{4}\ell_1$), total violations $= 0$.
- **Fix for `referee.md` Entry 12 item 45 (`scripts/opt_l2jac.c` Test 2):** Replaced direct 2-point double iteration by exact eigenvector-contraction tracking; at $r = 32$, `surv = 0.9781` and `E_pair = 0.4495` (matching `verify_sec10.c`'s `0.4494`).

#### 2. Structural diagnosis & exact remaining barrier to $o(L/\log L)$ `[HEURISTIC]`
Together, Theorems 12.1–12.6 give a complete answer to the multi-width isochronous / smooth-turn question:
1. **Isochronous nested ellipses cannot reduce $O(J)$ to $o(J)$:** Even after optimizing Neon's $\psi_{\mathrm{ell}}$ to strict uniform $O(1)$ smooth cost ($\le 7.39$ at $R_1 = 2^{48}$, Theorem 12.1(1)), its shell at width $\ell_j$ has area $O(\ell_j)$ rather than $\Theta(1)$ (and every steady flow obeys $\sum_j |S_j| \le 1$, Theorem 12.1(2)), while tiling it to cover area $\Theta(1)$ at width $\ell_j$ pays $\Omega(\max(w, h)^2)$ per box (Proposition 12.2), restoring $\Omega(J)$.
2. **Sweeping-front exchanges cannot drop below $\Omega(J)$:** By Theorem 12.3, *any* global smooth divergence-free replacement of the exchanges $E_I$ across one or many moving vertical fronts must pay $\Omega(J)$.
3. **Interleaved multi-width turns/refinements with $M_{\mathrm{ov}} = O(1)$ cannot drop below $\Omega(J)$:** By Theorem 12.5 and Corollary 12.6, *any* interleaved smooth divergence-free scheme whose column refinement/turn tubes have bounded space-time overlap $M_{\mathrm{ov}} = O(1)$ — specifically including every smooth realization of `refs/sweeping-parallel-bands.tex` — must pay $\Omega(J)$ for turns alone and $\Omega(J)$ for turns+exchanges, cleanly generalizing `refs/neon-notes.md` Corollary 4.2 to interleaved schemes.
4. **The sole surviving escape hatch — high space-time overlap $M_{\mathrm{ov}} = \omega(1)$ — is obstructed dynamically:** To beat $\Omega(J)$ in Theorem 12.5, a non-steady smooth flow must overlap $\omega(1)$ widths at the *same* space-time points $(t, \zeta)$. Our exact small-case tests (§12.1 item 3) reveal the sharp dynamical dilemma blocking $M_{\mathrm{ov}} = \omega(1)$: static multi-scale superposition achieves $\sqrt{J}$ static gradient cost via Khintchine cancellation but fails by advective decoherence, while comoving pushforward eliminates decoherence only at the cost of exponential intermediate-time Jacobian blowup ($\|D X_{1/2}^{(\infty)}\|_{\mathrm{op}} = \phi \implies \text{cost} \sim e^{c J}$). Proving an unconditional $\Omega(J)$ (or $\omega(1)$) lower bound for pure multi-scale turn/exchange targets such as $T_J = Q_{2^{-J}}\circ\cdots\circ Q_{2^{-1}}$ or $M_J(x, y) = (\sigma_J(x), \sigma_J(y))$ *without* any assumption on $M_{\mathrm{ov}}$ (ruling out $M_{\mathrm{ov}} = \omega(1)$ altogether) is the next natural milestone toward the general $\Omega(L/\log L)$ lower bound.


---

## 13. Obstructions Killing Dyadic-Band Moving-Disk / Trajectory Routes to `(S1)` and Exact Kantorovich / Regular–Singular Reductions (2026-11-26 22:28 EST)

Following `SHARP-TARGET.md` (updated 2026-11-26), the sole target is to settle the optimal mixing-cost rate for **all** smooth divergence-free flows on $[0, 1] \times \mathbb T^2$: either prove the sharp lower bound $\operatorname{cost}(b) \ge c\,L/\log L$ ($L := \log(1/\varepsilon)$) via the all-scales pair-stretching inequality
$$
\text{(S1):}\qquad
\mathcal E_{\mathrm{pair}}(X_1, \varepsilon)
\ :=\ \sup_{\pi_1\mu,\, \pi_2\mu \le \mathrm{Leb}} \iint_{\mathbb T^2\times\mathbb T^2} \log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}\,d\mu(u, v)
\ \le\ C(1 + \operatorname{cost}(b))\big(1 + \log(1 + L\,\operatorname{cost}(b))\big),
\tag{13.1}
$$
or construct smooth divergence-free flows that $\frac14$-mix $A_1$ at scale $\varepsilon$ at cost $o(L/\log L)$.

We first test the direct smooth analogue of our discrete all-scales pair-stretching theorems (Theorems 8.2, 10.2, and 11.1) combined with `refs/neon-notes.md` Lemma 8.2 across dyadic scale bands, and establish **three sharp obstructions** that kill this entire family of routes to `(S1)` (**Theorems 13.1–13.3**), while checking on each obstruction flow whether it yields a $o(L/\log L)$ counterexample (none does). We then pivot directly to the surviving framework and prove **three unconditional general-flow structural tools for `(S1)`** (**Theorem 13.4**):
1. **Theorem 13.1 `[PROVED]` (Complete breakdown of exact Cooperman moving disks on smooth flows at arbitrarily small cost $\delta \to 0$):** Adapting the 3-stage gather–swap–ungather flow of `refs/carbon-notes.md` §9.1, for every $\varepsilon \in (0, \frac{1}{64})$ and $\delta \in (0, \frac18)$ there is a smooth zero-mean divergence-free flow with $\operatorname{cost}(b) < \delta$ and $\mathcal E_{\mathrm{pair}}(X_1, \varepsilon) \le \min(2\delta, 5250\,\varepsilon^{5/12}) L \to 0$ that punches an $\varepsilon/2$-dense grid of pinholes into **every** exact moving disk $D_1(c) := X_1(B_\rho(c))$, driving Cooperman's exact moving-disk energy to $(1 - \frac{2\varepsilon}{\rho} - \delta)\log\frac{\rho}{\varepsilon}$ simultaneously at every radius $\rho \in [2\varepsilon, \frac18]$.
2. **Theorem 13.2 `[PROVED]` (Obstructions killing dyadic-band Lemma 8.2 defect summation & multiscale moving-disk Cooperman):**
   - *(1) Lacunary $\Theta(\sqrt{K})$ alignment-defect blowup:* An explicit steady smooth zero-mean divergence-free lacunary flow $b_{\mathrm{lac}}$ with $\|D_x b_{\mathrm{lac}}\|_{L^2} = 1$, $\operatorname{cost}(b_{\mathrm{lac}}) \le 1$, and $\mathcal E_{\mathrm{pair}}(X_1, \varepsilon) = O(1)$ forces the sum of dyadic alignment defects of `refs/neon-notes.md` Lemma 8.2 to blow up as $\sum_{j=1}^K \nu_j \ge 0.015\sqrt{K}$ (and an $a$-localized version $b_{\mathrm{lac}, a}$ supported in $(0, a)^2$ of cost $\le 1.01$ reproduces the same $\Omega(\sqrt{K})$ blowup at gradient height $\sim a^{-2}$, proving that $W^{2,1}$ truncation below height $a^{-2}$ cannot remove it).
   - *(2) $\mathrm{BMO}\times L^1$ linear $\Theta(Q)$ blowup & $O(1/M)$ single-open-set capture — even for pure $S_V + S_H$ with $\nu_j \equiv 0$:* Weighting Cooperman's moving-disk derivative over $Q$ dyadic bands by disjoint active densities $f_q = \mathbf 1_{A_q}$ ($\sum_{q=1}^Q f_q \le 1$) yields a $\mathrm{BMO}$ covering multiplicity that pairs linearly against a single unit-cost step-jump shear to $\frac{4(\pi/6 - \sqrt{3}/8)}{\pi}\,Q > 0.391\,Q$, whereas the true finite-time moving-disk increment is $< 0.07$ uniformly in $Q$. Conversely, on an explicit measure-preserving bijection $T_{\mathrm{diag}}$ uniformly interleaving $M = 2^p$ dyadic scales, **every** open set $D_0 = \mathbb T^2\setminus K_0$ (even adapted to $T_{\mathrm{diag}}$!) captures total mass at most $\frac{5}{M}$ at separation ratio $\frac14$.
3. **Theorem 13.3 `[PROVED]` (Obstructions killing positive-part trajectory stretching & pointwise Jacobian-reset + outer-supremum maximal bounds):**
   - *(1)* A unit-cost oscillating step-jump shear $b_M$ with $X_1 = \mathrm{id}$ ($\mathcal E_{\mathrm{pair}} = 0$) drives $\iint \int_0^1 (\frac{d}{dt}\log d_\varepsilon(X_t u, X_t v))_+\,dt\,d\mu \ge \frac{5}{96}\log\frac{1}{8\varepsilon}$.
   - *(2)* A smooth pure $S_V + S_H$ Pell-number alternating midpoint-jump cascade of cost $< 1$ stretches pairs by $\log\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} > 0.88\,J - 2$ while keeping pointwise Jacobian resets $m(u) = m(v) = 0$ (`refs/carbon-notes.md` Prop. 7.4(2)), outer-supremum maximal averages $\mathcal H_\varepsilon(u), \mathcal H_\varepsilon(v) < 100$, and outer-supremum Riesz averages $\mathcal R_\varepsilon(u), \mathcal R_\varepsilon(v) < 340$ uniformly in $J$.
4. **Theorem 13.4 `[PROVED]` (Exact Kantorovich duality for `(S1)`, 4-line quantile bridge `(S1) => (S2_\varepsilon)`, and unconditional Regular–Singular reduction of `(S1)`):**
   - *(1)* $\mathcal E_{\mathrm{pair}}(\Phi, \varepsilon)$ equals the exact symmetric Kantorovich dual $\inf\{2\int_{\mathbb T^2}\phi : \phi \in C(\mathbb T^2; [0, L]),\; \log^+\frac{d_\varepsilon(\Phi u, \Phi v)}{d_\varepsilon(u, v)} \le \phi(u) + \phi(v)\}$ (via a self-contained 5-line Hahn–Banach proof).
   - *(2)* Applying the $L^1$-boundedness of the $\frac78$-quantile maximal operator to the dual potential proves unconditionally for every continuous area-preserving $\Phi : \mathbb T^2 \to \mathbb T^2$ and $\varepsilon \in (0, \frac{1}{16})$ that
     $$
     \int_{\mathbb T^2} \log^+\!\Big(\mathcal M_{\mathrm{conc}, \varepsilon}^{\mathbb T^2}(\Phi)(u)\Big)\,du \ \le\ \log 2 + 288\,\mathcal E_{\mathrm{pair}}(\Phi, \varepsilon),
     $$
     directly bridging `(S1)` to the $\varepsilon$-truncated torus form of Carbon's `(S2)`.
   - *(3)* For **every** smooth divergence-free $b$ on $[0, 1]\times\mathbb T^2$ and every $\Lambda \ge 450$ (e.g. $\Lambda = L^A$), explicit coordinate-wise McShane Lipschitz truncation $b = b^{\mathrm{reg}} + b^{\mathrm{sing}}$ off $U_\Lambda(t) := \{M_2(|D_x b(t)|_F) > \Lambda\|D_x b(t)\|_{L^1}\}$ unconditionally reduces `(S1)` (up to $O(\operatorname{cost}(b)\log\Lambda)$) to bounding the signed radial integral of the $O(\Lambda^{-1})$-supported singular velocity $b^{\mathrm{sing}}(t)$ ($\operatorname{supp} b^{\mathrm{sing}}(t) \subset \overline{U_\Lambda(t)}$, $|U_\Lambda(t)| \le \frac{225}{\Lambda}$, $\|b^{\mathrm{sing}}(t)\|_{L^1} < 6\cdot 10^5\Lambda^{-1/2}\|D_x b(t)\|_{L^1}$).

---

### 13.1 Pinhole Breakdown of Exact Cooperman Moving Disks on Smooth Flows [PROVED — 2026-11-26 22:28 EST]

**Theorem 13.1 (Breakdown of exact moving disks at arbitrarily small cost $\delta \to 0$).** *For every $\varepsilon \in (0, \frac{1}{64})$ ($L := \log(1/\varepsilon)$) and every $\delta \in (0, \frac18)$, there exists a smooth zero-mean divergence-free velocity field $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ with time-one map $X_1$ such that:*
1. $\operatorname{cost}(b) < \delta$ *and* $|\{u \in \mathbb T^2 : X_1(u) \ne u\}| < \min(\delta,\, 2625\,\varepsilon^{5/12})$ *(whence $\mathcal E_{\mathrm{pair}}(X_1, \varepsilon) \le \min(2\delta,\, 5250\,\varepsilon^{5/12})\,L \to 0$ as $\varepsilon\to 0$, so the flow satisfies `(S1)` even at fixed $\delta$);*
2. *yet simultaneously for every radius $\rho \in [2\varepsilon, \frac18]$, setting $D_1(c) := X_1(B_\rho(c))$ and $r_1(u, c) := \operatorname{dist}_{\mathbb T^2}(X_1(u), D_1(c)^c)$, Cooperman's exact moving-disk energy satisfies*
   $$
   \mathcal E_\rho(X_1, \varepsilon)
   \ :=\ \frac{1}{\pi\rho^2}\int_{\mathbb T^2}\int_{B_\rho(c)} \log\frac{\rho}{\max\big(r_1(u, c),\, \varepsilon\big)}\,du\,dc
   \ \ge\ \left(1 - \frac{2\varepsilon}{\rho} - \delta\right)\log\frac{\rho}{\varepsilon}.
   \tag{13.2}
   $$
   *In particular, taking $\delta := e^{-L/12}$ (for $\varepsilon$ small enough that $e^{-L/12} < \frac18$) and $\rho = \frac18$ gives $\operatorname{cost}(b) < e^{-L/12} \to 0$ and $\mathcal E_{\mathrm{pair}}(X_1, \varepsilon) < 2 L e^{-L/12} \to 0$, while $\mathcal E_{1/8}(X_1, \varepsilon) \ge (1 - 17 e^{-L/12})(L - \log 8) = (1 - o(1))L$.*

*Proof.* Recall `refs/carbon-notes.md` Lemmas 9.1a and 9.1b (verified `Correct` in `refs/carbon-notes.md` §9.1): for a fixed radial cutoff $\vartheta \in C_c^\infty(B_2(0); [0, 1])$ equal to $1$ on $\overline{B_1(0)}$ and unit vector $e = (e_1, e_2) \in \mathbb S^1$, $\phi_e(y) := (e_2 y_1 - e_1 y_2)\vartheta(|y|)$ has rotation-invariant $L^1$ Hessian norm $C_\phi := \int_{B_2(0)} |D^2\phi_e(y)|_F\,dy$. Taking $e = e_1$ gives $v := \nabla^\perp\phi_{e_1} = (1, 0)$ on $\overline{B_1(0)}$ and $v \equiv 0$ outside $B_2(0)$; for every $y_2 \in (-1, 1)$, $\int_{-2}^2 |\partial_1 v_1(y_1, y_2)|\,dy_1 \ge |v_1(0, y_2) - v_1(-2, y_2)| + |v_1(2, y_2) - v_1(0, y_2)| = 2$, so integrating over $y_2 \in (-1, 1)$ gives $C_\phi = \int_{B_2(0)} |D v|_F\,dy \ge 4$.

Let $m \ge \max\big(10^{12},\, \lceil\varepsilon^{-1/3}\rceil,\, \lceil(400 C_\phi/\delta)^4\rceil\big)$ be an even integer, and set $N := 2 m^3$, $w := m^{-17/4}$, $r_0 := w$, $r_1 := 5 m w$, $r_2 := 25 m^2 w$, and $R_3 := 5 m r_2 = 125 m^{-5/4}$. Partition $(0, 1)^2$ into the four quadrants $Q_{\alpha, \beta} := (\frac\alpha2, \frac\alpha2 + \frac12)\times(\frac\beta2, \frac\beta2 + \frac12)$ ($\alpha, \beta \in \{0, 1\}$) with centers $c_{\alpha, \beta} := (\frac14 + \frac\alpha2, \frac14 + \frac\beta2)$, and run the identical 3-stage collision-free $m\times m$ block gather $G$ of `refs/carbon-notes.md` Theorem 9.1 (using Lemma 9.1b at sides $L_1 = \frac{1}{2 m^2}$, $L_2 = \frac{1}{2 m}$, $L_3 = \frac12$, since $20 m^2 r_0 = 20 m^{-9/4} \le L_1$, $20 m^2 r_1 = 100 m^{-5/4} \le L_2$, $20 m^2 r_2 = 500 m^{-1/4} \le L_3$) inside each quadrant $Q_{\alpha, \beta}$. Then $G$ translates every closed disk $\overline{B_w(p_{I, J})}$ of the uniform $N\times N$ grid $\{p_{I, J} := (\frac{2I - 1}{2N}, \frac{2J - 1}{2N}) : 1 \le I, J \le N\}$ rigidly into $\overline{B_{R_3}(c_{\alpha, \beta})}$ (where $p_{I, J} \in Q_{\alpha, \beta}$), identically modulo $(\frac12, 0), (0, \frac12), (\frac12, \frac12)$, at total cost
$$
\operatorname{cost}(G)
\ \le\ 4 m^4(3 C_\phi m^2 r_0 L_1) + 4 m^2(3 C_\phi m^2 r_1 L_2) + 4(3 C_\phi m^2 r_2 L_3)
\ =\ (6 + 30 + 150)\,C_\phi\,m^{-1/4}
\ =\ 186\,C_\phi\,m^{-1/4}.
$$

Next, construct the swap flow $S$ exchanging $\overline{B_{R_3}(c_{0,0})} \leftrightarrow \overline{B_{R_3}(c_{1,1})}$ and $\overline{B_{R_3}(c_{1,0})} \leftrightarrow \overline{B_{R_3}(c_{0,1})}$ by rigid translation along six collision-free polygonal moves via `refs/carbon-notes.md` Lemma 9.1a (in $(0, 1)^2$, using parking spot $q_* := (\frac12, \frac18)$):
1. $c_{0,0} = (\frac14, \frac14) \to (\frac12, \frac18)$ (length $\frac{\sqrt5}{8} < 0.28$, distance $\ge \frac14$ from $c_{1,0}, c_{0,1}, c_{1,1}$);
2. $c_{1,1} = (\frac34, \frac34) \to (\frac14, \frac14)$ along $x_1 = x_2$ (length $\frac{1}{\sqrt2} < 0.71$, distance $\frac{1}{2\sqrt2} > \frac14$ from $c_{1,0}, c_{0,1}$ and $\frac{3}{8\sqrt2} > \frac14$ from $q_*$);
3. $(\frac12, \frac18) \to (\frac78, \frac18) \to (\frac78, \frac34) \to (\frac34, \frac34)$ (length $\frac38 + \frac58 + \frac18 = 1.125$, distance $\ge \frac18$ from all three occupied centers $c_{0,0}, c_{1,0}, c_{0,1}$);
4. Moves 4–6 are the exact reflection $x_1 \mapsto 1 - x_1$ of Moves 1–3, swapping $c_{1,0} \leftrightarrow c_{0,1}$ via the now-empty parking spot $q_* = (\frac12, \frac18)$ at identical clearance $\ge \frac18$.

Since $R_3 = 125 m^{-5/4} < 10^{-12} \ll \frac{1}{32}$, the $2 R_3$-tubes $\mathcal T_{2 R_3}(\Gamma_s)$ stay strictly inside $(0, 1)^2$ and disjoint from all waiting/parked balls. Their total length is $< 2(0.28 + 0.71 + 1.125) = 4.23 < 5$, so $\operatorname{cost}(S) \le 5 C_\phi R_3 = 625 C_\phi m^{-5/4}$ and $A_S := \operatorname{supp}(S) \subset \bigcup_{s=1}^6 \mathcal T_{2 R_3}(\Gamma_s)$ has area $|A_S| \le 4 R_3\cdot 5 + 6\pi(2 R_3)^2 < 21 R_3 = 2625 m^{-5/4}$.

Concatenating $G$, $S$, and the time-reversal $G^{-1}$ on $[0, 1]$ yields a smooth zero-mean divergence-free velocity field $b$ with time-one map $X_1 = G^{-1}\circ S\circ G$:
- *Cost and support:* $\operatorname{cost}(b) \le 2\operatorname{cost}(G) + \operatorname{cost}(S) \le (372 m^{-1/4} + 625 m^{-5/4}) C_\phi < 400 C_\phi m^{-1/4} \le \delta$ (as $m \ge 10^{12}$). Outside $G^{-1}(A_S)$, $S$ fixes $G(u)$, so $X_1(u) = u$; by area preservation of $G$ and $m \ge \varepsilon^{-1/3}$, $|\{X_1 \ne \mathrm{id}\}| \le |A_S| < 2625 m^{-5/4} \le \min(\delta,\, 2625\,\varepsilon^{5/12})$ (using $2625(\delta/(400 C_\phi))^5 < \delta$ as $C_\phi \ge 4$). Hence for every $\mu$ with marginals $\le \mathrm{Leb}$, the integrand $\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}$ vanishes off $(G^{-1}(A_S)\times\mathbb T^2)\cup(\mathbb T^2\times G^{-1}(A_S))$ and is $< L$ everywhere, giving $\mathcal E_{\mathrm{pair}}(X_1, \varepsilon) \le \min(2\delta,\, 5250\,\varepsilon^{5/12})\,L$.
- *Pinhole ejection on every moving disk:* Because $G$ acts identically on all four quadrants modulo $(\frac12, 0), (0, \frac12), (\frac12, \frac12)$ and $S$ translates each $\overline{B_{R_3}(c_{\alpha, \beta})}$ by $(\frac12, \frac12)\bmod\mathbb Z^2$, every grid center $p_{I, J}$ satisfies $X_1^{-1}(p_{I, J}) = p_{I, J} + (\frac12, \frac12)\bmod\mathbb Z^2$. Fix any $\rho \in [2\varepsilon, \frac18]$, any $c \in \mathbb T^2$, and any $u \in B_{\rho - \varepsilon}(c)\setminus G^{-1}(A_S)$. Then $X_1(u) = u$. Because the grid spacing satisfies $\frac{1}{N} = \frac{1}{2 m^3} \le \frac{\varepsilon}{2}$, some grid point $p_* = p_{I, J}$ satisfies $d_{\mathbb T^2}(u, p_*) \le \frac{1}{\sqrt2 N} \le \frac{\varepsilon}{2\sqrt2} < \frac{\varepsilon}{2}$. Thus $d_{\mathbb T^2}(p_*, c) < \frac{\varepsilon}{2} + \rho - \varepsilon < \rho \le \frac18$, while $d_{\mathbb T^2}(p_*, X_1^{-1}(p_*)) = \frac{1}{\sqrt2}$, so $d_{\mathbb T^2}(X_1^{-1}(p_*), c) \ge \frac{1}{\sqrt2} - \frac18 > \frac12 > \rho$. Hence $X_1^{-1}(p_*) \notin B_\rho(c)$, so $p_* \notin X_1(B_\rho(c)) = D_1(c)$, giving $r_1(u, c) = \operatorname{dist}_{\mathbb T^2}(u, D_1(c)^c) \le d_{\mathbb T^2}(u, p_*) < \varepsilon$. Applying Tonelli over $u \notin G^{-1}(A_S)$ and $c \in B_{\rho - \varepsilon}(u)$ (area $\pi(\rho - \varepsilon)^2$) yields
  $$
  \mathcal E_\rho(X_1, \varepsilon)
  \ \ge\ \frac{\pi(\rho - \varepsilon)^2}{\pi\rho^2}\big(1 - |G^{-1}(A_S)|\big)\log\frac{\rho}{\varepsilon}
  \ \ge\ \left(1 - \frac{2\varepsilon}{\rho} - \delta\right)\log\frac{\rho}{\varepsilon}. \qquad \square
  $$

*Remark (Why Theorem 13.1 does not yield a $o(L/\log L)$ counterexample).* Theorem 13.1 kills every direct smooth extension of exact moving-disk theorems (Theorems 6.4, 8.2, 9.1, 11.1) with $D_t(c) = X_t(B_\rho(c))$, forcing any moving-disk approach for general smooth flows either to decouple $D_t(c)$ via smoothing (capped at $\log L$ by `refs/neon-notes.md` Prop. 9.1) or to switch off hard boundary distance altogether. Checking the counterexample direction per `SHARP-TARGET.md`: if one attempts to scale up the $K$-stage $m\times m$ gather tree of Lemma 9.1b so that the $m^{2K} = \varepsilon^{-2}$ disks fill area $\Theta(1)$ (radius $r_0 \asymp m^{-K}$), area preservation forces the stage-$j$ cluster radius to satisfy $r_j \ge m^j r_0$, making every stage cost $m^{2(K-j)}\cdot m^2 r_{j-1} m^{-(K-j+1)} = \Omega(m)$ and total cost $\Omega(K m) \ge \Omega(L)$ (since $K\log m = L$).

---

### 13.2 Obstructions Killing Dyadic-Band Lemma 8.2 Summation and Multiscale Moving Disks [PROVED — 2026-11-26 22:28 EST]

Even if exact moving disks are replaced by `refs/neon-notes.md` Lemma 8.2 on $K$ dyadic scale bands — or even on pure $S_V + S_H$ with zero smooth approximation error — two independent obstructions block summing across scales.

**Theorem 13.2 (Lacunary $\sqrt{K}$ alignment-defect blowup, $\mathrm{BMO}\times L^1$ weighted Cooperman blowup, and $O(1/M)$ single-open-set capture).**
1. *(Smooth lacunary flow killing linear summation of Lemma 8.2 alignment defects across scales, even after $W^{2,1}$ truncation)* *For every integer $K \ge 6$, define the steady smooth zero-mean divergence-free velocity field on $\mathbb T^2$:*
   $$
   b_{\mathrm{lac}}(x_1, x_2) \ :=\ \frac{1}{2\pi\sqrt{K}}\sum_{k=1}^K \Big(256^{-k}\sin(2\pi 256^k x_2),\ 256^{-k}\sin(2\pi 256^k x_1)\Big),
   \tag{13.3}
   $$
   *with $F := D_x b_{\mathrm{lac}}$, Gaussian-smoothed fields $F_j := F *_x g_{\sigma_j}$ at scales $\sigma_j := \frac18\cdot 256^{-j}$ ($0 \le j \le K$, where $g_\sigma(x) := \sum_{n\in\mathbb Z^2}\frac{1}{2\pi\sigma^2}e^{-|x+n|^2/(2\sigma^2)}$ has Fourier coefficients $e^{-2\pi^2|\xi|^2\sigma^2}$; equivalently the heat kernel $p_{\sigma_j^2/2}$ in the $e^{-4\pi^2|\xi|^2 s}$ convention of `refs/explicit-lower-bound.tex`, while $p_{\sigma_j^2}$ gives the same conclusion with constant $0.009\sqrt{K}$), unit alignment directions $U_{j-1}(x) := F_{j-1}(x)/|F_{j-1}(x)|_F$ (or $0$ where $F_{j-1} = 0$), and dyadic alignment defects $\nu_j := \int_{\mathbb T^2}|F_j(x) - \langle F_j(x), U_{j-1}(x)\rangle_+ U_{j-1}(x)|_F\,dx$. Then $\|D_x b_{\mathrm{lac}}\|_{L^2(\mathbb T^2)} = 1$, $\operatorname{cost}(b_{\mathrm{lac}}) \le 1$, and $\mathcal E_{\mathrm{pair}}(X_1, \varepsilon) \le C_0$ independently of $K$ and $\varepsilon$, **yet** $\nu_j \ge \frac{0.045}{\sqrt{K}}$ for every $j \in \{\lceil 2 K / 3\rceil, \dots, K\}$ and hence*
   $$
   \sum_{j=1}^K \nu_j \ \ge\ 0.015\,\sqrt{K}.
   \tag{13.4}
   $$
   *Moreover, for every concentration scale $a = 256^{-m_0} \in (0, \frac14]$ ($m_0 \ge 1$) and $k_0 := m_0 + 2$, the localized divergence-free field $b_{\mathrm{lac}, a} := \nabla^\perp\big(a^{-2}\chi(x/a)\psi_{\mathrm{lac}}^{(k_0)}(x)\big)$ (supported in $(0, a)^2$, with $\psi_{\mathrm{lac}}^{(k_0)}(x_1, x_2) := \frac{1}{4\pi^2\sqrt{K}}\sum_{k=k_0+1}^{k_0+K} 256^{-2k}(\cos(2\pi 256^k x_1) - \cos(2\pi 256^k x_2))$) satisfies $\operatorname{cost}(b_{\mathrm{lac}, a}) \le 1.01$, $|D_x b_{\mathrm{lac}, a}|_F \asymp a^{-2}$ on $[\frac{a}{4}, \frac{3a}{4}]^2$, and $\sum_{j=k_0+1}^{k_0+K} \nu_j(b_{\mathrm{lac}, a}) \ge 8\cdot 10^{-4}\,\sqrt{K}$ independently of $a$.*
2. *(Multiscale moving-disk obstructions — even on pure $S_V + S_H$ with $\nu_j \equiv 0$)*
   - *(a) $\mathrm{BMO}\times L^1$ linear $\Theta(Q)$ blowup of band-weighted Cooperman:* *For any integer $Q \ge 1$, let $\rho_q := 2^{-q}$ and $A_q := \{z \in \mathbb T^2 : \frac12\rho_q \le |z_1| < \rho_q\}$ ($1 \le q \le Q$, pairwise disjoint, so $\sum_{q=1}^Q \mathbf 1_{A_q} \le 1$). On the unit-cost vertical step-jump shear $V(x_1, x_2) = (x_1, x_2 + \frac12\mathbf 1_{\{x_1 \in (0, 1/2)\}})$ (whose jump at $x_1 = 0$ has unit variation measure $\delta_0(x_1)\,dx_2$), the weighted Cooperman dual covering multiplicity $M_{\mathrm{cov}}(x) := \sum_{q=1}^Q (\mathbf 1_{A_q} * \frac{\mathbf 1_{B_{\rho_q}}}{\pi\rho_q^2})(x)$ satisfies*
     $$
     \int_{\mathbb T^2} M_{\mathrm{cov}}(x)\,d|Dg|(x) \ \ge\ \frac{4(\frac{\pi}{6} - \frac{\sqrt3}{8})}{\pi}\,Q \ >\ 0.391\,Q,
     \tag{13.5}
     $$
     *whereas the true finite-time moving-disk energy increment satisfies $\sum_{q=1}^Q \frac{1}{\pi\rho_q^2}\int_{\mathbb T^2}\int_{A_q\cap B_{\rho_q}(c)} \log^+\frac{r_0(u, c)}{r_1(u, c)}\,du\,dc < \log 2 - \frac58 < 0.07$ uniformly in $Q$.*
   - *(b) $O(1/M)$ capture ceiling for any single open set (even $\mu$-adapted):* *For every $M = 2^p \ge 2$, set $\delta := 2^{-(M + p + 6)}$, partition $\mathbb T^2$ into vertical strips $I_n := [n\delta, (n + 1)\delta)\times\mathbb T$ ($0 \le n < 1/\delta$), set $E_k := \bigsqcup_{n \equiv k - 1\pmod M} I_n$ ($1 \le k \le M$), and define the exact area-preserving bijection $T_{\mathrm{diag}}(x_1, x_2) := (x_1 + 2^{-k}\bmod 1,\, x_2)$ for $(x_1, x_2) \in E_k$ (so $d_{\mathbb T^2}(u, T_{\mathrm{diag}}(u)) = 2^{-k}$ on $E_k$, $|E_k| = \frac1M$). Then for **every** closed set $K_0 \subset \mathbb T^2$ ($D_0 := \mathbb T^2\setminus K_0$) and every $c_0 \in [\frac{1}{32}, 1]$,*
     $$
     \Big|\Big\{u \in D_0 : T_{\mathrm{diag}}(u) \in K_0 \ \text{ and }\ \operatorname{dist}_{\mathbb T^2}(u, K_0) \ge c_0\,d_{\mathbb T^2}(u, T_{\mathrm{diag}}(u))\Big\}\Big|
     \ \le\ \frac{\lfloor\log_2(4/c_0)\rfloor + 1}{M}\,|D_0|.
     \tag{13.6}
     $$
     *(In particular, at $c_0 = \frac14$ the captured mass is at most $\frac{5}{M}$.)*

*Proof.*
**Part 1.** Put $\lambda_k := 256^k$. Direct differentiation gives $F(x_1, x_2) = \begin{pmatrix} 0 & A(x_2) \\ A(x_1) & 0 \end{pmatrix}$ with $A(t) := \frac{1}{\sqrt{K}}\sum_{k=1}^K \cos(2\pi\lambda_k t)$. By orthogonality of $\{\cos(2\pi\lambda_k t)\}$, $\|A\|_{L^2(\mathbb T)}^2 = \frac12$, so $\|F\|_{L^2(\mathbb T^2)}^2 = 2\|A\|_{L^2(\mathbb T)}^2 = 1$ and $\operatorname{cost}(b_{\mathrm{lac}}) = \|F\|_{L^1} \le \|F\|_{L^2} = 1$. By the $L^2$-boundedness of the 2D Hardy–Littlewood maximal operator $M_2$ and the ray-averaging inequality (`refs/carbon-notes.md` Prop. 6.1 Step 2–3), $\mathcal E_{\mathrm{pair}}(X_1, \varepsilon) \le 32\|M_2(|F|_F)\|_{L^1} \le 32\|M_2(|F|_F)\|_{L^2} \le C_0\|F\|_{L^2} = C_0$ uniformly in $K$ and $\varepsilon$.

For $0 \le j \le K$, the Gaussian Fourier multipliers of $g_{\sigma_j}$ are $\mu_{j, k} := \exp(-2\pi^2(\lambda_k\sigma_j)^2) = \exp(-\frac{\pi^2}{32}\cdot 65536^{k - j})$, giving $F_j(x_1, x_2) = \begin{pmatrix} 0 & A^{(j)}(x_2) \\ A^{(j)}(x_1) & 0 \end{pmatrix}$ with $A^{(j)}(t) = \frac{1}{\sqrt{K}}\sum_{k=1}^K \mu_{j, k}\cos(2\pi\lambda_k t)$. Identify off-diagonal matrices $\begin{pmatrix} 0 & a \\ b & 0 \end{pmatrix}$ isometrically with $(a, b) \in \mathbb R^2$, writing $v_j(x) := (A^{(j)}(x_2), A^{(j)}(x_1))$, $u(x) := v_{j-1}(x)/|v_{j-1}(x)|$, and $\Delta_j := v_j - v_{j-1} = (\delta_j(x_2), \delta_j(x_1))$. Because $v_{j-1}\cdot u^\perp = 0$, pointwise $|F_j - \langle F_j, U_{j-1}\rangle_+ U_{j-1}|_F \ge |v_j\cdot u^\perp| = |\Delta_j\cdot u^\perp|$.

Fix any $j \in \{\lceil 2 K / 3\rceil, \dots, K\}$ (since $K \ge 6$, there are at least $K/3$ such indices, and $j - 1 \ge \frac{2K}{3} - 1$). Note the multiplier values: $c_0 := \mu_{j, j} - \mu_{j-1, j} = e^{-\pi^2/32} - e^{-2048\pi^2} > 0.734$; for $k \le j - 2$, $\mu_{j-1, k} > 0.9999$; for $k = j - 1$, $\mu_{j-1, j-1} > 0.734$ and $0 < \mu_{j, j-1} - \mu_{j-1, j-1} < 0.27$; for $k \ge j + 1$, $\mu_{j, k} < e^{-2000\pi^2} < 10^{-1000}$.
1. *Exact Paley–Zygmund lower bound on $\{|v_{j-1}| \ge \frac12\sigma\}$:* Put $S(t) := A^{(j-1)}(t)$ and $Z(x) := |v_{j-1}(x)|^2 = S(x_1)^2 + S(x_2)^2$. Since $\lambda_k = 256^k$ satisfies $\lambda_a > 3\lambda_{a-1}$, the equation $\pm\lambda_{k_1}\pm\lambda_{k_2}\pm\lambda_{k_3}\pm\lambda_{k_4} = 0$ has no solutions except pairwise equalities, so $\mathbb E[S^2] = \frac{1}{2K}\sum_{k=1}^K \mu_{j-1, k}^2 =: \frac{\sigma^2}{2}$ and $\mathbb E[S^4] = \frac{3}{8 K^2}\sum_k \mu_{j-1, k}^4 + \frac{3}{2 K^2}\sum_{k < \ell}\mu_{j-1, k}^2\mu_{j-1, \ell}^2 < 3(\mathbb E[S^2])^2$. Because $x_1, x_2$ are independent, $\mathbb E[Z] = \sigma^2 \ge \frac{1}{K}((j - 2)\cdot 0.999 + 0.734^2) \ge \frac{j - 1.5}{K} \ge \frac{2K/3 - 1.5}{K} \ge \frac{5}{12} > 0.41$ (for $K \ge 6$), and $\mathbb E[Z^2] = 2\mathbb E[S^4] + 2(\mathbb E[S^2])^2 < 2\sigma^4$. By Paley–Zygmund at $\theta = \frac14$, $G := \{x \in \mathbb T^2 : |v_{j-1}(x)| \ge \frac12\sigma\}$ satisfies $|G| > \frac{(3/4)^2}{2} = \frac{9}{32} > 0.28$, with $\frac12\sigma > 0.32$.
2. *Period-square integration:* Partition $\mathbb T^2$ into the $\lambda_j^2$ squares $Q_{a, b} := [a\lambda_j^{-1}, (a + 1)\lambda_j^{-1})\times[b\lambda_j^{-1}, (b + 1)\lambda_j^{-1})$ with centers $z_Q$. Across every $Q$, each $k \le j - 1$ cosine changes by at most $2\pi\lambda_k\cdot\frac12\lambda_j^{-1} = \pi\cdot 256^{k - j}$ from center $z_Q$, so $\sup_{x\in Q}|v_{j-1}(x) - v_{j-1}(z_Q)| \le \frac{\sqrt2}{\sqrt{K}}\sum_{m=1}^\infty \pi 256^{-m} = \frac{\sqrt2\pi}{255\sqrt{K}} < \frac{0.018}{\sqrt{K}} < 0.008$ (for $K \ge 6$). Hence every square $Q$ meeting $G$ has $|v_{j-1}(z_Q)| > 0.32 - 0.008 > 0.30$ and total union $\mathcal G_j$ of area $|\mathcal G_j| \ge |G| > 0.28$. On each $Q \subset \mathcal G_j$, setting the constant unit vector $w_Q := u^\perp(z_Q) = (w_1, w_2)$ gives $|u^\perp(x) - w_Q| \le \frac{2|v_{j-1}(x) - v_{j-1}(z_Q)|}{|v_{j-1}(z_Q)|} < \frac{0.12}{\sqrt{K}}$ for all $x \in Q$. Writing $\Delta_j(x)\cdot w_Q = \frac{c_0}{\sqrt{K}}(w_1\cos(2\pi\lambda_j x_2) + w_2\cos(2\pi\lambda_j x_1)) + C_Q + \tilde r_Q(x)$ where $C_Q$ is the value of the $k \ne j$ sum at $z_Q$, we have $|\tilde r_Q(x)| < \frac{0.018}{\sqrt{K}}$ on $Q$. Assuming without loss of generality $|w_1| \ge \frac{1}{\sqrt2}$ (by $|w_1|^2 + |w_2|^2 = 1$), integrating in $x_1$ inside $|\cdot|$ kills $w_2\cos(2\pi\lambda_j x_1)$, and averaging $x_2$ with $x_2 + \frac12\lambda_j^{-1}$ cancels $C_Q$:
   $$
   \fint_Q \Big|\frac{c_0}{\sqrt{K}}\big(w_1\cos(2\pi\lambda_j x_2) + w_2\cos(2\pi\lambda_j x_1)\big) + C_Q\Big|\,dx
   \ \ge\ \frac{c_0}{\sqrt{K}}\cdot\frac{2}{\pi}|w_1|
   \ \ge\ \frac{0.734\sqrt2}{\pi\sqrt{K}}
   \ >\ \frac{0.330}{\sqrt{K}}.
   $$
   Meanwhile $\|\Delta_j\|_{L^1(\mathbb T^2)} \le \|\Delta_j\|_{L^2(\mathbb T^2)} = \frac{1}{\sqrt{K}}(\sum_k (\mu_{j, k} - \mu_{j-1, k})^2)^{1/2} < \frac{\sqrt{0.74^2 + 0.27^2 + 10^{-4}}}{\sqrt{K}} < \frac{0.80}{\sqrt{K}}$. Summing over all $Q \subset \mathcal G_j$ (and using $K \ge 6 \implies \frac{0.096}{K} < \frac{0.040}{\sqrt{K}}$) yields
   $$
   \nu_j \ \ge\ \int_{\mathcal G_j}\big(|\Delta_j\cdot w_Q| - |u^\perp - w_Q|\,|\Delta_j|\big)\,dx
   \ >\ 0.28\,\frac{0.330 - 0.018}{\sqrt{K}} - \frac{0.12}{\sqrt{K}}\cdot\frac{0.80}{\sqrt{K}}
   \ >\ \frac{0.087 - 0.040}{\sqrt{K}}
   \ >\ \frac{0.045}{\sqrt{K}}.
   $$
   Summing over $j \in \{\lceil 2 K / 3\rceil, \dots, K\}$ gives $\sum_{j=1}^K \nu_j \ge \frac{K}{3}\cdot\frac{0.045}{\sqrt{K}} = 0.015\sqrt{K}$, proving (13.4).

For the localized field $b_{\mathrm{lac}, a}$ ($a = 256^{-m_0}$, $k_0 = m_0 + 2$, so $\lambda_{k_0} = 65536/a$), construct $\eta_1 \in C_c^\infty((0, 1); [0, 1])$ equal to $1$ on $[\frac14, \frac34]$ via $\eta_1 := \mathbf 1_{[1/8, 7/8]} * (8\mathbf 1_{[-1/16, 1/16]}) * (8\mathbf 1_{[-1/16, 1/16]}) * \rho$ (for a nonnegative $C_c^\infty$ bump $\rho$ supported in $(-1/64, 1/64)$), so $|\eta_1'| \le 8$, $|\eta_1''| \le 64$, and $\chi(y_1, y_2) := \eta_1(y_1)\eta_1(y_2)$ satisfies $|\nabla\chi| \le 8\sqrt2 < 12$ and $|D^2\chi|_F \le 128$. Expanding $D^2(a^{-2}\chi(x/a)\psi_{\mathrm{lac}}^{(k_0)})$ on $(0, a)^2$: the main term $a^{-2}\chi(x/a) D^2\psi_{\mathrm{lac}}^{(k_0)}$ has $L^1$ norm $\le 1$ (by $a$-periodicity of $D^2\psi_{\mathrm{lac}}^{(k_0)}$); since $|\nabla\psi_{\mathrm{lac}}^{(k_0)}| \le \frac{1}{2\pi}\sum_{k > k_0}\lambda_k^{-1} < \frac{1}{2\pi\cdot 255\lambda_{k_0}}$ and $|\psi_{\mathrm{lac}}^{(k_0)}| < \frac{1}{4\pi^2\cdot 65535\lambda_{k_0}^2}$, the product-rule cross terms have $L^1$ norm $< \frac{24}{2\pi\cdot 255\cdot 65536} + \frac{128}{4\pi^2\cdot 65535\cdot 65536^2} < 10^{-5}$, giving $\operatorname{cost}(b_{\mathrm{lac}, a}) \le 1.01$. On the core $Q_{\mathrm{core}} := [\frac{3a}{8}, \frac{5a}{8}]^2$ (area $\frac{a^2}{16}$, distance $\ge \frac{a}{8} = 8192\lambda_{k_0}^{-1} > 1000\sigma_{k_0}$ from $\operatorname{supp}(1 - \chi(\cdot/a))$), $F_j(b_{\mathrm{lac}, a})$ agrees with $a^{-2} F_j^{\mathrm{per}}$ up to $< e^{-10^5}$ for all $k_0 < j \le k_0 + K$, and since $a^{-1} = 256^{m_0}$ divides $\lambda_{k_0+1}$, $Q_{\mathrm{core}}$ is an exact union of $\frac{1}{16}$ of the period cells of $\psi_{\mathrm{lac}}^{(k_0)}$; the $a^2$ area cancels $a^{-2}$ in $F_j$, giving $\sum_{j=k_0+1}^{k_0+K}\nu_j(b_{\mathrm{lac}, a}) \ge \frac{1}{16}(0.015\sqrt{K} - 10^{-10}) > 8\cdot 10^{-4}\sqrt{K}$.

**Part 2(a).** For every $q \in \{1, \dots, Q\}$ and every point $x = (0, x_2)$ on the jump line $\{x_1 = 0\}$, the intersection $B_{\rho_q}(x)\cap A_q = \{(\rho_q u, x_2 + \rho_q v) : u^2 + v^2 < 1,\; \frac12 \le |u| < 1\}$ has exact area $\rho_q^2\cdot 4\int_{1/2}^1 \sqrt{1 - u^2}\,du = 4\rho_q^2(\frac{\pi}{6} - \frac{\sqrt3}{8})$. Dividing by $\pi\rho_q^2$ and summing over $q = 1, \dots, Q$ gives $M_{\mathrm{cov}}(0, x_2) = \frac{4(\pi/6 - \sqrt3/8)}{\pi}\,Q > 0.391\,Q$ for every $x_2 \in \mathbb T$, proving (13.5). On the other hand, under $V$, for any $u \in A_q$ ($|u_1| \in [\frac12\rho_q, \rho_q]$) and $c \in B_{\rho_q}(u)$ ($r_0(u, c) = \rho_q - |u - c|$), the portion of $B_{\rho_q}(c)$ on the same side of $\{x_1 = 0\}$ as $u$ moves rigidly, so $r_1(u, c) \ge \min(r_0(u, c), |u_1|) \ge \min(r_0(u, c), \frac12\rho_q)$. Thus $\log^+\frac{r_0(u, c)}{r_1(u, c)} \le \mathbf 1_{\{|u - c| < \rho_q/2\}}\log(2 - 2|u - c|/\rho_q)$, whose average over $c \in B_{\rho_q}(u)$ equals $\int_0^{1/2} 2 t\log(2 - 2 t)\,dt = \int_1^2 (1 - \frac s2)\log s\,ds = \log 2 - \frac58 < 0.0682$. Multiplying by $|A_q| = \rho_q = 2^{-q}$ and summing over $q = 1, \dots, Q$ gives $< (\log 2 - \frac58)\sum_{q=1}^\infty 2^{-q} = \log 2 - \frac58 < 0.07$.

**Part 2(b).** Because $M = 2^p$ divides $2^{-k}/\delta = 2^{M + p + 6 - k}$ for every $1 \le k \le M$, shifting by $+2^{-k}$ preserves $n\bmod M$, so $T_{\mathrm{diag}}$ maps each $E_k$ bijectively and area-preservingly onto $E_k$. Let $S_k := \{u \in D_0\cap E_k : T_{\mathrm{diag}}(u) \in K_0,\; \operatorname{dist}(u, K_0) \ge c_0 2^{-k}\}$. Clearly $S_k \subset E_k\cap A_k$ where $A_k := \{z \in D_0 : c_0 2^{-k} \le \operatorname{dist}(z, K_0) \le 2^{-k}\}$. Partition $\mathbb T$ into blocks $J_r := [r M\delta, (r + 1) M\delta)$ of length $M\delta = 2^{-(M + 6)} \le \frac{1}{64} 2^{-k}$ ($1 \le k \le M$). For every fixed $x_2 \in \mathbb T$: each block $J_r$ has $|E_k \cap (J_r\times\{x_2\})|_1 = \delta = \frac{1}{M}|J_r|$, and by $1$-Lipschitzness of $\operatorname{dist}(\cdot, K_0)$, any block $J_r$ intersecting $A_k^{(x_2)} := \{x_1 : (x_1, x_2) \in A_k\}$ lies entirely inside $\widetilde A_k^{(x_2)}$ where $\widetilde A_k := \{z \in D_0 : \frac12 c_0 2^{-k} \le \operatorname{dist}(z, K_0) \le 2\cdot 2^{-k}\}$ (as $c_0 - \frac{1}{64} \ge \frac12 c_0$ for $c_0 \ge \frac{1}{32}$). Hence $|S_k| \le |E_k\cap A_k| \le \frac{1}{M}|\widetilde A_k|$. Every $z \in D_0$ belongs to at most $\lfloor\log_2(4/c_0)\rfloor + 1$ bands $\widetilde A_k$, so summing over $k = 1, \dots, M$ gives (13.6). $\square$

---

### 13.3 Obstructions Killing Positive-Part Trajectory Integrals and Pointwise Jacobian-Reset + Outer-Supremum Bounds [PROVED — 2026-11-26 22:28 EST]

**Theorem 13.3 (Oscillating step-jump shear and Pell-number alternating midpoint-jump cascade).**
1. *(Oscillating step-jump shear — kills $\int_0^1 (\frac{d}{dt}\log d_\varepsilon)_+\,dt$)* *For every $\varepsilon \in (0, \frac{1}{64})$, there exist a smooth zero-mean divergence-free vertical shear $b_M(t, x_1, x_2) = (0, \frac{\pi}{4}\cos(2\pi M t)\,G(x_1))$ ($M := \lceil\varepsilon^{-1}\rceil$) with $\operatorname{cost}(b_M) = 1$ and time-one map $X_1 = \mathrm{id}$ ($\mathcal E_{\mathrm{pair}}(X_1, \varepsilon) = 0$), and a measure-preserving $45^\circ$-tilted pairing $\mu$ with both marginals $\le \mathrm{Leb}$, such that*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} \int_0^1 \left(\frac{d}{dt}\log d_\varepsilon(X_t u, X_t v)\right)_+ dt\,d\mu(u, v)
   \ \ge\ \frac{5}{96}\,\log\frac{1}{8\varepsilon}.
   \tag{13.7}
   $$
2. *(Pell-number alternating midpoint-jump cascade — kills pointwise Jacobian resets + outer-supremum maximal operators even for pure $S_V + S_H$)* *For every integer $J \ge 1$, let $P_0 = P_1 = 1$, $P_{k+1} = 2 P_k + P_{k-1}$ be the Pell-companion sequence, set $r_0 := \frac{1}{4 P_{J+1}}$ and $\varepsilon := \frac14 r_0$. There exists a smooth piecewise-steady pure $S_V + S_H$ velocity field $b$ on $[0, 1]\times\mathbb T^2$ with $\operatorname{cost}(b) < 1$ such that for every $u \in [-\frac18 r_0, \frac18 r_0]^2$ and $v := u + (r_0, r_0)$:*
   - *(exponential pair stretching)* $\log\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} > 0.88\,J - 2$;
   - *(zero pointwise Jacobian resets)* $D_x b(t, X_t u) = D_x b(t, X_t v) = 0$ *for all $t \in [0, 1]$, so the Jacobian-reset counter $m(\cdot)$ of `refs/carbon-notes.md` Proposition 7.4(2) satisfies $m(u) = m(v) = 0$;*
   - *(uniformly bounded outer-supremum maximal & Riesz operators)* *both $\mathcal H_\varepsilon(w) := \sup_{\varepsilon \le s \le \frac12}\int_0^1 (\fint_{B_s(X_t w)} |D_x b(t, \zeta)|_F\,d\zeta)\,dt$ and $\mathcal R_\varepsilon(w) := \sup_{\varepsilon \le s \le \frac12}\frac{1}{s}\int_0^1 \int_{B_{2s}(X_t w)}\frac{|D_x b(t, \zeta)|_F}{|\zeta - X_t w|}\,d\zeta\,dt$ satisfy*
     $$
     \mathcal H_\varepsilon(u),\; \mathcal H_\varepsilon(v) \ <\ 100,
     \qquad
     \mathcal R_\varepsilon(u),\; \mathcal R_\varepsilon(v) \ <\ 340
     \qquad (\text{uniformly in } J).
     \tag{13.8}
     $$

*Proof.*
**Part 1.** Fix an odd smooth ramp $\chi \in C^\infty(\mathbb R)$ with $\chi(s) = -\frac12$ for $s \le -1$, $\chi(s) = +\frac12$ for $s \ge 1$, and $\chi' \ge 0$, set $\mu_0 := \frac{\varepsilon}{4}$, and define $G \in C^\infty(\mathbb T)$ on $[-\frac14, \frac34)$ by $G(x_1) := \chi(x_1/\mu_0)$ on $[-\frac14, \frac14]$ and $G(x_1) := -\chi((x_1 - \frac12)/\mu_0)$ on $[\frac14, \frac34)$ ($\int_{\mathbb T} G = 0$, $\int_{\mathbb T}|G'| = 2$). Then $\operatorname{cost}(b_M) = \frac{\pi}{4}\cdot\frac{2}{\pi}\cdot 2 = 1$ and $X_t(x_1, x_2) = (x_1, x_2 + \frac{1}{8 M}\sin(2\pi M t)\,G(x_1))$, so $X_1 = \mathrm{id}$. Let $U_- := (-\frac18, -\varepsilon)\times\mathbb T$, $T(u_1, u_2) := (-u_1, u_2 - 2 u_1\bmod 1)$, and $\mu := (\mathrm{id}\times T)_\#(\mathbf 1_{U_-}\mathrm{Leb})$. For $u = (-\delta, y - \delta) \in U_-$ ($\delta \in (\varepsilon, \frac18)$) and $v = (+\delta, y + \delta)$, we have $G(\pm\delta) = \pm\frac12$, so $X_t(v) - X_t(u)$ has shortest torus lift $w(t) = (2\delta, 2\delta + \frac{1}{8 M}\sin(2\pi M t))$. Since $\frac{1}{8 M} \le \frac{\varepsilon}{8} < \frac{\delta}{8}$, $w_2(t) \in (\frac{15}{8}\delta, \frac{17}{8}\delta)$ and $|w(t)| \in (\frac52\delta, 3\delta) \subset (\varepsilon, \frac12)$. Whenever $\cos(2\pi M t) > 0$, $(\frac{d}{dt}\log d_\varepsilon)_+ = \frac{w_2(t)}{|w(t)|^2}\frac{\pi}{4}\cos(2\pi M t) \ge \frac{5\pi}{96\delta}\cos(2\pi M t)$. Integrating over $t \in [0, 1]$ ($\int_0^1 (\cos(2\pi M t))_+\,dt = \frac{1}{\pi}$) and $\delta \in (\varepsilon, \frac18)$ proves (13.7).

**Part 2.** Put $d_k := P_{k+1} r_0$ ($k \ge -1$, so $d_{-1} = d_0 = r_0$, $d_k = 2 d_{k-1} + d_{k-2}$, $d_J = \frac14$). On the $k$-th subinterval $I_k := [\frac{k-1}{J}, \frac{k}{J}]$ ($1 \le k \le J$), define a steady smooth shear $b_k$ of jump height $2 d_{k-1}$ in duration $\frac1J$ (velocity amplitude $2 J d_{k-1}$): let $h_k \in C^\infty(\mathbb T; [0, 1])$ equal $0$ on $[-\frac18, a_k - \mu_k]$ ($a_k := \frac12 d_{k-1}$, $\mu_k := \frac{1}{16} d_{k-1}$), rise monotonically via $\chi((s - a_k)/\mu_k) + \frac12$ on $[a_k - \mu_k, a_k + \mu_k]$ to $1$ on $[a_k + \mu_k, \frac58]$, and fall monotonically back to $0$ on $[\frac58, \frac78]$ (so $\int_{\mathbb T}|h'_k| = 2$). For odd $k$ set $b_k(x_1, x_2) := (0, 2 J d_{k-1} h_k(x_1))$; for even $k$ set $b_k(x_1, x_2) := (2 J d_{k-1} h_k(x_2), 0)$. (Smoothing the temporal transitions between consecutive $I_k$ inside $O(1)$ subintervals preserves the exact displacements and cost.)
- *Cost:* $\operatorname{cost}(b) = \sum_{k=1}^J \frac1J\cdot 2 J d_{k-1}\cdot 2 = 4 r_0\sum_{k=1}^J P_k$. Telescoping $2 P_k = P_{k+1} - P_{k-1}$ gives $2\sum_{k=1}^J P_k = P_{J+1} + P_J - 2 < 2 P_{J+1}$, so $\operatorname{cost}(b) < 4 r_0 P_{J+1} = 1$.
- *Trajectories and stretching:* By induction on $k$, for every $u \in [-\frac18 r_0, \frac18 r_0]^2$ and $v = u + (r_0, r_0)$: $X_t(u) \equiv u$ for all $t \in [0, 1]$, and at the start of round $k$, $X_{(k-1)/J}(v) = u + (d_{k-1}, d_{k-2})$ (odd $k$) or $u + (d_{k-2}, d_{k-1})$ (even $k$). During round $k$, the active coordinate of $X_t(u)$ lies in $[-\frac18 r_0, \frac18 r_0]$ (at distance $\ge a_k - \mu_k - \frac18 r_0 = \frac{7}{16} d_{k-1} - \frac18 r_0 \ge \frac{5}{16} d_{k-1}$ left of the ramp), while the active coordinate of $X_t(v)$ lies in $[d_{k-1} - \frac18 r_0, d_{k-1} + \frac18 r_0] \subset [a_k + \mu_k + \frac{5}{16} d_{k-1}, \frac38]$ (strictly right of the ramp and at distance $\ge \frac14$ from the return strip $[\frac58, \frac78]$). Hence $D_x b(t, X_t u) = D_x b(t, X_t v) = 0$ for all $t \in [0, 1]$ ($m(u) = m(v) = 0$), and at $t = 1$, $d(X_1 u, X_1 v) = \sqrt{d_J^2 + d_{J-1}^2} \ge d_J = P_{J+1} r_0$. Since $P_{J+1} = \frac{(1+\sqrt2)^{J+1} + (1-\sqrt2)^{J+1}}{2} \ge \frac12(1+\sqrt2)^{J+1}$ and $d_\varepsilon(u, v) = \sqrt2\,r_0$, we obtain $\log\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} \ge (J + 1)\log(1 + \sqrt2) - \log(2\sqrt2) > 0.88\,J - 2$.
- *Uniform bounds on $\mathcal R_\varepsilon$ and $\mathcal H_\varepsilon$:* Fix $w \in \{u, v\}$ and any $s \in [\varepsilon, \frac12]$. During round $k$, $X_t(w)$ stays at distance $\ge \frac{5}{16} d_{k-1}$ from the jump strip $\{|x_i - a_k| \le \mu_k\}$ and $\ge \frac14$ from the return strip $\{x_i \in [\frac58, \frac78]\}$. If $2 s < \frac{5}{16} d_{k-1}$, $B_{2s}(X_t w)$ misses the jump strip completely; if $2 s \ge \frac{5}{16} d_{k-1}$, integrating $|\zeta - X_t w|^{-1} \le ((\frac{5}{16} d_{k-1})^2 + \eta^2)^{-1/2}$ over $|\eta| \le 2 s$ gives
  $$
  \frac{1}{s}\int_{I_k}\int_{B_{2s}(X_t w)\cap\text{jump}_k} \frac{|D_x b(t, \zeta)|_F}{|\zeta - X_t w|}\,d\zeta\,dt
  \ \le\ \frac{2 d_{k-1}}{s}\cdot 2\operatorname{arcsinh}\!\left(\frac{32 s}{5 d_{k-1}}\right)
  \ \le\ 4\,\frac{d_{k-1}}{s}\log\!\left(1 + \frac{16 s}{d_{k-1}}\right)
  \ \le\ 32\sqrt{\frac{d_{k-1}}{s}}
  $$
  (using $\operatorname{arcsinh}(y) \le \log(1 + 2y)$ and $\log(1 + x) \le 2\sqrt{x}$). Since $d_k \ge 2 d_{k-1}$, summing over all $k$ with $d_{k-1} \le \frac{32}{5} s$ yields at most $32\sqrt{\frac{32}{5}}\sum_{m=0}^\infty 2^{-m/2} < 277$, while the return strips (distance $\ge \frac14$, active only for $s \ge \frac18$) contribute at most $\frac{1}{s}\cdot 4\operatorname{cost}(b) \le 32$, giving $\mathcal R_\varepsilon(w) < 309 < 340$. Since $\fint_{B_s(z)} g \le \frac{1}{\pi s}\int_{B_s(z)}\frac{g(\zeta)}{|\zeta - z|}\,d\zeta \le \frac{1}{\pi}\cdot\frac{1}{s}\int_{B_{2s}(z)}\frac{g(\zeta)}{|\zeta - z|}\,d\zeta$, we also have $\mathcal H_\varepsilon(w) \le \frac{1}{\pi}\mathcal R_\varepsilon(w) < 100$. $\square$

*(Check of the counterexample direction per `SHARP-TARGET.md`: neither flow mixes cheaply — $b_M$ has $X_1 = \mathrm{id}$, and the Pell cascade acts on area $O(r_0^2) \ll \varepsilon^2$; tiling $r_0^{-2}$ parallel copies at round $1$ would multiply the round-$1$ cost by $r_0^{-1} \gg e^J$. Likewise, attempting to cascade two orthogonal sweeping fronts $x = t$ and $y = s$ to boost $B$ from $S$ to $S^d$ hits a dimensional barrier: time $t \in [0, 1]$ is $1$-dimensional while $\mathbb T^2$ is $2$-dimensional, so two simultaneous sweeps synchronize only along a $1$-dimensional curve of area $O(\ell)$ rather than all of $\mathbb T^2$.)*

---

### 13.4 Exact Kantorovich Duality, Quantile Bridge `(S1) => (S2_\varepsilon)`, and Unconditional Regular–Singular Reduction of `(S1)` [PROVED — 2026-11-26 22:28 EST]

Switching away from the obstructed routes of §§13.1–13.3, we establish three unconditional general-flow structural identities for `(S1)` that survive every counterexample above (`sweeping-parallel-bands.tex`, Theorem 13.1's dipoles, Theorem 13.2's $b_{\mathrm{lac}}$, and Theorem 13.3's oscillating shear and Pell cascade).

For any continuous area-preserving map $\Phi : \mathbb T^2 \to \mathbb T^2$ and $\varepsilon \in (0, \frac{1}{16})$, define the **$\varepsilon$-truncated torus $\frac78$-concentration maximal function**
$$
\mathcal M_{\mathrm{conc}, \varepsilon}^{\mathbb T^2}(\Phi)(u)
\ :=\ \sup_{\varepsilon \le \rho \le 1/8} \frac{\mathcal R_{\mathrm{conc}}^{\mathbb T^2}(\Phi; B_\rho(u))}{\rho},
\qquad
\mathcal R_{\mathrm{conc}}^{\mathbb T^2}(\Phi; B)
\ :=\ \inf\Big\{R \ge 0 : \exists\, q \in \mathbb T^2,\ \big|\{\zeta \in B : d_{\mathbb T^2}(\Phi(\zeta), q) \le R\}\big| \ge \tfrac78|B|\Big\}.
$$

**Theorem 13.4 (Kantorovich duality for `(S1)`, quantile bridge to `(S2)`, and unconditional Regular–Singular reduction).**
1. *(Exact symmetric Kantorovich duality for `(S1)`)* *For every continuous area-preserving bijection $\Phi : \mathbb T^2 \to \mathbb T^2$ and every $\varepsilon \in (0, \frac12)$ ($L := \log(1/\varepsilon)$),*
   $$
   \mathcal E_{\mathrm{pair}}(\Phi, \varepsilon)
   \ =\ \inf\left\{2\int_{\mathbb T^2}\phi(u)\,du : \phi \in C(\mathbb T^2; [0, L]),\;\; \log^+\frac{d_\varepsilon(\Phi u, \Phi v)}{d_\varepsilon(u, v)} \le \phi(u) + \phi(v)\ \ \forall\, u, v \in \mathbb T^2\right\}.
   \tag{13.9}
   $$
2. *(Quantile maximal bridge `(S1)` $\Rightarrow$ truncated `(S2)`)* *For every continuous area-preserving bijection $\Phi : \mathbb T^2 \to \mathbb T^2$ and every $\varepsilon \in (0, \frac{1}{16})$,*
   $$
   \int_{\mathbb T^2} \log^+\!\Big(\mathcal M_{\mathrm{conc}, \varepsilon}^{\mathbb T^2}(\Phi)(u)\Big)\,du
   \ \le\ \log 2 + 288\,\mathcal E_{\mathrm{pair}}(\Phi, \varepsilon).
   \tag{13.10}
   $$
3. *(Unconditional Regular–Singular reduction of `(S1)` to $\Lambda^{-1}$-supported signed velocity fields)* *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ satisfy $\operatorname{div}_x b \equiv 0$ and $\operatorname{cost}(b) = c > 0$, let $\varepsilon \in (0, \frac12)$, and let $\Lambda \ge 450$. Writing $c(t) := \|D_x b(t)\|_{L^1(\mathbb T^2)}$ and $U_\Lambda(t) := \{z \in \mathbb T^2 : M_2(|D_x b(t)|_F)(z) > \Lambda\,c(t)\}$ (with $U_\Lambda(t) := \emptyset$ when $c(t) = 0$), there exists a Borel decomposition $b(t, z) = b^{\mathrm{reg}}(t, z) + b^{\mathrm{sing}}(t, z)$ on $[0, 1]\times\mathbb T^2$ and a nonnegative Borel potential $\phi_{\mathrm{reg}} \in L^1(\mathbb T^2)$ such that:*
   - *for every $t \in [0, 1]$, $|U_\Lambda(t)| \le \frac{225}{\Lambda}$, $\operatorname{supp}(b^{\mathrm{sing}}(t, \cdot)) \subset \overline{U_\Lambda(t)}$, $|D_x b^{\mathrm{reg}}(t)|_F \le 46\Lambda c(t)$ a.e., $\|D_x b^{\mathrm{reg}}(t)\|_{L^1(\mathbb T^2)} \le 10400\,c(t)$, and $\|b^{\mathrm{sing}}(t)\|_{L^1(\mathbb T^2)} < \frac{6\cdot 10^5}{\sqrt{\Lambda}}\,c(t)$;*
   - $\int_{\mathbb T^2} \phi_{\mathrm{reg}}(u)\,du \le 3.8\cdot 10^7\,c\,(1 + \log\Lambda)$;
   - *pointwise for **every** $u, v \in \mathbb T^2$ (letting $w_*(t) \in [-\frac12, \frac12]^2$ denote the lexicographically first shortest-geodesic displacement vector of $X_t v - X_t u$),*
     $$
     \log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}
     \ \le\ \phi_{\mathrm{reg}}(u) + \phi_{\mathrm{reg}}(v)
     \;+\; \left(\int_0^1 \mathbf 1_{\{d(X_t u, X_t v) > \varepsilon\}}\,\frac{\big(b^{\mathrm{sing}}(t, X_t v) - b^{\mathrm{sing}}(t, X_t u)\big)\cdot w_*(t)}{|w_*(t)|^2}\,dt\right)_+.
     \tag{13.11}
     $$
   *In particular, setting $\Lambda := \max(450, L^A)$ for any fixed $A \ge 1$ reduces `(S1)` for **all** smooth divergence-free flows — up to the sharp $O(A\,c\log L)$ term — completely to bounding the signed radial integral of the $O(L^{-A})$-supported singular velocity $b^{\mathrm{sing}}(t)$.*

*Proof.*
**Part 1.** Set $c(u, v) := \log^+\frac{d_\varepsilon(\Phi u, \Phi v)}{d_\varepsilon(u, v)} \in C(\mathbb T^2\times\mathbb T^2; [0, L])$, which is symmetric with $c(u, u) = 0$. First, let $\Pi_{\le}$ (resp. $\Pi_=$) be the set of positive Borel measures $\mu$ on $\mathbb T^2\times\mathbb T^2$ with both marginals $\le \mathrm{Leb}$ (resp. $= \mathrm{Leb}$). For any $\mu \in \Pi_{\le}$ with marginal densities $f_1, f_2 \in [0, 1]$ and mass $m = \int f_1 = \int f_2 < 1$, adding $\frac{1}{1 - m}((1 - f_1)\mathrm{Leb})\otimes((1 - f_2)\mathrm{Leb})$ produces $\tilde\mu \in \Pi_=$ with $\iint c\,d\tilde\mu \ge \iint c\,d\mu$ (as $c \ge 0$), so $\mathcal E_{\mathrm{pair}}(\Phi, \varepsilon) = \sup_{\mu\in\Pi_=}\iint c\,d\mu$.

Define $p : C(\mathbb T^2\times\mathbb T^2) \to \mathbb R$ by $p(h) := \inf\{\int_{\mathbb T^2}(\phi + \psi)\,d\mathrm{Leb} : \phi, \psi \in C(\mathbb T^2),\; \phi(u) + \psi(v) \ge h(u, v)\ \forall u, v\}$. Then $-\|h\|_\infty \le p(h) \le \|h\|_\infty$ (integrating $\phi(u) + \psi(v) \ge -\|h\|_\infty$ against $\mathrm{Leb}\otimes\mathrm{Leb}$), $p$ is sublinear ($p(h_1 + h_2) \le p(h_1) + p(h_2)$, $p(\lambda h) = \lambda p(h)$ for $\lambda \ge 0$), $h \le 0 \implies p(h) \le 0$, and $p(\phi\oplus\psi) = \int(\phi + \psi)$ for all $\phi, \psi \in C(\mathbb T^2)$. Clearly $\iint c\,d\mu \le p(c)$ for every $\mu \in \Pi_=$. Conversely, by the Hahn–Banach theorem, the linear functional $t c \mapsto t\,p(c)$ on $\mathbb R c$ extends to a linear functional $\Lambda : C(\mathbb T^2\times\mathbb T^2) \to \mathbb R$ with $\Lambda(h) \le p(h)$ for all $h$ and $\Lambda(c) = p(c)$. For $h \ge 0$, $\Lambda(-h) \le p(-h) \le 0 \implies \Lambda(h) \ge 0$, so by the Riesz–Markov–Kakutani representation theorem $\Lambda(h) = \iint h\,d\mu$ for a positive Borel measure $\mu$. For every $\phi \in C(\mathbb T^2)$, $\pm\Lambda(\phi\oplus 0) = \Lambda((\pm\phi)\oplus 0) \le p((\pm\phi)\oplus 0) = \pm\int\phi$, so $\pi_{1\#}\mu = \mathrm{Leb}$, and identically $\pi_{2\#}\mu = \mathrm{Leb}$, hence $\mu \in \Pi_=$ and $\iint c\,d\mu = p(c)$. Finally, for any admissible $(\phi, \psi)$, putting $\bar\phi(u) := \min(L, \frac12(\phi(u) + \psi(u)))$ preserves $\bar\phi(u) + \bar\phi(v) \ge \min(L, \frac12 c(u, v) + \frac12 c(v, u)) = c(u, v)$ (since $c \le L$), forces $\bar\phi(u) \ge \frac12 c(u, u) = 0$, and satisfies $2\int\bar\phi \le \int(\phi + \psi)$, proving (13.9).

**Part 2.** Fix $\eta > 0$ and pick $\phi \in C(\mathbb T^2; [0, L])$ admissible in (13.9) with $2\int_{\mathbb T^2}\phi \le \mathcal E_{\mathrm{pair}}(\Phi, \varepsilon) + \eta$. For each $u \in \mathbb T^2$ and $\rho \in [\varepsilon, \frac18]$, let $t_\rho(u) := \inf\{s \ge 0 : |\{\zeta \in B_\rho(u) : \phi(\zeta) \le s\}| \ge \frac78|B_\rho(u)|\}$, and set $T(u) := \sup_{\varepsilon \le \rho \le 1/8} t_\rho(u)$. By right-continuity, $G := \{\zeta \in B_\rho(u) : \phi(\zeta) \le t_\rho(u)\}$ has $|G| \ge \frac78|B_\rho(u)| > 0$. Choosing any $z_0 \in G$ and putting $q := \Phi(z_0)$, every $\zeta \in G$ has $d_\varepsilon(\zeta, z_0) \le \max(2\rho, \varepsilon) = 2\rho$, so $d(\Phi(\zeta), q) \le d_\varepsilon(\Phi(\zeta), \Phi(z_0)) \le 2\rho\,e^{\phi(\zeta) + \phi(z_0)} \le 2\rho\,e^{2 t_\rho(u)}$. Thus $\mathcal R_{\mathrm{conc}}^{\mathbb T^2}(\Phi; B_\rho(u)) \le 2\rho\,e^{2 t_\rho(u)}$, and taking $\sup_{\varepsilon \le \rho \le 1/8}$ gives $\log^+\mathcal M_{\mathrm{conc}, \varepsilon}^{\mathbb T^2}(\Phi)(u) \le \log 2 + 2 T(u)$.

For every $s > 0$, $T(u) > s$ implies that $M_{1/8}(\mathbf 1_{\{\phi > s\}})(u) := \sup_{0 < \rho \le 1/8}\fint_{B_\rho(u)}\mathbf 1_{\{\phi > s\}} > \frac18$. For any Borel $A \subset \mathbb T^2$ and compact $K \subset \{u \in [0, 1]^2 : M_{1/8}(\mathbf 1_A)(u) > \frac18\}$, a Vitali $3r$ covering by pairwise disjoint balls $B_{\rho_i}(x_i) \subset [-\frac18, \frac98]^2$ ($0 < \rho_i \le \frac18$, $\int_{B_{\rho_i}(x_i)}\mathbf 1_A > \frac18|B_{\rho_i}|$) satisfies $|K| \le 9\sum_i |B_{\rho_i}| < 72\int_{[-1/8, 9/8]^2}\mathbf 1_A$. Because each $x \in [0, 1)$ has at most $2$ translates $x + k \in [-\frac18, \frac98]$ ($k \in \mathbb Z$), $\int_{[-1/8, 9/8]^2}\mathbf 1_A \le 4|A|$, whence $|\{T > s\}| \le 288|\{\phi > s\}|$. Integrating over $s > 0$ gives $\int_{\mathbb T^2} T(u)\,du \le 288\int_{\mathbb T^2}\phi(u)\,du \le 144(\mathcal E_{\mathrm{pair}}(\Phi, \varepsilon) + \eta)$; multiplying by $2$, adding $\log 2$, and letting $\eta\downarrow 0$ yields (13.10).

**Part 3.** Fix $\Lambda \ge 450$. For each $t \in [0, 1]$ with $c(t) > 0$, set $\lambda(t) := \Lambda c(t)$ and $F(t) := \mathbb T^2\setminus U_\Lambda(t)$. By the truncated 2D maximal bound (`refs/carbon-notes.md` Prop. 6.1 Step 1), $|U_\Lambda(t)| \le \frac{225 c(t)}{\lambda(t)} = \frac{225}{\Lambda} \le \frac12$, so $F(t)$ is nonempty and compact. By ray-averaging (`refs/carbon-notes.md` Prop. 6.1 Step 2), $|b_j(t, z_1) - b_j(t, z_2)| \le 32\lambda(t)\,d(z_1, z_2)$ for all $z_1, z_2 \in F(t)$ and $j \in \{1, 2\}$. Define the explicit McShane extension
$$
b_j^{\mathrm{reg}}(t, z) \ :=\ \inf_{w \in F(t)} \Big(b_j(t, w) + 32\lambda(t)\,d(z, w)\Big) \qquad (z \in \mathbb T^2,\; j \in \{1, 2\})
$$
(and $b^{\mathrm{reg}}(t, \cdot) := b(t, \cdot)$ when $c(t) = 0$), and $b^{\mathrm{sing}} := b - b^{\mathrm{reg}}$. Since $(t, z) \mapsto M_2(|D_x b(t)|_F)(z)$ is lower semicontinuous and $c(t)$ is continuous, $\{(t, w) : w \in F(t)\}$ is compact, so $b_j^{\mathrm{reg}}$ is lower semicontinuous (hence Borel measurable) on $[0, 1]\times\mathbb T^2$. At every $t$: $b^{\mathrm{reg}}(t, \cdot) = b(t, \cdot)$ on $F(t)$ (so $\operatorname{supp}(b^{\mathrm{sing}}(t)) \subset \overline{U_\Lambda(t)}$), each $b_j^{\mathrm{reg}}(t, \cdot)$ is $32\lambda(t)$-Lipschitz on $\mathbb T^2$ (giving $|D_x b^{\mathrm{reg}}(t)|_F \le 32\sqrt2\,\lambda(t) < 46\Lambda c(t)$ a.e.), and $D_x b^{\mathrm{reg}} = D_x b$ a.e. on $F(t)$, whence $\|D_x b^{\mathrm{reg}}(t)\|_{L^1} \le c(t) + 46\Lambda c(t)\cdot\frac{225}{\Lambda} = 10351\,c(t) < 10400\,c(t)$ and $\|D_x b^{\mathrm{sing}}(t)\|_{L^1} < 10401\,c(t)$. By 2D Sobolev–Poincaré on $\mathbb T^2$ (`refs/neon-notes.md` Lemma 2.4, extended to Lipschitz functions by mollification), $\|b^{\mathrm{sing}}(t) - \bar b^{\mathrm{sing}}(t)\|_{L^2} \le \sqrt2\|D_x b^{\mathrm{sing}}(t)\|_{L^1}$; since $b^{\mathrm{sing}}(t) = 0$ on $F(t)$ ($|F(t)| \ge \frac12$), $|\bar b^{\mathrm{sing}}(t)| \le \sqrt2\|b^{\mathrm{sing}}(t) - \bar b^{\mathrm{sing}}(t)\|_{L^2} \le 2\|D_x b^{\mathrm{sing}}(t)\|_{L^1}$, so $\|b^{\mathrm{sing}}(t)\|_{L^2} \le (2 + \sqrt2)\cdot 10401\,c(t) < 37000\,c(t)$ and Cauchy–Schwarz on $U_\Lambda(t)$ yields $\|b^{\mathrm{sing}}(t)\|_{L^1} \le |U_\Lambda(t)|^{1/2}\|b^{\mathrm{sing}}(t)\|_{L^2} < \frac{15\cdot 37000}{\sqrt\Lambda} c(t) < \frac{6\cdot 10^5}{\sqrt\Lambda} c(t)$.

Applying `refs/carbon-notes.md` Prop. 6.1 Step 1 to $g := |D_x b^{\mathrm{reg}}(t)|_F$ ($a := \|g\|_{L^1} \le 10400 c(t)$, $N_\infty := \|g\|_{L^\infty} \le 46\Lambda c(t)$, using monotonicity of $a\mapsto a(1 + \log(1 + N_\infty/a))$) gives $\|M_2(|D_x b^{\mathrm{reg}}(t)|_F)\|_{L^1} \le 225\cdot 10400\,c(t)(1 + \log(1 + \frac{46\Lambda}{10400})) \le 2.34\cdot 10^6 c(t)(1 + \log\Lambda)$. Put $\phi_{\mathrm{reg}}(u) := 16\int_0^1 M_2(|D_x b^{\mathrm{reg}}(t)|_F)(X_t u)\,dt$; by Tonelli and area preservation of $X_t$, $\int_{\mathbb T^2}\phi_{\mathrm{reg}}(u)\,du \le 3.8\cdot 10^7 c(1 + \log\Lambda)$. Finally, for any $u, v \in \mathbb T^2$, $f(t) := \log d_\varepsilon(X_t u, X_t v)$ is Lipschitz on $[0, 1]$; at every $t \in (0, 1)$ where $f'(t)$ exists, $f'(t) = 0$ whenever $d(X_t u, X_t v) \le \varepsilon$ (global minimum at $d = \varepsilon$), and whenever $d(X_t u, X_t v) > \varepsilon$, comparison against the smooth upper bound $s\mapsto \log|\widehat X_s v - \widehat X_s u + n_*|$ (where $w_*(t) = \widehat X_t v - \widehat X_t u + n_*$ achieves $d(X_t u, X_t v)$) gives $f'(t) = \frac{(b(t, X_t v) - b(t, X_t u))\cdot w_*(t)}{|w_*(t)|^2}$. Splitting $b = b^{\mathrm{reg}} + b^{\mathrm{sing}}$, applying ray-averaging to the Lipschitz field $b^{\mathrm{reg}}(t, \cdot)$ (`|b^{reg}(t, z_1) - b^{reg}(t, z_2)| <= 16 d(z_1, z_2)(M_2(|D_x b^{reg}(t)|_F)(z_1) + M_2(|D_x b^{reg}(t)|_F)(z_2))`), integrating over $t \in [0, 1]$, and taking $(\cdot)_+$ proves (13.11). $\square$

---

### 13.5 Numerical Verification of Section 13 [NUMERICAL — 2026-11-26 22:28 EST]

All four theorems were verified in `scripts/verify_sec13.c` (`clang -O2 -Wall -Wextra -lm`, zero warnings, `TOTAL VIOLATIONS: 0`):
1. **Theorem 13.1 (`test1_thm13_1_pinholes`):** Explicit smooth quintic dipole gave $C_\phi = 39.8483 \ge 4.0$; algebraic closure of the 3-stage gather–swap–ungather parameters passed across all $6$ $(\varepsilon, \delta)$ pairs; direct Monte Carlo evaluation on the $64\times 64$ pinhole grid ($\varepsilon = 1/32$) gave $\mathcal E_\rho(X_1, \varepsilon) = 1.3863, 1.1632, 0.6931$ at $\rho \in \{0.125, 0.10, 0.0625\}$ — saturating $100\%$ of $\log(\rho/\varepsilon)$ and exceeding the proved lower bounds $0.6918, 0.4350, -0.0007$.
2. **Theorem 13.2 (`test2_thm13_2_obstructions`):**
   - Exact base-$256$ digit sampling of $b_{\mathrm{lac}}$ across $K \in \{6, 12, 24, 48\}$ gave $\operatorname{cost}(b_{\mathrm{lac}}) \in [0.8857, 0.8927] \le 1$, $\|D_x b_{\mathrm{lac}}\|_{L^2} \in [0.9970, 1.0007]$, $\min_{j \ge 2K/3}\nu_j \in \{0.1906, 0.1346, 0.0953, 0.0670\} \ge 0.045/\sqrt{K}$, and $\sum_{j=1}^K \nu_j \in \{1.2374, 1.6859, 2.3415, 3.2782\}$ (ratio to $\sqrt{K}$ stabilizing at $0.4732 > 0.015$).
   - $\mathrm{BMO}\times L^1$ weighted Cooperman constant verified at $0.391002\,Q$ across $Q \in \{4, 8, 16, 32, 64\}$ ($1.564 \to 25.024$) while the true finite-time increment saturated at $0.015167 < 0.02$.
   - Single-open-set capture on $T_{\mathrm{diag}}$ across $30$ random/multiscale closed sets $K_0$ per $M \in \{4, 8, 16\}$ gave $\max|S(K_0)| \in \{0.0714, 0.0480, 0.0256\} \le 5/M$.
3. **Theorem 13.3 (`test3_thm13_3_trajectory_obstructions`):**
   - Oscillating step-jump shear ($\operatorname{cost} = 1$, $X_1 = \mathrm{id}$) across $\varepsilon \in \{2^{-6}, 2^{-8}, 2^{-10}, 2^{-12}\}$ gave $\iint\int_0^1 (\frac{d}{dt}\log d_\varepsilon)_+\,dt\,d\mu \in \{0.1300, 0.2166, 0.3032, 0.3899\} \ge \frac{5}{96}\log\frac{1}{8\varepsilon}$.
   - Pell-number alternating midpoint-jump cascade across $J \in \{4, 8, 12, 16, 20\}$ gave $\operatorname{cost} \to 0.7071 < 1$, $\max|D_x b(t, X_t u)| = \max|D_x b(t, X_t v)| = 0$, $\mathcal R_\varepsilon(u) = \mathcal R_\varepsilon(v) \to 30.60 < 340$, $\mathcal H_\varepsilon(u) = \mathcal H_\varepsilon(v) \to 2.61 < 100$, and $\log(d_1/d_0) \in \{3.446, 6.972, 10.497, 14.023, 17.548\} > 0.88\,J - 2$.
4. **Theorem 13.4 (`test4_thm13_4_duality_and_mcshane`):** Exact Hungarian-algorithm dual verification on $16\times 16$ torus across four maps (step shear, $2$-cell dipole swap, global cat map, strip scramble) gave duality gap $\le 2.2\times 10^{-16}$, constraint violation $\le 4.4\times 10^{-16}$, and $\int\log^+\mathcal M_{\mathrm{conc}, \varepsilon}^{\mathbb T^2}\,du \in \{0.4890, 0.0901, 0.8047, 0.6007\} \le \log 2 + 288\,\mathcal E_{\mathrm{pair}}$; direct McShane truncation on a $64\times 64$ sharp-shear + cellular flow across $\Lambda \in \{4, 12, 30\}$ satisfied all bounds with $0$ violations.


---

## 14. Counterexample Attack on Neon's Theorem 11.1 and `(Q0)`: Exact $q > 0$ Equivalence, Rank-2 Vanishing on `sweeping-parallel-bands`, Obstructions to $o(L/\log L)$ Mixing, and Why Every Attempt Fails (2026-11-26 23:18 EST)

Following the supervisor's directive on the counterexample side, we attack **Neon's Theorem 11.1** (`refs/neon-notes.md` §11.1, verified `Correct` in `refs/neon-referee.md` Entry 24), which reduces smooth `(S1)` — and hence the sharp $L/\log L$ lower bound — to constructing Borel pair-dependent reset partitions $0 = \tau_0(u, v) < \cdots < \tau_{m(u, v)}(u, v) \le 1$ with average count $M_{\mathrm{pair}} = \iint(1 + m)\,d\mu \le C(1 + A)$ enforcing
$$
\frac{d_\varepsilon(X_{\tau_{r+1}} u, X_{\tau_{r+1}} v)}{d_\varepsilon(X_{\tau_r} u, X_{\tau_r} v)} \ \le\ C_1\,L^q\,\big(1 + \mathcal R_*(u, v, r)\big)^p
\qquad (0 \le r \le m(u, v)),
$$
and in the zero-turn pure-$S_V + S_H$ subproblem `(Q0)` reduces `(S1)` to the 2D-doubling reset bound $\iint m_{\mathrm{sh}}\,d\mu \le C(1 + A)$.

We systematically attempt to **break** both Theorem 11.1 / `(Q0)` and the $L/\log L$ mixing rate using smooth turning/curved/rotating shear sheets, multi-angle rational lattice shears, dual sweeping step fronts, nested Pell/box cascades, comoving multi-scale rigid disk rotations, tiny-angle rotations with shears, and simulated-annealing optimization over pure $S_V + S_H$ flows. **Every counterexample attempt fails to violate `(Q0)`, `(S1)`, or $O(L/\log L)$ mixing** (across $24+$ adversarial smooth and pure-$S_V + S_H$ families and $2{,}000+$ simulated-annealing iterations, `m_sh / A <= 0.281` and `E_eps / A <= 0.811`). We establish three sharp theorems identifying **both** which candidate reset mechanisms fail and the **exact** analytic/geometric mechanisms responsible for preventing counterexamples:

1. **Theorem 14.1 `[PROVED]` (Structural characterization of Neon's Theorem 11.1 and the tiny-cost shear subadditivity barrier):**
   - *(Part 1 — Exact $q > 0$ equivalence with `(S1)`):* For **every** smooth divergence-free flow $b$, every $\mu$ ($\mu_1, \mu_2 \le \mathrm{Leb}$), and any $C_1 \ge 2, q > 0, p \ge 0$, explicit IVT level-hitting times satisfy Neon's segment bound (11.2) **even with $p = 0$** (ignoring $\mathcal R_*$ altogether) and $M_{\mathrm{pair}} \le \mu(\mathbb T^2\times\mathbb T^2) + \frac{E_\varepsilon(\mu, X_1)}{\log(C_1 L^q)}$. Thus breaking $M_{\mathrm{pair}} \le C(1 + A)$ for $q > 0$ is **logically equivalent** to refuting `(S1)` itself, while the non-tautological $q = 0$ form requires $1 + m(u, v) \ge \frac{\log^+(d_\varepsilon(X_1 u, X_1 v)/d_\varepsilon(u, v))}{\log C_1 + p\log(1 + \mathcal R_*(u, v; [0, 1]))}$.
   - *(Part 2 — Sharp $c\log(1/c)$ single-shear barrier vs. $\log(1/c)$-free weak-$(1, 1)$ doubling law):* For every tiny cost $c \in (0, \frac14]$ and $\varepsilon \in (0, \frac{c}{8}]$, a single smooth vertical step shear $S_c$ of cost $c$ paired via $T(x_1, x_2) = (-x_1, x_2 - 2 x_1)$ achieves $E_\varepsilon(\mu, S_c) \ge \frac{c}{10}\log\frac{1}{4 c}$ and fractional reset progress $\ge \frac{c}{4\sqrt{2}}\log\frac{1}{4 c}$ (matching `refs/carbon-notes.md` Prop. 15.3 up to constants), killing any proof of `(S1)` or `(Q0)` that sums $E_\varepsilon$ or fractional progress across $m_{\mathrm{sw}} \gg 1$ tiny-cost shear steps. By contrast, **completed** factor-$2$ doublings obey the $\log(1/c)$-free linear weak-$(1, 1)$ law $\mu(\{d_\varepsilon(S u, S v) \ge 2 d_\varepsilon(u, v)\}) \le 8\,c$.
2. **Theorem 14.2 `[PROVED]` (Exact miter-joint rank-2 vanishing on `refs/sweeping-parallel-bands.tex`):** For the rounded-square Hamiltonian $H_p(x, y) = \frac12(x^{2p} + y^{2p})^{1/p}$ ($p \ge 2$) and cutoff field $w_p = \chi(H_p)\nabla^\perp H_p$ of `refs/sweeping-parallel-bands.tex` Lemma 4, we prove the exact identities $\det D^2 H_p = (2p - 1)\frac{|x|^{2p-2}|y|^{2p-2}}{(x^{2p} + y^{2p})^{2 - 2/p}}$ and $\det D w_p = \frac{d}{d\lambda}(\lambda\chi(\lambda)^2)\big|_{\lambda = H_p}\det D^2 H_p$, yielding $\int_{G_p}\sqrt{|\det D w_p|} < \frac{2\pi}{\sqrt{p}}$. Consequently, for every $\varepsilon \in (0, \frac14)$ and every $\delta > 0$, `refs/sweeping-parallel-bands.tex` produces a smooth divergence-free flow mixing $A_1$ at scale $\varepsilon$ at cost $O(L/\log L)$ (and saturating `(S1)` on every unit-cost slice) whose total rank-2 mass satisfies $\int_0^1\|s_2(D_x b)\|_{L^1}\,dt \le \int_0^1\|\sqrt{|\det D_x b|}\|_{L^1}\,dt \le \delta$ — upgrading `refs/neon-notes.md` Prop. 11.2(1) from a tiny-area box mixer to the sharp $O(L/\log L)$ mixer itself and showing that its $90^\circ$ turns execute purely via $45^\circ$ diagonal miter-joint rank-1 shear sheets.
3. **Theorem 14.3 `[PROVED]` (Exact obstructions closing comoving multi-scale rigid-disk turns, single-scale `(Q0)` / rotating-shear blowup, and tiny-angle shear amplification):**
   - *(Part 1 — Symmetric-strain lower bound for comoving nested rigid-disk rotations):* Closing the high-overlap ($M_{\mathrm{ov}} = \omega(1)$) escape hatch of §12.6, any $J$-level comoving pushforward $F_t^{(J)} = X_t^{(1)}\circ\cdots\circ X_t^{(J)}$ of radial rigid-core vortices nested inside coarser rigid cores (eliminating §12.1's Jacobian blowup completely, with arbitrary $\pm$ signs for maximal Khintchine cancellation and arbitrary fat or thin annuli) has pairwise disjoint pushed-forward boundary annuli on which coarser rigid rotations have identically zero symmetric strain $\mathcal S(D_x\tilde b_k) \equiv 0$, forcing $\operatorname{cost}(b) \ge \sqrt{2}\sum_{j, \alpha}\Theta_{j, \alpha}|D_{j, \alpha}|$ ($\ge \frac{\pi}{2\sqrt{2}} J$ for $90^\circ$ turns on core area $\ge \frac12$).
   - *(Part 2 — Unconditional single-scale `(Q0)` bound and self-contained single-final-scale Cooperman bound for arbitrary time-varying rational shear directions):* For every pure $S_V + S_H$ flow of cost $A$, every dyadic scale $q \ge 1$ satisfies $\mu(E_q) \le 8\,A$ (isolating multi-scale overlap on concentrated jumps as the sole obstruction to `(Q0)`). Moreover, for **every** finite alternation of smooth periodic shears in **arbitrary** rational directions $k_q \in \mathbb Z^2\setminus\{0\}$ (at arbitrary switching frequency) and every fixed final dyadic scale $k \ge 3$, a self-contained $16$-stripe Cooperman estimate proves $\iint_{\{d(X_1 u, X_1 v) \in [2^{-k-1}, 2^{-k})\}} \log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}\,d\mu \le 32 + 448\,A$.
   - *(Part 3 — Exact AM–GM barriers for tiny-angle $\theta$-rotations + steady shears and unbalanced pure-$S_V + S_H$ cascades):* Quantifies why tiny-angle turns ($\theta \ll 1$) cannot beat $L/\log L$ with either steady shears (cost $\ge c L$) or sweeping shears (Theorem 12.3 forces $\Omega(J)$ exchange cost independently of $\theta$).

---

### 14.1 Structural Characterization of Neon's Theorem 11.1 and the Tiny-Cost Shear Subadditivity Barrier [PROVED — 2026-11-26 23:18 EST]

**Theorem 14.1 (Exact $q > 0$ equivalence of Theorem 11.1 with `(S1)`, $q = 0$ lower bound, and tiny-cost shear dichotomy).** *Let $\varepsilon \in (0, \frac{1}{16})$ ($L := \log(1/\varepsilon) > \log 16$).*
1. *(Exact $q > 0$ equivalence with `(S1)`)* *Let $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be divergence-free with flow $X_t$, and let $\mu$ be any positive Borel measure on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$. For any $C_1 \ge 2$, $q > 0$, and $p \ge 0$, there exist Borel-measurable $m : \mathbb T^2\times\mathbb T^2 \to \mathbb Z_{\ge 0}$ and $0 = \tau_0(u, v) < \tau_1(u, v) < \cdots < \tau_{m(u, v)}(u, v) \le 1$ (with $\tau_{m+1} := 1$) satisfying Neon's segment bound (`refs/neon-notes.md` eq. (11.2)) even with $p = 0$:*
   $$
   \frac{d_\varepsilon(X_{\tau_{r+1}} u, X_{\tau_{r+1}} v)}{d_\varepsilon(X_{\tau_r} u, X_{\tau_r} v)} \ \le\ C_1\,L^q \ \le\ C_1\,L^q\,\big(1 + \mathcal R_*(u, v, r)\big)^p \qquad \forall\, 0 \le r \le m(u, v),
   \tag{14.1}
   $$
   *with average reset count*
   $$
   M_{\mathrm{pair}} \ =\ \iint_{\mathbb T^2\times\mathbb T^2} \big(1 + m(u, v)\big)\,d\mu(u, v) \ \le\ \mu(\mathbb T^2\times\mathbb T^2) + \frac{E_\varepsilon(\mu, X_1)}{\log(C_1 L^q)}.
   \tag{14.2}
   $$
   *In particular, for any fixed $q > 0$, existence of admissible pair resets with $M_{\mathrm{pair}} \le C_0(1 + A)$ in `refs/neon-notes.md` Theorem 11.1(1) holds if and only if `(S1)` holds.*
2. *(Necessary $q = 0$ reset-count lower bound)* *If a Borel reset partition $0 = \tau_0 < \cdots < \tau_m \le 1$ satisfies (11.2) with $q = 0$, $C_1 \ge 1$, and $p \ge 0$, then for every $(u, v)$ with $\log C_1 + p\log(1 + \mathcal R_*(u, v; [0, 1])) > 0$,*
   $$
   1 + m(u, v) \ \ge\ \frac{\log^+\!\dfrac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}}{\log C_1 + p\log\big(1 + \mathcal R_*(u, v; [0, 1])\big)}.
   \tag{14.3}
   $$
3. *(Tiny-cost shear $c\log(1/c)$ subadditivity barrier vs. linear weak-$(1, 1)$ doubling law)*
   - *(a)* *For every $c \in (0, \frac14]$ and every $\varepsilon \in (0, \frac{c}{8}]$, there exist a smooth steady vertical shear $b_c(x) = (0, g_c(x_1))$ of cost $\operatorname{cost}(b_c) = c$ (time-one map $S_c$) and an area-preserving bijection $T(x_1, x_2) = (-x_1, x_2 - 2 x_1) \bmod \mathbb Z^2$ (pairing measure $\mu := (\mathrm{Id}\times T)_\#\mathrm{Leb}$, $\mu_1 = \mu_2 = \mathrm{Leb}$) such that*
     $$
     E_\varepsilon(\mu, S_c) \ \ge\ \frac{c}{10}\log\frac{1}{4 c},
     \qquad\text{and}\qquad
     \iint \min\!\left(1,\, \frac{|g_c(v_1) - g_c(u_1)|}{d_\varepsilon(u, v)}\right) d\mu \ \ge\ \frac{c}{4\sqrt{2}}\log\frac{1}{4 c}.
     \tag{14.4}
     $$
   - *(b)* *Conversely, for every primitive lattice vector $k_q \in \mathbb Z^2\setminus\{0\}$, every smooth periodic 1D shear $S(z) = z + \overline G(k_q\cdot z)\frac{k_q^\perp}{|k_q|}$ of cost $c := |k_q|\int_{\mathbb T}|\overline G'|\,ds$, and every Borel measure $\mu$ on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$,*
     $$
     \mu\Big(\big\{(u, v) : d_\varepsilon(S u, S v) \ge 2\,d_\varepsilon(u, v)\big\}\Big) \ \le\ 8\,c.
     \tag{14.5}
     $$

*Proof.*
**Part 1.** Set $\Lambda := C_1 L^q > 2$ (as $C_1 \ge 2$, $L > 1$, $q > 0$) and $S(u, v) := d_\varepsilon(X_1 u, X_1 v) / d_\varepsilon(u, v)$. Put $m(u, v) := 0$ if $S(u, v) \le \Lambda$, and $m(u, v) := \lfloor\frac{\log S(u, v)}{\log\Lambda}\rfloor \ge 1$ otherwise (so $\Lambda^m \le S(u, v) < \Lambda^{m+1}$ whenever $m \ge 1$). For $1 \le r \le m(u, v)$, define the first hitting time
$$
\tau_r(u, v) \ :=\ \inf\Big\{t \in [0, 1] : d_\varepsilon(X_t u, X_t v) \ge \Lambda^r\,d_\varepsilon(u, v)\Big\}.
$$
By continuity of $f(t) := d_\varepsilon(X_t u, X_t v)$ on $[0, 1]$ with $f(0) = d_\varepsilon(u, v) < \Lambda^r d_\varepsilon(u, v) \le f(1)$, the infimum is attained with $f(\tau_r) = \Lambda^r d_\varepsilon(u, v)$ by the Intermediate Value Theorem. Since $\Lambda^r$ is strictly increasing in $r$, $0 = \tau_0 < \tau_1 < \cdots < \tau_m \le 1$. Moreover, $S$ is continuous (so $m$ is Borel), and for every $a \in [0, 1]$ and $r \ge 1$, $\{\tau_r \le a\} = \{m \ge r\} \cap \{\max_{t \in [0, a]} d_\varepsilon(X_t u, X_t v) \ge \Lambda^r d_\varepsilon(u, v)\}$ is Borel (as $(u, v) \mapsto \max_{t \in [0, a]} d_\varepsilon(X_t u, X_t v)$ is continuous). For $0 \le r \le m - 1$, $f(\tau_{r+1})/f(\tau_r) = \Lambda$; for $r = m$, $f(1)/f(\tau_m) = S(u, v)/\Lambda^m < \Lambda$, proving (14.1). Since $m(u, v) \le \frac{\log^+ S(u, v)}{\log\Lambda}$ pointwise, integrating over $\mu$ yields (14.2). Combining (14.2) with `refs/neon-notes.md` Theorem 11.1(1) eq. (11.3) gives the equivalence with `(S1)`.

**Part 2.** Since $I_r(u, v) \subset [0, 1]$ and $R_{2^{-k}} \ge 0$, $\mathcal R_*(u, v, r) \le \mathcal R_*(u, v; [0, 1])$ for every $0 \le r \le m(u, v)$. Telescoping $\log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)} \le \sum_{r=0}^m \log^+\frac{d_\varepsilon(X_{\tau_{r+1}} u, X_{\tau_{r+1}} v)}{d_\varepsilon(X_{\tau_r} u, X_{\tau_r} v)} \le (1 + m)(\log C_1 + p\log(1 + \mathcal R_*(u, v; [0, 1])))$ proves (14.3).

**Part 3.**
*(a)* Set $h := \frac{c}{2} \in (0, \frac18]$ and $\eta := \frac{h}{4} \le \frac{1}{32}$. Let $g_c \in C^\infty(\mathbb T; [0, h])$ equal $0$ on $[-\frac12 + \eta, -\eta]$, increase smoothly from $0$ to $h$ on $[-\eta, \eta]$, equal $h$ on $[\eta, \frac12 - \eta]$, and decrease smoothly from $h$ to $0$ on $[\frac12 - \eta, \frac12 + \eta]$, so $\operatorname{cost}(b_c) = \int_{\mathbb T}|g'_c| = 2 h = c$. The map $T(x_1, x_2) = (-x_1, x_2 - 2 x_1) \bmod \mathbb Z^2$ is a smooth bijection of $\mathbb T^2$ with $\det DT = -1$, so $\mu := (\mathrm{Id}\times T)_\#\mathrm{Leb}$ has $\mu_1 = \mu_2 = \mathrm{Leb}$. Restrict to $R := \{(-s, y) : s \in [h, \frac18],\; y \in \mathbb T\}$. For $u = (-s, y) \in R$, we have $v = T(u) = (+s, y + 2 s)$, $g_c(-s) = 0$, $g_c(+s) = h$ (as $s \ge h = 4\eta > \eta$ and $s \le \frac18 < \frac12 - \eta$), $d(u, v) = 2\sqrt{2}\,s \ge 2\sqrt{2}\,h > \frac{h}{4} \ge \varepsilon$, and since $2 s + h \le \frac14 + \frac18 = \frac38 < \frac12$, $d(S_c u, S_c v) = \sqrt{(2 s)^2 + (2 s + h)^2}$. Hence
$$
\frac{d_\varepsilon(S_c u, S_c v)^2}{d_\varepsilon(u, v)^2} \ =\ 1 + \frac{4 s h + h^2}{8 s^2} \ >\ 1 + \frac{h}{2 s}.
$$
Since $x := \frac{h}{2 s} \in (0, \frac12]$ satisfies $\log(1 + x) \ge (2\log\frac32) x > \frac45 x$, we have $\log\frac{d_\varepsilon(S_c u, S_c v)}{d_\varepsilon(u, v)} > \frac{h}{5 s}$ on $R$, and integrating over $s \in [h, \frac18]$ and $y \in \mathbb T$ gives $E_\varepsilon(\mu, S_c) \ge \frac{h}{5}\log\frac{1}{8 h} = \frac{c}{10}\log\frac{1}{4 c}$. Similarly, $\frac{|g_c(v_1) - g_c(u_1)|}{d_\varepsilon(u, v)} = \frac{h}{2\sqrt{2}\,s} \le \frac{1}{2\sqrt{2}} < 1$ on $R$ integrates to $\frac{h}{2\sqrt{2}}\log\frac{1}{8 h} = \frac{c}{4\sqrt{2}}\log\frac{1}{4 c}$, proving (14.4).

*(b)* If $d_\varepsilon(S u, S v) \ge 2\,d_\varepsilon(u, v)$, then the triangle inequality $d_\varepsilon(S u, S v) \le d_\varepsilon(u, v) + |\overline G(k_q\cdot v) - \overline G(k_q\cdot u)|$ yields $|\overline G(k_q\cdot v) - \overline G(k_q\cdot u)| \ge d_\varepsilon(u, v) \ge d(u, v) > 0$. Setting $s_0 := k_q\cdot u \bmod 1 \in \mathbb T$ and $\delta_s := d_{\mathbb T}(k_q\cdot u, k_q\cdot v) \in (0, \frac12]$, a shortest lift $\hat v - \hat u \in \mathbb R^2$ satisfies $\delta_s \le |k_q\cdot(\hat v - \hat u)| \le |k_q|\,d(u, v)$, so
$$
d(u, v) \ \le\ |\overline G(k_q\cdot v) - \overline G(k_q\cdot u)| \ \le\ \int_{s_0 - \delta_s}^{s_0 + \delta_s} |\overline G'(\xi)|\,d\xi \ \le\ 2\delta_s\,M_{\mathbb T}(|\overline G'|)(s_0) \ \le\ 2|k_q|\,d(u, v)\,M_{\mathbb T}(|\overline G'|)(s_0),
$$
where $M_{\mathbb T} f(s) := \sup_{0 < r \le 1/2}\frac{1}{2 r}\int_{s - r}^{s + r}|f(\xi)|\,d\xi$. Dividing by $d(u, v)$ gives $2|k_q| M_{\mathbb T}(|\overline G'|)(s_0) \ge 1$. Extending $|\overline G'|$ periodically to $f := |\overline G'|\mathbf 1_{[-1/2, 3/2]} \in L^1(\mathbb R)$ ($\|f\|_{L^1(\mathbb R)} = 2\|\overline G'\|_{L^1(\mathbb T)}$), we have $M_{\mathbb T}(|\overline G'|)(s) \le M_{\mathbb R} f(s)$ on $[0, 1)$. For any compact $K \subset \{s \in [0, 1) : M_{\mathbb R} f(s) > \lambda\}$, every finite open-interval cover $\{I_j\}$ of $K$ with $\int_{I_j} f > \lambda|I_j|$ reduces to a minimal subcover (ordered by left endpoints) in which non-adjacent intervals $I_j, I_{j+2}$ are disjoint (otherwise $I_{j+1} \subset I_j \cup I_{j+2}$), splitting into two pairwise-disjoint subfamilies and yielding $|K| \le \frac{2}{\lambda}\|f\|_{L^1(\mathbb R)}$. Letting $\lambda \uparrow \frac{1}{2|k_q|}$ and using that $u \mapsto k_q\cdot u \bmod 1$ pushes 2D Lebesgue measure on $\mathbb T^2$ to 1D Lebesgue measure on $\mathbb T$ (with $\mu_1 \le \mathrm{Leb}$) yields $\mu(\{d_\varepsilon(S u, S v) \ge 2\,d_\varepsilon(u, v)\}) \le 2\cdot 2|k_q|\cdot 2\|\overline G'\|_{L^1(\mathbb T)} = 8\,c$, proving (14.5). $\square$

---

### 14.2 Exact Miter-Joint Rank-2 Vanishing on `refs/sweeping-parallel-bands.tex` [PROVED — 2026-11-26 23:18 EST]

**Theorem 14.2 (Exact rounded-square determinant identity and arbitrarily small rank-2 mass of `refs/sweeping-parallel-bands.tex`).**
1. *(Exact determinant identity and $O(p^{-1/2})$ decay for rounded-square turns)* *For every integer $p \ge 2$, let $H_p(x, y) := \frac12(x^{2p} + y^{2p})^{1/p}$ on $G_p := \{x^{2p} + y^{2p} < 1\}$, and let $w_p := \chi(H_p)\nabla^\perp H_p \in C_c^\infty(G_p; \mathbb R^2)$ where $\chi \in C_c^\infty((0, \frac12); [0, 1])$ is nondecreasing on $(0, \alpha]$, equals $1$ on $[\alpha, \beta]$, and is nonincreasing on $[\beta, \frac12)$ ($0 < \alpha < \beta < \frac12$). Then pointwise on $G_p\setminus\{0\}$,*
   $$
   \det D^2 H_p(x, y) \ =\ (2p - 1)\,\frac{|x|^{2p - 2}\,|y|^{2p - 2}}{(x^{2p} + y^{2p})^{2 - 2/p}},
   \qquad
   \det D w_p(x, y) \ =\ \left.\frac{d}{d\lambda}\big(\lambda\,\chi(\lambda)^2\big)\right|_{\lambda = H_p(x, y)}\,\det D^2 H_p(x, y),
   \tag{14.6}
   $$
   *and hence*
   $$
   \int_{G_p} \sqrt{\det D^2 H_p(x, y)}\,dx\,dy \ =\ \pi\,\frac{\sqrt{2p - 1}}{p},
   \qquad
   \int_{G_p} \sqrt{\big|\det D w_p(x, y)\big|}\,dx\,dy \ \le\ \pi\sqrt{2}\,\frac{\sqrt{2p - 1}}{p} \ <\ \frac{2\pi}{\sqrt{p}},
   \tag{14.7}
   $$
   *uniformly in $\alpha, \beta$, and the shape of $\chi$.*
2. *(Arbitrarily small rank-2 mass on the sharp $O(L/\log L)$ mixer)* *For every sufficiently small $\varepsilon \in (0, \frac14)$ ($L := \log(1/\varepsilon)$) and every $\delta > 0$, there exists a smooth divergence-free velocity field $b \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ (the exact realization of `refs/sweeping-parallel-bands.tex` Theorem 1 & Corollary 2 with $B = J = n \asymp L/\log L$ and $p \ge \lceil(36\pi n/\delta)^2\rceil$) whose time-one map makes $X_1(A_1)$ $\frac14$-mixed at scale $\varepsilon$ (and saturates `(S1)` at $E_\varepsilon(\mu, X_1) \asymp \log L$ on every unit-cost slice) with $\operatorname{cost}(b) \le C\,L/\log L$ while*
   $$
   \int_0^1 \int_{\mathbb T^2} s_2\big(D_x b(t, z)\big)\,dz\,dt
   \ \le\ \int_0^1 \int_{\mathbb T^2} \sqrt{\big|\det D_x b(t, z)\big|}\,dz\,dt
   \ \le\ \delta.
   \tag{14.8}
   $$

*Proof.*
**Part 1.** Put $r := (x^{2p} + y^{2p})^{1/(2p)} > 0$ on $G_p\setminus\{0\}$, so $H_p = \frac12 r^2$, $\partial_x H_p = r^{2 - 2p} x^{2p - 1}$, $\partial_y H_p = r^{2 - 2p} y^{2p - 1}$, and
$$
\partial_{xx} H_p = r^{2 - 4p} x^{2p - 2}\big(x^{2p} + (2p - 1) y^{2p}\big), \quad
\partial_{yy} H_p = r^{2 - 4p} y^{2p - 2}\big((2p - 1) x^{2p} + y^{2p}\big), \quad
\partial_{xy} H_p = (2 - 2p) r^{2 - 4p} x^{2p - 1} y^{2p - 1}.
$$
Directly computing $\det D^2 H_p = H_{xx} H_{yy} - H_{xy}^2$ gives
$$
\det D^2 H_p
\ =\ r^{4 - 8p} x^{2p - 2} y^{2p - 2}\Big[(2p - 1)(x^{4p} + y^{4p}) + \big(1 + (2p - 1)^2 - (2p - 2)^2\big) x^{2p} y^{2p}\Big]
\ =\ (2p - 1) r^{4 - 8p} x^{2p - 2} y^{2p - 2}(x^{2p} + y^{2p})^2,
$$
which equals $(2p - 1)\frac{|x|^{2p - 2}|y|^{2p - 2}}{(x^{2p} + y^{2p})^{2 - 2/p}}$, the first identity in (14.6). Similarly,
$$
(\nabla^\perp H_p)^T (D^2 H_p)(\nabla^\perp H_p)
\ =\ r^{4 - 4p}\big(H_{xx} y^{4p - 2} - 2 H_{xy} x^{2p - 1} y^{2p - 1} + H_{yy} x^{4p - 2}\big)
\ =\ (2p - 1) r^{6 - 8p} x^{2p - 2} y^{2p - 2}(x^{2p} + y^{2p})^2
\ =\ 2 H_p \det D^2 H_p.
$$
Setting $\Psi(\lambda) := \int_0^\lambda \chi(s)\,ds$, we have $w_p = \nabla^\perp(\Psi(H_p))$, so $D w_p = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} D^2(\Psi(H_p))$ with $D^2(\Psi(H_p)) = \chi(H_p) D^2 H_p + \chi'(H_p)\nabla H_p\otimes\nabla H_p$. By the $2\times 2$ rank-1 determinant identity $\det(A + c\,v\otimes v) = \det A + c(v^\perp)^T A v^\perp$,
$$
\det D w_p \ =\ \chi(H_p)^2\det D^2 H_p + \chi(H_p)\chi'(H_p)(\nabla^\perp H_p)^T(D^2 H_p)(\nabla^\perp H_p)
\ =\ \big(\chi(H_p)^2 + 2 H_p\chi(H_p)\chi'(H_p)\big)\det D^2 H_p,
$$
proving the second identity in (14.6).

On the open first quadrant $G_p^+ := G_p \cap (0, \infty)^2$, change variables to generalized polar coordinates $x = \rho(\cos\theta)^{1/p}$, $y = \rho(\sin\theta)^{1/p}$ ($\rho \in (0, 1)$, $\theta \in (0, \frac{\pi}{2})$). Then $H_p = \frac12\rho^2$, the Jacobian determinant is $\frac{\partial(x, y)}{\partial(\rho, \theta)} = \frac{\rho}{p}(\cos\theta)^{1/p - 1}(\sin\theta)^{1/p - 1}$, and $\sqrt{\det D^2 H_p} = \sqrt{2p - 1}(\cos\theta)^{1 - 1/p}(\sin\theta)^{1 - 1/p}$. The angular factors cancel identically in the product: $\sqrt{\det D^2 H_p}\,dx\,dy = \frac{\sqrt{2p - 1}}{p}\rho\,d\rho\,d\theta$. Integrating over $4$ symmetric quadrants gives $\int_{G_p}\sqrt{\det D^2 H_p} = 4\cdot\frac{\sqrt{2p - 1}}{p}\cdot\frac12\cdot\frac{\pi}{2} = \pi\frac{\sqrt{2p - 1}}{p}$, and putting $f(\lambda) := \lambda\chi(\lambda)^2$ ($\lambda = \frac12\rho^2$, $d\lambda = \rho\,d\rho$) yields
$$
\int_{G_p} \sqrt{\big|\det D w_p\big|}\,dx\,dy
\ =\ 2\pi\,\frac{\sqrt{2p - 1}}{p}\int_0^{1/2} \sqrt{|f'(\lambda)|}\,d\lambda.
$$
On $[0, \beta]$, $\chi' \ge 0 \implies f' \ge 0$, so $\int_0^\beta |f'| = f(\beta) - f(0) = \beta$. On $[\beta, \frac12]$, $\chi' \le 0$ and $\chi \in [0, 1]$ give $|f'| \le \chi^2 - \lambda(\chi^2)'$, so integration by parts yields $\int_\beta^{1/2}|f'| \le \beta + 2\int_\beta^{1/2}\chi^2 \le \beta + 2(\frac12 - \beta) = 1 - \beta$. Hence $\int_0^{1/2}|f'| \le 1$, and Cauchy–Schwarz gives $\int_0^{1/2}\sqrt{|f'|} \le \frac{1}{\sqrt{2}}$, proving (14.7).

**Part 2.** For any traceless $2\times 2$ matrix $M$ with singular values $s_1 \ge s_2 \ge 0$, $s_1 s_2 = |\det M|$ implies $s_2 \le \sqrt{|\det M|}$. Under the anisotropic rescaling $z \mapsto (\frac{s_1}{2} z_1, \frac{s_2}{2} z_2)$ onto a rectangle $Z$ of sides $s_1, s_2$ and turn time $T \le 2|G_p| \le 8$ (`refs/sweeping-parallel-bands.tex` Lemma 4), $D w_Z$ is conjugate to $D w_p$ (preserving $\det$ pointwise) while $dX\,dY = \frac{s_1 s_2}{4}\,dx\,dy$, so $\int_Z \sqrt{|\det(T D w_Z)|}\,dX\,dY \le 2 s_1 s_2\cdot\frac{2\pi}{\sqrt{p}} = \frac{4\pi}{\sqrt{p}} s_1 s_2$ (invariant under smooth time-reparametrization by $1$-homogeneity of $\sqrt{|\det(\cdot)|}$). In `refs/sweeping-parallel-bands.tex` Theorem 1 ($B = J = n$), every shear $S_t$ and $T_{R_I}(\Delta)$ has $\det D_x b \equiv 0$; at each width $\ell_j$, the quarter turns $Q_I$ have total rectangle area $1$, and the two exchanges $E_I$ (each consisting per row of $4$ half-turns of areas $2\ell_j^2, \frac12\ell_j^2, \frac12\ell_j^2, \ell_j^2$) have total rectangle area $< 8$. Summing across $n$ widths gives $\int_0^1\int_{\mathbb T^2}\sqrt{|\det D_x b|}\,dz\,dt \le \frac{4\pi}{\sqrt{p}}\cdot 9 n = \frac{36\pi n}{\sqrt{p}} \le \delta$, proving (14.8). $\square$

*Remark (Miter-joint mechanism).* As $p \to \infty$, $H_p(x, y) \to \frac12\max(|x|, |y|)^2$: on each of the four triangles $\{|x| > |y|\}$ and $\{|y| > |x|\}$ the velocity is an exact rank-1 shear ($(0, x)$ or $(-y, 0)$), and across the diagonals $x = \pm y$ the velocity jumps tangentially, forming pure rank-1 $45^\circ$ **miter-joint shear sheets**. Thus even on the sharp $O(L/\log L)$ mixer `refs/sweeping-parallel-bands.tex`, spatial rank-2 mass vanishes completely and every $90^\circ$ turn is paid purely by rank-1 shear mass whose direction turns across miter joints.

---

### 14.3 Obstructions Closing Comoving Nested Rigid-Disk Turns, Single-Scale `(Q0)` / Rotating Shears, and Tiny-Angle Shear Amplification [PROVED — 2026-11-26 23:18 EST]

**Theorem 14.3 (Exact obstructions to $o(L/\log L)$ mixing and single-scale `(Q0)` / rotating-shear bounds).**
1. *(Symmetric-strain lower bound for comoving nested rigid-disk rotations — closing the $M_{\mathrm{ov}} = \omega(1)$ escape hatch of §12.6)* *Let $J \ge 1$. For each $j = 1, \dots, J$, let $b_j \in C^\infty([0, 1]\times\mathbb T^2; \mathbb R^2)$ be a superposition of smooth radial vortices supported in pairwise disjoint disks $\{B_{R_{j, \alpha}}(c_{j, \alpha})\}_{\alpha \in \mathcal I_j}$ ($R_{j, \alpha} < \frac14$), given on $B_{R_{j, \alpha}}(c_{j, \alpha})$ (writing $r := |z - c_{j, \alpha}|$) by*
   $$
   b_j(t, z) \ =\ \dot\theta_{j, \alpha}(t)\,\omega_{j, \alpha}(r)\,(z - c_{j, \alpha})^\perp,
   $$
   *where $\omega_{j, \alpha} \in C^\infty([0, \infty); [0, 1])$ equals $1$ on $[0, r_{j, \alpha}]$ (rigid-rotation core $D_{j, \alpha} := B_{r_{j, \alpha}}(c_{j, \alpha})$) and $0$ on $[R_{j, \alpha}, \infty)$, with net angle variation $\Theta_{j, \alpha} := \int_0^1 |\dot\theta_{j, \alpha}(t)|\,dt$ (arbitrary signs allowed). Assume the zero-Jacobian-blowup nesting condition: for every $j \ge 2$ and $\alpha \in \mathcal I_j$, $B_{R_{j, \alpha}}(c_{j, \alpha}) \subset D_{j-1, \beta}$ for some $\beta \in \mathcal I_{j-1}$. Let $b(t, z)$ be the Eulerian velocity field generating the comoving composition $F_t^{(J)} := X_t^{(1)}\circ\cdots\circ X_t^{(J)}$. Then*
   $$
   \operatorname{cost}(b) \ \ge\ \sqrt{2}\sum_{j=1}^J \sum_{\alpha \in \mathcal I_j} \Theta_{j, \alpha}\,|D_{j, \alpha}|.
   \tag{14.9}
   $$
   *In particular, if $\Theta_{j, \alpha} \ge \frac{\pi}{2}$ for all $j, \alpha$ and $|\bigcup_{\alpha\in\mathcal I_J} D_{J, \alpha}| \ge \frac12$, then $\operatorname{cost}(b) \ge \frac{\pi}{2\sqrt{2}}\,J > 1.11\,J$.*
2. *(Single-scale `(Q0)` bound and self-contained single-final-scale Cooperman bound for arbitrary time-varying rational shear directions)*
   - *(a)* *For every pure $S_V + S_H$ flow $b$ of cost $A$, every $\mu$ with $\mu_1, \mu_2 \le \mathrm{Leb}$, and every dyadic scale $q \ge 1$, the set $E_q := \{(u, v) : \exists\, r < m_{\mathrm{sh}}(u, v) \text{ with } r_r(u, v) \in [2^{-q-1}, 2^{-q})\}$ obeys*
     $$
     \mu(E_q) \ \le\ 8\,A.
     \tag{14.10}
     $$
   - *(b)* *For every finite time-alternation $b$ on $[0, 1]\times\mathbb T^2$ of smooth periodic 1D shears in arbitrary rational directions $k_q \in \mathbb Z^2\setminus\{0\}$ (smooth on each subinterval of a finite partition of $[0, 1]$, with arbitrary switching frequency) of total cost $A$, every $\varepsilon \in (0, \frac{1}{16})$, every $\mu$ with $\mu_1, \mu_2 \le \mathrm{Leb}$, and every fixed final dyadic scale $k \ge 3$,*
     $$
     \iint_{\{d(X_1 u, X_1 v) \in [2^{-k-1}, 2^{-k})\}} \log^+\frac{d_\varepsilon(X_1 u, X_1 v)}{d_\varepsilon(u, v)}\,d\mu(u, v)
     \ \le\ 32 + 448\,A.
     \tag{14.11}
     $$
3. *(AM–GM barriers for tiny-angle $\theta$-rotations + steady shears and unbalanced pure-$S_V + S_H$ strip-global maps)*
   - *(a)* *In any $J$-round linear composition $M^J$ where each round applies a vertical shear of slope $B/J$ (total steady shear cost $B$) and a rotation of angle $\theta \in (0, \frac{\pi}{2}]$ (cost $c_0\theta$ per round, total cost $B + c_0\theta J$), the spectral radius satisfies $\rho(M) \le 1 + \sqrt{\frac{B\theta}{J}} + \frac{B\theta}{J}$; hence achieving $\rho(M)^J \ge e^L$ forces $B + c_0\theta J \ge \sqrt{c_0}\,L$ (worse than $L/\log L$).*
   - *(b)* *In any $J$-round unbalanced pure-$S_V + S_H$ strip-global map (vertical slope $B$ on $M$ strips of total area $\alpha$, horizontal slope $s_H$ on $\mathbb T$ with $B s_H \ge 1$), total cost $A = J(2 B\alpha + 2 s_H) \ge 4 J\sqrt{\alpha}$ forces $\alpha J \le \frac{A^2}{16 J} \le \frac{A^2}{16}$.*

*Proof.*
**Part 1.** Put $F_t^{(0)} := \mathrm{Id}$ and $F_t^{(j)} := X_t^{(1)}\circ\cdots\circ X_t^{(j)}$. By the chain rule, $b(t, z) = \sum_{j=1}^J \tilde b_j(t, z)$ where $\tilde b_j(t, z) := \big(D F_t^{(j-1)}((F_t^{(j-1)})^{-1}(z))\big)\,b_j(t, (F_t^{(j-1)})^{-1}(z))$. By induction on $j$ using the nesting hypothesis, on each support disk $B_{R_{j, \alpha}}(c_{j, \alpha})$, every coarser map $X_t^{(k)}$ ($1 \le k < j$) restricts to an exact rigid rotation, so $F_t^{(j-1)}$ restricts to an affine orientation-preserving isometry $w \mapsto c_{j, \alpha}(t) + Q_{j, \alpha}(t)(w - c_{j, \alpha})$ with $Q_{j, \alpha}(t) \in SO(2)$. Because $Q \in SO(2)$ commutes with $(\cdot)^\perp$, $\tilde b_j(t, z)$ is the exact radial vortex $\dot\theta_{j, \alpha}(t)\,\omega_{j, \alpha}(|z - c_{j, \alpha}(t)|)\,(z - c_{j, \alpha}(t))^\perp$ supported in $B_{R_{j, \alpha}}(c_{j, \alpha}(t))$.

Define the pushed-forward open boundary annuli $A_{j, \alpha}(t) := F_t^{(j-1)}(B_{R_{j, \alpha}}(c_{j, \alpha}) \setminus \overline{D_{j, \alpha}})$ and $A_j(t) := \bigcup_{\alpha \in \mathcal I_j} A_{j, \alpha}(t)$. Since $\operatorname{supp}(b_m) \subset D_k := \bigcup_\beta D_{k, \beta}$ for every $m > k$, each $X_t^{(m)}$ preserves $D_k$, so $\operatorname{supp}(\tilde b_j(t)) \subset F_t^{(j-1)}(D_k) = F_t^{(k-1)}(D_k)$ for all $k < j$, which is disjoint from $A_k(t) = F_t^{(k-1)}(\operatorname{supp}(b_k)\setminus\overline{D_k})$. Therefore:
- the open annuli $\{A_{j, \alpha}(t)\}_{1 \le j \le J,\, \alpha \in \mathcal I_j}$ are **pairwise disjoint** at every $t \in [0, 1]$;
- on $A_{j, \alpha}(t)$, $\tilde b_k(t, \cdot) \equiv 0$ in a neighborhood for all $k > j$, while for every $k < j$, $A_{j, \alpha}(t) \subset F_t^{(k-1)}(D_k)$ lies inside a level-$k$ rigid core where $D_x\tilde b_k(t, z) = \dot\theta_{k, \gamma}(t)\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ is skew-symmetric and thus has **identically zero symmetric part** $\mathcal S(D_x\tilde b_k) := \frac12(D_x\tilde b_k + (D_x\tilde b_k)^T) \equiv 0$!

Hence $\mathcal S(D_x b(t, z)) = \mathcal S(D_x\tilde b_j(t, z))$ pointwise on $A_{j, \alpha}(t)$. Writing $(x_1, x_2) := z - c_{j, \alpha}(t)$, $r := \sqrt{x_1^2 + x_2^2}$, and $g(r) := \dot\theta_{j, \alpha}(t)\,\omega_{j, \alpha}(r)$, direct differentiation gives
$$
\mathcal S(D_x\tilde b_j) \ =\ \frac{g'(r)}{2 r}\begin{pmatrix} -2 x_1 x_2 & x_1^2 - x_2^2 \\ x_1^2 - x_2^2 & 2 x_1 x_2 \end{pmatrix},
\qquad
\big|\mathcal S(D_x\tilde b_j)\big|_F \ =\ \frac{1}{\sqrt{2}}\,r\,|g'(r)| \ =\ \frac{1}{\sqrt{2}}\,r\,|\dot\theta_{j, \alpha}(t)|\,|\omega'_{j, \alpha}(r)|.
$$
Since $|M|_F \ge |\mathcal S(M)|_F$ pointwise and $\int_{r_{j, \alpha}}^{R_{j, \alpha}} |\omega'_{j, \alpha}(r)|\,dr \ge |\omega_{j, \alpha}(R_{j, \alpha}) - \omega_{j, \alpha}(r_{j, \alpha})| = 1$, integrating over the pairwise disjoint annuli $A_{j, \alpha}(t)$ and $t \in [0, 1]$ yields
$$
\operatorname{cost}(b)
\ \ge\ \sum_{j=1}^J \sum_{\alpha \in \mathcal I_j} \int_0^1 |\dot\theta_{j, \alpha}(t)|\,dt \int_{r_{j, \alpha}}^{R_{j, \alpha}} \frac{1}{\sqrt{2}}\,r\,|\omega'_{j, \alpha}(r)| \cdot 2\pi r\,dr
\ \ge\ \sqrt{2}\sum_{j=1}^J \sum_{\alpha \in \mathcal I_j} \Theta_{j, \alpha}\,\pi r_{j, \alpha}^2,
$$
proving (14.9). Because nesting implies $D_J \subset D_{J-1} \subset \cdots \subset D_1$, $|D_J| \ge \frac12$ gives $|D_j| \ge \frac12$ for all $j = 1, \dots, J$, yielding $\operatorname{cost}(b) \ge \frac{\pi}{2\sqrt{2}} J$.

**Part 2.**
*(a)* For every $(u, v) \in E_q$, pick the unique reset index $r < m_{\mathrm{sh}}(u, v)$ with $r_r(u, v) \in [2^{-q-1}, 2^{-q})$ (unique since $r_{r+1} \ge 2 r_r$), and let $\sigma_r := \min(A_1, A_2) \in (\tau_r, \tau_{r+1}]$. Split $E_q = E_q^{(H)} \cup E_q^{(V)}$ according to whether $\sigma_r = A_1$ or $\sigma_r = A_2$. On $E_q^{(H)}$, $\Delta_1$ increases from $\le r_r$ to $2 r_r$ during $[\tau_r, \sigma_r]$ while $\Delta_2(t) \le 2 r_r < 2\cdot 2^{-q}$, so
$$
2^{-q-1} \ \le\ r_r \ \le\ \int_{\tau_r}^{\sigma_r} \mathbf 1_{T_H}(t)\,|g_H(t, X_{t, 2} v) - g_H(t, X_{t, 2} u)|\,dt
\ \le\ \int_0^1 \mathbf 1_{T_H}(t)\int_{X_{t, 2}(u) - 2\cdot 2^{-q}}^{X_{t, 2}(u) + 2\cdot 2^{-q}} |g'_H(t, y)|\,dy\,dt.
$$
Integrating over $(u, v) \in E_q^{(H)}$ using $\mu_1 \le \mathrm{Leb}$, area preservation of $X_t$, and Tonelli ($\mathrm{Leb}(\{z \in \mathbb T^2 : |z_2 - y| \le 2\cdot 2^{-q}\}) = 4\cdot 2^{-q}$) gives $2^{-q-1}\mu(E_q^{(H)}) \le 4\cdot 2^{-q} A_H$, so $\mu(E_q^{(H)}) \le 8 A_H$. Symmetrically $\mu(E_q^{(V)}) \le 8 A_V$, giving $\mu(E_q) \le 8(A_H + A_V) = 8 A$.

*(b)* Fix $k \ge 3$ ($P := 2\cdot 2^{-k} \le \frac14$) and let $\mathcal D_k$ be the $16$ open stripe sets $V_m := \{(x_1, x_2) \in \mathbb T^2 : (x_1 - a_m) \bmod P \in (0, \frac{P}{2})\}$ and $H_m := \{(x_1, x_2) \in \mathbb T^2 : (x_2 - a_m) \bmod P \in (0, \frac{P}{2})\}$ ($a_m := \frac{m}{4} 2^{-k}$, $m = 0, \dots, 7$). Each $D \in \mathcal D_k$ has $|D| = \frac12$. For any $z, w \in \mathbb T^2$ with $d(z, w) \in [2^{-k-1}, 2^{-k})$ avoiding the null union of stripe boundaries, $\max(d_{\mathbb T}(z_1, w_1), d_{\mathbb T}(z_2, w_2)) \in [\frac{1}{2\sqrt{2}} 2^{-k}, 2^{-k})$; since $\frac{1}{2\sqrt{2}} > \frac14$ and $2^{-k} = \frac{P}{2}$, the shorter coordinate arc between $z_i$ and $w_i$ contains at least one grid point $a_m$ while its length is $< \frac{P}{2}$ (so it cannot contain $a_m + \frac{P}{2}$), putting $z$ and $w$ on opposite sides of some $D \in \mathcal D_k$.

Now pass to the time-reversed flow $Y_t := X_{1 - t}\circ X_1^{-1}$ (generated by $\bar b(t, z) := -b(1 - t, z)$, same cost $A$, $Y_1 = X_1^{-1}$). For any fixed $D_0 \in \mathcal D_k$, put $D_t := Y_t(D_0)$ ($|D_t| = \frac12$), $d(t, z) := \operatorname{dist}_{\mathbb T^2}(z, D_t^c)$ (note $\pi d(t, z)^2 \le |D_t| = \frac12 \implies d(t, z) < 0.40 < \frac12$ everywhere, so $B_{d(t, z)}(z)$ embeds isometrically in $\mathbb T^2$), and
$$
\widetilde E_k(t) \ :=\ \int_{D_t} \log^+\frac{2^{-k}}{\max(\varepsilon, d(t, z))}\,dz \ =\ \int_{D_0} \log^+\frac{2^{-k}}{\max(\varepsilon, d(t, Y_t u))}\,du.
$$
At $t = 0$, $d(0, u) \le 2^{-k-1}$ on $D_0$, so $\widetilde E_k(0) \le \frac12\cdot\frac{2}{2^{-k}}\int_0^{2^{-k-1}}\log\frac{2^{-k}}{x}\,dx = \frac{\log 2 + 1}{2} < 1$. For each $u \in D_0$, $t \mapsto \ell(t, u) := \log^+\frac{2^{-k}}{\max(\varepsilon, d(t, Y_t u))}$ is uniformly Lipschitz on $[0, 1]$, has $\partial_t\ell = 0$ a.e. where $d(t, Y_t u) \notin (\varepsilon, 2^{-k})$, and for a.e. $(t, u)$ with $d(t, Y_t u) \in (\varepsilon, 2^{-k})$ (where $d(t, \cdot)$ is differentiable at $z := Y_t u$ with unique closest boundary point $f(z) = Y_t v_* \in \partial D_t$), comparing $d(t + h, Y_{t+h} u) \le d_{\mathbb T^2}(Y_{t+h} u, Y_{t+h} v_*)$ as $h \to 0^-$ yields $\partial_t d(t, Y_t u) \ge \frac{(\bar b(t, z) - \bar b(t, f(z)))\cdot(z - f(z))}{d(t, z)}$, whence
$$
\partial_t \ell(t, u) \ \le\ \frac{\big(\bar b(t, f(z)) - \bar b(t, z)\big)\cdot\big(z - f(z)\big)}{d(t, z)^2}.
$$
At a.e. $t \in [0, 1]$, $\bar b(t, \zeta) = g(t, \zeta\cdot n)\,e$ ($n \perp e$ unit vectors). Writing the unique shortest lift $f(z) - z = \alpha(z)\,n + \beta(z)\,e$ ($\alpha(z)^2 + \beta(z)^2 = d(t, z)^2 < 0.16$), every point $z + s\,n$ with $s$ strictly between $0$ and $\alpha(z)$ lies in $B_{d(t, z)}(z) \subset D_t$, so the Fundamental Theorem of Calculus gives $|\bar b(t, f(z)) - \bar b(t, z)| \le \int_{\min(0, \alpha(z))}^{\max(0, \alpha(z))} |D_x\bar b(t, z + s\,n)|_F\,ds$. Substituting $w := z + s\,n \in D_t$ (which preserves Lebesgue measure on $\mathbb T^2$ for every $n \in \mathbb S^1$) gives $\widetilde E'_k(t) \le \int_{D_t}|D_x\bar b(t, w)|_F\,I(w)\,dw$, where (putting $d_0 := d(t, w) > 0$)
$$
I(w) \ :=\ \int_{-1/2}^{1/2} \mathbf 1_{\{z := w - s n \in D_t,\; s \in [\min(0, \alpha(z)), \max(0, \alpha(z))]\}}\,\frac{\sqrt{d(t, z)^2 - \alpha(z)^2}}{d(t, z)^2}\,ds.
$$
By $1$-Lipschitzness of $d(t, \cdot)$, $d_0 - |s| \le d(t, z) \le d_0 + |s|$: on $\{|s| \le \frac12 d_0\}$, the integrand is $\le \frac{1}{d(t, z)} \le \frac{2}{d_0}$ (integral $\le 2$); on $\{|s| > \frac12 d_0\}$, $|\alpha(z)| \ge |s|$ gives $\frac{\sqrt{d(t, z)^2 - \alpha(z)^2}}{d(t, z)^2} \le \frac{\sqrt{2 d_0 |s| + d_0^2}}{|s|^2} \le \frac{2\sqrt{d_0}}{|s|^{3/2}}$ (since $d_0 < 2|s|$), integrating over both signs $\pm$ to $\le 4\sqrt{d_0}\int_{d_0/2}^\infty s^{-3/2}\,ds = 8\sqrt{2}$. Hence $I(w) \le 2 + 8\sqrt{2} < 14$ everywhere, giving $\widetilde E_k(1) \le 1 + 14\,A$. Finally, for $\mu$-a.e. $(u, v)$ with $d(X_1 u, X_1 v) \in [2^{-k-1}, 2^{-k})$, some $D \in \mathcal D_k$ separates $X_1 u$ and $X_1 v$, so either $u \in X_1^{-1}(D)$ and $d_\varepsilon(u, v) \ge \max(\varepsilon, \operatorname{dist}(u, X_1^{-1}(D^c)))$, or the symmetric condition holds for $v$. Summing $\widetilde E_k(1)$ over the $16$ sets $D \in \mathcal D_k$ and both marginals ($\mu_1, \mu_2 \le \mathrm{Leb}$) yields (14.11).

**Part 3.**
*(a)* For $M = \begin{pmatrix} 1 & 0 \\ B/J & 1 \end{pmatrix}\begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$ ($\det M = 1$), $|\operatorname{tr} M| = |2\cos\theta - \frac{B}{J}\sin\theta| \le 2 + \frac{B\theta}{J}$. Setting $x := \frac{B\theta}{J} > 0$, $\rho(M) \le \frac{2 + x + \sqrt{(2 + x)^2 - 4}}{2} = 1 + \frac{x}{2} + \frac{\sqrt{4 x + x^2}}{2} \le 1 + \sqrt{x} + x$. Put $u := \frac{L}{J} > 0$; then $\rho(M)^J \ge e^L$ gives $\sqrt{x} + x \ge e^u - 1$. If $u \ge 1$, then either $u \ge \log 3$ (so $x + \sqrt{x} \ge 2 \implies x \ge 1 \implies 2 x \ge e^u - 1 \ge \frac23 e^u \implies x \ge \frac13 e^u > \frac14 e^u$) or $u \in [1, \log 3)$ (so $x + \sqrt{x} \ge e - 1 \implies \sqrt{x} > 0.902 \implies x > 0.81 > \frac34 > \frac14 e^u$); hence $x \ge \frac14 e^u$ for all $u \ge 1$. If $u \in (0, 1)$, then $x + \sqrt{x} \ge e^u - 1 \ge u$ gives $x \ge 1 > \frac14 u^2$ when $x \ge 1$ and $2\sqrt{x} \ge u \implies x \ge \frac14 u^2$ when $x < 1$. By AM–GM, $B + c_0\theta J \ge 2\sqrt{c_0 B\theta J} = 2\sqrt{c_0}\,J\sqrt{x}$: for $u \ge 1$ this is $\ge \sqrt{c_0}\,J e^{L/(2 J)} \ge \frac{e}{2}\sqrt{c_0}\,L > \sqrt{c_0}\,L$ (as $e^t \ge e t$), and for $u \in (0, 1)$ this is $\ge \sqrt{c_0}\,J u = \sqrt{c_0}\,L$.
*(b)* Immediate from AM–GM: $A = 2 J(B\alpha + s_H) \ge 4 J\sqrt{B s_H \alpha} \ge 4 J\sqrt{\alpha}$. $\square$

---

### 14.4 Adversarial Counterexample Audit & Numerical Verification [NUMERICAL / HEURISTIC — 2026-11-26 23:18 EST]

#### 1. Verification of Theorems 14.1–14.3 (`scripts/verify_sec14.c`) `[NUMERICAL]`
Compiled with `clang -O2 -Wall -Wextra -Werror -lm` (`0` warnings, `TOTAL VIOLATIONS: 0`):
- **Theorem 14.1 (`test1_thm14_1`):** Across $1{,}000$ continuous oscillating/growing pair trajectories ($\Lambda = 2\sqrt{20} = 8.944272$), exact IVT level-hitting partitions achieved $\max\text{ratio} = 8.944272 \le \Lambda$ (`0` violations). On the smooth tiny-cost vertical step shear $S_c$ paired via $T(x_1, x_2) = (-x_1, x_2 - 2 x_1)$ across $c \in \{10^{-1}, 10^{-2}, 10^{-3}, 10^{-4}\}$, $E_\varepsilon/c \in \{0.993, 1.586, 2.163, 2.739\}$ (growing by $+0.576 \approx \frac14\ln 10$ per decade, exceeding $\frac{1}{10}\log\frac{1}{4 c}$) and fractional progress $/c \in \{2.554, 4.182, 5.810, 7.438\}$ (growing by $+1.628 \approx \frac{1}{\sqrt2}\ln 10$ per decade), while completed factor-$2$ doublings $/c$ remained identically **`0.262 <= 8.0`** across all four orders of magnitude.
- **Theorem 14.2 (`test2_thm14_2`):** Across $p \in \{2, 4, 8, 16, 32, 64\}$, pointwise determinant identities (14.6) matched to relative error $\le 2.1\times 10^{-14}$; singularity-free $8$-fold quadrature matched $\int_{G_p}\sqrt{\det D^2 H_p} = \pi\frac{\sqrt{2p - 1}}{p}$ to $4$–$5$ digits ($2.72070 \to 0.55313$ vs. exact $0.55319$), $\int_{G_p}\sqrt{|\det D w_p|} \in \{3.0927, 2.3621, 1.7289, 1.2427, 0.8858, 0.6288\} < \frac{2\pi}{\sqrt{p}}$, and $\int_{G_p} s_2(D^2 H_p)$ decayed $1.6319 \to 0.0925$, while $\int_{G_p}|D w_p|_F$ converged monotonically upward to **$14.532$** (miter-joint shear mass).
- **Theorem 14.3 (`test3` & `test4`):** On $J = 1, \dots, 6$ nested alternating-sign ($\pm\frac{\pi}{2}$) comoving rigid-disk rotations, $\text{cost}_{\mathrm{sym}}/\mathrm{LB} = 1.06499$ (thin annuli) and $1.43210$ (fat annuli) identically across all $J$, with $\text{cost}_{\mathrm{full}}/\mathrm{LB} \in [1.52, 2.90]$ (`0` violations). Exact Cooperman kernel quadrature gave $11.176938 \le 2 + 8\sqrt{2} = 13.313708 < 14$; $16$-stripe separation across $k = 3, \dots, 10$ ($160{,}000$ random pairs) had **`missed = 0`**.

#### 2. Comprehensive Adversarial Counterexample Audit Against `(Q0)` and `(S1)` (`scratch/explore_sec14*.c`) `[NUMERICAL]`
Before establishing the obstructions above, we tested $24+$ adversarial smooth and pure-$S_V + S_H$ families — including exact Hungarian-algorithm maximization of $M_{\mathrm{sh}}$ and $E_\varepsilon$ over all $\mu_1, \mu_2 \le \mathrm{Leb}$ on $16\times 16$ grids, $2{,}000+$ simulated-annealing optimizations of $16$-step pure $S_V + S_H$ flows, and $12$ multiscale measure-preserving pairings down to $\varepsilon = 10^{-9}$ ($K_\varepsilon = 30$ dyadic scales):

| Adversarial Family | Regime / Cost $A$ | Best $M_{\mathrm{sh}} / A$ | Best $E_\varepsilon / A$ | Notes |
|---|---|---|---|---|
| Dual sweeping step fronts $x = t, y = t$ ($h = 2, 8$) | Pure $S_V + S_H$, $A = 8, 32$ | $0.206$ | $0.180$ | Diagonal surfing strip width $r \implies \sum k r = O(1)$ |
| Dyadic intersecting jumps at $(0, 0)$ ($16$ scales) | Pure $S_V + S_H$, $A = 1$ | **$0.281$** | **$0.811$** | Active box area $r^2 \implies \sum k r^2 = O(1)$ |
| $256$ alternating tiny jumps (same / sweeping / golden / vdC) | Pure $S_V + S_H$, $A = 2$, $\varepsilon = 10^{-9}$ | $0.088$ | $0.263$ | Zero $\log Q$ accumulation across $Q = 256$ steps |
| Cooperman random-duration sine shears ($A = 1, 4, 16, 64$) | Pure $S_V + S_H$, $\varepsilon = 10^{-9}$ | $0.167$ | $0.213$ | Max single-pair $m_{\mathrm{sh}} = 18$ at $A = 64$, linear in $A$ |
| $16$ nested ramps & $1, 4, 16, 64$ diagonal box mixers | Pure $S_V + S_H$, $A = 1$, $\varepsilon = 10^{-9}$ | $0.048$ | $0.202$ | Flat across $64\times$ packing multiplicity |
| Simulated annealing maximizing exact Hungarian $M_{\mathrm{sh}}$ | Pure $S_V + S_H$, $A \in [0.25, 4]$ | $0.250$ | $0.657$ | Saturates at $M_{\mathrm{sh}} = 1.00$ at $A = 4$ |
| Rotating periodic/sharp/sweeping shear sheets ($\Omega \le 25$) | General smooth, $A \in [0.65, 7.23]$ | — | $0.281$ | Rotating-frame Hamiltonian saddle area $\times \lambda \sim \delta \ll 1$ |
| Snaking curved shear sheets (steady / traveling / sweeping) | General smooth, $A \approx 20.5$ | — | $0.043$ | Near-integrable streamlines, linear separation |
| Aref blinking vortices ($4\times, 12\times$, $r_0 = 0.03, 0.01$) | General smooth, $A \in [17, 38]$ | — | $0.135$ | $\max\log S = 11.10$ on small area; $(\log S/\log R)/A \le 0.031$ |
| $16$-angle rational lattice pinwheel & sawtooth shears | Zero rank-2, $A \in [1, 8]$ | — | $0.226$ | Satisfies Theorem 14.3(2b) at every final scale |

#### 3. Exact Synthesis of What Neon's Proof of `(Q0)` and `(S1)` Needs `[HEURISTIC]`
Every counterexample attempt failed for structural reasons that directly pinpoint the mechanism required for Neon's proof of `(Q0)` and smooth `(S1)`:
1. **Why rank-2 and fixed-time spatial detectors fail — and what replaces them:** By Theorem 14.2, even `refs/sweeping-parallel-bands.tex` has arbitrarily small total $\int\sqrt{|\det D_x b|} \le \delta$, executing every turn via $45^\circ$ diagonal miter-joint shear sheets. Resets cannot be charged to spatial rank-2; they must detect **transverse shear-direction turning** (in time, as in `(Q0)`, or in space across miter joints).
2. **Why `(Q0)` fails under step-by-step linearization yet holds empirically ($\le 0.281 A$):** Writing $f_q(t, z_2)$ for the $y$-marginal density of pairs active in their scale-$2^{-q}$ horizontal doubling phase $[\tau_r, \tilde\sigma_r]$ ($\sum_q f_q \le 1$ pointwise), the instantaneous multi-scale weight $W_H(t, y) := \sum_q 2^q \int_{y - 2\cdot 2^{-q}}^{y + 2\cdot 2^{-q}} f_q(t, z_2)\,dz_2$ has spatial average $\int_{\mathbb T} W_H(t, y)\,dy \le 4$ (so flat gradients give $\le 8 A$), **yet** can spike to $W_H(0, 0) = K_\varepsilon$ at a single jump $y = 0$ (dyadic shells), and fractional progress per tiny step of cost $c$ blows up as $\frac{c}{4\sqrt2}\log\frac{1}{4 c}$ (Theorem 14.1(3a)). Every attempt to sustain $W_H(t, y_*(t)) \gg 1$ long enough to produce **completed** resets $m_{\mathrm{sh}} \gg A$ failed because: (i) on a stationary jump of height $h$, shell $q$ completes in time $2^{-q}/h$ and exits, summing $\sum_q 2^{-q} = O(1)$; (ii) on a sweeping jump $y = t$, keeping pairs straddling $y = t$ across $K$ dyadic scales requires a transverse vertical shear $b_V(t, x)$ of jump $\ge 1$ inside the $2^{-K}$-neighborhood of $u_1$ at entry time $t = u_2(0)$, restricting the surfing set to a 1D diagonal tube of area $O(2^{-K})$ per scale; and (iii) completed factor-$2$ doublings per step obey the $\log(1/c)$-free weak-$(1, 1)$ bound $\le 8 c$ (Theorem 14.1(3b)). Thus Neon's proof of `(Q0)` must couple **completed-doubling stopping times** (not fractional increments) with the **2D transversality** of $b_V(t, x)$ and $b_H(t, y)$ (or upgrade Theorem 14.3(2b)'s single-final-scale Cooperman bound across scales).
3. **Why no tested construction beats $L/\log L$:** Steady multi-scale turns are killed by Theorem 12.1(2); sweeping-front exchanges by Theorem 12.3; low-overlap interleaved schemes by Theorem 12.5 / Corollary 12.6; comoving nested square turns by §12.1 Jacobian blowup; comoving nested rigid-disk turns by Theorem 14.3(1)'s symmetric-strain bound; tiny-angle rotations + steady/sweeping shears by Theorem 14.3(3a) & Theorem 12.3; and arbitrary rotating/multi-angle pure shears by Cooperman's Theorem 1 / Theorem 14.3(2b).


---

## 15. Attack on `(Q0)` by Dwell Times, Small-Window Reduction, Stopping-Time Non-Folding, and Multi-Step Obstructions [2026-11-27 00:57 EST]

**Objective.** Following the supervisor's directive after §14, we attack `(Q0)` (`refs/neon-notes.md`, Theorem 11.1 Part 2) directly in the zero-turn pure-shear setting:
$$
b(t, z) \ =\ \mathbf 1_{T_V}(t)\,\big(0,\, g_V(t, z_1)\big) + \mathbf 1_{T_H}(t)\,\big(g_H(t, z_2),\, 0\big),
\qquad T_V \sqcup T_H = [0, 1],
\tag{15.1}
$$
where $T_V, T_H$ are finite unions of intervals (arbitrary number $m_{\mathrm{sw}} < \infty$ of switches, with every bound below **independent of $m_{\mathrm{sw}}$**) and $g_V, g_H$ are piecewise smooth in $t$ and $C^\infty(\mathbb T)$ in space. Put
$$
A_V([a, b]) \ :=\ \int_{[a, b]\cap T_V}\|g'_V(t)\|_{L^1(\mathbb T)}\,dt,
\qquad
A_H([a, b]) \ :=\ \int_{[a, b]\cap T_H}\|g'_H(t)\|_{L^1(\mathbb T)}\,dt,
\qquad
A([a, b]) \ :=\ A_V([a, b]) + A_H([a, b]),
$$
and $A := A([0, 1]) = \operatorname{cost}(b)$. For $\varepsilon \in (0, \frac{1}{16})$ and any positive Borel measure $\mu$ on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$, recall Neon's 2D-doubling reset sequence: $\Delta_i(t) := d_{\mathbb T}(X_{t, i} u, X_{t, i} v)$, $r(t) := d_{\infty, \varepsilon}(X_t u, X_t v) := \max(\varepsilon, \Delta_1(t), \Delta_2(t))$, $\tau_0 := 0$,
$$
r_r := r(\tau_r), \qquad
A_{r, i} := \inf\{t \in [\tau_r, 1] : \Delta_i(t) \ge 2 r_r\} \quad (i = 1, 2), \qquad
\tau_{r+1} := \max(A_{r, 1}, A_{r, 2}),
$$
and $m_{\mathrm{sh}}(u, v) := \sup\{r \ge 0 : \tau_r \le 1\}$. Target `(Q0)` asks for $\iint m_{\mathrm{sh}}\,d\mu \le C(1 + A)$ (in fact $\le C A$).

**Summary of what is proved in §15 (and what remains open).**
- **Theorem 15.1 `[PROVED]`** turns the dwell-time mechanism into an **unconditional dyadic cost-time reduction** of full `(Q0)` to a single small-window event $\mathcal D([a, b])$ of cost $\delta \le \frac{1}{32}$: any bound $\mu(\mathcal D([a, b])) \le C\delta(\log(e/\delta))^{-2}$ (a fortiori $C\delta^{1+\theta}$) proves full `(Q0)` unconditionally for all $m_{\mathrm{sw}} = \infty$. It then proves the **log-free superlinear bound** $\le \delta^{2 - 2\alpha} + 128\,\delta^{1 + \alpha - \beta}$ ($= 129\,\delta^{6/5}$ at $(\alpha, \beta) = (\frac25, \frac15)$) for **Regimes 1 and 2A** unconditionally for all $m_{\mathrm{sw}} = \infty$, settling `(Q0)` for **all macroscopic and dwell-matched resets** (every reset with $r_r > (4\ell_r)^{7/5}$ or peak leg separation $> (4\ell_r)^{6/5}$, where $\ell_r := A([\tau_r, \tau_{r+1}]) \ge 4 r_r$). Only **Regime 2B** (ultra-delayed tiny-scale resets with $r(t_0) \le \delta^{7/5}$ and $\max_{[t_0, \max(t_1^*, t_2^*)]} d_{\infty, \varepsilon} \le \delta^{6/5}$) remains open.
- **Theorem 15.2 `[PROVED]`** establishes four structural reductions aimed at Regime 2B and its linearized core `(TOY-2B)`: (1) a universal single-point maximal envelope $\mathcal D([0, 1]) \subset \{\mathcal M_V^{\mathrm{sup}}(u)\,\mathcal M_H^{\mathrm{sup}}(u) \ge \frac{1}{16}\}$ eliminating $\mu, v, \varepsilon, t_0, t_1, t_2$, plus full `(Q0-Quad)` for $m_{\mathrm{sw}} \le 3$; (2) an exact pointwise divergence identity proving the sharp constant-$1$ product-measure bound $\|(\Phi_1, \mathrm{pr}_2)_\#\mathrm{Leb} - \mathrm{Leb}\|_{\mathrm{TV}} \le \sum_{t_V < t_H} A_{V_i} A_{H_j} \le A_V A_H$ for $m_{\mathrm{sw}} \le 3$ (with exact equality when $\|g'_V\|_\infty\|g'_H\|_\infty < 1$); (3) a **stopping-time no-folding Jacobian theorem** for arbitrary sign-changing $m_{\mathrm{sw}} = \infty$ flows showing $\det D\Psi_{t, s}(u) \in [\frac{4}{5}, \frac{272}{225}]$ before stopping time $\tau(u) := \inf\{t : U(t, u) W(t, u) \ge \frac{1}{16}\}$ and reducing `(TOY-2B)` exactly to the Borel $90^\circ$-crossing fold set $\mathcal M_{\mathrm{fold}}$ via $|\{\mathcal I_V\mathcal I_H \ge \frac{1}{16}\}| \le |\mathcal M_{\mathrm{fold}}| + 20 A_V A_H$ (verified against the monotone benchmark on $\mathbb R^2$, where $\mathcal M_{\mathrm{fold}} = \emptyset$ and $\iint \mathcal I_V\mathcal I_H \le A_V A_H$); and (4) an exact dyadic cost-time binary-tree reduction of `(TOY-2B)` to the $L^\infty$-constrained cone estimate `(CONE-L2)`, together with the sharp constant-$1$ 1D oscillatory-phase cone theorem $\mathcal Q(v\circ H^{-1}) \le c_H\|v\|_{L^2}^2$.
- **Theorem 15.3 `[PROVED]`** establishes four genuinely $C^\infty$ multi-step obstructions that kill naive routes to Regime 2B and `(Q0)`: (1) $2$-step primal-comb $L^2$ cone saturation ($\|P_{\mathcal K_H}(v\circ\Phi^{-1})\|_{L^2}^2 \ge \frac{1}{49}\|v\|_{L^2}^2$ at arbitrarily small cost $\le \frac{2}{N}$); (2) $2$-step diagonal-filament vertical-projection blowup ($\int_{\mathbb T}\sup_{z_2}\min(\mathcal I_V\circ X_1^{-1}, 1)\,dz_1 \ge \frac{15}{16}$ at cost $\le \frac{4}{M}$); (3) $2 K$-step $C^\infty$ 4-branch horseshoe Jacobian blowup ($\int_{[0, \alpha]^2}|a(1, u) - 1|\,du \ge \frac{4^K - 1}{400 K^2}\delta^2 \to \infty$ at fixed cost $\le \delta$); and (4) $C^\infty$ smoothed-sawtooth cat-map factor-$R$ reset barrier ($\mu(E_q^{(R)}) \ge \frac34$ across all scales $2^{-q} \le \frac{c}{R\log R}$ at cost $A = O(\log R)$).
- **Status:** Neither full `(Q0)` nor `(S1)` nor an $o(L/\log L)$ counterexample is claimed here. Every empirical test (§15.4) supports full `(Q0)` and Regime 2B with sharp $O(A_V A_H)$ scaling.

---

### 15.1 Unconditional Dyadic Cost-Time Reduction of `(Q0)` and Complete Proof for Regimes 1 & 2A [PROVED — 2026-11-27 00:57 EST]

For any subinterval $[a, b] \subset [0, 1]$, define the **window-doubling event**
$$
\mathcal D([a, b]) \ :=\ \big\{(u, v) \in \mathbb T^2\times\mathbb T^2 : \exists\, a \le t_0 \le t_1, t_2 \le b \text{ with } \Delta_1(t_1) \ge 2 r(t_0) \text{ and } \Delta_2(t_2) \ge 2 r(t_0)\big\}.
\tag{15.2}
$$
(Since $r(t_0) \ge \varepsilon > 0$, $\Delta_i(t_i) \ge 2 r(t_0) > r(t_0) \ge \Delta_i(t_0)$ automatically forces $t_1, t_2 > t_0$; moreover $\mathcal D([a, b])$ is the continuous projection of a compact subset of $\mathbb T^2\times\mathbb T^2\times [a, b]^3$, hence compact and Borel.) Given any $(u, v) \in \mathcal D([a, b])$ and witness $t_0$, its **first-hitting triple** $(t_0, t_1^*, t_2^*)$ is defined by $t_i^* := \inf\{t \in [t_0, b] : \Delta_i(t) \ge 2 r(t_0)\} \in (t_0, b]$, which satisfies $\Delta_i(t_i^*) = 2 r(t_0)$ and $\Delta_i(t) < 2 r(t_0)$ on $[t_0, t_i^*)$.

**Theorem 15.1 (Dwell-Time Reduction of `(Q0)` and Complete Proof of Regimes 1 & 2A).** *Let $b$ be any smooth pure $S_V + S_H$ flow (15.1) of cost $A = A_V + A_H$, $\varepsilon \in (0, \frac{1}{16})$, and $\mu$ a positive Borel measure on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$.*

1. *(Zero-mean comoving frame and exact dwell-time bound)* *Passing to the comoving frame $\widetilde X_t(u) := X_t(u) - c(t) \pmod{\mathbb Z^2}$, where $c(t) := (\int_{[0, t]\cap T_H}\bar g_H,\, \int_{[0, t]\cap T_V}\bar g_V)$ and $\bar g_V(t) := \int_{\mathbb T} g_V(t, x)\,dx$, $\bar g_H(t) := \int_{\mathbb T} g_H(t, y)\,dy$, yields a smooth pure $S_V + S_H$ flow with zero spatial mean, identical $T_V, T_H, A_V([a, b]), A_H([a, b]), \Delta_1, \Delta_2, m_{\mathrm{sh}}$, and single-trajectory displacement bounds*
   $$
   d_{\mathbb T}(\widetilde X_{b, 1} u, \widetilde X_{a, 1} u) \ \le\ \frac12 A_H([a, b]),
   \qquad
   d_{\mathbb T}(\widetilde X_{b, 2} u, \widetilde X_{a, 2} u) \ \le\ \frac12 A_V([a, b])
   \qquad \forall\, 0 \le a \le b \le 1,\; u \in \mathbb T^2.
   \tag{15.3}
   $$
   *Moreover, every completed reset $r < m_{\mathrm{sh}}(u, v)$ has $r_r \in [\varepsilon, \frac14]$ and exact cost-length lower bounds*
   $$
   A_H([\tau_r, \tau_{r+1}]) \ \ge\ 2 r_r,
   \qquad
   A_V([\tau_r, \tau_{r+1}]) \ \ge\ 2 r_r,
   \qquad
   \ell_r \ :=\ A([\tau_r, \tau_{r+1}]) \ \ge\ 4 r_r.
   \tag{15.4}
   $$
2. *(Unconditional dyadic cost-time summation)* *Suppose $\phi : (0, \frac{1}{32}] \to [0, \infty)$ is nondecreasing and satisfies $\mu(\mathcal D([a, b])) \le \phi(A([a, b]))$ for every subinterval $[a, b] \subset [0, 1]$ with $0 < A([a, b]) \le \frac{1}{32}$. Then*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}(u, v)\,d\mu(u, v)
   \ \le\ 64\,A\cdot\mathbf 1_{\{A \ge 1/64\}}
   + 4\,\phi(A)\cdot\mathbf 1_{\{0 < A \le 1/32\}}
   + 4\,A \sum_{\substack{j \ge 6 \\ 2^{-j} < A/2}} \frac{\phi(2\cdot 2^{-j})}{2^{-j}}.
   \tag{15.5}
   $$
   *In particular, if $\phi(\delta) \le C\,\delta\,(\log(e/\delta))^{-2}$ for all $\delta \in (0, \frac{1}{32}]$ (a fortiori $\phi(\delta) \le C\,\delta^{1+\theta}$ for any $\theta > 0$), then $\iint m_{\mathrm{sh}}\,d\mu \le (64 + 9 C)\,A$, proving full `(Q0)` unconditionally for all $A \ge 0$, $\varepsilon \in (0, \frac{1}{16})$, and $m_{\mathrm{sw}} = \infty$.*
3. *(Complete log-free proof of Regimes 1 & 2A and unconditional `(Q0)` for all macroscopic/dwell-matched resets)* *Fix any exponents $0 < \beta < \alpha < \frac12$, and let $[a, b] \subset [0, 1]$ have cost $\delta := A([a, b]) \in (0, 2^{-1/(\alpha - \beta)}]$ (for $(\alpha, \beta) = (\frac25, \frac15)$, $\delta \in (0, \frac{1}{32}]$). Define the macroscopic/dwell-matched window event $\mathcal D_{\mathrm{mac}}^{(\alpha, \beta)}([a, b])$ to be the set of all $(u, v) \in \mathcal D([a, b])$ admitting a first-hitting triple $(t_0, t_1^*, t_2^*)$ in $[a, b]$ with either $r(t_0) > \delta^{1+\alpha}$ (Regime 1) or $\max_{t \in [t_0, \max(t_1^*, t_2^*)]} d_{\infty, \varepsilon}(X_t u, X_t v) > \delta^{1+\beta}$ (Regime 2A). Then there is an explicit Borel set $\mathcal B([a, b]) \subset \mathbb T^2$ (depending only on $u$ and $b$, independent of $v, \mu, \varepsilon$) such that $\mathcal D_{\mathrm{mac}}^{(\alpha, \beta)}([a, b]) \subset \mathcal B([a, b])\times\mathbb T^2$ and*
   $$
   \mu\big(\mathcal D_{\mathrm{mac}}^{(\alpha, \beta)}([a, b])\big)
   \ \le\ \mathrm{Leb}\big(\mathcal B([a, b])\big)
   \ \le\ 4\,\delta^{-2\alpha} A_V([a, b])\,A_H([a, b]) + 128\,\delta^{1 + \alpha - \beta}
   \ \le\ \delta^{2 - 2\alpha} + 128\,\delta^{1 + \alpha - \beta}.
   \tag{15.6}
   $$
   *For $(\alpha, \beta) = (\frac25, \frac15)$ and $\delta \le \frac{1}{32}$, (15.6) yields $\mathrm{Leb}(\mathcal B([a, b])) \le 129\,\delta^{6/5}$, leaving only **Regime 2B** (ultra-delayed tiny-scale resets with $r(t_0) \le \delta^{7/5}$ and $\max_{[t_0, \max(t_1^*, t_2^*)]} d_{\infty, \varepsilon} \le \delta^{6/5}$). Consequently, letting $m_{\mathrm{sh}}^{\mathrm{macro}}(u, v)$ count all completed resets $r < m_{\mathrm{sh}}(u, v)$ with either $\ell_r \ge \frac{1}{64}$, $r_r > (4\ell_r)^{7/5}$, or $\max_{[\tau_r, \tau_{r+1}]} d_{\infty, \varepsilon}(X_t u, X_t v) > (4\ell_r)^{6/5}$, every smooth pure $S_V + S_H$ flow (arbitrary $m_{\mathrm{sw}} = \infty$) satisfies unconditionally*
   $$
   \iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}^{\mathrm{macro}}(u, v)\,d\mu(u, v) \ \le\ 4100\,A.
   \tag{15.7}
   $$

*Proof.*
**Part 1.** Differentiating $\widetilde X_t(u) = X_t(u) - c(t)$ gives $\partial_t\widetilde X_t(u) = (0, \hat g_V(t, \widetilde X_{t, 1} u))$ on $T_V$ and $(\hat g_H(t, \widetilde X_{t, 2} u), 0)$ on $T_H$, where $\hat g_V(t, x) := g_V(t, x + c_1(t)) - \bar g_V(t)$ and $\hat g_H(t, y) := g_H(t, y + c_2(t)) - \bar g_H(t)$. Thus $T_V, T_H, A_V, A_H$ and all pair differences $\widetilde X_t(u) - \widetilde X_t(v) = X_t(u) - X_t(v)$ are unchanged. For any $f \in C^1(\mathbb T)$ and any two points $p, q \in \mathbb T$, the two complementary arcs $\gamma_+, \gamma_-$ joining $p$ to $q$ partition $\mathbb T$, so $2|f(p) - f(q)| \le \int_{\gamma_+}|f'| + \int_{\gamma_-}|f'| = \|f'\|_{L^1(\mathbb T)}$, giving $|f(p) - f(q)| \le \frac12\|f'\|_{L^1(\mathbb T)}$. Since $\int_{\mathbb T}\hat g_V(t) = 0$, $\hat g_V(t, \cdot)$ attains $0$ at some $x_0 \in \mathbb T$, whence $\|\hat g_V(t)\|_\infty \le \frac12\|g'_V(t)\|_{L^1}$ and symmetrically $\|\hat g_H(t)\|_\infty \le \frac12\|g'_H(t)\|_{L^1}$. Integrating over $[a, b]$ yields (15.3). For any completed reset $r < m_{\mathrm{sh}}(u, v)$, $2 r_r = \Delta_1(A_{r, 1}) \le \frac12$ gives $r_r \in [\varepsilon, \frac14]$, and the two-arc inequality yields
$$
r_r \ \le\ \Delta_1(A_{r, 1}) - \Delta_1(\tau_r)
\ \le\ \int_{[\tau_r, A_{r, 1}]\cap T_H} |g_H(t, X_{t, 2} v) - g_H(t, X_{t, 2} u)|\,dt
\ \le\ \frac12 A_H([\tau_r, A_{r, 1}])
\ \le\ \frac12 A_H([\tau_r, \tau_{r+1}]),
$$
and symmetrically $r_r \le \frac12 A_V([\tau_r, \tau_{r+1}])$, proving (15.4).

**Part 2.** If $A = 0$, $X_t \equiv \mathrm{id}$ and $m_{\mathrm{sh}} \equiv 0$, so (15.5) holds. Assume $A > 0$, and let $C(t) := A([0, t])$, which is continuous and nondecreasing from $C(0) = 0$ to $C(1) = A$. For each $(u, v)$, the cost-intervals $[C(\tau_r), C(\tau_{r+1})) \subset [0, A]$ ($0 \le r < m_{\mathrm{sh}}(u, v)$) are pairwise disjoint of lengths $\ell_r \ge 4 r_r \ge 4\varepsilon > 0$. Partition the completed resets into three disjoint classes:
- *Class I ($\ell_r \ge \frac{1}{64}$):* empty if $A < \frac{1}{64}$, and of cardinality $\le \lfloor 64 A \rfloor \le 64 A$ for every $(u, v)$ when $A \ge \frac{1}{64}$. Since $\mu(\mathbb T^2\times\mathbb T^2) \le \mathrm{Leb}(\mathbb T^2) = 1$, integrating gives $\le 64 A\cdot\mathbf 1_{\{A \ge 1/64\}}$.
- *Class II ($0 < A \le \frac{1}{32}$ and $\ell_r \ge \frac{A}{4}$):* disjointness in $[0, A]$ limits each $(u, v)$ to at most $4$ such resets, and having $\ge 1$ puts $(u, v) \in \mathcal D([0, 1])$, contributing $\le 4\,\mu(\mathcal D([0, 1])) \le 4\,\phi(A)\cdot\mathbf 1_{\{0 < A \le 1/32\}}$.
- *Class III (all remaining resets):* every reset not in Classes I–II satisfies $\ell_r < \frac{1}{64}$ and (if $A \le \frac{1}{32}$) $\ell_r < \frac{A}{4}$. Letting $j \in \mathbb Z$ be the unique integer with $2^{-j-1} \le \ell_r < 2^{-j}$ and $h_j := 2^{-j}$, we have $j \ge 6$ and $2 h_j < A$ (if $A > \frac{1}{32}$ then $2 h_j \le \frac{1}{32} < A$; if $A \le \frac{1}{32}$ then $2^{-j-1} \le \ell_r < \frac{A}{4} \implies 2 h_j < A$).

Fix any $j \ge 6$ with $2 h_j < A$. Put $N_j := \lceil A / h_j \rceil - 1$; since $A / h_j > 2$, $N_j \ge 2$ and $N_j < A / h_j$. For $k = 0, \dots, N_j - 1$, define the time-window $I_{j, k} := [a_{j, k}, b_{j, k}] \subset [0, 1]$ by
$$
a_{j, k} := \inf\{t \in [0, 1] : C(t) = k h_j\}, \qquad
b_{j, k} := \sup\{t \in [0, 1] : C(t) = \min((k + 2) h_j, A)\}.
$$
By continuity of $C$, $A(I_{j, k}) = C(b_{j, k}) - C(a_{j, k}) = \min((k+2) h_j, A) - k h_j \le 2 h_j \le \frac{1}{32}$. For any reset $[\tau_r, \tau_{r+1}]$ with $2^{-j-1} \le \ell_r < h_j$, choose $k := \min(\lfloor C(\tau_r)/h_j\rfloor, N_j - 1) \in \{0, \dots, N_j - 1\}$. Then $C(\tau_r) \ge k h_j = C(a_{j, k})$ forces $\tau_r \ge a_{j, k}$ (by the $\inf$ definition), and $C(\tau_{r+1}) \le \min((k+2) h_j, A) = C(b_{j, k})$ (for $k = \lfloor C(\tau_r)/h_j\rfloor$, $C(\tau_{r+1}) < (k+1)h_j + h_j$; for $k = N_j - 1$, $(k+2)h_j = (\lceil A/h_j\rceil + 1)h_j > A \ge C(\tau_{r+1})$) forces $\tau_{r+1} \le b_{j, k}$ (by the $\sup$ definition). Hence $[\tau_r, \tau_{r+1}] \subset I_{j, k}$, putting $(u, v) \in \mathcal D(I_{j, k})$. Inside each $I_{j, k}$, at most $\lfloor \frac{A(I_{j, k})}{h_j / 2} \rfloor \le 4$ pairwise disjoint resets of cost-length $\ge \frac12 h_j$ can fit. Integrating over $\mu$ and summing over $k = 0, \dots, N_j - 1$ and $j$ yields $\le \sum_{j \ge 6,\, h_j < A/2} 4 N_j\,\phi(2 h_j) \le 4 A \sum_{j \ge 6,\, 2^{-j} < A/2} \frac{\phi(2\cdot 2^{-j})}{2^{-j}}$, proving (15.5). When $\phi(\delta) \le C\delta(\log(e/\delta))^{-2}$, the Class II term is $\le 4 C A$ and the Class III sum is $\le 4 A \cdot 2 C \sum_{m=5}^\infty (1 + m\ln 2)^{-2} < 8.4 C A$, giving $\le (64 + 9 C) A$ (in fact Class II only triggers for $A \le \frac{1}{32}$, where Class I $= 0$, while for $A > \frac{1}{32}$ Class II $= 0$, so the constant is strictly $\le (64 + 8.4 C) A$).

**Part 3.** Rescaling time $[a, b] \to [0, 1]$ and passing to the zero-mean frame (Part 1), assume $[a, b] = [0, 1]$, $A = A_V + A_H = \delta \in (0, 2^{-1/(\alpha - \beta)}]$ (note $\delta \le 2^{-1/(\alpha - \beta)} < 2^{-2} = \frac14$ since $\alpha - \beta < \frac12$), and $X_t = \widetilde X_t$. Let $(u, v) \in \mathcal D_{\mathrm{mac}}^{(\alpha, \beta)}([0, 1])$ with first-hitting triple $(t_0, t_1^*, t_2^*)$ and $r := r(t_0)$. By (15.4), $r \le \frac14\delta$.

*Regime 1 ($r > \delta^{1+\alpha}$).* For every $t \in [t_0, 1]$, (15.3) on the disjoint intervals $[0, t_0]$ and $[t_0, t]$ yields
$$
d_{\mathbb T}(X_{t, 1} u, u_1) \ \le\ \frac12 A_H \ \le\ \frac{\delta}{2},
\qquad
d_{\mathbb T}(X_{t, 1} v, u_1) \ \le\ d_{\mathbb T}(X_{t, 1} v, X_{t_0, 1} v) + \Delta_1(t_0) + d_{\mathbb T}(X_{t_0, 1} u, u_1) \ \le\ \frac12 A_H([t_0, t]) + r + \frac12 A_H([0, t_0]) \ \le\ \frac34\delta.
$$
Since $\delta < \frac14$, the open arc $I(u_1, \delta)$ of length $2\delta < \frac12$ contains both $X_{t, 1} u$ and $X_{t, 1} v$ as well as the entire shorter arc between them. Hence
$$
\delta^{1+\alpha} \ <\ r \ \le\ \Delta_2(t_2^*) - \Delta_2(t_0) \ \le\ \int_{[t_0, t_2^*]\cap T_V} \int_{I(u_1, \delta)} |g'_V(t, x)|\,dx\,dt \ \le\ 2\delta\,\widetilde F_V(u_1),
$$
where $\widetilde F_V(x) := \frac{1}{2\delta}\int_{I(x, \delta)}\int_{T_V}|g'_V(t, s)|\,dt\,ds$ has $\|\widetilde F_V\|_{L^1(\mathbb T)} = A_V$ by Tonelli. Symmetrically $\widetilde F_H(u_2) > \frac12\delta^\alpha$, where $\|\widetilde F_H\|_{L^1(\mathbb T)} = A_H$. Thus $u \in E_V \times E_H$, where $E_V := \{\widetilde F_V > \frac12\delta^\alpha\}$ and $E_H := \{\widetilde F_H > \frac12\delta^\alpha\}$ are Borel subsets of $\mathbb T$. By Markov's inequality,
$$
\mathrm{Leb}(E_V \times E_H) \ =\ |E_V|\cdot|E_H| \ \le\ (2\delta^{-\alpha} A_V)(2\delta^{-\alpha} A_H) \ =\ 4\,\delta^{-2\alpha} A_V A_H \ \le\ \delta^{2 - 2\alpha}.
$$

*Regime 2A ($r \le \delta^{1+\alpha}$ and $\max_{t \in [t_0, \max(t_1^*, t_2^*)]} d_{\infty, \varepsilon}(X_t u, X_t v) > \delta^{1+\beta}$).* Suppose first that $t_1^* \le t_2^*$. Then $\varepsilon \le r \le \delta^{1+\alpha} < \delta^{1+\beta}$, and by definition of $t_2^*$, $\max_{t \in [t_0, t_2^*]} \Delta_2(t) \le 2 r \le 2\delta^{1+\alpha} \le \delta^{1+\beta}$ (using $2\delta^{\alpha - \beta} \le 1$). Therefore $\Delta_1^* := \max_{t \in [t_0, t_2^*]} \Delta_1(t) > \delta^{1+\beta}$; pick $s_* \in [t_0, t_2^*]$ attaining $\Delta_1(s_*) = \Delta_1^*$. Let $q, p \in \mathbb Z$ be the unique integers with $2^{-q-1} \le r < 2^{-q}$ and $2^{-p-1} < \Delta_1^* \le 2^{-p}$. Then:
- $2^{-q} \le 2 r \le 2\delta^{1+\alpha}$ and $2^p < \delta^{-(1+\beta)}$;
- $r \le \delta^{1+\alpha} \le \frac12\delta^{1+\beta} < \frac12\Delta_1^*$, so $\Delta_1(s_*) - \Delta_1(t_0) \ge \Delta_1^* - r > \frac12\Delta_1^* > 2^{-p-2}$;
- for all $t \in [t_0, s_*] \subset [t_0, t_2^*]$, $\Delta_2(t) \le 2 r < 2\cdot 2^{-q} \le 4\delta^{1+\alpha} < \frac12$.

Hence $u$ belongs to the open Borel set $B_{p, q}^{(1)} := \{u \in \mathbb T^2 : F_{H, q}(u) > 2^{-p-2}\}$, where
$$
F_{H, q}(u) \ :=\ \int_{T_H}\int_{I(X_{t, 2} u,\, 2\cdot 2^{-q})} |g'_H(t, y)|\,dy\,dt.
$$
By area preservation of $X_t$, Tonelli, and Markov's inequality, $\int_{\mathbb T^2} F_{H, q}(u)\,du = 4\cdot 2^{-q} A_H$, so $\mathrm{Leb}(B_{p, q}^{(1)}) \le 16\cdot 2^p \cdot 2^{-q} A_H$. Symmetrically, when $t_2^* < t_1^*$, $u$ belongs to $B_{p, q}^{(2)} := \{u \in \mathbb T^2 : F_{V, q}(u) > 2^{-p-2}\}$ with $\mathrm{Leb}(B_{p, q}^{(2)}) \le 16\cdot 2^p \cdot 2^{-q} A_V$. Summing the two independent geometric series over all $p \in \mathbb Z$ with $2^p < \delta^{-(1+\beta)}$ ($\sum 2^p < 2\delta^{-(1+\beta)}$) and all $q \in \mathbb Z$ with $2^{-q} \le 2\delta^{1+\alpha}$ ($\sum 2^{-q} \le 4\delta^{1+\alpha}$) yields
$$
\mathrm{Leb}\!\left(\bigcup_{2^p < \delta^{-(1+\beta)}} \bigcup_{2^{-q} \le 2\delta^{1+\alpha}} \big(B_{p, q}^{(1)} \cup B_{p, q}^{(2)}\big)\right)
\ \le\ 16\,(A_H + A_V)\cdot\big(2\delta^{-(1+\beta)}\big)\cdot\big(4\delta^{1+\alpha}\big)
\ =\ 128\,\delta^{1 + \alpha - \beta}.
$$
Setting $\mathcal B([a, b]) := (E_V \times E_H) \cup \bigcup_{p, q} (B_{p, q}^{(1)} \cup B_{p, q}^{(2)})$ and using $\mu_1 \le \mathrm{Leb}$ proves (15.6).

Finally, for $(\alpha, \beta) = (\frac25, \frac15)$ ($\delta_0 = \frac{1}{32}$), any Class II reset ($\ell_r \ge \frac{A}{4}$, $A \le \frac{1}{32}$) counted by $m_{\mathrm{sh}}^{\mathrm{macro}}$ satisfies $4\ell_r \ge A$, so $(u, v) \in \mathcal D_{\mathrm{mac}}^{(2/5, 1/5)}([0, 1])$; and any Class III reset ($\ell_r \in [2^{-j-1}, 2^{-j})$, $j \ge 6$, $2^{-j} < A/2$) counted by $m_{\mathrm{sh}}^{\mathrm{macro}}$ is covered by a window $I_{j, k}$ of cost $\delta_{j, k} \le 2\cdot 2^{-j} \le 4\ell_r$, so $(u, v) \in \mathcal D_{\mathrm{mac}}^{(2/5, 1/5)}(I_{j, k})$ (with $(\tau_r, A_{r, 1}, A_{r, 2})$ as its first-hitting triple). Applying the Class I–III summation of Part 2 with $\phi(\delta) = 129\,\delta^{6/5}$ yields
$$
\iint m_{\mathrm{sh}}^{\mathrm{macro}}\,d\mu
\ \le\ 64\,A + 4\cdot 129\,A\cdot\mathbf 1_{\{A \le 1/32\}} \cdot 2^{-1} + 4 A \sum_{j=6}^\infty 129\cdot 2^{6/5}\cdot 2^{-j/5}
\ \le\ \left(64 + \frac{516}{1 - 2^{-1/5}}\right) A
\ <\ 4051\,A \ <\ 4100\,A. \qquad \square
$$

---

### 15.2 Four Structural Reductions for Regime 2B and Linearized `(TOY-2B)` [PROVED — 2026-11-27 00:57 EST]

To attack Regime 2B, define for every smooth pure $S_V + S_H$ flow (15.1) and $u \in \mathbb T^2$ the cumulative Lagrangian shear integrals and single-point maximal envelopes:
$$
U(t, u) \ :=\ \int_{[0, t]\cap T_V} |g'_V(\tau, X_{\tau, 1} u)|\,d\tau,
\qquad
W(t, u) \ :=\ \int_{[0, t]\cap T_H} |g'_H(\tau, X_{\tau, 2} u)|\,d\tau,
\qquad
\mathcal I_V(u) := U(1, u),\quad \mathcal I_H(u) := W(1, u),
\tag{15.8}
$$
$$
\mathcal M_V^{\mathrm{sup}}(u) \ :=\ \sup_{0 < \rho \le 1/2}\int_{T_V}\frac{1}{2\rho}\int_{I(X_{t, 1} u,\, \rho)} |g'_V(t, x)|\,dx\,dt,
\qquad
\mathcal M_H^{\mathrm{sup}}(u) \ :=\ \sup_{0 < \rho \le 1/2}\int_{T_H}\frac{1}{2\rho}\int_{I(X_{t, 2} u,\, \rho)} |g'_H(t, y)|\,dy\,dt.
\tag{15.9}
$$
(For $\rho = \frac12$, $I(z, \frac12) := \mathbb T$ has length $1 = 2\rho$; taking $\sup$ over $\rho \in \mathbb Q \cap (0, \frac12]$ shows $\mathcal M_V^{\mathrm{sup}}, \mathcal M_H^{\mathrm{sup}}$ are lower semicontinuous, hence Borel.) Notice that $\mathcal M_V^{\mathrm{sup}}(u) \ge \mathcal I_V(u)$ and $\mathcal M_H^{\mathrm{sup}}(u) \ge \mathcal I_H(u)$ pointwise (by letting $\rho \to 0^+$), so the linearized subproblem `(TOY-2B)` — proving $|\{u \in \mathbb T^2 : \mathcal I_V(u)\,\mathcal I_H(u) \ge \frac{1}{16}\}| \le C\delta(\log(e/\delta))^{-2}$ — is the exact $\rho \to 0^+$ limit of the single-point envelope `(SINGLE-POINT-Q0)` below.

**Theorem 15.2 (Four Exact Reductions for Regime 2B and `(TOY-2B)`).** *Let $b$ be a smooth pure $S_V + S_H$ flow (15.1) of cost $A = A_V + A_H$.*

1. *(Universal single-point envelope and full `(Q0-Quad)` for $m_{\mathrm{sw}} \le 3$)* *For arbitrary $m_{\mathrm{sw}} = \infty$ and every $\varepsilon \in (0, \frac{1}{16})$,*
   $$
   \mathcal D([0, 1]) \ \subset\ \Big\{(u, v) \in \mathbb T^2\times\mathbb T^2 : \mathcal M_V^{\mathrm{sup}}(u)\,\mathcal M_H^{\mathrm{sup}}(u) \ge \frac{1}{16}\Big\}.
   \tag{15.10}
   $$
   *Consequently, any bound $\mathrm{Leb}(\{\mathcal M_V^{\mathrm{sup}}\,\mathcal M_H^{\mathrm{sup}} \ge \frac{1}{16}\}) \le C\delta(\log(e/\delta))^{-2}$ (independent of $m_{\mathrm{sw}}$) implies full `(Q0)` via Theorem 15.1(2). Whenever $b$ has at most $3$ alternating directional blocks ($V_1, H_1, V_2$ or $H_1, V_1, H_2$, each block arbitrary time-dependent pure shear),*
   $$
   \mu(\mathcal D([0, 1])) \ \le\ \mathrm{Leb}\Big(\Big\{\mathcal M_V^{\mathrm{sup}}\,\mathcal M_H^{\mathrm{sup}} \ge \frac{1}{16}\Big\}\Big) \ \le\ 128\,A_V A_H\Big(2 + \log^+\frac{1}{128 A_V A_H}\Big).
   \tag{15.11}
   $$
2. *(Exact divergence identity and sharp constant-$1$ product-measure bound for $m_{\mathrm{sw}} \le 3$)* *Let $\Phi = H\circ V$, $V_2\circ H_1\circ V_1$, or $H_2\circ V_1\circ H_1$ be a smooth $2$- or $3$-step pure $S_V + S_H$ diffeomorphism of $\mathbb T^2$, and let $\nu_\Phi := (\Phi_1, \mathrm{pr}_2)_\#\mathrm{Leb}$. Then*
   $$
   \|\nu_\Phi - \mathrm{Leb}\|_{\mathrm{TV}(\mathbb T^2)} \ \le\ \sum_{t_V < t_H} A_{V_i} A_{H_j} \ \le\ A_V A_H,
   \tag{15.12}
   $$
   *where the sum runs over directional pairs with $V_i$ preceding $H_j$. For $\Phi = H\circ V$ with $\|g'_V\|_\infty\|g'_H\|_\infty < 1$, (15.12) is an **exact equality**: $\|\nu_{H\circ V} - \mathrm{Leb}\|_{L^1(\mathbb T^2)} = A_V A_H$.*
3. *(Stopping-time no-folding Jacobian theorem and exact fold-set reduction for ALL $m_{\mathrm{sw}} = \infty$)* *Define the stopping time $\tau(u) := \inf\{t \in [0, 1] : U(t, u)\,W(t, u) \ge \frac{1}{16}\}$ ($\inf\emptyset := +\infty$), the open unstopped sets $\Omega_{t, s} := \{u \in \mathbb T^2 : \tau(u) > \max(t, s)\}$, the two-time cross maps $\Psi_{t, s}(u) := (X_{t, 1}(u), X_{s, 2}(u))$, and the **$90^\circ$-crossing fold set***
   $$
   \mathcal M_{\mathrm{fold}} \ :=\ \big\{u \in \mathbb T^2 : \exists\, t, s \in [0, \tau(u)\wedge 1),\; \exists\, v \in \Omega_{t, s}\setminus\{u\} \text{ with } \Psi_{t, s}(u) = \Psi_{t, s}(v)\big\}.
   \tag{15.13}
   $$
   *Then for **every** smooth sign-changing pure $S_V + S_H$ flow (15.1) ($m_{\mathrm{sw}} = \infty$):*
   - *(a) Writing $D X_r(u) = \begin{pmatrix} a(r, u) & b(r, u) \\ c(r, u) & d(r, u) \end{pmatrix}$, for every $u \in \mathbb T^2$ and all $t, s \in [0, \tau(u)\wedge 1]$,*
     $$
     |a(t, u) - 1| \le \frac{1}{15}, \quad |d(s, u) - 1| \le \frac{1}{15}, \quad |b(t, u)| \le \frac{16}{15} W(t, u), \quad |c(s, u)| \le \frac{16}{15} U(s, u),
     \tag{15.14}
     $$
     *and therefore $\det D\Psi_{t, s}(u) = a(t, u) d(s, u) - b(t, u) c(s, u) \in [\frac{4}{5},\; \frac{272}{225}]$.*
   - *(b) $\mathcal M_{\mathrm{fold}}$ is an $F_\sigma$ (hence Borel) subset of $\mathbb T^2$, and*
     $$
     \Big|\Big\{u \in \mathbb T^2 : \mathcal I_V(u)\,\mathcal I_H(u) \ge \frac{1}{16}\Big\}\Big|
     \ \le\ |\mathcal M_{\mathrm{fold}}| + 20\,A_V A_H.
     \tag{15.15}
     $$
   - *(c) Every $u \in \mathcal M_{\mathrm{fold}}$ (with witness $t, s, v$) satisfies $d_{\mathbb T}(u_1, v_1) \le A_H$, $d_{\mathbb T}(u_2, v_2) \le A_V$, and $\mathcal M_V^{\mathrm{sup}}(u)\,\mathcal M_H^{\mathrm{sup}}(u) \ge \frac14$. If $A_V, A_H < \frac14$ and the shortest segment $\gamma$ joining lifts $\tilde u, \tilde v$ stays inside $\Omega_{t, s}$, then there exist $u_1^*, u_2^* \in \gamma$ with $W(t, u_1^*)\,U(s, u_2^*) \ge \frac{49}{64}$.*
   - *(d) (Monotone diagnostic benchmark on $\mathbb R^2$) For any smooth bounded monotone pure $S_V + S_H$ flow on $\mathbb R^2$ ($g'_V \ge 0, g'_H \ge 0$, arbitrary $m_{\mathrm{sw}} = \infty$, $A_V, A_H < \infty$), $\mathcal M_{\mathrm{fold}} = \emptyset$ and*
     $$
     \iint_{\mathbb R^2} \mathcal I_V(u)\,\mathcal I_H(u)\,du \ \le\ \iint_{\mathbb R^2}\big[(a(1, u) - 1) + (d(1, u) - 1)\big]\,du \ \le\ A_V A_H.
     \tag{15.16}
     $$
     *(This isolates non-monotone folding $\mathcal M_{\mathrm{fold}}$ as the sole obstruction to `(TOY-2B)` in (15.15); it does not prove `(TOY-2B)` on sign-changing flows on $\mathbb T^2$.)*
4. *(Exact dyadic cost-time binary-tree reduction to `(CONE-L2)` and sharp constant-$1$ 1D cone theorem)* *Let $\{I_{d, k}\}_{d \ge 0,\, 0 \le k < 2^d}$ be the recursive bisection of $[0, 1]$ by cost-time $C(t) = A([0, t])$ ($A(I_{d, k}) = 2^{-d} A$), and put $\mathcal C(I_L, I_R) := \int_{\mathbb T^2} \min(U_{I_L}, 1)\min(W_{I_R}, 1)\,du$ where $U_I(u) := \int_{I\cap T_V}|g'_V(t, X_{t, 1} u)|\,dt$ and $W_I(u) := \int_{I\cap T_H}|g'_H(t, X_{t, 2} u)|\,dt$. Define the disjoint frequency cones $\mathcal K_H := \{k \in \mathbb Z^2\setminus\{0\} : |k_2| > |k_1|\}$ and $\mathcal K_V := \{k \in \mathbb Z^2\setminus\{0\} : |k_1| \ge |k_2|\}$. Then:*
   - *(a) For every smooth pure $S_V + S_H$ flow (15.1),*
     $$
     \int_{\mathbb T^2} \min(\mathcal I_V, 1)\,\min(\mathcal I_H, 1)\,du
     \ \le\ \sum_{d=0}^\infty \sum_{k=0}^{2^d - 1} \Big(\mathcal C(I_{d+1, 2k}, I_{d+1, 2k+1}) + \mathcal C(I_{d+1, 2k+1}, I_{d+1, 2k})\Big),
     \tag{15.17}
     $$
     *and at each midpoint $t_m$ separating $I_L$ and $I_R$ of cost $\ell = 2^{-d-1} A$, setting $f := \min(U_{I_L}\circ X_{t_m}^{-1}, 1)$ and $h := \min(W_{I_R}\circ X_{t_m}^{-1}, 1)$,*
     $$
     \mathcal C(I_L, I_R) \ \le\ \ell^2 + \sqrt{\ell}\,\big(\|P_{\mathcal K_H} f\|_{L^2(\mathbb T^2)} + \|P_{\mathcal K_V} h\|_{L^2(\mathbb T^2)}\big).
     \tag{15.18}
     $$
     *In particular, if every smooth pure $S_V + S_H$ flow of cost $\ell \in (0, 1]$ satisfies the symmetric cone bound **`(CONE-L2)`**: $\|P_{\widetilde{\mathcal K}_H}(\min(\mathcal I_V\circ X_1^{-1}, 1))\|_{L^2} \le C_*\,\ell^{1/2+\theta}$ for the closed horizontal cone $\widetilde{\mathcal K}_H := \{k \in \mathbb Z^2\setminus\{0\} : |k_2| \ge |k_1|\}$ (so swapping $V \leftrightarrow H$ yields the same bound for $P_{\mathcal K_V}$ applied to $\min(\mathcal I_H\circ X_1^{-1}, 1)$) for some $C_*, \theta > 0$ (independent of $m_{\mathrm{sw}}$), then $\int_{\mathbb T^2}\min(\mathcal I_V, 1)\min(\mathcal I_H, 1)\,du \le A^2 + \frac{2 C_*}{2^\theta - 1}\,A^{1+\theta}$ for all $A \le 1$, proving `(TOY-2B)`.*
   - *(b) (Sharp constant-$1$ 1D oscillatory-phase cone theorem) For any $v \in L^2(\mathbb T)$ and any single smooth horizontal shear $H(x, y) = (x + g_H(y), y)$ with $c_H := \|g'_H\|_{L^1(\mathbb T)}$,*
     $$
     \mathcal Q(v\circ H^{-1}) \ :=\ \sum_{k \in \mathbb Z^2\setminus\{0\}} \frac{k_2^2}{k_1^2 + k_2^2}\,|\widehat{v\circ H^{-1}}(k)|^2 \ \le\ c_H\,\|v\|_{L^2(\mathbb T)}^2,
     \qquad
     \|P_{\mathcal K_H}(v\circ H^{-1})\|_{L^2(\mathbb T^2)}^2 \ \le\ 2\,c_H\,\|v\|_{L^2(\mathbb T)}^2.
     \tag{15.19}
     $$

*Proof.*
**Part 1.** Let $(u, v) \in \mathcal D([0, 1])$ with first-hitting triple $(t_0, t_1^*, t_2^*)$ and $r := r(t_0) \in [\varepsilon, \frac14]$. Assume WLOG $t_1^* \le t_2^*$, put $\rho_2 := 2 r \in (0, \frac12]$, and put $\rho_1 := \max_{t \in [t_0, t_2^*]} \Delta_1(t) \in [2 r, \frac12]$, attained at $s_* \in [t_0, t_2^*]$. On $[t_0, s_*] \subset [t_0, t_2^*]$, $\Delta_2(t) \le 2 r = \rho_2$ while $\Delta_1(s_*) - \Delta_1(t_0) \ge \rho_1 - r \ge \frac12\rho_1$, so $\frac12\rho_1 \le \int_{[t_0, s_*]\cap T_H}\int_{I(X_{t, 2} u, \rho_2)}|g'_H(t, y)|\,dy\,dt \le 2\rho_2\,\mathcal M_H^{\mathrm{sup}}(u)$. On $[t_0, t_2^*]$, $\Delta_1(t) \le \rho_1$ while $\Delta_2(t_2^*) - \Delta_2(t_0) \ge 2 r - r = \frac12\rho_2$, so $\frac12\rho_2 \le \int_{[t_0, t_2^*]\cap T_V}\int_{I(X_{t, 1} u, \rho_1)}|g'_V(t, x)|\,dx\,dt \le 2\rho_1\,\mathcal M_V^{\mathrm{sup}}(u)$. Multiplying cancels $\rho_1, \rho_2$ and gives $\mathcal M_V^{\mathrm{sup}}(u)\,\mathcal M_H^{\mathrm{sup}}(u) \ge \frac{1}{16}$, proving (15.10).

For $m_{\mathrm{sw}} \le 3$, assume WLOG the blocks are $V_1$ on $[0, t_a]$, $H_1$ on $[t_a, t_b]$, $V_2$ on $[t_b, 1]$, and put $F_{V_1}(x) := \int_0^{t_a}|g'_V(t, x)|\,dt$, $F_{H_1}(y) := \int_{t_a}^{t_b}|g'_H(t, y)|\,dt$, $F_{V_2}(x) := \int_{t_b}^1|g'_V(t, x)|\,dt$. Since $X_{t, 1}(u) \equiv u_1$ on $[0, t_a]$, $X_{t, 2}(u) \equiv w_2 := X_{t_a, 2}(u)$ on $[t_a, t_b]$, and $X_{t, 1}(u) \equiv z_1 := X_{t_b, 1}(u)$ on $[t_b, 1]$, we have $\mathcal M_H^{\mathrm{sup}}(u) = (M_{\mathbb T} F_{H_1})(w_2)$ and $\mathcal M_V^{\mathrm{sup}}(u) \le (M_{\mathbb T} F_{V_1})(u_1) + (M_{\mathbb T} F_{V_2})(z_1)$, where $M_{\mathbb T} f(x) := \sup_{0 < \rho \le 1/2}\frac{1}{2\rho}\int_{I(x, \rho)}|f|$. Both $u \mapsto (u_1, w_2) = X_{t_a}(u)$ and $u \mapsto (z_1, w_2) = X_{t_b}(u)$ preserve Lebesgue measure on $\mathbb T^2$. On $\mathbb T$, any minimal finite cover of a compact subset by proper open arcs has pointwise multiplicity $\le 2$ (among three arcs containing $p$, the ones extending furthest clockwise and counterclockwise from $p$ cover the third), giving $|\{M_{\mathbb T} f > \lambda\}| \le \frac{2}{\lambda}\|f\|_{L^1(\mathbb T)}$ for all $\lambda > 0$ (trivially true when $\lambda \le \|f\|_1$). For any two nonnegative functions $f(x), h(y)$ on $\mathbb T$ with $|\{f > \lambda\}| \le C_1/\lambda$ and $|\{h > \lambda\}| \le C_2/\lambda$, Fubini gives (with $B := C_1 C_2/\gamma$)
$$
|\{(x, y) : f(x) h(y) \ge \gamma\}| \ \le\ \int_{\mathbb T} \min\!\Big(1, \frac{C_2}{\gamma} f(x)\Big)\,dx \ =\ \int_0^1 \Big|\Big\{\frac{C_2}{\gamma} f > t\Big\}\Big|\,dt \ \le\ \int_0^1 \min\!\Big(1, \frac{B}{t}\Big)\,dt \ \le\ B\Big(1 + \log^+\frac{1}{B}\Big).
$$
Splitting $\{\mathcal M_V^{\mathrm{sup}}\,\mathcal M_H^{\mathrm{sup}} \ge \frac{1}{16}\}$ into $\{(M_{\mathbb T} F_{V_1})(u_1)(M_{\mathbb T} F_{H_1})(w_2) \ge \frac{1}{32}\} \cup \{(M_{\mathbb T} F_{V_2})(z_1)(M_{\mathbb T} F_{H_1})(w_2) \ge \frac{1}{32}\}$ gives $B_i = 128 A_{V_i} A_{H_1}$ ($i = 1, 2$) with $B := B_1 + B_2 = 128 A_V A_H$. If $B \ge 1$, the union has measure $\le 1 < B(2 + \log^+(1/B))$; if $B < 1$, concavity of $t\mapsto t\log(1/t)$ on $[0, 1]$ gives $B_1(1 + \log\frac{1}{B_1}) + B_2(1 + \log\frac{1}{B_2}) \le B(1 + \log\frac{2}{B}) \le B(2 + \log\frac{1}{B})$, proving (15.11).

**Part 2.** For $\Phi = H\circ V$, changing variables $(x, w) := (x, y + g_V(x))$ (area-preserving) gives $\int_{\mathbb T^2} F\,d\nu_\Phi = \iint_{\mathbb T^2} F(x + g_H(w), w - g_V(x))\,dx\,dw$ for every $F \in C^\infty(\mathbb T^2)$. For $s \in [0, 1]$, put $u(s) := x + s g_H(w)$, $v(s) := w - s g_V(x)$, $\Psi_s(x, w) := (u(s), v(s))$, and $J(s) := \det D\Psi_s = 1 + s^2 g'_V(x) g'_H(w)$. Direct differentiation verifies the exact pointwise divergence identity
$$
\frac{\partial}{\partial s}\big[F(u(s), v(s))\,J(s)\big]
\ =\ \partial_x\Big[F(u(s), v(s))\big(g_H(w) + s g_V(x) g'_H(w)\big)\Big]
- \partial_w\Big[F(u(s), v(s))\big(g_V(x) - s g_H(w) g'_V(x)\big)\Big].
\tag{15.20}
$$
Integrating over $(x, w) \in \mathbb T^2$ kills both spatial derivatives by periodicity, so $\iint_{\mathbb T^2} F(u(1), v(1))(1 + g'_V g'_H)\,dx\,dw = \iint_{\mathbb T^2} F(x, w)\,dx\,dw$. Rearranging yields
$$
\left|\int_{\mathbb T^2} F\,d\nu_\Phi - \int_{\mathbb T^2} F\,d\mathrm{Leb}\right|
\ =\ \left|\iint_{\mathbb T^2} F(u(1), v(1))\,g'_V(x) g'_H(w)\,dx\,dw\right|
\ \le\ \|F\|_\infty\,A_V A_H,
$$
proving $\|\nu_{H\circ V} - \mathrm{Leb}\|_{\mathrm{TV}} \le A_V A_H$. For $\Phi = V_2\circ H_1\circ V_1$, $\Phi_1 = (H_1\circ V_1)_1$, so $\nu_\Phi = \nu_{H_1\circ V_1}$ ($\le A_{V_1} A_{H_1}$); for $\Phi = H_2\circ V_1\circ H_1$, substituting $(x', y) = H_1(x, y)$ (preserving $\mathrm{Leb}$ and $y$) gives $\nu_\Phi = \nu_{H_2\circ V_1}$ ($\le A_{V_1} A_{H_2}$). Finally, if $\|g'_V\|_\infty\|g'_H\|_\infty < 1$, then $J(s) > 0$ everywhere on $[0, 1]\times\mathbb T^2$, so $\Psi_s$ is a covering map of degree $\deg(\Psi_0) = 1$, hence a global diffeomorphism; changing variables $z = \Psi_1(x, w)$ gives $\frac{d\nu_\Phi}{d\mathrm{Leb}}(z) - 1 = \frac{-g'_V g'_H}{J(1)}\big|_{\Psi_1^{-1}(z)}$, whose $L^1(\mathbb T^2)$ norm equals $\iint |g'_V g'_H|\,dx\,dw = A_V A_H$.

**Part 3.**
*(a)* Fix $u \in \mathbb T^2$ and $r \le \tau(u)\wedge 1$, so $U(r, u)\,W(r, u) \le \frac{1}{16}$. Put $A^* := \sup_{\theta \in [0, r]}|a(\theta, u) - 1|$ and $D^* := \sup_{\theta \in [0, r]}|d(\theta, u) - 1|$. From the variational ODE ($\dot a = \mathbf 1_{T_H} g'_H c$, $\dot c = \mathbf 1_{T_V} g'_V a$, $(a, c)(0) = (1, 0)$), we have $|c(\theta, u)| \le (1 + A^*) U(\theta, u)$ for every $\theta \in [0, r]$, whence
$$
|a(\theta, u) - 1| \ \le\ (1 + A^*)\int_{[0, \theta]\cap T_H}|g'_H(\sigma, X_{\sigma, 2} u)|\,U(\sigma, u)\,d\sigma \ \le\ (1 + A^*)\,U(r, u)\,W(r, u) \ \le\ \frac{1}{16}(1 + A^*).
$$
Taking $\sup_{\theta \in [0, r]}$ gives $A^* \le \frac{1}{15}$, hence $|c(\theta, u)| \le \frac{16}{15} U(\theta, u)$. Symmetrically $D^* \le \frac{1}{15}$ and $|b(\theta, u)| \le \frac{16}{15} W(\theta, u)$. Thus for all $t, s \in [0, r]$, $a(t, u) d(s, u) \in [\frac{196}{225}, \frac{256}{225}]$ and $|b(t, u) c(s, u)| \le \frac{256}{225} W(t, u) U(s, u) \le \frac{16}{225}$, so $\det D\Psi_{t, s}(u) \in [\frac{180}{225}, \frac{272}{225}] = [\frac{4}{5}, \frac{272}{225}]$.

*(b)* Since $(u, t, s) \mapsto U(\max(t, s), u)\,W(\max(t, s), u)$ is continuous, the set $S := \{(u, v, t, s) \in \mathbb T^2\times\mathbb T^2\times [0, 1]^2 : u, v \in \Omega_{t, s},\; u \ne v,\; \Psi_{t, s}(u) = \Psi_{t, s}(v)\}$ is the intersection of an open set and a closed set in a compact metric space, hence $F_\sigma$ (a countable union of compact sets). Its continuous projection $\mathcal M_{\mathrm{fold}} = \operatorname{pr}_u(S)$ is therefore $F_\sigma$, hence Borel. Set $G := \mathbb T^2 \setminus \mathcal M_{\mathrm{fold}}$ and $E := \{u : \mathcal I_V(u)\,\mathcal I_H(u) \ge \frac{1}{16}\}$. For every $u \in E$, $\tau(u) \in (0, 1]$ and $U(\tau(u), u)\,W(\tau(u), u) = \frac{1}{16}$ by continuity. Removing the single point $\tau(u)$ from the $t, s$ integrals does not change their value, and for $(t, s) \in [0, \tau(u)\wedge 1)^2$ we have $u \in \Omega_{t, s}$. By Tonelli,
$$
\frac{1}{16}|E \cap G|
\ \le\ \int_G U(\tau(u)\wedge 1, u)\,W(\tau(u)\wedge 1, u)\,du
\ =\ \int_{T_V}\int_{T_H}\left(\int_{G \cap \Omega_{t, s}} |g'_V(t, \Psi_{t, s, 1}(u))|\,|g'_H(s, \Psi_{t, s, 2}(u))|\,du\right) ds\,dt.
$$
For every fixed $(t, s)$, $\Psi_{t, s}$ is injective on $G \cap \Omega_{t, s}$ (by definition of $\mathcal M_{\mathrm{fold}}$) with $\det D\Psi_{t, s} \ge \frac45$ everywhere on $\Omega_{t, s}$ by (a). By the smooth area formula, the inner integral is $\le \frac54\int_{\mathbb T^2}|g'_V(t, x)|\,|g'_H(s, y)|\,dx\,dy = \frac54\|g'_V(t)\|_{L^1}\|g'_H(s)\|_{L^1}$. Integrating over $(t, s) \in T_V \times T_H$ yields $\frac{1}{16}|E \cap G| \le \frac54 A_V A_H$, i.e. $|E \cap G| \le 20 A_V A_H$, proving (15.15).

*(c)* Let $u \in \mathcal M_{\mathrm{fold}}$ with witness $t, s < \tau(u)\wedge 1$ and $v \in \Omega_{t, s}\setminus\{u\}$. In the zero-mean frame (15.3), $d_{\mathbb T}(u_1, v_1) \le d_{\mathbb T}(u_1, \widetilde X_{t, 1} u) + d_{\mathbb T}(\widetilde X_{t, 1} v, v_1) \le A_H$, and symmetrically $d_{\mathbb T}(u_2, v_2) \le A_V$. Put $T := \max(t, s)$, $\rho_1 := \max_{r \in [0, T]} \Delta_1(r) \le \frac12$, and $\rho_2 := \max_{r \in [0, T]} \Delta_2(r) \le \frac12$. Note $\rho_1 > 0$ (if $\rho_1 = 0$, then $X_{r, 1}(u) = X_{r, 1}(v)$ on $[0, T]$, so vertical shears shift $u_2, v_2$ identically on $[0, s]$, forcing $u_2 = v_2$ from $X_{s, 2}(u) = X_{s, 2}(v)$, contradicting $u \ne v$) and symmetrically $\rho_2 > 0$. Since $\Delta_1(t) = 0$ and $\Delta_1$ reaches $\rho_1$ on $[0, T]$ while $\Delta_2 \le \rho_2$, $\rho_1 \le 2\rho_2\,\mathcal M_H^{\mathrm{sup}}(u)$; symmetrically $\rho_2 \le 2\rho_1\,\mathcal M_V^{\mathrm{sup}}(u)$; multiplying gives $\mathcal M_V^{\mathrm{sup}}(u)\,\mathcal M_H^{\mathrm{sup}}(u) \ge \frac14$. If $A_V, A_H < \frac14$, lifts $\tilde u, \tilde v \in \mathbb R^2$ with $|\tilde u_1 - \tilde v_1| \le A_H < \frac14$ and $|\tilde u_2 - \tilde v_2| \le A_V < \frac14$ satisfy $|\widetilde X_{t, 1}(\tilde u) - \widetilde X_{t, 1}(\tilde v)| \le 2 A_H < \frac12$, forcing exact equality $\widetilde X_{t, 1}(\tilde u) = \widetilde X_{t, 1}(\tilde v)$ and $\widetilde X_{s, 2}(\tilde u) = \widetilde X_{s, 2}(\tilde v)$ in $\mathbb R$. If the connecting segment $\gamma$ stays in $\Omega_{t, s}$, Rolle's theorem gives $u_1^*, u_2^* \in \gamma$ with $a(t, u_1^*)(\tilde v_1 - \tilde u_1) + b(t, u_1^*)(\tilde v_2 - \tilde u_2) = 0$ and $c(s, u_2^*)(\tilde v_1 - \tilde u_1) + d(s, u_2^*)(\tilde v_2 - \tilde u_2) = 0$. Since $a(t, u_1^*), d(s, u_2^*) \ge \frac{14}{15} > 0$, both $\tilde v_1 - \tilde u_1$ and $\tilde v_2 - \tilde u_2$ are nonzero; multiplying and applying (15.14) yields $\frac{196}{225} \le a(t, u_1^*) d(s, u_2^*) = |b(t, u_1^*) c(s, u_2^*)| \le \frac{256}{225} W(t, u_1^*) U(s, u_2^*)$, i.e. $W(t, u_1^*) U(s, u_2^*) \ge \frac{49}{64}$.

*(d)* On $\mathbb R^2$ with $g'_V \ge 0, g'_H \ge 0$, if $X_{t, 1}(u) = X_{t, 1}(v)$ with $u \ne v$ and (WLOG) $t \le s$, then $X_{t, 2}(u) \ne X_{t, 2}(v)$, say $X_{t, 2}(u) > X_{t, 2}(v)$; since every monotone shear preserves $\{x \ge x' \text{ and } y > y'\}$, $X_{s, 2}(u) > X_{s, 2}(v)$, so $\mathcal M_{\mathrm{fold}} = \emptyset$. Shifting by constants, assume $g_V(t, -\infty) = g_H(s, -\infty) = 0$, so $0 \le g_V(t, x) \le \|g'_V(t)\|_{L^1}$ and $0 \le g_H(s, y) \le \|g'_H(s)\|_{L^1}$. By the variational ODE, $a(t, u) \ge 1$ and $d(t, u) \ge 1$ everywhere, hence $c(s, u) = \int_{[0, s]\cap T_V} g'_V\,a \ge U(s, u)$ and $b(t, u) \ge W(t, u)$, giving pointwise
$$
\mathcal I_V(u)\,\mathcal I_H(u)
\ =\ \int_{T_H} g'_H(s, X_{s, 2} u)\,U(s, u)\,ds + \int_{T_V} g'_V(t, X_{t, 1} u)\,W(t, u)\,dt
\ \le\ (a(1, u) - 1) + (d(1, u) - 1).
$$
For fixed $u_2 \in \mathbb R$ and all $u_1 \in \mathbb R$, $u_2 \le X_{s, 2}(u_1, u_2) \le u_2 + A_V([0, s])$. Integrating $a(1, u) - 1 = \partial_{u_1}(X_{1, 1}(u) - u_1) \ge 0$ over $u_1 \in \mathbb R$ by FTC and using monotonicity of $g_H(s, \cdot)$ gives
$$
\int_{\mathbb R} (a(1, u) - 1)\,du_1 \ \le\ \int_{T_H}\big[g_H(s, u_2 + A_V([0, s])) - g_H(s, u_2)\big]\,ds \ =\ \int_{T_H}\int_{u_2}^{u_2 + A_V([0, s])} g'_H(s, y)\,dy\,ds.
$$
Integrating over $u_2 \in \mathbb R$ yields $\iint_{\mathbb R^2}(a(1, u) - 1)\,du \le \int_{T_H} A_V([0, s])\|g'_H(s)\|_{L^1}\,ds$. Symmetrically $\iint_{\mathbb R^2}(d(1, u) - 1)\,du \le \int_{T_V} A_H([0, t])\|g'_V(t)\|_{L^1}\,dt$. Summing gives $\int_{T_H} A_V([0, s])\,dA_H(s) + \int_{T_V} A_H([0, t])\,dA_V(t) = A_V A_H$, proving (15.16).

**Part 4.**
*(a)* For any partition $I = I_L \sqcup I_R$, $\min(a + b, 1) \le \min(a, 1) + \min(b, 1)$ gives $\min(U_I, 1)\min(W_I, 1) \le \min(U_{I_L}, 1)\min(W_{I_L}, 1) + \min(U_{I_R}, 1)\min(W_{I_R}, 1) + \min(U_{I_L}, 1)\min(W_{I_R}, 1) + \min(U_{I_R}, 1)\min(W_{I_L}, 1)$. Iterating to depth $D$, the leaf sum is bounded by $\int_{\mathbb T^2} U_{[0, 1]}(u)\,\max_{k < 2^D} W_{I_{D, k}}(u)\,du$. Because $b$ is piecewise smooth, $M_b := \sup_{t, y}|g'_H(t, y)| < \infty$; for any $\eta > 0$, putting $S_\eta := \{t : 0 < \|D_x b(t)\|_{L^1} < \eta\}$ (so $|S_\eta| \to 0$ as $\eta \to 0^+$), every leaf has $W_{I_{D, k}}(u) \le M_b(|S_\eta| + 2^{-D} A/\eta) \to 0$ uniformly as $D \to \infty$ then $\eta \to 0^+$, yielding (15.17). At midpoint $t_m$, area preservation of $X_{t_m}$ gives $\mathcal C(I_L, I_R) = \int_{\mathbb T^2} f h$, with $0 \le f, h \le 1$, $\int f \le \ell$, $\int h \le \ell$, hence $\|f\|_{L^2}, \|h\|_{L^2} \le \sqrt{\ell}$. Splitting $\mathbb Z^2 = \{0\} \sqcup \mathcal K_H \sqcup \mathcal K_V$ in Plancherel's identity yields (15.18). Under `(CONE-L2)` (noting time-reversal $Y_\tau := X_{b - \tau(b - t_m)}\circ X_b^{-1}$ on $I_R$ puts $h = \min(\mathcal I_H^{(Y)}\circ Y_1^{-1}, 1)$ in the identical form with $V \leftrightarrow H$), each level-$d$ interval contributes $2(\ell_d^2 + 2 C_*\ell_d^{1+\theta})$ with $\ell_d = 2^{-d-1} A$, summing to $A^2\sum_{d=0}^\infty 2^{-d-1} + 2 C_* A^{1+\theta}\sum_{d=0}^\infty 2^{-(d+1)\theta} = A^2 + \frac{2 C_*}{2^\theta - 1} A^{1+\theta}$.

*(b)* Writing $w(x, y) := v(x - g_H(y))$ gives $\hat w(k_1, k_2) = \hat v(k_1)\widehat{\Phi_{k_1}}(k_2)$ where $\Phi_{k_1}(y) := e^{-2\pi i k_1 g_H(y)}$ ($\widehat{\Phi_0}(k_2) = 0$ for $k_2 \ne 0$). For fixed $k_1 \ne 0$ and $a := |k_1| \ge 1$, the Poisson/exponential kernel $K_a(h) := \pi a\,e^{-2\pi a |h|}$ on $\mathbb R$ has $\int_{\mathbb R} K_a(h)\,e^{-2\pi i\xi h}\,dh = \frac{a^2}{a^2 + \xi^2}$ and $\int_{\mathbb R} K_a(h)\,dh = 1$. Using $|\Phi_{k_1}| \equiv 1$ and $1 - \operatorname{Re}(z\bar w) = \frac12|z - w|^2$, Parseval yields
$$
S(k_1) \ :=\ \sum_{k_2 \in \mathbb Z} \frac{k_2^2}{a^2 + k_2^2}\,|\widehat{\Phi_{k_1}}(k_2)|^2
\ =\ \frac12\int_{-\infty}^\infty K_a(h)\int_{\mathbb T} |\Phi_{k_1}(y + h) - \Phi_{k_1}(y)|^2\,dy\,dh.
$$
Since $|e^{i\theta} - 1|^2 = 4\sin^2(\theta/2) \le 2|\theta|$ for all $\theta \in \mathbb R$ and $\int_{\mathbb T}|g_H(y + h) - g_H(y)|\,dy \le |h|\,\|g'_H\|_{L^1} = c_H|h|$, we obtain
$$
S(k_1) \ \le\ \frac12\int_{-\infty}^\infty (\pi a\,e^{-2\pi a|h|})\,(4\pi a\,c_H|h|)\,dh
\ =\ 4\pi^2 a^2 c_H\int_0^\infty h\,e^{-2\pi a h}\,dh \ =\ c_H.
$$
Summing $|\hat v(k_1)|^2 S(k_1)$ over $k_1 \ne 0$ gives $\mathcal Q(w) \le c_H\|v\|_{L^2}^2$, and $\frac{k_2^2}{k_1^2 + k_2^2} > \frac12$ on $\mathcal K_H$ gives $\|P_{\mathcal K_H} w\|_{L^2}^2 \le 2\mathcal Q(w) \le 2 c_H\|v\|_{L^2}^2$. $\square$

---

### 15.3 Four Smooth Multi-Step Obstructions to Naive Routes for Regime 2B and `(Q0)` [PROVED — 2026-11-27 00:57 EST]

Every proof attempt for multi-step Regime 2B must avoid four exact $C^\infty$ traps that separate $m_{\mathrm{sw}} = 1$ from $m_{\mathrm{sw}} \ge 2$ and single-shell bounds from all-scales `(Q0)`.

**Theorem 15.3 (Four $C^\infty$ Multi-Step Obstructions).**

1. *(Primal-comb $L^2$ cone saturation — kills $L^2$-only proofs of `(CONE-L2)` ignoring $\|f\|_\infty \le 1$)* *For every integer $N \ge 4$, there exists a $2$-step $C^\infty$ pure $S_V + S_H$ flow $\Phi = V\circ H$ of total cost $A \le \frac{2}{N}$ and a function $v \in L^2(\mathbb T)$ with $\|v\|_{L^2(\mathbb T)} = 1$ such that*
   $$
   \|P_{\mathcal K_H}(v\circ\Phi^{-1})\|_{L^2(\mathbb T^2)}^2 \ \ge\ \frac{1}{49},
   \qquad
   \mathcal Q(v\circ\Phi^{-1}) \ \ge\ \frac{1}{98}.
   \tag{15.21}
   $$
   *(Contrast with the single-step bound $\mathcal Q(v\circ H^{-1}) \le c_H\|v\|_2^2$ of Theorem 15.2(4b).)*
2. *(Diagonal-filament vertical-projection blowup — kills $L^\infty$-projection bounds on binary-tree cross terms)* *For every integer $M \ge 8$, there exists a $2$-step $C^\infty$ pure $S_V + S_H$ flow $X_1 = H\circ V$ of total cost $A \le \frac{4}{M}$ such that*
   $$
   \int_{\mathbb T} \sup_{z_2 \in \mathbb T} \min\!\big(\mathcal I_V(X_1^{-1}(z_1, z_2)),\, 1\big)\,dz_1 \ \ge\ \frac{15}{16}.
   \tag{15.22}
   $$
3. *(4-branch $C^\infty$ horseshoe Jacobian blowup — proves why stopping time $\tau(u)$ in Theorem 15.2(3) is indispensable)* *For every $\delta \in (0, \frac12)$ and every integer $K \ge 1$, there exists a $2 K$-step $C^\infty$ pure $S_V + S_H$ flow $(H\circ V)^K$ of total cost $A \le \delta$, supported in $[-\frac13\alpha, \frac43\alpha]^2$ with $\alpha := \frac{\delta}{20 K}$, such that for every $y_0 \in [0, \alpha]$, $x_0 \mapsto X_{1, 1}(x_0, y_0)$ has $4^K$ disjoint affine full-crossing subintervals on $[0, \alpha]$ and*
   $$
   \int_{[0, \alpha]^2} |a(1, u) - 1|\,du \ \ge\ \frac{4^K - 1}{400\,K^2}\,\delta^2 \ \xrightarrow{K\to\infty}\ \infty.
   \tag{15.23}
   $$
4. *(Smooth cat-map factor-$R$ reset barrier — kills single-shell summation even for factor-$R$ resets)* *For every $R \ge 4$, let $K := \lceil \frac{\log(2 R)}{2\log\phi} \rceil$ ($\phi := \frac{1 + \sqrt{5}}{2}$). There exists a $2 K$-step $C^\infty$ pure $S_V + S_H$ flow $\Phi = (H\circ V)^K$ of total cost $A < 4 K \le \frac{2\log(2 R)}{\log\phi} + 4$ and a Borel set $\widetilde{\mathcal G}_K \subset \mathbb T^2$ with $|\widetilde{\mathcal G}_K| \ge \frac34$ such that for **every** scale $r_0 \in [2\varepsilon,\; \frac{1}{64 K\phi^{2 K}}]$ and every $u \in \widetilde{\mathcal G}_K$, the pair $(u, u + r_0 e_+)$ (with $e_+ := \frac{(\phi, 1)}{\sqrt{1 + \phi^2}}$) completes a full 2D factor-$R$ reset ($\Delta_1(1) \ge R\,r(0)$ and $\Delta_2(1) \ge R\,r(0)$). Consequently, any single-shell bound $\mu(E_q^{(R)}) \le C_{\mathrm{shell}}(R)\,A$ must satisfy $C_{\mathrm{shell}}(R) \ge \frac{3}{16 K} \gtrsim \frac{1}{\log R}$, whose sum over $\sim \frac{L}{\log R}$ shells is $\gtrsim \frac{L}{(\log R)^2} \gg 1$.*

*Proof.* Throughout, let $\phi_\eta \in C_c^\infty(-\eta, \eta)$ be a fixed symmetric nonnegative $C^\infty$ bump with $\int \phi_\eta = 1$. Recall two elementary facts: convolution $g = g_{\mathrm{PL}} * \phi_\eta$ of a piecewise-linear periodic function satisfies $\operatorname{TV}(g) \le \operatorname{TV}(g_{\mathrm{PL}})$ and agrees **identically** with $g_{\mathrm{PL}}$ at every point of distance $\ge \eta$ from the corners of $g_{\mathrm{PL}}$.

**Part 1.** Put $S := N$, $w := N^{-2}$, $h := N^{-1}$, $M := 64 N^3$ (so $M w = 64 N \in \mathbb Z$), and $k_2 := M / S = 64 N^2 = \frac{64}{w}$. Let $g_V \in C^\infty(\mathbb T)$ agree identically with $+S x$ on $[0, \frac14 w]$ and return smoothly to $0$ outside $[-\frac14 w, \frac12 w]$ with $\operatorname{TV}(g_V) \le \frac{1}{N}$ (possible since $S\cdot\frac14 w = \frac{1}{4 N}$). Let $g_{H, \mathrm{PL}}$ be the $h$-periodic triangle wave on $\mathbb T$ equal to $-\frac{r}{S}$ on $r \in [0, \frac12 h]$ and $-\frac{h - r}{S}$ on $r \in [\frac12 h, h]$ ($\operatorname{TV}(g_{H, \mathrm{PL}}) = N\cdot w = \frac{1}{N}$), and set $g_H := g_{H, \mathrm{PL}} * \phi_{\eta'}$ with $\eta' := \frac{h}{1024}$. Then $\Phi = V\circ H$ has total cost $A \le \frac{2}{N}$, and $(\Phi^{-1})_1(x, y) = x - g_H(y - g_V(x))$. Set $v(x_1) := \sqrt{\frac{8}{w}}\,\mathbf 1_{[w/4, w/2]}(x_1)\,\cos(2\pi M x_1)$ ($\|v\|_{L^2(\mathbb T)}^2 = 1$ since $\frac14 M w = 16 N \in \mathbb Z$), and define the test function $\phi(x, y) := \chi(x)\,\cos(2\pi k_2 y)$ with $\chi(x) := \sin^2(\frac{4\pi x}{w})\,\mathbf 1_{[0, w/4]}(x)$. Direct integration gives $\int_0^{w/4}\chi = \frac{w}{8}$, $\|\chi\|_{L^2}^2 = \frac{3 w}{32}$, $\|\chi'\|_{L^2}^2 = \frac{2\pi^2}{w}$, and $\|\phi\|_{L^2} = \frac{\sqrt{3 w}}{8}$. Since every mode of $P_{\mathcal K_V}\phi$ has $|k_1| \ge k_2 = \frac{64}{w}$, Plancherel yields
$$
\frac{\|P_{\mathcal K_V}\phi\|_{L^2}^2}{\|\phi\|_{L^2}^2}
\ \le\ \frac{\|\chi'\|_{L^2}^2}{(2\pi k_2)^2\|\chi\|_{L^2}^2}
\ =\ \frac{2\pi^2/w}{(128\pi/w)^2 (3 w/32)} \ =\ \frac{1}{768} \ <\ (0.0361)^2.
$$
Fix $x \in [0, \frac14 w]$ and put $r := (y - S x) \bmod h \in [0, h)$. Away from the $4\eta'$-wide corner strips per period (total $y$-measure $4 N\eta' = \frac{1}{256}$, contributing $\le \frac{1}{256}\sqrt{\frac{8}{w}}\cdot\frac{w}{8} = \frac{1}{256}\sqrt{\frac{w}{8}}$ to $|\langle v\circ\Phi^{-1}, \phi\rangle|$):
- *Rising half $r \in [\eta', \frac12 h - \eta']$:* $(\Phi^{-1})_1(x, y) = x + \frac{r}{S} = \frac{y}{S} \pmod w$, so $\cos(2\pi M(\Phi^{-1})_1) = \cos(2\pi k_2 y)$, and $(\Phi^{-1})_1 \in [\frac14 w, \frac12 w]$ on one $y$-interval per period of length $\ge \frac14 h - 2\eta'$. Using $\int_a^b\cos^2(2\pi k_2 y)\,dy \ge \frac{b - a}{2} - \frac{1}{4\pi k_2}$, the $N$ periods contribute $\ge (\frac18 - \frac{1}{1024} - \frac{1}{256\pi N})\sqrt{\frac{w}{8}} > 0.1235\sqrt{\frac{w}{8}}$.
- *Falling half $r \in [\frac12 h + \eta', h - \eta']$:* $(\Phi^{-1})_1(x, y) = 2 x - \frac{y}{S} \pmod w$, so $\cos(2\pi M(\Phi^{-1})_1)\cos(2\pi k_2 y) = \frac12\cos(4\pi M x) + \frac12\cos(4\pi M x - 4\pi k_2 y)$, active on one $y$-interval per period of length $L_-(x)$ with $|L_-(x) - \frac14 h| \le 2\eta'$. The $\frac18\cos(4\pi M x)$ main term integrates against $\chi(x) = \frac12 - \frac12\cos(\frac{8\pi x}{w})$ on $[0, \frac14 w]$ to **$0$** identically (since $2 M \cdot \frac{w}{4} = 32 N \ge 128 > 1$), leaving error $\le (\frac{1}{1024} + \frac{1}{256\pi N})\sqrt{\frac{w}{8}} < 0.0014\sqrt{\frac{w}{8}}$.

Combining all three regions gives $\langle v\circ\Phi^{-1}, \phi\rangle > 0.118\sqrt{\frac{w}{8}}$, so $\frac{\langle v\circ\Phi^{-1}, \phi\rangle}{\|\phi\|_{L^2}} > 0.118\sqrt{\frac{8}{3}} > 0.1926$. Testing against $\psi := P_{\mathcal K_H}\phi$ ($\|\psi\|_{L^2} \le \|\phi\|_{L^2}$) gives
$$
\|P_{\mathcal K_H}(v\circ\Phi^{-1})\|_{L^2} \ \ge\ \frac{\langle v\circ\Phi^{-1}, \phi\rangle - \|v\|_{L^2}\|P_{\mathcal K_V}\phi\|_{L^2}}{\|\phi\|_{L^2}} \ >\ 0.1926 - 0.0361 \ =\ 0.1565 \ >\ \frac{1}{7},
$$
squaring to (15.21) (and $\mathcal Q \ge \frac12\|P_{\mathcal K_H}\|_2^2 \ge \frac{1}{98}$).

**Part 2.** Put $w := M^{-2}$. Let $g_{V, \mathrm{PL}}$ be the $\frac{1}{M}$-periodic function equal to $x$ on $[0, w]$, $2 w - x$ on $[w, 2 w]$, and $0$ on $[2 w, \frac{1}{M}]$ ($\operatorname{TV}(g_{V, \mathrm{PL}}) = M\cdot 2 w = \frac{2}{M}$), and set $g_V := g_{V, \mathrm{PL}} * \phi_{w/8} \in C^\infty(\mathbb T)$; then $A_V \le \frac{2}{M}$ and $g'_V(x) = +1$ identically whenever $x \bmod \frac{1}{M} \in [\frac18 w, \frac78 w]$. Let $g_{H, \mathrm{PL}}(y) := \frac{2}{M} y$ on $[0, \frac12]$ and $\frac{2}{M}(1 - y)$ on $[\frac12, 1]$ ($\operatorname{TV}(g_{H, \mathrm{PL}}) = \frac{2}{M}$), and set $g_H := g_{H, \mathrm{PL}} * \phi_{1/64} \in C^\infty(\mathbb T)$; then $A_H \le \frac{2}{M}$ (total cost $\le \frac{4}{M}$) and $g_H([\frac{1}{64}, \frac{31}{64}]) = [\frac{1}{32 M}, \frac{31}{32 M}]$. For $X_1 = H\circ V$, $\mathcal I_V(X_1^{-1}(z_1, z_2)) = |g'_V(z_1 - g_H(z_2))|$. Whenever $\alpha := z_1 \bmod \frac{1}{M}$ lies in $[\frac{1}{32 M} + \frac12 w,\; \frac{31}{32 M} + \frac12 w]$ (length $\frac{15}{16 M}$ in each of the $M$ periods, total measure $\frac{15}{16}$), there exists $z_2 \in [\frac{1}{64}, \frac{31}{64}]$ with $g_H(z_2) = \alpha - \frac12 w$, hence $(z_1 - g_H(z_2)) \bmod \frac{1}{M} = \frac12 w \in [\frac18 w, \frac78 w]$ and $\min(\mathcal I_V(X_1^{-1}(z)), 1) = 1$, proving (15.22).

**Part 3.** Let $\alpha := \frac{\delta}{20 K} < \frac{1}{40}$ and $\eta := \frac{\alpha}{64}$. Define the piecewise-linear function $g_{\mathrm{PL}}$ supported on $[-\frac14\alpha, \alpha]$ linearly interpolating $(-\frac14\alpha, 0) \to (0, -\frac54\alpha) \to (\frac14\alpha, +\frac54\alpha) \to (\frac12\alpha, -\frac54\alpha) \to (\frac34\alpha, +\frac54\alpha) \to (\alpha, 0)$ ($\operatorname{TV}(g_{\mathrm{PL}}) = 10\alpha$), and set $g := g_{\mathrm{PL}} * \phi_\eta \in C^\infty(\mathbb T)$. Then $\operatorname{supp}(g) \subset [-\frac13\alpha, \frac43\alpha]$, $\operatorname{TV}(g) \le 10\alpha$, so $K$ rounds of $H\circ V$ ($g_V = g_H = g$) have total cost $A \le 20 K\alpha = \delta$. On both rising intervals $I_1 := [\eta, \frac14\alpha - \eta]$ and $I_2 := [\frac12\alpha + \eta, \frac34\alpha - \eta]$, $g$ agrees identically with $g_{\mathrm{PL}}$: $g'(z) = +10$ identically, and $g$ increases affinely from $-\frac{35}{32}\alpha$ to $+\frac{35}{32}\alpha$. Fix any $y_0 \in [0, \alpha]$. By induction on $r = 0, \dots, K$, we claim there are $4^r$ pairwise disjoint subintervals $J \subset [0, \alpha]$ on each of which $(X_{r, 1}(\cdot, y_0), X_{r, 2}(\cdot, y_0))$ is affine with $a_r > 0$, $c_r \ge 0$, $X_{r, 1}(J, y_0) = [0, \alpha]$, and $X_{r, 2}(J, y_0) \subset [0, \alpha]$. The base $r = 0$ is $J = [0, \alpha]$. Given a level-$r$ interval $J$, the preimages of $I_1, I_2$ under $X_{r, 1}(\cdot, y_0)$ are $2$ disjoint subintervals $J^{(i)} \subset J$; on each $J^{(i)}$, after $V$, $Y(x) := X_{r, 2}(x, y_0) + g(X_{r, 1}(x, y_0))$ is affine with slope $c_r + 10 a_r > 0$, starting at $\le \alpha - \frac{35}{32}\alpha < 0$ and ending at $\ge \frac{35}{32}\alpha > \alpha$, so $Y$ crosses both $I_1, I_2$ on disjoint subintervals $J^{(i, j)} \subset J^{(i)}$. On each of the $4$ intervals $J^{(i, j)}$, after $H$, $X_{r+1, 1}(x, y_0) = X_{r, 1}(x, y_0) + g(Y(x))$ is affine with slope $a_{r+1} = 101 a_r + 10 c_r > 0$, starting at $\le \alpha - \frac{35}{32}\alpha < 0$ and ending at $\ge \frac{35}{32}\alpha > \alpha$. Restricting $J^{(i, j)}$ to $\{X_{r+1, 1} \in [0, \alpha]\}$ keeps $X_{r+1, 2} = Y \in I_j \subset [0, \alpha]$, closing the induction. At $r = K$, integrating $a(1, (x_0, y_0)) - 1$ over the $4^K$ disjoint subintervals (where $a > 1$ and $\int_J a\,dx_0 = \alpha$) gives $\int_0^\alpha |a(1, (x_0, y_0)) - 1|\,dx_0 \ge 4^K\alpha - \alpha$, and integrating over $y_0 \in [0, \alpha]$ yields $(4^K - 1)\alpha^2 = \frac{4^K - 1}{400 K^2}\delta^2$.

**Part 4.** Put $\eta := \frac{1}{32 K}$ and let $g \in C^\infty(\mathbb T)$ equal $z - \frac12$ identically on $[\eta, 1 - \eta]$ and return smoothly and monotonically from $+\frac12 - \eta$ to $-\frac12 + \eta$ across $[-\eta, \eta]$. Then $\operatorname{TV}(g) = 2(1 - 2\eta) < 2$, so $\Phi := (H\circ V)^K$ (with $g_V = g_H = g$) has cost $A = 4 K(1 - 2\eta) < 4 K$. Let $\widetilde{\mathcal G}_K \subset \mathbb T^2$ be the set of points $u$ whose coordinate $x_k$ before each of the $K$ vertical steps and $y_k$ before each of the $K$ horizontal steps avoids the strip $[-2\eta, 2\eta] \pmod 1$ of measure $4\eta$. By area preservation of $V$ and $H$ and a union bound over the $2 K$ steps, $|\widetilde{\mathcal G}_K| \ge 1 - 2 K\cdot 4\eta = \frac34$. For any $u \in \widetilde{\mathcal G}_K$ and $v := u + r_0 e_+$ with $r_0 \in [2\varepsilon, \frac{\eta}{2\phi^{2 K}}]$ (noting $\frac{\eta}{2\phi^{2 K}} = \frac{1}{64 K\phi^{2 K}}$), by induction on $k = 0, \dots, K$, the separation stays $\le \phi^{2 K} r_0 \le \frac{\eta}{2} < \eta$ throughout, so both trajectories remain inside $[\eta, 1 - \eta]$ at every step and experience the exact linear cat map $M = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ with $M e_+ = \phi^2 e_+$. Hence $X_1(v) - X_1(u) = \phi^{2 K} r_0 e_+$; since $\phi^{2 K} \ge 2 R$ and $r(0) = \frac{\phi}{\sqrt{1+\phi^2}} r_0$ (as $r_0 \ge 2\varepsilon$), we get $\Delta_1(1) \ge 2 R\,r(0) > R\,r(0)$ and $\Delta_2(1) = \phi^{-1}\Delta_1(1) \ge \frac{2}{\phi} R\,r(0) > R\,r(0)$. Taking $\mu_q$ supported on $\{(u, u + 2^{-q} e_+) : u \in \mathbb T^2\}$ gives $\mu_q(E_q^{(R)}) \ge \frac34$ while $A < 4 K$, forcing $C_{\mathrm{shell}}(R) \ge \frac{3}{16 K} \gtrsim \frac{1}{\log R}$. $\square$

---

### 15.4 Verification Suite & Multi-Step Empirical Diagnostics [NUMERICAL / HEURISTIC — 2026-11-27 00:57 EST]

#### 1. Reproducible Verification (`scripts/verify_sec15.c`) `[NUMERICAL]`
Compiled with `clang -O2 -Wall -Wextra -Werror -lm` (`0` warnings, `TOTAL VIOLATIONS: 0`):
- **Test 1 (Theorem 15.1):** Across $5{,}000$ random cost partitions ($A \in [10^{-3.5}, 10^{1.5}]$), the 3-class partition covered every reset with zero gaps, $\max\text{multiplicity} = 2 \le 4$ per window $I_{j, k}$, $\max\text{Class II} = 2 \le 4$; exact double geometric sums in Regime 2A satisfied $\max\text{ratio} = 0.905679 \le 1$ across $\delta \in [10^{-6}, \frac{1}{32}]$; macro-reset constant $= 4050.1 < 4100$.
- **Test 2 (Theorem 15.2):** Divergence identity (15.20) max error $= 9.02\times 10^{-16}$ across $1{,}000$ random points; stopping-time No-Folding check across $60{,}949$ $(t, s)$ pairs on $20$-step sign-changing flows gave $\max|a - 1| = 0.06233$, $\max|d - 1| = 0.06107$ ($\le \frac{1}{15} = 0.06667$), $\det D\Psi_{t, s} \in [0.93772, 1.06233] \subset [\frac{4}{5}, \frac{272}{225}]$; $16$-step monotone flows gave $\max\frac{\int[(a-1)+(d-1)]}{A_V A_H} = 0.9932$, $\max\frac{\int\mathcal I_V\mathcal I_H}{A_V A_H} = 0.9896$, $\max\frac{|\{\mathcal I_V\mathcal I_H \ge 1/4\}|}{4 A_V A_H} = 0.2146$; 1D Cone Theorem across $120$ multi-frequency shears gave $\max \mathcal Q/(c_H\|v\|_2^2) = 0.2447 \le 1$, $\max \|P_{\mathcal K_H}\|_2^2/(2 c_H\|v\|_2^2) = 0.0333 \le 1$.
- **Test 3 (Theorem 15.3):**
  - *3a (Primal comb, $M = 64 N^3$):* For $N \in \{4, 6, 8\}$ (cost $\le 0.50, 0.33, 0.25$), $\langle v\circ\Phi^{-1}, \phi\rangle/\|\phi\|_2 = 0.20412$ ($\approx \frac{1}{\sqrt{24}}$), $\|P_{\mathcal K_V}\phi\|_2/\|\phi\|_2 \le 0.03608$, yielding $\|P_{\mathcal K_H}(v\circ\Phi^{-1})\|_2^2 \ge 0.02824 > \frac{1}{49} = 0.02041$.
  - *3b (Diagonal filaments):* For $M \in \{8, 16, 32\}$ (cost $\le 0.50, 0.25, 0.125$), $\int\sup_{z_2}\min(\mathcal I_V\circ X_1^{-1}, 1)\,dz_1 \in \{1.00000, 0.98438, 0.95312\} \ge \frac{15}{16} = 0.93750$.
  - *3c ($C^\infty$ 4-branch horseshoe, $\delta = 0.2$):* For $K = 1, 2, 3, 4, 5$, exact tracking matched all $4^K \in \{4, 16, 64, 256, 1024\}$ affine full-crossing branches on the genuinely $C^\infty$ mollified flow (`bad = 0`), with $\sum a\,\Delta x/\alpha = 4^K$ to $5+$ digits and $\mathrm{LB}/\delta^2 = \frac{4^K - 1}{400 K^2} \in \{0.0075, 0.0094, 0.0175, 0.0398, 0.1023\}$ (reaching $26.21$ at $K = 10$).
  - *3d ($C^\infty$ smoothed-sawtooth cat map):* For $R \in \{8, 16, 32, 64\}$ ($K \in \{3, 4, 5, 6\}$, cost $\in \{11.75, 15.75, 19.75, 23.75\}$), Monte Carlo ($4{,}000$ samples) confirmed $|\widetilde{\mathcal G}_K| \in [0.7648, 0.7725]$ ($\ge 0.75$ theory), $100\%$ exact factor-$\ge R$ 2D resets on $\widetilde{\mathcal G}_K$, and $(|\widetilde{\mathcal G}_K|/\mathrm{cost})\log R \in [0.1342, 0.1367]$.
- **Test 4 (Multi-step empirical diagnostics, $N = 64$, $190$ random flows, $m_{\mathrm{sw}} \le 12$, $A \le 0.5$):**
  - $\max \|\nu_\Phi - \mathrm{Leb}\|_{L^1} / (\sum_{t_V < t_H} A_{V_i} A_{H_j}) = 1.0000$ (exact sharp constant $1$ even for $m_{\mathrm{sw}} \le 12$!);
  - $\max \|T_\Phi\|_{L^2_0 \to L^2_0} / \sqrt{A_V A_H} = 1.0000$;
  - $\max \int \min(\mathcal I_V, 1)\min(\mathcal I_H, 1)\,du / (A_V A_H) = 1.0000$;
  - $\max \|P_{\mathcal K_H}(\min(\mathcal I_V\circ X_1^{-1}, 1))\|_{L^2} / A = 0.2656$ (stronger than the $\ell^{1/2+\theta}$ required by `(CONE-L2)`!).

#### 2. Extended Exploratory Evidence & Exact Remaining Frontier for `(Q0)` `[NUMERICAL / HEURISTIC]`
Extended simulated-annealing experiments in `scratch/` (not in `scripts/`) across up to $m_{\mathrm{sw}} = 64$ steps and $\delta \in [0.01, 0.2]$ found zero counterexamples to `(Q0)`, Regime 2B, or any of the four stronger conjectures:
- **Single-point envelope `(SINGLE-POINT-Q0)`:** on $64$-step sweeping/spiking/random flows ($\delta \in \{0.1, 0.05, 0.02, 0.01\}$), $|\{\mathcal M_V^{\mathrm{sup}}\,\mathcal M_H^{\mathrm{sup}} \ge \frac{1}{16}\}| / (\delta^2(1 + \log(1/\delta))) \le 3.57$ (flat across a decade of $\delta$).
- **Causal TV conjecture `(CAUSAL-TV)`:** across $60{,}000+$ SA mutations up to $m_{\mathrm{sw}} = 32$, $\|\nu_\Phi - \mathrm{Leb}\|_{L^1} / \sum_{t_V < t_H} A_{V_i} A_{H_j} \le 1.0000$ — **yet** the $1$-step instantaneous increment $(\|\nu_{H\circ X} - \mathrm{Leb}\|_{L^1} - \|\nu_X - \mathrm{Leb}\|_{L^1}) / (A_V(X)\,c_H)$ reached $1.125$ on $6$-step SA, ruling out naive step-by-step induction.
- **Sharp remaining bottleneck for full `(Q0)`:** Theorem 15.1 reduces full `(Q0)` unconditionally to **Regime 2B** ($\mu(\mathcal D_{2B}) \le C\delta(\log(e/\delta))^{-2}$). For the linearized core `(TOY-2B)`, Theorem 15.2 gives two sharp, cleanly isolated targets:
  1. **Fold-set route:** prove $|\mathcal M_{\mathrm{fold}}| \le C\delta^{1+\theta}$ (note: on a $4$-step square-wave flow with $K$ jumps, fixed-time multiplicity of $\Psi_{t, s}$ inside $\Omega_{t, s}$ can reach $K \to \infty$ while $|\mathcal M_{\mathrm{fold}}| = \frac{\delta^2}{4 K} \ll \delta^2$, so the bound must estimate $|\mathcal M_{\mathrm{fold}}|$ directly rather than pointwise multiplicity);
  2. **Cone route:** prove `(CONE-L2)` ($\|P_{\mathcal K_H}(\min(\mathcal I_V\circ X_1^{-1}, 1))\|_{L^2} \le C\ell^{1/2+\theta}$), exploiting the $L^\infty \le 1$ truncation required to bypass Theorem 15.3(1).


---

## 16. Non-Folding Degree Barriers, Multiplicity-Free Pushforward Bounds, and Adaptive Comoving-Box Renormalization for All $m_{\mathrm{sw}} = \infty$ [PROVED / NUMERICAL — 2026-11-27 01:57 EST]

This section records three new rigorous advances on the zero-turn `(Q0)` problem for smooth pure $S_V + S_H$ flows with **arbitrary** switch count $m_{\mathrm{sw}} = \infty$, closing the nonlinear-to-linearized link for Regime 2B, upgrading pushforward and fold-set bounds (while settling the exact threshold of constant-$1$ `(CAUSAL-TV)` at $m_{\mathrm{sw}} = 4$), and eliminating **all** ultra-short resets $\ell_r \le L^{-2}$ unconditionally with zero $m_{\mathrm{sw}}$-dependence.

> **Scope note:** Section 16 does **not** yet prove full `(Q0)` without $L$-loss (nor `(S1)`, nor an $o(L/\log L)$ smooth counterexample). The remaining open window for full `(Q0)` is narrowed to cost-windows $\delta \in (L^{-2}, \frac{1}{32}]$ in the intersection of Regime 2B (Theorem 15.1) and high-drift Sub-regime 2D (`refs/neon-notes.md`, Theorem 14.1).

---

### 16.1 Brouwer-Degree 2D Non-Folding Rectangle Barrier & Sharp Single-Point Fold Barrier [PROVED — 2026-11-27 01:57 EST]

Theorem 15.2(3) isolated the linearized threshold $\{\mathcal I_V\mathcal I_H \ge \frac{1}{16}\}$ and the fold set $\mathcal M_{\mathrm{fold}}$; Referee Entry 19 (Item 67) noted that the link between nonlinear Regime 2B doubling $\mathcal D([0, 1])$ and the linearized event $\{\mathcal I_V\mathcal I_H \ge \frac{1}{16}\}$ was still heuristic. Theorem 16.1 establishes the exact nonlinear-to-linearized barrier unconditionally for ALL $m_{\mathrm{sw}} = \infty$ and sharpens the single-point fold barrier to constant $1$ with zero smallness hypothesis.

**Theorem 16.1 (Nonlinear Rectangle Barrier & Sharp Single-Point Fold Barrier, ALL $m_{\mathrm{sw}} = \infty$).** *Let $b(t, z) = \mathbf 1_{T_V}(t)(0, g_V(t, z_1)) + \mathbf 1_{T_H}(t)(g_H(t, z_2), 0)$ be any smooth pure $S_V + S_H$ flow on $[0, 1]\times\mathbb T^2$ with arbitrary $m_{\mathrm{sw}} = \infty$ switches, and for $0 \le t_0 \le T \le 1$ set*
$$
U_{[t_0, T]}(w) := \int_{[t_0, T]\cap T_V} |\partial_x g_V(t, X_{t, 1}(w))|\,dt,
\qquad
W_{[t_0, T]}(w) := \int_{[t_0, T]\cap T_H} |\partial_y g_H(t, X_{t, 2}(w))|\,dt.
$$

1. *(Brouwer-degree 2D doubling rectangle barrier)* *Suppose $(u, v) \in \mathcal D([0, 1])$ (Theorem 15.1): there exist $0 \le t_0 < t_1^*, t_2^* \le 1$ such that, with $r := d_{\infty, \varepsilon}(X_{t_0}(u), X_{t_0}(v))$ and $T := \max(t_1^*, t_2^*)$, we have $\Delta_1(t_1^*) \ge 2 r$ and $\Delta_2(t_2^*) \ge 2 r$. Let $R(t_0) \subset \mathbb T^2$ be the closed axis-aligned shortest-arc rectangle (possibly a degenerate line segment if $X_{t_0, 1}(u) = X_{t_0, 1}(v)$ or $X_{t_0, 2}(u) = X_{t_0, 2}(v)$) with opposite corners $X_{t_0}(u)$ and $X_{t_0}(v)$ and side lengths $w_i := d_{\mathbb T}(X_{t_0, i}(u), X_{t_0, i}(v)) \le r$. Then*
   $$
   R(t_0) \ \cap\ X_{t_0}\!\left(\Big\{w \in \mathbb T^2 : U_{[t_0, T]}(w)\,W_{[t_0, T]}(w) \ge \frac{1}{16}\Big\}\right) \ \ne\ \emptyset.
   \tag{16.1}
   $$
   *In particular, $R(t_0)$ intersects $X_{t_0}(\{\mathcal I_V\mathcal I_H \ge \frac{1}{16}\})$.*

2. *(Sharp constant-$1$ single-point fold barrier, zero smallness hypothesis)* *Suppose $u \ne v \in \mathbb T^2$ witness a fold at two times $0 \le t, s \le 1$ with $t \ne s$, i.e. $X_{t, 1}(u) = X_{t, 1}(v)$ and $X_{s, 2}(u) = X_{s, 2}(v)$. Let $[t_-, t_+] := [\min(t, s), \max(t, s)]$. Then there exists a **single** point $w_* \in \mathbb T^2$ lying on the common fiber $\{w : X_{t, 1}(w) = X_{t, 1}(u)\}$ (if $t < s$) or $\{w : X_{s, 2}(w) = X_{s, 2}(u)\}$ (if $s < t$) such that the corresponding diagonal Jacobian entry vanishes ($d_{t\to s}(X_t(w_*)) \le 0$ if $t < s$, or $a_{s\to t}(X_s(w_*)) \le 0$ if $s < t$) and*
   $$
   U_{[t_-, t_+]}(w_*)\,W_{[t_-, t_+]}(w_*) \ \ge\ 1.
   \tag{16.2}
   $$
   *The constant $1$ is sharp (attained by $V\circ H$ with $h' = -1$, $v' = 1$, giving $d = 1 + v' h' = 0$ and $U W = 1$).*

*Proof.*

**Part 1.** Since $\Delta_i(t_i^*) \le \frac12$ on $\mathbb T$, $\Delta_i(t_i^*) \ge 2 r$ forces $w_i \le r \le \frac14$, so the shortest lifted rectangle $R_0 \subset \mathbb R^2$ between lifts $\tilde p_0, \tilde q_0$ of $X_{t_0}(u), X_{t_0}(v)$ is uniquely defined (degenerate segment if $w_1 = 0$ or $w_2 = 0$). Assume for contradiction that (16.1) fails, i.e. $X_{t_0}^{-1}(z) \in \Omega_{t_0, T} := \{w : U_{[t_0, T]}(w)\,W_{[t_0, T]}(w) < \frac{1}{16}\}$ for **every** $z \in R_0$. Applying Theorem 15.2(3a) to the flow started at time $t_0$ on $[t_0, T]$, the Jacobian $D\widehat X_{t_0\to t}(z) = \begin{pmatrix} a_t & b_t \\ c_t & d_t \end{pmatrix}$ of the lifted flow satisfies, for every $z \in R_0$ and every $t \in [t_0, T]$,
$$
|a_t - 1| \le \frac{1}{15}, \qquad
|d_t - 1| \le \frac{1}{15}, \qquad
|b_t| \le \frac{16}{15}\,W_{[t_0, T]}(X_{t_0}^{-1} z), \qquad
|c_t| \le \frac{16}{15}\,U_{[t_0, T]}(X_{t_0}^{-1} z).
\tag{16.3}
$$
*Degenerate cases:* If $w_1 = 0$, then $R_0$ is a vertical segment of length $w_2 \le r$ and $\Delta_2(t_2^*) \le |\widehat X_{t_0\to t_2^*, 2}(\tilde q_0) - \widehat X_{t_0\to t_2^*, 2}(\tilde p_0)| \le \int_0^{w_2} |d_{t_2^*}|\,ds \le \frac{16}{15} w_2 \le \frac{16}{15} r < 2 r$, contradiction. Symmetrically, if $w_2 = 0$, then $\Delta_1(t_1^*) \le \frac{16}{15} w_1 \le \frac{16}{15} r < 2 r$, contradiction.

*Non-degenerate case ($0 < w_1, w_2 \le r$):* Translating and reflecting axes if necessary (which preserves (16.3)), assume $\tilde p_0 = (0, 0)$ and $\tilde q_0 = (w_1, w_2)$, so $R_0 = [0, w_1] \times [0, w_2]$. Define $\Phi = (\Phi_1, \Phi_2) : R_0 \to \mathbb R^2$ by
$$
\Phi_1(x, y) := \big(\widehat X_{t_0\to t_1^*, 1}(x, y) - \widehat X_{t_0\to t_1^*, 1}(0, 0)\big) - x,
\qquad
\Phi_2(x, y) := \big(\widehat X_{t_0\to t_2^*, 2}(x, y) - \widehat X_{t_0\to t_2^*, 2}(0, 0)\big) - y.
$$
Then $\Phi(0, 0) = (0, 0)$, and $D\Phi = \begin{pmatrix} a_{t_1^*} - 1 & b_{t_1^*} \\ c_{t_2^*} & d_{t_2^*} - 1 \end{pmatrix}$. By (16.3) and $U_{[t_0, T]} W_{[t_0, T]} < \frac{1}{16}$ everywhere on $R_0$,
$$
|\det D\Phi(x, y)| \ \le\ |a_{t_1^*} - 1|\,|d_{t_2^*} - 1| + |b_{t_1^*} c_{t_2^*}| \ <\ \frac{1}{225} + \left(\frac{16}{15}\right)^2 \frac{1}{16} \ =\ \frac{17}{225},
\tag{16.4}
$$
so the area formula gives $|\Phi(R_0)| \le \iint_{R_0} |\det D\Phi| < \frac{17}{225} w_1 w_2 \le \frac{17}{225} r^2$.

On the other hand, $A_1 := \Phi_1(w_1, w_2)$ satisfies $|A_1 + w_1| \ge \Delta_1(t_1^*) \ge 2 r$, so $|A_1| \ge 2 r - w_1 \ge r$, and similarly $|A_2| := |\Phi_2(w_1, w_2)| \ge r$. Replacing $\Phi_i$ by $\operatorname{sgn}(A_i)\Phi_i$ (preserving $|\det D\Phi|$ and $|\partial_x\Phi_1|, |\partial_y\Phi_2| \le \frac{1}{15}$), assume $A_1 \ge r$ and $A_2 \ge r$. Integrating $|\partial_x\Phi_1| \le \frac{1}{15}$ and $|\partial_y\Phi_2| \le \frac{1}{15}$ along the four edges of $\partial R_0$ gives:
- Bottom edge $(x, 0)$: $\Phi_1(x, 0) \le \frac{1}{15} w_1 \le \frac{1}{15} r$.
- Top edge $(x, w_2)$: $\Phi_1(x, w_2) \ge A_1 - \frac{1}{15} w_1 \ge \frac{14}{15} r$.
- Left edge $(0, y)$: $\Phi_2(0, y) \le \frac{1}{15} w_2 \le \frac{1}{15} r$.
- Right edge $(w_1, y)$: $\Phi_2(w_1, y) \ge A_2 - \frac{1}{15} w_2 \ge \frac{14}{15} r$.

Fix any target point $z = (z_1, z_2) \in U := (\frac{1}{15} r,\; \frac{14}{15} r)^2$. Consider the two straight-line homotopies on $R_0$ for $\lambda, \mu \in [0, 1]$:
$$
H_\lambda(x, y) := \big((1 - \lambda)\Phi_1(x, y) + \lambda\Phi_1(0, y),\;\; (1 - \lambda)\Phi_2(x, y) + \lambda\Phi_2(x, 0)\big),
$$
$$
K_\mu(x, y) := \left((1 - \mu)\Phi_1(0, y) + \mu\frac{r}{w_2} y,\;\; (1 - \mu)\Phi_2(x, 0) + \mu\frac{r}{w_1} x\right).
$$
On the bottom edge ($y = 0$), both $\Phi_1(x, 0)$ and $\Phi_1(0, 0) = 0$ are $\le \frac{1}{15} r < z_1$, so $H_{\lambda, 1}, K_{\mu, 1} < z_1$. On the top edge ($y = w_2$), both $\Phi_1(x, w_2)$ and $\Phi_1(0, w_2)$ (and $r$) are $\ge \frac{14}{15} r > z_1$, so $H_{\lambda, 1}, K_{\mu, 1} > z_1$. Symmetrically, on the left edge ($x = 0$) we have $H_{\lambda, 2}, K_{\mu, 2} \le \frac{1}{15} r < z_2$, and on the right edge ($x = w_1$) we have $H_{\lambda, 2}, K_{\mu, 2} \ge \frac{14}{15} r > z_2$. Hence neither homotopy ever hits $z$ on $\partial R_0$, and since $H_0 = \Phi$, $H_1 = K_0$, and $K_1(x, y) = (\frac{r}{w_2} y, \frac{r}{w_1} x)$ is an affine diffeomorphism of $\mathrm{int}(R_0)$ onto $(0, r)^2 \supset U$ with Jacobian determinant $-\frac{r^2}{w_1 w_2} < 0$, homotopy invariance of the Brouwer degree gives
$$
\deg(\Phi, \mathrm{int}(R_0), z) \ =\ \deg(K_1, \mathrm{int}(R_0), z) \ =\ -1 \ \ne\ 0 \qquad \forall\, z \in U.
$$
Thus $U \subset \Phi(R_0)$, yielding the contradiction $\frac{169}{225} r^2 = |U| \le |\Phi(R_0)| < \frac{17}{225} r^2$.

**Part 2.** By symmetry ($V \leftrightarrow H$), assume $t < s$ (so $[t_-, t_+] = [t, s]$). Let $x_* := X_{t, 1}(u) = X_{t, 1}(v) \in \mathbb T$, and lift $X_{t, 2}(u), X_{t, 2}(v)$ to $y_a < y_b < y_a + 1$ in $\mathbb R$. Because every periodic shear commutes with $(x, y) \mapsto (x, y + 1)$, the lifted map $\psi(y) := \widehat X_{t\to s, 2}(x_*, y)$ satisfies $\psi(y + 1) = \psi(y) + 1$ identically. Since $X_{s, 2}(u) = X_{s, 2}(v)$ in $\mathbb T$, we have $\psi(y_b) - \psi(y_a) = k \in \mathbb Z$. If $k \le 0$, the mean value theorem on $[y_a, y_b]$ yields $y_* \in (y_a, y_b)$ with $\psi'(y_*) = \frac{k}{y_b - y_a} \le 0$; if $k \ge 1$, the mean value theorem on $[y_b, y_a + 1]$ yields $y_* \in (y_b, y_a + 1)$ with $\psi'(y_*) = \frac{1 - k}{y_a + 1 - y_b} \le 0$.

Put $w_* := X_t^{-1}(x_*, y_* \bmod 1)$ and trace the absolutely continuous Jacobian entries $(b(\tau), d(\tau))$ of $D\widehat X_{t\to\tau}(x_*, y_*)$ for $\tau \in [t, s]$, which satisfy $b(t) = 0$, $d(t) = 1$, $b'(\tau) = h'(\tau) d(\tau)$, and $d'(\tau) = v'(\tau) b(\tau)$ a.e. (where $v'(\tau) := \mathbf 1_{T_V}(\tau)\partial_x g_V(\tau, X_{\tau, 1}(w_*))$ and $h'(\tau) := \mathbf 1_{T_H}(\tau)\partial_y g_H(\tau, X_{\tau, 2}(w_*))$). Since $d(t) = 1 > 0$ and $d(s) = \psi'(y_*) \le 0$, the first zero $\tau_* := \inf\{\tau \in [t, s] : d(\tau) \le 0\}$ exists with $d(\tau_*) = 0$ and $d(\tau) \ge 0$ on $[t, \tau_*]$. Let $M_d := \max_{\tau \in [t, \tau_*]} d(\tau) \ge d(t) = 1$, attained at $\tau_1 \in [t, \tau_*)$. For every $\sigma \in [t, \tau_*]$,
$$
|b(\sigma)| \ =\ \left|\int_t^\sigma h'(r)\,d(r)\,dr\right| \ \le\ M_d \int_t^{\tau_*} |h'(r)|\,dr \ =\ M_d\,W_{[t, \tau_*]}(w_*).
$$
Integrating $d'(\sigma) = v'(\sigma) b(\sigma)$ from $\tau_1$ to $\tau_*$ yields
$$
M_d \ =\ d(\tau_1) - d(\tau_*) \ =\ -\int_{\tau_1}^{\tau_*} v'(\sigma)\,b(\sigma)\,d\sigma
\ \le\ M_d\,W_{[t, \tau_*]}(w_*) \int_{\tau_1}^{\tau_*} |v'(\sigma)|\,d\sigma
\ =\ M_d\,U_{[\tau_1, \tau_*]}(w_*)\,W_{[t, \tau_*]}(w_*).
$$
Dividing by $M_d \ge 1$ gives $1 \le U_{[\tau_1, \tau_*]}(w_*)\,W_{[t, \tau_*]}(w_*) \le U_{[t, s]}(w_*)\,W_{[t, s]}(w_*)$, proving (16.2). $\square$

---

### 16.2 Multiplicity-Free 1D Pushforward, 6-Step Good/Bad-Set Bounds, Sharp 3-Step Fold-Set Bound, and Two $C^\infty$ Obstructions [PROVED — 2026-11-27 01:57 EST]

Neon's Theorem 14.1 (eq. (14.6)) showed that at $6$ epochs, bounding the pushforward of $Y_4$ via the full $L^1$ norm $\iint |\partial_y Y_4 - 1|$ fails due to negative-derivative upcrossing blowup ($\gtrsim \delta^2 K^2$). Theorem 16.2(1) bypasses that blowup completely via an exact multiplicity-free 1D identity; Part 2 gives a sharp constant-$1$ bound on the unstopped epoch-endpoint fold set for $m_{\mathrm{sw}} \le 3$; Part 3 kills Eulerian $L^\infty$-marginal proofs of `(TOY-2B)`; and Part 4 sharply refutes exact constant-$1$ `(CAUSAL-TV)` at $m_{\mathrm{sw}} = 4$ (contrasting with constant $1$ for $m_{\mathrm{sw}} \le 3$ in Theorem 15.2(2)).

**Theorem 16.2 (Pushforward, Fold-Set, Marginal Blowup, and 4-Step `(CAUSAL-TV)` Refutation).**

1. *(Exact multiplicity-free 1D pushforward theorem & 6-step $Y_4$ bounds)* *For every smooth degree-$1$ map $\psi : \mathbb T \to \mathbb T$ and every Borel set $G \subset \{y \in \mathbb T : \psi'(y) > 0\}$ with complement $B := \mathbb T \setminus G$,*
   $$
   \sup_{E \subset \mathbb T \text{ Borel}} \big||\psi^{-1}(E)| - |E|\big|
   \ =\ \frac12\|\psi_\#\mathrm{Leb} - \mathrm{Leb}\|_{\mathrm{TV}}
   \ \le\ |\psi(B)| + \int_G (\psi'(y) - 1)_+\,dy.
   \tag{16.5}
   $$
   *Consequently, for any smooth pure $S_V + S_H$ flow ($m_{\mathrm{sw}} = \infty$) with $\Omega_{1, 1} := \{\mathcal I_V\mathcal I_H < \frac{1}{16}\}$ and $\Psi_{0, 1}(u) := (u_1, X_{1, 2}(u))$,*
   $$
   \|(\Psi_{0, 1})_\#\mathrm{Leb} - \mathrm{Leb}\|_{\mathrm{TV}}
   \ \le\ 2\,\big|\Psi_{0, 1}(\mathbb T^2 \setminus \Omega_{1, 1})\big| + 2\iint_{\Omega_{1, 1}} (d(1, u) - 1)_+\,du.
   \tag{16.6}
   $$
   *Moreover, for a $6$-epoch flow $H_3\circ V_3\circ H_2\circ V_2\circ H_1\circ V_1$ (where $(x, y) \mapsto (x, Y_4(x, y))$ represents $V_3\circ H_2\circ V_2\circ H_1$, with $V_1$ absorbed as a fiberwise $y$-translation), there is a Borel decomposition $\mathbb T^2 = G' \sqcup B'$ with $\partial_y Y_4 \in (\frac12, \frac32)$ everywhere on $G'$ such that*
   $$
   |B'| \ \le\ 7\,A_V A_H, \qquad
   \iint_{G'} |\partial_y Y_4 - 1|\,dx\,dy \ \le\ \frac76\,A_V A_H, \qquad
   \|(\mathrm{pr}_1, Y_4)_\#\mathrm{Leb} - \mathrm{Leb}\|_{\mathrm{TV}} \ \le\ 2\,|(\mathrm{pr}_1, Y_4)(B')| + \frac73\,A_V A_H.
   \tag{16.7}
   $$

2. *(Sharp constant-$1$ unstopped epoch-endpoint fold-set bound for $m_{\mathrm{sw}} \le 3$)* *For every smooth $2$-step ($H_1\circ V_1$) or $3$-step ($V_2\circ H_1\circ V_1$ or $H_2\circ V_1\circ H_1$) pure $S_V + S_H$ flow on $\mathbb T^2$, the unstopped epoch-endpoint fold set $\mathcal M_{\mathrm{fold}}^{\mathrm{ep}} := \{u \in \mathbb T^2 : \exists\, v \ne u,\ \exists\, t, s \in \{0, 1, 2, 3\},\ X_{t, 1}(u) = X_{t, 1}(v),\ X_{s, 2}(u) = X_{s, 2}(v)\}$ satisfies*
   $$
   \big|\mathcal M_{\mathrm{fold}}^{\mathrm{ep}}\big| \ \le\ A_V A_H,
   \tag{16.8}
   $$
   *with sharp constant $1$.*

3. *($C^\infty$ 3-step $L^\infty$-marginal blowup — kills Eulerian $L^\infty$-marginal proofs of `(TOY-2B)`)* *For every $\delta \in (0, \frac14)$ and $\eta \in (0, \frac14)$, there exists a $3$-step $C^\infty$ pure $S_V + S_H$ flow $X_1 = V_2\circ H_1\circ V_1$ of total cost $A < \delta$ and a slice $y_* \in \mathbb T$ such that*
   $$
   \int_{\mathbb T} \min\!\big(U(1, X_1^{-1}(x, y_*)),\, 1\big)\,dx \ \ge\ 1 - \frac58\eta \ >\ 1 - \eta.
   \tag{16.9}
   $$

4. *($C^\infty$ 4-step refutation of exact constant-$1$ `(CAUSAL-TV)`)* *For every $\delta \in (0, \frac34]$ and every $\epsilon > 0$, there exists a $4$-step $C^\infty$ pure $S_V + S_H$ flow $\Phi = H_2\circ V_2\circ H_1\circ V_1$ of total cost $A \le \delta$ such that*
   $$
   \frac{\|\nu_\Phi - \mathrm{Leb}\|_{L^1(\mathbb T^2)}}{\sum_{t_V < t_H} A_{V_i} A_{H_j}} \ >\ \frac{11}{10} - \epsilon,
   \qquad\text{while}\qquad
   \frac{\|\nu_\Phi - \mathrm{Leb}\|_{L^1(\mathbb T^2)}}{A_V A_H} \ \le\ \frac{11}{18} \ <\ 1.
   \tag{16.10}
   $$
   *(Contrast with Theorem 15.2(2), which proves exact constant $1$ for all $m_{\mathrm{sw}} \le 3$.)*

*Proof.*

**Part 1.** Let $f(w) := \sum_{y \in \psi^{-1}(w) \cap \{\psi' \ne 0\}} |\psi'(y)|^{-1}$. Since $\psi_\#\mathrm{Leb}$ and $\mathrm{Leb}$ are probability measures on $\mathbb T$ and the area formula gives $|\psi^{-1}(E)| \ge |\psi^{-1}(E) \cap \{\psi' \ne 0\}| = \int_E f(w)\,dw$ for every Borel $E \subset \mathbb T$, we have
$$
\frac12\|\psi_\#\mathrm{Leb} - \mathrm{Leb}\|_{\mathrm{TV}}
\ =\ \sup_{E} \big(|E| - |\psi^{-1}(E)|\big)
\ \le\ \sup_{E} \int_E (1 - f(w))\,dw
\ =\ \int_{\mathbb T} (1 - f(w))_+\,dw.
$$
Because $\psi$ has degree $1$, $\psi$ is surjective onto $\mathbb T = \psi(G) \cup \psi(B)$. Thus every $w \in \mathbb T \setminus \psi(B)$ belongs to $\psi(G)$ and admits at least one preimage $y_*(w) \in G \cap \psi^{-1}(w)$ (with $\psi'(y_*(w)) > 0$). Hence for $w \in \mathbb T \setminus \psi(B)$,
$$
(1 - f(w))_+
\ \le\ \left(1 - \frac{1}{\psi'(y_*(w))}\right)_+
\ =\ \frac{(\psi'(y_*(w)) - 1)_+}{\psi'(y_*(w))}
\ \le\ \sum_{y \in G \cap \psi^{-1}(w)} \frac{(\psi'(y) - 1)_+}{\psi'(y)},
$$
while $(1 - f(w))_+ \le 1$ on $\psi(B)$. Integrating over $\mathbb T$ and applying the area formula on $G \subset \{\psi' > 0\}$ gives (16.5). Applying (16.5) on each vertical fiber $\{u_1\}\times\mathbb T$ with $G(u_1) := \{u_2 : (u_1, u_2) \in \Omega_{1, 1}\}$ (where $d(1, u) \ge \frac{14}{15} > 0$ by Theorem 15.2(3a)) and integrating over $u_1 \in \mathbb T$ gives (16.6).

For the $6$-epoch map $Y_4$, writing $X_1 = x + h_1(y)$, $Y_2 = y + g_2(X_1)$, $X_3 = X_1 + h_2(Y_2)$, $Y_4 = Y_2 + g_3(X_3)$, differentiation yields
$$
\partial_y Y_4 - 1 \ =\ g_2'(X_1) h_1'(y) + g_3'(X_3) h_1'(y) + g_3'(X_3) h_2'(Y_2)\big(1 + g_2'(X_1) h_1'(y)\big).
$$
Set $T_1 := |g_2'(X_1) h_1'(y)|$, $T_2 := |g_3'(X_3) h_2'(Y_2)|$, $T_3 := |g_3'(X_3) h_1'(y)|$, and define $B' := \{T_1 \ge \frac16\} \cup \{T_2 \ge \frac17\} \cup \{T_3 \ge \frac16\}$, $G' := \mathbb T^2 \setminus B'$. On $G'$, $|\partial_y Y_4 - 1| \le T_1 + T_3 + T_2(1 + T_1) < \frac16 + \frac16 + \frac17\cdot\frac76 = \frac12$, so $\partial_y Y_4 \in (\frac12, \frac32)$. Since $(x, y) \mapsto (X_1, y)$ and $(x, y) \mapsto (X_3, Y_2)$ are area-preserving diffeomorphisms, $\iint T_1 = A_{V_2} A_{H_1}$ and $\iint T_2 = A_{V_3} A_{H_2}$, giving $|\{T_1 \ge \frac16\}| \le 6 A_{V_2} A_{H_1}$ and $|\{T_2 \ge \frac17\}| \le 7 A_{V_3} A_{H_2}$. For $T_3$, the map $(x, y) \mapsto (X_3, y)$ is the pushforward map of the $3$-step flow $\Phi_3 := H_2\circ V_2\circ H_1$, whose pushforward $\nu_{\Phi_3}$ satisfies $\|\nu_{\Phi_3} - \mathrm{Leb}\|_{\mathrm{TV}} \le A_{V_2} A_{H_2}$ by Theorem 15.2(2) (so $\nu_{\Phi_3}(E) \le |E| + \frac12 A_{V_2} A_{H_2}$ for every Borel $E$, and $\iint f\,d\nu_{\Phi_3} \le \iint f\,dx'\,dy + \frac12\|f\|_\infty A_{V_2} A_{H_2}$ for every bounded $f \ge 0$). Applying this to $E := \{(x', y) : |g_3'(x') h_1'(y)| \ge \frac16\}$ and $f(x', y) := |g_3'(x') h_1'(y)|\,\mathbf 1_{\{|g_3'(x') h_1'(y)| < 1/6\}} \in [0, \frac16]$ yields
$$
\big|\{T_3 \ge \tfrac16\}\big| \ \le\ 6 A_{V_3} A_{H_1} + \frac12 A_{V_2} A_{H_2},
\qquad
\iint_{\{T_3 < 1/6\}} T_3\,dx\,dy \ \le\ A_{V_3} A_{H_1} + \frac{1}{12} A_{V_2} A_{H_2}.
$$
Summing gives $|B'| \le 6 A_{V_2} A_{H_1} + 7 A_{V_3} A_{H_2} + 6 A_{V_3} A_{H_1} + \frac12 A_{V_2} A_{H_2} \le 7 A_V A_H$ and $\iint_{G'} |\partial_y Y_4 - 1| \le A_{V_2} A_{H_1} + A_{V_3} A_{H_1} + \frac{1}{12} A_{V_2} A_{H_2} + \frac76 A_{V_3} A_{H_2} \le \frac76 A_V A_H$. Combining with (16.5) on each vertical fiber gives (16.7).

**Part 2.** We first prove a sharp 1D fold-set lemma: *for every smooth $g : \mathbb T \to \mathbb R$, letting $\phi(x) := x + g(x) \pmod 1$ and $F(\phi) := \{x \in \mathbb T : \exists\, x' \ne x,\ \phi(x') = \phi(x)\}$, we have*
$$
|F(\phi)| \ \le\ \operatorname{TV}(g).
\tag{16.11}
$$
*Proof of (16.11):* Put $D := \{\phi' \le 0\} = \{g' \le -1\}$, $P := \{\phi' > 0\}$, and $S := \phi(F(\phi))$, so $F(\phi) = \phi^{-1}(S)$. We claim $S \subset \phi(D)$: if $w \in S$, pick lifted preimages $x_1 < x_2 < x_1 + 1$ with $\widehat\phi(x_2) - \widehat\phi(x_1) = k \in \mathbb Z$. If $k \le 0$: either $\widehat\phi(x) \le \widehat\phi(x_1)$ on $[x_1, x_2]$ (forcing $\widehat\phi'(x_1) \le 0$, so $x_1 \in D$), or $y_* := \sup\{x \in [x_1, x_2] : \widehat\phi(x) > \widehat\phi(x_1)\} \in (x_1, x_2]$ satisfies $\widehat\phi(y_*) = \widehat\phi(x_1)$ (if $y_* < x_2$, or if $y_* = x_2$ which forces $k = 0$) and $\widehat\phi'(y_*) \le 0$ (as $\widehat\phi > \widehat\phi(y_*)$ arbitrarily close to the left of $y_*$ and $\le \widehat\phi(y_*)$ to the right, or at $x_2^-$ when $y_* = x_2$). If $k \ge 1$, the identical argument on $[x_2, x_1 + 1]$ (where $\widehat\phi(x_1 + 1) - \widehat\phi(x_2) = 1 - k \le 0$) yields $x_* \in D$ with $\phi(x_*) = w$. Thus $S \subset \phi(D)$, and the area formula gives
$$
|S| \ \le\ |\phi(D)| \ \le\ \int_D |\phi'(x)|\,dx \ =\ \int_D (-1 - g'(x))\,dx \ =\ \int_D (-g'(x))\,dx - |D|.
$$
By Sard's theorem, a.e. $w \in \mathbb T$ is a regular value of $\phi$, for which the degree-$1$ identity reads $N_+(w) - N_-(w) = 1$ (where $N_\pm(w) := \#(\phi^{-1}(w) \cap \{\pm\phi' > 0\})$). Integrating over $S$ via the area formula yields
$$
\int_{F(\phi)\cap P} \phi'(x)\,dx \ =\ \int_S N_+(w)\,dw \ =\ |S| + \int_S N_-(w)\,dw \ \le\ |S| + \int_D |\phi'(x)|\,dx.
$$
Writing $1 = \phi'(x) - g'(x)$ on $F(\phi) \cap P$ and using $|S| \le \int_D |\phi'| = \int_D (-g') - |D|$, we obtain
$$
\begin{aligned}
|F(\phi)|
\ =\ |F(\phi)\cap D| + |F(\phi)\cap P|
&\ \le\ |D| + |S| + \int_D |\phi'(x)|\,dx + \int_P (-g'(x))_+\,dx \\
&\ \le\ 2\int_D (-g'(x))\,dx - |D| + \int_P (-g'(x))_+\,dx
\ \le\ 2\int_{\mathbb T} (-g'(x))_+\,dx \ =\ \operatorname{TV}(g),
\end{aligned}
$$
since $\int_{\mathbb T} g'(x)\,dx = 0$ implies $\int_{\mathbb T} (-g')_+ = \frac12\operatorname{TV}(g)$. This proves (16.11).

Now let $\Phi = V_2\circ H_1\circ V_1$ (the case $H_2\circ V_1\circ H_1$ is symmetric, and $H_1\circ V_1$ is $V_2 = 0$). Its epoch coordinates are $x_0 = x_1$, $x_2 = x_3 = x_0 + h_1(y_1)$, $y_0$, $y_1 = y_2 = y_0 + v_1(x_0)$, and $y_3 = y_1 + v_2(x_2)$. Of the six pairs $(x_t, y_s) \in \{x_0, x_2\}\times\{y_0, y_1, y_3\}$, four — $(x_0, y_0)$, $(x_0, y_1)$, $(x_2, y_1)$, $(x_2, y_3)$ — are global diffeomorphisms of $\mathbb T^2$, leaving only $\Psi_1(x_0, y_0) := (x_0 + h_1(y_0 + v_1(x_0)), y_0)$ and $\Psi_2(x_0, y_0) := (x_0, y_1 + v_2(x_0 + h_1(y_1)))$. Applying (16.11) on each horizontal fiber $\{y_0\}\times\mathbb T$ to $g_{y_0}(x) := h_1(y_0 + v_1(x))$ and integrating over $y_0$ (with $y_1 = y_0 + v_1(x)$) gives $|F(\Psi_1)| \le \iint |h_1'(y_0 + v_1(x))|\,|v_1'(x)|\,dx\,dy_0 = A_{V_1} A_{H_1}$. Because $V_1 : (x_0, y_0) \mapsto (x_0, y_1)$ is a fiberwise diffeomorphism, applying (16.11) on each vertical fiber $\{x_0\}\times\mathbb T$ to $\tilde g_{x_0}(y_1) := v_2(x_0 + h_1(y_1))$ and integrating over $x_0$ gives $|F(\Psi_2)| \le A_{V_2} A_{H_1}$. Hence $|\mathcal M_{\mathrm{fold}}^{\mathrm{ep}}| \le |F(\Psi_1)| + |F(\Psi_2)| \le (A_{V_1} + A_{V_2}) A_{H_1} = A_V A_H$. Sharpness of constant $1$ is attained as $\eta \to 0$ by smoothing $v_1(x) = \alpha\mathbf 1_{[0, 1/2]}(x)$, $h_1(y) = -\beta\mathbf 1_{[0, \alpha]}(y)$, $v_2 = 0$ ($\alpha, \beta \ll 1$), for which $|\mathcal M_{\mathrm{fold}}^{\mathrm{ep}}| = 4\alpha\beta - O(\eta) = A_V A_H - O(\eta)$.

**Part 3.** Let $M := \lceil \frac{4}{\delta} \rceil \ge 16$, $p := \frac{1}{M}$, $\sigma := \frac{\min(\delta, \eta)}{16 M}$, $\gamma := \frac{\sigma}{16}$, $\beta := \frac{\eta}{16 M}$, and $y_* := -\frac12 M\gamma\sigma$. Let $\phi_\rho \in C_c^\infty(-\rho, \rho)$ be a symmetric nonnegative mollifier with $\int\phi_\rho = 1$, and define three $C^\infty$ shears:
- $g_{V_1} := g_{V_1, \mathrm{PL}} * \phi_{\sigma/8}$, where $g_{V_1, \mathrm{PL}}$ is $p$-periodic, equal to $x$ on $[0, \sigma]$, $2\sigma - x$ on $[\sigma, 2\sigma]$, and $0$ on $[2\sigma, p]$ ($A_{V_1} \le 2 M\sigma \le \frac{\delta}{8}$; $g_{V_1}'(x_0) = 1$ for $x_0 \bmod p \in [\frac18\sigma, \frac78\sigma]$).
- $g_{H_1} := g_{H_1, \mathrm{PL}} * \phi_{\eta\gamma/32}$, where $g_{H_1, \mathrm{PL}}$ equals $\frac{y}{M\gamma}$ on $[0, \gamma]$, returns linearly to $0$ on $[\gamma, 2\gamma]$, and is $0$ elsewhere ($A_{H_1} \le \frac{2}{M} \le \frac{\delta}{2}$; $g_{H_1}(z) = \frac{z}{M\gamma}$ for $z \in [\frac{\eta}{32}\gamma, (1 - \frac{\eta}{32})\gamma]$).
- $g_{V_2} := g_{V_2, \mathrm{PL}} * \phi_\beta$, where $g_{V_2, \mathrm{PL}}$ is $p$-periodic, equal to $-M\gamma s$ on $[0, (1 - \frac12\eta)p]$ and returning linearly to $0$ on $[(1 - \frac12\eta)p, p]$ ($A_{V_2} \le 2 M\gamma \le \frac{\delta}{128}$; $g_{V_2}(x) = -M\gamma s$ for $s := x \bmod p \in [\beta, (1 - \frac12\eta)p - \beta]$).

Then $A = A_{V_1} + A_{H_1} + A_{V_2} \le (\frac18 + \frac12 + \frac{1}{128})\delta < \delta$. For $X_1 = V_2\circ H_1\circ V_1$, the initial first coordinate of $X_1^{-1}(x, y_*)$ is $x_0 = x - g_{H_1}(y_* - g_{V_2}(x))$. For every $x \in \mathbb T$ with $s := x \bmod p \in [\beta, (1 - \frac12\eta)p - \beta]$ (a union of $M$ intervals of total length $M((1 - \frac12\eta)p - 2\beta) = 1 - \frac58\eta$), we have $y_1 := y_* - g_{V_2}(x) = M\gamma(s - \frac12\sigma)$. Since $\sigma \le \frac{\eta}{16} p = \beta$, we have $\frac{\eta}{32} p \le \beta - \frac12\sigma \le s - \frac12\sigma < (1 - \frac12\eta)p - \beta < (1 - \frac{\eta}{32})p$, so $y_1 \in [\frac{\eta}{32}\gamma, (1 - \frac{\eta}{32})\gamma]$, hence $g_{H_1}(y_1) = s - \frac12\sigma$ and $x_0 = (x - s) + \frac12\sigma \equiv \frac12\sigma \pmod p$. Thus $U(1, X_1^{-1}(x, y_*)) \ge |g_{V_1}'(x_0)| = 1$ on a set of measure $1 - \frac58\eta$, proving (16.9).

**Part 4.** Put $\lambda := \frac{\delta}{12} \in (0, \frac{1}{16}]$ and define four piecewise-constant functions on $\mathbb T$ supported inside $[0, 16\lambda)$:
$$
v_1 := \lambda\,\mathbf 1_{[2\lambda, 10\lambda)}, \qquad
h_1 := -2\lambda\,\mathbf 1_{[5\lambda, 9\lambda)}, \qquad
v_2 := -2\lambda\,\mathbf 1_{[3\lambda, 9\lambda)}, \qquad
h_2 := \lambda\,\mathbf 1_{[4\lambda, 12\lambda)},
$$
with exact total variations $A_{V_1}^{\mathrm{step}} = 2\lambda$, $A_{H_1}^{\mathrm{step}} = 4\lambda$, $A_{V_2}^{\mathrm{step}} = 4\lambda$, $A_{H_2}^{\mathrm{step}} = 2\lambda$, total cost $12\lambda = \delta$, causal product $\mathrm{causal} = (2\cdot 4 + 2\cdot 2 + 4\cdot 2)\lambda^2 = 20\lambda^2$, and $A_V A_H = 36\lambda^2$. For the step composition $\Phi_{\mathrm{step}} := H_2\circ V_2\circ H_1\circ V_1$, put $I_m := [m\lambda, (m + 1)\lambda)$. Direct case-by-case evaluation on each strip $y_0 \in I_j$ ($j \in \{0, \dots, 15\}$) shows that $(x_0, y_0) \mapsto (y_0, X_{1, 1}^{\mathrm{step}}(x_0, y_0))$ leaves density $\equiv 1$ for $j \notin \{3, 4, 5, 8, 11, 12\}$, while on the six active rows its density $\rho_{\mathrm{step}}(y_0, x_2)$ takes values in $\{0, 1, 2\}$ with zero-density cells:
- $j = 3$: $I_2, I_9$ (density $2$ on $I_3, I_{10}$);
- $j = 4$: $I_8, I_9, I_{10}$ (density $2$ on $I_1, I_2, I_3$);
- $j = 5$: $I_9$ (density $2$ on $I_8$);
- $j = 8$: $I_1, I_2$ (density $2$ on $I_9, I_{10}$);
- $j = 11$: $I_3, I_{10}$ (density $2$ on $I_2, I_9$);
- $j = 12$: $I_3$ (density $2$ on $I_9$).

Thus the zero-density set $E := \{\rho_{\mathrm{step}} = 0\}$ is the union of exactly $11$ open squares $I_j \times I_m$ of area $|E| = 11\lambda^2$, giving $\|\nu_{\Phi_{\mathrm{step}}} - \mathrm{Leb}\|_{L^1} = 22\lambda^2 = \frac{11}{10}\,\mathrm{causal}$. Now smooth all four functions by convolving with $\phi_\eta$ ($\eta \in (0, \frac{1}{10}\lambda)$) to obtain a $C^\infty$ flow $\Phi_\eta$ with $A(\Phi_\eta) \le 12\lambda = \delta$ and $\mathrm{causal}(\Phi_\eta) \le 20\lambda^2$. Let $E_\eta \subset E$ be the union of the $11$ concentric shrunken open squares of side $\lambda - 2\eta$ ($|E_\eta| = 11(\lambda - 2\eta)^2$). For every $(x_0, y_0)$ whose $y_0$ lies in one of the $6$ shrunken active rows $\bigcup_{j \in \{3, 4, 5, 8, 11, 12\}} (j\lambda + \eta, (j+1)\lambda - \eta)$:
- outside $B_1 := \{x_0 : \operatorname{dist}(x_0, \{2\lambda, 10\lambda\}) < \eta\}$ ($x_0$-measure $4\eta$), we have $v_{1,\eta}(x_0) = v_1(x_0) \in \{0, \lambda\}$, so $y_{1,\eta} = y_1$ stays at distance $\ge \eta$ from $\lambda\mathbb Z$, giving $h_{1,\eta}(y_1) = h_1(y_1) \in \{0, -2\lambda\}$ and $x_{1,\eta} = x_1$;
- outside $B_1 \cup B_2$ where $B_2(y_0) := \{x_0 \notin B_1 : \operatorname{dist}(x_1, \{3\lambda, 9\lambda\}) < \eta\}$ (at most two shifted copies of $x_0$, $x_0$-measure $\le 8\eta$), we likewise have $v_{2,\eta}(x_1) = v_2(x_1) \in \{0, -2\lambda\}$, $y_{2,\eta} = y_2$ at distance $\ge \eta$ from $\lambda\mathbb Z$, and hence $X_{1, 1}^{(\eta)}(x_0, y_0) = X_{1, 1}^{\mathrm{step}}(x_0, y_0)$, so $(y_0, X_{1, 1}^{(\eta)}(x_0, y_0)) \notin E$.

Hence $\nu_{\Phi_\eta}(E_\eta) \le 6\lambda \cdot 12\eta = 72\lambda\eta$, and the variational formula yields
$$
\|\nu_{\Phi_\eta} - \mathrm{Leb}\|_{L^1(\mathbb T^2)}
\ \ge\ 2\big(|E_\eta| - \nu_{\Phi_\eta}(E_\eta)\big)
\ \ge\ 2\big(11(\lambda - 2\eta)^2 - 72\lambda\eta\big)
\ \ge\ 22\lambda^2 - 232\lambda\eta.
$$
Dividing by $\mathrm{causal}(\Phi_\eta) \le 20\lambda^2$ and choosing $\eta < \frac{20}{232}\epsilon\lambda$ gives $\|\nu_{\Phi_\eta} - \mathrm{Leb}\|_{L^1}/\mathrm{causal}(\Phi_\eta) > \frac{11}{10} - \epsilon$, while for sufficiently small $\eta$ we also have $\|\nu_{\Phi_\eta} - \mathrm{Leb}\|_{L^1} \le 22\lambda^2 + O(\lambda\eta) \le \frac{11}{18} A_V A_H < A_V A_H$. $\square$

---

### 16.3 Adaptive Comoving-Box Renormalization for ALL $m_{\mathrm{sw}} = \infty$ [PROVED — 2026-11-27 01:57 EST]

Existing multi-step bounds on $\Omega_{\mathrm{Lag}}$ (`refs/neon-notes.md`, Theorem 13.3: $m_{\mathrm{sw}} \le 4$) and `(SINGLE-POINT-Q0)` (Theorem 15.2(1): $m_{\mathrm{sw}} \le 3$) depend critically on having few switches. Theorem 16.3 proves the first **switch-count-independent ($m_{\mathrm{sw}} = \infty$)** quadratic-in-cost bounds for both the nonlinear Lagrangian set $\Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b)$ (with zero $C^2$-dependence, unconditionally killing all ultra-short resets $\ell_r \le L^{-2}$) and the linearized `(TOY-2B)` set $\{\mathcal I_V\mathcal I_H \ge \frac{1}{16}\}$, together with the sharp $L^2$ geometric barrier explaining why static box covers saturate at $L^2$.

For a smooth pure $S_V + S_H$ flow $b$ on $[0, 1]\times\mathbb T^2$, define for $z \in \mathbb T^2$ and $r, D > 0$:
$$
\mathcal G_H(z; r) := \int_{T_H} \operatorname{TV}_{B_{\mathbb T}(X_{t, 2}(z),\, r)}\!\big(g_H(t, \cdot)\big)\,dt,
\qquad
\mathcal G_V(z; D) := \int_{T_V} \operatorname{TV}_{B_{\mathbb T}(X_{t, 1}(z),\, D)}\!\big(g_V(t, \cdot)\big)\,dt,
$$
and the $\varepsilon$-truncated Lagrangian doubling set (which contains both Neon's $\Omega_{\mathrm{Lag}}$ at scales $\ge \varepsilon$ and $\pi_1(\mathcal D([0, 1]))$):
$$
\Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b)
\ :=\ \Big\{z \in \mathbb T^2 : \exists\, r, D \in [\varepsilon, \tfrac12],\;\; D \le 2\,\mathcal G_H(z; r),\;\; r \le 2\,\mathcal G_V(z; D)\Big\}.
\tag{16.12}
$$

**Theorem 16.3 (Adaptive Comoving-Box Renormalization, ALL $m_{\mathrm{sw}} = \infty$, & Sharp $L^2$ Barrier).** *Let $b$ be any smooth pure $S_V + S_H$ flow on $[0, 1]\times\mathbb T^2$ with arbitrary $m_{\mathrm{sw}} = \infty$ switches and total costs $A_V, A_H \ge 0$, $A = A_V + A_H$, and let $\varepsilon \in (0, \frac{1}{16}]$, $L := \log(1/\varepsilon) \ge \log 16$.*

1. *(Nonlinear $\Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}$ bound & unconditional elimination of all ultra-short resets $\ell_r \le L^{-2}$)* *For all $A_V, A_H \ge 0$ (with zero $\|b\|_{C^2}$ or $m_{\mathrm{sw}}$ dependence),*
   $$
   \big|\Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b)\big| \ \le\ 36\,e^4\,\lceil 2 L \rceil^2\,A_V A_H \ \le\ 11{,}000\,L^2\,A_V A_H.
   \tag{16.13}
   $$
   *Moreover, $\pi_1(\mathcal D([0, 1])) \subset \Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b)$ (and likewise on every sub-window $I \subset [0, 1]$). Consequently, for every admissible pair measure $\mu$ ($\mu_1, \mu_2 \le \mathrm{Leb}$) and every $A > 0$, the total count $m_{\mathrm{sh}}^{\le L^{-2}}(u, v)$ of all shear-direction resets of cost-length $\ell_r \le L^{-2}$ (including Regime 2B and Sub-regime 2D!) satisfies the unconditional $L$-free bound*
   $$
   \iint m_{\mathrm{sh}}^{\le L^{-2}}(u, v)\,d\mu(u, v) \ \le\ 221{,}000\,A.
   \tag{16.14}
   $$

2. *(Logarithmic-$C^2$ bound for linearized `(TOY-2B)` at all $m_{\mathrm{sw}} = \infty$)* *Set $M_1 := \int_{T_V}\|\partial_x g_V(t, \cdot)\|_\infty\,dt + \int_{T_H}\|\partial_y g_H(t, \cdot)\|_\infty\,dt$, $M_2 := \int_{T_V}\|\partial_x^2 g_V(t, \cdot)\|_\infty\,dt + \int_{T_H}\|\partial_y^2 g_H(t, \cdot)\|_\infty\,dt$, $M_* := 1 + M_1 + M_2$, and $K := \lceil 2\log(1000 M_*^3) \rceil$. Then*
   $$
   \Big|\Big\{u \in \mathbb T^2 : \mathcal I_V(u)\,\mathcal I_H(u) \ge \frac{1}{16}\Big\}\Big|
   \ \le\ 576\,e^2\,(K + 1)^2\,A_V A_H
   \ \le\ 4256\,(K + 1)^2\,A_V A_H
   \ \le\ C\,A_V A_H\,\big(\log(e + M_1 + M_2)\big)^2.
   \tag{16.15}
   $$

3. *(Sharp $L^2$ log-grid multiplicity barrier)* *For every integer $m \ge 1$ (putting $\varepsilon := 5^{-m}$), the $m^2$ pairwise disjoint open rectangles $Q_{k, j} := (5^{-k-1}, 5^{-k})\times(5^{-j-1}, 5^{-j}) \subset [\varepsilon, 1]^2$ ($0 \le k, j < m$) all contain $(0, 0)$ in their $\frac14$-enlargements $Q_{k, j}^{\mathrm{ext}} := (a - \frac14 w, b + \frac14 w)\times(c - \frac14 h, d + \frac14 h)$, giving exact pointwise multiplicity $m^2 = \Theta(L^2)$.*

*Proof.*

**Part 1.** *Inclusion $\pi_1(\mathcal D([0, 1])) \subset \Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b)$:* If $(u, v) \in \mathcal D([0, 1])$ with witness $(t_0, t_1^*, t_2^*)$, put $r_0 := d_{\infty, \varepsilon}(X_{t_0}(u), X_{t_0}(v)) \ge \varepsilon$, $T := \max(t_1^*, t_2^*)$, $D := \max_{t \in [t_0, T]}\Delta_1(t) \in [2 r_0, \frac12]$, and $r := \max_{t \in [t_0, T]}\Delta_2(t) \in [2 r_0, \frac12]$. Choosing $s_1 \in [t_0, T]$ with $\Delta_1(s_1) = D$, we have $\Delta_1(t_0) \le r_0 \le \frac12 D$, so $\frac12 D \le \Delta_1(s_1) - \Delta_1(t_0) \le \int_{[t_0, s_1]\cap T_H} |g_H(t, X_{t, 2}(v)) - g_H(t, X_{t, 2}(u))|\,dt \le \mathcal G_H(u; r)$ (as $\Delta_2(t) \le r$ on $[t_0, T]$). Symmetrically $\frac12 r \le \mathcal G_V(u; D)$, so $u \in \Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b)$.

*Adaptive comoving-box recursion:* Lift $g_V, g_H$ $1$-periodically to $\mathbb R$ and denote the lifted flow by $\widehat X_t : \mathbb R^2 \to \mathbb R^2$ ($\widehat X_0 = \mathrm{id}$). Put $K := \lceil 2 L \rceil \ge 6$, $\Lambda := 6 K \ge 36$, and $M := e\Lambda = 6 e K$. We build a finite rooted tree of boxes of depth at most $K$. Each node $Q$ carries:
- a Borel set $Q \subset \mathbb T^2$ (with a fixed lift into an axis-aligned rectangle $I_{1, Q} \times I_{2, Q}$ of side lengths $W_1, W_2 \in (0, 1]$, where initially $I_{1, Q_0} = I_{2, Q_0} = \mathbb T$ and $W_1 = W_2 = 1$);
- for each $t \in T_V$ (resp. $t \in T_H$), a closed interval $I_{1, Q}^{\mathrm{ext}}(t)$ in $\mathbb R$ (or all of $\mathbb T$ if axis $1$ has not yet been chopped) and $I_{2, Q}^{\mathrm{ext}}(t)$ in $\mathbb R$ (or all of $\mathbb T$ if axis $2$ has not yet been chopped), defining local costs
  $$
  a_Q := \int_{T_V} \operatorname{TV}_{I_{1, Q}^{\mathrm{ext}}(t)}(g_V(t, \cdot))\,dt,
  \qquad
  b_Q := \int_{T_H} \operatorname{TV}_{I_{2, Q}^{\mathrm{ext}}(t)}(g_H(t, \cdot))\,dt;
  $$
- **Inductive invariant:** For every $z \in Q \cap \Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b)$ (represented by its lift $\tilde z \in I_{1, Q}\times I_{2, Q}$) and every witness $(r, D) \in [\varepsilon, \frac12]^2$ of $z$:
  $$
  B(\widehat X_{t, 1}(\tilde z), D) \subset I_{1, Q}^{\mathrm{ext}}(t) \;\;\forall\, t \in T_V,
  \qquad
  B(\widehat X_{t, 2}(\tilde z), r) \subset I_{2, Q}^{\mathrm{ext}}(t) \;\;\forall\, t \in T_H.
  \tag{16.16}
  $$

At level $0$ (root $Q_0 = \mathbb T^2$), $a_{Q_0} = A_V$, $b_{Q_0} = A_H$, and (16.16) holds trivially. For any active node $Q$ at level $k < K$:
- **Pruning:** If $Q \cap \Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b) = \emptyset$, discard $Q$ (zero contribution). Otherwise fix a reference point $z_* \in Q \cap \Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b)$ (lift $\tilde z_*$). By (16.16), every $z \in Q \cap \Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b)$ satisfies $\varepsilon \le D \le 2\mathcal G_H(z; r) \le 2 b_Q$ and $\varepsilon \le r \le 2\mathcal G_V(z; D) \le 2 a_Q$, so in particular $a_Q \ge \frac12\varepsilon$ and $b_Q \ge \frac12\varepsilon$.
- **Terminal leaf rule:** If **both** $a_Q \ge \frac{W_2}{M}$ and $b_Q \ge \frac{W_1}{M}$, stop subdividing $Q$ and place $Q$ in the leaf collection $\mathcal L$; note $|Q| \le W_1 W_2 \le M^2\,a_Q b_Q$.
- **Adaptive chop rule:** Otherwise at least one of $b_Q < \frac{W_1}{M}$ or $a_Q < \frac{W_2}{M}$ holds.
  - Whenever $b_Q < \frac{W_1}{M}$, define the comoving $x$-drift $c_{1, Q}(t) := \int_{[0, t]\cap T_H} g_H(s, \widehat X_{s, 2}(\tilde z_*))\,ds$. Because both $\widehat X_{s, 2}(\tilde z)$ and $\widehat X_{s, 2}(\tilde z_*)$ lie in the connected set $I_{2, Q}^{\mathrm{ext}}(s)$ for every $s \in T_H$ and every $z \in Q \cap \Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b)$, we have $|\widehat X_{t, 1}(\tilde z) - (\tilde z_1 + c_{1, Q}(t))| \le \int_{T_H}\operatorname{TV}_{I_{2, Q}^{\mathrm{ext}}(s)}(g_H(s, \cdot))\,ds = b_Q$ for all $t \in [0, 1]$ (if axis $2$ has not been chopped yet, replace $g_H(s, \widehat X_{s, 2}(\tilde z_*))$ by the spatial mean $\bar g_H(s)$ to get $\le \frac12 A_H \le b_Q$). Combined with $D \le 2 b_Q$, this forces $B(\widehat X_{t, 1}(\tilde z), D) \subset [\tilde z_1 + c_{1, Q}(t) - 3 b_Q,\; \tilde z_1 + c_{1, Q}(t) + 3 b_Q]$.
    - *First chop of axis $1$ ($I_{1, Q} = \mathbb T$, $W_1 = 1$):* Put $N_1 := \lfloor \frac{1}{\Lambda b_Q} \rfloor \ge 2$ (as $\Lambda b_Q < e^{-1} < \frac12$) and $W_1' := \frac{1}{N_1} \in [\Lambda b_Q, 2\Lambda b_Q] \subset [\frac{\Lambda}{2}\varepsilon, \frac12]$. For a uniform random shift $\theta_1 \in [0, W_1')$, partition $\mathbb T$ into $N_1$ equal arcs $I'_{1, i} = [\theta_1 + i W_1', \theta_1 + (i+1) W_1')$ lifted to $\mathbb R$, and set $I'_{1, i}{}^{\mathrm{ext}}(t) := [\theta_1 + i W_1' + c_{1, Q}(t) - 3 b_Q,\; \theta_1 + (i+1) W_1' + c_{1, Q}(t) + 3 b_Q]$. Its length is $W_1' + 6 b_Q \le (1 + \frac{6}{\Lambda})\frac{2}{e} < 0.86 < 1$ (no wraparound on $\mathbb T$), and by Tonelli/Fubini
      $$
      \mathbb E_{\theta_1}\!\left[\sum_{i=0}^{N_1 - 1} \int_{T_V} \operatorname{TV}_{I'_{1, i}{}^{\mathrm{ext}}(t)}(g_V(t, \cdot))\,dt\right]
      \ =\ N_1(W_1' + 6 b_Q)\,a_Q \ \le\ \left(1 + \frac{6}{\Lambda}\right) a_Q.
      $$
    - *Subsequent chops of axis $1$ ($I_{1, Q} \subset \mathbb R$ already an interval of length $W_1 < 1$):* Set $W_1' := \Lambda b_Q < e^{-1} W_1$ (note $W_1' \ge \frac{\Lambda}{2}\varepsilon$). For a uniform shift $\theta_1 \in [0, W_1')$, consider the unclipped grid $J_j := [\theta_1 + j W_1', \theta_1 + (j+1) W_1')$ ($j \in \mathbb Z$), keep all $j$ with $J_j \cap I_{1, Q} \ne \emptyset$ (child interval $I'_{1, j} := J_j \cap I_{1, Q}$ of length $\le W_1'$), and define the **closed interval** $I'_{1, j}{}^{\mathrm{ext}}(t) := [c_{1, Q}(t) + \theta_1 + j W_1' - 3 b_Q,\; c_{1, Q}(t) + \theta_1 + (j+1) W_1' + 3 b_Q] \cap I_{1, Q}^{\mathrm{ext}}(t)$. Since every $x \in I_{1, Q}^{\mathrm{ext}}(t)$ is covered in expectation by $\frac{W_1' + 6 b_Q}{W_1'} = 1 + \frac{6}{\Lambda}$ unclipped collared cells $j \in \mathbb Z$, Tonelli/Fubini yields $\mathbb E_{\theta_1}\big[\sum_j a_{Q'_j}\big] \le (1 + \frac{6}{\Lambda}) a_Q$.
    - Pick a deterministic shift $\theta_1$ attaining $\sum a_{Q'} \le (1 + \frac{6}{\Lambda}) a_Q$.
  - Whenever $a_Q < \frac{W_2}{M}$, perform the symmetric chop of axis $2$ with deterministic shift $\theta_2$ attaining $\sum b_{Q'} \le (1 + \frac{6}{\Lambda}) b_Q$.
  - If **both** axes chop, form the Cartesian product children $Q'_{i, j}$ with $a_{Q'_{i, j}} = a_i$ (independent of $j$) and $b_{Q'_{i, j}} = b_j$ (independent of $i$), giving
    $$
    \sum_{i, j} a_{Q'_{i, j}} b_{Q'_{i, j}}
    \ =\ \left(\sum_i a_i\right)\left(\sum_j b_j\right)
    \ \le\ \left(1 + \frac{6}{\Lambda}\right)^2 a_Q b_Q.
    $$
    (If only one axis chops, the factor is $1 + \frac{6}{\Lambda} < (1 + \frac{6}{\Lambda})^2$.) In all cases (16.16) propagates directly to every child.

*Termination at depth $K = \lceil 2 L \rceil$:* At each level, at least one axis chops. Each axis undergoes its "first chop" (shrinking width from $1$ to $\le \frac12$) at most once, and every subsequent chop shrinks its width by at least $e^{-1}$. Hence every surviving box at depth $K$ has $W_1 W_2 \le (\frac12)^2 e^{-(K - 2)} = \frac{e^2}{4} e^{-K} \le \frac{e^2}{4} e^{-2 L}$. On the other hand, every non-empty surviving box has $W_1 \ge \frac{\Lambda}{2}\varepsilon$ and $W_2 \ge \frac{\Lambda}{2}\varepsilon$ (each chop sets $W' \ge \Lambda\cdot\frac12\varepsilon$), so $W_1 W_2 \ge \frac{\Lambda^2}{4} e^{-2 L} \ge \frac{36^2}{4} e^{-2 L} > \frac{e^2}{4} e^{-2 L}$, contradiction! Thus no non-empty active boxes remain at depth $K$: $\Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b) \subset \bigcup_{Q \in \mathcal L} Q$.

By induction on depth $k = 0, \dots, K$, the leaf sum obeys $\sum_{Q \in \mathcal L} a_Q b_Q \le (1 + \frac{6}{\Lambda})^{2 K} A_V A_H = (1 + \frac{1}{K})^{2 K} A_V A_H < e^2 A_V A_H$. Hence
$$
\big|\Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b)\big|
\ \le\ \sum_{Q \in \mathcal L} |Q|
\ \le\ M^2 \sum_{Q \in \mathcal L} a_Q b_Q
\ \le\ 36\,e^4\,K^2\,A_V A_H.
$$
Since $L \ge \log 16 > 2.772$ implies $K = \lceil 2 L \rceil \le 2 L + 1 < 2.361\,L$ and $36 e^4 (2.361)^2 < 10{,}957 < 11{,}000$, this proves (16.13).

*Proof of (16.14):* Every reset of cost-length $\ell_r \le L^{-2}$ is either:
- *Class II ($\ell_r > \frac14 A$):* Only possible when $A < 4 L^{-2}$. Each pair has at most $4$ Class II resets (Theorem 15.1(1)), all supported in $\mathcal D([0, 1])$. Since $\mu(\mathcal D([0, 1])) \le |\Omega_{\mathrm{Lag}}^{(\ge\varepsilon)}(b)| \le 11{,}000 L^2 \cdot \frac14 A^2 = 2750 L^2 A^2 \le 11{,}000 A$, Class II contributes $\le 44{,}000\,A$.
- *Class III ($\ell_r \le \min(\frac14 A, L^{-2})$):* By Theorem 15.1(1), every such reset is covered by an overlapping dyadic cost-window $I_{j, k}$ of cost $\delta_{j, k} = 2^{-j} \le \min(A, 4 L^{-2})$ (at most $4$ disjoint resets of length $\ge 2^{-j-2}$ per pair inside each window $I_{j, k}$, and $\sum_k \delta_{j, k} \le 2 A$ at each level $j$). Applying (16.13) on each window $I_{j, k}$ (where $A_V(I_{j, k}) A_H(I_{j, k}) \le \frac14 \delta_{j, k}^2$) gives
  $$
  \sum_{2^{-j} \le 4 L^{-2}} \sum_k 4\,\mu(\mathcal D(I_{j, k}))
  \ \le\ 4 \sum_{2^{-j} \le 4 L^{-2}} 2750\,L^2 \cdot 2^{-j} \sum_k \delta_{j, k}
  \ \le\ 22{,}000\,L^2\,A \sum_{2^{-j} \le 4 L^{-2}} 2^{-j}
  \ \le\ 176{,}000\,A.
  $$
Adding Class I ($\le 64 A$ when $L < 8$, so $L^{-2} > \frac{1}{64}$), Class II ($\le 44{,}000 A$), and Class III ($\le 176{,}000 A$) yields $\iint m_{\mathrm{sh}}^{\le L^{-2}}\,d\mu \le 220{,}064\,A \le 221{,}000\,A$.

**Part 2.** Set $K := \lceil 2\log(1000 M_*^3) \rceil \ge 14$, $\Lambda := 4(K + 1) \ge 60$, and $M := 6\Lambda = 24(K + 1)$. Run the exact same adaptive comoving-box recursion as Part 1, with two modifications:
1. Replace the $\pm 3 b_Q, \pm 3 a_Q$ collars by $\pm 2 b_Q, \pm 2 a_Q$ collars (giving expected overlap $1 + \frac{4}{\Lambda} = 1 + \frac{1}{K + 1}$ per chop; at the first chop of an axis, $N = \lfloor \frac{1}{\Lambda b_Q} \rfloor \ge 6$ gives $W' \in [\Lambda b_Q, 2\Lambda b_Q] \subset (0, \frac16]$ and $W' + 4 b_Q < 0.25 < 1$, and every subsequent chop shrinks width by $\frac{\Lambda}{M} = \frac16 < e^{-1}$). At every ancestor chop of axis $1$, the drift of $\widehat X_{t, 1}(\tilde z)$ from $\tilde z_1 + c_{1, Q_{\mathrm{anc}}}(t)$ is at most $b_{Q_{\mathrm{anc}}}$, while the collar extends by $\pm 2 b_{Q_{\mathrm{anc}}}$; since $b_{Q_{\mathrm{anc}}} \ge \frac{1}{2\Lambda} W_1^{\mathrm{anc}} \ge \frac{1}{2\Lambda} W_1(Q)$ (equality $\frac{1}{\Lambda} W_1^{\mathrm{anc}}$ on subsequent chops and $\ge \frac{1}{2\Lambda} W_1^{\mathrm{anc}}$ on the first chop), the entire ball $B_1(t) := B(\widehat X_{t, 1}(\tilde z),\, \frac{1}{2\Lambda} W_1(Q))$ of exact length $\frac{1}{\Lambda} W_1(Q)$ is contained in $I_{1, Q}^{\mathrm{ext}}(t)$ for every $z \in Q$ and $t \in T_V$ (and symmetrically $B_2(t) := B(\widehat X_{t, 2}(\tilde z),\, \frac{1}{2\Lambda} W_2(Q)) \subset I_{2, Q}^{\mathrm{ext}}(t)$ for all $t \in T_H$).
2. Stop the main recursion at depth $K$, where every surviving non-leaf box satisfies $W_1 W_2 \le 6^{-K} < e^{-K}$, hence $\min(W_1, W_2) \le e^{-K/2}$. Suppose WLOG $W_2 \le W_1$, so $W_2 \le e^{-K/2}$ (axis $2$ was chopped at least once) and $|I_{2, Q}^{\mathrm{ext}}(t)| \le (1 + \frac{4}{\Lambda}) W_2 \le \frac{16}{15} e^{-K/2}$, which forces
   $$
   b_Q \ =\ \int_{T_H}\int_{I_{2, Q}^{\mathrm{ext}}(t)} |\partial_y g_H(t, y)|\,dy\,dt \ \le\ M_1\cdot\frac{16}{15} e^{-K/2}.
   $$
   Perform one final axis-balancing step (depth $K + 1$): if $b_Q < \frac{W_1}{M}$, chop axis $1$ once more (with random shift $\theta_1$, cost multiplier $1 + \frac{4}{\Lambda}$), yielding child width $W_1' \le 2\Lambda b_Q < M b_Q$; otherwise already $W_1 \le M b_Q$. In either case, every box $Q$ at depth $K + 1$ satisfies
   $$
   \max(W_1, W_2) \ \le\ \max\!\Big(1,\; \frac{16}{15}\,M M_1\Big)\,e^{-K/2}
   \ \le\ \frac{16}{15}\,M M_*\,e^{-K/2}
   \ \le\ \frac{128}{5}\,\frac{(K + 1) M_*}{1000 M_*^3} \ <\ 1,
   $$
   so both axes have been chopped at least once.

Now inspect each surviving box $Q$ at depth $K + 1$:
- If $\frac{\Lambda^2\,a_Q b_Q}{W_1 W_2} \ge \frac{1}{32}$, place $Q$ in $\mathcal L$; then $|Q| \le W_1 W_2 \le 32\Lambda^2 a_Q b_Q < M^2 a_Q b_Q = 36\Lambda^2 a_Q b_Q$.
- Otherwise $\frac{\Lambda^2\,a_Q b_Q}{W_1 W_2} < \frac{1}{32}$. For every $z \in Q$ and $t \in T_V$, averaging $|\partial_x g_V(t, \widehat X_{t, 1}(\tilde z)) - \partial_x g_V(t, \xi)| \le \|\partial_x^2 g_V(t, \cdot)\|_\infty |B_1(t)|$ over $\xi \in B_1(t) \subset I_{1, Q}^{\mathrm{ext}}(t)$ ($|B_1(t)| = \frac{1}{\Lambda} W_1$) and integrating over $t \in T_V$ (and symmetrically for $T_H$) yields
  $$
  \mathcal I_V(z) \ \le\ \Lambda\frac{a_Q}{W_1} + \frac{1}{\Lambda} M_2 W_1,
  \qquad
  \mathcal I_H(z) \ \le\ \Lambda\frac{b_Q}{W_2} + \frac{1}{\Lambda} M_2 W_2.
  $$
  Writing $A_1 := \Lambda\frac{a_Q}{W_1}$, $A_2 := \Lambda\frac{b_Q}{W_2}$, $E_1 := \frac{1}{\Lambda} M_2 W_1$, $E_2 := \frac{1}{\Lambda} M_2 W_2$ and noting $\mathcal I_V(z), \mathcal I_H(z) \le M_1$, the elementary bound $\mathcal I_V \mathcal I_H \le A_1 A_2 + (E_1 + E_2) M_1$ (immediate if $\mathcal I_V \le E_1$ or $\mathcal I_H \le E_2$, and otherwise $(\mathcal I_V - E_1)(\mathcal I_H - E_2) \le A_1 A_2$) gives
  $$
  \mathcal I_V(z)\,\mathcal I_H(z)
  \ <\ \frac{1}{32} + \frac{2}{\Lambda} M_1 M_2 \cdot \frac{16}{15} M M_*\,e^{-K/2}
  \ =\ \frac{1}{32} + \frac{64}{5}\,M_1 M_2 M_*\,e^{-K/2}
  \ \le\ \frac{1}{32} + \frac{12.8}{1000} \ <\ 0.045 \ <\ \frac{1}{16}.
  $$
  Hence every such depth-$(K + 1)$ box is disjoint from $\{\mathcal I_V\mathcal I_H \ge \frac{1}{16}\}$.

Every terminal leaf $Q \in \mathcal L$ (whether from levels $0, \dots, K$ or from depth $K + 1$) satisfies $|Q| \le M^2 a_Q b_Q = 576(K + 1)^2 a_Q b_Q$. Summing over all leaves across depth $K + 1$ (total multiplier $(1 + \frac{4}{\Lambda})^{2(K+1)} < e^2$) yields $|\{\mathcal I_V\mathcal I_H \ge \frac{1}{16}\}| \le 576\,e^2(K + 1)^2 A_V A_H \le 4256(K + 1)^2 A_V A_H$, proving (16.15).

**Part 3.** The intervals $I_k := (5^{-k-1}, 5^{-k})$ ($0 \le k < m$) are pairwise disjoint, so the $m^2$ rectangles $Q_{k, j} = I_k \times I_j$ are pairwise disjoint subsets of $[5^{-m}, 1]^2$. For each $k$, $w_k := 5^{-k} - 5^{-k-1} = 4\cdot 5^{-k-1}$, so $5^{-k-1} - \frac14 w_k = 0$, placing $(0, 0)$ in the closure (and every point $(5^{-m-1}, 5^{-m-1})$ in the open interior) of all $m^2$ enlarged rectangles $Q_{k, j}^{\mathrm{ext}}$. $\square$

---

### 16.4 Verification Suite & Empirical Diagnostics [NUMERICAL / HEURISTIC — 2026-11-27 01:57 EST]

#### 1. Reproducible Verification (`scripts/verify_sec16.c`) `[NUMERICAL]`
Compiled with `clang -O2 -Wall -Wextra -Werror -lm` (`0` warnings, `TOTAL VIOLATIONS: 0`):
- **Test 1 (Theorem 16.1):** Across $80$ random $10$-step sign-changing flows ($522$ doubling pairs), $522/522$ pairs hit $U_{[t_0, T]} W_{[t_0, T]} \ge \frac{1}{16}$ inside $R(t_0)$ ($\min\max_{R_0} U W = 0.68938 \ge 0.0625$); across $547$ bisected vertical-fiber fold roots ($d = 0$), $\min U W = 1.26523 \ge 1.0000$.
- **Test 2 (Theorem 16.2):**
  - *2a (Multiplicity-free 1D identity):* Across $300$ wildly folding multi-frequency degree-$1$ maps, $\max\|\psi_\#\mathrm{Leb} - \mathrm{Leb}\|_{L^1}/(2|\psi(B)| + 2\int_G (\psi' - 1)_+) = 0.5574 \le 1$.
  - *2b (6-step $Y_4$ bounds):* Across $40$ random $6$-step flows, $\max |B'|/(7 A_V A_H) = 0.4029 \le 1$ and $\max \iint_{G'} |\partial_y Y_4 - 1|/(\frac76 A_V A_H) = 0.6691 \le 1$.
  - *2c (3-step unstopped epoch-endpoint fold set):* Across $300$ random $3$-step flows on $\mathbb Z_{64}^2$, $\max |\mathcal M_{\mathrm{fold}}^{\mathrm{ep}}|/(A_V A_H) = 1.000000 \le 1$.
  - *2d ($C^\infty$ 3-step $L^\infty$-marginal blowup, $\eta = 0.08$, target $\ge 0.92$):* For $\delta \in \{0.20, 0.10, 0.05\}$ ($M \in \{20, 40, 80\}$, cost $\le \{0.1106, 0.0606, 0.0316\} < \delta$), $\int_{\mathbb T} \min(U(1, X_1^{-1}(x, y_*)), 1)\,dx \in \{0.95020, 0.95020, 0.94922\} \ge 0.92$ (matching $1 - \frac58\eta = 0.95$).
- **Test 3 (Theorem 16.3):** Unclipped random-shift collar multiplicity matched $1 + \frac{6}{\Lambda}$ and $1 + \frac{4}{\Lambda}$ within error $\le 0.0048$; exact Part 1 constant $\max/L^2 = 8952.9 < 11{,}000$; sharp log-grid multiplicity verified at $m \in \{3, 5, 8\}$ giving exact hits $\{9, 25, 64\} = m^2$.
- **Test 4 (Theorem 16.2(4), 4-step $C^\infty$ refutation of constant-$1$ `(CAUSAL-TV)`):** Exact $16\times 16$ step witness gave $L^1 = \frac{22}{256}$, $\mathrm{causal} = \frac{20}{256}$, $L^1/\mathrm{causal} = 1.100000 = \frac{11}{10}$, while $L^1/(A_V A_H) = \frac{22}{36} = 0.6111 \le 1$ and $|\mathcal M_{\mathrm{fold}}^{\mathrm{ep}}|/(A_V A_H) = \frac{34}{36} = 0.9444 \le 1$. On the genuinely $C^\infty$ mollified flow ($\lambda \in \{\frac{1}{32}, \frac{1}{64}\}$, $\eta = 0.002\lambda$), direct quadrature on $E_\eta$ gave $\nu_{\Phi_\eta}(E_\eta)/\lambda^2 = 0.00000$ and $L^1_{\mathrm{LB}}/\mathrm{causal} = 1.09122 > 1.08$.

#### 2. Structural Synthesis & Next Frontier for Full `(Q0)` `[HEURISTIC / NUMERICAL]`
Extended unconstrained simulated-annealing experiments in `scratch/` across $m_{\mathrm{sw}} \in \{4, 6, 8, 12\}$ (including continuous-time substepping) reveal a striking pattern:
- While **both** exact constant-$1$ `(CAUSAL-TV)` (now refuted rigorously at $m_{\mathrm{sw}} = 4$ by Theorem 16.2(4)) **and** exact constant-$1$ $1$-step increments of $|\mathcal M_{\mathrm{fold}}|$ fail (`1.0104` at $m_{\mathrm{sw}} = 8$), **two global constant-$1.000000$ laws survived every unconstrained adversarial search:**
  1. **`(PRODUCT-TV)`:** $\|\nu_\Phi - \mathrm{Leb}\|_{\mathrm{TV}} \le A_V A_H$ (equivalently $|\Phi^{-1}(E)| \le |E| + \frac12 A_V A_H$, generalizing Neon's fiber-upcrossing inequality to all $m_{\mathrm{sw}} = \infty$);
  2. **`(GLOBAL-FOLD)`:** $|\mathcal M_{\mathrm{fold}}^{\mathrm{unstopped}}| \le A_V A_H$ (proved at $m_{\mathrm{sw}} \le 3$ by Theorem 16.2(2); proving even $|\mathcal M_{\mathrm{fold}}| \le C\delta^{1+\theta}$ immediately proves `(TOY-2B)` by Theorem 15.2(3b)).
- **Exact remaining gap for full `(Q0)`:** Combining Theorem 15.1 (Regimes 1 & 2A), `refs/neon-notes.md` Theorem 14.1 (large-scale & low-drift regimes), and Theorem 16.3(1) (all $\ell_r \le L^{-2}$), full `(Q0)` without $L$-loss is now reduced solely to bounding $\mu(\mathcal D_{2B}(I))$ for cost-windows of length $\delta \in (L^{-2}, \frac{1}{32}]$ in the high-drift Sub-regime 2D ($V_{1, I} > D$, $V_{2, I} > r$).


---

## 17. Direct Attack on Sub-regime 2D of `(LRS)`: Adaptive Local Comoving-Box Tree, $\delta$-Adaptive Scale Elimination, Fixed-Scale Reduction, and Exact Combinatorial Structure [2026-11-27 03:21 EST]

**Objective.** Following the supervisor's directive after §16 and `refs/neon-notes.md` Theorem 14.1 — which resolves `(Q0)` for all $m_{\mathrm{sw}} = \infty$ in every regime except **Sub-regime 2D of `(LRS)`** (simultaneous high-drift small-scale trajectories $r < V_{2, I}(z) \le \frac12 A_V$ and $D < V_{1, I}(z) \le \frac12 A_H$ with $\mathcal G_{H, I}(z; r) \ge \frac12 D$ and $\mathcal G_{V, I}(z; D) \ge \frac12 r$, i.e. double resonant jump-riding) — we attack Sub-regime 2D directly for arbitrary $m_{\mathrm{sw}} = \infty$, without redoing any already-resolved regime.

We prove three main theorems, all independent of $m_{\mathrm{sw}}$ and $\|D^2 b\|_{L^\infty}$:
- **Theorem 17.1 `[PROVED]` (No-Time-Chopping Adaptive Local Comoving-Box Tree):**
  1. *(Level-1 Local Comoving-Frame Elimination — zero $K$-loss):* Strictly strengthens Neon's low-drift bound (eq. (14.3) of `refs/neon-notes.md`) by passing to local column/row comoving frames of widths $W_1 \in [2 A_H, 3 A_H]$ and $W_2 \in [2 A_V, 3 A_V]$, unconditionally resolving every Sub-regime 2D witness with $r \ge a_V^{(1)}(i)$ or $D \ge a_H^{(1)}(j)$ (typically $O(A_V A_H)$ instead of $O(A)$) with bound $768\,A_V A_H(1 + \log^+\frac{1}{384 A_V A_H})$.
  2. *(Depth-$K$ Random-Shift Trisection Tree — zero time-chopping, exact supermartingale, product-scale bound):* Replaces the time-chopping and collar-enlargement factors of Theorem 16.3(1) by a $K$-level random-shift adaptive trisection tree on $[0, 1)^K$ with **exact** multiplicity $1$ ($\sum_{Q \text{ at depth } k} a_V(Q) a_H(Q) \le A_V A_H$ at every depth $k$), no time-chopping, and an explicit product-scale bound $|\Omega_{\mathrm{Lag}}^{(r D \ge \frac14 3^{-K})}(b|_I)| \le 4(K + 1)\,\psi(192 A_V A_H) + 1152 K^2 A_V A_H$ (a $\approx 3\times$ constant improvement over Theorem 16.3(1) and working on $r D$ rather than $\min(r, D)$).
- **Theorem 17.2 `[PROVED]` (Unconditional $\delta$-Adaptive Stretched-Exponential Scale Elimination in Sub-regime 2D — Zero $L$-Loss, Zero $C^2$-Loss, All $m_{\mathrm{sw}} = \infty$):**
  Applying Theorem 17.1(2) on every dyadic cost-time window $I_{k, m, j}$ of cost $\delta_m = 2^{-m}$ with adaptive depth $K_m := \lceil 2^{m/2}/m^2\rceil$ eliminates all Sub-regime 2D resets whose witness product obeys $r D \ge \eta_{\mathrm{eff}}(\delta_m) := \frac14\exp(-\frac{\delta_m^{-1/2}}{2(\log(1/\delta_m))^2})$ (stretched-exponentially small in $1/\delta_m$ as $\delta_m \to 0^+$, though moderate at larger $\delta_m$, e.g. $\eta_{\mathrm{eff}}(10^{-6}) \approx 0.018$, $\eta_{\mathrm{eff}}(10^{-8}) \approx 10^{-7}$) with unconditional total count $\iint m_{\mathrm{sh}}^{\mathrm{above\text{-}}\eta}\,d\mu \le 305 + 306\,A$ (zero $L$-loss, zero $C^2$-loss, zero $m_{\mathrm{sw}}$-loss). Combined with Theorem 16.3(1) (which already covers every window with $\delta \le c L^{-2}$), the remaining open part of `(Q0)` is Sub-regime 2D on windows $\delta \in (c L^{-2},\; \frac{1}{32}]$ with $4\varepsilon^2 \le r D < \eta_{\mathrm{eff}}(\delta)$ (at $\delta \approx L^{-2}$, scales between $e^{-2 L}$ and roughly $e^{-L/(8\log^2 L)}$ remain open; at moderate $\delta$, nearly all small scales remain open).
- **Theorem 17.3 `[PROVED]` (Exact Linearized Necessity, Fixed-Scale Fold-Set Reduction, and Exact Combinatorial Laws on $\mathbb Z_N^2$):**
  1. *(Necessity of `(FIXED-TOY-2B)`):* Proves that any $m_{\mathrm{sw}}$- and $C^2$-uniform bound $|\Omega_{\mathrm{Lag}}^{2\mathrm{D}}(b)| \le C_0 A\varphi(A)$ necessarily implies the linearized fixed-ratio bound $|\{\mathcal I_V \ge \lambda,\ \mathcal I_H \ge 1/\lambda\}| \le C_0 A\varphi(A)$ for every $\lambda > 0$.
  2. *(Exact Fixed-Scale Sub-regime 2D Reduction to $\mathcal M_{\mathrm{fold}}$):* Proves that for every fixed pair $(r, D) \in (0, \frac12]^2$ (arbitrarily small, down to $0^+$) and all $m_{\mathrm{sw}} = \infty$, $|\Omega(r, D)| \le |\mathcal M_{\mathrm{fold}}| + 40\,A_V A_H$.
  3. *(Exact Combinatorial Color-Boundary & Row-Jump Theorems on $\mathbb Z_N^2$, plus $K_H = \infty$ 1-Step Obstruction):* For arbitrary compositions of $K_V$ vertical unit-step shifts and **arbitrary ($K_H = \infty$)** horizontal unit-step shifts on $\mathbb Z_N^2$, proves exact global horizontal boundary conservation $B_t \le 2 K_V N$ and the sharp pointwise row-jump bound $\max_{y \in \mathbb Z_N} J_t(y) \le K_V(K_V + 1)$ (attained at $K_V = 2$: $J_t(1) = 6$ on $\mathbb Z_8^2$), while exhibiting an explicit $K_V = 3$ witness on $\mathbb Z_{16}^2$ where a single $H_J$ step increases $\#\mathrm{empty}(y_0, X_1)$ by $7 > 6 = 2 K_V$ ($\Delta L^1 = 14 > 12$), proving that `(PRODUCT-TV)` / `(GLOBAL-FOLD)` cannot be proved by a $K_H$-independent 1-step increment bound.

---

### 17.1 Adaptive Local Comoving-Box Tree Without Time-Chopping [PROVED — 2026-11-27 03:21 EST]

Let $b(t, z) = \mathbf 1_{T_V}(t)(0, g_V(t, z_1)) + \mathbf 1_{T_H}(t)(g_H(t, z_2), 0)$ be a smooth pure $S_V + S_H$ flow on $I = [a, b]$ ($m_{\mathrm{sw}} = \infty$) in the mean-zero comoving frame ($\int_{\mathbb T} g_V(t, \cdot) = \int_{\mathbb T} g_H(t, \cdot) = 0$) with partial costs $A_V := A_V(I)$, $A_H := A_H(I)$, and $A := A_V + A_H \le \frac{1}{16}$. Recall Neon's Lagrangian cross-coupled rising-sun set $\Omega_{\mathrm{Lag}}(b|_I)$ (`refs/neon-notes.md` §14.1):
$$
\Omega_{\mathrm{Lag}}(b|_I)
\ :=\ \Big\{z \in \mathbb T^2 : \exists\, r, D \in (0, \tfrac12] \text{ with } D \le 2\mathcal G_{H, I}(z; r) \text{ and } r \le 2\mathcal G_{V, I}(z; D)\Big\}.
$$
Define the globally $C^1$, concave, nondecreasing function $\psi : [0, \infty) \to [0, 1]$ by
$$
\psi(u) \ :=\ \begin{cases} 0, & u = 0, \\ u\big(1 + \log(1/u)\big), & u \in (0, 1], \\ 1, & u > 1. \end{cases}
\tag{17.1}
$$
Note $\psi(u) \le u(1 + \log^+(1/u))$ for all $u \ge 0$, and for any rectangle $Q$ of area $|Q| = W_1 W_2 > 0$ and any $S \ge 0$,
$$
\int_0^{W_1} \min\!\Big(W_2,\; \frac{S}{s}\Big)\,ds \ =\ |Q|\,\psi\!\left(\frac{S}{|Q|}\right).
\tag{17.2}
$$

**Theorem 17.1 (Level-1 Local Comoving-Frame Elimination and Depth-$K$ Random-Shift Trisection Tree).** *Let $b$ be any smooth pure $S_V + S_H$ flow on $I = [a, b]$ ($m_{\mathrm{sw}} = \infty$, mean-zero comoving frame) with $A = A_V + A_H \le \frac{1}{16}$.*
1. *(Level-1 Local Comoving-Frame Elimination — zero $K$-loss)* *Assume $A_V, A_H > 0$. Partition $\mathbb T$ into $N_1 := \lfloor \frac{1}{2 A_H}\rfloor \ge 8$ equal arcs $I_i = [(i - 1) W_1, i W_1)$ ($W_1 := 1/N_1 \in [2 A_H, \frac{16}{7} A_H]$) with midpoints $x_i$ and $\frac12 A_H$-enlargements $I_i^{(1)} := [(i - 1) W_1 - \frac12 A_H, i W_1 + \frac12 A_H] \bmod 1$, and set $a_V^{(1)}(i) := \int_{I\cap T_V}\int_{I_i^{(1)}} |g_V'(t, x)|\,dx\,dt$. Symmetrically partition $\mathbb T$ into $N_2 := \lfloor \frac{1}{2 A_V}\rfloor \ge 8$ equal arcs $J_j$ of length $W_2 := 1/N_2$ with $\frac12 A_V$-enlargements $J_j^{(1)}$ and $a_H^{(1)}(j) := \int_{I\cap T_H}\int_{J_j^{(1)}} |g_H'(t, y)|\,dy\,dt$. Let $\Omega_{\mathrm{Lag}}^{\mathrm{loc}\text{-}1}(b|_I)$ be the set of $z \in \Omega_{\mathrm{Lag}}(b|_I)$ admitting witnesses $(r, D)$ with either $(z_1 \in I_i,\ r \ge a_V^{(1)}(i),\ D \le \frac12 A_H)$ or $(z_2 \in J_j,\ D \ge a_H^{(1)}(j),\ r \le \frac12 A_V)$. Then unconditionally for all $m_{\mathrm{sw}} = \infty$,*
   $$
   \big|\Omega_{\mathrm{Lag}}^{\mathrm{loc}\text{-}1}(b|_I)\big|
   \ \le\ 2\,\psi(384\,A_V A_H)
   \ \le\ 768\,A_V A_H\left(1 + \log^+\frac{1}{384\,A_V A_H}\right).
   \tag{17.3}
   $$
2. *(Depth-$K$ Random-Shift Adaptive Trisection Tree — zero time-chopping, product-scale bound)* *For every integer $K \ge 1$, let $\Omega_{\mathrm{Lag}}^{(r D \ge \frac14 3^{-K})}(b|_I)$ be the $F_\sigma$ (hence Borel) set of $z \in \Omega_{\mathrm{Lag}}(b|_I)$ admitting witnesses $(r, D) \in (0, \frac12]^2$ with $r D \ge \frac14 3^{-K}$. Then unconditionally for all $m_{\mathrm{sw}} = \infty$,*
   $$
   \big|\Omega_{\mathrm{Lag}}^{(r D \ge \frac14 3^{-K})}(b|_I)\big|
   \ \le\ 4(K + 1)\,\psi(192\,A_V A_H) \;+\; 1152\,K^2\,A_V A_H.
   \tag{17.4}
   $$

*Proof.*
**Part 1.** Consider the vertical-column subset $E_1 := \bigcup_{i=1}^{N_1} \{z \in (I_i \times \mathbb T) \cap \Omega_{\mathrm{Lag}}(b|_I) : \exists\text{ witnesses } (r, D) \text{ with } r \ge a_V^{(1)}(i),\ D \le \frac12 A_H\}$. For each $i$, define $I_i^{(2)} := [(i - 1) W_1 - A_H, i W_1 + A_H] \bmod 1$ and $a_V^{(2)}(i) := \int_{I\cap T_V}\int_{I_i^{(2)}} |g_V'(t, x)|\,dx\,dt$. Since $A_H \le \frac12 W_1$, $I_i^{(2)} \subset [(i - \frac32) W_1, (i + \frac12) W_1] \bmod 1$ (an arc of length $2 W_1$), so a.e. $x \in \mathbb T$ belongs to at most $2$ arcs $I_i^{(2)}$, yielding $\sum_{i=1}^{N_1} a_V^{(2)}(i) \le 2 A_V$. Put $c_{2, i}(t) := \int_a^t \mathbf 1_{T_V}(s)\,g_V(s, x_i)\,ds$. For every $z \in I_i \times \mathbb T$ and every $t \in I$, $d_{\mathbb T}(z_1, x_i) \le \frac12 W_1$ and $d_{\mathbb T}(X_{t, a, 1}(z), z_1) \le V_{1, I}(z) \le \frac12 A_H$ (since $\frac12 W_1 + \frac12 A_H \le \frac{23}{14} A_H < \frac18 < \frac12$), so the shorter arc between $x_i$ and $X_{t, a, 1}(z)$ stays inside $I_i^{(1)}$. Consequently,
$$
d_{\mathbb T}\big(X_{t, a, 2}(z),\; z_2 + c_{2, i}(t)\big)
\ \le\ \int_a^t \mathbf 1_{T_V}(s)\,\big|g_V(s, X_{s, a, 1}(z)) - g_V(s, x_i)\big|\,ds
\ \le\ a_V^{(1)}(i) \qquad \forall t \in I.
$$
Now let $z \in E_1 \cap (I_i \times \mathbb T)$ with witnesses $(r, D)$ obeying $r \ge a_V^{(1)}(i)$ and $D \le \frac12 A_H$. Then $d_{\mathbb T}(X_{t, a, 2}(z), z_2 + c_{2, i}(t)) \le r$ for all $t \in I$, so defining $f_{H, i}(y) := \int_{I\cap T_H} |g_H'(t, y + c_{2, i}(t))|\,dt$ (which obeys $\int_{\mathbb T} f_{H, i} = A_H$ identically) yields
$$
\frac12 D \ \le\ \mathcal G_{H, I}(z; r) \ \le\ \int_{z_2 - \min(\frac12, 2 r)}^{z_2 + \min(\frac12, 2 r)} f_{H, i}(y)\,dy \ =:\ F_{H, i}(z_2, r) \ \le\ 4 r\,M_{1\mathrm{D}}(f_{H, i})(z_2).
$$
Setting $H_{0, i}(t, z_2) := \int_a^t \mathbf 1_{T_H}(s)\,g_H(s, z_2 + c_{2, i}(s))\,ds$ (independent of $z_1$), the shorter arc between $X_{s, a, 2}(z)$ and $z_2 + c_{2, i}(s)$ lies in $[z_2 + c_{2, i}(s) - r, z_2 + c_{2, i}(s) + r]$, so $d_{\mathbb T}(X_{t, a, 1}(z), z_1 + H_{0, i}(t, z_2)) \le F_{H, i}(z_2, r)$ for all $t \in I$. Putting $D_* := \min(\frac12, 3 F_{H, i}(z_2, r))$, since $X_{t, a, 1}(z) \in I_i^{(1)}$ and $D \le \frac12 A_H$, we have $[X_{t, a, 1}(z) - D, X_{t, a, 1}(z) + D] \subset I_i^{(2)} \cap [z_1 + H_{0, i}(t, z_2) - D_*, z_1 + H_{0, i}(t, z_2) + D_*]$ for every $t \in I$. Defining $\widetilde f_{V, i, z_2}(x) := \int_{I\cap T_V} |g_V'(t, x + H_{0, i}(t, z_2))|\,\mathbf 1_{I_i^{(2)}}(x + H_{0, i}(t, z_2))\,dt$ (which obeys $\int_{\mathbb T} \widetilde f_{V, i, z_2} = a_V^{(2)}(i)$ identically for every $z_2 \in \mathbb T$), we obtain
$$
\frac12 r \ \le\ \mathcal G_{V, I}(z; D) \ \le\ \int_{z_1 - D_*}^{z_1 + D_*} \widetilde f_{V, i, z_2}(x)\,dx
\ \le\ 2 D_*\,M_{1\mathrm{D}}(\widetilde f_{V, i, z_2})(z_1)
\ \le\ 24 r\,M_{1\mathrm{D}}(f_{H, i})(z_2)\,M_{1\mathrm{D}}(\widetilde f_{V, i, z_2})(z_1),
$$
whence $M_{1\mathrm{D}}(\widetilde f_{V, i, z_2})(z_1) \ge \frac{1}{48 M_{1\mathrm{D}}(f_{H, i})(z_2)}$ (noting $M_{1\mathrm{D}}(f_{H, i})(z_2) \ge \frac{D}{8 r} > 0$). By the 1D weak-$(1, 1)$ maximal inequality on $\mathbb T$ (constant $2$, Theorem 15.2(1)), for each fixed $z_2 \in \mathbb T$ the $z_1$-measure in $I_i$ is $\le \min(W_1,\; 96\,a_V^{(2)}(i)\,M_{1\mathrm{D}}(f_{H, i})(z_2))$. Integrating over $z_2 \in \mathbb T$ using $|\{96\,a_V^{(2)}(i)\,M_{1\mathrm{D}}(f_{H, i}) > s\}| \le \min(1, S_i / s)$ with $S_i := 192\,a_V^{(2)}(i)\,A_H$ and applying (17.2) gives $|E_1 \cap (I_i \times \mathbb T)| \le W_1\,\psi(S_i / W_1)$. Because $\psi$ is $C^1$, concave, and nondecreasing on $[0, \infty)$ with $\sum_{i=1}^{N_1} W_1 = 1$ and $\sum_{i=1}^{N_1} S_i \le 384\,A_V A_H$, Jensen's inequality yields $|E_1| \le \psi(384\,A_V A_H)$. Adding the symmetric row-partition bound proves (17.3).

**Part 2.** If $A_V = 0$ or $A_H = 0$, then $\Omega_{\mathrm{Lag}}(b|_I) = \emptyset$ and (17.4) is trivial. Fix $K \ge 1$, set $\Lambda := 8 K \ge 8$, and let $U = (U_0, \dots, U_{K-1})$ be drawn uniformly from $[0, 1)^K$ (Lebesgue measure). For each $U \in [0, 1)^K$, we construct inductively a finite adaptive tree of boxes at depths $k = 0, 1, \dots, K$, where every active node $Q$ carries:
- a rectangular domain $Q = I_Q \times J_Q$ of widths $W_1(Q), W_2(Q) \in (0, 1]$ and a nonempty open core $Q^\circ = I_Q^\circ \times J_Q^\circ \subset Q$;
- flags $\mathrm{split}_x(Q), \mathrm{split}_y(Q) \in \{0, 1\}$ recording whether an $x$-split or $y$-split has occurred along the branch from the root;
- continuous reference drift curves $\hat c_{1, Q}, \hat c_{2, Q} : I \to \mathbb R$ with $\hat c_{i, Q}(a) = 0$;
- moving tube intervals $S_{1, Q}(t), S_{2, Q}(t) \subset \mathbb T$ (for $t \in I$), lifted to connected intervals $\widehat S_{1, Q}(t) \subset \mathbb R$ of length $\le \frac13$ whenever $\mathrm{split}_x(Q) = 1$ (and $= \mathbb T$ when $\mathrm{split}_x(Q) = 0$), and symmetrically for $S_{2, Q}(t)$;
- local tube costs $a_V(Q) := \int_{I\cap T_V}\int_{S_{1, Q}(t)} |g_V'(t, x)|\,dx\,dt$ and $a_H(Q) := \int_{I\cap T_H}\int_{S_{2, Q}(t)} |g_H'(t, y)|\,dy\,dt$;
- parent buffer scales $p_x(Q) := a_H(\text{most recent } x\text{-split ancestor of } Q)$ (when $\mathrm{split}_x(Q) = 1$) and $p_y(Q) := a_V(\text{most recent } y\text{-split ancestor of } Q)$ (when $\mathrm{split}_y(Q) = 1$).

*Root ($k = 0$):* $Q_0 = Q_0^\circ = \mathbb T^2$, $W_1(Q_0) = W_2(Q_0) = 1$, $\mathrm{split}_x = \mathrm{split}_y = 0$, $S_{1, Q_0}(t) = S_{2, Q_0}(t) = \mathbb T$, $\hat c_{1, Q_0} \equiv \hat c_{2, Q_0} \equiv 0$, $a_V(Q_0) = A_V$, $a_H(Q_0) = A_H$.

*Inductive invariants at depth $k$ (for every active node $Q$):*
- **(T1)** *(Disjointness & supermartingale)* The rectangles $\{Q\}$ at depth $k$ are pairwise disjoint in $\mathbb T^2$, and $\sum_{Q \text{ at depth } k} a_V(Q)\,a_H(Q) \le A_V A_H$.
- **(T2)** *(Local drift & ball-in-tube confinement)* For every $z \in Q^\circ$ (with continuous lifted trajectory $\widehat X_{t, a}(z)$ started at $z \in I_Q \times J_Q$) and every $t \in I$:
  $$
  \big|(\widehat X_{t, a, 1}(z) - z_1) - \hat c_{1, Q}(t)\big| \ \le\ a_H(Q),
  \qquad
  \big|(\widehat X_{t, a, 2}(z) - z_2) - \hat c_{2, Q}(t)\big| \ \le\ a_V(Q),
  $$
  and $B_{\mathbb R}(\widehat X_{t, a, 1}(z), p_x(Q)) \subset \widehat S_{1, Q}(t)$ whenever $\mathrm{split}_x(Q) = 1$, $B_{\mathbb R}(\widehat X_{t, a, 2}(z), p_y(Q)) \subset \widehat S_{2, Q}(t)$ whenever $\mathrm{split}_y(Q) = 1$.
- **(T3)** *(Box-cost dominance)* $2 a_H(Q) \le W_1(Q)$ and $2 a_V(Q) \le W_2(Q)$ (with strict inequality whenever $a_H(Q) > 0$ or $a_V(Q) > 0$ respectively).

At $k = 0$, **(T1)**–**(T3)** hold immediately from $A_V, A_H \le \frac{1}{16} < \frac12$ and Poincaré ($|\widehat X_{t, a, 1}(z) - z_1| \le \frac12 A_H \le a_H(Q_0)$, $|\widehat X_{t, a, 2}(z) - z_2| \le \frac12 A_V \le a_V(Q_0)$).

*Transition $k \to k + 1$ ($k < K$):* For each active node $Q$ at depth $k$:
- If $W_1(Q) \le 3\Lambda a_H(Q)$ **and** $W_2(Q) \le 3\Lambda a_V(Q)$, stop $Q$ and place it in the heavy-heavy leaf family $\mathcal L_{\mathrm{HH}}$ (it carries forward unchanged to depth $k + 1$ as a terminal leaf, with $|Q| = W_1(Q) W_2(Q) \le 9\Lambda^2 a_V(Q) a_H(Q) = 576 K^2 a_V(Q) a_H(Q)$).
- Otherwise, split $Q$ along one axis by random-shift **trisection** ($m = 3$): if $W_1(Q) > 3\Lambda a_H(Q)$, trisect $x$; otherwise ($W_2(Q) > 3\Lambda a_V(Q)$) trisect $y$. We detail the $x$-trisection ($y$-trisection is completely symmetric):
  Put $w := \frac13 W_1(Q) > \Lambda a_H(Q) \ge 8 a_H(Q)$ and $\theta_Q := U_k w \in [0, w)$.
  - *First $x$-split ($\mathrm{split}_x(Q) = 0$, $W_1(Q) = 1$):* Define the $3$ cyclic cut points $\xi_j := \theta_Q + j w$ ($j = 0, 1, 2$), lifted arcs $I_{Q'_j} := [\xi_j, \xi_j + \frac13)$ of width $\frac13$, open cores $I_{Q'_j}^\circ := (\xi_j + 2 a_H(Q), \xi_j + \frac13 - 2 a_H(Q))$ (nonempty since $\frac13 > 8 a_H(Q)$), and tubes $\widehat S_{1, Q'_j}(t) := I_{Q'_j} + \hat c_{1, Q}(t)$ (length $\frac13$). Their mod-$1$ projections partition $\mathbb T$ pairwise disjointly at every $t \in I$.
  - *Subsequent $x$-split ($\mathrm{split}_x(Q) = 1$, $I_Q = [u_0, u_0 + W_1]$, $W_1 \le \frac13$):* Define the $3$ cut points $\xi_j := u_0 + \theta_Q + j w$ ($j = 0, 1, 2$) and the $4$ pairwise-disjoint intervals partitioning $\mathbb R$: $L_0 := (-\infty, \xi_0)$, $L_1 := [\xi_0, \xi_1)$, $L_2 := [\xi_1, \xi_2)$, $L_3 := [\xi_2, +\infty)$. Set $I_{Q'_j} := I_Q \cap L_j$ (width $\le w = \frac13 W_1(Q)$), $I_{Q'_j}^\circ := I_Q^\circ \cap L_j^{(-2 a_H(Q))}$ (removing closed distance $2 a_H(Q)$ from each finite endpoint of $L_j$), and $\widehat S_{1, Q'_j}(t) := \widehat S_{1, Q}(t) \cap (L_j + \hat c_{1, Q}(t))$. Because $|\widehat S_{1, Q}(t)| \le \frac13 < 1$ and $\{L_j + \hat c_{1, Q}(t)\}_{j=0}^3$ are pairwise disjoint in $\mathbb R$, the mod-$1$ projections $S_{1, Q'_j}(t)$ are pairwise-disjoint subsets of $S_{1, Q}(t)$ at every $t \in I$.
  - For every child $Q'_j$ with $Q'^\circ_j = I_{Q'_j}^\circ \times J_Q^\circ \ne \emptyset$: set $\mathrm{split}_x(Q'_j) := 1$, $p_x(Q'_j) := a_H(Q)$, keep $J_{Q'_j} := J_Q$, $J_{Q'_j}^\circ := J_Q^\circ$, $S_{2, Q'_j} := S_{2, Q}$, $\hat c_{1, Q'_j} := \hat c_{1, Q}$ (hence $a_H(Q'_j) = a_H(Q)$), and update $\hat c_{2, Q'_j}(t) := \widehat X_{t, a, 2}(z_{Q'_j}) - z_{Q'_j, 2}$ using the midpoint $z_{Q'_j}$ of the open rectangle $Q'^\circ_j$.

*Verification of **(T1)**–**(T3)** for the children:*
- **(T1):** Disjointness of $S_{1, Q'_j}(t) \subset S_{1, Q}(t)$ gives $\sum_j a_V(Q'_j) \le a_V(Q)$, hence $\sum_j a_V(Q'_j) a_H(Q'_j) = a_H(Q)\sum_j a_V(Q'_j) \le a_V(Q) a_H(Q)$.
- **(T2):** For $z \in Q'^\circ_j$, $z_1$ lies at distance $> 2 a_H(Q)$ from every finite endpoint of $L_j$ (or $\partial I_{Q'_j}$ on the first split), while $|(\widehat X_{t, a, 1}(z) - z_1) - \hat c_{1, Q}(t)| \le a_H(Q)$ by parent **(T2)**; hence $B_{\mathbb R}(\widehat X_{t, a, 1}(z), a_H(Q)) \subset L_j + \hat c_{1, Q}(t)$. When $\mathrm{split}_x(Q) = 1$, monotonicity $a_H(Q) \le p_x(Q)$ and parent **(T2)** also give $B_{\mathbb R}(\widehat X_{t, a, 1}(z), a_H(Q)) \subset \widehat S_{1, Q}(t)$, proving $B_{\mathbb R}(\widehat X_{t, a, 1}(z), p_x(Q'_j)) \subset \widehat S_{1, Q'_j}(t)$. Since both $\widehat X_{s, a, 1}(z)$ and $\widehat X_{s, a, 1}(z_{Q'_j})$ lie in the connected interval $\widehat S_{1, Q'_j}(s)$ of length $\le \frac13$ for all $s \in I$, integrating $|g_V'(s, \cdot)|$ along the segment between them gives $|(\widehat X_{t, a, 2}(z) - z_2) - \hat c_{2, Q'_j}(t)| \le a_V(Q'_j)$, while the horizontal drift bound is inherited unchanged as $a_H(Q'_j) = a_H(Q)$.
- **(T3):** For any child with $I_{Q'_j}^\circ \ne \emptyset$, $I_{Q'_j}$ contains an open interval at distance $> 2 a_H(Q)$ from at least one endpoint of $I_{Q'_j}$ (both on interior pieces), giving $W_1(Q'_j) > 2 a_H(Q) = 2 a_H(Q'_j)$ when $a_H(Q) > 0$ (and $W_1(Q'_j) > 0$ when $a_H(Q) = 0$), while $W_2(Q'_j) = W_2(Q) \ge 2 a_V(Q) \ge 2 a_V(Q'_j)$.

*Survival probability:* Let $\mathrm{Surv}(U) \subset \mathbb T^2$ be the union of $Q^\circ$ over all depth-$K$ active nodes (including terminal leaves in $\mathcal L_{\mathrm{HH}}$). Fix any $z \in \mathbb T^2$ and any $k \in \{0, \dots, K - 1\}$. Conditioned on $(U_0, \dots, U_{k-1})$, $z$ either was already discarded, lies in a stopped leaf in $\mathcal L_{\mathrm{HH}}$, or lies in a unique splitting node $Q$ at depth $k$; in the third case (say $x$-trisection), $z \notin \bigcup_j Q'^\circ_j$ occurs iff $\theta_Q = U_k w$ falls within distance $2 a_H(Q)$ modulo $w$ of $z_1$ (or $z_1 - u_0$), which has $U_k$-probability at most $\frac{4 a_H(Q)}{w} < \frac{4}{\Lambda} = \frac{1}{2 K}$. Integrating over $(U_0, \dots, U_{k-1})$ and taking a union bound over $k = 0, \dots, K - 1$ gives $\mathbb P_U(z \in \mathrm{Surv}(U)) \ge 1 - K\cdot\frac{1}{2 K} = \frac12$ for every $z \in \mathbb T^2$.

*Covering $\Omega_{\mathrm{Lag}}^{(r D \ge \frac14 3^{-K})}(b|_I) \cap \mathrm{Surv}(U)$:* Fix $U \in [0, 1)^K$ and $z \in \Omega_{\mathrm{Lag}}^{(r D \ge \frac14 3^{-K})}(b|_I) \cap \mathrm{Surv}(U)$ with witnesses $(r, D)$ satisfying $r D \ge \frac14 3^{-K}$. Let $Q_0 \supset Q_1 \supset \dots \supset Q_K$ be the unique branch containing $z$ ($z \in Q_k^\circ$ for all $k \le K$).
- If $Q_K \in \mathcal L_{\mathrm{HH}}$, then $z \in \bigcup_{Q \in \mathcal L_{\mathrm{HH}}} Q$, whose total area is at most $576 K^2 \sum_{Q \in \mathcal L_{\mathrm{HH}}} a_V(Q) a_H(Q) \le 576 K^2 A_V A_H$ by **(T1)**.
- Otherwise, $Q_K$ was trisected at all $K$ levels, so $|Q_K| = W_1(Q_K) W_2(Q_K) \le 3^{-K}$. By **(T3)**, $a_V(Q_K) a_H(Q_K) \le \frac14 |Q_K| \le \frac14 3^{-K} \le r D$, so we cannot have both $r < a_V(Q_K)$ and $D < a_H(Q_K)$. Hence there exists a **smallest** depth $j \in \{0, 1, \dots, K\}$ such that $r \ge a_V(Q_j)$ or $D \ge a_H(Q_j)$.
  Assume WLOG $r \ge a_V(Q_j)$ (symmetric if $D \ge a_H(Q_j)$). By minimality of $j$, for every $i < j$ we have $r < a_V(Q_i)$ and $D < a_H(Q_i)$, so $D < p_x(Q_j)$ whenever $\mathrm{split}_x(Q_j) = 1$ and $r < p_y(Q_j)$ whenever $\mathrm{split}_y(Q_j) = 1$. By **(T2)**, for **every** $t \in I$:
  $$
  B_{\mathbb T}\big(X_{t, a, 1}(z),\; D\big) \ \subset\ S_{1, Q_j}(t),
  \qquad
  B_{\mathbb T}\big(X_{t, a, 2}(z),\; r\big) \ \subset\ S_{2, Q_j}(t),
  \qquad
  d_{\mathbb T}\big(X_{t, a, 2}(z),\; z_2 + \hat c_{2, Q_j}(t)\big) \ \le\ a_V(Q_j) \ \le\ r.
  $$
  Note this forces $a_V(Q_j) \ge \mathcal G_{V, I}(z; D) \ge \frac12 r > 0$ and $a_H(Q_j) \ge \mathcal G_{H, I}(z; r) \ge \frac12 D > 0$. Repeating the exact Part 1 calculation inside $Q_j$ with $f_{H, Q_j}(y) := \int_{I\cap T_H} |g_H'(t, y + \hat c_{2, Q_j}(t))|\,\mathbf 1_{S_{2, Q_j}(t)}(y + \hat c_{2, Q_j}(t))\,dt$ ($\|f_{H, Q_j}\|_{L^1(\mathbb T)} = a_H(Q_j)$), $H_{0, Q_j}(t, z_2) := \int_a^t \mathbf 1_{T_H}(s)\,g_H(s, z_2 + \hat c_{2, Q_j}(s))\,ds$ (noting the shorter arc between $X_{s, a, 2}(z)$ and $z_2 + \hat c_{2, Q_j}(s)$ lies in $B_{\mathbb T}(X_{s, a, 2}(z), r) \subset S_{2, Q_j}(s)$), and $\widetilde f_{V, Q_j, z_2}(x) := \int_{I\cap T_V} |g_V'(t, x + H_{0, Q_j}(t, z_2))|\,\mathbf 1_{S_{1, Q_j}(t)}(x + H_{0, Q_j}(t, z_2))\,dt$ ($\|\widetilde f_{V, Q_j, z_2}\|_{L^1(\mathbb T)} = a_V(Q_j)$) yields $M_{1\mathrm{D}}(f_{H, Q_j})(z_2)\,M_{1\mathrm{D}}(\widetilde f_{V, Q_j, z_2})(z_1) \ge \frac{1}{48}$. Integrating over $(z_1, z_2) \in I_{Q_j} \times J_{Q_j}$ via (17.2) bounds the measure inside $Q_j$ by $|Q_j|\,\psi(S(Q_j)/|Q_j|)$ where $S(Q_j) := 192\,a_V(Q_j)\,a_H(Q_j)$. Summing over all active nodes $Q_j$ at depth $j$ (pairwise disjoint, $\sum |Q_j| \le 1$, $\sum S(Q_j) \le 192 A_V A_H$ by **(T1)**; padding with $(1 - \sum |Q_j|)\,\psi(0) = 0$) gives $\le \psi(192 A_V A_H)$ by concavity of $\psi$.

Summing over $j \in \{0, \dots, K\}$ and both orientations ($r \ge a_V(Q_j)$ and $D \ge a_H(Q_j)$) yields, for every $U \in [0, 1)^K$,
$$
\big|\Omega_{\mathrm{Lag}}^{(r D \ge \frac14 3^{-K})}(b|_I) \cap \mathrm{Surv}(U)\big|
\ \le\ 2(K + 1)\,\psi(192\,A_V A_H) \;+\; 576\,K^2\,A_V A_H.
$$
Because all node boundaries and costs depend piecewise-continuously (hence Borel-measurably) on $U \in [0, 1)^K$, applying Tonelli on $[0, 1)^K \times \mathbb T^2$ and using $\mathbb P_U(z \in \mathrm{Surv}(U)) \ge \frac12$ multiplies by $2$ and proves (17.4). $\square$

---

### 17.2 Unconditional $\delta$-Adaptive Stretched-Exponential Scale Elimination in Sub-regime 2D [PROVED — 2026-11-27 03:21 EST]

Applying Theorem 17.1(2) with a $\delta$-adaptive depth $K_m$ on every dyadic cost-time window $I_{k, m, j}$ of `refs/neon-notes.md` Theorem 14.1(1) unconditionally eliminates all Sub-regime 2D resets above a stretched-exponential threshold in $1/\delta_m$ with zero $L$-loss and zero $C^2$-loss.

**Theorem 17.2 (Unconditional $\delta$-Adaptive Scale Elimination for Full $m_{\mathrm{sw}} = \infty$ `(Q0)`).** *Let $b$ be any smooth pure $S_V + S_H$ flow on $[0, 1]\times\mathbb T^2$ ($m_{\mathrm{sw}} = \infty$, total cost $A \ge 0$), let $\varepsilon \in (0, \frac{1}{16})$ ($L := \log(1/\varepsilon) > \log 16$), and let $\mu$ be any Borel probability measure on $\mathbb T^2\times\mathbb T^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$. Let $\{I_{k, m, j}\}$ ($1 \le k \le N := \lfloor A\rfloor + 1$, $m \ge 0$, $0 \le j < 2^m$, $A(I_{k, m, j}) < \delta_m := 2^{-m}$) be the dyadic cost-time intervals of `refs/neon-notes.md` Theorem 14.1(1), and for $\delta \in (0, \frac{1}{32}]$ define the stretched-exponential product-scale threshold*
$$
\eta_{\mathrm{eff}}(\delta) \ :=\ \frac14\,\exp\!\left(-\frac{\delta^{-1/2}}{2\,(\log(1/\delta))^2}\right).
\tag{17.5}
$$
*Let $m_{\mathrm{sh}}^{\mathrm{above\text{-}}\eta}(u, v)$ count all completed resets $r < m_{\mathrm{sh}}(u, v)$ that either cross a unit-cost block endpoint $t_1, \dots, t_{N-1}$, or have minimal dyadic cost-time interval $I = I_{k, m, j}$ with $m \le 4$ ($\delta_m \ge \frac{1}{16}$), or have $m \ge 5$ ($\delta_m \le \frac{1}{32}$) with reset witnesses $(r, D)$ satisfying $r D \ge \eta_{\mathrm{eff}}(\delta_m)$. Then unconditionally for all $m_{\mathrm{sw}} = \infty$,*
$$
\iint_{\mathbb T^2\times\mathbb T^2} m_{\mathrm{sh}}^{\mathrm{above\text{-}}\eta}(u, v)\,d\mu(u, v) \ \le\ 305 + 306\,A.
\tag{17.6}
$$
*In particular, since every completed reset obeys $r \ge 2\varepsilon$ and $D \ge 2\varepsilon$ ($r D \ge 4\varepsilon^2 = 4 e^{-2 L}$), every completed reset on any dyadic window of cost $\delta_m \le 10^{-6}\,L^{-2}\,(\log(e L))^{-4}$ is unconditionally counted in (17.6) (while Theorem 16.3(1) already covers all windows of cost $\le c L^{-2}$). Combining (17.6) with Theorem 16.3(1) and `refs/neon-notes.md` Theorem 14.1 leaves open strictly Sub-regime 2D resets with*
$$
\delta_m \ \in\ \Big(c\,L^{-2},\; \frac{1}{32}\Big],
\qquad
4\varepsilon^2 \ \le\ r D \ <\ \frac14\,\exp\!\left(-\frac{\delta_m^{-1/2}}{2\,(\log(1/\delta_m))^2}\right)
\tag{17.7}
$$
*(where $\eta_{\mathrm{eff}}(\delta)$ is small for very small $\delta$, e.g. $\eta_{\mathrm{eff}}(10^{-8}) \approx 10^{-7}$, but moderate at larger $\delta$, e.g. $\eta_{\mathrm{eff}}(\frac{1}{32}) \approx 0.198$, $\eta_{\mathrm{eff}}(10^{-6}) \approx 0.018$, so at moderate $\delta$ nearly all small scales remain open).*

*Proof.* By the proof of Theorem 14.1(1) in `refs/neon-notes.md` (eq. (14.1)), at most $\lfloor A\rfloor \le A$ completed resets per pair cross block endpoints $t_1, \dots, t_{N-1}$, and for each block $k \in \{1, \dots, N\}$ and each $(m, j)$ with $m \ge 0$, $0 \le j < 2^m$, the $\mu$-measure of pairs with a reset assigned to $I = I_{k, m, j}$ obeying $r D \ge \eta_{\mathrm{eff}}(\delta_m)$ (for $m \ge 5$) is at most $|\Omega_{\mathrm{Lag}}^{(r D \ge \eta_{\mathrm{eff}}(\delta_m))}(b|_I)|$ (and trivially $\le 1$ for $m \le 4$).

For $m \in \{0, 1, 2, 3, 4\}$, summing $1$ over $2^m$ intervals gives $\sum_{m=0}^4 2^m = 31$ per block. For $m \ge 5$, we have $A(I) < \delta_m = 2^{-m} \le \frac{1}{32} < \frac{1}{16}$ and $A_V(I) A_H(I) \le \frac14\delta_m^2 = 4^{-m-1}$. Set $K_m := \lceil 2^{m/2}/m^2\rceil \ge 1$. Because $m = \frac{\log(1/\delta_m)}{\log 2}$ and $(\log 3)(\log 2)^2 = 0.527832\dots > \frac12$, we have
$$
\frac14\,3^{-K_m} \ \le\ \frac14\,\exp\!\left(-(\log 3)\,\frac{2^{m/2}}{m^2}\right)
\ =\ \frac14\,\exp\!\left(-\frac{(\log 3)(\log 2)^2\,\delta_m^{-1/2}}{(\log(1/\delta_m))^2}\right)
\ <\ \eta_{\mathrm{eff}}(\delta_m),
$$
so $\Omega_{\mathrm{Lag}}^{(r D \ge \eta_{\mathrm{eff}}(\delta_m))}(b|_I) \subset \Omega_{\mathrm{Lag}}^{(r D \ge \frac14 3^{-K_m})}(b|_I)$. Applying Theorem 17.1(2) (eq. (17.4)) with $192 A_V(I) A_H(I) \le 48\cdot 4^{-m} < 1$ (since $48 < 1024$) and monotonicity of $\psi$ gives
$$
\big|\Omega_{\mathrm{Lag}}^{(r D \ge \eta_{\mathrm{eff}}(\delta_m))}(b|_I)\big|
\ \le\ 4(K_m + 1)\cdot 48\cdot 4^{-m}\,\big(1 + m\log 4 - \log 48\big) \;+\; 288\,K_m^2\cdot 4^{-m}.
$$
Multiplying by $2^m$ intervals per level $m \ge 5$ and summing:
- *(Heavy-heavy sum):* Since $K_m < 1 + 2^{m/2}/m^2$, $K_m^2 < 2 + 2\cdot 2^m/m^4$, giving
  $$
  \sum_{m=5}^\infty 288\,K_m^2\,2^{-m}
  \ <\ 576\sum_{m=5}^\infty 2^{-m} + 576\sum_{m=5}^\infty \frac{1}{m^4}
  \ <\ 36 + 576\cdot 0.005 \ <\ 39.
  $$
- *(Low-drift sum):* Since $1 - \log 48 < -2.87 < 0$ and $\log 4 < 1.4$, we have $1 + m\log 4 - \log 48 < 1.4 m$. Using $K_m + 1 < 2 + 2^{m/2}/m^2$, $\sum_{m=5}^\infty m\,2^{-m} = \frac38$, and $\sum_{m=5}^\infty \frac{2^{-m/2}}{m} \le \frac15\sum_{m=5}^\infty 2^{-m/2} = \frac{\sqrt{2} + 1}{20} < 0.121$,
  $$
  \sum_{m=5}^\infty 192(K_m + 1)\cdot 1.4 m\cdot 2^{-m}
  \ <\ 268.8\left(\frac34 + 0.121\right) \ <\ 235.
  $$
Thus each unit-cost block contributes $< 31 + 39 + 235 = 305$. Summing over $N \le 1 + A$ blocks and adding $\lfloor A\rfloor \le A$ boundary resets proves (17.6).

Finally, for $L > \log 16$ and $u := \log(e L) > 2.019$, put $x := 1/\delta_m$. For $x \ge x_0 := 10^6 L^2 u^4 > e^4$, the function $x \mapsto \sqrt{x}/(\log x)^2$ is strictly increasing and obeys $\log x_0 = \log(10^6) + 2(u - 1) + 4\log u < 10 u$ (as $\frac{13.82 + 2(2.019 - 1) + 4\log(2.019)}{2.019} < 9.25 < 10$ and the ratio decreases for $u \ge 2.019$), whence $\frac{\sqrt{x}}{(\log x)^2} \ge \frac{1000 L u^2}{100 u^2} = 10 L > 4 L$, giving $\eta_{\mathrm{eff}}(\delta_m) < \frac14 e^{-2 L} < 4 e^{-2 L} = 4\varepsilon^2 \le r D$ and establishing (17.7). $\square$

---

### 17.3 Necessity of `(FIXED-TOY-2B)`, Fixed-Scale Fold-Set Reduction, and Exact Combinatorial Structure on $\mathbb Z_N^2$ [PROVED — 2026-11-27 03:21 EST]

To map the exact remaining obstruction inside the open window (17.7), we prove three structural theorems linking Sub-regime 2D directly to `(FIXED-TOY-2B)`, the global fold set $\mathcal M_{\mathrm{fold}}$, and exact combinatorial invariants on $\mathbb Z_N^2$.

**Theorem 17.3 (Linearized Necessity, Fixed-Scale Reduction to $\mathcal M_{\mathrm{fold}}$, and Exact Combinatorial Laws on $\mathbb Z_N^2$).**
1. *(Necessity of `(FIXED-TOY-2B)` for any uniform Sub-regime 2D bound)* *Suppose there exist a constant $C_0 > 0$ and a continuous nondecreasing function $\varphi : (0, \frac{1}{16}] \to (0, \infty)$ such that every smooth pure $S_V + S_H$ flow $b$ ($m_{\mathrm{sw}} = \infty$, mean-zero comoving frame, $A(b) \le \frac{1}{16}$) obeys $|\Omega_{\mathrm{Lag}}^{2\mathrm{D}}(b)| \le C_0\,A(b)\,\varphi(A(b))$. Then for every smooth pure $S_V + S_H$ flow $b$ of cost $A \in (0, \frac{1}{32}]$ ($m_{\mathrm{sw}} = \infty$) and every $\lambda > 0$,*
   $$
   \Big|\Big\{z \in \mathbb T^2 : \mathcal I_V(z) \ge \lambda \text{ and } \mathcal I_H(z) \ge \frac{1}{\lambda}\Big\}\Big|
   \ \le\ C_0\,A\,\varphi(A).
   \tag{17.8}
   $$
2. *(Exact Fixed-Scale Sub-regime 2D Reduction to $\mathcal M_{\mathrm{fold}}$ — all $m_{\mathrm{sw}} = \infty$, zero $r, D, C^2$ loss)* *For every smooth pure $S_V + S_H$ flow $b$ on $I = [0, 1]$ ($m_{\mathrm{sw}} = \infty$) and every fixed pair $(r, D) \in (0, \frac12]^2$, with $\mathcal M_{\mathrm{fold}}$ the stopping-time fold set of Theorem 15.2(3b),*
   $$
   \big|\Omega(r, D)\big|
   \ :=\ \Big|\Big\{z \in \mathbb T^2 : \mathcal G_{H, I}(z; r) \ge \tfrac12 D \text{ and } \mathcal G_{V, I}(z; D) \ge \tfrac12 r\Big\}\Big|
   \ \le\ \big|\mathcal M_{\mathrm{fold}}\big| \;+\; 40\,A_V A_H.
   \tag{17.9}
   $$
3. *(Exact Combinatorial Color-Boundary & Row-Jump Laws on $\mathbb Z_N^2$, plus $K_H = \infty$ 1-Step Obstruction)* *On the discrete torus $\mathbb Z_N^2$ ($N \ge 4$), let $X_t$ be any composition of $K_V$ elementary vertical unit-step shifts $V_I(x, y) := (x,\; y + \varepsilon_I\mathbf 1_I(x))$ ($I \subset \mathbb Z_N$ cyclic interval, $\varepsilon_I \in \{\pm 1\}$) and **arbitrary ($K_H = \infty$)** elementary horizontal unit-step shifts $H_J(x, y) := (x + \varepsilon_J\mathbf 1_J(y),\; y)$, and put $c_t(x, y) := (X_t^{-1})_2(x, y) \in \mathbb Z_N$.*
   - *(a) Exact global horizontal color-boundary bound `(MIRACLE-1)`:* *$B_t := \sum_{x, y \in \mathbb Z_N} \mathbf 1_{\{c_t(x + 1, y) \ne c_t(x, y)\}}$ is exactly invariant under every $H_J$ and satisfies $B_t \le 2 K_V N$ unconditionally for all $K_H = \infty$.*
   - *(b) Sharp pointwise row-jump bound `(OMG-QUADRATIC)`:* *For every row $y \in \mathbb Z_N$, $J_t(y) := \sum_{x \in \mathbb Z_N} \mathbf 1_{\{c_t(x + 1, y) \ne c_t(x, y)\}}$ satisfies*
     $$
     \max_{y \in \mathbb Z_N} J_t(y) \ \le\ K_V(K_V + 1) \qquad (\forall\,K_H = \infty),
     \tag{17.10}
     $$
     *and (17.10) is sharp at $K_V = 1, 2$ (attained on $\mathbb Z_8^2$ by $V_2\circ H_1\circ V_1$ with $V_1 = +1_{[2, 4)}$, $H_1$ shifting row $y = 1$ right by $+4$, $V_2 = +1_{[1, 5)}$, giving $J(1) = 6 = 2\cdot 3$).*
   - *(c) Explicit refutation of $K_H$-independent 1-step increment bounds:* *At $K_V = 3$ on $\mathbb Z_{16}^2$, there exists an explicit composition $X_t$ (verified in `scripts/verify_sec17.c`) with $3$ vertical unit-step shifts and prior horizontal row shifts such that applying a single horizontal unit-step shift $H_{[0, 8)}$ increases $\#\mathrm{empty}(y_0, X_1) := \sum_{y_0} \#\{x \in \mathbb Z_N : \#\{x_0 : X_{1}(x_0, y_0) = x\} = 0\}$ from $29$ to $36$ — a 1-step jump of $\Delta(\#\mathrm{empty}) = 7 > 6 = 2 K_V$ ($\Delta L^1 = 14 > 12 = 4 K_V$).*

*Proof.*
**Part 1.** Fix $b$ of cost $A \in (0, \frac{1}{32}]$ (mean-zero comoving frame) and $\lambda > 0$. For any $\eta \in (0, \frac{1}{256})$, append to $b$ two brief terminal epochs (rescaling time back to $[0, 1]$) consisting of a vertical shear $\eta\sin(2\pi x)$ (cost $4\eta$) followed by a horizontal shear $\eta\sin(2\pi y)$ (cost $4\eta$), yielding a mean-zero pure $S_V + S_H$ flow $b_\eta$ of cost $A_\eta = A + 8\eta \le \frac{1}{16}$ with $\mathcal I_V^{(b_\eta)}(z) \ge \mathcal I_V(z)$ and $\mathcal I_H^{(b_\eta)}(z) \ge \mathcal I_H(z)$ pointwise everywhere. If $V_{2, [0, 1]}^{(b_\eta)}(z) = 0$, then $X_{t, 2}^{(b_\eta)}(z) \equiv z_2$ for all $t$, forcing $\sin(2\pi X_{1, 1}(z)) = 0$ (which has measure $0$ by area preservation of $X_1$); symmetrically $V_{1, [0, 1]}^{(b_\eta)}(z) = 0$ has measure $0$. For every $z$ with $\mathcal I_V(z) \ge \lambda$, $\mathcal I_H(z) \ge \frac{1}{\lambda}$, $V_1^{(b_\eta)}(z) > 0$, and $V_2^{(b_\eta)}(z) > 0$, setting $D := r / \lambda$ and letting $r \to 0^+$ gives $\frac{1}{2 D}\mathcal G_V^{(b_\eta)}(z; D) \to \mathcal I_V^{(b_\eta)}(z) \ge \lambda > \frac{\lambda}{4} = \frac{r}{4 D}$ and $\frac{1}{2 r}\mathcal G_H^{(b_\eta)}(z; r) \to \mathcal I_H^{(b_\eta)}(z) \ge \frac{1}{\lambda} > \frac{1}{4\lambda} = \frac{D}{4 r}$ while $r < V_2^{(b_\eta)}(z)$ and $D < V_1^{(b_\eta)}(z)$ for all sufficiently small $r > 0$. Hence $\{z : \mathcal I_V(z) \ge \lambda,\ \mathcal I_H(z) \ge \frac{1}{\lambda}\}$ is contained up to a null set in $\Omega_{\mathrm{Lag}}^{2\mathrm{D}}(b_\eta)$, giving measure $\le C_0(A + 8\eta)\varphi(A + 8\eta)$. Letting $\eta \to 0^+$ by continuity of $\varphi$ proves (17.8).

**Part 2.** Recall from Theorem 15.2(3a)–(3b) the stopping time $\tau(z) := \inf\{t \in [0, 1] : U(t, z) W(t, z) \ge \frac{1}{16}\}$ ($\inf\emptyset := \infty$), $\Omega_{t, s} := \{z : \max(t, s) < \tau(z)\wedge 1\}$, $G := \mathbb T^2 \setminus \mathcal M_{\mathrm{fold}}$, and $G_1 := G \cap \{\tau = \infty\} = \{z \notin \mathcal M_{\mathrm{fold}} : U(1, z) W(1, z) < \frac{1}{16}\}$. By Theorem 15.2(3b) (eq. (15.15)), $|G \cap \{\tau \le 1\}| \le |G \cap \{\mathcal I_V \mathcal I_H \ge \frac{1}{16}\}| \le 20 A_V A_H$. For every $(t_1, t_2) \in (T_V \cap [0, 1)) \times (T_H \cap [0, 1))$, we have $G_1 \subset \Omega_{t_1, t_2}$, so $\Psi_{t_1, t_2}(z) := (X_{t_1, 1}(z), X_{t_2, 2}(z))$ is injective on $G_1$ (by definition of $\mathcal M_{\mathrm{fold}}$) with $\det D\Psi_{t_1, t_2}(z) \ge \frac45$ everywhere on $G_1$ (by Theorem 15.2(3a)). By Tonelli and the smooth area formula,
$$
\iint_{G_1} \mathcal G_{V, I}(z; D)\,\mathcal G_{H, I}(z; r)\,dz
\ =\ \int_{T_V}\int_{T_H}\int_{\mathbb T}|g_V'(t_1, x)|\int_{\mathbb T}|g_H'(t_2, y)|\,\big|\{z \in G_1 : \Psi_{t_1, t_2}(z) \in I(x, D)\times I(y, r)\}\big|\,dy\,dx\,dt_2\,dt_1
$$
$$
\ \le\ \frac54\cdot(2 D)(2 r)\,A_V A_H \ =\ 5\,D\,r\,A_V A_H.
$$
By Markov at threshold $\frac14 D r$, $|\Omega(r, D) \cap G_1| \le 20 A_V A_H$. Summing $|\mathcal M_{\mathrm{fold}}| + |G \cap \{\tau \le 1\}| + |\Omega(r, D) \cap G_1|$ proves (17.9).

**Part 3.**
*(a)* Initially $c_0(x, y) = y$, so $B_0 = 0$. Each horizontal step $H_J$ shifts each row $y$ rigidly in $x$, preserving $J_t(y)$ for every $y \in \mathbb Z_N$ and hence preserving $B_t$ identically. Each vertical unit-step $V_I$ changes $c_t(x, y) \to c_t(x, y - \varepsilon_I \mathbf 1_I(x))$, which preserves $\mathbf 1_{\{c_t(x + 1, y) \ne c_t(x, y)\}}$ (up to a cyclic vertical shift of the column pair) for every column pair $(x, x + 1)$ not straddling the $2$ endpoints of $I$, and can create at most $N$ new jumps along each of the $2$ endpoint boundaries of $I$, increasing $B_t$ by at most $2 N$. Hence $B_t \le 2 K_V N$.

*(b)* For any $t$, $y \in \mathbb Z_N$, and integer $m \ge 1$, put $\Sigma_t(y, m) := \sum_{j=0}^{m-1} J_t(y + j)$ and $M_k(m) := \max_{y \in \mathbb Z_N} \Sigma(y, m)$ after $k$ vertical steps (and arbitrary horizontal steps). Horizontal steps leave every $J_t(y)$ — and hence $\Sigma_t(y, m)$ — invariant. Under a vertical unit-step $V_I$ with $\varepsilon_I = +1$ (symmetric for $-1$), every edge $(x, x + 1)$ in row $y + j$ ($0 \le j \le m - 1$) satisfies: (i) if $x, x + 1 \in I$, it equals the pre-step jump indicator at $(x, y + j - 1)$; (ii) if $x, x + 1 \notin I$, it equals the pre-step jump indicator at $(x, y + j)$; (iii) if $(x, x + 1)$ straddles one of the $2$ endpoints of $I$, it contributes at most $2$ per row ($2 m$ across $m$ rows). Because the column sets in (i) and (ii) are disjoint and both index subsets of the $(m + 1)$-row band $\{y - 1, y, \dots, y + m - 1\}$, we obtain $\Sigma_{t+1}(y, m) \le \Sigma_t(y - 1, m + 1) + 2 m$, whence $M_k(m) \le M_{k-1}(m + 1) + 2 m$. Since $M_0(m) = 0$, unrolling $K_V$ steps yields $M_{K_V}(1) \le \sum_{j=1}^{K_V} 2 j = K_V(K_V + 1)$, proving (17.10). On $\mathbb Z_8^2$, applying $V_1 = +1_{[2, 4)}$, then shifting row $y = 1$ right by $+4$, then $V_2 = +1_{[1, 5)}$ yields row $y = 1$ colors $(c(0, 1), \dots, c(7, 1)) = (1, 0, 7, 7, 0, 1, 0, 0)$, which has exactly $6 = 2(2 + 1)$ cyclic transitions.

*(c)* On $\mathbb Z_{16}^2$, applying $V_1 = +1_{[15, 5)}$, horizontal row shifts $(y = 1: +5,\ y = 8: +7)$, $V_2 = +1_{[7, 1)}$, horizontal row shifts $(y = 6: +9,\ y = 7: +1,\ y = 8: +7,\ y = 9: +2,\ y = 14: +6)$, and $V_3 = -1_{[9, 15)}$ ($K_V = 3$) produces $\#\mathrm{empty}(y_0, X_1) = 29$; applying the single horizontal unit-step $H_{[0, 8)}$ (shift $-1$ on $y \in [0, 8)$) increases $\#\mathrm{empty}$ to $36$, giving $\Delta(\#\mathrm{empty}) = 7 > 6 = 2 K_V$ ($\Delta L^1 = 14 > 12 = 4 K_V$), directly verified in `scripts/verify_sec17.c`. $\square$

---

### 17.4 Verification Suite & Empirical Diagnostics [NUMERICAL / HEURISTIC — 2026-11-27 03:21 EST]

#### 1. Reproducible Verification (`scripts/verify_sec17.c`) `[NUMERICAL]`
Compiled with `clang -O2 -Wall -Wextra -Werror -lm` (`0` warnings, `TOTAL VIOLATIONS: 0`):
- **Test 1 (Theorem 17.1(1)–(2)):** Across steep 8-epoch localized-step flows ($\beta = 30$, exact closed-form antiderivative for $\int |g'|$ to $10^{-15}$): Level-1 $\max \sum a_V^{(2)}/(2 A_V) = 1.000000$; Depth-$K$ ($K = 3, \Lambda = 24$) random-shift trisection tree gave $\max\sum a_V(Q) a_H(Q)/(A_V A_H) = 1.000000$ (exact supermartingale), $\max |(\widehat X - z) - \hat c|/a = 0.893856 \le 1.0$, `189,738` ball-in-tube inclusion checks with `0` violations, $\min\mathbb P_U(\mathrm{Surv}) = 0.7490 \ge 0.5000$, and $\max |\mathcal L_{\mathrm{HH}}|/(9\Lambda^2 A_V A_H) = 0.482253 \le 1.0$.
- **Test 2 (Theorem 17.2):** Verified $(\log 3)(\log 2)^2 = 0.527832 > 0.5$, exact dyadic sums $\sum_{m=5}^{200} 288 K_m^2 2^{-m} = 18.0292 < 39$, $\sum_{m=5}^{200} 192(K_m + 1)(1 + \log^+\frac{1}{48\cdot 4^{-m}}) 2^{-m} = 130.8136 < 235$, total per block $= 179.8428 < 305.0$, and verified $\sqrt{x}/(\log x)^2 \ge 4 L$ at $x = 10^6 L^2 (\log(e L))^4$ across $L \in [\log 16, 52]$ (`0` violations).
- **Test 3 (Theorem 17.3(1)–(2)):** Across steep 8-epoch flows ($\beta = 90$, $A_V = A_H = 0.05$, $160\times 160$ grid): non-trivial hits $\Omega(0.002, 0.002) = 222$ (all $222$ in Sub-regime 2D) with $\max |\Omega(r, D)|/(A_V A_H) = 0.9844 \ll 40$, and $14/14$ points in $\{\mathcal I_V \ge 1,\ \mathcal I_H \ge 1\}$ verified inside $\Omega_{\mathrm{Lag}}^{2\mathrm{D}}$ at $r_{\mathrm{tiny}} = 10^{-5}$ (`0` misses).
- **Test 4 (Theorem 17.3(3)):** Across $500$ random flows on $\mathbb Z_{24}^2$ ($K_V \in \{1, \dots, 6\}$, $K_H = 24$), $\max B/(2 K_V N) = 1.0000$ (`0` violations) and $\max J/(K_V(K_V + 1)) = 1.0000$ (`0` violations); explicit $\mathbb Z_8^2$ $K_V = 2$ witness gave $J(1) = 6$; explicit $\mathbb Z_{16}^2$ $K_V = 3$ witness gave $\mathrm{emp}_0 = 29, \mathrm{emp}_+ = 33, \mathrm{emp}_- = 36$, $\Delta(\#\mathrm{empty}) = 7 > 6 = 2 K_V$.

#### 2. Extended Empirical Findings on `(COMB-FOLD-ALL)` and Nonlinear `(LRS)` (`scratch/probe_sec17_*.c`) `[NUMERICAL / HEURISTIC]`
Unconstrained simulated-annealing searches on $\mathbb Z_N^2$ (`N` up to `64`, `K_V, K_H` up to `10`) reveal two crisp structural regularities for the remaining open window (17.7):
1. **Exact All-Time Fold Law (`ratio = 1.0000` to the exact integer):** Even for the full **all-time pair fold set** $\mathcal M_{\mathrm{fold}}^{\mathrm{all}} := \{z \in \mathbb Z_N^2 : \exists z' \ne z,\ \exists t_1 \ne t_2 \text{ with } X_{t_1, 2}(z') = X_{t_1, 2}(z),\ X_{t_2, 1}(z') = X_{t_2, 1}(z)\}$ (and for the all-time horizontal-fiber fold set $\mathcal F_{\mathrm{all}, x}$), unconstrained SA across strictly alternating and arbitrary interleaved flows attained exact maximum $4 K_V K_H$ (`16, 36, 64, 100, 144` for $K = 2, 3, 4, 5, 6$; `256` for $\mathcal F_{\mathrm{all}, x}$ at $K = 8$; `128` for $K_V = 4, K_H = 8$). By Theorem 17.3(2) and Theorem 15.2(3b), proving $|\mathcal M_{\mathrm{fold}}^{\mathrm{all}}| \le C K_V K_H$ on $\mathbb Z_N^2$ would immediately establish both `(TOY-2B)` and fixed-scale $|\Omega(r, D)| \le (C + 40) A_V A_H$ for all $m_{\mathrm{sw}} = \infty$, while Theorem 17.3(3c) (together with $\Delta(\mathcal F_{\mathrm{all}, x}) = 17 > 16$ at $K_V = 4$) proves that any proof must use a global or joint $(K_V, K_H)$ invariant rather than a $K_H$-free 1-step increment bound.
2. **Flat scaling of discrete `(LRS)`:** Across $(N, K_V, K_H) \in \{(32, 2, 2), (32, 3, 3), (48, 4, 4), (64, 4, 4), (64, 6, 6)\}$, SA-maximized $|\Omega_{\mathrm{Lag}}|/(A_V A_H)$ remained flat in $[20.5, 22.3]$ with fixed-scale $|\Omega(1/N, 1/N)|/(A_V A_H) = 4.000$ identically across every test.


---

## 18. Complete Varying-Scale `(LRS)` Resolution for All Monotone Flows via Truncated Green's Theorem, Non-Monotone Degree-1 / Cone-Tilting / Matrix Tools, and Deep Sub-regime 2D Diagnostics [2026-11-27 04:23 EST]

**Objective.** Continuing directly inside the open Sub-regime 2D window (17.7) of `(Q0)` (moderate $\delta_m \in (c L^{-2}, \frac{1}{32}]$, small $r D \in [4\varepsilon^2, \eta_{\mathrm{eff}}(\delta_m))$, all $m_{\mathrm{sw}} = \infty$, zero $L$-loss and zero $C^2$-loss), we separate and attack the two remaining halves of Sub-regime 2D:
1. **Varying-scale $(r(z), D(z))$ elimination at arbitrary $m_{\mathrm{sw}} = \infty$:** In **Theorem 18.1 `[PROVED]`**, we completely resolve full varying-scale `(LRS)` (and unit-cost `(Q0)`) for **all monotone pure $S_V + S_H$ flows on $\mathbb R^2$** ($g_V' \ge 0, g_H' \ge 0$, arbitrary $m_{\mathrm{sw}} = \infty$, zero $L$-loss and zero $C^2$-loss), via a new 3-line **Truncated Green's Theorem box lower bound `(MONO-BOX)`** ($\iint_{2 R(z)} (\partial_x\Delta_1 + \partial_y\Delta_2) \ge \frac16 D r$, valid for arbitrary area-preserving monotone diffeomorphisms), sharp factor-$4$ homothetic Vitali covering + 1D marginal aspect-ratio tail summation ($|\Omega_{\mathrm{Lag}}(b) \cap R_0| \le 768 A_V A_H (6 + \log_2^+\frac{L_1 L_2}{4608 A_V A_H})$, yielding $\iint m_{\mathrm{sh}}\,d\mu \le 139$ for all unit-cost monotone flows), and a global box-free, log-free bound $|\Omega_{++}(b)| + |\Omega_{--}(b)| \le 80 A_V A_H$ on all of $\mathbb R^2$ via right-continuous curved level sets $x_w(y) := \sup\{x : 4\Delta_1(x, y) - x \ge w\}$ and a generalized Riesz Rising-Sun Lemma.
2. **General non-monotone $m_{\mathrm{sw}} = \infty$ structural tools and obstructions:** Monotone flows alone are a restricted class (not a final deliverable under `SHARP-TARGET.md`), so in **Theorem 18.2 `[PROVED]`** we establish five exact general non-monotone tools and obstructions aimed at `(COMB-TV)` / `(TOY-2B)` / Sub-regime 2D: (a) the sharp constant-$1$ degree-$1$ pushforward TV bound $\|\Theta_\#\mathrm{Leb} - \mathrm{Leb}\|_{\mathrm{TV}} \le \frac12\iint |\det D\Theta - 1|$ (valid even with singular critical-value parts, sharpening `refs/neon-notes.md` Theorem 13.3(2a) from $2|E| + 4 a_2 b_1$ to $1\cdot|E| + \frac12 a_2 b_1$), plus the 3-line Image-Pushforward Lemma $|\Psi(E)| \le |E| + \varepsilon$; (b) the exact $m_{\mathrm{sw}} = 4$ midpoint Jacobian factorization and an explicit $C^\infty$ 4-step $M$-oscillation trap proving $\iint |\det D\Theta - 1| \ge 0.022 M \delta^2 \to \infty$ even at $m_{\mathrm{sw}} = 4$; (c) the sharp variational vertical-shear cone-tilting inequality $\mathcal Q(w\circ V^{-1}) \le (\frac{S + \sqrt{S^2 + 4}}{2})^2 \mathcal Q(w) \le e^S \mathcal Q(w)$; (d) the exact discrete matrix double-commutator identity for $D_x M D_y^*$ on $\mathbb Z_N^2$ together with an explicit $2$-step $L^2$-blowup witness $\|M - J_N\|_F^2 \ge K(K - 1)^2$ while $\#\mathrm{empty} \le 2 K_V K_H$ (ruling out $L^2$ proofs of `(COMB-TV)`); and (e) the exact sharp base cases $\min(K_V, K_H) = 1$ of `(COMB-TV)` ($\#\mathrm{empty} \le 2 K_V K_H$) and the universal inequality $\#\mathcal M_{\mathrm{fold}}^{\mathrm{ep}} \le 2\,\#\mathrm{empty}$.
3. **Deep Sub-regime 2D & `(STOPPED-ENERGY)` diagnostics (§18.3 `[NUMERICAL / HEURISTIC]`):** All theorems are verified in `scripts/verify_sec18.c` (`TOTAL VIOLATIONS: 0`). Direct stress tests of double resonant jump-riding at moderate $\delta = 0.03$, $r, D$ down to $10^{-5}$, and $m_{\mathrm{sw}} = 20$–$80$ give $|\Omega_{\mathrm{Lag}}^{2\mathrm{D}}|/(A_V A_H) \le 8.74$; exact multi-unit discrete `(COMB-TV)` on $\mathbb Z_{64}^2$ stays $\le 0.9796$; and the unremoved-fold stopped energy $\iint_{\mathbb T^2} U(\tau\wedge 1, z)\,W(\tau\wedge 1, z)\,dz / (A_V A_H)$ stays $\le 1.0011$ across SA up to $m_{\mathrm{sw}} = 24$ and $\le 0.0068$ on the folding sawtooth cat map (while unstopped $\iint U W$ blows up), identifying `(STOPPED-ENERGY)` as a concrete fold-free target for `(TOY-2B)`.

**Status:** Full `(Q0)` for general non-monotone flows inside the open Sub-regime 2D window (17.7) remains open; neither full `(S1)` nor an $o(L/\log L)$ counterexample is claimed here.

---

### 18.1 Complete Varying-Scale `(LRS)` and `(Q0)` Resolution for All Monotone Flows ($m_{\mathrm{sw}} = \infty$) [PROVED — 2026-11-27 04:23 EST]

We consider any smooth **monotone** pure $S_V + S_H$ flow $b$ on $[0, 1]\times\mathbb R^2$ ($T_V \sqcup T_H = [0, 1]$ with arbitrary $m_{\mathrm{sw}} < \infty$ switches) such that $g_V'(t, x) \ge 0$ and $g_H'(t, y) \ge 0$ everywhere, with finite total costs $A_V := \int_{T_V}\int_{\mathbb R} g_V'(t, x)\,dx\,dt > 0$ and $A_H := \int_{T_H}\int_{\mathbb R} g_H'(t, y)\,dy\,dt > 0$ (assuming $g_V'(t, \cdot), g_H'(t, \cdot)$ are smooth and compactly supported in space for each $t$, or uniformly integrable with $g_V(t, -\infty) = g_H(t, -\infty) = 0$). Write $X_1(x, y) = (x + \Delta_1(x, y),\; y + \Delta_2(x, y))$ and $D X_t(z) = \begin{pmatrix} a_t & b_t \\ c_t & d_t \end{pmatrix}$, and define the $\mathbb R^2$ Lagrangian cross-coupled rising-sun set
$$
\Omega_{\mathrm{Lag}}(b)
\ :=\ \Big\{z \in \mathbb R^2 : \exists\, r > 0,\ D > 0 \text{ with } \mathcal G_H(z; r) \ge \tfrac12 D \text{ and } \mathcal G_V(z; D) \ge \tfrac12 r\Big\},
\tag{18.1}
$$
where $\mathcal G_H(z; r) := \int_{T_H}\int_{X_{t, 2}(z) - r}^{X_{t, 2}(z) + r} g_H'(t, y)\,dy\,dt$ and $\mathcal G_V(z; D) := \int_{T_V}\int_{X_{t, 1}(z) - D}^{X_{t, 1}(z) + D} g_V'(t, x)\,dx\,dt$.

**Theorem 18.1 (Truncated Green's Theorem `(MONO-BOX)`, Complete Varying-Scale `(LRS)` & Unit-Cost `(Q0)` for All Monotone Flows, and Global Log-Free Same-Sign Quadrant Bound).**
1. *(Universal Truncated-Green's-Theorem Box Lower Bound `(MONO-BOX)`)* *Let $X(x, y) = (x + \Delta_1(x, y),\; y + \Delta_2(x, y))$ be **any** $C^1$ area-preserving diffeomorphism of $\mathbb R^2$ ($\det D X \equiv 1$) with $\partial_x\Delta_1, \partial_y\Delta_1, \partial_x\Delta_2, \partial_y\Delta_2 \ge 0$ everywhere. Whenever $(x_0, y_0) \in \mathbb R^2$ and $D, r > 0$ satisfy*
   $$
   \Delta_1(x_0, y_0 + r) - \Delta_1(x_0, y_0 - r) \ \ge\ \frac12 D
   \qquad\text{and}\qquad
   \Delta_2(x_0 + D, y_0) - \Delta_2(x_0 - D, y_0) \ \ge\ \frac12 r,
   \tag{18.2}
   $$
   *the doubled rectangle $2 R(x_0, y_0; D, r) := [x_0 - 2 D, x_0 + 2 D]\times[y_0 - 2 r, y_0 + 2 r]$ satisfies*
   $$
   \iint_{2 R(x_0, y_0; D, r)} \big(\partial_x\Delta_1(x, y) + \partial_y\Delta_2(x, y)\big)\,dx\,dy \ \ge\ \frac16\,D\,r.
   \tag{18.3}
   $$
2. *(Exact Conservation, Complete Varying-Scale `(LRS)`, and Full Unit-Cost `(Q0)` for All Monotone $m_{\mathrm{sw}} = \infty$ Flows)* *Let $b$ be any smooth monotone pure $S_V + S_H$ flow on $[0, 1]\times\mathbb R^2$ ($m_{\mathrm{sw}} = \infty$, costs $A_V, A_H > 0$, $A := A_V + A_H$). Then:*
   - *(a) Exact Jacobian-excess conservation and time elimination:* *$\iint_{\mathbb R^2} ((a_1 - 1) + (d_1 - 1))\,dz = A_V A_H$ identically; for every $(x_0, y_0) \in \mathbb R^2$ and $r, D > 0$, $\Delta_1(x_0, y_0 + r) - \Delta_1(x_0, y_0 - r) \ge \mathcal G_H((x_0, y_0); r)$ and $\Delta_2(x_0 + D, y_0) - \Delta_2(x_0 - D, y_0) \ge \mathcal G_V((x_0, y_0); D)$.*
   - *(b) Fixed aspect-ratio bound (all scales $r \to 0^+$ simultaneously):* *For every $k \in \mathbb Z$, the slice $\Omega_{\mathrm{Lag}}^{(k)}(b) := \{z \in \mathbb R^2 : \exists\, r, D > 0 \text{ with } D/r \in [2^k, 2^{k+1}),\; \mathcal G_H(z; r) \ge \frac12 D,\; \mathcal G_V(z; D) \ge \frac12 r\}$ satisfies*
     $$
     \big|\Omega_{\mathrm{Lag}}^{(k)}(b)\big| \ \le\ 768\,A_V A_H.
     \tag{18.4}
     $$
   - *(c) Full varying-scale `(LRS)` on any rectangle and full unit-cost `(Q0)`:* *For every axis-aligned rectangle $R_0 = [c_1, c_1 + L_1]\times[c_2, c_2 + L_2]$ ($L_1, L_2 > 0$),*
     $$
     \big|\Omega_{\mathrm{Lag}}(b) \cap R_0\big|
     \ \le\ 768\,A_V A_H\left(6 + \log_2^+\!\frac{L_1 L_2}{4608\,A_V A_H}\right).
     \tag{18.5}
     $$
     *Consequently, if $A \le 1$, then for every $\varepsilon \in (0, \frac{1}{16})$ and every Borel probability measure $\mu$ on $[0, 1]^2\times[0, 1]^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$, the Euclidean 2D-doubling reset count $m_{\mathrm{sh}}(u, v)$ (stopping at $r_r \ge \frac14$) obeys*
     $$
     \iint_{[0, 1]^2\times[0, 1]^2} m_{\mathrm{sh}}(u, v)\,d\mu(u, v) \ \le\ 139
     \qquad (\forall\,m_{\mathrm{sw}} = \infty,\ \forall\,\varepsilon > 0).
     \tag{18.6}
     $$
3. *(Global Box-Free, Log-Free Same-Sign Quadrant Bound via Right-Continuous Curved Level Sets)* *Define the $(+, +)$ and $(-, -)$ cross-coupled quadrants*
   $$
   \Omega_{++}(b) \ :=\ \Big\{(x, y) \in \mathbb R^2 : \exists\, u > x,\ v > y \text{ with } u - x \le 4\big(\Delta_1(x, v) - \Delta_1(x, y)\big) \text{ and } v - y \le 4\big(\Delta_2(u, y) - \Delta_2(x, y)\big)\Big\},
   $$
   *and symmetrically $\Omega_{--}(b) := \{(x, y) \in \mathbb R^2 : \exists\, u < x,\ v < y \text{ with } x - u \le 4(\Delta_1(x, y) - \Delta_1(x, v)) \text{ and } y - v \le 4(\Delta_2(x, y) - \Delta_2(u, y))\}$. Then unconditionally on all of $\mathbb R^2$ (independent of $R_0$, with no logarithm and no $m_{\mathrm{sw}}$ dependence),*
   $$
   \big|\Omega_{++}(b)\big| + \big|\Omega_{--}(b)\big| \ \le\ 80\,A_V A_H.
   \tag{18.7}
   $$

*Proof.*
**Part 1.** Anisotropically rescale to $(x_0, y_0) = (0, 0)$ and $D = r = 1$ by defining
$$
\widetilde\Delta_1(\xi, \eta) \ :=\ \frac{\Delta_1(x_0 + D\xi,\, y_0 + r\eta) - \Delta_1(x_0, y_0 - r)}{D},
\qquad
\widetilde\Delta_2(\xi, \eta) \ :=\ \frac{\Delta_2(x_0 + D\xi,\, y_0 + r\eta) - \Delta_2(x_0 - D, y_0)}{r}.
$$
Then $\partial_\xi\widetilde\Delta_1 = \partial_x\Delta_1 \ge 0$, $\partial_\eta\widetilde\Delta_1 = \frac{r}{D}\partial_y\Delta_1 \ge 0$, $\partial_\xi\widetilde\Delta_2 = \frac{D}{r}\partial_x\Delta_2 \ge 0$, and $\partial_\eta\widetilde\Delta_2 = \partial_y\Delta_2 \ge 0$. Since $\det D X = (1 + \partial_x\Delta_1)(1 + \partial_y\Delta_2) - \partial_y\Delta_1\,\partial_x\Delta_2 \equiv 1$, the factors $\frac{r}{D}$ and $\frac{D}{r}$ cancel identically in $\det D\widetilde\Delta$:
$$
\det D\widetilde\Delta \ =\ \partial_\xi\widetilde\Delta_1\,\partial_\eta\widetilde\Delta_2 - \partial_\eta\widetilde\Delta_1\,\partial_\xi\widetilde\Delta_2
\ =\ \det D\Delta \ =\ -(\partial_x\Delta_1 + \partial_y\Delta_2) \ =\ -(\partial_\xi\widetilde\Delta_1 + \partial_\eta\widetilde\Delta_2).
$$
By (18.2), $\widetilde\Delta_1(0, -1) = 0$, $\widetilde\Delta_1(0, 1) \ge \frac12$, $\widetilde\Delta_2(-1, 0) = 0$, and $\widetilde\Delta_2(1, 0) \ge \frac12$.

Fix any $\varepsilon \in (0, \frac{1}{10})$, set $c := \frac12 - \varepsilon$, and choose $\chi \in C_c^\infty((0, \frac12); [0, 1])$ with $\int_0^{1/2}\chi(s)\,ds = c$. Put $\phi(u) := \int_0^u \chi(s)\,ds$ ($u \in \mathbb R$), so $\phi \in C^\infty(\mathbb R)$, $0 \le \phi' \le 1$, $\phi(u) = 0$ for all $u \le 0$, and $\phi(u) = c$ for all $u \ge \frac12$. Set $p := \phi\circ\widetilde\Delta_1$ and $q := \phi\circ\widetilde\Delta_2$ (by density of smooth diffeomorphisms — or directly for $C^1$ maps using standard $C^2$ mollification of $p, q$ — Green's theorem holds for $p\,dq$, since $\det D(p, q) = \partial_\xi(p\,\partial_\eta q) - \partial_\eta(p\,\partial_\xi q)$ in the sense of distributions / exact limit of smoothings). Let $Q := [\xi_-, \xi_+]\times[\eta_-, \eta_+]$ with $\xi_- \in [-2, -1]$, $\xi_+ \in [1, 2]$, $\eta_- \in [-2, -1]$, $\eta_+ \in [1, 2]$. By monotonicity of $\widetilde\Delta_1, \widetilde\Delta_2$ in both coordinates:
- $p(\xi, \eta_-) = 0$ for $\xi \in [\xi_-, 0]$, and $p(\xi, \eta_+) = c$ for $\xi \in [0, \xi_+]$;
- $q(\xi_-, \eta) = 0$ for $\eta \in [\eta_-, 0]$, and $q(\xi_+, \eta) = c$ for $\eta \in [0, \eta_+]$.

Since $0 \le \phi'(\widetilde\Delta_1)\phi'(\widetilde\Delta_2) \le 1$ and $\partial_\xi\widetilde\Delta_1 + \partial_\eta\widetilde\Delta_2 \ge 0$, Green's theorem counterclockwise around $\partial Q$ gives
$$
\iint_Q (\partial_\xi\widetilde\Delta_1 + \partial_\eta\widetilde\Delta_2)\,d\xi\,d\eta
\ \ge\ \iint_Q \phi'(\widetilde\Delta_1)\phi'(\widetilde\Delta_2)(\partial_\xi\widetilde\Delta_1 + \partial_\eta\widetilde\Delta_2)\,d\xi\,d\eta
\ =\ -\iint_Q \det D(p, q)\,d\xi\,d\eta
\ =\ -\oint_{\partial Q} p\,dq.
$$
Expanding $-\oint_{\partial Q} p\,dq$ along the four edges (writing $E_1 := \int_{\xi_-}^0 \partial_\xi\widetilde\Delta_1(t, \eta_+)\,dt$, $E_2 := \int_0^{\xi_+} \partial_\xi\widetilde\Delta_1(t, \eta_-)\,dt$, $E_3 := \int_0^{\eta_+} \partial_\eta\widetilde\Delta_2(\xi_-, s)\,ds$, $E_4 := \int_{\eta_-}^0 \partial_\eta\widetilde\Delta_2(\xi_+, s)\,ds$):
- *Top edge ($+\int_{\xi_-}^{\xi_+} p(\xi, \eta_+)\,\partial_\xi q(\xi, \eta_+)\,d\xi$):* For $\xi \in [\xi_-, 0]$, $p(\xi, \eta_+) = c - \int_\xi^0 \partial_\xi p(t, \eta_+)\,dt \ge c - E_1$, and for $\xi \in [0, \xi_+]$, $p(\xi, \eta_+) = c$; since $p \ge 0$, $p(\xi, \eta_+) \ge (c - E_1)_+$ on $[\xi_-, \xi_+]$. Meanwhile $q(\xi_+, \eta_+) = c$ and $q(\xi_-, \eta_+) = q(\xi_-, 0) + \int_0^{\eta_+} \partial_\eta q(\xi_-, s)\,ds \le E_3$, so $\int_{\xi_-}^{\xi_+} \partial_\xi q(\xi, \eta_+)\,d\xi = q(\xi_+, \eta_+) - q(\xi_-, \eta_+) \ge (c - E_3)_+$. Using $(c - x)_+(c - y)_+ \ge c^2 - c x - c y$ for $c, x, y \ge 0$ yields $\text{Top} \ge c^2 - c E_1 - c E_3$.
- *Bottom edge ($-\int_{\xi_-}^{\xi_+} p(\xi, \eta_-)\,\partial_\xi q(\xi, \eta_-)\,d\xi$):* $p(\cdot, \eta_-) \equiv 0$ on $[\xi_-, 0]$, and on $[0, \xi_+]$ we have $p(\xi, \eta_-) \le p(\xi_+, \eta_-) = \int_0^{\xi_+} \partial_\xi p(t, \eta_-)\,dt \le E_2$, while $\int_0^{\xi_+} \partial_\xi q(\xi, \eta_-)\,d\xi \le c$, so $\text{Bottom} \ge -c E_2$.
- *Right edge ($-\int_{\eta_-}^{\eta_+} p(\xi_+, \eta)\,\partial_\eta q(\xi_+, \eta)\,d\eta$):* Since $q(\xi_+, \eta) \equiv c$ on $[0, \eta_+]$, $\partial_\eta q(\xi_+, \eta) = 0$ on $[0, \eta_+]$, and $p \le c$ gives $\text{Right} \ge -c E_4$.
- *Left edge ($+\int_{\eta_-}^{\eta_+} p(\xi_-, \eta)\,\partial_\eta q(\xi_-, \eta)\,d\eta$):* $\ge 0$.

Putting $M := \iint_{[-2, 2]^2}(\partial_\xi\widetilde\Delta_1 + \partial_\eta\widetilde\Delta_2)\,d\xi\,d\eta$, we therefore have $M \ge c^2 - c(E_1 + E_2 + E_3 + E_4)$ for every $(\xi_-, \xi_+, \eta_-, \eta_+) \in [-2, -1]\times[1, 2]\times[-2, -1]\times[1, 2]$. Integrating over this unit $4$-cube, $\int_1^2 E_1\,d\eta_+ + \int_{-2}^{-1} E_2\,d\eta_- \le \iint_{[-2, 2]^2} \partial_\xi\widetilde\Delta_1$ (the strips $[-2, 0]\times[1, 2]$ and $[0, 2]\times[-2, -1]$ are disjoint) and symmetrically $\int_{-2}^{-1} E_3\,d\xi_- + \int_1^2 E_4\,d\xi_+ \le \iint_{[-2, 2]^2} \partial_\eta\widetilde\Delta_2$. Hence $M \ge c^2 - c M$, i.e. $M \ge \frac{c^2}{1 + c}$. Letting $\varepsilon \downarrow 0$ ($c \to \frac12$) yields $M \ge \frac16$. Changing variables back to $(x, y) = (x_0 + D\xi, y_0 + r\eta)$ ($dx\,dy = D r\,d\xi\,d\eta$) proves (18.3).

**Part 2.**
*(a)* By the variational ODE for $D X_t$ with $g_V', g_H' \ge 0$, we have $a_t \ge 1, d_t \ge 1, b_t \ge 0, c_t \ge 0$ everywhere and $(D X_t)^{-1} = \begin{pmatrix} d_t & -b_t \\ -c_t & a_t \end{pmatrix}$. In Eulerian coordinates $w = (u, v) = X_t(z)$, $y_0(u, v) := (X_t^{-1})_2(u, v)$ satisfies $-\partial_u y_0(u, v) = c_t(X_t^{-1}(u, v)) \ge 0$. Since $y_0(-\infty, v) = v$ and $y_0(+\infty, v) = v - A_V([0, t])$ (after shifting $g_V(t, -\infty) = g_H(t, -\infty) = 0$), FTC gives $\int_{\mathbb R} c_t(X_t^{-1}(u, v))\,du = A_V([0, t])$ identically for every $v \in \mathbb R$. By area preservation of $X_t$, $\frac{d}{dt}\iint_{\mathbb R^2}(a_t - 1)\,dz = \mathbf 1_{T_H}(t)\int_{\mathbb R} g_H'(t, v) A_V([0, t])\,dv = A_V([0, t])\frac{d}{dt} A_H([0, t])$; symmetrically $\frac{d}{dt}\iint_{\mathbb R^2}(d_t - 1)\,dz = A_H([0, t])\frac{d}{dt} A_V([0, t])$. Summing and integrating $t \in [0, 1]$ yields $\iint_{\mathbb R^2}((a_1 - 1) + (d_1 - 1))\,dz = A_V A_H$ identically.

For time elimination, fix $(x_0, y_0) \in \mathbb R^2$ and $r > 0$. Since $b_1(x_0, y) = \int_{T_H} g_H'(t, X_{t, 2}(x_0, y))\,d_t(x_0, y)\,dt$, for each fixed $t \in T_H$ substituting $w := X_{t, 2}(x_0, y)$ ($dw = d_t(x_0, y)\,dy$ with $d_t \ge 1$) maps $[y_0 - r, y_0 + r]$ monotonically onto $[X_{t, 2}(x_0, y_0 - r), X_{t, 2}(x_0, y_0 + r)] \supset [X_{t, 2}(x_0, y_0) - r, X_{t, 2}(x_0, y_0) + r]$, whence
$$
\Delta_1(x_0, y_0 + r) - \Delta_1(x_0, y_0 - r)
\ =\ \int_{y_0 - r}^{y_0 + r} b_1(x_0, y)\,dy
\ =\ \int_{T_H}\int_{X_{t, 2}(x_0, y_0 - r)}^{X_{t, 2}(x_0, y_0 + r)} g_H'(t, w)\,dw\,dt
\ \ge\ \mathcal G_H\big((x_0, y_0); r\big).
$$
Symmetrically (substituting $w = X_{t, 1}(x, y_0)$ with $a_t \ge 1$), $\Delta_2(x_0 + D, y_0) - \Delta_2(x_0 - D, y_0) \ge \mathcal G_V((x_0, y_0); D)$.

*(b)* Fix $k \in \mathbb Z$ and set $f := (a_1 - 1) + (d_1 - 1) \ge 0$ ($\iint_{\mathbb R^2} f = A_V A_H$). For every $z = (x_0, y_0) \in \Omega_{\mathrm{Lag}}^{(k)}(b)$ with witnesses $(r, D)$ obeying $D/r \in [2^k, 2^{k+1})$, Part 2(a) implies (18.2), so Part 1 yields $\iint_{2 R(z; D, r)} f \ge \frac16 D r$. Note $D \le 2\mathcal G_H(z; r) \le 2 A_H$. Define the exact aspect-$2^k$ rectangle $\widetilde R(z) := [x_0 - 2 D, x_0 + 2 D]\times[y_0 - 2\cdot 2^{-k} D, y_0 + 2\cdot 2^{-k} D] \supset 2 R(z; D, r)$ (since $2^{-k} D \ge r$), which has area $|\widetilde R(z)| = 16\cdot 2^{-k} D^2 \le 32 D r$, hence $\iint_{\widetilde R(z)} f \ge \frac{1}{192}|\widetilde R(z)|$. Under the area-preserving diagonal rescaling $(x, y) \mapsto (2^{-k/2} x,\; 2^{k/2} y)$, every $\widetilde R(z)$ becomes an $\ell^\infty$-square $Q(z)$ of side length $s(z) := 4\cdot 2^{-k/2} D \le 8\cdot 2^{-k/2} A_H$ centered at $z$ with $\iint_{Q(z)} f \ge \frac{1}{192}|Q(z)|$. Fix $\eta \in (0, 1)$ and greedily select a pairwise-disjoint sequence $\{Q(z_n)\}_{n \ge 1}$ with $s(z_n) \ge (1 - \eta)\sup\{s(z) : z \in \Omega_{\mathrm{Lag}}^{(k)},\; Q(z) \cap \bigcup_{j < n} Q(z_j) = \emptyset\}$. Since $\sum_n |Q(z_n)| \le 192\iint_{\mathbb R^2} f = 192 A_V A_H < \infty$, we have $s(z_n) \to 0$; hence every $z \in \Omega_{\mathrm{Lag}}^{(k)}$ intersects some $Q(z_n)$ with $s(z_n) \ge (1 - \eta) s(z)$, giving $\|z - z_n\|_\infty \le \frac12(s(z) + s(z_n)) \le \frac{2 - \eta}{2(1 - \eta)} s(z_n)$ and thus $z \in \frac{2 - \eta}{1 - \eta} Q(z_n)$. Summing areas gives $|\Omega_{\mathrm{Lag}}^{(k)}(b)| \le (\frac{2 - \eta}{1 - \eta})^2\cdot 192 A_V A_H$. Letting $\eta \downarrow 0$ proves (18.4).

*(c)* For every $x_0 \in \mathbb R$, $\int_{\mathbb R} b_1(x_0, y)\,dy = \Delta_1(x_0, +\infty) - \Delta_1(x_0, -\infty) = A_H$, and for every $y_0 \in \mathbb R$, $\int_{\mathbb R} c_1(x, y_0)\,dx = \Delta_2(+\infty, y_0) - \Delta_2(-\infty, y_0) = A_V$. Every $(x_0, y_0) \in \Omega_{\mathrm{Lag}}^{(k)}(b)$ obeys $M_y(b_1(x_0, \cdot))(y_0) \ge \frac{1}{2 r}(\Delta_1(x_0, y_0 + r) - \Delta_1(x_0, y_0 - r)) \ge \frac{D}{4 r} \ge \frac14 2^k$ and $M_x(c_1(\cdot, y_0))(x_0) \ge \frac{1}{2 D}(\Delta_2(x_0 + D, y_0) - \Delta_2(x_0 - D, y_0)) \ge \frac{r}{4 D} > \frac18 2^{-k}$. By the 1D centered Hardy–Littlewood weak-$(1, 1)$ inequality on $\mathbb R$ (Besicovitch multiplicity $2$: $|\{M_{1\mathrm{D}} g > \lambda\}| \le \frac{2}{\lambda}\|g\|_{L^1(\mathbb R)}$), integrating over $x_0 \in [c_1, c_1 + L_1]$ gives $|\Omega_{\mathrm{Lag}}^{(k)}(b) \cap R_0| \le 8 L_1 A_H 2^{-k}$, and integrating over $y_0 \in [c_2, c_2 + L_2]$ gives $|\Omega_{\mathrm{Lag}}^{(k)}(b) \cap R_0| \le 16 L_2 A_V 2^k$.

Put $P := \frac{4608 A_V A_H}{L_1 L_2}$. If $P \ge 1$, then $|\Omega_{\mathrm{Lag}}(b) \cap R_0| \le L_1 L_2 \le 4608 A_V A_H = 768\cdot 6 A_V A_H$. If $P < 1$, set $a := \log_2(\frac{48 A_H}{L_2}) < b := \log_2(\frac{L_1}{96 A_V})$ ($b - a = \log_2(1/P) > 0$). Summing over all $k \in \mathbb Z$:
- *Low tail ($k \le \lfloor a\rfloor$):* $\sum_{k \le \lfloor a\rfloor} 16 L_2 A_V 2^k \le 32 L_2 A_V\cdot 2^a = 1536 A_V A_H = 2\cdot 768 A_V A_H$;
- *High tail ($k \ge \lceil b\rceil$):* $\sum_{k \ge \lceil b\rceil} 8 L_1 A_H 2^{-k} \le 16 L_1 A_H\cdot 2^{-b} = 1536 A_V A_H = 2\cdot 768 A_V A_H$;
- *Middle window ($a < k < b$):* contains at most $(b - a) + 1 = 1 + \log_2(1/P)$ integers, each contributing $\le 768 A_V A_H$ by (18.4).
Summing all three regimes gives $|\Omega_{\mathrm{Lag}}(b) \cap R_0| \le 768 A_V A_H(5 + \log_2(1/P))$, proving (18.5) for all $P > 0$.

Finally, let $A \le 1$ and $\mu$ be a Borel probability measure on $[0, 1]^2\times[0, 1]^2$ with $\mu_1, \mu_2 \le \mathrm{Leb}$. Shifting $g_V(t, -\infty) = g_H(t, -\infty) = 0$ (which leaves $X_t v - X_t u$ unchanged), we have $X_a([0, 1]^2) \subset R_0 := [0, 1 + A_H]\times[0, 1 + A_V]$ for all $a \in [0, 1]$, with $L_1 L_2 = (1 + A_H)(1 + A_V) \le (1 + \frac{A}{2})^2 \le \frac94$. Decompose $[0, 1]$ into dyadic cost-time intervals $I_{m, j} = [a, b]$ ($m \ge 0$, $0 \le j < 2^m$, $A(I_{m, j}) = 2^{-m} A \le 2^{-m}$), assigning each completed reset $[\tau_r, \tau_{r+1}]$ to its unique maximal $m$ containing $[\tau_r, \tau_{r+1}]$ (so $t_{\mathrm{mid}}(I_{m, j}) \in (\tau_r, \tau_{r+1})$, giving at most one reset per pair per $I_{m, j}$, exactly as in `refs/neon-notes.md` Theorem 14.1(1)). On each $I_{m, j}$, every pair with an assigned reset satisfies $X_a u \in \Omega_{\mathrm{Lag}}(b|_{I_{m, j}}) \cap R_0$, so by area preservation of $X_a$ and $\mu_1 \le \mathrm{Leb}|_{[0, 1]^2}$, its $\mu$-measure is at most $\min(1,\; |\Omega_{\mathrm{Lag}}(b|_{I_{m, j}}) \cap R_0|)$. For $m \in \{0, 1, 2, 3, 4\}$, $\sum_{m=0}^4 2^m\cdot 1 = 31$. For $m \ge 5$, $x := A_V(I_{m, j}) A_H(I_{m, j}) \le \frac14\cdot 4^{-m} = 4^{-m-1} \le \frac{1}{4096} < \frac{1}{2048}$. Since $x \mapsto x(6 + \log_2\frac{1}{2048 x})$ has derivative $6 - \log_2(2048 x) - \frac{1}{\log 2} > 4.55 > 0$ on $(0, \frac{1}{2048}]$, (18.5) with $L_1 L_2 \le \frac94$ yields
$$
\big|\Omega_{\mathrm{Lag}}(b|_{I_{m, j}}) \cap R_0\big|
\ \le\ 768\cdot 4^{-m-1}\big(6 + \log_2(4^{m+1}/2048)\big)
\ =\ 192\cdot 4^{-m}\,(2 m - 3).
$$
Multiplying by $2^m$ and summing over $m \ge 5$ (using $\sum_{m=5}^\infty 2^{-m} = \frac{1}{16}$ and $\sum_{m=5}^\infty m\,2^{-m} = \frac38$) gives $192\sum_{m=5}^\infty (2 m - 3) 2^{-m} = 192\cdot\frac{9}{16} = 108$, hence $\iint m_{\mathrm{sh}}\,d\mu \le 31 + 108 = 139$, proving (18.6).

**Part 3.** Shift $g_V(t, -\infty) = g_H(t, -\infty) = 0$ so $0 \le \Delta_1 \le A_H$ and $0 \le \Delta_2 \le A_V$. Put $I_a := \iint_{\mathbb R^2}(a_1 - 1)\,dz$ and $I_d := \iint_{\mathbb R^2}(d_1 - 1)\,dz$ ($I_a + I_d = A_V A_H$ by Part 2(a)). Define the open 1D rising-sun fold set
$$
B_{\mathrm{fold}, 2} \ :=\ \Big\{(x, y) \in \mathbb R^2 : \exists\, x' > x \text{ with } 8\Delta_1(x', y) - x' > 8\Delta_1(x, y) - x\Big\}.
$$
By Riesz's 1D Rising-Sun Lemma on each horizontal line $y$ and Tonelli, $|B_{\mathrm{fold}, 2}| \le 8\iint_{\mathbb R^2} \partial_x\Delta_1(x, y)\,dx\,dy = 8 I_a$. Put $G := \mathbb R^2 \setminus B_{\mathrm{fold}, 2}$ and $w(x, y) := 4\Delta_1(x, y) - x$. For every $(x, y) \in G$ and every $x' > x$, we have $8(\Delta_1(x', y) - \Delta_1(x, y)) \le x' - x$, hence
$$
w(x', y) - w(x, y) \ =\ 4\big(\Delta_1(x', y) - \Delta_1(x, y)\big) - (x' - x) \ \le\ -\frac12(x' - x) \ <\ 0.
$$
Consequently: (i) defining $x_w(y) := \sup\{x' \in \mathbb R : w(x', y) \ge w\}$ (finite for all $(w, y) \in \mathbb R^2$ since $0 \le \Delta_1 \le A_H$ gives $-w \le x_w(y) \le 4 A_H - w$), every $(x, y) \in G$ satisfies $x = x_{w(x, y)}(y)$; and (ii) for each fixed $y$, $x \mapsto w(x, y)$ expands distances on the slice $G_y := \{x : (x, y) \in G\}$ by at least $\frac12$ ($|w(x_2, y) - w(x_1, y)| \ge \frac12|x_2 - x_1|$).

Because $\Delta_1$ is nondecreasing in $y$ and continuous in $(x, y)$, for each fixed $w \in \mathbb R$ the function $y \mapsto x_w(y)$ is nondecreasing and right-continuous (if $y_n \downarrow y$, then $x_w(y_n) \downarrow x_* \ge x_w(y)$ with $w(x_*, y) = \lim w(x_w(y_n), y_n) = w$, forcing $x_* = x_w(y)$), and $(w, y) \mapsto x_w(y)$ is Borel (as $\{x_w(y) \ge c\} = \bigcap_{n \ge 1}\bigcup_{q \in \mathbb Q,\, q > c - 1/n}\{4\Delta_1(q, y) - q \ge w\}$). Fix $\eta > 0$ and set $G_w(y) := 4(1 + \eta)\Delta_2(x_w(y), y)$ (nondecreasing, right-continuous, valued in $[0, 4(1 + \eta) A_V]$) and $E_\eta(w) := \{y \in \mathbb R : \exists\, v > y \text{ with } G_w(v) - v > G_w(y) - y\} = \bigcup_{q \in \mathbb Q}\{y < q : G_w(q) - q > G_w(y) - y\}$ (jointly Borel in $(w, y)$).

If $(x, y) \in \Omega_{++}(b) \cap G$ with witnesses $u > x, v > y$ and $w := w(x, y)$, then $4\Delta_1(u, v) - u \ge 4\Delta_1(x, v) - u \ge 4\Delta_1(x, y) - x = w$, so $x_w(v) \ge u$; since $x = x_w(y)$ and $\Delta_2$ is nondecreasing in both coordinates, $G_w(v) - G_w(y) \ge 4(1 + \eta)(\Delta_2(u, y) - \Delta_2(x, y)) \ge (1 + \eta)(v - y) > v - y$, whence $y \in E_\eta(w)$.

We verify the right-continuous 1D Rising-Sun Lemma on $E_\eta(w)$: $M(y) := \sup_{v \ge y}(G_w(v) - v)$ is nonincreasing and $1$-Lipschitz continuous (for $y_1 < y_2$, $\sup_{v \in [y_1, y_2]}(G_w(v) - v) \le G_w(y_2) - y_1 \le M(y_2) + (y_2 - y_1)$). Writing $H(y) := G_w(y) - y$, $E_\eta(w) = \{y : H(y) < M(y)\}$ is open (if $H(y_0) < M(y_0) - 2\rho$, monotonicity covers $(y_0 - \rho, y_0]$ and right-continuity of $G_w$ plus continuity of $M$ covers $[y_0, y_0 + \delta)$), and every connected component $(a_i, b_i)$ has $b_i - a_i \le 4(1 + \eta) A_V < \infty$ with $a_i, b_i \notin E_\eta(w)$. Moreover $M(a_i) = M(b_i)$: otherwise picking $c \in (a_i, b_i)$ with $M(c) > M(b_i)$, a sequence $v_n \in [c, b_i]$ with $H(v_n) \to M(c)$ has a convergent subsequence $v_{n_j} \to v_* \in [c, b_i]$ satisfying $H(v_*) \ge \limsup H(v_{n_j}) = M(c) \ge M(v_*)$ (by monotonicity from below and right-continuity from above), forcing $v_* \notin E_\eta(w)$, hence $v_* = b_i$ and $M(b_i) = H(b_i) \ge M(c) > M(b_i)$, contradiction. Therefore $G_w(b_i) - b_i = G_w(a_i) - a_i$ on every component, so $|E_\eta(w)| = \sum_i(G_w(b_i) - G_w(a_i)) \le 4(1 + \eta)(F_+(4 A_H - w) - F_-(-w))$, where $F_\pm(u) := \Delta_2(u, \pm\infty) \in [0, A_V]$ are nondecreasing with $F_\pm(-\infty) = 0, F_\pm(+\infty) = A_V$ (using $-w \le x_w(y) \le 4 A_H - w$).

By the $\frac12$-expansion property on each slice $G_y$ and Tonelli,
$$
\big|\Omega_{++}(b) \cap G\big|
\ \le\ 2\int_{\mathbb R} |E_\eta(w)|\,dw
\ \le\ 8(1 + \eta)\lim_{R\to\infty}\int_{-R}^{R}\Big(\big(F_+(4 A_H - w) - F_+(-w)\big) + \big(F_+(-w) - F_-(-w)\big)\Big)\,dw
$$
$$
=\ 8(1 + \eta)\left(4 A_V A_H + \iint_{\mathbb R^2}\partial_y\Delta_2(u, y)\,du\,dy\right)
\ =\ 8(1 + \eta)\big(4 A_V A_H + I_d\big).
$$
Letting $\eta \downarrow 0$ and adding $|B_{\mathrm{fold}, 2}| \le 8 I_a$ yields $|\Omega_{++}(b)| \le 32 A_V A_H + 8(I_a + I_d) = 40 A_V A_H$. Reflecting $(x, y) \mapsto (-x, -y)$ and $\Delta_i \mapsto -\Delta_i(-\cdot, -\cdot)$ gives $|\Omega_{--}(b)| \le 40 A_V A_H$, proving (18.7). $\square$

---

### 18.2 General Non-Monotone $m_{\mathrm{sw}} = \infty$ Structural Tools and Exact Obstructions [PROVED — 2026-11-27 04:23 EST]

Turning to general **non-monotone** pure $S_V + S_H$ flows on $\mathbb T^2$ and $\mathbb Z_N^2$, we record five exact structural results and obstructions mapping the open core of Sub-regime 2D and `(COMB-TV)`.

**Theorem 18.2 (Sharp Degree-1 TV & Pushforward Bounds, $4$-Step $M$-Oscillation Trap, Sharp Cone-Tilting, and Discrete Matrix / $L^2$ / $K = 1$ Laws).**
1. *(Degree-1 TV, Image-Pushforward, and $4$-Step $L^1$-Jacobian Blowup)*
   - *(a) Sharp constant-$1$ degree-$1$ TV bound (with arbitrary critical sets):* *For every smooth map $\Theta \in C^\infty(\mathbb T^2; \mathbb T^2)$ of topological degree $1$,*
     $$
     \|\Theta_\#\mathrm{Leb} - \mathrm{Leb}\|_{\mathrm{TV}} \ \le\ \frac12\iint_{\mathbb T^2} |\det D\Theta(z) - 1|\,dz.
     \tag{18.8}
     $$
     *In particular, for any 2-step fiber map $F(u, v) := (u,\; v - v_1(u - h_1(v)))$ ($\mathrm{TV}(v_1) = A_{V_1}$, $\mathrm{TV}(h_1) = A_{H_1}$) and every Borel set $S \subset \mathbb T^2$, $|F^{-1}(S)| \le |S| + \frac12 A_{V_1} A_{H_1}$ (strictly sharpening `refs/neon-notes.md` eq. (13.8)'s $2|S| + 4 a_2 b_1$).*
   - *(b) 3-line Image-Pushforward Lemma:* *For every continuous map $\Psi : \mathbb T^2 \to \mathbb T^2$ with $\|\Psi_\#\mathrm{Leb} - \mathrm{Leb}\|_{\mathrm{TV}} \le \varepsilon$ and every Borel set $E \subset \mathbb T^2$, $|\Psi(E)| \ge |E| - \varepsilon$ (independent of $\|D\Psi\|_\infty$); if moreover $\Psi$ is a homeomorphism, then $\big||\Psi(E)| - |E|\big| \le \varepsilon$.*
   - *(c) Exact $m_{\mathrm{sw}} = 4$ midpoint factorization and smooth $M$-oscillation trap:* *For any $4$-step pure $S_V + S_H$ flow $X = H_2\circ V_2\circ H_1\circ V_1$ on $\mathbb T^2$ parametrized by midpoint $(u, v) := (H_1\circ V_1)(x_0, y_0)$, the map $\Theta(u, v) := (X_{1, 1}(x_0, y_0), y_0) = (u + h_2(v + v_2(u)),\; v - v_1(u - h_1(v)))$ obeys the exact Jacobian identity*
     $$
     \det D\Theta(u, v) - 1 \ =\ h_2'(\tilde v)\,v_2'(u) + v_1'(\tilde u)\,h_1'(v) + h_2'(\tilde v)\,v_1'(\tilde u)\,\det D\Phi(u, v),
     \tag{18.9}
     $$
     *where $(\tilde u, \tilde v) = \Phi(u, v) := (u - h_1(v),\; v + v_2(u))$. However, for every $\delta \in (0, \frac18)$ and every even integer $M \ge 4$, there exist $C^\infty$ periodic shears $v_1, h_1, v_2, h_2 \in C^\infty(\mathbb T)$ of costs $\le \delta$ each ($A_V, A_H \le 2\delta$) such that*
     $$
     \iint_{\mathbb T^2} |\det D\Theta(u, v) - 1|\,du\,dv \ \ge\ \frac{5\pi\sqrt{3}}{972}\,M\,\delta^2 \ >\ 0.0279\,M\,\delta^2 \ \xrightarrow{M\to\infty}\ \infty,
     \tag{18.10}
     $$
     *proving that (18.8) fails to control $\|(\Psi_{0, 1})_\#\mathrm{Leb} - \mathrm{Leb}\|_{\mathrm{TV}}$ already at $m_{\mathrm{sw}} = 4$ (even before the 6-epoch blowup of `refs/neon-notes.md` eq. (14.6)).*
2. *(Sharp Variational Cone-Tilting, Discrete Double-Commutator Identity, $L^2$-Blowup Obstruction, and Exact $K = 1$ Base Cases)*
   - *(a) Sharp vertical-shear cone-tilting inequality:* *For every $w \in L^2(\mathbb T^2)$ and every smooth vertical shear $V(x, y) = (x,\; y + g_V(x))$ with $S := \|g_V'\|_{L^\infty(\mathbb T)} < \infty$, the Riesz cone energy $\mathcal Q(f) := \sum_{k \in \mathbb Z^2\setminus\{0\}} \frac{k_2^2}{k_1^2 + k_2^2}|\hat f(k)|^2$ obeys*
     $$
     \mathcal Q(w\circ V^{-1}) \ \le\ \left(\frac{S + \sqrt{S^2 + 4}}{2}\right)^2 \mathcal Q(w) \ =\ e^{2\operatorname{arsinh}(S/2)}\,\mathcal Q(w) \ \le\ e^S\,\mathcal Q(w),
     \tag{18.11}
     $$
     *with exact sharpness attained for linear shears $g_V(x) = S x$ ($S \in \mathbb Z_{\ge 1}$) by single Fourier modes with $k_1/k_2 \to \frac{S + \sqrt{S^2 + 4}}{2}$.*
   - *(b) Exact discrete matrix double-commutator identity and $L^2$-blowup obstruction on $\mathbb Z_N^2$:* *For any composition $P = S_m\cdots S_1$ of $K_V$ elementary vertical shifts $V_{I_a}$ (at indices $t_a$) and $K_H$ elementary horizontal shifts $H_{J_b}$ (at indices $s_b$) on $\mathbb Z_N^2$ (with permutation matrices on $\mathbb C^N\otimes\mathbb C^N$, shift operators $\mathcal T_x = T_x\otimes I_y$, $\mathcal T_y = I_x\otimes T_y$, and multiplicity matrix $M_{x, y} := (\langle x|\otimes\langle\mathbf 1|)\,P\,(|\mathbf 1\rangle\otimes|y\rangle)$), the mixed difference $D_x M D_y^*$ satisfies the exact $K_V K_H$-term operator identity*
     $$
     M_{x+1, y+1} - M_{x+1, y} - M_{x, y+1} + M_{x, y}
     \ =\ \big(\langle x|\otimes\langle\mathbf 1|\big)\left(\sum_{s_b < t_a} P_{> t_a}[\mathcal T_x^{-1}, V_{I_a}] P_{(s_b, t_a)}[H_{J_b}, \mathcal T_y] P_{< s_b} + \sum_{s_b > t_a} P_{> s_b}[H_{J_b}, \mathcal T_y] P_{(t_a, s_b)}[\mathcal T_x^{-1}, V_{I_a}] P_{< t_a}\right)\big(|\mathbf 1\rangle\otimes|y\rangle\big).
     \tag{18.12}
     $$
     *However, for every $N \ge 4$ and $2 \le K \le \lfloor(N + 1)/2\rfloor$, the $2$-step discrete shear-rotation $H\circ V$ with $K_V = K - 1$ and $K_H = 2 K - 2$ satisfies $\|M - J_N\|_F^2 \ge K(K - 1)^2 = \frac{K}{2} K_V K_H$ while $\#\mathrm{empty}(y_0, X_1) \le 2 K_V K_H$, proving that no $L^2$/Frobenius bound can establish `(COMB-TV)`.*
   - *(c) Exact sharp base cases $\min(K_V, K_H) = 1$ and universal fold-to-empty bound:* *For every composition $X$ of $K_V$ elementary vertical shifts and $K_H$ elementary horizontal shifts on $\mathbb Z_N^2$, $\#\mathcal M_{\mathrm{fold}}^{\mathrm{ep}}(y_0, X_1) \le 2\,\#\mathrm{empty}(y_0, X_1)$ unconditionally, and whenever $K_V = 1$ (arbitrary $K_H \ge 0$) or $K_H = 1$ (arbitrary $K_V \ge 0$),*
     $$
     \#\mathrm{empty}(y_0, X_1) \ \le\ 2 K_V K_H,
     \qquad
     \#\mathcal M_{\mathrm{fold}}^{\mathrm{ep}}(y_0, X_1) \ \le\ 4 K_V K_H.
     \tag{18.13}
     $$

*Proof.*
**Part 1.**
*(a)* Let $Z := \{z \in \mathbb T^2 : \det D\Theta(z) = 0\}$ and $C_{\mathrm{val}} := \Theta(Z)$ ($|C_{\mathrm{val}}| = 0$ by Sard's theorem). Decompose $\nu := \Theta_\#\mathrm{Leb} = \nu_{\mathrm{ac}} + \nu_{\mathrm{sing}}$ with $\nu_{\mathrm{ac}} := \Theta_\#(\mathrm{Leb}|_{\mathbb T^2\setminus Z})$ and $\nu_{\mathrm{sing}} := \Theta_\#(\mathrm{Leb}|_Z) \perp \mathrm{Leb}$. Then $\|\nu - \mathrm{Leb}\|_{\mathrm{TV}} = \frac12(\nu_{\mathrm{sing}}(\mathbb T^2) + \iint_{\mathbb T^2}|\rho_{\mathrm{ac}}(q) - 1|\,dq)$. First, $\nu_{\mathrm{sing}}(\mathbb T^2) = |Z| = \iint_Z |\det D\Theta - 1|\,dz$. Second, for every regular value $q \notin C_{\mathrm{val}}$, $\rho_{\mathrm{ac}}(q) = \sum_{w \in \Theta^{-1}(q)} |\det D\Theta(w)|^{-1}$ and $1 = \deg(\Theta) = \sum_{w \in \Theta^{-1}(q)} \frac{\det D\Theta(w)}{|\det D\Theta(w)|}$, so $|\rho_{\mathrm{ac}}(q) - 1| \le \sum_{w \in \Theta^{-1}(q)} \frac{|1 - \det D\Theta(w)|}{|\det D\Theta(w)|}$. Integrating over $\mathbb T^2\setminus C_{\mathrm{val}}$ by the smooth area formula yields $\iint |\rho_{\mathrm{ac}} - 1|\,dq \le \iint_{\mathbb T^2\setminus Z} |\det D\Theta - 1|\,dz$. Summing both pieces proves (18.8). For $F(u, v) = (u,\; v - v_1(u - h_1(v)))$, $\det D F(u, v) - 1 = v_1'(u - h_1(v)) h_1'(v)$, whose $L^1(\mathbb T^2)$ norm equals $A_{V_1} A_{H_1}$ (changing variables $\tilde u = u - h_1(v)$), giving $|F^{-1}(S)| - |S| \le \|F_\#\mathrm{Leb} - \mathrm{Leb}\|_{\mathrm{TV}} \le \frac12 A_{V_1} A_{H_1}$.

*(b)* The image $\Psi(E)$ is analytic, hence Lebesgue measurable since $\Psi$ is continuous. Because $E \subset \Psi^{-1}(\Psi(E))$, we have $|E| \le |\Psi^{-1}(\Psi(E))| = (\Psi_\#\mathrm{Leb})(\Psi(E)) \le |\Psi(E)| + \varepsilon$, giving $|\Psi(E)| \ge |E| - \varepsilon$. If $\Psi$ is a homeomorphism, then $\Psi^{-1}(\Psi(E)) = E$, whence $|\Psi(E)| - |E| = \mathrm{Leb}(\Psi(E)) - (\Psi_\#\mathrm{Leb})(\Psi(E)) \le \varepsilon$ as well.

*(c)* Direct differentiation of $\Theta(u, v) = (u + h_2(v + v_2(u)),\; v - v_1(u - h_1(v)))$ yields
$$
\det D\Theta \ =\ (1 + h_2'(\tilde v) v_2'(u))(1 + v_1'(\tilde u) h_1'(v)) + h_2'(\tilde v) v_1'(\tilde u)
\ =\ 1 + h_2'(\tilde v) v_2'(u) + v_1'(\tilde u) h_1'(v) + h_2'(\tilde v) v_1'(\tilde u)(1 + h_1'(v) v_2'(u)),
$$
which is (18.9) since $\det D\Phi = 1 + h_1'(v) v_2'(u)$. For the $M$-oscillation trap, fix $\delta \in (0, \frac18)$ and even $M \ge 4$; put $\beta := \frac12\delta$, $\eta_1 = \eta_u := \frac{\delta}{32 M} = \frac{\beta}{16 M}$, and $\eta_2 := \frac{\delta}{8 M}$. Let $\sigma(s) := \frac{e^{-1/s}}{e^{-1/s} + e^{-1/(1-s)}} \in C^\infty(\mathbb R; [0, 1])$ on $(0, 1)$ ($\sigma \equiv 0$ on $(-\infty, 0]$, $\sigma \equiv 1$ on $[1, \infty)$), and define $\rho(t) := \frac{10}{9}\sigma(10 t)$ on $[0, 0.1]$, $\frac{10}{9}$ on $[0.1, 0.9]$, $\frac{10}{9}\sigma(10(1 - t))$ on $[0.9, 1]$, and $0$ elsewhere; since $\sigma(s) + \sigma(1 - s) = 1$, $\int_0^1 \rho = \frac{10}{9}(0.05 + 0.8 + 0.05) = 1$, and $r(u) := \int_0^u \rho$ rises linearly from $\frac{1}{18}$ to $\frac{17}{18}$ with slope $\frac{10}{9}$ on $[0.1, 0.9]$. Define the $1$-periodic $C^\infty$ bump $B_{\eta, H}(s)$ equal to $H r(s/\eta)$ on $[0, \eta]$, $H$ on $[\eta, \frac12]$, $H(1 - r((s - \frac12)/\eta))$ on $[\frac12, \frac12 + \eta]$, and $0$ on $[\frac12 + \eta, 1]$ ($\mathrm{TV}(B_{\eta, H}) = 2 H$). Set $h_1 := B_{\eta_1, \beta}$, $v_1 := B_{\eta_u, \beta}$, $h_2 := B_{\eta_2, \beta}$ (each of cost $2\beta = \delta$), and $v_2(u) := \frac{\delta}{8 M}\sin(\frac{2\pi M u}{\beta})\,\chi(u)$ with $\chi \in C_c^\infty((0, \beta); [0, 1])$ equal to $1$ on $[\frac14\beta, \frac34\beta]$ and $\int_0^\beta |\chi'| = 2$; then $\int_0^\beta |v_2'| \le \frac{\pi\delta}{4} + \frac{\delta}{4 M} < 0.85\delta < \delta$. Consider $R := \{(u, v) \in [\frac14\beta, \frac34\beta]\times[0, \eta_1] : \frac{2\pi M u}{\beta} \bmod 2\pi \in [\frac{\pi}{12}, \frac{\pi}{6}],\; u - h_1(v) \in [0.1\eta_u, 0.9\eta_u]\}$. On $R$: (i) $h_1(v) \in [\frac14\beta - \frac{\beta}{64}, \frac34\beta] \subset [\frac{1}{18}\beta, \frac{17}{18}\beta]$, forcing $v \in [0.1\eta_1, 0.9\eta_1]$ and $h_1'(v) = \frac{10}{9}\frac{\beta}{\eta_1} > 0$; (ii) $v_1'(\tilde u) = \frac{10}{9}\frac{\beta}{\eta_u} > 0$; (iii) $v_2(u) \in [0.0323\frac{\delta}{M}, 0.0625\frac{\delta}{M}]$ and $v \in [0.0031\frac{\delta}{M}, 0.0282\frac{\delta}{M}]$, so $v + v_2(u) \in [0.035\frac{\delta}{M}, 0.091\frac{\delta}{M}] \subset [0.1\eta_2, 0.9\eta_2]$, giving $h_2'(\tilde v) = \frac{10}{9}\frac{\beta}{\eta_2} = \frac{40}{9} M > 0$; and (iv) $v_2'(u) = \frac{\pi}{2}\cos(\frac{2\pi M u}{\beta}) \ge \frac{\pi\sqrt{3}}{4} > 0$. All four terms in (18.9) are strictly positive on $R$. Substituting $\tilde u = u - h_1(v)$ in $v$ gives $\int_{\{v : (u, v) \in R\}} v_1'(\tilde u) h_1'(v)\,dv = \int_{0.1\eta_u}^{0.9\eta_u} v_1' = \frac{8}{9}\beta = \frac49\delta$; integrating over the $\frac{M}{2}$ active periods in $[\frac14\beta, \frac34\beta]$ (total $u$-measure $\frac{M}{2}\cdot\frac{1}{24}\cdot\frac{\beta}{M} = \frac{\delta}{96}$) gives $\iint_R |\det D\Theta - 1| \ge \frac{\delta}{96}\cdot\frac{4}{9}\delta\cdot\frac{40}{9} M\cdot\frac{\pi\sqrt{3}}{4} = \frac{5\pi\sqrt{3}}{972} M\delta^2$, proving (18.10).

**Part 2.**
*(a)* For any $f \in L^2(\mathbb T^2)$, Plancherel gives $\mathcal Q(f) = \sup_{\phi \in C^\infty(\mathbb T^2)} (2\operatorname{Re}\langle f, -\partial_y\phi\rangle - \|\nabla\phi\|_{L^2}^2)$. For $f = w\circ V^{-1}$ and any $\phi \in C^\infty(\mathbb T^2)$, set $\tilde\phi := \phi\circ V \in C^\infty(\mathbb T^2)$. Because $V$ is area-preserving and $(\partial_y\phi)\circ V = \partial_y\tilde\phi$, $\langle w\circ V^{-1}, -\partial_y\phi\rangle = \langle w, -\partial_y\tilde\phi\rangle$. Pointwise at $(x, y)$, $|\nabla\phi(V(x, y))|^2 = (\partial_x\tilde\phi - s\,\partial_y\tilde\phi)^2 + (\partial_y\tilde\phi)^2$ with $s := g_V'(x)$ ($|s| \le S$). The symmetric matrix $\begin{pmatrix} 1 & -s \\ -s & 1 + s^2 \end{pmatrix}$ has determinant $1$ and trace $2 + s^2$, so its smaller eigenvalue is $\frac{2 + s^2 - |s|\sqrt{s^2 + 4}}{2} = (\frac{2}{|s| + \sqrt{s^2 + 4}})^2 \ge (\frac{2}{S + \sqrt{S^2 + 4}})^2 =: \lambda_S$. Hence $\|\nabla\phi\|_{L^2}^2 \ge \lambda_S\|\nabla\tilde\phi\|_{L^2}^2$. Substituting $\psi := \lambda_S\tilde\phi$ gives $2\operatorname{Re}\langle w\circ V^{-1}, -\partial_y\phi\rangle - \|\nabla\phi\|_{L^2}^2 \le \lambda_S^{-1}(2\operatorname{Re}\langle w, -\partial_y\psi\rangle - \|\nabla\psi\|_{L^2}^2) \le \lambda_S^{-1}\mathcal Q(w)$. Taking $\sup_\phi$ and noting $\frac{S + \sqrt{S^2 + 4}}{2} = e^{\operatorname{arsinh}(S/2)} \le e^{S/2}$ proves (18.11). Sharpness follows for $g_V(x) = S x$ and $w(x, y) = e^{2\pi i(k_1 x + k_2 y)}$, where $\mathcal Q(w\circ V^{-1})/\mathcal Q(w) = \frac{t^2 + 1}{(t - S)^2 + 1}$ ($t = k_1/k_2$) achieves maximum $t_*^2 = \lambda_S^{-1}$ at $t_* = \frac{S + \sqrt{S^2 + 4}}{2}$.

*(b)* On $\mathbb C^N\otimes\mathbb C^N$, $(\langle x|\otimes\langle\mathbf 1|)(\mathcal T_x^{-1} - I) P (\mathcal T_y - I)(|\mathbf 1\rangle\otimes|y\rangle) = M_{x+1, y+1} - M_{x+1, y} - M_{x, y+1} + M_{x, y}$. Since $(\mathcal T_x^{-1} - I)(|\mathbf 1\rangle\otimes\cdot) = 0$, $(\cdot\otimes\langle\mathbf 1|)(\mathcal T_y - I) = 0$, $[\mathcal T_x^{-1}, H_{J_b}] = 0$, $[\mathcal T_y, V_{I_a}] = 0$, and $[\mathcal T_y, [\mathcal T_x^{-1}, V_{I_a}]] = 0$, commuting $\mathcal T_x^{-1}$ from left to right via the discrete Leibniz rule gives $\sum_a P_{> t_a}[\mathcal T_x^{-1}, V_{I_a}] P_{< t_a}(\mathcal T_y - I)$, and then commuting $\mathcal T_y$ from right to left across $P_{< t_a}$ and $P_{> t_a}$ yields (18.12). For the $L^2$-blowup witness, let $V$ shift column $x = j$ up by $+j$ for $0 \le j < K$ ($V = \prod_{j=1}^{K-1} V_{[j, K)}^+$, so $K_V = K - 1$) and let $H$ shift row $y$ left by $-y$ for $0 \le y \le 2 K - 2$ ($H = \prod_{j=1}^{2 K - 2} H_{[j, 2 K - 1)}^-$, so $K_H = 2 K - 2$). For every $(x_0, y_0) \in \{0, \dots, K - 1\}^2$, $y_1 = y_0 + x_0 \le 2 K - 2$, so $X_1(x_0, y_0) = x_0 - y_1 \equiv -y_0 \pmod N$. Hence $M_{-y_0, y_0} \ge K$ for all $K$ rows $y_0 \in \{0, \dots, K - 1\}$, giving $\|M - J_N\|_F^2 \ge K(K - 1)^2 = \frac{K}{2} K_V K_H$.

*(c)* For any bijection $X$ on $\mathbb Z_N^2$, $n\,\mathbf 1_{\{n \ge 2\}} \le 2(n - 1)_+$ for all integers $n \ge 0$ and $\sum_{y_0, x}(M_{x, y_0} - 1)_+ = \sum_{y_0, x}(1 - M_{x, y_0})_+ = \#\mathrm{empty}$, giving $\#\mathcal M_{\mathrm{fold}}^{\mathrm{ep}} \le 2\,\#\mathrm{empty}$. If $K_V = 1$, $X = H_{\mathrm{after}}\circ V_I\circ H_{\mathrm{before}}$; since $H_{\mathrm{before}}$ permutes each row $y_0$ internally, $\#\mathrm{empty}$ equals that of $H_{\mathrm{after}}\circ V_I$. Writing $H_{\mathrm{after}}(x, y) = (x + h(y), y)$ with lifted $h : \mathbb Z_N \to \mathbb Z$ of variation $\sum_{y \in \mathbb Z_N}|h(y + 1) - h(y)| \le 2 K_H$, each row $y_0$ shifts $I$ by $\Delta h(y_0) := h(y_0 + \varepsilon) - h(y_0)$ relative to $I^c$, creating $|I\setminus(I + \Delta h(y_0))| \le |\Delta h(y_0)|$ empty columns; summing over $y_0$ gives $\#\mathrm{empty} \le 2 K_H$. If $K_H = 1$, $X = V_{\mathrm{after}}\circ H_J\circ V_{\mathrm{before}}$; $V_{\mathrm{after}}$ fixes $X_1$, and $V_{\mathrm{before}}(x_0, y_0) = (x_0, y_0 + v(x_0))$ has lifted variation $\sum_{x_0}|v(x_0 + 1) - v(x_0)| \le 2 K_V$. Setting $E_{y_0} := \{x_0 : y_0 + v(x_0) \bmod N \in J\}$, $H_J$ creates $|E_{y_0}\setminus(E_{y_0} + \delta)| = \frac12\sum_{x_0}|\mathbf 1_{E_{y_0}}(x_0 + 1) - \mathbf 1_{E_{y_0}}(x_0)|$ empty columns in row $y_0$. Summing over $y_0$ first gives $\sum_{y_0}|\mathbf 1_J(y_0 + v(x_0 + 1)) - \mathbf 1_J(y_0 + v(x_0))| = |(J - v(x_0 + 1))\triangle(J - v(x_0))| \le 2|v(x_0 + 1) - v(x_0)|$, yielding $\#\mathrm{empty} \le \sum_{x_0}|v(x_0 + 1) - v(x_0)| \le 2 K_V$, proving (18.13). $\square$

---

### 18.3 Verification Suite & Deep Sub-regime 2D / `(STOPPED-ENERGY)` Diagnostics [NUMERICAL / HEURISTIC — 2026-11-27 04:23 EST]

#### 1. Reproducible Verification (`scripts/verify_sec18.c`) `[NUMERICAL]`
Compiled with `clang -O2 -Wall -Wextra -Werror -lm` (`0` warnings, `TOTAL VIOLATIONS: 0`):
- **Test 1 (Theorem 18.1):** Exact unit-cost dyadic sum $31 + 192\sum_{m=5}^{200}(2 m - 3) 2^{-m} = 139.0000000000$. On a $16$-epoch multi-scale monotone flow ($A_V = A_H = 0.06$, $240\times 240$ grid): $\iint((a_1 - 1) + (d_1 - 1))/(A_V A_H) = 1.00000$, `729` time-elimination checks (`0` violations), `253` `(MONO-BOX)` checks with $\min \iint_{2 R}(a_1 + d_1 - 2)/(D r) = 0.6667 \ge \frac16 = 0.1667$ (`0` violations), $|\Omega_{\mathrm{Lag}}|/(A_V A_H) = 1.408$, and $(|\Omega_{++}| + |\Omega_{--}|)/(A_V A_H) = 4.109 \le 80.0$.
- **Test 2 (Theorem 18.2(1)):** On a folding 2-step fiber map $F(u, v) = (u, v - 0.06\sin(6\pi(u - 0.06\sin(6\pi v))))$ ($A_{V_1} = A_{H_1} = 0.72$), $\mathrm{TV} = 0.25912 \le \frac12\iint|\det D F - 1| = \frac12 A_{V_1} A_{H_1} = 0.25920$ (nearly saturated!) and $|F([0, \frac14]^2)| = 0.06915 \le 0.0625 + \mathrm{TV} = 0.32162$. On the explicit $C^\infty$ 4-step $M$-oscillation trap ($\delta = 0.08$, $M \in \{4, 8, 16\}$): $\mathrm{TV}(v_2)/\delta \in \{0.3911, 0.3789, 0.3761\} < 1$ and $\iint_{\mathrm{strip}}|\det D\Theta - 1|/(M\delta^2) \in \{0.0587, 0.0557, 0.0542\} \ge 0.0279 > 0.022$.
- **Test 3 (Theorem 18.2(2)):** Across $S \in \{0.5, 1.0, 2.0, 4.0\}$, the cone-tilting bound $(\frac{S + \sqrt{S^2 + 4}}{2})^2 \in \{1.6404, 2.6180, 5.8284, 17.9443\} \le e^S$ matched linear-shear mode maxima to all $4$ digits (`0` violations) and bounded nonlinear $\frac{S}{2\pi}\sin(2\pi x)$ shears ($\le 0.6028\times$ bound). Across $100$ random words each on $\mathbb Z_{16}^2$ for $(K_V, K_H) = (1, 12)$ and $(12, 1)$, $\max\#\mathrm{empty} = 18 \le 24$ and $\#\mathcal M_{\mathrm{fold}}^{\mathrm{ep}} \le 2\,\#\mathrm{empty}$ (`0` violations). On $\mathbb Z_{32}^2$ ($K = 4, 8, 12$), the $2$-step $L^2$-blowup witness attained $\|M - J_N\|_F^2/(K_V K_H) \in \{4.22, 7.43, 10.74\}$ while $\#\mathrm{empty} \le 2 K_V K_H$. On $\mathbb Z_8^2$ ($K_V = K_H = 3$), the exact double-commutator identity (18.12) matched to `max|LHS - RHS| = 0.00e+00`.

#### 2. Extended Adversarial Diagnostics on Sub-regime 2D, Exact Multi-Unit `(COMB-TV)`, and `(STOPPED-ENERGY)` (`scratch/probe_sec18_*.c`, `scratch/test_span_and_exact.c`, `scratch/test_stopped_energy.c`) `[NUMERICAL / HEURISTIC]`
1. **Direct double resonant jump-riding stress test inside the open window (17.7):** Across $5$ adversarial multi-scale resonant families at moderate $\delta = 0.03$, $m_{\mathrm{sw}} \in \{20, 40, 60, 80\}$, steepness $\beta \in [200, 2000]$, and scales $r, D$ down to $10^{-5}$ ($60{,}000$ Monte Carlo samples each, exact closed-form $\mathcal G_V, \mathcal G_H$): $|\Omega_{\mathrm{Lag}}|/(A_V A_H) \in [8.22, 10.59]$, $|\Omega_{\mathrm{Lag}}^{2\mathrm{D}}|/(A_V A_H) \in [1.19, 8.67]$, and tiny-scale ($r D < 10^{-6}$) hits stayed $\le 8.74\,A_V A_H$ — zero sign of counterexample blowup.
2. **Exact multi-unit discrete `(COMB-TV)` (zero bin-rounding) and minimal-span fold breakdown:** On $\mathbb Z_{64}^2$ with strictly alternating multi-unit steps ($m_{\mathrm{sw}} \in \{4, 6, 8, 12\}$, $K_V, K_H$ up to $21, 16$), SA maximization gave $\max \#\mathrm{empty}/(2 K_V K_H) \in \{0.9796, 0.9464, 0.9198, 0.8854\} \le 1.0$, and on the discrete 4-step $M = 8$ oscillation trap `#empty / (2 K_V K_H)` stayed $\in [0.2028, 0.2235]$. On random interleaved words on $\mathbb Z_{16}^2$–$\mathbb Z_{24}^2$ ($K_V = K_H \le 6$), charging each folded particle in $\mathcal M_{\mathrm{fold}}^{\mathrm{all}}$ to its minimal-span pair $(t_1, t_2)$ gave $\max\#\mathcal M_{\mathrm{fold}}^{\mathrm{all}}/(4 K_V K_H) \le 1.0000$ with at most $6$ particles charged to any single pair $(t_1, t_2)$.
3. **Unremoved-fold `(STOPPED-ENERGY)` target for `(TOY-2B)`:** Recall from Theorem 15.2(3b) that $\tau(z) := \inf\{t \in [0, 1] : U(t, z) W(t, z) \ge \frac{1}{16}\}$. Across SA-optimized steep non-monotone shears ($m_{\mathrm{sw}} \in \{4, 8, 16, 24\}$, re-evaluated on $200\times 200$ grids), the unremoved-fold stopped energy satisfied
   $$
   \frac{1}{A_V A_H}\iint_{\mathbb T^2} U\big(\tau(z)\wedge 1,\; z\big)\,W\big(\tau(z)\wedge 1,\; z\big)\,dz \ \in\ [0.9665,\; 1.0011]
   $$
   (and $\le 0.0068$ on the $8$-epoch folding sawtooth cat map on $[0, \eta]^2$, $\eta = 0.025$, where unstopped $\iint U W/(A_V A_H)$ rose to $2.674$ and diverges on multi-step staircases). Proving $\iint_{\mathbb T^2} U(\tau\wedge 1, z) W(\tau\wedge 1, z)\,dz \le C A_V A_H$ directly without removing $\mathcal M_{\mathrm{fold}}$ would immediately establish `(TOY-2B)` and `(FIXED-TOY-2B)` for all $m_{\mathrm{sw}} = \infty$.


---

## 19. Resolution of Linear Glimm-Type Integrations of (18.12), Exact Causal Conservation & 3-Sign / 2-Block 4-Sign Nonlinear Glimm Theorems ($m_{\mathrm{sw}} = \infty$) (2026-11-27 08:47 EST)

We systematically test the Supervisor's `GLIMM-HINT.md` proposal — integrating Construct's exact double-commutator identity (18.12) once in $x$ and once in $y$ into a global pairwise sum $M - J_N = \sum_{a, b} M_{ab}$ with $\|M_{ab}\|_1 \le 4$ (and its continuum time-integrated record-set analogue in `refs/carbon-notes.md` Theorem 24.2) — on $K = 1$, Neon's Theorem 23.3 discrete Unstacking Cascade, and a new 4-epoch $90^\circ$-rotation obstruction. We then pivot from **linear** operator integrations to **nonlinear** monotone-envelope / jump-front accounting on $\mathbb Z^2$, obtaining the first switch-independent ($m_{\mathrm{sw}} = \infty$) sharp constant-$1$ causal Glimm theorems covering **all four 3-sign half-plane classes** (including Neon's cascade and every $2 k$-epoch 3-sign unstacking cascade), **all 4-sign 2-block compositions** (`BLUE` $\circ$ `RED` and `RED` $\circ$ `BLUE`), and a 4-line unconditional $O(K_V^2 K_H^2)$ global bound independent of $N$ and $m_{\mathrm{sw}}$.

---

### 19.1 Universal Obstructions to Linear Glimm Integrations of (18.12), Unsigned Time-Integrated Record Bounds, and Single-Cut Charging [PROVED — 2026-11-27 08:47 EST]

For any composition $P = S_m \cdots S_1$ of $K_V$ elementary vertical interval shifts $V_{I_a}$ (at indices $t_a$) and $K_H$ elementary horizontal interval shifts $H_{J_b}$ (at indices $s_b$) on $\mathbb Z_N^2$, let $C_{ab} \in \mathbb R^{N \times N}$ denote the $(a, b)$-pair term in Construct's exact identity (18.12), so that $D_x (M - J_N) D_y^* = \sum_{a=1}^{K_V}\sum_{b=1}^{K_H} C_{ab}$, where $(D_x F D_y^*)_{x, y} := F_{x+1, y+1} - F_{x+1, y} - F_{x, y+1} + F_{x, y}$. Every pair term $C_{ab}$ has zero row and column sums, so $M_{ab}^{\mathrm{canon}} := D_x^+ C_{ab} (D_y^*)^+$ (the unique zero-row-sum, zero-column-sum inverse) satisfies $\sum_{a, b} M_{ab}^{\mathrm{canon}} = M - J_N$; any other solution of $D_x M_{ab} D_y^* = C_{ab}$ has the form $M_{ab}(x, y) = M_{ab}^{\mathrm{canon}}(x, y) - f_{ab}(x) - g_{ab}(y)$.

**Theorem 19.1 (Complete Obstruction Landscape for Linear Operator Integrations of (18.12), Unsigned Record-Set Time Integrals, and Single-Cut Charging).**
1. *($K = 1$ exactness vs. Neon's Theorem 23.3 per-pair blowup)*
   - *(a)* For $K_V = K_H = 1$ on $\mathbb Z_N^2$ ($N \ge 4$, $1 \le |I|, |J| \le N - 1$), $M_{11}^{\mathrm{canon}} = 0$ for $P = V_I H_J$, while for $P = H_J V_I$ ($I = [l, r)$, $J = [b_1, b_2)$, unit shifts $\varepsilon = \delta = +1$), $M_{11}^{\mathrm{canon}}(x, y) = (\delta_{x, r} - \delta_{x, l})(\delta_{y, b_1 - 1} - \delta_{y, b_2 - 1})$ has exact $4$-point support and $\|M_{11}^{\mathrm{canon}}\|_1 = 4$ ($\#\mathrm{empty} = 2 = 2 K_V K_H$).
   - *(b)* On the discrete $4$-epoch Neon Theorem 23.3 Unstacking Cascade $P_L^{\mathrm{Neon}} = H_2 \circ V_2 \circ H_1 \circ V_1$ on $\mathbb Z_N^2$ ($L \ge 2$, $B := 2 L$, $N \ge 2 L^2 + 12$, $K_V = 3 L$, $K_H = 2 L(L - 1) + 1$), where
     - $V_1 = \prod_{j=0}^{L-1} V_{\{2 j + 2\}}^+$,
     - $H_1 = \prod_{s=1}^{L-1} (H_{[2 s + 4,\; 2 L + 6)}^+)^B$,
     - $V_2 = \prod_{s=0}^{L-1} (V_{[s B + 2,\; L B + 4)}^-)^2$,
     - $H_2 = H_{\{3\}}^+$,
     appending the single final step $H_2$ raises $\#\mathrm{empty}$ by at least $L^2$ (while $\#\mathrm{empty}(P_L^{\mathrm{Neon}}) \le 2 K_V K_H$), and for every $j \in \{0, \dots, L - 1\}$ the single pair $(a = V_1[j],\; b = H_2)$ has $\|C_{ab}\|_1 \ge 8(L + 1)$ (with $\max_{a, b}\|C_{ab}\|_1 = 16 L$). Consequently, by the universal triangle inequality $\|C_{ab}\|_1 = \|D_x M_{ab} D_y^*\|_1 \le 4\|M_{ab}\|_1$, **every** matrix $M_{ab}$ solving $D_x M_{ab} D_y^* = C_{ab}$ (independent of periodic integration constants $f_{ab}(x) + g_{ab}(y)$) obeys $\|M_{ab}\|_1 \ge 2(L + 1) \to \infty$, refuting $\|M_{ab}\|_1 \le 4$ per pair.
2. *(Universal $4$-epoch $90^\circ$-rotation obstruction `Rot90` killing ALL 2D integrations of (18.12) at both unit-step and epoch/continuum levels)*
   - *(a) Unit-step level:* For every integer $L \ge 2$, set $R := 2 L$, $N := 4(L + R) + 16 = 12 L + 16$, $W := N / 2$, $x_0 := 4$, $y_0 := 4$, and define the $4$-epoch composition $P_L^{\mathrm{rot}} := H_2 \circ V_2 \circ H_1 \circ V_0$ on $\mathbb Z_N^2$ with $K_V = K_H = R + L - 1 = 3 L - 1$:
     - $V_0$: $R$ copies of $V_{[x_0 + 1,\; x_0 + 1 + W)}^+$,
     - $H_1$: $\prod_{j=1}^{L-1} H_{[y_0 + j,\; y_0 + L + R + 4)}^+$,
     - $V_2$: $\prod_{j=1}^{L-1} V_{[x_0 + j,\; x_0 + L + R + 4)}^-$,
     - $H_2$: $R$ copies of $H_{[y_0 + 1,\; y_0 + 1 + W)}^+$.
     Then for **every** pair $(a, b) \in V_0 \times H_2$ ($R^2 = 4 L^2$ pairs), $\|C_{ab}\|_1 \ge 4(L - 1)$. Hence for **every** family of matrices $\{M_{ab}\}$ solving $D_x M_{ab} D_y^* = C_{ab}$ (regardless of any $f_{ab}(x) + g_{ab}(y)$ chosen on $\mathbb Z_N^2$):
     $$
     \sum_{a=1}^{K_V}\sum_{b=1}^{K_H} \|M_{ab}\|_1
     \ \ge\ \frac{1}{4}\sum_{a \in V_0}\sum_{b \in H_2}\|C_{ab}\|_1
     \ \ge\ R^2(L - 1)
     \ =\ 4 L^2(L - 1)
     \ >\ \frac{L - 1}{9}\cdot(4 K_V K_H)
     \ \xrightarrow{L \to \infty}\ \infty.
     \tag{19.1}
     $$
   - *(b) Epoch / continuum level (without splitting $V_0$ or $H_2$ into unit steps):* For every integer $L \ge 2$, take $R := L$, $L_{\mathrm{ramp}} := 2 L$, $N := 16 L + 32$, $W := N / 2 = 8 L + 16$, $x_0 := L + 4$, $y_0 := L + 4$, and the $4$-epoch map $P_L^{\mathrm{ep}} := H_2 \circ V_2 \circ H_1 \circ V_0$ (with $K_V = K_H = 3 L - 1$, $V_0$ shifting $[x_0 + 1, x_0 + 1 + W)$ by $+L$, $H_1$ ramping $d \mapsto +d$ on $[y_0, y_0 + 2 L)$ and flat $2 L - 1$ on $[y_0 + 2 L, y_0 + 3 L + 4)$, $V_2$ ramping $d \mapsto -d$ on $[x_0, x_0 + 2 L)$ and flat $-(2 L - 1)$ on $[x_0 + 2 L, x_0 + 3 L + 4)$, and $H_2$ shifting $[y_0 + 1, y_0 + 1 + W)$ by $+L$). Then **every** matrix $M_{V_0, H_2}$ solving the epoch-level equation $D_x M_{V_0, H_2} D_y^* = C_{V_0, H_2}$ satisfies
     $$
     \min_{f, g : \mathbb Z_N \to \mathbb R} \big\|M_{V_0, H_2}(x, y) - f(x) - g(y)\big\|_1
     \ \ge\ L^3
     \ >\ \frac{L}{36}\cdot(4 K_V K_H)
     \ \xrightarrow{L \to \infty}\ \infty.
     \tag{19.2}
     $$
3. *(Obstructions to bubble-sort, 1D-integrated, unsigned time-integrated record-set, and single-cut charging routes)*
   - *(a) Bubble-sort commutator decompositions:* Sorting all $V_{I_a}$'s to the left of all $H_{J_b}$'s via $H_{J_b} V_{I_a} = V_{I_a} H_{J_b} + [H_{J_b}, V_{I_a}]$ gives the exact identity $M - J_N = \sum_{t_a < s_b} (\langle x, \mathbf 1|)\widetilde P_>^{(a, b)}[H_{J_b}, V_{I_a}]\widetilde P_<^{(a, b)}(|\mathbf 1, y\rangle)$. Already at $2$ epochs on the Theorem 18.2(2b) shear-rotation (`ShearRot`), $\sum_{t_a < s_b}\|M_{ab}^{\mathrm{bub}}\|_1 \gtrsim K\cdot(4 K_V K_H) \to \infty$.
   - *(b) 1D-integrated decompositions of (18.12):* Summing (18.12) over $a$ (resp. $b$) integrates out $D_x$ (resp. $D_y^*$) trivially, yielding $M - J_N = \sum_{b=1}^{K_H} M_{\bullet, b}$ with $(M_{\bullet, b} D_y^*)_{x, y} = (\langle x, \mathbf 1|)P_{> s_b}[H_{J_b}, \mathcal T_y]P_{< s_b}(|\mathbf 1, y\rangle)$ (and symmetrically $M - J_N = \sum_{a=1}^{K_V} M_{a, \bullet}$). Appending $R = 2 L^2$ copies of $H_2 = H_{\{3\}}^+$ to $P_L^{\mathrm{Neon}}$ ($K_V = 3 L$, $K_H = 4 L^2 - 2 L$) gives $\|M_{\bullet, b} D_y^*\|_1 \ge 4 L^2$ for every copy of $H_2$, whence by $\|M_{\bullet, b} D_y^*\|_1 \le 2\|M_{\bullet, b}\|_1$,
     $$
     \sum_{b=1}^{K_H}\|M_{\bullet, b}\|_1
     \ \ge\ \frac{1}{2}\sum_{b=1}^{K_H}\|M_{\bullet, b} D_y^*\|_1
     \ \ge\ 4 L^4
     \ >\ \frac{L}{12}\cdot(4 K_V K_H)
     \ \xrightarrow{L \to \infty}\ \infty
     \tag{19.3}
     $$
     (and on the local Cat map $(H_{\mathrm{ramp}} V_{\mathrm{ramp}})^r$, both $\sum_b\|M_{\bullet, b}\|_1$ and $\sum_a\|M_{a, \bullet}\|_1$ grow linearly in $r\cdot(4 K_V K_H)$).
   - *(c) Oscillating Unstacking Cascade refuting time-integrated unsigned Carbon Theorem 24.2:* Replacing the final horizontal epoch $h_{\mathrm{last}}$ of `refs/carbon-notes.md` Theorem 24.3's smooth Unstacking Cascade (or $H_2$ of $P_L^{\mathrm{Neon}}$) by $R = L^2$ alternating pairs $(+h_{\mathrm{last}}, -h_{\mathrm{last}})$ keeps $A_V = O(L/N)$ and $A_H = O(L^2/N)$ (so $A_V A_H = O(L^3/N^2)$), returns the final map to the pre-$h_{\mathrm{last}}$ state, yet makes $\mathcal J_{\mathrm{rec}}^{\mathrm{row}}(X_t)$ oscillate up and down by $\ge 0.37\,L^2/N^2$ across each of the $2 R = 2 L^2$ half-strokes. Thus
     $$
     \frac{1}{2}\int_{T_H}\int_{\mathbb T} |g'_H(t, y)|\,\mathcal C_V^{\mathrm{rec}}(t, y)\,dy\,dt
     \ \ge\ \int_0^1 \left|\frac{d}{dt}\mathcal J_{\mathrm{rec}}^{\mathrm{row}}(X_t)\right|\,dt
     \ \ge\ \frac{0.74\,L^4}{N^2}
     \ \gtrsim\ L\,A_V A_H
     \ \xrightarrow{L \to \infty}\ \infty.
     \tag{19.4}
     $$
     Hence **neither** pointwise-in-$t$ $\Lambda = O(1)$ **nor** time-integrated unsigned $\frac12\int_{T_H}\int_{\mathbb T}|g'_H|\mathcal C_V^{\mathrm{rec}}\,dy\,dt \le C A_V A_H$ (nor $\int_0^1|\frac{d}{dt}\mathcal J_{\mathrm{rec}}^{\mathrm{row}}|\,dt \le C A_V A_H$) can hold uniformly.
   - *(d) Refutation of single-cut charging (`PURE-PAIRS-REV` $m \le L_V^-$):* Reversing time on the $(W, R)$ discrete Neon Unstacking Cascade from the single final horizontal half-plane cut $H_{[3, \infty)}^+$ (with $x \mapsto -x$) yields a collision-free half-plane composition on $\mathbb Z^2$ with $m = W R$ strictly ordered pairs $(p_i, q_i)$ ($x_0(q_i) = x_0(p_i) + 1$, $y_0(p_i) = 2 < 3 = y_0(q_i)$, $x_t(p_i) < x_t(q_i)$ for all $t$, all $m$ pairs meeting in $y$), using only $L_V^- = W + 2(R - 1)$ vertical `V^-` half-plane cuts (and $L_H = 2 W(R - 1)$ `H^+` cuts). For $(W, R) = (3, 2)$ ($14$ steps): $m = 6 > 5 = L_V^-$; for $W = R = L \ge 3$: $m = L^2 > 3 L - 2 = L_V^-$, refuting any $L_H$-independent single-cut bound $m \le L_V^-$.

*Proof.*
**Part 1.** Explicit matrix computation of $[\mathcal T_x^{-1}, V_I] = (|l - 1\rangle\langle l| - |r - 1\rangle\langle r|)\otimes(T_y^\varepsilon - I_y)$ and $[H_J, \mathcal T_y] = (T_x^\delta - I_x)\otimes(|b_1\rangle\langle b_1 - 1| - |b_2\rangle\langle b_2 - 1|)$ yields *(a)* immediately: $(\langle x, \mathbf 1|)[\mathcal T_x^{-1}, V_I] = 0$ kills $V_I H_J$, while for $H_J V_I$, $C_{11} = D_x(\delta_{r} - \delta_l)\otimes D_y^*(\delta_{b_1 - 1} - \delta_{b_2 - 1})$ integrates uniquely to $M_{11}^{\mathrm{canon}} = (\delta_{x, r} - \delta_{x, l})(\delta_{y, b_1 - 1} - \delta_{y, b_2 - 1})$. For *(b)*, in $P_L^{\mathrm{Neon}}$, each row $y_0 = 2 m + 2$ ($1 \le m \le L$) satisfies $y_1 = y_0 + \mathbf 1_{x_0 \in \{2j+2\}} \in \{2 m + 2, 2 m + 3\}$, which shifts rigidly by $+(m - 1) B$ under $H_1$ and drops by $-2 m$ under $V_2$ onto $\{2, 3\}$; hence $H_2 = H_{\{3\}}^+$ creates $L$ empty columns in each of the $L$ rows $y_0 = 2 m + 2$, raising $\#\mathrm{empty}$ by at least $L^2$. For $a = V_1[j]$ (single-column shift at $x = 2 j + 2$) and $b = H_2$, $[\mathcal T_x^{-1}, V_1[j]]$ outputs vertical dipoles at columns $2 j + 1$ and $2 j + 2$ across all $L$ rows $y_0 = 2 m + 2$ (plus the boundary row $y_0 = 2$), which $V_2 H_1$ maps to disjoint columns $(m - 1) B + 2 j + 1, (m - 1) B + 2 j + 2$ on rows $\{2, 3\}$, where $[H_2, \mathcal T_y]$ produces distinct horizontal second differences in each of those $L + 1$ rows $y_0$, giving $\|C_{ab}\|_1 = 8(L + 1)$ (and $\|M_{ab}\|_1 \ge \frac14\|C_{ab}\|_1 = 2(L + 1)$ for every antiderivative $M_{ab}$).

**Part 2.**
*(a)* Fix any $a \in \{0, \dots, R - 1\}$ in $V_0$ and any $b \in \{0, \dots, R - 1\}$ in $H_2$. At the left endpoint $u = x_0 + 1$ of $I_a = [x_0 + 1, x_0 + 1 + W)$, the preceding $a$ steps of $V_0$ send $(x_0 + 1, y_{\mathrm{init}}) \mapsto (x_0 + 1, y_{\mathrm{init}} + a)$, and $[\mathcal T_x^{-1}, V_{I_a}]$ produces $|x_0, y_{\mathrm{init}} + a + 1\rangle - |x_0, y_{\mathrm{init}} + a\rangle$. Since $x_0 \notin I_a$, the remaining $R - 1 - a$ steps of $V_0$ fix both points. For every $d \in \{0, \dots, L - 2\}$ and $y_{\mathrm{init}} := y_0 - a + d$, both $y_0 + d$ and $y_0 + d + 1$ lie in the linear ramp $[y_0, y_0 + L - 1]$ of $H_1$, so $H_1$ sends them to $(x_0 + d, y_0 + d)$ and $(x_0 + d + 1, y_0 + d + 1)$, and $V_2$ flattens both onto row $y_0$: $(x_0 + d, y_0)$ and $(x_0 + d + 1, y_0)$. Since $y_0 \notin J_b = [y_0 + 1, y_0 + 1 + W)$, the first $b$ copies of $H_2$ fix both points; $[H_{J_b}, \mathcal T_y]$ then produces $|x_0 + d + 2, y_0 + 1\rangle - 2|x_0 + d + 1, y_0 + 1\rangle + |x_0 + d, y_0 + 1\rangle$, and the remaining $R - 1 - b$ copies of $H_2$ shift row $y_0 + 1$ rigidly by $+(R - 1 - b)$. Meanwhile, the right endpoint $u = x_0 + 1 + W$ of $I_a$ outputs at column $x_0 + W = 6 L + 12$, which misses $\operatorname{supp}(V_2)$ and lands in $[x_0 + W, x_0 + W + L + R] \subset \mathbb Z_N$, disjoint from $[x_0, x_0 + L + R]$ because $W = 6 L + 8 > 3 L + 4$. Thus each of the $L - 1$ distinct rows $y_{\mathrm{init}} = y_0 - a + d$ contributes $L^1$ mass $4$ to $C_{ab}$, proving $\|C_{ab}\|_1 \ge 4(L - 1)$ for all $R^2 = 4 L^2$ pairs $(a, b) \in V_0 \times H_2$. Summing and using $\|M_{ab}\|_1 \ge \frac14\|C_{ab}\|_1$ yields (19.1) since $4 K_V K_H = 4(3 L - 1)^2 < 36 L^2$.

*(b)* In $P_L^{\mathrm{ep}}$ ($N = 16 L + 32$, $W = 8 L + 16$, $x_0 = y_0 = L + 4$), the left endpoint $u = x_0 + 1$ of the epoch $V_0$ sends $|x_0 + 1, y'\rangle \mapsto |x_0, y' + L\rangle - |x_0, y'\rangle$, while the right endpoint outputs at $x_0 + W = 9 L + 20$ and stays in $[9 L + 20, 12 L + 20]$, disjoint from $[0, 8 L + 12]$. On $x \in [0, 8 L + 12]$, trace $C_{V_0, H_2}(x, y')$:
- For $y' \in [0, y_0 - L - 1] = [0, 3]$, neither $y'$ nor $y' + L$ enters $[y_0, y_0 + 2 L)$ or hits boundary row $y_0$ of $H_2$, so $C_{V_0, H_2}(x, y') = 0$.
- For $y' = y_0 - L + s$ ($0 \le s < L$), $y' + L = y_0 + s$ hits $V_2 H_1$ onto $(x_0 + s, y_0)$ while $y' < y_0$ misses row $y_0$, giving $C_{V_0, H_2}(x, y_0 - L + s) = \delta_{x, x_0 + s + L} - \delta_{x, x_0 + s}$ and $x$-antiderivative $S_x(x, y_0 - L + s) := \sum_{x'=0}^{x-1} C_{V_0, H_2}(x', y_0 - L + s) = -\mathbf 1_{[x_0 + s + 1,\; x_0 + s + L]}(x)$.
- For $y' = y_0 + d$ ($0 \le d < L$), both $y'$ and $y' + L$ lie in the linear ramp $[y_0, y_0 + 2 L)$ of $H_1$ and flatten onto $(x_0 + d, y_0)$ and $(x_0 + d + L, y_0)$, giving $C_{V_0, H_2}(x, y_0 + d) = \delta_{x, x_0 + d + 2 L} - 2\delta_{x, x_0 + d + L} + \delta_{x, x_0 + d}$ and $S_x(x, y_0 + d) = \mathbf 1_{[x_0 + d + 1,\; x_0 + d + L]}(x) - \mathbf 1_{[x_0 + d + L + 1,\; x_0 + d + 2 L]}(x)$.
- For $y' = y_0 + L + r$ ($0 \le r < L$), $y'$ maps to $(x_0 + L + r, y_0)$ while $y' + L = y_0 + 2 L + r$ shifts to row $y_0 + 1 + r \ge y_0 + 1$ (missing boundary row $y_0$ of $H_2$), giving $S_x(x, y_0 + L + r) = +\mathbf 1_{[x_0 + L + r + 1,\; x_0 + 2 L + r]}(x)$; for $y' \in [y_0 + 2 L, y_0 + 5 L + 12]$, neither $y'$ nor $y' + L$ lands on row $y_0$ or $y_0 + W$, so $S_x(x, y') = 0$.

Define the zero-background antiderivative $M^{\mathrm{raw}}(x, y) := \sum_{y'=0}^{y-1} S_x(x, y')$, which satisfies $D_x M^{\mathrm{raw}} D_y^* = C_{V_0, H_2}$ everywhere. For every $d \in \{0, \dots, L - 1\}$ and $x \in [x_0, x_0 + 3 L]$, summing $S_x(x, y')$ over $y' < y_0 + d$ cancels $s = 0, \dots, d - 1$ and leaves
$$
M^{\mathrm{raw}}(x,\; y_0 + d) \ =\ -\sum_{s=d}^{L-1} \mathbf 1_{[x_0 + s + 1,\; x_0 + s + L]}(x) \;-\; \sum_{j=0}^{d-1} \mathbf 1_{[x_0 + j + L + 1,\; x_0 + j + 2 L]}(x) \ \le\ 0,
$$
whose sum over $x \in [x_0, x_0 + 3 L]$ equals $-(L - d) L - d L = -L^2$; summing over $d = 0, \dots, L - 1$ gives $\sum_{(x, y) \in Q_{00}} |M^{\mathrm{raw}}(x, y)| = L^3$ on $Q_{00} := [x_0, x_0 + 3 L] \times [y_0, y_0 + L - 1]$. Setting $T := 4 L + 8$, the four blocks $Q_{00}$, $Q_{01} := Q_{00} + (0, T)$, $Q_{10} := Q_{00} + (T, 0)$, and $Q_{11} := Q_{00} + (T, T)$ are pairwise disjoint in $\mathbb Z_N^2$, and $M^{\mathrm{raw}} \equiv 0$ identically on $Q_{01} \cup Q_{10} \cup Q_{11}$ (on $Q_{10} \cup Q_{11}$, $x \in [5 L + 12, 8 L + 12]$ lies strictly between $x_0 + 3 L = 4 L + 4$ and $x_0 + W = 9 L + 20$ so $S_x \equiv 0$; on $Q_{01}$, $y \in [5 L + 12, 6 L + 11] \subset [y_0 + 2 L, y_0 + 5 L + 12]$ where all $S_x(x, y')$ terms have telescoped to $0$). Since any solution of $D_x M_{V_0, H_2} D_y^* = C_{V_0, H_2}$ has the form $M^{\mathrm{raw}}(x, y) - f(x) - g(y)$, the four-corner triangle inequality
$$
|M^{\mathrm{raw}}(x, y) - f(x) - g(y)| + |f(x) + g(y + T)| + |f(x + T) + g(y)| + |f(x + T) + g(y + T)| \ \ge\ |M^{\mathrm{raw}}(x, y)|
$$
summed over $(x, y) \in Q_{00}$ yields $\|M^{\mathrm{raw}} - f - g\|_1 \ge \sum_{Q_{00}}|M^{\mathrm{raw}}| = L^3 > \frac{L}{36}(4 K_V K_H)$, proving (19.2).

**Part 3.** *(a)* follows directly from $(\langle x, \mathbf 1|) V_{I_a} = \langle x, \mathbf 1|$, $H_{J_b}(|\mathbf 1, y\rangle) = |\mathbf 1, y\rangle$, and direct evaluation on `ShearRot` (verified in `scratch/test_glimm_decomps.c`). For *(b)*, appending $R = 2 L^2$ copies of $H_2 = H_{\{3\}}^+$ to $P_L^{\mathrm{Neon}}$ fixes the pre-image $P_{< s_b}^{-1}(u, v)$ on row $v = 2$ for every copy $b$ of $H_2$ (since $2 \notin \{3\}$), while the subsequent copies of $H_2$ shift row $v = 3$ rigidly; hence each copy $b$ of $H_2$ has $\|M_{\bullet, b} D_y^*\|_1 \ge 4 L^2$ (coming from the $L$ pairs of alternating columns in each of the $L$ unstacked rows $y_0 = 2 m + 2$), giving $\frac12\sum_b\|M_{\bullet, b} D_y^*\|_1 \ge 4 L^4 > \frac{L}{12}(4 K_V K_H)$. For *(c)*, in `refs/carbon-notes.md` Theorem 24.3, flowing $+h_{\mathrm{last}}$ raises $\mathcal J_{\mathrm{rec}}^{\mathrm{row}}$ by at least $0.37\,L^2/N^2$ while flowing $-h_{\mathrm{last}}$ immediately inverts it back to the pre-$h_{\mathrm{last}}$ map, dropping $\mathcal J_{\mathrm{rec}}^{\mathrm{row}}$ by the same amount; repeating $R = L^2$ times costs $A_H(I_{\mathrm{osc}}) = 2 L^2 \cdot \frac{4}{N} = \frac{8 L^2}{N} = A_{H, \mathrm{core}, 1}$ (merely doubling $A_H$), while Theorem 24.1(2b) eq. (24.5) yields (19.4). For *(d)*, placing $m = W R$ pairs $p_{\mathrm{blk}, j} = (-(\mathrm{blk} - 1) B - 2 j - 3,\; 2)$, $q_{\mathrm{blk}, j} = (-(\mathrm{blk} - 1) B - 2 j - 2,\; 3)$ ($1 \le \mathrm{blk} \le R$, $0 \le j < W$, $B = 2 W$) and applying $2(R - 1)$ `V^-` cuts (lowering block $\mathrm{blk}$ by $-2(R - \mathrm{blk})$), $B(R - 1)$ `H^+` cuts (shifting block $\mathrm{blk}$ right by $+(\mathrm{blk} - 1) B$ onto columns $[-2 W - 1, -2]$), and $W$ pairs of `(V^-, V^+)` cuts at columns $-2 j - 2$ resolves all $W R$ pairs without collisions using $L_V^- = W + 2(R - 1)$ `V^-` cuts. $\square$

---

### 19.2 Nonlinear Causal Glimm Decomposition on $\mathbb Z^2$: Exact Conservation Law, 2-Sign & All Four 3-Sign Theorems, 4-Sign 2-Block Jump-Front Theorem, and Active-Band Bound ($m_{\mathrm{sw}} = \infty$) [PROVED — 2026-11-27 08:47 EST]

Theorem 19.1 proves that linear integrations of (18.12) and unsigned time integrals fail because they ignore nonnegativity ($M \ge 0$) and back-and-forth cancellation. Switching to **half-plane unit shifts** on $\mathbb Z^2$:
$$
V_a^\pm(x, y) := \big(x,\; y \pm \mathbf 1_{x \ge a}\big),
\qquad
H_b^\pm(x, y) := \big(x \pm \mathbf 1_{y \ge b},\; y\big)
\qquad (a, b \in \mathbb Z),
$$
every interval shift $V_{[l, r)}^\pm$ on $\mathbb Z^2$ factors into $V_l^\pm \circ V_r^\mp$ ($L_V^+ = L_V^- = K_V$, $L_V = 2 K_V$) and every $H_{[b_1, b_2)}^\pm$ factors into $H_{b_1}^\pm \circ H_{b_2}^\mp$ ($L_H^+ = L_H^- = K_H$, $L_H = 2 K_H$). For any finite composition $P = S_m \cdots S_1$ on $\mathbb Z^2$ with counts $(L_V^+, L_V^-, L_H^+, L_H^-)$ ($L_V := L_V^+ + L_V^-$, $L_H := L_H^+ + L_H^-$), define the row/column empty and excess counts
$$
\#\mathrm{empty}_{\mathrm{row}}(P) := \sum_{x, y_0 \in \mathbb Z}(1 - M^{\mathrm{row}}_{x, y_0})_+,
\qquad
\#\mathrm{excess}_{\mathrm{row}}(P) := \sum_{x, y_0 \in \mathbb Z}(M^{\mathrm{row}}_{x, y_0} - 1)_+,
$$
(and symmetrically $\#\mathrm{empty}_{\mathrm{col}}, \#\mathrm{excess}_{\mathrm{col}}$ for $M^{\mathrm{col}}_{y, x_0} := \#\{y_0 : Y_1(x_0, y_0) = y\}$), the balanced discrete record functional $\mathcal J_{\mathrm{rec}}^{\mathrm{row}}(P) := \frac12\sum_{y_0, x_0}|M_{y_0}(x_0) - M_{y_0}(x_0 - 1) - 1|$ ($M_{y_0}(x_0) := \max_{\xi \le x_0} X_1(\xi, y_0)$), and the **causal pair counts**:
$$
C_{\mathrm{row}}(P) := \#\big\{(a, b) : V_a^+ \text{ before } H_b^+\big\} + \#\big\{(a, b) : V_a^- \text{ before } H_b^-\big\},
$$
$$
X_{\mathrm{row}}(P) := \#\big\{(a, b) : V_a^- \text{ before } H_b^+\big\} + \#\big\{(a, b) : V_a^+ \text{ before } H_b^-\big\},
$$
with symmetric $C_{\mathrm{col}}(P)$ ($H^\pm$ before $V^\pm$) and $X_{\mathrm{col}}(P)$ ($H^\pm$ before $V^\mp$). Partition the four shift types into **BLUE** ($\{V^-, H^+\}$) and **RED** ($\{V^+, H^-\}$).

**Theorem 19.2 (Exact Causal Conservation Law, Exact 2-Sign & All Four 3-Sign Causal Glimm Theorems, 4-Sign 2-Block Jump-Front Theorem, and Active-Band Bound for ALL $m_{\mathrm{sw}} = \infty$).** *Let $P = S_m \cdots S_1$ be any finite composition of half-plane shifts on $\mathbb Z^2$ with arbitrarily many switches ($m_{\mathrm{sw}} = \infty$).*
1. *(Exact 3-line causal conservation identity — all 4 signs)* *Unconditionally,*
   $$
   \#\mathrm{empty}_{\mathrm{row}}(P) - \#\mathrm{excess}_{\mathrm{row}}(P) \ =\ C_{\mathrm{row}}(P) - X_{\mathrm{row}}(P),
   \qquad
   \#\mathrm{empty}_{\mathrm{col}}(P) - \#\mathrm{excess}_{\mathrm{col}}(P) \ =\ C_{\mathrm{col}}(P) - X_{\mathrm{col}}(P).
   \tag{19.5}
   $$
   *Consequently, $\#\mathrm{empty}_{\mathrm{row}}(P) \le C_{\mathrm{row}}(P) \iff \#\mathrm{excess}_{\mathrm{row}}(P) \le X_{\mathrm{row}}(P) \iff \|M^{\mathrm{row}}(P) - 1\|_1 \le \#\{(a, b) : V_a \text{ before } H_b\}$ (and symmetrically for columns).*
2. *(Exact 6-line 2-sign Pure-BLUE $\{V^-, H^+\}$ and Pure-RED $\{V^+, H^-\}$ Theorem)* *If $P$ is pure BLUE ($L_V^+ = L_H^- = 0$), then for every $y_0, x_1 \in \mathbb Z$:*
   - *(a)* $\pi_x(P(\mathbb Z \times \{y_0\})) = \mathbb Z$, $x \mapsto y_{\min}(P(\mathbb Z \times \{y_0\}); x)$ is non-increasing with $y_{\min}(P(\mathbb Z \times \{y_0 + 1\}); x) \ge y_{\min}(P(\mathbb Z \times \{y_0\}); x) + 1$, and every prefix ray $P((-\infty, x_0] \times \{y_0\})$ has gap-free $x$-projection $(-\infty, M_{y_0}(x_0)]$;
   - *(b)* $\pi_y(P^{-1}(\{x_1\} \times \mathbb Z)) = \mathbb Z$, $y \mapsto x_{\max}(P^{-1}(\{x_1\} \times \mathbb Z); y)$ is non-increasing with $x_{\max}(P^{-1}(\{x_1 + 1\} \times \mathbb Z); y) \ge x_{\max}(P^{-1}(\{x_1\} \times \mathbb Z); y) + 1$;
   - *(c)* *Exactly:*
     $$
     \#\mathrm{empty}_{\mathrm{row}}(P) = \#\mathrm{empty}_{\mathrm{col}}(P) = 0,
     \qquad
     \#\mathrm{excess}_{\mathrm{row}}(P) = 2\mathcal J_{\mathrm{rec}}^{\mathrm{row}}(P) = X_{\mathrm{row}}(P),
     \qquad
     \#\mathrm{excess}_{\mathrm{col}}(P) = 2\mathcal J_{\mathrm{rec}}^{\mathrm{col}}(P) = X_{\mathrm{col}}(P),
     \tag{19.6}
     $$
     *and $\|M^{\mathrm{row}}(P) - 1\|_1 + \|M^{\mathrm{col}}(P) - 1\|_1 = L_V^- L_H^+$. By $(x, y) \mapsto (-x, -y)$, the exact dual holds for every pure-RED composition ($L_V^- = L_H^+ = 0$, with $y_{\max}$ non-decreasing and $x_{\min}$ non-decreasing).*
3. *(Exact 15-line Nonlinear Glimm Theorem for ALL FOUR 3-Sign Classes — including Neon's cascade and every $2 k$-epoch 3-sign Unstacking Cascade)* *Whenever at least one of $\{L_V^+, L_V^-, L_H^+, L_H^-\}$ vanishes, $P$ obeys the exact sharp causal Glimm bounds:*
   $$
   \#\mathrm{empty}_{\mathrm{row}}(P) \ \le\ C_{\mathrm{row}}(P),
   \qquad
   \#\mathrm{empty}_{\mathrm{col}}(P) \ \le\ C_{\mathrm{col}}(P),
   \tag{19.7}
   $$
   *and hence $\#\mathrm{empty}_{\mathrm{row}}(P) + \#\mathrm{empty}_{\mathrm{col}}(P) \le L_V^+ L_H^+ + L_V^- L_H^-$ and $\|M^{\mathrm{row}}(P) - 1\|_1 + \|M^{\mathrm{col}}(P) - 1\|_1 \le L_V L_H$ (for all $m_{\mathrm{sw}} = \infty$). Moreover, for **any** 4-sign word $P$, $C_{\mathrm{row}}(P) = 0 \implies \#\mathrm{empty}_{\mathrm{row}}(P) = 0$.*
4. *(Exact 10-line 4-Sign 2-Block Jump-Front Theorem: `BLUE` $\circ$ `RED` and `RED` $\circ$ `BLUE`)* *For **any** pure-RED composition $R$ ($L_V^-(R) = L_H^+(R) = 0$) and **any** pure-BLUE composition $B$ ($L_V^+(B) = L_H^-(B) = 0$) with arbitrarily many switches inside each block ($m_{\mathrm{sw}} = \infty$):*
   $$
   \#\mathrm{empty}_{\mathrm{row}}(B \circ R) \ \le\ L_V^+(R)\,L_H^+(B) \ =\ C_{\mathrm{row}}(B \circ R),
   \qquad
   \#\mathrm{empty}_{\mathrm{row}}(R \circ B) \ \le\ L_V^-(B)\,L_H^-(R) \ =\ C_{\mathrm{row}}(R \circ B),
   \tag{19.8}
   $$
   *and symmetrically $\#\mathrm{empty}_{\mathrm{col}}(B \circ R) \le C_{\mathrm{col}}(B \circ R)$ and $\#\mathrm{empty}_{\mathrm{col}}(R \circ B) \le C_{\mathrm{col}}(R \circ B)$, giving $\|M^{\mathrm{row}} - 1\|_1 + \|M^{\mathrm{col}} - 1\|_1 \le L_V L_H$ unconditionally for all 4-sign 2-block compositions.*
5. *(4-line Unconditional Active-Band Global Bound on $\mathbb Z_N^2$ — all 4 signs, all $m_{\mathrm{sw}} = \infty$, independent of $N$)* *For every composition $P$ of $K_V \ge 1$ vertical and $K_H \ge 1$ horizontal unit interval shifts on $\mathbb Z_N^2$ ($N \ge 1$, arbitrary $m_{\mathrm{sw}} = \infty$),*
   $$
   \#\mathrm{empty}_{\mathrm{row}}(P) \ \le\ 16\,K_V^2 K_H^2.
   \tag{19.9}
   $$

*Proof.*
**Part 1.** Fix $y_0 \in \mathbb Z$ and $R \gg m + \max_t|a_t|$. For $x_0 \le -R$ no vertical cut triggers, so $y_t(x_0, y_0) \equiv y_0$; for $x_0 \ge +R$ every vertical cut triggers, so $y_t(x_0, y_0) = y_0 + L_V^+(\le t) - L_V^-(\le t)$. Since $X_1(\cdot, y_0)$ maps $[-R, R]$ into $[X_1(-R, y_0), X_1(R, y_0)]$ (for $R$ large enough that all interior points stay between the asymptotic rays), the signed column-occupancy defect of row $y_0$ equals
$$
\sum_{x \in \mathbb Z} (1 - M^{\mathrm{row}}_{x, y_0})
\ =\ \big(X_1(R, y_0) - R\big) - \big(X_1(-R, y_0) - (-R)\big)
\ =\ \sum_{s_b \in T_H} \varepsilon_b \Big(\mathbf 1_{\{y_0 + L_V^+(< s_b) - L_V^-(< s_b) \ge b\}} - \mathbf 1_{\{y_0 \ge b\}}\Big),
$$
where $\varepsilon_b \in \{+1, -1\}$ is the sign of horizontal step $s_b$. Summing over $y_0 \in \mathbb Z$ using $\sum_{y_0 \in \mathbb Z}(\mathbf 1_{\{y_0 + \Delta \ge b\}} - \mathbf 1_{\{y_0 \ge b\}}) = \Delta$ yields
$$
\#\mathrm{empty}_{\mathrm{row}}(P) - \#\mathrm{excess}_{\mathrm{row}}(P)
\ =\ \sum_{s_b \in T_H} \varepsilon_b\big(L_V^+(< s_b) - L_V^-(< s_b)\big)
\ =\ C_{\mathrm{row}}(P) - X_{\mathrm{row}}(P).
$$
Swapping $x \leftrightarrow y$ gives the column identity, proving (19.5).

**Part 2.** Let $P = S_m \cdots S_1$ be pure BLUE ($\{V^-, H^+\}$) and put $A_t(y_0) := P_{\le t}(\mathbb Z \times \{y_0\})$ and $f_{t, y_0}(x) := y_{\min}(A_t(y_0); x)$. At $t = 0$, $\pi_x(A_0(y_0)) = \mathbb Z$, $f_{0, y_0}(x) \equiv y_0$ is non-increasing, and $f_{0, y_0 + 1}(x) = f_{0, y_0}(x) + 1$. We verify inductively across each step $S_t$:
- If $S_t = V_a^-$ ($x \ge a \implies y \mapsto y - 1$): $\pi_x(A_t) = \mathbb Z$ and $f_{t, y_0}(x) = f_{t-1, y_0}(x) - \mathbf 1_{x \ge a}$, which preserves both non-increasingness in $x$ (since $f_{t-1, y_0}(a) - 1 < f_{t-1, y_0}(a) \le f_{t-1, y_0}(a - 1)$) and $f_{t, y_0 + 1}(x) \ge f_{t, y_0}(x) + 1$.
- If $S_t = H_b^+$ ($y \ge b \implies x \mapsto x + 1$): column $x$ of $A_t(y_0)$ is $(A_{t-1}(y_0)_x \cap (-\infty, b)) \cup (A_{t-1}(y_0)_{x-1} \cap [b, \infty))$. Since $f_{t-1, y_0}$ is non-increasing, there is a cut $x_{\mathrm{cut}} \in \mathbb Z \cup \{\pm\infty\}$ with $f_{t-1, y_0}(x) \ge b$ for $x < x_{\mathrm{cut}}$ and $f_{t-1, y_0}(x) < b$ for $x \ge x_{\mathrm{cut}}$. Then:
  - For $x < x_{\mathrm{cut}}$: $A_{t-1}(y_0)_x \cap (-\infty, b) = \emptyset$ and $A_{t-1}(y_0)_{x-1} \subset [b, \infty)$ is nonempty, so $A_t(y_0)_x \ne \emptyset$ with $f_{t, y_0}(x) = f_{t-1, y_0}(x - 1) \ge b$.
  - For $x \ge x_{\mathrm{cut}}$: $A_{t-1}(y_0)_x \cap (-\infty, b) \ne \emptyset$ has minimum $f_{t-1, y_0}(x) < b$, beating every element of $[b, \infty)$, so $A_t(y_0)_x \ne \emptyset$ with $f_{t, y_0}(x) = f_{t-1, y_0}(x) < b$.
  Hence $\pi_x(A_t(y_0)) = \mathbb Z$ and $f_{t, y_0}$ is non-increasing! Moreover, writing $f_0 := f_{t-1, y_0}$ and $f_1 := f_{t-1, y_0 + 1}$ (so $f_1(z) \ge f_0(z) + 1$ for all $z$), we check $f'_1(x) \ge f'_0(x) + 1$ in all three cases: (i) if $f_0(x) \ge b$, then $f_1(x) > b$, so $f'_1(x) = f_1(x - 1) \ge f_0(x - 1) + 1 = f'_0(x) + 1$; (ii) if $f_1(x) < b$, then $f_0(x) < b$, so $f'_1(x) = f_1(x) \ge f_0(x) + 1 = f'_0(x) + 1$; (iii) if $f_0(x) < b \le f_1(x)$, then $f'_0(x) = f_0(x) \le b - 1$ while $f'_1(x) = f_1(x - 1) \ge f_1(x) \ge b \ge f'_0(x) + 1$.

Applying the exact same induction to the prefix ray $A_t^{(x_0)}(y_0) := P_{\le t}((-\infty, x_0] \times \{y_0\})$ shows that $\pi_x(A_t^{(x_0)}(y_0)) = (-\infty, M_t(x_0)]$ remains a gap-free left ray with $y_{\min}$ non-increasing on $(-\infty, M_t(x_0)]$ (under $H_b^+$, every $x \le M_{t-1}(x_0)$ stays nonempty as above, and $M_{t-1}(x_0) + 1$ enters iff column $M_{t-1}(x_0)$ contains a point $\ge b$, shifting the right endpoint by $0$ or $+1$). Consequently $M_{y_0}(x_0) - M_{y_0}(x_0 - 1) \in \{0, 1\}$ for all $x_0, y_0$ (otherwise $M_{y_0}(x_0) - 1$ would be a hole in $\pi_x(A_m^{(x_0)}(y_0))$), so $\sum(\Delta M - 1)_+ = 0$ and $2\mathcal J_{\mathrm{rec}}^{\mathrm{row}}(P) = |E_{\mathrm{sun}}^{\mathrm{row}}(P)| = \#\mathrm{excess}_{\mathrm{row}}(P) - \#\mathrm{empty}_{\mathrm{row}}(P) = X_{\mathrm{row}}(P)$ by (19.5) since $\#\mathrm{empty}_{\mathrm{row}}(P) = 0$. The backward statement *(b)* follows by the identical induction on $B_t(x_1) := P_{> t}^{-1}(\{x_1\} \times \mathbb Z)$ (under backward $V_c^+$ and $H_d^-$, swapping $(x, y) \mapsto (y, x)$ and reflecting $x \mapsto -x$); column identity $\#\mathrm{empty}_{\mathrm{col}}(P) = 0$ follows from $M^{\mathrm{col}}(P) = (M^{\mathrm{row}}(P^{-1}))^T$ and reflection $(x, y) \mapsto (-x, -y)$ (mapping $P^{-1}$, which is pure RED, back to pure BLUE). This proves (19.6).

**Part 3.** By reflection $(x, y) \mapsto (-x, -y)$, coordinate swap $(x, y) \mapsto (y, x)$, and time reversal $P \mapsto P^{-1}$ (which swaps rows and columns via $M^{\mathrm{col}}(P) = (M^{\mathrm{row}}(P^{-1}))^T$), it suffices to prove $\#\mathrm{empty}_{\mathrm{row}}(P) \le C_{\mathrm{row}}(P)$ when **$L_H^- = 0$** (signs $\{V^+, V^-, H^+\}$, where $C_{\mathrm{row}}(P) = \sum_{t_a \in V^+} L_H^+(> t_a)$) — and the column bound $\#\mathrm{empty}_{\mathrm{col}}(P) \le C_{\mathrm{col}}(P)$ for $L_H^- = 0$ is equivalent by time reversal + swap to the row bound for $L_V^- = 0$, which follows from the exact same proof running forward on $A_t(y_0)$!

Assume $L_H^- = 0$. Running backward from $t = m$ down to $t = 0$, we inductively construct for each column $x_1 \in \mathbb Z$ a superset $\widetilde B_t(x_1) = B_t(x_1) \cup G_t(x_1)$ of $B_t(x_1) := P_{> t}^{-1}(\{x_1\} \times \mathbb Z)$ satisfying the invariant $(\mathcal I_B)$:
- $\pi_y(\widetilde B_t(x_1)) = \mathbb Z$,
- $y \mapsto g_t^{(x_1)}(y) := x_{\max}(\widetilde B_t(x_1); y)$ is **non-increasing** on $\mathbb Z$,
- $g_t^{(x_1)}(y) = x_1$ for all $y \ll 0$ and $g_t^{(x_1)}(y) = x_1 - L_H^+(> t)$ for all $y \gg 0$.

At $t = m$, $\widetilde B_m(x_1) = \{x_1\} \times \mathbb Z$ satisfies $(\mathcal I_B)$ with $G_m(x_1) = \emptyset$. For $t = m, m - 1, \dots, 1$:
- If $S_t = V_c^-$ (backward $V_c^+$: $x \ge c \implies y \mapsto y + 1$) or $S_t = H_d^+$ (backward $H_d^-$: $y \ge d \implies x \mapsto x - 1$): by Part 2(b), simply advecting $\widetilde B_{t-1}(x_1) := S_t^{-1}(\widetilde B_t(x_1))$ (and $G_{t-1}(x_1) := S_t^{-1}(G_t(x_1))$) preserves $(\mathcal I_B)$ with **zero** new ghost points added, keeping $g^{(x_1)}(-\infty) = x_1$ and updating $g^{(x_1)}(+\infty)$ to $x_1 - L_H^+(> t - 1)$.
- If $S_t = V_a^+$ (backward $V_a^-$: $x \ge a \implies y \mapsto y - 1$): row $y$ of $B' := V_a^-(\widetilde B_t(x_1))$ is $(\widetilde B_t(x_1)_y \cap (-\infty, a)) \cup (\widetilde B_t(x_1)_{y+1} \cap [a, \infty))$. Let $y^* := \max\{y \in \mathbb Z : g_t^{(x_1)}(y) \ge a\} \in \mathbb Z \cup \{-\infty, +\infty\}$ (well-defined because $g_t^{(x_1)}$ is non-increasing).
  - If $y^* = -\infty$ (i.e. $x_1 < a$): $\widetilde B_t(x_1) \subset (-\infty, a) \times \mathbb Z$, so $B' = \widetilde B_t(x_1)$ satisfies $(\mathcal I_B)$ with zero new ghost points.
  - If $y^* = +\infty$ (i.e. $x_1 - L_H^+(> t) \ge a$): every row $y + 1$ meets $[a, \infty)$, so $B'_y \ne \emptyset$ with $x_{\max}(B'_y) = g_t^{(x_1)}(y + 1) \ge a$, satisfying $(\mathcal I_B)$ with zero new ghost points.
  - If $y^* \in \mathbb Z$ (which occurs **if and only if** $x_1 - L_H^+(> t) < a \le x_1$, i.e. $x_1 \in \{a, a + 1, \dots, a + L_H^+(> t) - 1\}$): put $\widetilde B_{t-1}(x_1) := B' \cup \{(a, y^*)\}$ (adding **one** ghost point to $G_{t-1}(x_1) := V_a^-(G_t(x_1)) \cup \{(a, y^*)\}$). Then for $y < y^*$, $x_{\max}(\widetilde B_{t-1}(x_1)_y) = g_t^{(x_1)}(y + 1) \ge a$; for $y = y^*$, $B'_{y^*} \subset (-\infty, a)$, so $x_{\max}(\widetilde B_{t-1}(x_1)_{y^*}) = a$; and for $y > y^*$, $B'_y = \widetilde B_t(x_1)_y \ne \emptyset$ has $x_{\max} = g_t^{(x_1)}(y) < a$. Hence $(\mathcal I_B)$ is preserved with unchanged asymptotics!

Since every $S_t^{-1}$ is a bijection, at $t = 0$ we have $\widetilde B_0(x_1) = B_0(x_1) \cup G_0(x_1)$ with $\pi_y(\widetilde B_0(x_1)) = \mathbb Z$ and total ghost count
$$
\sum_{x_1 \in \mathbb Z} |G_0(x_1)|
\ =\ \sum_{t_a \in V^+} \#\big\{x_1 \in \mathbb Z : a \le x_1 < a + L_H^+(> t_a)\big\}
\ =\ \sum_{t_a \in V^+} L_H^+(> t_a)
\ =\ C_{\mathrm{row}}(P).
$$
Every empty cell $(x_1, y_0)$ of $P$ satisfies $B_0(x_1) \cap (\mathbb Z \times \{y_0\}) = \emptyset$, forcing $G_0(x_1) \cap (\mathbb Z \times \{y_0\}) \ne \emptyset$, so $\#\mathrm{empty}_{\mathrm{row}}(P) \le \sum_{x_1} |G_0(x_1)| = C_{\mathrm{row}}(P)$, proving (19.7).

Finally, for any 4-sign word $P$ with $C_{\mathrm{row}}(P) = 0$, strip all trailing vertical steps (which preserve $X_1$ and $C_{\mathrm{row}}$). If no horizontal steps remain, $\#\mathrm{empty}_{\mathrm{row}}(P) = 0$. Otherwise the last step $S_{s_*}$ is either $H^+$ (forcing no $V^+$ before $s_*$, so $L_V^+ = 0$ on $P_{\le s_*}$) or $H^-$ (forcing $L_V^- = 0$ on $P_{\le s_*}$); in either case $P_{\le s_*}$ is a 3-sign word with $C_{\mathrm{row}} = 0$, so (19.7) gives $\#\mathrm{empty}_{\mathrm{row}}(P) = \#\mathrm{empty}_{\mathrm{row}}(P_{\le s_*}) = 0$.

**Part 4.** By reflection $(x, y) \mapsto (-x, -y)$ (swapping RED $\leftrightarrow$ BLUE), it suffices to prove $\#\mathrm{empty}_{\mathrm{row}}(B \circ R) \le K_1 K_2$, where $K_1 := L_V^+(R)$ and $K_2 := L_H^+(B)$. Put $A(y_0) := R(\mathbb Z \times \{y_0\})$ and $B^*(x_1) := B^{-1}(\{x_1\} \times \mathbb Z)$, and set $f_{y_0}(x) := y_{\max}(A(y_0); x)$ and $g_{x_1}(y) := x_{\max}(B^*(x_1); y)$. By Part 2 applied to the pure-RED word $R$ and the pure-BLUE word $B$:
- For every $y_0 \in \mathbb Z$, $x \mapsto f_{y_0}(x)$ is **non-decreasing** from $f_{y_0}(-\infty) = y_0$ to $f_{y_0}(+\infty) = y_0 + K_1$, with $(x, f_{y_0}(x)) \in A(y_0)$ and $f_{y_0 + 1}(x) \ge f_{y_0}(x) + 1$ for all $x \in \mathbb Z$.
- For every $x_1 \in \mathbb Z$, $y \mapsto g_{x_1}(y)$ is **non-increasing** from $g_{x_1}(-\infty) = x_1$ to $g_{x_1}(+\infty) = x_1 - K_2$, with $(g_{x_1}(y), y) \in B^*(x_1)$ and $g_{x_1 + 1}(y) \ge g_{x_1}(y) + 1$ for all $y \in \mathbb Z$.

Suppose $(x_1, y_0) \in \mathbb Z^2$ is an empty cell of $B \circ R$, i.e. $A(y_0) \cap B^*(x_1) = \emptyset$. Then $g_{x_1}(f_{y_0}(x)) \ne x$ for all $x \in \mathbb Z$ (otherwise $(x, f_{y_0}(x)) = (g_{x_1}(f_{y_0}(x)), f_{y_0}(x)) \in A(y_0) \cap B^*(x_1)$). Since $x \mapsto g_{x_1}(f_{y_0}(x))$ is bounded, $x_* := \max\{x \in \mathbb Z : g_{x_1}(f_{y_0}(x)) \ge x\} \in \mathbb Z$ is finite and satisfies
$$
g_{x_1}\big(f_{y_0}(x_* + 1)\big) \ \le\ x_* \ <\ g_{x_1}\big(f_{y_0}(x_*)\big).
$$
Since $g_{x_1}$ is non-increasing, $f_{y_0}(x_*) < f_{y_0}(x_* + 1)$ strictly; putting $y_* := \max\{y \in \mathbb Z : g_{x_1}(y) > x_*\} \in \mathbb Z$, we obtain simultaneously
$$
f_{y_0}(x_*) \ \le\ y_* \ <\ f_{y_0}(x_* + 1)
\qquad\text{and}\qquad
g_{x_1}(y_* + 1) \ \le\ x_* \ <\ g_{x_1}(y_*).
$$
From the asymptotic ranges $y_0 \le f_{y_0}(x_*) \le y_* < f_{y_0}(x_* + 1) \le y_0 + K_1$ and $x_1 - K_2 \le g_{x_1}(y_* + 1) \le x_* < g_{x_1}(y_*) \le x_1$, the integers $k := y_* - y_0$ and $l := x_1 - x_* - 1$ satisfy $(k, l) \in \{0, \dots, K_1 - 1\} \times \{0, \dots, K_2 - 1\}$. Define the $K_1$ vertical jump-fronts $X_k(y) := \max\{x \in \mathbb Z : f_{y - k}(x) \le y\}$ and the $K_2$ horizontal jump-fronts $Y_l(x) := \max\{y \in \mathbb Z : g_{x + 1 + l}(y) > x\}$. Then $(x_*, y_*)$ satisfies $x_* = X_k(y_*)$ and $y_* = Y_l(x_*)$. Moreover:
- $y \mapsto X_k(y)$ is **non-increasing**: if $x \le X_k(y + 1)$, then $f_{y + 1 - k}(x) \le y + 1$, so $f_{y - k}(x) \le f_{y + 1 - k}(x) - 1 \le y$, whence $x \le X_k(y)$;
- $x \mapsto Y_l(x)$ is **non-decreasing**: if $y \le Y_l(x)$, then $g_{x + 1 + l}(y) > x$, so $g_{x + 2 + l}(y) \ge g_{x + 1 + l}(y) + 1 > x + 1$, whence $y \le Y_l(x + 1)$.

Consequently, for any fixed $(k, l)$, the simultaneous system $x_* = X_k(y_*),\; y_* = Y_l(x_*)$ has **at most one** solution: if $(x_*, y_*)$ and $(x'_*, y'_*)$ both solve it with $x_* \le x'_*$, then $y_* = Y_l(x_*) \le Y_l(x'_*) = y'_*$ implies $x'_* = X_k(y'_*) \le X_k(y_*) = x_*$, forcing $(x_*, y_*) = (x'_*, y'_*)$. Since $(x_1, y_0) = (x_* + 1 + l,\; y_* - k)$ is uniquely recovered from $(k, l)$ and $(x_*, y_*)$, the map $(x_1, y_0) \mapsto (k, l) \in \{0, \dots, K_1 - 1\} \times \{0, \dots, K_2 - 1\}$ is injective, proving $\#\mathrm{empty}_{\mathrm{row}}(B \circ R) \le K_1 K_2 = C_{\mathrm{row}}(B \circ R)$. The column bound follows by applying the same proof to $(B \circ R)^{-1} = R^{-1} \circ B^{-1}$ (which is `BLUE` $\circ$ `RED`, since $B^{-1}$ is pure RED and $R^{-1}$ is pure BLUE!). This proves (19.8).

**Part 5.** On $\mathbb Z_N^2$, every trajectory obeys $|y_t(x_0, y_0) - y_0| \le K_V$ for all $t$. If $y_0 \in \mathbb Z_N$ lies outside the set $S_H$ of rows whose $K_V$-neighborhood $[y_0 - K_V, y_0 + K_V]$ meets both $J_b$ and $J_b^c$ for some $b \in \{1, \dots, K_H\}$, then all particles starting on row $y_0$ stay on the same side of every $J_b$ throughout the flow, so row $y_0$ translates rigidly ($\#\mathrm{empty}(y_0) = 0$). For each interval $J_b$ and $K_V \ge 1$, at most $4 K_V$ rows $y_0$ have $[y_0 - K_V, y_0 + K_V]$ meeting both $J_b$ and $J_b^c$ (at most $2 K_V$ near each endpoint, or $2 K_V + 1 \le 4 K_V$ when $|J_b| = 1$), so $|S_H| \le 4 K_V K_H$. Symmetrically, running $P^{-1}$ backward on $\{x_1\} \times \mathbb Z_N$ moves every point horizontally by at most $K_H$: if $x_1$ lies outside the analogous set $S_V$ of columns whose $K_H$-neighborhood meets both $I_a$ and $I_a^c$ for some $a \in \{1, \dots, K_V\}$ ($|S_V| \le 4 K_V K_H$), then $P^{-1}(\{x_1\} \times \mathbb Z_N)$ never splits vertically across any $V_{I_a}^{-1}$, hence intersects every row $\mathbb Z_N \times \{y_0\}$ exactly once ($M_{x_1, y_0} \equiv 1$ for all $y_0$). Therefore every empty cell $(x_1, y_0)$ belongs to $S_V \times S_H$, giving $\#\mathrm{empty}_{\mathrm{row}}(P) \le |S_V|\cdot|S_H| \le 16 K_V^2 K_H^2$, proving (19.9). $\square$

---

### 19.3 Verification Suite & Exact 4-Sign Causal Master Conjecture (`scripts/verify_sec19.c`) [NUMERICAL / HEURISTIC — 2026-11-27 08:47 EST]

#### 1. Reproducible Verification (`scripts/verify_sec19.c`) `[NUMERICAL]`
Compiled with `clang -O2 -Wall -Wextra -Werror -lm` (`0` warnings, `TOTAL VIOLATIONS: 0`):
- **Test 1 (Theorem 19.1(1)):** At $K = 1$, $M_{11}^{\mathrm{canon}}$ recovers $M - J_N$ with `err = 0.0e+00`, $\|M_{11}^{\mathrm{canon}}\|_1 = 4.00$ (`H V`) and $0.00$ (`V H`). On Neon's Theorem 23.3 discrete cascade ($L = 2, 3, 4$), appending $H_2$ jumps $\#\mathrm{empty}$ by $8, 15, 24 \ge L^2$, the (18.12) sum matches $M - J_N$ to $\le 4.4\times 10^{-16}$, and $\|C_{V_1[0], H_2}\|_1 = 24, 32, 40 = 8(L + 1)$ (`maxC = 32, 48, 64 = 16 L`), forcing $\|M_{ab}\|_1 \ge 2(L + 1) \to \infty$.
- **Test 2 (Theorem 19.1(2)):**
  - *Unit-step `Rot90`* ($R = 2 L$, $L = 2, 3, 4, 5$, $N = 12 L + 16$): $\min_{(a, b) \in V_0 \times H_2}\|C_{ab}\|_1 = 20, 24, 28, 32 \ge 4(L - 1)$, and the universal lower bound $\frac14\sum_{V_0 \times H_2}\|C_{ab}\|_1 / (4 K_V K_H) = 0.8000, 0.8438, 0.9256, 1.0204 > 1$ (already surpassing $1$ at $L = 5$ and growing linearly as $\Omega(L)$).
  - *Epoch-level `Rot90`* ($R = L$, $L = 2, 4, 6, 8$, $N = 16 L + 32$): the zero-background antiderivative $M^{\mathrm{raw}}$ has exact $L^1$ norm $8, 64, 216, 512 = L^3$ on $Q_{00}$ and background `0.0e+00` on $Q_{01} \cup Q_{10} \cup Q_{11}$, confirming $\min_{f, g}\|M_{V_0, H_2} - f - g\|_1 \ge L^3$ (`LB/(4 K_V K_H) = 0.0800, 0.1322, 0.1869, 0.2420`, growing linearly in $L$).
- **Test 3 (Theorem 19.1(3)):**
  - *1D-integrated `H-sum`* on `Neon + 2 L^2 H_2` ($L = 2, 3, 4, 5$): universal lower bound $\frac12\sum_b\|M_{\bullet, b} D_y^*\|_1/(4 K_V K_H) = 0.5208, 0.6806, 0.8438, 1.0083 > 1$.
  - *Oscillating Neon* `Neon + (H_2^+, H_2^-)^{L^2}` ($L = 2, 3, 4$): final $\#\mathrm{empty} = 4, 9, 16$, while $\sum_t|\Delta_t\#\mathrm{empty}| = 64, 270, 768$ (`ratio/(2 K_V K_H) = 0.4444, 0.5000, 0.5714`, growing as $\Theta(L)$).
  - *`PURE-PAIRS-REV` refutation*: exact collision-free counterexamples at $(W, R) = (3, 2)$ ($14$ steps, $m = 6 > 5 = L_V^-$) and Neon $L = 3, 4, 5$ ($22, 38, 58$ steps; $m = 9 > 7$, $16 > 10$, $25 > 13$; `coll = 0`, `met = m/m`, `x < q` everywhere).
- **Test 4 (Theorem 19.2):** Zero violations across `300` random 4-sign words ($m = 16$) for exact conservation (19.5), `400` pure-BLUE/RED words ($m = 20$) for (19.6), `800` 3-sign words ($m = 20$, all four omitted signs) for (19.7), `400` 4-sign 2-block `BLUE` $\circ$ `RED` & `RED` $\circ$ `BLUE` words ($m = 22$) for (19.8) plus direct verification of the injective jump-front map $(x_1, y_0) \mapsto (k, l)$ across `40` words (`0` collisions), and `200` $\mathbb Z_{32}^2$ interval-shift words for the active-band bound (19.9).
- **Test 5 (4-Sign Causal Master Conjecture Audit):** Across simulated annealing on $\mathbb Z^2$ ($m = 18$, plus earlier $m = 22$ runs in `scratch/test_causal_deep.c`) and $\mathbb Z_{16}^2$ ($m = 14$, plus $\mathbb Z_{15}^2$ $m = 18$): `max(er - C_row) = +0`, `max(J_rec^row - 0.5*VH) = +0.00`, `max(er - 2*VH) = +0` (`0` violations).

#### 2. Sharpened Master Open Target `[HEURISTIC]`
Theorem 19.2 isolates the **exact** remaining core of `(COMB-TV)` and `(COMB-FOLD-ALL)` (and, in the continuum, Carbon's Theorem 24.2 with $\Lambda = 1$):
- **4-Sign Causal Master Conjecture (proved in Theorem 19.2 for all 2-sign, all four 3-sign, $C_{\mathrm{row}} = 0$, and all 4-sign 2-block `BLUE` $\circ$ `RED` / `RED` $\circ$ `BLUE` words, with zero SA violations up to $m = 22$):**
  For **every** 4-sign half-plane composition $P$ on $\mathbb Z^2$ ($m_{\mathrm{sw}} = \infty$),
  $$
  \#\mathrm{empty}_{\mathrm{row}}(P) \ \le\ C_{\mathrm{row}}(P)
  \quad\Longleftrightarrow\quad
  \|M^{\mathrm{row}}(P) - 1\|_1 \ \le\ \#\big\{(a, b) : V_a \text{ before } H_b\big\}
  $$
  (and on $\mathbb Z_N^2$ with interval shifts, $\#\mathrm{empty}_{\mathrm{row}}(P) \le 2\,\#\{(a, b) : V_{I_a} \text{ before } H_{J_b}\}$). Summing rows and columns immediately yields $\#\mathrm{empty}_{\mathrm{row}} + \#\mathrm{empty}_{\mathrm{col}} \le 2 K_V K_H$ and $|\mathcal M_{\mathrm{fold}}^{\mathrm{ep}}| \le 4 K_V K_H$ with exact constant $1$.
- **Exact open step:** Extend Theorem 19.2(4) from $2$ color blocks (`BLUE` $\circ$ `RED`, where the $K_1$ non-increasing $R$-fronts $X_k$ and $K_2$ non-decreasing $B$-fronts $Y_l$ intersect at most once) to $3$ color blocks (`BLUE`$_2$ $\circ$ `RED`$_1$ $\circ$ `BLUE`$_1$, which already contains all $2$-epoch interval maps $H \circ V$ with arbitrary $m_{\mathrm{sw}} = \infty$ inside each block) and general $r$ color blocks. Note that `DEL-MIN` for the causal law — $\exists k \in \{1, \dots, m\}:\; \#\mathrm{empty}_{\mathrm{row}}(P) - \#\mathrm{empty}_{\mathrm{row}}(P \setminus \{S_k\}) \le C_{\mathrm{row}}(P) - C_{\mathrm{row}}(P \setminus \{S_k\})$ — also survived $19{,}200$ SA evaluations at $m = 10, 14$ with `max excess = 0` (`scratch/test_3block_and_delmin_causal.c`) and offers a second independent inductive entry point.


---

## 20. Exact Refutation at 3 Color Blocks of Injective Front Charging, `#empty_row <= C_row`, and the Torus Sum Law `#empty_row + #empty_col <= 2 K_V K_H`; 4-Sign Ghost-Point Envelope, TV-Contraction & Unconditional Cubic Bound ($m_{\mathrm{sw}} = \infty$) (2026-11-27 09:44 EST)

Extending Theorem 19.2(4) from two color blocks (`BLUE` $\circ$ `RED`) to three color blocks (`BLUE`$_2$ $\circ$ `RED`$_1$ $\circ$ `BLUE`$_1$) produces a sharp surprise: **not only** does incremental block-by-block injective front charging fail at three blocks (even with unbounded ratio on the 3-block unstacking cascade $P_{W, R}^{\mathrm{3blk}}$), **the 4-sign causal master conjecture $\#\mathrm{empty}_{\mathrm{row}}(P) \le C_{\mathrm{row}}(P)$ and the conjectured exact torus sum law $\#\mathrm{empty}_{\mathrm{row}} + \#\mathrm{empty}_{\mathrm{col}} \le 2 K_V K_H$ BOTH fail at three blocks / four epochs**! We establish the exact minimal half-plane counterexample $P_2$ ($m = 6$ steps, provably minimal by exhaustive decoupling verification over $\mathbb Z^4$ and $\mathbb Z^5$), an infinite 3-block amplification family $P_R$ with $\#\mathrm{excess}_{\mathrm{row}} / X_{\mathrm{row}} = R \to \infty$ and $\#\mathrm{empty}_{\mathrm{row}} = \frac54 C_{\mathrm{row}}$, and a mirrored 4-epoch torus interval family `P2_mir(D)` violating $\#\mathrm{empty}_{\mathrm{row}} + \#\mathrm{empty}_{\mathrm{col}} \le 2 K_V K_H$ by exact ratio $\frac{19}{18}$ (persisting in the smooth continuum limit on $\mathbb T^2$ as $\|\nu_{\mathrm{row}} - \mathrm{Leb}\|_{\mathrm{TV}} + \|\nu_{\mathrm{col}} - \mathrm{Leb}\|_{\mathrm{TV}} > \frac12 A_V A_H$), while verifying that it does **not** amplify or yield $o(L/\log L)$ mixing and that the three core laws $\|M^{\mathrm{row}} - 1\|_1 \le L_V L_H$ (i.e. single-direction torus $\#\mathrm{empty}_{\mathrm{row}} \le 2 K_V K_H$), $\mathcal J_{\mathrm{rec}}^{\mathrm{row}} \le \frac12 L_V L_H$, and $|\mathcal M_{\mathrm{fold}}^{\mathrm{all}}| \le 4 K_V K_H$ all survive untouched. On the positive side, we generalize the 3-sign backward ghost-point construction of Theorem 19.2(3) to **all 4-sign words with $m_{\mathrm{sw}} = \infty$** via a monotone $x_{\max}$-envelope (`Var A`), proving an exact TV-contraction law, exact ghost/up-crossing and flat-edge conservation identities, an unconditional cubic global bound $\#\mathrm{empty}_{\mathrm{row}}(P) \le C_{\mathrm{row}}(P) + \min(\sum_{t \in T_V} L_H^+(> t) L_H^-(> t),\; \sum_{s \in T_H} L_V^+(< s) L_V^-(< s))$ (improving Theorem 19.2(5) on $\mathbb Z^2$ by an entire power of $\max(L_V, L_H)$ and giving quadratic $O(L_V L_H)$ bounds for all nearly-3-sign words with arbitrary $m_{\mathrm{sw}} = \infty$), and an unconditional 5-line proof of $\|M^{\mathrm{row}}(P) - 1\|_1 \le L_V L_H$ for all 4-sign words with $\le 3$ epochs.

---

### 20.1 Exact 3-Block / 4-Epoch Refutations: Minimal $m = 6$ Half-Plane Witness $P_2$, Amplification Family $P_R$, 3-Block Unstacking Cascade $P_{W, R}^{\mathrm{3blk}}$, and Torus Refutation `P2_mir(D)` [PROVED — 2026-11-27 09:44 EST]

**Theorem 20.1 (Exact 3-Block Refutations of Incremental Front Charging, `#empty_row <= C_row`, `#excess_row <= C X_row`, and the Torus Sum Law `#empty_row + #empty_col <= 2 K_V K_H`).**
1. *(Minimal $m = 6$ 3-block half-plane counterexample $P_2$ on $\mathbb Z^2$, and sharpness at $m \le 5$)* Consider the $6$-step, $3$-block (`BLUE`$_2 \circ$ `RED`$_1 \circ$ `BLUE`$_1$), $4$-epoch half-plane composition on $\mathbb Z^2$:
   $$
   P_2 \ :=\ \underbrace{H_1^+}_{B_2} \;\circ\; \underbrace{(V_{-1}^+)^2 \circ (H_0^-)^2}_{R_1} \;\circ\; \underbrace{V_0^-}_{B_1}
   \qquad (L_V = 3,\; L_H = 3,\; C_{\mathrm{row}} = 4,\; X_{\mathrm{row}} = 1,\; C_{\mathrm{col}} = 0,\; X_{\mathrm{col}} = 4).
   \tag{20.1}
   $$
   Then $\#\mathrm{empty}_{\mathrm{row}}(R_1 \circ B_1) = 2$, while on $P_2 = B_2 \circ R_1 \circ B_1$:
   $$
   \#\mathrm{empty}_{\mathrm{row}}(P_2) = 5 > 4 = C_{\mathrm{row}}(P_2),
   \qquad
   \#\mathrm{excess}_{\mathrm{row}}(P_2) = 2 > 1 = X_{\mathrm{row}}(P_2),
   \qquad
   \|M^{\mathrm{row}}(P_2) - 1\|_1 = 7 > 5 = \#\{V < H\},
   $$
   $$
   \|M^{\mathrm{row}}(P_2) - 1\|_1 + \|M^{\mathrm{col}}(P_2) - 1\|_1 \ =\ 7 + 4 \ =\ 11 \ >\ 9 \ =\ L_V L_H.
   \tag{20.2}
   $$
   In particular, $P_2$ breaks incremental block-by-block charging ($\Delta_{B_2}\#\mathrm{empty}_{\mathrm{row}} = 3 > 2 = L_V^+(R_1) L_H^+(B_2)$), refutes `#empty_row <= C_row`, refutes `DEL-MIN` for `#empty_row <= C_row`, and refutes $\|M^{\mathrm{row}} - 1\|_1 + \|M^{\mathrm{col}} - 1\|_1 \le L_V L_H$. Moreover, $m = 6$ is minimal: by exact cut-gap decoupling ($\Delta_x \le 4 L_H + 1$, $\Delta_y \le 2 L_V + 1$) and exhaustive evaluation over all $4$-sign words of lengths $m = 4$ ($4$ patterns, $836$ configs) and $m = 5$ ($36$ patterns, $263{,}196$ configs) in `scripts/verify_sec20.c`, every half-plane word on $\mathbb Z^2$ with $m \le 5$ satisfies $\#\mathrm{empty}_{\mathrm{row}}(P) \le C_{\mathrm{row}}(P)$.
2. *(Infinite 3-block amplification family $P_R$: unbounded $\#\mathrm{excess}_{\mathrm{row}} / X_{\mathrm{row}}$ and sustained $\frac54$ ratio)* For every integer $R \ge 2$, let $P_R = B_2 \circ R_1 \circ B_1$ ($m = 4 R - 2$, $L_V = L_H = 2 R - 1$, $4$ epochs) be
   $$
   P_R \ :=\ H_{2 R - 1}^+ \;\circ\; \Big(\prod_{s=1}^{R-1} (V_{-2 s + 1}^+)^2\Big) \;\circ\; \Big(\prod_{s=1}^{R-1} (H_{2 s}^-)^2\Big) \;\circ\; V_0^-.
   \tag{20.3}
   $$
   Then $C_{\mathrm{row}}(P_R) = 4(R - 1)$, $X_{\mathrm{row}}(P_R) = 1$, $C_{\mathrm{col}}(P_R) = 0$, $X_{\mathrm{col}}(P_R) = 4(R - 1)^2$, and **exact** occupancy counts are
   $$
   \#\mathrm{excess}_{\mathrm{row}}(P_R) = R = R\,X_{\mathrm{row}}(P_R),
   \qquad
   \#\mathrm{empty}_{\mathrm{row}}(P_R) = 5(R - 1) = \frac{5}{4}\,C_{\mathrm{row}}(P_R),
   \qquad
   \frac{\|M^{\mathrm{row}}(P_R) - 1\|_1}{\#\{V < H\}} = \frac{6 R - 5}{4 R - 3} \xrightarrow{R \to \infty} \frac{3}{2},
   \tag{20.4}
   $$
   with $\#\mathrm{empty}_{\mathrm{col}}(P_R) = 0$, $\#\mathrm{excess}_{\mathrm{col}}(P_R) = 4(R - 1)^2$, and $\|M^{\mathrm{row}}(P_R) - 1\|_1 + \|M^{\mathrm{col}}(P_R) - 1\|_1 = L_V L_H + 2(R - 1)$. In particular, no constant-$C$ bound $\#\mathrm{excess}_{\mathrm{row}} \le C X_{\mathrm{row}}$ holds even at $3$ color blocks.
3. *(3-block Unstacking Cascade $P_{W, R}^{\mathrm{3blk}}$: unbounded failure of incremental block-by-block front charging even when $\#\mathrm{empty}_{\mathrm{row}} \ll C_{\mathrm{row}}$)* For any integers $W \ge 2$, $R \ge 2$, set $B := 2 W$ and define the $3$-block word $P_{W, R}^{\mathrm{3blk}} = B_2 \circ R_1 \circ B_1$ by
   $$
   B_1 := \prod_{j=0}^{W-1} V_{2 j + 3}^-,
   \qquad
   R_1 := \Big(\prod_{s=1}^{R-1} (V_{-(s - 1) B + 2}^+)^2\Big) \Big(\prod_{s=1}^{R-1} (H_{2 s + 4}^-)^B\Big) \Big(\prod_{j=0}^{W-1} V_{2 j + 2}^+\Big),
   \qquad
   B_2 := H_{2 R + 3}^+.
   \tag{20.5}
   $$
   Then $K_1^- = W$, $L_1^+ = W + 2(R - 1)$, $L_1^- = 2 W(R - 1)$, $K_2^+ = 1$, and
   $$
   \#\mathrm{empty}_{\mathrm{row}}(R_1 \circ B_1) = W(R - 1),
   \qquad
   \#\mathrm{empty}_{\mathrm{row}}(P_{W, R}^{\mathrm{3blk}}) = (2 W + 2)(R - 1) + W,
   $$
   so appending the single step $B_2$ increases $\#\mathrm{empty}_{\mathrm{row}}$ by $\Delta_{B_2}\#\mathrm{empty}_{\mathrm{row}} = W R + 2(R - 1) = L_1^+ K_2^+ + W(R - 1)$, yielding $\Delta_{B_2}\#\mathrm{empty}_{\mathrm{row}} / (L_1^+ K_2^+) \sim W/3 \to \infty$ at $W = R$, while $\#\mathrm{empty}_{\mathrm{row}}(P_{W, R}^{\mathrm{3blk}}) \ll 2 W^2(R - 1) + W + 2(R - 1) = C_{\mathrm{row}}(P_{W, R}^{\mathrm{3blk}})$.
4. *(Direct torus refutation `P2_mir(D)` of `#empty_row + #empty_col <= 2 K_V K_H` and continuum $\|\nu_{\mathrm{row}} - \mathrm{Leb}\|_{\mathrm{TV}} + \|\nu_{\mathrm{col}} - \mathrm{Leb}\|_{\mathrm{TV}} \le \frac12 A_V A_H$, while $|\mathcal M_{\mathrm{fold}}^{\mathrm{all}}| < 4 K_V K_H$ survives)* For every integer $D \ge 1$, set $W := 10 D + 16$, $N := 2 W$, and define the $4$-epoch interval-shift composition `P2_mir(D)` on $\mathbb Z_N^2$ ($K_V = 3$, $K_H = 3 D$, $2 K_V K_H = 18 D$, $4 K_V K_H = 36 D$) by:
   $$
   \text{Epoch 1: } V_{[2 D,\; W + 1 - 2 D)}^-, \quad
   \text{Epoch 2: } \big(H_{[2,\; W - 1)}^-\big)^{2 D}, \quad
   \text{Epoch 3: } \big(V_{[D,\; W + 1 - D)}^+\big)^2, \quad
   \text{Epoch 4: } \big(H_{[3,\; W - 2)}^+\big)^D
   \tag{20.6}
   $$
   (and at $D = 1$ even on $\mathbb Z_{32}^2$: $V_{[2, 15)}^-,\; (H_{[2, 15)}^-)^2,\; (V_{[1, 16)}^+)^2,\; H_{[3, 14)}^+$). Then the four corner neighborhoods decouple completely and give exact counts:
   $$
   \#\mathrm{empty}_{\mathrm{row}} = 11 D, \qquad
   \#\mathrm{empty}_{\mathrm{col}} = 8 D, \qquad
   \#\mathrm{empty}_{\mathrm{row}} + \#\mathrm{empty}_{\mathrm{col}} = 19 D > 18 D = 2 K_V K_H \quad \Big(\text{ratio } \frac{19}{18}\Big),
   \tag{20.7}
   $$
   $$
   \|M^{\mathrm{row}} - 1\|_1 + \|M^{\mathrm{col}} - 1\|_1 = 38 D > 36 D = 4 K_V K_H,
   \qquad\text{whereas}\qquad
   |\mathcal M_{\mathrm{fold}}^{\mathrm{final}}| = |\mathcal M_{\mathrm{fold}}^{\mathrm{ep}}| = |\mathcal M_{\mathrm{fold}}^{\mathrm{all}}| = 34 D < 36 D = 4 K_V K_H.
   \tag{20.8}
   $$
   Rescaling to $\mathbb T^2 = (\mathbb R/\mathbb Z)^2$ and smoothing the four step profiles over transition layers of width $\eta \to 0^+$ yields a $C^\infty$ $4$-epoch pure-shear flow with $\|\nu_{\Phi, \mathrm{row}} - \mathrm{Leb}\|_{\mathrm{TV}} + \|\nu_{\Phi, \mathrm{col}} - \mathrm{Leb}\|_{\mathrm{TV}} = (\frac{19}{36} - O(\eta)) A_V A_H > \frac12 A_V A_H$.

*Proof.*
**Part 1.** Direct row-by-row evaluation of $P_2 = H_1^+ \circ (V_{-1}^+)^2 \circ (H_0^-)^2 \circ V_0^-$:
- For $y_0 \le -2$: after $V_0^-$ all $y \le -2 < 0$ (no $H_0^-$); after $(V_{-1}^+)^2$ all $y \le 0 < 1$ (no $H_1^+$); empty $=$ excess $= 0$.
- For $y_0 = -1$: $V_0^-$ sends $x_0 \le -1$ to $y = -1$ and $x_0 \ge 0$ to $y = -2$ (no $H_0^-$); $(V_{-1}^+)^2$ lifts $x_0 = -1$ to $(-1, 1)$ and $x_0 \ge 0$ to $(x_0, 0)$ while fixing $x_0 \le -2$ at $(x_0, -1)$; $H_1^+$ moves only $(-1, 1) \mapsto (0, 1)$, leaving $x_1 = -1$ empty and colliding with $x_0 = 0$ at $x_1 = 0$ (empty $= 1$, excess $= 1$).
- For $y_0 = 0$: $V_0^-$ sends $x_0 \le -1$ to $y = 0$ and $x_0 \ge 0$ to $y = -1$; $(H_0^-)^2$ shifts $x_0 \le -1$ to $x \le -3$ and fixes $x_0 \ge 0$ at $x \ge 0$ (creating the gap $\{-2, -1\}$, so $\#\mathrm{empty}_{\mathrm{row}}(R_1 \circ B_1) = 2$); $(V_{-1}^+)^2$ lifts $x_0 \ge 0$ to $y = 1$ while fixing $x_0 \le -1$ at $y = 0$; $H_1^+$ shifts $x_0 \ge 0$ to $x \ge 1$, leaving $\{-2, -1, 0\}$ empty (empty $= 3$, excess $= 0$).
- For $y_0 = 1$: after $V_0^-$, $y \ge 0$ everywhere so $(H_0^-)^2$ shifts the entire row rigidly by $-2$: $x_0 \le -1 \mapsto (x_0 - 2, 1)$ ($x \le -3$), $x_0 = 0 \mapsto (-2, 0)$, $x_0 \ge 1 \mapsto (x_0 - 2, 0)$ ($x \ge -1$). Then $(V_{-1}^+)^2$ lifts $x_0 \ge 1$ to $y = 2$ while leaving $x_0 \le 0$ unchanged; $H_1^+$ shifts $x_0 \le -1$ to $x \le -2$ (colliding with $x_0 = 0$ at $x_1 = -2$) and $x_0 \ge 1$ to $x \ge 0$, leaving $x_1 = -1$ empty (empty $= 1$, excess $= 1$).
- For $y_0 \ge 2$: all points stay $\ge 1$ after $V_0^-$ and $(V_{-1}^+)^2$, shifting rigidly by $-2 + 1 = -1$ (empty $=$ excess $= 0$).

Summing gives $\#\mathrm{empty}_{\mathrm{row}}(P_2) = 1 + 3 + 1 = 5 > 4 = C_{\mathrm{row}}(P_2)$ and $\#\mathrm{excess}_{\mathrm{row}}(P_2) = 1 + 0 + 1 = 2 > 1 = X_{\mathrm{row}}(P_2)$. Since $C_{\mathrm{col}}(P_2) = 0$ and $X_{\mathrm{col}}(P_2) = 4$, Theorem 19.2(1),(3) yield $\#\mathrm{empty}_{\mathrm{col}}(P_2) = 0$ and $\#\mathrm{excess}_{\mathrm{col}}(P_2) = 4$, proving (20.2).

For minimality at $m \le 5$: any word omitting one of the $4$ signs obeys $\#\mathrm{empty}_{\mathrm{row}} \le C_{\mathrm{row}}$ by Theorem 19.2(3), and stripping any leading $H$-step or trailing $V$-step preserves both $M^{\mathrm{row}}$ and $C_{\mathrm{row}}$ while reducing $m$; hence any counterexample of length $m \le 5$ contains all $4$ signs, starts with $V$ (WLOG $V^-$ by global sign flip $(x, y) \mapsto (-x, -y)$), and ends with $H$. By translation invariance we set $\min_i a_i = 0$ and $\min_j b_j = 0$. If two adjacent sorted vertical cuts satisfy $a_{k+1} - a_k \ge 4 L_H + 2$, then every $x_0 \in [a_k + L_H + 1,\; a_{k+1} - L_H - 1]$ (an interval of length $\ge 2 L_H + 1$) never crosses any vertical cut and shifts rigidly by some $g(y_0)$ with $|g(y_0)| \le L_H$, covering $[a_k + 2 L_H + 1,\; a_{k+1} - 2 L_H - 1]$ with multiplicity $1$ while all $x_0 \le a_k + L_H$ land $\le a_k + 2 L_H$ and all $x_0 \ge a_{k+1} - L_H$ land $\ge a_{k+1} - 2 L_H$; reducing $a_{k+1}, \dots, a_{L_V}$ by $1$ removes one multiplicity-$1$ column without changing $\#\mathrm{empty}_{\mathrm{row}}$. Symmetrically, if $b_{k+1} - b_k \ge 2 L_V + 2$, every row $y_0 \in [b_k + L_V + 1,\; b_{k+1} - L_V - 1]$ avoids all horizontal cuts and has zero empties, so reducing $b_{k+1}, \dots, b_{L_H}$ by $1$ leaves $\#\mathrm{empty}_{\mathrm{row}}$ unchanged. Thus every $4$-sign word of length $m \in \{4, 5\}$ reduces to sorted gaps $\Delta_x \le 4 L_H + 1$ and $\Delta_y \le 2 L_V + 1$; exhaustive evaluation of all $836$ ($m = 4$) and $263{,}196$ ($m = 5$) configurations in `scripts/verify_sec20.c` yields $\max(\#\mathrm{empty}_{\mathrm{row}} - C_{\mathrm{row}}) = 0$.

**Part 2.** In $P_R$ ($R \ge 2$):
- On every **odd row** $y_0 = 2 m + 1$ ($0 \le m \le R - 1$): after $V_0^-$, $x_0 \le -1$ has $y = 2 m + 1$ and $x_0 \ge 0$ has $y = 2 m$; both lie in $[2 m, 2 m + 2)$ and trigger the exact same $m$ pairs $(H_{2 s}^-)^2$ ($1 \le s \le m$), shifting the entire row rigidly by $-2 m$ so that $x_0 = -1$ lands at $x = -2 m - 1$ ($y = 2 m + 1$) immediately left of $x_0 = 0$ at $x = -2 m$ ($y = 2 m$). Under $\prod_{s=1}^{R-1}(V_{-2 s + 1}^+)^2$, the cuts $a_s = -2 s + 1 \le -2 m - 1$ (equivalently $a_s \le -2 m$) are precisely $s = m + 1, \dots, R - 1$ ($R - 1 - m$ pairs), lifting both $x = -2 m - 1$ and $x = -2 m$ by $+2(R - 1 - m)$ onto heights $2 R - 1$ and $2 R - 2$ respectively! Meanwhile:
  - For $m = 0$: $x \le -2$ has height $\le 2 R - 3 < 2 R - 1$ and $x \ge 0$ has height $2 R - 2 < 2 R - 1$, so $H_{2 R - 1}^+$ shifts only $x = -1$ onto $x = 0$ (`er = 1, exr = 1`).
  - For $1 \le m \le R - 2$: $x \le -2 m - 2$ stays $\le 2 R - 3$, $x = -2 m - 1$ ($y = 2 R - 1$) shifts onto $x = -2 m$ ($y = 2 R - 2$), and $x \ge -2 m + 1$ has height $\ge 2 R$ and shifts to $\ge -2 m + 2$, leaving $-2 m - 1$ and $-2 m + 1$ empty (`er = 2, exr = 1`).
  - For $m = R - 1$: all $x \le -2 R + 1$ have height $2 R - 1$ and shift right onto $x \le -2 R + 2$ (colliding with $x = -2 R + 2$ at height $2 R - 2$), while $x \ge -2 R + 3$ jump to height $2 R$ and shift to $\ge -2 R + 4$, leaving $-2 R + 3$ empty (`er = 1, exr = 1`).
  Summing over $m = 0, \dots, R - 1$ gives `exr = R` and `er = 1 + 2(R - 2) + 1 = 2 R - 2`.
- On every **even row** $y_0 = 2 m$ ($1 \le m \le R - 1$): $x_0 \le -1$ ($y = 2 m$) shifts by $-2 m$ to $x \le -2 m - 1$ while $x_0 \ge 0$ ($y = 2 m - 1$) shifts by $-2(m - 1)$ to $x \ge -2 m + 2$ (gap $\{-2 m, -2 m + 1\}$). Under $V^+$, $x \le -2 m - 1$ stays $\le 2 R - 2 < 2 R - 1$, while $x \ge -2 m + 2$ lifts by $\ge 2(R - m)$ onto $\ge 2 R - 1$ and shifts right to $\ge -2 m + 3$, leaving $\{-2 m, -2 m + 1, -2 m + 2\}$ empty (`er = 3, exr = 0`).
- Rows $y_0 \le 0$ stay $\le 2 R - 2 < 2 R - 1$ and rows $y_0 \ge 2 R$ stay $\ge 2 R - 1$ everywhere (`er = exr = 0`).

Summing yields $\#\mathrm{excess}_{\mathrm{row}}(P_R) = R$, $\#\mathrm{empty}_{\mathrm{row}}(P_R) = (2 R - 2) + 3(R - 1) = 5(R - 1)$, and $C_{\mathrm{col}} = 0 \implies \#\mathrm{empty}_{\mathrm{col}} = 0,\; \#\mathrm{excess}_{\mathrm{col}} = X_{\mathrm{col}} = 4(R - 1)^2$, proving (20.4).

**Part 3.** In $P_{W, R}^{\mathrm{3blk}}$: $B_1$ and the first $W$ steps $\prod_{j=0}^{W-1} V_{2 j + 2}^+$ of $R_1$ form a $W$-tooth single-column comb raising columns $x = 2 j + 2$ ($0 \le j < W$) by $+1$. Under $\prod_{s=1}^{R-1} (H_{2 s + 4}^-)^B$:
- Each row $y_0 = 2 m + 2$ ($1 \le m \le R$) has heights $\{2 m + 2, 2 m + 3\} \subset [2 m + 2, 2 m + 4)$, so the entire row shifts rigidly left by $-(m - 1) B$, placing its $W$ teeth in $[-(m - 1) B + 2,\; -(m - 1) B + 2 W]$, pairwise disjoint across $m = 1, \dots, R$. The final $2(R - 1)$ steps $\prod_{s=1}^{R-1}(V_{-(s-1)B+2}^+)^2$ lift block $m$ by $+2(R - m)$, stacking all $R$ blocks of $W$ teeth onto heights $\{2 R + 2, 2 R + 3\}$; hence $B_2 = H_{2 R + 3}^+$ creates $W$ empty columns on each of the $R$ rows $y_0 = 2 m + 2$ (plus $1$ empty column at each of the $2(R - 1)$ block-transition lifts on the remaining rows), giving $\Delta_{B_2}\#\mathrm{empty}_{\mathrm{row}} = W R + 2(R - 1)$ while $\#\mathrm{empty}_{\mathrm{row}}(R_1 \circ B_1) = W(R - 1)$ (on the $R - 1$ boundary rows $y_0 = 2 s + 3$, where each of the $W$ teeth at height $2 s + 4$ shifts left by $-B$ past the base at height $2 s + 3$, leaving $W$ gaps per boundary row).

**Part 4.** In `P2_mir(D)` on $\mathbb Z_N^2$ ($W = 10 D + 16$, $N = 2 W$), the left and right interval endpoints are separated by $\ge W - 4 D - 5 = 6 D + 11 > 2(K_V + K_H) = 6 D + 6$, so the four corner neighborhoods decouple completely into four exact half-plane problems on $\mathbb Z^2$:
- **Corner $(0, 0)$:** $H_3^{+D} \circ V_D^{+2} \circ H_2^{-2 D} \circ V_{2 D}^-$, which is $P_2$ stretched horizontally by factor $D$ (each $x$-column replaced by a $D$-block), contributing $(\#\mathrm{empty}_{\mathrm{row}}, \#\mathrm{excess}_{\mathrm{row}}, \#\mathrm{empty}_{\mathrm{col}}, \#\mathrm{excess}_{\mathrm{col}}) = (5 D, 2 D, 0, 4 D)$.
- **Corner $(W, 0)$:** crossing the right $V$-endpoints $x_1 = W + 1 - 2 D$, $x_2 = W + 1 - D = x_1 + D$ near $y = 2, 3$ yields (up to constant baseline shifts) $H_3^{+D} \circ V_{x_2}^{-2} \circ H_2^{-2 D} \circ V_{x_1}^+$, which directly gives $(D, 4 D, 4 D, 0)$ (empty $[x_1 - 2 D, x_1 - D)$ on $y_0 = 2$; excesses on $y_0 = 1, 2, 3$; columns $C_{\mathrm{col}} = 4 D, X_{\mathrm{col}} = 0$).
- **Corner $(0, W)$:** crossing the left $V$-endpoints near the right $H$-endpoints $y_1 = W - 1, y_2 = W - 2$ yields $H_{W - 2}^{-D} \circ V_D^{+2} \circ H_{W - 1}^{+2 D} \circ V_{2 D}^-$, giving $(D, 4 D, 4 D, 0)$ (empty $[D, 2 D)$ on $y_0 = W - 4$; excesses on $y_0 = W - 4, W - 3, W - 1$; columns $C_{\mathrm{col}} = 4 D, X_{\mathrm{col}} = 0$).
- **Corner $(W, W)$:** entering from the exterior via $u = W - x, v = W - y$ yields $H_3^{-D} \circ V_D^{-2} \circ H_2^{+2 D} \circ V_{2 D}^+$ (note that $V_D^{-2}$ sits left of $V_{2 D}^+$ while $H_2^{+2 D}$ shifts right, giving $C_{\mathrm{row}} = 4 D, X_{\mathrm{row}} = D$ with exact row empties $2 D, 0, D, D$ on $v_0 = 1, 2, 3, 4$ and excess $D$ on $v_0 = 4$), contributing $(4 D, D, 0, 4 D)$.

Summing all four corners gives $\#\mathrm{empty}_{\mathrm{row}} = (5 + 1 + 1 + 4) D = 11 D$, $\#\mathrm{excess}_{\mathrm{row}} = (2 + 4 + 4 + 1) D = 11 D$, $\#\mathrm{empty}_{\mathrm{col}} = \#\mathrm{excess}_{\mathrm{col}} = 8 D$, proving (20.7) and the first half of (20.8). Furthermore, every row-colliding column has multiplicity $2$ (contributing $2 \cdot 11 D = 22 D$ row-folded particles) and every column-colliding row has multiplicity $2$ (contributing $2 \cdot 8 D = 16 D$ column-folded particles), with exact overlap $4 D$ particles folded in both row and column (and no transient folds vanish between epochs), yielding $|\mathcal M_{\mathrm{fold}}^{\mathrm{final}}| = |\mathcal M_{\mathrm{fold}}^{\mathrm{ep}}| = |\mathcal M_{\mathrm{fold}}^{\mathrm{all}}| = 22 D + 16 D - 4 D = 34 D < 36 D = 4 K_V K_H$, proving (20.8). Rescaling $(x, y) \mapsto (x/N, y/N) \in \mathbb T^2$ and replacing each indicator shift by a $C^\infty$ monotone ramp of width $\eta \ll 1/N$ preserves $A_V = \frac{2 K_V}{N}$, $A_H = \frac{2 K_H}{N}$ ($A_V A_H = \frac{4 K_V K_H}{N^2}$) while perturbing the row/column pushforwards in TV by $O(\eta A_V A_H)$, yielding $\|\nu_{\Phi, \mathrm{row}} - \mathrm{Leb}\|_{\mathrm{TV}} + \|\nu_{\Phi, \mathrm{col}} - \mathrm{Leb}\|_{\mathrm{TV}} = (\frac{19}{36} - O(\eta)) A_V A_H > \frac12 A_V A_H$. $\square$

---

### 20.2 4-Sign Backward Ghost-Point Envelope (`Var A`), Exact TV-Contraction, Unconditional All-4-Sign Cubic Bound ($m_{\mathrm{sw}} = \infty$), and 3-Epoch Single-Direction Law [PROVED — 2026-11-27 09:44 EST]

Theorem 20.1 proves that the exact constant-$1$ causal law $\#\mathrm{empty}_{\mathrm{row}} \le C_{\mathrm{row}}$ fails at $3$ blocks / $4$ epochs. We now generalize the backward ghost-point construction of Theorem 19.2(3) to **arbitrary 4-sign words ($m_{\mathrm{sw}} = \infty$)** without assuming monotonicity of the envelope, obtaining an exact TV-contraction mechanism and an unconditional cubic bound that strictly improves Theorem 19.2(5) on $\mathbb Z^2$ and yields quadratic $O(L_V L_H)$ bounds whenever any one of the four signs has bounded count.

**Theorem 20.2 (4-Sign Backward Ghost-Point Envelope, Exact TV-Contraction & Conservation Laws, Unconditional Cubic Global Bound for All $m_{\mathrm{sw}} = \infty$, and Exact 3-Epoch $\|M^{\mathrm{row}} - 1\|_1 \le L_V L_H$).** *Let $P = S_m \cdots S_1$ be any finite composition of half-plane unit shifts $V_a^\pm, H_b^\pm$ on $\mathbb Z^2$ ($m_{\mathrm{sw}} = \infty$) with sign counts $(L_V^+, L_V^-, L_H^+, L_H^-)$ ($L_V = L_V^+ + L_V^-$, $L_H = L_H^+ + L_H^-$).*
1. *(4-sign backward ghost-point envelope `Var A` and exact conservation)* Define $g_t : \mathbb Z \times \mathbb Z \to \mathbb Z$ inductively from $t = m$ down to $t = 0$ by $g_m(x_1, y) \equiv x_1$, and for $t = m, \dots, 1$:
   - if $S_t = H_b^\varepsilon$ ($\varepsilon \in \{\pm 1\}$): $g_{t-1}(x_1, y) := g_t(x_1, y) - \varepsilon\,\mathbf 1_{y \ge b}$;
   - if $S_t = V_a^\delta$ ($\delta \in \{\pm 1\}$):
     $$
     g_{t-1}(x_1, y) \ :=\ \Phi_a\big(g_t(x_1, y),\; g_t(x_1, y + \delta)\big)
     \ :=\ \begin{cases}
     g_t(x_1, y + \delta) & \text{if } g_t(x_1, y + \delta) \ge a, \\
     \min\big(g_t(x_1, y),\; a\big) & \text{if } g_t(x_1, y + \delta) < a,
     \end{cases}
     \tag{20.9}
     $$
     with step ghost count $G_t := \#\{(x_1, y) : g_t(x_1, y) \ge a > g_t(x_1, y + \delta)\}$ and up-crossing count $U_t := \#\{(x_1, y) : g_t(x_1, y) < a \le g_t(x_1, y + \delta)\}$.
   Then $x_1 \mapsto g_t(x_1, y)$ is non-decreasing for all $t, y$, and setting $G_{\max}(P) := \sum_{t \in T_V} G_t$ and $U_{\max}(P) := \sum_{t \in T_V} U_t$:
   $$
   \#\mathrm{empty}_{\mathrm{row}}(P) \ \le\ G_{\max}(P),
   \qquad
   G_{\max}(P) - U_{\max}(P) \ =\ C_{\mathrm{row}}(P) - X_{\mathrm{row}}(P).
   \tag{20.10}
   $$
   Moreover, the total horizontal flat-edge count $F(t) := \#\{(x_1, y) : g_t(x_1 + 1, y) = g_t(x_1, y)\}$ and excess jump count $J(t) := \sum_{x_1, y} (g_t(x_1 + 1, y) - g_t(x_1, y) - 1)_+$ satisfy $J(t) - F(t) = X_{\mathrm{row}}(> t) - C_{\mathrm{row}}(> t)$ identically, and at every $S_t = V_a^\delta$, $G_t = (F(t - 1) - F(t)) + \mathrm{c1g}_t + \mathrm{fdel}_t$ where $\mathrm{c1g}_t$ counts Case-1 rows with $g_t(X(y + \delta), y + \delta) > a$ and $\mathrm{fdel}_t$ counts flat edges overwritten on Case-2 rows.
2. *(Exact upward/downward TV-contraction)* For every $t \in \{0, \dots, m\}$ and every $x_1 \in \mathbb Z$, the operator $\Phi_a$ never increases $\mathrm{TV}_y(g_t(x_1, \cdot))$, and consequently the downward variation $D(g_t(x_1, \cdot)) := \sum_y (g_t(x_1, y) - g_t(x_1, y + 1))_+$ and upward variation $U(g_t(x_1, \cdot)) := \sum_y (g_t(x_1, y + 1) - g_t(x_1, y))_+$ obey unconditionally:
   $$
   D\big(g_t(x_1, \cdot)\big) \ \le\ L_H^+(> t),
   \qquad
   U\big(g_t(x_1, \cdot)\big) \ \le\ L_H^-(> t),
   \qquad
   x_1 - L_H^+(> t) \ \le\ g_t(x_1, y) \ \le\ x_1 + L_H^-(> t).
   \tag{20.11}
   $$
3. *(Exact per-step crossing bound and unconditional all-4-sign cubic global bound for $m_{\mathrm{sw}} = \infty$)* At every vertical step $S_t = V_a^+$ (resp. $V_a^-$), $G_t \le L_H^+(> t)\big(1 + L_H^-(> t)\big)$ (resp. $G_t \le L_H^-(> t)\big(1 + L_H^+(> t)\big)$). Summing over $t \in T_V$ and applying the time-reversal-swap symmetry $P \mapsto S P^{-1} S^{-1}$ yields unconditionally for **every** 4-sign word $P$ on $\mathbb Z^2$ ($m_{\mathrm{sw}} = \infty$):
   $$
   \#\mathrm{empty}_{\mathrm{row}}(P)
   \ \le\ C_{\mathrm{row}}(P) \;+\; \min\!\left(\sum_{t \in T_V} L_H^+(> t)\,L_H^-(> t),\;\; \sum_{s \in T_H} L_V^+(< s)\,L_V^-(< s)\right)
   \ \le\ C_{\mathrm{row}}(P) \;+\; \min\!\big(L_V L_H^+ L_H^-,\;\; L_H L_V^+ L_V^-\big).
   \tag{20.12}
   $$
   In particular:
   - *(a)* **(Unified 3-sign and nearly-3-sign quadratic bound):** whenever $M := \min(L_V^+, L_V^-, L_H^+, L_H^-) = 0$, (20.12) recovers all four 3-sign theorems (Theorem 19.2(3)) in one stroke; whenever $M \ge 1$ is bounded, $\#\mathrm{empty}_{\mathrm{row}}(P) \le (M + 1)\,L_V L_H$ for all $m_{\mathrm{sw}} = \infty$.
   - *(b)* **(Unconditional all-4-sign cubic bound on $\mathbb Z^2$):** $\#\mathrm{empty}_{\mathrm{row}}(P) \le C_{\mathrm{row}}(P) + \frac14 L_V L_H \min(L_V, L_H)$ for all $m_{\mathrm{sw}} = \infty$ (and for finite-support interval shifts on $\mathbb Z^2$ with $L_V^+ = L_V^- = K_V$, $L_H^+ = L_H^- = K_H$, $\#\mathrm{empty}_{\mathrm{row}}(P) \le 2 K_V K_H + 2 K_V K_H \min(K_V, K_H)$, improving Theorem 19.2(5) by a full factor of $\max(K_V, K_H)$).
   - *(c)* **(3-block specialization):** for $P = B_2 \circ R_1 \circ B_1$, the $t \in B_2$ terms in $\sum_{t \in T_V} L_H^+(> t) L_H^-(> t)$ vanish identically (and the $s \in B_1$ terms in $\sum_{s \in T_H} L_V^+(< s) L_V^-(< s)$ vanish identically), giving
     $$
     \#\mathrm{empty}_{\mathrm{row}}(B_2 \circ R_1 \circ B_1) \ \le\ C_{\mathrm{row}}(P) + \min\!\Big(\big(K_1^-(K_1^+ + K_2^+) + L_1^+ K_2^+\big) L_1^-,\;\; L_1^+\big(K_1^- L_1^- + K_2^+(K_1^- + K_2^-)\big)\Big).
     \tag{20.13}
     $$
4. *(Unconditional exact single-direction law for all $\le 3$-epoch 4-sign words)* For **every** 4-sign composition $P$ on $\mathbb Z^2$ with at most $3$ epochs (arbitrary $H \circ V$, $V \circ H \circ V$, or $H \circ V \circ H$),
   $$
   \|M^{\mathrm{row}}(P) - 1\|_1 \ =\ \#\mathrm{empty}_{\mathrm{row}}(P) + \#\mathrm{excess}_{\mathrm{row}}(P) \ \le\ L_V L_H.
   \tag{20.14}
   $$

*Proof.*
**Part 1.** Inductively maintain supersets $\widetilde B_t(x_1) = B_t(x_1) \cup G_t(x_1)$ of $B_t(x_1) := P_{> t}^{-1}(\{x_1\} \times \mathbb Z)$ with $\pi_y(\widetilde B_t(x_1)) = \mathbb Z$, $x_{\max}(\widetilde B_t(x_1); y) = g_t(x_1, y)$, and asymptotic values $g_t(x_1, -\infty) = x_1$, $g_t(x_1, +\infty) = x_1 - L_H^+(> t) + L_H^-(> t)$. At $t = m$, $\widetilde B_m(x_1) = \{x_1\} \times \mathbb Z$ has $G_m = \emptyset$. Under $S_t = H_b^\varepsilon$, $S_t^{-1}$ shifts row $y$ rigidly by $-\varepsilon\mathbf 1_{y \ge b}$ with zero new ghosts. Under $S_t = V_a^\delta$, row $y$ of $B' := V_a^{-\delta}(\widetilde B_t(x_1))$ is $(\widetilde B_t(x_1)_y \cap (-\infty, a)) \cup (\widetilde B_t(x_1)_{y + \delta} \cap [a, \infty))$:
- if $g_t(x_1, y + \delta) \ge a$, the second piece is nonempty with $\max = g_t(x_1, y + \delta) \ge a$;
- if $g_t(x_1, y) < a$ and $g_t(x_1, y + \delta) < a$, the first piece equals $\widetilde B_t(x_1)_y \ne \emptyset$ with $\max = g_t(x_1, y) < a$;
- if $g_t(x_1, y) \ge a > g_t(x_1, y + \delta)$, we add one ghost point $(a, y)$ to $G_{t-1}(x_1)$, yielding $\widetilde B_{t-1}(x_1)_y \ne \emptyset$ with $\max = a$.

In all three cases $x_{\max}(\widetilde B_{t-1}(x_1); y) = \Phi_a(g_t(x_1, y), g_t(x_1, y + \delta))$, which is non-decreasing in both arguments (for fixed $q \ge a$, $\Phi_a(p, q) = q$; for fixed $q < a$, $\Phi_a(p, q) = \min(p, a)$), preserving non-decreasingness in $x_1$ and preserving asymptotics $g_{t-1}(x_1, \pm\infty) = g_t(x_1, \pm\infty)$. Since every $S_t^{-1}$ is bijective and every empty cell $(x_1, y_0)$ requires a ghost in row $y_0$ of $\widetilde B_0(x_1)$, $\#\mathrm{empty}_{\mathrm{row}}(P) \le \sum_{x_1}|G_0(x_1)| = G_{\max}(P)$. For each $S_t = V_a^\delta$ and each $x_1 \in \mathbb Z$, the 1D crossing-number identity gives $\#\{y : g_t(x_1, y) \ge a > g_t(x_1, y + \delta)\} - \#\{y : g_t(x_1, y) < a \le g_t(x_1, y + \delta)\} = \delta(\mathbf 1_{g_t(x_1, -\infty) \ge a} - \mathbf 1_{g_t(x_1, +\infty) \ge a})$; summing over $x_1 \in \mathbb Z$ yields $G_t - U_t = \delta(L_H^+(> t) - L_H^-(> t))$, and summing over $t \in T_V$ gives $G_{\max}(P) - U_{\max}(P) = C_{\mathrm{row}}(P) - X_{\mathrm{row}}(P)$, proving (20.10).

For the flat-edge identity: at fixed $t, y$, $g_t(x_1, y) - x_1$ approaches $\phi_t(y)$ as $x_1 \to -\infty$ and $\phi_t(y + \sigma_t)$ as $x_1 \to +\infty$ (more precisely, summing $\Delta_{x_1} g_t - 1$ over $x_1, y$ telescopes to $X_{\mathrm{row}}(> t) - C_{\mathrm{row}}(> t)$ inductively: unchanged by $H_b^\varepsilon$, and shifted by $U_t - G_t$ at $V_a^\delta$). At $S_t = V_a^\delta$ and row $y$, let $X(z) := \min\{x_1 : g_t(x_1, z) \ge a\}$; since $g_t(X(z) - 1, z) < a \le g_t(X(z), z)$, the boundary edge $(X(z) - 1, X(z))$ is never flat, so $f(g_t(\cdot, z)) = f_<(g_t(\cdot, z)) + f_\ge(g_t(\cdot, z))$. On Case-1 rows ($X(y) < X(y + \delta)$), $g_{t-1}(\cdot, y)$ inserts a flat plateau of value $a$ on $[X(y), X(y + \delta) - 1]$, adding $G_t(y) - \mathbf 1_{g_t(X(y + \delta), y + \delta) > a}$ flat edges to $f_<(g_t(\cdot, y)) + f_\ge(g_t(\cdot, y + \delta))$; on Case-2 rows ($X(y + \delta) < X(y)$), it drops the flat edges of $g_t(\cdot, y)$ in $[X(y + \delta) - 1, X(y) - 1]$. Summing over $y \in \mathbb Z$ (so $\sum_y (f_<(y) + f_\ge(y + \delta)) = F(t)$) yields $F(t - 1) - F(t) = G_t - \mathrm{c1g}_t - \mathrm{fdel}_t$.

**Part 2.** Fix $g : \mathbb Z \to \mathbb Z$ constant near $\pm\infty$, $a \in \mathbb Z$, and $\delta \in \{\pm 1\}$ (WLOG $\delta = +1$ by $y \mapsto -y$), and set $g' := \Phi_a(g(\cdot), g(\cdot + 1))$. Split $g = g_+ + g_- - a$ with $g_+ := \max(g, a) \ge a$ and $g_- := \min(g, a) \le a$. For every $y \in \mathbb Z$, $|g(y + 1) - g(y)| = |g_+(y + 1) - g_+(y)| + |g_-(y + 1) - g_-(y)|$, so $\mathrm{TV}_y(g) = \mathrm{TV}_y(g_+) + \mathrm{TV}_y(g_-)$. Direct inspection of (20.9) gives identically
$$
g'_+(y) \ =\ g_+(y + 1),
\qquad
g'_-(y) \ =\ \begin{cases} a & \text{if } g_-(y + 1) = a, \\ g_-(y) & \text{if } g_-(y + 1) < a. \end{cases}
$$
Thus $\mathrm{TV}_y(g'_+) = \mathrm{TV}_y(g_+)$. Let $S := \{y \in \mathbb Z : g_-(y + 1) = a\}$, a finite union of maximal contiguous intervals $I_j = [u_j, v_j]$ (possibly with $u_1 = -\infty$ or $v_r = +\infty$). On any finite block $[u, v] \subset S$, $u - 1 \notin S$ and $v + 1 \notin S$ while $v \in S \implies g_-(v + 1) = a = g'_-(v + 1)$; hence on the edges $\{(u - 1, u), \dots, (v, v + 1)\}$, $g'_-$ jumps directly from $g_-(u - 1)$ to $a$ and stays at $a$, contributing $|a - g_-(u - 1)| = |g_-(v + 1) - g_-(u - 1)| \le \sum_{y = u - 1}^v |g_-(y + 1) - g_-(y)|$ by the triangle inequality (and identically for semi-infinite rays, where the infinite endpoint already equals $a$). Since distinct maximal blocks are separated by $\ge 1$ point outside $S$, their edge sets are pairwise disjoint, proving $\mathrm{TV}_y(g'_-) \le \mathrm{TV}_y(g_-)$ and hence $\mathrm{TV}_y(g') \le \mathrm{TV}_y(g)$.

Inducting from $t = m$ ($\mathrm{TV}_y(g_m) = 0$) down to $t = 0$ — each $H_b^\varepsilon$ changes $\mathrm{TV}_y$ by at most $+1$ and each $V_a^\delta$ does not increase $\mathrm{TV}_y$ — gives $D(g_t) + U(g_t) = \mathrm{TV}_y(g_t) \le L_H^+(> t) + L_H^-(> t)$. Combining with the exact telescoping identity $D(g_t) - U(g_t) = g_t(x_1, -\infty) - g_t(x_1, +\infty) = L_H^+(> t) - L_H^-(> t)$ yields $D(g_t) \le L_H^+(> t)$ and $U(g_t) \le L_H^-(> t)$, and integrating from $y = -\infty$ gives $x_1 - L_H^+(> t) \le g_t(x_1, y) \le x_1 + L_H^-(> t)$, proving (20.11).

**Part 3.** Fix $S_t = V_a^+$ ($\delta = +1$; the case $\delta = -1$ is identical by $y \mapsto -y$, swapping $p \leftrightarrow q$) and write $p := L_H^+(> t)$, $q := L_H^-(> t)$, and $c(x_1) := \#\{y \in \mathbb Z : g_t(x_1, y) \ge a > g_t(x_1, y + 1)\}$. By (20.11), $c(x_1) = 0$ whenever $x_1 < a - q$ (since $g_t \le x_1 + q < a$) or $x_1 \ge a + p$ (since $g_t \ge x_1 - p \ge a$).
- For $x_1 = a - j$ ($1 \le j \le q$): if $c := c(a - j) \ge 1$ with down-crossings $y_1 < \dots < y_c$, then $c \le D(g_t) \le p$; also $g_t(a - j, -\infty) = a - j$, so $U(g_t)$ accumulates at least $a - (a - j) = j$ on $(-\infty, y_1]$ and at least $1$ on each edge-disjoint interval $[y_{i-1} + 1, y_i]$ ($2 \le i \le c$), giving $q \ge j + (c - 1) \implies c(a - j) \le \min(p,\; q - j + 1)$.
- For $x_1 = a + k$ ($0 \le k \le p - 1$): if $c := c(a + k) \ge 1$ with down-crossings $y_1 < \dots < y_c$, then $y_i \ge y_{i-1} + 2$ for $i \ge 2$ (since $g_t(y_{i-1} + 1) < a \le g_t(y_i)$), so $D(g_t)$ accumulates at least $(a + k) - (a - 1) = k + 1$ on $(-\infty, y_1 + 1]$ and at least $1$ on each edge $(y_i, y_i + 1)$ ($2 \le i \le c$), giving $p \ge k + c \implies c \le p - k$; simultaneously $U(g_t) \ge c - 1$ on $[y_{i-1} + 1, y_i]$ gives $c \le 1 + q$, so $c(a + k) \le \min(p - k,\; 1 + q)$.

Summing over $x_1 \in [a - q,\; a + p - 1]$:
- If $p \ge q$: $G_t \le \sum_{r=1}^q r + (p - q)(1 + q) + \sum_{r=1}^q r = q(q + 1) + (p - q)(1 + q) = p(1 + q)$.
- If $p < q$: $G_t \le \big((q - p) p + \sum_{r=1}^p r\big) + \sum_{r=1}^p r = (q - p) p + p(p + 1) = p(1 + q)$.

Hence $G_t \le p(1 + q)$ for all $p, q \ge 0$. Summing over $t \in T_V$ gives $\#\mathrm{empty}_{\mathrm{row}}(P) \le G_{\max}(P) \le C_{\mathrm{row}}(P) + \sum_{t \in T_V} L_H^+(> t) L_H^-(> t)$. Applying the same bound to $P^* := S P^{-1} S^{-1}$ (where $S(x, y) = (y, x)$), which obeys $M^{\mathrm{row}}(P^*) = (M^{\mathrm{row}}(P))^T$, $C_{\mathrm{row}}(P^*) = C_{\mathrm{row}}(P)$, and swaps $(L_V^+, L_V^-, L_H^+, L_H^-) \mapsto (L_H^-, L_H^+, L_V^-, L_V^+)$ while reversing time, yields the symmetric bound $C_{\mathrm{row}}(P) + \sum_{s \in T_H} L_V^+(< s) L_V^-(< s)$, proving (20.12) and its specializations *(a)*–*(c)*.

**Part 4.** Leading horizontal steps permute each row $\mathbb Z \times \{y_0\}$ bijectively and trailing vertical steps preserve $X_1$, so every $\le 3$-epoch word reduces without changing $M^{\mathrm{row}}$ to a $2$-epoch word $H \circ V$ with $V(x, y) = (x,\; y + f(x))$, $H(x, y) = (x + g(y),\; y)$, $\mathrm{TV}(f) \le L_V$, $\mathrm{TV}(g) \le L_H$. For each fixed $y_0$, write $h(x) := X_1(x, y_0) = x + g(y_0 + f(x))$. Since $h(x) - x$ is constant near $\pm\infty$, every empty column $x' \notin h(\mathbb Z)$ has $x_* := \max\{x : h(x) < x'\}$ finite with $h(x_*) < x' < h(x_* + 1)$, so $\#\mathrm{empty}(h) \le \sum_x (h(x + 1) - h(x) - 1)_+$; combining with $\#\mathrm{empty}(h) - \#\mathrm{excess}(h) = \sum_x (h(x + 1) - h(x) - 1)$ gives $\#\mathrm{excess}(h) \le \sum_x (1 - (h(x + 1) - h(x)))_+$ and hence
$$
\|M^{\mathrm{row}}_{(\cdot, y_0)} - 1\|_1 \ =\ \#\mathrm{empty}(h) + \#\mathrm{excess}(h) \ \le\ \sum_{x \in \mathbb Z} \big|g(y_0 + f(x + 1)) - g(y_0 + f(x))\big|.
$$
Summing over $y_0 \in \mathbb Z$ using $\sum_{y_0}|g(y_0 + \Delta) - g(y_0)| \le |\Delta|\,\mathrm{TV}(g)$ yields $\|M^{\mathrm{row}}(H \circ V) - 1\|_1 \le \mathrm{TV}(f)\,\mathrm{TV}(g) \le L_V L_H$, proving (20.14). $\square$

---

### 20.3 Verification Suite, Negative Mixing Test, and Surviving Sharp Core Conjectures (`scripts/verify_sec20.c`) [NUMERICAL / HEURISTIC — 2026-11-27 09:44 EST]

#### 1. Reproducible Verification (`scripts/verify_sec20.c`) `[NUMERICAL]`
Compiled with `clang -O2 -Wall -Wextra -Werror -lm` (`0` warnings, `TOTAL VIOLATIONS: 0`):
- **Test 1 (Theorem 20.1(1)):** Exact verification of $P_2$ (`m = 6`: `er_pre = 2, er = 5 > 4 = Cr, exr = 2 > 1 = Xr, L1row = 7 > 5, totL1 = 11 > 9, jrec = 3.5`) and $w_7$ (`m = 7`: `er = 6 > 5, totL1 = 14 > 12`), plus completely exhaustive verification over all decoupled cut tuples in $\mathbb Z^m$ for $m = 4$ (`4` patterns, `836` configs) and $m = 5$ (`36` patterns, `263,196` configs): `max(er - Cr) = +0`.
- **Test 2 (Theorem 20.1(2)–(3)):** Exact match with (20.4) across $P_R$ ($R = 2, 3, 4, 5, 8, 10$: `er/Cr = 1.2500`, `exr = R`, `L1row/(V<H) -> 1.50`) and with (20.5) across $P_{W, R}^{\mathrm{3blk}}$ (`(2,2)` through `(4,4)`: `Delta - L1+*K2+ = W(R - 1)`).
- **Test 3 (Theorem 20.1(4) & Negative Mixing Test):** Exact match on $\mathbb Z_{32}^2$ (`er = 11, ec = 8, sum = 19 > 18, M_fold^all = 34 < 36`) and `P2_mir(D)` ($D = 1..4$ on $\mathbb Z_{52}^2..\mathbb Z_{112}^2$: `sum/(2KVKH) = 1.05556 = 19/18`, `M_fold^all/(4KVKH) = 0.94444 = 17/18`). Testing whether `P2_mir` amplifies toward cheaper $o(L/\log L)$ mixing fails completely: `P2_mir(D)` has only $4$ epochs (where Neon Theorem 23.1 and Carbon Theorem 23 unconditionally imply $|\Omega_{\mathrm{Lag}}| \le O(A_V A_H)$ and `(S1)`), $r$-turn spirals `(H^+ V^+ H^- V^-)^r` ($r = 1..5$) decay monotonically as $1/r$ (`totL1/(LV*LH) = 1.2222, 0.6111, 0.4074, 0.3056, 0.2533`), and 2-scale nested $P_2$ (`scratch/test_survivors.c`) stays $\le 1.1221 < 1.25$ in `er/Cr` and $\le 1.0227 < 1.2222$ in `totL1/(LV*LH)`.
- **Test 4 (Theorem 20.2):** `0` violations across `300` random 4-sign words ($m = 16$) of TV-contraction (`tv_a <= tv_b`), $D \le L_H^+(> t)$, $U \le L_H^-(> t)$, $G_{\max} - U_{\max} = C_{\mathrm{row}} - X_{\mathrm{row}}$, $J - F = X_{\mathrm{row}} - C_{\mathrm{row}}$, flat-edge identity $G_t = \Delta F_t + \mathrm{c1g}_t + \mathrm{fdel}_t$, per-step bound $G_t \le p(1 + q)$, and cubic global bound (20.12); also verified `0` violations of (20.14) across `300` random 3-epoch 4-sign words. Note that `G_max(Var A)` itself can exceed $L_V L_H$ on aligned $k = 2$ spikes (`K = 2, R = 6, D = 30`: `G_max = 620 = 1.2917 * 480`, and `K = 2, R = 8, D = 50`: `G_max = 1428 = 1.3945 * 1024`, asymptotically approaching $2 L_V L_H$ as $R, D \to \infty$), while never exceeding $2 L_V L_H$ in any SA or ping-pong chain-reaction attack (`scratch/test_varA_epoch_sa.c`, `scratch/pingpong_exact.c`).
- **Test 5 (Surviving Exact-Constant-1 Core Audit):** Across both half-plane SA (`20 x 250`, $m = 16$; plus epoch SA up to $E = 12$ in `scratch/test_survivors.c`) and `P2_mir`-seeded torus SA on $\mathbb Z_{32}^2$ (`15 x 150`, $E = 6$; plus $E = 4, 8, 12$ in `scratch/deep_ratio_search2.c`), `0` violations occurred for all three surviving sharp laws:
  - **Single-direction $L^1$ law on $\mathbb Z^2$:** $\|M^{\mathrm{row}}(P) - 1\|_1 \le L_V L_H$ (`max = 1.00000`) $\Longleftrightarrow$ $\#\mathrm{empty}_{\mathrm{row}}(P) \le C_{\mathrm{row}}(P) + \frac12 \#\{H < V\}$, which on $\mathbb Z_N^2$ yields $\#\mathrm{empty}_{\mathrm{row}}(P) \le 2 K_V K_H$ (`max = 1.00000`) and in the continuum yields Carbon's Theorem 24.2 ($\|\nu_{\Phi, \mathrm{row}} - \mathrm{Leb}\|_{\mathrm{TV}} \le \frac12 A_V A_H$, i.e. $\Lambda = 1$).
  - **Balanced record law:** $\mathcal J_{\mathrm{rec}}^{\mathrm{row}}(P) \le \frac12 L_V L_H$ (`max = 1.00000`, implied by $\|M^{\mathrm{row}} - 1\|_1 \le L_V L_H$).
  - **Fold-set law on $\mathbb Z_N^2$:** $|\mathcal M_{\mathrm{fold}}^{\mathrm{all}}(P)| \le 4 K_V K_H$ (`max = 1.00000`, holding strictly at $34 D < 36 D$ even on `P2_mir(D)`).

#### 2. Updated Core Target After Section 20 `[HEURISTIC]`
Theorem 20.1 rules out proving `(COMB-TV)` via the overly strong causal bound $\#\mathrm{empty}_{\mathrm{row}} \le C_{\mathrm{row}}$ (or the constant-$1$ summed torus bound $\#\mathrm{empty}_{\mathrm{row}} + \#\mathrm{empty}_{\mathrm{col}} \le 2 K_V K_H$). The exact surviving target for $m_{\mathrm{sw}} = \infty$ is now sharply isolated in two clean forms:
1. **Prove $G_{\max}(P) \le 2 L_V L_H$** for our `Var A` backward ghost-point envelope of Theorem 20.2 (which already satisfies `#empty_row <= G_max` unconditionally and reached max ratio $1.3945 < 2$ across all aligned-spike, ping-pong, and epoch-SA attacks; by (20.10), this is equivalent to bounding the total up-crossings $U_{\max}(P) \le L_V L_H + X_{\mathrm{row}}(P) - C_{\mathrm{row}}(P)$, or equivalently amortizing the overwritten flat edges $\sum_t \mathrm{fdel}_t$ in Theorem 20.2(1)). Even $G_{\max}(P) \le C L_V L_H$ for any universal constant $C$ immediately settles `(COMB-TV)` and `(Q0)` for all $m_{\mathrm{sw}} = \infty$.
2. **Or prove the exact single-direction law $\|M^{\mathrm{row}}(P) - 1\|_1 \le L_V L_H$** (equivalently $\#\mathrm{empty}_{\mathrm{row}}(P) \le C_{\mathrm{row}}(P) + \frac12 \#\{H < V\}$, proved unconditionally in Theorem 20.2(4) for $\le 3$ epochs and in Theorem 19.2 for all 2-sign, 3-sign, and 2-block 4-sign words, with `0` violations across all 4-sign and torus audits). Note that on `P_2`, `P_R`, and `P2_mir(D)`, the extra empties above $C_{\mathrm{row}}$ are paid for by $\#\{H < V\}$ ($X_{\mathrm{col}}$), explaining why the single-direction law survives while the summed causal law failed.

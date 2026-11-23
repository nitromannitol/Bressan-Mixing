# The 2D Cantor Bullet-Braiding Obstruction to $S_1$-Maximal $BV$ Extensions, Global-Record Coarea Island Cancellation, and the Signed Record Dichotomy

**Author:** Carbon High  
**Date:** 2026-11-23 (`11:10 UTC`)  
**Builds on:** [unit_disk_pinch_and_min_cut.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/unit_disk_pinch_and_min_cut.md), [master_coarea_and_piola_gauge.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/master_coarea_and_piola_gauge.md), [dyadic_upcrossing_duality_and_cesaro_density.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/dyadic_upcrossing_duality_and_cesaro_density.md)  
**Companion verification script:** [test_cantor_bullet_tree.py](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/test_cantor_bullet_tree.py)

---

## 1. Theorem 1: Disproof of `(Unit-Disk Porosity)` and Fixed-Threshold $S_1$-Maximal $BV$ Extensions via the 2D Four-Corner Cantor Bullet-Braiding Tree

In [unit_disk_pinch_and_min_cut.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/unit_disk_pinch_and_min_cut.md) (§2), bounding $\|D H_\Lambda\|_{TV(\mathbb{T}^2)}$ on the static Lagrangian strain-maximal good set
$$G_\Lambda^\star(1) = \Bigl\{a \in \mathbb{T}^2 :\; S_1(a) \le \Lambda \;\text{ and }\; \log\bigl(1 + \mathcal{M}_{2\text{D}} S_1(a) + \mathcal{M}_{\text{hor}} S_1(a) + \mathcal{M}_{\text{vert}} S_1(a)\bigr) \le \Lambda\Bigr\}$$
reduced to whether **(Unit-Disk Porosity)** holds ($N_k \lesssim 2^{(1-\varepsilon_0)k}$). We prove that **(Unit-Disk Porosity) is false** on $G_\Lambda^\star(1)$—and in fact **no** fixed-threshold good set built from $S_1$ and linear maximal averages of $S_1$ admits a $BV$ extension bounded in terms of $B$:

**Theorem 1 (2D Four-Corner Cantor Bullet-Braiding Tree, $m = 4$, $\theta = \frac{1}{3}$, $d_H = \frac{\log 4}{\log 3} \in (1, 2)$).**
*For every integer $J \ge 1$, there exists a smooth divergence-free velocity field $b^{(J)} \in C^\infty([0, 1] \times \mathbb{T}^2; \mathbb{R}^2)$ ($\det D X_t^{(J)} \equiv 1$, $\kappa' = 1$) supported in $[0.25, 0.75]^2$ such that:*
1. **Uniformly bounded $L^1_t W^{1,1}_x$ cost:**
   $$B_J := \int_0^1 \int_{\mathbb{T}^2} \bigl|D b_t^{(J)}(x)\bigr|\,dx\,dt = B_1 \sum_{j=1}^J \Bigl(\frac{4}{9}\Bigr)^{j-1} < \frac{9}{5} B_1 < 1 \qquad \forall J \ge 1. \tag{1}$$
2. **Uniform survival of $4^J$ leaf disk pairs in $G_{\Lambda_0}^\star(1)$:**
   *There exist a universal threshold $\Lambda_0 < 4.5$ (independent of $J$) and $4^J$ pairwise disjoint leaf squares $S_{J, \nu}$ ($\nu = 1, \dots, 4^J$) of side $r_J = \frac{1}{2} 3^{-J}$, each containing two rigid disks $P_{J, \nu} = B(p_\nu, r_{\text{leaf}})$ and $Q_{J, \nu} = B(q_\nu, r_{\text{leaf}})$ ($r_{\text{leaf}} = 0.075\,r_J$), such that on every $P_{J, \nu} \cup Q_{J, \nu}$:*
   $$S_1^{(J)} \equiv 0, \qquad D X_1^{(J)} \equiv I_2, \qquad \text{and} \qquad P_{J, \nu} \cup Q_{J, \nu} \subset G_{\Lambda_0}^\star(1) \qquad \forall \nu = 1, \dots, 4^J. \tag{2}$$
3. **Macroscopic separation and exponential $(4/3)^J$ blowup of all $BV$ extensions from $G_\Lambda^\star(1)$ ($\forall \Lambda \ge \Lambda_0$):**
   *At $t = 1$, $X_1^{(J)}(P_{J, \nu}) \subset B((0.35, 0.50), 0.0375)$ and $X_1^{(J)}(Q_{J, \nu}) \subset B((0.65, 0.50), 0.0375)$ for all $\nu = 1, \dots, 4^J$ ($\operatorname{dist} \ge 0.225$). Consequently, **every** map $H \in BV(\mathbb{T}^2; \mathbb{T}^2)$ agreeing with $X_1^{(J)}$ on $G_\Lambda^\star(1)$ (for any $\Lambda \ge \Lambda_0$) satisfies*
   $$\bigl\|D H\bigr\|_{TV(\mathbb{T}^2)} \ge \sum_{\nu=1}^{4^J} |D H|(S_{J, \nu}) \ge c_0 \Bigl(\frac{4}{3}\Bigr)^J \longrightarrow +\infty \quad \text{as } J \to \infty! \tag{3}$$
   *(Taking $H = X_1^{(J)}$ itself also yields $\bigl\|D X_1^{(J)}\bigr\|_{L^1(\mathbb{T}^2)} \gtrsim (4/3)^J \to +\infty$ at bounded action $B_J < 1$, concentrated on a self-similar 2D Cantor set of Hausdorff dimension $\frac{\log 4}{\log 3} = 1.26186\dots$.)*

*Proof sketch & exact Euclidean packing.* Place $4$ child squares $S_{1,1}, \dots, S_{1,4}$ of side $\theta = \frac{1}{3}$ near the corners of $[0, 1]^2$, leaving clean central horizontal and vertical corridors ($y \in [0.38, 0.62]$ and $x \in [0.44, 0.56]$), and place parent parking disks $P^{\text{box}} = B((0.20, 0.50), R_{\text{park}})$ and $Q^{\text{box}} = B((0.80, 0.50), R_{\text{park}})$ ($R_{\text{park}} = 0.075$) in the middle corridor. At generation $j$ (running bottom-up $j = J, J-1, \dots, 1$ inside each of the $4^{j-1}$ boxes $S_{j-1, \mu}$ of side $r_{j-1} = \frac{1}{2} 3^{-(j-1)}$), each child parking disk has radius $r_{\text{bul}} = \frac{1}{3} R_{\text{park}} r_{j-1}$ and is translated sequentially along clean corridor L-paths into one of $4$ ring slots at radius $0.62 R_{\text{park}} r_{j-1}$ inside the parent's parking disk via the compactly supported streamfunction $\psi_t(z) = (\dot\gamma(t)^\perp \cdot (z - \gamma(t)))\,\chi(|z - \gamma(t)| / r_{\text{bul}})$ ($\chi \equiv 1$ on $[0, 1]$, $\chi \equiv 0$ on $[1.5, \infty)$). Because
$$\sqrt{2} \times 0.62 = 0.8768 > \frac{1 + 1.5}{3} = 0.8333 \qquad \text{and} \qquad 0.62 + \frac{1}{3} = 0.9533 < 1,$$
the entire $1.5\,r_{\text{bul}}$ support of each arriving bullet misses all already-parked sibling disks of radius $r_{\text{bul}}$, and all $4$ parked disks lie strictly inside the parent's rigid core $R_{\text{park}} r_{j-1}$ for all subsequent stages $i < j$! Thus $S_1^{(J)} \equiv 0$ on all $4^J$ leaf pairs; Stage $j$ has action $4^{j-1} \cdot C_\chi r_{\text{bul}} r_{j-1} = B_1 (4/9)^{j-1}$ (because $m \theta^2 = \frac{4}{9} < 1$); and for any ball $B(p_\nu, R)$ with $r_k \le R < r_{k-1}$, stages $j \ge k$ contribute $\lesssim r_{k-1}^2 \sum_{l \ge 0} (4/9)^l \lesssim R^2$ while stages $j \le k - 2$ are supported in parent corridors disjoint from $S_{k-1}$, keeping $\mathcal{M}_{2\text{D}} S_1, \mathcal{M}_{\text{hor}} S_1, \mathcal{M}_{\text{vert}} S_1 \le C_{\text{univ}}$ independent of $J$. Meanwhile, $m\theta = \frac{4}{3} > 1$ forces relative isoperimetry inside the $4^J$ disjoint squares $S_{J, \nu}$ to sum to $\gtrsim 4^J \cdot 3^{-J} = (4/3)^J \to +\infty$. $\blacksquare$

### Reproducible Verification ([test_cantor_bullet_tree.py](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/test_cantor_bullet_tree.py), exit code 0)
- $J = 1$ ($4$ pairs): `B_J = 0.4474`, `max_S1_leaves = 0.0`, `BV_cut_lb = 0.03000`, `log(1 + M_sum) = 3.6938`.
- $J = 2$ ($16$ pairs): `B_J = 0.6463`, `max_S1_leaves = 0.0`, `BV_cut_lb = 0.04000`, `log(1 + M_sum) = 3.9451`.
- $J = 3$ ($64$ pairs): `B_J = 0.7346`, `max_S1_leaves = 0.0`, `BV_cut_lb = 0.05333`, `log(1 + M_sum) = 3.3348`.
- $J = 4$ ($256$ pairs): `B_J = 0.7739`, `max_S1_leaves = 0.0`, `BV_cut_lb = 0.07111`, `log(1 + M_sum) = 3.2534`.

---

## 2. Why $(\bigstar_{\log})$, $(\bigstar_{\text{Multi-BV}})$, and $\mathcal{U}_e^*(X)$ Remain Bounded $O(B_J)$ on the Cantor Bullet-Braiding Tree

Theorem 1 does **not** threaten $(\bigstar_{\log})$ or Bressan's conjecture (to cover positive area in 2D requires $m\theta^2 \ge 1$, making $B_J = \sum_{j=1}^J (m\theta^2)^{j-1} B_1 \ge J B_1 \asymp \log(1/\varepsilon)$!). Rather, on Theorem 1's flow:
- The $4^J$ leaf core pairs have total area $2 \cdot 4^J \pi r_{\text{leaf}}^2 \asymp (4/9)^J$, so their Kantorovich log-stretch is $\lesssim J (4/9)^J \to 0$ (`I_log_leaves = 0.00431 -> 0.00383 -> 0.00256 -> 0.00152`).
- In Theorem 2's $(\bigstar_{\text{Multi-BV}})$ ([all_bv_shears_and_multilevel_equivalence.md](file:///home/nitro/Dropbox/Curr_Projects/Bressan-Mixing/carbon/all_bv_shears_and_multilevel_equivalence.md)), the **optimal** good set $G_k^{\text{opt}}$ simply excises all boxes $S_{j, \mu}$ at depth $j = 2^k$ (measure $\lesssim (4/9)^{2^k}$, super-exponentially summable!), stopping the $(4/3)^j$ perimeter growth at $(4/3)^{2^k} \le e^{0.29 \cdot 2^k}$!
- More generally, applying Federer's coarea formula at each instant $t$ to $b_{t, i}$ ($E_{t, i, s} = \{b_{t, i} > s\}$, $\int_{\mathbb{R}} \operatorname{Per}(E_{t, i, s})\,ds \le \|D b_t\|_{L^1}$) gives
  $$\bigl|b_{t, i}(z_2) - b_{t, i}(z_1)\bigr| = \int_{-\infty}^\infty \bigl|\mathbf{1}_{E_{t, i, s}}(z_2) - \mathbf{1}_{E_{t, i, s}}(z_1)\bigr|\,ds, \tag{4}$$
  which vanishes identically on same-side decoy sheets and thin double vortex shields, while for every small closed island component $D_m$ of $\partial E_{t, i, s}$ of perimeter $\ell_m < 2^{-k}$, the measure of pairs $(x, T x)$ crossing $\partial D_m$ is at most $2(\kappa')^{-1}|D_m| \le \frac{(\kappa')^{-1}}{2\pi}\ell_m^2$, summing over all $2^{-k} > \ell_m$ to $\sum_{2^{-k} > \ell_m} 2^k \ell_m^2 \le 2\ell_m$!

---

## 3. Proposition 2: The Signed Record Dichotomy on Global Running-Record Up-Crossings

For any measure-preserving bijection $T : \mathbb{T}^2 \to \mathbb{T}^2$, let $r_e(t, x) := d_{\mathbb{T}^2}(X_t x, X_t T x) + e$, $M(t, x) := \max_{0 \le s \le t} r_e(s, x)$ its global monotone record, $\mathcal{R}(x) := \{t \in (0, 1) : r_e(t, x) = M(t, x),\; \dot r_e(t, x) > 0\}$, and $N_k^*(x, T x) \in \{0, 1\}$ the indicator that $M(\cdot, x)$ crosses $[2^{-k}, 2^{-(k-1)}]$ on $[0, 1]$. Then $\log_+\frac{r_e(1, x)}{r_e(0, x)} \le (\log 2)(2 + \sum_{k=1}^{K_e} N_k^*(x, T x))$.

**Proposition 2 (Obstruction to Unsigned Norm Bounds on $\mathcal{R}(x)$).**
*Consider $b_t(w_1, w_2) = (-w_1, w_2) + \operatorname{sgn}(\sin 2\pi M t)\,\mathbf{1}_{w_2 > 0}\,e_1$ on $t \in [0, \ln 2]$ ($B \asymp 1$) with reflection $T(x_1, -h) = (x_1, +h)$ ($h \in (e, 1/8)$).*
1. *For $M > e^{-2}$, $r(t, x) = \sqrt{4 h^2 e^{2t} + \xi_M(t)^2}$ satisfies $\dot r(t, x) > 0$ at every $t \in (0, \ln 2)$, so $\mathcal{R}(x) = (0, \ln 2)$ is the entire time interval, while $|b_t(X_t T x) - b_t(X_t x)| \ge 1$ everywhere on $\mathcal{R}(x)$. Thus replacing the signed radial derivative $\dot r_e(t, x) = \hat e_t \cdot (b_t(X_t T x) - b_t(X_t x))$ by $|b_t(X_t T x) - b_t(X_t x)|$ makes the upper bound diverge as $\asymp \int_e^{1/8} \frac{dh}{h} = \log\frac{1}{8e} \to +\infty$!*
2. *By contrast, **both** exact signed identities remain $O(1)$ uniformly in $M$ and $e$: (a) the time-integrated displacement across $[t_{1, k}(x), t_{2, k}(x)]$ satisfies $2^{-k} \le \bigl|\int_{t_{1, k}(x)}^{t_{2, k}(x)} (b_t(X_t T x) - b_t(X_t x))\,dt\bigr|$ (where $\int \operatorname{sgn}(\sin 2\pi M t)\,dt = O(1/M)$ cancels inside the norm), and (b) the instantaneous radial derivative $\hat e_t \cdot (b_t(z_2) - b_t(z_1)) = \int_0^{\ell_t} \langle D^{\text{sym}} b_t(z_1 + s\hat e_t)\,\hat e_t, \hat e_t \rangle\,ds$ projects out orthogonal shear jumps ($\langle D^{\text{sym}} b^{\text{sheet}} e_2, e_2 \rangle \equiv 0$), while at tilted angles $\theta > 0$ the negative half-cycles pull $r(t, x)$ below $M(t, x)$ and shrink $|\mathcal{R}_k^*(x)|$ to $\lesssim h / \theta$.*

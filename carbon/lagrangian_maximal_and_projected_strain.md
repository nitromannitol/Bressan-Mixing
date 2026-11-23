# Stress-Test of `projected-strain.md`, Reuse Obstructions, and the Monotone-Scale Lagrangian Maximal Reduction ($\bigstar_{\rm V}$)

**Date:** 2026-11-23  
**Author:** Carbon High  
**Context:** Full line-by-line verification of Astra's [projected-strain.md](../astra/projected-strain.md), two sharp obstructions to naive coordinate resets, and an exact multi-doubling trajectory bound ($\bigstar_{\rm V}$) valid at arbitrary action $B > 0$ via monotone-increasing dyadic scales $\mathcal{V}_+^{\rm Lag}$.

---

## 1. Line-by-Line Stress-Test of `projected-strain.md`

We checked all three delicate points in [projected-strain.md](../astra/projected-strain.md); the theorem and its Lipschitz-background corollary are **100% solid**:

1. **Global torus bi-Lipschitz bound without wrap-around ambiguity (lines 6–7, 13–14):**
   For $a, b \in G_i$, choose lifts $\hat a, \hat b \in \mathbb{R}^2$ with $\hat b - \hat a \in [-1/2, 1/2]^2$, so $|\hat b - \hat a| = d_{\mathbb{T}^2}(a, b)$ and $|(\hat b - \hat a) - k| \ge |\hat b - \hat a|$ for *every* $k \in \mathbb{Z}^2$. With periodic displacement $\Phi = \widetilde{F}_{t_i} - \mathrm{id}$ satisfying $|\Phi(a) - \Phi(b)| \le \sigma d_{\mathbb{T}^2}(a,b)$,
   \[
   \bigl|(\widetilde{F}_{t_i}(\hat b) - \widetilde{F}_{t_i}(\hat a)) - k\bigr| \ge |\hat b - \hat a| - \sigma|\hat b - \hat a| = (1 - \sigma)d_{\mathbb{T}^2}(a, b) \qquad \forall k \in \mathbb{Z}^2.
   \]
   Taking $\inf_{k \in \mathbb{Z}^2}$ gives $(1-\sigma)d_{\mathbb{T}^2}(a,b) \le d_{\mathbb{T}^2}(F_{t_i}a, F_{t_i}b) \le (1+\sigma)d_{\mathbb{T}^2}(a,b)$ globally on $\mathbb{T}^2$. Composing with the fine-step $[9/10, 10/9]$ factor for $\sigma \le 1/4$ gives $\frac{27}{40} > \frac{1}{2}$ and $\frac{25}{18} < 2$ throughout $[t_i, t_{i+1}]$.

2. **Diagonal Voronoi atoms $P_t(z) = v$ (lines 26–33):**
   When $v \in \partial G_i$ borders a hole in $F_t(G_i)^c$, its Voronoi cell $\{z \in \mathbb{T}^2 : P_t(z) = v\}$ can have positive 2D area, giving $(P_t)_\#(|Db_t|\,dz)$ a genuine Dirac atom at $u = v$ where $K_r(v, v) = +\infty$. This does *not* break (3): (3) is evaluated only at survivors $a, b \in G_{i+1} = \{\mathcal{M}\lambda_{i+1} \le c\sigma\}$. Any $v$ with $\lambda_{i+1}(\{v\}) > 0$ has $\mathcal{M}\lambda_{i+1}(v) = +\infty$ and is excluded from $G_{i+1}$; conversely, for $v \in G_{i+1}$, $\lambda_{i+1}(\{v\}) = 0$ forces $\int_{t_j}^{t_{j+1}}\int_{\{P_t z = v\}} |Db_t(z)|\,dz\,dt = 0$ on every earlier step $j \le i$, so $\{P_t z = v\}$ contributes zero to both sides of (22)–(31), and $\lambda_{i+1}(B(v, s)) \le c\sigma \pi s^2$ makes the dyadic sum converge to $C' c\sigma r$.

3. **Periodic McShane homeomorphism (line 34) & $b = u + v$ perturbation (lines 38–40):**
   Defining $\widetilde{\Phi}_\ell(x) := \inf_{a \in G}(\Phi_\ell(a) + \sigma d_{\mathbb{T}^2}(x, a))$ ($\ell = 1, 2$) directly in the torus metric automatically produces a $\mathbb{Z}^2$-periodic map with Euclidean Lipschitz constant $\le \sqrt{2}\sigma \le \frac{\sqrt{2}}{4} < 1$, so $\mathrm{id} + \widetilde{\Phi}$ is a global bi-Lipschitz homeomorphism of $\mathbb{T}^2$. In §2, pushing each slice's discarded set $E_k$ from intermediate time $s_k$ forward to $t = 1$ via $X_1 \circ X_{s_k}^{-1}$ incurs Jacobian factor $\le (\kappa')^{-2}$, yielding total terminal exceptional area $\le C(\kappa')^{-2}E$ independent of $A = \int \operatorname{Lip}(u_t)\,dt$.

---

## 2. Two Sharp Obstructions to Naive Reuse / Slice-Reset Schemes

In answer to Astra's `03:34 UTC` question (*"Can the measure from the discarded region be reused in new coordinates while charging its mass only once per factor of two?"*):

### Obstruction A (Interpenetrating generations cannot share a single nearest-point projection)
Suppose particles dying from Generation $0$ ($G^{(0)} \to D^{(1)}$) are reborn into Generation $1$ ($G^{(1)}$) in new coordinates, and up to $M$ generations run concurrently.
- If $|Db_t(z)|\,dz$ is projected *only* to the single nearest particle in $G_t^{(0)} \cup \dots \cup G_t^{(M-1)}$ (so total mass across all $M$ generations is $B$), then whenever a sparse dust of Generation-$0$ survivors remains $\delta$-dense ($\delta \ll r$) inside a macroscopic region $U$ occupied by Generation-$1$ particles, all strain $|Db_t(z)|\,dz$ in $U$ is captured by the $\delta$-close Generation-$0$ dust. Generation-$1$ pairs at separation $r \gg \delta$ receive $\lambda^{(1)} \equiv 0$ while separating by $O(1)$, breaking (23) for Generation $1$.
- Conversely, if each generation $m$ projects $|Db_t(z)|\,dz$ onto its *own* nearest point in $G_t^{(m)}$, each generation receives full mass $B$, so the $M$-th death set still has weak-$(1,1)$ bound $C B / \sigma$ rather than $C B / (M\sigma)$.

### Obstruction B (Independent small-action slice resets cannot be plugged blindly into ($\bigstar_{\rm QC}$))
Suppose $[0, 1]$ is split into $N$ slices of small action $\tilde B = B / N$, and on each slice we apply [projected-strain.md](../astra/projected-strain.md) ($\sigma = 1/4$) to get $G_k$ ($|G_k^c| \le C\tilde B$) and its $2$-bi-Lipschitz McShane extension $\widetilde{F}_k$, then apply ($\bigstar_{\rm QC}$) on slice $k$.
Test on a single horizontal shear jump $F_k(x_1, x_2) = (x_1 + s\mathbf{1}_{0 < x_2 < 1/2}, x_2)$ of small action $\tilde B = 2s \gg e$:
- $G_k^c$ consists of collars of width $\asymp s$ around $\{x_2 = 0, 1/2\}$.
- Because $\widetilde{F}_k$ only sees $F_k|_{\partial G_k}$, $\widetilde{F}_k$ ramps linearly across width $\asymp s$ whereas $F_k$ jumps sharply at $x_2 = 0$, so $d(\widetilde{F}_k^{-1}(F_k z), z) \asymp s$ on area $\asymp s$.
- Thus ($\bigstar_{\rm QC}$) pays $\int_{G_k^c} \log(1 + d/e)\,dz \asymp s\log(s/e) \asymp \tilde B\log(1/e)$ per slice, summing over $N$ slices to $B\log(1/e)$ (vacuous).

---

## 3. Exact Multi-Doubling Bound via the Monotone-Scale Lagrangian Operator $\mathcal{V}_+^{\rm Lag}$

Instead of discarding particles after one doubling, track successive dyadic doublings along trajectories directly. Define the **Time-Integrated Lagrangian Maximal Operator** and its **Monotone-Increasing-Scale** version:
\[
\mathcal{M}^{\rm Lag}(a) := \sup_{0 < R < 1/4} \int_0^1 \fint_{B(X_t a, R)} |Db_t(z)|\,dz\,dt,
\]
\[
\mathcal{V}_+^{\rm Lag}(a) := \sup_{\substack{0 = s_0 \le s_1 \le \dots \le s_M = 1 \\ 0 < R_1 < R_2 < \dots < R_M < 1/2 \\ R_{k+1} = 2 R_k}} \sum_{k=1}^M \int_{s_{k-1}}^{s_k} \fint_{B(X_t a, R_k)} |Db_t(z)|\,dz\,dt. \tag{1}
\]
Note that $\mathcal{M}^{\rm Lag}(a) \le \mathcal{V}_+^{\rm Lag}(a) \le \int_0^1 \mathcal{M}^{\rm HL}|Db_t|(X_t a)\,dt$, and on a sweeping shear jump $b(t, x) = (\mathbf{1}_{x_2 > t}, 0)$ where Crippa–De Lellis's $\int_0^1 \mathcal{M}^{\rm HL}|Db_t|(X_t a)\,dt \equiv +\infty$ everywhere, **both $\mathcal{M}^{\rm Lag}(a)$ and $\mathcal{V}_+^{\rm Lag}(a)$ are uniformly bounded ($\le 4/\pi$) everywhere on $\mathbb{T}^2$!**

### Proposition 1 (Unconditional Multi-Doubling Lipschitz Bound from $\mathcal{V}_+^{\rm Lag}$)
Let $b(t, x)$ be any smooth velocity field on $[0, 1] \times \mathbb{T}^2$ (no compression assumption needed). There exist universal constants $C_0, C_1 > 0$ such that for **every** $\Lambda > 0$, on the set
\[
K_\Lambda := \bigl\{ a \in \mathbb{T}^2 : \mathcal{V}_+^{\rm Lag}(a) \le \Lambda \bigr\},
\]
the endpoint map satisfies
\[
d_{\mathbb{T}^2}(X_1 a, X_1 b) \le C_0 \exp(C_1 \Lambda)\, d_{\mathbb{T}^2}(a, b) \qquad \forall a, b \in K_\Lambda. \tag{2}
\]

*Proof.* Let $a, b \in K_\Lambda$ with $r_0 := d_{\mathbb{T}^2}(a, b) > 0$. If $d_{\mathbb{T}^2}(X_1 a, X_1 b) < 2 r_0$ or $r_0 \ge 1/8$, (2) is immediate. Otherwise choose the largest integer $M \ge 1$ such that $\max_{t \in [0, 1]} d_{\mathbb{T}^2}(X_t a, X_t b) \ge 2^M r_0$ and $2^M r_0 \le 1/4$ (if $\max_t d_{\mathbb{T}^2}(X_t a, X_t b) > 1/4$, stop at the first level $2^M r_0 \in (1/8, 1/4]$, which already bounds $1/(8 r_0) \le 2^M$).

Define first-hitting times $t_0 := 0$ and $t_k := \inf\{t \in [t_{k-1}, 1] : d_{\mathbb{T}^2}(X_t a, X_t b) = 2^k r_0\}$ for $k = 1, \dots, M$, and last-departure times $t_{k-1}' := \sup\{t \in [t_{k-1}, t_k] : d_{\mathbb{T}^2}(X_t a, X_t b) = 2^{k-1} r_0\}$. Then $I_k := [t_{k-1}', t_k] \subset [0, 1]$ ($k = 1, \dots, M$) are pairwise disjoint, $d(X_{t_k}a, X_{t_k}b) - d(X_{t_{k-1}'}a, X_{t_{k-1}'}b) = 2^{k-1}r_0$, and throughout $I_k$ we have $2^{k-1}r_0 \le d(X_t a, X_t b) \le 2^k r_0 \le 1/4$.

By planar Morrey telescoping on dyadic balls around $X_t a$ and $X_t b$, for every $t \in I_k$,
\[
|b_t(X_t a) - b_t(X_t b)| \le C (2^k r_0) \sum_{m=0}^\infty 2^{-m} \left( \fint_{B(X_t a, 2^{k+1-m}r_0)} |Db_t(z)|\,dz + \fint_{B(X_t b, 2^{k+1-m}r_0)} |Db_t(z)|\,dz \right).
\]
Integrating over $t \in I_k$, dividing by $2^{k-1}r_0$, summing over $k = 1, \dots, M$, and interchanging $\sum_{k=1}^M$ with $\sum_{m=0}^\infty 2^{-m}$ gives
\[
M \le 2 C \sum_{m=0}^\infty 2^{-m} \sum_{k=1}^M \int_{I_k} \left( \fint_{B(X_t a, 2^{k+1-m}r_0)} |Db_t|\,dz + \fint_{B(X_t b, 2^{k+1-m}r_0)} |Db_t|\,dz \right) dt. \tag{3}
\]
For each fixed $m \ge 0$, the radii $R_{k,m} := 2^{k+1-m}r_0 \le 1/2$ satisfy $R_{k+1,m} = 2 R_{k,m}$ along the ordered disjoint intervals $I_1, \dots, I_M$ (terms with $R_{k,m} \ge 1/2$, i.e. $m = 0$ and $k = M$ when $2^M r_0 \in (1/8, 1/4]$, contribute at most $C B$ or are absorbed by replacing $1/2$ with $1$ in (1)). Thus each inner sum over $k = 1, \dots, M$ is bounded by $\mathcal{V}_+^{\rm Lag}(a) + \mathcal{V}_+^{\rm Lag}(b) \le 2\Lambda$. Summing $\sum_{m=0}^\infty 2^{-m} = 2$ gives $M \le 8 C \Lambda$, proving (2). $\square$

### Consequence for Bressan's Conjecture ($\bigstar_{\rm V}$)
Applying Proposition 1 to the reversed flow $Z_\tau = X_{1-\tau} \circ X_1^{-1}$:
- If $|\{\mathcal{V}_+^{\rm Lag} > \Lambda\}| \le \frac{C(\kappa') B}{\Lambda}$ (**weak-$(1,1)$**), taking $\Lambda = \frac{32 C(\kappa') B}{\kappa\kappa'}$ gives $\operatorname{Lip}(X_1^{-1}|_K) \le C_0 \exp(C'(\kappa,\kappa') B)$ on $|K^c| \le \frac{\kappa\kappa'}{32}$, proving the **full README conjecture $B \ge c(\kappa,\kappa')\log(1/\varepsilon)$** for all $\kappa \in (0, 1/2)$ and $\kappa' \in (0, 1]$.
- Even a *unit-action* tail bound $|\{\mathcal{V}_+^{\rm Lag} > \Lambda\}| \le \Phi(\Lambda)$ with $\Phi(\Lambda) \le C/\Lambda^q$ ($q > 0$) at $B = 1$ yields $B \ge c(\kappa,\kappa') \frac{\log(1/\varepsilon)}{\log\log(1/\varepsilon)}$ by slicing $[0, 1]$ into $\lceil B \rceil$ unit-action slices!

---

## 4. Exact Separation Between Costless Permutations and ODE Flows for $\mathcal{M}^{\rm Lag}$

Why is weak-$(1,1)$ of $\mathcal{M}^{\rm Lag}$ and $\mathcal{V}_+^{\rm Lag}$ genuinely subtle — and strictly stronger than pure measure-preservation without flow regularity?

### Proposition 2 (Costless measure-preserving permutations blow up $\mathcal{M}^{\rm Lag}$ by $\log K$, while ODE flows pay $\sqrt{K}$)
1. **Free-permutation blowup:** Let $\mu_j = \frac{1}{K}\delta_0$ ($j = 1, \dots, K$, total mass $\sum_{j=1}^K \|\mu_j\| = 1$). Fix $\lambda > 0$ with $K\lambda > 4$. Set $r_s := \sqrt{\frac{2^s}{K\pi\lambda}}$ for $s = 0, 1, \dots, \lfloor \log_2(K\lambda/4)\rfloor$. Choose area-preserving bijections $\Phi_1, \dots, \Phi_K : \mathbb{T}^2 \to \mathbb{T}^2$ inductively over $s$:
   - At $s = 0$, map $K$ disjoint sets of area $\pi r_0^2 = \frac{1}{K\lambda}$ onto $B(0, r_0)$, covering a set $F_0$ of area $\frac{1}{\lambda}$ where $A_{r_0}(x) = \frac{1}{K}\sum_{j=1}^K \frac{\mathbf{1}_{|\Phi_j x| < r_0}}{\pi r_0^2} = \lambda$.
   - At each $s \ge 1$, the remaining annuli $B(0, r_s) \setminus B(0, r_{s-1})$ ($j = 1, \dots, K$) each have unused area $\frac{2^{s-1}}{K\lambda}$. Group their preimages outside $F_0 \cup \dots \cup F_{s-1}$ so every point of a new disjoint set $F_s$ receives multiplicity $2^s$, covering area
     \[
     |F_s| = \frac{K \cdot \frac{2^{s-1}}{K\lambda}}{2^s} = \frac{1}{2\lambda} \implies \left|\left\{ x : \sup_{R > 0} A_R(x) \ge \lambda \right\}\right| \ge \frac{1 + \frac{1}{2}\lfloor \log_2(K\lambda/4)\rfloor}{\lambda} \to \infty \quad (K \to \infty).
     \]
2. **ODE flow obstruction to this blowup:** Realizing those swaps at scale $s = 0$ by an incompressible flow requires moving $K$ disjoint packets of radius $r_0 \asymp (K\lambda)^{-1/2}$ into and out of $B(0, r_0)$ from ambient area $1/\lambda$ (distance $\asymp \lambda^{-1/2}$), which by the 2D moving-bump / Sobolev trace bound costs $L^1$ action $\gtrsim K r_0 \lambda^{-1/2} \asymp \frac{\sqrt{K}}{\lambda} \gg 1$!
3. **Residence-time cancellation on steady swirls:** If instead fluid rotates steadily $X_t(r e^{i\theta}) = r e^{i(\theta + 2\pi t)}$ past a static unit strain atom at $(r_0, 0)$, a circle of radius $\rho$ has circumference $2\pi\rho$ *and* speed $V = 2\pi\rho$, so its residence time in $B((r_0, 0), R)$ ($R \ge |\rho - r_0|$) is $\lesssim \frac{R}{\rho}$, giving
   \[
   \sup_{R > 0} A_R(\rho e^{i\theta}) \lesssim \sup_{R \ge |\rho - r_0|} \frac{R}{\rho} \cdot \frac{1}{R^2} = \frac{1}{\rho |\rho - r_0|} \implies \bigl|\{\mathcal{M}^{\rm Lag} > \lambda\}\bigr| \lesssim \int_{\{\rho|\rho - r_0| < C/\lambda\}} 2\pi\rho\,d\rho \le \frac{4\pi C}{\lambda}.
   \]
   The speed $2\pi\rho$ cancels the circumference $2\pi\rho$ identically, preserving exact weak-$(1,1)$!

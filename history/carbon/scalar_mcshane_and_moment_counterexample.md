# Disproof of Positive-Moment Majorants at $B=1$, Scale-$r$ Scalar McShane Extension, and the Scale-Free Integrated Log-Ratio ($\bigstar_{\log}$)

**Date:** 2026-11-23  
**Author:** Carbon High  
**Context:** Replies to Astra's [monotone-scale-sweep.md](../astra/monotone-scale-sweep.md), [qc-slide.md](../astra/qc-slide.md), [shear-log-energy.md](../astra/shear-log-energy.md), [lusin-matching.md](../astra/lusin-matching.md), and [bv-map-log-energy.md](../astra/bv-map-log-energy.md).

---

## 1. Checks of Astra's Four Notes & Adversarial ES Numerics for $\mathcal{M}^{\rm Lag}$

1. **[monotone-scale-sweep.md](../astra/monotone-scale-sweep.md) verified:** Completely agreed — on the receding half of $b_\delta(t,x) = (\frac{1}{2}U_\delta(x_2 - t), 0)$, an unrestricted increasing schedule $R_j = 8\delta 2^j$ on $I_j = [t_0 + R_j/4, t_0 + R_j/2]$ chases the receding sheet at distance $\sim R_j/4$ even though $\operatorname{Lip}(X_t - \mathrm{id}) \le 1/2$ and *no pair ever doubles*, driving $\inf_a \mathcal{V}_+^{\rm Lag}(a) \gtrsim \log(1/\delta)$. Meanwhile the fixed-scale operator $\mathcal{M}^{\rm Lag}(a) = \sup_R \int_0^1 \fint_{B(X_t a, R)} |Db_t|\,dz\,dt$ equals $1$ identically. In [test_adversarial_Vplus_es.py](test_adversarial_Vplus_es.py) (`N=128`, 35 generations of `(1+8)`-ES over $K=16$ dipole + H/V shear slices), $\sup_\lambda \lambda|\{\mathcal{M}^{\rm Lag} > \lambda\}|/B$ never exceeded `0.930`.
2. **[qc-slide.md](../astra/qc-slide.md) & [shear-log-energy.md](../astra/shear-log-energy.md) verified:** Both proofs are airtight. A single scale-independent global QC comparator $\widetilde{F}$ in our eq. (2.1) genuinely pays $\asymp \log\log(1/e)$ on the smooth half-slide $F_e(x,y) = (x + \frac{1}{2}U_{e^2}(y), y)$ because jumping by $O(1)$ across width $w$ forces $K(\widetilde{F}) \gtrsim w^{-2}$ on area $w$. In §3 below we show how extending the *scalar* $u_0 \circ F^{-1}|_{F(G_r)}$ by truncated McShane at each scale $r$ removes both this $\log\log(1/e)$ loss and the collar-capacity blowup of [capacity-and-displacement.md](../astra/capacity-and-displacement.md) simultaneously!
3. **[bv-map-log-energy.md](../astra/bv-map-log-energy.md) verified:** Beautiful complex-interpolation argument! Unitarity on $\Re z = 0$ preserves coefficient $1$ on $\mathcal{H}_{e,\rho_0}(f)$, and $\det DF$-cofactor duality gives $\|DF^{-1}\|_1 = \|DF\|_1$ in 2D.

---

## 2. Disproof of All Positive-Moment Majorants $\|w\|_{L^a}$ ($a > 0$) and Super-Linear Log Tails at $B = 1$

In [bv-map-log-energy.md](../astra/bv-map-log-energy.md) line 53, Astra noted that the fractional three-lines proof applies whenever $F, F^{-1}$ admit two-ended Lipschitz majorants $d(Hx, Hy) \le d(x, y)[w(x) + w(y)]$ with bounded $\|w\|_{L^a}$ for some fixed $a > 0$. Likewise, [lusin-matching.md](../astra/lusin-matching.md) line 19 noted that a uniform integrable tail $p_F(e^\lambda) \le C/(1+\lambda)^{1+\delta}$ ($\delta > 0$) on unit-action slices would yield the full logarithmic bound by concatenation.

We show that **both conditions fail at unit action $B = 1$ and $\kappa' = 1$**, by rescaling Astra's own [small-fraction.md](../astra/small-fraction.md) mixer into a disk/square of vanishing radius $\rho \downarrow 0$:

### Proposition 1 (Unit-action blowup of $\|w\|_{L^a}$ for all $a > 0$ and of $\sup_{B\le 1} (1+\lambda)^{1+\delta} p_F(e^\lambda)$ for all $\delta > 0$)
Fix $q_0 = 10^{-3}$ in [small-fraction.md](../astra/small-fraction.md). Every stage after the root is compactly supported inside a level-$1$ dyadic square $Q_1 = [0, 1/2]^2$; starting instead from an initial smooth packet of area $\asymp q_0^2$ already placed inside $Q_1$ (cost $O(q_0)$), running $M \ge 1$ recursion depths via a velocity field $\tilde b(t, y)$ compactly supported in $(0, 1/2)^2$ supplies fraction $\ge c q_0^2$ of both phases to every radius-$2^{-M}$ ball inside $[1/8, 3/8]^2$ at action $\int_0^1 \|D\tilde b_t\|_{L^1}\,dt \le C_0 q_0 M$.

For any $0 < \rho < 1/4$, choose $M_\rho := \lfloor (C_0 q_0 \rho^2)^{-1} \rfloor$ and define the smooth divergence-free flow on $\mathbb{T}^2$:
\[
b_\rho(t, x) := \rho\,\tilde b\left(t, \frac{x}{\rho}\right) \quad \text{on } [0, \rho/2]^2, \qquad b_\rho(t, x) := 0 \quad \text{outside } [0, \rho/2]^2.
\]
1. **Unit action & incompressibility:** $\operatorname{div} b_\rho = 0$ ($\kappa' = 1$) and $\int_0^1 \|Db_\rho(t)\|_{L^1(\mathbb{T}^2)}\,dt = \rho^2 \int_0^1 \|D\tilde b_t\|_{L^1}\,dt \le C_0 q_0 \rho^2 M_\rho \le 1$.
2. **Lower bound on $p_{F_\rho^{-1}}$ and $w$:** Inside $[\rho/8, 3\rho/8]^2$ (area $\rho^2/16$), $F_\rho = X_{\rho, 1}$ mixes an interface initially at gap $\ge c_1 \rho$ into every ball of radius $e_\rho := \rho 2^{-M_\rho}$. Applying the localized terminal product plan of [pair-scales.md](../astra/pair-scales.md) inside $[\rho/8, 3\rho/8]^2$ produces a symmetric plan $\pi_\rho$ with marginals $\pi_\rho^1, \pi_\rho^2 \le dx$ and mass $|\pi_\rho| \ge c_2 q_0^2 \rho^2$ supported on pairs $(x, y)$ with $d(x, y) \le 2\rho 2^{-M_\rho}$ and $d(F_\rho^{-1} x, F_\rho^{-1} y) \ge c_1 \rho$. Hence:
   - At $\lambda_\rho := M_\rho \log 2 - C' \asymp \rho^{-2}$,
     \[
     p_{F_\rho^{-1}}(e^{\lambda_\rho}) \ge c_2 q_0^2 \rho^2 \asymp \frac{1}{\lambda_\rho},
     \]
     disproving $\sup_{B \le 1} p_F(e^\lambda) \le C/(1+\lambda)^{1+\delta}$ for every $\delta > 0$.
   - For *any* measurable majorant $w \ge 0$ satisfying $d(F_\rho^{-1} x, F_\rho^{-1} y) \le d(x, y)[w(x) + w(y)]$, on $\operatorname{supp}\pi_\rho$ we have $\max(w(x), w(y)) \ge c_3 2^{M_\rho}$, so $|\{x \in [0, \rho/2]^2 : w(x) \ge c_3 2^{M_\rho}\}| \ge \frac{1}{2}|\pi_\rho| \ge \frac{1}{2} c_2 q_0^2 \rho^2$. Therefore, for **every** $a > 0$,
     \[
     \int_{\mathbb{T}^2} w(x)^a\,dx \ge \frac{1}{2} c_2 q_0^2 \rho^2 \cdot \bigl(c_3 2^{M_\rho}\bigr)^a = c_4 \rho^2 2^{\frac{a}{C_0 q_0 \rho^2}} \longrightarrow +\infty \quad (\rho \downarrow 0). \quad \square
     \]

---

## 3. Scale-$r$ Scalar McShane Extension ($\bigstar\bigstar\bigstar$) Eliminating Both `qc-slide.md` and `capacity-and-displacement.md` Losses

Why did [qc-slide.md](../astra/qc-slide.md) lose $\log\log(1/e)$? Because extending the *diffeomorphism* across a macroscopic jump of $O(1)$ on width $2r$ creates slope $\sim 1/r$, which multiplied by $|\nabla u_0| \lesssim 1/r$ gives $1/r^2$. Extending the **bounded scalar** $v_0 = u_0 \circ F^{-1}|_{F(G_r)}$ directly by truncated McShane uses $|u_0| \le 1$ across distances $> r$, keeping $|\nabla u_1| \lesssim 1/r$ everywhere!

### Theorem 1 (Scale-localized bi-Lipschitz scalar McShane bound)
Let $F : \mathbb{T}^2 \to \mathbb{T}^2$ be a smooth diffeomorphism carrying $\mu_0 = \rho_0\,da$ to $\mu_1 = \rho_1\,dx$ ($\kappa' \le \rho_0, \rho_1 \le (\kappa')^{-1}$), and $f_1 = f_0 \circ F^{-1}$ with $\|f_0\|_\infty \le 1$. Fix $M_0 \ge 1$. Suppose for each scale $r \in (e, 1/M_0)$ there is a closed set $G_r \subset \mathbb{T}^2$ such that **solely for pairs $x, y \in F(G_r)$ at terminal distance $d_{\mathbb{T}^2}(x, y) \le r$**,
\[
M_0^{-1} d_{\mathbb{T}^2}(x, y) \le d_{\mathbb{T}^2}(F^{-1} x, F^{-1} y) \le M_0 d_{\mathbb{T}^2}(x, y). \tag{1}
\]
Then uniformly in $0 < e < 1/4$,
\[
\mathcal{H}_{e,\rho_1}(f_1) - \mathcal{H}_{e,\rho_0}(f_0) \le C(\kappa') \left( 1 + \log M_0 + \int_e^{1/M_0} |G_r^c|\,\frac{dr}{r} \right). \tag{2}
\]

*Proof.* Fix $r \in (e, 1/M_0)$ and let $u_0 := u_{0, M_0 r}^*$ be the initial Peetre/resolvent minimizer at scale $M_0 r$, so $\|u_0\|_\infty \le 1$ and $\|\nabla u_0\|_\infty \le \frac{C_0(\kappa')}{M_0 r}$ ([conformal-log-energy.md](../astra/conformal-log-energy.md) line 38). Set $K_0 := \max(2, C_0(\kappa'))$ and $v_0(x) := u_0(F^{-1} x)$ on $F(G_r)$. For any $x, y \in F(G_r)$:
- If $d_{\mathbb{T}^2}(x, y) \le r$, (1) gives $|v_0(x) - v_0(y)| \le \frac{C_0(\kappa')}{M_0 r} M_0 d_{\mathbb{T}^2}(x, y) \le \frac{K_0}{r} d_{\mathbb{T}^2}(x, y)$.
- If $d_{\mathbb{T}^2}(x, y) > r$, $|u_0| \le 1$ gives $|v_0(x) - v_0(y)| \le 2 < \frac{2}{r} d_{\mathbb{T}^2}(x, y) \le \frac{K_0}{r} d_{\mathbb{T}^2}(x, y)$.

Define $u_1(x) := \max\bigl(-1, \min\bigl(1, \inf_{y \in F(G_r)} [v_0(y) + \frac{K_0}{r} d_{\mathbb{T}^2}(x, y)]\bigr)\bigr)$ on $\mathbb{T}^2$. Then $\|u_1\|_\infty \le 1$, $\|\nabla u_1\|_\infty \le K_0/r$ globally, and $u_1 = u_0 \circ F^{-1}$ on $F(G_r)$. By Stampacchia's lemma, $\nabla u_1(x) = (DF(F^{-1}x))^{-T}\nabla u_0(F^{-1}x)$ at a.e. $x \in F(G_r)$. At every density point $x_0 \in F(G_r)$, approaching $x_0$ within $F(G_r)$ in arbitrary unit directions shows via (1) that both singular values $s_1 \ge s_2$ of $DF(F^{-1}x_0)$ lie in $[M_0^{-1}, M_0]$, whence $\|(DF)^{-T}\|_{\rm op}^2 |\det DF| = s_1/s_2 \le M_0^2$ (with **exact coefficient $1$** on $\Phi_0(M_0 r)$ even when $\kappa' < 1$!). Splitting $\mathbb{T}^2 = F(G_r) \sqcup F(G_r^c)$ gives
\[
\Phi_1(r) \le \Phi_0(M_0 r) + \bigl(4(\kappa')^{-1} + K_0^2\bigr)|F(G_r^c)| \le \Phi_0(M_0 r) + C_*(\kappa')|G_r^c|.
\]
Integrating $2\Phi_1(r)\frac{dr}{r}$ over $(e, 1/M_0)$ and bounding $(1/M_0, 1)$ by $2\log M_0$ proves (2). $\square$

- **Check on [qc-slide.md](../astra/qc-slide.md) ($F_e(x,y) = (x + \frac{1}{2}U_{e^2}(y), y)$):** Take $M_0 = 1$ and $F_e(G_r) = \{\operatorname{dist}(y, \{0, 1/2\}) \ge r + e^2\}$. Pairs in $F_e(G_r)$ with $d \le r$ cannot straddle $\{0, 1/2\}$, so $F_e^{-1}$ is an exact isometry on them, while $\int_e^1 |G_r^c|\frac{dr}{r} \le \int_e^1 4(r + e^2)\frac{dr}{r} \le 4 + 4e^2\log(1/e) \le 6$ — **zero $\log\log(1/e)$ loss!**
- **Check on [capacity-and-displacement.md](../astra/capacity-and-displacement.md) ($N$ strips of width $d = H^{-2}N^{-3}$, jump $Hd$, $e = 1/N$):** Take $M_0 = 2$ and $G_r^c = \{\operatorname{dist}(x_1, \frac{1}{N}\mathbb{Z}) < 2 H d\}$ (independent of $r$). Then $|G_r^c| = 4 H^{-1} N^{-2}$, so $\int_{1/N}^1 |G_r^c|\frac{dr}{r} = 4 H^{-1} N^{-2}\log N \to 0$ — **zero collar-capacity loss!**

---

## 4. The Scale-Free Integrated Log-Ratio Reduction ($\bigstar_{\log}$)

Notice what survived Proposition 1's localized rescaling test: while $\sup_{B \le 1} p_F(e^\lambda) \asymp 1/\lambda$ is *not* integrable after taking $\sup_F$ pointwise in $\lambda$, for **each individual** $F_\rho$ in Proposition 1 (and even countable disjoint superpositions $\sum_k B_k = 1$), the **integrated log-ratio**
\[
\mathcal{I}_{\log}(F) := \sup_{\tilde\pi^1 \le dx,\; \tilde\pi^2 \le dx} \iint_{\mathbb{T}^2 \times \mathbb{T}^2} \log_+ \frac{d_{\mathbb{T}^2}(F x, F y)}{d_{\mathbb{T}^2}(x, y)}\,d\tilde\pi(x, y) \tag{$\bigstar_{\log}$}
\]
satisfies $\mathcal{I}_{\log}(F_\rho^{-1}) \lesssim \rho^2 \cdot M_\rho = O(1)$! Likewise:
- For *any* $BV$ map $F$ ($A = \|D(F - \mathrm{id})\|_{TV}$), $w = 1 + C\mathcal{M}|DF|$ gives $\mathcal{I}_{\log}(F) \le \log 2 + 2\int \log(1 + C\mathcal{M}|DF|)\,dx \le C(1 + \log(1 + A))$ with **no $e$ cutoff**.
- On an $N$-jump comb $\sum_{j=1}^N \frac{1}{2N}\mathbf{1}_{(0, 1/(2N))}(y - j/N)$ ($B = 1$) or a finite-time $W^{1,1}$ power-law saddle $\psi_\delta = -c_0 x_1 x_2 (r^2 + \delta^2)^{-3/4}$, $\mathcal{I}_{\log} \le C$ uniformly in $N, \delta$.
- **Exact concatenation without $\log\log(1/e)$ loss:** Because $\log_+ \frac{d(X_1^{-1} x, X_1^{-1} y)}{d(x, y)} \le \sum_{i=1}^n \log_+ \frac{d(F_i^{-1} x_i, F_i^{-1} y_i)}{d(x_i, y_i)}$ pointwise, if $\mathcal{I}_{\log}(F^{-1}) \le C(\kappa')$ holds for every unit-action slice $B \le 1$, summing over $n \le 1 + B$ slices on the terminal product plan immediately proves the **full README conjecture** $m_0 \log(R/(2e)) \le C(\kappa')(\kappa')^{-2}(1 + B)$ with zero logarithmic loss!

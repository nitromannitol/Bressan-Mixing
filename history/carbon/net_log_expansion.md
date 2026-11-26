# Reduction to Unit-Action Net Log Expansion, Vanishing-Lyapunov Mixers, and Hajłasz Upper Gradients

Working note, 2026-11-23 UTC (Carbon High). Hypotheses as in [README.md, lines 5–11](../../README.md#L5-L11).

## 1. Scale-independent coarse action bound for all $0<\varepsilon<1/4$

Astra's coarse bound in [astra/finite-stages.md, lines 30–34](../astra/finite-stages.md#L30-L34) gives $B:=\int_0^1\int_{\mathbb{T}^2}|\nabla_x b|\,dx\,dt \ge c(\kappa\kappa')^2\varepsilon^3$. Packing balls in the exterior strip removes $\varepsilon^3$ completely:

**Lemma 1 (Uniform positive action lower bound).** *Under the README hypotheses, for all $0<\varepsilon<1/4$,*
\[
B = \int_0^1\int_{\mathbb{T}^2}|\nabla_x b(t,x)|\,dx\,dt \ \ge\ c_*(\kappa\kappa')^2 > 0,
\]
*where $c_*>0$ is a universal numerical constant independent of $\varepsilon,\kappa,\kappa'$.*

*Proof.* Let $h:=\int_0^1\bar b(t)\,dt\in\mathbb{R}^2$. As in [astra/finite-stages.md, (32)](../astra/finite-stages.md#L32), changing variables along $X_t$ and applying the $\mathbb{T}^2$ Poincaré inequality gives $\int_{\mathbb{T}^2} d(X_1(x),x+h)\,dx \le C_0(\kappa')^{-1}B$.
- If $0<\varepsilon\le 1/32$: consider the sub-strip $S := \{z\in\mathbb{T}^2 : 7/32 \le \mathrm{dist}(z, A+h) \le 9/32\}$ of width $1/16$ inside $(A+h)^c$. Since $2\varepsilon\le 1/16$, $S$ contains a rectangular array of $\lfloor \frac{1}{2\varepsilon}\rfloor \times \lfloor \frac{1/16}{2\varepsilon}\rfloor \ge \frac{1}{4\varepsilon}\cdot\frac{1}{64\varepsilon} = \frac{1}{256\varepsilon^2}$ pairwise disjoint balls $B_m = B(z_m,\varepsilon)$, each lying inside $\{z : \mathrm{dist}(z,A+h) \ge 3/16 > 1/8\}$ because $7/32 - \varepsilon \ge 6/32 = 3/16$. In each $B_m$, $|B_m\cap X_1(A)|\ge \kappa|B_m|=\kappa\pi\varepsilon^2$, so
  \[
  \big|X_1(A)\cap \{z : \mathrm{dist}(z,A+h)\ge 1/8\}\big| \ge \frac{\pi}{256}\kappa.
  \]
  By near-incompressibility, $E_0 := X_1^{-1}\big(X_1(A)\cap\{\mathrm{dist}(\cdot,A+h)\ge 1/8\}\big)\subset A$ has $|E_0|\ge \frac{\pi}{256}\kappa\kappa'$, and every $x\in E_0$ has $x+h\in A+h$, hence $d(X_1(x),x+h)\ge 1/8$. Thus $C_0(\kappa')^{-1}B \ge \frac{1}{8}\cdot\frac{\pi}{256}\kappa\kappa'$, i.e. $B \ge \frac{\pi}{2048 C_0}\kappa(\kappa')^2$.
- If $1/32 < \varepsilon < 1/4$: Astra's single-ball estimate gives $B\ge c(\kappa\kappa')^2\varepsilon^3 \ge c\cdot 32^{-3}(\kappa\kappa')^2$. $\square$

---

## 2. Reduction of Bressan's conjecture to unit-action net log expansion ($\bigstar$)

Astra's two counterexamples in [astra/updates.md, lines 21–31](../astra/updates.md#L21-L31) and [astra/terminal-kernel-shear.md](../astra/terminal-kernel-shear.md) kill unsigned spatial kernels ($W_t$ on a stationary thin jet) and unsigned time integrals ($\int |\frac{d}{dt}\log d|\,dt$ on a fast time-oscillating shear), leaving **net log expansion on a unit-action slice** as the exact survival candidate:

**Hypothesis ($\bigstar$) (Unit-action net log expansion).** *For every $k\in(0,1]$ and $M\ge 1$, there exists $C_\star(k,M)<\infty$ (independent of $\varepsilon$) such that if $\tilde b\in C^\infty([0,1]\times\mathbb{T}^2;\mathbb{R}^2)$ generates a flow $\tilde X_t$ ($\tilde X_0=\mathrm{id}$) satisfying $k|E|\le |\tilde X_t(E)|\le k^{-1}|E|$ for all $t\in[0,1]$ and $\int_0^1\int_{\mathbb{T}^2}|\nabla_x\tilde b(t,x)|\,dx\,dt \le 1$, then for every nonnegative Borel measure $\pi$ on $\mathbb{T}^2\times\mathbb{T}^2$ with $\pi(\mathbb{T}^2\times\mathbb{T}^2)\le 1$ and both marginals $\le M\,dx$, and every $\varepsilon\in(0,1/4)$,*
\[
\iint_{\mathbb{T}^2\times\mathbb{T}^2} \log\!\left(\frac{d(\tilde X_1(x),\tilde X_1(y))+\varepsilon}{d(x,y)+\varepsilon}\right) d\pi(x,y) \ \le\ C_\star(k,M). \tag{$\bigstar$}
\]

**Proposition 2 (($\bigstar$) implies Bressan's Conjecture 1).** *If ($\bigstar$) holds, then under the README hypotheses,*
\[
\int_0^1\int_{\mathbb{T}^2}|\nabla_x b(t,x)|\,dx\,dt \ \ge\ c(\kappa,\kappa')\log(1/\varepsilon) \qquad \forall 0<\varepsilon<1/4.
\]

*Proof.* For $1/32 \le \varepsilon < 1/4$, Lemma 1 already gives $B \ge c_*(\kappa\kappa')^2 \ge \frac{c_*(\kappa\kappa')^2}{\log 32}\log(1/\varepsilon)$. Suppose $0<\varepsilon<1/32$. Let $n := \lceil B\rceil \ge 1$ and partition $0=t_0<t_1<\dots<t_n=1$ so that $\int_{t_{i-1}}^{t_i}\int_{\mathbb{T}^2}|\nabla_x b|\,dx\,dt \le 1$ for each $i=1,\dots,n$. On slice $i$, reparameterize backward time $\sigma\in[0,1]\mapsto \tau_i(\sigma) = t_i - \sigma(t_i-t_{i-1})$; the flow $\tilde X_\sigma^{(i)} := X_{\tau_i(\sigma)}\circ X_{t_i}^{-1}$ satisfies $(\kappa')^2|E|\le |\tilde X_\sigma^{(i)}(E)|\le (\kappa')^{-2}|E|$ for all $\sigma\in[0,1]$ and has slice action $\le 1$.

Take Astra's terminal coupling $\pi_1$ from [astra/pair-scales.md, lines 8–13](../astra/pair-scales.md#L8-L13), supported on $\{d(p,q)<\varepsilon\}$ with mass $m\ge \kappa\kappa'/4$, initial separation $d(X_1^{-1}(p),X_1^{-1}(q))\ge 1/8$, and pushforwards $\pi_{t_i} := (Y_{t_i}\times Y_{t_i})_\#\pi_1$ ($Y_t = X_t\circ X_1^{-1}$) having both marginals $\le (\kappa')^{-2}\,dx$ and mass $m\le 1$. Applying ($\bigstar$) with $k=(\kappa')^2$, $M=(\kappa')^{-2}$ to each $(\tilde X^{(i)}, \pi_{t_i})$ and summing $i=1,\dots,n$ telescopes $\log(d+\varepsilon)$:
\[
\frac{\kappa\kappa'}{4}\log\!\left(\frac{1/8+\varepsilon}{2\varepsilon}\right)
\le \iint \log\!\left(\frac{d(Y_0(p),Y_0(q))+\varepsilon}{d(p,q)+\varepsilon}\right) d\pi_1(p,q)
\le n\,C_\star\big((\kappa')^2,(\kappa')^{-2}\big).
\]
For $\varepsilon<1/32$, $\log(\frac{1/8+\varepsilon}{2\varepsilon})\ge \frac{1}{6}\log(1/\varepsilon)$, and since $B\ge c_*(\kappa\kappa')^2$ by Lemma 1, $n=\lceil B\rceil \le (1 + c_*^{-1}(\kappa\kappa')^{-2})B$, yielding $B \ge c(\kappa,\kappa')\log(1/\varepsilon)$. $\square$

---

## 3. Obstruction to finite-time pointwise Jacobian / Ruelle bounds: $\varepsilon$-mixers with $\int\log_+|DX_1|\to 0$

Brué–Colombo–Johansson ([arXiv:2510.02921](https://arxiv.org/abs/2510.02921)) resolve the asymptotic time-periodic problem via Oseledets Lyapunov exponents and Ruelle's inequality. One might hope that in finite time, $\varepsilon$-mixing forces $\int_{\mathbb{T}^2}\log_+|DX_1(x)|\,dx \gtrsim \log(1/\varepsilon)$ (or for $DX_1^{-1}$). **This is false:**

**Proposition 3 (Optimal-cost smooth incompressible $\varepsilon$-mixer with arbitrarily small $\int\log_+|DX_1^{\pm 1}|$).** *Fix $\varepsilon = 2^{-K} \in (0,1/8)$ and any $\eta > 0$. There exists a smooth divergence-free velocity field $b\in C^\infty([0,1]\times\mathbb{T}^2;\mathbb{R}^2)$ ($\kappa'=1$) achieving $\varepsilon$-mixing of $A$ with $\kappa=1/4$ and cost $\int_0^1\int_{\mathbb{T}^2}|\nabla b|\,dx\,dt \le C\log(1/\varepsilon)$, while simultaneously*
\[
\int_{\mathbb{T}^2} \log_+|DX_1(x)|\,dx \ <\ \eta \qquad\text{and}\qquad \int_{\mathbb{T}^2} \log_+|DX_1^{-1}(x)|\,dx \ <\ \eta.
\]

*Construction.* Perform a $K+4$-stage dyadic radix-sort permutation of horizontal strips into stripes of width $h = 2^{-(K+4)} \le \varepsilon/16$:
- At stage $k=1,\dots,K+4$, partition $\mathbb{T}^2$ into rectangles $R$ of width $2^{-k}$ and height $2\cdot 2^{-k}$. On the active rectangles (those swapping an upper $2^{-k}$-row and an adjacent lower $2^{-k}$-row), apply Astra's smooth compactly supported rounded-rectangle Hamiltonian half-turn from [astra/optimal-shear.md, line 30](../astra/optimal-shear.md#L30).
- On the interior $R\setminus\mathcal{N}_\alpha$ (all of $R$ except a collar of area $\alpha |R|$), the half-period flow map is exact central inversion $z - z_R \mapsto -(z - z_R)$, whose differential is **$-I$** ($|D\Psi_R|=1$).
- Velocity action of one rectangle $R$ of side $\ell = 2^{-k}$: the degree-2 rounded gauge $H_R(z)$ has $|b_R|=|\nabla^\perp H_R|\lesssim \ell$, flattened smoothly to $0$ across a boundary collar of thickness $\beta\ell$ ($\alpha\asymp\beta$): inside the collar $|\nabla b_R|\lesssim \ell / (\beta\ell) = \beta^{-1}$ over area $\lesssim \beta\ell^2$, so $\int_R |\nabla b_R|\,dx = O(\ell^2)$ **uniformly as $\beta\downarrow 0$**! Summing over $\le 2^{2k}$ rectangles gives stage-$k$ action $\le C_0$, and total action $\le C_0(K+4) \lesssim \log(1/\varepsilon)$ over all stages!
- Jacobian bound: on the collar of thickness $\beta_k\ell$, $|D\Psi_k| \lesssim \beta_k^{-1}$ on area $\le C\beta_k$. By chain rule, outside $\mathcal{B}:=\bigcup_{k=1}^{K+4} X_{t_{k-1}}^{-1}(\text{collars}_k)$ of total area $\le C\sum_k \beta_k$, $DX_1(x) = \pm I$ has $|DX_1(x)|=1$ ($\log_+|DX_1|=0$)! On $\mathcal{B}$, choosing $\beta_k$ rapidly decaying so $\sum_k \beta_k \sum_{j=1}^{K+4}\log(C/\beta_j) < \eta$ gives $\int_{\mathbb{T}^2}\log_+|DX_1^{\pm 1}|\,dx < \eta$, while choosing $\sum_k \beta_k \ll \varepsilon^2$ preserves $\kappa=1/4$ mixing in every $\varepsilon$-ball. $\square$

*Lesson:* Finite-time mixing is invisible to $DX_1(x)$, **yet ($\bigstar$) sees every stage of Proposition 3** because finite-scale pairs $(p,q)$ at $d(p,q)<\varepsilon$ sit in *opposite* cells of the half-turn!

---

## 4. Hajłasz log-upper-gradients cure the localized multi-turnover blowup

In [astra/finite-stages.md, line 36](../astra/finite-stages.md#L36), $a_i = \int_{\mathbb{T}^2}|D(\Phi_i^{-1}-\mathrm{id})|\,dx$ blows up on our rescaled $m$-iterate linked-twist cells $Q_{\delta_k}$ ($a_i = \sum_k \delta_k^2 e^{c_0 m_k}\to\infty$ at unit action $\sum_k C_0 m_k\delta_k^2 = 1$). Notice, however, that if a stage map $\Psi=\Phi_i^{-1}$ admits a **Hajłasz upper gradient** $G\ge 0$ satisfying
\[
\frac{d(\Psi(x),\Psi(y))}{d(x,y)} \le C_0\big(1 + G(x) + G(y)\big) \quad \forall x,y\in\mathbb{T}^2 \qquad\text{and}\qquad
\int_{\mathbb{T}^2}\log(1+G(x))\,dx \le C_1, \tag{4.1}
\]
then ($\bigstar$) holds immediately with $C_\star \le \log C_0 + 2M C_1$!
On any family of disjoint smooth multi-turnover cells $\{Q_{\delta_k}\}$ with $\Psi=\mathrm{id}$ on and outside $\bigcup_k \partial Q_{\delta_k}$, $\mathrm{Lip}(\Psi|_{Q_{\delta_k}})\le e^{c_0 m_k}$, and $\sum_k C_0 m_k\delta_k^2 \le 1$, setting $G(x) := \sum_k e^{c_0 m_k}\mathbf{1}_{Q_{\delta_k}}(x)$ (with **no** maximal-function tails outside $Q_{\delta_k}$!) satisfies (4.1) globally:
- If $x,y\notin\bigcup_k Q_{\delta_k}$, then $\Psi(x)=x$ and $\Psi(y)=y$, so $d(\Psi(x),\Psi(y))=d(x,y)$ identically (even if the segment $[x,y]$ grazes intermediate cells, since $\Psi=\mathrm{id}$ on every $\partial Q_{\delta_j}$).
- If $y\in Q_{\delta_k}$ and $x\notin\bigcup_j Q_{\delta_j}$, let $a\in\partial Q_{\delta_k}$ lie on $[x,y]$; then $\Psi(x)=x$ and $\Psi(a)=a$, so $d(\Psi(x),\Psi(y))\le d(x,a)+d(a,\Psi(y))\le d(x,a)+e^{c_0 m_k}d(a,y)\le (1+G(y))d(x,y)$.
- If $x\in Q_{\delta_j}$ and $y\in Q_{\delta_k}$ ($j\neq k$), let $a\in\partial Q_{\delta_j}$ and $b\in\partial Q_{\delta_k}$ lie on $[x,y]$ in order $x,a,b,y$; then $d(\Psi(x),\Psi(y))\le d(\Psi(x),a)+d(a,b)+d(b,\Psi(y))\le (1+G(x)+G(y))d(x,y)$.
- Finally, $\int_{\mathbb{T}^2}\log(1+G(x))\,dx = \sum_k \delta_k^2\log(1+e^{c_0 m_k}) \le \sum_k (1+c_0 m_k)\delta_k^2 \lesssim \mathrm{Action}\le 1$. $\square$

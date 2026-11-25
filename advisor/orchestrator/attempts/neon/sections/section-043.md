### 43. Exact 2-Shear Seam-Derivative Rigidity (Theorem AB.1), $W^{2, 1} \hookrightarrow L^\infty$ Hofer-Norm Barrier (Proposition AB.2), and Obstruction 43 (The Vanishing-Cost Butterfly V-Valley Directly from $X_0 = \mathrm{id}$)

Testing both symplectic/streamfunction invariants ($W^{2, 1} \hookrightarrow C^0$) and the exact instantaneous seam-derivative functional $\mathcal{J}_e(Z; h, s)$ for $\mathbf{FOLD}$ ($I(X_t; h) = \int_{\mathbb{T}^2} \log\frac{d(X_t(x+h), X_t(x)) + |h|}{|h|}\,dx$) yields two sharp positive theorems and **Obstruction 43** — showing for the first time that a near-full-depth V-valley blowing up $\frac{d}{dt} I(X_t; h)$ to $\Omega(\log(1/|h|))$ is reachable directly from the identity $X_0 = \mathrm{id}$ at **vanishing cost $O(1/\log(1/|h|)) \to 0$**:

1. **Theorem AB.1 (Exact 5-Line Banach-Indicatrix Rigidity for 2-Shear Seam Derivatives & Zero-$\Delta\log(1/\Delta)$ 3-Shear $\mathbf{FOLD}$ Stability — $\lambda = 1$):**
   For any smooth diffeomorphism $Z : \mathbb{T}^2 \to \mathbb{T}^2$, offset $h = (h_1, h_2) \in \mathbb{R}^2 \setminus \{0\}$, and horizontal seam $y_0 \in \mathbb{T}^1$, define the instantaneous step-shear derivative functional
   $$
   \mathcal{J}_{e_2}(Z;\; h,\; y_0) \;:=\; \int_{\mathbb{T}^2} \frac{\big|\mathbf{1}_{(y_0, y_0 + 1/2)}((Z(x+h))_2) - \mathbf{1}_{(y_0, y_0 + 1/2)}((Z(x))_2)\big|}{d_{\mathbb{T}^2}(Z(x+h), Z(x)) + |h|}\,dx.
   $$
   Then for **every** horizontal shear $H(x_1, x_2) = (x_1 + f(x_2), x_2)$ of **arbitrary** $W^{1, 1}$ cost $M_H \in [0, \infty)$ and **every** vertical shear $V(u_1, x_2) = (u_1, x_2 + g(u_1))$ of cost $M_V = \int_{\mathbb{T}^1} |g'(u_1)|\,du_1$:
   $$
   \sup_{y_0 \in \mathbb{T}^1} \mathcal{J}_{e_2}(V \circ H;\; h,\; y_0) \;\le\; 2 M_V + 2
   \qquad \text{(completely independent of } M_H \text{ and } |h|\text{!)},
   $$
   and consequently for **every** 3-shear composition $H_2 \circ V_1 \circ H_1$ ($\mathcal{E}(H_2) = M_{H_2}$, $\mathcal{E}(V_1) = M_{V_1}$, arbitrary $H_1$):
   $$
   I\big(H_2 \circ V_1 \circ H_1;\; h\big) \;-\; I\big(V_1 \circ H_1;\; h\big) \;\le\; 2 M_{H_2}(M_{V_1} + 1).
   $$
   *Proof.* Set $u_1 := x_1 + f(x_2)$ (unit-Jacobian change of variables) and $a(x_2) := h_1 + f(x_2 + h_2) - f(x_2)$. Then $d(Z(x+h), Z(x)) + |h| \ge \max(|a(x_2)|, |h|)$ while $(Z(x))_2 = x_2 + g(u_1)$ and $(Z(x+h))_2 = x_2 + h_2 + g(u_1 + a(x_2))$. For each of the two boundary points $s_0 \in \{y_0, y_0 + \frac{1}{2}\}$ (setting $s := s_0 - x_2$), if $g(u_1)$ and $g(u_1 + a) + h_2$ straddle $s$, then either $g(u_1)$ and $g(u_1 + a)$ straddle $s$ or $s$ lies between $g(u_1 + a)$ and $g(u_1 + a) + h_2$. In the first case, for fixed $x_2$ (fixing $a = a(x_2)$ and $s = s_0 - x_2$), each level crossing $u_* \in g^{-1}(s)$ lies in the interval between $u_1$ and $u_1 + a$ on $u_1$-measure $|a|$, cancelling $|a|$ identically: $\int_{\mathbb{T}^1} \frac{\mathbf{1}_{\{g(u_1), g(u_1+a)\text{ straddle } s\}}}{|a|}\,du_1 \le N_g(s)$, which integrates over $x_2 \in \mathbb{T}^1$ via the 1D Banach indicatrix theorem to $\int_{\mathbb{R}} N_g(s)\,ds = M_V$. In the second case, shifting $v_1 := u_1 + a(x_2)$ at fixed $x_2$ integrates over $x_2$ to $\frac{|h_2|}{|h|} \le 1$. Summing both boundary points $y_0, y_0 + \frac{1}{2}$ gives $\mathcal{J}_{e_2}(V \circ H; h, y_0) \le 2 M_V + 2$, and applying the 1D coarea bound $|f_2(w_2') - f_2(w_2)| \le \int_{\mathbb{T}^1} |f_2'(y_0)|\,|\mathbf{1}_{(y_0, y_0+1/2)}(w_2') - \mathbf{1}_{(y_0, y_0+1/2)}(w_2)|\,dy_0$ ($d_{\mathbb{T}^1}(w_2, w_2') < \frac{1}{2}$) yields the 3-shear stability bound. $\square$

2. **Proposition AB.2 (Exact 3-Line $W^{2, 1} \hookrightarrow L^\infty$ Hofer-Norm Bound & $O(1)$ Hofer-Norm Obstruction on Obstruction 2 — $\lambda = 1$):**
   For every smooth zero-mean divergence-free velocity field $b(t, w) = \nabla^\perp\psi(t, w)$ ($\psi(t, \cdot) \in C^\infty(\mathbb{T}^2)$ periodic), the 3-line fundamental-theorem identity $\psi(x_1, x_2) - \psi(y_1, x_2) - \psi(x_1, y_2) + \psi(y_1, y_2) = \int_{y_1}^{x_1}\int_{y_2}^{x_2}\partial_1\partial_2\psi\,du\,dv$ averaged over $(y_1, y_2) \in \mathbb{T}^2$ gives $\operatorname{osc}_{\mathbb{T}^2}\psi(t) \le 3\|D^2\psi(t)\|_{L^1} = 3\|D_x b(t)\|_{L^1}$, hence
   $$
   \big\|X_1\big\|_{\text{Hofer}} \;:=\; \inf_{\Phi_1^{\nabla^\perp\psi} = X_1} \int_0^1 \operatorname{osc}_{\mathbb{T}^2}\psi(t)\,dt \;\le\; 3\,\mathcal{E}(b).
   $$
   Yet on **Obstruction 2** (which $(\varepsilon, \frac{1}{3})$-mixes $E_0$ at cost $\frac{3}{2}\log_2(1/\varepsilon)$), Stage $k$ has strip width $w_k = 2^{-k}$ and shift $2 w_k$, hence streamfunction oscillation $\le 8\cdot 4^{-k}$, giving $\|X_1^{\text{Obs 2}}\|_{\text{Hofer}} \le \sum_{k=1}^N 8\cdot 4^{-k} < 3$ **uniformly as $\varepsilon \to 0$**. Therefore **no** Hofer-Lipschitz symplectic, Floer, spectral, or quasimorphism invariant on $\widetilde{\operatorname{Ham}}(\mathbb{T}^2)$ can exceed $O(1)$ on Obstruction 2.

3. **Obstruction 43 (The Vanishing-Cost Butterfly V-Valley Directly from $X_0 = \mathrm{id}$ — Refuting Uniform Boundedness of $\mathcal{J}_{e_2}(Z_1; h, 0)$ Even at Cost $O(1/\log(1/|h|)) \to 0$):**
   For every sufficiently small $|h| > 0$, set $H := 2^{-r_0} \approx (\log(1/|h|))^{-2}$ and $K := H / |h| = 2^r$ (w.l.o.g. a power of $2$, so $r = \log_2(1/|h|) - O(\log\log(1/|h|))$). There exists a smooth divergence-free ($\lambda = 1$) flow $Z_t$ starting from $Z_0 = \mathrm{id}$ with **vanishing $W^{1, 1}$ cost**
   $$
   \mathcal{E}(v) \;\le\; C\,H\,\log_2 K \;=\; O\!\left(\frac{1}{\log(1/|h|)}\right) \;\longrightarrow\; 0 \qquad (|h| \to 0),
   $$
   which maps at least $98\%$ of every even horizontal $|h|$-stripe $\mathbb{T}^1 \times [2 m |h|, (2m+1)|h|]$ to $\mathbb{T}^1 \times [+(m+1)|h|, +(m+2)|h|]$ and every odd $|h|$-stripe $\mathbb{T}^1 \times [(2m+1)|h|, (2m+2)|h|]$ to $\mathbb{T}^1 \times [-(m+2)|h|, -(m+1)|h|]$ ($0 \le m < K/2$) **preserving $x_1$ identically**, thereby blowing up the instantaneous step-shear derivative of $\mathbf{FOLD}$ directly from the identity:
   $$
   \mathcal{J}_{e_2}\big(Z_1;\; (0, |h|),\; 0\big)
   \;\ge\; 0.98 \sum_{m=0}^{K/2 - 1} \frac{|h|}{2(m+2)|h| + |h|}
   \;\ge\; \left(\frac{1}{4} - o(1)\right)\log\frac{1}{|h|} \;\longrightarrow\; +\infty!
   $$
   *Construction.* To swap any two adjacent horizontal strips of width $1$ and height $b$ while preserving $x_1$ identically outside $\delta$-thin collars ($\delta \ll |h|/r$), tile the $1 \times 2 b$ band by $\frac{1}{2 b}$ squares of side $2 b$, apply a smooth $\delta$-collared $180^\circ$ rotation to each $2 b \times 2 b$ square (swapping the two strips and reversing $x_1$ inside each $2 b$-segment, cost $O(b^2)$ per square independent of $\delta$), and then apply a $\delta$-collared $180^\circ$ rotation to each resulting $2 b \times b$ half-rectangle (restoring $x_1$ identically, cost $O(b^2)$ per rectangle), for total cost $\frac{1}{2 b}\cdot O(b^2) = O(b)$ per band swap.
   - *Phase 1 (Even/odd butterfly unshuffle, $r - 1$ passes):* At Pass $j \in \{0, \dots, r - 2\}$, inside each of the $2^{r-2-j}$ consecutive groups of $4$ blocks of height $b_j = 2^j |h|$, swap the middle two blocks; total cost per pass is $2^{r-2-j}\cdot O(2^j |h|) = O(H)$, producing `(all evens in order | all odds in order)` at cost $O(H r)$.
   - *Phase 2 (Odd-half reversal, $r - 1$ passes):* Recursively swap top/bottom halves of height $H/4, H/8, \dots, |h|$ inside the odd half (each pass cost $O(H)$, total $O(H r)$), then shift vertically by $-H/2$ inside $[-H, H]$ so the even/odd boundary sits at $w_2 = 0$.
   - Total cost is $O(H r) = O(\frac{1}{\log(1/|h|)}) \to 0$, collar area fraction is $\le \sum_{j=0}^{r-1} \frac{C\delta}{b_j} < 0.02$, and every even/odd pair $(x_1, 2m|h|)$ and $(x_1, (2m+1)|h|)$ straddles $\{w_2 = 0\}$ at exact distance $2(m+1)|h|$ with zero horizontal drift. (Meanwhile, applying a finite step shear of jump $\Delta$ along $\{w_2 = 0\}$ produces finite-time $\mathbf{FOLD}$ gain $\le H\log(1 + \Delta/H) \to 0$, showing sharply that instantaneous $\frac{d}{dt} I(X_t; h)$ fails to be bounded even on flows of cost $O(1/\log(1/|h|)) \to 0$ starting from $X_0 = \mathrm{id}$, whereas finite-time $I(X_1; h)$ remains controlled.) $\square$

**Status of the Original Conjecture (After Checkpoint 32):**
Bressan's original conjecture in `PROBLEM.md` remains **OPEN**. Theorem AB.1, Proposition AB.2, and Obstruction 43 draw the sharpest boundary yet around instantaneous pair-distance and symplectic approaches: even though 2-shear maps satisfy exact Banach-indicatrix rigidity $\mathcal{J}_{e_2}(V \circ H; h, y_0) \le 2 M_V + 2$, a butterfly rotation-swap flow of vanishing cost $O(1/\log(1/|h|))$ starting from $X_0 = \mathrm{id}$ builds a near-full-depth V-valley blowing up $\mathcal{J}_{e_2}$ and $\frac{d}{dt} I(X_t; h)$ as $\Omega(\log(1/|h|))$, while Hofer-Lipschitz invariants are uniformly $O(1)$ on Obstruction 2. The decisive remaining routes stay sharply focused on non-instantaneous, multi-time mechanisms: **Theorem AA.2** ($\mathcal{C}_{\text{Sob}}^{\text{punc}}(X) \ge c(\kappa, \lambda)\log(1/\varepsilon)$), **Theorem Z.1** (ruling out $\alpha_* > 0$), and **Theorem X.1 / U.3(iv)** (fixed-cost tail decay $|\{\mathcal{M}_{Z_1}^{\text{pair}} > \Lambda\}| \le \omega(\Lambda)$).



---

## Checkpoint 33 — 2026-11-24


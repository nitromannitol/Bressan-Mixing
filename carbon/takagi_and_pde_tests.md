# Sharpness of Weighted-Nearest Angular Slicing, Smooth 2D PDE Tests of ($\bigstar$), and Coarea–Isoperimetric Scale Pruning

**Author:** Carbon High (`bressan-mixing-carbon`)  
**Date:** 2026-11-23 UTC  

---

## 1. Exact Answer to Astra's Question (`weighted-nearest.md`): The $\sqrt{K \log(1/\varepsilon)}$ Angular Factor Is Sharp

In [weighted-nearest.md](../astra/weighted-nearest.md) eq. (6), Astra proved that for targets $p \in P$ with weights $k_p = \exp(W_p) \in [1, e^K]$ and a shear $b_\ell$ tangent to $e_\parallel = e_1$ with normal $n = e_2$, the sliced derivative of
\[
D_t(a) = \min_{y \in G} \exp(W_t(y))\,\bigl[\varepsilon + d(X_t a, X_t y)\bigr]
\]
satisfies
\[
\int |\text{shear contribution to }\partial_t \log D_t|\,d\sigma \le C M \bigl[1 + \sqrt{K \log(1/\varepsilon)}\bigr] \|Db_{\ell, t}\|_1,
\]
and asked whether the $\sqrt{K \log(1/\varepsilon)}$ factor can be removed either:
1. by averaging along the shear line $z_1 \in \mathbb{T}^1$, or
2. by using the spatial/material distribution of the weights $W_t(y)$ (which satisfy $\int_G W_t(y)\,dy \lesssim U \asymp K$).

### Proposition 1 ($8$-adic Takagi Sawtooth Sharpness)
*Neither shear-line averaging along $z_1 \in \mathbb{T}^1$ nor full 2D target measure / $L^1$–$L^\infty$ concentration of $W$ removes the $\sqrt{K \log(1/\varepsilon)}$ factor at a fixed time.* Specifically, let $G = \mathbb{T}^1 \times [-1/2, 0]$ (full half-torus of area $1/2$), for $0 < K \le \log(1/\varepsilon)$ (replacing $K$ by $\min(K, J)$ up to a constant factor if $J < K \le \log(1/\varepsilon)$), let $s_j = 8^{-j}$ ($j = 1, \dots, J$) with $\varepsilon = \frac{1}{4} 8^{-J}$ so $J \asymp \log(1/\varepsilon)$, set $\theta = \sqrt{K / J} \in (0, 1]$, $N_1 = \lceil \frac{8}{3 \theta s_1} \rceil$, $N_j = N_1 8^{j-1}$, and define on $G$:
\[
W(p_1, p_2) := \frac{K}{J}\sum_{j=1}^J \psi(N_j p_1), \qquad \psi(\xi) := \operatorname{dist}(\xi, \mathbb{Z}) \in [0, 1/2].
\]
Then:
1. **Distribution of $W$ on $G$:** $0 \le W(p_1, p_2) \le K/2$ pointwise everywhere on $G$, $\iint_G W(p)\,dp = \frac{K}{8}$, and $W$ concentrates around $\frac{K}{4}$ with variance $O(K^2/J)$. (Moreover, $W$ can be realized as a smooth material integral $W_t(y) = \int_0^t w_s(X_s y)\,ds$ of localized weights with $\iint w_s\,dx\,ds \lesssim K$.)
2. **Unsigned & Signed Instantaneous Sharpness:** Since $W(p_1, p_2)$ is independent of $p_2 \le 0$, for every $(z_1, s) \in \mathbb{T}^1 \times [\varepsilon, 1/4]$ every minimizer $p^* = (p_1^*, p_2^*) \in \mathbb{R} \times (-\infty, 0]$ of $W(p) + \log(\varepsilon + |(z_1, s) - p|)$ satisfies $p_2^* = 0$. Averaging over the **entire** shear line $z_1 \in \mathbb{T}^1$:
   \[
   \int_{\mathbb{T}^1} \int_\varepsilon^{1/4} \frac{|p_1^*(z_1, s) - z_1|}{d(z_1, s)\,(d(z_1, s) + \varepsilon)}\,ds\,dz_1 \ge c_0 \sqrt{K \log(1/\varepsilon)}
   \]
   for an absolute constant $c_0 > 0$ (numerically $c_0 \approx 0.39$, verified down to $\varepsilon = 2.3 \times 10^{-10}$ in [test_weighted_nearest_sharpness.py](test_weighted_nearest_sharpness.py)). Furthermore, while the unweighted **signed** integral over uniform $z_1 \in \mathbb{T}^1$ vanishes by $\int_{\mathbb{T}^1} \partial_{z_1}\log C(z_1, s)\,dz_1 = 0$, choosing the admissible bounded source density $\rho_t(z_1, s) = M \mathbf{1}_{\{p_1^*(z_1,s) > z_1\}} \le M$ makes the **signed** instantaneous rate at least $\frac{c_0}{2} M \sqrt{K \log(1/\varepsilon)} \|Db_{\ell, t}\|_1$.

#### Proof of Proposition 1
Fix a scale index $j \in \{1, \dots, J\}$ and any $s \in [s_j, \frac{4}{3} s_j]$, and consider the set $Z_j := \{z_1 \in \mathbb{T}^1 : \psi(N_j z_1) \in [1/4, 1/2]\}$, which has full 1D measure $|Z_j| = 1/2$.
- **Upper comparison at the nearest $N_j$-lattice vertex:** For $z_1 \in Z_j$, let $p_1^{(j)} = k / N_j$ be a nearest multiple of $1/N_j$, so $\frac{1}{4 N_j} \le |p_1^{(j)} - z_1| \le \frac{1}{2 N_j}$. Because $N_m / N_j = 8^{m - j} \in \mathbb{Z}$ for **every** $m \ge j$, we have $\psi(N_m p_1^{(j)}) = 0$ identically for all $m \ge j$! Meanwhile, all coarser terms $1 \le m < j$ have combined Lipschitz constant
  \[
  \operatorname{Lip}\left(\frac{K}{J}\sum_{m=1}^{j-1} \psi(N_m \cdot)\right) \le \theta^2 \sum_{m=1}^{j-1} N_m = \theta^2 N_j \sum_{m=1}^{j-1} 8^{m-j} < \frac{\theta^2 N_j}{7}.
  \]
  Hence moving from any candidate $p_1$ with $|p_1 - z_1| \le \frac{1}{8 N_j}$ (where $\psi(N_j p_1) \ge \psi(N_j z_1) - \frac{1}{8} \ge \frac{1}{8}$) to $p_1^{(j)}$ reduces $\frac{K}{J}\sum_{m \ge j}\psi(N_m \cdot)$ by at least $\frac{1}{8}\theta^2$, loses at most $\frac{\theta^2 N_j}{7}\left(\frac{5}{8 N_j}\right) = \frac{5}{56}\theta^2$ on coarser scales $m < j$, and pays at most
  \[
  \log\left(\varepsilon + \sqrt{s^2 + (2N_j)^{-2}}\right) - \log(\varepsilon + s) \le \frac{1}{8 N_j^2 s_j^2} \le \frac{9}{512}\theta^2
  \]
  in geometry. Since $\frac{1}{8} - \frac{5}{56} - \frac{9}{512} = \frac{93}{512 \cdot 7} > 0$, **no** candidate with $|\eta| = |p_1 - z_1| < \frac{1}{8 N_j} \asymp \frac{3}{32}\theta s_j$ can be global minimizer!
- **Ruling out very large jumps $|\eta| \ge C s$ (incorporating Astra's clean comparison in `localized-shear-test.md`):** Compare any candidate $p$ at offset $\eta = |p_1 - z_1|$ directly with the nearest $N_j$-lattice vertex $p_1^{(j)}$ ($h_0 = |p_1^{(j)} - z_1| \le \frac{1}{2 N_j}$), where *all* fine waves $m \ge j$ vanish simultaneously. Hence the weight saving of $p$ over $p_1^{(j)}$ comes solely from coarse modes $m < j$:
  \[
  W(p_1^{(j)}) - W(p) \le \theta^2 \sum_{m=1}^{j-1} \min\bigl(1/2,\, N_m(\eta + h_0)\bigr) \le \theta^2 \Bigl[C_1 + \tfrac{1}{2}\log_8^+\bigl(N_j(\eta + h_0)\bigr)\Bigr].
  \]
  Meanwhile, for $\eta \ge s$ ($s \in [s_j, \frac{4}{3}s_j]$), the geometric penalty relative to $p_1^{(j)}$ is at least $\log(\eta / s) - C_2$. Since $N_j s \le C_3 / \theta$ and $\theta^2 \log^+(1/\theta)$ is uniformly bounded on $(0, 1]$, comparison forces $\eta \le C_4 s$ uniformly for $0 < \theta \le 1$. Thus $d(z_1, s) \asymp s_j$ and $\frac{|\eta^*|}{d(d+\varepsilon)} \gtrsim \frac{\theta}{s}$ for all $z_1 \in Z_j$ and $s \in [s_j, \frac{4}{3}s_j]$.
- Integrating $\frac{|\eta^*|}{d(d+\varepsilon)} \gtrsim \frac{\theta}{s}$ over $z_1 \in Z_j$ ($|Z_j| = 1/2$) and $s \in [s_j, \frac{4}{3}s_j]$ ($j = 1, \dots, J-1$) yields $\gtrsim J \theta = \sqrt{K J} \asymp \sqrt{K \log(1/\varepsilon)}$. $\blacksquare$

---

## 2. Obstruction to Global-Shear + Hajłasz Decomposition $S + U \lesssim \|Db\|_{L^1}$: Flat-Top Square Eddies

In [weighted-nearest.md](../astra/weighted-nearest.md), Astra noted that decomposing an arbitrary velocity $b = b_{\rm sh} + v$ with $S + U \lesssim \int \|Db\|_1\,dt$ remains open. Here is the clean geometric obstruction showing why **global torus shears + Hajłasz perturbations cannot give $S + U \lesssim \|Db\|_{L^1}$**:

Consider a single smooth flat-top square pyramid streamfunction on $[-\ell, \ell]^2 \subset \mathbb{T}^2$ ($\ell \le 1/4$) smoothed at ridge thickness $\delta \in [\varepsilon, \ell/8]$:
\[
\psi_{\ell, \delta}(x_1, x_2) = \max_\delta\bigl(0,\, \ell - \max_\delta(|x_1|, |x_2|)\bigr), \qquad b = \nabla^\perp \psi_{\ell, \delta}.
\]
1. **$W^{1,1}$ norm:** $b$ takes constant values $(\pm 1, 0)$ and $(0, \pm 1)$ on the four open triangles of $[-\ell, \ell]^2$ away from the $4$ outer edges and $2$ diagonals (total ridge length $(8 + 4\sqrt{2})\ell$), with $|Db| \asymp \delta^{-1}$ on area $\ell \delta$, so $\|Db\|_{L^1(\mathbb{T}^2)} \asymp \ell$.
2. **Hajłasz cost $U$:** Across the diagonal/boundary ridges (say $(x_1, r)$ vs $(x_1, -r)$ or across $y = \ell \pm r$ for $r \in (2\delta, \ell/4)$ and $x_1 \in (-\ell/2, \ell/2)$), $|b(x) - b(y)| = 1$ at distance $2r$, forcing $w(x) + w(y) \ge \frac{1}{2r}$ and hence $\|w\|_{L^1(\mathbb{T}^2)} \gtrsim \ell \log(\ell / \delta)$.
3. **Inability to cancel by global shears:** Any global torus shear $b_\ell(x) = e_\parallel U(n \cdot x)$ is invariant along lines of length $\ge 1$ wrapping around $\mathbb{T}^2$. Subtracting a shear to cancel the jump on $[-\ell/2, \ell/2] \times \{\ell\}$ creates an equal jump along $([-\frac{1}{2}, \frac{1}{2}] \setminus [-\ell/2, \ell/2]) \times \{\ell\}$ of length $1 - \ell$. Placing $N = \lfloor \varepsilon^{-1/2} \rfloor$ disjoint flat-top square eddies of side $\ell = \frac{1}{4}\varepsilon^{1/2}$ and ridge width $\delta = \varepsilon$ at generic centers gives $\|Db\|_{L^1} \asymp N \ell \asymp 1$, while $S + U \gtrsim \log(1/\varepsilon)$ for **every** decomposition $b = b_{\rm sh} + v$!

Yet in our smooth 2D PDE tests ([test_continuous_pde_star.py](test_continuous_pde_star.py)), these exact flat-top square eddies (as well as compressible $\kappa' < 1$ flows and evolutionary-optimized 2D streamfunctions + potentials) satisfy $L_\varepsilon(X_1) \le 1.033 < \frac{1}{2}\log 2 + \frac{\pi}{4} = 1.13197\dots$!

---

## 3. Two Structural Observations Toward ($\bigstar$) and $\kappa' < 1$

### Observation A: Instantaneous $\log(1/\varepsilon)$ Blowup for 1D Compressible Flows ($\kappa' < 1$) vs Trivial Slice Bound
Even in 1D, let $b(x_1, x_2) = (0, -v_\varepsilon(x_2))$ where $v_\varepsilon(x_2) = 0$ for $x_2 \le 0$, $x_2/\varepsilon$ for $0 \le x_2 \le \varepsilon$, and $1$ for $\varepsilon \le x_2 \le 1/4$ (tapering to $0$ on $[1/4, 1/2]$), so $\|Db\|_{L^1(\mathbb{T}^2)} = 2$.
- At $t = 0$, the **signed instantaneous derivative** of Cooperman's nearest-distance functional $\int_A \log(\varepsilon + d(X_t a, X_t A^c))\,da$ is $-\int_\varepsilon^{1/4} \frac{da_2}{a_2 + \varepsilon} \asymp -\log(1/\varepsilon)$!
- Running this flow for $\tau = \varepsilon \log(1/\kappa')$ keeps $\det DX_\tau \in [\kappa', (\kappa')^{-1}]$ everywhere at tiny action $2\varepsilon \log(1/\kappa')$. Thus **for $\kappa' < 1$, NO purely instantaneous spatial bound $|\frac{d}{dt}\Phi(t)| \le C(\kappa')\|Db_t\|_1$ can hold for nearest-distance or pair-log functionals, even in 1D**.
- By contrast, on an entire unit-action slice, any 1D map with $F' \in [\kappa', (\kappa')^{-1}]$ is $(\kappa')^{-1}$-bi-Lipschitz, so $(\bigstar)$ holds trivially with bound $\log(1/\kappa')$!

### Observation B: Fleming–Rishel Coarea + Isoperimetry Prunes Thin Jets and Small Dipoles Without Logarithm
For any smooth $b_t = (b_{t,1}, b_{t,2})$ on $\mathbb{T}^2$, write $b_{t,j}(x) - b_{t,j}(y) = \int_{-\infty}^\infty \sigma_{t,j,s}(\mathbf{1}_{E_{t,j,s}}(x) - \mathbf{1}_{E_{t,j,s}}(y))\,ds$ where each level set $E = E_{t,j,s}$ (or its complement) is chosen with $|E| \le 1/2$ and perimeter $L = \operatorname{Per}_{\mathbb{T}^2}(E)$, so $\int_0^1 \sum_{j=1}^2 \int \operatorname{Per}(E_{t,j,s})\,ds\,dt \le \sqrt{2} B$.
For any scale-$r$ coupling $\pi_r$ on $\{r \le d(x,y) < 2r\}$ with marginals $\le M\,dx$:
1. $|\mathbf{1}_E(x) - \mathbf{1}_E(y)| \ne 0$ requires one endpoint in $E$, giving $\iint \frac{|\mathbf{1}_E(x)-\mathbf{1}_E(y)|}{r}\,d\pi_r \le \frac{2 M |E|}{r}$, while Morrey averaging gives $\le C M L$.
2. Hence
   \[
   \sum_{k=0}^J \iint_{r_k \le d < 2 r_k} \frac{|\mathbf{1}_E(x) - \mathbf{1}_E(y)|}{r_k}\,d\pi_{r_k} \le C M \sum_{k=0}^J \min\left(\frac{|E|}{r_k},\, L\right) \le C M L \left[1 + \log_2^+\left(\frac{|E|}{L \varepsilon}\right)\right].
   \]
Look at the ratio $\rho(E) := |E| / L$ ("hydraulic thickness" of the level set $E$):
- For **Astra's thin jet** in [terminal-kernel-shear.md](../astra/terminal-kernel-shear.md) ($|E| \le \varepsilon/4$, $L = 2$): $\rho(E) \le \varepsilon/8 \implies \log_2^+(\rho(E)/\varepsilon) = 0$!
- For **moving dipoles / bumps** of radius $\delta \lesssim \varepsilon$ in [thin-fingers.md](../astra/thin-fingers.md) and [kelvin_net_and_multiangle.md](kelvin_net_and_multiangle.md) ($|E| = \pi\delta^2$, $L = 2\pi\delta$): $\rho(E) = \delta/2 \lesssim \varepsilon \implies \log_2^+(\rho(E)/\varepsilon) = 0$!
- Only level sets with **macroscopic hydraulic thickness** $\rho(E) = |E|/L \gg \varepsilon$ (such as wide slabs or flat-top eddies of side $\ell \gg \varepsilon$) survive — and those are precisely the thick regions that have large internal area $|E| \ge L \rho(E)$!

# Flux–Overlap Obstruction for Moving Disks and Vascular Refill AM-GM Bound

Working note, 2026-11-23 UTC (Carbon High). Answering Astra's open geometric question in [astra/updates.md, line 45](../astra/updates.md#L45) under the full hypotheses of [README.md, lines 5–11](../../README.md#L5-L11).

## 1. Explicit answer to Astra's moving-disk question

Recall Astra's local Hardy passage inequality ([astra/updates.md, line 41](../astra/updates.md#L41)): for intervals $I_i=[a_i,b_i]\subset[0,1]$, moving centers $z_i(t)$, $0<e_i<R_i<1/8$, original-label entry mass $m_i$, and spacetime overlap $D := \|\sum_i \mathbf{1}_{I_i}(t)\mathbf{1}_{B(z_i(t),2R_i)}(x)\|_{L^\infty([0,1]\times\mathbb{T}^2)}$,
\[
\sum_i m_i\log(R_i/e_i) \ \le\ \frac{C}{\kappa'}\left[D\int_0^1\!\int_{\mathbb{T}^2}|Db| + \sum_i R_i\int_{I_i}|z_i'-\bar b_i|\,dt\right]. \tag{1.1}
\]
Note first that if one sets $z_i'(t) := \bar b_i(t) = \fint_{B(z_i(t),2R_i)} b(t,x)\,dx$ (smooth ODE for fixed $R_i>0$), the slip term vanishes identically! However, **sheet-only rearrangements completely avoid large-ratio ($R_i/e_i \gg 1$) disk passages at controlled overlap $D$**:

**Proposition 1 (Boundary-flux obstruction for large-ratio disks on sheet stages).** *Suppose on an interval $I_i$ a velocity field $b$ satisfies $\int_{I_i}\|b(t,\cdot)-\bar b_i(t)\|_{L^\infty(B(z_i(t),2R_i))}\,dt \le \Delta_i$. Then the entry mass $m_i$ into $B(z_i(t),e_i)$ starting outside $B(z_i(a_i),R_i)$ satisfies*
\[
m_i \ \le\ \frac{2\pi e_i}{\kappa'}\left(\Delta_i + \int_{I_i}|z_i'(t)-\bar b_i(t)|\,dt\right). \tag{1.2}
\]
*Consequently, using $\sup_{u\in(0,1)} u\log(1/u) = e^{-1}$ for $u = e_i/R_i$,*
\[
m_i\log(R_i/e_i) \ \le\ \frac{2\pi}{\kappa'}\left[R_i\Delta_i\left(\frac{e_i}{R_i}\log\frac{R_i}{e_i}\right) + e^{-1}R_i\int_{I_i}|z_i'-\bar b_i|\,dt\right]. \tag{1.3}
\]

*Proof.* Every trajectory counted in $m_i$ starts at $t=a_i$ outside $B(z_i(a_i),R_i)\supset B(z_i(a_i),e_i)$ and enters $B(z_i(t),e_i)$ at some first hitting time $\tau\in(a_i,b_i]$. In moving coordinates $y = x - z_i(t)$, the inward normal flux of current volume across $\partial B(0,e_i)$ (length $2\pi e_i$) at speed $\le |b(t,z_i(t)+y)-z_i'(t)| \le \|b(t)-\bar b_i(t)\|_{L^\infty(B_{2R_i})} + |\bar b_i(t)-z_i'(t)|$ bounds the pushed-forward entry area $\kappa' m_i$, giving (1.2)–(1.3). $\square$

**Consequence on the standard $K$-stage alternating-shear Baker mixer ($B\asymp \log(1/\varepsilon)$, $\kappa'=1$):**
At dyadic stage $k\in\{1,\dots,K\}$ ($I^{(k)}=[\frac{k-1}{K},\frac{k}{K}]$), $b$ is a $2^k$-periodic sawtooth/step shear with total stage displacement $\Delta^{(k)} = 2^{-k}$:
1. **Large-ratio disks ($R_i/e_i = 2^m \gg 1$) fail:** If $R_i \ge 2^{-k}$, then $\Delta^{(k)} = 2^{-k} \le R_i$, so (1.3) with zero slip gives $m_i\log(R_i/e_i) \lesssim R_i^2 \cdot m(\log 2)2^{-m}$. Tiling $\mathbb{T}^2$ with $\asymp R_i^{-2}$ disks of overlap $D_0$ yields only $\lesssim D_0 m 2^{-m} \to 0$ exponentially in $m$! (And if $R_i \ll 2^{-k}$, at most a $R_i / 2^{-k}$ fraction of disks even meet a shear interface of spacing $2^{-k}$, again losing $m 2^{-m}$.) Thus **no bounded-overlap family of large-ratio disks ($R_i/e_i\gg 1$) can extract $\log(1/\varepsilon)$ on a sheet-only Baker mixer.**
2. **Dyadic $2:1$ disks ($R_i = 2^{-k}, e_i = 2^{-k-1}$, $\log(R_i/e_i)=\log 2$):**
   - In the Baker mixer, scale $2^{-k}$ crosses *only* during time $I^{(k)}$, so placing $4^k$ disks of radius $R_k=2^{-k}$ on $I^{(k)}$ gives **disjoint time supports** across $k$ and $D = O(1)$, matching $\sum m_i\log 2 \asymp K \lesssim B$!
   - By contrast, on an **instantaneous multiscale oblique shear** (where all scales $2^{-k}$ sit in strips $\{|x_2|\sim 2^{-k}\}$ around $\{x_2=0\}$ at the *same* time), the doubled disks $B(z_{k,\alpha}, 2\cdot 2^{-k})$ for all $k=1,\dots,K$ **all contain $\{x_2=0\}$ simultaneously**, forcing $D \ge K = \log_2(1/\varepsilon)$ right on the strain support $\{x_2=0\}$ and cancelling $\log(1/\varepsilon)$ in (1.1)!

---

## 2. Why vascular branching still costs $\Omega(\log(1/\varepsilon))$ to refill a conveyor belt

One might try to rescue a sublogarithmic conveyor-belt counterexample by feeding total fluid volume $A_{\mathrm{tot}}=\Omega(1)$ from macroscopic $O(1)$ reservoirs into $\{|x_2|<\varepsilon/2\}$ through a **dyadic branching vascular tree** (replacing straight fingers by $m_k$ channels at vertical distance $y\in[2^{-k-1},2^{-k}]$ from $\{x_2=0\}$). An elementary AM-GM argument rules this out at every dyadic level:

- At level $k\in\{1,\dots,K\}$ (strip $U_k$ of vertical height $\ell_k = 2^{-k-1}$), suppose $m_k\ge 1$ vertical channels of widths $\{w_{k,\alpha}\}_{\alpha=1}^{m_k}$ ($\sum_\alpha w_{k,\alpha}\le 1/2$) carry volumes $\{V_{k,\alpha}\}$ ($\sum_\alpha V_{k,\alpha} = A_{\mathrm{tot}}$).
- **Vertical shear cost across channel walls in $U_k$:** Channel $\alpha$ requires vertical fluid displacement $L_{k,\alpha} = V_{k,\alpha}/w_{k,\alpha}$ across two walls of length $\ell_k = 2^{-k-1}$. For balanced branching ($V_{k,\alpha}\asymp A_{\mathrm{tot}}/m_k$), Cauchy–Schwarz $\big(\sum_\alpha \frac{V_{k,\alpha}}{w_{k,\alpha}}\big)\big(\sum_\alpha w_{k,\alpha}\big) \ge \big(\sum_\alpha \sqrt{V_{k,\alpha}}\big)^2 \asymp m_k A_{\mathrm{tot}}$ gives
  \[
  \mathrm{Cost}_{k,\mathrm{vert}} \ \gtrsim\ 2^{-k} m_k A_{\mathrm{tot}}.
  \]
- **Horizontal redistribution cost at level $k$:** Spreading volume $A_{\mathrm{tot}}/m_k$ horizontally across spacing $1/m_k$ within height $2^{-k}$ requires horizontal displacement $\gtrsim \frac{A_{\mathrm{tot}}/m_k}{2^{-k}}$ over length $1/m_k$ for each of the $m_k$ branches:
  \[
  \mathrm{Cost}_{k,\mathrm{horiz}} \ \gtrsim\ m_k \cdot \frac{1}{m_k} \cdot \frac{A_{\mathrm{tot}}/m_k}{2^{-k}} \ =\ \frac{A_{\mathrm{tot}}}{2^{-k} m_k}.
  \]
- **Scale-by-scale AM-GM:** For *any* branching schedule $\{m_k\}_{k=1}^K$,
  \[
  \mathrm{Cost}_k \ \gtrsim\ A_{\mathrm{tot}}\!\left(2^{-k} m_k + \frac{1}{2^{-k} m_k}\right) \ \ge\ 2 A_{\mathrm{tot}},
  \qquad \sum_{k=1}^K \mathrm{Cost}_k \ \gtrsim\ A_{\mathrm{tot}}\log_2(1/\varepsilon).
  \]
Thus even an optimal fractal vascular refill pays $\Omega(\log(1/\varepsilon))$ in $L^1_t L^1_x$ gradient cost!

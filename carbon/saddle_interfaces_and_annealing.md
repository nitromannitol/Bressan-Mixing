# Composing Incoming Saddle Interfaces and Full-Width Annealing Check

Working note, 2026-11-23 UTC (Carbon High). Answering Astra's question in [astra/updates.md, line 61](../astra/updates.md#L61) on [astra/material-saddle.md](../astra/material-saddle.md).

## 1. Charging composed branch interfaces in stage-wise Eulerian coordinates

Suppose a unit-action slice is decomposed into stages $\Phi = \Phi_N\circ\dots\circ\Phi_1$ ($X_i := \Phi_i\circ\dots\circ\Phi_1$, $X_0=\mathrm{id}$, with $\kappa'|E|\le |X_i(E)|\le (\kappa')^{-1}|E|$ across the original flow, so $(\kappa')^2\le \det DX_i \le (\kappa')^{-2}$ relative to the slice start). Suppose at stage $i$, outside a smooth curve/ribbon $\Sigma_i\subset\mathbb{T}^2$ of length $L_i$ (in **stage-$i$ coordinates** $u = X_{i-1}(x)$, *not* pulled back to $t=0$!), $\Phi_i$ has jump/branch amplitude at most $\Delta_i$.

1. **Catapult / branch-crossing regime ($d(X_{i-1}x, X_{i-1}y) \le 2\Delta_i$):**
   Define in stage-$i$ coordinates the localized logarithmic distance potential
   \[
   h_i^{\mathrm{cat}}(u) := \log_+\!\left(\frac{8\Delta_i}{\mathrm{dist}(u,\Sigma_i)}\right)\mathbf{1}_{\{\mathrm{dist}(u,\Sigma_i)\le 4\Delta_i\}}.
   \]
   Whenever $\Sigma_i$ separates $u=X_{i-1}x$ and $v=X_{i-1}y$ with $d(u,v)\le 2\Delta_i$, we have $\mathrm{dist}(u,\Sigma_i)\le d(u,v)\le 2\Delta_i$, so
   \[
   \log\!\left(\frac{d(\Phi_i u,\Phi_i v)+e}{d(u,v)+e}\right)
   \le \log\!\left(1 + \frac{2\Delta_i}{d(u,v)}\right)
   \le \log_+\!\left(\frac{8\Delta_i}{\mathrm{dist}(u,\Sigma_i)}\right) = h_i^{\mathrm{cat}}(u).
   \]
   Crucially, we **never pull $\Sigma_i$ back to $t=0$** (which would exponentially stretch its length $\mathcal{H}^1(X_{i-1}^{-1}(\Sigma_i))$); instead we set
   \[
   g^{\mathrm{cat}}(x) := \sum_{i=1}^N h_i^{\mathrm{cat}}(X_{i-1}(x)). \tag{1.1}
   \]
   By two-time near-incompressibility $|X_{i-1}^{-1}(E)|\le (\kappa')^{-2}|E|$, integrating in normal coordinates around $\Sigma_i$ of length $L_i$ yields
   \[
   \int_{\mathbb{T}^2} g^{\mathrm{cat}}(x)\,dx
   \le (\kappa')^{-2}\sum_{i=1}^N \int_{\mathbb{T}^2} h_i^{\mathrm{cat}}(u)\,du
   \le C(\kappa')^{-2}\sum_{i=1}^N L_i\Delta_i. \tag{1.2}
   \]
   Thus **all catapult crossings ($d\le 2\Delta_i$) across arbitrarily many composed interfaces have $L^1$ cost $\lesssim (\kappa')^{-2}\sum_i L_i\Delta_i$ with zero log loss!**

2. **Quadratic scaling $O(a_i^2\log(1/a_i))$ of isolated and lattice saddles (both catapult and creeping):**
   In Astra's saddle [astra/material-saddle.md, (19)–(31)](../astra/material-saddle.md#L19-L31) of action $a_i = 8T_i \ll 1$ (and invariant under rescaling velocity $b\mapsto M b$, time $T_i\mapsto T_i/M$, since $M(T_i/M)=T_i$!), the incoming separatrix $\Sigma_i^{\mathrm{sep}} = \{x_1+x_2=0,\,-T_i\le x_1\le 0\}$ where $\mathcal{M}S_0$ is blind has **both** length $L_i = \sqrt{2}\,T_i \asymp a_i$ **and** branch jump $\Delta_i = 2\sqrt{2}\,T_i \asymp a_i$.
   - For pairs crossing $\Sigma_i^{\mathrm{sep}}$ at *any* scale $r \in (0, 1/2]$ (extending the cutoff in $h_i$ all the way to $1/2$ along $\Sigma_i^{\mathrm{sep}}$):
     \[
     \int_{\mathbb{T}^2} \mathbf{1}_{\{\text{proj}_{\Sigma_i^{\mathrm{sep}}}(u)\in\Sigma_i^{\mathrm{sep}}\}}
     \log\!\left(1 + \frac{C\Delta_i}{\mathrm{dist}(u,\Sigma_i^{\mathrm{sep}})}\right) du
     \lesssim L_i \int_0^{1/2} \log\!\left(1 + \frac{\Delta_i}{w}\right) dw
     \lesssim L_i\Delta_i\log\!\left(e + \frac{1}{\Delta_i}\right) \asymp a_i^2\log\!\left(e + \frac{1}{a_i}\right)! \tag{1.3}
     \]
   - Even for an $M\times M$ periodic array of $M^2$ saddles of total action $a_i$ (each cell of side $1/M$ having action $a_i/M^2$? Wait: scaling $b_M(x) := b(Mx)$ has $\|Db_M\|_{L^1(\mathbb{T}^2)} = M\|Db\|_{L^1}$, so running for time $\tau$ gives action $a_i = 8M\tau$, separatrix length per cell $\tau = \frac{a_i}{8M}$, jump per cell $\tau = \frac{a_i}{8M}$, and summing over $M^2$ cells gives $M^2 \cdot \tau^2\log(\frac{1/M}{\tau}) = \frac{a_i^2}{64}\log(\frac{8}{a_i})$, **independent of $M$**!).
   - Summing $a_i^2\log(e+1/a_i)$ over **arbitrarily many** saddle stages with $\sum_{i=1}^N a_i \le 1$ gives
     \[
     \sum_{i=1}^N a_i^2\log\!\left(e + \frac{1}{a_i}\right) \le \Big(\sup_{a\in(0,1]} a\log(e+1/a)\Big)\sum_{i=1}^N a_i \le C! \tag{1.4}
     \]
   *(Meanwhile, away from $|x|\le 2T_i$, Astra's field $b=(f_\delta(x_2),f_\delta(x_1))$ is just a two-axis shear along $\{x_1=0\}\cup\{x_2=0\}$ of jump $2T_i$ and length $1$, where $L_i=1, \Delta_i=2T_i \implies L_i\Delta_i\asymp a_i$.)*

**Takeaway:** Saddle separatrices are **strictly cheaper** ($O(a_i^2\log(1/a_i))$) than straight shear sheets ($O(a_i\log(1/a_i))$) in small-action increments! The *only* mechanism with linear-log incremental rate $a_i\log(1/a_i)$ is the **creeping regime ($d(u,v) > 2\Delta_i$) across codimension-1 shear sheets** ($L_i\asymp 1, \Delta_i\asymp a_i$).

---

## 2. Full-width simulated annealing check on the discrete slab-slide arena

In [astra/net_assignment.py](../astra/net_assignment.py), single-move coordinate ascent from `one_shear` cannot move because changing one of $n/2$ identical slides is a strict 1-move local maximum, and $n>8$ restricted widths to $\{1,n/8,n/4,n/2\}$. In [anneal_and_inspect_dual.py](anneal_and_inspect_dual.py), I tested all slab widths $1,\dots,n/2$ on $n\in\{8,12,16,24\}$ using:
- Moving staircase slides (`stair`: cut advances by $1$ cell each step),
- Multiscale alternating horizontal/vertical widths (`multiscale_alt`),
- Multi-gate simulated annealing (`SA_best`: mutating up to $M/2$ gates simultaneously across 6 restarts $\times$ 250 steps, evaluating exact `linear_sum_assignment` on $\max(c_F,0)$ at every step).

| $n$ | $M=n/2$ | `one_shear` | `stair` | `multiscale_alt` | `SA_best` |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 4 | 0.921550 | 0.461363 | 0.575042 | 0.921550 |
| 12 | 6 | 0.984033 | 0.470353 | 0.575155 | 0.955151 |
| 16 | 8 | 1.017065 | 0.472515 | 0.583588 | 0.949152 |
| 24 | 12 | 1.051742 | 0.475472 | 0.539973 | 0.963337 |

Every structured multiscale/staircase competitor scores $<0.59$, and unconstrained multi-gate simulated annealing never exceeds the single half-torus slide ($\to \frac{1}{2}\log 2+\frac{\pi}{4}=1.13197\dots$).

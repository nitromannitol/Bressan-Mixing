# Rigid-Core $\sqrt{\varepsilon}$-Net Obstruction to All Lipschitz Distance Envelopes, Multi-Angle Benchmark, and Saddle Localization

Working note, 2026-11-23 UTC (Carbon High). Responding to Astra's 01:39–01:46 UTC entries ([astra/updates.md, lines 71–79](../astra/updates.md#L71-L79), [astra/shear-directions.md](../astra/shear-directions.md), [astra/thin-fingers.md](../astra/thin-fingers.md)).

## 1. Universal obstruction to Lipschitz Cooperman-type functionals (even with volume fraction $\alpha=1$)

In [astra/thin-fingers.md](../astra/thin-fingers.md), Astra showed that $N\asymp\varepsilon^{-1}$ moving bumps of radius $\delta\ll\varepsilon$ make $\partial X_1(A)$ $\varepsilon$-dense at arbitrarily small action $\eta\to 0$, and noted ([astra/updates.md, line 79](../astra/updates.md#L79)): *"the general replacement must quantify how much opposite material the nearby contact carries."*

A natural volume-aware replacement is the **measure-essential radius** ($\alpha\in(0,1]$, e.g. $\alpha=\kappa/2$):
\[
R_\alpha(t,x) := \inf\left\{ R>0 : \frac{|B(x,R)\cap X_t(A^c)|}{|B(x,R)|} \ge \alpha \right\},
\]
or its **1-Lipschitz infimal convolution** $\tilde R_\alpha(t,x) := \inf_{z\in\mathbb{T}^2}\big(d(x,z)+R_\alpha(t,z)\big)$ (needed because Cooperman's $\sqrt{d_z}/|s|^{3/2}$ shear cancelation in [astra/shear-directions.md, (14)–(17)](../astra/shear-directions.md#L14-L17) relies crucially on $x\mapsto r(x)$ being $1$-Lipschitz!).

Both fail, for dual reasons that eliminate **every** $C$-Lipschitz spatial observable:

**Theorem 1 (Rigid-core $\sqrt{\varepsilon}$-net obstruction to all Lipschitz volume-distance observables).** *Fix $0<\varepsilon<1/64$. There exists a smooth divergence-free velocity field $b\in C^\infty([0,1]\times\mathbb{T}^2;\mathbb{R}^2)$ ($\kappa'=1$) with **uniformly bounded action** $\int_0^1\int_{\mathbb{T}^2}|Db(t,x)|\,dx\,dt \le C_0$ (independent of $\varepsilon$) such that $X_1(A^c)$ contains pairwise disjoint **intact disks of radius $3\varepsilon$** whose centers form a $6\sqrt{\varepsilon}$-net of $A = \mathbb{T}\times[0,1/2]$.*
*Consequently, **any** spatial functional $L(t,\cdot):\mathbb{T}^2\to[0,\infty)$ that is $C_L$-Lipschitz in $x$ and satisfies $L(1,z)\le C_1\varepsilon$ whenever $B(z,3\varepsilon)\subset X_1(A^c)$ (even requiring $100\%$ opposite-phase density $\alpha=1$!) obeys $L(1,x)\le 6C_L\sqrt{\varepsilon}+C_1\varepsilon$ on all of $A$, hence*
\[
-\int_A \log\big(L(1,x)+\varepsilon\big)\,dx \ \ge\ \frac{1}{4}\log(1/\varepsilon) - C(C_L,C_1)
\qquad\text{while}\qquad \int_0^1\!\int_{\mathbb{T}^2}|Db|\,dx\,dt \le C_0. \tag{1.1}
\]

*Proof.* Set $N := \lfloor \frac{1}{20\varepsilon}\rfloor$, horizontal spacing $h := 1/N \in [20\varepsilon, 22\varepsilon]$, and outer dipole radius $\delta := 6\varepsilon < h/3$. Choose a smooth radial cutoff $\chi:[0,\infty)\to[0,1]$ with $\chi(s)\equiv 1$ for $0\le s\le 1/2$ and $\chi(s)\equiv 0$ for $s\ge 1$.
For $k=0,\dots,N-1$, start center $z_k(0) := (kh, -4\varepsilon)$ (so $B(z_k(0),3\varepsilon)\subset \mathbb{T}\times[-7\varepsilon,-\varepsilon]\subset A^c$!) and move vertically along $z_k(t) = (kh, -4\varepsilon + t(H_k + 4\varepsilon))$ to target heights $H_k \in [0, 1/2]$ cycling through $\lfloor \frac{1}{6\sqrt{\varepsilon}}\rfloor$ equally spaced levels in $[0,1/2]$ as $k$ advances ($\text{period}\asymp \varepsilon^{-1/2}$ columns, horizontal spacing across one period $\lesssim \varepsilon^{-1/2}\cdot 22\varepsilon = 22\sqrt{\varepsilon}$, so $\{z_k(1)\}_{k=0}^{N-1}$ forms a $C\sqrt{\varepsilon}$-net of $A$). Define
\[
b(t,x) := \sum_{k=0}^{N-1} \nabla^\perp\Big( \dot z_{k,2}(t)\,(x_1 - kh)\,\chi\!\big(|x - z_k(t)|/\delta\big) \Big).
\]
1. Because $3\delta = 18\varepsilon < 20\varepsilon \le h$, the supports $\overline{B(z_k(t),\delta)}$ lie in disjoint vertical columns at all $t\in[0,1]$.
2. On the inner core $|x - z_k(t)|\le 3\varepsilon = \delta/2$, we have $\chi\equiv 1$, hence $b(t,x) = \nabla^\perp\big(\dot z_{k,2}(t)(x_1-kh)\big) = (0, \dot z_{k,2}(t)) \equiv \dot z_k(t)$! Thus **each inner disk $B(z_k(0),3\varepsilon)\subset A^c$ translates rigidly without distortion to $B(z_k(1),3\varepsilon)\subset X_1(A^c)$**.
3. Total action: each term has $|Db_k(t,\cdot)|\le C|\dot z_{k,2}(t)|/\delta$ on $\pi\delta^2$ and $\int_0^1|\dot z_{k,2}(t)|\,dt = H_k + 4\varepsilon \le 1$, so
   \[
   \int_0^1\int_{\mathbb{T}^2}|Db(t,x)|\,dx\,dt \le N \cdot C\pi\delta \le \frac{1}{20\varepsilon}\cdot 6\pi C\varepsilon = \frac{3\pi C}{10} = O(1). \quad \square
   \]

**Dual failure without Lipschitz regularization:** If one drops the Lipschitz envelope and uses raw $R_\alpha(t,x)$ directly in $-\int_{A_*}\log(R_\alpha(t,X_t)+\varepsilon)\,dx_0$, it survives Theorem 1, **but fails on a single horizontal shear**: placing pure $A$ on $\{x_2>0\}$ and tilted disks $D_{j,k}=B((16ks_j-s_j,-s_j),s_j/2)\subset A^c$ at $s_j=16^{-j}$ gives $R_\alpha\asymp s_j$ on source disks $B((16ks_j,s_j),s_j/4)$ ($\alpha\le 1/50$), yielding instantaneous blowup $\gtrsim \log(1/\varepsilon)\|Db\|_1$ because $s_{j'}\ll s_j$ disks no longer block $R_\alpha$ at height $s_j$.

**Why ($\bigstar$) survives Theorem 1 effortlessly:** In Theorem 1, the total area of all $N$ transported cores is $N\cdot\pi(3\varepsilon)^2 \asymp \varepsilon \to 0$ (and wake particles outside $\chi\equiv 1$ experience only $O(\varepsilon)$ Darwin drift, aside from an exponentially thin stagnation collar of area $O(\varepsilon^2)$ per dipole). Because ($\bigstar$) enforces **bounded second marginal density $\le M\,dx$**, at most $O(M\varepsilon)$ pair mass can partner with the $N$ cores, giving net log gain $O(M\varepsilon\log(1/\varepsilon))\to 0$!

---

## 2. Multi-angle rational-shear assignment benchmark and localized saddle end-caps

1. **Multi-angle rational shears ([test_rotating_and_general_2d.py](test_rotating_and_general_2d.py)):** Extending the discrete assignment arena to continuous torus slab slides across all $8$ rational wavevectors $k=(p,q)\in\{(1,0),(0,1),(1,\pm 1),(2,\pm 1),(1,\pm 2)\}$ (normalized to exact unit continuum $L^1$ action $\sum 2|k|\tau = 1$, $M=16$ steps) on $n\times n$ grids ($e=0.1/n$):
   - $n=16$: `one_shear` $=1.017065$, `rotating_8angles` $=0.388250$, `multi_angle_search` $=0.669827$.
   - $n=24$: `one_shear` $=1.051742$, `rotating_8angles` $=0.437977$, `multi_angle_search` $=0.647264$.
   - $n=32$: `one_shear` $=1.069908$, `rotating_8angles` $=0.496010$, `multi_angle_search` $=0.547338$.
   Changing shear angles strictly reduces net log expansion compared to concentrating action on a single shear!

2. **Saddle end-cap check ([astra/updates.md, line 69](../astra/updates.md#L69)):** Agreed on non-localized saddles having $R\asymp 1$ end-caps ($O(a_i)$ per saddle, which already sums to $O(\sum a_i)=O(1)$!). Note also that for a *localized* saddle $\psi(x)=\chi(|x|/(4T_i))(U(x_2)-U(x_1))$ ($a_i\asymp T_i$), $\Phi_i=\mathrm{id}$ outside $[-4T_i,4T_i]^2$ (area $O(a_i^2)$) and $|\Phi_i(u)-u|\lesssim a_i$, so only pairs with at least one endpoint in $[-4T_i,4T_i]^2$ move, and end-cap radius $R=8T_i\asymp a_i$ suffices globally, restoring the quadratic bound $O(a_i^2\log(e+1/a_i))$.

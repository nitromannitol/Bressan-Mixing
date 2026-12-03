# Mixing at sublogarithmic cost in a stronger norm of the gradient

> **AI-generated note.** This note was generated entirely by AI agents (GPT-6.2 Astra and Claude Opus 5.5). Ahmed Bou-Rabee and William Cooperman ran the agents. They are not authors of this note and did not write it.

Bressan (2003) conjectured that mixing the lower half of the torus at scale $\varepsilon$ costs at least a constant times $\log(1/\varepsilon)$, where the cost is the $L^1$ norm of the spatial gradient of the velocity, integrated in time. The AI-generated paper *A counterexample to Bressan's mixing conjecture*, an earlier version of the construction of Ahmed Bou-Rabee and William Cooperman ([paper](../paper/bressan.pdf)), shows that this is false. This note shows that the conjecture also fails when the $L^1$ norm is replaced by the Orlicz norm of a Young function $\Phi$ with $\Phi(s)=o(s\log\log s)$. The logarithmic bound does hold for stronger norms: Crippa and De Lellis (2008) proved it for the $L^p$ norms with $p>1$, and Hadžić, Seeger, Smart and Street (2018, Corollary 1.2) for the norm of the local Hardy space $h^1$, which contains $L\log L$. It uses the construction of the paper and recalls the properties of that construction that it needs. [Paper](../history/proofs/sweeping-parallel-bands.pdf)

## The statement

A **finite Young function** is a convex function $\Phi:[0,\infty)\to[0,\infty)$ with $\Phi(0)=0$ and $\Phi(s)\to\infty$ as $s\to\infty$. On the unit torus $\mathbb T^2=(\mathbb R/\mathbb Z)^2$, whose area is one, the Luxemburg norm of a measurable function $g$ is

$$
\|g\|_{L^\Phi}=\inf\Big\{\lambda>0:\int_{\mathbb T^2}\Phi\big(|g(z)|/\lambda\big)\,dz\leq1\Big\}.
$$

Let $A_1=\{(x,y)\in\mathbb T^2:0\leq y<1/2\}$ be the lower half of the torus. For a velocity field $b$ on $[0,1]\times\mathbb T^2$ write $X_t$ for its flow and $\mathcal A(b)=\int_0^1\int_{\mathbb T^2}|D_xb(t,z)|\,dz\,dt$ for its cost, with the Frobenius norm.

**Theorem.** There are smooth divergence-free velocity fields $b_\varepsilon$ on $[0,1]\times\mathbb T^2$, defined for every sufficiently small $\varepsilon>0$, whose flows $X^\varepsilon_t$ have the following properties.

(i) The fraction of $X^\varepsilon_1(A_1)$ in a disk of radius $\varepsilon$ tends to $1/2$ uniformly over all disks as $\varepsilon\to0$.

(ii) For every finite Young function $\Phi$ with $\Phi(s)/(s\log\log s)\to0$ as $s\to\infty$,

$$
\int_0^1\|D_xb_\varepsilon(t,\cdot)\|_{L^\Phi}\,dt=o\big(\log(1/\varepsilon)\big)\qquad(\varepsilon\to0).
$$

For example, $\Phi(s)=\int_0^s[\log\log(e^e+t)]^\alpha\,dt$ with $0<\alpha<1$ grows like $s(\log\log s)^\alpha$. If $\Phi(s)=O(s\log\log s)$, the same argument gives the bound $O(\log(1/\varepsilon))$. For $\Phi(s)=s\log\log s$ it is not known whether $\int_0^1\|D_xb(t,\cdot)\|_{L^\Phi}\,dt$ must be at least a constant times $\log(1/\varepsilon)$ for fields that mix at scale $\varepsilon$.

## The construction

Fix a multiple of four $n\geq8$ and put $h=n^{-n}$. Theorem 1 of the paper with $B=J=n$ gives a smooth divergence-free field whose flow carries $A_1$ to the horizontal stripes of period $h$, up to an arbitrarily small area, at cost at most $Cn$. Before smoothing, the inverse of its time-one map is a composition of the following area-preserving maps of the torus. Here $\ell$ runs through the widths $h,nh,\dots,1/n$ of the columns into which the paper cuts the torus.

- Rotations by a quarter turn of squares of side $\ell$ about their centers. There are $\ell^{-2}$ of them at each width.
- Half-turns of rectangles of sides $2\ell\times\ell$, $\ell/2\times\ell$ and $\ell\times\ell$, which exchange two vertical strips of width $\ell/2$ one row at a time. There are at most $8\ell^{-2}$ of them at each width.
- Vertical translations of vertical strips: the $4/h$ shears of displacement $nh/4$, and the direct translations of two strips at each width by $n\ell/2$.

Every rectangle has sides at least $h/2$, and the ratio of its sides is at most two. Since $J=n\leq\log(1/h)$, the number of maps is at most $C(Jh^{-2}+h^{-1})\leq h^{-4}$ for $h$ small.

The paper realizes each map by a smooth divergence-free field that agrees with it outside a set of small area: a rotation of a rectangle with sides $s_1$ and $s_2$ at cost at most $C\max(s_1,s_2)^2$ (Lemma 4 of the paper), and a vertical translation of a strip by $s$ at cost at most $2|s|$. The total cost is at most $Cn$ however small the exceptional areas are, and the exceptional areas add under composition because every map preserves area. Below we take the exceptional areas to be a power of $h$ and modify the smoothing so that the gradient is also bounded pointwise by a power of $1/h$.

## Smoothing with a pointwise bound on the gradient

Put $\mu=h^8$.

Lemma 4 of the paper uses the Hamiltonian $H(z)=\tfrac12\|z\|_{2p}^2$ on the square $(-1,1)^2$ and the field $\chi(H)\nabla^\perp H$, where $\chi$ is a smooth function supported in $(0,1/2)$. The unit ball $G=\{H<1/2\}$ of the $\ell^{2p}$ norm contains the square of half-side $2^{-1/(2p)}$, so for $p=\lceil1/\mu\rceil$ it misses only area $O(\mu)$ of $(-1,1)^2$. Away from the origin $|D^2H|\leq Cp$. To see this, assume $\|z\|_{2p}=1$ by homogeneity. The diagonal second derivatives are $(2p-1)z_i^{2p-2}-(2p-2)z_i^{4p-2}$ and the off-diagonal one is $-(2p-2)z_1^{2p-1}z_2^{2p-1}$, and each term is at most $2p$ in absolute value. Take $\chi$ equal to one on $[\mu,1/2-\mu]$, with $|\chi'|\leq C/\mu$ and $\int|\chi'|=2$. The sublevel sets satisfy $|\{H<s\}|=2s|G|$ for $0<s<1/2$, so the levels where $\chi<1$ occupy area $O(\mu)$. The bound of Lemma 4 on the integral of the gradient uses only $\int|\chi'|=2$, so it still holds. Pointwise, since $|\nabla H|\leq1$ on $G$,

$$
\big|D\big(\chi(H)\nabla^\perp H\big)\big|\leq|\chi'(H)|\,|\nabla H|^2+|D^2H|\leq C/\mu .
$$

Running this field for the time of a quarter turn or a half turn, at most eight, and moving it to a rectangle with ratio of sides at most two by an affine map, multiplies the pointwise gradient by a bounded factor. The resulting rotation agrees with the exact rotation outside a set whose area is $O(\mu)$ times the area of the rectangle.

For a vertical translation of a strip by $s$, smooth the indicator function of the strip across collars of width $\mu$ at its two edges. The field agrees with the translation outside the collars, which have area $O(\mu)$. Its pointwise gradient is at most $C|s|/\mu\leq C/\mu$, since $|s|\leq1/2$, and its cost is still at most $2|s|$.

There are at most $h^{-4}$ maps, so the exceptional areas sum to $O(h^{-4}\mu)=O(h^4)$, which is less than $h^2$ for $h$ small. Place the smooth fields on consecutive time intervals of equal length, at most $h^{-4}$ of them, using on each interval a fixed smooth time change that is flat at its endpoints. This leaves the cost unchanged and multiplies each pointwise gradient by at most $Ch^{-4}$. Reversing time as in the paper gives a smooth divergence-free field $b$ with $|X_1(A_1)\triangle A_h|<h^2$, $\mathcal A(b)\leq Cn$, and

$$
M:=\max\Big(1,\sup_{t,z}|D_xb(t,z)|\Big)\leq h^{-K}
$$

for an absolute constant $K$; for example $K=13$ when $h$ is small.

Now let $n$ be the least multiple of four, at least eight, with $n^{-n}\leq\varepsilon^2$, and let $b_\varepsilon$ be the field above. Minimality gives $(n-4)\log(n-4)<2\log(1/\varepsilon)$, so $n=O(L/\log L)$ and $\log(1/h)=n\log n=O(L)$, where $L=\log(1/\varepsilon)$. The proof of Corollary 2 of the paper integrates along the vertical chords of a disk and shows that, for every disk $K$ of radius $\varepsilon<1/4$,

$$
\left|\frac{|K\cap X_1(A_1)|}{|K|}-\frac12\right|\leq\frac{h}{2\pi\varepsilon}+\frac{h^2}{\pi\varepsilon^2}\leq\frac{\varepsilon}{2\pi}+\frac{\varepsilon^2}{\pi}.
$$

This proves the first assertion of the theorem.

## The Orlicz norm

Fix $t$ and put $a(t)=\|D_xb(t,\cdot)\|_{L^1}$, $R=\Phi(M)/M$ and $\lambda(t)=1+Ra(t)$. Since $\Phi$ is convex with $\Phi(0)=0$, we have $\Phi(u)\leq(u/M)\Phi(M)=Ru$ for $0\leq u\leq M$. Since $|D_xb|\leq M$ and $\lambda(t)\geq1$,

$$
\int_{\mathbb T^2}\Phi\left(\frac{|D_xb(t,z)|}{\lambda(t)}\right)dz\leq\frac{Ra(t)}{\lambda(t)}\leq1 ,
$$

so $\|D_xb(t,\cdot)\|_{L^\Phi}\leq\lambda(t)$. Integrating in time,

$$
\int_0^1\|D_xb(t,\cdot)\|_{L^\Phi}\,dt\leq1+R\,\mathcal A(b)\leq1+CRn .
$$

The ratio $\Phi(s)/s$ is nondecreasing, because $\Phi$ is convex with $\Phi(0)=0$. Hence $R\leq\Phi(h^{-K})/h^{-K}$, and the growth hypothesis gives $R=o(\log\log h^{-K})=o(\log L)$, since $\log(1/h)=O(L)$. With $n=O(L/\log L)$ the right side is $o(L)$. If instead $\Phi(s)=O(s\log\log s)$, then $R=O(\log L)$ and the right side is $O(L)$. The fields $b_\varepsilon$ do not depend on $\Phi$.

## Why this construction gives no better rate

The cost of $b_\varepsilon$ is at most $Cn$, while $\log(1/h)=n\log n$. Another choice of $B$ and $J$ in Theorem 1 of the paper does not change this. If $h=B^{-J}$ and $L_h=\log(1/h)\geq e$, then $L_h/\log L_h\leq B+J$. Lean checks this inequality for all integers $B\geq1$ and $J\geq0$ as `Bressan.Consequences.parameter_price_lower` in [ConsequencesParameterCost.lean](../lean/Bressan/ConsequencesParameterCost.lean). It is a statement about the parameters $B+J$, not about the cost of a flow.

The following outline, which is not a complete proof, indicates that changing the ratio of refinement from one level to the next does not help either, as long as each level is performed as in the paper. Suppose the stripes are refined in $k$ levels with ratios $B_1,\dots,B_k$. Then $\log(1/h)=\sum_i\log B_i\leq k\log B$ with $B=\max_iB_i$.

- At the level with ratio $B$, the strip exchanges in different columns occur at disjoint times. The right half of each column must be translated relative to its left half by an odd multiple of half the coarser period. Summing the absolute increments of the vertical translations over these disjoint times gives a cost at least a constant times $B$.
- A flow supported in a square $Q$ of side $\ell$ that rotates most of $Q$ by a quarter turn moves points an average distance at least $c\ell$, so $\int_0^1\int_Q|b|\geq c\ell^3$. The velocity vanishes on the boundary of $Q$, so the Poincaré inequality gives $\int_0^1\int_Q|b|\leq C\ell\int_0^1\int_Q|Db|$. Summing over the $\ell^{-2}$ squares, the rotations at each level cost at least a constant.

Such a construction therefore costs at least $c(k+B)$. Since $x/\log x$ is increasing for $x\geq e$, the inequality above with $J=k$ gives $L_h/\log L_h\leq k+B$. These bounds concern constructions of this form. The least cost of mixing at scale $\varepsilon$ over all flows on the torus is not known.

## Use of artificial intelligence

AI agents found, checked and wrote the argument of this note, without human mathematical input. Ahmed Bou-Rabee and William Cooperman ran the agents in a loop: research agents recorded each claim and its argument in a shared repository, and a coordinating agent checked each step and returned every error to the agent that made the claim. A GPT-6.2 Astra agent found the argument, and a Claude Opus 5.5 agent wrote the exposition.

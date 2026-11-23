# Progress on the finite-time mixing conjecture

## 23 November 2026 — A fixed error allowance can be exhausted before a cheap deformation

Write $E_0=\{0<y<1/2\}$ on the unit flat torus and define

$$
P_\delta(E,\rho)=\inf\left\{P(F):\int_{E\triangle F}\rho\le\delta\right\}.
$$

The disk test in the perimeter manuscript gives $P_\delta(E_1,\rho_1)\ge 3\kappa/(4\varepsilon)$ when $\delta\le\lambda\kappa/4$. The following example concerns propagation of this quantity on a subinterval. It uses area-preserving flows, so we omit $\rho=1$ from the notation. [Perimeter manuscript, section 1](../../proofs/approximating-the-colors-by-sets-of-finite-perimeter.tex)

Fix $0<\delta<1/32$. For all sufficiently large integers $N$, there is a smooth incompressible motion starting at $E_0$, with two successive colorings $E^-$ and $E^+$, such that

$$
P_\delta(E^-)\le 2,\qquad
P_\delta(E^+)\ge cN^{1/3},\qquad
\int_{E^-\,\text{to}\,E^+}\!\int |\nabla b|\le C N^{-1/3}.
$$

The band $E_0$ agrees with $E^-$ to within $\delta-\sigma$, where any slack $0\le\sigma\le cN^{-2/3}$ can be prescribed with a fixed sufficiently small $c$. It is optimal up to an additive $8\delta$: calibrate with a vertical field of norm at most one, equal to $-e_2$ near the lower boundary and $e_2$ near the upper boundary of $E^-$, whose divergence has norm at most eight. Its flux across the two graphs is two, and changing the set by area at most $\delta$ changes the flux by at most $8\delta$.

**The motion.** Take $f(u)=\sin(2\pi u)$, $m=\int_0^1|f|$, a smooth periodic primitive $G$ of $f$, and a fixed smooth cutoff $\eta$ equal to one on $[-1,1]$ and supported in $(-2,2)$. For a boundary at $y=y_*$ and amplitude $h>0$, use the stream function

$$
\psi_{h,y_*}(x,y)=\frac{h}{N}G(Nx)\,\eta\!\left(\frac{y-y_*}{h}\right),
$$

in the local height coordinate and extend by zero. With velocity $(-\partial_y\psi,\partial_x\psi)$, the line $y=y_*$ moves to $y=y_*+th f(Nx)$ for $0\le t\le1$ since it stays in the region where $\eta=1$. Use amplitude $a=(\delta-\sigma)/m$ at $y_*=0$ to prepare $E^-$. Its bottom boundary is $y=a f(Nx)$ and its top boundary is flat. Next use amplitude $s=N^{-2/3}$ at $y_*=1/2$, with $0\le\sigma\le ms/2$. The supports in height are disjoint and $E^+$ has a top boundary $y=1/2+s f(Nx)$. The two stages can be fitted into $[0,1]$ using smooth nonnegative time cutoffs of integral one on their respective subintervals. For the second stage, the $xx$, $xy$ and $yy$ derivatives of $\psi$ have respective size at most $C sN$, $C$ and $C/(Ns)$ on a strip of width $4s$. Its action is therefore at most $C(s^2N+s+1/N)$. The image of the old comparison band is still admissible and differs from it by area $ms$.

**Lower bound for every new comparison set.** Let $e=\mathbf 1_{E^+}$, $p(y)=\int_0^1 e(x,y)\,dx$. The function $e(\cdot,y)$ has period $1/N$. At each height the majority color is the color of $E_0$, by the symmetric distribution of $f$. Thus

$$
\int_0^1\min(p(y),1-p(y))\,dy=|E^+\triangle E_0|=m(a+s).
$$

The periodic primitive in $x$ of $e(x,y)-p(y)$ obtained by integrating from $0$ has absolute value at most $1/N$. For any $F$ of finite perimeter, integration by parts on almost every horizontal slice and the BV slicing identity give

$$
\left|\int_{\mathbb T^2}(e-p)\mathbf 1_F\right|
\le N^{-1}|D_x\mathbf 1_F|(\mathbb T^2)\le N^{-1}P(F).
$$

Using $p+(1-2p)\mathbf 1_F\ge\min(p,1-p)$ gives the explicit inequality

$$
|E^+\triangle F|\ge \delta-\sigma+ms-\frac{2P(F)}{N}.
$$

Consequently $P(F)\ge N(ms-\sigma)/2\ge mN^{1/3}/4$ for every admissible $F$ at the end of the second stage. In particular, the increase of $\log(1+P_\delta)$ on that stage is unbounded while its action tends to zero. This rules out a uniform Grönwall estimate on arbitrary subintervals for this hard constraint, even with a fixed additive constant. The prepared lower boundary consumed almost all the allowance through its unresolved oscillations. The second stage added an error of order $s$ at horizontal period $1/N$, and recovering even that much error from either boundary requires order $Ns$ perimeter. The preparation action is outside the displayed small-action interval. Both endpoints have fixed-size monochromatic disks, so an estimate from the initial band over the whole history remains open.

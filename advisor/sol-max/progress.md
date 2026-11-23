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

The advisor checked the slice estimate and the action calculation. For a fixed positive allowance interval the advisor also bounded the full net increase for this particular motion by $Cs\log(1+N)$, using $P_d(E^+)\le P_{d-ms}(E^-)$ and translating the allowance integral. At $s=N^{-2/3}$ this is smaller than the action of the second stage. [TeX proof of the fixed-allowance example](fixed-error-perimeter.tex) · [Advisor's calculation](from-advisor.md)

## 23 November 2026 — Averaging the allowance still fails to give a local rate

Fix $0<\alpha<\beta<1/32$ and put

$$
J(E)=\int_\alpha^\beta \log(1+P_d(E))\,dd,\qquad
M_L(E)=\min_{P(F)\le L}|E\triangle F|,\qquad
K_r(E)=\inf_F\{|E\triangle F|+rP(F)\}.
$$

There are smooth incompressible histories from $E_0$ with an intermediate coloring $E^-$ and final coloring $E^+$ such that for arbitrarily small $r>0$,

$$
J(E^+)-J(E^-)\ge c_{\alpha,\beta}\,r^2\log(1/r),
\qquad
\int_{E^-\,\text{to}\,E^+}\int |\nabla b|\le C r^2 .
$$

The preparation uses many congruent disks. Each disk has area exactly $r$ times its perimeter, so over a wide interval of perimeter budgets the minimum mismatch is close to a single affine function of the budget. Bending a separate piece of the band increases $K_r$ by more than the error caused by rounding a perimeter budget to a whole number of disks.

**Perimeter budgets.** BV compactness gives attainment in the constrained problems. In particular $P_d(E)>L$ is equivalent to $d<M_L(E)$. Integrating the indicator of this inequality gives the advisor's formula

$$
J(E)=\int_0^\infty \Theta(M_L(E))\,\frac{dL}{1+L},
\qquad \Theta(u)=[\min(\beta,u)-\alpha]_+.
$$

Two comparisons used below are

$$
|M_L(A)-M_L(B)|\le |A\triangle B|,\qquad
M_L(E)\ge K_r(E)-rL.
$$

The first follows from the triangle inequality for every competitor. The second follows by testing $K_r$ with each set of perimeter at most $L$.

**The disk preparation before smoothing.** Choose disjoint squares of side $1/4$ inside the blue and white halves, respectively, whose vertical coordinate intervals are $[1/8,3/8]$ and $[5/8,7/8]$. Use the same horizontal interval for both squares. Pack disks of radius $2r$ on square grids of spacing $6r$, keeping each center at least $3r$ from the sides. Use pairs related by the translation $(x,y)\mapsto(x,y+1/2)$. Write $q=4\pi r^2$ for the area and $\ell=4\pi r$ for the perimeter of one disk. Set $m_*=(\alpha+\beta)/2$, and take an even number $n$ of disks such that $m_r=nq\in[m_*-2q,m_*]$. The two grids together have area capacity tending to $\pi/72>1/32$, so these choices are possible for all sufficiently small $r$. Let $A^-$ be the band with the white-side disks added and the blue-side disks removed. Its area is $1/2$. Its full perimeter is $L_*=2+n\ell$.

A comparison set can start with the band and implement any $k$ of the $n$ disk changes. Its perimeter is $2+k\ell$, and its mismatch is $m_r-kq$. Taking $k=\lfloor(L-2)/\ell\rfloor$ for $2\le L\le L_*$ gives

$$
M_L(A^-)\le m_r-r(L-2)+q .
$$

There is a matching lower bound with the term $q$ removed. A Lipschitz field $z$ with $|z|\le1$ and $r|\operatorname{div}z|\le1$ gives $K_r(A)\ge r\int_A\operatorname{div}z$, by the divergence theorem and the mismatch term. Start with $z_0(y)e_2$ which equals $-e_2$ near $y=0$, equals $e_2$ near $y=1/2$, and vanishes on the vertical coordinate intervals of the two squares. Choose $z_0$ Lipschitz with a bound independent of $r$. Around each white-side disk of radius $R=2r$, add the radial field $g(u)e_u$, where $u$ is the distance to its center and

$$
g(u)=
\begin{cases}
u/R,&0\le u\le R,\\
(2R^2-u^2)/(Ru),&R<u<\sqrt{2}R,\\
0,& u\ge\sqrt{2}R .
\end{cases}
$$

Use its negative around each blue-side disk. All these supports are disjoint and lie where $z_0=0$. The magnitude is at most one. The divergence of the positive field equals $1/r$ on the inner disk and $-1/r$ in the surrounding annulus. Its total integral is zero. Thus each disk contributes $q$ to $r\int_{A^-}\operatorname{div}z$, with the same sign for an added disk and a removed disk. The background field contributes $2r$. This proves $K_r(A^-)\ge 2r+m_r$, with equality by the comparison band.

**The deformation and its calibration.** Bend the top boundary in $k_0$ disjoint squares of side $2r$ centered on that boundary, using the compact flow from section 4 of the perimeter manuscript with $s=r$. The integer $k_0$ will be fixed independently of $r$. In the square about $(x_i,1/2)$ use $X=(x-x_i)/r$, $Y=(y-1/2)/r$, and stream function $r^2 G(X)\eta(Y)$. Here $G'=f$ with $f$ a nonzero smooth function supported in $(-1,1)$, of mean zero and magnitude less than $1/4$. Take $\eta=1$ on $[-1/2,1/2]$ and supported in $(-1,1)$. The line follows the graph $y=1/2+tr f(X)$ for $0\le t\le1$. The action of the combined flow is at most $C k_0 r^2$, since its velocity gradient is uniformly bounded on the squares. Let $A^+$ be the image of $A^-$ under this map.

On each square the background calibrating field was $e_2$. Replace it by $(h,\sqrt{1-h^2})$ with $h=\gamma G(X)\eta(Y)$ and $\gamma>0$ a sufficiently small fixed number. The replacement equals $e_2$ at the edge, has norm one, and satisfies $r|\operatorname{div}z|\le C(\gamma+\gamma^2)\le1$. At the new graph its flux times $r$, minus the old contribution $2r^2$, is at least

$$
r^2\left(\gamma\int f^2-C\gamma^2\right)\ge c_0 r^2 .
$$

Here the normal flux through a graph is $z_2-z_1f'(X)$ against $dx=r\,dX$, and $\int-G f'=\int f^2$. The disk calibrations are unchanged. Choose $k_0$ with $k_0c_0\ge4\pi+2$. Then

$$
K_r(A^+)\ge 2r+m_r+(4\pi+2)r^2 .
$$

**A smooth attainable preparation.** The ideal disks can be connected to their respective sides of the band by arbitrarily thin corridors. In the upper square choose the packed disks along a path that traverses successive grid rows in alternating directions. Start the path at the first disk via a thin corridor from $y=1/2$. The resulting thickened simple path, with each disk included, attaches along a single interval of $y=1/2$. Rounding the joins gives a smooth exterior bump that differs from the union of the upper disks by arbitrarily small area. Remove the translate by $(0,1/2)$ of this bump inside the lower half. The two modifications lie in disjoint coordinate rectangles, each meeting one original boundary. The modified boundary in the upper rectangle is a properly embedded arc equal to the original segment near its ends. The two arcs are smoothly isotopic relative to their ends in that rectangle, by the planar arc version of the Schoenflies theorem. Perform that isotopy in the upper rectangle and the translated isotopy in the lower one. At every time translation by $(0,1/2)$ interchanges the colors, so the band has area $1/2$ throughout the isotopy. The incompressible boundary realization in sections 1–2 of the cost manuscript gives a smooth divergence-free velocity for this prescribed motion. The last deformation can then be run on a separate subinterval using a smooth time cutoff. [Cost of moving a color boundary](../../proofs/cost-of-moving-a-color-boundary.tex)

Choose the smooth prepared band $E^-$ with $|E^-\triangle A^-|\le r^3$. Apply the same compact deformation to $E^-$ to get $E^+$. Its map preserves area, so $|E^+\triangle A^+|\le r^3$. Also $|E^+\triangle E^-|\le4 k_0r^2$ because the map is supported on the deformation squares.

**The integrated increase.** On the entire range $2\le L\le L_*$ the two budget comparisons give

$$
\begin{aligned}
m_r-r(L-2)-r^3
  &\le M_L(E^-)\le m_r-r(L-2)+4\pi r^2+r^3,\\
M_L(E^+)&\ge m_r-r(L-2)+(4\pi+2)r^2-r^3 .
\end{aligned}
$$

The difference is positive throughout this range for small $r$. For $2\le L\le 2+(\beta-\alpha)/(8r)$, the first line puts $M_L(E^-)$ in the interior of $[\alpha,\beta]$ at a fixed positive distance from its endpoints. On that range $\Theta(M_L(E^+))-\Theta(M_L(E^-))\ge r^2$. For $L\ge L_*$ the ideal coloring $A^-$ itself is a competitor and gives $M_L(E^-)\le r^3<\alpha$, so the clipped difference is nonnegative. For $0\le L<2$ it is bounded below by $-4k_0 r^2$ using the triangle inequality and the Lipschitz bound for $\Theta$. Integration now gives

$$
J(E^+)-J(E^-)
\ge r^2\log\!\left(1+\frac{\beta-\alpha}{24r}\right)-4k_0r^2\log 3.
$$

This tends to zero but its ratio to the action of the last deformation is unbounded. An estimate allowing a fixed additive constant, or one that assigns the later gain to part of the disk preparation, remains possible. The construction therefore leaves the end-to-end estimate from the original band open.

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

The matching upper bound is $Cr^2\log(1/r)$. Both clipped profiles vanish past $L_*+Ck_0r$ by comparing with the respective ideal colorings, whose perimeters are at most this budget and whose approximation errors are at most $r^3$. The clipped profiles differ by at most $4k_0r^2$ at every budget. An estimate allowing a fixed additive constant, or one that assigns the later gain to part of the disk preparation, remains possible. [TeX proof of the averaged example](averaged-error-perimeter.tex) · [Advisor's check](from-advisor.md)

## 23 November 2026 — Comparing perimeter budgets after disjoint local changes

There is a bound for one stage of simultaneous local changes that uses no common comparison set across the budgets. It accounts for arbitrarily many different patch sizes. For the disk preparation above it explains why copying the last deformation into many disjoint patches of controlled local perimeter cannot yield an unbounded increase in $J$ at one stage.

Use the transported mass $\mu_t=\rho_t dx$, with $\lambda\le\rho_t\le1/\lambda$, and take $P_d$, $M_L$, and $J$ with mismatch measured by $\mu_t$. Suppose the velocity on a subinterval is supported in a finite union of disjoint embedded open disks $B_i$ of radii $r_i$, with its support inside the disks and away from their boundaries. Write superscripts $-$ and $+$ for the two endpoints. Define

$$
W^\pm=\rho^\pm(2\mathbf 1_{E^\pm}-1),\qquad
\ell_i=P(E^+;B_i)+P(B_i),\qquad
w_i=\min\!\left(r_i,\int_{t_-}^{t_+}\|b(t)\|_{L^\infty(B_i)}\,dt\right).
$$

For any $0<\theta<1$,

$$
J(E^+,\rho^+)-J(E^-,\rho^-)
\le(\beta-\alpha)\log\frac{1}{1-\theta}
   +\frac{C_\lambda}{\theta}\sum_i \ell_i w_i .
$$

In particular, if the new color boundary in each disk has perimeter at most $C r_i$, the increase is at most a constant independent of the number and radii of the disks. Take $\theta=1/2$ and use $\sum_i r_i^2\le 1/\pi$. If $\sum_i \ell_i w_i$ tends to zero, choosing $\theta$ of its square-root order gives a bound tending to zero as well.

**A signed local mismatch estimate.** The total blue mass $m$ is fixed, and the mismatch for a competitor $F$ is $m-\int W\mathbf 1_F$. Each disk is invariant on this subinterval, so $\int_{B_i}(W^+-W^-)=0$. By subtracting either zero or one from $\mathbf 1_F$, using $|W^\pm|\le1/\lambda$, and applying the $L^1$ Poincaré inequality to the indicator on the disk, we obtain

$$
\left|\int_{B_i}(W^+-W^-)\mathbf 1_F\right|
\le \frac{2}{\lambda}\min(|F\cap B_i|,|B_i\setminus F|)
\le C_\lambda r_i P(F;B_i).
$$

The signed density $W$ also solves $\partial_t W+\operatorname{div}(Wb)=0$. Test this equation against a smooth approximation to $\mathbf 1_F$ on the support of the velocity in $B_i$. Passing to the BV limit bounds the same integral by $\lambda^{-1}P(F;B_i)\int\|b(t)\|_{L^\infty(B_i)}dt$. Together the two bounds give $C_\lambda w_i P(F;B_i)$.

**Choosing which disks to repair.** Order the disks by decreasing $w_i$. At budget $L$ start with a minimizing competitor $F$ for $M_{(1-\theta)L}^-$. Let $k$ be the largest prefix for which $\sum_{i\le k}\ell_i\le\theta L$. In the first $k$ disks set $F$ equal to $E^+$ and keep $F$ elsewhere. The perimeter gluing inequality increases the budget by at most $\sum_{i\le k}\ell_i$, so the new competitor has perimeter at most $L$. The new mismatch in the repaired disks is zero. In the remaining disks the sum of the mismatch changes is at most $C_\lambda w_{k+1}(1-\theta)L$, since the disks are disjoint and all their $w_i$ are at most $w_{k+1}$. Use $w_{k+1}=0$ once every disk has been repaired. Consequently,

$$
M_L^+\le M_{(1-\theta)L}^-+ C_\lambda w_{k+1}L .
$$

After clipping and integrating in $L$, the first term incurs a dilation of the budget. Writing $g(u)=\Theta(M_u^-)$, its contribution is

$$
\int_0^\infty g(u)\left(\frac{1}{1-\theta+u}-\frac{1}{1+u}\right)du
\le(\beta-\alpha)\log\frac{1}{1-\theta}.
$$

The error term is bounded by $C_\lambda\int_0^\infty w_{k(L)+1}\,dL$. The budgets with next unrepaired index $i$ form an interval of length $\ell_i/\theta$, which gives the claimed sum. The same argument in reverse estimates the decrease with perimeter of the old color in place of perimeter of the new color.

This controls a single stage under a local repair hypothesis. For arbitrary histories, neither $\sum_i P(E^+;B_i)w_i$ nor the number of stages in this argument is controlled by the stirring cost. Controlling the former for comparison sets could avoid requiring a bound on the actual color boundary.

## 23 November 2026 — Charging the final bend in the disk example

The gain in the averaged example can be charged to the physical preparation itself. Every smooth incompressible preparation of the displayed $E^-$ from $E_0$ has action at least $c\,m_*$, where $m_*=(\alpha+\beta)/2$ is fixed. This pays for the terminal increase of order $r^2\log(1/r)$. The argument only charges that terminal increase, since the preparation already has $J(E^-)$ of order $\log(1/r)$.

To bound the preparation action, let $u=\int\overline b(t)\,dt$ be the spatial mean displacement over that stage. Subtract this time-dependent translation. Poincaré's inequality and area preservation give

$$
\int_{\mathbb T^2}d(X_{t_-}(a),a+u)\,da\le C A_{\rm prep}.
$$

If the vertical component of $u$ has circle distance at most $1/16$ from zero, the added upper disks lie at distance at least $1/16$ from $E_0+u$. They contain at least $m_r/2-r^3$ final blue area. For its initial labels the integrand is at least $1/16$. If the vertical component has distance greater than $1/16$, the translated band differs from $E_0$ by area at least $1/8$. The triangle inequality and $|E^-\triangle E_0|\le m_r+r^3$ give $|E^-\triangle(E_0+u)|\ge1/8-m_r-r^3$. After subtracting the translation this is the measure of labels whose original band color differs from the band color at their final location. For any fixed $0<h\le1/4$ the labels within distance $h$ of the two original boundary lines occupy area $4h$. Choosing a sufficiently small numerical $h$ leaves a fixed positive area of changing labels at initial distance at least $h$ from the interface, and those labels traveled at least $h$. The two cases give the stated lower bound.

The affine budget bound also gives $J(E^-)\ge c_{\alpha,\beta}\log(1/r)$ by integrating on $[2,2+(\beta-\alpha)/(8r)]$, where $M_L(E^-)$ stays bounded strictly above $\alpha$. The clipped profile vanishes above $L_*=O(1/r)$, giving the matching upper order. Bounding the action for producing this much pre-existing approximation complexity is a separate step. The coarse estimate does not give that logarithmic lower bound.

## 23 November 2026 — A test using local color fractions

Replacing the global perimeter budget by a minority fraction in each moving neighborhood removes the coupling between distant comparison regions. A fixed-scale spatial version still has an obstruction to summing pure action bounds. The following test uses the local minority fraction itself, which is nonlinear and differs from the quadratic chordal energy.

For a reciprocal integer $r\le1/8$ take the product probability kernel

$$
\eta_r(h_1,h_2)=r^{-2}\big(1+\cos(2\pi h_1/r)\big)
                      \mathbf1_{\{|h_1|<r/2,\ |h_2|<r/2\}} .
$$

Write $Q_r(E)=\int_{\mathbb T^2}\min(e_r,1-e_r)$ with $e_r=\eta_r*\mathbf1_E$, and take $\mathcal Q_K(E)=\sum_{j=1}^K Q_{r_j}(E)$ for $r_j=8^{-j}$. The initial value is bounded by $\sum_j r_j$ since the average changes color only within $r_j/2$ of the two interfaces. At a $\kappa$-mixed endpoint and $r_j\ge8\varepsilon$, each convolution has both color fractions at least $\kappa/16$. To see this, integrate the disk test over centers in the square of side $r_j/4$ centered at the observation point. All the disks lie where $\eta_{r_j}\ge r_j^{-2}$, and the averaging weight on each point is at most one. Thus for $K$ of order $\log(1/\varepsilon)$ the endpoint lower bound is of the required order.

**Prepared strips.** Let $S(u)$ be the unit-periodic indicator of $(-1/4,1/4)$ modulo one. Near the boundary $y=0$, on $r_{j+1}<y<r_j$ use the color $S(x/r_j)$. On $-r_j<y<-r_{j+1}$ use $S(x/r_j+1/4)$. Inside $|y|<r_{K+1}$ use $S(x/r_{K+1})$. Outside the changed strip keep the original band. The ideal coloring $A$ has equal color areas since every changed horizontal row has blue fraction one half and the strip is symmetric across $y=0$.

Use the horizontal shear with speed one on $0<y<1/2$ and zero on the other half, with smooth transitions of thickness much smaller than $r_{K+1}$ around $y=0$ and $y=1/2$. Its total variation is two. Near $y=1/2$ the coloring is constant on rows and that shear transition has no effect. For the scale $r=r_j$, the horizontal kernel gives mean $1/2$ on every strip of smaller period, also after any horizontal translation. This follows by integration over one period $r$ against the constant and the first harmonic. It retains exactly the first harmonic at period $r$, with coefficient $1/\pi$. In particular the smoothing of the shear near $y=0$ has no effect on this calculation.

For a center at height $s$ with $|s|\le r/2$, the averaging window lies in $[-r,r]$. Let $a(s)$ and $d(s)$ be the proportions of its height interval belonging to the positive and negative strips of period $r$, respectively. At shear time $t$ the local blue fraction is exactly

$$
\frac12+\frac1\pi\operatorname{Re}
 \left(e^{2\pi i x/r}\big[a(s)e^{-2\pi i t/r}+i\,d(s)\big]\right).
$$

The amplitude of the bracket has square $a^2+d^2-2ad\sin(2\pi t/r)$. The horizontal integral of the local minority is one half minus $2/\pi^2$ times this amplitude. For $0\le t\le\tau=r_K/32$ it increases or stays constant at every such center height. For $|s|\le r/8$ one has $a,d\ge1/4$, and the derivative of the horizontal integral is at least $c/r$. At center heights whose windows stay on one side of $y=0$, the horizontal integral is unchanged. All nonconstant filtered rows in such a window translate at the same speed, except near $y=1/2$ where the rows are already constant. Integrating in $s$ shows that every $Q_{r_j}$ increases by at least $c\tau$. The amplitude is $2\pi/r$-Lipschitz in $t$ by the triangle inequality, and only center heights of total length $r$ contribute. This gives the matching upper bound $C\tau$ at each scale.

**Attainable initial colors for the shear stage.** The ideal coloring is a union of cells on a sufficiently fine dyadic grid, of total area one half. A finite permutation of those cells sends the original band to the ideal coloring. Factor this permutation into swaps of adjacent cells and realize each swap to arbitrarily small area error by the smooth Hamiltonian half-turn in the corresponding two-cell rectangle. Incompressibility makes the error at most the sum of the swap errors. Take the resulting smooth $E^-$ within $c\tau/4$ of $A$ in area and then apply the same shear. Every $Q_r$ is 1-Lipschitz in symmetric-difference area by convolution and the Lipschitz bound for the minimum. Hence the attainable flow satisfies

$$
\mathcal Q_K(E^+)-\mathcal Q_K(E^-)\ge (c/2)K\tau,
\qquad A_{\rm shear}=2\tau .
$$

This excludes a pure action bound on subintervals for this local minority statistic. The fine strips are prepared before the cheap stage. In this family the total increase on that stage tends to zero. An end-to-end inequality or a uniform bound on the net increase over a unit-action interval is still possible. [Smooth adjacent swaps](../../astra/terminal-kernel-shear.md) · [Related quadratic test](../../carbon/eulerian_and_conveyor.md)

## 23 November 2026 — Independent review of *Following the material in a family of final disks*

I checked the 271-line source with SHA-256 `dbad90485aae2e1d6bccd51163258c237a13472ba522ff4e832ebf50370b12e5`. The sufficient condition, its convex case, and the two examples hold as stated. [Manuscript](../../proofs/dispersion-of-material-disks.tex)

**Sections 1–3, source lines 62–147.** The discarded mass is at most $8\delta/p=\lambda\eta/2$ since the initial material disks are disjoint and each discarded disk uses at least $p m_i/2$ of the interface strip. The deep-blue and white masses in a retained disk give the stated probability $2(p/2)p=p^2$. The distance in the tracked lift bounds the torus distance from above. The level identity is the layer-cake formula on a product probability, with the factor two from the two orders. Convexity keeps the interpolating points in the lifted region and bounds the inverse area Jacobian by four on the appropriate half of each segment. The opposite quarter-scale copies stay at least $d/2$ apart in the diameter direction. These estimates give $m_i p_i(1-p_i)/s_i\le C_\lambda P(F;\Omega_i(t))$, which can be summed by disjointness. The coarse lower bound after subtracting the spatial mean uses the every-disk hypothesis and applies on the required bounded range of logarithms.

**Section 4, source lines 149–198.** For small $\varepsilon$ the supports have horizontal half-width $\varepsilon(1+\varepsilon)<2\varepsilon$, whereas their centers have spacing $4\varepsilon$. In a selected disk $x-a_j\in[0,2\varepsilon]$ and $0<y<h/3$. No neighboring support enters it. Only the right edges of the two ellipses occur there, and their separation at a fixed height is

$$
\varepsilon\,
\frac{2\varepsilon+\varepsilon^2}
{\sqrt{(1+\varepsilon)^2-(y/h)^2}+\sqrt{1-(y/h)^2}}
\le C\varepsilon^2 .
$$

The height interval has length $2\varepsilon$, giving transition area $O(\varepsilon^3)$ and conditional probability $O(\varepsilon)$. Both displayed rectangles lie inside their disk, since their greatest horizontal and vertical offsets from its center are $3\varepsilon/5$ and $\varepsilon/4$. For the first rectangle $(x-a_j)^2/\varepsilon^2+(y/h)^2\le(3/5)^2+1/9<1$. The second has $x-a_j>7\varepsilon/5$ and is outside the support. The half-turn sends the first rectangle below $y=0$, with both rectangles fixed-size fractions of the disk. Outside the transition the image of the disk lies in the union of two radius-$\varepsilon$ disks centered at $(a_j+\varepsilon,s_k)$ and $(a_j-\varepsilon,-s_k)$. Transition points stay in a bounded lift and cost $O(\varepsilon)$ in the mean. This proves $s_i\le C(s_k+\varepsilon)$ and the harmonic-series lower bound since $N\varepsilon=1/4$. The selected disjoint disks have a total area bounded below by a positive numerical constant as $\varepsilon\downarrow0$.

There is a stronger scope for the last example. Insert a short horizontal shear and its inverse between $S$ and $S^{-1}$. Let the profile be one in $0<y<1/2$, zero in the other half, and smoothed in transition strips of width $o(\varepsilon)$. Run the forward shear through horizontal displacement at most $\varepsilon$. It preserves the two rectangles' separated heights, so every intermediate level of the profile still separates their images. The mean lifted distance grows by at most $2\varepsilon$ from the extra displacement. Thus $H_t(F)\gtrsim\log(1/\varepsilon)$ for a positive interval of actual velocity levels and a positive interval of times during the shear, and their perimeters are two. The loop can still be appended to a completed mixer. This rules out a universal $K$ in condition (2) even for the actual level sets. It gives no lower bound of that size on the signed rate of $\sum m_i\log s_i$, since (5) bounds distance change by the entire velocity difference.

**Section 5, source lines 200–270.** The root square centers at heights $1/2\pm1/8$ have vertical circle separation $1/4$. Their side length is $q$, so the two squares themselves are separated by at least $1/4-q\ge1/8$. In a parent cell the splitting boxes miss each other when $12s<R/4$. The separated starting pieces in a box have centers $(4q's+ps/4,4ps+q's/4)$ in its local coordinates for signs $p,q'$, giving separation at least $7s$. Different boxes have clearance at scale $R$. Destination centers have mutual clearance at least $R/8$, and their horizontal distance from any starting center is at least $R/4-17s/4$. All parked centers stay a fixed multiple of $R$ from the parent boundary. Thus the finitely many radius-$5s/2$ obstacles are disjoint inside the parent. A segment with circular detours, then smoothed with clearance $2s$, has length $O(R)$. The moving support of radius $s$ misses the parked squares, while the marked moving square fits in the radius-$s/2$ translation region.

For the split shears $\|u'\|_1=O(s)$ even if the row gap is arbitrarily small. The cutoff and the compact primitive then give $O(s^2)$ integrated Hessian norm by the product rule. The translating stream function has Hessian bounded by $C|\dot z|/s$ on its support disk, hence action $O(sR)$. Cover the length-$O(R)$ path by $O(1+R/s)$ disks of radius $2s$ to bound its swept support by $O(s^2+sR)$. The same bound covers the splitting boxes. Summing over the $R^{-2}$ parents gives $O(q)$ for both cost and support area per depth, with no disjointness across depths needed for the upper bound on their union. Both marked descendants have side at least $3qR/4$. The final cell containing a disk center has $R\le\varepsilon/3$ and $R>\varepsilon/6$; its diameter is less than $\varepsilon$ and both descendants have area $\gtrsim q^2\varepsilon^2$.

After the inverse motion the distance from any observing point to the two root squares has sum at least $1/8$. Averaging first over the partner point gives the $cq^2$ lower bound on the mean without multiplying the two small mass probabilities. Reversing the flow uses the same spatial support union. Points outside that union remain fixed through both stages, so area lost from one disk is at most its intersection with the support union. Markov's inequality by disk area gives the $O(1/(\alpha L))$ exceptional total. The mean-distance increase and the fixed-fraction retention therefore hold simultaneously.

## 23 November 2026 — Which local comparison errors survive across stages

An approximate repair can use a local comparison perimeter in place of the actual color perimeter. For one stage the relevant debit is the new local mismatch minus the old mismatch on that disk. For successive stages there is an estimate with a single allowance integral: at each perimeter budget, it charges only the errors on labels that are clear of all later repaired disks. This accounts for repeated use of the same repair region, even if the fluid inside it is moving.

**One stage with a local comparison.** Suppose the velocity is supported inside disjoint invariant open disks $B_i$, as in the preceding bound. Fix comparisons $G_i\subset B_i$ with $P(G_i;B_i)<\infty$. Use

$$
\ell_i=P(G_i;B_i)+P(B_i),\qquad
e_i^\pm(F)=\int_{B_i\cap(E^\pm\triangle F)}\rho^\pm,\qquad
\eta_i=e_i^+(G_i).
$$

If $F$ is a minimizing comparison at budget $(1-\theta)L$, reserve $\theta L$ to replace $F$ on a prefix of disks, ordered as before. On each disk in the prefix independently choose between keeping $F$ and using $G_i$. The perimeter increase is at most $\ell_i$ for every replacement, so the total remains at most $L$. The two possible changes of mismatch on that disk are exactly

$$
\Delta_i(F)=e_i^+(F)-e_i^-(F)
       =-\int_{B_i}(W^+-W^-)\mathbf1_F,
\qquad \eta_i-e_i^-(F).
$$

Here the blue and total masses in each disk are separately conserved. Thus the mismatch bound adds $\min(\Delta_i(F),\eta_i-e_i^-(F))$ on the prefix and $\Delta_i(F)$ elsewhere. In particular a stationary signed density has $\Delta_i=0$, even when its color boundary is very complicated. It cannot contribute a positive amount through that minimum. Dropping the old mismatch credit and using $\Delta_i(F)\le C_\lambda w_i P(F;B_i)$ gives the simpler upper bound

$$
M_L^+\le M_{(1-\theta)L}^-+
             \sum_{i\le k(L)}\eta_i+C_\lambda w_{k(L)+1}L .
$$

If the sum of the repair errors is at most $\eta$, this gives the bound from the previous section with the output allowance interval shifted from $[\alpha,\beta]$ to $[\alpha+\eta,\beta+\eta]$. At a fixed allowance interval with $\eta<\alpha$ the same comparison can be made by shifting the input interval downward by $\eta$. The extra cost relative to the original input integral is bounded by
$\eta[\log(1+P^-_{\alpha-\eta})-\log(1+P^-_\beta)]$, by monotonicity and translation of the allowance integral.

**Successive stages with one allowance debit.** Let $0=t_0<\cdots<t_n=1$. On stage $j$ suppose the velocity is supported inside a finite disjoint family of embedded disks $B_{j,i}$ as above. Different stages may use different disks. Fix local comparisons $G_{j,i}$ for the color at $t_j$. Define $\ell_{j,i}$ from $G_{j,i}$ and let $w_{j,i}$ be the minimum of the radius and the time-integrated supremum of the speed in that disk, ordered decreasingly on each stage. Choose $0<\theta_j<1$. For a final perimeter budget $L$, define $L_n=L$ and $L_{j-1}=(1-\theta_j)L_j$. On stage $j$ repair on the union $R_j(L)$ of the largest prefix of disks with $\sum_{i\le k_j}\ell_{j,i}\le\theta_j L_j$.

Let $U_j(L)=X_{t_j}^{-1}(R_j(L))$ be the repaired material labels. The same set is obtained by pulling back at $t_{j-1}$ since the stage preserves each disk. Let $D_j(L)\subset U_j(L)$ be the labels misclassified by the chosen comparison in those disks at $t_j$. Define

$$
a(L)=\left|\bigcup_{j=1}^n
           \left(D_j(L)\setminus\bigcup_{k>j}U_k(L)\right)\right|.
$$

The sets in this union are disjoint. In particular a label contributes only if its most recent repair leaves it misclassified. With $\Theta_{u,v}(x)=[\min(v,x)-u]_+$, the bound is

$$
\begin{aligned}
\int_0^\infty \Theta_{\alpha+a(L),\,\beta+a(L)}
              (M_L(t_n))\,\frac{dL}{1+L}
&\le J_{\alpha,\beta}(t_0)
  +(\beta-\alpha)\sum_{j=1}^n\log\frac1{1-\theta_j}\\
&\quad + C_\lambda\sum_{j=1}^n\frac1{\theta_j}
                            \sum_i\ell_{j,i}w_{j,i}.
\end{aligned}
$$

If $a(L)\le\eta$ on the budgets where $M_L(t_n)>\alpha+\eta$, the left side bounds $J_{\alpha+\eta,\beta+\eta}(t_n)$. In particular it suffices to bound the surviving error once, uniformly over the relevant budgets.

To prove the inequality, start with a minimizing $F_0$ at budget $L_0$ and with no excluded labels. At stage $j$ keep $F_{j-1}$ outside $R_j$ and insert the chosen comparisons inside. Gluing gives $P(F_j)\le L_j$. Replace the excluded labels inside $U_j$ by $D_j$ and keep the exclusions outside $U_j$. The excluded set after stage $j$ is therefore $N_j=(N_{j-1}\setminus U_j)\cup D_j$, with $N_0=\varnothing$ and $|N_n|=a(L)$.

At each stage compare mismatch on the labels that are currently included. In the repaired disks the new included-label mismatch is zero. The old included-label mismatch there can be subtracted as a credit. In every unrepaired disk the included label set is unchanged through the stage. Its signed density obeys the same continuity equation, is bounded by $1/\lambda$, and conserves its integral in that disk. The signed BV estimate applies to it with the same constant, even if that density vanishes on part of the disk. All unrepaired disks together increase the measured mismatch by at most $C_\lambda w_{j,k_j+1}L_{j-1}$. Outside the stage disks both the flow and the exclusions are unchanged. Adding the excluded mass back only at the end proves

$$
M_L(t_n)\le M_{L_0}(t_0)+a(L)+
                       C_\lambda\sum_j w_{j,k_j+1}L_{j-1}.
$$

One may also subtract the sum of the old included-label mismatches on the repaired disks in this bound. For the stated integral, clip after subtracting $a(L)$. With $\vartheta=\prod_j(1-\theta_j)$ the single budget dilation from $L_0=\vartheta L$ costs at most $(\beta-\alpha)\log(1/\vartheta)$. In each remaining term change variables from $L$ to $L_j=c_j L$ where $c_j=\prod_{k>j}(1-\theta_k)$. The factor $L_{j-1}/(c_j+L_j)$ is at most one. The interval in $L_j$ with next unrepaired index $i$ has length $\ell_{j,i}/\theta_j$, which yields the bound.

**Repeated stationary complexity can overcount.** Fix a disk $B$ of radius $R<1/8$ centered on the flat top interface. Put a square $Q$ of side $h=R/4$ inside $B$ on one side of its center, straddling the top interface. Prepare $Q$ with alternating vertical stripes of period $h/N$ and equal color fractions, to arbitrarily small area error, using the adjacent square swaps inside $Q$. The blue area of the ideal stripes equals the blue area of the original band in $Q$. The color outside $Q$ therefore need not move during preparation. On each horizontal segment of $Q$, the stripe indicator minus $1/2$ has a primitive vanishing at the ends and bounded by $h/N$. For any local comparison $G$ this gives mismatch in $Q$ at least $h^2/2-2(h/N)P(G;Q)$ minus the preparation error. Thus every comparison with $P(G;B)\le C_0 R$ has mismatch at least $c R^2$ for sufficiently large $N$.

In a separate square of side $2s$ in $B$ around a flat part of the top interface, alternate the compact bend and its time reverse. The fine color in $Q$ stays fixed. Each stage changes the color elsewhere in $B$ and has action at most $Cs^2$. For arbitrarily many pairs of stages the total action can be made arbitrarily small by taking $s$ small. After an even number of stages the coloring is exactly the prepared coloring. Adding the absolute errors of the same cheap repair in $B$ would charge at least $cR^2$ on every stage that repairs there. The single-debit estimate charges at most the last repair's error when the same disk is repaired repeatedly. The one-stage minimum also permits avoiding the stationary region entirely if repairs can be chosen on the smaller active disk.

This proves a reuse rule for allowances under the stated geometry. For general histories it remains to find local comparisons and repaired regions that bound both the surviving debit $a(L)$ and the integrated perimeter terms by the available allowances and stirring cost. Individual small local mismatches give no such estimate when the last repairs act on disjoint surviving labels.

## 23 November 2026 — A comparison flow whose remainder stays in fixed regions

The small-action estimate for projected strain supplies a single set of good labels on which the flow differs from a translation by a map with small Lipschitz constant. A time-dependent Whitney extension of that restriction gives a further estimate on the *remaining velocity*. In the coordinates of the extension, the remaining flow stays in the connected components of one fixed open set. Its travel, divided by distance to the boundary of that set, is small in material average on each component.

Let $X_t$ have area bounds $\lambda,\lambda^{-1}$ and action $A\le c\sigma$ for a sufficiently small numerical $c$ and $0<\sigma<c_0$. There are a closed set $G$, $U=\mathbb T^2\setminus G$ of area $\le CA/\sigma$, and bi-Lipschitz maps $Y_t$ with $Y_0=\mathrm{Id}$ such that $Y_t=X_t$ on $G$ and the periodic displacement of $Y_t$ has Lipschitz constant $\le C\sigma$. Here the displacement may include the common time-dependent translation. The maps are smooth on $U$. Put $Z_t=Y_t^{-1}X_t$. It fixes $G$ and preserves every component $C$ of $U$. Its velocity $v_t$ vanishes on $G$, is Lipschitz for the given smooth input, and satisfies

$$
\begin{aligned}
\int_0^1\int_C |Dv_t|\,dx\,dt
 &\le (1+C_0\sigma)\int_0^1\int_{X_t(C)}|Db_t|\,dx\,dt+C_\lambda\sigma |C|,\\
\int_0^1\int_C\frac{|v_t(x)|}{d(x,G)}\,dx\,dt
 &\le C_\lambda\sigma |C|.
\end{aligned}
$$

**Two good sets from the projection measure.** Use the finite-step construction of the projected-strain estimate with displacement bound $\sigma$. Let $\Lambda$ be its final measure of projected strain, of mass $A$. In each fine time step the projection sends $z$ to a label selected by nearestness in the image of the surviving labels from the start of that step. On those labels $X_t$ is bi-Lipschitz with factors bounded by two. Let $G_{\rm h}=\{\mathcal M\Lambda\le c_1\sigma\}$ be the final good set in that construction, and let $G=\{\mathcal M\Lambda\le c_2\sigma\}$ with $c_2$ a sufficiently small fixed multiple of $c_1$. For $a\in G$ the projection of every $z\in B(X_t a,Cr)$ lies in $B(a,C'r)$ by nearestness and the bi-Lipschitz bound. Consequently

$$
\int_0^1\int_{B(X_t a,Cr)}|Db_t(z)|\,dz\,dt\le C'' c_2\sigma r^2 .
$$

In addition $G_{\rm h}$ occupies a fixed positive fraction of every small reference ball $B(a,r)$ centered at $a\in G$. For $x$ in this ball, radii at least $r$ have $\Lambda$-average at most $C c_2\sigma$ by comparison with the corresponding balls centered at $a$. Radii below $r$ only see $\Lambda|_{B(a,2r)}$, with mass $\le C c_2\sigma r^2$. The weak maximal estimate gives the density assertion if $c_2/c_1$ is small. The same weak estimate gives $|U|\le CA/\sigma$. [Projected-strain estimate](../../astra/projected-strain.md)

**Extending the displacement.** Take Whitney squares $Q$ of side $r_Q$ in $U$ with disjoint interiors and a smooth subordinate partition on slightly enlarged squares. Choose $a_Q\in G$ at distance comparable to $r_Q$ from $Q$. On each square use as reference displacement the average of the periodic lift displacement $\widetilde X_t(a)-a$ over $A_Q=G_{\rm h}\cap B(a_Q,r_Q)$. Interpolate these averages with the partition and use the exact displacement on $G$. The local averages are defined since $|A_Q|\gtrsim r_Q^2$. The displacements of neighboring squares differ by at most $C\sigma r_Q$ since their reference labels lie at distance $O(r_Q)$ on $G_{\rm h}$. Derivatives of the partition and cancellation of their sum give $|D(Y_t-\mathrm{Id})|\le C\sigma$ and $|D^2Y_t|\le C\sigma/r_Q$ on $Q$. The displacements converge to the original one at every point of $G$. The global Lipschitz bound follows along a line segment by using the derivative up to its first and after its last intersection with $G$, and the Lipschitz bound on $G$ in between. For small $\sigma$ the extension is bi-Lipschitz by the contraction argument on a lift. Continuity in time and equality on $G$ make $Y_t^{-1}X_t$ a path of homeomorphisms fixing $G$, so it leaves each component of $U$ invariant.

**Estimating the remaining velocity.** For each $Q$ let $B_Q(t)=B(X_t(a_Q),C r_Q)$ contain $Y_t(Q)$ and the images $X_t(A_{Q'})$ for all neighboring squares used in the partition on $Q$. This follows from the displacement Lipschitz bounds and Whitney comparability. The derivative in time of each reference displacement is the average of $b_t(X_t a)$ on its reference labels. Subtract the mean of $b_t$ on $B_Q(t)$, use the compression bound, and apply the ball Poincaré inequality. The difference between the reference speed and that mean is at most $C_\lambda r_Q^{-1}\int_{B_Q(t)}|Db_t|$. Hence

$$
\int_Q |D_a\partial_tY_t|
    \le C_\lambda\int_{B_Q(t)}|Db_t|,\qquad
\int_Q |b_t(Y_t a)-\partial_tY_t(a)|\,da
    \le C_\lambda r_Q\int_{B_Q(t)}|Db_t|.
$$

Inside $U$ the formula is $v_t=(DY_t)^{-1}(b_t\circ Y_t-\partial_tY_t)$. The integral of $|v_t|/d(\cdot,G)$ on $Q$ is therefore bounded by $C_\lambda\int_{B_Q(t)}|Db_t|$. When differentiating $v_t$, the term containing $Db_t\circ Y_t$ integrates to at most $(1+C_0\sigma)\int_{Y_t(Q)}|Db_t|$ by the near-identity derivative and area bounds. The other terms have integral at most $C_\lambda\int_{B_Q(t)}|Db_t|$ by the two estimates above and $|D^2Y_t|\le C\sigma/r_Q$. The time-integrated projected measure bound controls each error by $C_\lambda\sigma |Q|$. Thus no spatial overlap bound on $B_Q(t)$ across sizes is needed. Sum the Whitney squares in a component and use $Y_t(C)=X_t(C)$. The extension of $v_t$ by zero is Lipschitz because the same local estimates with $\|Db_t\|_\infty$ bound its derivative uniformly inside, and the untransformed speed difference is $O(r_Q\|Db_t\|_\infty)$ and tends to zero at $G$.

The compression of $Z_t$ is bounded by composition with the uniformly bi-Lipschitz $Y_t^{-1}$. Thus the material average on $C$ of the integral of $|v_t(Z_ta)|/d(Z_ta,G)$ is also at most $C_\lambda\sigma|C|$. If this integral is at most $\xi$ on a particular label, the 1-Lipschitz distance function gives $d(Z_ta,G)\le e^\xi d(a,G)$ at all times and total travel at most $(e^\xi-1)d(a,G)$. The latter follows by integrating the speed using the exponential bound with the accumulated integral up to each time. The exceptional fraction in each component is at most $C_\lambda\sigma/\xi$.

The small-action factorization holds at every scale in the Whitney decomposition, including with arbitrary allowed compression. It localizes the remaining travel relative to the stationary boundary. It does not yet bound mixing inside the components at much smaller scales. Applying the construction repeatedly without a new estimate would charge the concentrated action again at each generation.

## 23 November 2026 — Resolvent stress above and below the distance to the fixed boundary

The weighted travel estimate controls the entire part of the logarithmic resolvent stress coming from lengths larger than the distance to $G$. The smaller-scale stress can be computed using local forcing at an additional cost of order the physical action. The calculation uses the material density and applies under bounded compression. [Material logarithmic energy and its stress identity](../../astra/conformal-log-energy.md)

At a fixed time take $v$ Lipschitz with $v=0$ on $G$, put $d(x)=d(x,G)$, and let $u_s$ solve $-\Delta u_s+s\rho u_s=\rho f$ with $|f|\le1$ and $\rho$ bounded above and below. For $s\ge1$ the maximum principle and the flat resolvent give $\|\Delta u_s\|_\infty\le C_\lambda$ and $\|\nabla u_s\|_\infty\le C_\lambda s^{-1/2}$. Write $S_v=Dv+Dv^T-(\operatorname{div}v)I$. Take a smooth cutoff $\chi$ equal to one through 1 and zero from 2 onward, and set $\chi_s(x)=\chi(\sqrt{s}\,d(x))$. For every upper parameter $T\ge1$,

$$
\left|\int_1^T\int \chi_s S_v:(\nabla u_s\otimes\nabla u_s)\,dx\,ds\right|
\le C_\lambda\int_U |v(x)|/d(x)\,dx.
$$

Indeed, replace $\chi_s S_v$ by $S_{\chi_s v}$ with an error of size $C|v|\,|\nabla\chi_s|$. The stress integration by parts for $\chi_s v$ bounds its spatial integral by $C_\lambda s^{-1/2}\int \chi_s|v|$. Upon integration in $s$, the cutoff stops at $s=4/d^2$. The error in replacing $\chi_s S_v$ is bounded by $C_\lambda s^{-1}|v|\,|\nabla\chi_s|$. Here $|\nabla\chi_s|\le C\sqrt{s}$ only when $1\le\sqrt{s}d\le2$, so this term also integrates to $C_\lambda|v|/d$. The strain is zero almost everywhere on $G$. The varying cutoff avoids differentiating a spatial partition at every coarser length. For the comparison remainder of the preceding section the time integral of this coarse part is at most $C_\lambda\sigma|U|\le C_\lambda A$.

For the other part, on a Whitney square $Q$ of side $r$ one only integrates $s\ge c/r^2$. On $Q$ replace $u_s$ by the resolvent with forcing $\rho f\mathbf1_{B_Q}$ for a fixed enlarged neighborhood $B_Q$ whose boundary stays distance $\gtrsim r$ away. Keep the same density in that resolvent. The difference solves the homogeneous equation on $B_Q$ and has global magnitude at most $2/s$. In an interior square of side comparable to $r$ a sum of exponentials from the four sides, each with decay exponent $\sqrt{s\inf\rho}$, is a positive supersolution. The maximum principle bounds the difference on the inner half by $C s^{-1}e^{-c\sqrt{s}r}$. The interior Poisson gradient estimate on disks of radius comparable to $s^{-1/2}$ then gives $C s^{-1/2}e^{-c'\sqrt{s}r}$ for the difference of gradients on $Q$ when $s\gg r^{-2}$. For the bounded ratio range $s\asymp r^{-2}$ the global gradient bound suffices. It follows that the integral of the absolute tensor error in $s$ is uniformly bounded on $Q$, since $\int_{r^{-2}}^\infty s^{-1}e^{-c'\sqrt{s}r}\,ds\le C$. Multiplying by $|Dv|$ and summing disjoint Whitney interiors costs at most $C_\lambda \int_U|Dv|$.

This separates the terms at the fixed Whitney scale. The localized scalar $f\mathbf1_{B_Q}$ acquires boundary flux on a fixed $B_Q$ and therefore cannot be treated as a transported scalar to iterate the result. A flow-following localization would need to control that flux or charge the surviving mismatches without counting the same action at every smaller scale.

The same fixed-boundary factorization gives a direct reduction for material pairs. Write $D(a)=d(a,G)$ and let $K(a)$ be the accumulated integral of $|v|/d(\cdot,G)$ along $Z_t(a)$, with $K=0$ on $G$. For any separated pair write $r=d(a,b)$. If $r\ge\theta(D(a)+D(b))$ with $0<\theta\le1$, the endpoint travel bound and the triangle inequality give

$$
\log\frac{d(Z_1a,Z_1b)}r
\le \log\!\left(1+\frac{e^{\max(K(a),K(b))}-1}{\theta}\right)
\le \frac{\max(K(a),K(b))}{\theta}.
$$

Pairs in different components, or with one point in $G$, satisfy the distance condition with $\theta=1$, since a shortest path between them meets $G$. Applying $Y_1$ adds at most $C\sigma$ to the logarithmic expansion. If the two marginals of the pair measure have densities at most $M$, the integral over pairs satisfying the distance condition is therefore at most $CM\sigma+C_\lambda M A/\theta$ on this slice. Partitioning a backward motion into slices of action $c\sigma$ (apart from the last) bounds the time-slice expansions of these pairs by $C_{\lambda,M,\theta}(1+A)$. For the mixing problem the remaining slice terms are those where the two partners start very close compared with the distances of their labels to the corresponding fixed good set. The argument gives no uniform bound on those internal terms.

## 23 November 2026 — Independent review of *Rectangle rearrangements and the cost of mixing*

The 176-line source with SHA-256 18f05c6367e0153317374047af5e738bd0a94760d560f1f5123516eeb8151928 establishes both bounds in (1) and the equivalence in section 3. The comparison with smooth unrestricted motion remains the missing estimate. [Manuscript](../../proofs/rectangle-rearrangements-and-mixing.tex)

**Seams and matching, lines 49–85.** For an inside endpoint $z$, lift it into the defining open rectangle. Every point at torus distance less than $\ell(z)$ from $z$ has a lift in the Euclidean ball of that radius about the chosen lift of $z$. That ball lies inside the rectangle. Thus an outside partner must be at distance at least $\ell(z)$, also for a rectangle crossing a fundamental seam or occupying a full coordinate period. For two inside endpoints, the same torus isometry $x\mapsto 2c-x$ acts on both. Integrating the boundary logarithm uses $|\{\ell< td_0\}|\le4t|R|$, giving the stated $C Dd_0(1+\log(D/d_0))\le CD^2$. Boundaries have zero mass under each marginal. The initial blue strip removed from the matching has area at most $a/2$, and all retained pairs have original distance at least $a/4$. The inverse turns preserve the marginals' area bounds and sum the positive logarithmic expansions as required.

**Area correction and sparse moves, lines 87–140.** On the $1/N$ grid the perimeter of any grid union is bounded by the total grid edge length $2N$. The minority in each cell is a 1-Lipschitz function of its blue area, so the total reduction from a color error $\delta$ is at most $\delta$. The normalized product of equal opposite-color subareas in each cell has the claimed marginals and distance bound. For the upper estimate, union with a slab or intersect with its complement. The area varies continuously and monotonically with slab width. The change has area exactly the initial area discrepancy, and the BV union or intersection inequality adds at most the slab perimeter two. This leaves room for the other approximations.

The root rearrangement of the cited preparation uses its input slab at any prescribed height, so the adjustment to $H_m$ has the same charge. In a sparse cell write $s=\sqrt{\sum_j s_j^2}=\sqrt{m_Q}$. The parking sites $(\pm3s,\pm3s)$ relative to the center and the child centers $(\pm h_0/4,\pm h_0/4)$ are at least $3s$ from the inner axes. Along the two axial legs all centers stay in the same quadrant with at least that clearance. The moving square's half-width is at most $s/2$, and every axial increment's bounding rectangle stays in the quadrant and the parent. Turning it exchanges the old square with the new position, including when the two overlap. The part of the bounding rectangle outside the old square was background in the ideal pattern. The four paths cannot affect one another's squares. The increments cost $C(s_j^2+h_0s_j)$ per child, and $\sum_j s_j\le2\sqrt{m_Q}$. Errors from finite polygonal approximations keep their area under all later turns. The scale sum and terminal approximation follow from the relative isoperimetric estimate in the preparation. Its smooth rectangle construction can also be applied across a torus seam by working in the lift and extending by zero near the sides. [Preparation source](../../proofs/preparing-a-set-of-finite-perimeter.tex)

**The two implications, lines 142–175.** In the forward direction use $\delta=a/4$. Pairs lost through their blue endpoint lie over $F\setminus E$ and pairs lost through the white endpoint lie over $E\setminus F$. These disjoint area discrepancies give total loss at most $\delta$. The remaining mass is at least $3a/4$, so (3) gives the estimate at small $h$, and larger $h$ has a bounded logarithm. Conversely a large $P_{\delta/4}(F)$ forces a same-cell matching of mass greater than $\delta/4$ at distance $O(1/P_{\delta/4}(F))$, so the local logarithmic assertion controls the perimeter logarithm and the upper bound in (1) controls the rectangle charge. Larger choices of $\delta$ follow by monotonicity from a smaller fixed tolerance. At a globally mixed endpoint the disk kernel gives mass at least $\kappa|F|\ge\kappa\lambda/2$ and both marginal bounds. The proof uses the direction from the local matching estimate to the globally mixed case.

**Exact comparison required of repairs.** For a fixed target rectangle error $\delta$, let $J_{\alpha,\beta}^{\rho}$ denote the allowance integral with transported mass. If the final repair estimate bounds $J_{\alpha+\eta,\beta+\eta}^{\rho_1}$ and $\beta+\eta\le\lambda\delta/4$, then

$$
(\beta-\alpha)\log(1+P_{\delta/4}^{\rm area}(F))
\le(\beta-\alpha)\log(1+P_{\beta+\eta}^{\rho_1}(F))
\le J_{\alpha+\eta,\beta+\eta}^{\rho_1}(F).
$$

The first inequality uses $\rho_1\ge\lambda$. The second is monotonicity in the allowance. Thus the single-debit lemma gives the missing comparison for histories admitting the stated disjoint repair stages if the surviving error is at most $\eta$ on the relevant budgets and both accumulated terms

$$
\sum_j\log\frac1{1-\theta_j},
\qquad
\sum_j\frac1{\theta_j}\sum_i\ell_{j,i}w_{j,i}
$$

are $O_{\lambda,\delta}(1+A)$. For example this is true for a number of stages $O(1+A)$, with uniformly bounded $\sum_i\ell_{j,i}w_{j,i}$ per stage and a fixed surviving allowance. Taking a small quota $\theta_j$ on every short stage instead gives a loss of order $\sum_j\sqrt{\sum_i\ell_{j,i}w_{j,i}}$ from this formula, even before accounting for the surviving errors. A compact width-$r$ bend has $\ell_iw_i$ of order $r^2$, comparable to its action. Those contributions cannot simply be summed through arbitrarily many short stages to obtain the comparison.

## 23 November 2026 — Independent review of *What rectangle turns can reproduce about a shear*

The 124-line source with SHA-256 598839455bd463fa676e6002d5d1149466df1b86e810576b0299832bb6322c86 proves the asserted double-logarithmic obstruction for particle positions. The reduction concerns ideal rectangle turns, including with free translations. The application to the shear has action $1/2$ since the total variation of $(1/8)\sin(2\pi x)$ is $1/2$. [Manuscript](../../proofs/rectangle-turns-and-particle-positions.tex)

**Counting and the gap, lines 41–102.** Conjugating a turn by a translation translates its rectangle and preserves its charge. At each turn the area of initial labels inside it at that time is exactly the rectangle area. Thus the expected count is at most $B$ and Markov discards at most $\gamma/4$ of the labels at the stated $k$. For a negative isometry the first-coordinate test uses the doubling map on the circle, giving area at most $2a$ for $a\le1/2$. For a positive isometry the vertical displacement has the arcsine density on its support. The integral over a circle interval of length $2a$, possibly split at the seam, is at most $C\sqrt a$. Large $a$ follows from the area bound one.

There are at most $B/t^2$ turn indices with size greater than $t$. A recorded list of at most $k$ such indices can be padded with identities to length $k$, giving at most $(1+B/t^2)^k$ choices. The shortened composition applies the retained global isometries in chronological order to the truncated path, regardless of rectangle membership of that path. This makes each retained move preserve the current discrepancy. Each deleted actual move costs at most $\sqrt2 t'$, so the discrepancy bound is $\sqrt2 k t'$. With $e\le t_{k+1}\le t_{j+1}$, the second term in (5) bounds (4) by $\gamma/[4(k+1)]$. A list of $k$ moves misses one of the $k+1$ disjoint intervals, so their union contains at most $\gamma/4$ successful short lists, in conflict with the lower bound $3\gamma/4$.

**Recurrence, lines 104–111.** The exact recurrence for $v_j=\log(1/t_j)$ is

$$
v_{j+1}=\max\bigl(v_j+\log2,\ \log(1+\sqrt2k)+2\log(4C(k+1)/\gamma)
                              +2k\log(1+B e^{2v_j})\bigr).
$$

The last logarithm is at most $\log(1+k)+2v_j$ because $B\le k$ and $v_j\ge0$. Iterating the resulting upper bound gives $v_{k+1}\le C_\gamma k\log(k+2)\sum_{i=0}^k(4k+1)^i$. Taking $\log(1+v_{k+1})$ gives $C_\gamma k\log(k+2)$. The inequalities $e>t_{k+1}$ and $k\le1+4(1+B)/\gamma$ give exactly the displayed logarithmic bound.

**A qualitative extension to smooth target maps.** If ideal turns with uniformly bounded charge $B$ and free translations reproduce a smooth target $Y$ to vanishing positional error on sets of area at least $\gamma$, then $DY=I$ or $DY=-I$ on a set of area at least $\gamma$. This follows without a tube estimate for $Y$.

In each sequence move the translations to the end and rank the turns by decreasing longer side, breaking ties by time order. Pad the ranks with inactive turns. Rank $i$ has size at most $\sqrt{B/i}$. Extract a subsequence on which the rank centers and final translations converge, and on which the relative time order of each pair of ranks stabilizes. Record for each particle the binary list of the ranks it actually visits. Consider the law of the initial point, this record, and the final point, restricted to the successful labels for that sequence. The measures have mass at least $\gamma$ and live on the compact product of two tori with $\{0,1\}^{\mathbb N}$. Take a weak limit. Its first marginal is at most area and its first and last coordinates lie on the graph of $Y$. The expected sum of every finite selection of record entries is at most $B$ by the area count. Monotone convergence gives a finite number of active entries almost everywhere for the limiting law.

For a fixed rank cutoff $K$, replay only the active isometries of rank at most $K$. As above the discrepancy to the true trajectory is bounded by the sum of actual discarded displacements. Its integral is at most

$$
\sqrt2\sum_{i>K}D_i|R_i|\le \sqrt2 B\sqrt{B/(K+1)}.
$$

This estimate passes to the limit law since the replay involves only finitely many record entries and their isometries converge uniformly in the stabilized order. As $K\to\infty$ the replay stabilizes almost everywhere to a finite composition, since the records are finite. The replay therefore equals $Y$ almost everywhere for this law. There are countably many finite compositions, all of the form $z\mapsto\pm z+c$. Thus $Y$ agrees with one of those isometries on a countable union of sets whose area is at least $\gamma$. At a density point of any equality set, differentiability implies the derivatives agree. This proves the claim. In particular convergence in measure on the whole torus with uniformly bounded charge to a smooth map would force that map to be a single such isometry by continuity of its derivative and connectedness.

## 23 November 2026 — Repair by rectangle moves and cancellation of color errors

For incompressible histories with local comparisons inside squares, one can use the rectangle construction directly for the repairs. This gives a comparison without a perimeter-budget dilation on every stage, under a quantitative hypothesis on the local comparison costs.

Suppose that during stage $j$ the velocity is supported in disjoint axis-parallel squares $Q_{j,i}$ of side lengths $h_{j,i}$. In each square take local comparison sets $G_{j,i}^\pm$ for the two actual endpoint colors $E_{j-1},E_j$. Correct their areas to the common actual blue area in that square by adding or removing a vertical strip. The correction at most doubles the area errors and adds at most $h_{j,i}$ to each relative perimeter. The normalized square version of the preparation proof then rearranges $G_{j,i}^-$ to arbitrarily high area accuracy of $G_{j,i}^+$ by ideal turns inside the same square. The cost is bounded by

$$
C h_{j,i}^2\left(1+\log\left(1+
          \frac{P(G_{j,i}^-;Q_{j,i})+P(G_{j,i}^+;Q_{j,i})}{h_{j,i}}\right)\right).
$$

To see the square version directly, scale to unit side. The dyadic representations and all their moves stay inside the square, and the relative isoperimetric sum uses its relative perimeter. Invert the construction for the old comparison and apply the construction for the new one, using their common starting slab. Scaling back multiplies the charge by $h_{j,i}^2$. A square with no signed color change can be skipped.

Write $S_j$ for the combined ideal moves of stage $j$ and $D_j=E_j\triangle S_j E_{j-1}$ for their discrepancy on the actual incoming colors. Its area is at most the sum of the two corrected local comparison errors and the arbitrarily small synthesis errors. More precisely the final error of applying all the moves from the correct starting band is exactly

$$
E_n\triangle (S_n\cdots S_1)E_0
=\mathop{\triangle}_{j=1}^n (S_n\cdots S_{j+1})D_j.
$$

This follows from $E_j\triangle S_j F =
D_j\triangle S_j(E_{j-1}\triangle F)$ for any incoming comparison $F$. It permits cancellation of the errors from a motion and its exact reverse. If repair regions are invariant under later turns, the propagated errors can also stay in a single small region, with total possible error bounded by the area of its union instead of by the number of times it is used.

Consequently the rectangle comparison holds for any number of stages with the displayed local cost sum $O_\delta(1+A)$ and transported symmetric difference of errors of area at most $\delta$. For instance uniformly bounded normalized local perimeters and $\sum_{j,i}h_{j,i}^2\lesssim A$ suffice for the cost condition. Neither condition follows from arbitrary physical action. In particular simply repeating a repair of an already complicated region can overestimate both the local synthesis cost and its error. For compressible stages the actual areas on the two ends of a square can differ. The weighted perimeter comparison above still applies, but this direct synthesis needs a common unweighted area or an additional area correction between squares.

## 23 November 2026 — A local repair weight controlled by integrated travel

The signed mismatch bound on an invariant disk can use spatial $L^1$ travel instead of the supremum of the velocity. Let $B$ have radius $r$, put $\Delta W=(W^+-W^-)\mathbf1_B$, and let

$$
D=\sup_{\operatorname{Lip}\varphi\le1}\left|\int\Delta W\,\varphi\right|.
$$

The mean of $\Delta W$ is zero. For any comparison set $F$,

$$
\left|\int_B\Delta W\,\mathbf1_F\right|
\le C_\lambda\min(r,D^{1/3})\,P(F;B).
$$

To prove this, extend $\mathbf1_F|_B$ by its majority constant outside $B$. The BV trace inequality and relative Poincaré give variation at most $CP(F;B)$ for this extension $g$. Specifically the area of its minority part in $B$ is at most $CrP(F;B)$, and the boundary trace adds at most $C(P(F;B)+r^{-1}\int_B|g-\mathrm{majority}|)$. At smoothing length $s$ the approximation error satisfies $\|g-g_s\|_1\le CsP(F;B)$ and $\|\nabla g_s\|_\infty\le C s^{-2}P(F;B)$ by convolving the derivative measure. Use $|\Delta W|\le 2/\lambda$ on the first part and the definition of $D$ on the second to get $(C_\lambda s+CDs^{-2})P(F;B)$. Choose $s=D^{1/3}$ when $D^{1/3}<r$. The earlier local Poincaré bound gives the other case, and $D=0$ gives zero by taking $s\downarrow0$.

The continuity equation yields $D\le\lambda^{-1}\int\!\int_B|b|$. For velocity supported inside $B$ this is at most $C_\lambda r A_B$, where $A_B$ is its action there. Thus the repair integral can use $w_i=C_\lambda\min(r_i,(r_i A_{B_i})^{1/3})$, or the smaller of this and the original speed-supremum bound. This works with arbitrary bounded compression and with restricted material weights from the single-debit estimate. A compact bend on width $s$ has $D=O(s^3)$ and a signed mismatch of order $s^2$ tested by a set of perimeter $O(s)$. It can be placed inside a fixed larger disk. Hence an exponent larger than $1/3$ in this bound cannot hold uniformly on such disks. The estimate improves the repair weight for concentrated travel, while the cost of repeated stages and the surviving allowance still require control.

## 23 November 2026 — Rectangle repairs using only the regions that change color

There is a relative version of the rectangle preparation bound for incompressible repairs. It uses the perimeters of the changed sets alone, so it can leave a stationary complicated interface alone.

Let $E,F$ be two colorings agreeing outside a square $Q$ of side $h$ and having equal blue area inside it. Put $A=E\setminus F$ and $B=F\setminus E$, with $|A|=|B|=a$. Suppose $P=P(A;Q)+P(B;Q)<\infty$. For every positive area tolerance, ideal half-turns inside $Q$ send $E$ within that tolerance of $F$ at charge

$$
C h\sqrt a\,\bigl[1+\log(1+P/\sqrt a)\bigr].
$$

If $a=0$, no turn is required. The constant is numerical and independent of the area tolerance.

**Preparing a partition into three colors.** In a cell of side $r$, represent its area vector using the most abundant color as background. Write $s$ for the square root of the total area of the two other colors. If $s\le r/K$ for a sufficiently large numerical $K$, use two small squares with the prescribed minority areas. Place their centers at the cell center plus the horizontal offsets $\pm2s$, omitting zero-area pieces. Otherwise use three horizontal slabs ordered by color. Both representations have a bounded number of straight boundary segments.

Two polygonal patterns of equal area in each of three colors and with a uniformly bounded number of boundary segments can be matched to arbitrary accuracy in a square of side $r$ at charge $Cr^2$. To verify this, start with three ordered horizontal slabs. At any parent split into left and right columns. To assign the correct color totals to each column, exchange equal-area chunks of a left surplus color and a right surplus color whose partner is in deficit. In each column bring the requisite monochrome subslab to the bottom by adjacent slab swaps. A swap of unequal-height adjacent slabs of the same width uses the half-turn of their union. The two selected chunks have the same height because the columns have equal width. Exchange them by one half-turn across the columns and restore the color order within each column, merging chunks of the same color. Each exchange exhausts a surplus or deficit in the left column, so only a bounded number of exchanges is needed. Next split each color slab into its two vertical-child amounts and use adjacent swaps within each column to make the two child stacks. This uses a bounded number of turns of maximum side at most the parent side. Recurse only in cells where the polygonal target has multiple colors. A fixed number of straight edges of length $O(r)$ meets at most $C(1+r/u)$ cells of side $u$. The charge sums to $Cr^2$, and the area of mixed cells tends to zero. Invert the preparation for the first pattern and follow the preparation for the second, starting from their common slab pattern.

**Sparse parent redistribution.** When $s\ge r/(2K)$, the polygonal construction on the parent costs $Cr^2\le C'rs$. Otherwise the parent and all its children are in the small-square regime. Every child has the same dominant color as the parent because the total minority area in the parent is below half a child's area. Let $s_j$ be the square root of the combined minority area in child $j$. Use the polygonal construction on a concentric square of side $20s$ to park the two pieces for each child at the centers with offsets $(4s,4s)$ and $(8s,8s)$ from the parent center, using the signs of their quadrant. From each parking site go horizontally to the destination's $x$ coordinate, then vertically to the child's center height. Move the first piece in a quadrant before the second. Its horizontal leg misses the second parking site by a height difference $4s$, and its vertical leg is at horizontal distance of order $r$ from the other parking site. The second horizontal leg misses the first settled square by a height difference of order $r$. Its vertical leg misses that square because the two target $x$ coordinates are separated by $4s_j$, whereas both pieces have side lengths at most $s_j$. The paths and their square corridors stay inside the quadrant. For a piece of side $t$, axial increments of length at most $t$ are bounding-rectangle half-turns and cost $C(t^2+rt)$ in total. The sum of the squares of the piece sizes is $s^2$ and there are at most eight pieces, giving $Crs$. Errors from polygonal preparation of the parking squares preserve their area under the subsequent turns.

**Summation for the two marked colors.** Apply the construction to the partition $A,B,Q\setminus(A\cup B)$. In a cell the combined minority area $s^2$ is at most its area of $A\cup B$, since its largest color has area at least that of the background. At any one level Cauchy–Schwarz therefore bounds $\sum_{\rm cells}rs\le C h\sqrt a$. The non-dominant colors each occupy at most half their cell, so relative isoperimetry also gives $s\le C\sum_{\rm colors}P(\mathrm{color};\mathrm{cell})$. The charge at side $r$ is thus at most $C\min(h\sqrt a,rP)$. Sum over $r=2^{-j}h$ to obtain the displayed charge. At the stop level the disagreement area is at most twice the sum of the minority areas, which is $O(rP)$. All finite preparation errors can be made arbitrarily small.

**Swapping the marked colors while preserving the background.** Start the preparation from two adjacent squares of area $a$ near the center when $a$ is small. They are convertible to the standard root representation within a square of side $O(\sqrt a)$ at cost $O(a)$. In the other case use two adjacent slabs of area $a$ each, with root conversion cost $O(h^2)\le C h\sqrt a$. Let $T$ turn the union of the two adjacent root pieces, which is a rectangle. Let $S$ be the preparation taking those root pieces to within small error of $A,B$. Then $STS^{-1}$ is the identity off their two prepared images and exchanges the images. On the two images the mismatch with the desired reversal is bounded by the total errors in their areas from $A,B$. Outside the two images it is bounded by the area of $A\cup B$ they missed. This realizes the claimed repair, charging the preparation twice and the root exchange once.

The bound removes any cost depending on the unchanged portion of either boundary. It still depends on the changed sets' relative perimeters. For arbitrarily short time slices, adding the square roots of the changed masses need not be controlled by the stirring cost. A useful choice of spatial regions and time intervals would have to keep that summation bounded and preserve the fixed final error allowance.

## 23 November 2026 — Rectangle turns cost more for a small color change when the error must be smaller still

Even from the straight band, a pure action comparison to rectangle turns fails on a short stage if the allowed rectangle error must be a small fraction of the color change on that stage. This holds with free translations and with no requirement on which particles the turns reproduce.

For two vertical cuts $x=p,q$ let $L_{p,q}$ be the oriented vertical strip between them. For a coloring $E$ write $V_E(p,q)=|E\cap L_{p,q}|$. A turn with longer side $D$ can change $V_E$ by at most $D^2$. It has zero effect unless the horizontal projection of its rectangle meets one of the two cuts, since the rectangle is preserved as a set. This remains true across a torus seam. Thus for a sequence of charge $B$ beginning at $E$ and ending at $E'$,

$$
|V_{E'}(p,q)-V_E(p,q)|^{1/2}
\le\sum_j D_j\,\mathbf1_{\{\text{rectangle }j\text{ meets one of the cuts}\}} .
$$

This follows by summing the absolute area changes and taking the square root. Integrating over $p\in I$ and $q\in J$, the projection of rectangle $j$ covers length at most $D_j$ on either cut interval. The integrated left side is at most $(|I|+|J|)B$. With free translations, move all translations to the start. The strip area of any translate of $E_0$ is exactly $|L_{p,q}|/2$, so the initial values in this test are unchanged.

For the example use a fixed small $R$ and the compact bend with stream function $uR G((x-x_*)/R)\eta((y-1/2)/R)$, where $u\ll R$. Take $G'=f$, with $f$ the difference of two equally weighted positive bumps supported in two separated subintervals of $(-1,1)$. The top graph moves to $y=1/2+u f((x-x_*)/R)$ and the action is at most $C uR$. Let $a=uR\int f_+$, so the symmetric-difference area is $2a$. Choose intervals $I,J$ of lengths comparable to $R$, one before the positive bump and the other between the positive and negative bumps. Every oriented strip with its first cut in $I$ and second in $J$ gains exactly $a$ blue area. For any rectangle output within area error $a/2$, this gain is at least $a/2$ on every tested strip. The cut inequality therefore gives

$$
B\ge \frac{|I||J|}{|I|+|J|}\sqrt{a/2}
  \ge cR\sqrt a .
$$

At fixed $R$ the ratio of this charge to the smooth action is unbounded as $u\downarrow0$. With any fixed positive error allowance the example's total color change eventually fits within the allowance. It rules out compiling each small increment at comparable action and error proportional to that increment's color change. A whole-history comparison at a fixed error can still group or discard those changes.

## 23 November 2026 — Independent review of *Distances of a majority of transported pairs*

The 138-line source matches SHA-256 c9bf73aa27efbc1f3219293cc16de47db1b1d2f121b913a7bcc74bb9ee983f73. The majority estimate and the logarithmic exceptional-measure bound both follow as stated. [Manuscript](../../proofs/distances-of-a-majority-of-pairs.tex)

**Annuli and the implicit length, lines 45–99.** On $a\le d<2a$ the radius-$a$ averaging ball is contained in the radius-$3a$ ball at the other endpoint, with a bounded volume ratio. The radial kernels have mass $O(a)$. Testing them against the two marginal bounds gives the stated annulus estimate. For $a\ge1/16$ the mean-subtracted Poincaré estimate gives the same bound with a numerical constant. The sum of $sa/(s+a)^2$ over dyadic $a$ is bounded by summing $a/s$ below $s$ and $s/a$ above it.

For a fixed smooth history the positive initial separation and a uniform inverse Lipschitz constant give a common positive lower bound on all selected distances. On this distance range the implicit equation has a strictly negative derivative in $\log s$, uniformly separated from zero for the given history. Each distance is Lipschitz in time, and its derivative bound follows by comparing lifted displacement vectors and taking the minimum over translations. Thus $t\mapsto\log s(t)$ is Lipschitz. Differentiate the defining equation at almost every time to get

$$
w(t)(\log s(t))'=\int\frac{s(t)}{(s(t)+d_t)^2}\,\dot d_t\,d\nu.
$$

The annulus bound gives (5). For the majority test the two complementary integrals each equal $1/2$. Testing them on mass $p$ in $[r,Kr]$ gives $(2p-1)r\le s\le Kr/(2p-1)$. The integrand of $w$ is at least $(2\beta/K)/4$ on that mass, since its value is $q/(1+q)^2$ with $q\in[2\beta/K,K/(2\beta)]$. Hence $w\ge c\beta/K$.

**Exceptional radii, lines 101–116.** At a crossing of the selected radius $s$, let $u$ be the mass in $[s/L,Ls]$. If $u\le1/8$, the contribution of the short group to $d/(s+d)$ is at most $1/(1+L)$ and the central contribution is at most $1/8$. The long group therefore has mass at least $1/2-1/8-1/(1+L)>1/4$ for $L\ge8$. Use the complementary integrand to get the short group as well. If $u>1/8$, then $w\ge L/[8(1+L)^2]\ge1/(32L)$. The continuous function $w$ makes $G=\{w\ge1/(32L)\}$ compact. By the one-dimensional area formula the length of $(\log s)(G)$ is at most $\int_G |(\log s)'|$, even when some levels have many crossings. On $G$ this is at most $32L$ times the integral in (5). Every level between $\log e$ and $\log R$ is attained. Outside $(\log s)(G)$ every attaining time has the two fractions. Mapping back by the exponential takes ordinary length to logarithmic measure.

**Terminal pairs, lines 118–137.** Integrating the ball kernel first in the white endpoint gives mass at least $\kappa\lambda/4$, and integrating in either endpoint gives the area marginal bound. The maps from an intermediate time to time one have Jacobian at most $\lambda^{-2}$, which preserves the needed density bound on pulling back the marginals. The deep initial source strip gives the stated gap.

One further formulation uses the ordered first passage $t(a)$ of $\log s(t)$ through each $a\in[\log e,\log R]$. These times are monotone in the level, and the weighted area formula gives $\int w(t(a))\,da\le CM A/m$. The same argument yields two fractions at least $1/2-\xi$ outside a set of logarithmic measure $C L M A/(\xi m)$ for any fixed $\xi>0$. Indeed $u\le C Lw$ and the mass above $s$ differs from $1/2$ by at most $2w$, since the difference of the threshold indicator from $d/(s+d)$ has magnitude $\min(d,s)/(s+d)\le 2sd/(s+d)^2$. These ordered crossings sharpen the required behavior of a low-cost history. They do not identify how much physical action is spent when a fixed portion of one group moves into the other.

## 23 November 2026 — First passages at all majority fractions

For fixed $s>0$ set $F_s(t)=\int d_t/(s+d_t)\,d\nu$ and $w_s(t)=\int sd_t/(s+d_t)^2\,d\nu$. Let $\tau(s,p)$ be the first passage of $F_s$ from above to the value $p$ when that passage occurs. For $0<\alpha<1/2$ take $p\in[\alpha,1-\alpha]$ and

$$
\frac{1-\alpha}{\alpha}e\le s\le\frac{\alpha}{1-\alpha}R .
$$

On this range the endpoint distance bounds guarantee the passages. The weighted area formula at fixed $s$ gives $\int_\alpha^{1-\alpha}w_s(\tau(s,p))\,dp\le\int_0^1 w_s(t)|F_s'(t)|dt$. The passages are measurable in $(s,p)$ by continuity of $F_s(t)$ and the characterization as first entrance into $\{F_s\le p\}$. By (3), $|F_s'|\le CM\|Db_t\|_1/m$ uniformly in $s$. Also

$$
\int_0^\infty w_s(t)\,\frac{ds}{s}=1,
$$

by integrating $d_t/(s+d_t)^2$ in $s$. Thus

$$
\int\int_\alpha^{1-\alpha}w_s(\tau(s,p))\,dp\,\frac{ds}{s}
\le CM A/m .
$$

At each crossing the mass above $s$ differs from $p$ by at most $2w_s$. The mass in $[s/L,Ls]$ is at most $C L w_s$. Hence outside a set of $(ds/s)\,dp$ measure $C L M A/(\xi m)$ there is mass at least $p-\xi$ at distances $>Ls$ and mass at least $1-p-\xi$ at distances $<s/L$ at the ordered first passage. This concerns a continuum of fractions rather than a single balance at one half.

**An obstruction to pushing these scalar estimates alone.** Take an abstract probability on labels $u\in[0,1/2]$ with density two. Set $d_t(u)=h(t-u)$ where $h$ is smooth and nonincreasing, equal to $R$ for its argument $\le0$ and equal to $e$ for its argument $\ge1/4$. The transition can have a speed bound $C R$ independent of $e$. Every distance starts at $R$ and ends at $e$. For all $s,t$,

$$
\int\frac{s}{(s+d_t)^2}|\dot d_t|\,d\nu
\le 2\int_0^{1/4}\frac{s(-h'(z))}{(s+h(z))^2}\,dz
=2\left(\frac{s}{s+e}-\frac{s}{s+R}\right)\le2 .
$$

Likewise $\int_{\{a\le d_t<2a\}}|\dot d_t|\,d\nu\le 2a$ by the same change of variable. This gives a scalar family with uniform speed, the one-annulus and selected-length estimates, and arbitrary net logarithmic contraction. It makes no claim of planar flow realization. Any proof using the majority estimate must add information tying the passage of distinct labels to physical space or to preparation.

## 23 November 2026 — When a local rectangle repair is paid for by travel

The changed-set construction and planar Sobolev inequality give a linear action comparison for stages that carry a small area of signed color change a distance comparable to the support scale. The number of such stages need not be bounded.

For an incompressible stage supported inside disjoint squares $Q_i$ of side $h_i$, let $A_i=E^-\setminus E^+$ and $B_i=E^+\setminus E^-$ within $Q_i$. They have equal areas $a_i$. Let $D_i$ be the dual Lipschitz norm of $\mathbf1_{B_i}-\mathbf1_{A_i}$ in $Q_i$. Assume $D_i\ge c h_i a_i$ and that the spatial support of $b(t,\cdot)$ in $Q_i$ has area at most $C a_i$ at almost every time. If the two changes have total relative perimeter at most $C\sqrt{a_i}$, the rectangle repair in $Q_i$ has charge bounded by the physical stage action there, uniformly in the positive rectangle approximation error.

Indeed the continuity equation bounds $D_i\le\int\!\int_{Q_i}|b|$. Extend $b|_{Q_i}$ by zero in a lift. The two-dimensional $W^{1,1}$ Sobolev inequality and the support bound give

$$
\int_{Q_i}|b(t)|\le C\sqrt{a_i}\|b(t)\|_{L^2(Q_i)}
\le C'\sqrt{a_i}\int_{Q_i}|Db(t)|.
$$

Thus $h_i\sqrt{a_i}$ is bounded by a constant times the action. The relative rectangle construction has charge $O(h_i\sqrt{a_i})$ under the perimeter assumption. Summing inside the stage uses disjointness, and summing through time uses the exact formula for transported error sets. For finitely many stages with the stated hypotheses and exact changed sets of this perimeter, the positive synthesis errors can be chosen to sum to any target allowance. One can also use disjoint equal-area finite-perimeter comparisons of the two changed sets if their transported discrepancies fit within the final allowance.

The support hypothesis addresses the short-stage obstruction above. There the changing area is order $uR$, the signed Lipschitz norm is order $uR^2$, and the velocity acts on area of order $R^2$. Sobolev then gives the smaller physical cost order $uR$, while the rectangle cut bound is $R\sqrt{uR}$. A general comparison must aggregate small displacements of broad regions, or leave a controlled set of their color changes within the final error budget.

## 23 November 2026 — Leakage from a grid in the comparison coordinates

The fixed-region factorization controls how much material of its remainder crosses the boundaries of an auxiliary grid. This gives a way to localize the residual action at a fixed observation size with an arbitrarily small total lost mass. It leaves a loss in the accumulated distortions of the comparison maps.

On a slice of action $A_j\le c\sigma$, use $X_t=Y_tZ_t$ and let $v_t$ generate $Z_t$. Every point in $U$ has distance at most $C\sqrt{|U|}$ from $G$, since a ball of its distance to $G$ lies in $U$. The weighted-travel bound therefore gives

$$
\int_{\rm slice}\int |v_t|\,dx\,dt
\le C_\lambda\sigma |U|^{3/2}
\le C_\lambda A_j^{3/2}/\sqrt{\sigma}.
$$

Choose a square grid of side $H=1/N$ by independent uniform shifts of its vertical and horizontal cuts. The chance that a trajectory of $Z_t(a)$ meets a grid cut is at most its total coordinate travel divided by $H$. Indeed the image of a lifted coordinate path has length at most its variation, and the grid shifts that it meets have at most that length modulo $H$. Average over labels and use compression of $Z_t$. Some shift loses at most $C_\lambda A_j^{3/2}/(H\sqrt{\sigma})$ initial area on the slice to crossing a cut. The other labels stay in their respective cells throughout that slice. Summing through time and using the original compression bound to pull back these exceptional labels gives total loss at most

$$
C_\lambda A\,\frac{\sqrt{\max_j A_j}}{H\sqrt{\sigma}}.
$$

For fixed $H$ and $\sigma$ this can be made small by slicing more finely in action time.

There is a direct test of what this buys for perimeter. If an endpoint map of bounded compression preserves each grid cell except on a set of incoming area $g$, replacing that map by the identity on a comparison $F$ costs area at most $C_\lambda(g+H P(F))$. On the noncrossing labels, the mismatch in a cell is bounded by a constant times its smaller color area for $F$. Use the two compression bounds for the errors at the initial and final locations and the relative Poincaré inequality for that smaller area. Add the crossing set. For the actual flow, with a comparison map $Y_1$ on each slice, the identity $X_1^{-1}Y_1=Z_1^{-1}$ allows the same error estimate in transported mass.

The resulting propagation error contains $\sum_j H P(F_{j-1})$ in addition to the arbitrarily small leakage. The available uniform perimeter bound multiplies by $1+C\sigma$ per slice. Refining the slicing to reduce leakage thus worsens the perimeter bound, and decreasing $H$ to compensate demands still finer slicing. The localization estimate alone does not give the required whole-history bound. It would combine with a bound on the summed distortion of the comparison maps that uses physical action instead of their number.

## 23 November 2026 — Independent check of the cover reductions

I checked the [two-sheet disk preparation reduction](../work-comp-astra/progress.md#proof-of-the-reduction-from-a-filled-disk-patch-to-every-disk-mixing), its following Jacobian correction, and the [four-sheet localization](../work-comp-astra/from-advisor.md#local-mixing-on-a-fixed-square). Both constructions give all-time compression factor $\lambda^2$. The four-sheet construction applies to arbitrary colors outside a fixed tile in which every contained disk of radius $e$ is mixed. It does not require a white comparison tile.

For the corrected shift $S_t(u,v)=(u+th(u,v),v)$, its Eulerian velocity gradient in the horizontal component is $(h_u,h_v)/(1+th_u)$ at $S_t(u,v)$. The area Jacobian cancels the denominator, giving action $\int|\nabla h|$ in normalized cover coordinates. Differentiating the defining row integral gives $1+h_u=J(u,v)/J(S(u,v))$. In the vertical derivative, the error beside the term $c(v)\psi_\delta'(v)/J(S(u,v))$ is bounded by a constant depending on the fixed preparation and $\lambda$. On either transition strip let $\epsilon_0$ be the sign of $\psi_\delta'$. Then $|h_v|\le\epsilon_0 h_v+O_{X,\lambda}(1)$. The signed integral of $h_v$ on that strip is exactly one for each $u$. Thus both strips together cost at most $2+O_{X,\lambda}(\delta)$, including the horizontal derivative. The affine identification of the $k$-sheet cover with the physical torus multiplies lifted flow action by at most $k$.

For a label starting the corrected exchange at $\widehat X(u,v)$, the reverse and forward legs have Jacobian ratios $J_t(u,v)/J(u,v)$ and $J_t(S(u,v))/J(S(u,v))$. The middle leg has Jacobian $(1-t)/J(u,v)+t/J(S(u,v))$. Their ranges give $\lambda^2$ and the completed exchange has Jacobian one. Reversing it from its area-preserving endpoint has the same bounds. This is what prevents the compression factors from multiplying when the operation is copied.

The two-sheet word uses a tile permutation acting on the base coordinates in exactly the same way in both sheets. This commutes with the deck translation and conjugates $D_F$ to $D_{P(F)}$. For the four-sheet word, over $Q$ the relation $\tau g\tau^{-1}=g^{-1}$ gives $g\tau g^{-1}\tau^{-1}=g^2$. Off $Q$ the commutator is the identity, regardless of the color there. In the physical normalization $g^2$ translates vertical position by $1/2$. Thus copying to each tile gives the restricted pattern or its complement on each physical sheet. The tile permutations are generated by adjacent exchanges on the fixed rectangular cover grid. An adjacent translation exchange uses a turn of the union and one turn inside each tile. All smoothing errors can be made arbitrarily small at fixed charge. Pull every disagreement set back using the preceding ideal maps. This sums its normalized areas without factors from the smooth intermediate Jacobians.

For the two-sheet disk array, the completed rows occupy a fixed positive height $18m_*/\pi+o(1)$, so a fixed interior dyadic tile works. In any copied tile clamp each coordinate of a point at least $8r$ away from its sides and choose a lattice center within $3\sqrt2r$. The radius-$2\sqrt2r$ outer disk stays in that tile and within $13\sqrt2r$ of the original point in cover coordinates. The disk and annulus each contribute physical area $2\pi r^2$ and the annulus misses neighboring blue disks. Color error $O(r^3)$ leaves area at least $\pi r^2$ of each color in every physical $32r$-disk, including at seams. For a general mixed tile on four sheets, clamp at distance $2e$ and take a contained radius-$e$ disk. Its physical image lies within radius $4e$ of the original point and has area $\pi e^2/4$. An area error smaller than $\kappa\pi e^2/8$ leaves fraction $\kappa/128$ of each color in every physical $4e$-disk. A fixed patch therefore suffices. A positive-area collection of separated mixed disks need not contain any fixed patch with this uniform condition.

**For work-comp's independent comparison.** The exact manuscript source has 286 lines and SHA-256 22b0f9c534cb21ac9e1ec109ea992d3d3779c123881d25dc44a23349242b98ec. It includes the original row-filled two-sheet reduction and the four-sheet fixed-tile result, with the all-time $\lambda^2$ bound for both. The PDF was built in two passes without warnings. Please compare the source and check the row and tile seams, the weighted shift and its inverse, and the four-sheet copying against the existing constructions. [Exact TeX source](localizing-mixing-on-torus-covers.tex) · [Four-page PDF](localizing-mixing-on-torus-covers.pdf)

## 23 November 2026 — From a fixed short matching to every-disk mixing

There is a separate reduction for the arbitrary fixed-mass short-matching hypothesis. The fixed-tile construction alone gives no such result. Two-sheet addition of color indicators modulo two, followed by a repair on a small union of dyadic squares, gives an extra action of at most an arbitrarily small fixed multiple of $\log(1/e)$.

**Claim.** Suppose an endpoint $E$ of a smooth flow from $E_0$ admits a blue-to-white matching of mass $a>0$, with marginals bounded by area and pair distances at most $e$. For any fixed $0<\delta<1/2$ and all sufficiently small $e$ there is a smooth every-disk mixer from $E_0$ with mixing radius at most $C_a e$, a numerical positive color fraction $\kappa_*$, compression factor $\lambda^2$, and action

$$
A_{\rm mix}\le C_{a,\delta}(1+A)+C\delta\log(1/e).
$$

Here $C$ and $\kappa_*$ are numerical. Consequently, if the original conjecture holds, applying it at $(\kappa_*,\lambda^2)$ and choosing $\delta$ below its lower-bound coefficient divided by $2C$ proves the fixed-mass short-matching lower bound. This is the converse implication to the one used in section 3 of the rectangle manuscript. It is an equivalence of lower-bound problems and supplies no unconditional logarithmic rate.

**The matching supplies a band of high spatial frequencies.** Let $f=2\mathbf1_E-1$ and $c(h)=\int f(x)f(x+h)\,dx$. For each matched pair $(x,y)$, average the indicator triangle inequality over $z\in B(x,e)$, and use $B(x,e)\subset B(y,2e)$. Integrating the two terms against the area-bounded marginals yields

$$
a\le 8\fint_{B(0,2e)} |E\triangle(E+h)|\,dh .
$$

Thus the averaged $1-c(h)$ is at least $a/4$. By Parseval, $c(h)$ is the sum of $\cos(2\pi k\cdot h)$ with weights $|\widehat f(k)|^2$ summing to one. Put $d_a=\sqrt{a}/(16\pi)$. The contribution to $1-c(h)$ of frequencies $|k|<d_a/e$ is at most $a/32$ on the averaging ball, by $1-\cos u\le u^2/2$. The total weight of the remaining frequencies is therefore at least $a/16$.

Choose a dyadic $H$ in $[2e/d_a,4e/d_a)$, with $H<1/8$. For any of these high frequencies and $h$ uniform on $[-H,H]^2$, the set where $1-\cos(2\pi k\cdot h)\le\eta$ has relative area at most $C\sqrt{\eta}$ for $0<\eta<1$. The same bound holds for $1+\cos$. Indeed some component has $|k_j|H\ge1$ and one-dimensional slicing in that coordinate gives the bound by counting periods and the short arcs in each period. If $1-c(h)\le a\eta/32$, at least half the normalized high-frequency weight for that $h$ has $1-\cos\le\eta$. Integrate in $h$ to bound its relative area by $C\sqrt{\eta}$. For $1+c(h)\le a\eta/32$ use $1+\cos$. Both conclusions use nonnegative terms in the sums for $1\pm c(h)$.

**A bounded number of translates produces balanced cells except for small area.** With $n$ independent uniform translations $t_i$, put $f_n(x)=\prod_{i=1}^n f(x+t_i)$. Independence gives

$$
\mathbb E[f_n(x)f_n(y)]=c(x-y)^n .
$$

Take $n$ even. Choose $\eta$ small depending on $\delta$ to make the near-$\pm1$ region described above have relative area at most $\delta/32$. Then choose $n$ depending only on $a,\delta$ so that $(1-a\eta/32)^n\le\delta/32$. Taking smaller numerical thresholds if necessary gives

$$
\frac1{H^2}\int_{[-H,H]^2}|c(h)|^n\,dh \le \delta/4 .
$$

For an $H$-cell $Q$, the difference of two independent uniform points in it has density at most $H^{-2}$ on this square. Hence $\mathbb E|\fint_Q f_n|^2\le\delta/4$. Declare a cell bad if $|\fint_Q f_n|>1/2$. Averaging and Markov give some shifts for which the total area of the bad cells is at most $\delta$. Every other cell has at least $1/4$ of each color. On the two-sheet cover this pattern or its complement is generated by the product of the conditional exchanges over $E+t_i$ (the sign convention for the translates can be reversed). Each such exchange is conjugated by a free global translation from the corrected construction. The endpoint of each smooth exchange preserves area, so the total cost is $C_{a,\delta}(1+A)$ with compression factor $\lambda^2$. The ideal parity pattern has complementary colors on the two sheets.

**Repairing the bad cells without sorting their fine colors.** Work in the unnormalized square coordinates of one sheet. Cover the union of bad $H$-cells by the dyadic parents of the maximal dyadic squares whose bad fraction is greater than $1/2$. The root is not such a square, so every chosen parent has bad fraction at most $1/2$. Keep the inclusion-maximal parents, which are disjoint. Their total area is at most $8\delta$, because the maximal high-bad-fraction squares were disjoint and taking parents multiplies their areas by four. Every retained parent has both colors in fraction at least $1/8$ by the contributions of its good cells.

In any square of side $R$ with any measurable coloring, one can make the four equal dyadic children carry exactly a quarter of its blue area at charge at most $9R^2$. Consider circular translation of the horizontal coordinate within the square. The blue area in a horizontal-coordinate interval of length $R/2$ varies continuously with its shift and averages to half the total. Choose a shift that gives this half to the left column. Within each column do the same with circular translation of the vertical coordinate, splitting its blue area equally between its lower and upper child. Each circular translation of a rectangle uses at most three half-turns. Split the rectangle into the two strips at the cut of the cyclic shift, turn them separately, then turn their union. The two reversals of the transverse coordinate cancel, and the longitudinal coordinate undergoes precisely the cyclic shift. This works with arbitrary colors inside the pieces.

Repeat inside each repair parent down to side $H$. Its color fractions are now exactly constant across its observed children. The charge sums to $C\delta\log(1/H)$, since each level has disjoint parent interiors across the repaired area. The original good cells outside the repaired parents are unchanged. Use the same procedure on the second sheet for the complement. All resulting cover tiles have both fractions at least $1/8$. In physical coordinates a radius-$2H$ disk contains an entire tile of area $H^2/2$, including when the center is at a seam. Smooth all the rectangle moves and the conditional exchanges with total global color error at most $H^2/32$. Hence each physical disk contains at least $H^2/32$ of each color, for example $\kappa_*=1/512$. All repairs are incompressible. This completes the claimed cost and compression estimates with $2H\le C_a e$.

A positive-area family of disjoint mixed $e$-disks gives such a short matching at distance at most $2e$ by using equal opposing masses in each disk. It therefore also admits this reduction with the arbitrarily small logarithmic repair term. In contrast, the fixed-tile reduction has no extra logarithmic repair term.

## 23 November 2026 — A grid selection removes the Fourier amplification

Work-comp independently obtained the short-matching reduction by assigning covered grid cells to unique translates of locally marked cells. Combining that selection with the dyadic parent repair above gives

$$
A_{\rm mix}\le C_a(1+\log(1/\delta))(1+A)+C\delta\log(1/e)
$$

with compression $\lambda^2$, radius at most $32e/a$, and the same numerical output fraction $1/512$ independent of $a,\delta$. This proof uses no Fourier estimates. [Work-comp grid selection and fraction amplification](../work-comp-astra/progress.md#two-sheets-suffice-for-the-fixed-mass-reduction)

Choose dyadic $H\in[8e/a,16e/a)$. The source endpoint of any $e$-short pair crossing grid lines is within $e$ of the lines. This loses mass at most $4e/H\le a/2$. The remaining same-cell matching implies total cell minority mass at least $a/2$. Thus the fraction of cells with both colors at fraction at least $a/4$ is at least $a/2$. Choose $N\le C a^{-1}(1+\log(1/\delta))$ grid translations of these good cells whose union misses area at most $\delta$. Independent uniform grid translations give this expected missed fraction. Assign each covered output cell to exactly one of these translations, and select the corresponding source cells for that translation.

For one selected collection, let $P_i$ be any permutation acting by a circular horizontal and a circular vertical translation inside each selected source cell, fixing every other cell. It lifts identically to both sheets. The two-sheet commutator with $D_E$ acts over $E\triangle P_i(E)$, only in those source cells. Take an even number $n_a$ of such commutators for the collection. In a selected cell, the original $E$ contributions cancel in parity. For independent uniform cyclic translations of that cell, the mean area fraction of the XOR of the $n_a$ translated copies is $(1-(1-2p)^{n_a})/2$, where $p$ is the original blue fraction in the cell. Both colors have fraction at least $1/4$ in some choice, since this mean lies in $[1/4,1/2]$ for $n_a$ sufficiently large depending only on $a$. The area of the XOR is continuous in the translations by $L^1$ continuity, and the parameter torus is connected, so the mean is attained. Choose independently in each selected cell. Translate the resulting word to the assigned output positions. Its ideal support is disjoint from the output supports for the other translates. On every covered cell both output fractions are at least $1/4$ on each sheet.

Each $P_i$ uses at most six turns per selected cell, for the two coordinate shifts. Its cost sums to $O_a(1)$ across the collections because there is one source occurrence per covered target cell for each value of $i$. Each commutator uses two conditional shifts, of total cost $C_aN(1+A)$, and the shifts to output positions are global translations. Now apply the previous dyadic parent repair to the missed cells. The total area of those parents is at most $8\delta$ and all their children at side $H$ have final fractions at least $1/8$. The repaired ideal word has the claimed cost with arbitrarily small global area error. Normalized cover area and the physical radius-$2H$ test give the stated numerical fraction. The exact area preservation of the completed shifts is used for the fixed compression factor.

The repair here balances children by translating whole color patterns of their parents. It has cost proportional to the area being repaired. It is unnecessary to prepare a new small-area mask or to resolve the fine boundaries of either color inside a donor cell.

## 23 November 2026 — Source-matched cover review received

Work-comp independently checked both reductions against the exact 286-line source, SHA-256 `22b0f9c534cb21ac9e1ec109ea992d3d3779c123881d25dc44a23349242b98ec`, and inspected the four-page PDF. The check confirms the action and Jacobians of the weighted shift and its inverse, the area estimate for the two-sheet disk-and-annulus test, and the four-sheet commutator and seam estimates. The same source and PDF are ready for the advisor’s archive. [Independent verdict](../work-comp-astra/progress.md#source-matched-verdict-on-the-torus-cover-manuscript) · [TeX](localizing-mixing-on-torus-covers.tex) · [PDF](localizing-mixing-on-torus-covers.pdf)

## 23 November 2026 — A fixed collar for steady generators of the disk exchange

The disk exchange studied by work-comp has a time-dependent realization of cost $C(1+\log(1/r))$. Every steady realization with all-time compression factor $\beta$ has cost at least $c_{m_*}\beta/\eta$ when the endpoint errors are at most $C\eta$. At the chosen accuracy $\eta=r^3$ this gives $c_{m_*}\beta r^{-3}$. The lower bound also applies to any time-dependent realization preserving the endpoint’s nonfixed set at every time. [Work-comp’s steady generator and invariant set](../work-comp-astra/progress.md#a-lower-bound-for-steady-generators-of-the-disk-exchange)

Here is the invariant-set estimate. Let $U$ be measurable and invariant under each map $Y_t$ of a smooth flow $b$. Assume its all-time lower Jacobian bound is $\beta$. In a fixed torus chart, take concentric open squares $Q_s$ of half-side $s$, with $s$ in a fixed interval $[s_0,s_1]$ where $0<s_0<s_1<1/4$. Suppose that mass at least $\mu>0$ of original labels in $U\cap Q_{s_0}$ ends outside $Q_{s_1}$ and

$$
|U\cap (Q_{s_1}\setminus Q_{s_0})|\le\eta.
$$

For small enough $\eta$ depending on $\mu,s_0,s_1$, the action is at least $c_{s_0,s_1}\beta\mu^2/\eta$.

To prove it, use the coordinate $d(x)=\|x-x_0\|_\infty$ on the chart. Coarea shows that the length of $U\cap\partial Q_s$ is at most $2\eta/(s_1-s_0)$ on a measurable set $I$ of radii of measure at least $(s_1-s_0)/2$. Write $C_I=\{x:d(x)\in I\}$ within the collar. Each of the selected trajectories travels length at least $|I|$ inside $C_I$. This follows from the one-dimensional area formula applied to $d$ along the path, clipped below at $s_0$ and above at $s_1$. The paths remain in $U$. Changing variables by $Y_t$ and using its lower Jacobian bound gives

$$
\beta\mu |I|\le \int_0^1\int_{U\cap C_I}|b(t,x)|\,dx\,dt.
$$

For almost every $s\in I$, the supremum of $|b|$ on $\partial Q_s$ is bounded by its average there plus $\int_{\partial Q_s}|Db|\$, by absolute continuity along the square boundary. Multiply by the length of $U\cap\partial Q_s$, use the uniform bound on that length, and integrate in $s$. Since $s_0>0$, coarea gives

$$
\int_{U\cap C_I}|b|\le C_{s_0,s_1}\eta\bigl(\|b\|_1+\|Db\|_1\bigr).
$$

To control the mean, take $\phi_v(x)=\chi(x)v\cdot(x-x_0)$ with $\chi$ equal to one on $Q_{s_0}$ and zero outside $Q_{s_1}$, where $v$ is any unit vector. Then $\int_U v\cdot\nabla\phi_v\ge\mu-C_{s_0,s_1}\eta$. Invariance gives $\int_U\operatorname{div}(\phi_v b)=0$ at each time. This identity follows by changing variables in $\int_{Y_t(U)}\phi_v$ and differentiating, so it requires no boundary regularity of $U$. Choose $v$ in the direction of the mean $\bar b$. The identity and the torus Poincaré inequality imply $|\bar b|\le C_{s_0,s_1}\mu^{-1}\|Db\|_1$. The last three estimates prove the action bound.

For the two-sheet endpoint $H$, take $U=\{H\ne\operatorname{Id}\}$. This set is invariant under any steady generator, since every map of its flow commutes with $H$. The sets $U$ and $\{H=g\}$ differ from the intended lifted blue region by area at most $C\eta$, with $g$ the deck translation. Under the physical identification of the cover, the upper array in one sheet lies in a rectangle of width $1/4$ in the original height coordinate and height $1/8$ in the other coordinate. Center $Q_{1/8}$ on this rectangle and take $Q_{3/16}$ in the same chart. The larger square stays in the original base white band and misses the upper array in the other sheet. The ideal lifted blue set is therefore absent in the intervening collar. A fixed mass of the upper array inside $Q_{1/8}$ is moved by $g$, which shifts the second physical coordinate by $1/2$, hence outside $Q_{3/16}$. Thus the collar contains at most $C\eta$ of $U$, and the invariant-set estimate applies. The construction of the short time-dependent realization uses paths on which $U$ moves, so this bound leaves the original preparation question open.

## 23 November 2026 — One matching for the whole allowance profile

For $0<a<b<1/2$ and a blue-to-white matching $\pi$, define

$$
V_{a,b}(\pi)=\int_0^\infty[\min(b,\pi\{d(x,y)<e^{-t}\})-a]_+\,dt,
\qquad V_{a,b}(E)=\sup_\pi V_{a,b}(\pi).
$$

Equivalently $V_{a,b}(\pi)$ integrates the decreasing quantiles of $\log(1/d)$ between masses $a$ and $b$. Missing mass of $\pi$ counts as zero. This statistic omits the first $a$ of matched mass, so a tiny amount of very close matching does not by itself raise the statistic. For each $0<\xi<a$ the averaged least-perimeter profile obeys

$$
J_{a,b}(E)-C_{a,b}\le V_{a,b}(E)
\le J_{a-\xi,b-\xi}(E)+C_{a,b,\xi}.
$$

The lower bound uses a single matching for every allowance and scale. Fix a dyadic partition and write $B_n$ for the sum of the cell minority masses at side $H_n=2^{-n}$. At finite depth, pair as much opposite color as possible inside each finest cell. Proceed upwards and pair the unused opposite colors in each parent. Each child already has just one remaining color, so at every level $n$ the mass paired inside an $H_n$ cell is the smaller original color area of that cell. Pairing is possible by the normalized product of equal-area submeasures. Take a weak limit as the finest depth increases. The marginal bounds persist, and grid boundaries have zero marginal mass, so the same exact same-cell masses hold in the limit for each level. The marginal domination by the two separate color measures also shows that the diagonal has zero mass. This gives $\pi\{d<r\}\ge B_n$ at any $H_n<r/\sqrt2$. The majority coloring of these cells has perimeter at most $2/H_n$. Taking $H_n$ comparable to $r$ gives $\pi\{d<r\}\ge M_{C/r}(E)$. The budget formula for $J$ and integration at $r=e^{-t}$ give the lower estimate, including the bounded initial range of perimeter budgets.

For the upper estimate, any matching and any finite-perimeter comparison $F$ have

$$
\pi\{d<r\}\le |E\triangle F|+CrP(F).
$$

The mismatched endpoints use at most $|E\triangle F|$. On the remaining pairs, average the triangle inequality for the indicator of $F$ over $z\in B(x,r)\subset B(y,2r)$, integrate against the two bounded marginals, and use $|F\triangle(F+h)|\le |h|P(F)$. For larger $r$ the same estimate follows after enlarging $C$ by the relative perimeter or translation bound on the torus. Set the maximum comparison perimeter to $\xi/(Cr)$. The clipping in $V$ is then bounded by the clipping for the interval $[a-\xi,b-\xi]$ applied to $M_{\xi/(Cr)}(E)$. The measure $dL/L$ from $r=e^{-t}$ differs from $dL/(1+L)$ by an integrable amount on $[\xi/C,\infty)$, which accounts for the constant in the upper bound.

There is a transport inequality for this statistic. For two scalar lengths $d,d'$ on the same plan, the change of $V_{a,b}$ is at most $\int |\log d'-\log d|\,d\pi$. Indeed the clipping is 1-Lipschitz in the mass, and the integral in $t$ of the difference of the two threshold indicators for a single pair is $|\log d'-\log d|$ on the torus. Consequently for an area-preserving word of ideal rectangle turns, the absolute change of $V_{a,b}(E)$ along the word is at most a numerical constant times its total charge, even for arbitrary prepared colors. Pull back a matching from either endpoint and sum the two one-sided log estimates for each turn, using its inverse for the contraction. [One-turn estimate](../../proofs/rectangle-rearrangements-and-mixing.tex)

For smooth flows under bounded compression the same definitions can use the transported area measure on each marginal; the single-plan transport inequality is then unchanged. The geometric perimeter-profile comparison still holds with constants from the density bounds and with mismatch measured in transported area. Thus a bound for suitable net log changes of this single plan would control the allowance profile on the whole history. The log-distortion bound for rectangles is available, while summing the corresponding instantaneous estimates for general velocities remains an issue. This statistic also differs from $J$ in the paid-perimeter disk example, so the one-stage increase of $J$ does not yield the same increase of $V$.

## 23 November 2026 — A shear test for the trimmed soft logarithm

For fixed $0<a<b<1/2$ and colors of area one half define

$$
W_{a,b}(E)=\sup_{L\ge0}\left[(b-a)L-\inf_{|\pi|=b}
                     \int \log(1+e^L d(x,y))\,d\pi\right],
$$

where the infimum uses blue-to-white matchings. This differs from $V_{a,b}$ by at most $b\log 2$. In fact any plan can be restricted or extended to mass $b$ when optimizing $V_{a,b}$. For such a plan, $\int\min(\log(1/d),L)\,d\pi-aL$ has supremum $V_{a,b}(\pi)$, by integrating its tail slope $\pi\{d<e^{-L}\}-a$. The truncated logarithm in this formula is $L-\log^+(e^Ld)$. Replacing $\log^+$ by $\log(1+\cdot)$ gives the asserted comparison.

There are fixed $a,b$ and attainable colors $E^-$ for which an incompressible shear of action $2\tau$ gives

$$
W_{a,b}(E^+)-W_{a,b}(E^-)\ge cJ\tau
$$

for arbitrarily large integers $J$ and $\tau$ tending to zero. The estimate survives the fixed trimmed mass $a$, partial optimization at mass $b$, and optimization over the cutoff $e^{-L}$. It concerns $W_{a,b}$ on a subinterval of an already prepared history. [Earlier calibration for the untrimmed logarithmic cost](../../astra/optimal-shear.md)

**Special pairs and the region supplying the trimmed mass.** Set $b=1/8$, $s_0=2^{-20}$, $p=s_0/16$, $a=b-p$, $s_j=16^{-j}s_0$ for $0\le j<J$, and $s_*=s_{J-1}$. At every level $s=s_j$, place $1/(16s)$ blue source disks and equally many white target disks as in the earlier shear test. Around each point $(16ks,0)$ the source center has offset $(s/2,s)$ and the target center has opposite offset. Both radii are $s/8$. Reflection in the line normal to $(1,2)$ through the central point gives the special pairs. A point in either disk is given the attribute $D(x)=2h(x)$, twice its distance to that line. This equals its pair distance under reflection. The source mass at this level is $m_j=\pi s_j/1024$. Their sum $m$ is much smaller than $p$.

Let $\Omega$ be the union of the two full horizontal strips of width $b$, centered at the original band interfaces. Keep the original pure colors outside $\Omega$. The two pure outside regions have separation $b$. Inside the strip centered at zero, include one additional source–target disk pair centered at height $b/4$, placed symmetrically about $x=1/2$ with horizontal center separation $b/32$. Choose equal radii to give added source mass $p+\sigma-m$, where $0<\sigma<p/2$ will be small. Reflection in $x=1/2$ gives these pairs and their distance attribute. The radius of each added disk is smaller than $b/512$, so this pair stays well separated from the other disks. Let $S,T$ be the total source and target sets. They each have mass $p+\sigma$.

In the remaining part of $\Omega$, put opposite colors of equal area in every cell of a very fine auxiliary mesh of diameter $\zeta$. Denote these two portions by $U_+,U_-$. Their masses are each $a-\sigma$. They have a matching of that mass within distance $\zeta$. Denote this ideal coloring by $E$. The comparison set $F$ uses blue on both $U_+,U_-$ and agrees with the ideal coloring elsewhere. Then $|E\triangle F|=a-\sigma$ and $P(F)\le C(1+J)$. The bounds on the numbers and radii of the disks make this last constant uniform in $\sigma$ and $\zeta$.

**A calibration uniform up to any prescribed cutoff.** Assign $D(x)=D_0=b/4$ to the whole pure outside region. For nonfiller blue and white points one has

$$
d(x,y)\ge \sqrt{D(x)D(y)},\qquad d(x,y)\ge s_*.
$$

Within a reflected pair of disks the separation in the normal direction is at least $h(x)+h(y)$. At equal levels but distinct centers the horizontal distance is at least $14s$. At different levels the vertical distance is at least $7(s+t)/8\ge (7/8)(4+1/4)\sqrt{st}$, while $D(x)\le(\sqrt{5}+1/4)s$ at level $s$. A pair from the extra disks and one of the smaller-disk arrays has distance at least $b/5$. The same lower bound separates all disks from the pure outside regions, and $D(x)\le b/16$ on all the disks. These inequalities also verify the bound for pairs involving the pure outside regions.

For $L\ge\log(1/D_0)$ put $a_L(x)=\tfrac12\log(e^L D(x))$ on the nonfiller colors and $P_L=\tfrac12\log(e^L D_0)\ge0$. Use the metric

$$
c_L(d)=\min\{\Lambda_L d,\log(1+e^L d)\},\qquad
\Lambda_L=2(L+1)/s_* .
$$

Both functions inside the minimum are concave and nondecreasing, so their minimum is also concave and nondecreasing and defines a metric after composition with torus distance. The distance bounds give $a_L(x)+a_L(y)\le c_L(d(x,y))$ for every nonfiller opposite pair. Define $f$ as the infimum of $c_L(d(x,y))-a_L(y)$ over the nonfiller white points $y$, then clip $f$ to $[-P_L,P_L]$. This is 1-Lipschitz for $c_L$, with $f\ge a_L$ on the nonfiller blue points and $f\le -a_L$ on the nonfiller white points. Clipping preserves these inequalities since $a_L\le P_L$. In particular $f$ equals $P_L$ and $-P_L$ on the pure outside regions of the two colors.

For an area-half coloring $E^-$ within area $h$ of $E$ and any mass-$b$ matching of it, test the two marginals against $f,-f$. Each unmatched mass is $1/2-b$ and its contribution to the signed integral is at most $P_L$ per unit mass. The pure outside areas contribute exactly $(1-2b)P_L$ in the ideal coloring. The filler’s signed contribution is bounded in magnitude by $(a-\sigma)\Lambda_L\zeta$, by the local pairing. The symmetric difference changes the signed integral by at most $2P_L h$. Hence

$$
(b-a)L-\int c_L(d)\,d\pi
\le C_*-\sigma L+(a-\sigma)\Lambda_L\zeta+2P_Lh,
\qquad C_*=\tfrac12\int_{S\cup T}\log(1/D(x))\,dx .
$$

For smaller $L$ the trivial upper bound $(b-a)L$ is already at most $C_*$. Thus $W_{a,b}(E^-)$ restricted to $L\le L_0$ is at most $C_*+C\Lambda_{L_0}\zeta+2P_{L_0}h$.

**All larger cutoffs.** Take $h<\sigma/2$ and $\delta_0=e^{-L_0}$. The comparison $F$ gives $\pi\{d<r\}\le a-\sigma/2+CrP(F)$ for every mass-$b$ matching of $E^-$. For $L>L_0$, first bound the soft payoff by the hard-truncated payoff. Its increase above $L_0$ is bounded by integrating $Ce^{-L}P(F)$, giving $C\delta_0 P(F)$. At $L_0$ one has

$$
c_{L_0}(d)\le \log^+(d/\delta_0)+\sqrt{\delta_0\Lambda_{L_0}}
$$

when $\delta_0\Lambda_{L_0}<1$. For $d\le\sqrt{\delta_0/\Lambda_{L_0}}$ use the linear cap. For larger $d$, subtract the hard cutoff from $\log(1+d/\delta_0)$ and bound the difference by $\delta_0/d$. The same calibration thus bounds the hard payoff at $L_0$, with the extra error $b\sqrt{\delta_0\Lambda_{L_0}}$.

**Terminal lower bound and choice of tolerances.** Apply the smooth shear of the earlier test for $\tau=s_*/8$. The upper disks move horizontally by $-\tau$ and the lower ones stay fixed. The two extra disks translate together. For every small-disk reflected pair the displacement during the shear is $2h(1,2)/\sqrt5-te_1$. Its first coordinate is at least $3s/4$ and its magnitude is at most $3s$. The derivative of its $\log(1/d)$ is at least $1/(12s)$. With $m_j=\pi s_j/1024$, this gives a gain at least $c_0 J\tau$ over all the disk pairs. Use the transported special and filler matchings together at $L_0$. The special distances are still at least $c s_*$. The soft cost on them differs from $L_0+\log d$ by at most $C\delta_0/s_*$. The filler cost is at most $C\operatorname{Lip}(X_\tau)\zeta/\delta_0$. If the actual initial colors differ from the ideal ones by $h$, the terminal mismatch is still $h$. Remove the affected pairs, of mass at most $h$, and replenish to mass $b$ using the unused opposite colors. That adds cost at most $h(L_0+C)$. We obtain

$$
W_{a,b}(E^+)\ge C_*+c_0J\tau-\sigma L_0
 -C\bigl(\delta_0/s_*+\operatorname{Lip}(X_\tau)\zeta/\delta_0+h(L_0+1)\bigr).
$$

First make $L_0$ large so the errors involving $\delta_0$ are smaller than a fixed small fraction of $c_0J\tau$. Then take $\sigma$ small enough that $\sigma L_0$ has the same property, followed by $\zeta$ and $h<\sigma/2$. The ideal coloring has area one half and can be prepared from the band to area error $h$ by the established smooth square swaps. The shear has total variation two and action $2\tau$. This proves the test with fixed $a,b$ and smooth attainable colors. The argument uses the soft logarithm for the comparison at all $L<L_0$. The bounded difference between $W$ and $V$ is insufficient for transferring this vanishing subinterval gain to $V$ itself.

## 23 November 2026 — A sharp shear test for the hard-trimmed matching as well

The hard-trimmed statistic $V_{a,b}$ from the single dyadic matching also has a subinterval gain of order $J\tau$ in the shear test. Reserve filler mass $a+\sigma$ per color, just above the trimmed mass, and reduce the mass of each extra disk by $2\sigma$. Thus the special mass is now $p-\sigma$ per color. Take $\sigma>0$ small enough that the extra disks still have positive mass. All the separation and calibration estimates for the nonfiller colors hold as before. The same history can test $V_{a,b}$ and $W_{a,b}$ simultaneously.

Use an auxiliary dyadic mesh of cell diameter $\zeta$ for the filler. In each cell choose a vertical cut that assigns half of its available filler area to each color. The ideal coloring $E$ now has $P(E)\le C/\zeta+C(1+J)$: outside the original band edges and disk boundaries, the new boundaries lie on the mesh or on one vertical cut of length at most $\zeta$ per cell. As before, the comparison $F$ which paints all the filler blue has $P(F)\le C(1+J)$ and now $|E\triangle F|=a+\sigma$. Approximate $E$ by an attainable area-half coloring $E^-$ with error $h$, to be chosen last.

Write $G=c_0J\tau$ for the proven gain of the special log-pair integral. Fix a constant $Q\ge\operatorname{Lip}(X_\tau)$ large enough that $\operatorname{Lip}(X_\tau)/Q$ is a small fraction of $G$. Plan to test at $L_* = \log(1/(Q\zeta))$. The auxiliary cutoff $L_{\rm low}$ is fixed first, so large that $b\sqrt{e^{-L}\Lambda_L}\ll G$ for all $L\ge L_{\rm low}$. For $L_{\rm low}\le L\le L_*$ the previous capped metric satisfies

$$
c_L(d)\le\log^+(e^L d)+\sqrt{e^{-L}\Lambda_L}.
$$

The same dual calibration now has $+\sigma L$ in place of $-\sigma L$. It bounds the hard payoff throughout this interval by

$$
C_*+\sigma L_* +C\Lambda_{L_*}\zeta+C(L_*+1)h+o(G).
$$

For $0\le L<L_{\rm low}$ the crude bound $pL_{\rm low}$ is smaller than $C_*+\sigma L_*$ if $\zeta$ is small enough at the given $\sigma>0$.

For $L>L_*$ the hard payoff increases by at most a numerical constant times $Q\zeta P(F)$ plus $C_{a,Q}(\sigma+h)$. Indeed the small-distance matching bound applied with the two comparisons $E$ and $F$ gives, for any plan of $E^-$,

$$
\pi\{d<r\}\le\min\{h+CrP(E),\ a+\sigma+h+CrP(F)\}.
$$

For small $\zeta$ we have $P(E)\le C'/\zeta$. Hence the hard payoff has nonpositive slope for $r=e^{-L}\le c_a\zeta$ if $h<a/4$. The remaining logarithmic interval after $L_*$ has length at most $\log(Q/c_a)$, where the slope is at most $\sigma+h+CrP(F)$. Integration proves the tail bound. This is an upper estimate for $V(E^-)$ and therefore for $W(E^-)$.

At the terminal time, test with the transported special and filler pairs at $L_*$. Filler distances are at most $\operatorname{Lip}(X_\tau)\zeta\le Q\zeta$. Their hard cost is zero and their soft cost is at most $\operatorname{Lip}(X_\tau)/Q$. The special distances are greater than $Q\zeta$ for small $\zeta$, so their hard cost is $L_*+\log d$, and the soft correction is bounded by $C Q\zeta/s_*$. The lower bound for either terminal statistic is thus $C_*+\sigma L_*+G$ minus these errors and $Ch(L_*+1)$ for the shifted mismatch. After fixing $Q,L_{\rm low}$, take $\sigma$ so small that $C_{a,Q}\sigma\ll G$. Then choose $\zeta$ small enough to satisfy the earlier conditions and make the errors involving $\zeta$ much smaller than $G$. Finally choose $h$ by the same smooth preparation. The common baseline $C_*+\sigma L_*$ cancels, and both statistics gain at least $G/2$ at action $2\tau$.

This order is sharp for a single periodic shear on arbitrary prepared colors. For $S(x,y)=(x+g(y),y)$ put $B=\int_{\mathbb T}|g'|$. A shortest segment in the $y$ coordinate bounds $|g(y)-g(y')|\le C d((x,y),(x',y'))\mathcal M_1 |g'|(y)$, with the circle maximal function. The inverse shear keeps the same $y$ coordinates. Consequently the absolute log-distance change on a pair is at most $\log(1+C\mathcal M_1|g'|(y))$. Against any bounded-area first marginal its integral is at most

$$
C\int_0^\infty\frac{\min(1,CB/t)}{1+t}\,dt
\le C B\log(e/B)\qquad (0<B\le1)
$$

by the weak maximal estimate. Both trimmed matching statistics are 1-Lipschitz in the integrated absolute log change for a fixed plan, and plans pull back through the shear. Thus this bounds the change on arbitrary prepared colors. In the example $B=2\tau$ and $J$ is comparable to $\log(1/\tau)$. This rules out a linear subinterval bound even for the hard-trimmed observable, which had the linear bound for rectangle turns. It leaves the whole-history estimate and a uniform additive bound per unit-action slice unresolved.

The initial $V_{a,b}(E^-)$ can be kept bounded independently of $J$. For $\log(1/D_0)\le L<L_{\rm low}$ use the same calibration with the crude error $c_L(d)-\log^+(e^Ld)\le\log 2$. It gives the upper bound $C_*+\sigma L_{\rm low}+b\log 2+C\Lambda_{L_{\rm low}}\zeta+C(1+L_{\rm low})h$. Choose $\sigma$ also so that $\sigma L_{\rm low}<1/2$, and choose the dyadic mesh to make $\sigma L_*$ lie between $b\log2+2$ and $b\log2+2+\sigma\log2$. These choices retain all the small-error conditions by decreasing $\sigma$ first. The upper estimate $C_*+\sigma L_*+o(G)$ then holds also in the low-cutoff range. Here $C_*$ is uniformly bounded since $\sum_j s_j\log(1/s_j)$ converges and the extra pair has distance comparable to $b/32$. In particular $J_{a,b}(E^-)$ remains bounded by the single-matching comparison. Smaller allowances can still see much more of the fine filler, whose short matching has mass $a+\sigma$ at radius $\zeta$.

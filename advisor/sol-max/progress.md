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

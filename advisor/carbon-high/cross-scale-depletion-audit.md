# The radius in Carbon's estimate for interactions between scales

24 November 2026. Carbon's §23.3 proposes paying for the successive doublings of particle separation by damping a pair measure separately at each dyadic radius $r_m=2^m\varepsilon$. At time $t$ let $g=|D_xb_t|$. Its damping rate for shell $m$ is $M_0\psi_m$ times the sum at the two endpoints of

$$
{\cal R}_{r_m}g(x)=\frac{2}{r_m}\int_{d(x,z)<\sqrt2r_m}\frac{g(z)}{d(x,z)}\,dz .
$$

Let $\mu_{t,m}$ be the transported pair measure multiplied along each pair by the exponential of minus the integrated damping rate. Write $f_m(x)\,dx$ for the first marginal of $\zeta_m\mu_{t,m}$, where $\zeta_m$ is a nonnegative smooth cutoff by pair distance. In particular $\sum f_m\le\Lambda$ if the transported marginal and overlap of the cutoffs have the indicated product bound $\Lambda$. Carbon integrates $f_m(x)f_n(x')$ for $m<n$ against the kernel $\Phi_0((x-x')/r_n)/(r_n d(x,x'))$, with $\Phi_0=1$ on the disk of radius four and a nonnegative cutoff at radius ten. Denote by $D$ the positive contribution from damping in the negative time derivative of this potential.

## A test on a smooth incompressible history

The report claims $D\ge M_0\int g(cS^2-C\Lambda S)$, using

$$
S(z)=\sum_m\frac1{r_m}\int_{d(x,z)<10r_m}\frac{f_m(x)}{d(x,z)}\,dx.
$$

Take $K$ scales $s_j=8^{j-1}s_1$ with $s_K=1/64$ and set $\varepsilon=s_1/16$. All are dyadic radii in the sum. At each $s=s_j$ exchange the disk $B((5s,0),s/8)$ and its translate by $(0,3s/2)$, using opposite translations. These $2K$ disks are disjoint. Complete this measurable involution by the identity elsewhere and couple area to its image. Both marginals are area. Choose smooth shell cutoffs $\zeta_m$ supported where $(d(x,y)+\varepsilon)/r_m\in(1,2)$ and equal to one on $[1.45,1.6]$. Take $\psi_m=1$ on their supports as allowed by the report. The non-diagonal pairs at scale $s_j$ occur in exactly their own selected shell.

Choose a nonzero smooth divergence-free velocity compactly supported in $B(0,s_1/16)$. Every selected pair stays still. Throughout the motion both its endpoints are too far from $g$ to receive any damping in its selected shell. All other pairs are diagonal and have zero cutoff. Thus $D=0$ at every time. Yet on the support of $g$ each selected shell contributes at least $\pi/192$ to $S$, since both its disks are within distance $6s_j$. Taking $K$ large makes the claimed right-hand side strictly positive. Multiplying the velocity by a small positive scalar gives arbitrarily small action in this test.

## The part of the estimate that survives

Choose $\zeta_m$ supported where $\psi_m=1$. Use the inner radius in the spatial integral, writing

$$
z_m(z)=\frac1{r_m}\int_{d(x,z)<r_m}\frac{f_m(x)}{d(x,z)}\,dx,
\qquad S_{\rm in}=\sum_m z_m.
$$

Then $D\ge cM_0\int g(S_{\rm in}^2-C\Lambda S_{\rm in})$ with absolute constants for the small radii $r_m\le1/16$. Indeed keep the nonnegative contribution from damping at the first endpoint of the smaller shell $m<n$. For $d(x,z)<r_m$ and $2r_m<d(x',z)<r_n$ one has $d(x,x')\le3d(x',z)/2$ and $\Phi_0=1$. After interchanging positive integrals this bounds the contribution below by

$$
cM_0\int g(z)\,z_m(z)\,[z_n(z)-4\pi\Lambda r_m/r_n]\,dz .
$$

The error is the kernel integral over $d(x',z)\le2r_m$. Sum over $n>m$ using $\sum_{n>m}r_m/r_n\le1$ and $z_m\le2\pi\Lambda$. Expanding the square gives the stated inequality.

The scale cutoff itself changes as a pair moves. Differentiation gives a term proportional to $\nabla_{x,y}\zeta_m\cdot(b_t(x),b_t(y))$, in addition to transport of the spatial kernel. The corrected estimate controls only the negative damping term. Integrating it gives no bound on the number of doublings until these other terms, and the contribution at the radii used for the actual velocity differences, are controlled.

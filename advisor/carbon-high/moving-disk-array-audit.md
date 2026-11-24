# What Carbon's new moving disks do to the original half-band

24 November 2026. Carbon's new two-stage construction moves a rectangular array of small disks horizontally and then applies a vertical shear. It proposes the disks as an obstruction to extending the endpoint displacement from labels with zero accumulated strain. Here we test the same velocity against actual mixing. The constants below are independent of the disk radius, the number of disks and the shear's smoothing width.

For an area-preserving endpoint $F$, write

$$
J(F)=\sup_{\pi}\int \log^+\frac{d(Fx,Fy)}{d(x,y)}\,d\pi(x,y)
$$

over positive measures with both marginals bounded by area. Assign cost zero on the diagonal. Adding the same positive number to both distances can only reduce the integrand. Pushing a plan through an area-preserving map preserves the marginal bounds. The triangle inequality for positive parts of logarithms therefore gives $J(FG)\le J(F)+J(G)$.

## The translating array

Carbon uses $M_x$ columns and $M_y$ rows at spacing $8\delta$. Each center translates the same distance $2L$ parallel to the rows. Its velocity comes from the translating stream function with unit profile $u_2\chi(|u|^2)$, equal to $u_2$ on the unit disk and supported in the disk of radius two. The actual supports have radius $2\delta$. Write $N=M_xM_y$ and suppose $L\ge32\delta$ and $L/(32\delta)\le M_x\le L/(16\delta)$, as in Carbon's choice $M_x=\lfloor L/(16\delta)\rfloor$. Smooth monotone time changes preserve all the estimates.

At every time the $N$ supports are disjoint. If $C_1$ and $C_\infty$ are the $L^1$ and $L^\infty$ norms of the Hessian of the unit stream function, scaling gives the exact action $A_1=2C_1 NL\delta$ and the bound $\ell=\int\|D_xb_t\|_\infty\,dt\le 2C_\infty L/\delta$. The swept set $U$ fits in a rectangle of width $2L+8(M_x-1)\delta+4\delta\le3L$ and height $8(M_y-1)\delta+4\delta\le8M_y\delta$. Projection to the torus can only reduce this area. In particular

$$
|U|\ell\le48C_\infty M_yL^2\le1536C_\infty NL\delta\le C_\chi A_1 .
$$

The forward and inverse endpoints of this stage fix every point outside $U$. Each is $e^\ell$-Lipschitz by Grönwall's inequality. A pair with positive logarithmic expansion must therefore have an endpoint in $U$, and all such pairs have total mass at most $2|U|$. It follows that $J(T^{\pm1})\le 2C_\chi A_1$. This estimate adds over **any finite number** of these array motions by composition, including when different motions sweep the same region or travel in different directions.

## The shear and the prescribed colors

For the second map $S(x,y)=(x,y+p(x))$ let $a=\int|p'|$. In Carbon's parameters $a=\eta_0/4\le1$. Along the shorter circle interval between $x$ and $x'$,

$$
|p(x)-p(x')|\le 2|x-x'|_{\mathbb T^1} M(|p'|)(x),
$$

where $M$ is the centered circle maximal operator. Consequently the expansion ratio of either shear is at most $1+2M(|p'|)(x)$ when the first point has horizontal coordinate $x$. The weak $(1,1)$ bound and layer cake give $J(S^{\pm1})\le C\int_0^\infty\min(1,a/t)/(1+t)\,dt\le C a\log(e+1/a)$ for $0<a\le1$. At $a=0$ the shear is a translation. Combining the stages bounds both $J(ST)$ and $J((ST)^{-1})$ by $C_\chi A_1+C a\log(e+1/a)$. The proof also applies to isometric translates and rotations of the protocol on the flat torus.

Take any matching of mass $m>0$ between the two terminal colors with both marginals bounded by area and all distances at most $r<1/64$. Pull it back by $(ST)^{-1}$. For a blue original endpoint $x$, the original distance to its white partner is at least $s(x)=\operatorname{dist}(x,\partial E_0)$. The pulled-back blue marginal has mass $m$ and is bounded by area. Since the blue-side strip $\{s(x)<t\}$ has area at most $2t$, its integral of $-\log s(x)$ is at most $m(1+\log(2/m))$, attained by filling the closest strip first. Hence

$$
m\log(1/r)\le C_\chi A_1+C a\log(e+1/a)+m(1+\log(2/m)).
$$

This bounds the counterexample ratio uniformly for every radius and every admissible matching in Carbon's family. For a true every-disk mixer there is also a direct test. Pair the final image of $1/8<x_2<3/8$ with the white points in its radius-$r$ disks using density $1/(\pi r^2)$ on those pairs. Both marginals are bounded by area, the mass is at least $\kappa/4$, and all original separations are at least $1/8$. Thus $J((ST)^{-1})\ge(\kappa/4)\log(1/(8r))$. The area estimate for a single swept rectangle uses Carbon's specified column spacing and travel distance. It supplies no action bound on $J$ for an arbitrary velocity. [General test that converts short matchings into every-disk counterexamples](../../proofs/amplifying-short-matchings.tex)

## The new hierarchy of moving disks, with arbitrary spacing and depth

Carbon's Phase 10 report replaces the first array with successive generations of disks. Its proposed fields translate disjoint disks by running scaled copies of a fixed smooth compactly supported velocity. The newest generation then moves the material accumulated by its predecessors. The following argument controls the actual mixing for every arrangement of these disks, including sparse configurations and arbitrarily long trips.

At a given time write the velocity as a common translation plus a sum of smooth fields $b_i$ supported on sets $U_i$. Define $L_i=\|D b_i\|_\infty$. For any two distinct particles at $p,q$, the contribution of $b_i$ to the relative speed divided by distance is at most

$$
\frac{|b_i(p)-b_i(q)|}{d(p,q)}
\le L_i\bigl({\bf 1}_{U_i}(p)+{\bf 1}_{U_i}(q)\bigr).
$$

Both velocities vanish when the two points miss $U_i$, and the global Lipschitz bound applies whenever a point meets it. Along trajectories, the absolute time derivative of the logarithm of their torus distance is at most the total relative speed divided by distance. This holds almost everywhere, including for paths crossing the cut locus, by the metric speed bound. If both initial marginals are bounded by area, at each time they are bounded by $\lambda^{-1}$ times area. Integrating first over pairs and then in time gives

$$
J(X_1)\le 2\lambda^{-1}\int_0^1\sum_i |U_i(t)|L_i(t)\,dt .
$$

The estimate uses the supports at the instant of observation. Their accumulated swept area, the lengths of the trips and the number of disk generations do not enter the constant. It also gives the localized-field part of Neon's Corollary N.2 directly. [Related Hardy-space proof](../../proofs/hardy-cost-and-heat-commutator.tex)

For a fixed smooth template $w$ and a packet $b_i=V_i w((x-p_i)/r_i)$, cost density is $|V_i|r_i\|Dw\|_1$ in the plane, while $|U_i|L_i=|V_i|r_i|\operatorname{supp} w|\|Dw\|_\infty$. Translations, rotations and changes of radius or amplitude preserve this ratio at each time. The scaled supports embed in the torus in the reported construction. Disjoint supports make the sum of the component costs the actual action. Thus $J$ of the entire disk history, forward and backward, is bounded by $C_w A_{\rm disks}$. Carbon's single final shear contributes at most $Ca\log(e+1/a)$ for $0<a\le1$ as above. The bound applies to all the transported material, including the fluid between the disks and outside the cores.

The report also proposes thinning the transition collars. The disk estimate stays uniform if every packet chooses its own relative collar width $0<\theta\le1$, even when these widths tend to zero. In unit radial coordinates $\rho=|x-p|/r$, take $\chi_\theta=1$ on $\rho\le1$ and zero on $\rho\ge1+\theta$, using a smooth cutoff with $|\chi_\theta'|\le C/\theta$, $|\chi_\theta''|\le C/\theta^2$ and $0\le\chi_\theta\le1$. The physical stream function is $V(x_2-p_2)\chi_\theta(\rho)$. On the core the velocity is $Ve_1$, and outside the collar and core it is zero. A pair with one point in the core and the other outside the outer disk has separation at least $\theta r$. A pair meeting the collar can use the global Lipschitz bound $C|V|/(\theta^2r)$. Thus the relative speed divided by distance is at most $g(p_1)+g(p_2)$ with

$$
g=\frac{|V|}{\theta r}{\bf 1}_{\rm core}
  +\frac{C|V|}{\theta^2r}{\bf 1}_{\rm collar},
\qquad \int g\le C'\frac{|V|r}{\theta}.
$$

The physical action pays this entire quantity. Since $\rho\chi_\theta(\rho)$ decreases from $1$ to $0$ across an interval of length $\theta$, its derivative equals $-1/\theta$ at some $\rho_*$. At polar angle $\varphi$, the component of the velocity along $(\sin\varphi,-\cos\varphi)$ is $V\sin\varphi\,(\rho\chi_\theta)'$. Integrating radial variation from $\rho_*$ to the zero outer velocity gives $\int |D b_i|\ge |V|r\theta^{-1}\int_0^{2\pi}|\sin\varphi|\,d\varphi$. The argument with the two marginals now uses $g$ in place of $L_i{\bf1}_{U_i}$. Its constant is uniform in the hierarchy depth, the radii and the relative collar widths for this profile class.

This also tests the high Fourier coefficient directly. Pair $z$ with $z+(h,0)$, $h=1/(2n)$. Put $d'=d(X_1(z),X_1(z+(h,0)))$ and let $D=1/\sqrt2$ be the torus diameter. Convexity of the exponential on $[0,\log(D/h)]$ gives

$$
d'\le h+\frac{D-h}{\log(D/h)}\log^+(d'/h).
$$

Integration and the horizontal shift estimate $|I_n|\le\pi\int d'$ bound $|I_n|\log(2n)$ by $C[h\log(2n)+J(X_1)]$ for $n\ge2$. No choice of the reported disk hierarchy, its levels or the observation frequency can break the unrestricted estimate through this family. [Single-coefficient proof and explicit smooth examples](../../proofs/a-single-fourier-coefficient.tex)

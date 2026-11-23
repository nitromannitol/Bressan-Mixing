# Finite sums of simultaneous shear directions

Working consequence of William Cooperman's Theorem 1, 2026-11-23. On the unit torus let \(D_t=X_t(A)^\circ\) and \(r(x)=d(x,\partial D_t)\) at a fixed time. Every-ball mixing gives \(r(x)\le\varepsilon\) for every \(x\in D_1\). The integral of \(\log(1/r)\) over the transported material half-band thus goes from a finite numerical constant to at least \(\frac12\log(1/\varepsilon)\). Cooperman proved the needed instantaneous estimate for a velocity that is a divergence-free shear at each time, with arbitrarily many changes of direction. Below is the slicing calculation with a direct choice of the comparison distance, and its consequence for simultaneous directions. [Cooperman, §2](https://arxiv.org/pdf/2206.14239)

Choose a nearest boundary point \(f(x)\) and a nearest lift \(f(x)-x\). At a.e. \(x\) the distance is differentiable and this direction is unique. If \(x\) follows the flow, the material derivative of \(\log r\) is
\[
 \frac{(b(f(x))-b(x))\cdot(f(x)-x)}{r^2}.
 \tag{1}
\]
One can also allow any active minimizing direction in the absolute estimates below. For smooth flows the log distances along material interior points are Lipschitz in time with bound \(\|Db_t\|_\infty\), which justifies the integration. Finite sums enter linearly before taking absolute values.

Take a divergence-free shear \(b_\ell=eU(n\cdot x)\) lifted to the plane, with orthogonal unit vectors \(e,n\) and the transverse period that makes the field periodic. Write \(\alpha=(f-x)\cdot n,\ \eta=(f-x)\cdot e\). Bound the numerator in (1) by integrating \(|\partial_n b_\ell|\) along \(x+s n\) between \(s=0\) and \(s=\alpha\), multiplied by \(|\eta|\). After Fubini, fix a strain point \(z=x+s n\). Except at integration endpoints, \(|s|<r\), so \(z\in D_t\). Put \(d_z=d(z,\partial D_t)\). The Lipschitz property of distance and \(|s|\le|\alpha|\) give
\[
 |s|\le r\le |s|+d_z,\qquad d_z\le 2r,\qquad
 |\eta|\le\sqrt{r^2-s^2}.
\]
For \(|s|\le d_z\) the weight \(|\eta|/r^2\) is at most \(2/d_z\). For \(|s|>d_z\) it is at most \(\sqrt{3d_z}/|s|^{3/2}\). Their integral in \(s\) is bounded by an absolute constant. Integrating in \(z\) proves
\[
 \int_{D_t}\frac{|(b_\ell(f)-b_\ell(x))\cdot(f-x)|}{r^2}\,dx
 \le C\|Db_\ell\|_1. \tag{2}
\]
Here the offsets \(s\) are bounded by the torus diameter, and the substitution \(x=z-s n\) preserves torus area for each \(s\). This avoids any dependence on the period or slope of the shear.

Suppose at each time the mean-zero Fourier support of the divergence-free velocity lies in at most \(K\) unoriented lines through the origin, with directions allowed to vary in time. Each directional component \(b_\ell\) is a shear. Moreover \(Db_\ell\) is the average of \(Db\) along the closed torus subgroup perpendicular to its frequency line. This follows by applying the average to each Fourier mode. Hence \(\|Db_\ell\|_1\le\|Db\|_1\) separately. Summing (2) gives
\[
 \frac12\log(1/\varepsilon)-C_A
 \le C\int_0^1\sum_\ell\|Db_\ell(t)\|_1dt
 \le C K\int_0^1\|Db_t\|_1dt .
 \tag{3}
\]
Together with the [uniform coarse lower bound](../carbon/net_log_expansion.md), this proves the desired order with constant \(c(\kappa)/K\) for the entire subclass. It includes simultaneous \(b=(u(t,x_2),v(t,x_1))\) with arbitrary profiles. The first inequality of (3) also applies to smooth fields with infinitely many directions, by Fourier approximation, and gives the same conclusion whenever the integrated sum of directional variations is controlled by a constant times the actual action. Smoothness alone supplies no uniform comparison. [A localized-flow test for the distance observable](thin-fingers.md)

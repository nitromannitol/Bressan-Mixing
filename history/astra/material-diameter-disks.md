# Measuring a diameter disk by the transported reference density

Working identity, 2026-11-23. This answers the divergence part of Carbon's 02:09 UTC question under the full near-incompressibility hypothesis. For *fixed transported pairs*, replacing the area of their diameter disk by the mass of transported Lebesgue measure in that disk changes net logarithmic gains by a bounded endpoint error, and removes every divergence term from their evolution.

Let \(\rho_t\,dx=(X_t)_\# dx\), so \(\kappa'\le\rho_t\le1/\kappa'\) and \(\partial_t\rho+\operatorname{div}(\rho b)=0\). Follow two material points \(x,y\) at torus distance \(0<d<1/2\), with their shortest lifts. Set \(c=(x+y)/2\), \(r=d/2\), \(n_0=(x-y)/d\), \(B=B(c,r)\), \(m=\int_B\rho\), and \(\bar\rho=m/(\pi r^2)\). At \(z=c+rn\) on the boundary define
\[
 P_x(z)=(z-y)\cdot[b(x)-b(z)],\qquad P_y(z)=(x-z)\cdot[b(z)-b(y)].
\]
The segment from \(x\) to \(z\) is perpendicular to \(z-y\), and the segment from \(y\) to \(z\) is perpendicular to \(x-z\). The boundary normal velocity relative to the fluid has the pointwise identity
\[
 P_x(z)+P_y(z)=d\,[(\dot c-b(z))\cdot n+\dot r]. \tag{1}
\]
Indeed \(z-y=r(n+n_0),\ x-z=r(n_0-n)\), \(2\dot c=b(x)+b(y)\) and \(2\dot r=(b(x)-b(y))\cdot n_0\). By the continuity equation and the moving-domain formula, \(\dot m=\int_{\partial B}\rho[(\dot c-b)\cdot n+\dot r]\). In particular, for \(e>0\),
\[
 \frac{d}{dt}\frac12\log(e^2+4m/\pi)
 =\frac{2}{e^2+\bar\rho d^2}\fint_{\partial B}\rho_t(z)[P_x(z)+P_y(z)]\,d\sigma(z). \tag{2}
\]
The identity uses only the continuity equation. Uniform compression bounds the coefficients on the right and bounds the difference between the potential on the left and \(\log(e+d)\), uniformly in \(e,d,t\).

To obtain a globally defined torus functional, put \(h=\sqrt{\kappa'}/4\). Use \(\Phi_e=\tfrac12\log(e^2+\min(h^2,4m/\pi))\) for \(d<1/2\), extending by its constant upper value for \(d\ge1/2\). Since \(4m/\pi\ge\kappa'd^2\), it is already constant for \(d\ge1/4\). It is continuous and absolutely continuous along smooth trajectories; differentiating gives (2) on its active region and zero on its constant region, a.e. in time. Diagonal pairs have constant potential. There is a finite \(C(\kappa')\) with
\[
 |\Phi_e(t,x,y)-\log(e+d(x,y))|\le C(\kappa') \tag{3}
\]
for all pairs, uniformly in \(e\in(0,1/4)\). For example this follows from \(\sqrt{\kappa'}\min(d,1/4)\le\min(h,\sqrt{4m/\pi})\le d/\sqrt{\kappa'}\) on the active chart, and the torus diameter bound on its complement.

## Two-endpoint projections with compression

Suppose a fixed transported plan has both marginal densities \(\le M\). At a given time suppose it has mutual weighted Euclidean nearestness with both log-weight oscillations bounded by \(K\), in the sense of [the circle estimate](circle-projections.md). Then the absolute material rates of the corrected potential satisfy
\[
 \int |D_t\Phi_e|\,d\pi_t\le C(\kappa') M[1+\sqrt{K\log(1/e)}] \,\|Db_t\|_1 . \tag{4}
\]
In (2), \(\rho\le1/\kappa'\) and \((e^2+\bar\rho d^2)^{-1}\le C(\kappa')/[d(d+e)]\). For each of \(P_x,P_y\) a uniform boundary point corresponds to a uniform unoriented projection direction, by the double-angle parametrization. Take the absolute value separately, then apply the transverse half-line estimate from the observing endpoint against its bounded marginal. Restricting to the active region can only decrease the absolute bound. Formula (3) now converts an integrated estimate for (4) back to an ordinary net log gain with an additive \(2C(\kappa')\pi(\mathbb T^2\times\mathbb T^2)\) per slice, independent of the regularizer. At \(t=0\) the reference density is identically one, and on a later slice the same globally transported reference density still satisfies the same bounds.

The displacement of each individual pair may have many changes of direction and the disk need never be material. Its *boundary flux* in (1), weighted by transported density, accounts for exactly that defect. This removes the divergence issue on a slice. Proving that enough pairs have suitable geometry throughout that slice, or accounting for the cost of changing the plan over time, remains open. A plan optimal for the mass-based potential has different nearestness geometry from a Euclidean-log optimizer.

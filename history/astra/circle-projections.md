# A circle identity for using transverse projections at both endpoints

Working calculation, 2026-11-23. This extends the geometric part of [the weighted nearest-target estimate](weighted-nearest.md) to an arbitrary smooth planar velocity when the pairing has the required geometry at both ends.

## Exact identity

Take distinct torus points and shortest lifts \(x,y\). Let \(w=x-y\), \(d=|w|\), \(c=(x+y)/2\), \(r=d/2\), and \(B=B(c,r)\). For a uniform unit direction \(e\) set
\[
 z_y=y+(w\cdot e)e,\qquad z_x=x-(w\cdot e)e,\qquad
 T_x=(w\cdot e)[b(x)-b(z_y)]\cdot e,\quad
 T_y=(w\cdot e)[b(z_x)-b(y)]\cdot e.
\]
In \(T_x\) the velocity component along \(e\) is sampled on a segment *perpendicular* to \(e\) starting at \(x\). In \(T_y\) this perpendicular segment starts at \(y\). Then
\[
 w\cdot[b(x)-b(y)]
 =2\,\mathbb E_e[T_x+T_y]+\frac{d^2}{2}\fint_B\operatorname{div} b .
 \tag{1}
\]
Indeed both \(z_y,z_x\) are uniform on the circle of diameter \([x,y]\) as the projection direction rotates. This follows by doubling the polar angle. Also \(\mathbb E_e (w\cdot e)e=w/2\). Adding the two expectations gives
\[
 \tfrac12 w\cdot(b(x)-b(y))
 +\fint_{\partial B}(x+y-2z)\cdot b(z)\,d\sigma(z).
\]
The boundary term is \(-r^2\fint_B\operatorname{div}b\) by the divergence theorem. All computations are on periodic lifts and \(r\) is below the injectivity radius.

## Cost of interfaces with mutual weighted nearestness

Let \(\pi\) have both marginals \(\le M\,dx\). Fix \(e_0\in(0,1/4)\). Suppose at \(\pi\)-almost every pair \(x,y\), \(y\) minimizes \(k(y')(e_0+d(x,y'))\) on a common target set and \(x\) minimizes \(l(x')(e_0+d(x',y))\) on a common source set. Suppose both weight ratios are at most \(\exp K\). For a divergence-free smooth velocity,
\[
 \left|\int \frac{w\cdot[b(x)-b(y)]}{d(d+e_0)}\,d\pi\right|
 \le CM\,[1+\sqrt{K\log(1/e_0)}]\,\|Db\|_1 .
 \tag{2}
\]
Give diagonal pairs zero rate. Apply (1). For \(T_x\), integrate \(|\partial_{e^\perp}(b\cdot e)|\) over the perpendicular segment from the observing endpoint \(x\). At every strain point the angular factor is \(|w\cdot e|/[d(d+e_0)]\). The calculation (4)–(5) in [weighted-nearest.md](weighted-nearest.md) bounds its integral along the perpendicular line by \(C[1+\sqrt{K\log(1/e_0)}]\). It applies to every eligible minimizer, including conditional plans with more than one active target. The source marginal bounds the integral in the observing endpoint. The same proof from \(y\) uses \(l\) and the other marginal. Average the resulting estimates in \(e\). Here \(b\cdot e\) may vary along either coordinate; (1) is what removes all longitudinal differences.

For a general velocity, add \(CM\|\mathcal M|\operatorname{div}b|\|_1\) to the right. The remaining term in (1), divided by \(d(d+e_0)\), is at most a constant times the maximal function at \(x\), since the diameter disk lies in a disk of radius \(d\) about \(x\). Near incompressibility does not give this absolute divergence estimate.

An optimum for the regularized log transport cost has precisely the mutual weighted nearestness above. If \(u(x)+v(y)\le\log(e_0+d(x,y))\) is saturated on the optimal plan, the weights are \(\exp(-v)\) at the target and \(\exp(-u)\) at the source. Their log oscillations can be order \(\log(1/e_0)\), which leaves a full logarithmic loss in (2). Indeed the [calibrated shear example](optimal-shear.md) forbids a uniform instantaneous bound for arbitrary optimal log plans. Equation (1) isolates two conditions for this approach: the distribution of dual weights in time and, in the compressible case, signed divergence on diameter disks.

## What a quadratic optimal plan buys

For comparison there is a uniform absolute radial log-rate bound on any *quadratic*-optimal plan with the same marginal bounds, under any smooth velocity:
\[
 \int\frac{|b(x)-b(y)|}{e_0+d(x,y)}\,d\pi\le 4M\|Db\|_1. \tag{3}
\]
For a pair in its cyclically monotone support mark \(z_\theta=(1-\theta)x+\theta y\) along a shortest lift. For any two paired lifts, translating both endpoints of the second pair by any common lattice vector, quadratic two-cycle monotonicity implies \((x-x')\cdot(y-y')\ge0\). Indeed the crossed *torus* costs are no larger than the squared distances of the crossed chosen lifts. With a lattice vector minimizing the distance between interpolants this yields \(d(z_\theta,z'_\theta)\ge(1-\theta)d(x,x')\), and also \(d(z_\theta,z'_\theta)\ge\theta d(y,y')\). For \(\theta\le1/2\) the map recovering \(x\) from the interpolant on its support is therefore 2-Lipschitz, so the interpolated measure has density at most \(4M\) by the area bound for Lipschitz images. Use \(y\) for \(\theta\ge1/2\). Integrating \(Db\) along the segments proves (3). This controls the rate with the plan held fixed at the given instant. Reoptimizing for squared distance at other times changes the plan; the envelope derivative of the quadratic optimum is weighted by \(d\), whereas (3) controls a logarithm.

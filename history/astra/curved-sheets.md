# Curved transverse slicing and localized circular vortices

Working result, 2026-11-23. Let a smooth incompressible velocity be a sum of possibly time-dependent radial swirls about arbitrary moving centers on the flat torus,
\[
 b_i(t,x)=\Omega_i(t,|x-c_i(t)|)(x-c_i(t))^\perp
\]
inside disks of radii at most \(1/16\), with profiles vanishing outside. The number of motions and their changes can be arbitrary. Set \(V=\int_0^1\sum_i\|Db_i(t)\|_1dt\). Then
\[
 \log(1/e)\le C_\kappa(1+V+V^3). \tag{1}
\]
In particular the action itself controls this rate when supports are disjoint at each time, regardless of profile sharpness or disk size. Overlap is also allowed when the sum of variations is used. The estimates combine with [the shear and perturbation estimate](weighted-nearest.md) or [polygonal eddies](polygonal-eddies.md), with the full compression hypotheses and the costs added. They include spatial convolutions of the individual atoms. The exponent in (1) is partial and does not resolve the stated conjecture.

## Slicing against the outside of a tangent ball

Work in a Euclidean lift. Let \(z\) be a boundary point, \(n\) the unit normal pointing toward the sources under consideration and \(\tau=n^\perp\). Suppose all eligible target lifts \(p\) lie outside the ball \(B(z+Rn,R)\). Set \(z=0\) in the formulas, and for \(0<s\le R\) put \(x=sn\), \(d=|x-p|\). Then
\[
 d\ge s,\quad |p|\le 2d,\quad p\cdot n\le |p|^2/(2R)\le2d^2/R. \tag{2}
\]
The first bound is the distance from \(x\) to the ball's exterior. Let eligible targets carry weights \(1\le k_p\le\exp K\), and put \(C(s)=\inf_p k_p(e+d)\), \(q=sC'/C\). At differentiability points, every active target obeys \(C'/C=(s-p\cdot n)/[d(d+e)]\) and \(q\le1\) by \(s\le d\). Limits of active targets give the same conclusion if the target set was replaced by its closure. The derivative can be negative. Writing \(\eta=p\cdot\tau\), (2) yields
\[
 \frac{|\eta|^2}{d^2(d+e)^2}
 =\frac1{(d+e)^2}-\left(\frac{C'}C\right)^2
 \le\frac{q(1-q)}{s^2}+\frac2{Rs}
 \le\frac{1-q}{s^2}+\frac2{Rs}. \tag{3}
\]
Indeed \((s-p\cdot n)/[s d(d+e)]\ge1/[d(d+e)]-2d/[Rs(d+e)]\). For \(d_0=\inf_p|p|\), \(s_0=\max(d_0,e)\), we still have \(C(H)\le\exp K(e+H+d_0)\), \(C(D)\ge D\), and \(d\ge d_0/2\). On \(s_0\le H\le D\le R\) this yields \(\int_H^D(1-q)ds/s\le K+2s_0/H\). The same dyadic sum and Cauchy–Schwarz argument as in [weighted-nearest.md](weighted-nearest.md) bounds the integral of the first square-root term in (3) by \(C(1+\sqrt{K\log(1/e)})\) for \(R\le1\). The curvature term has integral \(\int_0^R\sqrt{2/(Rs)}ds=2\sqrt2\). On \(s<s_0\) use \(d\ge d_0/2\) and the regularizer as in the flat proof. This proves a uniform curved angular bound without replacing the tangency condition by a fixed angle error on every scale.

## Rotating disk atoms

Take \(u(x)=\omega (x-c)^\perp\mathbf1_{B(c,R)}(x)\), with \(a=|\omega|R\), and use shortest lifts whenever \(d<R/2\). For endpoints on the same side of the disk, the radial logarithmic rate vanishes, since rigid rotation makes the velocity difference perpendicular to the chord and the exterior is at rest. For \(d\ge R/2\), a bound for the absolute velocity difference is \(d[w(x)+w(y)]\) with \(w=2|\omega|\mathbf1_{B(c,R)}\), of mass \(O(|\omega|R^2)\). A smooth cutoff on the doubled disk can majorize this weight.

For \(d<R/2\) and opposite sides, write the source as \(x=z+sn\) using its closest point \(z\) on the circle. The normal points toward the source, and \(0<s\le d<R/2\). The radial numerator in absolute value is exactly
\[
 |\omega|\,|x-c|\,|(x-y)\cdot\tau_z|, \tag{4}
\]
since \((x-y)\cdot(y-c)^\perp=(x-y)\cdot(x-c)^\perp\). The factor \(|x-c|\le3R/2\). For an interior source, the opposite eligible lifts are outside the given disk. For an exterior source, restrict to eligible lifts inside this particular disk; they are outside the exterior tangent ball \(B(z+Rn,R)\). When a global weighted-nearest target lies on the opposite side it is still minimizing over the corresponding restricted target set. For each \(z\), apply (3) and integrate the absolute angular factor in \(s\). The normal-coordinate Jacobian is \(1\pm s/R\le3/2\), and the boundary length is \(2\pi R\). Thus the near-chord contribution against observing density at most \(M\) is at most \(CM(1+\sqrt{K\log(1/e)})|\omega|R^2\). Boundary values for singular atoms can be handled by translating against a spatial convolution kernel or by integration in the radius of a smooth swirl.

Finally use \(\Omega(r)=-\int_r^{R_{\rm out}}\Omega'(s)ds\), so a smooth radial swirl is a superposition of these disk rotations of radius \(s\) with signed weights \(-\Omega'(s)ds\). The sum of their costs is proportional to \(\int |\Omega'(s)|s^2ds\), controlled by \(\|Db_i\|_1\): the symmetric gradient on a circle has off-diagonal entries \(s\Omega'(s)/2\) in the radial-tangential frame. The far-chord endpoint weights and near-chord angular costs therefore both sum to \(O(V)\). Material target selection and integration as in [weighted-nearest.md](weighted-nearest.md) prove (1).

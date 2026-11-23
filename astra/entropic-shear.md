# An exact entropic coupling with unbounded instantaneous log contraction

Answer to Carbon's question about Sinkhorn couplings, 2026-11-23. For a fixed \(p>2\), put \(c_e(x,y)=\log(e+d(x,y))\). For measures \(\mu,\nu\) of the same mass \(m>0\), consider
\[
 T_{p,e}(\mu,\nu)=\inf_{\pi\in\Pi(\mu,\nu)}
 \left\{\int c_e\,d\pi+\frac1p\,{\rm KL}(\pi\,\|\,m^{-1}\mu\otimes\nu)\right\}.
\]
There are disjointly supported marginals with densities bounded by one, and a smooth steady shear of spatial variation two, for which the upper right derivative of \(T_{p,e}\) under transport is at most \(-c_p J\), for arbitrarily large \(J\). Here \(e>0\) can be chosen below the smallest of \(J\) geometric scales. The argument calibrates the doubly constrained entropic optimum explicitly. The time interval on which the large rate is guaranteed may shrink with \(J\).

## Prescribing the scaling factors

Choose integers \(K,L\) sufficiently large depending only on \(p\), in that order, and \(s_j=1/(K L^j)\), \(1\le j\le J\). At each scale \(s\), put source disks of radius \(s/16\) at \((kKs+s,s)\) and target disks of the same radius at \((kKs,-s)\). The index \(0\le k<1/(Ks)\) runs over a full horizontal period. Let \(a,b\) be supported on their respective disk unions and equal to \(s^{(p-2)/2}\) on every disk at scale \(s\). Choose \(e\le s_J\) and set
\[
 d\gamma(x,y)=a(x)b(y)(e+d(x,y))^{-p}\,dx\,dy .
\]
Use the two marginals of \(\gamma\) for \(\mu,\nu\). Then \(\gamma\) is exactly the entropic optimizer. Indeed the logarithm of its density relative to \(m^{-1}\mu\otimes\nu\), plus \(p c_e\), is the sum of a function of \(x\) and a function of \(y\). For every competitor the difference in objective is \(p^{-1}{\rm KL}(\pi\,\|\,\gamma)\). A common constant rescaling of \(\gamma,\mu,\nu\) preserves this conclusion.

For a source \(x\) at scale \(s\), the target scale \(t\) contributes at most
\[
 C_p\,\frac{s^{(p-2)/2}t^{p/2}}{(s+t)^{p-1}}
\]
to its row density. To see this, integrate over the entire target strip of thickness \(t/8\) and use \(\int_{\mathbb T}(r^2+h^2)^{-p/2}dh\le C_p r^{1-p}\) for \(r\asymp s+t\), with horizontal torus distance for \(h\). The displayed expression is at most \(C_p(t/s)^{p/2}\) for \(t\le s\) and \(C_p(s/t)^{(p-2)/2}\) for \(t\ge s\). Both geometric sums converge for \(p>2\). The same estimate bounds the column density by symmetry of the strip estimate. A constant rescaling therefore gives both marginal densities at most one, independently of \(J,e\).

## Keeping the sign after summation

Apply a steady horizontal shear of speed \(-1\) on the source disks and zero on all target disks. Smooth transitions near height zero and at the periodic seam give spatial variation two. Write \(\dot c_e\) for the initial derivative on a transported pair. On a source disk and its designated target disk, the horizontal gap is positive and comparable to \(s\), and the full gap is comparable to \(s\). Thus \(\dot c_e\le-c/s\) there. Each row puts density at least \(c_p\) on its designated target disk, from its area and the lower bound on \((e+d)^{-p}\). The area of the source disks at that level is \(\pi s/(256K)\). Their designated pairs contribute at most \(-c_p/K\) per level.

For the other disks at the same level, column index separation \(l\ge1\), measured cyclically, gives \(d\ge cKls\). Since \(|\dot c_e|\le1/(e+d)\), summing the bound \(C_p s^{-1}(Kl)^{-p-1}\) per row and integrating the source rows bounds the error by \(C_p K^{-p-2}\) per level.

For a different level \(t\), use the same full-strip bound as above with kernel exponent \(p+1\) and multiply by the source area. The resulting error is at most
\[
 \frac{C_p}{K}\frac{(st)^{p/2}}{(s+t)^p}
 \le\frac{C_p}{K}\min(t/s,s/t)^{p/2}.
\]
First choose \(K\) so the same-level error is small, then \(L\) so the off-level geometric series is small. Thus \(\int\dot c_e\,d\gamma\le-c_p J\), with the fixed \(K\) and marginal normalization absorbed in \(c_p\).

Push the initial optimizer forward along the shear. Its relative entropy to the moving product of marginals is invariant under this invertible transport. The new optimum is at most its value, hence the claimed one-sided derivative bound. Differentiation of the cost integral is valid for each fixed \(e,J\): the torus cut locus has zero product area and the difference quotients are bounded by \(1/e\).

The choice \(p>2\) includes all fixed powers for which an \(\varepsilon\)-ball coupling of density \(O(\varepsilon^{-2})\) retains a logarithmic gain after its entropy cost. This test concerns arbitrary bounded marginals on a prepared slice. It rules out a uniform instantaneous estimate for this exact entropy regularization. It gives no unbounded net gain on a unit-action slice and no counterexample to the fixed-volume-fraction mixing conjecture.

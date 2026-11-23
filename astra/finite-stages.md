# A finite-displacement estimate and a restriction on shear counterexamples

Working calculation, 2026-11-23. Consider the terminal pair measure and its transport constructed in [Pair separation at one scale](pair-scales.md). Its mass satisfies \(m\ge\kappa\kappa'/4\), both marginals at every time have density at most \(M=(\kappa')^{-2}\), its terminal separation is below \(\varepsilon\) and its initial separation is at least \(R=1/8\).

## The estimate for finite maps

Choose \(0=t_0<\cdots<t_n=1\). The inverse map of stage \(i\) has a lift \(x\mapsto x+v_i(x)\), with a periodic displacement \(v_i\). Put \(a_i=\int|Dv_i|\). One can always use \(Q_i=1\) below. If \(v_i\) is equal to a single constant off a set of area \(q_i\), one may instead take \(Q_i=\min(1,2q_i)\). For \(F(u)=\log(1+u)+u\log(1+1/u)\), with \(F(0)=0\), the estimate is
\[
 m\log(R/\varepsilon)\ \le\ 2M\sum_{i=1}^n Q_i F(C a_i/Q_i). \tag{1}
\]
An exactly constant displacement contributes zero. All other constants denoted by \(C\) here are numerical.

Indeed, for stage input points \(x,y\) in backward time, the pointwise Sobolev inequality bounds the ratio of the new separation to \(d(x,y)\) by \(1+C(\mathcal M|Dv_i|(x)+\mathcal M|Dv_i|(y))\). It follows by averaging line segments in balls centered at the endpoints and summing the concentric annuli. On the torus one uses the shortest lift and balls in the periodic extension, with a fixed finite radius bound. A translation of both points makes no contribution. Restrict the plan to pairs where at least one point has a nonconstant-plateau displacement, if a plateau is used. The restricted measure has mass at most \(M Q_i\) and each marginal density at most \(M\). For either marginal \(\nu\), the weak maximal inequality and layer cake give
\[
 \int\log(1+C\mathcal M|Dv_i|)\,d\nu
 \le M\int_0^\infty\frac{\min(Q_i,Ca_i/u)}{1+u}\,du
 = M Q_i F(Ca_i/Q_i).
\]
Here \(Q_i=1\) is also valid because the entire plan has mass at most one and \(M\ge1\). Bounding the logarithm of a sum by the sum of the two logarithms, and telescoping the log separation over the inverse stages, proves (1). Smooth diffeomorphisms preserve the disjointness of opposite labels, so the separations are positive on the selected pairs.

## Consequence for successive shears

Suppose each time interval uses an arbitrary smooth horizontal shear \(b=(u(t,x_2),0)\) or vertical shear \(b=(0,u(t,x_1))\). The inverse stage is a shear whose displacement derivative is minus the time integral of the spatial derivative of \(u\). Therefore \(a_i\le\int_{t_{i-1}}^{t_i}\!\int|\nabla b|\). All stages preserve area. Write \(B\) for the total action. Concavity of \(F\) (its derivative is \(\log(1+1/u)\)) and \(Q_i=1\) yield
\[
 m\log(R/\varepsilon)\le 2n F(CB/n)
 \le 2CB\,[1+\log(1+n/(CB))]. \tag{2}
\]
In particular, for any fixed \(K\), the conjectured order of cost holds whenever \(n\le K\log(1/\varepsilon)\), uniformly over stage amplitudes, concentration of derivatives, and stage lengths. To verify this for \(\varepsilon\le R^2\), divide the last expression by \(L=\log(1/\varepsilon)\). If \(B/L\to0\) with \(n/L\le K\), the right side tends to zero while the left side divided by \(L\) is at least \(m/2\). A hypothetical sublogarithmic sequence of shear costs must thus have \(n/L\to\infty\), even after coalescing consecutive parallel shears. The individual \(Q_i\) in (1) also show that arbitrarily many stages with \(q_i\le C_0 a_i\) cost the required logarithm if all stages satisfy this condition.

For clarity there is an elementary coarse-scale bound for the original compression hypotheses. Subtract the integrated spatial mean translation \(h=\int_0^1\overline b(t)dt\). Change variables along the flow, then apply the torus Poincaré inequality to get
\[
 \int d(X_1(x),x+h)\,dx\le C(\kappa')^{-1}B.
\]
Center the terminal radius-\(\varepsilon\) ball on the middle line of \(A+h\). Its inner concentric ball of radius \((1-\kappa/4)\varepsilon\) contains final minority area at least \((\kappa/2)\pi\varepsilon^2\), by subtracting the area of the outer annulus. These points are at least \(\kappa\varepsilon/4\) from \(A^c+h\), and their preimage has at least \(\kappa'\) times their area. Thus \(B\ge c(\kappa\kappa')^2\varepsilon^3\), which supplies a uniform positive bound for \(R^2\le\varepsilon<1/4\).

For general stages the net displacement gradient in (1) can be much larger than the velocity action. Refining the partition to approximate it by the action also increases the number of terms in (2). This is the outstanding issue in extending this argument beyond controlled stages.

## Extension to genuinely compressible stages preserving a coordinate foliation

On each stage allow \(b=(u(t,x_1),v(t,x_1,x_2))\) or the same form with coordinates exchanged. The two components can both be nonzero and \(\mathrm{div}\,b\) can be nonzero. Assume just the README compression bounds for the *whole* flow at all times. For every backward stage trajectory map, the map from its initial time to any intermediate time has determinant between \(k=(\kappa')^2\) and \(k^{-1}\). I claim its final displacement satisfies
\[
 \int |D(\Phi-\mathrm{id})|\le C k^{-6}\int_{\rm stage}\!\int |Db|. \tag{3}
\]
Use increasing stage time in the chosen direction, replacing \(b\) by its time-reversed negative for a backward stage. Write the lifted flow as \((\phi_t(a),\psi_t(a,s))\). The scalar \(\psi_t(a,\cdot)\) is an increasing degree-one circle map. Integrating its Jacobian \(J_t=\phi_t'\partial_s\psi_t\) in \(s\) gives \(k\le\phi_t'\le k^{-1}\), and division yields \(k^2\le\partial_s\psi_t\le k^{-2}\). The inhomogeneous variational equation has the exact integrating factor
\[
 \partial_a\psi_t=(\partial_s\psi_t)
 \int_0^t\frac{v_{x_1}(\sigma,\Phi_\sigma)\phi'_\sigma}{\partial_s\psi_\sigma}\,d\sigma.
\]
Integrate in \((a,s)\). Changing variables by \(\Phi_\sigma\) divides the integrand by \(J_\sigma\), leaving the coefficient \(\partial_s\psi_t/(\partial_s\psi_\sigma)^2\le k^{-6}\). The other two nontrivial entries satisfy
\[
 \int|\phi_t'-1|\le\int_0^t\!\int |u_{x_1}|,\qquad
 \int|\partial_s\psi_t-1|\le k^{-1}\int_0^t\!\int |v_{x_2}|.
\]
For the first integrate \(\partial_t\phi_t'=u_{x_1}(t,\phi_t)\phi_t'\) and change base coordinate. For the second integrate \(\partial_t\partial_s\psi_t=v_{x_2}(t,\Phi_t)\partial_s\psi_t\) and use \(\partial_s\psi_t/J_t=1/\phi_t'\). This proves (3). Hence the \(n\)-stage conclusion applies to these flows, with constants depending on \(\kappa'\), even with arbitrary within-stage time dependence.

For a *single* stage one gets the stronger order \(1/\varepsilon\). Write the inverse lift as \(p\mapsto p+w(p)\). For every pair in the terminal plan, the torus triangle inequality gives \(R-\varepsilon\le |w(p)-w(q)|\). The plan is bounded by the uncolored product ball kernel. The fundamental theorem on each straight translation segment then gives
\[
 m(R-\varepsilon)\le \fint_{B_\varepsilon(0)}\int |w(p+h)-w(p)|\,dp\,dh
 \le \varepsilon\|Dw\|_1\le C\varepsilon k^{-6}B.
\]
This gives the stated order for \(\varepsilon<R/2\). The earlier coarse-scale argument applies above \(R/2\).

# A coordinate estimate for compressible velocities

Working result, 2026-11-23. The following estimates use the compression hypotheses in the README and allow all four first derivatives of the velocity to be nonzero. Write \(S=\int_0^1\!\int(|\partial_2 b_1|+|\partial_1 b_2|)\). If
\[
 D=\int_0^1(\|\partial_1 b_1(t)\|_\infty+\|\partial_2 b_2(t)\|_\infty)\,dt,
\]
then every-ball mixing at radius \(e\) implies
\[
 \log(1/e)\le C_{\kappa'}(1+S+D). \tag{1}
\]
The constants for this additive estimate do not require a lower bound on the mixed fraction beyond strict positivity. A second estimate replaces the uniform norms by one-dimensional maximal functions. Set
\[
 w_t(y)=2\sum_{i=1}^2\mathcal M_i(|\partial_i b_i(t)|)(y),\qquad U=\int_0^1\!\int w_t.
\]
Here \(\mathcal M_i\) is the centered maximal function on the circle in direction of the \(i\)-th coordinate with the other coordinate fixed. Then
\[
 \log(1/e)\le C_{\kappa,\kappa'}(1+U+S+US^2). \tag{2}
\]
In particular the off-diagonal derivatives can be merely integrable in both estimates. The one-dimensional maximal theorem bounds each term of \(U\) by the corresponding \(L_t^1L_x^p\) norm for \(p>1\), or by its \(L_t^1 L\log L_x\) norm using the normalized Luxemburg norm on the unit torus. For the latter assertion one may use the weak \((1,1)\) bound for the fiberwise maximal operator integrated over all fibers, followed by the usual layer-cake estimate at the normalized level. Neither estimate supplies the needed uniform linear bound in terms of the README action alone.

## Proof

Let \(x,y\) be shortest lifts of the observing source and a nearest target, ordinary in (1) or multiplicatively weighted in (2). Write \(u=x-y\), \(d=|u|\), and \(z_i=y+u_i e_i\). For the \(i\)-th velocity component write
\[
 u_i[b_i(x)-b_i(y)] =u_i[b_i(x)-b_i(z_i)]+u_i[b_i(z_i)-b_i(y)]. \tag{3}
\]
The first difference runs along the other coordinate and starts at the observing source. For the ordinary distance \(d(x,X_t(A^c))\), the integral of its absolute contribution divided by \(d^2\) against any source density bounded by \(M\) is at most \(CM\|\partial_{3-i} b_i\|_1\). In fact, for every strain point \(z\) on the segment the source has the form \(z+s e_{3-i}\), and \(|s|\le d\le |s|+d_z\), \(d_z\le2d\), \(|u_i|\le\sqrt{d^2-s^2}\), with \(d_z=d(z,X_t(\overline{A^c}))\). The integrable upper bound in [the shear calculation](shear-directions.md) applies directly, since \(\partial_{3-i}b_i\) is evaluated at the actual strain point with both its coordinates. The second term divided by \(d^2\) is at most \(\|\partial_i b_i\|_\infty\). Apply (3) along the transported material band, using its density bound \(1/\kappa'\). The initial integral of \(-\log d\) in material coordinates is finite and the terminal one is at least \(\tfrac12\log(1/e)\). This proves (1).

For (2), take the good opposite labels, source measure, and weighted distance \(D_t(a)=\min_{y_0\in G}\exp(W_t(y_0))(e+d(X_t a,X_t y_0))\) from [the material selection argument](weighted-nearest.md), with precisely the \(w\) defined above. A value of \(w_t\) is continuous since the smooth periodic profiles have a common modulus of continuity over every centered interval average. For the first term of (3) divided by \(d(d+e)\), the half-line estimate (4)–(5) in that argument bounds its integral against the transported source measure by \(CM[1+\sqrt{K\log(1/e)}]\|\partial_{3-i}b_i\|_1\). The second differences obey \(|b_i(z_i)-b_i(y)|\le 2|u_i|\mathcal M_i(|\partial_i b_i|)(y)\) by using the centered interval of radius \(|u_i|\le1/2\) at the target. Consequently the sum of their negative rates is at most \(w_t(y)\) in absolute value. The material derivative of the log weight at each active target pays these differences in full. Integration gives
\[
 m\log((1/8+e)/(2e))\le mK+CM S[1+\sqrt{K\log(1/e)}],
\]
where \(m\ge\kappa\kappa'/8\), \(M=(\kappa')^{-2}\), and \(K=2U/[(\kappa\kappa'/4)(\kappa')^2]\). Young's inequality gives (2). The choice of an active nearest lift affects none of these estimates.

## A sharp feature of the one-line angular bound

At a fixed strain point, even bounded log-weight oscillation allows square-root growth in the number of scales. On the plane take the observing points \(x=(0,s)\), target segment \(p=(t,0)\) for \(t_0\le t\le t_1\), and weights \(k(p)=(t_1/t)^\beta\). For the unregularized distance the minimizing tangential coordinate solves
\[
 t=s\sqrt{\beta/(1-\beta)},\qquad
 \frac{t}{s^2+t^2}=\frac{\sqrt{\beta(1-\beta)}}{s}.
\]
It is the unique global minimum on the segment whenever the formula gives an interior point, by the sign change of the derivative of \(t^{-\beta}\sqrt{s^2+t^2}\). For \(\beta=1/J\) and \(t_1/t_0=\exp J\), the total log-weight oscillation is exactly one. Integrating along the corresponding \(s\)-range gives \(\sqrt{J-1}\). Choose \(t_1=\sqrt{\beta/(1-\beta)}/16\) to keep the segment and observing points inside one torus chart. The same lower bound up to an absolute factor holds with positive regularizer \(e=t_0^2\) for \(J\ge4\): the stationary equation is \((1-\beta)t^2=\beta s^2+\beta e\sqrt{s^2+t^2}\). On the middle half of the logarithmic observing interval its positive solution is interior and lies between \(s\sqrt{\beta/(1-\beta)}\) and twice that value. The sign of the derivative changes just once, since \(t^2/[\sqrt{s^2+t^2}(e+\sqrt{s^2+t^2})]\) is strictly increasing in \(t\). The angular weight is therefore at least \(c\sqrt\beta/s\) there, and \(\log(1/e)=2J+O(\log J)\). This example tests the one-line estimate only. Turning it into a rate bound for an actual flow would require controlling averages in tangential position, geometry at the other endpoint, or the evolution of weights.

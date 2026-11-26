# A dense material boundary at arbitrarily small action

Working obstruction, 2026-11-23. Given any \(0<\varepsilon<1/8\) and any \(\eta>0\), a smooth area-preserving flow from the prescribed half-band \(A\) can have action below \(\eta\), \(\varepsilon\)-dense final boundary on the entire torus, and \(|X_1(A)\triangle A|<\eta\). The construction also makes the mean logarithmic proximity to an entire family of material level curves large. This tests a possible extension of the nearest-boundary observable in [Cooperman's shear theorem](https://arxiv.org/pdf/2206.14239).

## Moving one marked point per column and per boundary circle

Let \(N=\lceil1/\varepsilon\rceil\), \(h=1/N\), \(x_k=kh\) and \(0<\delta<h/100\). Set \(H=1/2-4\delta\). Choose smooth nondecreasing \(c(t)\) from 0 to \(H\) on \([0,1]\). Move the marked points on each original boundary circle along \(z_{k,j}(t)=(x_k,j/2+c(t))\), \(j=0,1\). Around each moving point use the stream function
\[
 \psi_{k,j}(t,x)=c'(t)(x_1-x_k)\chi((x-z_{k,j}(t))/\delta),
\]
where \(\chi\) is smooth, equals one near zero, and vanishes outside the unit disk. Coordinates are local lifts on the support, and \(b=\sum\nabla^\perp\psi_{k,j}\), with \(\nabla^\perp=(-\partial_2,\partial_1)\). The supports are disjoint at every time. The marks have exactly the required velocity. Each summand has \(|Db|\le C|c'|/\delta\) on area at most \(\pi\delta^2\). Thus
\[
 B\le C N\delta,\qquad |X_1(A)\triangle A|\le 2N\delta .
 \tag{1}
\]
Indeed the whole flow is the identity outside the columns \(|x_1-x_k|<\delta\). The action and symmetric difference can be made arbitrarily small at each fixed \(\varepsilon\).

In column \(k\), on each original circle \(x_2=j/2\) take the short arc between the mark and \((x_k+2\delta,j/2)\). Its second endpoint remains fixed. Its final image stays in \(|x_1-x_k|\le2\delta\) and connects heights \(j/2\) and \(j/2+H\). The swept neighborhoods for \(j=0\) and \(j=1\) are separated by a gap, so the arc stays in one lifted vertical coordinate interval and attains all intermediate heights. Every point on the torus is consequently within horizontal offset \(h/2+2\delta\) and vertical offset at most \(4\delta\) of the final boundary. Since the Euclidean distance is then below \(\varepsilon\), the boundary is \(\varepsilon\)-dense.

In particular \(\int_A\log[1/d(X_1(a),\partial X_1(A))]\,da\ge\tfrac12\log(1/\varepsilon)\), while its initial value is a numerical constant. Ball mixing from the README still requires a positive volume fraction. For instance, a radius-\(\varepsilon\) ball centered at height \(1/4\) sees the opposite color only in the narrow columns, with fraction at most \(C\delta/\varepsilon\) since \(h\asymp\varepsilon\).

## Averaging over every material height still permits this example

For \(a\in[0,H]\), let \(\Sigma_a=X_1(\mathbb T\times\{a\})\). At final height \(H\) the horizontal segment from \((x_k,H)\) to \((x_k+2\delta,H)\) has inverse heights 0 and \(H\) at its two ends. Its inverse stays in the lower lifted vertical interval. Continuity therefore gives a point of \(\Sigma_a\) on that segment for *every* \(a\in[0,H]\). It came from inside the same column of half-width \(2\delta\). The original horizontal arc at height \(a\) from this preimage to the fixed point \((x_k+3\delta,a)\) stays inside the enlarged column before and after transport. Its final image attains every height between \(a\) and \(H\). Thus for \(a\le x_2\le H\), one has \(d(x,\Sigma_a)\le h/2+3\delta\le\varepsilon\), uniformly in \(x_1\).

It follows that
\[
 \int_\mathbb T\int_{\mathbb T^2}\log\frac{1}{d(x,\Sigma_a)}\,dx\,da
 \ \ge\ \frac{H^2}{2}\log(1/\varepsilon).
 \tag{2}
\]
The initial integral is finite and independent of \(\varepsilon\), and the integrand is nonnegative on the unit torus. Even many different material heights can be present in a thin filament with arbitrarily little area. Any argument that replaces opposite-phase volume by mere intersections with these curves faces (1)–(2).

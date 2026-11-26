# Pair separation at one scale and the cost of summing scales

Working calculation, 2026-11-23. The flow and the ball-mixing hypotheses throughout are those of the project README. Write \(A_* = \mathbb T\times[1/8,3/8]\), \(R=1/8\), and \(d\) for torus distance.

## A terminal measure of pairs

For \(p,q\) at the terminal time, use the measure
\[
 d\pi_1(p,q)=\frac{1}{|B_\varepsilon|}\,
 {\bf1}_{X_1(A_*)}(p){\bf1}_{X_1(A^c)}(q)
 {\bf1}_{d(p,q)<\varepsilon}\,dp\,dq .
\]
Its mass \(m\) is at least \(\kappa|X_1(A_*)|\ge \kappa\kappa'/4\). Each marginal density is at most one. Transport both particles by \(Y_t=X_t\circ X_1^{-1}\) to get \(\pi_t\). Each marginal density is at most \(M=(\kappa')^{-2}\), since \(|Y_t^{-1}(E)|=|X_1(X_t^{-1}(E))|\le M|E|\). At time zero every selected pair is at distance at least \(R\).

## One annulus

Take \(r\le R/2\) and restrict \(\pi_t\) to \(r\le d(x,y)<2r\). Denote its two marginal densities by \(u_{t,r},v_{t,r}\). Define \(H_r(z)={\bf1}_{0<d(z,0)<4r}/(r\,d(z,0))\). There is a numerical constant \(C\) for which
\[
 \int_{r\le d<2r}\frac{|b(x)-b(y)|}{r}\,d\pi_t
 \le C\int |\nabla b(z)|\,[H_r*(u_{t,r}+v_{t,r})](z)\,dz. \tag{1}
\]
To see this, average \(|b(x)-b(w)|+|b(w)-b(y)|\) over \(w\in B(x,r)\). This averaging set lies inside \(B(y,3r)\). Integrating the fundamental theorem of calculus on segments from each endpoint gives an upper bound of \(C\int_{B(x,3r)} |\nabla b(z)|/d(x,z)\,dz\) and its counterpart at \(y\). Divide by \(r\) and integrate against the restricted plan. The argument uses Euclidean lifts inside the indicated balls. Also \(\|H_r\|_1=8\pi\), uniformly in \(r\).

## A sufficient packing estimate

Use the disjoint annuli with \(r_j=2^j\varepsilon\), \(j=0,\ldots,N-1\), where \(N=\lfloor\log_2(R/\varepsilon)\rfloor\) and \(\varepsilon<R/2\). The observable \(\min\{\log 2,\max\{0,\log(d/r_j)\}\}\) drops by \(\log 2\) along every selected pair between the initial and final times. Its derivative in absolute value is at most \(|b(x)-b(y)|/r_j\) on its annulus and vanishes off it almost everywhere in time. Consequently,
\[
 mN\log 2\le C\int_0^1\!\int |\nabla b(t,z)|\,W_t(z)\,dz\,dt,\qquad
 W_t=\sum_j H_{r_j}*(u_{t,r_j}+v_{t,r_j}). \tag{2}
\]
A uniform upper bound for \(W_t\) on the strain would give the logarithmic small-scale bound. For instance, if at each time at most \(K\) of the annuli carry any mass, then the bound is \(16\pi MK\). A separate easy case is when the balls of influence of different annuli have bounded overlap on the support of \(|\nabla b|\). Both conditions concern intermediate times.

In general \(\sum_j(u_{t,r_j}+v_{t,r_j})\le 2M\), which gives \(\|W_t\|_p\le CpM\) for \(1<p<\infty\). Indeed, for a nonnegative dual function \(g\), \(H_r*g\le C\mathcal Mg\) by summing concentric annuli, and \(\|\mathcal M g\|_{p'}\le Cp\|g\|_{p'}\). This yields exponential distribution tails for \(W_t/M\) by Chebyshev. It still allows log-sized values on very thin shear layers. For the reflection plan in the first log entry, (1) summed over the relevant annuli has a left side of order \(\log(1/\delta)\) against a shear of total variation two. This example tests the marginal-density argument. Whether the terminal construction admits a selection with uniformly bounded strain-weighted congestion is open here.

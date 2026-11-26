# Sharp net logarithmic energy change across one arbitrary shear

Working calculation, 2026-11-23. Take the flat torus, density one, \(F(x,y)=(x+s(y),y)\), \(A=|Ds|(\mathbb T)\), and the [truncated resolvent energy](conformal-log-energy.md). Uniformly in the cutoff \(0<e<1\), every bounded scalar satisfies
\[
 |\mathcal H_e(f\circ F^{-1})-\mathcal H_e(f)|
 \le C\|f\|_\infty^2\,[\log(1+A)+A\log(1+1/A)].                        \tag{1}
\]
In particular the net unit-action test holds for all such maps and all scalars. At small action the logarithm multiplying \(A\) is necessary, even when there are just two constant plateaus. The result applies to the final displacement of a shear also when its time derivative changes sign arbitrarily often.

Write \(f=\sum_k g_k(y)e^{2\pi ikx}\), \(a_k=\sqrt{1+(2\pi k)^2}\), and \(b_k=\sqrt{e^{-2}+(2\pi k)^2}\). At frequency \(k\) the quadratic form consists of a constant times \(\|g_k\|_2^2\) plus
\[
 \int_0^\infty(e^{-a_k h}-e^{-b_k h})\|g_k(\cdot+h)-g_k\|_2^2\,\frac{dh}{h}.
\]
This follows from \(2\int_0^\infty (1-\cos(\xi h))e^{-a h}dh/h=\log(1+\xi^2/a^2)\). The shear multiplies \(g_k(y)\) by \(\exp(-2\pi iks(y))\). The change of the squared difference under the integral is bounded pointwise by
\[
 (|g_k(y)|^2+|g_k(y+h)|^2)\min(2,2\pi|k|\,|s(y+h)-s(y)|).
\]
Each squared term can use the variation maximal function at its own point: \(|s(y+h)-s(y)|\le C h\mathcal M|Ds|(v)\) for either endpoint \(v\), for almost every pair. For \(h\ge1\) use periodicity and the total variation instead. Since \(2\pi|k|\le a_k\), integration of the exponential kernel against the above minimum costs at most \(C\log(1+\mathcal M|Ds|(v))\). This estimate is uniform in \(k\), and \(\sum_k|g_k(v)|^2\le\|f\|_\infty^2\). The one-dimensional maximal inequality followed by layer cake gives
\[
 \int\log(1+\mathcal M|Ds|)\le\int_0^\infty\min(1,CA/t)\frac{dt}{1+t}
 \le C[\log(1+A)+A\log(1+1/A)].
\]
This proves (1), interpreted as zero for \(A=0\).

## Sharpness for small displacements

Let \(s=D\mathbf1_{(0,1/2)}\) with \(0<D\ll1\), \(e\le D/100\). For dyadic integers \(k=2^j\) with \(10\le k\le1/(20D)\) take \(r_k=1/(2\pi k)\), \(I_k=[r_k,3r_k/2]\). On \(I_k\) set \(f(x,y)=\cos(2\pi kx+\theta)\), on \(-I_k\) use \(\cos(2\pi kx)\), and use zero elsewhere. Choose \(\theta=-\pi/2\), so for the shifted positive strip its cosine correlation with the negative strip goes from zero to \(-\sin(2\pi kD)\). All strips are disjoint. In the frequency formula the only changed pairs have one point in each of \(\pm I_k\) at the *same* \(k\); every such contribution is nonnegative. The shortest positive lag from the negative to the positive strip is in \([2r_k,3r_k]\). Its kernel is bounded below by \(c/r_k\) because \(a_k r_k\) is comparable to one and \(b_k r_k\) is large. Integrating these pairs gives at least \(c r_k\sin(2\pi kD)\ge c'D\) at each frequency. Hence the net energy gain is at least \(cD\log(1/D)\) for all sufficiently small \(D\), while \(A=2D\). The jump shear can be smoothed away from the finitely many active strips at the same variation; for fixed cutoff the scalar can likewise be smoothed in \(L^2\). This finite-change calculation is consistent with the instantaneous shear example in [Carbon's Eulerian note](../carbon/eulerian_and_conveyor.md).

## A lower bound on the square-rotation cost of approximating a small slide

The smooth small slide used above cannot even be approximated in measure by square quarter turns whose total squared side lengths are \(O(D)\), uniformly as \(D\downarrow0\). In fact every such limiting cost is \(\ge cD\log(1/D)\). This constrains reductions from arbitrary BV velocities to the discrete mixing model of Hadžić, Seeger, Smart and Street. Their Theorem 7.1 proves a logarithmic lower bound for a discrete square-rotation mixer. The present test concerns the cost of reproducing a particular smooth, small-action map. [Hadžić et al., §7](https://people.math.wisc.edu/~aseeger/papers/hsss-final.pdf)

For our own energy, a quarter turn of any axis-aligned square \(Q\) of side \(R\le1/2\) changes \(\mathcal H_e(f)\) by at most \(CR^2\|f\|_\infty^2\). Indeed the heat representation of \(m_e\) makes its form half the double integral of \(|f(x)-f(y)|^2 K_e(x-y)\), with
\[
 K_e(z)=\int_0^\infty (e^{-t}-e^{-t/e^2})p_t(z)\,dt/t .
\]
The periodized Gaussian bounds give \(K_e(z)\le C/d(z,0)^2\), \(|\nabla K_e(z)|\le C/d(z,0)^3\). The kernel is invariant under lattice quarter turns. Only crossing pairs \(x\in Q,y\notin Q\) change. For distances less than a large multiple of \(R\) (before or after the turn), bound the two kernels separately. Changing variables in the rotated term and using \(|Q\setminus(Q-h)|\le C R|h|\) gives \(O(R^2)\). For larger distances the mean-value bound costs at most \(CR/d(x,y)^3\), whose integral in \(y\) is bounded, followed by integrating \(x\) over \(Q\). This proves the single-turn estimate. Telescoping it for the bounded scalar in the sharpness example gives the claim. At fixed \(D,e\), convergence of the volume-preserving maps in measure to the smooth slide implies convergence of inverses in measure (compose with the uniformly continuous inverse of the slide), hence of the transported bounded scalar in \(L^2\) by approximation. The cutoff energy is continuous in \(L^2\). This argument leaves open simulation of a whole unit-action slice at bounded rotation cost.

For the square-only approximation the elementary union-of-supports estimate is even stronger: a nontrivial half slide moves about half of all starting points, and the measure ever touched by square rotations is at most their total area. The energy lower bound has content for a larger model allowing arbitrary interspersed area-preserving globally quasiconformal maps, charged \(\log K\) per map. Such a map can move the whole torus; its flat logarithmic energy change in either direction is at most \(\log K\|f\|_2^2\), by shifting the scale of the Peetre variational competitor by \(\sqrt K\). Telescoping both types of moves retains the bound \(cD\log(1/D)\) on their combined cost.

# A shear test for logarithmic optimal transport

Working lemma, 2026-11-23. For the torus distance \(d\), let \(c_\delta(x,y)=\log(1+d(x,y)/\delta)\). This is a metric since \(1+(a+b)/\delta\le(1+a/\delta)(1+b/\delta)\). Let \(D_\delta(E)\) be the minimum integral of \(c_\delta\) among plans between \({\bf1}_E dx\) and \({\bf1}_{E^c}dx\), where \(|E|=1/2\).

**Partial result.** Given \(J\ge1\), there are a smooth area-preserving horizontal shear, a smooth area-half band \(E\) obtainable from the initial band, and \(\tau,\delta>0\) such that
\[
 D_\delta(E)-D_\delta(X_\tau E)\ \ge c J\tau,\qquad
 \int_0^\tau\!\int|\nabla b|=2\tau
\]
with a numerical \(c>0\). Thus even minimizing over opposite-color couplings fails to give a uniform incremental cost estimate on arbitrary prepared states. This calculation supplies no small-cost preparation of \(E\) from the original band.

## Calibrated pairs at separated scales

For \(j=0,\ldots,J-1\) set \(s_j=16^{-j}/64\) and \(s_*=s_{J-1}\). At level \(s=s_j\) take the \((16s)^{-1}\) points \(p=(16ks,0)\) on the horizontal circle. For each such \(p\) put a source disk of radius \(s/8\) at \(p+(s/2,s)\) and a target disk of equal radius at \(p-(s/2,s)\). All the disks are disjoint. Call the unions \(S,T\), and put \(n=(1,2)/\sqrt5\). Reflection in the line through \(p\) normal to \(n\) identifies the two disks at \(p\) by an area-preserving matching. Write \(h\) for the positive distance from a disk point to this line, so \(|h-\sqrt5\,s/2|\le s/8\). In a matched pair \(x-y=2h n\).

Take \(\delta=s_*/8\). Set \(a(x)=\tfrac12\log(1+2h(x)/\delta)\) on \(S\) and use the same formula for \(a(y)\) on \(T\). I claim
\[
 a(x)+a(y)\le c_\delta(x,y) \quad (x\in S,\ y\in T)
\]
with equality for the reflection. Within a cell use \(d(x,y)\ge h(x)+h(y)\) and the arithmetic-geometric mean inequality for \(\delta+2h(x),\delta+2h(y)\). Distances here use a common local lift. Between different cells of the same level the horizontal torus distance is at least \((16-1-1/4)s\). Between levels \(s/t\ge16\), the vertical distance is at least \(\tfrac78(s+t)\ge\tfrac78(4+1/4)\sqrt{st}\). In both cases this exceeds \(\sqrt{(\delta+2h(x))(\delta+2h(y))}\), which is at most \((\sqrt5+3/8)\sqrt{st}\). These comparisons prove the claim.

The function \(f(z)=\inf_{y\in T}(c_\delta(z,y)-a(y))\) is 1-Lipschitz for \(c_\delta\). It equals \(a\) on \(S\) by the claim and the reflection equality. On \(T\), using the point itself in the infimum gives \(f\le-a\), and using the Lipschitz inequality with its reflected partner gives the reverse bound. Hence the matching is optimal by direct integration of \(f(x)-f(y)\).

## Finite displacement and complementary colors

Take \(b=(-u(x_2),0)\) with \(u=1\) on all source disks and zero on the targets. Use one smooth monotone rise in \((-s_*/2,s_*/2)\) and a monotone fall near \(1/2\). The total variation is two and compression is one. During \(0\le t\le\tau=s_*/8\) the separation of a reflected pair is \(v_t=2h n-t e_1\). Its cost derivative is \(- (v_t)_1/[|v_t|(\delta+|v_t|)]\). At level \(s\), \((v_t)_1>0.75s\), \(|v_t|<2.62s\), and \(\delta+|v_t|<2.75s\). Thus the derivative is at most \(-1/(16s)\). The total source area at that level equals \(\pi s/1024\). The reflected plan loses at least \(G=\pi J\tau/16384\) in cost. Reoptimization can only lower its terminal cost further.

Fill \(U=\mathbb T^2\setminus(S\cup T)\) with both colors. On every mesh square of diameter at most \(\eta\), split its intersection with \(U\) into equal-area sets \(U_+,U_-\). Their portions in a square can be matched inside that square. Set \(E=S\cup U_+\). At time zero integrate the calibration \(f\) against the signed colors. The background changes this lower bound by at most \(\frac12 c_\delta(\eta)\), with \(c_\delta(r)=\log(1+r/\delta)\). At time \(\tau\) use the transported disk matching and the transported background matching. The latter costs at most \(\tfrac12 c_\delta(L\eta)\), where \(L=\operatorname{Lip}(X_\tau)\) is finite. Taking \(\eta\) sufficiently small gives a net decrease at least \(3G/4\).

For completeness this test persists on the smooth orbit of the original band. For fixed \(J,\delta\), changing an area-half set on area \(e\) changes \(D_\delta\) by at most \(e\sup c_\delta\). Indeed, on each of the two marginals keep the common part and recouple the discrepancy of mass \(e/2\), using the triangle inequality for transport. The same area error holds after the shear. Approximate \(E\) in measure by exactly half of the squares of an even square grid, using the convergence of cell averages and correcting the count. A finite sequence of adjacent square exchanges realizes that grid permutation from the half band. Each exchange can be approximated in area to arbitrary accuracy by a smooth incompressible map supported in the two-square rectangle. In affine coordinates centered in the rectangle, take nested homothetic smooth centrally symmetric rounded rectangles filling almost all of it. The Hamiltonian equal to the squared gauge of one such rounded rectangle on an annulus generates the same period on each of its homothetic levels by degree-two homogeneity. Central symmetry makes the half-period map \(z\mapsto-z\). Flatten the Hamiltonian near the center and the outer boundary, leaving an arbitrarily small area exceptional set. Affine conjugation preserves the unit Jacobian of the map. The approximation errors of finitely many exchanges add by area preservation. Choose them so that replacing \(E\) by the resulting smooth transported band costs less than \(G/4\) in the drop estimate.

The scales in this construction refer to a short shear interval and to its cost functional. A final ball-mixing condition with uniformly cheap total preparation has not been obtained.

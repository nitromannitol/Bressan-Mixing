# Optimal loss for one global quasiconformal comparison map

Working counterexample to using the right side of Carbon's quasiconformal-displacement inequality as a uniform slice bound, 2026-11-23. Take the smooth incompressible horizontal half-slab slide
\[
 F_e(x,y)=(x+\tfrac12 U_{e^2}(y),y)
\]
where \(U_{e^2}\) mollifies the indicator of the upper half-circle at width \(e^2\). This is the endpoint of a steady shear of action exactly one. Write \(D_e=\log(1/e)\). As \(e\downarrow0\),
\[
 \inf_{\widetilde F}\left[\log K(\widetilde F)
 +\int\log\bigl(1+d(\widetilde F^{-1}F_e z,z)/e\bigr)dz\right]
 \asymp\log D_e .                                                        \tag{1}
\]
The infimum includes all smooth orientation-preserving global quasiconformal comparison diffeomorphisms, with no compression constraint on the comparison map. The actual logarithmic energy change is bounded by a numerical constant for every bounded scalar of norm at most one, by [the shear bound](shear-log-energy.md).

Put \(G=\widetilde F^{-1}\), \(K=K(\widetilde F)\), and \(H=F_e^{-1}\). The displacement integral is \(J=\int\log(1+d(Gp,Hp)/e)dp\) by area preservation of \(F_e\). The area \(\eta\) where \(d(Gp,Hp)>1/16\) is at most \(J/\log(1+1/(16e))\). Also \(\int |DG|_{\rm op}^2\le K\int \det DG=K\). This uses the equality of planar maximal distortions of a map and its inverse.

If \(v=8(\eta+e^2)\le1/8\), consider pairs \(p,p+v e_2\) with heights of \(p\) between \(-v+e^2\) and \(-e^2\). Both endpoints lie on opposite constant plateaus, and both avoid the exceptional set for starts of area at least \(v-2e^2-2\eta\ge3v/4\). The two \(H\)-images have horizontal torus gap \(1/2\), so the two \(G\)-images have distance at least \(3/8\). By the fundamental theorem along vertical segments and Cauchy–Schwarz,
\[
 c v\le\int d(G(p+v e_2),G(p))^2dp
 \le v^2\int|DG|_{\rm op}^2\le K v^2 .
\]
If \(v>1/8\), \(K\ge1\) gives the same consequence with a smaller numerical constant. Thus \(K(\eta+e^2)\ge c\). If \(K\ge\sqrt{D_e}\) its logarithm already costs at least \(\tfrac12\log D_e\). Otherwise \(\eta\gtrsim D_e^{-1/2}\) for small \(e\), whence \(J\gtrsim\sqrt{D_e}\). This proves the lower bound in (1).

For the upper bound take \(\widetilde F\) to be the same shear smoothed on width \(w=1/D_e\). Then \(K\le C(1+w^{-2})\), and outside area \(O(w+e^2)\) the inverse comparisons agree identically. On the remaining area their torus distance is bounded by the diameter. Thus \(J=O(1)\) and \(\log K=O(\log D_e)\). This proves (1). A single comparison map suffices to prove a variational inequality, but optimizing that bound still incurs an unbounded loss on this example. [Carbon's competitor, eq. (2.1)](../carbon/lusin_bv_and_quasiconformal_competitor.md)

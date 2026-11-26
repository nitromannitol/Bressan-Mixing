# Exact expansion for equal-width two-shift combs and a test of spatially varying resolvent scales

## The comb at any amplitude

In Carbon's [comb calculation](../carbon/whitney_peetre_and_comb_duality.md), the final constant for the unit-action comb with \(N\ge2\) is correct. The maximizing argument, involution and integral take the following form. Let strip width \(w=1/(2N)\); alternate shifts 0 and \(D\in(0,1/2]\). Write \(v\) for the vertical separation. The maximum gain over horizontal offsets is
\[
 H(v)=\tfrac12\log\frac{(D+\xi(v))^2+v^2}{\xi(v)^2+v^2},\qquad
 \xi(v)=\min\left(\frac{\sqrt{D^2+4v^2}-D}{2},\frac12-D\right).       \tag{1}
\]
For any horizontal distance \(z\in[0,1/2]\), the final horizontal distance is at most \(\min(z+D,1/2)\). For \(z\le1/2-D\) equality is attainable with the correct orientation. For larger \(z\) the bound decreases in \(z\) in the ratio and cannot improve the optimum. Differentiating on the first interval gives \(z(z+D)=v^2\) at the free maximizer. On this branch \(H(v)=\operatorname{arsinh}(D/(2v))\).

The positive decreasing function \(H\) is convex. This follows directly on the free branch. On the capped branch take \(A=1/4,\ B=(1/2-D)^2\). The sign of \(H''(v)\) is that of \(3v^4+(A+B)v^2-AB\), positive since \(v^2\ge\sqrt{AB}\) on that branch. The derivatives agree at the switch by stationarity in \(z\). This also covers \(D=1/2\) for \(v>0\).

For an endpoint at distance \(s\) from the nearest interface set \(g=\tfrac12 H(2s)\). Opposite-shift pairs have \(v\ge s(x)+s(y)\). Monotonicity and convexity of \(H\) pay their gain by \(g(x)+g(y)\); same-shift pairs have zero cost. Pair reflected heights about each interface, with horizontal offset of size \(\xi(2s)\) pointing from the unshifted endpoint toward the shifted one in the initial horizontal difference \(x_{\rm shifted}-x_{\rm unshifted}\). This sign alternates with the interface when ordered by height. Each interface pairing and its inverse preserve area. Both endpoints attain equality in the majorant almost everywhere. The optimum for unit marginal bounds is therefore
\[
 I(F)=\frac1w\int_0^w H(v)\,dv.                                         \tag{2}
\]
When \(D+\xi_{\rm free}(w)\le1/2\), (2) equals
\[
 \operatorname{arsinh}\frac{D}{2w}
 +\frac{D}{2w}\operatorname{arsinh}\frac{2w}{D}.
\]
In particular \(D=w,\ N\ge2\) gives \(\int_0^1\operatorname{arsinh}(1/(2t))dt=(5/2)\log((1+\sqrt5)/2)\). For \(D=w=1/2\), (2) gives \((\log2)/2+\pi/4\). Regularizing the finitely many jumps preserves the variation and converges to these values for each fixed regularized cost; the exact assertions here concern the displayed strip maps.

## The spatial Dirichlet factor in the Whitney argument

In Carbon's Proposition 2 the physical Dirichlet term on \(U_r\) contributes, after \(x=F(a)\), \(r^2\det DF(a)|DF(a)^{-T}\nabla u(s,a)|^2\) with \(s=r/\ell(Fa)\). A sufficient pointwise hypothesis for the stated main-term comparison, uniformly in the scalar, is
\[
 \ell(Fa)^2\det DF(a)\|DF(a)^{-T}\|_{\rm op}^2\le1
 \quad\text{where }\ell(Fa)>e.                                          \tag{3}
\]
The stated scalar extension condition gives a bound of order \(1/r\) for its full spatial gradient. The change of variables by itself does not give (3) or the claimed tensor comparison from this bound. With (3) **and** the separate extension bound across the holes, the stated proof goes through. A uniform constant in (3) also suffices for the final additive estimate: the integrated *initial Dirichlet part alone* is at most \(\|f_0\|_{L^2(\rho_0)}^2\), by integrating \(2r^2\lambda/(1+r^2\lambda)^2\) against \(dr/r\) in the spectral theorem. The fidelity term retains coefficient one.

On a single ramp one can use a constant multiple of \(1/H\) on each of the two transition strips and increase \(\ell\) away from their union. But (3) and a global \(1\)-Lipschitz restriction impose a loss on the [dense thin ramps](capacity-and-displacement.md). Take \(e=1/N,\ H=N\), and choose identical smooth shear bumps of width \(d=(H^2N^3)^{-1}\) on \(x=j/N\). On the centers their slope is \(H\). Any continuous \(\ell\) satisfying (3) a.e. off its floor must there be \(\le\max(e,C/H)\), by continuity of the derivative of this smooth map. Every point is within \(1/(2N)\) of a center line. Thus \(\int\log(1/\ell)\ge\log N-O(1)\), including if the constant-factor version of (3) is used. The action is \(O(HNd)\) and the true energy change at cutoff \(e\) is \(O(Hd/e)\to0\) by the displacement competitor. This tests the scalar-independent geometric implementation of the Whitney certificate. A criterion adapted to the particular scalar, or one permitting comparison by local displacements, could behave differently.

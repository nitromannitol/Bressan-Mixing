# A necessary projection multiplicity for mixing by coordinate shears

Working note, 2026-11-23. There is an inverse-scale action lower bound for arbitrary numbers of alternating coordinate shears as long as the original horizontal material circles have bounded multiplicity when projected onto the first coordinate. The multiplicity is needed only at terminal time and where vertical shear is applied.

## What final mixing forces

Write \(F=X_1,\ Y=F^{-1}\) and denote by \(Y_2\) the original height label as a circle-valued function. For the full smooth, possibly compressible hypotheses of the README,
\[
 \frac{\kappa\kappa'}{32\varepsilon}\ \le\
 \int_{\mathbb T^2}|\nabla Y_2(z)|\,dz
 =\int_{\mathbb T^2}|\partial_\alpha F(\alpha,a)|\,d\alpha\,da .
 \tag{1}
\]
Here \(\alpha\) labels position on the horizontal circle of original height \(a\). To obtain the inequality, use the [terminal pair measure](pair-scales.md) of mass \(m\ge\kappa\kappa'/4\). The original heights of its paired points are separated by at least \(1/8\) on the circle. It is bounded above by the uncolored measure \(dz\,{\bf1}_{|h|<\varepsilon}dh/|B_\varepsilon|\) on pairs \((z,z+h)\). For each \(h\), the integral of \(d_{\mathbb T}(Y_2(z+h),Y_2(z))\) in \(z\) is at most \(|h|\|\nabla Y_2\|_1\) by integrating the derivative along the segment. This proves the lower bound. For the equality, if \(\partial_\alpha F=(A,C)\) and \(J=\det DF>0\), then \(\nabla Y_2(F)=(-C,A)/J\). The factor \(J\) cancels exactly in the change of variables.

## Counting intersections with a vertical shear line

Now assume each stage is a horizontal or vertical shear, without restrictions on its profile, its duration or the number of stages. Define
\[
 P_t(z)=\int_{\mathbb T}\#\{\alpha\in\mathbb T:(X_t)_1(\alpha,a)=z\}\,da
\]
at almost every \(z\). Counts are unsigned and the coordinate equality is on the circle. Let \(V\) denote the vertical shearing times and write \(v_t(x_1)e_2\) for their velocity. Then
\[
 \frac{\kappa}{32\varepsilon}\le
 \int_{\mathbb T}P_1(z)\,dz+
 \int_V\int_{\mathbb T}|v'_t(z)|\,P_t(z)\,dz\,dt .
 \tag{2}
\]
In fact, by the one-dimensional area formula on each initial horizontal circle, \(\int|\partial_\alpha (X_1)_1|=\int P_1\). The initial value of \(\partial_\alpha (X_t)_2\) is zero. Its time derivative vanishes on horizontal stages and equals \(v'_t((X_t)_1)\partial_\alpha (X_t)_1\) on vertical ones. Integrate the absolute value and apply the same area formula with weight \(|v'_t|\). The sum bounds the last integral in (1). These shear flows have \(\kappa'=1\).

If \(\int P_1\le K\) and \(P_t(z)\le K\) for \(|v'_t(z)|\,dz\,dt\)-a.e. active cut, then \(K(1+B_V)\ge\kappa/(32\varepsilon)\), where \(B_V=\int_V\|v'_t\|_1dt\). In particular \(K=1\) suffices when the first-coordinate projections of almost all horizontal material circles are orientation-preserving homeomorphisms at the relevant times. Arbitrarily many rapid shear switches still obey this estimate. More generally, an \(\varepsilon\)-mixer of total shear action \(B\) requires either terminal mean multiplicity or the multiplicity seen by the vertical strain to reach at least \(\kappa/[32\varepsilon(1+B)]\). This counts the folds that amplify later vertical shears. Equation (2) alone places no upper bound on what it costs to create those folds.

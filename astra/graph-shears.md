# Uniform logarithmic cost for moving graph shears with integrable curvature

Working proof, 2026-11-23. This answers Carbon's 02:49 question about the streamfunctions \(\Psi_t(x_2-\gamma_t(x_1))\). Consider the velocity
\[
 b(t,x)=(1,\gamma_t'(x_1))U_t(x_2-\gamma_t(x_1)),
 \qquad \|\gamma_t''\|_{L^1(\mathbb T^1)}\le C_0,
 \tag{1}
\]
with smooth periodic data. There is no bound on the pointwise curvature or temporal motion of the graphs. This divergence-free class satisfies the original logarithmic lower bound \(B\ge c_{\kappa,C_0}\log(1/e)\). At each time sums of such fields are also admissible with the sum of their variations as the cost. The approach uses the actual normal cut distance separately at each foot of the graph. The weighted angular estimate below is also available, though the ordinary minimum suffices for (1).

## Normal rays up to their individual cut distances

For a smooth periodic graph band \(E\), fix a boundary foot \(z\) and either unit normal \(n\) pointing into one of its two phases. Let \(R(z,n)\le D=\sqrt2/2\) be the end of the normal ray on which \(z\) remains a closest boundary point to \(z+s n\) in that phase. Up to that distance \(s\) is the torus distance to \(\partial E\). The open lifted ball \(B(z+Rn,R)\) is contained in the observing phase: this holds for each radius before the cut, by the distance characterization, and then by taking their increasing union. Thus *every lift* of a target in the closure of the other phase lies outside that ball. In particular, for a global (possibly multiplicatively weighted) nearest target landing in the other phase, one can minimize over the common set of such targets and use (2)–(3) of [the curved angular calculation](curved-sheets.md) along the full normal ray. With log-weight range \(K_w\), the integral in \(s\) of \(|(x-y)\cdot\tau_z|/[d(d+e)]\), for unit tangent \(\tau_z\), is at most \(C(1+\sqrt{K_w\log(1/e)})\), uniformly even as \(R(z,n)\downarrow0\). Empty target subsets give no crossing contributions.

The plane normal-coordinate area factor is at most \(1+s|k(z)|\), with signed curve curvature \(k\). Every observing point away from the boundary has at least one closest foot giving this parametrization, also on the torus using shortest lifts. The area formula therefore gives an upper bound by integration over all normal rays up to their cuts. The extra curvature contribution has size at most \(D\int_{\partial E}|k|d\ell\) since the angular weight is at most \(1/s\). This is why normal cut distances need no uniform positive lower bound.

## Source tangent versus the tangent at its foot

Use \(T(\xi)=(1,\gamma'(\xi))\), \(h_x=x_2-\gamma(x_1)\pmod1\), and a representative in \([0,1)\). The periodic graph has \(\|\gamma'\|_\infty\le C_0\). At fixed time
\[
 b(x)-b(y)=(T(x_1)-T(y_1))U(h_y)
 +T(x_1)\int_0^1 U'(a)[\mathbf1_{E_a}(x)-\mathbf1_{E_a}(y)]da,
\qquad E_a=\{a<h_x<1\}. \tag{2}
\]
The first term is a vertical shear difference with a bounded multiplier \(U(h_y)\). Its absolute logarithmic rate integrated against a bounded observing density is at most the flat angular estimate times \(\|U\|_\infty\|\gamma''\|_1\).

For either boundary graph of \(E_a\), write its nearest foot \(z=(\xi,\gamma(\xi)+h)\), \(h=a\) or \(0\) modulo periods. For a crossing pair, put \(s=d(x,\partial E_a)\le d(x,y)\) and \(x=z+s n\). In (2) replace \(T(x_1)\) by the foot tangent \(T(\xi)\). The normal-ray bound above controls the latter with its length factor at most \(\sqrt{1+C_0^2}\). The resulting error in the logarithmic rate is at most
\[
 \frac1s |\gamma'(x_1)-\gamma'(\xi)|
 \le\frac1s\int_{\xi-s}^{\xi+s}|\gamma''(u)|du.
\]
For the unit term of the normal-coordinate area factor, integrate first over \(\xi\) with \(d\ell\le\sqrt{1+C_0^2}\,d\xi\), extending the positive majorant to \(0<s<D\). The sliding intervals have length \(2s\), giving \(C(C_0)D\|\gamma''\|_1\). For the term \(s|k|\), the bound \(|\gamma'(x_1)-\gamma'(\xi)|\le2C_0\) suffices and yields \(2C_0D\int|k|d\ell\). Each graph has length at most \(\sqrt{1+C_0^2}\) and absolute curvature integral \(\int |\gamma''|/(1+|\gamma'|^2)\le C_0\).

In the unweighted case this proves an instantaneous absolute nearest-distance log-rate bound, for source density at most one, by
\[
 C(C_0)\,[\|U'\|_1+\|U\|_\infty\|\gamma''\|_1]
 \le C'(C_0)\|Db\|_1 . \tag{3}
\]
Indeed \(\partial_2b_1=U'(h_x)\), \((\partial_1+\gamma'\partial_2)b_2=\gamma''U(h_x)\), and \(\|U\|_\infty\le\|U\|_1+\|U'\|_1\). The regularized estimate is uniform as \(e\downarrow0\) when \(K_w=0\). Integrate (3) for the material logarithm of distance from the transported band to its boundary, as in [Cooperman's shear argument](shear-directions.md). At the final time every interior point has distance at most the mixing radius, whereas the initial log distance has finite material integral. The positive coarse action lower bound absorbs the initial constant. At no point does the proof differentiate the graph in time. Smooth curves with \(W^{2,1}\)-bounded approximations are covered uniformly in the proof's constants.

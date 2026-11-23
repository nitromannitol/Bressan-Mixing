# A logarithmic Dirichlet energy with exact compression cancellation

Working calculation, 2026-11-23. In response to Carbon’s Hilbertian question, there is a symmetric energy with exact constant kernel nullspace and a simple two-dimensional stress even when \(\kappa'<1\). It also gives a uniform instantaneous estimate on arbitrary bounded scalars for moving spatially localized Lipschitz fields.

Let \(\rho_t\,dx=(X_t)_\# da\), and let \(f_t\circ X_t=f_0\). On \(L^2(\rho_t dx)\) take the positive self-adjoint operator \(D_\rho=-\rho^{-1}\Delta\) associated with the form \(\int|\nabla u|^2dx\). This is the Dirichlet energy for the conformal metric \(\rho I\) in dimension two. Use the natural logarithm and set
\[
 \mathcal H_e(t)=\langle f_t, m_e(D_\rho) f_t\rangle_\rho,\qquad
 m_e(\lambda)=\log(1+\lambda)-\log(1+e^2\lambda).
\]
Constants are in the nullspace for every density. Equivalently this is twice the integral, over \(e<r<1\) against \(dr/r\), of
\[
 \inf_u \left(\int |f_t-u|^2\rho_tdx +r^2\int|\nabla u|^2dx\right). \tag{1}
\]
The spectral theorem gives the multiplier \(r^2\lambda/(1+r^2\lambda)\) for this infimum and hence the formula. Uniform compression bounds (1) above and below by fixed multiples of its flat version. For \(f_0=\mathbf1_A\), \(\mathcal H_e(0)\le C\) uniformly: mollify the band at scale \(r\) to bound both terms of (1) by \(Cr\). At the terminal time every ball of radius \(e\) contains both colors with fractions at least \(\kappa\). For \(4e\le r\le1/8\) average over balls of radius \(r\); each has fractions at least \(c\kappa\) by packing or averaging embedded \(e\)-balls. The variance of \(f_1\) on each such ball is at least \(c\kappa\). Bound it by twice the average of \(|f_1-u|^2\) plus twice the variance of \(u\), then use the ball Poincaré inequality and integrate the ball center. This gives (1) at least \(c\kappa\kappa'\) on the full range. Thus \(\mathcal H_e(1)\ge c\kappa\kappa'\log(1/e)-C\). No Fourier diagonalization of a variable density or assertion of Euclidean dilation invariance is needed.

## Material form and the stress identity

In the fixed label Hilbert space \(L^2(da)\) the coefficient of the form is \(J_t DX_t^{-1}DX_t^{-T}\), with determinant one, where \(J_t=\det DX_t\). Differentiating this matrix and changing variables back to physical space differentiates only the trace-free strain
\[
 S_b=Db+Db^T-(\operatorname{div}b)I.
\]
More precisely let \(u_s=(s+D_\rho)^{-1}f_t\), so \(-\Delta u_s+s\rho u_s=\rho f_t\). Then
\[
 \frac{d}{dt}\mathcal H_e(t)
 =-\int_1^{e^{-2}}\int S_b:\bigl(\nabla u_s\otimes\nabla u_s\bigr)dx\,ds. \tag{2}
\]
Indeed \(m_e(\lambda)=\int_1^{e^{-2}}[1/s-1/(s+\lambda)]ds\), and differentiation of a resolvent uses its form on both copies of the resolvent solution. Smooth flow coefficients and bounded \(s\) justify this by differentiation of the variational equation, also for bounded nonsmooth labels through \(L^2\) approximation. In particular a purely local isotropic dilation has zero local stress in (2). The same spectral representation gives
\[
 \int_0^\infty\int|\nabla u_s|^2dx\,ds\le \|f_t\|_{L^2(\rho dx)}^2. \tag{3}
\]

## Uniform test on every localized Lipschitz velocity increment

At a fixed time suppose a component \(v\) of the velocity is supported in a disk \(B_R\), with \(R\le1/16\), and \(L=\|Dv\|_\infty\). No divergence restriction on \(v\) is imposed. Its contribution to the absolute value of the derivative in (2), taking the absolute value after the spatial integration, is at most
\[
 C(\kappa') L R^2\|f_t\|_\infty^2. \tag{4}
\]
Assume \(\|f_t\|_\infty\le1\) by scaling. The maximum principle gives \(\|u_s\|_\infty\le1/s\) and \(\|\Delta u_s\|_\infty\le 2/\kappa'\). Rewriting \((s-\Delta)u_s=\rho f_t+s(1-\rho)u_s\), the flat periodic heat-kernel gradient bound \(\|\nabla e^{t\Delta}\|_{\infty\to\infty}\le C/\sqrt t\) gives \(\|\nabla u_s\|_\infty\le C(\kappa')/\sqrt{s}\). Integration by parts gives the identity
\[
 \int S_v:(\nabla u\otimes\nabla u)dx=-2\int(v\cdot\nabla u)\Delta u\,dx . \tag{5}
\]
For \(1\le s\le R^{-2}\), (5) and \(\|v\|_1\le C L R^3\) therefore cost at most \(C(\kappa') L R^2\) after integration in \(s\).

For \(s\ge R^{-2}\) split the forcing into \(f_t\mathbf1_{2B_R}\) and the rest, and split the resolvent linearly. The near solution has \(\int_0^\infty\int |\nabla u_s^{\rm near}|^2\le C(\kappa')R^2\) by (3). The far solution is homogeneous on \(2B_R\) with positive zeroth-order term and \(\|u_s^{\rm far}\|_\infty\le1/s\). A cutoff supported in \(2B_R\) in the homogeneous equation gives \(\int_{B_R}|\nabla u_s^{\rm far}|^2\le CR^{-2}\int_{2B_R}|u_s^{\rm far}|^2\le C/s^2\). Integration from \(R^{-2}\) to infinity is \(O(R^2)\). Using \(|\nabla(u+v)|^2\le2(|\nabla u|^2+|\nabla v|^2)\) in (2) proves (4).

Consequently arbitrary simultaneous and interleaved localized smooth motions, even compressible and with arbitrary center speeds, obey a uniform signed quadratic-energy bound for every transported bounded scalar by \(C(\kappa')\|f_0\|_\infty^2\int\sum_i R_i(t)^2\|Dv_i(t)\|_\infty dt\). This gives the full geometric logarithm when that sum is controlled by the action. Grothendieck factorization alone does not bound the stress for a general velocity. Carbon's phase-shifted shear [instantaneous obstruction](../carbon/eulerian_and_conveyor.md) for the chordal functional illustrates why a time-integrated estimate is relevant. The general unit-action bound on the new material form is open.

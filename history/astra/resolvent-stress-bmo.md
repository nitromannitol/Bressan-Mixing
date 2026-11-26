# Bounded mean oscillation of the planar resolvent stress

Working estimate, 2026-11-23. Under the full compression bounds the matrix from the conformal logarithmic energy satisfies
\[
 Q_e(x)=\int_1^{e^{-2}}\nabla u_s(x)\otimes\nabla u_s(x)ds,qquad
 \|Q_e\|_{\mathrm{BMO}(\mathbb T^2)}+\|Q_e\|_1\le C(\kappa')\|f\|_\infty^2, \tag{1}
\]
for every bounded scalar, where \(-\Delta u_s+s\rho u_s=\rho f\) and \(\kappa'\le\rho\le1/\kappa'\). The constants have no dependence on the scale cutoff or derivatives of the density. Thus the exact signed instantaneous rate is controlled by the real Hardy-space norm of the trace-free strain. This includes compensated concentrations beyond the unweighted \(L^p\) estimates for \(p>1\).

Normalize \(\|f\|_\infty\le1\). For a disk \(B_R\), \(R\le1/16\), split the integral at \(s=R^{-2}\). The part above that threshold has \(L^1(B_R)\) norm \(\le C(\kappa')R^2\). This is exactly the near/far splitting at the end of [conformal-log-energy.md](conformal-log-energy.md), using the global spectral square-function identity for the forcing in \(2B_R\) and the homogeneous Caccioppoli estimate for the remaining forcing. It gives bounded mean oscillation of the high-parameter part on the disk.

For the low-parameter part, \((s-\Delta)u_s=\rho f+s(1-\rho)u_s\) has uniformly bounded right-hand side. The periodic heat kernel has gradient \(L^1\) norm \(\lesssim t^{-1/2}\) and Hessian \(L^1\) norm \(\lesssim t^{-1}\) by periodizing the Gaussian. Hence its gradient translated by a vector \(h\) differs by at most \(C\min(t^{-1/2},|h|t^{-1})\le C|h|^{1/2}t^{-3/4}\) in \(L^1\). The Laplace-transform representation of the flat resolvent gives both
\[
 \|\nabla u_s\|_\infty\le C_{\kappa'}s^{-1/2},\qquad
 |\nabla u_s(x)-\nabla u_s(y)|\le C_{\kappa'}d(x,y)^{1/2}s^{-1/4}.
\]
Thus, across the same disk, the oscillation of the low-parameter tensor is bounded by \(C R^{1/2}\int_1^{R^{-2}}s^{-3/4}ds\le C\). Empty parameter ranges cause no problem. On larger disks the global \(L^1\) bound from the spectral identity suffices. This proves (1).

For any scalar Hardy atom of mean zero supported on a disk \(B\), with absolute value at most \(1/|B|\), the pairing with each entry of \(Q_e\) is bounded by subtracting that entry's average on \(B\). Constant atoms are covered by the global integral bound. Summing any atomic decomposition therefore gives
\[
 |\partial_t\mathcal H_e|\le C_{\kappa'}\|f_t\|_\infty^2\sum_{i,j}\|[Db+Db^T-(\operatorname{div}b)I]_{ij}\|_{H^1_{\rm real}}.
\]
Together with the initial/terminal estimates for the material energy, this proves the uniform logarithmic lower bound in this Hardy norm. Only the strain components need the Hardy control. In particular each mean-zero strain supported in a disk with amplitude \(L\) costs \(O(LR^2)\), recovering the localized estimate of the earlier note. A tangential jump along a whole line can have unbounded Hardy norm at bounded \(L^1\) action, so this instantaneous estimate leaves the general endpoint open.

Brué, Colombo, De Philippis and Johansson already prove the corresponding Hardy-space propagation bound for divergence-free velocities on Euclidean space, in Theorem A.1 of their July 2026 preprint. Proposition A.4 there estimates a heat-semigroup bilinear tensor in BMO. The statements above give a planar torus resolvent tensor for the evolving bounded material density and arbitrary allowed compression. On the torus the trace-free symmetric gradient also determines the full gradient modulo bounded order-zero Riesz operators (in complex coordinates the two independent entries give the Cauchy–Riemann derivative), so the Hardy norm of this tensor and that of the full gradient are equivalent up to constants. [Theorem A.1 and Proposition A.4](https://arxiv.org/html/2607.13751v1#A1)

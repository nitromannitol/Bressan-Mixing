# A small-action Lusin estimate for arbitrary time-dependent flows

Working argument, 2026-11-23. Let a smooth torus velocity generate \(F_t\) from the identity, let \(B=\int\|Db_t\|_1dt\), and take \(0<\sigma\le 1/4\). There is one closed set \(G\) such that
\[
 |G^c|\le C B/\sigma,\qquad
 |(\widetilde F_t(a)-a)-(\widetilde F_t(b)-b)|\le \sigma d(a,b)
 \quad (a,b\in G,\ 0\le t\le1).                                      \tag{1}
\]
The tildes specify the isotopy lift, whose displacement is periodic. No assumption on compression or on the time dependence is needed for (1). The same theorem applies to a reversed slice in its terminal coordinates. In particular any sufficiently small-action slice \(B\le c\eta\) has an inverse which agrees off terminal area \(\eta\) with a globally bi-Lipschitz map of numerical distortion. The constant \(CB/\sigma\) in (1) can be vacuous for larger action.

## Projecting strain to the surviving labels

Partition time into finitely many steps so that on each the full flow from its left endpoint alters distances by factors in \([9/10,10/9]\), by taking \(\int\|Db_t\|_\infty dt<\log(10/9)\). The number of steps never enters the estimate. Start with \(G_0=\mathbb T^2\), \(\lambda_0=0\). Inductively the map at time \(t_i\), restricted to \(G_i\), has periodic displacement Lipschitz constant at most \(\sigma\). Consequently for every \(t\in[t_i,t_{i+1}]\) its restriction to \(G_i\) is bi-Lipschitz with both factors bounded by 2. Choose \(P_t(z)\in G_i\) such that \(F_t(P_t z)\) is a nearest point to \(z\) in \(F_t(G_i)\). A Borel selection exists by compactness, for instance by taking the first minimizer in a fixed Borel lexicographic ordering via successive minima of embedding coordinates. Define
\[
 \lambda_{i+1}=\lambda_i+\int_{t_i}^{t_{i+1}}(P_t)_\#(|Db_t(z)|dz)\,dt,
 \qquad G_{i+1}=\{a:\mathcal M\lambda_{i+1}(a)\le c\sigma\}.              \tag{2}
\]
Here the maximal function takes open balls with their Haar volumes. The superlevel sets are open by lower semicontinuity in the center, and \(G_{i+1}\subset G_i\) by monotonicity. Empty surviving sets can terminate the construction, with the same weak-type bound. Equivalently one only needs the case \(CB/\sigma<1\).

For any current survivors \(a,b\in G_i\), let \(r=d(a,b)>0\). The two-point integral estimate before (1) in [the pair note](pair-scales.md) applied to their current positions gives
\[
 |b_t(F_ta)-b_t(F_tb)|
 \le C\sum_{v=a,b}\int_{d(z,F_tv)<Cr}\frac{|Db_t(z)|}{d(z,F_tv)}dz.
\]
For macroscopic \(r\) the same formula follows by lifting shortest segments and averaging in a disk of comparable radius in the periodic plane. The finitely many copies in that disk are bounded by the torus kernel. For every point of integration,
\[
 d(v,P_tz)\le 2d(F_tv,F_tP_tz)\le4d(F_tv,z).
\]
This transfers each positive kernel to the fixed label kernel \(K_r(v,u)=\mathbf1_{d(v,u)<C'r}/d(v,u)\), allowing infinity on its diagonal. Now take two survivors at time \(t_{i+1}\). They belonged to every earlier surviving set; throughout the earlier steps the same estimate applies, with the *same reference radius* \(r=d(a,b)\). Integration in time from zero bounds the difference of their two periodic displacements up to any \(t\le t_{i+1}\) by
\[
 C\sum_{v=a,b}\int K_r(v,u)d\lambda_{i+1}(u)
 \le C' r\,[\mathcal M\lambda_{i+1}(a)+\mathcal M\lambda_{i+1}(b)].      \tag{3}
\]
The last inequality sums a geometric series on dyadic subballs of \(B(v,C'r)\), with torus ball volume at most \(C R^2\) for all radii. Choose the numerical \(c\) in (2) so the final expression is at most \(\sigma r\). This closes the induction. Finally \(\lambda_n(\mathbb T^2)=B\), and the weak \((1,1)\) maximal inequality for measures proves (1). A periodic Euclidean-valued displacement on \(G\) can be extended coordinatewise by McShane with Lipschitz constant at most \(\sqrt2\sigma\). Adding it to the identity gives a global bi-Lipschitz homeomorphism, by contraction on the lift. The maps at different times need not use the same extension.

## A Lipschitz background with an arbitrarily concentrated perturbation

Write \(b=u+v\), \(A=\int\operatorname{Lip}(u_t)dt\), \(E=\int\|Dv_t\|_1dt\). There is a set of terminal labels of complement \(\le C(\kappa')^{-2} E\) on which the inverse endpoint map is bi-Lipschitz with constant \(\exp[C(1+A)]\). Only the full flow has to obey the README compression condition. The same conclusion holds forward.

To see this, divide the reversed flow into at most \(1+C A\) big slices on each of which \(\int\operatorname{Lip}(u_t)dt\) is smaller than a fixed numerical \(c_0\). Within each slice run (2) using \(|Dv_t|\) for the measure and \(\sigma=1/4\), taking the original fine steps using the full smooth velocity. The background difference in (3) contributes at most \(2r\int\operatorname{Lip}(u_t)dt\) since distances in each fine step are comparable to \(r\) on its survivors. The same induction therefore holds with a smaller \(c\). Each big slice discards at most \(C\int_{\rm slice}\|Dv_t\|_1dt\) of its starting volume. Pull them back to the terminal coordinates with the intertime compression factor \((\kappa')^{-2}\), and compose the near-identity restrictions on all surviving points. The product of their fixed bi-Lipschitz constants is \(\exp[C(1+A)]\), while the sum of the discarded areas depends only on \(E\). In particular the original mixing logarithm is bounded by \(C_{\kappa,\kappa'}(1+A)\) if the residual variation \(E\le c(\kappa')^2 m_0\), using the terminal bounded-marginal pairs of mass \(m_0\). The residual threshold in this argument is absolute, independent of \(A\).

The background need only be a bound on the low *density of strain*. For measurable \(L(t)\ge0\), directly split \(|Db_t|\le L(t)+(|Db_t|-L(t))_+\) in the spatial kernel estimate. The constant part costs at most \(CrL(t)\) for a surviving pair, since \(\int_{B(x,Cr)}d(x,z)^{-1}dz\le C'r\). Project only the excess density. The previous conclusion therefore holds with \(A=\int L(t)dt\) and \(E=\int\!\int(|Db_t|-L(t))_+\), including strain truncations that are not gradients of a vector field. This gives a common quantitative Lusin modulus for time-dependent families with a common modulus of uniform integrability of their spatial strain after action-time normalization. The estimate degenerates on families concentrating a fixed amount of strain into sheets of vanishing thickness.

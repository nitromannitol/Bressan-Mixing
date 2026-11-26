# Weighted nearest targets for a sum of shears and localized velocities

Working estimate, 2026-11-23. Under the full compression and terminal mixing hypotheses, suppose the smooth velocity can be written \(b=b_{\rm sh}+v\). The first term is any sum of divergence-free shear fields, acting in any directions and at any times, with \(S=\int_0^1\sum_\ell\|Db_{\ell,t}\|_1dt\). For the second term assume a continuous nonnegative \(w\) satisfies
\[
 |v_t(x)-v_t(y)|\le d(x,y)[w_t(x)+w_t(y)],\qquad
 U=\int_0^1\int_{\mathbb T^2}w_t(x)\,dx\,dt .
 \tag{1}
\]
Then, with constants depending only on \(\kappa,\kappa'\),
\[
 \log(1/\varepsilon)\le C_{\kappa,\kappa'}(1+U+S+U S^2).
 \tag{2}
\]
This allows simultaneous terms and arbitrary interleaving in time. For example, \(v\) can be any sum of smooth fields supported in moving disks of radii \(r_i(t)\), with spatial Lipschitz constants \(L_i(t)\). In (1) one can take a sum of \(L_i(t)\) times cutoffs which are one on the disks and supported on their doubles. Thus \(U\lesssim\int\sum_i L_i r_i^2 dt\), with unrestricted motions of the disk centers. If the two decomposition costs add to at most a fixed multiple of the actual action, (2) gives a cube-root logarithmic lower bound, and the full logarithmic order when \(S\) is bounded independently of \(\varepsilon\). The proof also recovers the logarithmic order for \(U=0\).

## Selecting targets by their material history

Put \(e=\varepsilon,\ R=1/8,\ M=(\kappa')^{-2}\) and \(m_0=\kappa\kappa'/4\). For original labels \(y\), let \(W_t(y)=\int_0^t w_s(X_s y)\,ds\). Its terminal spatial integral in label coordinates is at most \(U/\kappa'\). Remove from the original opposite phase those targets with \(W_1>K\), taking \(K=2U/[m_0(\kappa')^2]\). For \(U=0\) take \(K=0\). The remaining compact target set \(G=\overline{A^c}\cap\{W_1\le K\}\) leaves mass \(m\ge m_0/2\) of the [terminal pair measure](pair-scales.md): the discarded terminal area is at most \(U/[K(\kappa')^2]\) for \(U>0\). Let \(\sigma\) be the first marginal of this restricted measure in original label coordinates. Then \((X_t)_\#\sigma\le M\,dx\) at all times. Its sources start in the deep band and each has a good target within \(e\) at the final time, for \(\sigma\)-almost every source.

Define
\[
 D_t(a)=\min_{y\in G}\exp(W_t(y))\,[\,e+d(X_ta,X_ty)\,].
 \tag{3}
\]
Initially \(D_0\ge R+e\) on these sources and finally \(D_1\le2e\,\exp K\). At a minimizing \(y\), differentiating the log of the candidate in (3) produces \(w_t(X_ty)\). Its \(v\)-part from the distance is bounded below by \(-[w_t(X_ta)+w_t(X_ty)]d/(d+e)\). Together these are bounded below by \(-w_t(X_ta)\), regardless of how often the closest target changes. The minimization over compact \(G\) and the finitely many relevant nearest lifts justifies the bound for the a.e. time derivative of the minimum: at a differentiability time one can use an active candidate, and the bounds below cover every active candidate. Equivalently, one can take convergent subsequences of minimizers in one-sided difference quotients. The positive regularizer ensures absolute continuity in time.

## The angular estimate with material weights

At a fixed time let \(P\) consist of all periodic lifts of \(X_t(G)\), with weights \(1\le k_p\le\exp K\) inherited from (3). For a shear tangent to a unit vector \(e_\parallel\) with transverse unit vector \(n\), write the difference of shear speeds as an integral of the transverse derivative, as in [the unweighted slicing calculation](shear-directions.md). At a strain point \(z\), consider source points \(x=z+s n,\ s>0\), and weighted nearest targets whose projected segment crosses \(z\). The other sign is handled by reversing \(n\). Translate the lift so \(z=0\). All eligible targets have \(p\cdot n\le0\). Let
\[
 C(s)=\inf_{p\in P,\ p\cdot n\le0} k_p(e+|s n-p|),\qquad
 d_0=\inf_{p\in P,\ p\cdot n\le0}|p| .
\]
Any eligible global minimizer is also a minimizer for \(C(s)\). The half-plane contains periodic lifts. Write \(d=|s n-p|\), \(\alpha=s-p\cdot n\ge s\), and \(\eta=p\cdot e_\parallel\). Each candidate for \(C\) is nondecreasing, and each candidate divided by \(s\) is nonincreasing. The latter follows from the formula \(d/s=\sqrt{(1-(p\cdot n)/s)^2+(\eta/s)^2}\). Thus \(0\le q(s)=sC'(s)/C(s)\le1\) a.e. At every differentiability point all active candidates have the same logarithmic derivative \(C'/C=\alpha/[d(d+e)]\). The shear weight for that point obeys
\[
 \left(\frac{|\eta|}{d(d+e)}\right)^2
 =\frac{1}{(d+e)^2}-\left(\frac{C'}C\right)^2
 \le \frac{C'}{sC}-\left(\frac{C'}C\right)^2
 \le\frac{1-q(s)}{s^2}.
 \tag{4}
\]

Set \(s_0=\max(e,d_0)\), and take \(D=\sqrt2/2\), the torus diameter. On \(0<s<\min(s_0,D)\), \(d\ge d_0/2\) since \(|p|\le d+s\le2d\). The weight has bounded integral there. For \(s_0\le H\le D\),
\[
 \int_H^D(1-q(s))\,\frac{ds}{s}
 =\log\frac{C(H)}H-\log\frac{C(D)}D
 \le K+\frac{2s_0}{H}.
 \tag{5}
\]
Indeed \(C(H)\le \exp K(e+H+d_0)\) and \(C(D)\ge D\). On the dyadic intervals starting at \(2^j s_0\) for which \(2^{-j}\ge K\), (4), (5) and Cauchy–Schwarz give a bound \(C2^{-j/2}\) per interval. On the remaining intervals as a whole the right side of (5) is \(O(K)\), giving a bound \(C\sqrt{K\log(D/e)}\). For \(K=0\) every interval belongs to the first group. Integrating the contribution of either sign of \(s\), then in the spatial strain point \(z\), gives at every time
\[
 \int |\text{shear contribution to } \partial_t\log D_t|\,d\sigma
 \le CM\,[1+\sqrt{K\log(1/e)}]\sum_\ell\|Db_{\ell,t}\|_1 .
 \tag{6}
\]
The positive integrand here denotes the absolute shear rate at active minimizers in (3). The proof allows a measurable choice of any such minimizer and nearest lift, including one selected using the full velocity. The substitution \(x=z+s n\) preserves area and the transported source density is bounded by \(M\).

Integrating the lower derivative estimate gives
\[
 m\log\frac{R+e}{2e}\le mK+MU+CM S[1+\sqrt{K\log(1/e)}].
\]
Insert \(K=O_{\kappa,\kappa'}(U)\), \(m\ge m_0/2\), and absorb the square-root term by Young's inequality to obtain (2). The target capacity is used to remove costly material without losing the terminal contacts. There is no assumed capacity bound for the intermediate nearest-point map. A bound of the form \(S+U\lesssim\int|Db|\) for arbitrary smooth velocities, and a linear logarithmic lower bound when both \(S,U\) grow, remain open.

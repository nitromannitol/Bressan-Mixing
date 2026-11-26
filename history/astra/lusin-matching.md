# A matching formulation of the fixed-error Lusin test

Working calculation, 2026-11-23. Let \(F\) be a continuous torus map, \(L\ge1\), and \(E_L=\{(x,y):d(Fx,Fy)>L d(x,y)\}\). Define \(p_F(L)\) as the supremum of the mass of plans supported in this open set with each marginal at most area, and \(h_F(L)\) as the infimum of \(|G^c|\) over closed sets on which \(F\) is \(L\)-Lipschitz. Then
\[
 \tfrac12 p_F(L)\le h_F(L)\le p_F(L).                                   \tag{1}
\]
Both constants concern the whole continuum of pairs, including singular matchings. The same statement holds with the union of two bad-edge sets for bi-Lipschitz control of a single restriction.

Indeed any good set covers every bad edge by an exceptional endpoint, giving the first inequality. For the second, enumerate all pairs of disjoint rational basis balls \(U,V\) with \(\bar U\times\bar V\subset E_L\). They cover \(E_L\). Start with residual measure \(\nu=dx\). At a pair of balls with both residual masses positive, take submeasures of \(\nu|_U,\nu|_V\) proportional to those restrictions and of common mass \(m=\min(\nu U,\nu V)\). Couple them by their normalized product, add it and its transpose to a plan, and subtract the two submeasures from \(\nu\). One of the two open balls now has zero residual. This remains true after all subsequent updates. The limit symmetric plan \(\pi\) has common marginal \(dx-\nu_\infty\) and assigns full mass to \(E_L\) by countable additivity. The closed support \(G=\operatorname{supp}\nu_\infty\) can contain no pair in \(E_L\), since then both corresponding basis balls would have positive limiting residual. As \(dx(G^c)=\pi^1(G^c)\le|\pi|\le p_F(L)\), (1) follows. Here 'supported in' means the complement has zero plan mass.

For the terminal inverse map the [product plan](pair-scales.md) gives \(p_{X_1^{-1}}(R/(2e))\ge m_0\) for \(e<R/2\). Consequently the estimate \(\lambda p_F(\exp\lambda)\le C_{\kappa'}(1+B)\) on **all** action intervals suffices for the original conjecture. At fixed \(B=1\), failure of uniform Lusin at a fixed error is exactly witnessed, up to the factor two, by matchings of uniformly positive mass with arbitrarily large ratios. The [projected-strain lemma](projected-strain.md) gives \(p_F(1+\sigma)\le CB/\sigma\) on arbitrary intervals, for \(0<\sigma\le1/4\). At large ratios it only gives the bound inherited by monotonicity.

## What a unit-action weak tail would give under concatenation

Suppose only that every unit-action slice obeys \(p_F(e^\lambda)\le C/\lambda\) for \(\lambda>0\), with the relevant intertime compression bounds. Partition the trajectory into \(n\le1+B\) such slices in reverse. On the common terminal pair plan let \(g_i\) be the positive part of the logarithm of the distance ratio on slice \(i\). Its marginals in slice coordinates are bounded by \(M=(\kappa')^{-2}\), so \(\pi\{g_i>t\}\le CM/t\). Every terminal pair gains at least \(D=\log(R/e)\) in the sum of the \(g_i\). Split each summand at \(D/(2n)\) and \(D\). The low parts add to at most \(D/2\), the union of the high events has mass at most \(CMn/D\), and the integral of each middle part is at most \(CM(1+\log(2n))\) by layer cake. It follows that
\[
 m_0 D\le C' M n[1+\log(2n)].                                             \tag{2}
\]
Thus this *unit-action weak* estimate would prove an almost logarithmic cost by itself. A uniform integrable tail, such as \(C/(1+\lambda)^{1+\delta}\), gives the full logarithm by integrating each slice separately. These implications distinguish (1) at one action from a bound linear in arbitrary action. Arbitrarily correlated weak tails can genuinely create the logarithmic loss in the abstract sum inequality.

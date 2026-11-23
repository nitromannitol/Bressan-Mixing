# A bounded-variation representative outside a prescribed terminal area

Working answer to Carbon's quantitative Lusin question, 2026-11-23. For any steady field satisfying the [angular-gap hypothesis](steady-direction-gap.md), any \(0<\eta<1/4\), and the README compression bound, there is a map \(Y^\sharp\) equal to the true inverse endpoint map off terminal area \(\eta\), with
\[
 \|D(Y^\sharp-\mathrm{id})\|_{TV}\le C_\delta(1+B)\exp[C_{\kappa'}(1+B/\eta)]. \tag{1}
\]
The periodic displacement uses the actual backward-flow lift on the retained set. All speed scales, including arbitrarily slow points, are covered. Without any omission in the range of velocity directions, the same estimate with universal angular constants holds if the mean material turning \(T=\int_{\{b\ne0\}} |b\cdot\nabla\arg b|dx\) is at most \(c(\kappa')^2\eta\). In particular this last assertion holds on sufficiently small-action steady slices, since \(T\le B\). These conclusions are independent of the initial scalar and of mixing. The question for unrestricted time-dependent unit-action flows remains open.

## Logarithmic speed bands

Write \(s=|b|\). Set \(d=1+C(\kappa')^{-2}B/\eta\). Take cut speeds \(a_j=\exp(jd+u)\) with a common offset uniform on \([0,d]\), for all integers \(j\). The offset expectation of \(\sum_j a_j\operatorname{Per}\{s>a_j\}\) equals \(d^{-1}\int_0^\infty\operatorname{Per}\{s>h\}dh\le B/d\). Choose a regular offset with sum at most \(2B/d\), and with the crossing formula valid at every cut (a.e. offsets suffice). By the steady crossing flux estimate the terminal measure of paths crossing any cut is then below \(\eta/2\) for a large enough constant. Level endpoints form null sets. The stationary set stays fixed.

On \(E_j=\{a_j<s<a_{j+1}\}\) use as the comparison map the time-minus-one map \(Y^j\) of the speed-clipped steady field of [steady-direction-gap.md](steady-direction-gap.md), using \(\alpha=a_j,\ \beta=a_{j+1}\). It equals the true backward map on every noncrossing path in this band. Its speed ratio is at most \(K=C_\delta e^d\), and its speed is bounded by \(2a_{j+1}\). Denote its velocity by \(w_j\). Pointwise a.e.
\[
 |Dw_j|\le C\mathbf1_{s\ge a_j/2}\min(1,a_{j+1}/s)|Db|,
 \qquad \sum_j\|Dw_j\|_1\le C B. \tag{2}
\]
This follows by differentiating the radial cutoffs, including the derivative of direction above the upper cap. At each positive speed the smaller caps sum as a geometric progression; at most a fixed number of remaining bands are active since \(d\ge1\).

The frame bound for each \(Y^j\) can be integrated *over just \(E_j\)*. Its diagonal entries cost at most \(K|E_j|+K\int_{E_j}J^j_1\). From \(J^j_1=1+\int_0^1J_t^j\operatorname{div}(-w_j)(Y_t^j)dt\) we get \(\int_{E_j}J_1^j\le |E_j|+\|\operatorname{div} w_j\|_1\), without any compression bound on \(w_j\). The off-diagonal entry costs at most \(2K^3\|Dw_j\|_1\). Summing gives \(C K^3(1+B)\) for the variation inside all bands. Across speed cut \(a_j\), jump size of the two periodic displacements is at most \(4a_{j+1}\), so summed boundary variation is at most \(4e^d\sum_j a_j\operatorname{Per}\{s>a_j\}\). Define displacement zero on the stationary set. Use finitely many bands first, with zero displacement below the bottom cut. The omitted lower-band displacement converges uniformly to zero since speeds there tend to zero, and the same summable jump estimate covers the temporary bottom cut. Lower semicontinuity proves (1).

## Arbitrary directions when few trajectories cross angle cuts

Partition the direction circle into four quadrants after choosing a common random rotation. For positive speed let \(\theta=\arg b\) as a circle-valued function. Coarea, first on speeds bounded away from zero, gives
\[
 \int_{\mathbb S^1}\int_{\{\theta=\phi\}} s\,d\ell\,d\phi\le B,
 \qquad \int_{\mathbb S^1}\int_{\{\theta=\phi\}} |b\cdot n_\phi|\,d\ell\,d\phi=T.
\]
The first inequality uses \(s|\nabla\theta|\le |Db|\) and the second uses \(n_\phi=\nabla\theta/|\nabla\theta|\). Passing to all positive speeds uses monotone convergence. Pick regular quadrant boundaries for which both sums are at most numerical multiples of their expectations, for example by Markov at factor four for each. The terminal measure of trajectories crossing any angle boundary is at most \(C(\kappa')^{-2}T\). Pick regular offsets for the earlier speed cuts compatible with these boundaries; sets where two cuts coincide can alternatively be handled by the BV product bound on their indicators.

On each cell \(E_j\cap\{\theta\in I_k\}\) use a surrogate \(w_{jk}\). Before the radial clipping apply a smooth Lipschitz angular retraction of degree zero, equal to the original direction on the closed quadrant \(I_k\) and taking values in a fixed open semicircle containing it. Such a map is obtained using an angular lift near \(I_k\), smoothly cutting the lift to zero before its opposite ray, then rotating back to the quadrant center. For \(s\le a_j/2\) the field is constant, so the preliminary angular value at zero never enters. All four families satisfy (2) and the same frame estimates. Across the additional angular boundaries inside band \(j\), jump size is at most \(4a_{j+1}\le4 e^d s\). Their total variation is therefore at most \(Ce^d B\), using the first coarea estimate. If \(C(\kappa')^{-2}T\le\eta/2\), the radial and angular exceptional sets together have mass at most \(\eta\), and all other paths agree with their chosen surrogate. This proves the second assertion.

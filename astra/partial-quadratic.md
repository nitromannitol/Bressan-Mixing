# Evolution of the quadratic cost of a variable matched mass

Working calculation, 2026-11-23, in response to Carbon's suggestion to adapt quadratic plans to scale. Let two finite positive measures \(\mu_t,\nu_t\) of common mass \(m_0\) be transported by the smooth flow. Suppose both have densities \(\le M\) throughout. For \(0<m<m_0\) put
\[
 V(t,m)=\min\{\int d(x,y)^2\,d\pi:\ \pi^1\le\mu_t,\ \pi^2\le\nu_t,\ |\pi|=m\}.
\]
Then for almost every \((t,m)\),
\[
 |\partial_t V(t,m)|\le 8M\|Db_t\|_1\,\partial_m V(t,m). \tag{1}
\]
This is an exact mass-dependent first-order estimate for reoptimized partial quadratic plans. Its right-hand side contains a derivative with respect to the matched mass.

A minimizer exists by compactness. Mixing feasible plans shows \(V(t,\cdot)\) is convex, and removing mass shows it is nondecreasing. If \(Q\) is the essential supremum of \(d^2\) on any optimal mass-\(m\) plan, delete \(h\) mass where \(d^2\ge Q-\eta\). This gives \(V(t,m)-V(t,m-h)\ge h(Q-\eta)\) for sufficiently small \(h>0\), hence \(Q\le\partial^-_m V(t,m)\). An optimal partial plan is quadratic-optimal between its *own* marginals. Its straight shortest displacement interpolation therefore has density at most \(4M\) at all intermediate interpolation parameters, by the two-cycle argument in [the circle note](circle-projections.md). Use an optimal plan at \(t\) as a competitor at \(t+h\), transporting both its endpoints by the flow. The absolute derivative of a squared distance along an active shortest lift is at most \(2d\int_0^1|Db_t((1-\theta)x+\theta y)|\,d\theta\,d\). Thus the absolute integrated slope of this competitor is at most \(8M Q\|Db_t\|_1\). For an envelope derivative use positive and negative \(h\) at differentiability times, always starting with the fixed optimizer at the reference time. At a cut locus one can use the squared length of the chosen lift as a smooth upper competitor in either time direction. For fixed \(m\) the value is locally Lipschitz by smoothness of the velocity, so the two one-sided comparisons bound the full a.e. derivative. This proves (1).

For a concrete application, \(\mu_t,\nu_t\) can be chosen to be the transported marginals of the [terminal pair measure](pair-scales.md). At the original time \(V(0,m)\ge m/64\); at the mixed time \(V(1,m)\le m e^2\) for all \(m\le m_0\). The latter follows by scaling the terminal plan. Inequality (1) permits a front moving through the mass parameter: the abstract function
\[
 V_*(t,m)=e^2 m+(1-e^2)(m-ct)_+
\]
is convex and nondecreasing in \(m\), obeys \(|\partial_t V_*|\le c\,\partial_m V_*\), and goes from \(m\) to \(e^2m\) on all masses \(0\le m\le m_0\) once \(ct\ge m_0\). Thus (1) by itself gives only an order-one cost even though it holds simultaneously for *all* masses. This model function is a test of the inequality, without a claim of flow realization. A logarithmic gain by this route requires information beyond the maximal length of the active quadratic plan, such as where its interpolated mass sees strain while the already matched material moves.

## Exact relation to the capped quadratic costs

Carbon's [truncated quadratic estimate](../carbon/bv_endpoint_and_running_max.md) can be identified precisely with the variable-mass formulation. Write \(H_R(t)=\inf_{\pi\in\Pi(\mu_t,\nu_t)}\int\min(d^2,R^2)d\pi\). Then
\[
 H_R(t)=\min_{0\le m\le m_0}\{V(t,m)+(m_0-m)R^2\}. \tag{2}
\]
Restrict a full optimizer to \(d<R\) for one inequality. Conversely extend any partial optimizer by a coupling of the residual marginals and bound its extra truncated cost by their mass times \(R^2\). Since \(V\) is convex, nondecreasing and continuous on the closed interval (extending or deleting mass changes its cost by at most the squared diameter times that mass), knowing all \(H_R\) also recovers \(V(t,m)=\sup_{R\ge0}[H_R(t)-(m_0-m)R^2]\). For the front model above and \(e<R<1\), this gives \(H_R=e^2\min(ct,m_0)+R^2(m_0-ct)_+\). The normalized costs change at bounded speed at every radius simultaneously. Their endpoint values span arbitrarily many scales. Equations (1)–(2) make precise why merely combining the one-scale inequalities from the two parametrizations cannot force a logarithmic cost.

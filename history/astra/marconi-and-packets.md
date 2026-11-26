# Logarithmic expansion of Marconi's example and of disjoint invariant cells

For a map \(F\), let \(I(F)\) be the supremum of the integrated positive log distance ratio over plans with each marginal bounded by area, as in [the duality note](net-duality.md). Give diagonal pairs cost zero. For a region \(Q\), \(I_Q(F)\) uses plans with both marginals bounded by \(\mathbf1_Q dx\), with the ambient distance in both ratios.

## The example in Proposition 1.5

Marconi's final velocity satisfies \(b\in W^{1,p}_{\rm loc}(\mathbb R^2)\) for every \(1\le p<\infty\), \(b\cdot e_1>0\) a.e., and \(X_t\notin BV_{\rm loc}\) for each \(t>0\). Thus \(W=|Db\,\widehat b|\) belongs to \(L\log L\) on every bounded region. Sections 4.1 and 4.2 use nested sets \(C_{n+1}\subset C_n\), with the base Hamiltonian \(f_0(x,y)=y\). Section 4.6 mollifies the successive increments. Its Hessian bounds are summable in every finite \(L^p\). The disjoint invariant-cell model below is a different construction. [Marconi, Proposition 1.5 and §4](https://arxiv.org/pdf/2101.07871)

For \(p>1\), on any fixed bounded region of starting points \(K\), the usual two-point Sobolev estimate and incompressibility give
\[
 I_K(X_{\pm t})\le C_{p,K}|t|\|Db\|_{L^p(\mathbb R^2)} .
\]
Indeed, for two distinct trajectories the upper derivative of the log distance is bounded by \(C(\mathcal M|Db|(X_s x)+\mathcal M|Db|(X_s y))\). The exceptional spatial null set pulls back to a null set for each marginal and a.e. time. The marginals keep density at most one and mass at most \(|K|\). Hölder and strong \(L^p\) boundedness of the maximal operator give the bound, with factor \(|K|^{1-1/p}\). Approximation, or integration along the regular Lagrangian trajectories up to a positive separation cutoff, gives the same statement for the regular Lagrangian flow. In this example \(b\) is constant away from a bounded set, and the finite smooth partial sums in §4.6 give a **uniform** bound as well. A large-period repetition of its velocity gives the compact-domain version. These statements control a fixed field and its given approximants through their \(L^p\) bounds. Uniform control for fields with only bounded \(L^1\) action is the separate endpoint problem. [Crippa–De Lellis, §2 and Appendix A](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Estimates_ODEs.pdf)

The same example even has finite \(I(X_{\pm t})\) on the whole plane for any fixed \(t\). Bounded propagation and the constant exterior velocity imply that \(X_{\pm t}\) agrees with one translation outside a bounded \(K_t\). Every positive-cost pair meets \(K_t\). Its subplan has mass at most \(2|K_t|\), and both pushed marginals remain bounded by area. The preceding \(L^p\) argument applies with that mass bound.

## A gluing inequality with no entropy in the cell areas

Let \(Q_j\) be pairwise disjoint open cells of diameters \(d_j\) and zero-area boundaries. Assume \(F(Q_j)\subset\overline{Q_j}\) a.e. and \(F=\mathrm{id}\) a.e. on their complement. Set \(\delta_j(x)=\operatorname{dist}(x,Q_j^c)\) in \(Q_j\). Then, allowing infinite values,
\[
 \sum_j I_{Q_j}(F)
 \le I(F)
 \le \sum_j I_{Q_j}(F)
     +2\sum_j\int_{Q_j}\log(1+d_j/\delta_j(x))\,dx.                 \tag{1}
\]
Finite sums of nearly optimal local plans are feasible globally. For the upper bound, split any plan into pairs in a common cell and the rest. For a remaining pair at separation \(r>0\), an endpoint in \(Q_j\) has \(\delta_j(x)\le r\) and \(d(Fx,x)\le d_j\). An endpoint outside the union has zero displacement. The triangle inequality and \(1+u+v\le(1+u)(1+v)\) pay the log gain by the sum of the displayed endpoint weights. Integration uses each marginal just once.

For disks or squares (and uniformly bi-Lipschitz rescalings of these), the integral per cell is at most \(C|Q_j|\). In fact the relative measure of \(\{\delta_j<z d_j\}\) is at most \(Cz\) for \(0<z<1\), and the log has an integrable tail. Thus on a unit torus an infinite packet of such cells has infinite \(I\) **if and only if** its internal gains have divergent sum. This holds even when \(\sum_j |Q_j|\log(1/|Q_j|)=\infty\).

For example, let the dynamics in each Euclidean square be obtained from one smooth reference velocity \(v\) fixing the boundary, by spatial rescaling and a time change of total absolute duration \(\tau_j\). The endpoint has Lipschitz constant at most \(\exp(\tau_j\|Dv\|_\infty)\) in that square. Its action is \(B_j=|Q_j|\tau_j\|Dv\|_1\) for a unit-area reference square. Consequently (1) gives \(I(F)\le C\sum_j|Q_j|+(\|Dv\|_\infty/\|Dv\|_1)\sum_j B_j\) when \(\|Dv\|_1>0\). If the internal dynamics themselves vary, (1) concentrates the open question inside individual cells. Constants from the smooth reference model cannot be made uniform by this argument.

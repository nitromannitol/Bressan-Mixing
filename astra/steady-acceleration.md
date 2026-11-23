# A scale-free all-plans estimate using only the derivative in the direction of a steady flow

Working result, 2026-11-23. Let \(b\) be a smooth steady vector field on the two-torus obeying the full intertime compression bounds, write \(B=\int|Db|\), and let
\[
 W(x)=|Db(x)b(x)/|b(x)||\quad (b(x)\ne0),\qquad W=0\text{ elsewhere}.
\]
For either the forward or inverse endpoint \(F\), the scale-free bounded-marginal integral in Carbon's 04:02 question satisfies
\[
 \mathcal I_{\log}(F)\le C_{\kappa'}[1+B+\|W\|_{L\log L}].                \tag{1}
\]
The last norm is the homogeneous Luxemburg norm for \(u\log(e+u)\) on unit area. Thus the README logarithmic lower bound holds whenever \(\|W\|_{L\log L}\le C_0 B\). This allows all directions, arbitrary speeds, and spatial concentration of the remaining directional derivative in \(L^1\). In particular an \(L^p\) bound \(\|W\|_p\le C_0 B\) for any fixed \(p>1\) suffices. This strengthens the polynomial bound from the fixed-clock method in [steady-turning.md](steady-turning.md) when the full material derivative has this extra integrability.

## One estimate valid simultaneously for every duration within a time step

Construct a map \(S_u\) for all \(0\le u\le h\) by the speed-band and angular-quadrant construction in [steady-turning.md](steady-turning.md). Use *fixed unit* logarithmic speed spacing and four coarse angular quadrants. Extend each surrogate's true speed band by \(1/4\) at both ends in log speed and its true angular arc by \(\pi/12\) at both ends. The surrogate agrees with \(b\) throughout this enlarged cell. Its min/max speed ratio is bounded by a numerical constant. As before a choice of coarse offsets gives \(\sum_j a_j\operatorname{Per}\{s>a_j\}+\sum_k\int_{\theta=\phi_k}s\,d\ell\le CB\), and \(\sum_{j,k}\|Dw_{jk}\|_1\le CB\). Define \(S_u(x)\) by the time-\(u\) flow of the surrogate for the initial coarse cell of \(x\), and by identity on stationary points, choosing the appropriate time sign throughout.

There is a *single* positive measure \(\nu_h\) on the starting-position torus, of mass \(\le C h B\), dominating the variation measures of the periodic displacements \(S_u-\mathrm{id}\) for all \(u\le h\). In (2) of [steady-turning.md](steady-turning.md) take the supremum of the derivative error over \(0\le u\le h\) **before** integrating. The same good set uses \(\sup_t|J_t-1|\) already. On it the frame errors are bounded by \(\int_0^h|Dw(Y_t)|dt\) and \(\sup_t|J_t-1|\); on its complement use \(C(1+\sup_tJ_t)\), whose integral there is \(O(h\|Dw\|_1)\). The shear entry is bounded uniformly by \(C\int_0^h J_t|Dw(Y_t)|dt\). Summing the resulting bulk densities over the speed/angle cells and the previous time-uniform jump measures gives \(\nu_h\). The lower speed truncation converges locally on positive bands, with its bottom cut paid by the same summable speed-boundary measure.

It follows, outside a single area-null set and for *all* \(u\le h\), that
\[
 \log_+\frac{d(S_u x,S_u y)}{d(x,y)}\le g_h(x)+g_h(y),\qquad
 g_h=\log(1+C\mathcal M\nu_h).                                            \tag{2}
\]
Use the two-ended BV estimate at rational times first, then time continuity on each selected chart. Values at the coarse boundaries may be included in the null set. Take \(n=\lceil1+B\rceil\), \(h=1/n\). The weak maximal inequality yields \(\int \exp(g_h/2)\le C\) by layer cake, since \(\nu_h(\mathbb T^2)\le C\). The immobile zero set is covered by the BV representatives at its density points.

## Random crossings in velocity space

Start with any plan of marginal densities at most one in the input coordinates of \(F\), and follow its two true trajectories. Their marginals at deterministic times have densities at most \(M=(\kappa')^{-2}\). Divide time into the \(n\) deterministic intervals. Inside each one form a **common subdivision for each pair** at all crossings, by either endpoint, of two auxiliary grids. One grid in \(\log |b|\) has step \(1/4\) and a uniformly random common offset; the circular grid in \(\arg b\) has step \(\pi/12\) and an independent uniform offset. These fine grids are independent of the fixed coarse charts from (2). Do not count crossings on stationary paths. A moving smooth trajectory stays away from zero on compact time intervals by uniqueness. For almost every pair and fine offsets it has only finitely many grid hits, by one-dimensional coarea and Fubini.

On every resulting subinterval, both log speed and angle oscillate by at most the respective buffer widths along each trajectory. Hence its true endpoint equals \(S_u\) of its own start, for the *common duration* \(u\le h\). The two starts may select different coarse cells, which is allowed in the global bound (2). Sum the positive log gains and bound each by the two \(g_h\) values at its start. The deterministic starts contribute in total at most \(2M n\int g_h\le C M(1+B)\).

At a moving point the two time derivatives of \(\log |b|\) and \(\arg b\) are the two orthogonal components of \(Db\,b/|b|\) (with a common sign in backward time). Therefore, for any nonnegative measurable pair observable \(Q(t)\), the expected sum of its values at the fine-grid crossings is bounded by
\[
 C\int_0^1 Q(t)[W(x_t)+W(y_t)]dt.
\]
This follows by one-dimensional coarea with \(Q\) as weight, separately for both grids and both particles. It also shows that the fixed null set excluded in (2) is never charged after plan integration and offset averaging: at each deterministic time the marginals are bounded, and \(W\) is finite. Taking \(Q=g_h(x_t)+g_h(y_t)\), every resulting product integrated against the plan at time \(t\) is bounded by \(C M\|W\|_{L\log L}\). Indeed each \(W\) marginal has the \(L\log L\) bound and each \(g_h\) marginal the exponential bound for the rescaled plan \(\pi_t/M\), including when the two factors use opposite endpoints; Young's inequality for the complementary Orlicz functions suffices. The resulting bound for the net gain is independent of the plan. This proves (1). The logarithmic factor in the acceleration norm enters only in paying the values of \(g_h\) observed at the random crossing times.

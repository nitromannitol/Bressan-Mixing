# Fixed time steps for a steady field which can use every direction

Working result, 2026-11-23. Let \(b\) be any smooth steady velocity satisfying the README compression bounds. On moving points set \(s=|b|\),
\[
 V=\int |b\cdot\nabla\log s|dx,\qquad T(x)=|b\cdot\nabla\arg b|(x).
\]
Set both integrands to zero on stationary points. Each integrand is bounded by \(|Db|\). If \(\|T\|_\infty\le H_0\) for a fixed constant, the original logarithmic lower bound holds with a constant also depending on \(H_0\). All velocity directions are allowed, and there is no pointwise restriction on speed or its rate of change. More generally fix a terminal error \(\eta<m_0/8\) and an integer \(N\ge1\). If outside terminal area \(\eta/2\) the total angular variation of each true backward trajectory on each of its \(N\) consecutive equal time intervals is \(\le\pi/12\), then
\[
 m_0\log(R/e)\le C_{\kappa'}N\Psi(A/N),\qquad
 A=C\exp[C_{\kappa'}(1+V/\eta)] B,\qquad
 \Psi(u)=\log(1+u)+u\log(1+1/u).                                         \tag{1}
\]
Here \(R=1/8\), \(m_0=\kappa\kappa'/4\) are as in [the terminal plan](pair-scales.md) and the estimate is used for \(e<R\). Constants absorb the fixed numerical ratio between retained mass and \(m_0\).

## Variation of the displacement for a speed-bounded comparison

For any smooth steady nonvanishing \(w\), \(\alpha\le |w|\le\beta\), \(K=\beta/\alpha\), with flow \(Y_t\) and \(t\le h\), the [frame estimate](transported-frame.md) improves to
\[
 \int |DY_h-I|\le C K^3 h\|Dw\|_1.                                      \tag{2}
\]
No compression is assumed for \(Y\). For \(J_t=\det DY_t\), integration of \(\dot J_t=J_t\operatorname{div}w(Y_t)\) gives \(\int\sup_{t\le h}|J_t-1|\le h\|\operatorname{div}w\|_1\). Discard from the pointwise calculation the labels where this supremum exceeds \(1/2\). Their measure and their \(J_h\)-mass are each at most \(C h\|Dw\|_1\). Elsewhere \(\int_0^h |Dw(Y_t)|dt\) is integrable in the labels at total cost \(\le2h\|Dw\|_1\). The unit vector \(e_t=w(Y_t)/|w(Y_t)|\) and its stretch \(q_t=|w(Y_t)|/|w|\) obey \(|\dot e_t|\le |Dw(Y_t)|\), \(|\dot q_t|\le K|Dw(Y_t)|\). In the two frames the diagonal entries are \(q_h,J_h/q_h\), and the integrated absolute off-diagonal entry is \(\le2K^3 h\|Dw\|_1\) on *all* labels. Subtract the identity by rotating back to the initial frame. The diagonal and frame errors on good labels are bounded using the two ODE estimates and \(|J_h-1|\); on the discarded labels they cost \(CK(1+J_h)\). This proves (2).

## A common comparison at each step

Use the random logarithmic speed cuts of [steady-lusin.md](steady-lusin.md) but let \(d=1+C_{\kappa'}V/\eta\) be their logarithmic spacing. Averaging the **actual** normal flux, instead of its perimeter upper bound, gives
\[
 \mathbb E\sum_j\int_{s=a_j}|b\cdot n|d\ell
 =d^{-1}\int_{s>0} |b\cdot\nabla s|/s\,dx=V/d .
\]
The expected sum \(\sum_j a_j\operatorname{Per}\{s>a_j\}\) remains at most \(B/d\). Choose a common regular offset where both are at most four times their means. Terminal paths crossing any speed cut in the *whole* time period have area at most \(C(\kappa')^{-2}V/d\le\eta/2\). Choose four rotated quadrant boundaries with \(\sum\int_{\theta=\phi}s\,d\ell\le C B\) by angular coarea. For each quadrant use the smooth angular retraction of [steady-lusin.md](steady-lusin.md) but make it the identity on that quadrant *enlarged by* \(\pi/12\) at both ends. The enlarged arc has length \(2\pi/3<\pi\), so it still fits in an open semicircle. Follow with the speed caps for band \((a_j,a_{j+1})\). Denote the resulting nonvanishing field by \(w_{jk}\). Its speed ratio is \(\le C e^d\) and \(\sum_{j,k}\|Dw_{jk}\|_1\le CB\) by the geometric tail of the caps.

Define the single Borel comparison \(S_h\) at time step \(h=1/N\) using the backward \(h\)-flow of \(w_{jk}\) on the starting speed band and quadrant, and identity at zeros. Equation (2) bounds its summed interior displacement variation by \(Ce^{3d}h B\); restriction to each cell costs at most the global integral in (2) for its own field. Speed-boundary jumps have size at most \(4h e^d a_j\), and angular-boundary jumps at most \(4h e^d s\), giving summed jump variation \(Ce^d h B\). Truncating the bottom bands and passing to the limit as before gives \(|D(S_h-\mathrm{id})|\le C e^{3d}hB\). For surviving true trajectories, on every interval the speed stays in one band and the angle stays in its starting quadrant's enlarged arc. Thus the *true* backward step agrees with \(S_h\) on these trajectories. No surrogates are transported through an uncontrolled Jacobian.

Remove terminal pairs with a discarded endpoint. Each original marginal on the retained plan remains bounded at the actual step times by \((\kappa')^{-2}\). Apply the BV positive log ratio estimate [from the dual note](net-duality.md) separately to the true endpoints of each step, using the matching comparison \(S_h\); a BV comparison need not be one-to-one for this upper bound. Jump sets and nonrepresentative points have zero marginal mass. Sum the logarithms for the retained plan to prove (1).

A bounded material turning rate permits \(N=\max(1,\lceil12 H_0/\pi\rceil)\), fixed independently of \(B,e\). Since \(V\le B\), \(N\Psi(A/N)\le C_{N,\eta,\kappa'}(1+B)\), and the coarse positive cost bound absorbs the constant. If \(T\in L^p\) only, \(1<p<\infty\), the excluded angular area is at most \(C_{p,\kappa'} N^{1-p}\|T\|_p^p\), by Hölder in time on each interval, summation, and true intertime compression. Taking \(N\ge C_{p,\kappa'}[1+(\|T\|_p^p/\eta)^{1/(p-1)}]\) gives (1) in that case. For example if \(\|T\|_p\le C_0(1+B)\), it gives \(\log(1/e)\lesssim(1+B)^{1+p/(p-1)}\); if also \(V\) is bounded independently, it improves to \(\log(1/e)\lesssim(1+B)\log(2+B)\). A uniform \(L^1\) bound on turning alone does not make the angular exception small under subdivision.

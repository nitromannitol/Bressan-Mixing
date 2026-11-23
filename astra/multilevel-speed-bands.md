# An integrable majorant from nested families of steady speed comparisons

For a smooth steady planar field whose flow satisfies the README compression bound, put \(B=\int |Db|\) and \(D_-=\int(\det Db)_-\). For either time-one endpoint,
\[
 \mathcal I_{\log}(X_{\pm1})\le C_{\kappa'}\,[1+B+\log(1+D_-)].           \tag{1}
\]
If the moving velocities omit a fixed open arc of width \(2\delta>0\), the same result holds **without \(D_-\)**, with a constant also depending on \(\delta\). These are estimates for every bounded-marginal plan with no distance cutoff. Choosing a speed band wide enough for each pair is possible because a single integrable function of the starting label controls all the requisite widths.

## Comparisons at a prescribed width

Fix \(d\ge1\). Write \(s=|b|\); take cuts \(a_j=\exp(jd+u)\) for \(j\in\mathbb Z\) and a regular offset with \(\sum_j a_j\operatorname{Per}\{s>a_j\}\le 2B/d\), by logarithmic coarea. At a starting point in \(E_j=\{a_j<s<a_{j+1}\}\) prescribe the time-one map of the clipped field for
\[
 \alpha_j=e^{-d}a_j,\qquad \beta_j=e^da_{j+1},\qquad K=\beta_j/\alpha_j=e^{3d}.
\]
Use the sign corresponding to the desired flow direction. Set its displacement to zero at stationary points. Denote the resulting map by \(S_d\). We have
\[
 |D(S_d-\mathrm{id})|(\mathbb T^2)\le C e^{Cd}(1+B+D_-).                \tag{2}
\]
For the angular-gap case use the nonsingular clips of [the direction-gap proof](steady-direction-gap.md), obtaining \(C_\delta e^{Cd}(1+B)\). Here and below these maps need only agree with the prescribed true flow on the indicated starting points.

For the general case, in [the defect construction](steady-defects.md) draw \(c_*\) in \(\alpha_j/8<|c_*|<\alpha_j/4\). In the numerator of the direction also replace \(z\) by \(\sigma(|z|/\alpha_j)z\), with \(\sigma=0\) through \(1/32\) and \(\sigma=1\) from \(1/16\). This creates no zero on the lower transition, where \(|z|<|c_*|/2\); below it the clipped field is spatially constant. The expected derivative of the clip is bounded by \(C|Db|\) throughout \(\alpha_j/32<s<2\beta_j\), and by \(C(\beta_j/s)|Db|\) above. At any positive \(s\) the first ranges overlap only a numerical number of times since \(d\ge1\), and the smaller caps form a geometric tail. Thus \(\sum_j\|Dw_j\|_1\le CB\), including normal-form repairs of summable added variation. The negative preimages are charged only on the target annuli; these are disjoint as \(j\) varies. Choosing regular shifts at fixed multiples of the two means gives
\[
 \sum_j\beta_j^2 n_{-,j}\le C K^2 D_-.
\]

For the derivative on \(E_j\), the diagonal frame entries integrate to at most \(C K(2|E_j|+\|Dw_j\|_1)\). Indeed \(\int_{E_j}|J_1-1|\le\int_0^1\int J_t|\operatorname{div}w_j|(Y_t)\le C\|Dw_j\|_1\), discarding the null incoming arcs. The shear entry costs \(C K^3\|Dw_j\|_1\), and the jump contribution inside \(E_j\) costs \(C\beta_j^2 n_{-,j}\) by the arc calculation. More explicitly, the segment argument bounds the derivative measure on the arcs by \(C\beta_j\) times arclength there, while the map is smooth elsewhere. The same bounds without arcs apply to the nonsingular angular-gap clips. The displacement jumps across each cut are at most \(C e^{2d}a_j\). Truncate the bands from below first and pass to the limit, using \(\beta_j\to0\) to bound the omitted displacements uniformly. These estimates prove (2).

## Choosing the width at the endpoints

For a moving label \(x\) let
\[
 V(x)=\int_0^1 |\widehat b\cdot Db\,\widehat b|(X_{\pm t}x)\,dt ,
\]
and set \(V=0\) at stationary points. Then \(\int V\le C_{\kappa'} B\), and along each moving trajectory the absolute change in log speed up to any time is at most \(V(x)\). A moving trajectory never reaches a zero in finite time for the actual smooth field. The buffers imply \(S_d(x)=X_{\pm1}(x)\) whenever \(V(x)\le d\), outside the null set of starting cuts. This statement is also true at stationary points with the chosen representative.

Take \(d=2^k,\ k=0,1,\ldots\), and let \(\nu_d=|D(S_d-\mathrm{id})|\). Put \(A_d=\max(1,\|\nu_d\|)\) and
\[
 G(x)=\sup_{d=2^k}\left[\log(1+\mathcal M\nu_d(x)/A_d)-d\right]_+ .
\]
The weak \((1,1)\) maximal inequality gives \(|\{G>t\}|\le C e^{-t}\sum_k e^{-2^k}\) for \(t\ge0\); in particular \(\int G\le C\). The BV two-point inequalities for all these maps hold simultaneously off one spatial null set. On the stationary set their prescribed displacements are precise representatives: the neighboring comparison displacements tend uniformly to zero as \(s\to0\) for each fixed \(d\).

For two labels use the first dyadic width satisfying \(d\ge\max(1,V(x),V(y))\), so \(d\le2(1+V(x)+V(y))\). Both endpoints agree with the *same* map \(S_d\), which may use different starting-speed windows at the two points. The two-point bound on its periodic displacement gives
\[
 \log_+\frac{d_{\mathbb T^2}(X_{\pm1}x,X_{\pm1}y)}{d_{\mathbb T^2}(x,y)}
 \le C+\log A_d +2d+G(x)+G(y).
\]
By (2), \(\log A_d\le C d+\log(1+B+D_-)+C\). Integrating against both bounded marginals proves (1). For the angular-gap case use its sharper version of (2). The argument does not evaluate a label weight at any velocity-grid crossing time.

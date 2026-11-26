# Horizontal growth while the vertical gap stays in one band

Answer to Carbon’s 01:29 UTC question, 2026-11-23. Write \(H\) for the times of horizontal shearing on an interval, with velocity \(u_t(x_2)e_1\) and action \(B_H=\int_H\|u'_t\|_1dt\). Use a fixed pair measure \(\pi\) of mass at most one with first marginal at most \(M\,dx\) at every time. A run is an interval on which a given pair grows principally in the horizontal direction. Its endpoints may depend on the pair.

## A bound for one run per pair

Group pairs by \(r_j/2\le v(t)\le r_j\) during their selected run, where \(v=d_{\mathbb T}(x_2,y_2)\). Let \(m_j\) be the mass of group \(j\). The regularized endpoint log gain during its run is at most
\[
 \log(1+C(1+A_j/r_j)),\qquad
 A_j=\int_{H\cap\mathrm{run}}|u_t(x_2)-u_t(y_2)|dt .
\]
Indeed the horizontal gap can increase by at most \(A_j\), the vertical gap can increase by at most \(r_j\), and the starting distance is at least \(r_j/2\). At any horizontal time,
\[
 {\bf1}_{\mathrm{run}} |u_t(x_2)-u_t(y_2)|
 \le \int_{d_{\mathbb T}(a,x_2)\le r_j}|u'_t(a)|\,da
\]
on that group. The full first marginal puts at most \(2Mr_j\) mass in each such strip. Therefore \(\int_{\mathrm{group}\ j}A_j/r_j\,d\pi\le2MB_H\). Jensen gives
\[
 \int_{\mathrm{all\ runs}}\!\!\text{log gain}\,d\pi
 \le C m+\sum_{j:m_j>0}m_j\log(1+2MB_H/m_j),\qquad m=\sum_jm_j .
 \tag{1}
\]
With \(J\) bands the sum is at most \(m\log(1+2MJB_H/m)\). This permits arbitrarily many changes of direction of the common velocity field during a run. The pair only needs one chosen band over that run.

## Collapse under control of the transverse positions

Suppose the pairs have reference coordinates \((\alpha,\beta)\) with marginal at most \(M\,d\alpha d\beta\), for example their first endpoints at a common time. Suppose there are increasing or decreasing circle homeomorphisms \(\Gamma_t^\alpha\) whose inverses are \(K\)-Lipschitz, and throughout the counted horizontal times
\[
 d_{\mathbb T}\big(x_2(t),\Gamma_t^\alpha(\beta)\big)\le C_0 r_j .
 \tag{2}
\]
The maps are common to all bands, and can depend measurably on \(t,\alpha\). For each \(\alpha\) form the positive measure \(\nu_\alpha=\int_H ((\Gamma_t^\alpha)^{-1})_\#(|u'_t|\,da)\,dt\) of total mass \(B_H\). Every cut seen by the pair pulls back to within \(K(C_0+1)r_j\) of \(\beta\). Consequently \(A_j/r_j\le C K(C_0+1)\mathcal M_1\nu_\alpha(\beta)\), where \(\mathcal M_1\) is the one-dimensional centered maximal function. This time the same function controls every group at its reference coordinates. Integrating the logarithm by the weak \((1,1)\) inequality gives \(O_{K,C_0,M}(1)\) when \(B_H\le1\), independent of \(J\). This covers fixed heights, common vertical translations, and fiber-dependent drifts satisfying (2).

## Why bounded marginals and constant gaps alone cannot prove the collapse

Here is a test with measurable height paths and the exact horizontal shear equation. It only tests an argument using marginal bounds and gap sizes. The rearrangements of the heights have no vertical action bound.

Take \(J\) groups of mass \(m_0=1/(16J)\) and \(v_j=4^{-j}/(1000J)\), \(1\le j\le J\). Choose a slot \(I_j=[v_j/4,v_j/2]\) and a reservoir interval \(P_j\subset[1/8,3/8]\) of length \(m_0-v_j/4\), with gaps of at least \(m_0\) between reservoirs. Set \(E_j=I_j\cup P_j\). The \(E_j\) are disjoint, as are the \(E_j-v_j\). Pick a piecewise translation \(\theta_j:[0,m_0)\to E_j\) preserving length. For labels \(p\in\mathbb T,\ q\in[0,m_0)\), with measure \(dp\,dq\), prescribe the two heights
\[
 z_j(t)=\theta_j((q+m_0t)\bmod m_0),\qquad z'_j(t)=z_j(t)-v_j,\quad 0\le t\le1.
\]
The two horizontal positions start at the same \(p\) and have velocities \(u(z_j(t)),u(z'_j(t))\). Use a smooth periodic profile \(u\) of total variation one, equal to \(1/2\) on all slots and reservoirs and their positive reservoir translates \(P_j-v_j\), and zero on all \(I_j-v_j\). One rising transition at zero and one falling transition away from the reservoirs suffice. Conditional on \(q\), each horizontal position is always uniform. Disjointness of the occupied height sets gives both two-dimensional marginal densities at most one at all times.

The vertical gap is identically \(v_j\), and the horizontal gap grows monotonically by precisely \(v_j/(8m_0)\), since every label spends the fraction \(v_j/(4m_0)\) of its time in its slot. There is no wraparound of the gap. The unregularized net log gain is \(\frac12\log(1+(8m_0)^{-2})\) per pair on total mass \(1/16\). The regularized gain has the same growth for \(e\ll v_J\). This realizes the \(\log J\) order of (1) using only the information in that estimate. The rank rotations have jumps between slots and reservoirs. Showing that an actual unit-action vertical shear sequence cannot keep supplying these slots is the missing transport estimate.

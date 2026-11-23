# Logarithmic mixing cost for steady incompressible fields in a fixed velocity cone

Working proof, 2026-11-23. Suppose \(b\) is smooth, autonomous and divergence-free on the unit flat torus. Assume there is a unit vector \(n\) and a finite constant \(K\ge1\) such that
\[
 v=b\cdot n\ge0,\qquad |b|\le K v. \tag{1}
\]
Then the conclusion of the README holds with constant depending just on \(\kappa,K\). There is no assumed lower bound on moving speeds, upper bound on drift, or restriction on whether the cone direction is rational. The mechanism is to clip the stream travel-time density on *all* intermediate streamlines, so arbitrarily slow gates between two fast observations cannot spoil the derivative estimate.

## A bounded-variation comparison map

First assume \(v>0\). Choose transverse and longitudinal orthogonal coordinates \((x,y)\) with \(y\) pointing along \(n\), and write \(b=(u,v)\). On the plane choose \(H_x=v,\ H_y=-u\). The map \(Z(x,y)=(h,y)=(H(x,y),y)\) is a diffeomorphism. For each fixed smooth field the positive periodic \(v\) has a positive minimum, and \(H(\cdot,y)\) is increasing onto the line. Write \(x=P(h,y)\) for its inverse transverse coordinate. Then
\[
 P_h=1/v(P(h,y),y),\qquad P_y=u/v(P(h,y),y),\qquad |P_y|\le K.
\]
Each physical lattice translation \((a,b_0)\) becomes the translation \((Fa-\bar u b_0,b_0)\) in these coordinates, with \(F=\int v>0\) and \(\bar u=\int u\). This follows since \(\nabla H\) is periodic and \(H-(Fx-\bar u y)\) is periodic. The flux-coordinate torus has area \(F\), with measure \(dh\,dy=v\,dx\,dy\). In particular \(\int P_h\,dh\,dy=1\).

For \(0<\alpha<\beta\) define the periodic clock density
\[
 A(h,y)=1/\operatorname{clip}_{[\alpha,\beta]}v(P(h,y),y),\qquad
 \int_{Q(h,y)}^y A(h,s)\,ds=1.
\]
It is Lipschitz for the given strictly positive smooth field. We have \(y-\beta\le Q\le y-\alpha\), \(Q_y=A(h,y)/A(h,Q)\in[\alpha/\beta,\beta/\alpha]\), and
\[
 |Q_h|\le\beta\int_{y-\beta}^{y}|A_h(h,s)|ds,
 \qquad \int |A_h|\,dh\,dy\le\alpha^{-2}\int |v_x|\,dx\,dy.
\]
The last bound uses \(A_h=-v_x/v^3\) on the active speed band. The rectangle integral bound, integrated over a fundamental domain, gives \(\int |Q_h|dh\,dy\le (\beta/\alpha)^2 B\) by translation invariance of the flux-coordinate torus. The map \(T(h,y)=(h,Q(h,y))\) commutes with its lattice translations and is an invertible map of this torus with Jacobian \(Q_y\).

Define the physical map \(Y^\sharp=Z^{-1}TZ\). It agrees with the true inverse-time-one flow on every trajectory staying in \([\alpha,\beta]\), since \(h\) is constant and \(dt=dy/v\) on true trajectories. Its full gradient satisfies
\[
 \|DY^\sharp\|_1\le C_K[\beta/\alpha+(\beta/\alpha)^2 B]. \tag{2}
\]
Indeed its longitudinal coordinate is \(Q(H(x,y),y)\). Since \(|\nabla H|=|b|\le K v\), its gradient integral is at most \(K\int |Q_h|dh\,dy+\beta/\alpha\). Its transverse coordinate is \(P(H,Q(H,y))\). The term with \(P_y\) is bounded by \(K\) times the longitudinal gradient integral. The remaining term costs at most \(K\int P_h(h,Q(h,y))dh\,dy\le K(\beta/\alpha)\int P_h dh\,dy=K\beta/\alpha\), by changing variables through \(T\). These estimates remain independent of how many times a trajectory wraps around the torus in one time unit.

## Choosing two speed thresholds

Write \(m_*=\kappa/4\), \(R=1/8\), \(e\le R/4\), and use the [terminal pair measure](pair-scales.md) of mass at least \(m_*\), with both marginal densities at most one. Its original points have mutual distance at least \(R\). For a.e. positive threshold \(s\), write \(P_s=\operatorname{Per}(\{v>s\})\). The area of labels taking speeds on both sides of \(s\) in one time unit is at most \(K s P_s\). To see this, integrate the number of crossings along each trajectory, use the one-dimensional area formula, preservation of area and spatial coarea to get \(\int_{v=s}|b\cdot\nabla v|/|\nabla v|\,d\mathcal H^1\). Then use (1). The same bound holds for terminal labels. Also \(\int_0^\infty P_s ds\le B\).

Let \(C_P\) be the torus \(L^1\) Poincaré constant and set \(a_*=F/2\) if \(F>128C_P B/m_*\). In that case the fraction with terminal \(v\le a_*\) is at most \(2C_P B/F<m_*/64\) and can be discarded at both endpoints. In the other case take \(a_*=R/(8K)\). Set \(b_*=2a_*+128F/m_*\), \(J=1+128 K B/m_*\). Logarithmic averaging gives regular thresholds
\[
 \alpha\in[a_*e^{-J},a_*],\quad \beta\in[b_*,b_*e^J],\qquad
 K\alpha P_\alpha,\ K\beta P_\beta\le m_*/128
\]
(up to an immaterial factor two if needed). The fraction with terminal \(v\ge\beta\) is at most \(F/b_*\le m_*/128\). After discarding at both ends the crossing labels and high-terminal-speed labels, and the low-terminal-speed labels in the first case, at least \(3m_*/4\) of pair mass remains. In the first case all remaining trajectories have speeds in \([\alpha,\beta]\). In the second case each is either always in that band or always slow. Two slow paths travel at most \(K\alpha\) apiece and cannot account for the original gap \(R\), since \(e+2K\alpha<R\).

Pairs with one slow and one fast member straddle \(\{v>\alpha\}\) at terminal time. Their mass is at most \(eP_\alpha\), by the translation bound for an indicator against the terminal product kernel. If this exceeds \(m_*/4\), then \(1/e\le4P_\alpha/m_*\le C_K/\alpha\le C_K e^J/a_*\); this alternative is needed only in the second case where \(a_*\) is fixed. Otherwise at least \(m_*/2\) consists of two fast paths. On them \(Y^\sharp\) agrees with the true backwards map at both ends. Integrating its terminal translation differences gives
\[
 (m_*/2)R\le \fint_{|z|<e}\int d(Y^\sharp(p+z),Y^\sharp(p))dp\,dz\le e\|DY^\sharp\|_1.
\]
In both choices of baseline \(b_*/a_*\le C_{K,\kappa}(1+B)\), since the second case has \(F\le128 C_P B/m_*\). Hence \(\beta/\alpha\le C_{K,\kappa}(1+B)e^{2J}\). The alternatives and (2) imply \(\log(1/e)\le C_{K,\kappa}(1+B)\). Combine with the positive coarse bound for all \(e<1/4\) to obtain the multiplicative form in the README.

Finally, if \(v\) can vanish, use \(b+\delta n\), which keeps the same action, remains divergence-free, and satisfies (1) with the same \(K\). Its terminal flow converges smoothly for the fixed original smooth velocity as \(\delta\downarrow0\). The area of the symmetric difference of the image bands tends to zero, so for fixed \(e\) every ball retains fractions at least \(\kappa/2\) for small enough \(\delta\). Apply the bound with these common parameters. The cone assumption is essential to the current comparison-map and flux estimates; arbitrary time dependence also changes the streamline label.

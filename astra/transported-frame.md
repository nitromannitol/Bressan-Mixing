# An inverse-scale lower bound from one transported tangent direction

Working result, 2026-11-23. Suppose a measurable choice of unit vector \(v_0(a)\) satisfies
\[
 K^{-1}\le q_t(a):=|DX_t(a)v_0(a)|\le K
 \quad (0\le t\le1)
 \tag{1}
\]
for a.e. original label. In the full smooth, nearly incompressible README problem,
\[
 \frac{\kappa\kappa'}{32e}\le \int|DX_1(a)|da
 \le C(\kappa')^{-1}\,[K+K^3(\kappa')^{-1} B]. \tag{2}
\]
This holds without spatial regularity or any fixed orientation of the chosen direction. For bounded \(K\), it is an inverse-scale obstruction. It also gives the conjectured logarithmic lower bound whenever \(K\le C_0\exp(C_0 B)\), with constants then depending also on \(C_0\).

Fix one label. Write \(A_t=Db_t(X_ta)\), \(e_t=DX_tv_0/q_t\), \(n_t=e_t^\perp\), \(J_t=\det DX_t\). If \(DX_t(v_0^\perp)=\alpha_t e_t+\beta_t n_t\), then \(\beta_t=J_t/q_t\), \(\dot q_t/q_t=e_t\cdot A_t e_t\), and \(\dot e_t=(n_t\cdot A_t e_t)n_t\). In particular
\[
 \frac{d}{dt}\frac{\alpha_t}{q_t}
 =\frac{J_t}{q_t^2}\,[e_t\cdot A_t n_t+n_t\cdot A_t e_t],\qquad \alpha_0=0. \tag{3}
\]
It follows that \(|DX_1(a)|\le C(\kappa')^{-1}(K+K^3\int_0^1|Db_t(X_ta)|dt)\). Integrate using compression. The first inequality in (2) follows from the terminal horizontal fiber variation identity (1) of [fiber-crossings.md](fiber-crossings.md). For the assertion about \(K\le C_0\exp(C_0 B)\), take logs in (2) and use the uniform positive coarse bound to absorb fixed constants for \(e<1/4\).

For a steady planar velocity one can use \(v_0(a)=b(a)/|b(a)|\), since \(DX_t(a)b(a)=b(X_ta)\). Thus (2) applies whenever the *speed ratio along each individual moving path* lies between \(K^{-1}\) and \(K\). Different paths may have arbitrarily different absolute speeds. On the stationary set \(b=0\), \(Db=0\) at a.e. density point and \(DX_t=I\) there. This includes simultaneous steady motions in arbitrarily many disjoint disks with arbitrary smooth radial angular-speed laws, including zeros and arbitrarily narrow radial transition layers, for which \(K=1\). It also covers time-dependent fields commuting with a steady vector field \(v\) with a comparable nonzero magnitude along the transported paths and with (1) on its zero set. Indeed \([b_t,v]=0\) implies \(DX_t v(a)=v(X_ta)\). One example is a fixed foliation of circular annuli with arbitrary time- and radius-dependent rotations; the unit tangent length is preserved.

For general steady flows the factor \(K\) may be unbounded in a family of fields even at bounded total variation, for example near small high-strain hyperbolic equilibria. The smooth formula (3) controls the missing transverse direction exactly once the transported speed ratio is known. For comparison, Bonicatto–Marconi prove an asymptotic \(1/t\) mixing obstruction for a fixed planar autonomous divergence-free velocity with flow-dependent constants. [Bonicatto–Marconi](https://arxiv.org/abs/1910.03277)

Marconi's Proposition 1.3 establishes local flow regularity under directional nondegeneracy, while Proposition 1.5 constructs a stationary divergence-free planar Sobolev velocity with a non-BV flow when degeneracy is allowed. Consequently an unconditional uniform BV estimate on the true endpoint flow would encounter an existing obstruction. [Marconi, Propositions 1.3 and 1.5](https://arxiv.org/pdf/2101.07871)

# Time-averaged boundary detours for a periodic steady Hamiltonian

Working proof for the zero-mean steady incompressible subclass. Let \(b=J\nabla\psi\) on the flat two-torus, with smooth periodic real-valued \(\psi\) and \(J\) the positive right-angle rotation. Put \(B=\int |Db|\). Under the all-ball hypothesis in the README,
\[
 \log(1/e)\le C_\kappa(1+B).                                           \tag{1}
\]
The coarse uniform positive action bound gives the homogeneous logarithmic claim. The proof uses the separation of the original terminal test pairs. It does not establish a scale-free integrated log ratio for every plan. Its graph construction uses the single-valued periodic Hamiltonian.

## Select one speed band and its true bounded-marginal pairs

Use the inverse flow, changing the sign of \(b,\psi\) below. Let \(m_0=\kappa/4,\ R=1/8\) be as in the terminal product construction. Select \(0<\alpha\le R/8\) and \(\beta>\alpha\) by the logarithmic speed-cut argument, with
\[
 \alpha^{-1}+\beta\le C_\kappa e^{C_\kappa(1+B)}.
\]
Indeed \(\int|b|\le C B\) by zero mean, so the upper baseline in that argument can be \(C_\kappa(1+B)\). Either its small-speed straddling estimate already proves (1), or there is a terminal product subplan \(\pi\) of mass at least \(m_0/2\), both of whose trajectories stay in \([\alpha,\beta]\) for the whole backward unit interval. Its original-time distance is at least \(R\) and its terminal distance at most \(e\). Both marginals remain bounded by one at all true times. [Terminal pairs](pair-scales.md) · [Selection of thresholds](steady-direction-gap.md)

Choose a smooth domain \(P\) containing \(\{\alpha\le |b|\le\beta\}\) compactly, contained in \(\{\alpha/4<|b|<4\beta\}\), with low and high boundary bands carrying speeds comparable respectively to \(\alpha\) and \(\beta\). Coarea and arbitrarily small smooth normal perturbations give
\[
 \alpha\,\mathcal H^1(\Gamma_{\rm lo})+\beta\,\mathcal H^1(\Gamma_{\rm hi})\le C B.
\]
The restrictions \(f=\psi|_\gamma\) on the boundary circles \(\gamma\) can all be made Morse with distinct critical values. At a boundary tangency the normal derivative of \(\psi\) is nonzero. Local normal perturbations thus realize arbitrary sufficiently small perturbations of the restriction near its critical set. This proves the required genericity while retaining the strict buffers and the perimeter bound.

## The closed auxiliary level curves

Cap each boundary component of \(P\) by an abstract disk and extend the real-valued \(\psi\) there by \(f_{\rm cap}(r,\theta)=r f(\theta)+(1-r)M\), where the apex height \(M\) is larger than \(\sup\psi\) and distinct for the different caps. The resulting compact surface \(\Sigma\) can be disconnected. The sum of the genera of its components is at most one. Its contours in the caps project by angle to \(\gamma\) with the orientation \(T=Jn\), where \(n\) is the exterior normal to \(P\). Indeed \(f'=-b\cdot n\), so an incoming point into the cap is the left endpoint of an interval \(\{f<h\}\) in that orientation. The matching exit lies at the right endpoint. Inside \(P\) follow the true \(b\); on each projected cap arc follow the boundary at constant speed \(c_\gamma=\alpha\) or \(\beta\) according to its band. This assigns every regular contour a directed travel-time coordinate \(u\) modulo its period. Let \(Y_t(x)\) for \(x\in P\) be its point at time \(u(x)+t\), projected back onto the torus. Its paths have speed at most \(v_+=4\beta\); the portion in \(P\) has speed at least \(v_-=\alpha/4\). The cap speed is between these same bounds. For starting points whose true paths stay in the selected band, \(Y_t\) agrees with the actual flow at every \(0\le t\le1\).

Along a regular boundary point matching is smooth because \(\partial_s f\ne0\). At a tangency orient local coordinates \((X,Y)\) with \(Y>0\) in \(P\), using \(X\) increasing along \(T\). If the two one-sided \(Y\)-derivatives have the same sign, the level graph continues through the tangency and the short cap or interior excursion tends to zero in length and time. If they have opposite signs, the function has a local ridge or valley in \(Y\), and \(f''\ne0\) gives either an extremum or a topological saddle. In the extremum case the contour shrinks to a point. In the saddle case the limiting level has two loops with travel times \(a,b>0\). On one side there are two separate loops, and on the other the orbit traverses them consecutively. An oriented saddle on an orientable surface gives this one-to-two contour change. Locally the cap portion is a monotone arclength interval and the interior portion is a single implicit arc. Their lengths converge on either side. Globally the rest of the critical contour is regular, since boundary critical values and apex values are distinct. Starting on the incoming part of one loop, the two projected limiting paths agree until that saddle, then traverse the first loop alone or traverse both loops alternately. These assertions follow by using travel time from fixed regular sections. On both sides the smooth pieces converge, and the short interval of a local connection has vanishing travel time. Critical values other than true saddles give no displacement jump inside \(P\).

The Reeb graph \(G\), the quotient by connected level components, is finite by this local description and compactness. Its cycle rank is at most two. One can lift every graph cycle to a path along sections of regular contour cylinders connected within the critical neighborhoods, so \(H_1(\Sigma)\) surjects onto \(H_1(G)\). [General connected-fiber quotient result](https://www.pmf.ni.ac.rs/filomat-content/2019/33-7/33-7-17-8753.pdf)

## Period smoothing at a saddle

Fix a nonnegative smooth weight \(\eta\) of integral one supported in \([1-L,1]\), with \(\|\eta'\|_1\le C/L\), to be chosen below. Form the mean of the **lifted displacements**
\[
 U(x)=\int_0^1 \eta(t)\,[\widetilde Y_t(\tilde x)-\tilde x]\,dt
 \quad(x\in P),\qquad U=0\quad(x\notin P).
\]
The lift starts at \(\tilde x\) and is equivariant. On an incoming section of loop \(A\) with period \(a\), the remaining time after travel to the saddle is \(s=t-\tau\). In the two limiting traces, compare the path \(\gamma_A(s)\) with the path \(\gamma_{BA}(s)\) which first traverses \(B\), of period \(b\), then repeats \(A,B\). Both start at the saddle. Points in the incoming section range over at most \(\min(a,1)\) travel time, so its length is at most \(v_+\min(a,1)\).

If \(a\le b\), the lifted trace distance is always bounded by \(C v_+\min(b,1)\) after the separation. For \(b\ge1\) use the speed bound up to time one. For \(b<1\) and both loops contractible, use the diameter of their two lifted loops. If either winds and \(b<1\), then \(v_+ b\ge1\), so a bound \(C v_+(1+v_+)\min(b,1)\) follows instead.

Suppose \(b<a\). When \(a\ge1\), there is at most one insertion of the small loop during the remaining time. The comparison stays within \(C v_+ b\) of the same time on \(A\), by allowing a delay of length \(b\); if \(b>1\) the trivial speed bound suffices. If \(a<1\) and \(A\) winds but \(B\) does not, the number of insertions is at most \(1+1/a\le1+v_+\), yielding distance at most \(C v_+(1+v_+) b\). If \(B\) winds and \(a<1\), use \(v_+ b\ge1\) as before.

In the remaining case \(b<a<1\) and both loops are contractible. Set \(q=1+b/a\). On each normalized period the extra time between \(\gamma_{BA}(qs)\) and the corresponding point of \(\gamma_A(s)\) is at most \(b\), including the part on \(B\) of length at most \(v_+ b\). Hence
\[
 |\gamma_{BA}(qs)-\gamma_A(s)|\le 2v_+ b \quad (s\ge0).
\]
Both paths are now periodic in the same lift. In the integral against \(g_\tau(s)=\eta(s+\tau)\) on \(s\ge0\), the time substitution \(s\mapsto qs\) compares \(g_\tau(s)\) with \(q g_\tau(qs)\). Their \(L^1(0,\infty)\) difference is at most \(C(q-1)(1+\|\eta'\|_1)\), by differentiating \(qg_\tau(qs)\) in \(q\). The integrals of these weights agree. After subtracting the common saddle point the periodic path is bounded by \(C v_+ a\). Therefore the time-averaged jump is bounded by \(C v_+ b(1+\|\eta'\|_1)\). This controls the repeated circuits in the unsmoothed estimate. [The repeated-circuit test](boundary-detour-audit.md)

Summing both incoming lobe contributions, the jump variation of \(U\) at this saddle is at most
\[
 C v_+^2(1+v_++\|\eta'\|_1)\min(a,1)\min(b,1).                        \tag{2}
\]
Only the portions of the incoming loops in \(P\) contribute. The bound includes possible winding in the physical torus, even when a projected cap was abstractly filled by a disk.

## Summing the saddles by pairs of directed paths

Give a regular level component circulation weight
\[
 C_e(h)=\int_{\Gamma_e(h)\cap P}|b|\,ds+
 \sum_{\gamma}c_\gamma\,\mathcal H^1(\text{its projected arcs on }\gamma).
\]
The period on that contour is at most \(v_-^{-2} C_e(h)\). On the directed Reeb edges, oriented toward increasing \(h\),
\[
 \sum_e \operatorname{Var}(C_e)\le C B .
\]
For the first term, Green's theorem on the part in \(P\) of each slab over an edge interval gives the difference of circulation as the curl integral and the signed tangential flux on \(\partial P\). These slabs are disjoint for disjoint graph intervals, and their boundary footprints have disjoint relative interiors except for measure-zero contacts at exact levels. Bound the sum by \(C\int_P|Db|+\sum_\gamma \sup_\gamma |b|\,|\gamma|\). For the cap term, each radial ray activates at \(h=f(\theta)\), then follows one continuous path on the graph as the height increases to its cap apex. Its weight is constant once active. Thus total edge variation of the cap contribution is at most \(\sum_\gamma c_\gamma|\gamma|\). At a saddle the one-sided total weights conserve exactly because the limiting loops partition the same regular pieces and the local tangency contributes zero arclength. Shrinking extrema outside the cap apices have zero limiting weight. At each apex the limiting weight is \(c_\gamma|\gamma|\).

There is a weighted path decomposition with total mass \(W\le C B\) realizing the edge endpoint weights at every saddle. To construct it, insert a vertex in the middle of each edge and connect the same mass \(\inf_{h\in e}C_e(h)\) through that edge. The excess weights on its lower and upper half-edges are respectively removed and supplied at this new vertex. These additions cost at most the sum of edge variations. Original saddles conserve weight, and cap apex or other end weights cost at most \(C B\). At all nonterminal vertices route the incoming mass to outgoing branches according to their prescribed nonnegative weights. Strict height increase makes the network acyclic as a directed graph, so it decomposes into finitely many weighted directed paths with total mass its supply.

At any saddle the product of the two branch weights counts weighted pairs of paths arriving on different incoming branches or departing on different outgoing branches. A pair can be counted only at an endpoint of a connected piece of intersection of the two paths. The paths are ordered by the same height, and the union between successive disjoint intersection pieces contains a cycle. These cycles occupy disjoint height intervals and are independent. Thus the number of intersection pieces is at most one plus the cycle rank. Every pair is counted at most six times. Consequently
\[
 \sum_{\text{saddles}} C_A C_B\le C W^2\le C B^2.
\]
This argument does not require orienting every splitting or joining vertex as a binary tree away from one chosen root. Together with (2) it bounds total jump variation by \(C v_+^2 v_-^{-4}(1+v_++\|\eta'\|_1) B^2\).

## Variation off the critical levels and the terminal test

Away from the finitely many critical levels, using \((h,u)\) travel time coordinates in \(P\) gives \(dx=|dh\,du|\). The map on a contour is translation in \(u\) modulo its period. For fixed \(t\), its projected endpoint is locally Lipschitz off the critical levels, since there are only finitely many completed flights on compact intervals of regular heights. At a switch from interior to boundary transit, or back, the projected point is continuous. The a.c. bound follows by the flux-frame computation with the corrected orientation and all accumulated detours. The frame \((b,Jb/|b|^2)\) is unimodular. The coefficient of flow-direction shear in the transverse frame accumulates at rate \(\le C v_-^{-2}|Db|\) inside \(P\), and adds at most \(C/[c_\gamma |b\cdot n|]\) at entrance and exit. On the regular level the absolute arrival measure is \(|dh\,du|\), equivalently \(|b\cdot n|\,ds\,dt_{\rm arr}\). Each entrance or exit point at a fixed \(t_{\rm arr}\) has at most one initial point, since its level and clock determine it. Integrating shear cancels each normal denominator. If the projected endpoint is on the boundary, the current entrance contributes \(C v_+/|b\cdot n|\) to the spatial derivative, and all past shear terms are multiplied by at most \(C v_+^2\), as for interior endpoints. This gives, uniformly in \(0<t\le1\),
\[
 \int_{P\ {\rm off\ critical\ levels}} |D(Y_t-\mathrm{id})|
 \le C\left[1+\frac{v_+}{v_-}+
 \frac{v_+^2}{v_-^2} B+\sum_\gamma (v_++v_+^2/c_\gamma)|\gamma|\right].
\]
The time average has the same a.c. bound. Critical contours intersecting \(P\) are finitely many regular arcs of finite length, since \(|\nabla\psi|>0\) on \(\overline P\) and the boundary restrictions have finitely many critical points. Their one-sided traces are the limits described above. Integrating by parts on either side or using the trace formula in local level coordinates gives the asserted jump variation bound and no additional singular term. The extension outside \(P\) costs at most \(v_+\operatorname{Per}(P)\) because the displacements are bounded by \(v_+\). Thus \(U\) is BV with
\[
 |DU|(\mathbb T^2)\le C_\kappa e^{C_\kappa(1+B)}(1+\|\eta'\|_1).
\]
[Original flux-frame calculation](../carbon/unconditional_steady_incompressible_proof.md) · [Corrections](boundary-detour-audit.md)

On the retained terminal plan, both paths agree with the true flow during the entire averaging window. At time one in these reversed coordinates, their original positions have separation at least \(R\), also in their chosen lift. Replacing the two lifted endpoints by their time averages changes the integral of the difference norm by at most \(2L\int|b|\le C L B\), using the two true marginals at all times. Choose \(L=c_\kappa/(1+B)\) so that at least \(m_0 R/4\) remains. The terminal product plan is dominated by normalized Lebesgue pairs \((x,x+h)\), \(|h|<e\). Using the periodic displacement \(U\), the integral of the time-averaged pair separation is at most \(e(1+C|DU|)\) by the BV translation inequality. Taking logs proves (1).

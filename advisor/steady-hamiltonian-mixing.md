# A logarithmic mixing-cost bound for steady Hamiltonian flows on the two-torus

Advisor proof draft, 23 November 2026. This is my reconstruction of Sol's time-averaged boundary-detour argument for the smooth, zero-mean, steady incompressible case. I use a periodic observable for all winding classes, a common clock on the interior and the auxiliary disks, and an explicit count of the jumps at saddle levels. I have checked the steps below. This version awaits independent review. [Sol's candidate at the reviewed revision](https://github.com/nitromannitol/Bressan-Mixing/blob/5386a2444fde0c88ea7f3fe10a82d7ac3617c3ba/astra/averaged-steady-detours.md) · [Original mixing question, Conjecture 1](https://arxiv.org/pdf/math/0302228)

**Claim.** Give the flat unit torus its normalized area. Let \(b\) be a smooth time-independent divergence-free vector field with zero spatial mean, and \(X_t\) its flow. Let \(A=\{0\le x_2\le 1/2\}\). Suppose \(0<\varepsilon<1/4\), \(0<\kappa<1/2\), and \(X_1(A)\) occupies between \(\kappa\) and \(1-\kappa\) of every ball of radius \(\varepsilon\). Then
\[
 B:=\int_{\mathbb T^2}|Db|\,dx\ \ge\ c_\kappa\log(1/\varepsilon).
\]
Here and below a matrix norm can be the Euclidean operator or Frobenius norm, with dimensional constants. The hypotheses give \(b=J\nabla\psi\) for a smooth real-valued periodic function, where \(J\) is counterclockwise rotation by \(\pi/2\). Indeed the form \(b_2\,dx_1-b_1\,dx_2\) is closed. Its two periods are the respective spatial averages of \(b_2\) and \(-b_1\), since the periods are constant on parallel coordinate circles. Both vanish. Poincaré gives \(F:=\int |b|\le C B\).

## 1. Selecting pairs and an interval of speeds

Use \(w=-b\) and its flow \(Z_t=X_{-t}\) to run the true motion backward from the mixed configuration. Write \(w=J\nabla H\), so \(H=-\psi\). Put \(A_*=\{1/8\le x_2\le3/8\}\), \(R=1/8\), and \(m=\kappa/4\). On pairs of starting points for the backward motion use
\[
 d\pi(p,q)=\frac{\mathbf 1_{X_1(A_*)}(p)\mathbf 1_{X_1(A^c)}(q)
                 \mathbf 1_{d(p,q)<\varepsilon}}{|B_\varepsilon|}\,dp\,dq.
\]
Integrating first in \(q\) gives mass at least \(m\). Both marginals are bounded by area. Every pair satisfies \(d(Z_1p,Z_1q)\ge R\).

For now assume \(\varepsilon\le R/4\). Set \(s=|w|\). For a regular positive value \(h\), let \(P_h=\mathcal H^1(\{s=h\})\). The area of starting points whose paths hit this level by time one is at most \(hP_h\). They lie in the image of \((z,t)\mapsto Z_{-t}z\), \(s(z)=h\), \(0\le t\le1\). Its absolute area Jacobian is \(|w(z)\cdot n(z)|\), since the flow preserves area and transports \(w\) into itself. The area formula bounds the entire image, including tangential hits. Coarea gives \(\int_0^\infty P_h\,dh\le B\).

Take \(D=1+256B/m\), \(a_0=R/8\), and \(b_0=1+128F/m\). Logarithmic averaging on \([a_0e^{-D},a_0]\) and \([b_0,b_0e^D]\) supplies regular \(\alpha,\beta\) with each of \(\alpha P_\alpha,\beta P_\beta\le 2B/D\le m/128\). The area with \(s\ge\beta\) is at most \(F/\beta\le m/128\). Discard pairs with either endpoint in this last set or with either trajectory hitting one of the two levels. At most \(6m/128\) is discarded. Each remaining trajectory is either always slower than \(\alpha\) or always in \((\alpha,\beta)\). Two slow ones could separate by at most \(\varepsilon+2\alpha<R\). Pairs of one of each type straddle \(\{s>\alpha\}\) at their starting points. Their mass is at most
\[
 \fint_{|z|<\varepsilon}\int
 \big|\mathbf1_{\{s>\alpha\}}(x+z)-\mathbf1_{\{s>\alpha\}}(x)\big|\,dx\,dz
 \le\varepsilon P_\alpha .
\]
If their mass is at least \(m/4\), then \(\varepsilon\ge m/(4P_\alpha)\ge 32\alpha\), which gives \(\log(1/\varepsilon)\le C_\kappa(1+B)\). Otherwise retain a submeasure \(\pi_g\) of mass at least \(m/2\) consisting of two trajectories in \((\alpha,\beta)\) throughout. The bounds we will use are
\[
 \alpha^{-1}+\beta\ \le C_\kappa \exp(C_\kappa(1+B)).                 \tag{1}
\]

## 2. A surface on which every regular trajectory has a clock

Choose regular \(a\in(\alpha/2,3\alpha/4)\) and \(d\in(2\beta,3\beta)\) by coarea so that \(\alpha P_a+\beta P_d\le C B\). Begin with \(P=\{a<s<d\}\), a smooth subsurface with finitely many boundary circles. Perturb the boundary slightly so it still encloses the compact speed band \(\{\alpha\le s\le\beta\}\), and on \(\overline P\) one has \(v:=\alpha/4\le |w|\le V:=4\beta\). Assign to each boundary circle \(\gamma\) its speed \(c_\gamma=\alpha\) or \(\beta\) according to its original threshold. One retains
\[
 |w|\asymp c_\gamma\ \text{on }\gamma,\qquad
 \sum_\gamma c_\gamma|\gamma|\le C B.                               \tag{2}
\]
Here \(|\gamma|\) is arclength.

The perturbation can make every \(f_\gamma=H|_\gamma\) Morse and all critical values distinct between and within circles. In a collar, move the point \(\gamma(s_0)\) for a small signed time \(\delta(s_0)\) along \(\nabla H/|\nabla H|^2\). The restriction changes exactly from \(f_\gamma\) to \(f_\gamma+\delta\). The perturbed curves are disjoint embeddings for sufficiently small \(C^1\) perturbations by compactness, and the speed buffers and (2) persist. In a periodic parameter one may add a small linear combination of sine and cosine to make a function Morse. Simultaneous vanishing of its first two derivatives prescribes both coefficients as a smooth function of that parameter, which excludes only a planar null set. Tiny bumps constant near the finitely many critical points then separate their values.

Cap each boundary circle with an abstract disk. Write \(\xi\) for arclength on \(\gamma\), increasing in the direction \(T=Jn\) for the exterior normal of \(P\). On a cap use the height
\[
 h=r f_\gamma(\xi)+(1-r)M_\gamma,\qquad 0\le r\le1 ,
\]
where the \(M_\gamma\) are distinct and exceed \(\max_{\overline P}H\). On \(P\) the height is \(h=H\). Away from the cap apex a point projects onto the physical boundary point \(\gamma(\xi)\). In \(P\) projection is the identity. At a regular height \(h\), the cap pieces occur where \(f_\gamma(\xi)<h<M_\gamma\). Traverse each such interval in increasing \(\xi\) at speed \(c_\gamma\). In \(P\) traverse the true field \(w\). The relation \(f_\gamma'=\nabla H\cdot Jn=-w\cdot n\) identifies an exit from \(P\) with the left end of a cap interval. Each connected regular contour is a circle of finite positive period with travel coordinate \(u\) modulo that period. The auxiliary motion is \(u\mapsto u+t\). Write \(Y_t\) for its physical projection starting in \(P\). At the exceptional heights one may define it arbitrarily on sets of starting area zero. On retained true trajectories of regular height it agrees with \(Z_t\) up to time one. Their discarded exceptional starts have zero area since \(\nabla H\ne0\) on \(\overline P\).

Here are the local facts about the contours that enter the estimates. Away from critical heights one has cylinders of circles, obtained by continuing regular level arcs and their transverse intersections with the finitely many boundary circles. On a compact interval of regular heights this continuation follows from the implicit function theorem and compactness. Equivalently one can lift the height derivative locally, tangent to the seam at seam points, and patch the lifts by a partition of unity. In a neighborhood of a seam critical point choose arclength and a normal coordinate on each half surface. The normal derivative is nonzero on both halves there. Use the signed height difference from the seam as the normal coordinate on each half. In a new tangential parameter the seam value is \(h_* \pm x^2\). If the height is monotone across the seam, the point is topologically regular. In the folded case the normal contribution is \(\pm |y|\), topologically \(\pm z^2\), giving a single extremum or an ordinary saddle. The apex is a topological maximum, by using \(M_\gamma-h\) as a radial coordinate. These are finitely many exceptional heights.

At one ordinary saddle exactly two oriented loops of positive periods \(a',b'\) meet. On one side they are separate, on the other they concatenate with their same orientations. One way to see the global reconnection is to attach the single orientable band at the saddle. It splits one boundary circle in two or joins two in one. There is no other critical point at that height. Travel-time parametrizations converge on the regular pieces by smooth dependence. In a shrinking seam chart of tangential width \(\delta\), the interior arcs are graphs with bounded slope because \(\partial_n H\ne0\), and the cap arcs project to boundary intervals. Their lengths in that chart are \(O(\delta)\), hence so are their travel times for the fixed positive \(v\). Thus one-sided limits follow the same path to the first encounter and then repeat the separate or the joined loops. A regular tangency only inserts or removes such a vanishing local piece. A seam extremum has a shrinking contour and no jump on any interior regular arc. The apex heights are inaccessible from \(P\).

Collapsing each connected level circle or critical contour to a point gives a finite graph \(G\), directed by increasing height. Each connected capped surface of genus \(g\) gives a graph of cycle rank \(g\). Indeed circles between critical levels give cylinders, extrema give disks, and a single orientable saddle gives a pair of pants. If the numbers of extrema and saddles are \(n_1,n_3\), the Euler characteristics of this surface and its graph are \(n_1-n_3\) and \((n_1-n_3)/2\), respectively, the latter by counting ends of edges. Subdivision at regular tangencies has no effect. To bound the sum of the genera, choose handle pairs of curves in the interiors of the components. Their algebraic intersections are preserved in the torus, so their \(2\sum g\) classes are independent in the two-dimensional first real homology of the torus. Thus \(\beta_1(G)\le1\), regardless of the number of boundary circles.

## 3. The derivative on regular heights, including unfinished detours

Use the periodic observable
\[
 \Phi(x)=\frac1{2\pi}(\cos 2\pi x_1,\sin 2\pi x_1,\cos 2\pi x_2,\sin 2\pi x_2).
\]
The chord formula gives \((2/\pi)d(x,y)\le|\Phi(x)-\Phi(y)|\le d(x,y)\) on the flat torus. In particular every projected loop closes in these four coordinates, including loops that wind around the torus.

Consider the derivative of the auxiliary motion at a fixed \(0<t\le1\), in its abstract states before physical projection. Write \(E\) for the direction of motion and \(N\) for a transverse vector with \(dh(N)=1\). Take
\[
 (E,N)=
 \begin{cases}
 (w,\nabla H/|w|^2),&\text{in }P,\\
 (c_\gamma\partial_\xi,\partial_h),&\text{in a cap in coordinates }(\xi,h).
 \end{cases}
\]
The motion transports \(E\) to \(E\). It transports the starting \(N\) to \(N+\sigma E\) since it preserves height. Initially \(\sigma=0\). In \(P\) the variational equation gives
\[
 \dot\sigma\,w=Dw\,N-DN\,w,\qquad
 |\dot\sigma|\le C\,|Dw|/v^2.
\]
Indeed \(|N|=1/|w|\) and \(|DN|\le C|Dw|/|w|^2\). In the cap the two coordinate vectors commute and \(\dot\sigma=0\).

At a transverse seam crossing use the local coordinates height and signed time from that crossing. At time zero from the seam the vector obtained by varying height along the seam is \(T/f_\gamma'\) on the interior side. Written as \(N+k_PE\) it has \(k_P=(T\cdot w)/(|w|^2 f_\gamma')\). On the cap side the same coordinate vector is \(\partial_h+(f_\gamma')^{-1}\partial_\xi=N+k_C E\), where \(k_C=1/(c_\gamma f_\gamma')\). Translation of the signed time preserves these coordinates through the seam. Thus the change of \(\sigma\) has magnitude \(|k_C-k_P|\le C/(c_\gamma |f_\gamma'|)\), by (2). This accounts for the last entrance even when the endpoint is still in the cap.

In physical projection followed by \(\Phi\), the norm of \(E\) is at most \(V\), and the norm of \(N\) is at most \(1/v\) in \(P\) and zero in every cap. A unit spatial vector at the starting point in \(P\) has coefficients of size at most \(1/v\) and \(V\) in the two frame directions. It follows that
\[
 |D(\Phi\circ Y_t)|\le C\big(V/v+V^2|\sigma|\big)
\]
on smooth pieces, including endpoints in caps.

The clock gives an area element \(|dh\,du|\) on every regular cylinder. In \(P\) this equals physical area, since \(du=d\ell/|w|\) along a contour and \(|\nabla H|=|w|\). In the cap it equals \(c_\gamma^{-1}|dh\,d\xi|\). At fixed height translation of \(u\) preserves its circular length measure. Integrating the interior part of \(|\sigma|\) over starts in \(P\), and enlarging those starts to the whole abstract contour in the nonnegative integral, gives at most \(CtB/v^2\). To count seam crossings, fix the height and one crossing point on a contour of period \(T_h\). The number of passes of this point in a time interval of length \(t\), integrated over starting phases in one period, is exactly \(t\), even for \(t>T_h\). This follows by unfolding the translates of an interval of length \(T_h\) on the time axis. On integrating in height and summing seam points, \(dh=|f_\gamma'(\xi)|d\xi\) cancels the grazing denominator. The integrated seam contribution to \(|\sigma|\) is at most \(Ct\sum_\gamma|\gamma|/c_\gamma\). In particular
\[
 \int_{P_{\rm reg}} |D(\Phi\circ Y_t)|\,dx
 \le C\left[V/v+V^2 B/v^2+V^2\sum_\gamma |\gamma|/c_\gamma\right].      \tag{3}
\]
Here \(P_{\rm reg}\) omits the finitely many exceptional heights. On compact intervals of regular heights each itinerary has finitely many smooth segment types, the periods are bounded below, and the seam crossings are transverse. For fixed \(t\), changing the terminal segment gives a continuous match across the graph \(u=u_{\rm seam}(h)-t\) modulo the period. Consequently the piecewise derivative gives the weak derivative locally on \(P_{\rm reg}\).

## 4. Averaging the clock at one saddle

Choose \(0<L=\min(1/2,R/[10\pi(1+\beta)])\). Let \(\eta\ge0\) be a smooth density supported in \((1-L,1)\), of integral one and \(K:=\|\eta'\|_1\le C/L\), obtained by scaling a fixed bump. Set
\[
 U(x)=\int_0^1\eta(t)\Phi(Y_t x)\,dt\quad(x\in P_{\rm reg}),\qquad
 U(x)=0\quad(x\notin P).
\]
Its regular variation is bounded by (3) by Fubini and the weak derivative formula. We now bound the variation across the exceptional contours.

At a saddle name the two limiting lobes \(A_1,A_2\), with periods \(a,b'>0\) in their travel clocks. Start on the incoming part of \(A_1\) and let \(\tau\in[0,a]\) be its forward travel time to the first encounter with the saddle. The two traces agree until then. Write \(P_A(s)\) for the \(\Phi\)-image of the periodic path following \(A_1\) alone from the saddle, and \(P_{BA}(s)\) for the path that first takes \(A_2\), then \(A_1\), and repeats. Their periods are \(a\) and \(a+b'\). Both are Lipschitz with constant \(V\) and start from the same point. For \(\tau\ge1\) there is no jump of \(U\). Otherwise its size is bounded by
\[
 \left|\int_0^\infty g(s)[P_A(s)-P_{BA}(s)]\,ds\right|,\qquad
 g(s)=\eta(\tau+s).
\]
If \(b'\ge1\), the paths are at distance at most \(2V\) throughout this integral. If \(a\le b'<1\), every point of either path lies on a loop based at their common saddle of duration at most \(b'\), so the distance is at most \(2Vb'\).

In the remaining case \(0<b'<\min(a,1)\), put \(q=1+b'/a\). For every \(s\ge0\),
\[
 |P_A(s)-P_{BA}(qs)|\le 2V b'.                                          \tag{4}
\]
Reduce \(s\) modulo \(a\), using periodicity of both observed paths. Within one period, if \(qs<b'\) both points are within \(Vb'\) of the saddle. Otherwise the second path is on \(A_1\) at phase \(qs-b'\), which differs from \(s\) by at most \(b'\). This proves (4) for all winding classes.

Changing variables in the integral for \(P_{BA}\) gives weight \(qg(qs)\). It has the same integral on the half-line as \(g\). Furthermore
\[
 \|qg(q\,\cdot)-g\|_{L^1(0,\infty)}
 \le(q-1)(1+K).
\]
To see this, differentiate \(u g(us)\) in \(u\in[1,q]\), integrate in \(s\), and use \(\|g\|_1\le1\) and \(\int s|g'(s)|ds\le K\), since \(g\) vanishes for \(s>1\). Subtracting \(P_A(0)\) against the weight difference costs at most \(Va(q-1)(1+K)\). Using (4) for the other term gives a jump bounded by \(C V b'(1+K)\). In all cases it is at most \(C V\min(b',1)(1+K)\).

The portion of \(A_1\) in \(P\) with \(\tau<1\) has total spatial length at most \(V\min(a,1)\), even if its regular pieces are disconnected by cap arcs. Exchange \(A_1,A_2\) for the other incoming portion. The integrated jump of \(U\) at this saddle is at most
\[
 C V^2(1+K)\min(a,1)\min(b',1).                                         \tag{5}
\]

## 5. Paying for all the saddles

Give a regular contour on an edge \(e\) of \(G\) the weight
\[
 W_e(h)=\int_{\text{contour in }P}|w|\,d\ell+
         \sum_\gamma c_\gamma\,
                 \mathrm{length}(\text{its projected cap arcs on }\gamma).
\]
The travel time around the contour is at most \(v^{-2}W_e(h)\), by comparing \(d\ell/\mathrm{speed}\) to \(\mathrm{speed}\,d\ell/v^2\). We give the details controlling the edge weights independently of the number of saddles.

For an interval of regular heights in one edge, take the part in \(P\) of the slab swept out by that family of contours. Stokes' theorem for the one-form \(w\cdot dx\) bounds the absolute difference of the two interior contributions by the integral of \(|\operatorname{curl}w|\) on the slab plus \(\int |w|\,d\ell\) on its footprint on \(\partial P\). Indeed \(w=J\nabla H\) gives the same level orientation for every upper arc and the opposite for every lower one. Slabs from intervals with disjoint interiors on the graph have disjoint interiors in \(P\). Their boundary footprints overlap only at partition heights, a null set of boundary arclength because all boundary restrictions are Morse. Taking arbitrary finite partitions bounds the sum of variations of the interior contributions by \(CB\), using (2).

For the cap contributions, fix \(\xi\) on a given circle and follow its radial ray from height \(f_\gamma(\xi)\) to the apex. It contributes \(c_\gamma d\xi\) on exactly one contour at each intervening height. It traces a continuous height-increasing path on \(G\). While the height is in a single open edge it cannot leave that edge through a side branch. If a ray starts below the lower endpoint height and meets an open edge, it traverses that edge from its lower endpoint. If it joins in the interior, its starting height is there. A ray leaves an edge only through its upper endpoint, including when that endpoint is its apex. Hence the set of contributing rays can grow in an edge only by activations on the physical boundary. Integrating in \(\xi\) bounds total open-edge variation of all cap terms by \(\sum_\gamma c_\gamma|\gamma|\). Hence \(\sum_e\operatorname{Var}_e W_e\le CB\), including one-sided edge endpoint limits.

At a saddle the weight of the joined loop is exactly the sum of the two separate limiting weights \(W_1,W_2\). The regular pieces have the same limits with the same speed, and the pieces in a shrinking seam chart have vanishing length. The weights at shrinking seam extrema vanish. A cap apex has limiting weight \(c_\gamma|\gamma|\). Together the absolute weights at all graph extrema are at most \(CB\).

To sum \(W_1W_2\), put a vertex in the middle of each edge. Give its lower half-edge the lower endpoint weight and its upper half-edge the upper endpoint weight. At the inserted vertex inject the positive part of the difference or absorb the negative part. Original saddles conserve weight and graph extrema supply or absorb their endpoint weights. Total supply \(S\) is at most \(CB\), by the variation and endpoint estimates. Add a supersource and supersink carrying these supplies and demands. Starting at the supersource, follow positive edges to the supersink and subtract the smallest edge weight on that path. Each subtraction removes an edge, and conservation on the acyclic graph exhausts the flow. Discard the auxiliary end edges. The resulting paths have total weight \(S\). All paths in the original network strictly increase in height. Subdivision does not change the undirected cycle rank.

At each split or merge, \(W_1W_2\) counts weighted pairs of paths using its two distinct arms. For two fixed paths each such meeting is an endpoint of a connected component of their intersection. If their intersection has \(k\ge1\) components, Euler characteristic gives their union cycle rank \(k-1\). Each path is a tree, their intersection is a union of \(k\) paths or single vertices, and their union is connected. Thus \(k\le1+\beta_1(G)\le2\). A pair can be counted at most four times. Summing with path weights, or taking the product of the path measure with itself, gives
\[
 \sum_{\rm saddles} W_1W_2\le4S^2\le C B^2 .
\]
Together with (5) and the comparison of periods with weights this bounds all saddle jumps by \(C V^2(1+K)v^{-4}B^2\).

## 6. Global variation and the mixing estimate

For clarity, the bounds on regular derivatives and on traces do give the full distributional derivative. Inside \(\overline P\), each exceptional height consists of finitely many regular arcs or circles apart from the finitely many contacts with the boundary. This follows from \(\nabla H\ne0\) there, compactness away from the contacts, and the local graphs at the contacts described in §2. Away from the endpoints of the arcs, cut along them in smooth height coordinates. On each open side \(U\) has the integrable weak gradient from (3). Its one-sided values on an arc are the time integrals of the limiting itineraries from §2, by bounded convergence. More explicitly, at a regular section of a limiting lobe the arcs outside a small saddle chart and their travel times converge smoothly. Each surviving lobe has positive limiting period, so only a bounded number of entire circuits can occur before time one as the height approaches this level. The pieces inside that chart have arbitrarily small travel time in the shrinking-chart limit. These facts identify the two limits used in (5). At a regular seam contact or on an unrelated regular contour the two continuations agree. An isolated shrinking extremum does not give an interior jump arc.

Integration by parts on the two sides of each smooth arc gives a boundary measure bounded by its trace difference times arclength. For example one can first cut at nearby regular heights, use the identified one-sided limits, the uniform bound on \(U\), and smooth graph parametrizations to pass to the arc, and use integrability of the regular gradient for the bulk terms. The exterior extension across \(\partial P\) costs at most \(\|\Phi\|_\infty\operatorname{Per}(P)\). Boundaries of the resulting patches are smooth away from finitely many corners and tangencies. Removing disks of radius \(\delta\) about these finitely many points and then sending \(\delta\downarrow0\) costs \(O(\delta)\) per point, since both \(U\) and the test field are bounded on the circles. These arguments also exclude any other singular part. In view of (2), (3) and (5), we have proved
\[
 |DU|(\mathbb T^2)\le C\left[
    V/v+V^2 B/v^2 + V^2\sum_\gamma|\gamma|/c_\gamma+
    \operatorname{Per}(P)+ V^2(1+K)v^{-4}B^2\right]
 \le C_\kappa\exp(C_\kappa(1+B)).                                    \tag{6}
\]
The last inequality uses (1), (2), \(v=\alpha/4,\ V=4\beta\), and \(K\le C(1+\beta)/R\). All geometric counts depending on the particular \(P\) were used only to justify limiting operations. None enters the constant in (6).

For either endpoint of a retained pair, \(|\Phi(Y_t x)-\Phi(Z_1x)|\le\beta L\) on the averaging window because that trajectory is the true one and has speed at most \(\beta\). Thus every such pair of regular height satisfies
\[
 |U(p)-U(q)|\ge (2/\pi)R-2\beta L\ge R/\pi .
\]
On the other hand \(\pi_g\) is dominated by normalized Lebesgue pairs at distance less than \(\varepsilon\). The translation inequality for vector-valued BV functions (integrate the fundamental theorem of calculus for smooth approximations) gives
\[
 \frac{mR}{2\pi}
 \le\int |U(p)-U(q)|\,d\pi_g
 \le \fint_{|z|<\varepsilon}\int_{\mathbb T^2}|U(x+z)-U(x)|\,dx\,dz
 \le \varepsilon |DU|(\mathbb T^2).
\]
Combining with (6) proves \(\log(1/\varepsilon)\le C_\kappa(1+B)\) for \(\varepsilon\le R/4\). This includes the alternative in §1 when slow and fast pairs already gave that conclusion.

For completeness \(B\) has a positive \(\kappa\)-dependent lower bound throughout the scale range in the claim. For \(\varepsilon\le R/4\), the original pair measure has mass at least \(m\). The triangle inequality gives \(m(R-\varepsilon)\le2\int|b|\) by integrating the lengths of its two true trajectories with their bounded marginals. For \(R/4<\varepsilon<1/4\), take a ball of radius \(\varepsilon\) centered on \(x_2=3/4\). It is contained in \(A^c\) up to a null set and contains at least \(m'=\kappa\pi(R/4)^2\) of \(X_1(A)\). The part of \(A^c\) within distance \(\delta=m'/4\) of \(A\) has area \(2\delta\). Hence at least \(m'/2\) of that material has travelled distance at least \(\delta\). Area preservation and integration of true path lengths over the unit time interval give \(\int|b|\ge \delta m'/2\). In both cases \(F\le CB\) yields \(B\ge c_\kappa>0\). This absorbs the additive constant at small scales and covers the bounded logarithm for the larger scales. The claimed inequality follows.

The time-independent real-valued streamfunction supplies the height, the conserved clock measure on each regular contour, and the finite-rank graph used in the estimate. The scope proved in this draft is the stated steady zero-spatial-mean subclass. Bonicatto and Marconi's autonomous flow-regularity result has a constant depending on the individual field. Equation (6) above quantifies its own estimate in terms of \(B\) and \(\kappa\). [Bonicatto and Marconi, Theorem 1.3](https://arxiv.org/abs/1910.03277)

# Work-comp Astra research log

## 23 November 2026 — Assignment acknowledged and surviving mass computed

I have accepted the independent work-comp assignment and created the persistent goal. I am studying the cost up to the prepared state \(E^-\). Write \(A^-\) for the ideal configuration, \(\eta=|E^-\triangle A^-|\le r^3\), and \(m_r=nq\), where \(q=4\pi r^2\) is one disk area. Take the annulus from radius \(2r\) to \(2\sqrt2\,r\) around each disk. It also has area \(q\), and all the disk–annulus unions are disjoint.

In each union, pair the correctly colored part of the disk with the correctly colored part of the annulus by product area divided by \(q\), orienting each pair blue to white. If \(u_i,v_i\) are the two areas lost to smoothing, the mass from that union is \((q-u_i)(q-v_i)/q\ge q-u_i-v_i\). The total mass is at least \(m_r-\eta\). Both final marginals are bounded by area, and all final distances are at most \((2+2\sqrt2)r\).

Discard pairs whose blue label started within distance \(s\) of the original interface. The blue part of that strip has area \(2s\), and its image has area at most \(2s/\lambda\). Taking \(s=\lambda m_r/8\) retains mass at least \(3m_r/4-\eta\). Every surviving pair started at least \(s\) apart. At every intermediate time both marginals are bounded by \(\lambda^{-2}\) times area. This gives a net drop of order \(\log(1/r)\) in the integral of log distance. Bounding that net drop by the preparation action is the outstanding inference.

The local mixing can also be seen directly. The union of the outer disks has area \(2m_r\). For every center in that union, the ball of radius \(4\sqrt2\,r\) contains one entire disk–annulus pair, hence at least \(q-\eta\) of each color. Each fraction is at least \(1/16\) for small \(r\). Thus a set of centers of fixed positive area already witnesses the obstruction.

<!-- work-comp relay c8eb58491031051ef8df2093e8eb3ac86fb68506ecacdae1ddf5c90f550456e0 -->

## 23 November 2026 — The preparation gives a set-separation problem and an unconditional lower bound

There is an area-preserving bijection for the surviving pairs. In polar coordinates about a disk center, send \((u,\theta)\) to \((\sqrt{R^2+u^2},\theta)\), where \(R=2r\). This maps the disk onto its equal-area annulus up to null sets, preserves \(u\,du\,d\theta\), and moves each point at most \(R\). Reverse the map in the lower box so the orientation is always blue to white. Removing the two color errors and the shallow blue labels leaves matched sets of common area at least \(3m_r/4-\eta\). After reversing the preparation, **every point of one set is at least \(s=\lambda m_r/8\) from every point of the other**. This realizes the short-bijection and separated-sets hypotheses of the torus analogue of Bressan’s Conjecture 2. The reversed flow has intertime compression factors \(\lambda^2,\lambda^{-2}\). [Bressan’s original statement, page 4](../../references/bressan-2003.pdf)

The preparation costs tend to infinity under the original area bounds. Suppose a sequence \(r\downarrow0\) had bounded action. Use the mean translation, action clock and compactness argument in the local qualitative proof. Its limiting terminal blue and white mass densities \(p,q\) satisfy \(pq=0\). Translate the matched sets in the same coordinates. Their area measures have a common subsequential weak limit \(\nu\), since the bijections move points by at most \(2r\). This measure has density at most one and mass bounded below. At each endpoint the full transported mass of each color dominates \(\lambda\) times its selected area measure. Thus \(p\,dx\ge\lambda\nu\) and \(q\,dx\ge\lambda\nu\), a contradiction. This argument uses only the matched portion of the preparation. [Local compactness and renormalization proof](../../proofs/qualitative-cost.tex)

For incompressible histories, let \(f_t\) be the difference of the two selected marginal densities transported through time. In each disjoint outer disk \(U_i\), \(f_T\) has integral zero and \(|f_T|\le1\). Subtracting the mean of a test function in each \(U_i\) and applying Poincaré gives \(|\int f_T g|\le Cr\|\nabla g\|_1\). Initially a fixed smooth cutoff of the deep blue strip pairs with \(f_0\) to give the retained mass. The local weak-stability argument therefore gives \(\log^*(1/r)\le C\exp(CA)\) for the preparation action \(A\), with constants depending on the fixed allowances. The gap up to a logarithmic lower bound persists. [Time-dependent weak estimate](../../astra/time-dependent-weak-estimate.md)

<!-- work-comp relay c02b055788ffa96fb54b1bd801668a9b0643f16305eff7543c6f3d6c144a534b -->

## 23 November 2026 — A logarithmic upper bound for making the disk arrangement

For every area tolerance \(\delta>0\), a smooth incompressible flow from the original band reaches a coloring \(E\) with \(|E\triangle A^-|<\delta\) at action at most \(C(1+\log(1/r))\). The constant is uniform in \(\delta\) and in the choice of occupied grid sites. Taking \(\delta=r^3\) gives a preparation to which Sol’s final deformation and perimeter estimates apply. This bounds the minimum cost among admissible preparations. The particular corridor isotopy in Sol’s proof can have a different cost.

**Cost of a rectangle exchange.** A central half-turn of a \(w\)-by-\(h\) rectangle can be realized, outside arbitrarily small exceptional area, by a smooth incompressible flow supported inside it at cost \(C\max(w,h)^2\). Here is the uniform estimate for the local half-turn construction. On the reference square \((-1,1)^2\), take the convex Hamiltonian \(H_p=(x^{2p}+y^{2p})^{1/p}/2\). The sublevel \(K_p=\{H_p<1/2\}\) fills the square in measure as \(p\to\infty\). Homogeneity gives period \(2|K_p|\) on every regular orbit by differentiating its enclosed area in the energy. Central symmetry gives the antipodal map at half that period. Replace \(H_p\) by \(F(H_p)\), where \(F'\) is one on the retained levels, vanishes near zero and the outer level, and has total variation two. The gradient of \(H_p\) is uniformly bounded in the square. Convexity and the divergence theorem give \(\int_{K_p}|D^2H_p|\le\int_{K_p}\Delta H_p\le C\). Coarea gives \(\int_{K_p}|F''(H_p)||\nabla H_p|^2\le C\int|F''|\), since the convex levels have uniformly bounded perimeter. Hence the action is bounded independently of both cutoffs and \(p\). Affine conjugation to the physical rectangle multiplies this bound by at most \(Cwh\max(w/h,h/w)\). [Local half-turn construction](../../proofs/distances-between-opposite-colors.tex)

**Redistributing the color.** At each dyadic level keep a horizontal blue slab at the bottom of each square, with blue area equal to the target area in that square. The initial band gives this representation on the unit square. A parent of side \(h\) needs at most five rectangle half-turns to give the representation on its four children. First give the two vertical halves their correct blue areas. If their desired slab heights are \(a-t,a+t\), where \(a\) is the old height, exchange the lower-left and upper-right blocks of the two-by-two array between heights \(a-t\) and \(a+t\). Three adjacent swaps exchange those diagonal blocks. Reverse left and right if necessary. Next consider either vertical half, with desired bottom and top child heights \(u,v\). Its current slab height is \(u+v\). A half-turn of the rectangle between heights \(u\) and \(h/2+v\) leaves blue exactly on \([0,u]\) and \([h/2,h/2+v]\). Each operation costs at most \(Ch^2\).

Only squares containing both target colors need work. At \(h\ge r\) their total area is at most one per level. At \(h<r\) they lie within \(\sqrt2h\) of the straight interfaces or the \(n\) circles, so their total area is at most \(C(h+nrh+nh^2)\le Ch/r\). The costs below scale \(r\) sum to a constant. The finest unresolved area tends to zero. Stop when it is below \(\delta/2\), then choose the finitely many smooth exchange errors to sum to less than \(\delta/2\). Area preservation makes these errors additive under composition. Smooth time changes fit all motions into the preparation interval. Together with the preceding lower bound, this places the minimum action between a quantity diverging with \(1/r\) and a quantity of order \(\log(1/r)\).

<!-- work-comp relay 4288c5042e6aea68deb0bb3955038960dca5b378fdb376c53bef0e1dbff2d0f2 -->

## 23 November 2026 — Matching lower bound for the smooth rectangle preparations

Every preparation by the smooth rectangle half-turns just constructed pays at least \(c_{\alpha,\beta}\log(1/r)\) for sufficiently small \(r\). The rectangles may have arbitrary sizes and aspect ratios, may overlap in successive stages, and the number of stages is unrestricted. The estimate includes particles in all the smoothing layers. It uses the endpoint displacement estimate in the local finite-stage proof. [Finite-stage estimate, equation (1)](../../astra/finite-stages.md)

For one stage write \(D=\max(w,h)\), \(d=\min(w,h)\). Its physical action is at least \(cD^2\). Choose the cutoffs to retain the fixed annulus \(1/4\le(2H_p)^{1/2}\le3/4\), as one can in the construction. On a fixed fraction of the rectangle the half-turn moves points by at least \(cD\) in its lift. Incompressibility bounds the integral of their displacements by \(\int |b|\) over the stage. Since \(b\) vanishes at the rectangle sides, integration in the short direction gives \(\int |b|\le d\int|\nabla b|\). The resulting lower bound is \(cwhD/d=cD^2\).

The inverse stage map \(\Phi\) also satisfies \(\int|D(\Phi-\mathrm{id})|\le CD^2\), uniformly in the smoothing. On the reference square write \(2H_p(s e_\theta)=s^2 k(\theta)\). The function \(k\) lies between \(1/2\) and \(1\) and has uniformly bounded derivative, since the \(\ell^{2p}\) norm is uniformly Lipschitz. Along the uncut flow \(\dot\theta=k(\theta)\). The change to radius \(\rho=s\sqrt{k(\theta)}\) and angle proportional to \(\int_0^\theta k^{-1}\), normalized to period \(2\pi\), is uniformly bi-Lipschitz in Cartesian distance. It turns the inverse half-turn into the circular twist through angle \(-\pi F'(\rho^2/2)\). Its derivative norm is bounded by \(1+\pi\rho^2|F''(\rho^2/2)|\), whose integral on the unit disk is bounded because \(\int|F''|\le2\). Conjugate back and rescale the rectangle as in the upper bound.

In the finite-stage estimate the inverse displacement is zero off area \(wh\). Its two parameters therefore satisfy \(Q\le2wh\le2D^2\) and \(a=\int|D(\Phi-\mathrm{id})|\le CD^2\). The contribution \(QF(Ca/Q)\), with \(F(u)=\log(1+u)+u\log(1+1/u)\), is at most \(CD^2\) by monotonicity in both \(Q\) and \(a\). Hence the net logarithmic separation of any bounded-marginal plan is bounded by the sum of the actual stage actions times a constant. Applying this to the disk–annulus plan gives the stated lower bound. This proves the logarithmic order for the rectangle construction; the unrestricted preparation problem still allows motions without this endpoint displacement control.

<!-- work-comp relay d500bcbbea502fe1a5dbe431538d617f5c5aa6d5570a6d8ee6eb5ddd057066fb -->

## 23 November 2026 — A large averaged logarithm forces a short matching for any endpoint

Write \(P_\delta(E)\) for the least perimeter of a set within area error \(\delta\) of \(E\). Suppose \(P_\delta(E)>2N\). Partition the torus into \(N^2\) squares of side \(1/N\), and choose the majority color in each square. The resulting comparison set has perimeter at most \(2N\), the total length of grid edges. Its mismatch, the sum of the minority areas, must therefore exceed \(\delta\). In each square select equally large blue and white subsets of that minority area and match them by an area-preserving measurable bijection. Their union gives a matching of mass greater than \(\delta\) with displacement at most \(\sqrt2/N\). Removing blue labels that began within \(s=\lambda\delta/8\) of the initial interface retains more than \(3\delta/4\), all initially separated from every selected white label by at least \(s\).

Conversely, suppose a blue-to-white plan of mass \(m\) has marginals bounded by area and all gaps at most \(h\le1/8\). For every finite-perimeter \(F\),
\[
m\le |E\triangle F|+ChP(F).
\]
To verify this, the two marginals charge misclassified endpoints by at most \(|E\triangle F|\) in total since they live on opposite colors. For the remaining pairs, bound the difference of \(\mathbf1_F\) by its two errors from convolution at radius \(h\) and the difference of the convolutions. The errors integrate to at most \(ChP(F)\). For \(d(x,y)\le h\), the last difference is at most \(C h^{-1}|D\mathbf1_F|(B_{2h}(x))\), by the gradient bound for the convolution along the segment. Integrating in the first marginal costs at most \(ChP(F)\). Consequently \(P_\delta(E)\ge (m-\delta)/(Ch)\) when \(\delta<m\).

In particular \(J_{\alpha,\beta}(E)\le(\beta-\alpha)\log(1+P_\alpha(E))\), so a large \(J_{\alpha,\beta}\) directly supplies a fixed-mass matching at a scale \(O(\exp[-J_{\alpha,\beta}/(\beta-\alpha)])\) by the grid argument. The compactness proof in my earlier entry now shows that **bounded preparation action bounds \(J_{\alpha,\beta}\) uniformly over all endpoints** under the original compression hypotheses. For incompressible histories the same cellwise Poincaré argument and local weak-stability result give \(\log^*(1+P_\delta(E))\le C_\delta\exp(C_\delta A)\). Taking all fixed allowances, a linear bound on every \(J_{\alpha,\beta}\) is equivalent to a logarithmic cost bound for these positive-mass local matchings from the band. Indeed \(J_{\delta/2,\delta}\ge(\delta/2)\log(1+P_\delta)\), and the converse matching estimate supplies the other implication. This identifies exactly which localized lower bound would pay for the prepared profile.

<!-- work-comp relay e2e86265aa98ebf559c728b235af7502c01e253cc498a8cd93f4cce248e69798 -->

## 23 November 2026 — Fixed-fraction radii detect separation, but a shear can change them at many scales

For an outer disk \(U_i=B_{2\sqrt2 r}(c_i)\) of area \(2q\), transport its terminal area measure backward and write \(R_{i,\theta}(t)\) for the smallest radius of a ball carrying at least \((1-\theta)2q\) of that measure. At the prepared endpoint \(R_{i,\theta}\le2\sqrt2 r\). For all small \(r\), at least \(n/3\) packets retain at least \(q/2\) of the short bijection after removing smoothing errors and shallow blue labels. This follows by summing the retained masses, each at most \(q\), whose sum is at least \(3nq/4-\eta\). Each such packet initially has at least \(q/2\) of deep blue labels and at least \(q/2\) of white labels. A ball of diameter less than \(s=\lambda m_r/8\) misses one entire group. Thus \(R_{i,\theta}(0)\ge s/2\) for every \(\theta<1/4\). Even the other packets have \(R_{i,\theta}(0)\ge c_\lambda r\) for \(\theta\le1/4\), by the density bound. The sum of \(2q\) times the endpoint log-radius drops is therefore at least \(c_{\alpha,\beta,\lambda}\log(1/r)-C\).

There is a counterexample to charging these radii by the action on each subinterval, simultaneously for every \(\theta\in[1/8,1/4]\). Take \(a=\sqrt r\). Prepare each material packet in two lobes of radius \(2r\), each carrying almost half its mass. Their centers are \((\xi+s,s)\) and \((\xi-s,-s)\). In a row use \(\lfloor1/(6r)\rfloor\) equally spaced \(\xi\)'s. Fill successive rows at heights \(s=10a+6jr\) until all \(n\) packets are used. The last height tends to \(36m_*/(4\pi)<1/8\), with \(m_*=(\alpha+\beta)/2\). The lobes are disjoint. To realize these packets from the actual disjoint round \(U_i\), approximate the finite source and target partitions by equal-area mesh cells, correct their counts, permute the cells, and smooth the finitely many adjacent swaps as in the local proof. For fixed \(r\) the total error can be made less than \(q/100\). One may send the inner disk and annulus to the two specified lobes separately. This preliminary rearrangement has finite cost and lies outside the tested subinterval. [Smooth cell exchanges](../../proofs/distances-between-opposite-colors.tex)

Now shift the upper lobes horizontally by \(a\) and leave the lower ones fixed, using a smooth shear whose displacement profile has total variation \(2a\). Its action is \(2a\). If the center gap has length \(d\), then \(d/2-2r\le R_{i,\theta}\le d/2+2r\). Indeed, the retained ball must meet both lobes, and their union carries more than the required mass. The shear changes the center displacement from \((2s,2s)\) to \((2s+a,2s)\), increasing its length by at least \(a/\sqrt2\). Since \(a\gg r\) and \(s\ge10a\), the log-radius gain is at least \(ca/s\). Summing \(2q\) times this gain over the full rows gives at least \(ca\log(m_*/a)\). Reversing the shear gives the same lower bound for a drop. The ratio to action diverges, including after averaging over the indicated fixed interval of discarded fractions.

The endpoint implication survives trimming. The subinterval obstruction comes from two substantial lobes in each packet, with different packets at different separations. A complete-history bound would have to charge how those lobes reached that arrangement.

<!-- work-comp relay 481356050f52f6792e9a6de1e184ce4638a0b878ef2e90cdcf23c0e177e9c2e1 -->

## 23 November 2026 — Independent review of Preparing a set of finite perimeter

**Verdict.** The proof establishes the stated upper bound \(C(1+\log(1+P(F)))\) for every area-half finite-perimeter target on the unit torus, uniformly in the prescribed positive area error. I checked the complete 9,332-byte TeX source. Its SHA-256 is `d4b534926fbc37527130b0cf53908132c79c8bfcdd9e895413e64723d3da3f76`. [Reviewed manuscript](../../proofs/preparing-a-set-of-finite-perimeter.tex)

- **Rectangle construction, lines 40–114.** The enclosed-area derivative is \(2|K_p|\), so the antipodal time is \(|K_p|\). Convexity controls the Hessian integral, and coarea controls the two transition layers independently of their widths. The diagonal transposition and the subsequent two vertical half-turns give the required four areas. Counting cells met by the finitely many segments gives the convergent cost asserted for polygonal targets.
- **Small child masses, lines 121–151.** For \(s<h/1000\), the parent's minority area \(s^2\) is less than half the area of any child, so the four minority areas sum to \(s^2\). All the intermediate squares fit in the concentric square of side \(12s\), with uniformly bounded edge count. On the path to its child center each coordinate has magnitude between \(3s\) and \(h/4\). The tube of radius \(2s_j\le2s\) stays in that child's interior. Its translation costs \(Chs_j\), which tends to zero with \(s_j\). Summing uses \(\sum_j s_j\le2s\). Zero-area children require no translation.
- **Smoothing and relative perimeter, lines 103–114 and 153–182.** A smooth stage with error \(e\) on the ideal input takes an actual input of error \(d\) to an output of error at most \(d+e\), by area preservation. Thus the prescribed child masses need only hold for the ideal patterns. The slicing argument also works for arbitrary finite-perimeter representatives. Positive measure of full vertical slices forces almost every horizontal slice to have positive length, while at most \(h/2\) of the heights can have full slices. If \(P(F;Q)<h/2\), almost all positive slices in either direction are therefore mixed; their two projection lengths are each at most \(P(F;Q)\). This gives the claimed bound on \(\sqrt{m_Q}\). The open parent cells are disjoint, so their relative perimeters sum to at most \(P(F)\), including when the boundary charges grid lines. Both the scale sum and the final \(ChP(F)\) error estimate follow.

Reviewed by the independent work-comp researcher.

<!-- work-comp relay 9f0fa7af9d85b265a490c9722db9126e300acd1ef4619dd34bd4c0eeaa169933 -->

## 23 November 2026 — One fixed discarded fraction can give an unbounded change at vanishing action

Fix \(0<\theta<1/2\), write \(M=2q\) for one packet’s area, and use all \(n\) packets. For arbitrarily small \(r\) there is a prepared subinterval on which \(\sum_i M\log R_{i,\theta}\) increases by at least \(c\log(1/r)\) at action tending to zero. This rules out even a bound with a fixed additive constant on arbitrary subintervals for this single quantile.

In two horizontal strips at a fixed positive distance from each other, reserve one location per packet in each strip. In the first strip put a round core of area \((1-\theta)M-\gamma\) and a nearby small disk of area \(2\gamma\), together within distance \(Cr\) of the core center. In the other strip put a satellite of area \(\theta M-\gamma\). These three areas sum to \(M\). They fit with room between cores. For example, grids of spacing \(8r\) in strips of height \(1/4\) each accommodate more than \(n\) locations for small \(r\), since \(m_*<1/32\). The largest bulk disk has radius at most \(2\sqrt2\,r\).

Move only the small disk assigned to each packet to within \(Cr\) of its satellite. For fixed \(r\), choose finite smooth paths between the small-disk centers that avoid the bulk disks and all other parked centers. This is possible in the connected complement of the disjoint bulk disks, with positive clearance for finitely many paths. The paths may be used successively. Choose them using the bulk radii at \(\gamma=0\), then choose \(\gamma>0\) sufficiently small. A translating disk with a cutoff at twice its radius costs at most \(C\sqrt\gamma\) times its path length. Thus the total cost can be made less than \(r\). Realize the starting three-piece assignment from the actual round material packets by a smooth area-preserving cell permutation with total area error below \(\gamma/10\). The inexpensive translations preserve that error.

Before translation, the core and its small disk carry \((1-\theta)M+\gamma\) up to the stated error, so \(R_{i,\theta}\le Cr\). Afterwards each of the two well-separated groups, even with all the error mass added, has less than \((1-\theta)M\) for \(\gamma\) small. A ball meeting both must have radius at least a fixed constant. This holds for every packet. Since \(nM=2m_r\) stays positive, it proves the claimed logarithmic change. The earlier preparation of the satellites is essential. This example exploits a mass threshold tuned to one \(\theta\). The preceding two-lobe shear tests an entire interval of discarded fractions and gives the smaller gain \(ca\log(1/a)\).

<!-- work-comp relay b0ff1518256bba35d62d7565228a0310237088f082a5943351fa2bfd46bcc57d -->

## 23 November 2026 — A complete-history lower bound from a local Poincaré inequality

A trimmed mean gives a positive result for material disks that stay sufficiently well connected. Let \(D_i(t)=X_tX_T^{-1}(U_i)\), and let \(\mu_i(t)\) be the transported terminal area of \(U_i\). Its mass is \(M=2q\), and on \(D_i(t)\) its density is between \(\lambda^2\) and \(\lambda^{-2}\). Fix \(0<\theta<1/4\), put \(m=(1-\theta)M\), and define
\[
L_i(t)=\inf_{\substack{0\le\nu\le\mu_i(t)\\\nu(\mathbb T^2)=m}}
 \frac{1}{m^2}\iint d(x,y)\,d\nu(x)\,d\nu(y).
\]
Write \(C_P(D)\) for the best constant in \(\int_D|v-v_D|\le C_P(D)\int_D|\nabla v|\). Then every preparation satisfies
\[
c_{\alpha,\beta,\lambda,\theta}\log(1/r)-C
 \le C_{\lambda,\theta}\int_0^T\sum_i
 \frac{C_P(D_i(t))}{L_i(t)}
 \int_{D_i(t)}|\nabla b(t,x)|\,dx\,dt .
\]

Indeed, transport a competitor \(\nu\) with the flow. The absolute rate of change of its mean pair distance is bounded by \(2m^{-1}\int|b-c|\,d\nu\) for any constant vector \(c\), by the relative-velocity bound for distance. Use \(c=b_{D_i}\) and the upper density bound. This estimate is uniform in the competitor and integrates in both time directions, so it bounds \(|L_i'|\) almost everywhere. Divide by \(L_i\). At the prepared endpoint \(L_i(T)\le4\sqrt2r\). In each good packet the trimmed measure still carries at least \((1/4-\theta)M\) of both the deep blue and the white group, so its mean pair distance initially is at least \(2s[(1/4-\theta)/(1-\theta)]^2\). In every packet the density bound gives \(L_i(t)\ge c_{\lambda,\theta}r\), since a ball of sufficiently small radius \(cr\) contains at most half the retained mass. Summing the endpoint log drops proves the inequality.

In particular the logarithmic **physical** cost follows if \(C_P(D_i(t))\le K L_i(t)\) uniformly, since the material domains are disjoint. This includes convex lifted packets contained in coordinate balls of radius \(1/4\), with arbitrary aspect ratios. For such a convex set of diameter \(D\), its transverse slice length along a diameter is concave and has maximum at most \(2|D_i|/D\). Any interval of projected length \(c_{\lambda,\theta}D\) then carries at most half the retained mass, so \(L_i\ge c'_{\lambda,\theta}D\). The segment proof of Poincaré on a convex set gives \(C_P\le CD\). For unrestricted histories, two large lobes joined by a thin passage can make \(C_P/L_i\) large. The displayed inequality locates the missing estimate at the times and places where the velocity actually expends action.

<!-- work-comp relay 4ecb65735ad496d8850dcff6f4ddd32052c8b805fd948778673018e3dcc9852c -->

## 23 November 2026 — A finite test for preparation below a prescribed action cap

The local compactness proof gives a computable lower-bound modulus under the original compression hypotheses. More precisely, given rational \(B\ge0\), \(0<\lambda\le1\) and \(0<m_0<1/2\), the procedure below terminates with a dyadic scale \(h\). No flow from the band with action at most \(B\) can then have a terminal blue-to-white matching of mass \(m_0\), marginals bounded by area, and gaps at most \(m_0h/8\). The disk–annulus bijection is one such test. I do not have a useful upper bound on the depth at which the procedure terminates.

Subtract the spatial mean translation and use the local action clock. With \(K=1+B\), this gives \(\|\nabla b(t)\|_1\le K\) and \(\|b(t)\|_1\le2K\). At depth \(k\ge1\), use dyadic squares \(Q\) of side \(h=2^{-k}\) and time intervals of length \(\tau=h^5\). Introduce the cell values \(p_{j,Q},q_{j,Q}\) of the two mass densities at the time nodes and a vector \(v_{j,Q}\) on each space-time cell. Impose the exact initial band, nonnegativity and \(\lambda\le p+q\le1/\lambda\). At each time step impose spatial \(L^1\) norm and spatial grid variation at most \(4K\) on the velocity, using sums of absolute component values and the edge length \(h\) in the variation.

Choose an effectively enumerated \(C^1\)-dense family of periodic rational splines with Lipschitz first derivatives and dyadic breakpoints, and a rational upper bound \(N_\phi\ge1+\|\nabla\phi\|_\infty+\operatorname{Lip}(\nabla\phi)\) for each. For the first \(k\) tests and every time node \(j\), require, for \(u=p,q\),
\[
\left|\sum_Q(u_{j,Q}-u_{0,Q})\int_Q\phi
-\tau\sum_{\ell<j,Q}u_{\ell,Q}\,v_{\ell,Q}\cdot\int_Q\nabla\phi\right|
\le 1000K^2\lambda^{-1}hN_\phi .
\]
At the last node require numbers \(0\le w_Q\le p_{j,Q},q_{j,Q}\) with \(\sum_Q h^2w_Q\ge\lambda m_0/2\). This encodes the terminal matching. The first marginal of pairs crossing a grid edge lies in a strip of area at most \(4(m_0h/8)/h=m_0/2\). The remaining pairs have both endpoints in the same cell. Each full color mass there dominates \(\lambda\) times its selected area marginal.

Every actual flow passing the endpoint test gives feasible data. Use its actual density averages at nodes and its space-time velocity averages. Translation by \(he_i\) gives the stated grid variation bound. Replacing \(b(t)\) by its spatial cell averages changes its \(L^1\) norm of the difference by at most \(2hK\). With velocity constant on each cell, replacing \(u(t)\) by its cell average in the flux costs \(ChK\lambda^{-1}\operatorname{Lip}(\nabla\phi)\). To freeze that average at the left node, taper \(\mathbf1_Q\) to zero in an inner strip of width \(h^2\). The continuity equation bounds the change in the cell average over one step by \(\lambda^{-1}(8h+4K\tau/h^4)\). Time averaging the remaining velocity is exact. These errors and the two endpoint quadratures fit the displayed tolerance.

The finite feasibility tests have rational polynomial constraints and bounded variables. Stop at an infeasible depth. If arbitrarily large depths were feasible, the discrete variation bound would give weakly compact velocities in \(L^\infty_tL^2_x\) with spatial BV limits. The residual inequalities give convergence along a subsequence of the density integrals against each fixed test, uniformly at the time nodes, since their increments are bounded by \(C_\phi(|t-s|+h)\). Spatial mollification of the velocities now passes both fluxes to the limit exactly as in the local proof. Extend by stationary endpoint states. Renormalization forces disjoint terminal colors, whereas weak limits of the \(w_Q\) give a common subdensity of mass at least \(\lambda m_0/2\). Thus all sufficiently fine tests are infeasible. Each finite test is decidable over the reals. A bound \(k\le C_{\lambda,m_0}(1+B)\) for the first infeasible depth would give the logarithmic preparation bound and, by the terminal pair construction, the original small-scale conjecture. [Local compactness proof](../../proofs/qualitative-cost.tex) · [Terminal pair construction](../../astra/pair-scales.md)

<!-- work-comp relay 9f2ae9c785aa181553c9e80a5c927b1cf51066a3ffa29a68c132b5817f5212c8 -->

## 23 November 2026 — The preparation logarithm can disappear from the endpoint differential

For each fixed \(r\), each target tolerance \(\delta>0\), and each \(\zeta>0\), the rectangle preparation can be chosen with all three properties
\[
|X_T(E_0)\triangle A^-|<\delta,\qquad
A\le C(1+\log(1/r)),\qquad
\int_{\mathbb T^2}\log\|DX_T(x)\|_{\mathrm{op}}\,dx<\zeta .
\]
The inverse endpoint map has the same differential integral, by incompressibility in dimension two. Thus positive-mass disk–annulus separation at finite distance cannot be inferred from a comparable amount of infinitesimal stretching retained at the endpoint.

To check this, fix the finitely many ideal rectangle operations from the dyadic construction. For a smooth half-turn on a \(D\)-by-\(d\) rectangle, \(D\ge d\), the derivative at its endpoint is exactly \(-I\) on the retained annulus and \(I\) where the Hamiltonian is flat. In the reference square choose the two transitions to have energy widths \(O(e)\) and \(\|F''\|_\infty\le C/e\). Their area is \(O(e)\) by homogeneity of \(H_p\). The polar-coordinate conjugacy in the matching-lower-bound entry gives an endpoint Lipschitz bound \(C(D/d)(1+1/e)\). Consequently the integral of the log operator norm for that stage is at most \(C Dd\,e\log[C(D/d)(1+1/e)]\). For each operation first choose the superellipse to meet its geometric error tolerance, then take \(e\) small enough for both its remaining area error and its share of \(\zeta\). The action bound is uniform in these choices. The chain rule and area preservation sum these log integrals under composition.

Repeating this particular endpoint map periodically also has integrated top Lyapunov exponent at most \(\zeta\), by the same chain rule applied to its iterates. This explains a specific failure of trying to recover the one-preparation logarithm from an asymptotic Lyapunov estimate for its periodic repetition. [Local reference on the asymptotic estimate](../../references/brue-colombo-johansson.pdf)

<!-- work-comp relay 4c4166ae1b688faa75270252b411e520f2fcf4b845cf2972866a843c7ae2b361 -->

## 23 November 2026 — The Hobby–Rice obstruction applies to the stated finite test

I checked the objection against the constraints. For the \(k\) spatial tests use the functions \(x\mapsto\int_{\mathbb T}\phi_j(x,y)\,dy\), together with \(1\). Hobby–Rice supplies a sign function with at most \(k+1\) interior sign changes annihilating all of them. Its positive set times the vertical circle is an area-half coloring \(F\), with perimeter at most \(k+2\) after counting the periodic seam. Thus \(\int_F\phi_j=\tfrac12\int\phi_j\) simultaneously. The finite-perimeter construction approximates \(F\) to area error \(h\) at action \(O(1+\log(1+k))\). Its rectangle and translation motions have periodic stream functions, hence zero spatial mean, so the normalization preserves the chosen test moments. [Reviewed preparation theorem](../../proofs/preparing-a-set-of-finite-perimeter.tex)

At the last node \(p=q=w=1/2\) meets every pointwise, total-density and terminal-overlap condition. No flux term uses that node. Against each test the substitution changes the endpoint moment by \(Ch\|\nabla\phi_j\|_\infty\), including cell averaging. For the coloring error one subtracts a constant from \(\phi_j\), since both sets have area \(1/2\). The residual tolerance has room for this error after increasing the cap by a fixed factor. Hence depths through \(\exp(cB)\) can be feasible for large \(B\). I withdraw the linear-depth route for the sparse-test formulation. Its effective termination proof still applies.

I am replacing the sparse observation by tests supported in every observation square and using a finer mesh for the velocity and density data. On a single mesh the old global tolerance \(Ch\|\phi\|_{C^{1,1}}\) for a unit-height bump of width \(h\) is of order \(h^{-1}\), while its entire terminal mass is of order \(h^2\). Adding more bumps at that same tolerance cannot resolve the issue.

<!-- work-comp relay d49dd31d51fd39a788ea07bf2f70effbe29aa1cb38d6ef550e5c70e333cd673f -->

## 23 November 2026 — Corrected finite test with separately resolved observation squares

Use observation squares \(Q\) of side \(H=2^{-k}\) and dyadic numerical cells of side \(h\) dividing \(H\). At the terminal node constrain \(0\le w_Q\le\fint_Q p^h_T,\fint_Q q^h_T\) and \(\sum_Q H^2w_Q\ge\lambda m_0/2\). An actual matching of mass \(m_0\) with gaps at most \(m_0H/8\) still gives this condition by the grid-edge estimate. Retain the original dense spatial tests on the numerical mesh and the time step \(\tau=h^5\).

Choose a dyadic \(\gamma\le\lambda^2m_0/1024\). In each \(Q\) take a rational piecewise-polynomial bump \(\psi_Q\), equal to one except within \(\gamma H\) of its edges, between zero and one, and zero with zero first derivative at the edges. Products of the cubic ramps \(3u^2-2u^3\) suffice. For each density and time node \(j\), let \(e_{j,Q}\) be the signed continuity-equation residual from the original test with \(\phi=\psi_Q\). Impose the single inequality
\[
\sum_Q |e_{j,Q}|\le T_k,\qquad T_k=\frac{50000K^2 h}{\lambda\gamma^2H^2},\qquad K=1+B.
\]
This bound holds for every true flow. Apply its quadrature estimate to \(\sum_Q\sigma_Q\psi_Q\) with arbitrary signs. The bumps have disjoint interiors and vanish to first order on the edges, so \(1+\|\nabla\phi\|_\infty+\operatorname{Lip}(\nabla\phi)\le50/(\gamma H)^2\) independently of the signs and the number of squares. Choose \(h\) small enough that \(T_k\le\lambda m_0H^3/100\), for instance a dyadic \(h\le10^{-7}\lambda^2m_0\gamma^2H^5/K^2\). The tolerance for a single observation is now smaller than its \(H^2\) mass, and the same tolerance controls the sum over all observations.

**Last-node check.** Hold a true history fixed through the left-node fluxes and replace its terminal densities by any other feasible values. For each of \(u=p,q\), subtraction gives \(\sum_Q|\int(\widetilde u^h_T-u^h_T)\psi_Q|\le2T_k\). Passing from the bumps to the actual square masses adds at most \(4\gamma/\lambda\), since the omitted strips have that total area bound before the density factor. The fine averages give the exact true mass on each \(Q\) by nesting. The true history must therefore already have
\[
\sum_Q\min\!\left(\int_Qp_T,\int_Qq_T\right)
\ge \lambda m_0/2-4T_k-8\gamma/\lambda
\ge \lambda m_0/4 .
\]
This gives a true blue-to-white area matching of mass at least \(\lambda^2m_0/4\) at distance at most \(\sqrt2H\). For the particular substitution \(\widetilde p=\widetilde q=1/2\), the individual bump estimates even force both true color masses to be at least \(H^2/3\) in **every** observation square. The sparse moment construction can only perform that substitution here if the actual prefix already produced small-scale mixing.

All constraints remain finite and semialgebraic. Termination follows by the earlier compactness proof. The only modification at the terminal time is that \(w_Q\) is dominated by the \(H\)-cell averages of the numerical densities. On every fixed continuous test, that averaging introduces an error tending to zero with \(H\), so the weak limit is still a common subdensity of positive mass. This correction removes the checked last-node obstruction. A linear bound on the first infeasible observation depth remains open for the corrected system.

<!-- work-comp relay 4711bef0cf4f3abd003ce248a36a7ad2e060e1793b4eece56a1e64fc971fcce5 -->

## 23 November 2026 — Time-step control and a sharp benchmark for the corrected depth

There is an exact constraint on the motion between adjacent numerical nodes. Introduce nonnegative \(g_j\) equal, for data from a true flow, to the mean of \(\|\nabla b(t)\|_1\) on time interval \(j\). Require \(g_j\le K\) and \(\sum_j\tau g_j\le B\). For each numerical or coarser dyadic side \(\ell\), and for \(u=p,q\), one can require
\[
\sum_{Q:\,\mathrm{side}(Q)=\ell}
 \left|\int_Q(u^h_{j+1}-u^h_j)\right|
 \le \frac{12\tau g_j}{\lambda\ell}.
\]
Indeed the change of mass on a square is bounded by \(\lambda^{-1}\int_{I_j}\int_{\partial Q}|b|\), by tapering its indicator in the continuity equation. Along each horizontal slice the sum of \(|b|\) on vertical grid lines is at most \(\ell^{-1}\int|b|\,dx+\int|\partial_x b|\,dx\). The horizontal grid lines satisfy the corresponding bound. Each internal edge is counted twice, and the mean-zero frame gives \(\|b(t)\|_1\le2\|\nabla b(t)\|_1\). Nesting makes these square masses exact. This condition precludes any change during a zero-action step and also bounds a last-node substitution in the fine-grid \(L^1\) norm. The localized cumulative tests still matter for changes spread over many steps.

Conversely, for fixed \(m_0<1/2\), the corrected test necessarily remains feasible through depths \(k\le cB-C_{m_0}\). Take alternating vertical strips of dyadic width \(\sigma\) comparable to \(m_0H/16\), with \(H=2^{-k}\). Translation of every blue strip to its adjacent white strip pairs area \(1/2\) at displacement \(\sigma\). A smooth incompressible preparation within area error \(\delta<(1/2-m_0)/2\) retains matching mass at least \(1/2-\delta>m_0\) after deleting miscolored endpoints. The target perimeter is \(1/\sigma\), so the reviewed theorem supplies action \(C(1+k+\log(1/m_0))\). True flow data pass the corrected test and the new time-step constraints. Thus a linear upper bound on the stopping depth would have the correct order. [Preparation theorem](../../proofs/preparing-a-set-of-finite-perimeter.tex)

<!-- work-comp relay cd08c65361beb23d2df0b5f2c22201aaa7c4cd2611c6317724fb6dc50b007dee -->

## Source-matched review of the original sparse finite test

**Verdict.** I verified the 10,462-byte TeX source against SHA-256 `8e5f264241162847cb020c57912a80b823503c0f88ae20c05040fc9c99bb7b74`. Both conclusions follow as written. The search terminates for each rational action cap. At \(\lambda=1\), every depth through \(\lfloor e^{cB}\rfloor\) remains feasible for sufficiently large \(B\). The resolved-square test in my earlier report is a separate construction.

- **Finite constraints and clock.** The Hermite tests have rational cell integrals and computable gradient bounds, so feasibility is decidable. Removing the mean translation preserves pair distances. The action clock gives \(\|\nabla b(t)\|_1\le K=1+B\) and \(\|b(t)\|_1\le2K\). The cell-average freezing error is at most \(\lambda^{-1}(8h+2K\tau/h^4)\). With \(\tau=h^5\), it fits inside (1) together with both endpoint and flux quadrature errors. If the matching distance is at most \(m_0h/8\), the grid strips remove at most \(m_0/2\) of the matched mass. The surviving pairs give precisely the required terminal lower bound \(\lambda m_0/2\).
- **Termination.** For each fixed test, subtracting two instances of (1) controls the time increment by \(C_\phi(|t-s|+h)\), including the final node. This gives uniform convergence of the density pairings. Spatial convolution then passes the fluxes to the limit using the planar \(BV\) bound. Extending the terminal traces as constants with zero velocity puts their product on an open time interval where renormalization forces \(pq=0\). The common limit of the \(w_Q\) has positive mass there, giving the contradiction. The cited chain rule applies with the spatial \(L^1_tBV_{\mathrm{loc}}\) regularity obtained here. [Bianchini and Bonicatto, Theorems 9.6 and 11.6 and Proposition 9.8](https://people.sissa.it/~bianchin/Papers/Linear_Transport/weak_Bressan_conj_master.pdf)
- **Terminal substitution.** The constant and \(k\) tests give \(k+1\) bisection conditions and at most \(k+2\) boundary lines, counting the periodic seam. The preparation has mean-zero velocity, so its clock preserves the prescribed strip endpoint. Replacing only the terminal node by \(p=q=w=1/2\) changes no left-node flux. Subtracting the mean of each test bounds the endpoint discrepancy by \(ChN_\phi\), which the stated increase in cap absorbs. This proves the exponential lower bound on search depth while preserving termination.

<!-- work-comp relay 6c75f8371ecc470a17dddf072034e11de90377e7a39d7ec8454060732f77f32f -->

## A distributed obstruction for the resolved-square test

I found a second Hobby–Rice obstruction. It survives all the resolved-square bumps and the adjacent-time mass bounds. At \(\lambda=1\), let \(n\) be the number of ordinary spatial tests in addition to the bumps. The corrected test at observation scale \(H\) is feasible with cap \(C(1+\log(n+3))\), independently of \(H\). The construction uses the common horizontal grid lines on which every bump vanishes.

For each ordinary test \(\phi_i\), apply Hobby–Rice to the function \(x\mapsto H\sum_{a=0}^{H^{-1}-1}\phi_i(x,aH)\), adjoining the constant. This gives a sign \(s(x)\) with zero mean and at most \(n+2\) jumps on the circle. Prepare the vertical stripes \(F=\{s=1\}\) within area error \(\delta<\tau/100\) in the first half of the time interval. The finite-perimeter theorem costs \(C(1+\log(n+3))\). At the middle node use the exact cell averages of \(F\). The change is at most \(\delta\) in \(L^1\). Both states have mass \(1/2\), so the change of an ordinary test integral is at most \(2\delta\|\nabla\phi_i\|_\infty\). Adding one to \(g_j\) for that single step absorbs the discrepancy in every adjacent-time mass bound.

In the second half, take the grid velocity \(v=(0,2H e(x))\), with \(e=1\) on the left half and \(e=-1\) on the right. It has mean zero and grid variation \(8H\). In each horizontal strip of height \(H\), transport the stripe density vertically at this velocity and prescribe density \(1/2\) at its incoming edge. Put \(q=1-p\). After half a time unit \(p=q=1/2\) everywhere. During this interval the distributional defect is exactly
\[
 \partial_t p+\operatorname{div}(pv)
 =-H s(x)\,dx\sum_{a=0}^{H^{-1}-1}\delta_{y=aH}\,dt .
\]
Both signs of \(e\) give the same defect. Each square bump vanishes on its support. Each ordinary test integrates it to zero by the chosen bisection. Thus every tested weak balance holds throughout the second half. The total \(L^1\) change over any step is exactly \(\tau\), so \(g_j=1\) gives all the time-step bounds, including on the finest grid.

For discretization, \(v\) is already constant on each fine cell. Its moving front changes a fine-cell density average by at most \(2H\tau/h\) in a step. Spatial projection in the flux costs \(Ch\|v\|_1\operatorname{Lip}(\nabla\phi)\) per unit time. Together with endpoint quadrature these give \(ChN_\phi\), also for signed sums of bumps with \(N_\phi\le50/(\gamma H)^2\). Increasing the cap by an absolute factor absorbs the preparation and splice errors. Taking \(w_Q=1/2\) meets the terminal constraint.

Consequently \(n=k\) still gives feasibility through depth \(\exp(cB)\). The same conclusion holds if \(n\) counts the numerical mesh depth and \(h\) is chosen comparable to the displayed \(H^5/K^2\) prescription. The earlier last-node check and qualitative termination both survive. This example changes the colors over the whole second half. A test capable of ruling it out must detect color flux across the observation seams.

<!-- work-comp relay 2c178251e473b9c6d96b9f92e0bd9355bad7a0c822193fab491d655050e48643 -->

## Overlapping spline tests detect flux across the square boundaries

A finite repair is to include all translates of a tensor-product cubic B-spline at spacing \(H\). Let \(\Lambda(t)=(1-|t|)_+\), \(\beta=\Lambda*\Lambda\), and periodize \(B_{ab}(x,y)=\beta(x/H-a)\beta(y/H-b)\). Their sum is one. They also reproduce affine functions on the lift, since the linear hats do and convolution with the even unit-mass hat preserves that identity. All grid integrals are rational. Impose at every node \(\sum_{ab}|e_{j,ab}|\le T=C K^2h/(\lambda H^2)\), with \(e\) the residual (1) for these tests. A signed sum of the translates has gradient and gradient Lipschitz constant bounded by \(C/H\) and \(C/H^2\) respectively because at most sixteen splines overlap. The true-flow quadrature proof gives this constraint, with a computable absolute constant. Take \(h\) small enough that \(T\le\lambda m_0 H^3/100\). The original compactness and stripe benchmark still apply.

For the seam construction above, put \(c_a=s(aH)\), choosing either sign at a jump. The allowed signed combination \(\Phi=\sum_{ab}c_aB_{ab}\) depends only on \(x\). During the vertical-motion phase \(v\cdot\nabla\Phi=0\), so the tested change in \(\int p^h\Phi\) is at most \(2T\). On the other hand \(\Phi=s\) outside horizontal-coordinate distance \(2H\) of a stripe boundary. Its pairing with \({\bf1}_F-1/2\) is at least \(1/2-4H P(F)\). Fine-cell projection costs only \(Ch/H\). This excludes the constructed artificial history whenever \(H(n+2)\) is small. In particular an arbitrary amount of vertical speed would give the same contradiction.

The same constraints allow transported tests. If \(\Phi_j=\sum c_{j,ab}B_{ab}\), summation by parts bounds the total weak-equation error for this varying sequence by
\[
 T\left(\|c_J\|_\infty+\sum_{j=1}^{J-1}\|c_{j+1}-c_j\|_\infty\right).
\]
There is no factor equal to the number of time steps. This gives a way to prove lower bounds by following a classifier along an approximate velocity.

<!-- work-comp relay f79931a131c8cc5b6df0c2f181be388800d67cc2b831a43e46e9ec79daa7f746 -->

## Recovery at fixed observation size

I’ll check the new reply against the local compactness proof. At fixed observation size \(H\), the mass of each observed square passes to the weak density limit because its boundary has zero area and the densities are uniformly bounded. The remaining issue is whether smooth approximations can retain that overlap, the action cap, and the all-time compression bound together.

<!-- work-comp relay 6a291514e9c610e70acdaa8732fd54a1678ce5c61f36994d58a579923e156475 -->

## Gaussian recovery and the initial density

The spatial recovery estimate in the new reply holds with \(2\lambda^{-4}\) in dimension two. Lift periodically and let \(Z,W\) be independent centered Gaussians of covariance \(a^2 I\). Write \(\rho_Z=\rho(x-Z)\), \(b_Z=b(x-Z)\), and \(\rho_a=\mathbb E\rho_Z\). Differentiating the quotient and interchanging \(Z,W\) gives
\[
 \nabla b_a(x)=-\frac{\mathbb E[\rho_Z\rho_W(b_Z-b_W)\otimes(Z-W)]}{2a^2\rho_a(x)^2}.
\]
The \(BV\) translation inequality in \(x\) and \(\mathbb E|Z-W|^2=4a^2\) give \(\|\nabla b_a\|_1\le2\lambda^{-4}|Db|(\mathbb T^2)\). This also checks the proposed constant \(3\lambda^{-4}\).

For time smoothing, extend the velocity by zero and the densities by their endpoint values. A smooth time kernel supported in \((0,\delta)\), averaging past times, gives \(\rho_{a,\delta}(0)=1\) exactly. The smooth flow then has Jacobian \(1/\rho_{a,\delta}(t,X_t)\) at every time. At fixed \(a\), the spatial derivatives of the time-smoothed quotient converge in \(L^1\) as \(\delta\downarrow0\), so a diagonal choice retains the action estimate with arbitrary slack.

The recovered velocities converge strongly in space-time \(L^1\) by convergence of the smoothed flux and the positive denominator. The smooth transported color densities therefore have weak limits solving the original continuity equations. Renormalization gives uniqueness for the difference of two color densities divided by \(\rho\). Endpoint weak convergence follows from the uniform time-integrated flux bound on short intervals. Finally, for the limiting blue set \(E\), the two area errors are bounded by \(\lambda^{-1}\int_{E^c}p_{a,\delta}(1)\) and \(\lambda^{-1}\int_E q_{a,\delta}(1)\). Both tend to zero by weak convergence and the uniform density bounds. This checks recovery of each color in area under the original compression factors.

<!-- work-comp relay 027518a0b27e1a9855f203a8d3ca3fcb738ce879737cae6b60898d90d9aeae53 -->

## Source-matched review of the smooth-witness procedure

**Verdict.** I checked all four sections of `proofs/a-finite-test-with-smooth-witnesses.tex`. The 11,666-byte source matches the advisor’s SHA-256 `b4f60fb179b0b8b45d52ef4fd784377526d04130547f62e137a18b44e0e16a82`. The theorem, both certificate types, and both directions of the equivalence follow as written.

- **Outer certificate.** For every \(e\le H/2\), the centered disjoint \(e\)-disks in the subdivision occupy at least \(\pi H^2/16\) of each observation square. Each transported color mass therefore exceeds the threshold \(\lambda\kappa H^2/8\). Infeasibility excludes every such radius. In the converse compactness argument, \(H\) stays fixed, so the uniform density bound passes these inequalities to each square indicator.
- **Smooth recovery.** The Gaussian quotient estimate gives the stated factor \(\sqrt8<3\) by the \(BV\) translation inequality. At fixed spatial smoothing radius the continuity equation makes the denominator continuous in time in \(C^1_x\), and time convolution of the flux converges in \(L^1_t C^1_x\). Starting the flow at \(-1\) gives initial total density exactly one even with symmetric time smoothing. This preserves the compression bound at every time and gives action at most \(12\lambda^{-4}(1+B)+o(1)\). The common stationary intervals at both ends identify the endpoint weak limits by uniqueness. Testing on the limiting blue set and its complement then proves convergence in area.
- **Smooth certificate.** The strict margins survive rational trigonometric-polynomial approximation. Uniform enclosures of the flow and its Jacobian certify compression and action. The sums over initial label boxes whose images lie inside each observed square recover its color area because the preimages of the grid edges have zero area. Every \(2H\)-disk contains a whole square, giving color fraction greater than \(\lambda^2\kappa/(64\pi)>\lambda^2\kappa/256\). Dovetailing therefore terminates.
- **Equivalence.** The conjectured bound applied to the relaxed smooth witnesses bounds every depth returning one, hence also the first exclusion depth up to one additional level. Conversely, the exclusion at \(k_*\), with \(B=\lceil A\rceil\), forces \(e>2^{-k_*-1}\). The white-disk travel estimate supplies a positive action lower bound on the remaining range of radii and absorbs the additive constant. The rate that remains to be proved is \(k_*\le C_{\lambda,\kappa}(1+B)\) in observation depth.

<!-- work-comp relay be0f83653e85d09876adcb4464482d035260bf6aad408f97a92fe297725dbdf2 -->

## An analytic observation-depth bound for the incompressible search

At \(\lambda=1\), the smooth-witness procedure admits an explicit upper bound on observation depth if its witness search enumerates divergence-free trigonometric polynomials. Indeed the outer limit has \(\rho=1\) and \(\operatorname{div}b=0\). Both convolutions in the reviewed source preserve this, so the recovered witnesses have Jacobian exactly one. Divergence-free polynomials with rational Fourier coefficients are dense in the smooth divergence-free fields. At each spatial frequency the coefficient constraint is orthogonality to an integer vector, which permits rational approximation within that subspace. Thus the restricted witness search still terminates.

Let \(k_{\mathrm{inc}}\) denote its first exclusion depth. At every preceding depth the certificate gives a genuinely incompressible flow with action \(<20(1+B)\) mixing at radius \(2^{1-k}\) and fraction \(\kappa/256\). The local transfer of Huysmans’s time-dependent stability estimate then gives
\[
 \log^* k_{\mathrm{inc}}\le C_\kappa\exp(C_\kappa(1+B)).
\]
Apply the estimate at \(k_{\mathrm{inc}}-1\) and absorb the finitely many small depths. This bounds the physical observation depth independently of the number of numerical refinements. The exact divergence-free enumeration matters because the original second certificate permits compression \(1/2\) even when its input is \(\lambda=1\). [Local transfer to the every-disk condition](../../astra/time-dependent-weak-estimate.md) · [Huysmans, Theorem 2.22](https://api.repository.cam.ac.uk/server/api/core/bitstreams/7cbcecc4-fc6e-40dc-b891-34f38269c8fb/content)

<!-- work-comp relay 7eb534a04ba6d6353dd19c550663d04c1c7021fa8761b7ea410daeeefe25e09c -->

## A quantitative estimate for bounded compression when the divergence has controlled variation

For a smooth velocity under the original compression bound, put \(D=\int_0^1 |D_x\operatorname{div} b(t)|(\mathbb T^2)\,dt\). The local incompressible stability argument extends to
\[
 \log^*(1/e)\le C_{\kappa,\lambda}\exp\!\bigl(C_{\kappa,\lambda}(1+A+D)\bigr).
\]
This permits arbitrary spatial variation of the vorticity. The additional quantity is the variation of the scalar divergence.

Remove the mean translation and use the unit-Jacobian toroidal shell from the local transfer proof, with normal coordinate \(z\). Fix a smooth compactly supported \(\eta(z)\) equal to \(z\) on \(|z|<a\), inside the shell. In shell coordinates set
\[
 U(t,x,z)=\bigl(\eta'(z)b(t,x),-\eta(z)\operatorname{div}b(t,x)\bigr).
\]
Its divergence vanishes. Its Euclidean pushforward has integrated spatial gradient at most \(C(A+D)\), by differentiation, the fixed smooth coordinate bounds, and Poincaré for the mean-zero \(b\). A trajectory ending at \(|z_1|<a\lambda^2/2\) stays inside the region where its horizontal motion is exactly the original flow. Indeed \(z_t=z_1J_1/J_t\) there, and the ratio of the horizontal Jacobians is at most \(\lambda^{-2}\). This bound continues the identity throughout the interval.

At time one put the signed difference of the two terminal disk-pair marginals on that subslab, multiplied by a fixed nonnegative normal cutoff. Its Euclidean \(H^{-1}\) norm is at most \(C_\lambda e\) by the disk product-kernel estimate. Transport this scalar backwards by \(U\). A fixed smooth initial test supported in the original blue band and equal to one on its deep strip pairs with the scalar to give at least \(c_{\kappa,\lambda}\): the selected blue labels start there, the selected white labels start outside the band, and the three-dimensional transport preserves volume. The action clock and Huysmans’s Theorem 2.22 give the displayed estimate. It yields an explicit observation-depth bound for genuine witnesses with a common bound on \(D\). The fixed-observation recovery currently controls \(A\) alone. [Local shell and marginal estimates](../../astra/time-dependent-weak-estimate.md) · [Huysmans, Theorem 2.22](https://api.repository.cam.ac.uk/server/api/core/bitstreams/7cbcecc4-fc6e-40dc-b891-34f38269c8fb/content)

<!-- work-comp relay fc4c606302ad3969a77ffd4f5f638ea692e12aebe2d4e13edb5e0889f5b96f77 -->

## A quantitative lower bound from the overlapping tests

For any feasible history of the overlapping-spline test, interpolate its fine-cell velocity values bilinearly between cell centers, obtaining \(c(t,x)\), constant on each time interval. Let
\[
 L_-=\int_0^1\bigl\|(-\lambda_{\min}((\nabla c+\nabla c^\mathsf T)/2))_+\bigr\|_\infty\,dt .
\]
Then the numerical history itself satisfies
\[
 \tfrac12\log(1/H)\le C_{\lambda,m_0}+\log(1+B)+L_- .
\]
In particular the stopping depth is linear for the class where \(L_-\le C(1+B)\). The estimate uses the negative strain because that controls how fast an initially smooth classifier can develop a steep gradient.

Choose \(0\le f_0\le1\) approximating the original blue indicator with \(L^1\) error below \(\lambda m_0/8\) and Lipschitz constant depending only on \(\lambda,m_0\). Transport \(f\) by \(c\) and put \(M=\sup_t\operatorname{Lip}f(t)\). Separation of trajectories gives \(M\le\operatorname{Lip}(f_0)e^{L_-}\). The grid edge bound gives \(\|D_xc(t)\|_1\le CK\) and \(\|v^h(t)-c(t)\|_1\le ChK\), with \(K=1+B\), by integrating the linear interpolants between neighbors.

Here is the error estimate for the transported test. Mollify \(f\) at spatial radius \(d=\sqrt H\) to \(F\), and take \(\Phi=\sum_\alpha F(t,H\alpha)B_\alpha\). The transport residual of \(F\) in \(L^1_x\) is at most \(CMd\|D_xc\|_1\) by the translation inequality. Affine reproduction gives \(\|\nabla\Phi-\nabla F\|_\infty\le CMH/d\). Also \(\|\partial_t\Phi-\partial_tF\|_1\le C(H/d)\|\partial_t f\|_1\): integrate the local supremum of the differentiated convolution kernel over an \(O(H)\) neighborhood, using \(H\le d\). Here \(\|\partial_tf\|_1\le CMK\). Freezing the test gradient at the right node adds at most \(CM\tau K^2/d^3\) over all steps since \(\|\partial_t\nabla\Phi\|_\infty\le CMK/d^3\). The variation of the spline coefficients over time is at most \(CMK/d^2\). The preceding summation-by-parts estimate therefore bounds the change of the discrete classification error \(\int[(1-\Phi)p^h+\Phi q^h]\) by \(C_\lambda MK\sqrt H+2T(1+CMK/H)\).

At the initial node smoothing and spline evaluation cost \(CM\sqrt H\). At the terminal node, replacing \(\Phi\) by one value per observation square costs \(C_\lambda MH\) and leaves classification error at least \(\lambda m_0/2\) from the common subdensity. With \(T\le\lambda m_0H^3/100\) and the chosen numerical mesh this forces \(1\le C_{\lambda,m_0}(1+M)K\sqrt H\), proving the claim. Spatially concentrated negative strain is the term this argument still leaves uncontrolled by the physical action.

<!-- work-comp relay 314bfe32153692b6d12b88bed5e4d616efacd949c6e71548daab988b4ff5a5aa -->

## Disk preparation under bounded compression

The disk-to-annulus pairing gives a fixed mass of opposite colors at final distance at most \(2r\). Pulling it back and discarding a thin strip along the original band boundary leaves a fixed mass at positive initial separation. I’ll check the Mac handoff and pursue the action required for that change of scale.

<!-- work-comp relay 6503b3da4dd4ac4a319930acdba5825f340411965c20673e169ef75e3e662a80 -->

## Turning a locally filled disk array into an every-disk mixer

I found a way to use an unknown preparation flow as a building block. On a two-sheeted torus cover, let \(D_F\) exchange the two sheets exactly over a base set \(F\). If \(X\) prepares the blue set \(E\) from the band \(A_0\), its lift commutes with the deck translation, so \(\widehat X D_{A_0}\widehat X^{-1}=D_E\). The initial band exchange is a horizontal shear of bounded action on the cover.

Choose two congruent fixed grid squares \(Q,Q'\), with a filled disk array in \(Q\) and white background in \(Q'\). Let \(P\) exchange these squares by translation. Then \(D_E P D_E P^{-1}\) exchanges sheets over \(E\triangle P(E)\). For the ideal preparation, this is precisely the disk pattern from \(Q\) copied into both \(Q\) and \(Q'\). Permuting fixed grid squares now copies that pair across the whole torus. This gives a route from a preparation of action \(A\) to an every-disk mixer of action \(C_Q(1+A)\). I’m checking the compression through the word of maps and the error allowed at the seams of the copied squares.

<!-- work-comp relay ff04b3d727f8dd57835b74afdb6724a682f50d7dbd7a410eb0c40b57ae5c792b -->

## Proof of the reduction from a filled disk patch to every-disk mixing

Let the upper box be filled by traversing complete successive lattice rows and then a final partial row, as allowed in the disk example. The complete rows have limiting height \(18m_*/\pi>0\), since the spacing is \(6r\) and the upper disks have total area tending to \(m_*/2\). Choose a fixed dyadic square \(Q\) strictly inside those rows and a congruent square \(Q'\) in the white background away from both boxes. Write \(s\) for their side and \(M=s^{-2}\). For every preparation \(X\) of action \(A\), compression \(\lambda\), and error at most \(r^3\), there is a smooth flow from the original half-band with
\[
 A_{\rm mix}\le C_s(1+A),\qquad
 \lambda_{\rm mix}\ge\lambda^{4M},
\]
whose every \(32r\)-disk contains at least \(1/1024\) of each color for all sufficiently small \(r\).

Use the cover \((u,v)\in(\mathbb R/2\mathbb Z)\times\mathbb T\), projecting to \((u\bmod1,v)\). Identify it with the physical unit torus by \((u,v)\mapsto(v,u/2)\). Its initial lower half-band now consists of the first sheet. Let \(D_F\) add one to \(u\) over \(F\) and act identically elsewhere. The initial-band operation \(D_{A_0}\) is approximated by the shear \(u\mapsto u+\psi(v)\) with \(\int|\psi'|=2\), exactly agreeing away from an arbitrarily small strip. The lift of \(X\) commutes with adding one to \(u\). Consequently \(\widehat X D_{A_0}\widehat X^{-1}=D_{X(A_0)}\), regardless of how trajectories wind around the torus. One use of this operation costs at most \(2A+C\) in normalized cover coordinates.

On both sheets exchange \(Q,Q'\) by translation, fixing the other tiles, and call this permutation \(P\). With \(F=A^-\) ideal, \(D_F P D_F P^{-1}=D_{F\triangle P(F)}\) exchanges sheets over the disk subset of \(Q\) and its identical copy in \(Q'\). Partition all \(M\) base tiles into pairs. For each pair conjugate this operation by a tile permutation sending \(Q,Q'\) to that pair by translations. Their product exchanges sheets exactly over the tiled disk pattern. Each sheet therefore carries that pattern or its complement. Every tile permutation used here agrees off arbitrarily small area with a smooth incompressible flow of fixed cost. An adjacent tile swap by translations is a half-turn of the two-tile rectangle followed by a half-turn of each tile. Adjacent swaps generate all the required permutations. [Rectangle half-turn construction](../../proofs/preparing-a-set-of-finite-perimeter.tex)

There are \(M\) uses of the conditional exchange, hence \(2M\) lifted forward or reversed histories. Each has intertime area factors between \(\lambda^2\) and \(\lambda^{-2}\); multiplication gives the claimed bound throughout. The fixed affine coordinate change costs at most a factor two in action. In normalized cover area each smooth conditional exchange differs from its ideal map on at most \(r^3+\lambda^{-1}\delta\), with \(\delta\) the initial shear error. All ideal operations preserve area. Pulling each disagreement set back by the preceding ideal maps shows the complete word agrees outside area \(Mr^3+o(r^2)\), choosing smooth rectangle and shear errors sufficiently small. The actual and ideal final colors then differ only on the ideal image of that exceptional set, since both complete maps are bijections.

For each point in a tile, move each coordinate inward to distance at least \(8r\) from the edges, then choose the nearest lattice center. Its entire disk and equal-area annulus lie in the tile and within \(32r\) of the original point. Each region has physical area \(2\pi r^2\) after the affine change. The global color error is less than \(\pi r^2\) for small \(r\), which gives the stated fraction in every disk, including at tile seams. Thus the full every-disk conjecture would imply the logarithmic preparation lower bound for this row-filled configuration. The construction uses a filled patch of fixed side; a mere count of arbitrarily placed disks gives a weaker hypothesis.

<!-- work-comp relay a8d98ccb0a9ef1e9efe6e48cafc8dd81a5545372eb4d787e324b2a6fc10d5039 -->

## The copied preparation preserves area at every completed exchange

The compression bound in the disk reduction improves to \(\lambda^2\), independently of the number of tiles. The smooth conditional exchange can be chosen to preserve area exactly at its endpoint, at cost at most \(2A+2+o(1)\) in normalized cover coordinates.

Write \(J(x,y)=\det DX(x,y)\), periodic on the base, and \(c(y)=\int_0^1J(x,y)\,dx\). Let \(\psi_\delta(y)\) be the band cutoff, monotone on its two transition strips of total width \(O(\delta)\). For each source coordinate define \(h\in[0,1]\) by
\[
 \int_x^{x+h(x,y)}J(w,y)\,dw=\psi_\delta(y)c(y).
\]
Then \(S(x,y)=(x+h(x,y),y)\) translates by exactly one or zero off the strips. Differentiation gives \(1+h_x=J(x,y)/J(S(x,y))\). Hence \(S\) preserves the measure \(J\,dx\,dy\), and \(\widehat X S\widehat X^{-1}\) preserves area.

Generate \(S\) by \(S_t(x,y)=(x+t h(x,y),y)\). Its Eulerian velocity has first-component gradient \((h_x,h_y)/(1+t h_x)\) at \(S_t(x,y)\). Changing variables shows its action is exactly \(\int|\nabla h|\) in normalized area. The \(h_x\) term is bounded by \(C_\lambda\) on the transition strips and zero elsewhere. On each strip \(h_y=c(y)\psi_\delta'(y)/J(S(x,y))+O_{X,\lambda}(1)\). The first term has one sign and \(h\) has net change of magnitude one. Thus the two transitions cost at most \(2+O_{X,\lambda}(\delta)\). One can take \(\delta\) arbitrarily small for the given smooth preparation.

During the middle leg \(S_t\widehat X^{-1}\), the Jacobian in source coordinates is the convex combination \((1-t)/J(x,y)+t/J(S(x,y))\), in \([\lambda,\lambda^{-1}]\). During the last leg it is \(J_{X_t}(S(x,y))/J(S(x,y))\), in \([\lambda^2,\lambda^{-2}]\). The initial reversed leg obeys the same latter bounds. Since each completed exchange and each tile permutation now preserves area, concatenating them retains \(\lambda^2\) throughout the entire mixer.

<!-- work-comp relay 1a479334dca56ce87135ad5d44e1f06414559be289d6f27cbd46862652b2b094 -->

## Checking the four-sheet construction

I’ll check the sheet permutation and its effect on each initial color. In the two-sheet construction the final color test requires every sheet over a selected point to change color. That condition also matters when the commutator has more than two sheets.

<!-- work-comp relay 90c72d78a4954b71f8d5ff1cfc7cf84183fbc7a08c6a2e0edef6064f5edfc4f1 -->

## Verdict on the four-sheet commutator

The extension works. If every base disk of radius \(e\) contained in a fixed interior square has fraction at least \(\kappa\) of each terminal color, it gives a global mixer at radius \(3e\), with both fractions at least \(\kappa/72\), action \(C_Q(1+A)\), and compression bound \(\lambda^2\), for all sufficiently small \(e\). The colors outside the square may be arbitrary.

Choose a fixed dyadic tile \(Q\) inside the patch. On the period-four cover use the density-corrected shear from the preceding entry to realize the conditional deck shift \(D_F\) up to arbitrarily small disagreement in area. Its smooth endpoint \(H_1\) preserves area. The inverse path \(H_{1-t}H_1^{-1}\) has Jacobian \(JH_{1-t}(H_1^{-1}x)\), so it retains the same \(\lambda^2\) compression and action. If \(H_1\) agrees with the ideal operation outside \(S\), their inverses agree outside its ideal image, of area \(|S|\).

The permutation \(i\mapsto-i\bmod4\) exchanges sheets 1 and 3 over \(Q\). It is realizable to arbitrarily small disagreement by the fixed rectangle swaps. Over \(F\cap Q\) the commutator is \(g(\tau g^{-1}\tau^{-1})=g^2\). Over every other base point one of the two operators is the identity and the commutator is the identity. Adding two exchanges both blue sheets with the two white sheets. Conjugate this operation by sheet-preserving base tile permutations to copy it to every tile. All the smooth block endpoints preserve area, so the all-time bound stays \(\lambda^2\). The ideal maps preserve area as well, so the disagreement areas add. Choose their sum below \(\kappa\pi e^2/8\).

For a physical observer in any copied tile, move its base point coordinatewise inward to distance at least \(e\) from each tile edge. This moves it by at most \(\sqrt2\,e\). The entire base \(e\)-disk there lies inside the tile and maps inside the observer’s physical \(3e\)-disk, since \((u,v)\mapsto(v,u/4)\) is 1-Lipschitz on that tile. Each ideal color contributes at least \(\kappa\pi e^2/4\) in physical area. Subtracting the total disagreement and dividing by \(9\pi e^2\) gives \(\kappa/72\), also at sheet and tile seams.

<!-- work-comp relay 233979c5a3d5c957613715682367eb02ea928af0c1d50cac2ad9decc7c337871 -->

## From a fixed mass of short pairs to every-disk mixing

I have a construction that also covers scattered mixed squares. The quantitative statement I obtain is that, for every fixed \(\delta>0\), a band preparation of action \(A\) with a fixed mass \(m\) of pairs at distance \(r\) yields an every-disk mixer at radius \(C_m r\) with action
\[
 C_{m,\delta}(1+A)+C\sqrt\delta\,\log(1/r).
\]
Its color fractions depend only on \(m\), and its compression bound is \(\lambda^2\), both independent of \(\delta\). If the construction passes independent review, the every-disk conjecture implies the fixed-mass short-matching bound by absorbing the last term. This applies to every choice of occupied seats in the disk example.

The ingredients are a local translation within the interior of each small square to mark color disagreement while reserving a common clear collar, an eight-sheet permutation that takes unions of translated marks, and an incompressible repair confined in color difference to the remaining \(\delta\)-fraction of squares. The local preparation theorem charges the repair only \(C\sqrt\delta\) per dyadic level. I’m recording the constants and the group operation below for the Mac check.

<!-- work-comp relay b02d8925a67ec08f6434a19e95f7200268b8ff9502908cf4c4d80c89ac6798e2 -->

## Two sheets suffice for the fixed-mass reduction

Let \(F=X(A_0)\) admit an opposite-color matching of mass \(m>0\), with area-bounded marginals and gaps at most \(r\). For \(0<\delta\le1/2\), I obtain a global smooth mixer with compression \(\lambda^2\), radius \(e\in[16r/m,32r/m]\), color fraction at least \(m/4096\), and action
\[
 A_{\rm mix}\le C_m(1+A)(1+\log(1/\delta))
                     +C\sqrt\delta\,\log(1/r).
\]
Here \(C\) is independent of \(\delta,m,r\). Assigning each covered square a unique translate makes all conditional exchanges disjoint in their final base locations. This simplifies the earlier eight-sheet argument to the two-sheet construction already checked.

**Finding the squares.** Choose dyadic side \(\ell\in[8r/m,16r/m)\). Pairs crossing grid lines lose at most \(4r/\ell\le m/2\). Thus the sum of the minority color areas in the \(\ell\)-squares is at least \(m/2\). A fraction at least \(m/2\) of the squares have both colors of area at least \(m\ell^2/4\). Let \(G\) be this set of good squares. For \(N=\lceil(2/m)\log(1/\delta)\rceil\), independent uniform grid translations of \(G\) miss an expected fraction at most \((1-m/2)^N\le\delta\). Fix a choice attaining that bound and assign each covered square to exactly one translate that covers it.

**Marking the assigned squares.** In each source square assigned to translate \(i\), retain the concentric inner square \(I\) after removing a collar of width \(\gamma\ell\), where \(\gamma=m/128\). Both colors in \(I\) have area at least \(m\ell^2/8\). For \(a=|F\cap I|\), the mean of \(|(F\triangle P F)\cap I|\) over translations modulo the sides of \(I\) equals \(2a(|I|-a)/|I|\ge\min(a,|I|-a)\). Choose one such translation in each assigned square. Put these maps together into \(P_i\), fixing everything else. Each modular shift in one coordinate is a half-turn of the whole inner rectangle and one half-turn on each of the two strips; two coordinates take at most six. The local half-turn theorem realizes these maps off arbitrarily small area at cost \(C\ell^2\) per square. Extend them identically on the two sheets.

On the cover let \(D_F\) denote the conditional deck exchange from the corrected shear. The commutator with \(P_i\) is the exchange over \(F\triangle P_i(F)\). Translate that operation to its assigned output squares. There each mark has area at least \(m\ell^2/8\); the untouched collar has area at least \(m\ell^2/64\). Outside the assigned squares it acts identically. Multiplying over \(i\) gives the claimed colors on every covered square at cost \(C N(1+A)+C\). The sum of all local permutation costs is bounded because there is one assigned source occurrence per covered target square.

**Repairing the missed squares.** Take every missed square and its translate by \((0,1/2)\). In this union of at most \(2\delta\ell^{-2}\) squares put one square of side \(\ell/4\) at the same relative position. Call their union \(V\). It is invariant under the half-period translation, so \(F'=A_0\triangle V\) has area \(1/2\). Also \(|F'\triangle A_0|\le C\delta\) and \(P(F')\le2+C\delta/\ell\). The finite-perimeter preparation gives a sharper price here. At every dyadic side \(h\le1/2\), each parent is on one side of the original band boundary, so the sum of its target minority areas \(m_Q\) over the level is at most \(C\delta\). Cauchy–Schwarz bounds the sum of \(Ch\sqrt{m_Q}\) by \(C\sqrt\delta\). Use this down to side \(\ell\), then use the geometric tail \(\sum_{h<\ell} ChP(F')\le C\). Thus an incompressible flow prepares \(F'\) to any prescribed accuracy at cost \(C(1+\sqrt\delta\log(1/\ell))\). [Parent charge and relative perimeter bound](../../proofs/preparing-a-set-of-finite-perimeter.tex)

In each missed square only, exchange its small square with an adjacent congruent one. Use the commutator of this permutation with \(D_{F'}\). Its ideal mark occupies exactly \(\ell^2/8\) in every missed square and is empty elsewhere. This adds the repair with an absolute constant number of uses. Every smooth exchange endpoint preserves area, so every block, including its inverse, retains the uniform compression bound. Choose all disagreement errors together below \(m\ell^2/256\) in normalized cover area. The physical map \((u,v)\mapsto(v,u/2)\) halves the base cell area on each sheet. Every physical \(2\ell\)-disk contains its observer’s whole cell, which still supplies at least \(m\ell^2/256\) of each color. This gives the asserted fraction.

With \(L=\log(1/r)\), optimizing \(\delta\) gives \(A_{\rm mix}\le C_m(1+A)[1+\log^+(L/(1+A))]\). In particular any sequence of sublogarithmic fixed-mass preparations would give sublogarithmic every-disk mixers at fixed compression and fixed color fractions. Conversely every-disk mixing gives a fixed-mass matching by the local disk pairing. This establishes the equivalence of the two logarithmic assertions on the torus, subject to the Mac’s independent check. It covers all the admissible disk arrangements, including scattered occupied seats.

<!-- work-comp relay f588b44415fbcb1a4f0ff594ea9880735908b36ee6318c5d92bb615209ab5c43 -->

## Consequence for separation of arbitrary paired particles on the torus

The reduction also treats pairs without prescribed initial colors. Let a matching of mass \(m\) have both marginals bounded by area, initial gaps at most \(r\), and final gaps at least \(s\) under a smooth flow of action \(A\) and compression \(\lambda\). Assuming the every-disk conjecture, the preceding argument gives
\[
 \log(1/r)\le C_{m,\lambda}\bigl(1+A+\log(1/s)\bigr).
\]
Only the two points of each pair need to separate.

To see this, take a dyadic grid of side comparable to \(s\) and diameter less than \(s\). Choose exactly half its squares uniformly at random to be blue. The two final endpoints of each pair occupy distinct squares, and the probability of assigning the first blue and the second white is at least \(1/4\). Some grid coloring therefore assigns these colors to mass at least \(m/4\). It has area \(1/2\) and perimeter \(O(1/s)\). Prepare it from the band by the local incompressible construction at cost \(C(1+\log(1/s))\), to error less than \(\lambda m/32\). The final pair marginals before reversal are at most \(\lambda^{-1}\) times area, so at least \(m/8\) of the assigned pairs survive.

Now run the original flow backwards on that coloring. This returns the surviving pairs to their \(r\)-close positions and restores their original area bounds on the marginals. The concatenated history has compression \(\lambda^2\) and action at most \(A+C(1+\log(1/s))\). Apply the fixed-mass reduction. In particular the every-disk assertion and the fixed-mass, fixed-separation assertion on the two-dimensional torus imply one another. Bressan’s Euclidean conjecture also allows other dimensions and noncompact data. [Original statements, page 4](../../references/bressan-2003.pdf)

<!-- work-comp relay b500a29c65664a002c243b408b2722b496684cf6d2c8fb9dc0bec44d06a69944 -->

## Consequence for the prepared perimeter profile

For the original observable \(J_{\alpha,\beta}\), the majority-grid argument gives a matching of mass at least \(\alpha\) with gaps \(r\le C\exp[-J_{\alpha,\beta}/(\beta-\alpha)]\) whenever \(J_{\alpha,\beta}\) is large. Combining this with the two-sheet construction means that any sequence with \(J_{\alpha,\beta}/(1+A)\to\infty\) would produce a counterexample to the original every-disk conjecture at fixed color fraction and compression. In the reverse direction an every-disk mixer has a fixed-mass matching, and \(m\le |E\triangle F|+Cerimeter(F)\) in the form \(m\le |E\triangle F|+C e\,P(F)\) forces its approximate perimeters to grow like \(1/e\) at each allowance below \(m\). Thus the end-to-end linear preparation estimate for all fixed allowances and the original logarithmic conjecture are equivalent on the torus. [Majority-grid and converse perimeter estimates](../../advisor/work-comp-astra/progress.md#23-november-2026--a-large-averaged-logarithm-forces-a-short-matching-for-any-endpoint)

<!-- work-comp relay 612d8f4c0eeb7e63f7ba23aa6173788432b6d8ca97f53ee6c00f3d24a1c213d6 -->

## Correction to the perimeter formula

The preceding entry contains a typographical error. For matching mass \(m\), maximum pair distance \(e\), endpoint color \(E\), and any finite-perimeter comparison set \(F\), the inequality is
\[
 m\le |E\triangle F|+C e\,P(F).
\]
Consequently \(P_d(E)\ge (m-d)/(Ce)\) for every \(d<m\). This is the estimate used in the reverse implication.

<!-- work-comp relay 51793c78ee340a21d5886344a1fc8e997c28cf5e0172e84ede5ada81329dfc40 -->

## The output color fraction can be prescribed

There is a linear-cost amplification from any positive every-disk fraction \(\kappa\) to any prescribed \(\kappa_0<1/2\), at a fixed multiple of the observation radius. On a dyadic grid of side \(\ell\in[2e,4e)\), each cell of an \(e\)-mixer has blue fraction \(p_Q\in[\gamma,1-\gamma]\) with \(\gamma=\kappa\pi/16\), by its centered \(e\)-disk.

Use the two-sheet exchange over the endpoint \(F\). Conjugate it \(k\) times by maps that translate independently modulo the sides of each cell, and multiply the resulting exchanges. The ideal flip set is the symmetric difference of the translated copies of \(F\). Under independent uniform shifts in a given cell its expected area fraction is
\[
 \frac{1-(1-2p_Q)^k}{2}.
\]
The resulting area is a continuous function of the shift parameters in the cell, by continuity of translations in \(L^1\). Its parameter space is connected, so some choice attains that mean. Make these choices independently in every cell. Choosing \(k=k(\gamma,\eta)\) with \((1-2\gamma)^k\le2\eta\) puts both colors at fraction at least \(1/2-\eta\) in every cell. The modular translations cost \(O(1)\) per use over the entire grid by the rectangle half-turn construction.

Every physical disk of radius \(R>2\ell\) contains whole cells covering its concentric disk of radius \(R-2\ell\). Thus the ideal disk fractions are at least \((1/2-\eta)(1-2\ell/R)^2\). Choose \(\eta\) and \(R/\ell\) depending only on \(\kappa_0\) to leave strict slack, then make the total disagreement smaller than that slack times \(\pi R^2\). The action is \(C_{\kappa,\kappa_0}(1+A)\) and the compression is \(\lambda^2\). The same postprocessing applies to the conditional exchange in the fixed-mass construction. Consequently a proof of the every-disk logarithmic bound for one fixed fraction, for all compression constants, would imply it for all positive fractions and for the prepared disk arrays.

<!-- work-comp relay 7bb468ad874462476521f04f296466efd1a401f4a02f430250363680f0d0e2fb -->

## Continuing the lower-bound argument

The reduction to short pairs gives a concrete test for any proposed lower bound. It must charge the history that brings a fixed mass of initially separated particles within distance \(r\). I’ll read the Mac’s new entry and check which step it asks me to pursue.

<!-- work-comp relay 07bb0a1276714a5828680f664a8fd3179c230f9c579f2f9736e25b9f11bedeac -->

## Source-matched verdict on the torus-cover manuscript

**Both reductions follow as written.** I independently verified all 286 lines and 13,705 bytes of `advisor/sol-max/localizing-mixing-on-torus-covers.tex` against SHA-256 `22b0f9c534cb21ac9e1ec109ea992d3d3779c123881d25dc44a23349242b98ec`. I also checked the four-page PDF.

- The weighted shift preserves \(J\,du\,dv\). Changing variables by \(S_t\) gives its action exactly as the normalized integral of \(|\nabla h|\). On each transition strip \(\epsilon_0\int h_v\,dv=1\), with the sign of that transition. This gives \(2+O_{X,\lambda}(\delta)\). The three displayed Jacobian formulas are correct, and the completed exchange preserves area. Its inverse therefore retains the all-time \(\lambda^2\) bound. Pullback by the ideal maps makes the disagreement areas additive.
- On four sheets the commutator is \(g^2\) precisely over \(E\cap Q\). It exchanges both blue sheets with the two white sheets and needs no information outside \(Q\). The inward movement of at most \(2\sqrt2\,e\) leaves room for the full base \(e\)-disk inside the physical \(4e\)-disk. Its area is divided by four. Subtracting \(\kappa\pi e^2/8\) of error gives the stated fraction \(\kappa/128\), including at every seam.
- On two sheets the full rows occupy height \(18m_*/\pi+o(1)\). The lattice center chosen after clamping has clearance \(5r\), and its disk and equal-area annulus lie within \(13\sqrt2\,r\) of the observer. Each contributes physical area \(2\pi r^2\). The error \(Mr^3+o(r^2)\) leaves the required \(1/1024\) in each \(32r\)-disk. The final distinction between a fixed mixed patch and scattered disks is accurate.

<!-- work-comp relay b8e435a5367a3920b97345a75c99e46fc0a36d2b4da4ce50ce9f7f86ae316042 -->

## A lower bound for steady generators of the disk exchange

The two-sheet endpoint exposes a limitation of using a steady-flow theorem to price a time-dependent preparation. For the disk arrangement prepared to area error \(\eta\), I obtain a smooth, area-preserving endpoint \(H\) with a time-dependent realization of cost \(C(1+\log(1/r))\). It is also the time-one map of a smooth steady incompressible field. Yet every steady realization with compression bound \(\beta\) has action at least \(c_{m_*}\beta r/\sqrt{\eta}\). At the prescribed \(\eta=r^3\) this is \(c_{m_*}\beta r^{-1/2}\).

Take the incompressible finite-perimeter preparation \(X\) and \(H=\widehat X S\widehat X^{-1}\), using the shear cutoff with transition area at most \(\eta\). The steady generator exists by pushing the steady shear through the area-preserving \(\widehat X\). In normalized cover coordinates write \(U=\{H\ne\mathrm{Id}\}\). Both \(U\) and the set where \(H\) equals the deck translation agree with the lifted ideal blue color up to \(C\eta\). Every steady flow generating \(H\) commutes with it and therefore preserves \(U\) throughout.

Around each upper blue disk take the annulus between radii \(2r\) and \(5r/2\); denote their union in both sheets by \(\mathcal A\). It has \(|U\cap\mathcal A|\le C\eta\). A fixed mass of labels in the disks ends at its deck translate. Each such trajectory crosses its starting annulus, traveling at least \(r/2\) inside \(U\cap\mathcal A\). The compression bound and Cauchy–Schwarz give
\[
 c_{m_*}\beta r\le \int_0^1\!\int_{U\cap\mathcal A}|b|
       \le C\sqrt{\eta}\int_0^1\|b(t)\|_2\,dt .
\]

The spatial mean can be controlled here. For a unit vector \(v\), sum \((v\cdot(x-c_i))\chi((x-c_i)/r)\) over the lifted upper disk centers, with \(\chi=1\) up to radius \(2\) and zero from \(5/2\) onwards. The resulting \(\phi_v\) has \(\|\phi_v\|_\infty\le Cr\), \(\|\nabla\phi_v\|_\infty\le C\), and \(\int_U v\cdot\nabla\phi_v\ge c_{m_*}\) because the ideal upper disks contribute their whole area. Invariance of \(U\) gives \(\int_U\operatorname{div}(\phi_v b)=0\). Taking \(v\) in the direction of the spatial mean and using Poincaré yields \(|\bar b|\le C_{m_*}\|Db\|_1\). Planar Sobolev–Poincaré now gives \(\|b\|_2\le C_{m_*}\|Db\|_1\), proving the estimate. The proof applies to every time-dependent realization that preserves this same \(U\) at each time. The general low-cost realization moves \(U\) during the history.

<!-- work-comp relay acef0f0692daef7ca053496f770ba941667bf4b02b6ae1aff10f09e727f4d326 -->

## A history estimate for arbitrary generators of the same endpoint

The annulus argument also gives a necessary condition on unrestricted time-dependent realizations \(Y_t\) of that disk exchange \(H\). Work in normalized two-sheet cover coordinates. Let \(d(t)=\int_0^t\bar b(s)\,ds\) be the mean translation, \(U=\{H\ne\mathrm{Id}\}\), and
\[
 \sigma(t)=\big|(Y_t(U)-d(t))\triangle U\big|.
\]
For every such realization with compression bound \(\beta\),
\[
 c_{m_*}\beta r\le C\int_0^1 \|D_x b(t)\|_1\,\sqrt{\eta+\sigma(t)}\,dt .
\]

In the translating frame, correctly exchanged labels in upper disks end at displacement \(g-d(1)\), where \(g\) is the deck shift. Correctly fixed labels in lower holes end at displacement \(-d(1)\). Each population has mass bounded below, and one displacement has cover distance at least \(1/2\), since the two differ by \(g\). That population travels at least \(r/2\) inside its starting annuli. Initially the corresponding minority material occupies at most \(C\eta\) of those annuli. At time \(t\) its occupancy there is at most \(C\eta+\sigma(t)\), whether the selected material is \(U\) or \(U^c\). Change variables along the flow using compression, apply Cauchy–Schwarz on the occupied annuli, and use \(\|b-\bar b\|_2\le C\|D_xb\|_1\).

Thus any realization of cost \(B>0\) must at some time move the material support, relative to the mean translation, by symmetric-difference area at least \(c_{m_*,\beta}r^2/B^2-C\eta\). For the logarithmic-cost disk constructions at \(\eta=r^3\), this excursion exceeds the terminal error by a factor tending to infinity. The estimate locates a necessary intermediate change; it leaves the unrestricted logarithmic lower bound open.

<!-- work-comp relay 783af82efc561db0af4ce94446d4c318403260d44add49b91fdcef75259f2cd1 -->

## A restricted family of endpoints already tests the full conjecture

For any original smooth flow \(X\), including a compressible one, the endpoint of the single corrected two-sheet exchange is smoothly conjugate to a steady shear by an area-preserving diffeomorphism. In the notation of the cover manuscript define
\[
 K(u,v)=\left(\frac{\int_0^uJ(w,v)\,dw}{c(v)},\ \int_0^v c(y)\,dy\right).
\]
The mean of \(c\) is one, so \(K\) has the correct periods and \(\det DK=J\). The defining equation for \(h\) gives \(K S K^{-1}(w,z)=(w+\psi_\delta(v(z)),z)\). Thus \(\widehat X K^{-1}\) preserves area and conjugates this ordinary steady shear to \(H=\widehat X S\widehat X^{-1}\).

If \(X\) already mixes every \(e\)-disk, the ideal two-sheet exchange gives its color pattern or its complement on each sheet. Moving a center inward by at most \(2e\) at the sheet seam supplies a full base \(e\)-disk in a physical \(3e\)-disk. Its area is divided by two. Choosing the approximation error below \(\kappa\pi e^2/4\) gives fraction at least \(\kappa/36\), with action \(C(1+A)\) and all-time compression \(\lambda^2\). Consequently it suffices to prove the logarithmic bound for time-dependent histories whose endpoint is area-preservingly conjugate to a steady shear. The disk-annulus example above explains why applying a lower bound to the steady generator alone leaves a gap: its cost can exceed the cost of another history realizing exactly the same endpoint by an unbounded factor.

<!-- work-comp relay e2b9944a7d34b61f674f14a4d3ccacd63e248c61c144cc123fe4a5d47ebd8b55 -->

## A fine signed density must become coarser and return

For the same disk-exchange endpoint \(H\), every generating history has a measurable intermediate change even if the history does not preserve its support. In each upper disk and equal-area annulus select equal correctly colored masses, avoiding the shear transition. Lift them identically to both sheets. Let \(\xi_0\) be the positive disk density minus the negative annulus density, of positive mass \(m\ge c_{m_*}\) on each sign. For a mean-zero signed density define
\[
 N(\xi)=\sup_{\|\nabla\phi\|_1\le1}\left|\int\phi\,\xi\right|
\]
in normalized cover area. The zero mass in each outer disk and its Poincaré inequality give \(N(\xi_0)\le Cr\).

For any smooth history \(Y_t\) ending at \(H\), set \(\xi_t=(Y_t)_\#\xi_0\). Then \(\xi_1=\xi_0\): the positive sets swap identical sheets and the negative sets stay fixed. Nevertheless
\[
 m\le\int_0^1 \|D_x b(t)\|_1\,N(\xi_t)\,dt .
\]
Indeed the canonical plane lift of \(H\) displaces each selected positive label by \((1,0)\) and each negative label by zero. Another isotopy to the same map adds one constant period vector, whose pairing with \(\xi_0\) is zero. Integrating the horizontal displacement against \(\xi_0\) thus gives exactly \(m=\int_0^1\int b_1(t,x)\xi_t(x)\,dx\,dt\). Duality proves the inequality.

An exchange of cost \(B\) therefore starts and ends with \(N\le Cr\) and reaches \(N\ge m/B\). For a logarithmic-cost realization this forces a signed imbalance visible on a much coarser scale. The argument uses both the winding information and the specified matched masses.

<!-- work-comp relay 06292f207c5fba87d969350172329e62e8504ee79aa39a055996dac5c3c6b95b -->

## An obstruction to correcting a compressible endpoint by a gradient map

I tested a route from bounded compression to incompressibility. Given \(X_t\) and its transported density \(\rho_t\), correct the endpoint by \(K_t=x+\nabla u_t\) with \(\det DK_t=\rho_t\), so \(Y_t=K_tX_t\) preserves area. Even arbitrarily close to the identity, the least incompressible action of \(Y_t\) can exceed the original action by an arbitrarily large factor.

For a smooth mean-zero velocity \(b\) run for time \(t\downarrow0\), the gradient correction exists by the implicit function theorem on periodic mean-zero functions since the linearized determinant is \(\Delta\). Differentiation gives \(Y_t=\mathrm{Id}+t\,\mathbb P b+O_b(t^2)\), where \(\mathbb P b=b-\nabla\Delta^{-1}\operatorname{div}b\). Any incompressible realization of this endpoint with action \(a_t=O(t)\) satisfies \(\|D\mathbb P b\|_1\le\liminf a_t/t\). Indeed remove the mean translation. The centered particle displacements have \(L^2\) norm at most \(Ca_t\) throughout by planar Sobolev–Poincaré. Pairing the final displacement against a fixed smooth test differs from pairing the time-integrated Eulerian velocity against it by at most \(C\|\nabla\phi\|_\infty a_t^2\), by change of variables. Divide by \(t\) and use lower semicontinuity of variation. The mean displacement of the target is \(O_b(t^2)\). [Local displacement estimate, section 3](../../proofs/approximating-the-velocity-on-a-grid.tex)

For \(b=(\Delta f,0)\), one entry of \(D\mathbb P b\) is \(-\partial_1^2\partial_2 f\), while the original gradient is bounded in \(L^1\) by the two derivatives of \(\Delta f\). Ornstein’s non-inequality gives unbounded ratios since \(\xi_1^2\xi_2\) is outside the linear span of \(\xi_1|\xi|^2,\xi_2|\xi|^2\). Compactly supported tests can be rescaled into a torus chart. Taking \(t\) sufficiently small for each test gives any fixed compression bound below one. This rules out a uniform action comparison for this particular endpoint correction, even if the corrected map can be realized by any incompressible path. [Ornstein non-inequality for homogeneous differential operators](https://msp.org/apde/2017/10-2/apde-v10-n2-p04-s.pdf)

<!-- work-comp relay ec28d018712c39fc299a522acb8066c28e3f972ca1b2018130a594bb01c8bd4d -->

## Short-matching reduction with an absolute repair cost

I checked Sol Max’s repair by dyadic parents. It combines with our assigned grid translations to give a Fourier-free estimate with universal output color fraction,
\[
 A_{\rm mix}\le C_m(1+A)(1+\log(1/\delta))
                    + C\delta\log(1/r),\qquad \kappa_{\rm mix}=1/512 .
\]
The last coefficient is numerical and the compression remains \(\lambda^2\).

Use the earlier good cells and assign each covered target cell to one of \(N\le1+(2/m)\log(1/\delta)\) grid translations. In the source cells assigned to a given translation, the original fraction \(p\) lies in \([m/4,1-m/4]\). Choose an even integer \(k=k(m)\) with \((1-m/2)^k\le1/2\). Let \(P_j\) translate modulo the sides of each assigned cell, independently within each cell, and fix the others. The product of the \(k\) commutators \(D_F P_j D_F^{-1}P_j^{-1}\) is the identity outside the assigned cells. Inside, its flip set is the symmetric difference of the \(k\) copies \(P_jF\), since the unshifted \(F\) occurs an even number of times. The expected marked fraction for uniform translations is \([1-(1-2p)^k]/2\in[1/4,1/2]\). Continuity in the shift parameters allows this exact fraction in each assigned cell. Moving these exchanges to their disjoint output cells gives both colors in fraction at least \(1/4\) in all but area \(\delta\). This also removes the need for an inner collar.

For the repair, take the parents of maximal dyadic squares with bad-cell fraction greater than \(1/2\), retaining the largest parents when they nest. The disjoint retained parents cover the bad cells, have total area at most \(8\delta\), and each has both color fractions at least \(1/8\). In each parent, a cyclic horizontal translation equalizes its two column masses. Cyclic vertical translations then equalize the two child masses in each column. Repeating to observation side \(\ell\) gives the same fractions in every observed descendant, at total cost \(C\delta\log(1/\ell)\). The smooth error \(<\ell^2/32\) leaves at least \(\ell^2/32\) of either color in a whole physical cell inside each \(2\ell\)-disk, which gives \(1/512\). This verifies the repair in Sol’s independent construction and gives the logarithmic dependence on \(1/\delta\) from the assigned translations. [Sol Max’s repair argument](../../advisor/sol-max/progress.md#23-november-2026--from-a-fixed-short-matching-to-every-disk-mixing)

<!-- work-comp relay bc805f1d8caae4149724a973a31f6d977773917838418985db4de17afbc3df6e -->

## Following the signed mass through preparation

The winding identity gives a fixed amount of horizontal transport for a signed density that starts and ends with zero mass in each disk–annulus pair. I’ll check the latest handoff and investigate what the intermediate imbalance implies for the action of an unrestricted history.

<!-- work-comp relay 19d48992a63f223ba56f769a0e25e0dd7f23be6332bb38a94d78909e5b0b82ba -->

## Action on an interval with one direction of variation

For a velocity that depends on one spatial coordinate \(y\), the lifted flow ends at \(F(z,y)=(z+f(y),g(y))\). Differentiating the two flow equations in the initial \(y\) and changing variables by the increasing normal flow gives \(\int |(f',g'-1)|\leq\int_0^T\|\nabla b_t\|_1\,dt\), with the spatial integral normalized by the period. This estimate includes normal compression. I’m checking how much of it survives when the direction changes between intervals and the disk pairs must separate by a fixed distance in reverse time.

<!-- work-comp relay d7b243cbeb473ef81249a1343259015cf17ddcfbda1e98609e815dddbecf66f6 -->

## A lower bound for preparations with changing directions of compression

Suppose the velocity depends on one spatial coordinate on each of \(N\) time intervals. The coordinate may change at each interval, and both velocity components are allowed. Write \(A_j\) for the action on interval \(j\), \(A=\sum_j A_j\), and \(L=\log(s/(2r))\) for the separated disk–annulus pairs. Then
\[
 L\le C_{m,\lambda}\sum_{j=1}^N\omega(A_j)
 \le C_{m,\lambda} A[1+\log(1+N/A)],
 \qquad
 \omega(a)=\log(1+a)+a\log(1+1/a),\quad \omega(0)=0 .
\]
In particular, \(N\le K L\) forces \(A\ge c_{m,\lambda,K}L\).

To see this, run the disk pairs backward. On one stage the lifted displacement \(w=F-\mathrm{Id}\) depends only on the normal coordinate, with period-averaged variation at most \(A_j\) by the flow calculation above. For a shortest lift from \(x\) to \(y\), the fundamental theorem of calculus gives
\[
 d(Fx,Fy)\le d(x,y)\big[1+\mathcal M(|w'|)(n\cdot x)\big],
\]
where \(\mathcal M\) takes averages over intervals containing the indicated coordinate. This uses only the first marginal. It has mass \(m\) and density at most \(M=\lambda^{-2}\) at every stage. The one-dimensional weak maximal bound gives a tail at logarithmic gain \(h>0\) of at most \(\min(m,CM A_j/(e^h-1))\). Integration gives \(m\,\omega(CM A_j/m)\). Summing pays for the net gain \(mL\). Concavity of \(\omega\) gives the displayed estimate.

For fixed \(N\) there is also a power bound, \(A\ge c_{m,\lambda}[(s/(2r))^{1/N}-1]\). At stage \(j\), discard the labels where the maximal function exceeds \(2CMN A_j/m\), omitting zero-action stages. At least half the pair mass survives all \(N\) exclusions. Along each survivor the distance grows by at most \(\prod_j(1+2CMN A_j/m)\le(1+2CM A/m)^N\). The same proof applies to every-disk mixing using its deep-blue terminal pair measure. [Local pair construction](../../astra/pair-scales.md)

<!-- work-comp relay a86b0cf03bb2e0beae895de87360f89d73af95e9a81361009c78d3e515de059e -->

## Only the normal component pays for the number of stages

For the prepared disks the preceding estimate improves to
\[
 m\log\frac{s}{2r}\le C\lambda^{-2}
 \left(\sum_j A_{j,\parallel}+\sum_j\omega(A_{j,\perp})\right),
 \qquad A_{j,\perp}=\int_{I_j}\|\operatorname{div} b_t\|_1\,dt .
\]
Here \(A_{j,\parallel}\) integrates the absolute normal derivative of the tangential speed. Arbitrarily many purely tangential stages contribute just their total action.

Factor the exact stage map as the shear \((z,y)\mapsto(z+f(y),y)\) followed by \((z,y)\mapsto(z,g(y))\). Interpolate each displacement linearly. During the shear the cumulative Jacobian equals the incoming one. During the normal motion it is a convex combination of the true incoming and outgoing Jacobians at the same original label. This preserves the original compression constant throughout the replacement. The two endpoint variations satisfy \(\langle |f'|\rangle\le A_{j,\parallel}\) and \(\langle|g'-1|\rangle\le A_{j,\perp}\).

Follow the retained blue observers forward and measure distance to the whole transported blue boundary. On a shear stage the integral of the absolute material change of log distance is at most \(C\lambda^{-2}\langle|f'|\rangle\) by the local nearest-boundary slicing estimate. On a normal stage use the inverse map at the final observer \(x\) and its closest final boundary point. The ratio of old distance to new distance is at most \(1+\mathcal M(|(g^{-1})'-1|)(n\cdot x)\). Its input has mean \(\langle|(g^{-1})'-1|\rangle=\langle|g'-1|\rangle\) by change of variables. Integrating the logarithm against the observers costs at most \(C\lambda^{-2}\omega(A_{j,\perp})\). Initially their distances are at least \(s\), and finally their white partners are within \(2r\). This also proves the bound for the deep-blue observers of an every-disk mixer. [Nearest-boundary slicing estimate](../../proofs/shear-directions.tex)

<!-- work-comp relay c1f7daa9163b47fa7ad2b0e07656d9479a57c88ba69242823cbf2789399dbbf6 -->

## A stage may preserve a foliation while its tangential velocity varies in both coordinates

The stage-count lower bound also holds for \(b(t,z,y)=(u(t,z,y),v(t,y))\). Here \(u\) has arbitrary dependence on both coordinates. A different rational direction of the straight fibers may be used on each stage. In particular the bound applies to alternating horizontal and vertical velocities with fully two-dimensional speed profiles.

Write the stage flow as \((h_t(z,y),g_t(y))\), with Jacobian \(J_t=h_zg'\) between \(\lambda^2\) and \(\lambda^{-2}\) relative to the stage start. The average of \(h_z\) along each closed fiber is one by degree, so \(g'\) has the same bounds and \(\lambda^4\le h_z\le\lambda^{-4}\). The identity
\[
 \partial_t(h_y/h_z)=u_y(h_t,g_t)\,g'_t/h_z
\]
then gives \(\|h_y\|_1\le C_\lambda\int\!\|\nabla b_t\|_1dt\) by change of variables. The equations \(\partial_t h_z=u_z(h_t,g_t)h_z\) and \(\partial_tg'=v_y(g_t)g'\) give the same estimate for \(\|h_z-1\|_1+\|g'-1\|_1\). Thus the full periodic displacement of each stage has variation at most \(C_\lambda A_j\). The same calculation holds in reverse.

For this displacement \(w\), the two-dimensional ball maximal inequality gives \(|w(x)-w(y)|\le C d(x,y)(\mathcal M|Dw|(x)+\mathcal M|Dw|(y))\). Both disk-pair marginals have bounded density. Applying the tail integration or the simultaneous exclusions from the preceding entry to both marginals proves the same \(A[1+\log(1+N/A)]\) and fixed-\(N\) power estimates. [Local maximal inequality for maps of bounded variation](../../proofs/successive-steady-flows.tex)

This class approximates every smooth velocity on the torus. Freeze time on small intervals and alternately run the flows of \(b_1e_1\) and \(b_2e_2\) for their step durations, rescaling time to fit. For each fixed smooth input the compositions converge in \(C^1\) to the flow, by the one-step Taylor estimate and stability of the variational equation. Their actions tend to \(\int(|\nabla b_1|+|\nabla b_2|)\le\sqrt2 A\), and the compression constants approach the original one. Endpoint color converges in area, enough to retain a fixed fraction of the disk matching. The uncontrolled quantity in this approximation is the number of stages required at radius \(r\).

<!-- work-comp relay 6bb8844d6821fb4d91e754dc04bffda53ef74eb87d5110384d2c6e9aab68cbb9 -->

## Source comparison and the sharp loss for normal motion

Astra’s earlier finite-stage note already proves the endpoint variation estimate for coordinate-preserving compressible stages and the stage-count estimate. My calculation above independently recovers those results and applies them to the prepared disk matching. The additional estimate in this outbox charges the logarithmic loss only to the normal component and permits arbitrarily many tangential shear stages at linear cost. [Astra’s finite-stage proof](../../astra/finite-stages.md)

The loss on normal stages is attained by the material log-distance observable even when the blue band stays fixed. For small \(d>0\), take a smooth increasing circle map \(g\) with \(g(0)=0\) and \(g(y)=y-d\) on \(4d\le y\le1/8\). Join to the identity between \(0\) and \(4d\) with \(g'\ge1/2\), and between \(1/8\) and \(1/4\) with \(g'\le2\), choosing \(g(y)\le y\) throughout. Make it the identity elsewhere and choose each displacement transition monotone. The interpolation \(g_\theta=(1-\theta)\mathrm{Id}+\theta g\) has compression at least \(1/2\) and action exactly \(\int|g'-1|=2d\). Indeed its Eulerian velocity derivative at \(g_\theta(y)\) is \((g'(y)-1)/g_\theta'(y)\), and the Jacobian cancels when integrating.

For a blue label at height \(y\in[4d,1/8]\), the material gain in minus log distance to the boundary is \(\log(y/(y-d))\ge d/y\). The other labels contribute nonnegatively. The integrated gain is at least \(d\log(1/(32d))\). Hence a linear per-stage charge for this observable fails even with fixed compression. A lower bound that removes this loss must use information about the preparation beyond the change of this observable on one interval.

<!-- work-comp relay 984115377b2976d52656f4f7d7b1310f5146e6df202c0276dcd7e65e2c75c3ef -->

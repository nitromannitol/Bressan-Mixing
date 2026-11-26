# The cost of supplying a small positive fraction to every ball

Working construction, 2026-11-23. There are absolute \(c,C,q_0>0\) with the following property. For any \(0<q\le q_0\) and \(0<e<1/8\) there is a smooth incompressible flow starting from the original half-band such that every radius-\(e\) ball contains a fraction at least \(c q^2\) of each color and
\[
 B\le Cq\,[1+\log(1/e)] . \tag{1}
\]
Thus for small prescribed \(\kappa>0\) the coefficient in a universal logarithmic lower bound is at most \(C\sqrt{\kappa}\) at compression one. Taking \(q\asymp1/\log(1/e)\) supplies a fraction of order \(1/\log^2(1/e)\) with bounded action. The latter fraction tends to zero, as required for consistency with the [fixed-fraction compactness result](qualitative-cost.md).

## A local way to dispatch four material squares

Suppose a parent square of side \(s\) is a single color. For any \(0<\lambda<1\), its four quadrants contain concentric squares of side \(\lambda s/2\). Two smooth localized shears move these four squares intact to positions at mutual distance at least \(7s\), at total action \(Cs^2\) independent of \(\lambda\). Here are the details in coordinates centered at the parent. The starting centers are \((p s/4,q' s/4)\), \(p,q'\in\{-1,1\}\).

First translate the squares horizontally by \(4q's\). Use an odd smooth function \(u(y)\) which takes the constant values \(4q's\) throughout the two marked row ranges, vanishes outside \(|y|<2s\), and has variation at most \(Cs\). Its primitive \(\Psi(y)=\int_{-\infty}^y u\) is compactly supported with \(\|\Psi\|_\infty\le Cs^2\). With a cutoff \(\chi(x)\) equal to one on \(|x|\le5s\), supported on \(|x|<6s\) and satisfying \(|\chi^{(j)}|\le C_js^{-j}\), the Hamiltonian field \((\chi u,-\chi'\Psi)\) equals the desired translation along the whole path of each square. Its integrated spatial derivative is bounded by \(Cs^2\) using the \(L^1\) norm of \(u'\), the \(L^1\) norm of \(u\), and the bound on \(\Psi\). The possibly tiny gap between adjacent marked rows has no effect on this cost.

Next translate the squares vertically by \(4ps\). Use the same construction with the axes exchanged, with two profiles centered at \(x=\pm4s\). In each profile the left and right marked column ranges get velocities \(-4s,+4s\) respectively. All four squares then have centers \((4q's+p s/4,4ps+q's/4)\) and the asserted separation. Both fields are supported in the box \([-6s,6s]^2\). Each stage can be run with a smooth nonnegative time multiplier of unit integral supported in its time interval.

## Recursion inside the original torus

Use the dyadic square grid with sides \(R_j=2^{-j}\), starting with \([0,1]^2\). In every square of side \(R\) designate the two sites at its center plus \((0,\pm R/8)\). The two root sites are in the two different original phases. Start with pure squares of side \(s_0=q\) around them, taking for example \(q_0=10^{-3}\). At depth \(j\) maintain pure squares of side \(s_j\le qR_j\), one of each color at these sites in every cell.

Inside each cell dispatch the four marked squares of each color by the preceding construction. The boxes used for the two colors are disjoint. Take \(\lambda_j=1-2^{-j-3}\) and \(s_{j+1}=\lambda_j s_j/2\), so
\[
 \tfrac34 qR_j\le qR_j\!\prod_{i<j}\lambda_i=s_j\le qR_j .
\]
Send the resulting eight marked squares to the two sites of each of the four child cells, one of each color per cell. This costs \(Cs_j R_j\) in the parent cell. In detail, the eight starting sites have separation at least \(7s_j\); the destinations have separation at least \(R_j/8\) and every destination differs horizontally from both old parent sites by \(R_j/4\). With \(q_0\) as above all sites also have clearance from the parent boundary. Move the eight squares one at a time along smooth paths of length at most \(C R_j\), staying at distance at least \(2s_j\) from the other parked centers. Such a path is obtained from the straight segment by detouring around disjoint disks of radii \(5s_j/2\) about the parked centers. These disks lie well inside the parent, and the rounded detours retain the required clearance. Use a moving stream function that equals the linear stream function of the desired translation on radius \(s_j/2\), with cutoff at radius \(s_j\). The square of side \(s_{j+1}\le s_j/2\) fits in the inner disk. The spatial derivative norm of this field is at most \(C s_j|\dot z|\) in \(L^1\), as in the [moving bump construction](thin-fingers.md).

Different parent cells operate independently. Summing their costs bounds the depth-\(j\) action by
\[
 C\,4^j(s_j^2+s_jR_j)\le C(q^2+q).
\]
Take \(J=\lceil\log_2(3/e)\rceil\). Then \(e/6<R_J\le e/3\). Any radius-\(e\) ball contains the entire level-\(J\) cell of its center, including both marked squares. Their area is at least \((3qR_J/4)^2\) apiece, which gives the claimed fraction. The finite time schedule can be compressed smoothly into \([0,1]\), with every stage flat at its time endpoints. This proves (1).

## Two consequences

First, a one-sided soft minimum with any fixed inverse-power kernel \(p>2\) can see order-\(\log(1/e)\) growth even at bounded action from the original data. Initially every \(x\in A_*\) has \(\int_{A^c}(e+d(x,y))^{-p}dy\le 8^p\). At final time, for every \(x\), the same integral over \(X_1(A^c)\) is at least \(c_p q^2 e^{2-p}\) by the ball condition just proved. Its logarithm grows at least as \((p-2)\log(1/e)-2\log\log(1/e)-C_p\) with \(q\asymp1/\log(1/e)\). The construction is a separate test from the [two-marginal entropic estimate](entropic-shear.md).

Second, there is an unconditional coarse lower bound \(B\ge c\,\kappa'\sqrt{\kappa}\) when \(e\le1/16\). Translate by \(h=\int_0^1\overline b_t\,dt\). Take the strip of centers in the translated opposite half where the height relative to \(h_2\) lies between \(11/16\) and \(13/16\). It has area \(1/8\). Integrating the ball mixing condition over these centers shows that \(X_1(A)\) has area at least \(\kappa/8\) in the \(e\)-neighborhood of the strip, since the integral of the normalized ball kernel is one. Those points are at least \(1/8\) from \(A+h\). Their original labels form a set \(E\) of area at least \(\kappa'\kappa/8\). By Cauchy–Schwarz on these labels, compression, and the two-dimensional Poincaré–Sobolev inequality,
\[
 \frac{|E|}{8}\le\int_E d(X_1(a),a+h)\,da
 \le |E|^{1/2}(\kappa')^{-1/2}\int_0^1\|b_t-\bar b_t\|_2dt
 \le C|E|^{1/2}(\kappa')^{-1/2}B.
\]
This gives the stated square-root dependence at coarse scales. A lower bound accumulating it over many scales is open.

## A full-band upper bound for the terminal logarithmic energy

The construction can be performed with \(|X_1(A)\mathbin\triangle A|\le Cq^2\), since every depth after the root preserves each of the original half-bands as a set. Indeed all later operations have supports inside a level-one dyadic square, whose interior is entirely in one of those two original half-bands. This preserves *the total* amount of wrong color on each side, regardless of how the minority is distributed among finer cells.

At the root the two splitting boxes miss the original interfaces. Choose each of the eight transport paths straight in the strip \(|x_2-1/2|<1/16\), making any necessary obstacle detours outside it. Parked centers have clearance from the strip, and any required crossing has vertical component comparable to its arclength speed since the endpoints lie at the designated parent and child heights. All paths stay away from \(x_2=0\). The degree-zero color-change flux across the middle line, in absolute value, is at most \(Cq^2\) per crossing: the velocity is supported on an interval of the line of length \(O(q)\), its amplitude is at most \(C|\dot z|\), and the center traverses arclength \(O(q)\) while within \(q\) of the line. Summing the flux bounds the total area transferred from one original half-band to the other. This proves the symmetric-difference bound.

For any fixed scale in [the material logarithmic energy](conformal-log-energy.md), the initial minimizer has values in \([0,1]\). Reusing it as the terminal competitor costs at most \(|X_1(A)\mathbin\triangle A|\) in the approximation part, with the same Dirichlet part and \(\rho=1\). Integrating gives \(\mathcal H_e(1)\le C+Cq^2\log(1/e)\). The same bound for the chordal energy follows directly since the change of its binary integrand is bounded by the indicators of the symmetric difference at the two endpoints. No per-cell upper bound on minority area is required.

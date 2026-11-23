# A saddle defeats spatial maximal functions of the accumulated material strain

Working note, 2026-11-23. An explicit test for the [two-ended log majorant](net-duality.md). For the smooth incompressible flow \(X\) on one time slice write
\[
 S_0(a)=\int_0^T |Db(X_ta)|\,dt,\qquad S_T(z)=S_0(X_T^{-1}z).
\]
Let \(\mathcal M\) be the centered spatial Hardy–Littlewood maximal operator on the flat torus. On slices of action at most one, even the four numbers
\[
 \mathcal M S_0(a),\quad\mathcal M S_0(a'),\quad
 \mathcal M S_T(X_Ta),\quad\mathcal M S_T(X_Ta')
 \tag{1}
\]
can stay bounded while \(\log[d(X_Ta,X_Ta')/d(a,a')]\) tends to infinity. At each scale the construction gives a partial matching with Lebesgue-bounded marginals of mass at least \(cr\).

## A smooth field and two outgoing branches

Take \(T=1/32\). Let \(f_\delta\) be odd, smooth and periodic, with \(|f_\delta|\le1\), equal to \(\operatorname{sign}(s)\) for \(\delta\le |s|\le1/4\), strictly increasing through zero in \((-\delta,\delta)\), and decreasing back to zero near the periodic seam with total variation four on the circle. Set
\[
 b(x_1,x_2)=(f_\delta(x_2),f_\delta(x_1)).
\]
Its divergence vanishes and \(T\|Db\|_1\le8T\). The time can be rescaled to \([0,1]\) without changing the map or action.
In the coordinate square of radius \(1/4\) in the sup norm the even primitive \(U(s)=\int_0^s f_\delta(v)\,dv\) satisfies \(0\le U(s)\le |s|\), and \(U(s)=|s|-c_\delta\) for \(|s|\ge\delta\). The Hamiltonian \(U(x_2)-U(x_1)\) is conserved.

For \(s\in[T/4,T/2]\), \(w\in[r,2r]\), and \(0<\delta=r^3\ll r\ll T\), pair
\[
 a=(-s,s+w),\qquad a'=(-s,s-w).
\]
Both stay in the coordinate square throughout. Their Hamiltonian values are \(w,-w\). On the first trajectory \(x_2\ge w>\delta\) since \(U(x_2)\ge w\) and its sign cannot change. Thus \(x_1(t)=-s+t\). On the second trajectory \(x_1\le-w<-\delta\), so \(x_2(t)=s-w-t\). Integrating the remaining coordinate using the primitive gives exactly
\[
 X_Ta=(T-s,T-s+w),\qquad X_Ta'=(s-T-2w,s-T-w).
 \tag{2}
\]
The initial gap is \(2w\). The terminal gap is \(2\sqrt2\,(T-s+w)\). Each projection of this matching has Jacobian of absolute value one in \((s,w)\).

## Bounding the four maximal functions

Let \(C_\delta=[-\delta,\delta]^2\), and let \(S_0^c\) be the part of \(S_0\) accumulated in \(C_\delta\). Area preservation and the spatial integral of \(|f_\delta'|\) on its transition give
\[
 \|S_0^c\|_1=\|S_T^c\|_1=T\int_{C_\delta}|Db|\le8T\delta,
 \qquad S_T^c=S_0^c\circ X_T^{-1}.
 \tag{3}
\]
For any label in \([-1/8,1/8]^2\), its entire path stays in \([-1/4,1/4]^2\). Outside \(C_\delta\), the derivative \(|f'_\delta(x_i)|\) is nonzero only when \(|x_i|<\delta\) and \(|x_{3-i}|\ge\delta\), hence \(|\dot x_i|=1\) at those times. Each coordinate has at most two monotone pieces. In the two same-sign quadrants both coordinates move away from the axes. In the two opposite-sign quadrants they move toward the axes until one crosses, after which they move away. The invariant axes cases at the origin cause no contribution outside the core. The one-dimensional change of variables on each monotone piece consequently bounds the accumulated contribution from one derivative by \(2\int_{-\delta}^\delta|f_\delta'|\le4\). Hence \(S_0-S_0^c\le8\) in the stated label square. For a final point in that square the same argument with velocity \(-b\) bounds \(S_T-S_T^c\le8\). In reverse time the inward and outward quadrants exchange roles.

All four positions in (1) belong to \([-1/16,1/16]^2\) when \(r\) is sufficiently small. On balls there of radii \(\le1/16\), the local bound just obtained applies. On larger balls the bound \(\|S_0\|_1=\|S_T\|_1\le 8T\) gives an absolute bound on their averages. Thus \(\mathcal M S_i\le C+\mathcal M S_i^c\) at the relevant positions for \(i=0,T\). By (3) and the weak \((1,1)\) inequality the exceptional sets where \(\mathcal M S_i^c>1\) each have area \(O(\delta)\). The parameter maps in (2) and their initial versions preserve area. Removing all four exceptions discards only \(O(\delta)\) of the original \(Tr/4\) mass.

On the remaining matching, (1) is uniformly bounded and (2) gives a log gain of at least \(\log(cT/r)\). This also works for the regularized cost with \(e\le r\). It rules out a pointwise majorant given by any function of (1) bounded on bounded sets. The gain of this matching integrated at one scale is of order \(r\log(1/r)\). The all-plans integral bound still allows this mechanism, and a majorant can depend on distance to the incoming separatrix.

# A quantitative consequence of Huysmans's time-dependent stability theorem

Working consequence of existing work, 2026-11-23. For the time-dependent **incompressible** version of the README problem, let \(B=\int_0^1\|Db_t\|_1dt\). There are constants depending on \(\kappa\) such that
\[
 \log^*(1/e)\le C_\kappa \exp(C_\kappa B), \tag{1}
\]
where \(\log^*\) counts iterations of the natural logarithm to reach a value at most one. This is much weaker than the requested logarithmic cost. The analytic input is Lucas Huysmans, *Passive Scalar Transport by Non-Smooth Incompressible Fluids*, Theorem 2.22, pp. 74–82. It explicitly allows time-dependent velocities, normalizes \(\|\nabla u\|_{L^\infty_tL^1_x}\le1\) by action time, and gives weak stability in \(H^{-1}(\mathbb R^d)\). The Huysmans–Said article presents the autonomous case. [Thesis, §2.3.3](https://api.repository.cam.ac.uk/server/api/core/bitstreams/7cbcecc4-fc6e-40dc-b891-34f38269c8fb/content) · [Huysmans–Said](https://arxiv.org/abs/2504.03023)

## From all-ball fractions to a small signed scalar

Use the two marginals of the [terminal pair measure](pair-scales.md), transported by the given flow at all times. For \(\kappa'=1\) their densities are bounded by one and their supports are in opposite phases. Their difference \(f_t\) is a passively transported signed scalar with \(|f_t|\le1\). At the original time, a fixed smooth test equal to one on the deep source strip and zero outside the material half-band pairs with \(f_0\) to give its positive mass \(m\ge\kappa/4\). At the final time, for every smooth periodic test \(g\), writing the second point as \(x+h\),
\[
 |\langle f_1,g\rangle|\le \fint_{|h|<e}\int_{\mathbb T^2}|g(x+h)-g(x)|\,dx\,dh\le e\|\nabla g\|_{L^1}. \tag{2}
\]
Subtract the time-dependent spatial mean translation of \(b\), so \(\int\|b_t\|_1dt\le C B\). This only translates the final scalar and both terminal marginals, preserving (2).

## Putting the torus data on the Euclidean domain of Theorem 2.22

Embed a solid torus shell \(\mathbb T^2\times(-a,a)\) into \(\mathbb R^3\) by a smooth parametrization \(F\) with constant volume Jacobian. Explicitly start with the usual torus of revolution of major radius 3 and minor radius \(1+v\), with flat periodic angular coordinates \((x_1,x_2)\) of period one. Its Jacobian \(J(x,v)=(2\pi)^2(1+v)[3+(1+v)\cos(2\pi x_2)]\) is positive near \(v=0\). Use \(s=\int_0^vJ(x,w)dw\) as third coordinate and restrict to a fixed small shell; the new Jacobian is one. Derivatives of \(F,F^{-1}\) to each required order are bounded there.

Take a smooth compactly supported cutoff \(\eta(s)\) with \(\eta=1\) on a smaller interval, and choose a nonzero smooth \(0\le\zeta\le1\) supported inside it. Push the field \((\eta(s)b_t(x),0)\) forward by \(F\) and extend it by zero. The Euclidean field \(u\) is divergence-free since the product field is divergence-free in unit-Jacobian coordinates. It obeys \(\|Du_t\|_1\le C(\|b_t\|_1+\|Db_t\|_1)\) by the smooth fixed change of variables. The scalar defined by \(G_t(F(x,s))=c\zeta(s) f_t(x)\), zero elsewhere, solves the Euclidean transport equation. Choose a positive numerical \(c\) so \(\|G_t\|_\infty,\|G_t\|_1\le1\). The initial smooth test from the torus times a fixed nonnegative shell cutoff yields \(\|G_0\|_{H^{-1}}\ge c_1\kappa\) by duality. Equation (2), applied to \(g(x)=\varphi(F(x,s))\) and integrated in \(s\), gives \(|\langle G_1,\varphi\rangle|\le C e\|\varphi\|_{H^1(\mathbb R^3)}\) by the bounded derivative of \(F\) and Cauchy–Schwarz on the fixed shell. Hence \(\|G_1\|_{H^{-1}}\le C e\).

Run this field backwards and use the clock \(d\tau/dt=1+\|Du_t\|_1\) (with reversed time order), so \(T\le1+CB\) and the reparametrized field has gradient norm at most one. Apply Theorem 2.22 with zero forcing and output threshold \(c_1\kappa/2\). Its contrapositive and the two bounds for \(G\) give
\[
 C e > [\exp^{\lceil A\exp(C_\kappa T)\rceil}(1)]^{-1}.
\]
Taking iterated logarithms gives (1), allowing fixed changes of constants. The signed densities constructed from the terminal subplan are important because merely having a positive fraction of each color in every ball does not force the weak norm of the original full two-color scalar to vanish. The argument uses incompressibility in constructing the Euclidean divergence-free extension. The [qualitative compactness estimate](qualitative-cost.md) also covers the nearly incompressible case but gives no explicit modulus there.

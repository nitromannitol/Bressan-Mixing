# Dense strain lines and a displacement-based competitor for the material energy

Working answer to Carbon's 03:00 UTC question. Even the high-distortion set of the *endpoint* map on a small-action slice need not admit a uniformly affordable cutoff vanishing on that whole set. An explicit replacement works at all scales larger than the net displacement, regardless of the topology or capacity of those lines.

## Obstruction for a mask depending only on the bad set

Let \(N\) be large, and choose a smooth periodic shear \(F(x,y)=(x,y+g_N(x))\) generated steadily on one time unit. In disjoint intervals of width \(2d\) about \(j/N\), take translated copies of \(H d\,\phi((x-j/N)/d)\), with a fixed smooth bump satisfying \(\phi'(0)=1\). Take \(d=1/(H^2N^3)\) and \(H\ge10\), which may grow. Then \(B\le C HNd\), \(\|F-\mathrm{id}\|_\infty\le C H d\), while on each full vertical circle \(x=j/N\) both the accumulated material strain and the endpoint singular value exceed a constant multiple of \(H\). A smooth time multiplier of mean zero and fixed absolute integral gives an identity endpoint with the same accumulated-strain obstruction.

If \(0\le\eta\le1\) is continuous and Sobolev with \(\eta=1\) on those circles, the fundamental theorem on the horizontal intervals between consecutive circles, followed by integration in height, gives
\[
 1\le 2\int\eta^2 + 2N^{-2}\int |\partial_x\eta|^2.
\]
Indeed \(1=\eta(j/N,y)\le |\eta(x,y)|+\int_{j/N}^{(j+1)/N}|\partial_x\eta(t,y)|dt\) on each interval. For every \(r\ge1/N\) this forces \(|\{\eta>0\}|+r^2\int|\nabla\eta|^2\ge1/2\). The integrated collar cost from \(1/N\) to a fixed radius is at least \(c\log N\), while the original slice action tends to zero. Thus the mask proposed for all of \(F(\Sigma)\) fails even with arbitrarily high actual endpoint distortion and without hairpins.

## A comparison that uses the amplitude of the displacement

Let \(F\) carry slice-initial reference measure \(\mu_0=\rho_0dx\) to \(\mu_1=\rho_1dx\), both densities in \([\kappa',1/\kappa']\), and let \(f_1\circ F=f_0\). Write \(\Phi_j(r)\) for the infimum (1) of [conformal-log-energy.md](conformal-log-energy.md). For any global translation \(h\), put \(D(z)=d(Fz,z+h)\). Then
\[
 |\Phi_1(r)-\Phi_0(r)|\le C(\kappa')\|f_0\|_\infty^2\int \min(1,D(z)/r)\,d\mu_0(z). \tag{1}
\]
Let \(u\) be the initial minimizing resolvent, so \(-r^2\Delta u+\rho_0 u=\rho_0f_0\), \(\|u\|_\infty\le\|f_0\|_\infty\). Rewriting as a flat resolvent as in [the stress proof](conformal-log-energy.md) gives \(\|\nabla u\|_\infty\le C(\kappa')\|f_0\|_\infty/r\). Use \(u(\cdot-h)\) as the terminal competitor. Its Dirichlet energy is unchanged, and in the approximation term the difference between \(u(Fz-h)\) and \(u(z)\) is bounded by \(C\|f_0\|_\infty\min(1,D(z)/r)\). Reversing with \(F^{-1}\) and \(-h\) gives the other inequality with exactly the same input integral by change of variables. Hence for the logarithmic energy,
\[
 |\mathcal H_e(1)-\mathcal H_e(0)|\le C(\kappa')\|f_0\|_\infty^2\int \log(1+D(z)/e)\,d\mu_0(z). \tag{2}
\]
At \(e=1/N\) this bound tends to zero on the dense-strain-line example. It handles material that returns to the same place or to a common translation within \(o(e)\), without charging a neighborhood of the exceptional set. On a general slice relative displacements of positive material mass can exceed \(e\) by an arbitrarily large factor, so (2) alone does not give the desired uniform estimate.

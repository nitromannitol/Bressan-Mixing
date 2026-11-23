# A finite-time bound from the area of the steady velocity map in velocity space

Let \(b:\mathbb T^2\to\mathbb R^2\) be any smooth steady field satisfying the compression and mixing hypotheses of the README. Write \(B=\int|Db|\), \(D_-=\int(\det Db)_-\), with \(u_-=\max(-u,0)\). Then
\[
 \log(1/e)\le C_{\kappa,\kappa'}(1+B)+\log(1+D_-).                      \tag{1}
\]
Thus the conjectured logarithmic cost holds, with a constant also depending on \(C_0\), whenever \(D_-\le \exp[C_0(1+B)]\). Arbitrarily large rank-one derivatives have zero determinant. No restriction on velocity directions, mean drift, streamfunction contours, or material acceleration enters. For \(b=J\nabla\psi\), the extra term measures the negative part of \(\det D^2\psi\). It need only be integrated on the low-speed set specified below. The action alone gives no general bound for this quantity.

## A speed clip with finitely many singularities

Fix \(0<\alpha<\beta\), \(K=\beta/\alpha\). We construct a comparison \(w\), smooth off finitely many points, equal to \(b\) on \(\{\alpha\le |b|\le\beta\}\), with
\[
 c\alpha\le |w|\le2\beta,\qquad
 \int |Dw|\le C B,\qquad
 n_-\le C\alpha^{-2}\int_{\{|b|<\alpha/4\}}(\det Db)_- .                \tag{2}
\]
\(n_-\) counts its negative-index point singularities. We may assume \(B>0\), since a constant velocity translates the original half-band.

Draw \(c_*\) uniformly in the velocity disk of radius \(\alpha/4\). For \(z=b(x)\) use direction
\[
 \frac{z-\chi(|z|/\alpha)c_*}{|z-\chi(|z|/\alpha)c_*|}
\]
where \(\chi=1\) through \(1/2\), \(\chi=0\) from \(1\), and \(0\le\chi\le1\). Multiply by a smooth magnitude equal to \(\alpha\) for \(|z|\le\alpha/2\), equal to \(|z|\) on \([\alpha,\beta]\), capped at \(2\beta\), with uniformly bounded scalar derivative and lower bound \(c\alpha\). In the two separated transition ranges the magnitude can be made by smooth lower and upper clips which equal the identity on the indicated closed interval. The spatial derivative is bounded by \(C|Db|\) for \(|z|\ge\alpha/2\), and by \(C\alpha |Db|/|z-c_*|\) below. Its expectation integrates to \(CB\) because the disk average of \(\alpha/|z-c_*|\) is uniformly bounded in \(z\). By Sard and the area formula, a.e. \(c_*\) is regular, its preimage is finite, and the expected number of negative-determinant preimages is the right-hand side of (2) up to a numerical factor. Choose a regular \(c_*\) satisfying both bounds at a fixed multiple of their means, including when one mean is zero.

Each preimage is strictly in the constant-magnitude region. In disjoint sufficiently small balls about these points keep the magnitude \(\alpha\) and put the directions in the following normal forms, in oriented orthonormal local coordinates \(z\) centered at the defect:
\[
 w(z)=\alpha Jz/|z|\quad\text{(positive)},\qquad
 w(z)=\alpha(z_1,-z_2)/|z|\quad\text{(negative)}.                       \tag{3}
\]
For completeness, if \(M=Db(x_i)\), first interpolate the vector \(b(x_i+z)-c_*\) to \(Mz\) on a shrinking annulus before normalization. The \(o(|z|)\) remainder and invertibility ensure it stays nonzero. On a second annulus interpolate the invertible matrix \(M\) to \(J\) or \(\operatorname{diag}(1,-1)\) through the corresponding connected component of \(GL(2)\); normalize the vector obtained on applying that matrix to \(z\). Use smooth insertions constant at the annular ends. For this fixed regular point the gradient on the annuli is \(O_{b,i}(\alpha/|z|)\), also true in the normal-form core. The total added integral tends to zero with the radii. There are finitely many points, so it can be made \(\le B\). These changes do not touch the prescribed speed band. This proves (2).

## The BV cost of the incoming separatrices

For either choice of sign in the velocity, the subset \(S\) of labels hitting a singularity by time one is contained in the singular points and at most \(2n_-\) rectifiable arcs of length \(\le2\beta\) each, counting their limiting endpoints. The positive core in (3) consists of circles and admits no arrival. In the negative core \(z_1z_2\) is conserved and precisely two incoming half-axes reach the origin. Continue each of these backwards by its unique smooth trajectory up to time one, or until its first other singular point. The speed is bounded. Every nonsingular starting point hitting a first defect within one time unit belongs to one of those arcs. This description also applies to \(-w\), with the negative core's axes exchanged.

Off this closed set the time-one map \(Y\) is locally smooth. Write \(Y_t\) for the intermediate maps there, \(J_t=\det DY_t\). Their injectivity on surviving labels gives
\(\int J_t\le1\) and \(\int J_t|Dw|(Y_t)\le\|Dw\|_1\) by change of variables. The transported velocity direction has stretch \(q_t=|w(Y_t)|/|w|\) between \(c/K\) and \(CK\). The diagonal entries of the derivative in the transported frame are \(q_1,J_1/q_1\), and the shear entry in absolute value is at most \(C K^3\int_0^1 J_t|Dw|(Y_t)dt\). Therefore
\[
 \int_{\mathbb T^2\setminus S}|DY|\le C(K+K^3B).
\]
This step uses no Jacobian bound on the auxiliary flow. [Frame calculation (3)](transported-frame.md)

Define the periodic lift displacement \(u=Y-\mathrm{id}\) arbitrarily on \(S\), with \(|u|\le2\beta\) everywhere. For a translation \(z\), labels whose segment \([x,x+z]\) meets a particular arc of length \(l\) have area \(\le |z|l\) by the area formula on the swept arc; isolated points contribute no area. Other segments pay the integral of \(|Du|\) along them. The difference on segments meeting the arcs is at most \(4\beta\). This proves
\[
 |Du|(\mathbb T^2)
 \le C\bigl(1+K+K^3B+\beta^2 n_-\bigr)
 \le C\bigl[1+K+K^3 B+K^2 D_-\bigr].                                 \tag{4}
\]
Coordinate difference quotients suffice for the BV assertion. The construction controls the jump part of the derivative along the incoming trajectories, which need not be a priori bounded by its ordinary spatial gradient.

## From the band to geometric mixing

Use the two speed thresholds in [the steady speed-level argument](steady-direction-gap.md). Their construction by coarea uses only \(B\), speed and the compression of the *true* flow. For \(m_*=\kappa\kappa'/4,\ R=1/8,\ e\le R/4\), it gives \(\log K\le C_{\kappa,\kappa'}(1+B)\). Either \(1/e\le C_{\kappa,\kappa'}\exp[C_{\kappa,\kappa'}(1+B)]\) already follows from the terminal pairs straddling the lower speed cut, or mass at least \(m_*/2\) of the terminal product pairs has both backward trajectories staying in \([\alpha,\beta]\). On this latter subplan the true inverse endpoint is exactly \(Y\) from \(-w\), since the actual trajectories never visit a modified point. Their original distance is at least \(R\). The subplan is dominated by normalized Lebesgue pairs \((x,x+z)\), \(|z|<e\). Integrating the translation estimate for \(u\) gives
\[
 (m_*/2)R\le e(1+C|Du|(\mathbb T^2)).
\]
Substitute (4) and take logs to get (1). The fixed larger scales are covered by increasing the constant. The positive uniform coarse lower bound on \(B\) absorbs additive constants in the stated subclass.

The determinant term can be localized to \(\{|b|<\alpha/4\}\) in (1). The proof in fact charges the lengths of actual incoming separatrices times bounds for their displacement jumps. Replacing that cost by \(O(\beta^2)\) for each negative defect discards their geometry. Many small saddles can have a large velocity-space counting integral even in a fixed action budget.

# Net logarithmic energy under a map of bounded variation

Working estimate, 2026-11-23. Let a smooth torus diffeomorphism \(F\) carry \(\mu_0=\rho_0dx\) to \(\mu_1=\rho_1dx\) with both densities between \(k\) and \(1/k\). For the [material logarithmic energy](conformal-log-energy.md) and every bounded scalar,
\[
 |\mathcal H_{e,\rho_1}(f\circ F^{-1})-\mathcal H_{e,\rho_0}(f)|
 \le C_k\|f\|_\infty^2[1+\log(1+\|DF\|_1)] .                            \tag{1}
\]
This uniform estimate concerns the **net** change for every cutoff. A finite-time flow can have arbitrarily large true endpoint variation at unit action, so its use by itself does not settle the unit-action conjecture. The proof uses a fractional composition estimate at a fixed positive order, then differentiates a scalar three-lines inequality at order zero. The unitarity at order zero preserves the initial energy with coefficient one.

## Fractional composition at two Lebesgue exponents

Let \(H\) be either map (forward or inverse) and \(T u=u\circ H\). Choose \(s=1/8\), \(\gamma=1/4\), \(p=6\). Write \(w=1+C\mathcal M(|DH|)\). The BV two-point inequality gives \(d(Hx,Hy)\le d(x,y)(w(x)+w(y))\); apply the scalar inequality to the four circle embedding coordinates and use the equivalence between chordal and torus distances. Weak \((1,1)\) gives \(\|w^\gamma\|_3\le C(1+\|DH\|_1)^\gamma\), as \(3\gamma<1\). For the usual flat Bessel potential spaces we claim
\[
 \|Tu\|_{H^{s,2}}\le C_k(1+\|DH\|_1)^\gamma\|u\|_{H^{s,6}}.             \tag{2}
\]
Use inhomogeneous smooth dyadic Fourier pieces \(u_j\) and set \(a_j=2^{sj}(|u_j|+2^{-j}\mathcal M|\nabla u_j|)\circ H\), \(j\ge0\). The Littlewood–Paley and vector-valued maximal inequalities give \(\|(\sum a_j^2)^{1/2}\|_6\le C_k\|u\|_{H^{s,6}}\). For the differentiated pieces this follows by applying smooth rescaled derivative multipliers on the frequency annuli, whose absolute convolution kernels are bounded by integrable radial decreasing majorants at their scales. Bounded compression of \(H\) pays for composition in this norm.

The trivial amplitude bound and spatial two-point gradient estimate at \(Hx,Hy\) give
\[
 |Tu_j(x)-Tu_j(y)|\le C 2^{-sj}[a_j(x)+a_j(y)]\min(1,2^j d(x,y)[w(x)+w(y)]).
\]
For \(n\ge j\), average in \(y\in B(x,2^{-n})\), multiply by \(2^{sn}\), and use \(\min(1,t)\le t^\gamma\). The result is bounded by \(C2^{-(\gamma-s)(n-j)}\) times
\[
 w^\gamma a_j+w^\gamma\mathcal M a_j+a_j\mathcal M(w^\gamma)+\mathcal M(w^\gamma a_j).
\]
For \(n<j\), use instead \(C2^{-s(j-n)}(a_j+\mathcal M a_j)\). Both geometric kernels are summable in the scale index. Take the \(\ell^2\) norm in \(n\) after summing \(j\), then \(L^2\) in space. The first three products cost \(C\|w^\gamma\|_3\|a\|_{L^6(\ell^2)}\) by Hölder and the vector maximal inequality. For the last one sum the scalar strong \((2,2)\) estimates in \(j\), then use Hölder. Thus the \(L^2(\ell_n^2)\) norm of \(2^{sn}\fint_{B(x,2^{-n})}|Tu(x)-Tu(y)|dy\) is bounded by the right side of (2). These first absolute mean differences control the \(H^{s,2}\) norm together with \(\|Tu\|_2\): subtract \(Tu(x)\) against each mean-zero Littlewood–Paley kernel, sum outer dyadic spatial annuli using rapid kernel decay, and take the square norm in the frequency index. Radii above one are paid by the zeroth-order norm. This proves (2).

For \(0<r\le1\) write \(A_{r,\rho}=(1+r^2D_\rho)^{1/2}\), \(D_\rho=-\rho^{-1}\Delta\), and \(A_{r,0}^{\rm flat}=(1-r^2\Delta)^{1/2}\), abbreviated \(A_r^f\) below. The flat fractional norm \(\|(A_r^f)^s u\|_p\) is uniformly comparable to \(\|u\|_p+r^s\|u\|_{H^{s,p}}\) for \(p=2,6\), by dyadic multipliers. Combining (2) with the zeroth-order composition bound proves the corresponding flat scaled estimate uniformly in \(r\).

## Transferring the scaled norms through the density

For \(p=2,6\), the operators \((A_r^f)^s A_{r,\rho}^{-s}\) and \(A_{r,\rho}^s(A_r^f)^{-s}\) have uniformly bounded \(L^p\) norms depending only on \(k,p\). Indeed at power 2 the first is \(u\mapsto v+\rho(u-v)\) for \(v=(1+r^2D_\rho)^{-1}u\). The reverse operator is \(u\mapsto v+\rho^{-1}(u-v)\) with the flat resolvent. Both resolvents are contractions for their natural measures, whose norms are comparable. At imaginary powers both positive operators have \(L^p\) norm \(\le C_p\exp(C_p|t|)\) uniformly: \(1+r^2D_\rho\) generates a symmetric contraction semigroup in its measure, by its Dirichlet form. The flat case is included. Apply three-lines with a Gaussian damping to \((A_r^f)^{2z}A_{r,\rho}^{-2z}\) and its reversed product, factoring the two imaginary powers around the real product on the right boundary. For smooth densities the calculation can first use smooth tests. No derivatives of the density enter the bounds. [Uniform imaginary-power estimates for symmetric contractions](https://arxiv.org/abs/1308.1338)

Consequently for \(U f=f\circ F^{-1}\) we have \(\|A_{r,\rho_1}^s U A_{r,\rho_0}^{-s}\|_{L^6(\mu_0)\to L^2(\mu_1)}\le C_k(1+\|DF^{-1}\|_1)^\gamma\). The reverse map has the same estimate with \(\|DF\|_1\). In dimension two these two norms are equal for the Frobenius or operator norm: changing variables in the inverse integral leaves the norm of the cofactor, equal pointwise to that of the matrix.

## Differentiation at the isometric boundary of the strip

Take the scalar product linear in its first argument. For smooth nonzero \(f\) and fixed \(r\) set \(A_i=A_{r,\rho_i}\) and
\[
 P(z)=e^{z^2}\langle A_1^{sz}U A_0^{-sz} f,Uf\rangle_{\mu_1}.
\]
Use the spectral calculus on the closed strip \(0\le\Re z\le1\). With smooth positive data one may move the output power onto the smooth test \(Uf\); its conjugate exponent on that test gives exactly the displayed holomorphic scalar product. At \(z=0\) its value is \(m=\|f\|_{2,\mu_0}^2\), because \(U\) is unitary between the two different Hilbert spaces. The entire imaginary boundary is bounded in modulus by \(m\). On the right boundary, factor the imaginary powers around the real scaled estimate, using output \(L^2\) unitarity and the input \(L^6\) imaginary-power bound. The Gaussian absorbs its exponential growth. We obtain there
\[
 |P(1+it)|\le C_k(1+\|DF\|_1)^\gamma\|f\|_{6,\mu_0}\sqrt m=:M_1 .
\]
Three-lines gives \(|P(\theta)|\le m^{1-\theta}M_1^\theta\). Differentiating the real part from the right at zero yields
\[
 s\,[\langle Uf,\log A_1\,Uf\rangle_{\mu_1}-\langle f,\log A_0\, f\rangle_{\mu_0}]
 \le m\log(M_1/m).
\]
The right side is bounded above by \(C_k\|f\|_\infty^2[1+\log(1+\|DF\|_1)]\), since \(m\log(\|f\|_{6,\mu_0}/\sqrt m)\) is bounded by a numerical multiple of \(\|f\|_\infty^2\) for probability measures (and by a \(k\)-dependent multiple for the stated comparable measures). Reverse \(F\) for the lower bound. Subtract the estimates for \(r=1\) and \(r=e\) using \(m_e(D)=2(\log A_{1,\rho}-\log A_{e,\rho})\), and extend to bounded \(f\) by uniform-bounded \(L^2\) approximation at fixed \(e\). This proves (1).

The proof actually uses only two-ended Lipschitz majorants \(w(x)+w(y)\) for each of the forward and inverse maps and the finiteness of \(\|w^{1/4}\|_3\). The weak \(L^1\) majorant from map variation supplies it. In a class allowing \(\|w\|_{L^a}\) for a fixed \(a>0\) one can choose \(0<s<\gamma<a/3\) (and \(\gamma<1\)) in the same proof; the constant then depends on \(a\). This positive-moment criterion is stronger than controlling only \(\int\log w\).

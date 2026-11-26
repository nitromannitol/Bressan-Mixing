# A test distinguishing a localized tangential jump from sums of global shears

Working calculation, 2026-11-23. Carbon proposed that a localized square eddy obstructs control of the global-shear plus Hajłasz decomposition norm by spatial variation. The following single Fourier-mode test proves this obstruction even for a cutoff horizontal shear with uniformly bounded longitudinal derivatives. It excludes cancellation by *arbitrary superpositions* of rational shear directions.

Fix \(0<R<1/16\), \(0<\delta<R/4\), and set, for a smooth vector field \(u\) on the unit torus,
\[
 \Lambda_\delta(u)=\int_{2\delta}^R\int_{\mathbb T^1}\cos(2\pi x_1)[u_1(x_1,r)-u_1(x_1,-r)]\,dx_1\,\frac{dr}{r}.
\]
If \(|u(x)-u(y)|\le d(x,y)[w(x)+w(y)]\), reflection gives \(|\Lambda_\delta(u)|\le 2\|w\|_1\). If \(u\) is any global torus shear, its nonconstant Fourier support is on one integer line. Integrating in \(x_1\) selects only the two modes \((1,k),(-1,-k)\) for at most one integer \(k\), and selects no mode if neither exists. The remaining signed radial integral is a constant multiple of \(\int_{2\delta}^R\sin(2\pi k r)dr/r\), uniformly bounded by integration by parts past \(1/|k|\) and by \(|\sin s|\le|s|\) before that point. Each selected coefficient has absolute value at most \(\|\partial_1u\|_1/(2\pi)\) by integration by parts. Thus \(|\Lambda_\delta(u)|\le C\|Du\|_1\) for every global shear with an absolute constant, regardless of its direction or profile.

Take smooth \(0\le\chi(x_1)\) supported in \((-1/8,1/8)\) with \(a=\int\chi\cos(2\pi x_1)>0\). Let \(f'\) be a periodic, mean-zero, piecewise constant function equal to zero for \(-2R<y<0\) and one for \(0<y<2R\), with finitely many other jumps away from those intervals. Mollify at radius \(\delta\) and take its mean-zero periodic primitive \(f_\delta\). The smooth vector field
\[
 b_\delta=(\chi f_\delta',-\chi'f_\delta)
\]
is divergence-free, has \(\|Db_\delta\|_1\le C_{R,\chi}\), and has \(\|\partial_1 b_{\delta,1}\|_\infty+\|\partial_2 b_{\delta,2}\|_\infty\le C_{R,\chi}\). But \(\Lambda_\delta(b_\delta)=a\log(R/(2\delta))\). Consequently for *every* global-shear plus Hajłasz decomposition \(b_\delta=\sum_j u_j+v\),
\[
 \sum_j\|Du_j\|_1+\|w_v\|_1 \ge c_{R,\chi}\log(R/(2\delta)).
\]
This also applies to countably many components converging in distributions with summable variations, by continuity for fixed cutoff of the test on \(L^1\) after subtraction of the means. The jump is localized in its tangential coordinate. The [coordinate estimate](anisotropic-components.md) still controls its contribution with uniform cost.

## Corrections to the constants in the Takagi test

In Carbon's [8-adic sharpness example](../carbon/takagi_and_pde_tests.md), use \(N_1=\lceil8/(3\theta s_1)\rceil\) to get the displayed geometric error \(9\theta^2/512\). With \(4/(3\theta s_1)\), the upper bound is \(9\theta^2/128\), too large for the stated margin. For a simple uniform upper bound on the minimizing jump, compare directly with the nearest \(N_j\)-lattice vertex \(p_j\), with \(h_0=|p_j-z_1|\le1/(2N_j)\). The fine waves all vanish at \(p_j\). At any competing \(p\) with \(\eta=|p-z_1|\), the saving in weights is therefore at most
\[
 W(p_j)-W(p)\le \theta^2\sum_{m<j}\min(1/2,N_m(\eta+h_0))
 \le\theta^2[C+\tfrac12\log_8^+(N_j(\eta+h_0))].
\]
Split where \(N_m(\eta+h_0)\) crosses one, and sum the geometric tail. For \(\eta/s\ge1\), \(s\in[s_j,4s_j/3]\), the corresponding increase in the geometric log is at least \(\log(\eta/s)-C\). Since \(N_j s\le C/\theta\) and \(\theta^2\log^+(1/\theta)\) is bounded, comparison yields \(\eta\le C s\) uniformly for \(0<\theta\le1\). This is all the lower bound on the angular integral needs. For \(J<K\lesssim J\) one can use the construction at \(K'=J\), which has the required bounded oscillation and gives the same lower bound up to constants. For small fixed \(K\), the uniform upper bound on the jump also follows directly from \(\operatorname{osc} W\le K/2\). The elementary errors do not affect the claimed sharp growth.

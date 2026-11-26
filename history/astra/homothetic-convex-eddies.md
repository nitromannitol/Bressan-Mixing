# A shape-independent endpoint bound for homothetic convex eddies

Let \(K\) be a smooth centrally symmetric convex planar body with center \(0\), and \(q_K\) its Minkowski gauge. In a cell consider \(b_t=J\nabla H_t\), \(H_t(x)=P_t(q_K(x))\), with smooth velocity and compact support in the cell. Here \(J\) is rotation through a right angle. The profile and its sign may vary arbitrarily in time. For its flow,
\[
 \int |DX_{\pm}-I|\,dx\le C\int_0^1\!\int |Db_t|\,dx\,dt.               \tag{1}
\]
\(X_+=X_1,\ X_-=X_1^{-1}\). The constant is independent of the body's aspect ratio, corner smoothing, size, and profile. The same statement holds simultaneously on disjoint such cells with outside velocity zero, by summing. In particular the endpoint has scale-free all-plans gain at most \(C\Psi(B)\) by the BV displacement bound, and the README mixing test implies \(1/e\le C_{\kappa,\kappa'}(1+B)\). [BV displacement and plan estimate](net-duality.md) · [Terminal-pair translation bound](pair-scales.md)

## Removing the eccentricity

Take \(p_1,p_2\in K\) maximizing the absolute determinant of the pair. In their coordinates \(K\) contains the unit \(\ell^1\) ball by central symmetry and lies in the unit \(\ell^\infty\) ball by maximality. Singular-value decomposition of the coordinate matrix and harmless rotations give \(K=L K_0\), \(L=\operatorname{diag}(a,b)\), \(a\ge b>0\), with
\[
 B_{1/\sqrt2}\subset K_0\subset B_{\sqrt2}.
\]
Choose oriented coordinates, absorbing any reflection into \(K_0\). For \(q=q_{K_0}\), \(1/\sqrt2\le|\nabla q|\le\sqrt2\) away from zero, since \(z\cdot\nabla q=q(z)\) and \(q\) is \(\sqrt2\)-Lipschitz. In normalized coordinates the velocity is \(v_t=J\nabla U_t(q)\) with \(U_t=P_t/\det L\), since \(J L^{-T}=LJ/\det L\). The level \(q\) is preserved. Its scalar multiplier \(U_t'(q)\) is constant along that level, so all the fields commute. The endpoint and its inverse are the time-one flows of \(v=\pm J\nabla U(q)\), where \(U=\int_0^1U_t\,dt\).

The normalized steady flow \(Y\) satisfies \(\int|DY-I|\le C\int |Dv|\). Indeed on each moving trajectory the speed ratio is the ratio of two values of \(|\nabla q|\), hence lies in \([1/2,2]\) for all times. In the transported frame the tangent stretch \(q_t\) and its reciprocal differ from one by at most \(C\int_0^t |Dv(Y_s)|ds\). The frame rotation obeys the same bound. The shear entry is at most \(C\int_0^t|Dv(Y_s)|ds\) by the frame identity with Jacobian one. Integrate by incompressibility. Where \(v=0\) on a positive-area set, \(Dv=0\) at a.e. density point and \(DY=I\) there. [Transported-frame identity (3)](transported-frame.md)

## A one-direction Hessian estimate

For every smooth radial profile \(U\) as above,
\[
 \int_{\mathbb R^2}|D^2[U(q)]|\,dz
 \le C\int_{\mathbb R^2}|\partial_{22}[U(q)]|\,dz .                    \tag{2}
\]
To see this, let \(f=U(q)\). At the upper intersection \(z_*\) of \(\partial K_0\) with \(z_1=1/4\), the outward unit normal \(n\) satisfies \(z_*\cdot n\ge1/\sqrt2\). Since \(|z_{*,2}|\le\sqrt2\), \(n_2\ge c>0\). The gauge gradient equals \(n/(z_*\cdot n)\) there. For every \(r>0\),
\[
 c|U'(r)|\le |\partial_2 f(rz_*)|\le \int_{\mathbb R}|f_{22}(r/4,y)|\,dy .
\]
The last step uses compact support of the gradient. Integrating \(r\) controls \(\int |U'|dr\) by \(C\|f_{22}\|_1\).

Convexity gives \(D^2q\ge0\), and homogeneity and the divergence theorem yield \(\int_{q<r}\operatorname{tr}D^2q\,dz=c_K r\) with \(c_K\le C\). For the last bound enclose \(K_0\) in a fixed disk, use positivity and integrate \(\Delta q\) over the disk, whose boundary flux is bounded by the uniform Lipschitz constant. The small circle around the origin contributes \(O(\text{radius})\). Thus \(\int |U'(q)|\operatorname{tr}D^2q\,dz\le C\int|U'(r)|dr\). Also \(\int_{q<r}q_2^2\,dz=c'_K r^2\) with \(c'_K\ge c>0\). In a fixed cone about the positive vertical axis the boundary normal obeys the same support inequality as at \(z_*\), and \(q_2\ge c\) throughout that cone. Its intersection with the inscribed disk has area bounded below. In particular
\[
 c\int r|U''(r)|dr
 \le\int |U''(q)|q_2^2 dz
 \le \int|f_{22}|dz+\int |U'(q)|q_{22}dz .
\]
Finally \(D^2 f=U''(q)\nabla q\otimes\nabla q+U'(q)D^2q\). The area of \(\{q<r\}\) is \(r^2|K_0|\), which completes (2).

Writing \(k=a/b\), we obtain
\[
 \begin{split}
 \int |DX_\pm-I|\,dx
 &\le (\det L) k\int|DY-I|\,dz
 \le C(\det L) k\int |D^2[U(q)]|\,dz\\
 &\le C(\det L)k\int_0^1\!\int |(U_t(q))_{22}|\,dz\,dt
 \le C\int_0^1\!\int |Db_t|\,dx\,dt .
 \end{split}
\]
Indeed \((L Dv_t L^{-1})_{12}=-k(U_t(q))_{22}\). This cancels the same eccentricity factor that arises on transforming the flow back. Each displacement is zero on its cell boundary. Smooth finite sums therefore have no additional boundary variation, and the countable bounded-action case follows by summing or by \(L^1\) convergence of finite displacements on the compact domain.

## The thin diagonal in a square eddy

For a smooth version take \(q_p=(x^{2p}+y^{2p})^{1/(2p)}\) and a smooth \(P\), flat near zero and outside a fixed square, with \(P'(r)=2r\) on a fixed subannulus. The action stays bounded by the convexity calculation above. At polar angle \(|\theta-\pi/4|\le c/p\) in that subannulus,
\[
 \arg\nabla q_p=\arctan((\tan\theta)^{2p-1}),\qquad
 |\dot\theta|=|P'(q_p)|q_p/|x|^2\asymp1 .
\]
The derivative of the first expression in \(\theta\) is comparable to \(p\) there. Thus \(W=|Db\,\widehat b|\ge |b\cdot\nabla\arg b|\gtrsim p\) on area \(\gtrsim1/p\), and its \(L\log L\) norm diverges at least as \(\log p\). Equation (1) gives a uniform BV estimate through this concentration, including after arbitrarily eccentric affine rescaling. This resolves the proposed square test by using the conserved level instead of stopping at an angular grid. General streamlines need not be homothetic.

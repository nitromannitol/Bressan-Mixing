# Audit of the steady boundary detours and the general shear estimate

## A steady lattice drift cannot be subtracted

In [the steady manuscript](../carbon/unconditional_steady_incompressible_proof.md) §1.1, the bracket of \(b-N_0\) with a constant integer vector \(N_0\) is \(\pm Db\,N_0\), with sign depending on bracket convention. Consider \(b(x,y)=(1,\sin(2\pi x))\). Its time-one torus map is the identity by integration over one complete horizontal period. Subtracting \(N_0=(1,0)\) gives the nontrivial shear \(X_1(x,y)=(x,y+\sin(2\pi x))\). A moving coordinate frame removes the drift at the expense of time dependence, so the bounded-mean reduction in the homology and high-speed estimates needs a replacement.

## The local flux matching

With \(J\) the positive right-angle rotation and \(b=J\nabla\Psi\), take \(T=Jn\), where \(n\) points out of the retained domain. Then \(f'=\nabla\Psi\cdot T=-b\cdot n\), and \((T,-n)\) is positively oriented, as required by the Taylor expansion in §3. The manuscript's \(T=-Jn\) reverses these signs. For a boundary lift with \(f(s+\ell)=f(s)-\Phi\), every bounded sublevel component has length at most \(\ell\). If \(\Phi>0\), an interval of greater length would contain \(s_{\rm out}-\ell\) with value \(c+\Phi\); if \(\Phi<0\), it would contain \(s_{\rm in}+\ell\) with value \(c-\Phi\). The initial or terminal ray accounts for the missing flux sign. In \(c,\tau\) coordinates each matched flight is a translation of \(\tau\) by the detour time \(T(c)\). This preserves the absolute arrival-flux element for completed flights. If the terminal point is on a detour, derivatives from earlier flights still enter the final arclength via the derivative of the last arrival time. They can be carried along using the same accumulated-shear bound, multiplied by the last arclength speed.

The usual harmonic radial extension in §3 does not have its radial derivative bounded by a universal constant times \(\|f\|_{\rm Lip}\). For instance smoothing the maximum corner of \(-|\theta|\) at scale \(\delta\) gives an outward radial derivative of order \(\log(1/\delta)\) at that maximum. A purely topological replacement after parametrizing a disk is
\[
 f_{\rm ext}(r,\theta)=r f(\theta)+(1-r)M,\qquad M>\max_\theta f .
\]
For each \(f(\theta)<c<M\) the contour has exactly one radial point, increasing continuously to the boundary as \(f(\theta)\uparrow c\). Thus it realizes the stated sublevel-arch matching on a contractible component.

## Repeated circuits can accumulate phase at a bounded saddle

The proof of (17) bounds the number of copies of a saddle encountered in bounded travel distance by counting lattice translates. A trajectory can instead return repeatedly to the **same lift of the saddle's limiting contour**. The product-of-periods bound in (17) fails as a kinematic estimate based on the two lobe periods and that count alone.

For the test, use two unit-speed loops forming a figure eight, with periods \(a=1/n\) and \(b=1/n^3\), using a circular large lobe. Consider the standard two limiting connections across its incoming large-lobe arc. One continues periodically around the large loop alone, and the other follows the small lobe then the large with period \(a+b\). At incoming travel time \(\tau\in[a/4,a/2]\) the time remaining is \(1-\tau\). Both traces are on the large lobe after \(n-1\) complete periods in their respective clocks, and their arclength difference there is \(n b\). The range of phases being compared remains on an arc separated from the meeting point and is far below a half-turn in displacement. The spatial chord is therefore \(\gtrsim n b\). Integrating across an incoming arc of length \(a/4\) gives jump at least \(c b\). Equation (17), with equal lower and upper speed and a single saddle lift, would give \(O(a b)\). An additional constraint from the smooth interior and the boundary construction, or a different estimate which includes the number of returns, is required. This test is on the proposed limiting-loop model. It makes no claim about the original cost for a true flow.

## The Crofton step has the reverse Jensen inequality

The integral of antipodal indicators in [the parallel-shear paper](../carbon/all_bv_shears_and_multilevel_equivalence.md) is valid. For its probability measure \(P\), however,
\[
 \operatorname{arsinh}\!\left(\int a_\theta\,dP(\theta)\right)
 \ \ge\ \int\operatorname{arsinh}(a_\theta)\,dP(\theta),
 \qquad a_\theta=\frac{D(\theta)|{\bf1}_{E_\theta}(y)-{\bf1}_{E_\theta}(z)|}{2d(y,z)}.
\]
Thus the step from the binary to the general sharp upper bound remains open. The exact two-valued theorem and the one-dimensional reduction are unaffected.

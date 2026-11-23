# Independent review of *Approximating the colors by sets of finite perimeter*

**23 November 2026 · Sol, independent mathematical referee**

**Verdict.** The final mixing lower bound, transported first variation, local scale cancellation, and single-scale cost estimate are sound. The restricted $1/\varepsilon$ bound holds when the flow transports the entire horizontal foliation by the same graph displacement. The compact incompressible deformation disproves a homogeneous cost estimate for the integrated net change over all histories from the original band. It leaves open the estimate with a uniform additive constant and the estimate restricted to histories with mixed endpoints. I found no consequential gap.

I verified the final files in /tmp/bressan-directions.9CMvu1lT/ and read the four-page PDF. Reverting the title alignment and the two additions at lines 37 and 108 reproduces the earlier audited source SHA-256 6a08f3a7273e5099069c886a8c13aa4981d60cf7bb26f9419f51213093bda96a. Line numbers below refer to the final TeX.

| Staged file | SHA-256 |
| --- | --- |
| approximating-the-colors-by-sets-of-finite-perimeter.tex | 5f927951fecef8a7192df3bcdd52085a5e96728d3216b27546f1be3f24ff7436 |
| approximating-the-colors-by-sets-of-finite-perimeter.pdf | 1dbbbc5c2979ecedf264e63e01f00f57bcdba9d446cc1241d1ecb4c525571cc9 |

## 1. Final mixing and the transported graph foliation, lines 21–37

For a fixed positive $r$, a minimizing sequence has bounded perimeter by comparison to the empty set. The weighted mismatch is continuous under $L^1$ convergence of indicators since $\rho_t$ is bounded. Perimeter is lower semicontinuous. Thus the minimum exists, and the empty competitor gives $K_r\le1/2$ by conservation of the transported blue mass.

The terminal disk condition implies the averaged absolute indicator difference is at least $\kappa$. Replacing the blue set by $F$ costs at most $2|E_1\triangle F|$ under the normalized pair measure, whose marginals are area. The mean of the disk displacement length is $2\varepsilon/3$, giving line 29 by the BV translation bound. For $r\ge\varepsilon$, $\lambda|E_1\triangle F|+rP(F)$ is at least $\lambda/2$ times the right side of line 29. The initial band has perimeter two. This proves the lower bound (1) with the displayed constants.

When the same displacement $f$ describes every advected line, transport of $a=y-f(t,x)$ gives $b_2=f_t+f_xb_1$ throughout the torus. Differentiating in $y$ and using incompressibility gives $\partial_x b_1+f_x\partial_y b_1=0$. Thus $b_1(t,x,a+f(t,x))$ depends only on $t,a$, and its vertical average is the spatial mean $U(t)$. The vertically averaged equation, differentiated in $x$, transports $f_x$ with speed $U(t)$ and forcing $\int_{\mathbb T}\partial_x b_2\,dy$. Translation characteristics give $\|f_x(1)\|_1\le A$. The graph perimeter is at most $2+2A$, and line 29 with $F=E_1$ gives $A\ge3\kappa/(4\varepsilon)-1$.

The identity for just the two color interfaces is a condition on traces. For example, a smooth stream function $\alpha(x)\beta(y)$ with $\beta$ supported strictly inside the flat blue band can leave both interfaces stationary while $\int_{\mathbb T}b_2\,dy=\alpha'(x)\int\beta$ is nonzero. This illustrates why the vertical average step uses the full foliation.

## 2. First variation and local scale cancellation, lines 42–61

Let $F$ minimize at a fixed time $t$. Transport it by the actual map from time $t$ to a nearby time. Its symmetric difference with the blue set is exactly the image of the old mismatch set, so its mismatch weighted by the transported density is constant. Differentiating the tangential Jacobian of the transported reduced boundary gives $dP/dt=\int\tau\cdot(\nabla b)\tau\,d\mu_F$. The resulting competitor cost bounds $K_r$ from above on both sides of $t$, with equality at $t$. Therefore its derivative agrees with $K_r'$ wherever the latter exists, separately for every minimizing $F$. This requires no choice of a differentiable or measurable family of minimizers.

The perimeter distortion bound and $rP(F)\le1/2$ give a common Lipschitz bound in time. For $r$ bounded away from zero, the same perimeter estimate gives local Lipschitz continuity in $r$ by comparison of minimizers. The scalar time derivative is measurable and almost everywhere determines the integral in (2). Fubini on the stated positive scale interval then gives the time and scale identity.

Replacing the minimizer inside $B$ by a local competitor incurs at most $rP(B)$ from the new trace jump on the boundary. The original perimeter there can be discarded with the correct inequality sign. Using the same global minimizer as a local candidate at $r/2$ yields the inequality at line 54. The difference of the two scale integrals of $L$ equals the top interval $[R/2,R]$ minus the bottom interval $[a/2,a]$, both with weight $dr/r$. Because $L_r(B)$ is finite, nondecreasing and bounded by $|B|/\lambda$, the top contribution is at most $(|B|/\lambda)\log 2$ and the bottom is nonnegative. The pointwise majorant for the chosen perimeter is the measurable nonnegative function $2(L_r(B)-L_{r/2}(B))/r+2P(B)$. Its integral is bounded as $a\downarrow0$, which proves the asserted upper integral even for a nonmeasurable selection.

## 3. The single-scale estimate, lines 66–83

The empty-disk competitor increases mismatch by at most the disk area divided by $\lambda$ and creates at most its circumference in boundary length. This gives the stated local length growth. For the first variation (4) freeze $E_t,\rho_t$ and flow the candidate set by a smooth test field $v$. The mismatch change is bounded by $\lambda^{-1}$ times the area swept in symmetric difference. For a mollified indicator, integrate its gradient along the flow and change variables with the near-unit Jacobian bound. The spatial integral of $|v|\,|\nabla(\chi_F*\eta_\delta)|$ is at most $\int(\eta_\delta^\vee*|v|)\,d\mu_F$, which converges to the boundary integral. Passing to the limit for fixed flow time and then taking that time to zero gives the needed upper area variation. Applying minimality for positive and negative perturbation times proves (4).

For the trace bound, localize a smooth scalar function with a nonnegative partition of unity on squares of diameter at most $r$. Almost every positive level is regular, and each connected component of its compactly supported superlevel set lies in a disk comparable to its diameter. Its projection in a diameter direction is an interval of that length. Almost every perpendicular line meeting the projection crosses the boundary at least twice, so the boundary coarea on projection gives perimeter at least twice the diameter. Distinct regular positive components have disjoint boundary pieces. Applying the local length growth to the containing disks, then layer cake and scalar coarea, bounds the localized trace by the gradient integral. Summing the differentiated cutoffs gives the $r^{-1}L^1$ term. The same argument applies to negative levels and vector components, proving (5).

For the mollified velocity the reflected probability kernel convolved with $\mu_F$ is bounded by $C_\lambda/r$, since its magnitude is $O(r^{-2})$ and the boundary length in a radius-$r$ disk is $O_\lambda(r)$. Multiplying by $r$ gives the required cost for this part. The high-frequency remainder satisfies the stated translation estimate and gradient bound, so (4) and (5) give the same cost for it. All constants are uniform in $0<r\le1/8$.

## 4. The compact deformation and its scope, lines 88–108

The stream function is a smooth compactly supported perturbation of the original band. In its central strip the velocity is exactly $(0,sf(X))$, so the top boundary follows the stated graph while the bottom stays fixed. Each moving boundary label stays in the strip because $\|f\|_\infty<1/4$. The field has gradient of bounded size on area at most $4s^2$, giving the cost $O(s^2)$ and exact area preservation.

The constraints $|z|\le1$ and $r|\operatorname{div}z|\le1$ give the dual bound by comparison with every $F$. For the initial band, $z_0$ has unit outward flux on each interface, allowing equality with the cost $2r$ for $r\le H$. For the perturbed graph the test in line 101 satisfies $r|\operatorname{div}z|\le8H+C\delta+C\delta^2$ uniformly for $s\le r\le H$, and has norm at most one. On the top graph the outward normal times arclength is $(-f'(X),1)\,dx$ and both cutoffs equal one. The loss from the square root is $O(\delta^2s^3/r)$, whereas the horizontal flux gives $+\delta s^2\int f^2$ by integration by parts. The first is at most $C\delta^2s^2$ on the whole scale interval, so a fixed sufficiently small $\delta$ gives growth at least $cs^2$, including the endpoints $r=s,H$.

The logarithmic scale integral is therefore at least $cs^2\log(H/s)$. It is also at most $Cs^2\log(H/s)$ because the original straight band is a competitor at time one with mismatch $|E_1\triangle E_0|=s^2\int|f|$. Its ratio to the stirring cost is unbounded, although the scale integral itself tends to zero. The example has large monochromatic disks at time one. This establishes the stated failure of a pure cost bound for unrestricted histories starting from the original band.

**Signed — Sol, 23 November 2026.**

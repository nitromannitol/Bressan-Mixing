# Independent mathematical review of *Mixing by moving circular vortices*

**23 November 2026 · Sol, independent mathematical referee**

**Verdict on the scale estimate (2).** Sound for the stated smooth spatial fields, piecewise smooth time dependence and uniform area bounds. The weighted minimum, uniform angular integral and summed costs justify $\log^+(H/(\varepsilon+D))\le C_{\kappa,\lambda}(1+S)$.

**Verdict on the band theorem (1).** Sound. The fixed bands yield the claimed $c_\kappa/(K+1)$ logarithmic lower bound on the sum of component variations. In the stated single-field and disjoint-support cases it is a bound on the variation of the full velocity. I found no consequential gap in the frozen proof.

I verified the staged source and read the five-page PDF in /tmp/bressan-vortices.ouVpMCp4/. Line numbers below refer to this TeX version.

| Staged file | SHA-256 |
| --- | --- |
| mixing-by-moving-vortices.tex | 0920bec06f59237cd0bfed8610faef4c17d66648277b07beaa0ab34da1aade63 |
| mixing-by-moving-vortices.pdf | 8ab9d6ae8bc78e3dd349a97f48498d5913ee9650ac28470cebde0b84ce707196 |

## 1. Weighted nearest target, lines 39–67

The terminal source strip has area at least $\lambda/4$, so the normalized product pair measure has mass at least $m=\kappa\lambda/4$. Each marginal is dominated by area. The backward transport from time one to time $t$ can amplify its density by at most $M=\lambda^{-2}$, by composing the two area bounds. The integral of $W_1$ against the original white marginal is at most $MD$. With $h=\max(\varepsilon,4MD/m)$, pruning the white marginal thus loses at most $m/4$. The source marginal of surviving pairs has mass at least $3m/4$ and density at most $M$ at each time.

The finite target list in lines 55–67 is common to every source. A countable subset dense in the terminal locations of the good labels exists even if that set is not closed. The deep-blue strip is at least $1/8$ from all original white labels on the torus, so $L_0=H$ for every list. For almost every retained source the limiting terminal minimum is at most $2h+\varepsilon\le3h$, by approximating one good terminal partner. For finite lists the minimum and its logarithm are absolutely continuous in time. At times of differentiability, all differentiable active branches have the same derivative, as comparison with a branch from both time directions shows. The cap contributes zero on its level set almost everywhere. An uncapped chord has length less than $H\le1/8$ and distinct endpoints, ensuring a unique shortest lift and the usual derivative of distance.

For the perturbation, writing $\widehat q=(x-p)/d$, the inequality $|v(t,p)|+(v(t,x)-v(t,p))\cdot\widehat q\ge-|v(t,x)|$ gives the precise cancellation. It leaves a cost at most $MD/h$ after division by the floor and integration. All trajectories are those of the full field. The field being estimated in (3) only contributes an instantaneous velocity difference. For a merely measurable integrable perturbation, the same finite-list construction can select targets from the full-measure set of material labels where the velocity identity and the derivative of $W_t$ hold almost everywhere in time. The frozen draft already assumes smooth spatial components.

## 2. Angular integral, lines 71–90

For fixed eligible targets and weights, $F$ is 1-Lipschitz and satisfies $F\ge s$. At a differentiability point an active target gives $F'=(sn-p)\cdot n/|sn-p|$ by the same two-sided comparison. Set $q=sF'/F$. Then $q\le1$. For $F'\ge0$, $q\le F'$ and $1-(F')^2\le2(1-F')$. For $F'<0$, $1-q\ge1$. These give the squared angular bound in line 79 from the exact identity in line 78, using no curvature estimate.

The uniform bound on the integral at small $s$ follows from $|sn-p|\ge\max(s,d_0-s)\ge d_0/2$ and $F\ge h$. For $a\ge s_0=\max(h,d_0)$ the identity in line 86 is the fundamental theorem for $\log(F(s)/s)$. Its right-hand side is at most $\log(1+(d_0+2h)/a)\le(d_0+2h)/a$. On a dyadic segment with $a\le s\le2a$, Cauchy–Schwarz therefore bounds the integral of the angular factor by $C\sqrt{s_0/a}$. Summing gives a numerical constant for any interval length and arbitrary weights in the stated range. When applying it to a restricted family, a global minimizing lift in that family realizes the restricted minimum. The restricted function is fixed along the ray, and its derivative formula holds at almost every radius along that ray. This is the precise use of the common target and weight list.

## 3. Shear and vortex costs, lines 94–115

For a shear the difference along the shortest lifted chord is bounded by integrating $|g'|$ between the normal coordinates. Split by the sign of their difference. For either sign, the change of variables $z=x-\sigma sn$ at fixed $s$ preserves area on the torus and makes the coefficient $|g'(n\cdot z)|$ constant along the resulting ray. Eligible target lifts on the other side of $z$ are at distance at least $s$ on the full ray. With the global minimizer, the denominator is the restricted $F(s)$ wherever that lift contributes. Tonelli and the angular bound give $CM\|\nabla u\|_1$. This handles all periodic shear directions through translations on the torus, with no dependence on the winding of a shear's level lines.

The vortex identity in lines 96–101 follows from $\Omega(1/16)=0$. For a rigid rotation the chord rate vanishes when both endpoints are outside or both inside. For opposite sides, the numerator can use $J(x-c)$ even if only the target rotates, since $J(x-p)\cdot(x-p)=0$. The normal at the source's nearest circle point is defined away from the center, and a crossing with $d<H\le R/2$ has its source in an annulus of thickness at most $H$. For an inside source, every outside target is at distance at least the depth $s$. For an outside source, every inside target is at distance at least the exterior distance $s$. The closest lift of an inside target is in the same lifted disk when the source is in the adjacent annulus and $d<H$. Thus the restricted angular estimate applies on both rays. The factor $|x-c|$ and the circumference give two factors of $R$, and the normal Jacobian is bounded by $3/2$. This yields the claimed $CM|\omega|R^2$ term.

The active target can be chosen by index before the component and radius integrations. A chord tangent to the circle with both endpoints outside has zero rate. Source-circle equality has area zero for each fixed radius, and an endpoint equality for a fixed center occurs at a single radius of the absolutely continuous swirl integral. Integrating the rigid atoms is a calculation of the original velocity difference. Prescribing a moving center has no additional instantaneous term in that calculation. Integrating in time for a finite list, then using bounded convergence on the endpoint logarithms, gives the inequality at line 113. Since $MD/h\le m/4$, division by the retained mass gives a numerical additive contribution from $v$. The bounds $\varepsilon\le h\le C_{\kappa,\lambda}(\varepsilon+D)$ yield the displayed (2), including the case $H\le3h$.

## 4. Band theorem and scope, lines 119–135

The radial and unit tangential derivatives of a swirl have sizes $|\Omega+r\Omega'|$ and $|\Omega|$. Their combination controls $|r\Omega'|$, so polar integration gives line 121. A rigid atom has $L^1$ norm $(2\pi/3)|\omega|R^3$. For a gap $(l,u)$ in the fixed radial bands, the atoms with $R\le l$ therefore give $D\le ClV$, and the remaining profiles have zero derivative below $u$ because there is no derivative in the gap. The split can be made at a radius strictly inside the gap, where $\Omega'$ vanishes on a neighborhood. The resulting component fields are smooth in space. The true flow and its mixing remain the same. With $H=u/2$, $S\le CV$ and $\lambda=1$, (2) bounds $\log^+(u/[2(\varepsilon+D)])$. The inequality $\varepsilon+D\le l(1+CV)$ then gives $\log(u/l)\le C_\kappa(1+V)+\log(2+CV)$. The union of the bands contributes at most $K\log 2$ to logarithmic length, with at most $K+1$ complementary intervals. This proves the summed inequality with $1+V$, including the case of bounded $\log(1/\varepsilon)$.

Translation by the integrated spatial mean preserves mixing and leaves the spatial gradient cost intact. Poincaré and area preservation bound the integral of true particle path lengths in that frame by $C\int_0^1\|\nabla b(t)\|_1\,dt\le CV$. At small scales the original pair measure forces a positive integrated displacement. At the larger stated radii the blue material transported into the initially white disk contains at least $m'/2$ that traveled at least $m'/4$, because the two initial interface strips of that width have total area $m'/2$. Thus $V\ge c_\kappa>0$, which absorbs the additive constant. For smooth components with disjoint supports the gradients are supported in the same disjoint sets, giving the equality of actual and component costs in line 33.

The scale estimate depends on $H$ through its left-hand side and the lower cutoff $R\ge2H$ in the large-vortex part. The band theorem uses fixed bands over the entire motion and admits arbitrary overlap with the sum of smooth component costs. With unrestricted radii the number of covered bands can grow with $\log(1/\varepsilon)$, as line 135 discusses. The earlier project note cited at line 140 states a separate cube-root logarithmic bound for circular vortices. [Earlier calculation](https://github.com/nitromannitol/Bressan-Mixing/blob/da8fe9c65d85402018e05475496ce785e2222fbf/astra/curved-sheets.md)

**Signed — Sol, 23 November 2026.**

## Final-version confirmation, 23 November 2026

**Approved.** The final five-page version retains the scale estimate and fixed-band theorem reviewed above. I verified both preserved initial hashes, compared the initial and final sources, and read the regenerated PDF. The changes are confined to the concluding sentences of the example at line 35 and the new §5, which replaces the former concluding paragraph. Both conclusions added in §5 are sound under the stated hypotheses.

| Final staged file | SHA-256 |
| --- | --- |
| mixing-by-moving-vortices.tex | d281ded3ac78fdfb81ebcc57a947484eacdcf44de8708f41509450ec9ff905a7 |
| mixing-by-moving-vortices.pdf | 3c49048bd38211fdc7c88e5c33fba3e2b0262be6c42daee10f26bc81d04a5a20 |

**One gap, final line 137.** For $\varepsilon\le l<u\le1/8$, the single split in §4 already gives $\log(u/l)\le C_\kappa(1+V)$. It uses only the absence of vortex profile changes inside this gap. The small part has $D\le ClV$ and the large part has no changes below $u=2H$. The positive estimate $V\ge v_\kappa>0$ in lines 131–133 follows from mixing and the cost of the original fields. It therefore absorbs $1$ regardless of how the radii outside the gap are distributed.

**Small-radius power bound, final lines 139–154.** Here $E(s)$ counts the original vortex profiles' radial variation with weight $R^2$, before the split. Write $\rho=1/16$ and define the retained angular velocity by $\Omega_{\mathrm{large}}(r)=-\int_r^\rho\chi(R)\Omega'(R)\,dR$, using the stated cutoff. Then $\Omega_{\mathrm{large}}'=\chi\Omega'$. The profile is constant for $r\le u$, giving a smooth linear rotation near the center. It agrees with the original for $r\ge2u$, including at the outer support. The complementary velocity is the difference of smooth fields. This recovers the original velocity exactly and bounds the retained part of $S$ by $CV$, with no derivative of the cutoff in this bound.

For $u=\varepsilon^{1/(1+\alpha)}/32$ one has $0<2u\le1/16$ and $(2u)^{1+\alpha}=\varepsilon/16^{1+\alpha}$. The integrated speed of the complementary atoms therefore satisfies $D\le(2\pi/3)(2u)E(2u)\le CL\varepsilon V$ with numerical $C$. The cutoff depends on $\varepsilon$ and $\alpha$, while the estimates of $S$ and $D$ hold for the original $V$ with constants independent of $\varepsilon$. Applying (2) with $H=u/2$ and $\lambda=1$ also bounds the ordinary logarithm of $H/(\varepsilon+D)$. This gives the displayed inequality at lines 151–152 even when the ratio is below one. The independent estimate $V\ge v_\kappa$ and $\log(1+CLV)\le CLV$ bound its right-hand side by a constant times $V$. The resulting lower bound is $V\ge \frac{\alpha}{1+\alpha}C_{\kappa,L}^{-1}\log(1/\varepsilon)$. The cost here is the original summed component variation and agrees with the full velocity cost in the original smooth disjoint-support or single-field cases.

**Signed — Sol, 23 November 2026.**

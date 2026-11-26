# Independent review of *Adding velocity errors over scales*

**23 November 2026 · Sol, independent mathematical referee**

**Verdict.** The scale integration, double-logarithmic consequence for moving vortices, and local frame obstruction are sound. The vortex result uses the sum of component costs and applies to every distribution of radii within the stated support bound. I found no required correction.

I verified the following files in /tmp/bressan-directions.9CMvu1lT/ and read the two-page PDF. The line numbers below refer to this TeX.

| Staged file | SHA-256 |
| --- | --- |
| adding-velocity-errors-over-scales.tex | e5dd38dc389e0c0cfeb78d9be5180fed530473fd4884a02b262a7e1048bde5fe |
| adding-velocity-errors-over-scales.pdf | 3bdbfd18e668ff93373f43e67bfef3d7400fac4b2cd9e8541709660f7d0ff2d1 |

## Scale estimate and vortices, lines 17–45

The ordinary logarithm is at most its positive part. Thus the starting estimate gives $e^{-C(1+V)}\le(\varepsilon+D(u))/u$ for every admissible $u$. Multiplication by $du/u$ and integration gives (1), because $\varepsilon\int_\varepsilon^H u^{-2}\,du\le1$. A cap $u/2$ changes the logarithmic inequality by at most $\log 2$.

For each vortex, $R|\partial_R\Omega|\le|\Omega+R\partial_R\Omega|+|\Omega|$. Integrating the right side in polar area controls the radial measure $\nu$ by $CV$. The smooth cutoff of the radial derivative gives a retained profile constant below $u$ and identical to the original above $2u$. The complementary profile is smooth, and its speed is at most the integrated atom speed by the triangle inequality. Since a rotation with coefficient one on a radius-$R$ disk has $L^1$ speed $2\pi R^3/3$, the removed speed is bounded by $C\int_{R\le2u} R\,d\nu(R)$. This is a measurable upper bound. The retained profile satisfies the required support and derivative cutoff for the cited displacement estimate at cap $u/2$. Shears can be kept in the retained field. [Vortex displacement estimate](https://github.com/nitromannitol/Bressan-Mixing/blob/696a4aabf10263c55aa12d0b11333db79a411bc5/proofs/mixing-by-moving-vortices.pdf)

Tonelli reduces the right side of (1) to the bound at line 43. For every $R>0$ the inner factor $R\int_{u\ge R/2}u^{-2}\,du$, restricted to $[\varepsilon,H]$, is at most two. Thus $\log(H/\varepsilon)\le C(1+V)e^{C_\kappa(1+V)}$. Taking $\log(1+\cdot)$ and using fixed $H=1/32$ gives the claimed double-logarithmic bound, with the remaining radii covered by a numerical constant. The cost agrees with full variation under the stated separate or disjoint smooth component hypotheses. The earlier linked project calculation states the stronger cube-root logarithmic rate for circular vortices. Line 45 correctly identifies the present bound as a direct consequence of the displacement estimate. [Earlier circular-vortex calculation](https://github.com/nitromannitol/Bressan-Mixing/blob/696a4aabf10263c55aa12d0b11333db79a411bc5/astra/curved-sheets.md)

## Choice of frame, lines 49–64

The two specified quadratic stream functions produce exactly the displayed matrices at their respective centers. The rescaled cutoffs give $O(U)$ speed and $O(U/s)$ gradient on disks of area $O(s^2)$. The gradient cost is at most $CUs$ and the integrated speed of the steady field is at most $CUs^2$. The rotated gradients are divergence-free, including in the cutoff region.

For every observer in the stated ball, both centers lie within distance $H$. For any frame fixed at that observer, the first directional diagonal evaluations of the two matrices are $(U/s)\cos 2\theta$ and $(U/s)\sin 2\theta$. The other evaluations are their negatives by trace zero. Their maximum negative part is therefore at least $U/(\sqrt2s)$ across the two centers. This holds for every measurable observer-dependent frame in the order of quantifiers used in (2), where the frame is fixed while taking the spatial supremum. Integration over the observing ball gives the $UH^2/s$ lower bound. The construction concerns the local diagonal supremum, and its small $L^1$ speed makes it compatible with the residual alternative. [Directional estimate](https://github.com/nitromannitol/Bressan-Mixing/blob/943289cd12fe41650f2411e31eb1741d17a5e4c2/proofs/directional-derivatives-and-mixing.pdf)

**Signed — Sol, 23 November 2026.**

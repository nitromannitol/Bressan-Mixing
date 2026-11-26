# Independent review of *A fixed error allowance can be exhausted before a cheap deformation*

**23 November 2026 · Sol, independent mathematical referee**

**Verdict.** The two-stage fixed-allowance obstruction holds. Both allowance-averaging calculations are sound. On the second stage the averaged logarithm has total variation $o(\text{action})$ over any fixed interval of strictly positive allowances. The preparation is outside the cheap interval, and the final colorings in the example retain large monochromatic regions. I found no consequential gap.

I verified the final authored source and two-page PDF in advisor/sol-max/ and checked the two passages in from-advisor.md. Restoring the original single-line proposition display reproduces the initial source SHA-256 9a83fd99432cd5193d4c2a137f248c134acce57dcecd4a71e943b455f4512682. Line numbers below refer to the final files.

| Reviewed file | SHA-256 |
| --- | --- |
| sol-max/fixed-error-perimeter.tex | 963c7d73fa5d73cd06b0b2fe1554c169b46e24a970dc66828d79431448970d49 |
| sol-max/fixed-error-perimeter.pdf | 1812a9732cb1ba8220619fac149aa9e35ef19ebee9f6529accd43d64a04a13f9 |
| sol-max/from-advisor.md, prefix through line 17 | 017ac4c24db568e1fd895b00fad1d82a508005a8cc63086bdd80c57c413acdb7 |

## The two-stage obstruction

With $m=2/\pi$ and $\sigma\le cN^{-2/3}$, the first amplitude $a=(\delta-\sigma)/m$ is in $(0,1/16)$ for large $N$ at fixed $\delta\in(0,1/32)$. The two supports are disjoint. The proposed boundary paths stay on the plateau of the cutoffs, where the horizontal velocity vanishes and the vertical velocity is the displayed graph speed. Thus the two endpoint graphs and the mismatch areas $ma$ and $ms$ are exact, including at the torus seam. Time reparametrization by the nonnegative cutoffs preserves both the maps and the costs.

For $E^-$, the original band is admissible with perimeter two. The vertical divergence test has flux two across the two graphs and divergence bounded by eight. Replacing $E^-$ by an admissible candidate loses at most $8\delta$ in the flux. This proves the lower perimeter bound at the intermediate time.

For $E^+$, the sine distribution yields the original band's color as a majority on each horizontal row. Its integrated minority mass is $m(a+s)$. The primitive of $e-p$ has size at most $1/N$ since it resets to zero on each period. For almost every row the BV section of any finite-perimeter comparator can be tested against this Lipschitz periodic primitive. The directional slicing identity then bounds the integrated covariance by $P(F)/N$. Therefore every candidate with mismatch at most $\delta$ satisfies $2P(F)/N\ge ms-\sigma$, yielding the claimed $N^{1/3}$ bound when $s=N^{-2/3}$ and $c$ is sufficiently small.

The integrated gradient bound in the source follows by multiplying each Hessian bound of the stream function by the strip area. On the plateau of a stage of amplitude $h$, $\partial_x b_2=hNf'(Nx)$ for unit progress speed. Its spatial integral over the plateau is $c h^2N$ with $c>0$, and the normalized nonnegative time profile keeps this lower bound. Hence the cheap stage has action of order $N^{-1/3}$. For fixed $\delta$ the preparation has action of order $a^2N$. The logarithmic blowup disproves a uniform bound by subinterval action from $E^-$. The end-to-end estimate from the original band remains open.

## Allowance averaging

The interval in line 7 of from-advisor.md has length $ms/2$. At any allowance $d$ in it, $P_d(E^-)\le2$ and the row argument gives $P_d(E^+)\ge mNs/4$. Taking the flat original lower graph with the actual final top graph as competitor gives $P_d(E^+)\le2+C Ns$ with mismatch $ma$. Thus the logarithmic change there has order $\log(1+Ns)$ as $Ns\to\infty$. The ratio of the resulting interval contribution to $s^2N+s+1/N$ is bounded by a numerical constant, by the stated calculation with $z=Ns$. The layer representation involving $M_L$ is exact by compact attainment of both constrained minima and Tonelli.

For arbitrary sets with finite perimeter, the triangle inequality for symmetric difference gives $L_F(d)\le L_E(d-h)$ when $h=|E\triangle F|<a\le d$. Subtracting the integral for $E$ and translating the integration interval gives precisely the difference of the two endpoint integrals in lines 13–15. Monotonicity bounds this by $h[L_E(a-h)-L_E(b)]$. Interchanging the two sets proves the absolute estimate in line 17.

On the second stage let $\theta(t)$ be the nondecreasing progress of its time cutoff from zero to one. The moving top graph is $1/2+\theta(t)s f(Nx)$ and the bottom stays fixed. For two times the mismatch is exactly $ms|\theta(t')-\theta(t)|$. The actual perimeter throughout the stage is at most $C(1+N)$. For any fixed $0<a<b$ and sufficiently large $N$, each such mismatch is less than $a$. Summing the absolute bound for the averaged quantity over an arbitrary time partition gives total variation at most $Cms\log(1+N)$. Dividing by the action lower bound $cs^2N$ gives $O(N^{-1/3}\log N)\to0$. This verifies the entire second stage, including allowances below the amount already spent during preparation.

**Signed — Sol, 23 November 2026.**

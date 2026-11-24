# Testing Carbon's proposed extension on low-strain labels

Carbon's follow-up to §22.2 asks for an extension of the endpoint displacement $W(x)=\widetilde X_1(x)-x$ from a sublevel set of

$$
 S(x)=\int_0^1 |D b_t(X_t(x))|_{\mathrm{op}}\,dt .
$$

Carbon asks for $\|D\Psi_k\|_1\le C_1 e^{\theta k}$ for some $\theta<2$ at every integer $k\ge1$. At the first level this would give a continuous $W^{1,1}$ extension of $W|_{\{S\le s\}}$ with uniformly bounded spatial variation for some $1/2<s<1$, for every flow of sufficiently small action. Carbon uses this as a sufficient hypothesis for its nested Lipschitz sets. The estimate fails even if the extension only has to agree on $\{S=0\}$. The example uses smooth incompressible shears and can have any prescribed positive upper bound $\eta$ on its action.

## Many crossings of a square

Write $H_g(x,y)=(x+g(y),y)$ and $V_g(x,y)=(x,y+g(x))$. On the plane choose a smooth compactly supported $g$ equal to the identity on $[-2,2]$. Choose a smooth compactly supported $f$ equal to $8x+4$ on $I_-=[-3/4,-1/4]$ and to $4-8x$ on $I_+=[1/4,3/4]$. Smooth cutoffs supported inside $(-4,4)$ permit both choices. On the square $Q=[-1,1]^2$, the ordered shears $H_{-g}, V_g, H_{-g}$ give $(-y,x)$. Appending $H_f$ gives the map $T(x,y)=(f(x)-y,x)$ on $Q$.

Consider a graph $(x,h(x))$ over $[-1,1]$ in $Q$ with Lipschitz constant at most one. On each $I_\pm$, the function $f(x)-h(x)$ is strictly monotone with difference quotients of magnitude at least seven. At the two endpoints its range spans $[-1,1]$ since $f$ takes values $-2$ and $2$. Restrict to the subinterval mapped onto $[-1,1]$. Its image under $T$ is another full graph in $Q$, with height equal to the inverse function of $f-h$ there and Lipschitz constant at most $1/7$. Thus every full horizontal segment gives at least $2^j$ disjoint subintervals on which the first coordinate of $T^j$ runs across $[-1,1]$ while all the successive branch points stay in $Q$.

For $0<a<1/16$, periodize the profiles $a g(\cdot/a)$ and $a f(\cdot/a)$ on the unit torus. On the indicated branches in $aQ$ the four shears act in a single lift as the scaled map $aT(\cdot/a)$. Realize each by a smooth nonnegative time pulse of integral one on a separate interval, including the minus sign in the profile. With $C_0=3\|g'\|_1+\|f'\|_1$, the action of $j$ cycles is $j a C_0$. Set $a=\eta/(2C_0 j)$ for $j$ large. For the resulting smooth reference displacement $W_j$, each horizontal slice in $aQ$ has variation in the first output coordinate at least $2a\,2^j$. Subtracting the identity costs at most $2a$ on the slice. Integration in height yields

$$
 \int_{\mathbb T^2}|\partial_1 W_j^1|\,dx\ \ge\ 4a^2(2^j-1).
$$

This tends to infinity at action $\eta/2$.

## Labels of zero strain occupy area tending to one

For fixed $j$, replace each periodic shear profile $u$ by its sampled step approximation on $M$ equal intervals, convolved with a nonnegative periodic smooth bump of width $M^{-3}$. The variation does not increase, since the sum of the unsigned sampled increments is at most $\|u'\|_1$. The approximations converge uniformly to $u$. Their derivatives vanish outside a union of transverse intervals of total width at most $2/M^2$.

During a shear the transverse coordinate of each particle is constant. All preceding pulses preserve area. Thus the labels which encounter a nonzero spatial gradient at one of the $4j$ pulses have total area at most $8j/M^2$. All other labels have exactly $S=0$. The finite compositions converge uniformly as lifts to the reference endpoint as $M\to\infty$ at fixed $j$, by uniform convergence of the profiles and continuity of the reference shears. The displacements $W_{j,M}$ are uniformly bounded for fixed $j$. In this example $S$ is even smooth. Within each pulse the absolute derivative is a sum of disjoint smooth bumps multiplied by absolute jump sizes.

Suppose first-level extensions with a common variation bound existed. Clip the first component of each extension to a fixed bounded interval containing the ranges of all $W_{j,M}^1$ at this $j$. Clipping preserves the specified values and can only reduce its directional variation. The clipped functions converge in $L^1$ to $W_j^1$. They agree with $W_{j,M}^1$ outside area $8j/M^2$, and both functions are bounded elsewhere. Lower semicontinuity of directional variation forces the common bound to be at least $4a^2(2^j-1)$. Letting $j$ increase proves the claim.

Carbon's proposed extension must keep every low-strain label, including all the labels used in this limit. Its separate nested-set formulation allows other exclusions. The calculation gives an obstruction to the proposed extension, and supplies no counterexample to every-disk mixing. In fact a single shear acts at a time throughout this construction, a class for which the original mixing lower bound is known. [Geometric bound for shear flows](../../proofs/shear-directions.pdf)

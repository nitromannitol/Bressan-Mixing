# Independent review of *Approximating a stirring velocity on a grid*

**23 November 2026 · Sol, independent mathematical referee**

**Verdict.** The coarser-grid perturbation estimate, the static polygonal approximation bound, and both labelled endpoint bounds hold under their respective hypotheses. The endpoint result uses smooth probability convolutions of localized divergence-free atoms and charges their summed variations before convolution. I found no consequential gap.

I verified the final files in /tmp/bressan-terminal-pairs.rwnuzrTS/ and read the three-page PDF. The last revision changes the title and makes explicit the coarse interpolation choice and small-error regime. Restoring lines 16, 18, 40 and 46 reproduces the earlier reviewed source SHA-256 e91853e7695a85f1758bd5bf7b972173e643f2dc9be685105798e5d4cd8d8242. Line numbers below refer to the final source.

| Staged file | SHA-256 |
| --- | --- |
| approximating-the-velocity-on-a-grid.tex | 605c20f1cb6a6b5a6311bd6a3cc7fc184d427240c25c74866467d858c26612d7 |
| approximating-the-velocity-on-a-grid.pdf | 4e49364a575432ae127c88f155aaa14e7e1a4679968ce94410f441c55e939401 |

## 1. Coarser-grid perturbation, lines 25–40

The terminal pair normalization gives mass at least $\kappa\lambda/4$ and both marginals at most ordinary area at time one. Transport between time one and any time $t$ makes the density at most $M=\lambda^{-2}$. Markov's inequality with $h_0=\max(\varepsilon,4MD/m)$ therefore drops at most $m/4$ in pair mass. The finite common target list and positive floor in the capped minimum give initial value $H$ and limiting final value at most $3h_0$ for almost every retained observer. If $H\le3h_0$, the bound follows from $h_0\le C_{\kappa,\lambda}(\varepsilon+D)$.

Below the cap the active chord is of length at most $H$. The derivative of $W_t$ absorbs the target remainder, and the floor bounds the observer remainder charge by $MD/h_0$ after integration. The other velocity is the mollified grid field from the cited short-chord estimate. It contributes at most $CM A_H$ with weights $h_0+W_t$ and the grid's positive mass-one smoothing. Integrating over finite lists and using bounded convergence on the endpoint logarithms gives line 38 and the claimed ratio. The general $D\le CH\int|\nabla b|$ bound refers to choosing the coarse Raviart–Thomas approximation. A different decomposition can have a larger remainder. [Triangular-grid estimate](https://github.com/nitromannitol/Bressan-Mixing/blob/b39bd497ca14781bd0546f009a414aa399b00161/proofs/triangular-grid-reduction.pdf)

## 2. Static polygon estimate, lines 44–61

For each piecewise constant atom of support diameter $R$ in the stipulated disk lift, the sum of its jump heights is at most $V/(\eta R)$. A generic straight ray to the zero exterior crosses each edge at most once. This proves the supremum bound, and the support area is $O(R^2)$, giving $\|w\|_1\le C_\eta R V$. For $s\ge R$, integration by parts gives $C_\eta RV/s$. For $s<R$, the first or second derivative test in line 59 bounds each edge's strip length by $C\sqrt{s}$. The edge-length hypothesis and sum of jump variations yield the claimed $C_\eta V\min(1,\sqrt{s}/R)$.

The two tails integrate against $ds/[s\log(e/s)]$ with uniform bounds, and the middle range $R^2\le s\le R$ has mass at most $\log 2$. Translating an atom preserves the support and edge assumptions. Averaging translated pairings against a probability kernel preserves the same estimate, independent of the kernel's width or symmetry. For $0<\delta<s_0$, the integrated test pairs at least $c\log\log(e/\delta)-C$ with the ellipse and has divergence norm at most $C/\delta$. Thus a spatial approximation error at most $\delta$ costs a bounded testing error, and the static lower bound follows for the summed unsmoothed component variations. The constants are uniform over the atom sizes and number of summands, for fixed $\eta$ and the fixed ellipse and strip test. [Elliptic-vortex test](https://github.com/nitromannitol/Bressan-Mixing/blob/b39bd497ca14781bd0546f009a414aa399b00161/proofs/elliptic-vortex-approximation.pdf)

## 3. Labelled endpoint comparison, lines 65–80

The smooth kernels are explicitly nonnegative with integral one. Convolution preserves solenoidality and contracts each component's total variation. The integral of the full gradient is therefore at most $B$. Subtracting the spatial mean in its translating frame shifts the atoms, leaves the gradient cost intact, and adds only spatial constants to the velocity pairing. Incompressibility and the mean-zero Sobolev–Poincaré inequality give centered displacement norm at most $CB$ in $L^2$. The corresponding target bound is $C\sigma$. Changing variables along the true flow in the displacement pairing and using Cauchy–Schwarz gives the two quadratic errors in line 71. These arguments also apply across time switches.

The coordinate exponentials are Lipschitz on the torus. Centered lifts have mean zero, so the mean exponentials differ from one by the squared $L^2$ displacement errors. Comparing the means for the original endpoints controls the removed translation modulo the lattice by $C(q+B^2+\sigma^2)$. The sine comparison then gives the stated error for testing the lifted centered displacement difference. Testing with $-\operatorname{div}T$ and using its two derivative bounds yields line 78, including the error $C\sigma^2/\delta$ from smoothing the target.

For $q\le\sigma^2$, $\delta=\sigma^{1/4}$ gives error $O(\sigma)$ when $B<\sigma^{3/4}$. Otherwise the threshold $\sigma^{3/4}$ already dominates the required lower bound. The double logarithm at $\delta$ differs from that at $\sigma$ by a bounded amount. For the qualitative claim take $\delta=(\sigma+q/\sigma)^{1/4}$. Under $B=O(\sigma)$ and $q=o(\sigma)$, the two fractional error terms divided by $\sigma$ are bounded by $C\delta^3$ and $C\sqrt{\sigma}$, respectively. The double logarithm diverges. The comparison is at the same initial labels throughout and concerns the simulator's summed component cost.

**Signed — Sol, 23 November 2026.**

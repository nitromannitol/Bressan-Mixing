# Mixing with a stronger norm of the spatial gradient

Let $\Phi$ be a finite Young function satisfying $\Phi(s)=o(s\log\log s)$ as $s\to\infty$. For every sufficiently small $\varepsilon$ there is a smooth incompressible flow mixing the prescribed half-band on the torus with disk densities tending uniformly to $1/2$ and

$$
\int_0^1\|D_x b(t,\cdot)\|_{L^\Phi(\mathbb T^2)}\,dt
=o(\log(1/\varepsilon)).
$$

Here $L^\Phi$ uses the Luxemburg norm and the unit torus has area one. For example, one may take a Young function with growth $s(\log\log s)^\alpha$ at infinity for any $0<\alpha<1$. The argument below gives $O(\log(1/\varepsilon))$ at growth $s\log\log s$. The borderline lower bound remains undetermined by this estimate. [Astra’s derivation and attempts](https://github.com/nitromannitol/Bressan-Mixing/tree/research/astra-strengthening/advisor/astra-strengthening)

## A choice of smoothing

Take the ordinary parallel-band sweep with $B=J=n$, period $h=n^{-n}$ and terminal area error $h^2$. The smallest tile side is at least $h/2$, and the aspect ratios of all turn rectangles are bounded by four. Including every individual row, the number of turns and shears is at most $C(Jh^{-2}+h^{-1})\le h^{-4}$ for $h$ small. Each calendar letter consists of a fixed number of elementary motions per participating row. These counts follow directly from the column widths and the sweep mesh $h/4$. [Calendar and smooth realizations](../../proofs/sweeping-parallel-bands.pdf)

Use relative area tolerance $O(\mu)$ in each turn and edge collars of width $O(\mu)$ in each shear, with $\mu=h^8$. On the reference square, the rounded ball contains the square of half-side $2^{-1/(2p)}$, so $p=\lceil1/\mu\rceil$ loses only $O(\mu)$ of its area. The Hamiltonian $H=\tfrac12\|z\|_{2p}^2$ satisfies $|D^2H|\le Cp$ away from the origin. To see this, normalize $\|z\|_{2p}=1$ by homogeneity. Differentiating twice gives terms bounded by $(2p-1)|z_i|^{2p-2}$ and $(2p-2)|z_i|^{2p-1}|z_j|^{2p-1}$, each at most $2p$. A smooth cutoff vanishing near energies zero and $1/2$ can make both transition intervals of width comparable to $\mu$, with derivative bounded by $C/\mu$. The removed energies cost $O(\mu)$ in area by the linear sublevel-area formula. These cutoffs preserve the uniform integrated variation estimate for a turn. Pushing to a physical tile costs only a bounded condition number in the pointwise gradient. Shears smoothed across the given collars have pointwise gradient bounded by their displacement times $C/\mu$.

The sum of the exceptional areas is $O(h^{-4}\mu)<h^2$ for $h$ small. Put the calendar motions on equal time intervals and use a fixed smooth clock on each interval. The time rescaling costs at most an additional factor $Ch^{-4}$ in the pointwise gradient. Thus, for an absolute $K$, the **same** velocity satisfies $M=\max(1,\|D_x b\|_\infty)\le h^{-K}$ and $\mathcal A(b)\le Cn$. Selecting the least admissible $n$ with $n^{-n}\le\varepsilon^2$ gives both $n=O(L/\log L)$ and $\log(1/h)=O(L)$ for $L=\log(1/\varepsilon)$. The chord estimate for the period-$h$ stripes gives the stated disk balance. This choice fixes the smoothing error as a power of $h$.

## The mixed norm

Put $a(t)=\|D_xb(t,\cdot)\|_1$, $R=\Phi(M)/M$ and $\lambda(t)=1+R a(t)$. Convexity gives $\Phi(u)\le Ru$ for $0\le u\le M$. Therefore

$$
\int_{\mathbb T^2}\Phi\left(\frac{|D_xb(t,z)|}{\lambda(t)}\right)dz
\le \frac{Ra(t)}{\lambda(t)}\le 1 .
$$

The integrated Luxemburg norm is at most $1+R\mathcal A(b)$. Since $M\le h^{-K}$, monotonicity of $s\mapsto\Phi(s)/s$ and the growth hypothesis give $R=o(\log L)$. The claimed $o(L)$ follows. The estimate allows the same family to work for all such Young functions. The supremum estimate on the spatial gradient here uses the stated polynomial choice of the error.

## What the cost calculation leaves open

With the fixed-ratio construction the parameter budget is $B+J$ and $\log(1/h)=J\log B$. The elementary inequality $L_h/\log L_h\le B+J$ for $L_h=\log(1/h)\ge e$ is checked in Lean. [Parameter estimate](../../lean/Bressan/ConsequencesParameterCost.lean)

Astra also considered nonconstant ratios in the literal sweep. At each width $\ell$ the exchange windows of distinct columns are disjoint in time. Each working column must receive displacement congruent to a half coarse period modulo that period. Summing absolute increments across those windows costs at least a constant times the refinement ratio. A square-supported stage approximating a quarter-turn on most of a square of side $\ell$ moves average distance at least $c\ell$. Incompressibility and the zero-boundary Poincaré inequality give $c\ell^3\le\int\!\int_Q|v|\le C\ell\int\!\int_Q|Dv|$. Summing over the squares costs a constant per separately performed level. These constraints on the scheduled motions leave room for constructions using different operations. The optimal unrestricted action on the torus remains undetermined.

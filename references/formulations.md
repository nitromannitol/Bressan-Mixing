# Which formulation does the counterexample address?

The theorem in the [manuscript](../proofs/mixing-a-half-band-on-the-torus.pdf) contradicts Conjecture 1 of Bressan and Conjecture 6.1 of Crippa and De Lellis. The latter explicitly restates the former. The four source PDFs cited below are included in this directory.

## Bressan’s original statement

See §2, pp. 3–4, especially the definition above Conjecture 1 and equations (2.2)–(2.3). [Bressan, *A lemma and a conjecture on the cost of rearrangements* (2003), PDF](bressan-2003.pdf)

| In Conjecture 1 | In the counterexample |
| --- | --- |
| The domain is the unit flat two-torus. Initially the lower half is one color. | The same torus and half-band are used. Including the boundary circles changes a null set, and a smooth area-preserving flow carries it to a null set. |
| A smooth velocity acts for one unit of time. At every intermediate time the area of the image of any measurable set lies between its area times $\kappa'$ and its area divided by $\kappa'$. | The smooth flow has Jacobian one for every time, so (2.2) holds with $\kappa'=1$. |
| At time one, the fraction of the first color lies in $[\kappa,1-\kappa]$ in **every** disk of radius $\varepsilon$. The number $0<\kappa<1/2$ is fixed independently of $\varepsilon$. | The construction gives both colors a fraction at least $1/(64\pi)$ in every such disk. This is one fixed admissible $\kappa$ along the entire sequence. |
| A positive constant depending only on $\kappa,\kappa'$ bounds the space-time integral of the spatial gradient from below by $C\lvert\log\varepsilon\rvert$. | The same integral divided by $\lvert\log\varepsilon_J\rvert$ tends to zero as $\varepsilon_J\to0$, with both parameters fixed. |

For these fixed parameters, any proposed positive constant is violated for all sufficiently large $J$. One fixed mixing fraction suffices because the conjecture asserts the bound for each admissible fraction. Bressan’s paper also contains a distinct Conjecture 2 about transporting two general sets. The comparison above concerns Conjecture 1.

## Bressan’s separation conjecture

Conjecture 2 on page 4 concerns sets $X,Y\subset\mathbb R^n$ of unit measure which admit a measure-preserving matching moving every point by at most $\varepsilon$. At the final time **every** point of the image of $X$ must have distance at least one from **every** point of the image of $Y$. Bressan proposes a lower bound $C|\log\varepsilon|$ for the full-space integrated gradient. [Original formulation, Conjecture 2](bressan-2003.pdf#page=4)

Theorem 2 of the planar paper takes $n=2$, $T=1$, and $Y=X+(0,\varepsilon)$ exactly. Both open sets have area one. The velocity is smooth and compactly supported in a box independent of $\varepsilon$, and the flow preserves the area of every measurable set at all times. Selection of matched pairs whose actual terminal heights lie in opposite coarse-band interiors gives the pointwise separation for every cross-pair. The action on all of $\mathbb R^2$ is $O(L/\log L)$ with $L=\log(1/\varepsilon)$. The terminal images lie on opposite sides of the fixed strip $-1/2<y<1/2$. A product construction gives the same conclusion in every fixed dimension at least two. The sets and the field may depend on $\varepsilon$, as permitted in Conjecture 2. [Planar manuscript](../proofs/separating-close-sets-in-the-plane.pdf) · [Independent checks](../advisor/orchestrator/euclidean-separation-review.md)

## The periodic lifts in Lean

The velocity is smooth in time and space, periodic in both spatial coordinates, and defined on the Euclidean covering plane. Its trajectories commute with integer translations and solve the time-dependent ODE. They therefore descend to the unique smooth flow on the compact torus. At every time the determinant is one. Change of variables for the descended diffeomorphism gives Bressan’s condition on the **images** of all measurable sets with $\kappa'=1$. Omitting the two boundary circles from the prescribed half-band changes its transported area by zero. The disk test uses the Euclidean quotient metric and the correct area $\pi\varepsilon^2$ even when the disk crosses a seam. The Frobenius norm is one choice of spatial matrix norm. Equivalence of matrix norms in two dimensions preserves the conclusion that the cost is $o(\log(1/\varepsilon))$. [Flow and cost definitions](../lean/Bressan/Statement.lean) · [Lifted disk measure](../lean/Bressan/RepairProjection.lean)

## Later formulations

- **Crippa and De Lellis.** Section 6, pp. 24–25, repeats the half-band, the all-time area bound (29), and the test on every disk. Conjecture 6.1 specifies $0<\varepsilon<1/4$, which holds eventually along the sequence. Their **Theorem 6.2** proves a different estimate with the spatial $L^p$ norm of the gradient for $p>1$. The counterexample controls the spatial $L^1$ cost. [*Estimates and regularity results for the DiPerna–Lions flow*, PDF](crippa-de-lellis.pdf)
- **Cooperman.** Definition 1, pp. 1–2 of the 2022 preprint, uses a signed half-band on a torus of side $2\pi$. Its mixing scale is the supremum of the radii of balls on which the absolute mean exceeds one half. For a density taking values $\pm1$, this threshold corresponds to a minority fraction of $1/4$. **Theorem 1** assumes the velocity is a shear at each time. Both constructions use rotations as well as shears. The first proof gives a smaller fixed fraction. The [parallel-band construction](../proofs/sweeping-parallel-bands.pdf) gives a fraction tending uniformly to one half at the prescribed radius, so it also gives the fixed minority fraction $1/4$ for all sufficiently small radii. [*Exponential mixing by shear flows*, PDF](cooperman-shears.pdf)
- **Brué, Colombo and Johansson.** Section 1.5, Theorem 1.5, (1.16) and Remark 1.6 concern a fixed time-periodic incompressible field. Their lower bound applies for $t\ge T$, where $T$ can depend on the field and the initial datum. Section 6.3, Theorem 6.2, (6.3) gives the geometric version for iterates. The finite-time counterexample takes a sequence of different fields and evaluates each at time one. [*Lyapunov exponents, entropy and mixing for DiPerna–Lions flows*, PDF](brue-colombo-johansson.pdf)

# References

This folder lists, with links, the five papers that the paper *A counterexample to Bressan's mixing conjecture* cites, and holds a note that compares Bressan's two conjectures with Corollary 2 of that paper and with Theorem 1 of the paper *Mixing at bounded speed and separating nearby sets in the plane*.

Bressan (2003) conjectured that mixing the lower half of the unit torus by a smooth flow of bounded compression, until every disk of radius $\varepsilon$ contains a fixed fraction of each color, costs at least a constant times $|\log\varepsilon|$. The cost is the space-time integral of the norm of the spatial gradient of the velocity. Bressan proved a discrete analogue of the bound, and the other three papers proved versions of it under additional hypotheses. The paper *A counterexample to Bressan's mixing conjecture* constructs, for every sufficiently small $\varepsilon$, an area-preserving flow that mixes at scale $\varepsilon$ at cost $O(\log(1/\varepsilon)/\log\log(1/\varepsilon))$. [Paper](../history/proofs/sweeping-parallel-bands.pdf)

## Papers cited

| Link | Reference | Use |
| --- | --- | --- |
| [arXiv:math/0302228](https://arxiv.org/abs/math/0302228) | Alberto Bressan, *A lemma and a conjecture on the cost of rearrangements*, Rend. Sem. Mat. Univ. Padova 110 (2003), 97–102. | Section 1 proves that sorting a row of black and white books, by exchanging adjacent blocks at a cost equal to their combined length, costs at least $C_\kappa|\log\varepsilon|$ when every segment of length $\varepsilon$ contains at least a fraction $\kappa$ of each color. Section 2 states Conjecture 1, on mixing the lower half of the torus, and Conjecture 2, on separating two nearby sets in $\mathbb R^n$. |
| [doi:10.1515/CRELLE.2008.016](https://doi.org/10.1515/CRELLE.2008.016) | Gianluca Crippa and Camillo De Lellis, *Estimates and regularity results for the DiPerna–Lions flow*, J. Reine Angew. Math. 616 (2008), 15–46. | Section 6 restates Bressan's Conjecture 1 as Conjecture 6.1, with the range $0<\varepsilon<1/4$. Theorem 6.2 proves the logarithmic lower bound when the spatial gradient is measured in $L^p$ for some $p>1$. |
| [arXiv:1612.03431](https://arxiv.org/abs/1612.03431) | Mahir Hadžić, Andreas Seeger, Charles K. Smart and Brian Street, *Singular integrals and a problem on mixing flows*, Ann. Inst. H. Poincaré C Anal. Non Linéaire 35 (2018), no. 4, 921–943, [doi:10.1016/j.anihpc.2017.09.001](https://doi.org/10.1016/j.anihpc.2017.09.001). | Theorem 1.1 bounds the change of a Bianchini seminorm of a characteristic function by the integral in time of the local Hardy space $h^1$ norm of the gradient, and Corollary 1.2 deduces the logarithmic lower bound for that norm. Section 6 shows that the underlying singular-integral estimate fails for the $L^1$ norm and proposes a discrete problem. Theorem 7.1 proves the logarithmic lower bound for compositions of quarter turns of squares. |
| [arXiv:2206.14239](https://arxiv.org/abs/2206.14239) | William Cooperman, *Exponential mixing by shear flows*, SIAM J. Math. Anal. 55 (2023), no. 6, 7513–7528, [doi:10.1137/22M1513861](https://doi.org/10.1137/22M1513861). | Theorem 1 proves the logarithmic lower bound for the $L^1$ norm of the gradient when the velocity is a shear at every time. Definition 1 defines the geometric mixing scale used there. |
| [arXiv:2510.02921](https://arxiv.org/abs/2510.02921) | Elia Brué, Maria Colombo and Carl Johan Peter Johansson, *Lyapunov exponents, entropy and mixing for DiPerna–Lions flows*, arXiv:2510.02921 (2025). | Theorem 1.5 and its consequence (1.16) give a lower bound on mixing at large times for a fixed divergence-free field that is periodic in time and lies in $W^{1,p}$ for some $p>1$. Remark 1.6 gives the version for the geometric mixing scale. |
| [formulations.md](formulations.md) | Comparison note, in this folder | It quotes Bressan's two conjectures and compares their hypotheses and conclusions with the theorems on the torus and in the plane, and with the formulations of Crippa and De Lellis, of Cooperman, and of Brué, Colombo and Johansson. It also states which statements the Lean proof covers. |

## Cited by Mixing by turns and shears in two directions

The paper [*Mixing by turns and shears in two directions*](../proofs/turns-and-shears-two-directions.pdf) also cites the following paper and two books: Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), Theorem 3.9 (change of variables for Lipschitz maps), and Folland, *A Guide to Advanced Real Analysis* (2009), Proposition 3.18 (a function of bounded variation has at most countably many discontinuities).

| Link | Reference | Use |
| --- | --- | --- |
| [doi:10.1112/S0024609396002081](https://doi.org/10.1112/S0024609396002081) | Loukas Grafakos and Stephen Montgomery-Smith, *Best constants for uncentred maximal functions*, Bull. London Math. Soc. 29 (1997), 60–64. | Lemma 1, the rising sun lemma: for $0\leq f\in L^1(\mathbb R)$ and $\lambda>0$, the set where the right maximal function exceeds $\lambda$ has measure $\lambda^{-1}$ times the integral of $f$ over it. It gives the one-sided maximal inequality used in Section 4. |

## Works cited only in the research before the counterexample

The research record in [history/](../history/README.md) cites the following works. They are not needed for the counterexample.

| Reference | Where it is cited |
| --- | --- |
| Bianchini and Bonicatto (2020), *A uniqueness result for the decomposition of vector fields in* $\mathbb R^d$ ([manuscript](https://people.sissa.it/~bianchin/Papers/Linear_Transport/weak_Bressan_conj_master.pdf)) | Theorems 9.6 and 11.6 and Proposition 9.8, in the proof that the cost tends to infinity. [qualitative-cost.pdf](../history/proofs/qualitative-cost.pdf) |
| Bianchini and Zizza (2021), *Properties of mixing BV vector fields* ([arXiv:2110.03581](https://arxiv.org/abs/2110.03581)) | Section 5.4, in the proof on reproducing particle positions by rotations of rectangles. [rectangle-turns-and-particle-positions.pdf](../history/proofs/rectangle-turns-and-particle-positions.pdf) |
| Bonicatto and Marconi (2019), *Regularity estimates for the flow of BV autonomous divergence free vector fields in* $\mathbb R^2$ ([arXiv:1910.03277](https://arxiv.org/abs/1910.03277)) | Theorem 1.3, as context for steady flows. [steady-hamiltonian-mixing.md](../history/advisor/steady-hamiltonian-mixing.md) |
| Izosimov, Khesin and Mousavi (2016), *Coadjoint orbits of symplectic diffeomorphisms of surfaces and ideal hydrodynamics* ([Numdam](https://numdam.org/articles/10.5802/aif.3066/)) | Section 3, on Reeb graphs of functions on surfaces, in the proof for steady flows of mean zero. [steady-zero-mean.pdf](../history/proofs/steady-zero-mean.pdf) |
| Seis (2013), *Maximal mixing by incompressible fluid flows* ([arXiv:1309.0556](https://arxiv.org/abs/1309.0556)) | As context for logarithmic costs on pairs of particles, in the calculation for a shear with two displacements. [two-valued-shears.pdf](../history/proofs/two-valued-shears.pdf) |

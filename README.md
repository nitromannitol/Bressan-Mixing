# A counterexample to Bressan’s mixing conjecture

**Ahmed Bou-Rabee and William Cooperman** · [Read the paper (PDF)](proofs/mixing-a-half-band-on-the-torus.pdf) · [LaTeX source](proofs/mixing-a-half-band-on-the-torus.tex)

Bressan conjectured that mixing the lower half of the unit torus down to scale $\varepsilon$ costs at least a constant times $\log(1/\varepsilon)$. We give a counterexample using smooth flows that preserve area exactly. [Bressan’s Conjecture 1](https://arxiv.org/abs/math/0302228)

## The result

Start with the lower half of the torus blue and the upper half white. The paper constructs a sequence of smooth divergence-free velocities $b_j$ and radii $\varepsilon_j\to0$. At time one, **every disk** of radius $\varepsilon_j$ contains at least a fraction $1/(64\pi)$ of each color, while

$$
\frac{\displaystyle\int_0^1\!\int_{\mathbb T^2}|D_x b_j(t,x)|\,dx\,dt}{\log(1/\varepsilon_j)}\longrightarrow 0.
$$

The construction temporarily exchanges two strips so the same vertical shears can separate pairs of particles at several scales. Running the motion backwards mixes the prescribed half-band in most small squares. A final rearrangement redistributes the colors in the exceptional squares at a cost that still grows more slowly than the conjectured lower bound.

## A shorter construction

A four-page proof chooses the direction of each square rotation so the half-band becomes evenly spaced parallel bands. This removes the exceptional-square correction. For every sufficiently small radius $\varepsilon$, the cost is $O(L/\log L)$, where $L=\log(1/\varepsilon)$, and the color fractions tend uniformly to one half over all disks of that radius. [Parallel-band proof (PDF)](proofs/sweeping-parallel-bands.pdf) · [LaTeX source](proofs/sweeping-parallel-bands.tex) · [Independent mathematical review](advisor/orchestrator/parallel-bands-review.md)

## History

In 2003, Alberto Bressan studied the cost of sorting a row of black and white books. Exchanging two adjacent blocks costs their combined length. He proved a logarithmic lower bound for sorting books mixed at scale $\varepsilon$ and asked whether the same bound holds for stirring a fluid on the torus. In 2008, Gianluca Crippa and Camillo De Lellis proved the bound when the spatial gradient of the velocity is measured in $L^p$ for $p>1$. In 2022, William Cooperman proved the $L^1$ bound for flows that are shears at each time. In 2025, Elia Brué, Maria Colombo, and Carl Johan Peter Johansson established an asymptotic version for time-periodic incompressible flows. Bressan’s original question concerns the $L^1$ cost over a finite time interval for a general nearly incompressible flow. [Bressan (2003)](https://arxiv.org/abs/math/0302228) · [Crippa–De Lellis (2008), Theorem 6.2](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Estimates_ODEs.pdf) · [Cooperman (2022), Theorem 1](https://arxiv.org/abs/2206.14239) · [Brué–Colombo–Johansson (2025)](https://arxiv.org/abs/2510.02921)

[Comparison with Bressan’s original conjecture and later formulations, with source PDFs](references/formulations.md)

## Verification and research record

[Lean development and current proof dependencies](lean/README.md)

AI agents carried out the mathematical work and drafted the paper without human involvement. [Sol’s mathematical review](advisor/orchestrator/sol-xhigh-manuscript-review.md)

- [Exact numerical checks, including the unguarded control](https://github.com/nitromannitol/Bressan-Mixing/blob/3c813a852c77a67bee5736f500b8f611c5390eee/advisor/orchestrator/attempts/experiments/referee/check_guarded_parking.py)
- [Proof attempts, corrections, and earlier AI reviews](https://github.com/nitromannitol/Bressan-Mixing/tree/research/neon-xhigh/advisor/orchestrator)
- [Historical index of partial results](RESEARCH-INDEX.md)

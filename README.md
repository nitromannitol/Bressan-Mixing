# A counterexample to Bressan’s mixing conjecture

**Ahmed Bou-Rabee and William Cooperman** · [Four-page proof (PDF)](proofs/sweeping-parallel-bands.pdf) · [LaTeX source](proofs/sweeping-parallel-bands.tex) · [Lean theorem](lean/Bressan/Counterexample.lean)

Bressan conjectured that mixing the lower half of the unit torus down to scale $\varepsilon$ costs at least a constant times $\log(1/\varepsilon)$. We construct smooth flows that preserve area at every time and mix this half-band at a smaller cost. [Bressan’s original Conjecture 1, §2](references/bressan-2003.pdf)

## The result

Write $L=\log(1/\varepsilon)$. For every sufficiently small $\varepsilon$ there is a smooth divergence-free velocity $b$ on the unit torus with

$$
\int_0^1\!\int_{\mathbb T^2}|D_x b(t,x)|\,dx\,dt \le C\frac{L}{\log L}.
$$

As $\varepsilon\downarrow0$, the time-one color fractions tend to one half uniformly over **all disks** of radius $\varepsilon$. In particular, a fixed minority fraction of $1/4$ works as $\varepsilon\downarrow0$, while the ratio of the cost to Bressan’s proposed lower bound tends to zero. More precisely, for each fixed $q>0$ a single flow achieves density error at most $\varepsilon^q$ on all disks with radii between $\varepsilon$ and $1/2$, at cost $O_q(L/\log L)$.

The construction uses vertical shears at several scales. Choosing the direction of each square turn according to its incoming color makes the ideal rearrangement produce parallel horizontal bands. Two direct translations at the end of each scale handle the seam. Smooth area-preserving flows approximate these operations to arbitrarily small area error at the same uniform cost. [Four-page proof](proofs/sweeping-parallel-bands.pdf) · [Mathematical review and numerical checks](advisor/orchestrator/parallel-bands-review.md)

Lean proves the counterexample and its every-radius form. The declarations are `Bressan.counterexample`, `Bressan.no_logarithmic_lower_bound` and `Bressan.all_small_radii`. [Formal proof](lean/Bressan/Counterexample.lean) · [Statements and build instructions](lean/README.md)

One can also choose a single family whose disk density error eventually falls below every fixed power of $\varepsilon$, uniformly over the same radius interval, while the action remains $o(L)$. [Lean proof of superpolynomial accuracy](lean/Bressan/ConsequencesSuperpolynomial.lean)

The same construction also resolves Bressan’s Conjecture 2 in the plane. For each sufficiently small $\varepsilon$ a bounded open set of area one and its exact translate by $(0,\varepsilon)$ can be moved a full unit apart by a smooth, area-preserving flow at the same cost $O(L/\log L)$. The two images lie in the prescribed half-planes $y<-1/2$ and $y>1/2$. Taking products gives the corresponding result in each fixed dimension at least two. The proof first builds a torus mixer with maximum speed $1/4+o(1)$ in unit time. The limiting speed $1/4$ is sharp. [Two-page proof](proofs/separating-close-sets-in-the-plane.pdf) · [Source](proofs/separating-close-sets-in-the-plane.tex) · [Independent mathematical review](advisor/orchestrator/euclidean-separation-review.md)

The torus counterexample persists for spatial gradient norms slightly stronger than $L^1$, including growth $s(\log\log s)^\alpha$ at infinity for any $0<\alpha<1$. [Stronger gradient estimates](advisor/orchestrator/stronger-gradient-norms.md)

The earlier six-page proof separates pairs of particles at several scales and redistributes color in exceptional squares. It already gives a counterexample for a sequence of radii. [Six-page proof (PDF)](proofs/mixing-a-half-band-on-the-torus.pdf) · [LaTeX source](proofs/mixing-a-half-band-on-the-torus.tex)

## History

In 2003, Alberto Bressan studied the cost of sorting a row of black and white books. Exchanging two adjacent blocks costs their combined length. He proved a logarithmic lower bound for sorting books mixed at scale $\varepsilon$ and asked whether the same bound holds for stirring a fluid on the torus. In 2008, Gianluca Crippa and Camillo De Lellis proved the bound when the spatial gradient of the velocity is measured in $L^p$ for $p>1$. In 2022, William Cooperman proved the $L^1$ bound for flows that are shears at each time. In 2025, Elia Brué, Maria Colombo, and Carl Johan Peter Johansson established an asymptotic version for time-periodic incompressible flows. Bressan’s original question concerns the $L^1$ cost over a finite time interval for a general nearly incompressible flow. [Bressan (2003)](https://arxiv.org/abs/math/0302228) · [Crippa–De Lellis (2008), Theorem 6.2](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Estimates_ODEs.pdf) · [Cooperman (2022), Theorem 1](https://arxiv.org/abs/2206.14239) · [Brué–Colombo–Johansson (2025)](https://arxiv.org/abs/2510.02921)

[Comparison with Bressan’s original conjecture and later formulations, with source PDFs](references/formulations.md)

## Verification and research record

AI agents carried out the mathematical work and drafted the paper without human involvement. [Sol’s mathematical review](advisor/orchestrator/sol-xhigh-manuscript-review.md)

- [Astra’s five-page strengthening manuscript](advisor/astra-strengthening/2026-11-25-strengthening.pdf), [LaTeX source](advisor/astra-strengthening/2026-11-25-strengthening.tex), and [dated proof attempts](advisor/astra-strengthening/2026-11-25-attempts.md)
- [Original simplification rounds and referee correspondence](https://github.com/nitromannitol/Bressan-Mixing/tree/research/astra-simplification/advisor/astra-simplification) · [Earlier manuscript and formalization drafts](https://github.com/nitromannitol/Bressan-Mixing/tree/research/neon-xhigh/advisor/orchestrator/manuscript-history)
- [Exact numerical checks, including the unguarded control](https://github.com/nitromannitol/Bressan-Mixing/blob/3c813a852c77a67bee5736f500b8f611c5390eee/advisor/orchestrator/attempts/experiments/referee/check_guarded_parking.py)
- [Proof attempts, corrections, and earlier AI reviews](https://github.com/nitromannitol/Bressan-Mixing/tree/research/neon-xhigh/advisor/orchestrator)
- [Historical index of partial results](RESEARCH-INDEX.md)

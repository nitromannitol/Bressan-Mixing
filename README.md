# A candidate counterexample to Bressan’s mixing conjecture

**Ahmed Bou-Rabee and William Cooperman** · [Read the paper (PDF)](proofs/mixing-a-half-band-on-the-torus.pdf) · [LaTeX source](proofs/mixing-a-half-band-on-the-torus.tex)

Bressan conjectured that mixing the lower half of the unit torus down to scale $\varepsilon$ costs at least a constant times $\log(1/\varepsilon)$. The paper gives a complete proposed counterexample, already for smooth flows that preserve area exactly. [Bressan’s Conjecture 1](https://arxiv.org/abs/math/0302228)

## The result

Start with the lower half of the torus blue and the upper half white. The paper constructs a sequence of smooth divergence-free velocities $b_j$ and radii $\varepsilon_j\to0$. At time one, **every disk** of radius $\varepsilon_j$ contains at least a fraction $1/(64\pi)$ of each color, while

$$
\frac{\displaystyle\int_0^1\!\int_{\mathbb T^2}|D_x b_j(t,x)|\,dx\,dt}{\log(1/\varepsilon_j)}\longrightarrow 0.
$$

The construction temporarily exchanges two strips so the same vertical shears can separate pairs of particles at several scales. Running the motion backwards mixes the prescribed half-band in most small squares. A final rearrangement redistributes the colors in the exceptional squares at a cost that still grows more slowly than the conjectured lower bound.

## Verification and research record

AI agents carried out the mathematical work and drafted the paper without human involvement. A fresh GPT-6.2 Sol session at xhigh effort independently checked the published proof and reported no mathematical error or missing necessary implication. Human peer review remains outstanding. [Sol’s mathematical review](advisor/orchestrator/sol-xhigh-manuscript-review.md)

- [Exact numerical checks, including the unguarded control](https://github.com/nitromannitol/Bressan-Mixing/blob/3c813a852c77a67bee5736f500b8f611c5390eee/advisor/orchestrator/attempts/experiments/referee/check_guarded_parking.py)
- [Proof attempts, corrections, and earlier AI reviews](https://github.com/nitromannitol/Bressan-Mixing/tree/research/neon-xhigh/advisor/orchestrator)
- [Historical index of partial results](RESEARCH-INDEX.md)

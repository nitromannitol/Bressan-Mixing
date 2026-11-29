# Rotations and shears in every rational direction

## Setting

Torus T² = R²/Z², lower half A = {0 ≤ x₂ < 1/2}. A set E is κ-mixed at scale ε if every ball B of radius ε satisfies κ|B| ≤ |B ∩ E| ≤ (1−κ)|B|.

Moves, each an area-preserving map of T²:

- **Rotation.** A rigid rotation, by any angle, of a region of diameter s onto itself, fixing the rest of the torus: for example a square of side s by a quarter turn, a rectangle with longer side s by a half turn, or a disk of diameter s by any angle. The region is taken with diameter less than 1, so that it lifts to the plane. Cost s².
- **Shear in the rational direction v.** For a primitive integer vector v = (p, q) and v⊥ = (−q, p), the map x ↦ x + g(v⊥·x) v, where g: R/Z → R has bounded variation. It is the time-one map of the divergence-free field x ↦ g(v⊥·x) v. Cost |v|² TV(g), which is the L¹ norm of the gradient of that field. For v = (0, 1) this is the vertical shear x ↦ (x₁, x₂ + g(−x₁)) with cost TV(g).

The cost of a composition is the sum of the costs of its moves.

## What is known (in this repository)

- `paper/bressan.tex`. Proposition 1.2 constructs a composition of quarter turns of squares and vertical shifts of strips (a special case of vertical shears) of cost M that carries A to stripes of period e^{−cM log M}, so A is mixed at scale e^{−cM log M}. Section 3 and Proposition A.2 prove the matching lower bound for quarter turns of squares and vertical shifts: mixing at scale ε needs cost at least c κ log(1/ε)/log log(1/ε). The proof follows the logarithm of a distance in which vertical distances are divided by 1 + log(1/ε).
- `proofs/turns-and-shears-two-directions.tex` (formalized in `lean/`, namespace `Bressan.TwoDirections`). The same lower bound for quarter turns of squares, half turns of rectangles, and horizontal and vertical shears. The weighted-distance trick no longer works there, and the proof is different. Read it closely.
- `proofs/turns-and-shears.tex` is the longer paper on turns and vertical shears.
- For general smooth incompressible flows, the optimal mixing scale is open: it lies between exp(−e^{CM}) (proved in this repository, `proofs/double-logarithmic-lower-bound.pdf`) and e^{−cM log M}. Every divergence-free field on T² is a superposition of shear flows in rational directions (its Fourier modes), but writing a flow as a sequence of shears may cost much more than the flow.
- Cooperman, *Exponential mixing by shear flows* (SIAM J. Math. Anal. 2023), proves an exponential lower bound for shear flows whose direction may change in time.

## Questions

1. Does the lower bound cost ≥ c(κ) log(1/ε)/log log(1/ε) hold for compositions of rotations and shears in **all** rational directions, with the costs above? If not in this generality, does the exponential lower bound cost ≥ c(κ) log(1/ε) / something weaker hold?
2. Or is there a construction, using shears in many directions (possibly with |v| growing), that mixes faster than e^{−cM log M}, for example at scale e^{−M^{1+δ}} or exp(−e^{cM})?
3. How close is this class to general flows? Can every smooth incompressible flow of cost M be approximated, outside a set of small area, by such a composition of cost at most C M, or C M polylog(M)? If so, which way does that cut for questions 1 and 2?
4. Intermediate cases worth settling: every rotation together with horizontal and vertical shears; a fixed finite set of shear directions (constants depending on the set); directions with |v| ≤ K.

## Goal

The most beautiful true theorem in this direction that the authors could state and cite: as general and as clean as possible, with a short proof. The ideal is a statement of the form "for compositions of rotations and shears in arbitrary rational directions, mixing up to scale ε costs at least c(κ) log(1/ε)/log log(1/ε)", which together with the construction would say that this rate is optimal among all such compositions. If that is false, find the cleanest correct statement and the counterexample that limits it.

## How to work

- Write complete, rigorous arguments. Separate clearly what is proved, what is conjectured, and what is only heuristic. A clean counterexample or a clean reduction to the general open problem is as valuable as a proof.
- Prefer short proofs. Never reprove a standard fact: cite it with a precise locator.
- Write only in this folder: `NOTES.md` as you go (findings, failed approaches and why they failed), and `RESULT.md` at the end with the statements you can prove, their proofs, and the open questions that remain.

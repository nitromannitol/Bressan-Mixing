# Superexponential mixing with shears and rotations

[![Lean build](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml) [![Comparator](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml)

This repository contains the paper *Superexponential mixing with shears and rotations* by Ahmed Bou-Rabee and William Cooperman ([PDF](paper/bressan.pdf), [LaTeX](paper/bressan.tex)), and a formalization of it in the Lean 4 proof assistant. Lean checks every numbered result of the paper and every claim of its Section 2.

## What the paper proves

Color the lower half $A$ of the torus $\mathbb T^2=\mathbb R^2/\mathbb Z^2$ blue, and stir it for unit time by a smooth divergence-free velocity field $b$ on $[0,1]\times\mathbb T^2$, whose cost is $\|D_xb\|_{L^1}=\int_0^1\int_{\mathbb T^2}|D_xb|$. Bressan conjectured in 2003 that if every ball of radius $\varepsilon$ is then at least a fixed fraction blue and a fixed fraction white, the cost is at least a constant times $\log(1/\varepsilon)$. The paper shows that the mixing scale can instead decay superexponentially in the cost.

- **Theorem 1.2.** There is $C>0$ such that, for every $M\geq1$, some smooth divergence-free field $b$ with $\|D_xb\|_{L^1}\leq CM$ mixes $A$ so that every ball of radius $\varepsilon=e^{-M\log M}$ is blue in proportion $\frac12\pm\varepsilon$. In terms of $\varepsilon$, the cost is of order $\log(1/\varepsilon)/\log\log(1/\varepsilon)$.
- **Proposition 1.3.** For all $n,J\in\mathbb N$, a sequence of shifts of columns and quarter turns of squares of total cost at most $C(n+J)$ carries $A$ to horizontal stripes of period at most $n^{-J}$.

## What is formalized

The library [lean/Superexponential](lean/Superexponential) proves every numbered result of the paper and the claims of Section 2. It imports only Mathlib, the standard mathematical library of Lean.

| Paper | Lean theorem |
|---|---|
| Theorem 1.2, by the paper's proof in Appendix A | `Superexponential.Ambrosio.main_ambrosio` |
| Theorem 1.2, by a second proof | `Superexponential.main` |
| Proposition 1.3 | `Superexponential.discrete` |
| Section 2, (a)$_w$ | `Superexponential.refine_stripes`, `Superexponential.refine_image_stripes` |
| Section 2, (b)$_w$ | `Superexponential.refine_fixes_left`, `Superexponential.refine_shifts_right` |
| Section 2, (c)$_w$ | `Superexponential.totalCost_refine_le` |
| Section 2, (2.2) and (2.3) | `Superexponential.exchange`, `Superexponential.direct_stripes` |
| Lemma A.1 | `Superexponential.movesAreFlows` |
| Section 1.2: the rate of Theorem 1.2 is optimal among compositions of turns, half turns of rectangles, and horizontal and vertical shears | `Bressan.TwoDirections.lower_bound`, in the library [lean/Bressan](lean/Bressan) |

The [Lean README](lean/README.md) says exactly how each Lean statement reads relative to the paper. Appendix A deduces Theorem 1.2 from Proposition 1.3 by mollifying the fields of Lemma A.1 and citing Ambrosio's uniqueness and stability theorems for regular Lagrangian flows, which are not in Mathlib. Lean follows this proof, and proves the cases of Ambrosio's theorems that it uses, for the fields of the shifts and the turns. Lean also proves Theorem 1.2 a second way, by realizing each move by a smooth flow directly.

Lean also proves further results, described [below](#further-results). Their natural-language proofs, in the PDFs linked there, were generated entirely by AI agents and have not been read by the authors. The authors wrote only the paper above. An AI-generated draft of a cheaper construction, not checked by Lean or by the authors, is described [below](#update-a-cheaper-construction).

## Checking the proofs

- **No `sorry`.** The libraries contain no `sorry`, `admit` or `axiom`, and the library `Superexponential` builds without warnings.
- **Standard axioms only.** [lean/scripts/AxiomsSuperexponential.lean](lean/scripts/AxiomsSuperexponential.lean) prints the axioms of the seventeen main theorems of the paper's library, and each depends only on `propext`, `Classical.choice` and `Quot.sound`. [lean/scripts/Axioms.lean](lean/scripts/Axioms.lean) does the same for the further results.
- **Independent check of the statements.** [lean/SuperexponentialChallenge.lean](lean/SuperexponentialChallenge.lean) imports only Mathlib and restates the seventeen main theorems with every definition they use, and [lean/SuperexponentialSolution.lean](lean/SuperexponentialSolution.lean) proves them from the library. [leanprover/comparator](https://github.com/leanprover/comparator) checks that the two files state the same theorems, that the proofs use only the standard axioms, and that both the Lean kernel and the independent nanoda kernel accept them. [lean/Challenge.lean](lean/Challenge.lean) and [lean/Solution.lean](lean/Solution.lean) do the same for the further results, except the double logarithmic lower bound, which has its own pair [lean/DoubleLogChallenge.lean](lean/DoubleLogChallenge.lean) and [lean/DoubleLogSolution.lean](lean/DoubleLogSolution.lean).
- **Continuous integration.** The **Lean build** workflow builds both libraries and checks the axioms, and the **Comparator** workflow runs the three comparator checks, on every push to `main` that changes the Lean code.

## Building

Install [elan](https://github.com/leanprover/elan), then run:

```sh
cd lean
lake exe cache get   # download the compiled Mathlib
lake build           # build both libraries
```

The Lean version is fixed in [lean/lean-toolchain](lean/lean-toolchain) and the Mathlib version in [lean/lake-manifest.json](lean/lake-manifest.json); do not run `lake update`.

## What is where

| Path | Contents |
|---|---|
| [paper](paper) | The paper: PDF, LaTeX source, figures and the program that draws them |
| [lean/Superexponential](lean/Superexponential) | The Lean formalization of the paper |
| [lean/Bressan](lean/Bressan) | The Lean formalization of the further results |
| [lean](lean) | The Lean package, the comparator challenges and the axiom scripts |
| [proofs](proofs) | The agent-generated PDFs of the further results and of the cheaper construction |
| [research](research) | The briefs, reports and logs of the agents that wrote, audited and formalized the paper |
| [history](history) | The record of the agents' earlier research: lower bounds for restricted flows, failed arguments and earlier drafts |
| [site](site/index.html) | An illustrated article on Bressan's conjecture, with exact animations of the construction |
| [references](references/README.md) | Links to the cited papers, and a comparison of Bressan's two conjectures with the results here |

## Further results

Lean proves the following results, in the library [lean/Bressan](lean/Bressan). Their natural-language proofs were generated entirely by AI agents and have not been read by the authors.

| Result | Agent-generated paper | Lean proof |
| --- | --- | --- |
| Bressan's Conjecture 2, on separating two nearby sets, fails | [*Mixing at bounded speed and separating nearby sets in the plane*](proofs/separating-close-sets-in-the-plane.pdf) | [Theorems 1 and 2](lean/README.md) |
| Among compositions of turns of rectangles and vertical shears, the rate $\log(1/\varepsilon)/\log\log(1/\varepsilon)$ is optimal | [*Mixing by turns and shears*](proofs/turns-and-shears.pdf) | [Theorem 1, Proposition 2, Corollary 3 and Lemma 4](lean/README.md#how-the-formal-proof-of-the-paper-mixing-by-turns-and-shears-follows-the-paper) |
| The same rate is optimal when shears act in both coordinate directions | [*Mixing by turns and shears in two directions*](proofs/turns-and-shears-two-directions.pdf) | [Theorem 1, Proposition 2 and Lemmas 3 and 4](lean/README.md#mixing-by-turns-and-shears-in-two-directions) |
| Every smooth area-preserving flow that mixes at scale $\varepsilon$ costs at least a constant times $\log\log(1/\varepsilon)$ | [*A double logarithmic lower bound for the cost of mixing*](proofs/double-logarithmic-lower-bound.pdf) | [Theorem 1 and Corollary 2](lean/README.md#a-double-logarithmic-lower-bound-for-the-cost-of-mixing) |

The library also proves Theorem 1 and Corollaries 2 and 5 of the AI-generated paper *A counterexample to Bressan's mixing conjecture*, an earlier version of the construction of the paper above; that paper is kept with the agents' earlier research in [history/proofs](history/proofs/sweeping-parallel-bands.pdf), and the [Lean README](lean/README.md) describes its formalization.

## Update: a cheaper construction

The draft [*Mixing at cost $(\log 1/\varepsilon)^{2/3+o(1)}$*](proofs/two-thirds-upper-bound.pdf) ([LaTeX](proofs/two-thirds-upper-bound.tex)) constructs, for every sufficiently small $\varepsilon$, a smooth divergence-free field of cost $O(L^{2/3}(1+\log L)^2)$, where $L=\log(1/\varepsilon)$, whose flow carries $A$ to a set that fills between a quarter and three quarters of every ball of radius $\varepsilon$. If the draft is correct, the rate $L/\log L$ of Theorem 1.2 is not optimal for general flows. The construction moves lanes of rectangles horizontally, which is neither a turn nor a shear of the whole torus, so the lower bounds above for turns and shears do not apply to it.

The draft was generated entirely by AI agents and has no human authors. The authors of the paper above did not write it and have not checked it, and Lean does not check it.

With the lower bound of order $\sqrt L/(\log\log L)^{1/4}$ proved by [Leccese (2026)](https://arxiv.org/abs/2612.11075), the optimal rate for all smooth flows would lie between $\sqrt L/(\log\log L)^{1/4}$ and $L^{2/3}(\log L)^2$. [Working notes](research/optimal-rate/README.md) record earlier attempts to prove that $L/\log L$ is optimal.

## Use of artificial intelligence

The construction in the paper was found entirely by AI agents, in a loop between GPT-6.2 Astra and Gemini 4 Carbon. The exposition of the paper was written by the authors; Claude assisted with typesetting and with wording. The authors take responsibility for the mathematical content and presentation of the paper.

Everything else in this repository was written by AI agents. Claude Code agents running Claude Opus 5.5 and Claude Sonnet 5.5 wrote the Lean formalization of the paper and of the double logarithmic lower bound; their briefs and reports are in [research/lean-superexponential](research/lean-superexponential) and [research/lean-double-log](research/lean-double-log). The further results were found, checked and written by agents in a loop: research agents recorded every claim and its argument in a shared repository, a coordinating agent checked each step and returned every error and gap, and separate sessions refereed each manuscript. The agents were Codex agents running GPT-6.2 Astra and GPT-6.2 Sol, Gemini agents running Gemini 4 Carbon and Gemini 4 Neon, and Claude Code agents running Claude Opus 5.5. A Gemini 4 Neon agent found the double logarithmic lower bound, and a Gemini 4 Carbon agent independently found a bound of the same order. A Gemini 4 Neon agent found the lower bound for turns and vertical shears, and a GPT-6.2 Astra agent found the lower bound for turns and shears in two directions. A GPT-6.3 Astra agent found and wrote the cheaper construction, with contributions and a check by a Gemini 4 Neon agent, and Claude Opus 5.5 edited its exposition. The authors have not read the natural-language proofs of the further results or of the cheaper construction.

## License

[Apache License 2.0](LICENSE). The KaTeX files in [site/vendor/katex](site/vendor/katex) keep their MIT license.

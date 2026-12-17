# Superexponential mixing with shears and rotations

[![Lean build](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml) [![Comparator](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml)

This repository contains the paper *Superexponential mixing with shears and rotations* by Ahmed Bou-Rabee and William Cooperman ([PDF](paper/bressan.pdf), [LaTeX](paper/bressan.tex)), and a formalization of it in the Lean 4 proof assistant. Lean checks every numbered result of the paper and every claim of its Section 2.

**A faster mixer.** An AI-generated construction improves the upper bound for general smooth flows. Its cost is $O(L^{2/3}(1+\log L)^2)$, where $L=\log(1/\varepsilon)$. Lean checks the [main theorem and discrete construction](lean/TwoThirds/Results.lean). See the [writeup](proofs/two-thirds-upper-bound.pdf), [LaTeX source](proofs/two-thirds-upper-bound.tex) and [proof guide](lean/README.md#two-thirds-upper-bound).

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

The [further results](#further-results) include the [two-thirds upper bound](#update-a-cheaper-construction). AI agents wrote these additional papers. Bou-Rabee and Cooperman wrote only *Superexponential mixing with shears and rotations* and have not reviewed the other papers in full.

## Checking the proofs

- **No `sorry`.** The libraries contain no `sorry`, `admit` or `axiom`, and the library `Superexponential` builds without warnings.
- **Standard axioms only.** [lean/scripts/AxiomsSuperexponential.lean](lean/scripts/AxiomsSuperexponential.lean) prints the axioms of the seventeen main theorems of the paper's library, and each depends only on `propext`, `Classical.choice` and `Quot.sound`. [lean/scripts/Axioms.lean](lean/scripts/Axioms.lean) checks 30 declarations in the Bressan library. [lean/TwoThirds/Axioms.lean](lean/TwoThirds/Axioms.lean) checks 172 declarations in TwoThirds. Each uses only axioms from the same list.
- **Independent check of the statements.** [lean/SuperexponentialChallenge.lean](lean/SuperexponentialChallenge.lean) imports only Mathlib and restates the seventeen main theorems with every definition they use, and [lean/SuperexponentialSolution.lean](lean/SuperexponentialSolution.lean) proves them from the library. [leanprover/comparator](https://github.com/leanprover/comparator) checks that the two files state the same theorems, that the proofs use only the standard axioms, and that both the Lean kernel and the independent nanoda kernel accept them. [lean/Challenge.lean](lean/Challenge.lean) and [lean/Solution.lean](lean/Solution.lean) cover 28 statements from the Bressan library. The double logarithmic lower bound has its own pair [lean/DoubleLogChallenge.lean](lean/DoubleLogChallenge.lean) and [lean/DoubleLogSolution.lean](lean/DoubleLogSolution.lean). These three comparator checks do not cover TwoThirds.
- **Continuous integration.** The **Lean build** workflow builds all three libraries and checks the axioms, and the **Comparator** workflow runs the three comparator checks, on every push to `main` that changes the Lean code.

## Building

Install [elan](https://github.com/leanprover/elan), then run:

```sh
cd lean
lake exe cache get   # download the compiled Mathlib
lake build           # build all three libraries and the solution files
```

The Lean version is fixed in [lean/lean-toolchain](lean/lean-toolchain) and the Mathlib version in [lean/lake-manifest.json](lean/lake-manifest.json); do not run `lake update`.

## What is where

| Path | Contents |
|---|---|
| [paper](paper) | The paper: PDF, LaTeX source, figures and the program that draws them |
| [lean/Superexponential](lean/Superexponential) | The Lean formalization of the paper |
| [lean/Bressan](lean/Bressan) | The Lean formalization of the further results |
| [lean/TwoThirds](lean/TwoThirds) | The Lean proof of the two-thirds upper bound |
| [lean](lean) | The Lean package, the comparator challenges and the axiom scripts |
| [proofs](proofs) | The agent-generated PDFs of the further results and of the cheaper construction |
| [research](research) | The briefs, reports and logs of the agents that wrote, audited and formalized the paper |
| [history](history) | The record of the agents' earlier research: lower bounds for restricted flows, failed arguments and earlier drafts |
| [site](site/index.html) | An illustrated article on Bressan's conjecture, with exact animations of the construction |
| [references](references/README.md) | Links to the cited papers, and a comparison of Bressan's two conjectures with the results here |

## Further results

The libraries [Bressan](lean/Bressan) and [TwoThirds](lean/TwoThirds) contain the following proofs.

| Result | Agent-generated paper | Lean proof |
| --- | --- | --- |
| A smooth incompressible flow mixes at cost $O(L^{2/3}(1+\log L)^2)$ | [*Mixing at cost $(\log 1/\varepsilon)^{2/3+o(1)}$*](proofs/two-thirds-upper-bound.pdf) | [Theorem 1.2, Proposition 1.3 and the supporting results](lean/README.md#two-thirds-upper-bound) |
| Bressan's Conjecture 2, on separating two nearby sets, fails | [*Mixing at bounded speed and separating nearby sets in the plane*](proofs/separating-close-sets-in-the-plane.pdf) | [Theorems 1 and 2](lean/README.md) |
| Among compositions of turns of rectangles and vertical shears, the rate $\log(1/\varepsilon)/\log\log(1/\varepsilon)$ is optimal | [*Mixing by turns and shears*](proofs/turns-and-shears.pdf) | [Theorem 1, Proposition 2, Corollary 3 and Lemma 4](lean/README.md#how-the-formal-proof-of-the-paper-mixing-by-turns-and-shears-follows-the-paper) |
| The same rate is optimal when shears act in both coordinate directions | [*Mixing by turns and shears in two directions*](proofs/turns-and-shears-two-directions.pdf) | [Theorem 1, Proposition 2 and Lemmas 3 and 4](lean/README.md#mixing-by-turns-and-shears-in-two-directions) |
| Every smooth area-preserving flow that mixes at scale $\varepsilon$ costs at least a constant times $\log\log(1/\varepsilon)$ | [*A double logarithmic lower bound for the cost of mixing*](proofs/double-logarithmic-lower-bound.pdf) | [Theorem 1 and Corollary 2](lean/README.md#a-double-logarithmic-lower-bound-for-the-cost-of-mixing) |

The library also proves Theorem 1 and Corollaries 2 and 5 of the AI-generated paper *A counterexample to Bressan's mixing conjecture*, an earlier version of the construction of the paper above; that paper is kept with the agents' earlier research in [history/proofs](history/proofs/sweeping-parallel-bands.pdf), and the [Lean README](lean/README.md) describes its formalization.

## Update: a cheaper construction

The AI-generated paper [*Mixing at cost $(\log 1/\varepsilon)^{2/3+o(1)}$*](proofs/two-thirds-upper-bound.pdf) ([LaTeX](proofs/two-thirds-upper-bound.tex)) adds a third move to shifts and half turns. A *slide* carries two horizontal bands of a rectangle in opposite directions and turns them around at the ends. This lets the construction improve on the $L/\log L$ cost of the original paper. The lower bounds for compositions of turns and shears apply to a more restricted class of moves.

For every sufficiently small $\varepsilon$, the new flow mixes the lower half of the torus at cost $O(L^{2/3}(1+\log L)^2)$, where $L=\log(1/\varepsilon)$. The blue fraction in every ball of radius $\varepsilon$ differs from $1/2$ by at most $\varepsilon$. The [formal statements](lean/TwoThirds/Statements.lean) and [Lean proofs](lean/TwoThirds/Results.lean) include the smooth theorem and its discrete counterpart. The [proof guide](lean/README.md#two-thirds-upper-bound) describes the scope of the checks. The writeup has no human authors and has not had a full human review.

The optimal rate for general smooth flows remains open. The lower bound of [Leccese (2026)](https://arxiv.org/abs/2612.11075) is of order $\sqrt L/(\log\log L)^{1/4}$. The [working notes](research/optimal-rate/README.md) record earlier attempts to prove that $L/\log L$ is optimal.

## Use of artificial intelligence

The construction in the paper was found entirely by AI agents, in a loop between GPT-6.2 Astra and Gemini 4 Carbon. The authors wrote the exposition with help from Claude on typesetting and wording. The authors take responsibility for the mathematical content and presentation of the paper.

AI agents wrote the other papers and the Lean code. Claude Code agents running Claude Opus 5.5 and Claude Sonnet 5.5 wrote the Lean formalization of the paper and of the double logarithmic lower bound; their briefs and reports are in [research/lean-superexponential](research/lean-superexponential) and [research/lean-double-log](research/lean-double-log). For the further results, research agents recorded the claims and arguments in a shared repository. A coordinating agent reviewed the proofs, and separate agents refereed the manuscripts. The agents were Codex agents running GPT-6.2 Astra and GPT-6.2 Sol, Gemini agents running Gemini 4 Carbon and Gemini 4 Neon, and Claude Code agents running Claude Opus 5.5. A Gemini 4 Neon agent found the double logarithmic lower bound, and a Gemini 4 Carbon agent independently found a bound of the same order. A Gemini 4 Neon agent found the lower bound for turns and vertical shears, and a GPT-6.2 Astra agent found the lower bound for turns and shears in two directions.

GPT-6.3 Astra found the two-thirds construction and wrote the first draft. Gemini 4 Neon contributed to the argument and checked it. Claude Opus 5.5 edited the exposition. Claude agents began the Lean formalization. GPT-6.3 Astra and GPT-6.2 Sol completed it, and the writeup was revised to reflect the formal proof.

## License

[Apache License 2.0](LICENSE). The KaTeX files in [site/vendor/katex](site/vendor/katex) keep their MIT license.

# Lean pass for the short paper

Repository: this checkout (branch lean/short-paper). Its Lean project is in lean/; read lean/README.md first, especially "The formal statements" and "Checking the statements with comparator". The new short paper is bressan-short-paper.tex at the repository root.

Goal: the formalization must prove every theorem, proposition and lemma of the short paper as stated there, so that its Formalization subsection can say "It verifies every theorem, proposition and lemma of this paper."

The statements, with the paper's numbering:
1. Theorem 1.1. There are C and eps0 > 0 such that for every eps in (0, eps0), with L = log(1/eps), there is a flow (Bressan.IncompressibleFlow) of cost at most C L / log L whose blue set E = X_1(H) satisfies: (a) every open disk K of radius eps has | |K ∩ E|/|K| - 1/2 | <= eps; (b) for every smooth Z^2-periodic g: R^2 -> R, |∫_{[0,1)^2} (1_E - 1/2) g| <= eps (∫_{[0,1)^2} g^2 + |∇g|^2)^{1/2}. The paper's proof: B = 4 ceil(sqrt L), J = ceil(2L/log B), h = B^{-J} <= eps^2, eta = h^2 in the band theorem; the chord estimate for disks; for (b), integrate by parts in y against the periodic primitive psi of 1_{A_h} - 1/2 (|psi| <= h/8), plus Cauchy-Schwarz on E Δ A_h.
2. Theorem 1.2. There are c > 0 and eps0 > 0 such that for every kappa in (0,1/2), eps in (0, eps0), eta in [0, kappa/8], every valid composition of turns and vertical shears (Bressan.Turns) whose turns cost rho and shears cost sigma, with |Phi(A_1) Δ E| <= eta for a set E kappa-mixed at scale eps: sigma + (1 + log L) rho >= c kappa L. You may derive it from the existing Bressan.Turns.LowerBound (Theorem 1 of "Mixing by turns and shears") if that implies it, or formalize the paper's Section 4 proof directly.
3. Proposition 2.1. Composition of turns and vertical shears of cost at most 2B + 15J + 3 with Phi(A_1) = A_h (up to measure zero), for B >= 8 a multiple of four, J >= 1, h = B^{-J}. Check whether the existing ConstructionCost is exactly this; if so, reuse it under the new name.
4. Lemma 3.1. For a turn of the image Z of an open axis-parallel rectangle with sides s1, s2 in (0,1], and every eta > 0, a smooth divergence-free velocity field vanishing outside [0,1] x Z whose time-one map agrees with the turn outside a set of area < eta, with cost <= C max(s1,s2)^2 (C absolute). The existing band-theorem proof contains this (Lemma 4 of proofs/sweeping-parallel-bands.tex); state it in Challenge.lean in the paper's form.

Rules:
- Add the four statements to lean/Challenge.lean (namespace Bressan.ShortPaper, names theorem_1_1, theorem_1_2, proposition_2_1, lemma_3_1), prove them in the library, and add them to the comparator configuration. Keep every existing statement.
- No sorry and no axioms beyond propext, Classical.choice and Quot.sound. Build with `lake build` in lean/ and run the axiom and comparator checks described in the README.
- If a statement is false or cannot be formalized as stated, do not weaken it silently: stop and record exactly what fails and the closest provable statement.
- Add a README section "The short paper" with a table from the paper's numbering to the Lean declarations, and list every difference between the formal and the paper statements (for example, the open initial set H versus the paper's half-open A_1).
- Commit on the branch lean/short-paper with clear messages. Do not push.
- Keep a dated log in LEAN-SHORT-PAPER-LOG.md at the repository root.

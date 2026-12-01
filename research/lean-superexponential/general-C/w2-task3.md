# Task C-w2, part 3: independent audit of General C's statements (read-only)

Part 2 (`hamiltonianConserved`) is reviewed and committed (`8650c1d`). This task edits no Lean
file. Use the skill `lean-statement-audit`.

## What to audit

The special case of Ambrosio's theorems that General C proves, and the route by which it proves
Theorem 1.2 the way the paper's Appendix A does:

- `lean/Superexponential/Ambrosio/Statements.lean`: `bump`, `mollify`, `IsFlow`,
  `MollifiedFlowsConverge`, `moveField`, `ShiftUniqueness`, `TurnUniqueness`, `ShiftStability`,
  `TurnStability`, `MollifySmooth`, `MollifyDivergenceFree`, `MollifyCost`, `SmoothFlows`,
  `FlowsOfFields`, `MovesPreserveArea`, `MovesContinuousInMeasure`, and the theorems
  `shift_mollifiedFlowsConverge_rlf`, `turn_mollifiedFlowsConverge_rlf`.
- `lean/Superexponential/Ambrosio/Assembly.lean`: `FlowsDescend`, `ApproxRealizes`, `AppendixA`,
  `main_of_ambrosio`; `lean/Superexponential/Ambrosio/Main.lean`: `main_of_turn`.

against

- the paper, `paper/bressan.tex`, Appendix A (`\section{Mollification}`, Lemma A.1 and the proof of
  Theorem 1.2);
- Ambrosio (2004), Definition 6.1 and Theorems 6.2, 6.4, 6.6: the text is at
  `/tmp/claude-1001/-home-bourabbe-Dropbox-Curr-Projects-Bressan-Mixing/47b03c6d-b6ca-4e47-8e2d-d5255e272877/scratchpad/refs/amb04.txt`
  (read it; do not copy it into the repository);
- the shared statements `lean/Superexponential/Statement.lean` (`Main`, `IncompressibleFlow`,
  `cost`) and General B's `Appendix.lean` (`IsRegularLagrangianFlow`, `DivergenceFree`,
  `totalVariation`).

## Questions to answer

1. Is each statement a faithful special case of what the paper uses (Ambrosio's existence,
   uniqueness and stability for the field `b` of Appendix A, under spatial mollification)? Are
   there hidden weakenings (vacuous hypotheses, a convergence notion weaker than "in measure", a
   flow notion that is not the classical flow of the smooth field, quantifiers in the wrong order,
   a bump that is not a mollifier, `δ` not tending to `0`, …)?
2. Does `main_of_ambrosio` follow the paper's proof (same `n = ⌈2M⌉`, `J = n`, constant `48 C₁`,
   the mollified field's cost bounded by `|Dv|(𝕋²)`, convergence in measure, the symmetric
   difference with `A_h`, the chord estimate)? Where does it differ, and is the difference
   harmless?
3. Is anything in `AppendixA` stronger than needed or not actually true (for example
   `MovesContinuousInMeasure` with the outer measure, `FlowsDescend` for every flow `φ`)?
4. Per-move versus time-dependent: the paper applies Ambrosio's theorems to the time-dependent
   field `b`; the Lean route applies them to each move's autonomous field and composes. Is this
   faithful to "the way Appendix A proves it"? Say so plainly either way.

## Report

Write `research/lean-superexponential/general-C/w2-audit.md`: a verdict per statement (faithful /
faithful with a remark / problem), each problem with a concrete suggested fix, and an overall
verdict. Plain language; it will be public. Then stop.

# Proposed paragraph for `lean/README.md` (General C)

For the section on *Superexponential mixing with shears and rotations*, after the description of
`Superexponential.main`:

---

**Theorem 1.2 the way Appendix A proves it.** `Superexponential.main` realizes each move by a smooth
flow directly. The library also proves Theorem 1.2 by the paper's own route, as
`Superexponential.Ambrosio.main_ambrosio : Main` (`Superexponential/Ambrosio/`): each move is the
time-one map of the regular Lagrangian flow of its divergence-free BV field (Lemma A.1); mollifying
the field in space gives a smooth divergence-free field of no larger cost
(`mollifySmooth`, `mollifyDivergenceFree`, `mollifyCost`), whose flow is smooth (`smoothFlows`,
smooth dependence on initial data, which Mathlib does not have); and by the special cases of
Ambrosio's (2004) uniqueness and stability theorems for the two fields of Lemma A.1
(`shiftUniqueness`, `turnUniqueness`, `shiftStability`, `turnStability`) the time-one maps of the
mollified flows converge in measure to the moves. Ambrosio's general theorems rest on Alberti's
rank-one theorem and are not formalized; for the explicit fields they have direct proofs, by a
phase–action argument for the turn (its field also jumps across the diagonals of its square, but
the normalized arc-length phase is `C¹` across them). One difference from the paper: Ambrosio's
theorems are applied to each move's autonomous field and the flows composed, rather than once to
the time-dependent field. The constant is the paper's, `C = 48 C₁`.

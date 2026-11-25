# Formalizing the counterexample

The target is `Bressan.Counterexample` in [Statement.lean](Bressan/Statement.lean). It asks for smooth periodic velocities and their area-preserving flows on the unit flat torus, starting from the prescribed half-band. The required fraction is $1/(64\pi)$ in every terminal disk, and the ratio of the integrated gradient cost to $\log(1/\varepsilon)$ must tend to zero. The development is in progress. The target is a proposition whose existence proof is still open in Lean.

## Build

From this directory, with Elan installed, run:

```sh
lake exe cache get
lake build
```

The package pins Lean 4.32.0 and a mathlib commit. [Bressan.lean](Bressan.lean) imports the checked development.

## Proof dependencies

1. **Conjecture and contradiction.** The unit torus is represented by periodic Euclidean lifts. The definition includes the flow equation, initial condition, spatial periodicity, Jacobian, area preservation and cost. The theorem `counterexample_refutes_bound` proves that the stated sequence would violate every positive universal lower bound. [Statement.lean](Bressan/Statement.lean)
2. **The finite schedule.** Scales, offsets, supports, and the chronological ordering of coincident events determine which smaller operations can occur between two exchanges. The local conjugation identity concerns the actual strip translations. The theorem `Ticket.full_endpoint` proves equality of the two endpoint maps on the complete finite calendar. The pulse and column counts are also checked. [Timing](Bressan/Schedule.lean) · [Conjugation during a wait](Bressan/ScheduleWord.lean) · [Complete endpoint identity](Bressan/ScheduleEndpoint.lean) · [Counts](Bressan/ScheduleCounts.lean)
3. **Pairs and color.** A quarter-turn followed by a vertical translation propagates the height separation with a quantified exceptional set. The color estimate uses the area of the initial half-band boundary collar. Applying the bound to the chronological schedule requires identifying the points at every column rotation and controlling their first marginal. [Pair induction](Bressan/Pairs.lean) · [Area bounds](Bressan/PairsArea.lean) · [Two halves of a grid square](Bressan/PairsDomino.lean)
4. **Dyadic rearrangement.** The dyadic tree estimates control the total area selected for repair. A measurable, area-preserving cyclic shift divides the colored mass equally between the two halves of a rectangle. The recursive realization inside all chosen parents is under development. A bound on each terminal square then implies the stated fraction in every Euclidean lift of a torus disk. [Dyadic bounds](Bressan/Repair.lean) · [Balancing shift](Bressan/RepairCyclic.lean) · [Every-disk implication](Bressan/RepairProjection.lean)
5. **Smooth realization and cost.** For each rectangle and every error tolerance, the construction needs a smooth divergence-free flow agreeing with the prescribed rotation outside that tolerance, with cost at most $C\max(w,h)^2$ for one uniform $C$. After concatenation the same flow must satisfy the disk estimate and the summed cost bound. Lean checks the one-dimensional smooth cutoff with uniform total variation, and bounds the terminal color error by twice the sum of the exceptional areas across a finite composition. The smooth rotation and its uniform action bound remain outstanding. [Smooth cutoff](Bressan/Cutoff.lean) · [Composition error](Bressan/RepairErrors.lean)

6. **Passage to small scales.** An explicit dyadic subsequence has $J/B\to0$ and $(B+J)/((J+1)\log B)\to0$. For that subsequence, `counterexample_of_finite_construction` proves that the finite-scale smooth-flow and cost estimates imply the full sequence in `Counterexample`. The hypothesis `FiniteConstruction` remains to be proved. [Parameters](Bressan/Parameters.lean) · [Limit and assembly](Bressan/Conclusion.lean)

The finite map uses quarter-turns within grid cells. A permutation of cell indices alone would discard the positions within a cell that enter the next rotation. The two steps meet only after the actual terminal colored set is controlled in area relative to the finest grid size.

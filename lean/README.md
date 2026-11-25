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
2. **The finite schedule.** Scales, offsets, supports, and the chronological ordering of coincident events determine which smaller operations can occur between two exchanges. The local conjugation identity concerns the actual strip translations. Extending it through the entire schedule requires accounting for every interval and every pulse. [Timing](Bressan/Schedule.lean) · [Conjugation during a wait](Bressan/ScheduleWord.lean) · [Chronological list](Bressan/ScheduleDiary.lean)
3. **Pairs and color.** A quarter-turn followed by a vertical translation propagates the height separation with a quantified exceptional set. The color estimate uses the area of the initial half-band boundary collar. Applying the bound to the chronological schedule requires identifying the points at every column rotation and controlling their first marginal. [Pair induction](Bressan/Pairs.lean) · [Area bounds](Bressan/PairsArea.lean) · [Two halves of a grid square](Bressan/PairsDomino.lean)
4. **Dyadic rearrangement.** The dyadic tree estimates control the total area selected for repair. Balancing each selected square requires an actual sequence of measure-preserving maps. A bound on each terminal square then implies the stated fraction in every Euclidean lift of a torus disk. [Dyadic bounds](Bressan/Repair.lean) · [Every-disk implication](Bressan/RepairLift.lean)
5. **Smooth realization and cost.** For each rectangle and every error tolerance, the construction needs a smooth divergence-free flow agreeing with the prescribed rotation outside that tolerance, with cost at most $C\max(w,h)^2$ for one uniform $C$. After concatenation the same flow must satisfy the disk estimate and the summed cost bound. This continuum construction is a major outstanding dependency.

The finite map uses quarter-turns within grid cells. A permutation of cell indices alone would discard the positions within a cell that enter the next rotation. The two steps meet only after the actual terminal colored set is controlled in area relative to the finest grid size.

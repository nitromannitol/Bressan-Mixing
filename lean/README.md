# Formalizing the counterexample

The target is `Bressan.Counterexample` in [Statement.lean](Bressan/Statement.lean). It asks for smooth periodic velocities and their area-preserving flows on the unit flat torus, starting from the prescribed half-band. The required fraction is $1/(64\pi)$ in every terminal disk, and the ratio of the integrated gradient cost to $\log(1/\varepsilon)$ must tend to zero. The development is in progress. The target is a proposition whose existence proof is still open in Lean.

## Build

From this directory, with Elan installed, run:

```sh
lake exe cache get
lake build
```

The package pins Lean 4.32.0 and a mathlib commit. [Bressan.lean](Bressan.lean) imports the checked development.

## The four-page proof

The ideal sweep in the [parallel-band paper](../proofs/sweeping-parallel-bands.pdf) already has a Lean proof. For every allowed base and depth, `Bands.parallel_bands` identifies the pullback of the prescribed open half-band with the horizontal stripes almost everywhere. It uses the actual finite composition of square turns, strip exchanges and shears. The total shear price is at most $2B+3$. The counting estimate for the remaining operations is at most $3CJ$ if one column of width $\ell$ costs at most $C\ell$. [Endpoint theorem](Bressan/Bands.lean) · [Cost counts](Bressan/BandsBudget.lean)

For stripes of period $h$, the deviation from half the area on any radius-$r$ disk is at most $hr/2$. An error of area $\eta$ on the torus adds at most $\eta$ to this bound for $r<1/2$. The Lean proof integrates along vertical chords and includes disks crossing a seam. The parameter choice gives $h\le\varepsilon/n$ with $n=O(L/\log L)$ for $L=\log(1/\varepsilon)$. [Disk estimate](Bressan/ChordDisk.lean) · [Perturbed disk estimate](Bressan/ChordMixing.lean) · [Parameters](Bressan/SmallRadii.lean)

The rounded-square field has a proved uniform integral bound on its spatial derivative. Its explicit flow solves the ODE, is bijective and makes the exact quarter-turn and half-turn on the annulus where the cutoff equals one. Lean also checks the shear along the torus seam and proves that a finite list of smooth flows can be run as one flow at the sum of their costs. The four-page proof still needs the smooth rectangle flows on the unit torus assembled with the actual calendar and its error budget. [Cutoff and integral bound](Bressan/EnergyCutoff.lean) · [Explicit rotation trajectories](Bressan/RoundedFlow.lean) · [Boundary strip shear](Bressan/EdgeShear.lean) · [Finite composition](Bressan/FlowList.lean)

## The six-page proof

1. **Conjecture and contradiction.** The unit torus is represented by periodic Euclidean lifts. The definition includes the flow equation, initial condition, spatial periodicity, Jacobian, area preservation and cost. The theorem `counterexample_refutes_bound` proves that the stated sequence would violate every positive universal lower bound. [Statement.lean](Bressan/Statement.lean)
2. **The finite schedule.** Scales, offsets, supports, and the chronological ordering of coincident events determine which smaller operations can occur between two exchanges. The local conjugation identity concerns the actual strip translations. The theorem `Ticket.full_endpoint` proves equality of the two endpoint maps on the complete finite calendar. The pulse and column counts are also checked. [Timing](Bressan/Schedule.lean) · [Conjugation during a wait](Bressan/ScheduleWord.lean) · [Complete endpoint identity](Bressan/ScheduleEndpoint.lean) · [Counts](Bressan/ScheduleCounts.lean)
3. **Pairs and color.** A quarter-turn followed by a vertical translation propagates the height separation with a quantified exceptional set. The color estimate uses the area of the initial half-band boundary collar. The theorem `failedLeaves_bound` applies the half-band color estimate to the actual guarded schedule, accounts for the omitted strip and the grid seams, and gives total same-color pair mass at most $(8J+10)/B$ in normalized area. [Complete mass estimate](Bressan/PairsMass.lean) [Pair induction](Bressan/Pairs.lean) · [Area bounds](Bressan/PairsArea.lean) · [Two halves of a grid square](Bressan/PairsDomino.lean)
4. **Dyadic rearrangement.** The dyadic tree estimates control the total area selected for repair. A measurable, area-preserving cyclic shift divides the colored mass equally between the two halves of a rectangle. The recursive construction now emits a finite list of cyclic shifts, certifies its cost in terms of parent area, and realizes that same list on the torus. [Projected word and terminal estimate](Bressan/RepairTerminal.lean) A bound on each terminal square then implies the stated fraction in every Euclidean lift of a torus disk. [Dyadic bounds](Bressan/Repair.lean) · [Balancing shift](Bressan/RepairCyclic.lean) · [Every-disk implication](Bressan/RepairProjection.lean)
5. **Smooth realization and cost.** For each rectangle and every error tolerance, the construction needs a smooth divergence-free flow agreeing with the prescribed rotation outside that tolerance, with cost at most $C\max(w,h)^2$ for one uniform $C$. After concatenation the same flow must satisfy the disk estimate and the summed cost bound. Lean checks the one-dimensional smooth cutoff with uniform total variation, and bounds the terminal color error by twice the sum of the exceptional areas across a finite composition. The smooth vertical strip shear now has an explicit flow with arbitrarily small exceptional area and Frobenius action at most twice its displacement. The composition of smooth flows satisfies the flow equation and area conditions. The remaining step is to transfer the rounded-square flow to the actual rectangles and assemble the schedule and repair flows with their costs. [Strip shear](Bressan/ShearFlow.lean) · [Flow concatenation](Bressan/Concatenation.lean) [Smooth cutoff](Bressan/Cutoff.lean) · [Composition error](Bressan/RepairErrors.lean)

6. **Passage to small scales.** An explicit dyadic subsequence has $J/B\to0$ and $(B+J)/((J+1)\log B)\to0$. For that subsequence, `counterexample_of_finite_construction` proves that the finite-scale smooth-flow and cost estimates imply the full sequence in `Counterexample`. The hypothesis `FiniteConstruction` remains to be proved. [Parameters](Bressan/Parameters.lean) · [Limit and assembly](Bressan/Conclusion.lean)

## Smooth rotations

Opus’s dependency review isolates two estimates for the rounded-square Hamiltonian $H_p$. Its level sets must have a common period, so the time map on the retained annulus is exactly a quarter-turn. The integral of the spatial gradient of its cut-off Hamiltonian field must also stay bounded as $p$ increases and the cutoff bands shrink. After stretching a square to a rectangle, the area factor times the ratio of its side lengths gives the required bound $C\max(w,h)^2$. A bound depending on the thinner side would fail for the arbitrarily narrow rectangles used in the final rearrangement.

What the subsequent proof needs from a smooth time-one map is exact agreement with its ideal map outside a set of small **area**. The trajectories during a strip exchange may cross the gap between the strips. The proof using disjoint supports applies to the endpoint maps. Pulling disagreement sets back through the preceding ideal maps gives the final color error bound, as checked in [RepairErrors.lean](Bressan/RepairErrors.lean).

The finite map uses quarter-turns within grid cells. A permutation of cell indices alone would discard the positions within a cell that enter the next rotation. The two steps meet only after the actual terminal colored set is controlled in area relative to the finest grid size.

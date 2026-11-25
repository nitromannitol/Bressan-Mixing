# The Lean proof of the counterexample

The theorem `Bressan.counterexample : Bressan.Counterexample` constructs smooth, area-preserving periodic flows of the prescribed half-band and radii tending to zero. Every terminal disk contains at least a fraction $1/(64\pi)$ of each color, while the integrated spatial gradient divided by the logarithm of the inverse radius tends to zero. The declaration `Bressan.no_logarithmic_lower_bound` proves the contradiction. [Top-level proofs](Bressan/Counterexample.lean) · [Definition of the conjectured bound](Bressan/Statement.lean)

The stronger theorem `Bressan.all_small_radii` gives a flow for every sufficiently small radius, a minority fraction of at least one quarter, and convergence of the disk densities uniformly to one half. For a prescribed scale $\varepsilon$ and tolerance $\delta$, one flow also achieves error at most $\delta$ simultaneously for all radii in $[\varepsilon,1/2]$. With $M=\log(1/(\varepsilon\delta))$ its cost is $O(M/\log M)$. [Joint accuracy theorem](Bressan/ConsequencesAccuracy.lean) The field may depend on the prescribed scale and tolerance. [All-radius statement](Bressan/ChordCorollary.lean)

The theorem `Bressan.Consequences.superpolynomial_accuracy` chooses one family with cost $o(\log(1/\varepsilon))$ and disk error eventually below every fixed power of $\varepsilon$, uniformly on the same interval of radii. [Proof](Bressan/ConsequencesSuperpolynomial.lean)

## Build and verify

The package pins Lean 4.32.0 and mathlib commit `81a5d257c8e410db227a6665ed08f64fea08e997`. From this directory run

```sh
lake exe cache get
lake build
lake env lean --stdin <<'LEAN'
import Bressan
#print axioms Bressan.counterexample
#print axioms Bressan.no_logarithmic_lower_bound
#print axioms Bressan.all_small_radii
#print axioms Bressan.Consequences.joint_accuracy
#print axioms Bressan.Consequences.superpolynomial_accuracy
LEAN
```

Each declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.

## The four-page proof

1. The ideal chronological sweep pulls the prescribed lower half-band back to evenly spaced stripes almost everywhere. The proof accounts for the two end columns and identifies the endpoint with the actual list of normalized torus operations. [Ideal endpoint](Bressan/Bands.lean) · [Normalized tile list](Bressan/BandsTileEndpoint.lean)
2. A rounded-square Hamiltonian realizes the quarter-turn and the half-turn outside a set of arbitrarily small area. Lean proves joint smoothness, the ODE, bijectivity, unit Jacobian at every time, and the uniform gradient integral. Affine conjugation gives the squared largest side as the price for a rectangle. [Explicit motion](Bressan/RoundedFlow.lean) · [Jacobian and area](Bressan/LiouvilleRotation.lean) · [Area and gradient estimates](Bressan/SquareRealization.lean) · [Rectangles on the torus](Bressan/AffineTiles.lean)
3. Every normalized tile fits the physical cell and has a signed smooth realization. Their inverse flows compose in reverse chronological order. Lean sums the actual actions and the exceptional areas and proves the finite construction with a universal cost coefficient. [Signed letters](Bressan/CalendarFitImplementation.lean) · [Total price](Bressan/BandsTileBudget.lean) · [Composition](Bressan/FromTiles.lean)
4. On a disk of radius $r$, stripes of period $h$ differ from half the disk area by at most $hr/2$. A torus area error $\eta$ adds at most $\eta$ to this bound. Choosing the base and depth as functions of $r$ gives the every-radius theorem and the logarithmic contradiction. [Disk integral](Bressan/ChordDisk.lean) · [Perturbed disk](Bressan/ChordMixing.lean) · [Parameters](Bressan/SmallRadii.lean) · [Limit](Bressan/ChordConclusion.lean)

## Earlier six-page construction

The original argument uses a guarded schedule and a dyadic repair. Its component theorems are retained here. The complete top-level formalization uses the four-page construction above.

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

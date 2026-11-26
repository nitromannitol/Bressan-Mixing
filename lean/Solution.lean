import Bressan

/-!
# The proofs checked by comparator

`Challenge.lean` states seventeen theorems, with `sorry` in place of the proofs, using definitions copied
verbatim from the library. This file imports the library `Bressan`, whose modules prove the same
seventeen theorems under the same names:

* `Bressan.counterexample` and `Bressan.no_logarithmic_lower_bound` in `Bressan/Counterexample.lean`;
* `Bressan.all_small_radii` in `Bressan/Counterexample.lean`;
* `Bressan.Consequences.joint_accuracy` in `Bressan/ConsequencesAccuracy.lean`;
* `Bressan.Consequences.superpolynomial_accuracy` in `Bressan/ConsequencesSuperpolynomial.lean`;
* `Bressan.band_theorem` in `Bressan/BandStatement.lean`;
* `Bressan.Separation.speed_theorem` in `Bressan/SpeedTheorem.lean`;
* `Bressan.Separation.separation_theorem`, `Bressan.Separation.separation_bound_fails`,
  `Bressan.Separation.not_conjecture2` and `Bressan.Separation.compact_separation_theorem` in
  `Bressan/SeparationTheorem.lean`;
* `Bressan.Separation.separation_bound_fails_dimension` and
  `Bressan.Separation.compact_separation_bound_fails` in `Bressan/SeparationDimension.lean`;
* `Bressan.Turns.lower_bound` in `Bressan/TurnsTheorem.lean`;
* `Bressan.Turns.construction_cost` in `Bressan/TurnsConstruction.lean`;
* `Bressan.Turns.stripes_lower_bound` in `Bressan/TurnsStripes.lean`;
* `Bressan.Turns.pairs_bound` in `Bressan/TurnsPairs.lean`.

The comparator checks that the definitions used in the seventeen statements are identical in the two
files and that the proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

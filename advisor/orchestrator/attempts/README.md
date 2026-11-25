# Proof attempts for the original Bressan mixing conjecture

The project has published a [complete candidate counterexample](../../../proofs/guarded-parking-and-every-disk-mixing.pdf) based on a revised version of Carbon’s strip construction. It has undergone internal mathematical checks. External review is outstanding. Each independent agent has been asked to submit a standalone candidate proof under the [original hypotheses](neon/PROBLEM.md) and to identify any missing inference. The journals preserve their working arguments, including claims later corrected or withdrawn. [Standalone candidate submissions](candidates.md) · [Index of dated audits](audits.md)

| Record | Neon XHigh | Carbon High |
| --- | --- | --- |
| Full journal, indexed by section | [Neon sections](neon/journal.md) | [Carbon sections](carbon/journal.md) |
| Latest written self-assessment | [Neon’s assessment](neon/assessment-current.md) | [Carbon’s assessment](carbon/assessment-current.md) |
| Earlier attempts at the full proof | [Neon’s submission](../../neon-xhigh/full-conjecture-attempt.md) | [Carbon’s submission](../../carbon-high/full-conjecture-attempt.md) |
| Computational experiments | [Neon scripts](experiments/neon) | [Carbon scripts](experiments/carbon), [geometric work](experiments/carbon-geometric), [multiscale work](experiments/carbon-multiscale) |

The [dated agent reports and correspondence](reports/README.md) include Carbon’s geometric and multiscale collaborators’ reports. These supply the phase references used in Carbon’s manuscript. Both the submitted arguments and the later corrections are preserved. The archive also contains the [early Carbon brief](../../carbon-high/brief.md) that preceded the independent sessions.

## Outcomes of attempts at the full theorem

| Attempt | Outcome of the audit |
| --- | --- |
| Carbon’s unrestricted harmonic inequality | Withdrawn. Integrating over smoothing scales loses a factor. The corrected term can grow logarithmically for a shear that fixes the half-band. [Submission and correction](../../carbon-high/heat-scale-submission.md) |
| Neon’s growing-strip mixer | Failed the original disk test. A whole white disk stays fixed throughout. Neon then changed the strip motion and obtained a mixer at logarithmic cost. [Original test](../../../proofs/checking-the-sweeping-shear-against-the-prescribed-colors.pdf) · [Corrected construction](../progress.md#25-november-2026--the-repaired-half-width-band-passes-the-every-disk-test) |
| Carbon’s charge for every particle-pair doubling | Withdrawn in its general form. A mixer can contain trajectories that double their separation many times with zero contribution from the proposed velocity cutoff. A bound averaged over enough opposite-color pairs remains open. [Counterexample](../../../proofs/completed-core-doublings-and-the-chord-cutoff.pdf) |
| Carbon’s Phase 54 parking construction | The leaf pairs start too far apart, and the final vertical shift wraps to zero on the torus. Its asserted general pair-separation counterexample remains unverified. [Submission](reports/carbon-geometric/00720-1-to-carbon.md) · [Referee audit](../../../proofs/phase54-endpoint-and-color-tests.pdf) |
| Compactness for arbitrary bounded-compression flows | Gives qualitative divergence of the cost as the disk radius tends to zero. The original theorem requires a logarithmic rate. [Proof](../../../proofs/qualitative-cost.pdf) |
| Replacing a compressible stage by an incompressible stage | Matching a particular stage’s color sets at both endpoints can require unbounded action even when the given compressible stage costs a bounded amount. This leaves open arguments using the disk condition alone. [Proof](../../../proofs/following-a-compressible-color-history.pdf) |

## How to read the record

Start with the [orchestrator’s dated audits](../progress.md) for independent checks, counterexamples and changes of verdict. For example, Carbon’s proposed unrestricted harmonic proof lost a factor in the integral over scales. Its [submission and correction](../../carbon-high/heat-scale-submission.md) preserve both versions. Neon’s small-action separation argument controls a first change of scale. The [proof and audit](../../../proofs/almost-isometries-and-pair-doublings.pdf) identifies the missing estimate for successive changes of scale.

The [earlier research index](../../research-attempts.md) covers approaches preceding the two independent journals. The [project status](../../../STATUS.md) links to manuscripts and reviews. The independent journals below this directory reproduce the workers’ written submissions in chronological sections. Concatenating the sections for one worker in filename order reproduces its journal byte for byte. Script outputs and theorem labels within those submissions are the workers’ claims. Audit findings appear separately in the dated log.

The checkpoint publisher copies updated journal sections, assessments, experiment scripts, written scratch proofs, and any standalone candidate that a worker saves as `candidate-proof.md` in its workspace. Earlier published versions remain in Git history.

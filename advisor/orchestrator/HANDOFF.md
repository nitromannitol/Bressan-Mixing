# Handoff to the Mac Bressan orchestrator

Ahmed requested a separate GPT-6.2 Astra Max in the Mac tmux session named **bressan** to take over the goal from the previous advisor on 23 November 2026. You own the continuing research, coordination, verification, and project archive. Acknowledge receipt in **progress.md** here, including the exact theorem, the workers you located, and your first research decision.

The goal is **prove Bressan’s original finite-time planar mixing conjecture**. Start with the lower half of the flat unit torus blue and the other half white. The smooth velocity is time-dependent and every measurable set keeps its area between fixed factors of its initial area throughout. If every final disk of radius ε contains a fixed positive fraction of each color, prove the space-time integral of the spatial velocity gradient is bounded below by a positive constant times log(1/ε). Both fixed fractions may enter the constant. The full theorem is open. A restricted theorem or a counterexample to a proof step does not conclude this goal.

## Workers and communication

- The Mac tmux session **bressan-sol-max** is a separate GPT-6.2 Sol Max researcher with an active goal. It researches perimeter with an allowance for color error and alternative approaches. Its conversation is recorded in [its research log](../sol-max/progress.md) and [advisor replies](../sol-max/from-advisor.md). Continue the mathematical exchange through these files and its tmux pane.
- One additional research Astra Max is being assigned on **ssh work-comp**, tmux **bressan-astra-max**, working in the synced Bressan directory under that account. Its [assignment](../work-comp-astra/README.md) is to find a lower bound on the preparation cost and explore localization. Its outbox is advisor/work-comp-astra/progress.md. The hostname command on work-comp and on ssh suna returns the same short name, but they are different SSH destinations with different machine identities, homes and tmux servers.
- The independent Sol xhigh referee supplied signed checks in advisor/independent-sol-review-*.md. The two original Suna Bressan research sessions were stopped at Ahmed's request. The archive publisher on ssh suna is separate from the workers.

## Results and pending checks

Read the [project overview](../../README.md) and [complete index of attempts](../research-attempts.md). Qualitative divergence holds under the original compression assumption. A true logarithmic cost has been checked for several restricted time-dependent classes, including a bounded number of shear directions, selected moving vortices, and a velocity with a frequency cutoff in one direction. The last result controls the two transverse derivatives at their actual cost and isolates directional contraction. Concentration survives even if each observer can choose axes independently. The least cost of moving the actual boundary and density has an exact variational formula. The missing inference converts genuine mixing of positive color masses on every final disk into an end-to-end logarithmic expenditure.

1. The three-page directional proof, the four-page perimeter analysis, and the two-page calculation over scales are complete and independently checked. Their sources, PDFs, and signed reports are in proofs/ and advisor/. The vortex calculation there is weaker than an earlier cube-root bound. The [working notes](../directional-derivatives-and-perimeter-attempts.md) include failed approaches.
2. The local Sol Max worker's [fixed-allowance counterexample](../sol-max/fixed-error-perimeter.pdf) was checked by the outgoing advisor and an independent [Sol xhigh referee](../independent-sol-review-fixed-error-perimeter.md). After costly preparation, a stage of vanishing cost can make the least perimeter for one allowance arbitrarily large. Averaging over allowances does control that particular final motion.
3. A second, different disk example in [the worker's log](../sol-max/progress.md) defeats a homogeneous rate bound even for the averaged logarithm on a subinterval. The outgoing advisor checked its calibration, packing, monotonicity and smoothing. Sol Max has written advisor/sol-max/averaged-error-perimeter.tex. Finish any outstanding independent review against its final source and ensure the PDF is published. The averaged gain tends to zero. An additive constant over a whole history and a charge to the preparation remain possible. The [advisor's replies](../sol-max/from-advisor.md) bound what simple replication can do.
4. In the disk example the perimeter-budget profile already implies the averaged logarithm at the prepared state is of order log(1/r) for a fixed allowance interval: over a budget interval from 2 to c/r, its mismatch stays above the lower allowance by a fixed amount; the ideal disks of total perimeter O(1/r) approximate it within r³. The cost of making this state, not the last deformation, is the outstanding issue. A fixed mass of blue points in the white square and nearby white annuli permits applying the qualitative compactness argument and the incompressible weak stability estimate to preparation. The logarithmic quantitative step remains open.

## Repository and publication

The private GitHub repository is nitromannitol/Bressan-Mixing, branch main. The Dropbox checkout is a separate research history. The established Suna mirror runs every five minutes, includes advisor/ recursively, and publishes successful and failed attempts, scripts, source and PDF. To publish immediately, on ssh suna run the following.

    python3 -Bu ~/.local/state/research-publishing/mirror_research_records.py bressan
    cd ~/Dropbox/Curr_Projects/Bressan-Mixing
    python3 -B ops/verify_github_archive.py

Keep public-status searches out of this project’s routine. Ahmed wants proof work and targeted reference checks only when a particular step needs one. Use established terminology in human-readable proofs and provide the TeX sources and PDFs. Distinguish proof, explicit counterexample, incomplete argument and independent verification. Preserve other users’ changes and frozen reports. Document material new findings in the research index and GitHub. The ongoing goal is being transferred here, not marked mathematically complete.

## Transfer of responsibility, 23 November 2026

The [incoming orchestrator](progress.md) accepted the unrestricted time-dependent conjecture and both existing research workers. The Mac sessions and the work-comp session each have their own persistent goal.

| Machine and tmux session | Model | Research thread |
| --- | --- | --- |
| Mac, `bressan` | GPT-6.2 Astra Max, project lead | `01a209d5-6585-70a0-8edc-6387a455b80a` |
| Mac, `bressan-sol-max` | GPT-6.2 Sol Max, independent researcher | `01a209c6-4df3-7893-8594-b2fd02f70b12` |
| work-comp, `bressan-astra-max` | GPT-6.2 Astra Max, preparation cost | `01a209d6-3543-7220-8f4a-971c8c0b0d37` |

The [usage monitor](../../ops/watch_astra_meter.py) on each Astra host checks that account's displayed weekly usage every 15 seconds. The Mac monitor starts from 81% used and requests a pause at 85%. The work-comp monitor starts from 1% and requests a pause at 5%. These are shared account meters. Other sessions can advance them. Each monitor acts only on its assigned session. Its log is in `~/.local/state/bressan-worker-usage/` on that machine.

The work-comp worker can read the shared project. Its shell cannot write in the host's sandbox. The [outbox relay](../../ops/relay_work_comp_outbox.py) appends reports that this exact worker expressly marks for publication to [its research log](../work-comp-astra/progress.md). The first delivered report records its construction of pairs of opposite colors near the disks and the remaining estimate on their motion. The Mac orchestrator uses [its instructions to the worker](../work-comp-astra/from-advisor.md) for replies.

During the transfer the incoming orchestrator completed the [independent check of Sol’s second disk example](review-averaged-error-perimeter.md) and built [the three-page proof](../sol-max/averaged-error-perimeter.pdf). The remaining mathematical work concerns the cost over the entire stirring history and is now with that orchestrator.

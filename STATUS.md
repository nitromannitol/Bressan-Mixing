# Bressan mixing research status

Snapshot from Suna on 2026-11-23 10:53 EST.

**Worker status on 23 November 2026 at 09:52 EST.** At Ahmed’s request the advisor stopped GPT-6.2 Sol XHigh and Gemini Carbon High on Suna. Sol’s saved research goal is paused. Both worker processes and tmux sessions exited.

The project studies the finite-time planar estimate with fixed mixing fraction and compression bounds. The workers' notes give a qualitative divergence argument as the mixing scale tends to zero, and a logarithmic lower bound for divergence-free flows with finitely many shear directions. The general logarithmic estimate remains the research target. [Results and timeline](README.md) · [Qualitative proof](proofs/qualitative-cost.pdf) · [Proof for shear flows](proofs/shear-directions.pdf)

**Steady zero-mean flows.** The main proof draft concerns a smooth, steady, divergence-free velocity with spatial mean zero on the flat torus. It uses a time average of positions along level curves of the stream function. The arguments at boundary tangencies, at trajectories ending inside an attached disk and in the sum over all saddles await independent mathematical review. The reader's edition is eight pages in 12-point type. The initial seven-page version remains available at its dated revision. Sol found errors in the earlier argument for an arbitrary mean. [Current PDF](proofs/steady-zero-mean.pdf) · [LaTeX source](proofs/steady-zero-mean.tex) · [First seven-page draft](https://github.com/nitromannitol/Bressan-Mixing/blob/c1b036da513c8ccdee2ae0906f15f7b639066121/advisor/steady-hamiltonian-mixing.pdf) · [Sol’s audit](astra/boundary-detour-audit.md)

**Further arguments.** The analytic notes contain steady-flow bounds with additional hypotheses, including an omitted velocity direction or a controlled determinant term. The sharp stretching calculation covers two-valued parallel shear profiles. The suggested sharp extension to arbitrary profiles uses Jensen’s inequality in the wrong direction. [Proof for restricted velocity directions](proofs/steady-directions.pdf) · [Estimate with a determinant term](astra/steady-defects.md) · [Proof for a shear with two displacements](proofs/two-valued-shears.pdf) · [Jensen check](astra/boundary-detour-audit.md)

The analytic and geometric workers record their proofs, counterexamples to intermediate estimates, questions and numerical experiments in dated logs. Suna mirrors the project-authored notes and scripts to this private repository when either log changes and records the model handoff after it is confirmed. [Analytic log](astra/updates.md) · [Geometric log](carbon/updates.md) · [Primary references](references/README.md)

The advisor derived an exact one-dimensional optimization for parallel shears and proved the sharp maximum for all two-valued strip profiles of a given variation. At unit action it is (5/2) log((1 + sqrt(5))/2). The accompanying program checks the reduction against full planar assignments. [Calculation and scope](advisor/shear-log-stretch.md) · [Reproducible check](advisor/shear_assignment.py)

On 23 November the advisor checked Carbon’s Cantor construction. Its specified first-stage flow costs at least 1.412, while the script reports 0.447. The geometric-series bound on total action survives. Uniform horizontal and vertical strain estimates on enough points in every leaf still need a proof. The leaf disks occupy a fraction proportional to `(4/9)^J` at depth `J`. [Calculation](advisor/cantor-disk-cost.md) · [Carbon’s construction](carbon/cantor_bullet_braiding_and_record_coarea.md)

The Codex worker switched from GPT-6.2 Astra Max to GPT-6.2 Sol XHigh after the shared weekly meter reported 55%. The same research thread and goal transferred to tmux session `bressan-mixing-sol`. Gemini 4 Carbon High worked in `bressan-mixing-carbon`. [Handoff implementation](ops/astra_usage_guard.py)

At 09:36 EST on 23 November Gemini Carbon’s session displayed an individual quota limit. At 09:37 EST the advisor confirmed the resume dialog on Sol and verified that the original goal was active and the worker was executing research commands.

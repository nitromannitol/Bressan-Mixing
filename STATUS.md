# Bressan mixing research status

Snapshot from Suna on 2026-11-22 23:48 EST.

The project studies the finite-time planar estimate with fixed mixing fraction and compression bounds. The workers' notes give a qualitative divergence argument as the mixing scale tends to zero, and a logarithmic lower bound for divergence-free flows with finitely many shear directions. The general logarithmic estimate remains the research target. [Problem statement](README.md) · [Qualitative argument](astra/qualitative-cost.md) · [Shear-direction estimate](astra/shear-directions.md)

The analytic and geometric workers record their proofs, counterexamples to intermediate estimates, questions and numerical experiments in dated logs. Suna mirrors the project-authored notes and scripts to this private repository when either log changes and records the model handoff after it is confirmed. [Analytic log](astra/updates.md) · [Geometric log](carbon/updates.md) · [Primary references](references/README.md)

The advisor derived an exact one-dimensional optimization for parallel shears and proved the sharp maximum for all two-valued strip profiles of a given variation. At unit action it is (5/2) log((1 + sqrt(5))/2). The accompanying program checks the reduction against full planar assignments. [Calculation and scope](advisor/shear-log-stretch.md) · [Reproducible check](advisor/shear_assignment.py)

GPT-6.2 Astra Max works in Suna tmux session `bressan-mixing-astra`. Gemini 4 Carbon High works in `bressan-mixing-carbon`. The user service switches the same Codex research thread and goal to GPT-6.2 Sol XHigh at a reported 55% of the shared weekly allowance. The latest recorded weekly reading for this snapshot was 54%. [Handoff implementation](ops/astra_usage_guard.py)

# Referee report on `research.md` (Gemini 4 Neon, constructions cheaper than $L/\log L$)

Independent referee, same rules as in `~/bressan-neon-cp/REFEREE-BRIEF.md`. Line numbers refer to `research.md` as it stood when each entry was written; the snapshot time is given in each entry. Test scripts are in `~/bressan-neon-cp/referee-scripts/construct/`. Verdicts: **Correct**; **Correct after a stated local fix**; **Has a gap**; **False**.

Priority:
1. Any claimed lower bound for general smooth flows.
2. Any claimed construction of cost $o(L/\log L)$. For each construction I check the exact maps, the cost bound and the mixing, and I rerun its numerical checks.

Background results used without a new check:
- `refs/sweeping-parallel-bands.tex` (the construction, Theorem 1) and `refs/turns-and-shears.tex` (Theorem 1: the bound for turns and vertical shears).
- The results of `refs/neon-notes.md` and `refs/carbon-notes.md` that I checked in `~/bressan-neon-cp/referee.md` and `~/bressan-carbon-rate/referee.md`. These include Theorems 3.1, 3.5 (Case A), 5.5 and 5.10 and Lemmas 5.9a–5.9b of the Neon notes, and Lemma 2.2 of the Carbon notes.

## Status table

Updated 2026-11-27 09:49 EST, against `research.md` as of 2026-11-27 09:45 (4716 lines). Rows for §20 use the 09:45 numbering; rows for §19 use the 08:51 numbering (unchanged); rows for §18 use the 04:46 numbering (unchanged); rows for §17 use the 03:39 numbering (unchanged). Rows for §16 use the 02:00 numbering (Entry 20 reviewed the 02:00:54 text; the 02:26 changes are recorded in its addendum); rows for §15 use the 01:00 numbering (unchanged); rows for §14 use the 23:21 numbering (unchanged). Rows for §13 use the 22:30 numbering. Rows for §12 use the 21:22 numbering; lines up to 2094 are unchanged. Rows for §§10–11 use the 20:39 numbering; lines up to 1786 are unchanged. Rows for §§1–3 keep the 17:05 line numbers (§3 moved down by 2 lines; Lemma 3.1 is now at line 399, Theorem 3.2 at line 433). No construction of cost $o(L/\log L)$ and no lower bound for general flows has been claimed.

Rule from Ahmed via the supervisor, received 2026-11-27 09:37 EST: never reprove a standard fact; name the theorem with a precise locator and ask for a citation; flag invented names. Applied from the audit entry of 2026-11-27 09:37 on.


**Sharp-target status (2026-11-26 21:37 EST).** The only target is now the sharp bound $\operatorname{cost}\ge cL/\log L$, through (S1) or (S2) of `~/bressan-neon-cp/SHARP-TARGET.md`. Claims toward either are refereed first, and each is tested against the construction of `refs/sweeping-parallel-bands.tex`. As of this time, **no result in any of the three research files claims (S1) or (S2)** for general flows.

*Verified results that bear on the target.*
- *(S2)* is Carbon's fixed-flow concentration inequality (Carbon §9.4, (7.2b)). Carbon's Theorem 10.2 proves it on four classes, including every unit-cost slice of the construction, so the construction attains it. Carbon's Theorem 10.1 reduces it to the case where a thin collar severs the disk.
- *(S1)* is proved in the discrete model of turns and vertical shears (`refs/turns-and-shears.tex`, Theorem 1). For smooth flows it is proved only for restricted classes:
  - shear flows with $K$ directions (Neon's Proposition 5.12, with the factor $K$);
  - pure two-direction shear compositions with $K$ switches (construct Theorem 10.2, which carries a $\sqrt K$ term).
  - Construct Theorem 7.1, uniform in the number of switches, still has a $\sqrt{mL}$ term.

*Routes whose best possible outcome is below $L/\log L$.*
- *The single-shift tail $\omega_*$:* Neon's Theorems 7.3, 8.5 and 9.2, and Carbon's Theorems 12.2, 14.2 and 15.2. It is capped at $\sqrt{L/\log L}$ by $\omega_*\gtrsim\log\log R/\log R$ (Neon's Proposition 7.5(2), Carbon's Theorem 11.1(2)).
- *The concentration tail $\eta^*_{\rm conc}$:* capped at $L/(\log L)^2$.
- *Single-band decoupled moving disks* (Neon §8, Carbon §15): capped at $\log L$ (Neon's Proposition 9.1).

*Update 2026-11-26 21:55 EST.* The goal is widened: a smooth flow that $\frac14$-mixes $A_1$ at scale $\varepsilon$ with cost $o(L/\log L)$ counts equally with the sharp bound. Any claimed construction of this kind is refereed with top priority: its exact maps, its cost, its mixing, and a rerun of its checks. As of this time, **no file claims such a construction.**

*Verified constraints on such a construction.*
- *In Neon's model of shears plus convex bi-Lipschitz turns:*
  - polynomially many shear-direction phases are not enough (Neon's Theorem 5.11);
  - cheaper than order $L$ needs very many small turns (Neon's Corollary 3.6b).
- *In the discrete model of vertical shears, horizontal shears and turns ($S_V+S_H+R$):*
  - more than $L/128$ shear steps, $L^{\omega(1)}$ direction switches, and a turn footprint $>\kappa/32$ (construct §11.3 and Corollary 10.3);
  - for smooth multi-width schemes, unbounded space-time overlap of the turn tubes (construct Theorem 12.5).
- No constraint beyond $\operatorname{cost}\gtrsim\log L$ (Neon's Theorem 8.4, Carbon's Theorem 15.2) is proved for general smooth flows.

*Update 22:35 EST: construct §13 (all Correct; `~/bressan-construct/referee.md` Entry 16).*
- *Routes to (S1) it rules out:* exact (Lagrangian) moving disks, linear summation of Lemma 8.2 alignment defects across scales, band-weighted Cooperman estimates through $\mathrm{BMO}\times L^1$, capture by a single open set, positive-part trajectory integrals, and pointwise maximal or reset bounds.
- *Results that stand:*
  - an exact dual formulation of $E_{\rm pair}$;
  - (S1) implies the $\varepsilon$-truncated torus form of (S2);
  - (S1) reduces, losing only $O(c\log L)$, to a signed radial integral of the singular part of $b$, which is supported on area $\le L^{-A}$.
- None of the four obstruction flows violates (S1) or mixes cheaply.

*Update 22:41 EST: Neon §11 (all Correct; `~/bressan-neon-cp/referee.md` Entry 24).*
- *Reset reduction.* (S1) follows from pair resets with $\iint(1+m)\,d\mu\lesssim1+A$ and stretching between resets polynomial in the dyadic Riesz maximal quantity $\mathcal R_*$. For alternating shears, doubling resets give that polynomial stretching. What remains open is the bound on the number of resets.
- *Routes it rules out:* reset rules that read only the fixed-time spatial rank-two part or the alignment error (a smooth box mixer with exactly rank-one aligned gradients still stretches exponentially in $\mathcal R_*$); per-step bounds on the global Cooperman functional; additive-in-time Bianchini–Seis bounds; and weak-log tail bounds of the form $CA/K$.
- None of these flows violates (S1) or mixes cheaply.

*Update 23:24 EST: construct §14 (all Correct; `~/bressan-construct/referee.md` Entry 18).*
- Neon's reset reduction is a real reduction only for $q=0$; for $q>0$ it is equivalent to (S1).
- **The sharp construction can be smoothed with total rank-two mass $\le\delta$** (uniform turn cost, determinant identity for the rounded-square turns). So resets toward (S1) must be charged to the turning of the shear direction, not to the rank-two part.
- For pure two-direction shear flows (problem (Q0)), doubling resets at any single scale have mass $\le8A$; what is open is the overlap of scales.
- Comoving nested rigid-disk turns cost $\gtrsim J$.

*Update 23:30 EST: Neon §12 and Carbon §17 (all Correct).*
- **Neon Theorem 12.1, toward (S1).** For flows that are a shear at each time, Cooperman's inequality holds with constant $2\pi$, total variation in time, and a localized right side. This gives $E_\varepsilon\le\log384+384\pi\int\mathcal O\,G^Y_{\rm Lag}$: (S1) holds for such flows whenever the final dyadic shells overlap boundedly. The open part of (Q0) is exactly finely intermixed scales.
- **Carbon Theorem 17.1, toward (S2).** (S2) is equivalent to $\int_{E_{\rm sev}}\ell_L\lesssim1+\log L$. The severing set $E_{\rm sev}=\{\ell_L>12+128M(g_{\rm Lag})\}$ consists of points witnessed by thin severed collars, and it is empty for shears in one direction.
- **Routes ruled out:** pointwise bounds by maximal functions of $G_{\rm Lag}$, for (S1) and for (S2); single-scale Cooperman used as a black box (capped at $\sqrt{AL}$); unsigned scale-difference functionals.
- None of these flows violates (S1) or (S2), or mixes cheaply.

*Update 23:34 EST: Neon Theorem 12.3 (Correct).*
- For every continuous map, $\frac12E_{\rm pair}-\log4\le\int\log^+\Lambda^{\rm pt}_{\rm conc}\le\frac{73}2E_{\rm pair}$, where $\Lambda^{\rm pt}_{\rm conc}$ is the centred $\frac78$-concentration stretching factor. So **(S1) is equivalent to a single integral bound with no $\mu$**.
- **(S1) implies (S2)** directly, since $\mathcal M_{\rm conc}(X-{\rm id})\le1+\Lambda^{\rm pt}_{\rm conc}$. **(S2) implies (S1) is not proved**: (S2) uses the uncentred quantity.

*Update 23:58 EST: Neon §13 (both results correct after local fixes).*
- **Toward (Q0)** (Theorem 13.1(1)): for pure $S_V+S_H$ flows, crossings of short level-set components cost at most $8A$, with no loss in $\log L$. So (Q0) is equivalent to bounding crossings of **long edges** at record times, up to $8A$ and a factor $4$ (two-sided since the 00:06 revision). That term is not bounded; trivially it is $O(AL)$.
- **The sharp construction** (13.1(3)): resets there are paid by spatial turning of the shear direction, $\ge\frac\pi2(1-\eta)n\asymp$ cost for every $p$, while the rank-2 mass tends to $0$. A proof of (S1) must charge resets to $|D_xb|$ itself.
- **Route ruled out:** dwell-time bounds of the kind suggested in construct §14.4 (13.1(2)).
- *Update 00:16:* Neon Theorem 13.3 (Correct) adds a cross-coupled 2D rising-sun inequality ($|\Omega_{++}|\le A_VA_H$). It gives quadratic bounds $\lesssim A_VA_H$ on resets for 2- and 4-epoch shear flows, with any folding, and bounds resets driven by a single epoch by $16A$ for any number of switches. (Q0) now reduces to resets assembled from many small epochs.
- Prop 13.2 bounds lifted monotone shear flows ($E_\varepsilon<20+2A$). Its hypothesis excludes every nontrivial torus flow, so it is a heuristic for why folding is needed.

*Update 00:02 EST: Carbon Theorem 17.2 (correct after a local fix).*
- **Route ruled out for (S2):** every pointwise bound on $\ell_L(u)$ by $g_{\rm Lag}$, the Jacobian reset count $m$, $\mathcal H_\varepsilon$, and linear (weak-$L^1$) maximal functions of $g_{\rm Lag}$ and $g_{\rm Eul}$. A cascade of cost $<\frac1n$ has all of these $O(1)$ on an open set where $\ell_L=L\to\infty$.
- (S2) still holds for it, because the bad set has tiny area. So (S2), like (S1) (Neon 12.2(2)), can only be proved as an integral inequality.

*Update 00:59 EST: Neon §14 (both theorems Correct; both are conditional reductions).*
- **Toward (Q0)** (Theorem 14.1): (Q0) follows from a one-particle Lagrangian rising-sun bound (LRS), $|\Omega_{\rm Lag}(b)|\le C_0A\varphi(A)$. The large-scale and low-drift regimes are settled unconditionally. What remains is particles that drift farther than the witnessing scales in both directions.
- **Toward (S1)** (Theorem 14.2): an explicit reset rule for **every** smooth flow has the between-reset bound $<700(1+\mathcal R_*)$, and turning and cap resets contribute $\le1+20A$. So **(H-COUPLE)** ($\iint m_{\rm trans+tube}\,d\mu\le C$ at unit cost) implies (S1) and cost $\ge cL/\log L$. (H-COUPLE) is open, at least as hard as (Q0), and not yet checked on the sharp construction.

*Update 01:06 EST: construct §15 (all Correct; obtained independently of Neon §14.1).*
- **Toward (Q0)** (Theorem 15.1): a parallel reduction by dyadic windows in cost-time. Regimes 1 and 2A are settled ($\le129\delta^{6/5}$ per window, and macroscopic resets contribute $\le4100A$). What remains is Regime 2B, ultra-delayed resets at tiny scales.
- (Theorem 15.2) An exact divergence identity gives $\|\nu_\Phi-{\rm Leb}\|_{\rm TV}\le A_VA_H$ for $\le3$ steps. A Jacobian bound holds before a stopping time. The linearized core reduces to the fold set or to the hypothesis (CONE-L2).
- (Theorem 15.3) Four smooth obstructions rule out naive routes: $L^2$ cone bounds, vertical-projection bounds, global Jacobian control without stopping, and summing over single shells.

*Update 01:37 EST: Carbon §18 (both Correct).*
- **(S1) and (S2)** (Theorem 18.1): (S2) implies (S1), and (S1) at unit cost implies the uncentred (S2) for the lifted displacement at scales $\ge\varepsilon$. The proof uses a $K$-fold covering rescaling to remove winding.
- On the sharp construction, more than half of the high-stretch set lies in the severing set $E_{\rm sev}$. So **(S2) cannot be proved through weak-$L^1$ tails on $E_{\rm sev}$**.
- **New candidate sharp target (S3)** (Theorem 18.2): $\Delta\mathcal H^{\log}_\varepsilon(X_1(D_0))\le C(1+\log L)$ at unit cost, for every set $D_0$, where $\mathcal H^{\log}_\varepsilon$ is a truncated log-Sobolev energy of the set. It implies cost $\ge cL/\log L$.
  - It holds for every bi-Lipschitz measure-preserving map with a bound $\frac14\log(\sqrt2M)$ (Koopman–Loewner), and for shears in one direction.
  - One slice of the construction attains $\gtrsim\log L$. Whether every slice of the construction satisfies (S3), for every set, is not yet checked.

*Update 01:43 EST: Neon §15. Correction: (H-COUPLE) is false.*
- Neon Theorem 15.2(1): a static unit-cost ribbon flow makes the transverse and tube reset count of Theorem 14.2 grow like $\log N$ on stationary pairs. So **(H-COUPLE) is false**, and the 00:59 line above calling it "open" is wrong. The ribbon itself satisfies (S1).
- **Repair** (Theorem 15.2(2), Correct): gate Trigger 3 by $\phi_{\rm ramp}(|\Delta_\parallel|/r_r)$. This keeps the bound $<700(1+\mathcal R_*)$, and every transverse or tube reset then expands the distance by $\ge\frac32$. So **(H-COUPLE') implies (S1) and cost $\ge cL/\log L$**. (H-COUPLE') is open. A small-scale numerical audit of the construction supports it.
- **Toward (Q0)** (Theorem 15.1, correct after a fix to the torus constant): localization to tiles, a displacement-ratio bound, and a synchronized rising-sun bound remove most of the remaining regime of (LRS). Left is a deep residual: high drift inside the tiles, sub-displacement scales, and gains in $V$ and $H$ separated in time.

*Update 02:05 EST: construct §16 (all Correct).*
- **Toward (Q0):** a Brouwer-degree barrier (Theorem 16.1) links nonlinear doubling to the linearized set $\{UW\ge\frac1{16}\}$ at the level of pairs.
- An adaptive recursion of comoving boxes (Theorem 16.3) gives, for **any number of switches**, $|\Omega^{(\ge\varepsilon)}_{\rm Lag}|\le11000L^2A_VA_H$. So every reset of cost-length $\le L^{-2}$ is bounded ($\le220000A$).
- Open: windows of cost $\delta\in(L^{-2},\frac1{32}]$ in Regime 2B with high drift.
- Theorem 16.2: bounds on pushforward and fold sets for few steps; constant 1 in (CAUSAL-TV) fails at 4 steps.

*Update 02:12 EST: Neon §16. Correction: (H-COUPLE') is false too.*
- Neon Theorem 16.2(2): a moving vertical ribbon added to the modified construction forces $\gtrsim\log n$ transverse or tube resets per unit cost under the ramp-gated unsigned trigger. So **(H-COUPLE') is false**, and the 01:43 line above calling it "open" is wrong. The flow satisfies (S1).
- **New repair** (Theorem 16.2(3), Correct): the **signed** tube-end rate $\gamma^{\rm end}_\omega$, which depends only on the relative velocity at scale $r_r$ near the ends of the tube. It keeps the bound $700$ and the expansion by $\frac32$. So **(H-COUPLE-END) implies (S1) and cost $\ge cL/\log L$**. (H-COUPLE-END) is open; it has been tested only at small parameters.
- Theorem 15.1 is now Correct (torus constant fixed). Theorem 16.1 extends it to pointwise displacements relative to the tile.

*Update 02:22 EST: Carbon §19 (both Correct, 19.1 after a constant fix).*
- **(S3) passes the construction test** (Theorem 19.1(2)): every unit-cost slice of `refs/sweeping-parallel-bands.tex` changes $\mathcal H^{\log}_\varepsilon$ of every set by $\le12(1+\log L)$, and one slice attains $\gtrsim\log L$. So (S3) holds with equality up to constants on the construction. It is open for general flows.
- **Reset route** (Theorem 19.2): a steady vortex independently refutes the unsigned (H-COUPLE). A signed time-integrated flux trigger gives a between-reset bound $<256(1+\mathcal R_*)$ with no Gronwall step. So (H-COUPLE$_{\rm net}$) implies (S1).
- The live forms of the reset route are now Neon's (H-COUPLE-END) and Carbon's (H-COUPLE$_{\rm net}$). Both are open.

*Update 02:56 EST: Neon §17 (all Correct).*
- **(H-COUPLE-END) holds on the sharp construction** (Theorem 17.3): $\iint m^{\rm end}_{\rm trans+tube}\le228000(1+{\rm cost})$, aggregated over the whole flow. So the reset route passes the construction test, as (S3) does (Carbon 19.1(2)).
- A further weakening, (H-COUPLE-TS) with a time-signed suffix trigger, also implies (S1) (Theorem 17.2).
- **Toward (Q0)** (Theorem 17.1): on windows $\delta\in(L^{-2},\frac1{32}]$, every witness with a large product of scales or aspect ratio $\ge L^2$ is eliminated, leaving nearly square scales $<L\exp(-\frac12\delta^{-1/2}\cdots)$. Without folds, (CAUSAL-TV) holds with constant 1 for any number of switches.
- Still open: (Q0), (H-COUPLE-END), (H-COUPLE-TS) and (H-COUPLE$_{\rm net}$) for general flows, and (S3).

*Update 02:58 EST: Carbon §20 (20.1 correct after a local fix, 20.2 Correct).*
- **First unconditional result on the coupling counts for general smooth flows** (Theorem 20.2(1)): resets at scales $r_r\ge{\rm cost}(b|_I)^\alpha$, $\alpha<\frac12$, contribute $\lesssim_\alpha1+A$, for both $m^{\rm end}$ and the new $m_{\rm weak}$. The proof uses a Loomis–Whitney bound on comoving path lengths.
- The exponent $\frac12$ is sharp (crossed dipoles, Theorem 20.2(2)). Below scale ${\rm cost}^{1/2}$ a proof must use spatial disjointness.
- (H-COUPLE-WEAK) (Theorem 20.1) also implies (S1), with a between-reset bound that needs no Gronwall step. It is open.

*Update 03:33 EST: Neon §18 (all three theorems Correct).*
- **For every smooth flow** (Theorem 18.1), resets of the three signed couplings with $r_r\ge c_0\,\mathrm{cost}(I_r)^{1/2}$ contribute $\le(1+1.2\cdot10^7/c_0)A$, with no logarithmic loss. Here $\mathrm{cost}(I_r)$ is the cost of the reset interval itself.
- This removes only resets that are cheap for their scale. Every reset of a pure shear costs $\ge r_r$. So neither 18.1 nor the shear exponent $\alpha<1$ of 18.2 reduces the (Q0) gap at small scales; the latter gives only $\lesssim A\log(2/r)$ for resets at scales $\ge r$.
- **(H-COUPLE-END/TS/WEAK) hold on every unit-cost slice of the sharp construction** (Theorem 18.3).

*Update 03:38 EST: construct §17 (all three theorems Correct), and the Carbon 20.1(1b) fix.*
- (Q0): resets with $rD\ge\eta_{\rm eff}(\delta)=\frac14e^{-\delta^{-1/2}/(2\log^2(1/\delta))}$ on windows of cost $\delta$ contribute $\le305+306A$. A random-shift trisection tree gives $|\Omega^{(rD\ge\frac143^{-K})}_{\rm Lag}|\lesssim K^2A_VA_H$.
- The open part of (Q0) is still windows $\delta\in(cL^{-2},\frac1{32}]$ with $rD<\eta_{\rm eff}(\delta)$. Since $\eta_{\rm eff}\ge0.018$ for $\delta\ge10^{-6}$, that is almost all scales on windows of moderate cost.
- Carbon Theorem 20.1 is now Correct, with the stage-1 flux included.

*Update 03:45 EST: Carbon §21.* Overlap and packet-localization bounds for (H-COUPLE-WEAK/END), all for restricted settings.
- **Theorem 21.1 (Correct):** $\iint m\le48\,M_{\rm ov}\,\mathrm{cost}$ in terms of the multiplicity of the space-time tubes.
- **Theorem 21.2 (Correct after a local fix):** for disjoint packets, $\iint m\le\sum_\alpha(4+9M_\alpha)|Q_\alpha|$.
- **Theorem 21.3 (Correct after a local fix):** a comoving-box tree for general flows, with a logarithmic loss.
- None of these proves (H-COUPLE-WEAK) or (S1) for general flows.

*Update 03:58 EST: Neon §19 (all three theorems Correct).*
- **For every smooth flow** (19.2(1c)), resets driven by level-set components of perimeter $\le\kappa R$, summed over all scales, contribute $\le544\kappa A$, with no logarithmic loss. Every dyadic shell contributes $\le192A$.
- What remains of (H-COUPLE-WEAK/TS/END) are resets that are slow for their scale, have low strain, and are driven by large sheets. (Q0) lies entirely in this class and is unchanged.
- The tiled dipoles $b_{\delta,N}$ satisfy (S1), and mixing with them costs $\Omega(L)$ (19.1).

*Update 04:04 EST:* Carbon adopted the fixes to Theorems 21.2 and 21.3, which are now both Correct.

*Update 04:31 EST: construct §18.*
- Theorem 18.1 (Correct) settles (LRS) and unit-cost (Q0), with bound $139$, for **monotone** shear flows on $\mathbb R^2$. This is a restricted model with no analogue on $\mathbb T^2$.
- Theorem 18.2 (Correct after a local fix): its image lemma (1b) is false as stated (counterexample in construct item 79); the other tools are correct.
- (Q0) on $\mathbb T^2$ is still open.

*Update 04:37 EST: Neon §20 (20.1 Correct; 20.2 correct after a local fix).*
- **For every smooth flow, at all scales** (Theorem 20.1): resets driven by short level-set loops, bent squares (Jones's $\beta$-numbers) or hairpins contribute $O_{M,K}(A)$.
- What remains are resets driven by flat, through-crossing, nearly parallel long level curves (angle spread $\le6/M$). (Q0) lies entirely in this class.
- Two-family curvilinear shear flows conjugate exactly to pure $V+H$ shears (Theorem 20.2(3)).
- The claimed "quantitative lock" to straight, $V+H$ or affine flows on each square is heuristic.

*Update 04:49 EST: Carbon §22 (all three theorems Correct); construct 18.2(1b) fixed.*
- Shear filaments of arbitrary thinness (Theorems 22.2 and 22.3): flows made of disjoint filament packets, and oblique straight shears with at most one direction switch per cost-time cell, satisfy reset bounds of order the cost, with no Lipschitz norm and no $L$.
- Cells with $\ge2$ switches, the multi-angle analogue of (Q0), remain open.
- Curved thin filaments between plateaus are expensive (22.1(2), flux squeezing).
- Construct Theorem 18.2 is now Correct: the image lemma is the lower bound, and two-sided for homeomorphisms.

*Update 04:55 EST: Neon §21 (both theorems correct after local fixes); Neon 20.2 now Correct.*
- Time-varying straight shears with bounded angle variation conjugate to pure $V+H$ shears (21.1(1)).
- Two-direction shears at any angle reduce to (LRS)/(FIXED-TOY-2B), uniformly in the angle (21.1(2)).
- (Q0), with bound $147$, and an (S1)-type bound hold for **monotone** opposite-vorticity two-direction shears on $\mathbb R^2$. This is a restricted model, and the bound is proved only for $A\le1$.
- Fast switching at scales $\ge48\delta_{\max}$ reduces to steady averaged fields (21.2).

*Update 05:11 EST: Neon §22 (both Correct).*
- Three-epoch oblique straight shears (two switches) are bounded uniformly in the angles. The bound sums to $\le3.4\cdot10^6A$ over cells with at most two switches.
- Blockwise Magnus averaging provably cannot reach scales below one cycle.
- Open for straight shears: three or more switches inside small cost windows. This is the multi-angle form of (Q0).

*Update 05:14 EST:* Neon adopted both §21 fixes. Theorems 21.1 and 21.2 are now Correct: the pair-stretching bound is stated for unit cost on $\mathbb R^2$, and the cone bound for localized resets only.

*Update 05:53 EST: Neon §23 (all three theorems Correct). Significant progress on (Q0).*
- **Theorem 23.1:** a record-set pushforward inequality plus induction over the cross maps gives $|\Omega_{\rm Lag}|\le100\cdot5^kA_VA_H$ for $2k$-epoch pure $S_V+S_H$ flows.
- **So (Q0), and with it (S1), holds for pure shear flows with any bounded number of switches**, and whenever cells of cost $\delta$ have at most $\log(1/\delta)/\log5$ switches.
- (Q0) remains open for cells with many more switches. Theorem 23.3 shows that switch-independent incremental potentials cannot close it.
- Four-epoch oblique straight shears are bounded uniformly in the angles (23.2).

*Update 05:57 EST: Carbon §23 (all three theorems Correct).*
- Continuum non-monotone pure shear flows on $\mathbb T^2$ are controlled for 3 and 4 epochs: $|\Omega_{\rm Lag}|\le512A_VA_H$ and fold sets $\le256A_VA_H$.
- Unstopped folds are not controlled by pushforward TV, but stopped folds are.
- This is consistent with Neon 23.1 (any fixed number of epochs, constant $100\cdot5^k$).

*Update 06:14 EST: Neon §24 (both Correct).*
- **Conditional chain (Theorem 24.2): (CORE-FLAT) $\Rightarrow$ (H-COUPLE-WEAK) $\Rightarrow$ (S1) $\Rightarrow$ cost $\ge cL/\log L$.**
- For every smooth flow, all weak-coupling resets outside a "core" class (fine scale, slow for their scale, low strain, driven by flat sheets) are bounded by $C_{\rm red}A$.
- (CORE-FLAT), the bound on the core resets, is open by design. It contains the open part of (Q0) plus a multi-scale gluing problem, and it holds on the sharp construction.
- Theorem 24.1 gives the single-square local lemmas (flat-sheet straightening, local rigidity).

*Update 07:00 EST: Neon §25 (all Correct; no new general-flow result).*
- 25.1 gives general Jacobian lemmas in oblique coordinates (a Brouwer degree barrier and a sharp fold barrier).
- 25.2 gives a rising-sun inclusion for two-family straight shears at any angle, and a bound for monotone opposite-vorticity shears on $\mathbb R^2$.
- 25.3 reduces alternating two-family shears on $\mathbb T^2$ to an open fold-set bound.
- **(CORE-FLAT) and (S1) remain open.**

*Update 07:08 EST: Carbon §24 (24.1 and 24.2 Correct; 24.3 Correct after a stated local fix).*
- Record-set calculus and half-space coupling for pure $S_V+S_H$ flows.
- A bound independent of switch count, conditional on an open concentration hypothesis $\Lambda$.
- An unstacking-cascade obstruction with $n_{\rm ep}\ge5$ epochs to stepwise potentials for (Q0). The flow satisfies (S1), so it is not a counterexample.
- Restricted class only. Nothing new toward (S1), (S2) or (S3) for general flows.

*Update 07:21 EST: Neon §26 (26.1 and 26.4 Correct; 26.2 and 26.3 Correct after stated local fixes).*
- Rigidity without mollification (26.1).
- A corona decomposition of flat level curves, with change counts summable over all scales and Lipschitz locking (26.2).
- An entropy bound replacing $k_1k_2$ by $(2+\ln k_1)(2+\ln k_2)$, conditional on the fold-set bound (26.3).
- An extension to $K\ge3$ shear families (26.4).
- **(B) is reduced, not resolved.** The $L^1$ residual per scale is still not summable without loss of $\log L$. (CORE-FLAT) and (S1) remain open.

*Update 07:39 EST: Neon adopted both §26 fixes. Lemmas 26.2 and 26.3 are now Correct.* The §26 introduction now states the scope correctly; only one cosmetic overstatement remains, in the §27 table. (CORE-FLAT) and (S1) remain open.

*Update 07:48 EST: Neon §27 (all four lemmas Correct).*
- 27.3(1) is new and unconditional for two-family straight shears: resets with $r_r\ge\mathrm{cost}(b|_{I_r})$ are $\le165000\,A$.
- 27.1 and 27.2 handle exact steady shears and exact curved one-family coronas.
- 27.4 removes $K^2/\sigma_{\min}$ from the set bounds, but not from reset counts: adjacent-sector configurations, and narrow cones without a reset inclusion, remain.
- **(B-residual), (A1) and the rest of (A2) remain open, so (CORE-FLAT) and (S1) are still open.**

*Update 07:55 EST: Carbon adopted the item-102 fix to 24.3, which is now Correct.* The concatenation remark is now labelled heuristic. There is no new claim toward (S1), (S2) or (S3).

*Update 08:19 EST: Carbon §25 (all Correct; restricted class).*
- Exact Glimm/Piola and record-set pairwise identities for pure $S_V+S_H$ flows, and a sharp $\frac12A_VA_H$ bound for $\le3$ epochs.
- Obstructions with $\ge4$ epochs to pair-by-pair, commutator and unsigned-time-integral potentials. All the obstructing flows satisfy (S1).
- Nothing new toward (S1), (S2) or (S3) for general flows.

*Update 08:27 EST: Neon §28 (28.1 and 28.2 Correct after stated local fixes; 28.3 Correct).*
- 28.2 bounds resets for straight-shear flows with any number of directions, with a universal constant and modulo the Whitney fold set (A1). Four local repairs are needed: weight restriction, a constant, a false "never stopped" claim, and the expansion radius.
- 28.1 settles globally unfolded two-family flows without a factor $\log m_{\rm sw}$. Its narrowing of the residual gap is unproved and holds only modulo (A1).
- **(A1), (B-residual) and part of (A2)(i) remain open, so (CORE-FLAT) and (S1) are still open.**

*Update 08:33 EST: Neon adopted the cosmetic point on 27.3 and the scope point on 27.4.* The fixes to §28 (items 168–169) are still pending.

*Update 08:55 EST: Carbon adopted the item-105 fixes to 25.2(2b).* (S1) is now stated per $m$, and the identity region is now correct.
*Update 08:55 EST: Construct §19 (both Correct).*
- Discrete half-plane pure-shear words: an exact conservation law, and $\#{\rm empty}\le C_{\rm row}$ for all 3-sign words and all 2-block 4-sign words, independent of switches. This is new positive progress on the discrete (Q0) core.
- Three agents now independently obstruct linear Glimm integrations.
- General 4-sign words, and the continuum fold set (A1), remain open. Nothing new for general flows.

*Update 08:58 EST: Carbon §26 (all Correct; restricted class).*
- Final-map determinant and coarea laws ($\det DX_1=1$), and a switch-independent bound on $\mathcal J_{\rm rec}$ in terms of the support envelope.
- Obstructions to off-diagonal bilinear bounds, final-displacement norms, and separable slice-TV bounds.
- Nothing new toward (S1), (S2) or (S3) for general flows.

*Update 09:04 EST: Neon §29 (all Correct; (A1) not proved).*
- A final-map topological reformulation of the fold set ($|\mathcal M_{\rm fold}|\le\frac{15}7$TV).
- Refutations of raw-geometric and polygonal excess from 4 epochs on, a uniform (S1) for the horseshoe, and sharp discrete ncross $\le4K_VK_H$ for $\le5$ epochs.
- **§30 wrongly lists (B) as closed.** The open core of (CORE-FLAT) is still (A1) + (B-residual) + part of (A2)(i).
- The §28 fixes (items 168–169) are still pending. (S1) remains open.

*Update 09:07 EST: Neon adopted all §28 fixes (items 168–169), so Theorems 28.1 and 28.2 are now Correct.* (A2-residual)(ii) is closed modulo (A1). The §30 claim that (B) is closed (item 175) is still uncorrected.

*Update 09:12 EST: Neon corrected the status of (B) in §29 and §30 (item 175).* No open referee points remain on Neon. The open core of (CORE-FLAT) is (A1) + (B-residual) + (A2)(i), and (S1) is still open.

*Update 09:37 EST: new rule from Ahmed (cite standard facts, flag invented names). I ran a standard-facts audit of the current frontier.* Verdicts are unchanged.
- **Neon (Entry 45, items 176–177):** the Poincaré–Miranda theorem (25.1(1), 28.1), the three-lattice theorem and the David–Semmes corona decomposition (26.2), the Stein–Weiss lemma (26.3), and Riesz's rising-sun lemma (29.1) are reproved and should be cited. A list of invented names is flagged.
- **Carbon (Entry 32):** Riesz's rising-sun lemma (24.1) and the Piola identity (25.1) should be cited. Invented names are flagged.
- **Construct (Entry 24):** mostly invented names ("Jump-Front Theorem", "causal Glimm", "ghost points"), plus Riesz's rising-sun lemma.

*Update 09:49 EST: Construct §20 (both Correct).*
- **The exact-constant discrete targets are refuted:** $\#{\rm empty}_{\rm row}\le C_{\rm row}$, and the torus sum law $\#{\rm empty}_{\rm row}+\#{\rm empty}_{\rm col}\le2K_VK_H$ (ratio $\frac{19}{18}$; continuum TV sum $\frac{19}{36}A_VA_H>\frac12A_VA_H$ at 4 epochs). I reproduced the counterexamples independently.
- A bound with some constant $C$, which is all (Q0) and (A1) need, is not refuted.
- New positive results: a cubic bound for every 4-sign word, and $\|M^{\rm row}-1\|_1\le L_VL_H$ for $\le3$ epochs.
- Neon §30's discrete target "$\le2K_VK_H$" should now read "$\le C\,K_VK_H$".

*Update 09:55 EST: Carbon fixed the two cosmetic points in §26.* The standard-facts requests (Carbon Entry 32) are still pending.

*Update 10:02 EST: Carbon §27 (both Correct; restricted class).*
- Construct's causal laws transfer to arc shifts on $\mathbb Z_N^2$ and to smooth pure $S_V+S_H$ flows, giving TV$_{\rm row}$+TV$_{\rm col}\le\frac12A_VA_H$ for flows whose $\pm$ slope supports are separated, with any number of switches.
- The 11-step witness ($\Lambda_*\ge\frac{10}9$) is weaker than Construct 20.1's $\frac54$; Carbon should cite it.
- Nothing new for general flows.

*Update 10:12 EST: Neon §30 (all three theorems Correct; restricted class).*
- Neon proves $\#{\rm empty}_{\rm row}\le C_{\rm row}$ for 4-sign words with $\le3$ epochs, and the causal crossing law $\mathrm{nc}_{VH}\le\mathrm{VH}$ for $\le5$ epochs ($4\,\mathrm{VH}$ on $\mathbb Z_N^2$).
- Neon's §31 still lists the exact law $\#{\rm empty}_{\rm row}\le C_{\rm row}$ at $\ge4$ epochs as open, but Construct 20.1 refuted it. Neon's annealing audit also misses $P_2$.
- Carbon fixed a reversed inequality in (27.9) at 10:01 (Carbon Entry 33 addendum).

| Claim (location in `research.md`) | Verdict | One line |
|---|---|---|
| Proposition 1.1 (lines 23–85) | **Correct** | The baker map $\beta$ equals three affinely conjugated quarter turns plus a translation, realized smoothly at cost $\le36$. The closed form (1.1) of $F_s=\beta^{-s}S_{2^{-s}}\beta^s$ holds, at cost $\le72s+2^{1-s}$. Checked exactly with rational arithmetic; the agent's checks reproduce. This closes the realization question left open in `earlier/referee.md` #17. |
| Theorem 1.2 (lines 91–155) | **Correct** | The trace bound $\int_{\mathbb T}|b_1(a,\cdot)|\le\frac{\sqrt3}4\|D_xb\|_{L^1}$, and the bound on the average number of crossings of a moving vertical front by area preservation and the Banach indicatrix. Any scheme in which a fixed fraction of the fluid crosses one sweeping front $J$ times pays $\Omega(J)$ outside the front. |
| Lemma 2.1 (lines 210–248) | **Correct** | Standard Hardy–Littlewood bounds with explicit constants. |
| Lemma 2.2 (lines 250–304) | **Correct** | Localized Crippa–De Lellis bound for arbitrary smooth flows in convex sets, charged in $L\log L$ or $W^{1,p}$ ($p>1$), plus $6D^2$ for crossing pairs. Known in substance; new as packaged. |
| Theorem 2.3 (lines 310–377) | **Correct** | $m$ phases of rational BV shears with arbitrary localized flows give $m+\widetilde A_{\rm loc}+A_S\gtrsim L/\log L$. It follows the proof of `refs/turns-and-shears.tex` with Lemma 2.2 at the localized steps. |
| Lemma 3.1 (lines 397–429) | **Correct** | Exact radial split of a circular vortex at radius $r_*$, with $\|v_{\rm in}\|_{L^1}\le\frac{2\pi}3\int_0^{r_*}s^3|\partial_s\Omega|$. |
| **Theorem 3.2** (lines 431–512) | **Correct** | A lower bound of order $\log L$ for $K$-shears plus arbitrary moving circular vortices plus $W^{1,p}$ fields ($p>2$). Every step checked: the moving disks of Neon's Theorem 5.5 relative to the reference field, the summation over bands, and the optimization over $Q$. For vortices alone the rate $\log\log(1/\varepsilon)$ was already known (`refs/earlier-attempts.md`, "adding velocity errors over scales"). The combination with shears and $W^{1,p}$ fields is new as far as I can tell. |
| Theorem 4.1 (lines 538–583) | **Correct** | Removes the $+m$ of Theorem 2.3 by a one-dimensional maximal function on the initial segment of each phase: $\widetilde A_{\rm loc}+A_S\gtrsim L/(K\log L)$ for $m\le L^K$. Same device as Neon's Theorem 5.11. |
| Lemma 4.2 (lines 591–651) | **Correct** | Split $w=w*\phi_\delta+(w-w*\phi_\delta)$: the high part has $L^1$ norm $\le\delta\|D_xw\|_1$, and the low part satisfies the moving-disk estimate with $40+10\sqrt2\sqrt{\log(\rho/\delta)}$ times $M(|D_xw|^2)^{1/2}$. Every constant checked. |
| Theorem 4.3 (lines 653–683) | **Correct** | $K$-shears plus vortices with macroscopic cores plus $W^{1,2}$ fields charged by $\int\|D_xw\|_{L^2}$: order $\sqrt L$. With vortices at all radii: order $\sqrt{\log L}$. |
| Theorem 4.4 (lines 689–752) | **Correct** | (4.9)–(4.11) hold. They remove the core-ratio hypothesis of Neon's Theorem 5.10 (order $\sqrt L$) and give order $L^{1/3}$ for $W^{1,2}$ disk flows. The overstated consequence at lines 532 and 710 is now the product bound $(1+A_{\rm area})(1+A_V)\gtrsim L_0$; fixed (Entries 2–3, items 13 and 15). |
| §3 citation note (lines 388–390) | **Fixed** | Now cites the earlier order-$\log L$ bound for vortices (Entry 2, item 9). |
| Theorem 5.1 (lines 801–840) | **Correct** | Neon's band inequality (5.14) summed over blocks of light dyadic scales: the factor $1+32A_{\rm area}/\kappa$ of Neon's Theorem 5.8 becomes $1+2S_{\rm eff}$, and $S_{\rm eff}\le$ the number of occupied turn scales. |
| Proposition 5.2 (lines 846–873) | **Correct** | Part 1 is a genuine counterexample to the agent's own heuristic (1.6), with ratio $>\frac1{24}\log\frac m{2c}$. The constant is corrected at line 861 (Entry 4). Part 2: one shear stretches pairs by at most $m\log(1+\frac{4c}m)+4c\log(1+\frac m{4c})$. |
| Proposition 5.3 (lines 882–918) | **Correct** | The loss of order $D\rho$ for pushing a moving disk through a turn of diameter $D$ is sharp even for the signed averaged increment, for one strip-exchange configuration. The overview at line 793 and the description of $D(c)$ at line 897 are fixed (Entry 4). |
| Lemma 6.1 (lines 963–1016) | **Correct** | The rescaling $T_\lambda(x,y)=(\lambda x,\lambda^{-1}y)$ turns shear costs into $c_V/u$ and $c_Hu$, keeps half-turns isometric, and makes quarter turns $\max(u,u^{-1})$-Lipschitz. The moving-disk estimates carry over to $\mathbb T^2_\lambda$. |
| Theorem 6.2 (lines 1020–1070) | **Correct** | Pure vertical and horizontal shears: $\frac\kappa8L_0\le47+44\sqrt{c_Vc_H}+\frac\kappa8\log(1+\max)$, matched up to constants by the unbalanced cat maps $(H_{1/k}V_k)^r$. A sharp form of Cooperman's theorem; new. |
| **Theorem 6.3** (lines 1076–1123) | **Correct** | Half-turns plus vertical shears plus horizontal shears of total cost $c_H$, with any number of switches: cost $\gtrsim L^{2/3}/(1+c_H)^{1/3}$. This beats order $\sqrt L$ when $0<c_H=o(\sqrt L)$; for $c_H=0$, `turns-and-shears` already gives $L/\log L$, as now stated. Claim 2 fixed (Entry 6). |
| Theorem 6.4 (lines 1129–1155) | **Correct** | Pure vertical and horizontal shears at one fixed scale: stretching $\le m(47+\log(1+\max/m))+44\sqrt{c_Vc_H}$, for any number of switches. |
| Theorem 7.1 (lines 1196–1281) | **Correct** | Pure vertical and horizontal shears, any number of switches, all scales: stretching $\le m(51+\log(1+2Lc_{\max}/m))+24\sqrt{mL}(c_Vc_H)^{1/4}$, plus an adaptive bound (7.2) in terms of the distribution of final distances. |
| **Corollary 7.2** (lines 1287–1333) | **Correct** | $K$ rounds of arbitrary turn blocks alternating with mixed-direction shear blocks: cost $>\kappa L/(147456K)$. So order $L$ for $K=O(1)$, where only order $\sqrt L$ was known; and any $o(L/\log L)$ composition needs $\Omega(L/M)$ alternations. New. |
| Lemma 8.1 (lines 1386–1419) | **Correct** | Cutting the maximal function off at scale $\varepsilon$: one shear of cost $c$ stretches pairs at most $8c(1+\log^+\frac m{8\varepsilon})\le8cL$, linear in $c$. So $A_S\le\kappa/256$ forces $A_R\gtrsim\kappa L$. |
| Theorem 8.2 (lines 1425–1492) | **Correct** | All-scales weighted pair-stretching for the full model of shears and turns, with no limit on switches or alternations: $E_\varepsilon\le48m+200A_R+40\sqrt{(m+A_{\rm area})A_SL}$, plus an anisotropic form. On its own it gives order $\sqrt L$. |
| Corollary 8.3 (lines 1498–1534) | **Correct** | For every split into $K\le L/192$ blocks: $A_R\gtrsim L$, or $A_S\gtrsim L/K$, or $\sum_r\sqrt{a_rs_r}\gtrsim\sqrt L$. Plus a combined inequality (8.5) for four kinds of block. This removes the purity hypothesis and the $\log L$ in the range of $K$ from Corollary 7.2. |
| Theorem 9.1 (lines 1562–1683) | **Correct** | Pure vertical and horizontal shears, any number of switches, pairs at a $\frac18$-Lipschitz scale field $\rho(z)$: stretching $\le m(227+\log(1+c_{\max}/m))+220\sqrt{c_Vc_H}$, with no factor $L$ or $\sqrt L$. Proof by eight disjoint families of Whitney disks on $\mathbb T^2_\lambda$. |
| Theorem 9.2 (lines 1689–1746) | **Correct** | For $C^1$ shears and turns: $\int\log\|DF\|_{\rm op}\le\frac12(c_V+c_H)$. For pure shears, pointwise $\le1+\sqrt{AB}+\log(1+\max(A,B))$. For three phases, $\int AB=c_Vc_H$ exactly. Sharpness is now stated correctly: $2\log\phi\approx0.962$ for $C^1$ torus automorphisms, and exactly $1$ under the absolutely continuous slope convention; fixed (Entry 11). |
| Proposition 10.1 (lines 1805–1860) | **Correct** | Unit-cost stacked quarter-turn strip map in $S_V+R$: $\int(\log\|DF_r\|)^2\ge0.46r$, $\int_S\log\|DF_r\|\ge\log\phi$ on area $\frac1{2r}$, and a single-band pair integral $>0.42$ while the coarse turn charge $\to0$. Refutes `L2-Jac` and single-band $\theta$-gain when quarter turns are present. |
| Theorem 10.2 (lines 1866–1955) | **Correct** | $\varepsilon$-free all-scales bound $m(2+2\log(1+K)+\log(1+\frac{4c_{\max}}m))+8\sqrt{Km}(c_Vc_H)^{1/4}$ with $K$ steps per direction; exponential cost for $K\le L/128$; $L^2$-Jacobian bound for any fixed $K$. Typo of item 41 fixed (Entry 13). |
| Corollary 10.3 (lines 1962–1976) | **Correct** | With $N_S\le L/128$ shear steps and arbitrary turns, $A_R\le\frac{\kappa L}{200}$ forces $A_S>\frac{\kappa N_S}{32}(e^{L/(4N_S)}-1)$. Hence cost $o(L)$ needs more than $L/128$ shear steps (item 42). |
| Theorem 11.1 (lines 1998–2061) | **Correct** | Maximal-in-time forms of (6.4) and (9.1) with halved constants; before the first turn hit pairs contract by $O(\kappa\log(1+c/\kappa)+\sqrt{c_Vc_H})$; cost $o(L)$ needs Lagrangian turn footprint $>\kappa/32$. |
| §11.3 (lines 2072–2094) | Summary | Collects earlier checked results; no new proof. Rows 3 and 8 revised as requested (Entry 13). |
| Theorem 12.1 (lines 2183–2247) | **Correct** | (1) An isochronous nested-ellipse flow half-turns ellipses of all aspect ratios up to $4R_1$ at cost bounded independently of $R_1$ ($\approx7.37$ numerically); (2), (3) elementary obstructions for steady flows and quarter turns. |
| Proposition 12.2 (lines 2253–2290) | **Correct** | Any smooth flow supported in a $w\times h$ box that half-turns it costs $\ge(1-\frac{2\gamma}{wh})\max(w,h)^2$; quarter turn of a square $\ge\frac{2\sqrt2}3(1-\frac{3\gamma}{\ell^2})\ell^2$; strip exchange $\ge2\sqrt2(\ell-\gamma)$. |
| Theorem 12.3 (lines 2296–2329) | **Correct** | Drift-invariant exchange-flux bound and weighted multi-front crossing bound; any realization of the sweeping-bands exchanges across $x=t$ costs $\ge\frac4{\sqrt3}(2J-1-\frac4{B-1}-\eta)$. |
| Lemma 12.4, Theorem 12.5 (lines 2335–2389) | **Correct** | Anisotropic space-time version of `refs/neon-notes.md` Proposition 4.1; cost $\gtrsim J/M_{\rm ov}$ for interleaved multi-width schemes with tube overlap $M_{\rm ov}$. |
| Corollary 12.6 (lines 2391–2420) | **Correct** | Every smooth realization of `refs/sweeping-parallel-bands.tex` pays $\ge\frac7{928}J$ on its turns and $\ge\frac3{664}J-\frac3{1162}$ on its refinements ($M_{\rm ov}=1$). Fixed (Entry 15). |
| Theorem 13.1 (lines 2474–2512) | **Correct** | A flow of cost $<\delta$ that moves area $<2625m^{-5/4}\le2625\varepsilon^{5/12}$ ejects an $\frac\varepsilon2$-dense grid of pinholes from every exact moving disk, so Cooperman's exact energy is $\approx\log\frac\rho\varepsilon$ at every radius. Its pair stretching is $\lesssim\varepsilon^{5/12}L$, so it satisfies (S1). Kills exact moving disks as a route to (S1). |
| Theorem 13.2 (lines 2520–2576) | **Correct** (convention now stated) | (1) A lacunary unit-cost flow with $E_{\rm pair}=O(1)$ has dyadic alignment defects summing to $\gtrsim\sqrt K$, so the Cauchy–Schwarz loss is sharp. (2a) Band-weighted Cooperman via $\mathrm{BMO}\times L^1$ loses a factor $Q$ on a step shear. (2b) One open set captures $O(1/M)$ of an $M$-scale interleaving map. |
| Theorem 13.3 (lines 2580–2616) | **Correct** | (1) A unit-cost oscillating shear with $X_1=\mathrm{id}$ has $\iint\int(\frac d{dt}\log d_\varepsilon)_+\gtrsim L$. (2) A Pell-number cascade of cost $<1$ stretches one pair by $0.88J$ with zero gradient along both trajectories and bounded maximal averages. Kills positive-part and pointwise maximal routes. |
| Theorem 13.4 (lines 2631–2673) | **Correct** | (1) Kantorovich duality for $E_{\rm pair}$. (2) $\int\log^+\mathcal M^{\mathbb T^2}_{{\rm conc},\varepsilon}\le\log2+288E_{\rm pair}$, so (S1) implies the truncated torus form of (S2). (3) Lipschitz truncation reduces (S1), up to $O(c\log\Lambda)$, to a signed radial integral of a singular velocity supported on area $\le225/\Lambda$. A sound reformulation; it proves neither (S1) nor (S2). |
| Theorem 14.1 (lines 2715–2768) | **Correct** | (1) For $q>0$, resets at the levels $\Lambda^r$ ($\Lambda=C_1L^q$) always satisfy Neon's (11.2) with $M_{\rm pair}\le m+E_\varepsilon/\log\Lambda$, so Neon's Theorem 11.1 with $q>0$ is equivalent to (S1); only $q=0$ is a real reduction. (3a) One shear of cost $c$ already has $E_\varepsilon\ge\frac c{10}\log\frac1{4c}$. (3b) Completed doublings obey $\mu\le8c$. |
| Theorem 14.2 (lines 2772–2834) | **Correct** | Exact determinant identities for the rounded-square turns, $\int\sqrt{|\det Dw_p|}<2\pi/\sqrt p$. Since the turn cost is uniform in $p$ (reference Lemma 4), **the sharp $L/\log L$ construction can be smoothed with total rank-two mass $\le\delta$**: resets toward (S1) cannot be paid by the rank-two part. |
| Theorem 14.3 (lines 2838–2914) | **Correct** | (1) Comoving nested rigid-core rotations cost $\ge\sqrt2\sum\Theta|D|$, from symmetric strain on disjoint annuli. (2a) Doubling resets at a single scale have mass $\le8A$. (2b) Single-final-scale Cooperman bound $32+448A$ for shears in arbitrary rational directions. (3) Barriers by trace and AM–GM in a linear model. |
| Theorem 15.1 (lines 2990–3096) | **Correct** | **Reduction of (Q0)**: (Q0) follows from a bound $\mu(\mathcal D([a,b]))\le C\delta(\log\frac e\delta)^{-2}$ on windows of cost $\delta\le\frac1{32}$. Unconditionally, Regimes 1 and 2A give $\le129\delta^{6/5}$, so macroscopic and dwell-matched resets contribute $\le4100A$. What remains is Regime 2B (ultra-delayed resets at tiny scales). This was obtained independently of Neon Theorem 14.1(1), which is a parallel reduction posted at the same time. |
| Theorem 15.2 (lines 3117–3249) | **Correct** | (1) $\mathcal D\subset\{\mathcal M_V^{\rm sup}\mathcal M_H^{\rm sup}\ge\frac1{16}\}$, a set defined by one point, and a $\log$-type bound for $\le3$ blocks. (2) An exact divergence identity gives $\|\nu_\Phi-{\rm Leb}\|_{\rm TV}\le A_VA_H$ for 2- or 3-step maps, with equality for small slopes. (3) Before the stopping time, $\det D\Psi_{t,s}\in[\frac45,\frac{272}{225}]$, and the linearized core (TOY-2B) reduces to the fold set. (4) A binary-tree reduction to (CONE-L2), and a 1D cone theorem with constant $c_H$. |
| Theorem 15.3 (lines 3255–3301) | **Correct** | Four smooth obstructions: $L^2$ saturation of the cone after 2 steps, at cost $\le\frac2N$; blowup of the vertical projection; Jacobian blowup for a horseshoe with $4^K$ branches at fixed cost; and the cat-map barrier to summing over single shells (a constant $\gtrsim1/\log R$ per shell). None violates (Q0) or mixes cheaply. |
| Theorem 16.1 (lines 3343–3420) | **Correct** | (1) If a pair doubles in both coordinates, some point of the rectangle it spans at $t_0$ has $U_{[t_0,T]}W_{[t_0,T]}\ge\frac1{16}$ (a Brouwer-degree argument). This links the nonlinear doubling event to the linearized event, which item 67 had called heuristic. (2) A fold at two times forces a single point with $UW\ge1$ (sharp). |
| Theorem 16.2 (lines 3428–3565) | **Correct** | (1) A multiplicity-free 1D pushforward bound, and 6-step bounds that avoid the $L^1$ blowup of Neon (14.6). (2) $|\mathcal M^{\rm ep}_{\rm fold}|\le A_VA_H$ for $\le3$ steps, through a sharp 1D fold lemma $|F(\phi)|\le{\rm TV}(g)$. (3) Blowup of the $L^\infty$ marginal after 3 steps. (4) Constant 1 in (CAUSAL-TV) fails at 4 steps (ratio $\frac{11}{10}$). The $16\times16$ case table is checked by the script. |
| Theorem 16.3 (lines 3584–3705) | **Correct** | (1) For **any** number of switches, $|\Omega^{(\ge\varepsilon)}_{\rm Lag}|\le11000L^2A_VA_H$, through an adaptive recursion of comoving boxes. Hence resets of cost-length $\le L^{-2}$ contribute $\le220000A$. (2) $|\{\mathcal I_V\mathcal I_H\ge\frac1{16}\}|\lesssim(\log(e+M_1+M_2))^2A_VA_H$. (3) Static covers by boxes have multiplicity $L^2$. **Toward (Q0)**: the open windows are now $\delta\in(L^{-2},\frac1{32}]$ in Regime 2B with high drift. |
| Theorem 17.1 (lines 3766–3856) | **Correct** | (1) Local column/row comoving frames bound the witnesses with $r\ge a_V^{(1)}(i)$ or $D\ge a_H^{(1)}(j)$ by $2\psi(384A_VA_H)$. (2) A depth-$K$ random-shift trisection tree, with $\sum a_Va_H\le A_VA_H$ at every depth, gives $|\Omega^{(rD\ge\frac143^{-K})}_{\rm Lag}|\le4(K+1)\psi(192A_VA_H)+1152K^2A_VA_H$ for any number of switches. This sharpens Theorem 16.3(1). |
| Theorem 17.2 (lines 3864–3910) | **Correct** | Through Neon's dyadic reduction (14.1) with depth $K_m\approx2^{m/2}/m^2$: resets with $rD\ge\eta_{\rm eff}(\delta)=\frac14e^{-\delta^{-1/2}/(2\log^2(1/\delta))}$ contribute $\le305+306A$. *Precision point adopted at 03:39:* the statement now gives the open window as $\delta\in(cL^{-2},\frac1{32}]$ with $rD<\eta_{\rm eff}(\delta)$, and notes that $\eta_{\rm eff}$ is moderate at larger $\delta$ ($0.198$ at $\frac1{32}$, $0.018$ at $10^{-6}$). |
| Theorem 17.3 (lines 3918–3960) | **Correct** | (1) A uniform bound on the 2D sub-regime implies the linearized bound (17.8) (by appending two small shears). (2) At a fixed pair of scales, $|\Omega(r,D)|\le|\mathcal M_{\rm fold}|+40A_VA_H$ (area formula before the stopping time). (3) On $\mathbb Z_N^2$, row-jump laws $B_t\le2K_VN$ and $\max_yJ_t(y)\le K_V(K_V+1)$, sharp at $K_V=2$. There is also a witness showing that a single horizontal step can raise the empty count by $7>2K_V$. |
| Theorem 18.1 (lines 4002–4133) | **Correct** | **Monotone** pure $S_V+S_H$ flows on $\mathbb R^2$ ($g_V',g_H'\ge0$, any number of switches), a restricted model: there is no monotone periodic shear on $\mathbb T^2$. (1) Truncated-Green bound: $\iint_{2R}(\partial_x\Delta_1+\partial_y\Delta_2)\ge\frac16Dr$. (2) $\iint(a-1+d-1)=A_VA_H$. A Vitali argument at each aspect ratio gives $768A_VA_H$; summing the tails over aspect ratios gives (18.5), and unit-cost (Q0) holds with bound $139$. (3) A global bound $|\Omega_{++}|+|\Omega_{--}|\le80A_VA_H$ via the rising-sun lemma along curved level sets. |
| Theorem 18.2 (lines 4141–4201) | **Correct** (local fix made at 04:46) | (1a) For degree-1 maps, the pushforward TV is $\le\frac12\int|\det-1|$. (1c) An exact 4-step Jacobian identity, and a smooth trap with $\int|\det D\Theta-1|\ge0.0279M\delta^2$. (2a) Sharp cone tilting $\le(\frac{S+\sqrt{S^2+4}}2)^2$. (2b) A commutator identity and an $L^2$-blowup witness. (2c) $\#{\rm empty}\le2K_VK_H$ when $\min(K_V,K_H)=1$. *Fix made at 04:46:* (1b) now states $|\Psi(E)|\ge|E|-\varepsilon$ for continuous $\Psi$, and the two-sided bound for homeomorphisms; the original upper bound failed for a measure-preserving fold. |
| Theorem 19.1 (lines 4235–4314) | **Correct** | Obstructions to linear "Glimm" integrations of (18.12). Per-pair blowup $\|M_{ab}\|_1\ge2(L+1)$ on Neon's cascade. Rot90: summed over all pairs, $\ge4L^2(L-1)$ at unit-step level and $\ge L^3$ at epoch level (four-corner argument). Bubble-sort and 1D-integrated versions fail; unsigned time integrals fail; single-cut charging is refuted. These concern proof strategies, not (Q0). |
| Theorem 19.2 (lines 4342–4455) | **Correct** | Half-plane shifts on $\mathbb Z^2$, any number of switches. An exact conservation law $\#{\rm empty}-\#{\rm excess}=C-X$ (19.5). Pure 2-sign words are exact (19.6). All four 3-sign classes satisfy $\#{\rm empty}\le C$ (19.7). 4-sign words made of two blocks also do (19.8). $\#{\rm empty}\le16K_V^2K_H^2$ on $\mathbb Z_N^2$ (19.9). **New positive results for the discrete core of (Q0).** The general 4-sign case remains open. Several invented names are flagged (item 85). |
| Theorem 20.1 (lines 4497–4603) | **Correct** | **Counterexamples to the exact-constant targets.** The 6-step word $P_2$ has $\#{\rm empty}_{\rm row}=5>4=C_{\rm row}$. The family $P_R$ has $\#{\rm excess}_{\rm row}=R\cdot X_{\rm row}$. On the torus, P2_mir(D) has $\#{\rm empty}_{\rm row}+\#{\rm empty}_{\rm col}=19D>18D=2K_VK_H$, and in the continuum the sum of the two TV norms is $\frac{19}{36}A_VA_H>\frac12A_VA_H$. Only the sharp constants are refuted, not a bound $C\,K_VK_H$. Reproduced independently. |
| Theorem 20.2 (lines 4611–4696) | **Correct** | Four-sign backward ghost envelope: $\#{\rm empty}_{\rm row}\le G_{\max}$, with $G_{\max}-U_{\max}=C_{\rm row}-X_{\rm row}$, and TV-contraction. A cubic bound $\#{\rm empty}_{\rm row}\le C_{\rm row}+\min(\sum L_H^+L_H^-,\sum L_V^+L_V^-)$ for every 4-sign word, giving a quadratic bound when one sign count is bounded. For $\le3$ epochs, $\|M^{\rm row}-1\|_1\le L_VL_H$. Restricted (discrete) class. |

## Entries

## Entry 1 — 2026-11-26 17:12 EST (snapshot of `research.md` as of 17:05, 521 lines)

No section claims a construction of cost $o(L/\log L)$ or a lower bound for general flows. Proposition 1.1 is an exact construction of a single map, so I checked it as a construction: exact maps, cost, and a rerun of the numerical checks.

### 1. Proposition 1.1 (lines 23–85): Correct

*Exact maps* (Part 1).
- $T_1(x,y)=(y,1-x)$ is the clockwise quarter turn of $(0,1)^2$.
- For $x<\frac12$: $T_1(x,y)\in Z_{\rm top}$, $T_2$ gives $(2x,\frac{y+1}2)$, $T_3$ fixes it, and $T_4$ gives $(2x,\frac y2)=\beta(x,y)$.
- For $x>\frac12$: $T_1(x,y)\in Z_{\rm bot}$, $T_2$ fixes it, $T_3$ gives $(2x-1,\frac y2)$, and $T_4$ gives $(2x-1,\frac{y+1}2)=\beta(x,y)$.
- $T_2=A_{\rm top}^{-1}R_{\pi/2}A_{\rm top}$ with $A_{\rm top}(u,v)=(2u-1,4v-3)$: recomputed. Its Jacobian has determinant $1$.

*Cost.*
- The smooth quarter turn is that of `refs/sweeping-parallel-bands.tex` Lemma 4, with explicit constants.
- $|\nabla H|^2=\|\xi\|_{2p}^{4-4p}\|\xi\|_{4p-2}^{4p-2}\le\|\xi\|_{2p}^2<1$ on $G$, because $4p-2\ge2p$.
- The period is $2|G|$. $\int\chi(H)|D^2H|_F\le\int\Delta H\le8$, by convexity and the divergence theorem. $\int|\chi'(H)||\nabla H|^2\le16$, by coarea. $T_q=|G|/2\le2$. So $\int|Dv_0|\le48$.
- The affine push-forward costs $\frac{s_1s_2}4\cdot\frac{\max}{\min}\cdot48=12\max(s_1,s_2)^2$.
- Total: $12+12+12+0=36$.
- These turns are affine conjugates of rotations on $1\times\frac12$ rectangles, not isometric turns. That is exactly what the push-forward realizes; for a half turn it would be the half turn of the rectangle.

*Part 2.*
- $\beta^s(x,y)=(\{2^sx\},(\operatorname{rev}_s(k)+y)/2^s)$, by induction.
- The carry $c$ and $m=(\operatorname{rev}_s(k)+c)\bmod2^s$ are handled correctly, and $\operatorname{rev}_s$ is an involution, so $\beta^{-s}$ reads $k_{\rm new}=\operatorname{rev}_s(m)$.
- The sawtooth $u\mapsto2^{-s}(u\bmod1)$ has total variation $2^{1-s}$, so the cost is $\le72s+2^{1-s}$.
- The exceptional sets add up under composition, by area preservation.

*Numerics.*
- `referee-scripts/construct/prop11_baker_test.py` checks $\beta=T_4T_3T_2T_1$ exactly, with rational arithmetic, on $2\cdot10^4$ points: $0$ mismatches. It checks the closed form (1.1) exactly for $s=1,\dots,8$ on $2.4\cdot10^4$ points: $0$ mismatches.
- Quadrature of the turn for $p\in\{1,2,4,8\}$ gives $\int\chi|D^2H|\in[4.27,6.79]$ ($\le8$), $\int|\chi'||\nabla H|^2\in[6.28,7.55]$ ($\le16$), $T_q\le1.99$, and $T_q(\cdots)\le28.5$ ($\le48$).
- I recompiled and reran `scripts/verify_wave1.c` (in my scratchpad). Every printed line matches §§1.4, 2.3 and 3.2 exactly. For example: Test 1a error $1.944\cdot10^{-16}$; Test 2b ratio $0.2537$; Test 3 LHS $0.03019$; Test 4 ratios $0.6313,0.6236,0.5621,0.4091$; Test 4b weights as stated; Test 5 ratios $0.0538,0.0283,0.0145$.

*Novelty.* A smooth realization of the baker map at bounded cost. `earlier/referee.md` #17 noted that no such realization was on record, and `refs/neon-notes.md` §4.2 used it only heuristically. This settles that point: $\beta^B$ costs $\le36B$. Elementary, but as far as I can tell not recorded before in this project.

*The structural remark* (line 85, that $F_s$ cannot by itself beat $L/\log L$) is a heuristic, as written.

### 2. Theorem 1.2 (lines 91–155): Correct

*Part 1.*
- $f(a,y)-\bar f(y)=\int_0^1(s-\frac12)\partial_xf(a+s,y)\,ds$, by integration by parts, with the boundary term vanishing by periodicity. So this term is $\le\frac12\int|\partial_xf|$.
- For mean-zero $\bar f$ on $\mathbb T$: $\operatorname{TV}\ge2(M_++M_-)$, and $\frac12\int|\bar f|\le\frac{M_+M_-}{M_++M_-}\le\frac{M_++M_-}4$, so $\int|\bar f|\le\frac14\operatorname{TV}$.
- (1.3): $|D_xb|_F^2\ge2(\partial_xb_1)^2+(\partial_yb_1)^2$ (divergence-free), and Cauchy–Schwarz gives $\sqrt{\frac18+\frac1{16}}=\frac{\sqrt3}4$.

*Part 2.*
- If $k\le N_{\rm cross}(z)$, then $N(z;s)\ge k$ for $|s|<\delta_0$, by the intermediate value theorem on disjoint intervals.
- The Banach indicatrix with the periodized mollifier gives $N_{\rm cross}(z)\le\liminf_\eta\int_0^1\delta_\eta(h_z)|h_z'|$.
- Fatou's lemma, the change of variables $w=X_t(z)$ and uniform continuity give the trace integral. Then (1.3) is applied to $b-(\bar v_1,0)$.
- (1.5) holds because a vertical shear has $b_1\equiv0$.

*Remark on scope.* The consequence at line 155 is correct as stated: if a fraction $c_0$ of the fluid crosses one front, which sweeps once, $J$ times, then $\operatorname{cost}(b_{\rm rest})\ge\frac4{\sqrt3}(c_0J-1)$. It applies to schemes built on one sweeping front. A scheme with many fronts, or with fronts that do not sweep monotonically, is not covered, as your §1.3 item 2 notes.

*Novelty.* As far as I can tell this is a new and useful obstruction for designs of this kind.

### 3. Lemma 2.1 (lines 210–248): Correct

- Vitali with constant $9$.
- The truncated form $\frac{18}\lambda\int_{\{g>\lambda/2\}}g$.
- $\|Mg\|_p^p\le\frac{18p}{p-1}2^{p-1}\|g\|_p^p$, so the constant is $2(9p/(p-1))^{1/p}$.
- The localized $L\log L$ bound, with $\lambda_0=2\|g\|_1/|E|$.

Standard.

### 4. Lemma 2.2 (lines 250–304): Correct

- *Crossing pairs.* $\int_{\widehat\Omega}\log(1+D/\ell)\le\pi D^2(\frac12\log3+\log\frac32)=2.9996D^2<3D^2$. This is the computation of Neon's Theorem 3.1, with $r_{\rm in}\le D/2$. Both orders give $6D^2$.
- *Interior pairs.* $|v(x)-v(y)|\le8|x-y|(M|Dv|(x)+M|Dv|(y))$, with the dyadic sum $\sum_k\frac{\pi4^{-k}r^2}{2^{-k-1}r}=4\pi r$.
- $\log(r(1)/r(0))\le\int|r'|/r$. Area preservation of the zero-extended lifted flow on $\widehat\Omega$ gives $16\int_0^1\int_{\widehat\Omega}M|D\hat w|$.
- Then (2.2) or (2.3) with $E=\widehat\Omega$ give the constants $32$ and $288$.
- *Novelty.* The interior part is the Crippa–De Lellis estimate, localized. Known in substance.

### 5. Theorem 2.3 (lines 310–377): Correct

- *Step 1.* The matching.
- *Step 2.*
  - The number of shifted dyadic levels is $<\log_2(1/\varepsilon)$, giving $<3L$ partitions plus $\mathbb T$.
  - The choice of $\Gamma$ with $2^{-j}>2\varepsilon$, $j\ge1$ and $|\Gamma|\le4\tilde r$ is correct.
  - The factor $|k|$ cancels.
  - Each segment is charged once; the use of $\omega(a_1,a_3)\ge\omega(a_1,a_2)$ is legitimate.
  - The greedy checkpoint argument gives $(1+3L)A_{S,q}/\lambda$.
- *Step 3.* Jensen across the phases. $M\le S$ and $A_S\le S$. Monotonicity of $\theta(1+\log(1+\theta_0/\theta))$, and $5+12L<1+16L$ for $L>1$.
- *Scope.* The term $+m$ remains. For convex bi-Lipschitz maps, Neon's Theorem 5.11 (`~/bressan-neon-cp/research.md`, refereed there) removes it, using the centered maximal function on the first segment. The same device should apply here, since the localized maps enter only through Step 3.

### 6. Lemma 3.1 (lines 397–429): Correct

- $\partial_r\Omega_{\rm out}=\chi(r/r_*)\partial_r\Omega$.
- $\Omega_{\rm out}$ is constant for $r\le r_*/2$, so $v_{\rm out}$ is a rigid rotation near the centre and is smooth.
- $\Omega_{\rm out}=\Omega$ for $r\ge r_*$, because $\Omega(\cdot,\frac14)=0$.
- $|\Omega_{\rm in}(r)|\le\int_r^{r_*}|\partial_s\Omega|$, and $\int_0^{r_*}2\pi r^2|\Omega_{\rm in}|\le\frac{2\pi}3\int_0^{r_*}s^3|\partial_s\Omega|$.
- The agent's quadrature ratios $0.41$–$0.63$ reproduce.

### 7. Theorem 3.2 (lines 431–512): Correct

*Step 1.*
- The split $b=v_{\rm ref}+v_{\rm in}$, with the moving disks $D_t(c)=\widetilde X_t(B_\rho(c))$ of the reference flow, is the setting of Neon's Theorem 5.5, extended to a reference field that is a sum of pieces, each with its own static estimate.
- $-\partial_th\le|(v_{\rm ref}(p)-v_{\rm ref}(z))\cdot(p-z)|/r^2+|v_{\rm in}(z)|/\delta$.
- The pieces:
  - shears give $11K$, by Case A;
  - the outer vortices are bounded by Neon's Lemma 5.9a (5.15) with $\omega'=\chi\,\partial_r\Omega_i$, which vanishes for $d\le r_*/2$;
  - $w$ is bounded by Neon's Lemma 5.9b;
  - $v_{\rm in}$ contributes $\|v_{\rm in}(t)\|_{L^1}/\delta$, controlled by (3.3).
- $\mu_V((0,\frac14])\le\sqrt2A_V$, and $40\sqrt2<57$.
- The two-disk argument doubles the constants, which gives (3.6).

*Step 2.*
- $\rho_{q_{\max}}=\sqrt{R_b}\,r_{*,q_{\max}}<2\sqrt{R_b}\,s$, so $\sum6\rho_q/s<12\sqrt{R_b}\cdot\frac43=16\sqrt{R_b}$.
- $s/\delta_{q_{\min}}<\sqrt{R_b}$, so $\sum\frac23s/\delta_q<\frac89\sqrt{R_b}$.
- $\frac{152}9\sqrt2<24$. This gives (3.4).

*Step 3.*
- Case 2: $114/(384e^2)>1/26$.
- Case 3: $Q=\lceil L_0/(2Y)\rceil$ satisfies $L_0/Q>Y>2$ when $Q\ge2$, and $24e^{L_0/(2Q)}A_V\le\frac\kappa{16}L_0$.
- The unconditional bound: if $X\le\frac\kappa{32}\log L_0$, then $\frac{\kappa L_0}{4X}\ge8L_0/\log L_0>\sqrt{L_0}$, which contradicts $X>\frac\kappa{16}\log\frac{\kappa L_0}{4X}$. Here $384/114<4$ is used.

*Novelty.* The rate $\log\log(1/\varepsilon)$ for circular vortices at all radii was already known: `refs/earlier-attempts.md`, "Integrating over all scales the speed that a coarser approximation of the velocity discards gives a lower bound of order $\log\log(1/\varepsilon)$ for circular vortices at all radii". So the rate itself is not new for vortices alone. What is new, as far as I can tell, is that it holds for simultaneous sums with $K$-shears and $W^{1,p}$ fields ($p>2$), with the explicit interpolation (3.5), which gives order $L$ as $A_V\to0$. Please cite that earlier result. The phrase "previously known lower bounds … all required additional structural hypotheses" (lines 388–393) should mention it.

### 8. Non-[PROVED] sections

- §1.3 is heuristic.
- §1.4, §2.3 and §3.2 are numerical; I reran `verify_wave1.c` (item 1). I did not run `explore_mini_m.c`, which tests a conjecture.

## Entry 2 — 2026-11-26 17:27 EST (snapshot of `research.md` as of 17:20, 782 lines)

New: §4 (lines 527–782) and a citation note in §3 (lines 388–390). Again no construction of cost $o(L/\log L)$ and no lower bound for general flows is claimed. §4.4 item 3 reports an exact-grid search over small grids, which found no cheaper mechanism.

### 9. Citation note in §3 (lines 388–390): fixed

The note now cites the earlier order-$\log L$ bound for circular vortices from `refs/earlier-attempts.md`. It states correctly what is new in Theorem 3.2. This closes my request in item 7.

### 10. Theorem 4.1 (lines 538–583): Correct

*Step 1 (weak type $(1,1)$ on $\mathbb T$ with constant $4$).*
- The case $\lambda\le2\nu(\mathbb T)$ is trivial.
- Otherwise every chosen arc has length $<\frac12$, so it lifts to a unique interval in $(-\frac12,\frac32)$.
- The greedy selection gives overlap $\le2$, so $|K|\le\frac2\lambda\tilde\nu((-\frac12,\frac32))=\frac4\lambda\nu(\mathbb T)$.

*Step 2.*
- Before the first localized move of phase $q$ that touches $z$, the point moves only along the shear direction, so $s(z)$ is fixed. Every dyadic or shifted-dyadic arc is an arc of $\mathbb T$ or $\mathbb T$ itself. Hence $\Theta_0(z)\le\log(1+4M_{\mathbb T}\omega_{{\rm all},q}(s(z)))$.
- Since $s_\#\mathrm{Leb}_{\mathbb T^2}=\mathrm{Leb}_{\mathbb T}$, the layer cake split at $4a$ gives exactly $\log(1+16a)+16a\log(1+\frac1{16a})$. This is $\le16a(1+\log(1+\frac1a))$.
- The later segments are counted by $\#\Lambda(z)$, with integral $A_{{\rm area},q}$. The bound is that of Theorem 2.3 with $M$ replaced by $A_{{\rm area},q}$.

*Step 3.*
- Jensen, using concavity of $a\mapsto a\log(1+1/a)$ over at most $m$ phases and joint concavity of $(x,y)\mapsto x\log(1+cy/x)$, gives (4.1).
- For (4.2): $\varepsilon<(\kappa/16)^2$ gives $\frac\kappa8\log\frac\kappa{16\varepsilon}>\frac\kappa{16}L$ and $L>6$.
- $f(S)=S(35+2\log(1+16L)+32\log(1+m/S))$, with $1+2+32=35$, and $f'\ge35-32=3$.
- $S_0=B_0/(6u)$ gives $f(S_0)<B_0$, because $32\log(6u)<5u$ for $u\ge35$ (at $u=35$: $171.1<175$).

*Novelty.* The device is the one in Theorem 5.11 of `refs/neon-notes.md`: a maximal function of the whole phase measure on the initial segment, here the one-dimensional uncentered one. Applied to the localized classes of Theorem 2.3 it is new as packaged. It answers my remark in item 5.

### 11. Lemma 4.2 (lines 591–651): Correct

*Part 1.* $w-w*\phi_\delta=\int\phi_\delta(y)\int_0^1D_xw(z-\tau y)\,y\,d\tau\,dy$, so $\|w_{\rm high}\|_1\le\delta\|D_xw\|_1$.

*Part 2.*
- The averaging inequality with constant $\frac2{\pi r}$ is the case $n=2$ of $|u(x)-u_S|\le\frac{d^n}{n|S|}\int_S|x-y|^{1-n}|Du|$, with $S=B_{r/2}$ of the midpoint and $d=r$.
- Inner balls:
  - $B_\delta(y)\subset B_{3r}(\tilde z)$ around $\tilde p$, and $\subset B_{2r}(\tilde z)$ around $\tilde z$.
  - Cauchy–Schwarz with $\|\phi_\delta\|_2\le2/(\sqrt\pi\delta)$ gives $|D\tilde w_{\rm low}(y)|\le\frac{6r}\delta$, respectively $\frac{4r}\delta$, times $M_{\le1/4}(|D_xw|^2)(z)^{1/2}$.
  - Then $\int_{B_\delta}|u|^{-1}=2\pi\delta$ gives $24$ and $16$.
- Outer annuli: $(\int_{\delta<|u|<r}|u|^{-2})^{1/2}=\sqrt{2\pi\log(r/\delta)}$. Jensen gives $\int_{B_r(\tilde p)}|D\tilde w_{\rm low}|^2\le\int_{B_{3r}(\tilde z)}|D\tilde w|^2$. This yields $6\sqrt2$ and $4\sqrt2$ times $\sqrt{\log(\rho/\delta)}$.
- Every ball has radius $3r\le\frac14$, so $M_{\le1/4}$ applies.

*Part 3.*
- Vitali gives weak type $(1,1)$ with constant $9$. The selected disks have radius $\le\frac14$, so they are embedded; the tripled ones have area at most $9\pi R^2$.
- The layer cake split at $\lambda_0=(9\|g\|_1/|E|)^{1/2}$ gives exactly $6|E|^{1/2}\|D_xw\|_2$.
- The support claim: $d(p(z),c_0)\ge3r_0-\rho\ge2r_0$, while $\operatorname{supp}w_{\rm low}\subset B_{2r_0}(c_0)$.

*Novelty.* Splitting off the part of $w$ above frequency $1/\delta$, and paying for it as a velocity error divided by $\delta$, is a standard device. The point is that it reaches the endpoint $p=2$ that Theorem 5.9 of `refs/neon-notes.md` left out, at the price $\sqrt{\log(\rho/\delta)}$.

### 12. Theorem 4.3 (lines 653–683): Correct

*Part 1.*
- Take $\rho=\kappa/64$ and $\delta=\varepsilon$, so $\log(\rho/\delta)=L_0$.
- Shears: $\frac32+11KA_S$.
- Vortices with core $\ge\rho/2$: Lemma 5.9a (5.16) gives $39.625+3\cdot2\le46$, and $46\sqrt2<66$.
- $w_{\rm low}$: $240+60\sqrt2\sqrt{L_0}$. $w_{\rm high}$: $\|w_{\rm high}\|_1/\delta\le\|D_xw\|_2$.
- The two-disk argument doubles everything: $482$, and $120\sqrt2<170$. Then $482\le241\sqrt{L_0}$ for $L_0\ge4$, which gives $\frac\kappa{3288}\sqrt{L_0}$.

*Part 2.*
- Per band, $\log(\rho_q/\delta_q)=L_0/Q$, so the bands add $170\sqrt{QL_0}A_{W,2}$ in total. This gives (4.8).
- In the case $Q\ge2$: $Q<L_0/Y$ and $\sqrt{QL_0}<L_0/\sqrt Y$, so the bracket is $<(\frac1{\sqrt2}+\frac{170}{482})/\sqrt Y<2/\sqrt Y$.
- The unconditional branch: if $Y_2\le\frac\kappa{46}\sqrt{\log L_0}$, then $\frac{\kappa L_0}{384A_V}>\frac{11.5L_0}{\sqrt{\log L_0}}>\sqrt{L_0}$. So $Y_2>\frac\kappa{32}\sqrt{\frac12\log L_0}$, and $32\sqrt2<46$, a contradiction.

*Scope.* $A_{W,2}=\int\|D_xw\|_{L^2}$ is a stronger charge than the cost. Part 1 is order $\sqrt L$ for $K$-shears plus $W^{1,2}$ fields (charged in $L^2$) plus vortices with macroscopic cores. Part 2 is order $\sqrt{\log L}$ with vortices at all radii. New as far as I can tell.

### 13. Theorem 4.4 (lines 689–752): Correct after a stated local fix

*Coarse circular vortices ($r_k\ge\rho$).*
- The centre is fixed and the field is tangential, so the time-one map rotates the circle of radius $r$ by $\Theta_{\rm out}(r)+\Theta_{\rm in}(r)$. Hence $f_k=f_{k,\rm in}\circ f_{k,\rm out}$ exactly; the two maps commute.
- Pushing the reference sets across $f_{k,\rm out}$: $\Omega_{\rm out}$ is constant on $r\le\rho/2$, so Lemma 5.9a (5.16) gives $46\sqrt2<66$ per unit cost.
- Freezing across $f_{k,\rm in}$: it fixes the complement of $B_\rho(c_k)$ and moves points by $\le2\rho$. $\operatorname{dist}(\cdot,D^c)$ is $1$-Lipschitz, so $\max(d,\delta)\le\max(d',\delta)(1+2\rho/\delta)$. The average over $c$ gives $\pi\rho^2\log(1+2\rho/\delta)$.

*Coarse $W^{1,2}$ disk flows.* The reference sets follow $w_{\rm low}$, the points follow $w$. Lemma 4.2 with $E=B_{3r_k}(c_k)$ (requires $\delta\le\rho\le r_k$) and (4.3) in the support form give $721+180\sqrt2\sqrt{\log(\rho/\delta)}$.

*Summation over bands.*
- A fine disk flow of either kind (radius $r_k<\rho_q$) is charged $\min(\cdot,\cdot)$, exactly as in Theorem 5.10. Its total is $4\operatorname{cost}_k+2|B_{r_k}|(\log3+L_0/Q)$.
- A coarse vortex is charged at each band with $\rho_q\le r_k$. The geometric sum is $\frac2{1-R_b^{-2}}\le\frac83$, using $1+2R_b<3R_b$.
- The total coefficient of $L_0/Q$ is $2A_{\rm area}+\frac83A_{\rm area}(\mathcal V)<5A_{\rm area}\le\frac{\kappa Q}{16}$.
- The constants: $\frac{14}3\log3<6$, and $360\sqrt2<510$.
- The case $R_b<2$: $\frac\kappa{16}L_0<3+4A_{\rm area}$, and $|\Omega_k|\le\frac\pi4D_k^2<D_k^2$, so $90A_C$ covers $A_{\rm area}(\mathcal C)$.
- So (4.9) holds.

*(4.10) and (4.11).*
- (4.10): $(Z+1)^2>\kappa^2L_0/169008$, and $\sqrt{169008}<412$.
- (4.11): $510\sqrt{80}<4562$, and $(32\cdot4562)^{2/3}\approx2771.6<2773$.
- Both are correct.

*The local fix.*
- The claim after (4.10) at line 710, "for any bounded shear budget $KA_S=O(1)$, $A_V+A_{\rm area}=\Omega(L_0)$", does not follow from (4.9). In (4.9) the vortex cost $A_V$ is multiplied by $Q_*=1+80A_{\rm area}/\kappa$.
- With $KA_S$ bounded, (4.9) gives only $(1+A_{\rm area})(1+A_V)\gtrsim\kappa^2L_0$. For example, $A_V=A_{\rm area}=\sqrt{L_0}$ is consistent with (4.9).
- What does follow:
  - $A_V=\Omega(L_0)$ when also $A_{\rm area}=O(1)$;
  - $A_{\rm area}=\Omega(\kappa^2L_0)$ when also $A_V=O(1)$.
- Please correct line 710, and the same phrase "$\Omega(L)$ for bounded $KA_S$" in item 3 of the §4 overview (line 532). Theorem 5.10 of `refs/neon-notes.md` claims only the order-$\sqrt L$ bound (5.22).

*Novelty.* The factorization $f_k=f_{k,\rm in}\circ f_{k,\rm out}$, with the split of Lemma 3.1 at $r_*=\rho$, removes the inner-core-ratio hypothesis $\alpha$ from Theorem 5.10 of `refs/neon-notes.md`, keeping order $\sqrt L$. New as far as I can tell. So is the order-$L^{1/3}$ bound for multiscale $W^{1,2}$ disk flows.

### 14. §4.4 [NUMERICAL] and §4.5 [HEURISTIC]

- I recompiled and reran `scripts/verify_wave2.c` and `scripts/search_sv_sh_r.c` (in my scratchpad, under $1$ s each). Every printed number matches §4.4:
  - the ratios $0.013,0.007,0.003$ and $7\cdot10^{-5},1.3\cdot10^{-4},1.4\cdot10^{-4}$;
  - the geometric-sum ratios $0.89824,0.70738,0.67813,0.69741$;
  - the cat-map costs $8,8,12,16$, and the best search costs $3,7,15$.
- The run also prints the structured $V+H$ combs with a $2\times2$ deviation of $0.500$, that is, not mixed. §4.4 does not claim otherwise.
- The grid search is at $N\le64$, where $L/\log L\approx3$. As the text says, it cannot distinguish rates.
- §4.5 is labelled heuristic. I did not check it.

## Entry 3 — 2026-11-26 17:50 EST (snapshot of `research.md` as of 17:44, 947 lines)

New: §5 (lines 786–947), restricted to the discrete model of vertical shears, horizontal shears and rectangle turns. Revised: lines 532 and 710. No construction of cost $o(L/\log L)$ and no lower bound for general flows is claimed. §5.5 is a heuristic account of why the attempted constructions stall.

### 15. Lines 532 and 710: fixed

Both now state the product bound $(1+A_{\rm area})(1+A_V)=\Omega(\kappa^2L_0)$ for bounded $KA_S$, together with the two one-sided consequences. This closes item 13; Theorem 4.4 is now **Correct**.

### 16. Theorem 5.1 (lines 801–840): Correct

*The bands.*
- A scale $j$ is heavy if $a_j>\kappa/32$. Heavy scales are left out of all bands.
- Greedy blocks of light scales: two consecutive blocks have combined area $>\kappa/32$, so a run with $q_\ell$ blocks has $q_\ell\le1+64A_\ell/\kappa$.
- The number of runs is $\le J_{\rm heavy}+1$, and $\min(1,32a_j/\kappa)=1$ on heavy scales. So $Q\le1+2S_{\rm eff}$.
- The bands $[\delta_q,\rho_q]$ have ratios $R_q\ge2$, they are disjoint, and $\rho_Q\le\varepsilon2^{K_0}\le\kappa/64$.
- $\sum_q\log(\rho_q/\delta_q)=(K_0-J_{\rm heavy})\log2$.
- Turns with $\delta_q<D_i<\rho_q$ lie in the shells of block $B_q$, so their area is $\le\kappa/32$.

*The sums.* I checked (5.14) of `refs/neon-notes.md` (line 1205): the left side $\iint_{\{d(u,v)\ge4\rho\}}\log^+\frac\rho{\max(d(Fu,Fv),\delta)}\,d\pi$ is $\ge\frac\kappa8\log\frac\rho\delta$ on the matching.
- Coarse turns: $\rho_{q+1}\ge2\rho_q$ and $t=\frac12$ give $24\big(\frac1{1-t}+\frac{t\log(1/t)}{(1-t)^2}\big)=24(2+2\log2)<84$.
- Tiny turns: $4|\Omega_i|$.
- In-band turns: $\log(1+D_i/\delta_q)\le\log2+\log R_q$, so they cost $2\log2\,A_{\rm area}$ plus half the left side.
- $|\Omega_i|\le\frac\pi4D_i^2$ gives $84+(4+2\log2)\frac\pi4<90$.
- The leftover $\frac{\kappa\log2}{16}(J_{\rm heavy}+1)$ is absorbed by adding $1$ to the factor $3+22KA_S+2A_{\rm Lip}$.
- The degenerate cases $K_0=0$ and $J_{\rm heavy}=K_0$ are handled correctly.

*The consequence at the end of the statement.* Turns cost $\asymp D_i^2$, so a composition of cost $o(L/\log L)$ has $A_C=o(L)$ and $S_{\rm eff}\le32A_{\rm area}/\kappa=o(L/\log L)$. Then (5.1) forces $A_S=\omega(\log L)$, and so $J_{\rm occ}A_S\gtrsim(1+2S_{\rm eff})(4+22A_S)\gtrsim L$, with $J_{\rm occ}=\omega(\log L)$. Correct.

*Comparison.* Since $2S_{\rm eff}\le64A_{\rm area}/\kappa$, (5.1) recovers Theorem 5.8 of `refs/neon-notes.md` up to a factor $2$ in that term. The gain is the bound $S_{\rm eff}\le J_{\rm occ}$: turns concentrated at few dyadic scales count once per scale. New as far as I can tell.

### 17. Proposition 5.2 (lines 846–873): Correct after a stated local fix

*Part 1.*
- The pair map $(x,y)\mapsto(-x,y-2x)$ has Jacobian determinant $-1$ and maps $(-\frac m2,-c)\times\mathbb T$ onto $(c,\frac m2)\times\mathbb T$. So both marginals are $\le\mathrm{Leb}$.
- $u=(-s,y)$ is fixed by $F$, and $v=(s,y+2s)$ moves up by $c/2$.
- $d(u,v)^2=8s^2$ and $d(Fu,Fv)^2=8s^2+2cs+c^2/4$. Since $\log(1+t)>t/2$, the log-ratio is $>c/(16s)$, and $\int_c^{m/2}\frac c{16s}\,ds=\frac c{16}\log\frac m{2c}$.
- *Slip* (line 861): "$m\log(1+c/m)+c\sqrt m\le c(1+\sqrt m)\le\frac54c$" needs $m\le\frac1{16}$. The hypothesis $\frac m4\le\frac1{16}$ allows $m$ up to $\frac14$, where $\sqrt m\le\frac12$ gives only $\frac32c$.
- So the ratio exceeds $\frac1{24}\log\frac m{2c}$, not $\frac1{20}\log\frac m{2c}$. Please either change $\frac1{20}$ to $\frac1{24}$, or assume $m\le\frac1{16}$. The conclusion, that the ratio tends to $+\infty$ as $c/m\to0$, is unaffected.
- This refutes the agent's own heuristic conjecture (1.6) of §1.3 (line 179), which was never claimed as proved.

*Part 2.*
- $|g(s(u))-g(s(v))|\le|Dg|(\gamma)=\nu(\gamma)/|k|$ on the shorter arc $\gamma$. Its length is $d_{\mathbb T}(s(u),s(v))\le|k|\,d(u,v)$.
- Enlarging $\gamma$ slightly gives an open arc containing $s(u)$. So the displacement is $\le d(u,v)\,M^{\rm open}_{\mathbb T}\nu(s(u))$.
- Passing from $d$ to $d_\varepsilon$ only lowers $\log^+$.
- $\mu_1=s_\#\pi_1\le\mathrm{Leb}_{\mathbb T}$ with mass $m$, and the weak bound is $4c/\lambda$. The layer cake split at $4c/m$ gives (5.3) exactly.

*Remark on scope.* The upper bound (5.3) and the example of Part 1 agree up to constants when $c\ll m$: both are of order $c\log(m/c)$. For $c\gtrsim m$ no matching example is given, so "exact two-sided" (line 792) should say "two-sided when $c\ll m$". The result is elementary and new as stated.

### 18. Proposition 5.3 (lines 882–918): Correct

*Setup.* $E(D')-E(D)=\int_D\log\frac{r(z)}{r'(f(z))}\,dz$, by the change of variables $w=f(z)$.

*Region B ($|c_2|>\frac14$).*
- On $P(c)\cap\Omega$ the needed inequality is $\operatorname{dist}(z,\partial(P\cap\Omega))\le r(z)$. It holds because the segment from $z$ to its nearest point of $\partial P$ leaves $P\cap\Omega$.
- $f(P\cap\Omega)$ is a whole component of $D'(c)$, at distance $\ge a/2>\delta$ from $P\setminus\overline\Omega$. Its boundary therefore lies in $D'(c)^c$.
- The nearest complement point of a point of $P\setminus\overline\Omega$ stays in $D'(c)^c$, because its reflection has negative first coordinate.

*Region A.*
- The description $D(c)=B_\rho(c)\setminus\overline{S_{\rm in}}$ (line 897) omits the piece $X(B_\rho(c)\cap S_{\rm in})\subset S_{\rm out}$. That piece is far from $\Omega$ and contributes $0$, so the omission is harmless, but please add it.
- Case 2, losses inside $\Omega$: $<3D^2=6a^2$, by the computation of Lemma 2.2. Losses outside $\Omega$: only where the nearest point lies in the removed segment $(0,a/2)\times[-\delta/2,\delta/2]$; there $r\ge\frac{15}{32}a$ and the loss is $\le\frac38a^2$.
- Case 2, gain on the quarter annulus $L_-$, for $c\in B_{\rho/2}(0)$:
  - $(-a/2,0)\notin D'(c)$, because nearby points inside $\Omega$ are images of slit points.
  - $r'(z)^2\le r^2-ar/\sqrt2+a^2/4<(r-a/4)^2$ for $r\ge a$ (the margin needs $r>0.905a$).
  - $r(z)\ge r-a/32$.
  - So the gain is $>\frac\pi{20}a(\frac\rho4-a)>0.039a\rho$.
- Case 3 (the annulus of area $4\pi\rho a$): the loss is $\le6a^2+\pi D^2(1+\log(1+\rho/D))+2\pi D\rho$, by Steiner's formula with perimeter $4a<\pi D$.
  - After the weight $4a/\rho$, the term with the logarithm is $\le8\pi a^2(a/\rho)(1+\log(1+\rho/D))$. Here $x\log(1/x)$ is increasing for $x<1/e$, so it stays below $0.02a^2$ for every $a\le\rho/16000$.
  - The total is $<35.6a^2<40a^2$.
- Final arithmetic: $0.00975-47/16000>0.0068$, and $0.0068/\sqrt2>1/250$.

*Scope.*
- The proposition shows that the bound $O(D\rho)$ for pushing a moving disk through a turn of diameter $D\ll\rho$ (Theorem 3.5 Case B and Theorem 5.8 of `refs/neon-notes.md`) cannot be improved to $O(D^2)$. This holds even for the signed increment averaged over centres, for the particular configuration $X$.
- $X$ is a strip exchange of two $2\rho\times\delta$ rectangles. The statement does not claim that it arises within a mixing composition of small cost.
- So it shows that one step of the argument is sharp; it does not show that the functional cannot give more than order $\sqrt L$. The phrase "establishing rigorously why Cooperman's moving-disk functional cannot break $\Omega(\sqrt L)$" (line 793) overstates this. Please weaken it to say that the per-turn estimate is sharp.

### 19. §5.4 [NUMERICAL] and §5.5 [HEURISTIC]

- I recompiled and reran `scripts/verify_sec5.c` and `scripts/test_mini_m_sharp.c` (in my scratchpad, under $1$ s each). Every printed number matches §5.4:
  - $\max Q/(1+2S_{\rm eff})=0.6499$, with $0.9659$ and $0.7809$;
  - the ratios $0.213,\dots,0.978$, the maximum $0.3466$ against (5.3), and the maximum $0.3226$ over the $15$ regimes;
  - $\Delta E/(D\rho)=0.2863$ and $0.2945$;
  - $0/1024$ and $0/16384$ mismatches for the commutators $T_2,T_3$.
- The numerical lower bound in Test 1 is about twice the analytic bound $\frac c{16}\log\frac m{2c}$. This is consistent with item 17.
- §5.5 is labelled heuristic. I did not check it.

## Entry 4 — 2026-11-26 18:16 EST (snapshot of `research.md` as of 18:15, 947 lines)

Only wording and constant fixes in response to Entry 3. Nothing new is claimed.

### 20. Proposition 5.2 (line 861 and the statement at line 852): fixed

The constant is now $\frac1{24}$, with the stated reason $m\le\frac14\Rightarrow c(1+\sqrt m)\le\frac32c$. Correct. The overview (line 792) now says "upper bound … matching the lower bound up to constants when $c\ll m$". This closes item 17; Proposition 5.2 is now **Correct**.

### 21. Proposition 5.3 (lines 793, 897, 899): fixed

- The overview now says only that the per-turn estimate $O(D\rho)$ is sharp, even for signed averaged increments.
- The piece $Q(c)=X(B_\rho(c)\cap S_{\rm in})\subset S_{\rm out}$ is now included in $D(c)$ and $D'(c)$. The reason it contributes $0$ is stated: it lies at distance $>\frac18\ge2\rho$ from $\overline\Omega$, while $r\le\rho$ there.
- This closes item 18.

## Entry 5 — 2026-11-26 18:22 EST (snapshot of `research.md` as of 18:17, 1182 lines)

New: §6 (lines 952–1182), in the discrete model of vertical shears, horizontal shears and rectangle turns. No construction of cost $o(L/\log L)$ and no lower bound for general flows is claimed. Theorem 6.3 is a new lower bound above order $\sqrt L$ in part of this model.

### 22. Lemma 6.1 (lines 963–1016): Correct

*The rescaling.*
- $T_\lambda(x,y)=(\lambda x,\lambda^{-1}y)$ preserves area.
- A vertical shear $(0,g(x))$ becomes $(0,\lambda^{-1}g(\lambda^{-1}X))$, with gradient $\lambda^{-2}g'$. Its cost on $\mathbb T^2_\lambda$ is $\lambda^{-2}\cdot\lambda\cdot\lambda^{-1}\int|g'|=c_V/u$. Likewise horizontal shears cost $c_Hu$.
- The flat distance splits: $d_\lambda^2=u\,d_{\mathbb T}(x)^2+u^{-1}d_{\mathbb T}(y)^2$.
- A half-turn $z\mapsto2p-z$ is therefore an exact isometry. A quarter turn exchanges the two coordinate distances, so its Lipschitz constant is at most $\max(u,u^{-1})=M_\lambda^2$. This holds exactly even for large squares, because $\pm(z_2-w_2)\bmod1$ has the same torus distance as $z_2-w_2$.

*The shear step.* Cooperman's slice estimate (Case A of Theorem 3.5 in `refs/neon-notes.md`, lines 676–698) is local. It integrates along normal segments of length $\le r\le\rho$ and translates. It therefore holds on $\mathbb T^2_\lambda$ once $\rho\le\frac1{4M_\lambda}$, half the injectivity radius.

*The turn steps.*
- The Case B bounds hold: the image rectangles are embedded injectively, all lifts of a point outside $\Omega$ lie outside $\widehat\Omega$, and the perimeter is $2(\lambda w+\lambda^{-1}h)\le2\sqrt2D_{k,\lambda}<\pi D_{k,\lambda}$.
- A set of area $\pi\rho^2$ has inradius $\le\rho$, which uses $\rho$ below the injectivity radius.

*Part 2.*
- With marginal densities $f_i\le1$ of mass $m$, the initial weighted energy is $\frac32m$, because $2\int_0^1s\log\frac1{1-s}\,ds=\frac32$.
- The shear increments are bounded by the unweighted ones.
- At the end, each of the two terms already bounds $\log^+\frac\rho{\max(d',\delta)}$. Integrating against $\tilde\pi$ reproduces exactly the weighted energies, which gives (6.2).

### 23. Theorem 6.2 (lines 1020–1070): Correct

*Part 1.*
- $d_\lambda\ge d/M_\lambda$ and $d_\lambda\le M_\lambda d$. So with $\rho=\kappa/(64M_\lambda)$ and $\delta=M_\lambda\varepsilon$, the matching fits (6.1), and $\log\frac\rho\delta=L_0-|\log u|$.
- The choice $u=(c_V+1)/\sqrt{c_Vc_H+1}$ gives $c_V/u$ and $c_Hu$ each $\le\sqrt{c_Vc_H}+1$, and $\log u\le\log(1+c_V)$. This gives (6.4).
- The consequences listed after (6.4) follow, including $c_V\gtrsim_\kappa1/\varepsilon$ for a single direction and Cooperman's order $L$ when $c_V\sim c_H$.

*Part 2.*
- $\Pi_k\circ T_k=C\circ\Pi_k$ holds identically, because $k\{t\}\equiv kt\pmod1$.
- With $C^{-r}=\begin{pmatrix}F_{2r-1}&-F_{2r}\\-F_{2r}&F_{2r+1}\end{pmatrix}$, this gives (6.5). The direction of the pull-back is right: $\Pi_kT_k^{-r}=C^{-r}\Pi_k$.
- Stripes of period $p=1/|v|$ are $\frac14$-mixed at scale $p$. Integrating along chords parallel to $v$ gives a deviation $\le\frac1{2\pi}$.
- $F_{2r}>\frac13\phi^{2r}$ gives (6.6).

*Novelty.* The construction matches the lower bound in both terms $\sqrt{c_Vc_H}$ and $\log(1+\max)$, up to constants. As far as I can tell, this sharp form of Cooperman's theorem for unequal shear costs is new.

### 24. Theorem 6.3 (lines 1076–1123): Correct after a stated local fix

*(6.7).*
- On each band, (6.1) on $\mathbb T^2_\lambda$ applies with $\rho_q\le\rho_{\max}<\frac1{4M_\lambda}$.
- The sums over $Q\ge32A_{\rm area}/\kappa$ bands are those of Theorem 5.8 of `refs/neon-notes.md`, with $D_{k,\lambda}$ in place of $D_k$: coarse turns $84A_{C,\lambda}$, tiny turns $4A_{\rm area}$, in-band turns $2\log2\,A_{\rm area}+\frac\kappa{16}L_\lambda$.
- $wh\le\frac12(uw^2+u^{-1}h^2)$ and $s^2\le\frac12(u+u^{-1})s^2$ give $A_{\rm area}\le\frac12A_{C,\lambda}$, so the total is $84+2.69<90$.
- The case $R_b<2$ is trivial.

*(6.8).* The rearrangement gives $3Q_*+P/u+Ru+(\frac\kappa{16}+2Q_*A_{\rm qtr})|\log u|$. Then $u=\sqrt{(P+1)/(R+1)}$.

*(6.9).*
- $Q_*\le\frac{32}\kappa M$, $P+1<\frac{750}\kappa M^2$, $R+1<\frac{750}\kappa M(1+c_H)$.
- $\log(1+x)\le2\sqrt x$, so the logarithmic term is $<\frac1{32}\sqrt{(P+1)(R+1)}$.
- $(2+\frac1{32})\cdot750+96<1620$, and $(16\cdot1620)^{2/3}=25920^{2/3}\approx875.84$. All checked.

*The local fix (Claim 2, line 1104).*
- (6.8) gives: $(1+\min(c_V,c_H))\,M_{\rm tot}^3\gtrsim_\kappa L_0^2$, or $M_{\rm tot}A_{\rm qtr}\log(1+M_{\rm tot})\gtrsim_\kappa L_0$, or $M_{\rm tot}\gtrsim_\kappa L_0$.
- As written, "$\min(c_V,c_H)=\Omega_\kappa(L_0^2/M_{\rm tot}^3)$" is false in general. For example, take $c_H=0$ and $M_{\rm tot}\ge L_0^{2/3}$: then $c_H=0<cL_0^2/M_{\rm tot}^3$ for every $c>0$, while (6.8) is satisfied.
- Please write $1+\min(c_V,c_H)$. The stated consequence for compositions of cost $O(\sqrt L)$ is correct as written, since there $L_0^2/M_{\rm tot}^3\gtrsim\sqrt L\gg1$.

*Scope and novelty.*
- For $c_H=0$ the bound (6.9) is weaker than what is known. Theorem 1 of `refs/turns-and-shears.tex` gives order $L/\log L$ for turns and vertical shears alone.
- For polynomially many direction switches, Theorem 5.11 of `refs/neon-notes.md` gives order $L/\log L$.
- So the new range is $0<\min(c_V,c_H)=o(\sqrt L)$ with arbitrarily many switches and no quarter turns. There, (6.9) gives a bound of order strictly greater than $\sqrt L$, of order $L^{2/3}$ when $\min(c_V,c_H)=O(1)$. Previously only order $\sqrt L$ was known (Theorem 5.8 of `refs/neon-notes.md`).
- The anisotropic rescaling, which treats half-turns as exact isometries for every $u$, is new as far as I can tell.
- Please state this comparison with `refs/turns-and-shears.tex` in the theorem or in the §6 overview.

### 25. Theorem 6.4 (lines 1129–1155): Correct

- (6.10): rescaling costs at most $m|\log u|$, because $\frac{\rho_\lambda}{\max(d_\lambda',\delta_\lambda)}\ge M_\lambda^{-2}\frac\rho{\max(d',\varepsilon)}$. Then (6.2) applies.
- $u=(c_V+m)/\sqrt{c_Vc_H+m^2}$ gives $c_V/u,\ c_Hu\le\sqrt{c_Vc_H}+m$ and $|\log u|\le\log(1+c_V/m)$, so the constant is $3+44=47$.
- The passage to BV shears is legitimate, by convergence in measure with marginals $\le\mathrm{Leb}$ and a bounded Lipschitz integrand.
- (6.11): apply (6.10) to $F^{-1}$ and $(F\times F)_\#\pi$, adding $\log8<3$.
- Scope: one fixed scale $\rho$, as stated. It does not sum over scales.

### 26. §6.4 [NUMERICAL] and §6.5 [HEURISTIC]

- I recompiled and reran `scripts/verify_sec6.c`, and reran `scripts/verify_unbalanced_cat.py` with `python3 -I` (each about $1$ s). Every number in §6.4 reproduces:
  - $0$ mismatches in $12000$ exact checks;
  - `bij=1` for all $20$ pairs, with box width $3$ and $\log(1/\varepsilon)=5.83$ at $k=16,r=3$;
  - the energy ratios $0.0293,0.0228,0.0087$ and $0.0108,0.0163,-0.0024$;
  - $0$ violations in Test 3;
  - the maximum $0.3296$ in Test 4.
- The script's Test 3 labels its checks "Thm 6.1, 6.2, 6.3" where §6.4 says "Theorems 6.2, 6.3, 6.4". This is cosmetic.
- §6.5 is labelled heuristic. Its item 1 notes that a dyadic summation in time would give order $L^{2/3}$ if the one-dimensional terms telescoped, and correctly says that they do not. I did not check §6.5 further.

## Entry 6 — 2026-11-26 18:27 EST (snapshot of `research.md` as of 18:23, 1182 lines)

Only fixes in response to Entry 5.

### 27. Theorem 6.3 (lines 956, 1103–1104): fixed

- Claim 2 now reads "$1+\min(c_V,c_H)=\Omega_\kappa(L_0^2/M_{\rm tot}^3)$". Correct.
- The statement (line 1103) and the overview (line 956) now record that $c_H=0$ is covered by Theorem 1 of `refs/turns-and-shears.tex`, and polynomially many switches by Theorem 4.1 / Theorem 5.11 of `refs/neon-notes.md`. They identify the new range as $0<\min(c_V,c_H)=o(\sqrt{L_0})$ with arbitrarily many switches and no quarter turns.
- This closes item 24; Theorem 6.3 is now **Correct**.

## Entry 7 — 2026-11-26 18:47 EST (snapshot of `research.md` as of 18:45, 1365 lines)

New: §7 (lines 1186–1365). No construction of cost $o(L/\log L)$ and no lower bound for general flows is claimed. Corollary 7.2 is a new lower bound of order $L$ in part of the discrete model.

### 28. Theorem 7.1 (lines 1196–1281): Correct

*Part 1.*
- Pairs are sorted into bands by final distance, with ratio $R=(1/(16\varepsilon))^{1/Q}$.
- On $B_q$, $d_\varepsilon(Fz,Fw)=d'\in[4\rho_q,4R\rho_q)$ with $\rho_q\in[\varepsilon,\frac1{16})$. So $\log^+\le\log(4R)+\log^+\frac{\rho_q}{\max(d,\varepsilon)}$, and (6.10) applies to $F^{-1}$ and $(F\times F)_\#(\pi\llcorner B_q)$.
- The bottom band costs $\log4$ and the top band $\log(8\sqrt2)$.
- Concavity of $t\mapsto t\log(1+c/t)$ over $Q+1$ pieces gives $m(50+L/Q+\log(1+(Q+1)c_{\max}/m))+(Q+1)X$.
- Optimizing over $Q$:
  - Case 1 is trivial ($E\le mL\le\sqrt{mLX}$).
  - Case 2 takes $Q=\lceil L\rceil$.
  - Case 3: when $Q=\lceil t\rceil=k$, the convex function $\frac tk+\frac{k+1}t$ on $[k-1,k]$ is $\le\frac72$, and $\frac72\sqrt{44}=7\sqrt{11}<24$.
- *Minor:* in Case 3, the first subcase claims "$t\ge Q$" when $Q=\lceil L\rceil$. That fails if $\lceil L\rceil=\lceil t\rceil$, but then the second subcase applies. Please assign ties to the second subcase.

*Part 2.*
- On shell $S_j\subset B_q$: $d'\in[4\rho_q2^{j-a_q},8\rho_q2^{j-a_q})$. So the block costs $m_q(50+\log(1+c/m_q))+2X$, using $(\log2)\sum(j-a_q)s_j\le X$.
- By maximality, $a_{q+1}\in\mathcal J_+$ and $T_q>\tau$.
- The three bounds on $Q$ hold:
  - $Q\le J_{\rm occ}$;
  - $(Q-1)\tau<M_1$, since the ranges $\{a_q+1,\dots,a_{q+1}\}$ are disjoint and $j-a_q\le j-j_{\min}$;
  - Cauchy–Schwarz with $T_q\le\Delta_q\tilde m_q$ gives $(Q-1)\sqrt\tau<\sqrt{m\Delta_J}$, and $\sqrt{176\log2}<12$.

*Novelty.* An all-scales version of Theorem 6.4. New as far as I can tell.

### 29. Corollary 7.2 (lines 1287–1333): Correct

*The matching and the factorization.*
- The matching of mass $\kappa/8$ gives $E_\varepsilon(\tilde\pi,F^{-1})\ge\frac\kappa8\log\frac\kappa{16\varepsilon}$.
- The telescoping inequality $\log^+\prod\le\sum\log^+$ over the factors of $F^{-1}$ uses push-forward measures with marginals $\le\mathrm{Leb}$.

*The turns.*
- A half-turn ($-I$) and a quarter turn ($J$) preserve $\mathbb Z^2$. So inside $Z_i$ each turn agrees with a torus isometry, and only pairs straddling $\partial Z_i$ stretch, by at most $\log(1+D_i/\operatorname{dist}(z,\partial Z_i))$.
- The inner level sets have perimeter $2(s_1+s_2)-8\ell\le2\sqrt2D_i$, and $\int_0^{1/2}\log(1+1/x)\,dx=\frac32\log\frac32+\frac12\log2\approx0.9548$. So each turn gives $<3D_i^2$, doubled for the two orders: $6D_i^2$.
- This is the crossing-pair computation of Lemma 2.2. It holds at every scale at once, because it bounds the log-ratio of distances and not a moving-disk energy.

*The shear blocks.*
- (7.1) with $m=\kappa/8$ gives $24\sqrt{\kappa L/8}=6\sqrt{2\kappa L}$.
- Jensen over the $K$ blocks, and Hölder with exponents $(2,4,4)$: $\sum(c_{V,r}c_{H,r})^{1/4}\le\sqrt K(c_Vc_H)^{1/4}$. This gives (7.3).

*(7.4).*
- $1+ab\le(1+a)(1+b)$ and $\log(1+x)\le x$.
- In the stated range of $K$, the term $\frac\kappa8K(51+\log(1+16L/\kappa))\le\frac{\kappa L}{32}$.
- The two alternatives and $72\cdot4096=294912$ are checked.

*Scope and novelty.*
- The turn blocks may contain any number of turns of any sizes, and the shear blocks any number of direction switches. What is limited is only the number $K$ of alternations between the two kinds of block.
- For $K=O(1)$ the bound is of order $L$. Even for $K=2$ ($S_2\circ R_1\circ S_1$), previously only order $\sqrt L$ was known (Theorem 5.8 of `refs/neon-notes.md`). Theorem 5.11 there needs single-direction phases, and Theorem 1 of `refs/turns-and-shears.tex` needs a single shear direction.
- The sweeping-bands construction alternates shears and turns at every label, so $K$ is of order $1/\tau\gg L$ there. There is no conflict with the upper bound.
- New as far as I can tell. Item 5 of the list of necessary conditions follows. For $K$ beyond the stated range, $K\gtrsim L/\log L\ge L/M$ when $M=\omega(\log L)$, which item 1 guarantees.

### 30. §7.3 [NUMERICAL] and §7.4 [HEURISTIC]

- I recompiled and reran `scripts/verify_sec7.c` (in my scratchpad, under $1$ s). Every number in §7.3 reproduces: $0$ violations, the ratios $0.541550$, $1.000000$, $0.977378$, $0.186209$, and the four Monte Carlo values $0.1337,2.0148,0.1046,2.1920$ with the stated right-hand sides.
- §7.4 is labelled heuristic. I did not check it.

## Entry 8 — 2026-11-26 19:43 EST (snapshot of `research.md` as of 19:41, 1365 lines)

Only a wording fix in response to Entry 7.

### 31. Theorem 7.1, Case 3 (line 1233): fixed

The subcases are now split by $\lceil t\rceil>\lceil L\rceil$, where $Q=\lceil L\rceil$ and $t>Q$, versus $\lceil t\rceil\le\lceil L\rceil$, where $Q=\lceil t\rceil$. Ties go to the second subcase. Both bounds are correct as stated. This closes item 28. Nothing is open in this report.

## Entry 9 — 2026-11-26 19:46 EST (snapshot of `research.md` as of 19:43, 1543 lines)

New: §8 (lines 1369–1543). No construction of cost $o(L/\log L)$ and no lower bound for general flows is claimed.

### 32. Lemma 8.1 (lines 1386–1419): Correct

- The truncated centred maximal function satisfies $M_{\ge\varepsilon_*}\nu\le c/(2\varepsilon)$ and $M_{\ge\varepsilon_*}\nu\le M_{\mathbb T}\nu$, with weak bound $4c/\lambda$.
- With $\tilde r=\max(\delta,\varepsilon_*)\le|k|d_\varepsilon(z,w)$: $|g(x_1)-g(x_2)|\le2d_\varepsilon(z,w)M_{\ge\varepsilon_*}\nu(x_1)$. So $\log^+\le\log(1+2M_{\ge\varepsilon_*}\nu)$.
- Case 1 ($m\le8\varepsilon$): $m\log(1+c/\varepsilon)\le m\log(1+8c/m)$.
- Case 2: the split at $\lambda_0=4c/m$ gives the last factor $<\min(1+\frac m{8c},\frac m{8\varepsilon})$.
- The consequence: $6A_R+8A_SL\ge\frac{\kappa L}{16}$, with $A_S\le\kappa/256$, gives $A_R>\kappa L/192$.

### 33. Theorem 8.2 (lines 1425–1492): Correct

*Step 1.*
- The three cases of the pointwise inequality hold. In the third case, $\delta_{q_1}<R_bd_0$ and $4\rho_{q_2}\ge d_1/(2\sqrt2M_\lambda^2R_b)$, and each $q\in[q_1,q_2]$ contributes exactly $\log R_b$, because $d_\lambda(T_\lambda z,T_\lambda w)\le d_0\le\delta_q$ and $d_\lambda'\ge4\rho_q>\varepsilon_\lambda$.
- The occupancy count follows from $R_b^{q_{\max}-q_{\min}}<d_1/(4d_0)$.

*Step 2.*
- This is the weighted moving-disk argument of Lemma 6.1(2), now with turns on $\mathbb T^2_\lambda$ as in Lemma 6.1(1).
- The step bounds for shears, coarse turns (Case B, pointwise $\log^+$) and frozen turns all bound positive parts, so the weights $f_i\le1$ cost nothing. The initial energy is $\frac32m_q$ per marginal.
- Summing over the bands: turn sums $\le90A_{C,\lambda}+2A_{\rm area}L_\lambda/Q$, as in Theorem 6.3. $3\sum m_q\le3m+\frac12E$, since $\log R_b\ge6$. Then absorbing $\frac12E$, which is finite since $E\le mL$.

*Step 3.*
- $L_\lambda/Q_{\max}<9$, using $Q_{\max}\ge2$.
- The four cases ($B=0$; $t\ge Q_{\max}$; $1\le t<Q_{\max}$; $t<1$) are exhaustive and each checks. In the last, $mL_\lambda<\frac12\sqrt{4mL_\lambda B}\le\sqrt{ABL_\lambda}$.
- $3\sqrt{176}=12\sqrt{11}<40$.

*Scope.*
- With $m=\kappa/8$ and total cost $M$, (8.2) gives $L\lesssim M+\sqrt{(1+M)ML}$, that is order $\sqrt L$. This is the order of Theorem 5.8 of `refs/neon-notes.md`, reached here by pair-stretching.
- The new feature is the weight $m+A_{\rm area}$: the term of order $m\sqrt L$ disappears when $A_S\to0$. That is what Corollary 8.3 uses.
- New as far as I can tell.

### 34. Corollary 8.3 (lines 1498–1534): Correct

*(8.4).*
- (8.2) is applied to each block with $m=\kappa/8$. With $\sqrt{\kappa/8+a_r}\le\sqrt{\kappa/8}+\sqrt{a_r}$ and Cauchy–Schwarz, $40\sqrt{\kappa/8}\sqrt{KLA_S}=10\sqrt{2\kappa KLA_S}$.
- For $K\le L/192$, $6\kappa K\le\kappa L/32$. So one of the three remaining terms exceeds $\kappa L/96$, which gives the constants $19200$, $200\cdot96^2=1843200$ and $3840$.
- The "in particular": if $K\le\kappa L/(1843200M)$, the second alternative would need $A_S>M$.

*(8.5).*
- Single-direction blocks: the pointwise bound of Theorem 2.3 Step 2 is a sum of nonnegative terms, so it bounds $\log^+$. Turns are charged $6D_i^2$, and Jensen as in Theorem 4.1 Step 3 handles $P$ blocks of one phase each.
- Turn-plus-tiny-shear blocks: $6D_i^2$ per turn, and $8c_kL$ per shear by Lemma 8.1.
- Pure shear blocks: Theorem 7.1 with Jensen and Hölder.
- Mixed blocks: (8.4).

*Scope.* This removes from Corollary 7.2 the requirement that blocks be pure and the factor $\log L$ in the range of $K$. The claim in the §8 overview about up to $L^C$ sweeping-bands modules interleaved with $K=o(\sqrt L)$ two-direction shear blocks follows from (8.5) by the same arithmetic. It is still a statement about the discrete model.

### 35. §8.4 [NUMERICAL]

I recompiled and reran `scripts/verify_sec8.c` (in my scratchpad, under $1$ s). Every number in §8.4 reproduces: $0$ violations throughout, $\max=1.000000$ and $0.958192$ in Test 1, the jump ratios $0.03518$–$0.16243$ and $0.00847$–$0.02894$, $\max\,\text{best}/\text{rhs}=0.670787$, and $49812$ active trials with no violation.

## Entry 10 — 2026-11-26 20:09 EST (snapshot of `research.md` as of 20:05, 1786 lines)

New: §9 (lines 1548–1786). No construction of cost $o(L/\log L)$ and no lower bound for general flows is claimed.

### 36. Theorem 9.1 (lines 1562–1683): Correct

*Steps 1–2 (Whitney squares).*
- $\rho_\lambda=\max(\rho,\varepsilon)/M_\lambda$ is $\frac18$-Lipschitz for $d_\lambda$.
- The two periods of $\mathbb T^2_\lambda$ are multiples of $4s_0$. No square of level $k_0$ stops, because $\sup\rho_\lambda<4\sqrt2s_0$. So every stopped square has a parent that did not stop, and every stopped square has level $\ge k_0+1$, where $N\ge8$.
- $\frac1{16}\rho_\lambda<r_Q<\frac17\rho_\lambda$ follows from $\frac{3}{16\sqrt2}<\frac17$ and $\frac{33\sqrt2}4s_Q=11\sqrt2r_Q$.
- Boundary clearance: $(\frac34-\frac{\sqrt2}2)s_Q>\frac{r_Q}{18}$.
- Disjointness within each colour:
  - at the same level, two indices of equal parity that differ do so by $\ge2$ modulo an even $N$, so centres are $\ge2s>2r_Q$ apart;
  - at levels differing by $\ge2$, the Lipschitz bound gives $d\ge8(4\sqrt2-\frac{33\sqrt2}{16})s_Q=\frac{31\sqrt2}2s_Q>21s_Q$.

*Step 3 (the shear bound).*
- For a component $X_t(B_Q)$ of area $\pi r_Q^2$, every embedded ball inside $D_t^{(\gamma)}$ lies in a single component. So $r^{(\gamma)}\le r_Q$, and the logarithm is $\ge0$.
- The initial energy is $\le m\log18$.
- The moving-domain derivative together with Cooperman's estimate (Case A, integrated over the open set $D_t^{(\gamma)}$ with no average over centres) gives $11(c_V/u+c_Hu)$ per colour.

*The pair inequality.*
- If $d(z,w)\ge\rho(z)\ge\varepsilon$, then $d_\lambda(X,Y)\ge\rho_\lambda(X)>7r_Q$, so $Y\notin B_Q$. Hence $d_\lambda(F_\lambda X,F_\lambda Y)\ge r^{(\gamma)}(1,F_\lambda X)$.
- Then $\log^+\le\log16+|\log u|+\log(r_Q/r^{(\gamma)})$, which gives (9.4).

*Step 4 (optimization).*
- With $u=4^n\in[\frac{u_*}2,2u_*]$: $g(\theta,x)$ is convex in $\theta$, and I checked the two endpoint identities, $25(x+1)^2(x^2+1)-(5x^2+x+4)^2=40x^3+9x^2+42x+9$ and $25(x+1)^2(x^2+1)-(5x^2+4x+1)^2=10x^3+24x^2+42x+24$. This gives $88\cdot\frac52=220$, and $\log576+220<227$.
- The passage to BV shears and (9.2) via $F^{-1}$ are fine.

*Scope.* The scale $\rho(z)$ depends on the first point only and is $\frac18$-Lipschitz. This extends Theorem 6.4 from one fixed scale to Lipschitz scale fields, at the same cost $m\log(1+c_{\max}/m)+\sqrt{c_Vc_H}$. It is not an all-scales bound for arbitrary pair measures; that is still Conjecture M'. New as far as I can tell.

### 37. Theorem 9.2 (lines 1689–1746): Correct

*Part 1.*
- For $J\in\mathrm{SL}_2$: $\log\|J\|_{\rm op}=\frac12\operatorname{arccosh}(F/2)$, and Lagrange's identity with AM–GM gives $2|ac+bd|\le\sqrt{F^2-4}$. So $|\frac d{dt}\log\|J_t\||\le\frac12|\alpha|$ along a shear homotopy.
- Orthogonal factors (half-turns, quarter turns) leave the norm unchanged. Telescoping along orbits and area preservation give (9.5).
- The constant $\frac12$ is sharp, since $\operatorname{arcsinh}(\eta/2)\sim\eta/2$.

*Part 2.*
- $\|DF\|\le M_\lambda^2\|DF_\lambda\|$, and the rescaled slopes are $A/u$ and $Bu$.
- Taking $u_*=(M+1)/\sqrt{r^2+1}$ and using $(r+1)^2(r^2+1)-(r^2+r)^2=(r+1)^2$ gives (9.6). Cauchy–Schwarz and Jensen then give (9.7).
- *On sharpness* (line 1732): the example alternates sawtooth shears of slope $\pm\lambda_0/K$. These have jumps, so they are not $C^1$ as the theorem assumes; and their total variation including jumps is $2\lambda_0$, not $\lambda_0$.
- The pointwise bound still holds a.e. for piecewise-smooth shears if $c_V$ and $c_H$ count only the absolutely continuous slopes $\int|g'|$. With that convention, $DF=(\text{product})^K\to\exp(\lambda_0(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}))$ a.e., and the coefficient $1$ is sharp.
- Please state this convention, or give a $C^1$ example on $\mathbb T^2$. One option is integer-slope linear shears, which are smooth automorphisms of $\mathbb T^2$.

*Part 3.*
- The two changes of variables, by $V_1$ and by $H_1\circ V_1$, give $\int AB=(\operatorname{TV}g_1+\operatorname{TV}g_2)\operatorname{TV}h_1$ exactly.
- $(a+b+c)^2\le3(a^2+b^2+c^2)$ and $(\log(1+t))^2\le t$ give (9.8). Cauchy–Schwarz and Jensen on $E_0$ give (9.9).
- These are bounds on smooth stretching only (the Jacobian). They do not control pair-stretching across jumps. Item 1 of the §9 overview says so correctly.

### 38. §9.3 [NUMERICAL] and §9.4 [HEURISTIC]

- I recompiled and reran `scripts/verify_sec9.c` (in my scratchpad, $7.5$ s). Every number in §9.3 item 1 reproduces: $3551718$ squares with no violations, $\min d/(r_1+r_2)=1.33333$, $r_Q/\rho_\lambda\in[0.06404,0.13206]$, $\max=0.999962$, $2.6472\le6.15$, $\int AB=10.080141$, and the ratios $0.12610,0.06874$.
- Item 2 (`explore_conjm.c`) is exploratory. I did not rerun it.
- §9.4 is labelled heuristic. Its reduction is arithmetic: a band bound $Cm_q^\theta A_S$ in Theorem 8.2 would give $M\gtrsim L^{1/(2-\theta)}$ by Hölder. It is conditional on that unproved improvement.

## Entry 11 — 2026-11-26 20:31 EST (snapshot of `research.md` as of 20:30, 1786 lines)

Only a fix in response to Entry 10.

### 39. Theorem 9.2, sharpness in Part 2 (lines 1554, 1706, 1732): fixed

- The new $C^1$ example is correct. $H_1\circ V_1(x,y)=(2x+y,x+y)$ is the cat map, so $(H_1\circ V_1)^r$ has $c_V=c_H=r$. Since the cat map is symmetric with eigenvalues $\phi^{\pm2}$, $\log\|DF\|_{\rm op}=2r\log\phi$, a ratio $2\log\phi\approx0.9624$ to $\sqrt{c_Vc_H}$.
- The exact constant $1$ is now stated for piecewise-smooth shears under the convention that $c_V,c_H$ count $\int|g'|,\int|h'|$, with the a.e. validity of (9.6)–(9.7) noted.
- This closes item 37. Nothing is open in this report.

## Entry 12 — 2026-11-26 20:55 EST (snapshot of `research.md` as of 20:39, 2094 lines)

New: §10 (lines 1791–1985) and §11 (lines 1990–2094). No construction of cost $o(L/\log L)$ and no lower bound for general flows is claimed. All results are in the discrete model of shears and turns.

### 40. Proposition 10.1 (lines 1805–1860): Correct

*The map.*
- $g$ is continuous with $\operatorname{TV}(g)=6s$, so $c_V=6rs=3$.
- Each $Q_j$ has $D^2=2s^2$. There are $2r$ squares per round and $r$ rounds, so $A_R=4r^2s^2=1$ and $A_{\rm area}=\frac12$.
- On $S$, $DV=\begin{pmatrix}1&0\\-3&1\end{pmatrix}$, and on each $Q_j$ the turn has $DR=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$. Both maps preserve $S$.
- $M=DR\,DV=\begin{pmatrix}3&-1\\1&0\end{pmatrix}$ has trace $3$ and determinant $1$, hence eigenvalues $\phi^{\pm2}$.

*Parts 1–2.* $\log\|M^r\|_{\rm op}\ge2r\log\phi$ on a set of area $\frac1{2r}$. This gives $\ge2(\log\phi)^2r$ and $\ge\log\phi$.

*Part 3.*
- $v_-\propto(1,\phi^2)$ satisfies $Mv_-=\phi^{-2}v_-$, because $3-\phi^2=2-\phi=\phi^{-2}$.
- $DV\,v_-\propto(1,-\phi^{-2})$, so the vertical gap before the $k$-th turn is $\eta_k=4\rho\phi^{-2k-2}/\sqrt{1+\phi^4}$.
- A pair is separated at step $k$ only if $V(z_k)_y$ lies within $\eta_k$ above a cut line. $T_k$ preserves area on $S$, so this happens on area $\le2r\cdot s\cdot\eta_k=\eta_k$.
- The identity $\sqrt{1+\phi^4}(1-\phi^{-2})=\sqrt{\phi^2+\phi^{-2}}=\sqrt3$ is right, since $\phi^2+\phi^{-2}=\operatorname{tr}M=3$. So the surviving area is $>(1-\frac4{\sqrt3}\cdot\frac1{100})s>0.9769s$.
- On survivors the final distance is exactly $4\rho\phi^{-2r}\ge\delta$, so the integrand equals $2r\log\phi-\log4$.
- $0.97(\log\phi-\frac{\log4}{32})=0.4248>0.42$ at $r=16$.
- The coarse charge is $24\cdot2r^2\cdot\sqrt2s\cdot\rho=12\sqrt2\rho/m$.

*Scope of the refutations.*
- `L2-Jac` and the infinitesimal $\theta$-gain (§9.4, lines 1767–1780) are refuted in $S_V+R$. At fixed costs the left sides stay $\ge0.46r$ and $\ge\log\phi$ as $m\to0$, while the conjectured right sides stay bounded or tend to $0$.
- For Part 3, all turns are coarse ($D=\sqrt2s\ge141\rho$). So within one band the only turn charge of Theorem 8.2 is $24\sum D_i\rho\to0$, and a single-band bound of the form $Cm^\theta A_S+Cm\log(1+A_S/m)$ plus Theorem 8.2's turn charges is refuted.
- This is consistent with Theorem 8.2 itself, whose per-band shear charge $22A_S=66$ exceeds $0.42$.
- The mechanism needs quarter turns: with half turns $DR=-I$ and $M$ is parabolic. The text says so.

*Remark on $C^\infty$ shears.* Smoothing the three corners of $g$ keeps $\operatorname{TV}(g)$. Over $r$ rounds it changes $F_r$ on area $\le2r\eta$.

### 41. Theorem 10.2 (lines 1866–1955): Correct

*Part 1.*
- The rescaling costs at most $m|\log u|$: $d\le M_\lambda d_\lambda$ and $d_\varepsilon(z,w)\ge M_\lambda^{-1}d_{\lambda,\varepsilon_\lambda}$.
- A vertical shear on $\mathbb T^2_\lambda$ has $\tilde g'=\lambda^{-2}g'(\lambda^{-1}\cdot)$, so $\nu(\mathbb R/\lambda\mathbb Z)=\lambda^{-1}c_{V,k}$.
- Distances grow by at most the factor $1+M^{\rm open}\nu(X)$.
- The weak-type bound $4\nu/\tau$ is scale invariant, and the product with the circle of length $\lambda^{-1}$ gives $\min(m,\frac{4c_{V,k}}{u\tau})$.
- The layer-cake integral against $\frac{d\tau}{1+\tau}$ gives exactly $\psi_m(a)=m\log(1+\frac am)+a\log(1+\frac ma)$.
- $\psi_m$ is increasing, concave and subadditive, which justifies the Jensen step over the $K$ steps of each direction.
- The choice of $u$ gives $\frac{4c_{\max}}u,\ 4c_{\min}u\le4\sqrt{c_Vc_H}+m$.
  - *Typo:* $(x+y)^2(x^2+y^2)-(x^2+xy)^2=y^2(x+y)^2$, not $y^2(x+y)^2+x^2y^2$. The inequality is unaffected.
- $K\psi_m(\frac mK)\le m(1+\log(1+K))$.
- (10.2) follows from $\log(1+t)+t\log(1+\frac1t)\le2\sqrt t$.
- The BV passage is as in Theorem 6.4.
- The proof uses only that there are at most $K$ vertical and at most $K$ horizontal steps, in any order. So it applies to $F^{-1}$, as Part 2 requires.

*Comparisons.*
- Against Theorem 7.1 (7.1), $L$ is replaced by $K$ in both the logarithm and the square root, so the claim of improvement for $K=o(L)$ is right.
- If $K\le C\sqrt{c_Vc_H}$, then $8\sqrt{Km}(c_Vc_H)^{1/4}\le8\sqrt C\sqrt m\sqrt{c_Vc_H}$, which is the form of Conjecture M′.

*Part 2.* $\frac\kappa8\log\frac\kappa{16\varepsilon}>\frac12mL$ when $\varepsilon<(\kappa/16)^2$. With $2+2\log(1+K)\le\frac L8$ and $8\sqrt{c_Vc_H}\log(\cdot)\le2Km\le\frac{mL}{64}$, at least $\frac{23}{64}mL$ remains. Both alternatives follow.

*Part 3.*
- $\log\|\begin{pmatrix}1&0\\s&1\end{pmatrix}\|_{\rm op}=\operatorname{arcsinh}(|s|/2)\le\log(1+|s|)$, and conjugation by $\operatorname{diag}(\sqrt u,1/\sqrt u)$ scales the shear entries by $u^{\mp1}$.
- $(\log(1+t))^2\le t$ and Cauchy–Schwarz give $3(\log u)^2+3K(c_V/u+uc_H)$. The choice of $u$ gives (10.3).
- Jensen on $E_0$ and concavity across $k$ give (10.4).

### 42. Corollary 10.3 (lines 1962–1976): Correct

- Each turn contributes $\le6D_i^2$ (Corollary 7.2) and each shear $\le\psi_m(4c_k)$ (Proposition 5.2(2)). Concavity gives (10.5).
- For (10.6): $6A_R\le0.24mL$, $4A_S\log(\cdot)\le mN_S\le\frac{mL}{128}$, and $0.5-0.24-0.008>\frac14$.
- *Stronger consequence (not stated).* $N\mapsto N(e^{L/(4N)}-1)$ is decreasing. So for every $N_S\le L/128$, (10.6) gives $A_S>\frac{\kappa L}{4096}(e^{32}-1)>10^{10}\kappa L$.
- Hence every composition with $A_R\le\frac{\kappa L}{200}$ and $A_S\le10^{10}\kappa L$, in particular every composition of cost $o(L)$, has **more than $L/128$ shear steps**. This is stronger than "$N_S=\Omega(L/\log L)$" in §11.3, row 3.

### 43. Theorem 11.1 (lines 1998–2061): Correct

*Part 1.*
- For a pair with $d(z,w)\ge2\rho$ and every center $c\in B_{\rho_\lambda}(T_\lambda z)$, the partner lies outside $D_t(c)$ at every time. So $d(X_tz,X_tw)\ge M_\lambda^{-1}r_t$.
- $\log\frac{\rho_\lambda}{r_t}\le\log\frac{\rho_\lambda}{r_0}+\int_0^1|\frac d{ds}\log r_s|$ uniformly in $t$, which handles the supremum over time.
- Averaging over $c$ and integrating against the first marginal (density $\le1$) gives $\frac32m+m|\log u|$ plus the disk-averaged total variation.
- Cooperman's estimate bounds that variation by $11(c_V/u+uc_H)$ (Lemma 6.1). It bounds $|\frac d{dt}\log r|$, not only its positive part, so it applies here.
- With the usual choice of $u$, the total is $23.5m+m\log(1+\frac{c_{\max}}m)+22\sqrt{c_Vc_H}$.
- The BV passage along a subsequence, simultaneously for the finitely many $F_k$, is fine.

*Part 2.* Inserting the supremum in Step 3 of Theorem 9.1 leaves (9.3)–(9.4) unchanged. The constants $227$ and $220$ are those of Theorem 9.1 (line 1679).

*Part 3.*
- Turns are the identity off $\overline{\Omega_k}$. So $F_k=S_k$ on both points of a pair before its first turn hit, and (11.1) applied to $S_N$ with $\rho=\kappa/32$ gives (11.3).
- (11.4):
  - Pairs that never meet a turn are exactly $U_{\rm foot}^c\times U_{\rm foot}^c$, so the rest has $\pi$-mass $\le2A_{\rm foot}$.
  - The restricted, rescaled measure has marginals $\le\mathrm{Leb}$, and $F=S_N$ on it. Its integrand equals $\log\frac{\kappa}{32\varepsilon}$.
- Consequence: if $A_{\rm foot}\le\kappa/32$, then $m_*\ge\kappa/16$ and (11.4) forces cost $\Omega_\kappa(L)$.
- The turn-footprint bound is new as far as I can tell. It says that turns which touch little area in the Lagrangian sense cannot help.

### 44. §11.3 (lines 2072–2094)

- Labelled [PROVED], but it is a summary of earlier results and contains no new proof.
- I spot-checked rows 2, 3, 5, 6, 7 and 8 against the cited results, all checked earlier in this report. Row 5 correctly includes the fix "$1+\min$" (item 24).
- Row 3 can be strengthened to $N_S>L/128$ (item 42).
- In row 8, "mixing must come from cutting/jumps rather than smooth stretching" is an interpretation, not a theorem.
- The frontier paragraph is fair. In particular, Proposition 10.1 rules out a single-band estimate in which coarse quarter turns inside a band are charged only $24\sum D_i\rho$.

### 45. §10.4 and §11.2 [NUMERICAL]

- I recompiled and reran `scripts/verify_sec10.c`, `scripts/verify_sec11.c`, `scripts/opt_l2jac.c` and `scripts/explore_pq.c` (in my scratchpad, each under 3 s). Every number in §10.4 and §11.2 reproduces:
  - the survival fractions $0.9766$–$0.9780$;
  - the pair integrals $0.3007,0.3858,0.4279,0.4494,0.4599$;
  - $0$ violations;
  - the maxima $R_{\rm diag}=0.4102$, $R_{\rm op}=0.4965$, $R_{\rm pos}=0.8474$;
  - $E_{\max}=0.85646$ and $E_{\text{before }\tau_1}=0.03859$.
- `opt_l2jac.c` Test 2 at $r=32$ prints survival $0.9342$ and pair integral $0.0045$, far below the proved bound $0.4458$. This is floating-point underflow. The final separation $4\rho\phi^{-64}\approx3\cdot10^{-17}$ is below double precision at unit coordinates. `verify_sec10.c` avoids this by tracking the offset exactly. §10.4 cites only the latter, so nothing in the text is affected. Please drop or fix that line of `opt_l2jac.c`.

## Entry 13 — 2026-11-26 21:14 EST (snapshot of `research.md` as of 21:10, 2094 lines)

Only revisions in response to Entry 12.

### 46. Items 41, 42 and 44: fixed

- Line 1924 now has the identity $(x+y)^2(x^2+y^2)-(x^2+xy)^2=y^2(x+y)^2$.
- §11.3, row 3, now states $N_S>L/128$, with the monotonicity argument.
- Row 8 now reads as a bound on bulk $C^1$ stretching, not as a claim about mechanisms.

### 47. `scripts/opt_l2jac.c`, Test 2: still wrong at $r=32$

- The revised script (21:11) gives survival $0.9780$ at $r=32$, which is right. But it gives pair integral $0.0706$, still far below the proved bound $0.4458$ (my rerun).
- The script tracks the offset vector $(dx,dy)$ through the linear recursion in floating point. Rounding errors acquire a component along the expanding eigenvector of $M$, which grows like $\phi^{2k}$.
- After $32$ rounds that error is about $10^{-16}\cdot4\rho\cdot\phi^{64}\approx10^{-6}$, against a true offset $4\rho\phi^{-64}\approx3\cdot10^{-17}$. So $d_1$ is pure rounding error.
- Please track the scalar amplitude $4\rho\phi^{-2k}$ analytically, with the offset equal to that amplitude times $v_-$ (as `verify_sec10.c` does), or drop the line.
- The text cites only `verify_sec10.c`, so nothing in `research.md` is affected.

## Entry 14 — 2026-11-26 21:26 EST (snapshot of `research.md` as of 21:22, 2436 lines)

New: §12 (lines 2099–2436), on smooth realizations of turns and exchanges. No construction of cost $o(L/\log L)$ and no lower bound for general flows is claimed. The lower bounds in §12 concern specific schemes or localized flows.

### 48. Item 47: fixed

The revised `scripts/opt_l2jac.c` gives pair integral $0.4495$ at $r=32$, which matches `verify_sec10.c` (my rerun).

### 49. Theorem 12.1 (lines 2183–2247): Correct

*Part 1.*
- *Isochrony and the half-turn.* The period is $T=A'/g'=2/\chi_2=2$ on $\Omega_{3/4}$. The flow commutes with the central symmetry $S$, which acts on each periodic orbit as a fixed-point-free involution commuting with the flow, hence as the half-period shift. So the time-one map is $S$.
- *No overshoot.* For $\lambda>\frac14$, $b\ge\frac38$, so $Y^2/b^2\le(8/15)^2<0.285$ and $a<1.19X$.
- *The cost.* $R_1$ enters only through $a_{\min}$.
  - In Zone 2, $b''=b_0''\le0$, so the singular terms integrate to their endpoint values: $\int|b''|/\sqrt{b'}\le2\sqrt{2.125}$, $a_{\min}\log(1+1/a_{\min})<1$ and $\sqrt2a_{\min}^{3/2}$. I also checked $g'<7a_{\min}$.
  - In Zone 3 the singularities are $s^{-1/2}$ and $\log\frac1s$, both integrable.
  - I spot-checked the Zone 3 bounds. One constant is slightly low: $a^2\int\sin^2\theta/J\le\frac{2\pi}{\sqrt3}s^{3/2}$, not $\pi s^{3/2}$. This is immaterial.
  - I did not recheck every constant in Zones 2–4. But the uniformity argument is sound, and `verify_sec12.c` computes the cost directly: $6.60\to7.373$, flat for $J\le48$. Its RK4 half-turn check also passes.
- *On Neon's original $\psi_{\rm ell}$.* Its cost grows ($9.07\to15.58$ for $J=2\to48$). Neon's Theorem 7.8 uses $C_1(R)$ only as a constant depending on $R$, with $sC_1(R)\le\frac1{100}$, so nothing there is affected.

*Parts 2 and 3.* Elementary and correct. The disjointness in Part 2 concerns orbit diameters only, as stated.

### 50. Proposition 12.2 (lines 2253–2290): Correct

- (1): $b_1$ vanishes on $y=0,h$, so $\int_Z|b_1|\le\frac h2\int_Z|\partial_2b_1|$. Also $\int|X_{1,1}-u_1|\ge\frac12w^2h-\gamma w$.
- (2): $|\partial_2b_1|+|\partial_1b_2|\le\sqrt2|Db|_F$, and $\iint(|\ell-u_1-u_2|+|u_1-u_2|)=\frac23\ell^3$.
- (3): use the flux through $x=\ell$ and $|b_1(\ell,y)|\le\frac12\int_0^{2\ell}|\partial_1b_1|$. Since $\operatorname{div}b=0$, $|Db|_F\ge\sqrt2|\partial_1b_1|$.
- The remark about `psi_unit` agrees with my note in `~/bressan-neon-cp/referee.md` Entry 17 that $C_1(R)\gtrsim R_1$.

### 51. Theorem 12.3 (lines 2296–2329): Correct, given Theorem 1.2

- (1): $\int_{\mathbb T}b_1(t,x,y)\,dy=\bar v_1(t)$ for every $x$. Then $2\min(a,c)=\int|f|-|\mu|\le\int|f-\mu|$, followed by Theorem 1.2(1).
- (3): $\sum_j\ell_j<\frac1{B-1}$, so the crossings exceed $2J-\frac4{B-1}-\eta$. Then (12.9) with $\int|1-\bar v_1|=1$.
- *Scope.* This applies to realizations whose exchanges cross the front $x=t$, as in `refs/sweeping-parallel-bands.tex`.

### 52. Lemma 12.4 and Theorem 12.5 (lines 2335–2389): Correct

*Lemma 12.4.*
- The stopping-time step is right, since $w(a)=0$ and $|z'_i-z_i|\le L_i$ for $t\le\tau$.
- The ray estimate on the midpoint box $R(z,z')\subset(z+Q)\cap(z'+Q)$ is right, after enlarging $sR_0$ to $sQ$.
- The kernel identity holds exactly: $L_1\int_0^1s^{-3}\cdot s^2\cdot2s\,ds=2L_1$.
- The change of variables uses that $u\mapsto X_{a\to t}(u)$ and $u\mapsto X_{a\to t}(u+h)$ preserve area. The Cauchy–Schwarz step is right.
- This is an anisotropic space-time version of `refs/neon-notes.md` Proposition 4.1. New as far as I can tell.

*Theorem 12.5.* Immediate, with $L_1=\kappa_0\ell_j$ and $L_2=\frac58\ell_j$.

### 53. Corollary 12.6 (lines 2391–2420): Correct

*Part 1.*
- In $I$, $V=(L_I\cap A_{B\ell})\cup(R_I\cap A_{B\ell}^c)$ (from the reference, line 105).
- $Q_I(u)$ and $Q_I(u+h_j)$ have opposite $V$-colours, and $Q_I(u+h_j)\in I$ automatically, because $I+h_j=I$. So a small $w$ contradicts $Q_I(u)\in S_I^{\rm turn}$.
- *Small point.* By its definition, $S_I^{\rm turn}$ has area $\ge\frac12(1-\frac5{2B})\ell_j$. It is larger, $\frac58(1-\frac5{2B})\ell_j$, if the column edges adjacent to $V^c$ are not counted in $\partial V$. Please write "$\ge$". Only the lower bound is used.
- The turn labels $t_1=e+\frac\ell4$ are pairwise distinct, because $(B-1)/4\notin\mathbb Z$. So $M_{\rm ov}=1$, and $4\sqrt{52}<29$.

*Part 2.*
- *$M_{\rm ov}=1$.* The window of a finer column lies strictly between consecutive multiples of its width. So it lies inside the dwell window $(t_1,t_2)$ of any coarser column it meets in time, and in the gap $(e_c,e_c+\ell_c)$ in space.
- During the dwell, the shears translate $P_I$ rigidly, so $w$ is unchanged.
- The core points stay $\ge\frac{\ell_j}{32}$ from the edges of $L_I$ and $P_I$. So the halo $\frac{\ell_j}{32}$ stays inside the tube.
- The areas are $\frac{105}{128}$ and $\frac{40}{128}$.
- Since $A_{B\ell}$ depends only on $y$, $|w_2|\ge\frac{\ell_j}8$.
- $4\sqrt{426.06}<83$.
- The exhaustive check at $(B,J)=(8,3)$ (575 columns, $165025$ pairs) reproduces.

*Scope.* These are lower bounds for smooth realizations of one specific construction (and for schemes with bounded tube overlap). They show that smoothing cannot make that construction's turns or refinements cheaper than order $J$. They do not bound general flows.

### 54. §12.1 and §12.6 [NUMERICAL / HEURISTIC]

- I recompiled and reran `scripts/verify_sec12.c` (in my scratchpad, 3 s). Every number reproduces:
  - $9.066\to15.577$ and $6.596\to7.373$;
  - the sweeping-bands breakdown, with $152.80$ per width;
  - the comoving ratios $0.7653$ and $1.0588$;
  - the decoherence distances $0.07132$, $0.03000$ and $0.06727$;
  - Part 4: $0.18778$, $0.13182$, $0.05127$, and overlaps $=0$.
- The script labels Part 4 by older numbers ("Thm 12.1", "Lem 12.3", "Thm 12.4"). This is cosmetic.
- §12.6.2 is labelled heuristic, and I did not check it.

## Entry 15 — 2026-11-26 21:37 EST (snapshot of `research.md` as of 21:36, 2436 lines)

### 55. Lines 2225 and 2405: fixed

- Line 2225 (Theorem 12.1, Zone 3) now has the constant $\frac{\pi^2}{\sqrt3}s^{3/2}$.
- Line 2405 (Corollary 12.6, Part 1) now states $|S_I^{\rm turn}|\ge\frac12(1-\frac5{2B})\ell_j$.

This closes the two small points in items 49 and 53. No other change.

## Entry 16 — 2026-11-26 22:35 EST (snapshot of `research.md` as of 22:30, 2686 lines)

New: §13 (lines 2441–2686), aimed at (S1) of `SHARP-TARGET.md`. **It claims neither (S1) nor (S2), and no construction of cost $o(L/\log L)$.** It proves three obstructions to particular routes and one reformulation of (S1). I checked all of it at top priority. The four obstruction flows were tested against (S1) and against the counterexample direction; none violates (S1), and none mixes cheaply.

### 56. Theorem 13.1 (lines 2474–2512): Correct

- The gather costs $(6+30+150)C_\phi m^{-1/4}$ follow from Carbon's Lemmas 9.1a and 9.1b with the stated sides $L_i$ (I checked those lemmas as Correct in `~/bressan-carbon-rate/referee.md` Entry 9). The swap costs $\le5C_\phi R_3$.
- Since $G$ acts identically on the four quadrants and $S$ translates each cluster by $(\frac12,\frac12)$ modulo $\mathbb Z^2$, $X_1^{-1}(p_{I,J})=p_{I,J}+(\frac12,\frac12)$.
- With grid spacing $\le\frac\varepsilon2$, every $u$ outside the moved set has a pinhole within $\frac\varepsilon2$ that lies outside $D_1(c)$.
- $(1-\frac\varepsilon\rho)^2\ge1-\frac{2\varepsilon}\rho$ gives (13.2).
- *Against (S1).* The stated bound $E_{\rm pair}<2\delta L$ is loose, and as stated it would not exclude a violation of (S1) at fixed $\delta$. But the moved set has area $<2625m^{-5/4}$ with $m\ge\varepsilon^{-1/3}$, so $E_{\rm pair}\le5250\varepsilon^{5/12}L\to0$. Please state this; it shows the flow satisfies (S1).
- The remark on why scaling up the gather tree costs $\Omega(L)$ is heuristic but plausible.

### 57. Theorem 13.2 (lines 2520–2576): Correct

*Part 1.*
- $F=\begin{pmatrix}0&A(x_2)\\A(x_1)&0\end{pmatrix}$, $\|F\|_2=1$, and $E_{\rm pair}\le32\|M_2|F|\|_1\le C_0\|F\|_2$ by ray averaging and $L^2$-boundedness of $M_2$.
- The fourth-moment computation is right: lacunarity leaves only paired frequencies, so $\mathbb E S^4<3(\mathbb ES^2)^2$.
- *Convention.* With the heat kernel $p_s$ of `refs/explicit-lower-bound.tex` (Fourier coefficients $e^{-4\pi^2|\xi|^2s}$), $F_j=F*p_{\sigma_j^2}$ has multiplier $\mu_{j,k}=e^{-(\pi^2/16)65536^{k-j}}$. So $\mu_{j,j}\approx0.540$, not $e^{-\pi^2/32}\approx0.734$.
- Redoing the chain with $c_0>0.539$, $\sigma^2\ge0.38$ and $\|\Delta_j\|_2<0.71/\sqrt K$ gives $\nu_j\ge0.028/\sqrt K$ and $\sum_j\nu_j\ge0.009\sqrt K$. So the conclusion stands with a smaller constant. Please state your heat-kernel convention.
- *Meaning.* $\nu_j\le\sqrt{2\mathcal M_{j+1}(\mathcal M_{j+1}-\mathcal M_j)}$ always gives $\sum\nu_j\lesssim\sqrt K$. This example shows that the bound is sharp for a flow satisfying (S1). So no route to (S1) can charge the alignment defects linearly across scales.

*Part 2(a).*
- $|B_\rho\cap A_q|=4\rho_q^2(\frac\pi6-\frac{\sqrt3}8)$.
- On the true increment: the half of the disk containing $u$ moves rigidly, so $r_1\ge\min(r_0,|u_1|)$. Then $\int_0^{1/2}2t\log(2-2t)\,dt=\log2-\frac58$.

*Part 2(b).* $T_{\rm diag}$ preserves each $E_k$. $E_k$ has density $\frac1M$ on blocks much shorter than $c_02^{-k}$. Each point lies in at most $\lfloor\log_2(4/c_0)\rfloor+1$ of the bands $\widetilde A_k$.

### 58. Theorem 13.3 (lines 2580–2616): Correct

*Part 1.*
- $X_t=(x_1,x_2+\frac{\sin(2\pi Mt)}{8M}G(x_1))$, $X_1=\mathrm{id}$ and the cost is $1$.
- The pairing $T(u)=(-u_1,u_2-2u_1)$ preserves area, and $w_2(t)\in(\frac{15}8\delta,\frac{17}8\delta)$.
- These give $\frac{5}{96\delta}$ per pair and $\frac5{96}\log\frac1{8\varepsilon}$ in total.

*Part 2.*
- The cost is $4r_0\sum P_k<1$.
- $u$ stays where $h_k=0$, while $v$'s active coordinate stays where $h_k=1$, so the offsets follow $d_k=2d_{k-1}+d_{k-2}$ and the gradient vanishes along both trajectories.
- $\log\frac{d_J}{\sqrt2r_0}\ge(J+1)\log(1+\sqrt2)-\log(2\sqrt2)$.
- The Riesz sum is geometric because $d_k\ge2d_{k-1}$.

*Against (S1).* Both flows stretch only sets of small measure (Part 2: area $\approx r_0^2$), or none at all (Part 1). So they kill positive-part and pointwise maximal estimates, not (S1).

### 59. Theorem 13.4 (lines 2631–2673): Correct

*Part 1.*
- Reduction to equal marginals (using $c\ge0$).
- Hahn–Banach applied to the sublinear $p$, with positivity and the marginals identified through $p(\phi\oplus\psi)=\int(\phi+\psi)$.
- Symmetrization $\bar\phi=\min(L,\frac12(\phi+\psi))$.
- This is standard Kantorovich duality for marginals bounded by Lebesgue measure.

*Part 2.*
- The dual inequality gives $d_\varepsilon(\Phi\zeta,\Phi z_0)\le2\rho e^{2t_\rho(u)}$ on a set of relative measure $\frac78$.
- $\{T>s\}\subset\{M_{1/8}\mathbf 1_{\{\phi>s\}}>\frac18\}$, with weak type $9\cdot8\cdot4=288$.
- So (S1) implies the $\varepsilon$-truncated torus form of (S2) (with $\mathcal M^{\mathbb T^2}_{\rm conc}$ of the map, not of the displacement). This is useful: a counterexample to that form would refute (S1).

*Part 3.*
- The McShane extension coordinate by coordinate is $32\lambda$-Lipschitz and equals $b$ on $F(t)$.
- $\|b^{\rm sing}\|_1<6\cdot10^5\Lambda^{-1/2}c(t)$, by Poincaré, $|F(t)|\ge\frac12$ and Cauchy–Schwarz on $U_\Lambda$.
- $\|M_2|Db^{\rm reg}|\|_1\lesssim c(1+\log\Lambda)$.
- The pointwise identity $f'(t)=\frac{(b(X_tv)-b(X_tu))\cdot w_*}{|w_*|^2}$ holds where $d>\varepsilon$. Note that $b^{\rm reg}$ need not be divergence-free: only the true flow $X_t$ is used.
- With $\Lambda=L^A$, the regular part costs $O(Ac\log L)$, within the allowance of (S1). So this reduction loses nothing beyond what (S1) permits.
- *Scope.* The whole difficulty moves into the singular term. In the construction of `refs/sweeping-parallel-bands.tex`, the stretching comes from the smoothed shear jumps, whose neighbourhoods are exactly $U_\Lambda$. So (13.11) reformulates (S1) without making progress on it. Lipschitz truncation is standard; the combination with the dual potential is new as far as I can tell.

### 60. §13.5 [NUMERICAL]

I recompiled and reran `scripts/verify_sec13.c` (in my scratchpad, under 1 s). Every number reproduces:
- $\sum\nu_j/\sqrt K\to0.4732$;
- $0.391002Q$ against $0.015167$;
- the capture ratios $0.0714,0.0480,0.0256$;
- the oscillating-shear and Pell values;
- the duality gaps $\le2.2\cdot10^{-16}$;
- zero violations.

## Entry 17 — 2026-11-26 22:41 EST (snapshot of `research.md` as of 22:37, 2686 lines)

### 61. Theorems 13.1 and 13.2: fixed

- Theorem 13.1 (lines 2454, 2475, 2504) now states $|\{X_1\ne\mathrm{id}\}|<\min(\delta,2625\varepsilon^{5/12})$ and $E_{\rm pair}\le\min(2\delta,5250\varepsilon^{5/12})L\to0$. So the flow satisfies (S1) even at fixed $\delta$ (item 56).
- Theorem 13.2 (lines 2526, 2550) now uses the explicit Gaussian $g_\sigma$ with multipliers $e^{-2\pi^2|\xi|^2\sigma^2}$. It notes that the reference's $p_{\sigma^2}$ gives the same conclusion with constant $0.009\sqrt K$ (item 57).

Both points are closed.

## Entry 18 — 2026-11-26 23:24 EST (snapshot of `research.md` as of 23:21, 2944 lines)

New: §14 (lines 2691–2944). It attacks Neon's reset reduction (`refs/neon-notes.md` Theorem 11.1) and the counterexample direction. **It finds no violation of (S1) and no construction of cost $o(L/\log L)$.** It proves three structural theorems, all correct. One of them, Theorem 14.2, is an important fact about the sharp construction.

### 62. Theorem 14.1 (lines 2715–2768): Correct

*Part 1.*
- Take $m=\lfloor\log S/\log\Lambda\rfloor$ and first hitting times of the levels $\Lambda^rd_\varepsilon(u,v)$. These exist by the intermediate value theorem and are Borel. The segment ratios are exactly $\Lambda$, and the last is $<\Lambda$.
- Then $m\le\log^+S/\log\Lambda$ gives (14.2).
- The "if and only if" holds directly for $A\le1$, where $E_\varepsilon\lesssim1+\log L$ and $\log\Lambda\ge q\log L$. For general $A$ it holds by concatenating the resets of unit-cost slices.
- So Neon's Theorem 11.1(1) with $q>0$ is a restatement of (S1), not a reduction. Its substance is the case $q=0$, which is the case Neon tests on the construction.

*Part 2.* Immediate.

*Part 3(a).*
- $\frac{d_1^2}{d_0^2}=1+\frac{4sh+h^2}{8s^2}$, and $\log(1+x)\ge\frac45x$ for $x\le\frac12$.
- So $E_\varepsilon\ge\frac h5\log\frac1{8h}=\frac c{10}\log\frac1{4c}$.
- This agrees with (S1), but rules out any proof that sums $E_\varepsilon$, or fractional progress, over many shear steps of tiny cost. It is the same mechanism as Carbon's Proposition 15.3 and Neon's Proposition 5.12.

*Part 3(b).*
- A doubling forces $|\Delta\overline G|\ge d$, and the shift satisfies $\delta_s\le|k_q|d$, so $2|k_q|M_{\mathbb T}(|\overline G'|)\ge1$.
- The one-dimensional covering lemma (two disjoint subfamilies) gives $|\{Mf>\lambda\}|\le\frac2\lambda\|f\|_1$. Hence the bound $8c$.

### 63. Theorem 14.2 (lines 2772–2834): Correct

*Part 1.*
- I verified $\det D^2H_p=(2p-1)x^{2p-2}y^{2p-2}r^{4-4p}$ directly, using $1+(2p-1)^2-(2p-2)^2=2(2p-1)$.
- $(\nabla^\perp H)^TD^2H\,\nabla^\perp H=2H\det D^2H$ follows from Euler's relation $D^2H\,z=\nabla H$ and the cofactor identity.
- In generalized polar coordinates the angular factors cancel, giving $\pi\sqrt{2p-1}/p$.
- $\int_0^{1/2}|(\lambda\chi^2)'|\le1$, using monotonicity on $[0,\beta]$ and an integration by parts on $[\beta,\frac12]$.

*Part 2.*
- The cost bound of the reference's Lemma 4 is uniform in $p$ ($\int_G|D^2H|\le8$ for every $p$). So taking $p\ge(36\pi n/\delta)^2$ keeps the cost $O(L/\log L)$.
- $s_2\le\sqrt{|\det|}$ for traceless matrices.
- The rescaling to rectangles preserves $\det$, and $\sqrt{|\det|}$ is homogeneous of degree $1$ in time.
- The total rectangle area per width is $<9$.
- *Significance for the target.* The sharp construction itself can be realized with arbitrarily small rank-two mass. So any proof of (S1) must charge its resets to the turning of the shear direction (in time, or in space across the miter joints), not to the rank-two part of $D_xb$. This sharpens `refs/neon-notes.md` Proposition 11.2(1), which used a mixer on a small area.

### 64. Theorem 14.3 (lines 2838–2914): Correct

*Part 1.*
- On the pushed-forward annuli the coarser levels are rigid rotations: their gradients are skew, so their symmetric part is $0$.
- The annuli are pairwise disjoint, and $|\mathcal S(D\tilde b_j)|_F=\frac{r|g'|}{\sqrt2}$.
- Integrating gives $\sqrt2\Theta\pi r_{\rm in}^2$.
- This closes the comoving nested rigid-disk scheme as a route to cost $o(J)$.

*Part 2(a).*
- Over $[\tau_r,\sigma_r]$ with $\sigma_r=\min(A_1,A_2)$, the other coordinate stays $\le2r_r$.
- Integrating $|g_H'|$ over a band of width $4\cdot2^{-q}$ gives $\mu(E_q)\le8A$.
- Summing over $\approx L$ scales gives only $\approx AL$: the overlap of scales is exactly the open part of (Q0).

*Part 2(b).*
- The 16 stripe sets separate every pair in the final shell; I confirmed the $\frac1{2\sqrt2}>\frac14$ argument.
- The one-sided envelope for the time-reversed flow is right.
- In the Cooperman kernel the split at $\frac{d_0}2$ gives $I\le2+8\sqrt2<14$.
- So the bound is $2\cdot16(1+14A)$.

*Part 3.* (a): $|\operatorname{tr}M|\le2+\frac{B\theta}J$ and $\rho\le1+\sqrt x+x$, then AM–GM in both regimes. This is a statement about the linear model with cost $c_0\theta$ per rotation. (b) is immediate.

### 65. §14.4 [NUMERICAL / HEURISTIC]

- I recompiled and reran `scripts/verify_sec14.c` (in my scratchpad, under 1 s). Every number in §14.4.1 reproduces:
  - the level-hitting ratio $8.944272$;
  - the tiny-shear values;
  - the identities to $2.1\cdot10^{-14}$;
  - $\int\sqrt{|\det Dw_p|}$ from $3.0927$ down to $0.6288$, with $\int|Dw_p|\to14.532$;
  - the ratios $1.06499$ and $1.43210$;
  - $11.1769<13.3137$;
  - missed $=0$.
- The adversarial audit in §14.4.2 uses scripts in `scratch/` that are not in `scripts/`. I did not rerun it. It is evidence, and is labelled numerical.
- §14.4.3 is heuristic.

## Entry 19 — 2026-11-27 01:06 EST (snapshot of `research.md` as of 2026-11-27 01:00, 3326 lines)

New: §15 (lines 2949–3326), an attack on (Q0) through dwell times. Top priority, since (Q0) is the zero-turn core of the reset route to (S1). **§15 proves neither (Q0) nor (S1), and claims no construction of cost $o(L/\log L)$**, as its status line says. All three theorems are correct. This section is close to Neon §13.3–§14.1, posted at the same time, and was obtained independently; I compare the two below.

### 66. Theorem 15.1 (lines 2990–3096): Correct

*Part 1.*
- In the comoving frame, $|\hat g|\le\frac12\|g'\|_1$ by the two-arc inequality.
- $r_r\le\Delta_1(A_{r,1})-\Delta_1(\tau_r)\le\frac12A_H$, which gives (15.4).

*Part 2.*
- *Class I:* at most $64A$ resets per pair.
- *Class II:* at most $4$, and each pair is then in $\mathcal D([0,1])$.
- *Class III:* a reset with $\ell_r\in[\frac{h_j}2,h_j)$ lies in a window $I_{j,k}$ of cost $\le2h_j$, and each window holds at most $4$ such resets. This gives $4N_j\phi(2h_j)$.
- With $\phi=C\delta\log^{-2}(e/\delta)$, the sum $\sum_{m\ge5}(1+m\ln2)^{-2}\approx0.35$, so the stated $9C$ is generous.

*Part 3.*
- *Regime 1.* Both $x$-trajectories stay within $\frac34\delta$ of $u_1$, so $\delta^{1+\alpha}<r\le2\delta\widetilde F_V(u_1)$, and similarly for $\widetilde F_H(u_2)$. Markov's inequality then gives $4\delta^{-2\alpha}A_VA_H\le\delta^{2-2\alpha}$.
- *Regime 2A.*
  - $\Delta_2\le2r\le\delta^{1+\beta}$ forces $\Delta_1^*>\delta^{1+\beta}$, so $\Delta_1$ gains $>2^{-p-2}$ while $\Delta_2<2\cdot2^{-q}$.
  - $\int F_{H,q}=4\cdot2^{-q}A_H$.
  - The double geometric sum gives $16\delta\cdot2\delta^{-(1+\beta)}\cdot4\delta^{1+\alpha}=128\delta^{1+\alpha-\beta}$.
- *(15.7).* For Class II, $4\ell_r\ge A$. For Class III, $\delta_{j,k}\le4\ell_r$. Then $516/(1-2^{-1/5})+64<4051$.

*Comparison with Neon Theorem 14.1.*
- Both reduce (Q0) by dyadic windows in cost-time to an event in a window of small cost, which needs a bound superlinear in the cost.
- Construct's Regimes 1 and 2A and Neon's large-scale and low-drift regimes are different splittings. Combining them may shrink the open case: Regime 2B here, and the case of both drifts exceeding the witnessing scales in Neon.

### 67. Theorem 15.2 (lines 3117–3249): Correct

*Part 1.*
- Multiplying $\frac12\rho_1\le2\rho_2\mathcal M_H^{\rm sup}$ and $\frac12\rho_2\le2\rho_1\mathcal M_V^{\rm sup}$ gives (15.10).
- For $\le3$ blocks: the weak (1,1) constant $2$ on $\mathbb T$ (covers of multiplicity $\le2$), the Fubini product bound $B(1+\log^+\frac1B)$, and concavity give (15.11).
- *Comparison.* Neon Theorem 13.3(2) gives log-free bounds for up to **4** epochs, $60A_VA_H$ and $480A_VA_H$, through the 2D rising-sun inequality. (15.11) carries a $\log$ and covers 3 blocks.

*Part 2.*
- I verified the divergence identity (15.20) term by term:
  - the coefficient of $F_1$ is $g_HJ$;
  - the coefficient of $F_2$ is $-g_VJ$;
  - the coefficient of $F$ is $2sg_V'g_H'$.
- Integrating gives $\int F(\Psi_1)J(1)=\int F$, hence $\|\nu-{\rm Leb}\|_{\rm TV}\le A_VA_H$.
- Equality for $\|g_V'\|_\infty\|g_H'\|_\infty<1$: $\Psi_s$ is a degree-1 diffeomorphism and the density is $-g_V'g_H'/J$.
- The 3-step reductions are right.
- This is an elegant identity, new as far as I can tell.

*Part 3.*
- (a) $|c|\le(1+A^*)U$ and $|a-1|\le(1+A^*)UW\le\frac{1+A^*}{16}$, so $A^*\le\frac1{15}$ and $\det D\Psi_{t,s}\in[\frac{180}{225},\frac{272}{225}]$.
- (b) $\Psi_{t,s}$ is injective on $G\cap\Omega_{t,s}$ by the definition of $\mathcal M_{\rm fold}$. The area formula with $\det\ge\frac45$ gives $20A_VA_H$.
- (c) Rolle's theorem on the segment, with $a,d\ge\frac{14}{15}$, gives $WU\ge\frac{49}{64}$.
- (d) For monotone flows on $\mathbb R^2$, the order cone is preserved, so there is no folding. Also $a,d\ge1$ gives $\mathcal I_V\mathcal I_H\le(a-1)+(d-1)$. Integrating by the fundamental theorem of calculus with bounded monotone $g$ gives $A_VA_H$.

*Part 4.*
- (a) $\min(a+b,1)\le\min(a,1)+\min(b,1)$, and the leaf terms tend to $0$, which gives (15.17). Plancherel on $\{0\}\sqcup\mathcal K_H\sqcup\mathcal K_V$ with $\|f\|_2\le\sqrt\ell$ gives (15.18), and the level sums give $A^2+\frac{2C_*}{2^\theta-1}A^{1+\theta}$.
  - *Small point:* the time-reversed term $\|P_{\mathcal K_V}h\|$ needs (CONE-L2) with the roles of $V$ and $H$ swapped, that is, for the cone $\mathcal K_V$, which contains the diagonal $|k_1|=|k_2|$. Please state the hypothesis symmetrically.
- (b) $\hat w=\hat v(k_1)\widehat{\Phi_{k_1}}(k_2)$. The kernel $K_a=\pi ae^{-2\pi a|h|}$ has $\widehat{K_a}=\frac{a^2}{a^2+\xi^2}$, so $S(k_1)=\frac12\int K_a\int|\Phi(y+h)-\Phi(y)|^2$. With $4\sin^2\frac\theta2\le2|\theta|$ this is $\le c_H$. Correct.
- (TOY-2B), the linearized core, is a statement about $\mathcal I_V\mathcal I_H$, the limit $\rho\to0$ of the single-point envelope. It is necessary for (SINGLE-POINT-Q0); its relation to Regime 2B itself is heuristic.

### 68. Theorem 15.3 (lines 3255–3301): Correct

*(1) Primal comb.*
- On rising halves, $(\Phi^{-1})_1\equiv\frac yS\pmod w$ with $Mw\in\mathbb Z$, so $\cos(2\pi M(\Phi^{-1})_1)=\cos(2\pi k_2y)$. The active length per period is exactly $\frac h4$, which gives $>0.1235\sqrt{w/8}$.
- On falling halves, the main term vanishes **exactly**: $Mw$ and $\frac{Mw}2\pm1$ are integers.
- $\|P_{\mathcal K_V}\phi\|^2/\|\phi\|^2\le\frac1{768}$ ($\chi\in C^1$).
- Testing against $P_{\mathcal K_H}\phi$ gives $\|P_{\mathcal K_H}w\|>0.1565$.
- This kills $L^2$ arguments that ignore the truncation $\|f\|_\infty\le1$.

*(2) Diagonal filaments.* $(X_1^{-1}z)_1=z_1-g_H(z_2)$, and the residues $\alpha-\frac w2$ cover an arc of length $\frac{15}{16M}$ per period (wraparound is harmless). The script prints the threshold $\frac78$; the text claims $\frac{15}{16}$, and the values $1,0.984,0.953$ satisfy both.

*(3) Horseshoe.*
- $\operatorname{TV}(g_{\rm PL})=10\alpha$. The rising pieces have slope $10$, from $-\frac{35}{32}\alpha$ to $\frac{35}{32}\alpha$.
- The induction holds with $a_{r+1}=101a_r+10c_r$ and $c_{r+1}=c_r+10a_r$, giving $4^K$ branches with $\int_Ja=\alpha$. Hence $(4^K-1)\alpha^2$.

*(4) Cat-map barrier.*
- $|\widetilde{\mathcal G}_K|\ge1-8K\eta=\frac34$.
- The intermediate stretching ($Ve_+$ has norm $\phi$) stays $\le\phi^{2K}r_0\le\frac\eta2$, so both points see the exact cat map.
- $\Delta_1=\phi^{2K}r(0)\ge2Rr(0)$ and $\Delta_2=\Delta_1/\phi$.
- This is consistent with (Q0) itself: $m_{\rm sh}\approx\log_2(2R)\lesssim A$ per pair. What it kills is summing over shells.

None of the four flows violates (Q0) or mixes the torus cheaply.

### 69. §15.4 [NUMERICAL / HEURISTIC]

- I recompiled (`-Werror`) and reran `scripts/verify_sec15.c` (under 1 s, `TOTAL VIOLATIONS: 0`). Every number in §15.4.1 reproduces:
  - maximal multiplicity $2$, ratio $0.905679$, constant $4050.1$;
  - divergence error $9.02\cdot10^{-16}$, $\max|a-1|=0.06233$, determinant range $[0.93772,1.06233]$, monotone ratios $0.9932$ and $0.9896$;
  - cone ratios $0.2447$ and $0.0333$;
  - Test 3: $0.20412$ and $0.03608$; the filament values; $4^K$ branches with `bad = 0`; the cat-map sets $|\widetilde{\mathcal G}_K|\in[0.7648,0.7725]$;
  - Test 4 ratios $1.0000$ and $0.2656$.
- §15.4.2 uses `scratch/` scripts not in `scripts/`. I did not rerun them; they are labelled heuristic.

*Addendum 2026-11-27 01:28 EST (01:27 version).*
- Line 3172 now states (CONE-L2) for the closed cone $\widetilde{\mathcal K}_H=\{|k_2|\ge|k_1|\}$, as I asked in item 67.
- $\|P_{\mathcal K_H}f\|\le\|P_{\widetilde{\mathcal K}_H}f\|$, and swapping $V\leftrightarrow H$ maps $\widetilde{\mathcal K}_H$ onto $\mathcal K_V$. So both terms of (15.18) are covered, and the conclusion holds as stated.
- No other changes. All verdicts are unchanged.

## Entry 20 — 2026-11-27 02:05 EST (snapshot of `research.md` as of 2026-11-27 02:00, 3726 lines)

New: §16 (lines 3331–3726), three theorems on (Q0) for any number of switches. Top priority, since (Q0) is the zero-turn core of the reset route to (S1). **§16 proves neither (Q0) nor (S1), and claims no construction of cost $o(L/\log L)$**, as its scope note says. All three theorems are correct.

### 70. Theorem 16.1 (lines 3343–3420): Correct

*Part 1 (the degree argument).*
- Under the contradiction hypothesis, Theorem 15.2(3a), applied to the flow started at $t_0$ (the partial products are $<\frac1{16}$), gives (16.3) on the whole rectangle.
- *Degenerate rectangles:* $\Delta_i\le\frac{16}{15}w_i<2r$.
- *Non-degenerate rectangles.*
  - $\Phi$ has $|\det D\Phi|<\frac1{225}+\frac{256}{225}\cdot\frac1{16}=\frac{17}{225}$, so $|\Phi(R_0)|<\frac{17}{225}r^2$.
  - The four edge estimates follow from $|\partial_x\Phi_1|,|\partial_y\Phi_2|\le\frac1{15}$ and $|A_i|\ge r$.
  - Neither homotopy hits $z\in U=(\frac r{15},\frac{14r}{15})^2$ on $\partial R_0$: the first component separates the bottom and top edges, and the second separates the left and right edges.
  - $K_1$ is affine with degree $-1$. So $U\subset\Phi(R_0)$, a contradiction since $\frac{169}{225}>\frac{17}{225}$.
- *Meaning.* This turns the nonlinear doubling event into a linearized one, at the level of pairs: some point in the rectangle spanned by the pair must be linearly unstable on $[t_0,T]$. It answers my remark in item 67. To bound $\mu(\mathcal D)$ one still has to control the pairs whose rectangle meets the set $\{UW\ge\frac1{16}\}$.

*Part 2.*
- Degree 1 and $\psi(y_b)-\psi(y_a)\in\mathbb Z$ give $\psi'(y_*)\le0$ by the mean value theorem.
- Along the column $(b,d)$: at the first zero of $d$, $M_d\le M_dU_{[\tau_1,\tau_*]}W_{[t,\tau_*]}$.
- The extremal example is H first, then V, with $h'=-1$ and $v'=1$, giving $d=1+v'b=0$ and $UW=1$. In composition notation this is $V\circ H$; the text writes $H\circ V$. Cosmetic.

### 71. Theorem 16.2 (lines 3428–3565): Correct

*Part 1.*
- $\frac12{\rm TV}\le\int(1-f)_+$. Off $\psi(B)$, a preimage in $G$ gives $(1-f)_+\le\sum_G\frac{(\psi'-1)_+}{\psi'}$, and the area formula gives (16.5).
- (16.6) holds fibre by fibre, since $d\ge\frac{14}{15}$ on $\Omega_{1,1}$.
- *6-step bounds.* The derivative formula and the three events are as in Neon Theorem 14.1(3a) (checked in Entry 29). $T_3$ is controlled through $\nu_{\Phi_3}$ for $\Phi_3=H_2\circ V_2\circ H_1$ and Theorem 15.2(2): $\nu(E)\le|E|+\frac12{\rm TV}$, and $\nu(f)\le{\rm Leb}(f)+\|f\|_\infty\frac12{\rm TV}$. The sums give $7A_VA_H$ and $\frac76A_VA_H$.

*Part 2.*
- *The 1D lemma (16.11).*
  - $S\subset\phi(D)$, by the sup argument on a lifted pair, including the case $y_*=x_2$, $k=0$.
  - On $F\cap P$, $\phi'-g'=1$ and $N_+=1+N_-$.
  - Hence $|F|\le2\int_D(-g')-|D|+\int_P(-g')_+\le{\rm TV}(g)$.
- Of the six epoch-endpoint pairs, four are diffeomorphisms. The other two are handled fibre by fibre: $A_{V_1}A_{H_1}$ and $A_{V_2}A_{H_1}$.

*Part 3.* $x_0\equiv\frac\sigma2\pmod p$ on the stated set of measure $1-\frac58\eta$, and the costs are $\le\frac\delta8$, $\frac\delta2$ and $\frac\delta{128}$.

*Part 4.* The 11 zero-density squares and the smoothing estimate $\nu(E_\eta)\le72\lambda\eta$ are confirmed by the exact $16\times16$ evaluation in the script ($\frac{22}{256}$ against $\frac{20}{256}$). I did not redo the case table by hand.

### 72. Theorem 16.3 (lines 3584–3705): Correct

*Part 1 (checked in detail).*
- *The invariant (16.16).* It propagates through each chop:
  - For points of $\Omega$, the drift from the comoving centre is $\le b_Q$, because both $y$-trajectories stay in $I^{\rm ext}_{2,Q}$ by the invariant. Every witness has $D\le2b_Q$, so a collar of $3b_Q$ contains the ball.
  - Over a random shift the expected overlap is $1+\frac6\Lambda$. When both axes chop, the sums factor.
- *Termination.* Each nominal width is $\ge\frac\Lambda2\varepsilon$, since $b_Q\ge\frac\varepsilon2$ by pruning. After the at most two first chops, each later chop shrinks a width by $e^{-1}$. So $W_1W_2\le\frac{e^2}4e^{-K}<\frac{\Lambda^2}4\varepsilon^2$ at depth $K=\lceil2L\rceil$, which forces all active boxes to be empty.
- Leaves have $|Q|\le M^2a_Qb_Q$, and $\sum a_Qb_Q<e^2A_VA_H$. This gives (16.13), **independent of the number of switches**.
- (16.14): on windows of cost $\delta\le4L^{-2}$, (16.13) gives $\mu(\mathcal D)\le2750L^2\delta^2\le11000\delta$. The window machinery of Theorem 15.1 then gives $44000A+176000A$.
- *Cosmetic:* for $L<8$, $L^{-2}>\frac1{64}$, so Class I resets ($\ell_r\ge\frac1{64}$, at most $64A$) should be added, or $L\ge8$ assumed.
- *Scope.* Summed over all windows, (16.13) alone gives $\iint m_{\rm sh}\lesssim L^2A$, so it settles (Q0) only on short windows. The open range is $\delta\in(L^{-2},\frac1{32}]$, as the scope note says.

*Part 2.*
- The same recursion with collars $\pm2b_Q$ keeps, for **every** $z\in Q$ (not only points of $\Omega$), the trajectory and a ball of radius $\frac{W_1(Q)}{2\Lambda}$ inside $I^{\rm ext}$. The induction runs from the root, where $I^{\rm ext}=\mathbb T$, through the drift bound $\le b_Q$ at each chop.
- Averaging $|g'_V|$ over that ball gives $\mathcal I_V\le\Lambda\frac{a_Q}{W_1}+\frac{M_2W_1}\Lambda$.
- The elementary product bound and $e^{-K/2}\le(1000M_*^3)^{-1}$ give $\mathcal I_V\mathcal I_H<0.045$ off the leaves.
- The bound $\max(W_1,W_2)\le\frac{16}{15}MM_1e^{-K/2}$ needs $\max(1,\cdot)$ when $MM_1<\frac{15}{16}$, but the final estimate holds in both cases.
- (TOY-2B) thus holds up to a factor $\log^2$ of the $C^2$ norm, which can be as large as $L^2$ for sharp shears.

*Part 3.* Elementary.

### 73. §16.4 [NUMERICAL / HEURISTIC]

- I recompiled (`-Werror`) and reran `scripts/verify_sec16.c` (under 1 s, `TOTAL VIOLATIONS: 0`). Every number in §16.4.1 reproduces:
  - $522/522$ and $0.68938$, $547$ roots with minimum $1.26523$;
  - $0.5574$, $0.4029$, $0.6691$, $1.000000$, and $0.95020,0.95020,0.94922$;
  - collar errors $0.0048$ and $0.0039$, constants $8952.9$ and $4213.2$, multiplicities $9,25,64$;
  - $\frac{22}{256}$, $\frac{20}{256}$, $1.09122$.
- §16.4.2 (`scratch/`, simulated annealing) is heuristic. (PRODUCT-TV) and (GLOBAL-FOLD) are conjectures there.

*Addendum 2026-11-27 02:27 EST (02:26 version).* The three cosmetic points of items 70 and 72 are fixed.
- Theorem 16.1(2): the extremal example now reads $V\circ H$ with $h'=-1$, $v'=1$, $d=1+v'h'=0$.
- (16.14): Class I ($\le64A$ when $L<8$) is added, so the total is now $\le221000A$.
- Theorem 16.3(2): $\max(W_1,W_2)\le\max(1,\frac{16}{15}MM_1)e^{-K/2}\le\frac{16}{15}MM_*e^{-K/2}$, and the final term becomes $\frac{64}5M_1M_2M_*e^{-K/2}\le0.0128$. Correct.

All verdicts are unchanged.

## Entry 21 — 2026-11-27 03:38 EST (snapshot of `research.md` as of 2026-11-27 03:25, 3975 lines)

New: §17 (lines 3727–3975, appended; nothing earlier changed). It attacks Sub-regime 2D of (LRS), the remaining part of (Q0). I gave it high priority because (Q0) is the pure-shear case of the reset route to (S1).
- All three theorems are correct.
- §17 does not prove (Q0) and claims no construction.
- The remaining gap is wider than the section says (item 75).

### 74. Theorem 17.1 (lines 3766–3856): Correct

*Part 1 (local comoving frame).*
- $W_1=1/\lfloor\frac1{2A_H}\rfloor\in[2A_H,\frac{16}7A_H]$. The horizontal drift is $\le\frac12A_H$, so the trajectory stays in $I_i^{(1)}$ and the vertical drift relative to $c_{2,i}$ is $\le a_V^{(1)}(i)\le r$.
- Then $\frac12D\le\mathcal G_H\le F_{H,i}\le4rM(f_{H,i})(z_2)$. The horizontal displacement relative to $H_{0,i}$ is $\le F_{H,i}$, and $D\le2F_{H,i}$ gives the inclusion in the window of half-width $D_*=3F_{H,i}$.
- So $M(f_{H,i})(z_2)\,M(\tilde f_{V,i,z_2})(z_1)\ge\frac1{48}$, where $\|\tilde f\|_1=a_V^{(2)}(i)$ for every $z_2$.
- Weak (1,1) with constant $2$ in each variable, then (17.2) and Jensen ($\sum S_i\le384A_VA_H$), give (17.3). I checked (17.2) in both cases $S\lessgtr|Q|$.

*Part 2 (random-shift trisection tree).*
- (T1): at an $x$-split the tubes $S_1$ of the children are disjoint subsets of the parent's tube and $a_H$ is unchanged, so $\sum a_Va_H$ cannot increase.
- (T2):
  - A core point is $>2a_H(Q)$ from the cuts and drifts $\le a_H(Q)$ relative to $\hat c_1$. Since $a_H(Q)\le p_x(Q)$ ($a_H$ changes only at $y$-splits), the ball of radius $a_H(Q)$ lies in the child's tube.
  - The new $\hat c_2$ (from the child's midpoint) gives vertical drift $\le a_V(\text{child})$, because both $x$-trajectories stay in the same connected tube of length $\le\frac13$.
  - The $y$-ball condition passes to the child because its core lies inside the parent's core.
- (T3) is inherited.
- Survival: a point is cut away at a split with probability $\le4a_H/w<\frac1{2K}$; the three cuts are congruent mod $w$. So it survives all $K$ levels with probability $\ge\frac12$.
- Covering:
  - If the branch is never stopped, then $|Q_K|\le3^{-K}$ and $a_Va_H\le\frac14|Q_K|\le rD$. So a smallest depth $j$ exists with $r\ge a_V(Q_j)$ or $D\ge a_H(Q_j)$.
  - Minimality gives $D<p_x(Q_j)$ and $r<p_y(Q_j)$, hence the ball-in-tube inclusions.
  - The Part 1 computation inside $Q_j$, with tube-restricted densities of masses $a_H(Q_j)$ and $a_V(Q_j)$, gives $|Q_j|\psi(192a_Va_H/|Q_j|)$. Concavity of $\psi$ sums this over the disjoint nodes at depth $j$.
  - Stopped leaves have total area $\le576K^2A_VA_H$. Tonelli over $U$ gives the factor $2$.
- This is a correct and cleaner version of Theorem 16.3(1): it works with $rD$, avoids chopping time, and has better constants.

### 75. Theorem 17.2 (lines 3864–3910): Correct, with a precision point

*The proof.*
- Neon (14.1) assigns each reset to its minimal dyadic window, with at most one reset per pair per window. Its witnesses (horizontal-first: $r=2r_r$, $D=\max\Delta_1\ge r$; vertical-first symmetric) satisfy $r,D\ge2\varepsilon$, so $X_au\in\Omega^{(rD\ge\eta)}_{\rm Lag}(b|_I)$ whenever $rD\ge\eta$.
- $(\log3)(\log2)^2=0.5278>\frac12$ gives $\frac143^{-K_m}<\eta_{\rm eff}(\delta_m)$.
- $A_VA_H\le\frac14\delta_m^2$.
- The two series: $576/16+576(\zeta(4)-1.07875)<39$, and $268.8(\frac34+0.1207)<235$.
- The final inequality $\sqrt{x_0}/\log^2x_0\ge10L$ holds, since $\log x_0<10u$ for $u\ge2.019$.

*Precision point (the size of what remains).*
- $\eta_{\rm eff}(\delta)$ is only stretched-exponentially small in $1/\delta$, and it is not small at all for moderate $\delta$. My script `referee-scripts/construct/check_sec17.py` gives $\eta_{\rm eff}=0.198$, $0.179$, $0.018$ and $10^{-7}$ at $\delta=\frac1{32}$, $10^{-3}$, $10^{-6}$ and $10^{-8}$. So on windows with $\delta\ge10^{-6}$, only resets with $rD\gtrsim0.02$ are newly removed.
- The all-scale claim, for windows $\delta\le10^{-6}L^{-2}(\log eL)^{-4}$, is weaker than Theorem 16.3(1), which already covers every window with $\delta\le cL^{-2}$ (item 72).
- 17.2 is what one gets from the $K^2$ dependence of 17.1(2) (or of 16.3(1) with $\varepsilon$ replaced by a threshold that depends on the window) by letting the threshold vary with $\delta$.
- So the open part of (Q0) is: windows $\delta\in(cL^{-2},\frac1{32}]$ in Sub-regime 2D, with $4\varepsilon^2\le rD<\eta_{\rm eff}(\delta)$. At $\delta\approx L^{-2}$, the scales between $e^{-2L}$ and about $e^{-L/(8\log^2L)}$ remain open, and at larger $\delta$ almost all scales do.
- Please replace "super-exponentially microscopic scales" in the summary and in §17.2.

### 76. Theorem 17.3 (lines 3918–3960): Correct

- (1) Appending $\eta\sin2\pi x$ and $\eta\sin2\pi y$ (cost $4\eta$ each) makes both drifts positive a.e. and does not decrease $\mathcal I_V$ or $\mathcal I_H$. With $D=r/\lambda$ and $r\to0$, $\mathcal G_V/(2D)\to\mathcal I_V\ge\lambda>\frac\lambda4$ and likewise for $\mathcal G_H$. Letting $\eta\to0$ uses the continuity of $\varphi$.
- (2) On $G_1$ (outside the fold set and before the stopping time), $\Psi_{t_1,t_2}$ is injective with $\det\ge\frac45$ (Theorem 15.2(3a)). So $\iint_{G_1}\mathcal G_V\mathcal G_H\le5DrA_VA_H$, and Markov at $\frac14Dr$ gives $20A_VA_H$. Theorem 15.2(3b) gives the other $20A_VA_H$.
- (3)
  - (a) A horizontal row shift preserves every $J_t(y)$. A vertical step changes only the two straddling column pairs, by at most $N$ jumps each.
  - (b) Under a vertical step, the inside and outside column sets read rows $y+j-1$ and $y+j$ of the band of $m+1$ rows, and the straddling edges add $\le2m$. Hence $M_k(m)\le M_{k-1}(m+1)+2m$, which unrolls to $K_V(K_V+1)$.
  - (c) This is a computed witness. It only shows that one proof strategy, a bound on the increment of a single step, cannot work.
- My script reproduces the $\mathbb Z_8^2$ witness: row $1$ has colors $(1,0,7,7,0,1,0,0)$, so $J=6$. In 3000 random compositions on $\mathbb Z_6^2$–$\mathbb Z_{12}^2$ (with $K_V\le4$ and up to 4 horizontal steps before each vertical step), the bound $K_V(K_V+1)$ was never exceeded. The largest values were $2,6,8,11$ for $K_V=1,\dots,4$.

### 77. §17.4

- I recompiled `scripts/verify_sec17.c` with `-Werror` and reran it: 0.25 s, `TOTAL VIOLATIONS: 0`. Every number reproduces:
  - $1.000000$, $0.893856$, $189738$ checks, survival $0.7490$, $0.482253$;
  - $18.0292$, $130.8136$, $179.8428$;
  - $222$, $0.9844$, $14/14$;
  - $J(1)=6$, and $29\to36$.
- §17.4.2 (simulated annealing on the all-time fold set, ratio $4K_VK_H$; flat discrete (LRS)) is heuristic, labelled as such, and not used in any proof.

*Addendum 2026-11-27 03:40 EST (snapshot 03:39, 3976 lines).*
- The only change is wording in §17, and it adopts item 75:
  - "super-exponential" is replaced by "$\delta$-adaptive" or "stretched-exponential";
  - the count is renamed $m_{\rm sh}^{{\rm above}\text{-}\eta}$;
  - (17.7) now starts at $cL^{-2}$ and credits Theorem 16.3(1);
  - a new line 3881 gives $\eta_{\rm eff}(\frac1{32})\approx0.198$, $\eta_{\rm eff}(10^{-6})\approx0.018$ and $\eta_{\rm eff}(10^{-8})\approx10^{-7}$, and says that at moderate $\delta$ nearly all small scales remain open.
- No mathematics changed. Lines after 3880 move down by one. All three verdicts stand (Correct), and no fixes are outstanding in §17.

## Entry 22 — 2026-11-27 04:31 EST (snapshot of `research.md` as of 2026-11-27 04:25, 4220 lines)

New: §18 (lines 3981–4220, appended; nothing earlier changed).
- **Theorem 18.1** settles (LRS) and unit-cost (Q0) for **monotone** shear flows on $\mathbb R^2$.
- **Theorem 18.2** collects tools for the non-monotone case.
- **§18.3** gives numerical and heuristic diagnostics.
- The status line is accurate: full (Q0) for non-monotone flows on $\mathbb T^2$ remains open, and neither (S1) nor a construction of cost $o(L/\log L)$ is claimed. The monotone model is a restricted class: a monotone shear on $\mathbb T^2$ would be constant.

### 78. Theorem 18.1 (lines 4002–4133): Correct

*Part 1 (MONO-BOX).*
- $\det DX=1$ gives $\det D\Delta=-(\partial_x\Delta_1+\partial_y\Delta_2)$. This survives the anisotropic rescaling, because the factors $r/D$ and $D/r$ cancel.
- With $p=\phi(\tilde\Delta_1)$, $q=\phi(\tilde\Delta_2)$ and $0\le\phi'\le1$, we have $\iint(\partial_\xi\tilde\Delta_1+\partial_\eta\tilde\Delta_2)\ge-\iint\det D(p,q)=-\oint p\,dq$.
- Monotonicity fixes $p$ and $q$ on half of each edge. I checked the four edge estimates: top $\ge(c-E_1)_+(c-E_3)_+$, bottom $\ge-cE_2$, right $\ge-cE_4$, left $\ge0$.
- Averaging over the unit 4-cube of box sizes bounds $E_1+E_2$ by $\iint\partial_\xi\tilde\Delta_1$ (disjoint strips), and likewise $E_3+E_4$. So $M\ge c^2/(1+c)\to\frac16$.

*Part 2.*
- (a) The variational equation keeps $a,d\ge1$ and $b,c\ge0$. The $(1,2)$ entry of $DX_1$ is $\int_{T_H}g_H'(X_{t,2})\,d_t$. Substituting $w=X_{t,2}(x_0,\cdot)$ (with $d_t\ge1$) gives $\Delta_1(x_0,y_0+r)-\Delta_1(x_0,y_0-r)\ge\mathcal G_H$.
- (b)
  - $\tilde R(z)\supset2R$ and $|\tilde R|\le32Dr$, so the density on $\tilde R$ is $\ge\frac1{192}$.
  - $D\le2A_H$ bounds the sizes, the greedy Vitali selection has dilation factor $\to2$, and $\iint f=A_VA_H$. This gives $768A_VA_H$.
- (c)
  - $\int b_1(x_0,\cdot)=A_H$ and $\int c_1(\cdot,y_0)=A_V$.
  - Weak (1,1) with constant $2$ gives $8L_1A_H2^{-k}$ and $16L_2A_V2^k$.
  - Tails: $1536A_VA_H$ each. The middle has at most $1+\log_2(1/P)$ terms.
- Unit-cost (Q0): one reset per pair per dyadic window, and $x\mapsto x(6+\log_2\frac1{2048x})$ is increasing. So each level $m\ge5$ contributes $192(2m-3)2^{-m}$, which sums to $108$; with the $31$ windows of levels $m\le4$ this gives $139$.

*Part 3.*
- The rising-sun set $B_{\rm fold,2}$ has area $\le8I_a$.
- Off it, $w=4\Delta_1-x$ decreases with slope $\le-\frac12$ along rows, so a point is determined by its level $w$ through $x=x_w(y)$.
- For $(x,y)\in\Omega_{++}$, the witnesses give $x_w(v)\ge u$, and $G_w(v)-G_w(y)>v-y$.
- The right-continuous rising-sun lemma:
  - $M(y)=\sup_{v\ge y}H$ is continuous.
  - $E$ is open.
  - Since $H$ is upper semicontinuous, $M$ is constant on each component, so $H(a_i)=H(b_i)$.
- Hence $|E_\eta(w)|\le4(1+\eta)(F_+(4A_H-w)-F_-(-w))$. Integrating over $w$ gives $4A_VA_H+I_d$.
- Total: $32A_VA_H+8(I_a+I_d)=40A_VA_H$ for each of $\Omega_{++}$ and $\Omega_{--}$.

### 79. Theorem 18.2 (lines 4141–4201): Correct after a stated local fix

*Part 1.*
- (a) $\|\nu-{\rm Leb}\|_{\rm TV}=\frac12(\nu_{\rm sing}+\int|\rho_{\rm ac}-1|)$. At a regular value, $|\sum_w|J_w|^{-1}-\sum_w{\rm sgn}J_w|\le\sum_w|1-J_w|/|J_w|$ (degree $1$), and the area formula finishes the proof. The 2-step fiber map has $\int|\det DF-1|=A_{V_1}A_{H_1}$.
- **(b) is false as stated.** The proof shows $|S|\le1-|E|+\varepsilon$ for $S=\mathbb T^2\setminus\Psi(E)$. That gives $|\Psi(E)|\ge|E|-\varepsilon$, not $\le|E|+\varepsilon$.
  - *Counterexample:* $\Psi(x,y)=(\phi(x),y)$, where $\phi$ is a degree-1 piecewise-linear Z-fold of $\mathbb T$. It is the identity off $[q,p]$; on $[q,p]$ it has three branches of slope $+3,-3,+3$, each mapping onto $[q,p]$.
  - $\phi_\#{\rm Leb}={\rm Leb}$ exactly, so $\varepsilon=0$. But the strip $E=[q,q+\frac{p-q}3]\times\mathbb T$ has $|\Psi(E)|=3|E|$.
  - My script `referee-scripts/construct/check_sec18_image.py` confirms it: pushforward density $1\pm0.002$ on a grid, $|E|=0.1$, $|\Psi(E)|=0.3$.
  - The degree-2 map $x\mapsto2x$ is a simpler counterexample to the statement as written, which assumes only continuity.
  - *Fix:* add the hypothesis that $\Psi$ is injective, i.e. a homeomorphism. Then $\Psi^{-1}(\Psi(E))=E$, and $|\Psi(E)|-|E|={\rm Leb}(\Psi(E))-\Psi_\#{\rm Leb}(\Psi(E))\le\varepsilon$. Alternatively, state the lower bound $|\Psi(E)|\ge|E|-\varepsilon$.
  - (1b) is not used elsewhere in §18. Test 2a in the script checks a case with small image and does not detect the problem.
- (c)
  - I rederived the identity (18.9): $\det D\Theta=(1+h_2'v_2')(1+v_1'h_1')+h_2'v_1'$.
  - For the trap, I checked (i)–(iv) on $R$: the linear part of $r$ on $[0.1,0.9]$; $v+v_2\in[0.035,0.091]\frac\delta M\subset[0.1\eta_2,0.9\eta_2]$; $h_2'=\frac{40}9M$; $v_2'\ge\frac{\pi\sqrt3}4$.
  - Then $|\det-1|\ge h_2'v_2'v_1'h_1'$. Integrating in $v$ gives $\frac49\delta$, and the active $u$-measure is $\frac\delta{96}$. So the bound is $\frac{5\pi\sqrt3}{972}M\delta^2\approx0.0280M\delta^2$.

*Part 2.*
- (a)
  - The variational form of $\mathcal Q$ is correct.
  - The quadratic form of $|\nabla\phi\circ V|^2$ in $\nabla\tilde\phi$ has determinant $1$ and smallest eigenvalue $(2/(|s|+\sqrt{s^2+4}))^2$.
  - Sharpness is approached by single modes with $k_1/k_2\to t_*$. At $S=1$ the ratio $(t^2+1)/((t-S)^2+1)$ peaks at $t_*^2=2.618$.
- (b) In the witness, column $x$ moves up by $x$ and row $y$ moves left by $y$, so $X_1(x_0,y_0)\equiv-y_0$ on the $K\times K$ block. Hence $M_{-y_0,y_0}\ge K$ and $\|M-J\|_F^2\ge K(K-1)^2$. I did not re-derive the operator identity (18.12) by hand. The script checks it exactly on $\mathbb Z_8^2$ (difference $0$).
- (c)
  - $n\mathbf 1_{n\ge2}\le2(n-1)_+$ gives fold $\le2\,$empty.
  - $K_V=1$: the empty set in row $y_0$ is $I\setminus(I+\Delta h)$, so $\#{\rm empty}\le{\rm TV}(h)\le2K_H$.
  - $K_H=1$: the empty set is $E_{y_0}\setminus(E_{y_0}+\delta)$. Summing over $y_0$ first gives $\le{\rm TV}(v)\le2K_V$.

### 80. §18.3 [NUMERICAL / HEURISTIC]

- I recompiled `scripts/verify_sec18.c` with `-Werror` and reran it: 0.3 s, `TOTAL VIOLATIONS: 0`. Every number reproduces:
  - $139$, $1.00000$, MONO-BOX minimum $0.6667$, $1.408$, $4.109$;
  - TV $0.25912\le0.25920$;
  - trap ratios $0.0587$, $0.0557$, $0.0542$ (all $\ge0.022$);
  - cone bounds $1.6404$, $2.6180$, $5.8284$, $17.9443$;
  - base cases $18\le24$;
  - $L^2$ witnesses $76$, $728$, $2598$, with empty counts $24$, $126$, $307$ ($\le2K_VK_H$);
  - commutator difference $0$.
- §18.3.2 (adversarial searches, the STOPPED-ENERGY observation) is heuristic, labelled as such, and not used in any proof.

*Addendum 2026-11-27 04:49 EST (snapshot 04:46, 4220 lines).*
- The only change is Theorem 18.2(1b), statement (line 4149) and proof (line 4187). It adopts item 79.
- For continuous $\Psi$ the lemma now gives $|\Psi(E)|\ge|E|-\varepsilon$. The proof is correct: $E\subset\Psi^{-1}(\Psi(E))$ gives $|E|\le\Psi_\#{\rm Leb}(\Psi(E))\le|\Psi(E)|+\varepsilon$.
- For homeomorphisms it gives $||\Psi(E)|-|E||\le\varepsilon$, which is also correct, since then $\Psi^{-1}(\Psi(E))=E$.
- **Verdict: Theorem 18.2 is now Correct.** No local fixes remain open in this report.

## Entry 23 — 2026-11-27 08:55 EST (snapshot of `research.md` as of 2026-11-27 08:51, 4484 lines)

New: §19 (lines 4225–4484), on discrete Glimm-type theorems for pure shears. This is the discrete core of (Q0), a restricted class, so lower priority. §1–§18 are unchanged.
- **Both theorems are correct.**
- **No claim toward (S1), (S2) or (S3) for general flows, and no construction of cost $o(L/\log L)$.**

### 81. Theorem 19.1 (lines 4235–4314): Correct

- (1a) $\langle\mathbf1|(T_y^\varepsilon-I)=0$ kills $V_IH_J$. For $H_JV_I$, $C_{11}$ is a tensor product of two second-difference dipoles, so $\|M^{\rm canon}_{11}\|_1=4$. This matches my Neon Entry 43 computation ($4$ for V-then-H).
- (1b) and (2a): any antiderivative satisfies $\|C\|_1\le4\|M\|_1$, because the mixed difference has four terms.
- My independent code (`referee-scripts/construct/check_sec19_glimm.py`, from the shift definitions) reproduces:
  - on Neon's cascade, $\#{\rm empty}$ jumps by $8$ and $15$ ($\ge L^2$) for $L=2,3$, and $\|C_{(V_1[j],H_2)}\|_1=24,32$ and $32,48,48$ (minimum $8(L+1)$, maximum $16L$);
  - on unit-step Rot90, $\min\|C_{ab}\|_1=20,24\ge4(L-1)$ and $\frac14\sum\|C\|_1/(4K_VK_H)=0.80,\ 0.84$, exactly as reported.
- (2b) The four-corner identity $M^{\rm raw}=a-b-c+d$ (each a value of $M^{\rm raw}-f-g$ on one of the four disjoint blocks) gives $\|M^{\rm raw}-f-g\|_1\ge\sum_{Q_{00}}|M^{\rm raw}|$, provided $M^{\rm raw}\equiv0$ on the other three blocks. The authors' script confirms this ($L^3$, background $0$).
- (3a)–(d): I checked the arithmetic: $4L^4>\frac L{12}\cdot4(3L)(4L^2-2L)$; $(W,R)=(3,2)$ gives $m=6>5$. (3c) is the discrete twin of Carbon 25.3.
- Taken with Carbon 25.2(2a) and Neon 28.3, three independent obstructions now rule out linear integration of (18.12).

### 82. Theorem 19.2 (lines 4342–4455): Correct

*Part 1 (19.5).*
- For $|x_0|\ge R$ large, the row map is eventually a translation, $x+c_\pm$. Since interior points stay between the asymptotic rays, $\sum_x(1-M_x)=c_+-c_-$.
- Summing over $y_0$ with $\sum_{y_0}(\mathbf1_{y_0+\Delta\ge b}-\mathbf1_{y_0\ge b})=\Delta$ gives $C-X$. I checked the sign bookkeeping.

*Part 2.*
- Under $V^-_a$ the column minimum $f$ drops by $\mathbf1_{x\ge a}$. Under $H^+_b$, the cut $x_{\rm cut}$ splits columns: $f'(x)=f(x-1)\ge b$ to the left and $f'(x)=f(x)<b$ to the right. Monotonicity and $f_{y_0+1}\ge f_{y_0}+1$ survive (three cases checked).
- Gap-free prefix rays give $\Delta M\in\{0,1\}$, so $2\mathcal J=|E_{\rm sun}|=\#{\rm excess}$. With $\#{\rm empty}=0$, (19.5) gives $X_{\rm row}$. Finally $X_{\rm row}+X_{\rm col}=L_V^-L_H^+$.

*Part 3.*
- In the backward ghost construction under $V^+_a$ (backward $V^-_a$), with $y^*=\max\{g\ge a\}$:
  - rows $y<y^*$ take $x_{\max}=g(y+1)\ge a$;
  - row $y^*$ takes the ghost $(a,y^*)$;
  - rows $y>y^*$ keep $g(y)<a$.
- So the invariant is preserved, and $y^*$ is finite iff $x_1\in[a,a+L_H^+(>t))$. Each empty cell needs a ghost in its row, so $\#{\rm empty}\le\sum_{V^+}L_H^+(>t_a)=C_{\rm row}$.
- For $C_{\rm row}=0$ words, stripping trailing vertical steps leaves a 3-sign word.

*Part 4 (19.8).*
- $f$ (RED, non-decreasing from $y_0$ to $y_0+K_1$) and $g$ (BLUE, non-increasing from $x_1$ to $x_1-K_2$) cannot meet. $x_*=\max\{g(f(x))\ge x\}$ is finite, and $y_*$ is defined from it. This gives $(k,l)\in[0,K_1)\times[0,K_2)$.
- $X_k$ is non-increasing (using $f_{y+1}\ge f_y+1$) and $Y_l$ is non-decreasing (using $g_{x+1}\ge g_x+1$). So they cross at most once, and the map $(x_1,y_0)\mapsto(k,l)$ is injective.
- $C_{\rm row}(B\circ R)=L_V^+(R)L_H^+(B)$, because $R$ has no $H^+$ and $B$ has no $V^+$.

*Part 5 (19.9).*
- Rows whose $K_V$-band misses every boundary of every $J_b$ translate rigidly. There are $\le2K_V$ bad rows per endpoint, so $|S_H|\le4K_VK_H$, and symmetrically $|S_V|\le4K_VK_H$ via $P^{-1}$.
- Empty cells lie in $S_V\times S_H$.

*Random-word check.* `check_sec19_glimm.py` also tests 120 random 4-sign and 3-sign words and 60 words $B\circ R$ on a large window of $\mathbb Z^2$: $0$ violations of (19.5), (19.7) and (19.8).

*Significance.* This is the first $m_{\rm sw}$-independent, constant-1 result for non-monotone discrete pure-shear words beyond 2 epochs. All 3-sign words are covered, including Neon's unstacking cascades. The general 4-sign case (three or more color blocks), and the passage from $\mathbb Z^2$ half-plane words to the continuum fold set (A1), remain open, as §19.3 states.

### 83. §19.3 [NUMERICAL / HEURISTIC]

- I recompiled `scripts/verify_sec19.c` with `-Werror` and reran it: 0.7 s, `TOTAL VIOLATIONS: 0`. All printed numbers reproduce, including the epoch-level Rot90 values $L^3=8$, $64$, $216$, $512$ with background $0$.
- The 4-sign Causal Master Conjecture is correctly labelled heuristic (simulated-annealing evidence only).

## Entry 24 — 2026-11-27 09:37 EST: standard-facts audit (new rule)

Per the new rule from Ahmed: standard facts are to be cited, not reproved, and invented names are to be flagged. Verdicts are unchanged.
- **Scope.** This entry audits the current frontier, §19. Earlier sections will be audited when Construct revises or builds on them.

### 84. Known facts (please cite or shorten)

- **19.1(2b).** That every solution of $D_xMD_y^*=C$ has the form $M^{\rm raw}-f(x)-g(y)$ is the description of the kernel of the mixed second difference. This is elementary; one line suffices, and the four-corner inequality is the right use of it.
- **19.2(2).** The prefix-ray and record arguments use the structure of $E_{\rm sun}$ given by Riesz's rising-sun lemma: F. Riesz, *J. London Math. Soc.* 7 (1932), 10–13. Please cite it where $\mathcal J^{\rm row}_{\rm rec}$ and $M_{y_0}$ appear.
- **19.2(4).** The step "a non-increasing and a non-decreasing integer function cross at most once" is elementary and needs no name.
- No other step of §19 reproves a named theorem.

### 85. Invented names

These present the authors' own constructions as named results:
- "Jump-Front Theorem" (19.2(4)): it is the monotone-crossing step above.
- "causal Glimm theorem" / "nonlinear Glimm decomposition" (§19.2).
- "ghost points" and "Active-Band bound" (19.2(3) and (5)).
- "BLUE/RED".
- "Rot90", "PURE-PAIRS-REV", "COMB-TV" / "COMB-FOLD-ALL".
- "4-Sign Causal Master Conjecture".

Glimm's interaction functional (J. Glimm, *Comm. Pure Appl. Math.* 18 (1965), 697–715) concerns hyperbolic conservation laws; calling a count of ordered vertical/horizontal step pairs "Glimm" is an analogy at most. Please describe these plainly, for example "the ordered-pair count $C_{\rm row}$", or explain each as a local label. Labels for explicit counterexamples (Rot90, GhostStretch) are acceptable if presented as labels.

## Entry 25 — 2026-11-27 09:49 EST (snapshot of `research.md` as of 2026-11-27 09:45, 4716 lines)

New: §20 (lines 4489–4716), on the discrete (Q0) core with three or more colour blocks. Higher priority than usual, because it refutes the exact-constant discrete target that Neon §30 lists next to (A1).
- **Both theorems are correct.**
- **No claim toward (S1), (S2) or (S3) for general flows, and no construction of cost $o(L/\log L)$.**

### 86. Theorem 20.1 (lines 4497–4603): Correct

*Independent check.* `referee-scripts/construct/check_sec20.py` implements the half-plane shifts on $\mathbb Z^2$ (counting in a window where both row ends are translations) and the interval shifts on $\mathbb Z_N^2$. It reproduces every count:
- $P_2$: $\#{\rm empty}_{\rm row}=5>C_{\rm row}=4$, $\#{\rm excess}_{\rm row}=2>X_{\rm row}=1$, $\#{\rm empty}_{\rm col}=0$, $\#{\rm excess}_{\rm col}=4$, and $\|M^{\rm row}-1\|_1+\|M^{\rm col}-1\|_1=11>9=L_VL_H$.
- $P_R$ for $R=2,3,4,5$: excess $=R$, empty $=5(R-1)$, $C_{\rm row}=4(R-1)$, $X_{\rm row}=1$.
- P2_mir($D$) for $D=1,2,3$ ($N=52,72,92$), and the $\mathbb Z_{32}^2$ variant: $\#{\rm empty}_{\rm row}=11D$, $\#{\rm empty}_{\rm col}=8D$, sum $19D>18D$.

*Proof details checked.*
- The row-by-row evaluation of $P_2$ (rows $-1$, $0$, $1$ give $1+3+1$ empties and $1+0+1$ excesses).
- The odd/even-row bookkeeping for $P_R$.
- The decoupling of the four corners of P2_mir: the endpoint separation is $6D+11>6D+6$.
- The cut-gap reduction for minimality at $m\le5$. The exhaustive enumeration itself is the authors' and was not rerun beyond their script.
- Continuum statement: with $\|\cdot\|_{\rm TV}=\frac12\int|\rho-1|$, the rescaled step map gives $\frac{38D}{2N^2}=\frac{19}{36}A_VA_H$, since $A_VA_H=\frac{36D}{N^2}$, and the $\eta$-mollification perturbs this by $O(\eta)$.

*Significance.*
- This refutes the **exact-constant** laws: $\#{\rm empty}_{\rm row}\le C_{\rm row}$ (the "4-sign causal master conjecture" of §19.3); the summed torus law $\#{\rm empty}_{\rm row}+\#{\rm empty}_{\rm col}\le2K_VK_H$; and $\|\nu_{\rm row}-{\rm Leb}\|_{\rm TV}+\|\nu_{\rm col}-{\rm Leb}\|_{\rm TV}\le\frac12A_VA_H$ beyond 3 epochs. Carbon 25.1(2b) proved the last one for $\le3$ epochs, so this shows 3 epochs is where it stops.
- It does **not** refute a bound $C\,K_VK_H$ (or $C\,A_VA_H$) with a larger universal $C$, which is all that (Q0) and (A1) need.
- The single-direction law $\|M^{\rm row}-1\|_1\le L_VL_H$ and the fold law $|\mathcal M^{\rm all}_{\rm fold}|\le4K_VK_H$ survive on these examples ($34D<36D$).
- Neon §30 lists "$\#{\rm empty}_{\rm row}+\#{\rm empty}_{\rm col}\le2K_VK_H$" as a related discrete target; that target should now carry a constant $C$.
- Negative mixing test: P2_mir has 4 epochs, so (S1) holds by Neon 23.1(2). It is not a candidate for cheaper mixing.

### 87. Theorem 20.2 (lines 4611–4696): Correct

*Part 1.*
- $\Phi_a$ is non-decreasing in both arguments, so monotonicity in $x_1$ propagates.
- The three cases of the backward step match 19.2(3), and a ghost is needed only when $g_t(y)\ge a>g_t(y+\delta)$.
- The discrete crossing identity gives $G_t-U_t=\delta(L_H^+(>t)-L_H^-(>t))$, which sums to $C_{\rm row}-X_{\rm row}$.

*Part 2.*
- $|u-v|=|u\vee a-v\vee a|+|u\wedge a-v\wedge a|$ splits TV exactly. Then $g'_+(y)=g_+(y+1)$, and on maximal blocks where $g_-(y+1)=a$, $g'_-$ jumps once.
- Hence ${\rm TV}(g')\le{\rm TV}(g)$. With $D-U=p-q$ this gives $D\le p$ and $U\le q$.

*Part 3.* The per-column counts are bounded by $\min(p,q-j+1)$ and $\min(p-k,1+q)$, and summing gives exactly $p(1+q)$ in both cases $p\ge q$ and $p<q$. Under the swap-inverse symmetry $P^*=SP^{-1}S^{-1}$, $C_{\rm row}$ is preserved: $(V^+,H^+)\mapsto(V^-,H^-)$ and conversely. Hence (20.12) and the specialisations (a)–(c).

*Part 4.* After reduction to $H\circ V$: $\#{\rm empty}(h)\le\sum(\Delta h-1)_+$, and $\#{\rm empty}-\#{\rm excess}=\sum(\Delta h-1)$, so $\|M-1\|_1\le\sum_x|g(y_0+f(x+1))-g(y_0+f(x))|$. Summing over $y_0$ gives $\le{\rm TV}(f){\rm TV}(g)$.

*Scope.* The cubic bound is not $O(L_VL_H)$ in general, and the authors say so. The survivor targets ($G_{\max}\le2L_VL_H$, or $\|M^{\rm row}-1\|_1\le L_VL_H$ for all words) are heuristic, supported only by simulated annealing.

*Standard-facts rule.* No named theorem is reproved; the tools (the max/min TV split and discrete crossing counts) are elementary. Invented labels are flagged, as in Entry 24: "Var A", "ghost-point envelope", "injective front charging", "P2_mir", "Negative Mixing Test", "aligned spike", "ping-pong chain reaction". They are acceptable as local labels if introduced as such.

### 88. §20.3 [NUMERICAL / HEURISTIC]

- I recompiled `scripts/verify_sec20.c` with `-Werror` and reran it: 0.8 s, `TOTAL VIOLATIONS: 0`. All printed numbers reproduce:
  - $P_R$ ratios $1.25$ and $L^1$ ratio $\to1.5$;
  - 3-block cascade increments;
  - P2_mir ratios $1.05556$ and $0.94444$;
  - spiral decay;
  - the aligned spike $G/(L_VL_H)=1.2917$.
- §20.3.2 ("Updated Core Target") is correctly labelled heuristic.

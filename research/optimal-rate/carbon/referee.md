# Referee report on `research.md` (Gemini 4 Carbon, sharp lower bound)

Independent referee, same rules as in `~/bressan-neon-cp/REFEREE-BRIEF.md`. Line numbers refer to `research.md` as it stood when each entry was written; the snapshot time is given in each entry. Test scripts are in `~/bressan-neon-cp/referee-scripts/`. Verdicts: **Correct**; **Correct after a stated local fix**; **Has a gap**; **False**. Claimed lower bounds for general smooth flows are checked first.

Background results used without a new check:
- Theorem 2.1 of `refs/discrete-model-notes.md` (§2.2), and Corollary 3.1 with the torus-distance fix; checked in `refs/discrete-model-referee.md`.
- The results of `refs/neon-notes.md` that I checked in `~/bressan-neon-cp/referee.md`. In particular, Theorem 2.5 there, the bound in $\log^*$, is correct. Theorems 3.1, 3.3 and 3.5 (including the Case A and Case B estimates you cite), and Corollary 3.4, are also correct.
- `refs/neon-notes.md` is the 13:24 version. Later Neon results (its §5) are in `~/bressan-neon-cp/research.md` and are refereed there.

## Status table

Updated 2026-11-27 10:02 EST, against `research.md` as of 2026-11-27 10:31 (3819 lines; the 10:31 edits change no line numbers). §27 rows use the 09:59 numbering (at 10:01 one line was added at 3743, so later lines shift by +1); earlier rows unchanged. §26 rows use the 08:56 numbering; §24–§25 rows use the 08:14 numbering (unchanged); §23 rows use the 05:54 numbering (unchanged); §22 rows use the 04:45 numbering (unchanged); §21 rows use the 04:03 numbering (unchanged); §20 rows use the 02:51 numbering; §19 rows use the 02:19 numbering (unchanged); §18 rows use the 01:31 numbering (unchanged); §17 rows use the 23:58 numbering (unchanged). §16 rows use the 21:45 numbering. §15 rows use the 20:53 numbering; lines up to 1700 are unchanged from 20:09 except line 1623. Line numbers: §§1–3.1 unchanged; Proposition 3.3 is at line 418, Theorem 3.4 at line 428; §7 rows use the current numbering (Theorem 7.2 at line 774, Proposition 7.5 at line 895); Theorem 8.1 is at line 965; §9 rows use the 17:49 numbering (unchanged at 18:19), §10 rows the 18:19 numbering (unchanged at 18:36), §11 rows the 18:36 numbering (unchanged at 19:08), §12 rows the 19:08 numbering (unchanged at 19:59), §13 rows the 19:59 numbering (unchanged at 20:09), §14 rows the 20:09 numbering. No lower bound for general flows has been claimed. Theorem 9.1 shows that the route through $\eta^*$ (Theorem 7.2) is empty.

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
| Proposition 1.1 (lines 28–45) | **Correct** | A divergence-free trigonometric polynomial is a finite sum of shears, and Fejér means do not increase the cost. Elementary; it is the same observation as Proposition 3.2 of the Neon notes in another form. |
| Theorem 1.2 (lines 57–124) | **Correct** | Every constant checked: $\|\widehat{K^{(1)}}\|_\infty\le2\pi$ via $F'(u)=I_2(u)/u$, the local bound $16\|\widehat K\|_\infty$, and $18\sqrt2<26$. It concerns only the flow of the mollified field $b*\phi_R$, on scales $[\varepsilon,R]$. |
| Proposition 1.3 (lines 132–151) | **Correct** | An elementary reduction to the constant $\Lambda^*(\varepsilon)$ of stretching per unit cost. The $L^1$ analogue of Proposition 3.4 of `refs/discrete-model-notes.md`. |
| Lemma 2.1 (lines 173–187) | **Correct** | One-sided covering, overlap $\le2$, weak type $(1,1)$ with constant $2$. |
| **Lemma 2.2** (lines 189–226) | **Correct** | Every case checked. Numerically, the ratio of the left side to the pointwise bound is at most $0.60$ over five vortex profiles. The bound $45c_0(1+\log^+\frac1{c_0})$ does not depend on the radius. New as far as I can tell. |
| Lemma 2.3 (lines 228–251) | **Correct** | $\operatorname{cost}\ge\frac\pi2\lambda^2\int r^2|\Theta'|$ via the $(1,2)$ entry, plus the reduction to Lemma 2.2. |
| Lemma 2.4 (lines 253–267) | **Correct** | One shear, controlled by a one-dimensional maximal function of $|k||DG|$. The constants do not depend on $k$. |
| Theorem 2.4 (lines 275–287) | **Correct** | Lemmas 2.2–2.3 replace Step 3 of Theorem 3.3 of the Neon notes. Each vortex is charged its radius squared plus its cost, and needs no Lipschitz charge. |
| **Theorem 2.5** (lines 289–316) | **Correct** | Telescoping and Jensen give $\frac\kappa{16}L\le48A(1+\log(1+N/A))$. So $N\le L$ steps of parallel circular vortices (any radii) and rational shears cost $\ge c_\kappa L$. New as far as I can tell. |
| Theorem 3.1 (lines 349–397) | **Correct** | Every case of $I_R(\rho)$ checked, with constants $\frac\pi4$, $36\pi$, $44\pi$ and $\frac{4\pi(\rho-R)_+}R$. The extra term $4\pi\int(\rho-R)\,d\sigma$ charges small-radius vortices. |
| Corollary 3.2 (lines 399–406) | **Correct** | Probably close in substance to `mixing-by-moving-vortices` (listed in `refs/earlier-attempts.md`), which I cannot compare in detail. |
| Proposition 3.3 (lines 417–425) | **Correct** | A standard decomposition with affine approximations of the stream function on a grid. |
| Theorem 3.4 (lines 428–455) | **Correct** | The Fourier coefficients of a radial bump do not vanish at $(1,r)$, and pieces of small support have small $L^1$ norm. The heading now restricts it to one scale and a fixed number of shears (Entry 2, item 14); fixed. |
| Lemma 4.1 (lines 485–529) | **Correct** | The same proof as Lemma 2.2, with $\|Pe^{-\theta J}P^{-1}\|\le1+2\lambda^2|\theta|$ and the weight $\lambda^2\rho^2|\Theta'|$. The pure-cost bound $120c_0(1+\log^+\frac1{c_0})$ does not depend on the aspect ratio. |
| **Lemma 4.2** (lines 531–580) | **Correct** | The $SL_2$ normalization gives $B_R\subset\widetilde K\subset B_{4R}$. Gauge rotations are $17$-Lipschitz. The cost bound uses the cancellation $2\alpha_2I_1-\beta_1I_2$ with $2\alpha_1-\beta_1\ge\frac18$. Constants checked. It covers the smooth rectangle turns of `refs/sweeping-parallel-bands.tex` Lemma 4. |
| Theorem 4.3 (lines 584–594) | **Correct** | As Theorem 2.5, with Lemma 4.1. Its scope is now stated as elliptic vortices with smooth radial profile, comparable to the obstruction vortices; fixed (Entry 3). |
| Theorem 4.4 (lines 596–600) | **Correct** | Lemma 4.2 supplies Step 3. So compositions of the actual smooth turn flows of the construction and $m$-phase shears cost $\ge c\,L/\log L$. |
| Theorem 5.1 (lines 612–655) | **Correct** | The section bound $\le\frac2{\pi m}$ and the factor $\frac4\pi$ in (5.2) are fixed (Entry 3). The step for $G_1$ uses HSSS Theorem 1.1 in $h^1$. A unit-cost shear changes the Bianchini semi-norm by $O(\log L)$. New as far as I can tell. |
| Proposition 6.1 (lines 686–709) | **Correct** | The stretching for a flow with $\sup|D_xb|\le M_\infty$ is at most $7200c_0(1+\log(1+M_\infty/c_0))$, by a truncated maximal function and Jensen. Known in substance (the maximal-function method of Crippa–De Lellis). The case $\varepsilon=0$ now uses Fatou's lemma; fixed. |
| Corollary 6.2 (lines 711–719) | **Correct** | Steps with bounded gradient, in particular the mollified obstruction vortices for every $\sigma$, can be interleaved in Theorem 4.3 at a factor $1+\log M_*$. |
| Theorem 7.1 (lines 745–772) | **Correct** | Pair stretching $\le7200a(2+\log^+\frac1{3600a})$ with $a=\|D\widehat X_1-I\|_{L^1}$. Static and known in substance (maximal function in $W^{1,1}$). Not controlled by the cost. |
| Theorem 7.2 (lines 774–831) | **Correct (conditional reduction)** | Now in layer-cake form: $\Lambda^*(\varepsilon)\le9+2\int_1^L\eta^*(e^x)dx$. Proved necessary condition: $\int\eta^*(\Lambda)\,d\Lambda/\Lambda=\infty$. A bound $M\gtrsim L/\log L$ would follow from $\eta^*\le C/\log\Lambda$, which is the borderline decay. Theorem 9.1 now shows $\eta^*\equiv1$, so no decay holds and (7.3) gives nothing (Entries 7 and 9). |
| Proposition 7.3 (lines 833–846) | **Correct** | Reduction to the unit-cost Bianchini increment $\Gamma^*$; elementary. |
| Proposition 7.4 (lines 852–889) | **Correct** | A weak bound for the outer-supremum maximal function along trajectories, with factor $K_\varepsilon$; and the count of Jacobian resets, $\int m\le2\operatorname{cost}$. Elementary. |
| Proposition 7.5 (lines 895–919) | **Correct** | A shear of cost $2\varepsilon$ stretches pairs by $\gtrsim\operatorname{cost}\cdot L$, so Lemma 2.4 is sharp. The citation now reads $48$; fixed. |
| Theorem 8.1 (lines 965–1002) | **Correct (conditional reduction)** | (8.2): $\Lambda^*(\varepsilon)\le8+2\int_1^L\eta^*_{\rm conc}(e^x)dx$, with the $\frac78$-concentration radius in place of the mean oscillation, so thin sets no longer count. (8.3) holds at one radius and threshold $1$ only. (8.4)–(8.5): one disk with a small Lagrangian budget and two separated sets of relative measure $\ge\frac1{32}$. No decay of $\eta^*_{\rm conc}$ is proved. |
| Theorem 9.1 with Lemmas 9.1a–b (lines 1033–1096) | **Correct** | Gather tiny disks with traveling dipoles, swap the two gathered blobs, ungather: cost $<\delta$, $D\ne0$ on area $<\delta$, and $\mathcal M_{\rm osc}>\Lambda$ on area $>1-\delta$. Hence $\eta^*\equiv1$, and the reduction (7.3) is empty. New. |
| Theorem 9.2 (lines 1104–1129) | **Correct** | The sweeping-bands construction restricted to one column of width $1/B$ costs $O(1)$. Iterating (8.1) gives $\eta^*_{\rm conc}(\Lambda)\gtrsim\frac{\log\log\Lambda}{\log\Lambda}$, so (8.2) alone can give at most $M\gtrsim L/(\log L)^2$. New. |
| Theorem 9.3 (lines 1137–1182) | **Correct** | (1) Rank-one rigidity on $\mathbb T^2$: the periodic case of Hartman–Nirenberg; please cite. (2) The $L^1$ mass of the smaller singular value tends to $0$ on thin annular vortices and on the rounded-square turns as $p\to\infty$. So the construction can be realized with this mass $<\delta$. |
| Proposition 9.4 (lines 1186–1192) | **Correct** | A sharp shear plus a strain that preserves vertical lines: $\|D\widehat X_1-I\|_{L^1}\le4e^{2M}(M+A_{\rm sh})$, hence $|E^{\rm conc}_\Lambda|=O(1/\Lambda)$. Elementary. |
| §8 headings (lines 946, 952, 981) | **Fixed** | "Threshold-one" and "witness" replace the overstated wording (Entry 9, item 36). |
| Theorem 10.1 (lines 1239–1269) | **Correct** | In a disk where $\mathcal R_{\rm conc}>\Lambda\rho$: either $g_{\rm Lag}\ge\log(\Lambda/8)$ on $\frac1{64}$ of the disk (giving $O(1/\log\Lambda)$ decay on the low-budget disk), or every level set of $g_{\rm Lag}$ in a band cuts the disk with length $\ge\rho/3500$. A dichotomy; the cutting case does occur (Neon's Proposition 7.2). |
| Theorem 10.2 (lines 1277–1311) | **Correct** | If the displacement takes two values off a union of $k$ strips, then $\mathcal I_{\rm conc}\le\log13+(12k+1)WL+4k\Delta_0$. This gives $\mathcal I_{\rm conc}\le C(1+\log L)$ on four benchmark classes, including $\|D\widehat X_1-I\|_1\le3\operatorname{cost}$ for steady circular vortices. Open in general. |
| Revisions at lines 927, 1151–1155 | **Fixed** | Hartman–Nirenberg cited; the constant in 9.3(2a) sharpened; §7.4 item 1 updated (Entry 10, item 42). |
| Theorem 11.1 (lines 1353–1371) | **Correct** | $\omega_*$ controls the single-radius concentration tail; it is unaffected by the dipole flows; and $\omega_*(R)\gtrsim\frac{\log\log R}{\log R}$ (the same result as Neon's Proposition 7.5(2), now cross-cited at line 1360). Varying the thresholds does not beat $\sqrt{L/\log L}$. |
| Theorem 11.2 (lines 1379–1402) | **Correct** | A sweep-map bound for $|\Omega_{R,h}|$ via level sets of a smoothed $g_{\rm Lag}$. A cost-$\frac12$ fine comb has $\Omega_{R,h}=\emptyset$, but the level-set term is $\ge4$, so this bound alone cannot prove decay of $\omega_*$. |
| Proposition 11.3 (lines 1410–1431) | **Correct** | (11.4): $|\Omega_{R,h}|\le32\operatorname{cost}^2/(R|h|)^2$, which settles shifts $|h|\gtrsim R^{-1}\sqrt{\log R/\log\log R}$ at unit cost. (11.5): disjoint doubling intervals absorb any $L^p$ ($p>1$) part of $|D_xb|$; the singular part $E$ is not controlled. |
| Lemma 12.1 (lines 1460–1482) | **Correct** | Averaging over a $r\times\eta_0r$ bridge rectangle: a shear-aligned velocity difference is controlled by a kernel of norm $\frac{81}{32}\eta_0r$, and the rest by a kernel of norm $<5r$. |
| Theorem 12.2 (lines 1490–1529) | **Correct (conditional reduction)** | On the doubling intervals, every contribution is bounded without dependence on $K_*$ or $\sigma^{-2}$ except the misaligned near-rank-one term $\mathcal I^{\rm mis}_{\rm r1}$. The Part 2 constants are fixed ($10^{21}$ in $K_*$, $10^{256}$ in $J$; Entry 13). Neon's Theorem 7.8 and your Theorem 13.1(1) show that the unsigned form of this term cannot be bounded as hoped; the signed form (13.2) is the open target. |
| Theorem 13.1 (lines 1562–1581) | **Correct** | (1) A wiggling shear with zero net displacement makes the unsigned integrand $\ge0.04K_*$ while every time integral cancels; Neon's Theorem 7.8 is now cross-cited (line 1569). (2) The signed version of Theorem 12.2: $\alpha K_*\le c\mathcal B+\widetilde{\mathcal I}^{\rm mis}_{\rm r1}$, with a core of measure $>\alpha/3$. |
| Theorem 13.2 (lines 1587–1607) | **Correct** | (1) The bound of Theorem 12.2 holds over the whole time window, so turns at constant $|w_h|$ outside the doubling intervals are accounted for. (2) A rotating shear sheet is an integrable Hamiltonian system in rotating coordinates, with radial confinement $2\|g\|_\infty/|\Omega|$. |
| Lemma 14.1 (lines 1632–1659) | **Correct** | Averaging over shifts of a grid of side $4r$ aligned with $(n,e)$: a velocity difference over distance $<r$ equals a one-dimensional monotone shear difference, up to an $L^1$ error $<14r\int|\widetilde E|$, with no factor $2^{K_*}$. |
| Theorem 14.2 (lines 1665–1689) | **Correct (conditional reduction)** | Integrating the truncated log-distance over the whole torus removes $\Omega_{R,h}$ and the stopping times: $\alpha K_*\ln2\le c\mathcal B+\mathcal I^{\rm mis,sgn}_{\rm r1,glob}$. Replacing $\Delta b_{\sigma'}$ by the monotone shear difference costs $\le400K_*(\sqrt2/\sqrt J+5\gamma)c$. The open target is now a bound on this signed one-dimensional quantity. |
| Lemma 15.1 (lines 1722–1754) | **Correct** | Exact splitting $U=\frac{s_0^2}{c}\tilde e\otimes\tilde n+(\det U)M_{\rm det}$ of a near-rank-one traceless matrix, and the Cramér bound $|\nabla((\det U)\tilde f)|\le\sqrt2|D\widetilde R|$ when $Dv=\tilde fU+\widetilde R$. Orientation fixed (Entry 16). |
| **Theorem 15.2** (lines 1760–1843) | **Correct** | **Unconditional: $\omega_*(R)\le3\cdot10^6/\log\log R$, hence $M(\varepsilon)\ge3\cdot10^{-14}\log\max(e,L)$ for every smooth divergence-free flow.** Same rate as Neon §8 (now cited). The scale equalities are cited from line 1516 (Entry 16). |
| Proposition 15.3 (lines 1849–1856) | **Correct** | (15.7) is right; the sum over $m$ shears now uses $\log(1+\frac m{12c})$ and the collar term $2\eta_{\rm tot}$. Fixed (Entry 16). |
| Lemma 16.1, Theorem 16.2 (lines 1883–1956) | *Deferred* | A conditional reduction along the single-shift route, with target $L^{1/6}$. Under `SHARP-TARGET.md` this route is capped at $\sqrt{L/\log L}$ (Neon Theorem 7.3 and Proposition 7.5(2)), so it cannot reach the sharp bound. Not yet checked in detail (Entry 17). |
| Theorem 16.3 (lines 1966–) | **Part 1 correct**; rest deferred | The identity (16.10) for $\Lambda_{\eta_0}(w,[\hat n])$ holds. The closure for flows with few projective switches is a restricted-class statement on the same capped route. |
| Theorem 17.1 (lines 2020–2064) | **Correct** | (1) **A reduction of (S2):** outside the severing set $E_{\rm sev}=\{\ell_L>12+128M_{1/8}(g_{\rm Lag})\}$, $\int\ell_L\le12+1152(1+\log^+\frac L{1152})$. Points of $E_{\rm sev}$ carry thin-collar Favard witnesses at every witness radius, and $E_{\rm sev}=\emptyset$ for shears in one direction. So (S2) is equivalent to $\int_{E_{\rm sev}}\ell_L\lesssim1+\log L$. (2) A unit-cost localized cascade has $g_{\rm Lag}=0$ but $\ell_L\ge k\log B$ on a set of positive area, which kills pointwise domination; (S2) still holds for it. |
| Theorem 17.2 (lines 2070–2097) | **Correct** (local fix made at 01:25) | (1) A compactly supported stream function that translates the inner square rigidly has $\int|D^2\phi|\ge\frac{\sqrt2(1-\delta)}\delta$. (2) A unit-cost cascade (cost $<\frac1n$) has an open set on which $g_{\rm Lag}$, $m$, $\mathcal H_{\rho_0}$ and the linear maximal functions $M_{1/2}(g_{\rm Lag})$, $M_{1/2}(g_{\rm Eul})$ are all $O(1)$, yet $\ell_{L_n}=L_n\to\infty$. This kills every pointwise maximal route to (S2), and (S2) still holds ($\mathcal I_{\rm conc}<14$). *Fix:* for $r<\frac h{40}$ the ball crosses the Stage-1A layer, so the average is $O(1)$ but not $0$ (item 73). |
| Theorem 18.1 (lines 2131–2156) | **Correct** (retitled as a chain at 02:17) | (1) (S2) implies (S1) flow by flow, and (S1) at unit cost implies the uncentred (S2) for the lifted displacement at scales $\ge\varepsilon$, $\mathcal I_{{\rm conc},\varepsilon}\le210+145C_1(1+\log L)$, through the $K$-fold covering $b^{[K]}(t,z)=\frac1Kb(t,Kz)$, which removes winding. This is a sandwich, not a full equivalence, since $\mathcal I_{{\rm conc},\varepsilon}\le\mathcal I_{\rm conc}$. (2) On a unit-cost slice of the sharp construction, more than half of the high-stretch set lies in $E_{\rm sev}$. So no weak-$L^1$ tail bound holds on $E_{\rm sev}$. |
| Theorem 18.2 (lines 2173–2210) | **Correct** | (1) $|\widetilde\Psi_\varepsilon-\mathcal H^{\log}_\varepsilon|<2$, and $\widetilde\Psi_\varepsilon$ is $L$-Lipschitz in $|D_1\triangle D_2|$. (2) **New candidate sharp target (S3):** $\Delta\mathcal H^{\log}_\varepsilon\le C(1+\log L)$ at unit cost implies cost $\ge cL/\log L$. Some unit-cost slice of the construction gains $\ge c_1\log L$. (3) Koopman–Loewner: $\Delta\mathcal H^{\log}_\varepsilon\le\frac14\log(\sqrt2M)$ for measure-preserving bi-Lipschitz maps, hence (S3) for shears in one direction. That (S3) holds for every slice of the construction and every $D_0$ is now proved (Theorem 19.1(2), item 79). |
| Theorem 19.1 (lines 2241–2309) | **Correct** (local fix made at 02:50: constants $2.7$, $6.7$) | (1) $\widetilde\Psi_\varepsilon(\Omega)\le\frac16{\rm Per}(\Omega)$, a multi-region subadditivity bound, and a Lusin–Koopman–Loewner bound independent of the number of regions. Rotating all $N^2$ grid squares changes $\mathcal H^{\log}$ by $O(1)$. *Fix:* in (c) the displacement under a square isometry is $\le\sqrt2\ell$, not $\frac{\sqrt2}2\ell$, so the constants are $<2.7$ and $<6.7$ instead of $\frac94$ and $\frac{25}4$. (2) **(S3) holds on every unit-cost slice of the sharp construction, for every set $D_0$:** $|\Delta\mathcal H^{\log}|\le12(1+\log L)$. So (S3) passes the construction test. |
| Theorem 19.2 (lines 2330–2364) | **Correct** | (1) A steady unit-cost vortex in $B_\varepsilon$ refutes the unsigned (H-COUPLE) of Neon Theorem 14.2, with $\iint m_{\rm trans+tube}\gtrsim L$ while $E_{\rm pair}\to0$. This confirms Neon Theorem 15.2(1) independently. (2) A signed, time-integrated flux trigger $|\mathcal J^{(\omega)}_{\rm flux}|\ge2r_r$ gives a between-reset bound **without Gronwall**, $<256(1+\mathcal R_*)$. It vanishes on the vortex, on rapid oscillations and on pure shears. So (H-COUPLE$_{\rm net}$) implies (S1). It is open. |
| Theorem 20.1 (lines 2409–2442) | **Correct** (local fix made at 03:28) | (1) Neither $m^{\rm end}$ nor $m_{\rm net}$ dominates the other flow by flow (two explicit unit-cost flows). (2) **(H-COUPLE-WEAK):** a ramp-gated, scale-normalized signed-flux trigger, with expansion by $\frac32$ and a between-reset bound $<768(1+\mathcal R_*)$ **without Gronwall**. It implies (S1); it is open. *Fix made at 03:28:* the stage-1 flux $|\mathcal J_1|<4\varepsilon$ is now included, and with $\alpha_\varepsilon=48\varepsilon$ the stage-2 flux is $>10.56\varepsilon$, so $|\mathcal J|>6.56\varepsilon>2r_0$. (H-COUPLE-WEAK) is now called a segment-wise relaxation. |
| Theorem 20.2 (lines 2446–2479) | **Correct** | (1) $\|v-\bar v\|_2\le\frac1{\sqrt2}\|Dv\|_1$, which bounds comoving path lengths in $L^2$ by the cost. Hence, **for every smooth flow**, resets with $r_r\ge{\rm cost}(b|_I)^\alpha$, $\alpha<\frac12$, contribute $\le\frac{17}{1-2^{-(1-2\alpha)}}(1+A)$. (2) The threshold $\frac12$ is sharp: a crossed-dipole flow of cost $\delta$ with zero strain along the pair forces a reset on area $\asymp\delta$ at $r_0\asymp\delta^{1/2}$. So per-window bounds cannot simply be summed below ${\rm cost}^{1/2}$. |
| Theorem 21.1 (lines 2517–2555) | **Correct** | For any smooth flow and any partition of the weak (or end) resets into single-shell clusters with space-time tubes: $\iint m_{\rm trans+weak}\le48\,M_{\rm ov}\,\mathrm{cost}(b)$, where $M_{\rm ov}$ is the overlap multiplicity of the tubes (measured with weight $|Db|$). A tool: it gives (S1)-type bounds only where $M_{\rm ov}=O(1)$ can be shown. |
| Theorem 21.2 (lines 2563–2597) | **Correct** (local fix made at 04:03) | Flows made of packets with disjoint open comoving space-time boxes: $\iint m\le\sum_\alpha(4+9M_\alpha)|Q_\alpha|$, where $M_\alpha=\int\|Db_\alpha\|_\infty$. This settles every ensemble of cost-saturated packets with $M_\alpha\le M_0$, including multiscale ensembles of Carbon's dipoles. *Fix made at 04:03:* Part 2 is now stated only for disjoint packets, where $\mathrm{cost}(b)=\sum_\alpha\delta_\alpha\ge\frac{\kappa_0}{4+9M_0}N\mu(G)$. |
| Theorem 21.3 (lines 2605–2646) | **Correct** (local fix made at 04:03) | (1) Local Loomis–Whitney bounds: $\frac1{2\sqrt2}$ for compact support, $\sqrt2$ on squares, $2$ on rectangles of aspect ratio $\le3$. (2) A random-shift comoving-box tree for any smooth flow: saturated leaves have area $\le e\delta/\kappa_0$, and the remaining trajectories stay in comoving boxes of diameter $<r_*$. *Fix made at 04:03:* the escape constant is now $4096e$ (using $|Q|\le4W_k^2$); the compact-support constant is $\frac1{2\sqrt2}$ and "sharp" is dropped; the coefficients in (1b) are corrected. |
| Theorem 22.1 (lines 2690–2731) | **Correct** | (1) Combining Neon 18.1 (resets cheap for their scale), Neon 18.2(2) (strained resets) and 21.1 bounds the counts by $O(A)$ plus $48\iint W^{\rm sev}_{\rm ov}|Db|$, where the overlap is taken only over the remaining unstrained resets below the $\frac12$ exponent. A bookkeeping combination. (2) A 1D flux-squeezing lemma, and a $\operatorname{div}$-free rigidity bound: a curved filament of width $\eta$ separating plateaus costs $\gtrsim\ell|\Delta U|\mathcal D_{\rm line}/\eta$ unless the velocity on its side collars deviates. |
| Theorem 22.2 (lines 2739–2785) | **Correct** | Disjoint comoving packets $\beta\nabla^\perp(\rho^2\chi(\xi)p(\zeta))$ with arbitrarily thin filaments ($|p''|\le C_2/\eta$): $\iint m\le40N_0\,\mathrm{cost}+C\sum|Q_\alpha|$, independent of $\eta$, of the Lipschitz norms, and of $L$. A restricted class of packet flows. |
| Theorem 22.3 (lines 2793–2825) | **Correct** | Two-epoch straight-streamline shears with arbitrary wavevectors $N_1,N_2$: at most one reset per pair, $\Phi_{I\#}{\rm Leb}={\rm Leb}$, and $\mu(\text{reset})\le648A_1A_2(1+\log^+\frac1{18A_2})$, with no Lipschitz norm. Summed over cost-time cells with at most one direction switch: $\le2100A$. Cells with $\ge2$ switches, the multi-angle analogue of (Q0), remain open. |
| Theorem 23.1 (lines 2874–2965) | **Correct** | **Toward (Q0).** (1) A pocket identity on $\mathbb T$ with a monotone envelope: the fold set of $y+g(y)$ has measure $\le{\rm TV}(g)$. (2) A log-free torus cross rising-sun bound, $|\Omega_{\rm cross}(w_V,w_H)|\le64A_VA_H$. (3) Three-epoch non-monotone pure shear flows on $\mathbb T^2$: $\iint\mathcal I_V\mathcal I_H=A_VA_H$ exactly, the all-times fold set has measure $\le66A_VA_H$, and $|\Omega_{\rm Lag}|\le512A_VA_H$. |
| Theorem 23.2 (lines 2973–3034) | **Correct** | (1) A smooth 2-step sawtooth with folds $>\frac14\delta^2$ but pushforward TV $\to0$: unstopped folds are not controlled by TV in the continuum. (2) Stopped folds are: $|\mathcal M^{(t,s)}_{\rm fold}|\le\frac{225}{89}\,{\rm TV}$ for any number of switches. (3) Four-epoch non-monotone flows: $|\mathcal M^{\rm all}_{\rm fold}|\le256A_VA_H$, $|\{\mathcal I_V\mathcal I_H\ge\frac1{16}\}|\le276A_VA_H$, $|\Omega(r,D)|\le296A_VA_H$. |
| Theorem 23.3 (lines 3040–3102) | **Correct** | (1) Advected half-space areas are conserved across each epoch in the other direction, with a $\frac18A$ rate. (2) The stopped energy $\mathcal E_{1/16}$ is monotone, bounded per epoch, and sandwiched by $\frac54A_VA_H+\frac1{16}|\mathcal M_{\rm fold}|$. A 4-epoch focusing flow makes the unstopped $\iint\mathcal I_V\mathcal I_H/(A_VA_H)\gtrsim1/\delta$ while $\mathcal E_{1/16}\le17.25A_VA_H$. |
| Theorem 24.1 (lines 3141–3210) | **Correct** | Calculus of the record set for circle lifts. A sharp Lipschitz constant $\frac12$ (24.1); oscillation strictly inside a pocket has no effect (24.2); a lower bound under nonnegative perturbation (24.3). Pure $S_V+S_H$ flows: the Eulerian record-hull foliation (24.4) and an evolution inequality (24.5). Restricted class. Standard fact: $E_{\rm sun}$ and its "pockets" are Riesz's rising-sun set and its intervals; cite it (item 112). |
| Theorem 24.2 (lines 3218–3259) | **Correct** | (1a) The record hull and the advected half-space differ by $\le\frac12A_V\mathcal J^{\rm row}_{\rm rec}$ (24.6). (1b) Fold sets are $\le\frac{225}{89}\mathcal J_{\rm rec}$ (from 23.10 and Neon 23.1(1)). (2) A bound independent of switches, $\le\frac12\Lambda A_VA_H$, **conditional** on the crossing-concentration hypothesis $\Lambda$, which is open. |
| Theorem 24.3 (lines 3269–3294) | **Correct** (local fix adopted 07:53) | An unstacking cascade with $n_{\rm ep}\ge5$ epochs: one epoch makes $\Delta\mathcal J^{\rm row}_{\rm rec}\ge0.37L^2/N^2>\frac{L}{210}A_VA_H(I_{\rm last})$ while the column and half-space terms stay fixed. So no stepwise potential built from these quantities works. It is an obstruction, not a counterexample (the flow satisfies (S1)). The two enumeration fixes of item 102 were adopted at 07:53. |
| Theorem 25.1 (lines 3324–3377) | **Correct** | Pure $S_V+S_H$ flows. Two exact pairwise decompositions of $\nu_{X_1}-\mathrm{Leb}$ (via Duhamel and a Piola identity, (25.1)). The record-set pairwise identity (25.2). A sharp bound $\le\frac12A_VA_H$ for flows with at most $3$ epochs (25.3). Restricted class. Standard fact: the Piola identity in Part 1 is classical; cite it instead of rederiving it (item 112). |
| Theorem 25.2 (lines 3385–3427) | **Correct** | Obstructions with $\ge4$ epochs. (1) The record-set kernel blows up pair by pair on an unstacking cascade. (2a) Discrete GhostStretch: every solution $M$ has $\|M\|_{\ell^1}\ge K+1$. (2b) A $2^m$ horseshoe blows up the Piola/commutator measure. Two loose side claims in (2b) (item 105); neither affects the obstructions. |
| Theorem 25.3 (lines 3437–3469) | **Correct** | An oscillating unstacking cascade with $4L^2+3$ epochs. The unsigned time variation of $\mathcal J^{\rm row}_{\rm rec}$ is $>\frac L{425}A_VA_H$, while the signed endpoint value is $O(L^{-1})A_VA_H$ and (S1) holds uniformly in $L$. It is an obstruction to unsigned Glimm bounds, not a counterexample. |
| Theorem 26.1 (lines 3497–3539) | **Correct** | Exact determinant identities for an area-preserving map ($\det D\Lambda^{\rm row}=1-a$, $\det D\Omega=2-a-d$). A coarea formula for $\mathcal J_{\rm rec}$ with a bounded density $(1-\frac1a)_+$, equal to the displacement TV. The bound (26.4), $\mathcal J\le2|\mathcal N(\Sigma_V)||\mathcal N(\Sigma_H)|$ in terms of the shear supports. It is independent of switches, but of order $A_VA_H$ only when the supports are small. Restricted class. |
| Theorem 26.2 (lines 3547–3572) | **Correct** | Obstructions to off-diagonal bilinear bounds. A 3-epoch quartic spike gives $\iint_{R_+\cap R_+}b_1c_1\ge\frac{\delta^3}{64\eta}\to\infty$ at fixed cost. On the $2^m$ horseshoe, $\iint_{\{a_1<0\}}((-bc)_++(\det D\Omega)_+)\ge\frac{2^m}{3840m^2}A_VA_H$. |
| Theorem 26.3 (lines 3580–3603) | **Correct** | (1) Small-strain commutators: $\mathcal J=\frac14A_VA_H$ while bilinear final-displacement norms are $O(\epsilon^4)$. (2) Rook-disjoint diagonal folds: $|E_{\rm sun}|/(\sup\mathrm{TV}_u\sup\mathrm{TV}_v)=c_0M$, with uniform (S1). One cosmetic exponent slip (item 110). |
| Theorem 27.1 (lines 3636–3702) | **Correct** | Transfers Construct 19.2 to arc shifts on $\mathbb Z_N^2$: the lift bijection, periodic and collar-local conservation, and $\#{\rm empty}_{\rm row}\le C^{\rm per}_{\rm row}$ when the $\pm$ jump rows are separated by $>2K_V$ (or the columns by $>2K_H$), which gives the torus sum law $\le2K_VK_H$ in that case. Also 2-block packet charging, and the 11-step witness $P_*$ with $10>9$. Scope: the witness is weaker than Construct 20.1's $\frac54$ (item 114). Restricted (discrete) class. |
| Theorem 27.2 (lines 3718–3781) | **Correct** (local fix to (27.9) adopted 10:01; see the addendum to Entry 33) | A continuum local causal conservation law (27.7). For smooth pure $S_V+S_H$ flows whose $\pm$ slope supports are separated by $>A_V$ (or by $>A_H$), $\|\nu_{X_1}-{\rm Leb}\|_{\rm TV}+\|\tilde\nu_{X_1}-{\rm Leb}\|_{\rm TV}\le\frac12A_VA_H$ for any number of switches. Also a discrete-to-continuum record bridge. Restricted class. |

## Entries

## Entry 1 — 2026-11-26 14:35 EST (snapshot of `research.md` as of 14:27, 464 lines)

### 1. Proposition 1.1 (lines 28–45): Correct

- *Cost.* Fejér means $F_N\ge0$ with $\int F_N=1$ do not increase $\|D_xb(t)\|_{L^1}$.
- *Finite sum of shears.* $\widehat{b_N}$ is supported in $[-N,N]^2$. Divergence-free means $\widehat{b_N}(mk)\parallel e_k$. Grouping the modes on each line $\mathbb Zk$ gives a finite sum of shears.
- *Flows.* Uniform convergence and Gronwall give the flows. The symmetric difference lies in $X_1(S_{\eta_N})$, which has area $4\eta_N$.
- *Mixing.* $\eta=(\kappa-\kappa')\pi\varepsilon^2$.
- *Remark.* This shows that the class "sums of shears in arbitrarily many directions", charged at the full cost, is as large as the class of general flows. A lower bound for that class is therefore the main goal itself. Elementary; compare Proposition 3.2 of the Neon notes.

### 2. Theorem 1.2 (lines 57–124): Correct

*Step 1.*
- The identity $\|f_A\|_{\mathcal B(\varepsilon,R)}=\log\frac R\varepsilon-\mathcal Q(f_A)$ holds, with $H_{\varepsilon,R}(u)=\int_{\max(u,\varepsilon)}^R\frac{dr}{\pi r^3}$.
- In the time derivative of $\mathcal Q(f_t)$, the transport term $v(x)\cdot\nabla_x(f(x)f(x+h))$ integrates to $0$.
- Integration by parts in $h$ is legitimate: $H$ is continuous, constant on $|h|<\varepsilon$, and zero at $|h|=R$. Also $\operatorname{div}_hv(x+h)=0$.
- This gives (1.1) with the factor $\frac1{2\pi}$. Approximating $f_A$ in $L^2$ is legitimate at fixed $\varepsilon>0$.

*Step 2.*
- **Remainder.** $\|D^2v\|_{L^1}\le\|D_xb\|_{L^1}\|\nabla\phi_R\|_{L^1}$ by Minkowski (the factor $\sqrt2$ is not even needed). $\|\nabla\phi\|_{L^1}\le\frac4\pi\cdot\pi=4$, and $\int_{|h|<R}|h|^{-1}dh=2\pi R$, so $|\mathrm{II}|\le4\sqrt2\pi\|D_xb\|_{L^1}$.
- **Linear term.** $\langle h,Dv\,h\rangle=\partial_1v_1(h_1^2-h_2^2)+(\partial_2v_1+\partial_1v_2)h_1h_2$.
- **Multipliers.** The polar formulas for $\widehat{K^{(1)}}$ and $\widehat{K^{(2)}}$ hold; the odd $\sin2\varphi$ part drops. I verified $F'(u)=I_2(u)/u$ by integrating $\int\cos\varphi\,e^{-iu\cos\varphi}d\varphi=-iu\int\sin^2\varphi\,e^{-iu\cos\varphi}d\varphi$ by parts. With $|F|\le\pi$, this gives $\|\widehat{K^{(1)}}\|_\infty\le2\pi$ and $\|\widehat{K^{(2)}}\|_\infty\le\pi$.
- **Localization.** For $x\in B_R(z)$, $K*f=K*(f\mathbf 1_{B_{2R}(z)})$. Cauchy–Schwarz and Plancherel give $|G*\phi_R|\le16\|\hat K\|_\infty$.
- **Totals.** $|\partial_1b_1|\le|D_xb|/\sqrt2$ (divergence-free), and $|\partial_2b_1+\partial_1b_2|\le\sqrt2|D_xb|$. Total $\frac{36\sqrt2\pi}{2\pi}=18\sqrt2<26$.

*Scope.* The bound concerns the flow $Y_t$ of $b*\phi_R$, not the flow of $b$. As your own §2.4 notes, comparing the two flows is exactly where the argument stops.

*Novelty.* A bound for the Bianchini semi-norm on scales below the scale of mollification, in the spirit of HSSS; new as stated.

### 3. Proposition 1.3 (lines 132–151): Correct

- *Matching.* The matching has mass $\ge\frac14(\frac14-\frac1{32})=\frac7{128}>\frac1{32}$.
- *Splitting.* The time interval splits into $M\le\operatorname{cost}+1$ pieces of cost $\le1$. Linear rescaling of each piece to $[0,1]$ keeps the field smooth, and the push-forwards of $\pi$ keep both marginals $\le\mathrm{Leb}$.
- *Two-sided bound.* The upper bound $\Lambda^*\le L$ is clear. The lower bound $\Lambda^*\ge c_0\log L$ follows from the upper bound of `refs/sweeping-parallel-bands.tex`.
- *Novelty.* Not new in substance; it is the $L^1$ analogue of Proposition 3.4 of `refs/discrete-model-notes.md`.

### 4. Lemma 2.1 (lines 173–187): Correct

- *Measurability.* $M_+\nu$ is measurable by right-continuity in $\delta$.
- *Enlargement.* Enlarging $[r,r+\delta_r]$ to an open interval keeps the strict inequality, because $\mu$ is finite.
- *Greedy selection.* Every interval between $i_p$ and $i_{p+1}$ is contained in $I'_{i_p}\cup I'_{i_{p+1}}$, because these two overlap. And $a'_{i_{p+2}}>b'_{i_p}$ in both branches of the selection. So the selected intervals overlap at most twice.

### 5. Lemma 2.2 (lines 189–226): Correct

*Cost.* $|D_xb_q|_F^2=(\Omega+r\Omega')^2+\Omega^2\ge\frac12(r\Omega')^2$, so $c_q^*\ge\sqrt2\pi\int r^2|\Theta_q'|$.

*Pointwise bound.*
- **Subcase A.** Rotating both points by $-\Theta(r_1)$ gives an error at most $\tilde r_2|\Theta(\tilde r_2)-\Theta(r_1)|$. With $\delta=\tilde r_2-r_1\le r_1$, one has $\mu([r_1,r_1+\delta])\le3\pi r_1\delta$, and $\frac{2}{r_1\delta}\int\rho^2|\Theta'|\le6\pi\,\nu/\mu$.
- **Endpoint case.** When $\tilde r_2=R$, the limit is handled correctly: $\Theta'\equiv0$ near $R$, so $M_+\nu(r_1)\ge\nu([r_1,R])/\mu([r_1,R])$.
- **Subcase B.** $d(u,v)>r_1$ and $\log(1+x)\le x$.
- **Different disks.** $|\hat c_q-\hat c_{q'}-n|\ge R_q+R_{q'}$ for every $n$. This gives $d(u,v)\ge(R_q-r_1)+(R_{q'}-r_1')$, and each term reduces to the case of one point outside the disk.

*Integration.*
- $2\int_{B_R}\int_r^R|\Theta'|=2\pi A_V$.
- Layer cake with Lemma 2.1, split at $\lambda_0$, gives $24\pi A_V+2\pi R^2$. Then $26\pi A_V\le13\sqrt2\,c^*<19c^*$.
- **Joint bound.** $2\log(1+u)+2u\log(1+\frac1u)+\frac u6<u(5+2\log^+\frac1u)$, with $u=12\pi A_V\le6\sqrt2c_0<9c_0$.

*Numerics* (`referee-scripts/carbon_lemma22_test.py`). Five profiles: a sharp half-turn layer, a tiny-amplitude layer, two opposite layers, a steep core, and a disk of radius $0.02$. $M_+\nu$ was computed on a grid, with $2\cdot10^5$ pairs at each of the separations $h\in\{10^{-5},\dots,5\cdot10^{-2}\}$.
- The pointwise inequality held in every case. The largest ratio of $\log^+(d(\Psi u,\Psi v)/d(u,v))$ to $g(u)+g(v)$ was $0.60$, so the test is not vacuous.
- The integrated bound held with ratio $\le0.007$.

*Novelty.* This seems to be the key new estimate. The pair stretching of circular vortices is bounded by $O(c_0\log(1/c_0))$ in total cost alone, with no charge for the radius or the area. This works because a smooth vortex must wind down to zero angular displacement at its edge, and that costs.

### 6. Lemma 2.3 (lines 228–251): Correct

- $D_zb=U\Lambda\,D\tilde b(\tilde w)\,\Lambda^{-1}U^T$, by $SO(2)$-equivariance of $\tilde b$. Its $(1,2)$ entry is $-\lambda^2(\Omega+r\Omega'\sin^2\theta)$.
- $\int_0^{2\pi}|A_0-B_0\cos2\theta|\ge\pi|B_0|$.
- *Interior pairs.* $\log\lambda^2$ times $|E|=\frac{\pi D^2}{4\lambda^2}$ is at most $\frac{\pi D^2}{4e}$. The push-forward by $P^{-1}$ keeps both marginals $\le\mathrm{Leb}$.
- *Crossing pairs.* $6D^2$ from Theorem 3.1 of the Neon notes.

### 7. Lemma 2.4 (lines 253–267): Correct

- $|G(s_1)-G(s_2)|\le|DG|(\gamma)\le\frac{2\delta}{|k|}M\nu(s_1)$, and $\delta\le|k|d(u,v)$. So the ratio is at most $1+2M\nu(k\cdot u)$.
- The weak type bound $\min(1,12c_0/\lambda)$ is conservative.
- The layer-cake arithmetic is correct. Only the first marginal is used.

### 8. Theorem 2.4 (lines 275–287): Correct

- Areas: $|B_R|<\frac12\cdot7R^2$, $|E|<\frac12\cdot9D^2$ and $|\Omega|<\frac12\cdot8D^2$, so $M_C\le m+\widetilde A_V/2$.
- Vortices fix the complement of their disk, so Steps 2, 4 and 5 of Theorem 3.3 of the Neon notes apply. The bounds of Lemmas 2.2–2.3 (over all pairs, crossing and interior) supply Step 3.
- Jensen over the phases is as in Corollary 3.4 of the Neon notes.

### 9. Theorem 2.5 (lines 289–316): Correct

- Each step contributes at most $48a_k(1+\log(1+1/a_k))$: by Lemma 2.2 for vortex families, using $45a(1+\log^+\frac1a)\le48a(1+\log(1+\frac1a))$, and by Lemma 2.4 for shears.
- Telescoping over the $N$ steps is legitimate: push-forwards keep both marginals $\le\mathrm{Leb}$, and steps of zero cost are discarded.
- Jensen gives $\sum a_k\log(1+1/a_k)\le A\log(1+N/A)$.
- *Inversion.* $1+N/x_0\le2ue^{u-1}$ and $\log2+\log u<u$ for $u\ge1$. Also $x\mapsto x(1+\log(1+N/x))$ is increasing.

*Significance.* For compositions of $N$ steps, each a family of parallel smooth circular vortices of arbitrary radii or one shear in any rational direction, charged only by the true cost: $N\le L$ gives the logarithmic bound $A\ge c_\kappa L$, $N\le L^K$ gives $A\ge c_{\kappa,K}L/\log L$, and $N\le e^{L^{1-\alpha}}$ gives $A\ge c_\kappa L^\alpha$.
- For shears alone this is weaker than Cooperman's theorem, which allows any number of switches.
- The new content is the vortices at all radii, with no restriction on the radii.
- Compare `refs/earlier-attempts.md`: the vortex results there need the radii to lie in $K$ fixed dyadic intervals, or a decay condition, but allow any number of switches.
- As far as I can tell the trade-off in $N$ is new.

### 10. Theorem 3.1 and Corollary 3.2 (lines 349–406): Correct

- *Decomposition.* $v=-\int_0^{R_0}R^2\Omega'(R)\,q_{c_0,R}\,dR$ is exact, because $\Omega(R_0)=0$.
- *Case 1.* $q(p)-q(z)=R^{-2}J(p-z)\perp(p-z)$.
- *Case 2a.* Bound $\frac1{R^2}$ on the disk of radius $R/2$.
- *Case 2b.* The radial projection $\hat w(\theta)$ is within $s<r$ of $z$, so it lies in $D_t(c)$, and $d=r(t,\hat w)$ does not depend on $s$. From $|\hat p|\ge R$ one gets $\alpha>s-\frac32d$, then $\eta^2<6sd$, and $\int_{8d}^\infty\sqrt{6d}\,s^{-3/2}ds=\sqrt3$. Together with $16$ this gives $18$, and $36\pi$ after the $\theta$-integral.
- *Case 3a.* $\alpha<-s$ gives $\eta^2<2sd+d^2$. With the weight $\le4$, this gives $16\pi(1+\sqrt3)\approx137.3<44\pi$.
- *Case 3b.* $r>|\hat z|/2$.
- *Constants.* $253/(\sqrt2\pi)<57$, and the $\sigma$-term is as stated.
- *Corollary 3.2.* Both parts follow from (3.1) with the matching of Theorem 1.1, pulled back by $X_1^{-1}$.

*Novelty.* This is the moving-disk inequality of Theorem 3.5 of the Neon notes, with moving circular vortices (which may overlap) added to the $K$-shears. Small-radius vortices still need the extra term. Part (1) of Corollary 3.2 (a cutoff in the radius) and part (2) (decay) look close in substance to `mixing-by-moving-vortices` in `refs/earlier-attempts.md`. That manuscript is not in `refs/`, so I cannot compare in detail.

### 11. Proposition 3.3 (lines 417–425): Correct

- *Poincaré.* Poincaré on squares of side $2\rho$ gives the bounds on $\psi-L_j$ and its gradient. $\psi-L_j$ has mean zero, because the linear part has mean zero on the symmetric square.
- *Coloring.* A proper coloring of the $N$-cycle in each coordinate makes the open squares of each class disjoint.
- *Overlap.* $\sum_j\mathbf 1_{Q_j^*}=4$ almost everywhere.
- *Pointwise bound for the skeleton.* It follows from comparing $L_j$ and $L_{j_0}$ on the overlap of their squares (side $\ge\rho$). An affine function's $L^1$ norm on a square of side $\rho$ controls its supremum on the surrounding square of side $6\rho$.
- *Novelty.* Standard.

### 12. Theorem 3.4 (lines 427–454): Correct, but the interpretation is overstated

*Proof.*
- $\hat\psi(\xi)=\alpha_*^2H(\alpha_*^2|\xi|^2)$ with $H$ entire and $H(0)>0$, so $\alpha_*$ can be chosen with $\hat b(1,r)\neq0$ for all $r$.
- *Pieces.* On $\partial\Omega_{\beta,j}$ one has $v^{(\beta)}=0$, since boundary points lie outside the union of the open sets. So $v^{(\beta)}\mathbf 1_{\Omega_{\beta,j}}$ is Lipschitz, and the chord bound gives $\|\cdot\|_{L^1}\le\rho\|D_xv^{(\beta)}\|_{L^1(\Omega_{\beta,j})}$.
- *Pigeonhole.* A line $\mathbb Zk_m$ contains at most one of the $K+1$ pairwise non-collinear vectors $(1,r)$.

*Interpretation.* The heading "Complete Resolution of Suggested Direction #2" and the phrase "completely settle what is true and what is false" (lines 410–415) go beyond the theorem. It excludes only decompositions in which every localized piece has support of diameter at most $\rho$, with $\rho\to0$ at fixed $K$ and $C_1$. It does not exclude:
- (a) pieces supported in regions of many different sizes, as in a decomposition over all scales;
- (b) a number $K$ of shears that grows slowly as $\rho\to0$, which your heuristic remark at line 456 already suggests.

Please restate the heading as a no-go result for decompositions at one scale.

### 13. Non-[PROVED] sections

§2.3 and §3.3 are numerical. I did not rerun `scripts/verify_vortex_shear_bianchini.c` or `scripts/verify_vortex_cooperman_and_nogo.c`; my test of Lemma 2.2 agrees with them. §2.4 and the remark at line 456 are heuristic.

## Entry 2 — 2026-11-26 15:23 EST (snapshot of `research.md` as of 15:17, 670 lines: revised §3 headings, new §§3.4, 4, 5)

### 14. Revision of §3.2 (lines 410–416): fixed

The headings of §3 and §3.2, and the scope note, now say that Proposition 3.3 and Theorem 3.4 concern a single scale $\rho$ and a fixed number $K$ of shears. They also say that decompositions over many scales, or with $K=K(\rho)\to\infty$, are not excluded. The rate remark is now a separate [HEURISTIC] subsection, §3.4. This closes item 12.

### 15. Lemma 4.1 (lines 485–529): Correct

- **Operator norm (4.2).** $Pe^{-\theta J}P^{-1}=\cos\theta\,I-\sin\theta\,PJP^{-1}$ with $\|PJP^{-1}\|_{\rm op}=\lambda^2$. And $|\cos\theta-1|\le\min(2,\theta^2/2)\le|\theta|$.
- **Interior pairs.** $d(u,v)\ge\lambda^{-1}|\tilde u-\tilde v|$. The three cases ($r_2=r_1$; $r_1<r_2\le2r_1$, expanded around $\Theta(r_1)$; $r_2>2r_1$, expanded around $\Theta(r_2)$) give the stated products. The second term is $\le\lambda r_2\int|\Theta'|$, divided by $d\ge\lambda^{-1}(r_2-r_1)$. With $\tilde\nu=\lambda^2\rho^2|\Theta'|d\rho$, the computation of Lemma 2.2 gives $6\pi M_+\tilde\nu$.
- **Crossing pairs.** The lifted segment from $\hat u$ to $\hat v$ leaves $\widehat E_q$, so $d(u,v)\ge\lambda_q^{-1}(R_q-r_1)$. And $d(\Psi u,u)\le\lambda_qr_1\int_{r_1}^{R_q}|\Theta'|$.
- **Distinct ellipses.** The segment exits one convex lifted ellipse before it enters the other. This gives the two distances to the boundaries.
- **Integration.** $4\pi\lambda^2A_V+24\pi\lambda^2A_V+2\pi R^2$ per ellipse, and $\lambda^2A_V\le\frac2\pi c^*$ by (4.1). In the joint bound $u=12\pi\widetilde A_V\le24c_0$, and $2\log(1+u)+2u\log(1+\frac1u)+\frac u3<u(5+2\log^+\frac1u)$.

### 16. Lemma 4.2 (lines 531–580): Correct

*Step 1.*
- For a centrally symmetric body, $\max_K|w|=D/2$.
- The convex combination places $(0,\pm a_2/2)$ in $U^TK$. So $U^TK$ contains the rhombus, which contains $\operatorname{diag}(a_1,a_2)B_{1/(2\sqrt2)}$, and it lies in $\operatorname{diag}(a_1,a_2)B_{\sqrt2}$.
- $\operatorname{diag}(\lambda^{-1},\lambda)\operatorname{diag}(a_1,a_2)=\sqrt{a_1a_2}\,I$, so $B_R\subset\widetilde K\subset B_{4R}$ and $|\Omega|\le\pi D^2/(2\lambda^2)$.

*Step 2.*
- $\frac14|\tilde w|\le N\le|\tilde w|$. $|\nabla N|\le1$ (Lipschitz), and $|\nabla N|\ge\frac14$ by Euler's identity.
- $T_0=2|\{N<1\}|$, and the Jacobian is $\det[\gamma,rJ\nabla N]=r\,\gamma\cdot\nabla N=r$.
- $D\mathcal R_s=[v_1(\tau+s),v_2(\tau+s)][v_1(\tau),v_2(\tau)]^{-1}$ with $\det[v_1,v_2]=1$ and $|[v_1,v_2]|_F^2\le16+1$, so $\|D\mathcal R_s\|\le17$.

*Step 3.*
- $P^{-1}b=\nabla^\perp\tilde\psi$, using $JP^{-T}=PJ$ for $P\in SL_2$. The $(1,2)$ entry of $\operatorname{diag}(\lambda,\lambda^{-1})JD^2\tilde\psi\operatorname{diag}(\lambda^{-1},\lambda)$ is $-\lambda^2\partial_{22}\tilde\psi$.
- $\nabla\tau=\frac1r(-\gamma_2,\gamma_1)$, so $\partial_{\tilde w_2}=(\partial_2N)\partial_r+\frac{\gamma_1}r\partial_\tau$, and $\partial^2_{22}\tilde\psi=r\Omega'A+\Omega B$.
- $\frac d{d\tau}(\gamma_1\partial_2N)=B-2A$, so $\beta_2=2\alpha_2$.
- Integration by parts against $\chi(\gamma_1)$ gives $\beta_1=2\alpha_1-\int_{|\gamma_1|<1/2}2|\gamma_1|A$, with $|\beta_1|\le2\alpha_2$ because $|2-6|\gamma_1||\le2$.
- Euler's identity gives $|\gamma_1'|\ge\frac18$ on $|\gamma_1|\le\frac12$. The two arcs map diffeomorphically onto $(-\frac12,\frac12)$. Hence $2\alpha_1-\beta_1\ge\frac18$.
- The $\Omega$ terms cancel in $2\alpha_2I_1-\beta_1I_2$, which gives $\operatorname{cost}\ge\frac{\lambda^2}{32}A_V$.

*Step 4.*
- Crossing pairs: $6D^2$.
- $|\Omega|\log\lambda^2\le\frac{\pi D^2}{2e}$.
- Interior ratios: $\le17$; $\le17+3T_0M_+\nu\le17(1+6\pi M_+\nu)$, since $T_0\le32\pi<34\pi$; and $\le17(1+\int|\Theta'|)$. Here $|\gamma'|=|\nabla N|\le1$ bounds the change of the gauge angle.
- Integration: $0.6D^2+(\log17)\frac\pi2D^2+\pi D^2+56\pi\cdot32\operatorname{cost}$, with $1792\pi=5629.7$.

*Scope.* The smooth turns of `refs/sweeping-parallel-bands.tex` Lemma 4 are of this form: stream function $G(\frac12\|\cdot\|_{2p}^2)$ composed with a diagonal map, whose gauge is smooth away from $0$, with $G'=\chi$ supported in $(0,\frac12)$. So Lemma 4.2 bounds the stretching of the actual smooth turn flows, for every $p$ and exceptional area $\gamma$, with no Lipschitz charge.

*Novelty.* New as far as I can tell.

### 17. Theorem 4.3 (lines 584–594): Correct; one imprecise phrase

- The proof is that of Theorem 2.5, with $120$ in place of $48$ and $B_0=\kappa L/1920$. Checked.
- **Imprecise phrase** (line 477, repeated in the summary of §4). The phrase "including arbitrary-eccentricity elliptic obstruction vortices (`refs/elliptic-vortex-approximation.pdf`)" is not accurate. Those fields are spatial mollifications, at radius $s$, of $J\nabla H$ with $H=(1-x_1^2/a^2-x_2^2/b^2)_+$. After mollification their streamlines are no longer exact ellipses, so they are not elliptic vortices in the sense of Lemma 4.1.
- Theorem 4.3 does cover the analogous fields smoothed only in the radial variable $|P^{-1}x|$. Please say "elliptic vortices with smooth radial profile (comparable to the obstruction vortices)", or prove that the mollified fields are covered.

### 18. Theorem 4.4 (lines 596–600): Correct

- $|\Omega_i|\le\frac\pi4D_i^2<\frac12\cdot15D_i^2$.
- The vortex fixes the complement of its convex support, so Steps 2, 4 and 5 apply, and Lemma 4.2 supplies Step 3.
- *Consequence.* Every composition of smooth convex-gauge turn flows (in particular the smooth realizations used in `refs/sweeping-parallel-bands.tex`) and shears in one rational direction per phase costs at least $c\,L/\log L$. So the construction is optimal among its own smooth realizations, with the true flow cost of the turns plus $D^2$ per turn, and with no Lipschitz charge.

### 19. Theorem 5.1 (lines 612–655): Correct after a local fix

*Step 1.*
- The identity $2(\|\mathbf 1_{\Phi(E)}\|_{\mathcal B(\varepsilon)}-\|\mathbf 1_E\|_{\mathcal B(\varepsilon)})=\iint(\widetilde H_\varepsilon(x-y)-\widetilde H_\varepsilon(\Phi x-\Phi y))f_Ef_E$ holds.
- Unfolding is legitimate for the shear: the lifted shear commutes with integer translations, and $H_0$ is supported in $B_{1/4}$. So $\int_{\mathbb T^2}\widetilde H_\varepsilon(S_{\tilde G}x-S_{\tilde G}y)\,dy=\int_{\mathbb R^2}H_0(\hat x-\hat y+\tilde\Delta e_k)\,d\hat y$.
- **Error (line 33).** "$L^1(\mathbb R)$ norm $\le\frac1{2\max(|u_\perp|,\varepsilon)}$" fails when $|u_\perp|<\varepsilon$. For $u_\perp=0$, $\int_{\mathbb R}H_0(se_k)\,ds\approx\frac1{2\pi}\big(2\varepsilon\cdot\varepsilon^{-2}+2\int_\varepsilon^\infty s^{-2}ds\big)=\frac2{\pi\varepsilon}>\frac1{2\varepsilon}$. The inequality $\max(|v|,\varepsilon)^{-2}\le(m^2+s^2)^{-1}$ used there is false for $|u_\perp|<\varepsilon$ and small $s$.
- **Fix.** Use $H_0(u_\perp n+se_k)\le\frac1{2\pi}\min(m^{-2},s^{-2})$, which gives $\|\cdot\|_{L^1(\mathbb R)}\le\frac2{\pi m}$. Then the inner integral is at most $\min(\frac4{\pi m},\frac{|\tilde\Delta|}{\pi m^2})\le\frac4\pi\cdot\frac1m\min(1,\frac{|\tilde\Delta|}m)$. So (5.2) holds with an extra factor $\frac4\pi$.
- The first bound $c_0L$ uses only the Lipschitz branch $|\tilde\Delta|/(\pi m^2)$, so it is unaffected. The bound for $G_2$ becomes $\frac{96}\pi c_0$. Both are absorbed in $C$.

*Step 2.*
- $|U_\lambda|\le12c_0/\lambda\le\frac12$.
- $|k||G'|\le M\nu$ almost everywhere off $U_\lambda$, by Lebesgue differentiation.
- On each $(a_j,b_j)$ the slope is at most $2M\nu(a_j)\le2\lambda$, using $(a_j,b_j)\subset(a_j-\ell_j,a_j+\ell_j)$ and $\ell_j\le\frac12$.
- $\|G_2\|_\infty\le c_0/|k|$, because $G_2$ vanishes at both endpoints of each interval.
- $S_G=S_{G_1}\circ S_{G_2}$, because $k\cdot e_k=0$.

*Step 3.*
- **The $G_2$ part.** The support of the difference has measure $\le24c_0/\lambda$, its size is $\le2c_0$, and the $u_\perp$-integral is $\le2(2+\log^+\frac{2c_0}\varepsilon)$.
- **The $G_1$ part.** HSSS Theorem 1.1 (`refs/hadzic-seeger-smart-street.pdf`, p. 3, in its truncated form via Theorem 2.2) gives the bound $C\int\|D_xb\|_{h^1}$, with a universal constant. Time reversal gives the two-sided version.
- Goldberg's maximal characterization, and the layer-cake bound $\|Mg\|_1\le\|g\|_1(1+C\log^+(\|g\|_\infty/\|g\|_1))$, give $\|D_xb_{1,\eta}\|_{h^1}\le Cc_0(1+\log(1+2\lambda/c_0))$. This uses that $x(1+\log^+(A/x))$ is increasing.
- The final substitution and the bound $C(1+\log L)$ for $c_0\le1$ are correct.

*Significance.* A shear of unit cost, in any rational direction, changes the truncated Bianchini semi-norm by at most $O(\log L)$. This is in contrast to the instantaneous rate $\Theta(L)$ of HSSS §6. It does not by itself give a lower bound for mixing, since $O(\log L)$ per unit cost gives only $\operatorname{cost}\gtrsim L/\log L$ for flows made of shears alone. Cooperman's theorem already gives $L$ for those.

*Novelty.* New as far as I can tell.

### 20. Non-[PROVED] sections

§3.4 is heuristic, and §5.2 is numerical; I did not rerun `scripts/verify_elliptic_convex_and_shear_bianchini.c`.

## Entry 3 — 2026-11-26 15:29 EST (snapshot of `research.md` as of 15:26, 683 lines)

### 21. Fixes after Entry 2: checked

- **Lines 160 and 478.** "Elliptic vortices with smooth radial profile (comparable to the obstruction vortices of `refs/elliptic-vortex-approximation.pdf`)". This is accurate; it closes item 17.
- **Theorem 5.1, line 634.** The section bound is now $H_0\le\frac1{2\pi}\min(m^{-2},s^{-2})$, so the section has $L^1$ norm at most $\frac2{\pi m}$.
  - (5.2) carries the factor $\frac4\pi$.
  - The first bound now uses the Lipschitz branch: $\frac{2c_0}\pi(\frac12+\log\frac1{4\varepsilon})\le2c_0L$.
  - The bound for $G_2$ becomes $\frac{96}\pi c_0$.

  Correct; this closes item 19.
- **§5.2, item 1.** The ratios are restated against the constants of Lemma 4.1. No issue.

### 22. §5.3 [HEURISTIC]: comment

This diagnosis of where the tower of exponentials in the Neon bound (Theorem 2.5 of `refs/neon-notes.md`) comes from agrees with my reading of that proof (`~/bressan-neon-cp/referee.md`, Entry 1, item 14). The inner pigeonhole needs $N_k=B_k^2$ scales, and $B_k$ is of order $\min(\tau_k,\sigma_k)^{-2}$. This is forced by the term from the bounded part of the rank-two region, and by the switching term, whose weights have derivatives of order $1/\tau$ and $1/\sigma$. Each outer step therefore costs $\exp(\mathrm{poly}(1/y_k))$ in scale, which produces the tower.

The suggested exponential alternative ($W_{k+1}\le C(M_1)W_k$, giving a bound like $(\log L/\log\log L)^c$) is a heuristic target, not a claim. As a heuristic it is correctly labelled.

## Entry 4 — 2026-11-26 15:33 EST (snapshot of `research.md` as of 15:30, 732 lines: new §6)

### 23. Proposition 6.1 (lines 686–709): Correct

- *Step 1.* The Vitali selection uses balls of radius $\le\sqrt2$ centred in $[0,1]^2$, whose disjoint subfamily lies in $[-2,3]^2$. This gives $|\{M_2g>\lambda\}|\le225\|g\|_1/\lambda$. The layer cake up to $\|g\|_\infty$ gives $225a(1+\log(1+N_\infty/a))$.
- *Step 2.* The ray-averaging bound of Proposition 4.1 of the Neon notes, with a dyadic decomposition of $B_{2r}$, gives $\sum_m\frac{\pi(2^{1-m}r)^2}{2^{-m}r}=8\pi r$, hence $16r\,M_2$. This needs $2r\le\sqrt2$.
- *Step 3.* $f'(t)\le|\tilde b(\Psi_tu)-\tilde b(\Psi_tv)|/d$ at points of differentiability, and $f'=0$ where $d<\varepsilon$. The function $a\mapsto a(1+\log(1+M/a))$ is concave: its second derivative is $-M^2/(a(a+M)^2)$. So Jensen in $t$ is legitimate. The constant is $16\cdot2\cdot225=7200$.
- *The case $\varepsilon=0$.* The integrands converge pointwise as $\varepsilon\downarrow0$, but not necessarily monotonically. So write Fatou's lemma instead of "monotone convergence". The conclusion is unchanged.
- *Step 4.* $D_xv_\sigma=\int u(x-\sigma w)\otimes\nabla\rho_1(w)\,dw$, so $\|D_xv_\sigma\|_\infty\le U_0\|\nabla\rho_1\|_1$ for every $\sigma$.
- *Novelty.* This is the Crippa–De Lellis estimate in its maximal-function form (`refs/crippa-de-lellis.pdf`), with $\|Mg\|_1\lesssim\|g\|_1(1+\log^+(\|g\|_\infty/\|g\|_1))$, made explicit. Known in substance.

### 24. Corollary 6.2 (lines 711–719): Correct

- $1+\log(1+M_*/a)\le(1+\log M_*)(1+\log(1+1/a))$ for $M_*\ge1$, because $1+M_*/a\le M_*(1+1/a)$.
- Telescoping and the inversion are as in Theorem 2.5, with $B_0=\kappa L/(16C_*)$.
- *Scope.* This closes item 17 in a second way. The spatially mollified obstruction fields $v_\sigma$ are now covered for every $\sigma$, with a constant depending on $\log M_*$. Here $M_*=U_0\|\nabla\rho_1\|_1$ depends on the fixed ellipse and mollifier, but not on $\sigma$.
- *Caveat.* For one step of a general field with $\sup|D_xb|\le M_*$, the bound reduces to $A\gtrsim L/\log M_*$. That is the trivial Lipschitz bound. The content of the corollary is that such steps may be interleaved with vortex families and shears, at the cost of only $\log M_*$ per unit cost.

## Entry 5 — 2026-11-26 15:36 EST (snapshot of `research.md` as of 15:34, 733 lines)

### 25. Proposition 6.1, Step 3 (line 708): fixed

The limit $\varepsilon\downarrow0$ now uses Fatou's lemma; this closes the minor point in item 23. No [PROVED] item is open in `research.md` at this snapshot.

## Entry 6 — 2026-11-26 16:57 EST (snapshot of `research.md` as of 16:53, 934 lines: new §7)

§7 concerns general smooth flows, so it was checked first. It contains no unconditional lower bound for general flows. Theorem 7.2 and Proposition 7.3 are reductions, conditional on a decay rate that is not proved.

### 26. Theorem 7.1 (lines 745–772): Correct

- The displacement $D=\widehat X_1-\mathrm{id}$ is periodic.
- Step 2 of Proposition 6.1 applied to $D$ gives $d(X_1u,X_1v)\le d(u,v)(1+16M_2|D_uD|(u)+16M_2|D_uD|(v))$, and the same holds for $d_\varepsilon$.
- The weak bound $225a/\lambda$ and the layer cake give $\log(1+3600a)+3600a\log(1+\frac1{3600a})$.
- *Novelty.* This is a static statement about the map $X_1$ in $W^{1,1}$: the standard bound of $|f(x)-f(y)|$ by $|x-y|(M|\nabla f|(x)+M|\nabla f|(y))$, with weak type $(1,1)$. Known in substance.
- *Scope.* It is not controlled by $\operatorname{cost}(b)$: $\|D_u\widehat X_1-I\|_{L^1}$ can be unbounded at bounded cost, as the text itself notes at line 772.

### 27. Theorem 7.2 (lines 774–816): Correct (a conditional reduction)

*Part 1.*
- The Campanato-type chain is correct: $|(D)_{B_{m+1}}-(D)_{B_m}|\le4\cdot2^{-m}r\Lambda$, giving $|D(\hat u)-(D)_{B_r(\hat u)}|\le8\Lambda r$.
- The two comparisons with $(D)_{B_{2r}(\hat u)}$ use $\mathcal M_{\rm osc}(D)$ at $u$, with radius $2r\le\sqrt2$. The bound for $v$ uses $\mathcal M_{\rm osc}(D)$ at $v$. Total $32\Lambda r$.
- (7.2): pairs in $F_\Lambda\times F_\Lambda$ contribute $\le\log(1+32\Lambda)$. The rest has $\pi$-mass $\le2|E_\Lambda|$, with ratio $<1/\varepsilon$.

*Part 2.*
- (7.3) follows by translating to mean zero, which preserves distances.
- The four choices of $\Lambda$ ($L^{1/\beta}$, $e^{L^{1/(\gamma+1)}}$, $e^{L/(\log L)^{\gamma+1}}$, $e^{\sqrt L}$) give the stated rates. I checked each, including $\log\log\Lambda\ge\frac12\log L$ and $\log\log\log\Lambda\ge\frac12\log\log L$ for large $L$.

*Part 3.* $\|D\|_{L^2}\le\sqrt2\operatorname{cost}(b)$, and $\frac1\rho\fint|D-(D)_B|\le\frac2{\rho_0}(M_2|D|^2)^{1/2}$. The weak bound gives $1800\operatorname{cost}^2/(\Lambda^2\rho_0^2)$.

*Scope.* Every lower bound on $M(\varepsilon)$ here is conditional on a decay rate for $\eta^*(\Lambda)$. No decay of $\eta^*$ is proved, not even $\eta^*(\Lambda)\to0$. *(Updated in Entry 7: the cap near $\sqrt{L/\log L}$ applied only to the single-cutoff form. The revised layer-cake form (7.3) removes it.)* As a reformulation it is correct.

### 28. Proposition 7.3 (lines 818–831): Correct

- Splitting the time interval into pieces of cost $\le1$, and telescoping, are correct.
- $\|\mathbf 1_{A_1}\|_{\mathcal B(2\varepsilon)}\le1$.
- Averaging $|B_\varepsilon(z)\cap E_1|$ over $B_{r-\varepsilon}(x)$ gives $\fint_{B_r}\mathbf 1_{E_1}\in[\frac1{16},\frac{15}{16}]$, hence $\frac1{16}\log\frac1{8\varepsilon}$.
- $\Gamma^*(\varepsilon)\le\log\frac1{4\varepsilon}$. And $\Gamma^*(\varepsilon)\ge c_1\log L$ by the upper bound $M\le CL/\log L$.
- An elementary reduction; Theorem 5.1 shows that shears alone contribute $O(\log L)$ to $\Gamma^*$.

### 29. Proposition 7.4 (lines 837–874): Correct

- *Part 1.* $\mathcal H_\varepsilon\le4\max_kh_k$, since $|B_{s_k}|/|B_s|\le4$. Each $\int h_k=\operatorname{cost}(b)$, by area preservation and $\int\fint_{B_s(z)}g\,dz=\int g$, which is also valid on the periodic lift for $s>\frac12$. The union bound over $K_\varepsilon+1$ radii and the layer cake (7.7) are correct.
- *Part 2.* On each interval, $\partial_tJ=D_xb\,J$ with $\|J\|_{\rm op}\le1+|J-I|_F\le2$, so $1\le2\int|D_xb(t,X_tu)|dt$. The pointwise bound $m(u)\le2\int_0^1|D_xb(t,X_tu)|dt$ and (7.8) follow. Measurability is fine.
- *Novelty.* Both parts are elementary.
- *Remark on part 1.* The weak bound carries the factor $K_\varepsilon\asymp L$, so (7.7) is $O(\log(L\operatorname{cost}))$ per point. This is the same loss as the dyadic union in Theorem 2.1 of `refs/discrete-model-notes.md`.

### 30. Proposition 7.5 (lines 880–904): Correct; one citation to adjust

- *The profile.* $G$ is continuous at $\pm\frac14$ (value $\pm\varepsilon/2$), has mean zero, and has total variation $2\varepsilon$.
- *The pairing.* $T(u_1,u_2)=(-u_1,u_2-2u_1)$ preserves area, so both marginals are $\le\mathrm{Leb}$. The pairs are at distance $2\sqrt2\delta\ge2\sqrt2\varepsilon$; they are not $\varepsilon$-close, which is not needed here.
- *(7.9).* $\frac{r_1^2}{r_0^2}=1+\frac\varepsilon{2\delta}+\frac{\varepsilon^2}{8\delta^2}$ and $\log(1+x)\ge\frac23x$ for $x\le\frac12$ give $\frac1{12}\operatorname{cost}\log\frac1{8\varepsilon}$.
- *(7.10).* $\partial_t\log\tilde r_t|_{t=0}=\frac1{8\delta}$.
- *Significance.* This shows that the bound $c_0(1+\log^+(1/c_0))$ of Lemma 2.4 is sharp for small $c_0$: here $c_0=2\varepsilon$ and the stretch is $\asymp c_0L$. So any pair-stretching bound must be superlinear in the cost for small cost, as Theorem 2.1 and the earlier lemmas already are.
- *Citation (line 891).* "At $t=1$ the integrated stretch of $\tilde b$ is at most $36$ by Lemma 2.4." The displayed bound of Lemma 2.4 at $c_0=1$ is $24(2+0)=48$, not $36$. The first expression in its proof, $\log25+24\log\frac{25}{24}\approx4.2$, does give $\le36$. Please cite that expression, or write $48$.

### 31. §§7.4–7.5

- §7.4 is heuristic. Item 4 (rescaling a construction into parallel boxes leaves $\log(1/\text{period})/\text{cost}$ unchanged) is a correct calculation.
- §7.5 is numerical; I did not rerun it.

## Entry 7 — 2026-11-26 17:02 EST (snapshot of `research.md` as of 16:59, 953 lines)

### 32. Proposition 7.5, line 906: fixed

The citation now reads $48$, the displayed bound of Lemma 2.4 at $c_0=1$. This closes item 30.

### 33. Theorem 7.2, revised (lines 774–835): Correct

- **(7.2a)** is the former (7.2), with the infimum over $\Lambda$ taken.
- **(7.2b).** Take $\lambda_*=\max(\mathcal M_{\rm osc}(D)(u),\mathcal M_{\rm osc}(D)(v))$, which is finite because $D$ is smooth. Then $u,v\in F_{\lambda_*}$, so the ratio is $\le\min(1/\varepsilon,1+32\lambda_*)$. And $\min(L,\log(1+32\max(a,b)))$ is at most the sum of the two terms. The layer-cake form with $f(\lambda)=\log(1+32\lambda)$ cut at $f=L$ is correct.
- **(7.3), $\Lambda^*(\varepsilon)\le9+2\int_1^L\eta^*(e^x)\,dx$.**
  - Substituting $x=\log(1+32\lambda)$ gives $2\int_0^L\eta^*((e^x-1)/32)\,dx$, and $\eta^*$ is nonincreasing.
  - Take $a=\log32+0.02$. Then $(e^x-1)/32\ge e^{x-a}$ once $e^x\ge1/(1-e^{-0.02})\approx50.5$, that is for $x\ge x_1\approx3.92\le1+a$.
  - This gives $2(1+a)+2\int_1^L\eta^*(e^y)\,dy\approx8.97+2\int_1^L\eta^*(e^y)\,dy$.
  - So the constant $9$ is correct, with almost no slack. A sentence with this computation would help the reader.
- **Borderline lower bound.** With $\Lambda^*(\varepsilon)\ge c_0\log L$ (Proposition 1.3(2)), $\int_1^L\eta^*(e^x)\,dx\ge\frac{c_0}2\log L-\frac92$. Hence $\int_e^\infty\eta^*(\Lambda)\,d\Lambda/\Lambda=\infty$, so $\eta^*$ cannot be $O((\log\Lambda)^{-1-\delta})$. Correct, and a clean necessary condition.
- **Rates.** $\eta^*\le C/\log\Lambda$ gives $\Lambda^*\lesssim\log L$, hence $M\gtrsim L/\log L$. $\eta^*\le C\log\log\Lambda/\log\Lambda$ gives $(\log L)^2$, hence $M\gtrsim L/(\log L)^2$. $(\log\Lambda)^{-\gamma}$ with $\gamma<1$ gives $L^{1-\gamma}$, hence $M\gtrsim L^\gamma$. All checked.
- **Scope.** All of these are still conditional on decay of $\eta^*$, which is not proved. The ceiling near $\sqrt{L/\log L}$ that I noted in item 27 applied to the single-cutoff form. It no longer applies to (7.3): with the decay $\frac{\log\log\Lambda}{\log\Lambda}$ suggested in §7.4, (7.3) would give $L/(\log L)^2$. The target $L/\log L$ needs exactly the borderline decay $1/\log\Lambda$, which by the bullet above is the slowest decay still allowed up to constants. I have updated item 27 accordingly.
- **The fixed-flow estimate in §7.4, item 1** (the integral in (7.2b) for one slice of the construction is $\asymp\log L$) is labelled heuristic. I did not check it.

## Entry 8 — 2026-11-26 17:16 EST (snapshot of `research.md` as of 17:06, 1027 lines)

New: §8, with Theorem 8.1 at lines 965–1002 [PROVED], and the rewritten last sentence of the proof of (7.3) at line 827. Neither is a lower bound for general flows. Theorem 8.1 is a conditional reduction, like Theorem 7.2.

### 34. Line 827, proof of (7.3): Correct; closes my request in item 33

- On $(0,e)$: $2\int_0^e\frac{32}{1+32\lambda}\,d\lambda=2\log(1+32e)\approx8.954<9$, using $\eta^*\le1$.
- On $(e,(e^L-1)/32)$: $\frac{32}{1+32\lambda}<\frac1\lambda$, and the range lies inside $(e,e^L)$, so the substitution $\lambda=e^x$ gives $\le2\int_1^L\eta^*(e^x)\,dx$.
- This is simpler than the substitution I used in item 33, and gives the same constant $9$.

### 35. Theorem 8.1 (lines 965–1002): Correct

Notation (lines 955–961):
- $D=\widehat X_1-\mathrm{id}$ is the lifted displacement.
- $\mathcal R_{\rm conc}(D;B)$ is the least $t$ such that $|D-c|\le t$ on $\frac78$ of the disk $B$, for some vector $c$.
- $\mathcal M_{\rm conc}(D)(u)=\sup_{0<\rho\le1/8}\mathcal R_{\rm conc}(D;\overline{B_\rho(\hat u)})/\rho$.
- $E^{\rm conc}_\Lambda=\{\mathcal M_{\rm conc}>\Lambda\}$, and $\eta^*_{\rm conc}(\Lambda)$ is the supremum of $|E^{\rm conc}_\Lambda(b)|$ over smooth divergence-free $b$ with $\operatorname{cost}(b)\le1$.

*Part 1, attainment and continuity (line 994).*
- The near-optimal centres $c_n$ are bounded.
- The set of points lying in infinitely many of the sets $S_{n_k}$ has measure $\ge\limsup|S_{n_k}|\ge\frac78|B|$, by continuity from above in the finite measure space $B$. Each such point satisfies $|D-c_*|\le t_*$.
- Translating the disk by $h$ changes $\mathcal R_{\rm conc}$ by at most the modulus of continuity $\omega_D(|h|)$. Since $D$ is periodic and continuous, it is uniformly continuous.
- So each $\mathcal R_{\rm conc}(D;\overline{B_\rho(\cdot)})$ is continuous, $\mathcal M_{\rm conc}$ is lower semicontinuous, and $E^{\rm conc}_\Lambda$ is open.

*Part 1, comparison (line 994).*
- Markov's inequality with $c=(D)_B$ gives $\mathcal R_{\rm conc}\le8\fint_B|D-(D)_B|$.
- The supremum in $\mathcal M_{\rm osc}$ (line 776) runs over $\rho\le\sqrt2$, a larger range than $\rho\le\frac18$. So $\mathcal M_{\rm conc}\le8\mathcal M_{\rm osc}$ holds as stated, and $\eta^*_{\rm conc}(\Lambda)\le\eta^*(\Lambda/8)$.

*Part 1, (8.1) (line 995).*
- If $d(u,v)>\frac1{16}$: the ratio is at most $\max(\frac1{\sqrt2},\varepsilon)/\max(\frac1{16},\varepsilon)\le8\sqrt2<13\le1+12\Lambda$, since the torus has diameter $\frac1{\sqrt2}$.
- If $r=d(u,v)\le\frac1{16}$, every radius used ($2^{-m}r$ and $2r$) is $\le\frac18$. So membership in $F^{\rm conc}_\Lambda$ gives the concentration bound at each of them.
- Consecutive disks $B_{m+1}\subset B_m$: the bad sets have relative measure $\le\frac12+\frac18<1$ in $B_{m+1}$. So the good sets meet, and $|c_{m+1}-c_m|\le\frac32\Lambda2^{-m}r$. Summing gives $|D(\hat u)-c_0|\le3\Lambda r$, and $c_m\to D(\hat u)$ by continuity.
- The same holds for $\hat v$.
- Both $B_r(\hat u)$ and $B_r(\hat v)$ lie in $B_{2r}(\hat u)$, because $|\hat v-\hat u|=r$, and each has a quarter of its area. Bad relative measure $\le\frac12+\frac18$ again, so each centre is within $3\Lambda r$ of $c_*$.
- Total: $|D(\hat v)-D(\hat u)|\le12\Lambda r$, so $|\widehat X_1\hat v-\widehat X_1\hat u|\le(1+12\Lambda)r$. Taking $\max(\cdot,\varepsilon)$ preserves the bound, since $1+12\Lambda\ge1$.

*Part 1, (8.2) (line 995).*
- Take $\Lambda=\max(\tilde m(u),\tilde m(v))$, where $\tilde m=\max(1,\mathcal M_{\rm conc})$. The log-ratio is $\le\min(L,\log(1+12\Lambda))$, which is at most the sum of the two one-point terms.
- Layer cake with $s=\log(1+12\lambda)$, split at $\lambda=e$:
  - below $e$: $2\log(1+12e)\approx7.03<8$;
  - above $e$: $\{\tilde m>\lambda\}=E^{\rm conc}_\lambda$ and $\frac{12}{1+12\lambda}<\frac1\lambda$, which gives $2\int_1^L\eta^*_{\rm conc}(e^x)\,dx$.
- The structure is that of (7.3), which I checked in items 33–34.

*Part 2, (8.3) (lines 996–1000).*
- For $0<|h|\le\rho$: $\mathbf 1\{|D(\hat u+h)-D(\hat u)|>\rho\}\le\min(|D(\hat u+h)-D(\hat u)|/|h|,1)$.
- Proposition 4.1 of `refs/neon-notes.md` is (4.1), $\int\min(|X_1(u+h)-X_1(u)-h|/|h|,1)\,du\le16\operatorname{cost}(b)$ for $0<|h|\le\frac18$. I checked it as Correct in `~/bressan-neon-cp/referee.md`. Its integrand is the same quantity, since $X_1(u+h)-X_1(u)-h=D(u+h)-D(u)$.
- Averaging over $h$, then testing $c=D(\hat u)$ and applying Markov's inequality at level $\frac18$, gives $128\operatorname{cost}(b)$.

*Part 3, the Vitali selection, (8.4) (line 1001).*
- Inner regularity gives a compact $K$. Each point of $K$ has an open disk with $\mathcal R_{\rm conc}>\Lambda\rho$; take a finite subcover.
- The greedy selection by decreasing radius uses only the triangle inequality for the torus distance. It gives $K\subset\bigcup B_{3\rho_j}(u_j)$.
- Since $3\rho_j\le\frac38<\frac12$, each tripled disk is embedded, with area $9\pi\rho_j^2$. So $\sum|B_{\rho_j}|\ge\frac{9\alpha}{10\cdot9}=\frac\alpha{10}$.
- Disjointness and area preservation give $\sum_j\int_{B_{\rho_j}}g_{\rm Lag}\le\operatorname{cost}(b)$, where $g_{\rm Lag}(u)=\int_0^1|D_xb(t,X_tu)|_F\,dt$. Averaging then gives (8.4) for one of the selected disks.

*Part 3, the two separated sets, (8.5) (line 1002).*
- Take medians $m_1,m_2$ of the coordinates of $D$ on $B_*$. Since $\mathcal R_{\rm conc}(D;B_*)>\Lambda\rho$, the vector $c_0=(m_1,m_2)$ fails. So the set where $|D_i-m_i|\le\Lambda\rho/\sqrt2$ for both $i$ has measure $<\frac78|B_*|$, and some coordinate $i$ has an exceedance set of measure $>\frac1{16}|B_*|$.
- One of its two sides has measure $>\frac1{32}|B_*|$. Pair it with the opposite half-median set, of measure $\ge\frac12|B_*|$.
- Pointwise, $\widehat X_{1,i}(\zeta_+)-\widehat X_{1,i}(\zeta_-)>(\Lambda/\sqrt2-2)\rho$. The bound holds for every pair, so it holds for the infimum minus the supremum with $\ge$.
- $\Lambda/\sqrt2-2>\Lambda/3$ if and only if $\Lambda>2/(\frac1{\sqrt2}-\frac13)\approx5.35$, so $\Lambda\ge6$ suffices.

*Scope.*
1. (8.2) moves the open problem to the decay of $\eta^*_{\rm conc}$; it does not prove any decay. The necessary condition of item 33 carries over: since $\Lambda^*(\varepsilon)\ge c_0\log L$ (Proposition 1.3(2)), $\int_1^L\eta^*_{\rm conc}(e^x)\,dx\ge\frac{c_0}2\log L-4$. So $\eta^*_{\rm conc}$ cannot decay faster than $1/\log\Lambda$ either. The target $L/\log L$ again needs exactly that borderline decay. The gain over (7.3) is that $\eta^*_{\rm conc}\le\eta^*(\cdot/8)$, and thin sets no longer count.
2. (8.3) is at threshold $1$ only. Its proof gives no decay in the threshold, because the integrand of Proposition 4.1 is truncated at $1$. Moreover $E^{\rm conc}_\Lambda$ takes a supremum over radii, and a union bound over the $\asymp L$ dyadic radii gives only $O(L\operatorname{cost})$. So (8.3) says nothing about $\eta^*_{\rm conc}(\Lambda)$ for large $\Lambda$. The words "scale-invariant single-radius rigidity" are accurate; the heading of §8 should not suggest more.
3. Part 3 is a conjunction of (8.4) and (8.5) in one disk, not a dichotomy. Calling it a "dichotomy" (heading and line 981) is a misnomer only.

*Novelty.* The ingredients (concentration radius, Campanato-type telescoping, Vitali covering) are standard. The specific reduction is new as far as I can tell.

*§8.2* is labelled heuristic; I did not check it. *§8.3*: the reported numbers are consistent with a direct computation. The strip occupies at most a fraction $2w/(\pi\rho)\approx0.085<\frac18$ of each disk of radius $\rho=0.06$. So $D$ is constant on more than $\frac78$ of each disk, and $\mathcal R_{\rm conc}=0$.

## Entry 9 — 2026-11-26 17:55 EST (snapshot of `research.md` as of 17:49, 1227 lines)

New: §9 (lines 1020–1218). Revised: the §8 headings (lines 946, 952, 981). No lower bound for general flows is claimed. §9 shows that the reduction of Theorem 7.2 is empty, and limits the reduction of Theorem 8.1.

### 36. §8 headings: fixed

"Scale-invariant single-radius rigidity" is now "threshold-one single-radius bound", and "dichotomy" is now "witness". This closes my remarks 2–3 in item 35.

### 37. Lemmas 9.1a–9.1b and Theorem 9.1 (lines 1033–1096): Correct

*Lemma 9.1a.*
- On $B_1$, $\nabla^\perp\phi_e=e$. So the field $\ell\alpha(t)(\nabla^\perp\phi_e)((x-\gamma(t))/r)$ carries $\overline{B_r(p)}$ rigidly along the segment.
- It is divergence-free, has spatial mean $0$, and costs $\ell\alpha(t)\,r^{-1}\cdot r^2C_\phi$ per unit time, so $C_\phi r\ell$ in total.

*Lemma 9.1b.* I checked every clearance.
- Initial centres have $|p_i|\ge L/(2m)\ge10mr$, and target centres have $3r\le|q_i|<3mr$.
- Seg 1: $\ge76r$. Seg 2: $\ge4r$ from the column of the moving disk.
- Seg 3: $\ge6r$ from parked disks of the same row. This uses the processing order: right half by increasing $a$, then left half by decreasing $a$.
- Each path keeps distance $>3r$ from all other disk centres, so its $2r$-tube misses every other disk.
- The tubes lie in $Q$, since $|x|,|y|\le L/2-36r$. Each path has length $<3L$.

*Theorem 9.1, the gather.*
- $N=2m^3$ is even, so the grid of centres $\frac{2I-1}{2N}$ is invariant under the shift by $(0,\frac12)$. That shift maps the configuration in $Q_{\alpha,0}$ onto that in $Q_{\alpha,1}$, which gives $\widehat G(z+(0,\frac12))=\widehat G(z)+(0,\frac12)$.
- The conditions $20m^2r_i\le L_{i+1}$ reduce to $m^{1/4}\ge1000$.
- Stage costs per quadrant: $\frac32,\frac{15}2,\frac{75}2$ (times $C_\phi m^{-1/4}$), so $186C_\phi m^{-1/4}$ in total.

*The swap.*
- The three moves keep the parked disk at horizontal distance $4R_3$ from the vertical paths, and $4R_3>2R_3+R_3$.
- The support has area $<16R_3$, and the cost is $\le2C_\phi R_3(1+8R_3)$.

*The map.*
- $\widehat X_1=\widehat G^{-1}\widehat S\widehat G$. On the tiny disks of $Q_{\alpha,0}$, $\widehat S$ adds $(0,\frac12)$, and by the shift symmetry this conjugates to $D=(0,\frac12)$. On those of $Q_{\alpha,1}$, $D=(0,-\frac12)$.
- $D=0$ off $\widehat G^{-1}(U_S)$, a set of area $<2000m^{-5/4}$.

*The oscillation.*
- Take $\rho=2/N$. Every $\hat u$ is within $1/(\sqrt2N)$ of a grid centre, so a disk of radius $w$ on which $|D|=\frac12$ lies in $B_\rho(\hat u)$.
- Outside a set of area $<4000m^{-5/4}$ (Fubini and Markov), at least half of $B_\rho(\hat u)$ has $D=0$.
- The two cases $|\bar c|\ge\frac14$ and $|\bar c|<\frac14$ give $\fint|D-\bar c|\ge\min(\frac18,\frac{w^2}{4\rho^2})=\frac{w^2}{4\rho^2}$. Hence $\mathcal M_{\rm osc}(D)\ge\frac{w^2}{4\rho^3}=\frac14m^{1/2}$.
- The side claim on $\mathcal M_{\rm conc}$ uses the weak bound with constant $225$ of Proposition 6.1 Step 1, at level $\frac18$. Correct.

*Consequences.* (9.1) $\eta^*\equiv1$ and (9.2) follow.
- So (7.3) gives only $\Lambda^*(\varepsilon)\le9+2(L-1)$, which is empty: the route through $\eta^*$ is closed.
- This is consistent with the necessary condition of item 33.
- It also refutes the heuristic of §7.4 item 1 for $\mathcal M_{\rm osc}$, and that should be marked there.

*Rerun.* I recompiled and reran `scripts/verify_oscillation_and_shear_turning.c` (in my scratchpad, about $3$ s). Every printed number in §9.5 reproduces, for example $C_\phi=39.848$, the fractions $1.000,1.000,0.990,0.973$, and the cost bound $0.1482$ at $m=10^{20}$.

*Novelty.* New as far as I can tell. The mechanism, moving many tiny disks far at small total cost, also shows that no maximal function of $D$ built from averages, without truncation, can decay at unit cost.

### 38. Theorem 9.2 (lines 1104–1129): Correct

*The sublist $W_*$ of `refs/sweeping-parallel-bands.tex` §3.*
- I checked against Lemma 2 there (lines 119–138) that Steps 1–4 apply to the sublist. For every column $I\subset I_*$, all shears with labels in $(t_1,t_2)$ are kept, because $t_2<2/B$. The other steps only use that the remaining maps form a subset.
- Every column of $I_*$ has $e\le1/B\le1-2\ell$, so it has exchanges. The exchange partner $P_I$ may lie outside $I_*$. After Step 2 only vertical translations remain, so $W_*(I_*)=I_*$, and (1) of that paper gives $\mathbf 1_{A_1}(W_*z)=\mathbf 1_{A_h}(z)$ on $I_*$.

*Cost.* Shears: $\frac2{B\tau}\cdot2B\tau=4$. Turns: $C_1/B$ per width over $B$ widths. So the total is bounded independently of $B$, and the flow splits into $M_*=\lceil C_*\rceil$ pieces of unit cost.

*The contradiction.*
- $|(A_1\cap I_*)\setminus S_{\rm int}|=\frac1{32B}$. With $\rho=4h$, the stripe fractions in each disk are $\ge\frac12-\frac1{8\pi}>\frac7{16}$.
- $|\mathrm{Bad}|<\frac1{16B}$, and Markov leaves a point $u\in I_*^\circ$ whose disk meets both good sets outside $\mathcal E_\Lambda$.
- Iterating (8.1) over the $M_*$ unit-cost pieces, then letting $\varepsilon\to0$ (legitimate for fixed distinct points), gives $d(Y\zeta_+,Y\zeta_-)\le(1+12\Lambda)^{M_*}8B^{-B}<\frac1{64}$. But the two images are $\ge\frac1{64}$ apart in the vertical direction.
- The minimal admissible $B$ satisfies $(B-4)\log(B-4)\lesssim M_*\log\Lambda$, which gives (9.3).
- Integrating, $2\int_1^L\eta^*_{\rm conc}(e^x)\,dx\gtrsim(\log L)^2$.

*Consequence.* With Proposition 1.3, any bound obtained from (8.2) alone is at most $M(\varepsilon)\gtrsim L/(\log L)^2$. This strengthens the necessary condition I noted in item 35 ($\eta^*_{\rm conc}$ cannot decay faster than $1/\log\Lambda$) to the lower bound $\frac{\log\log\Lambda}{\log\Lambda}$. The fixed-flow form at the end of §9.4, which bounds $\int\min(L,\log(1+12\tilde m))$ for each unit-cost flow separately, is not affected. It remains an open target. New.

### 39. Theorem 9.3 (lines 1137–1182): Correct

*Part 1.*
- (9.4): with $e=Jn$ one has $e\otimes n-n\otimes e=J$. Then $D_xv=JD^2\psi=(\lambda_1-\lambda_2)e\otimes n+\lambda_2J$. Its singular values are $|\lambda_1|$ and $|\lambda_2|$.
- I checked the Codazzi identities (9.5).
- The rigidity: if $\lambda_2\equiv0$, the lines in direction $e$ are straight; $\kappa'=-\kappa^2$ and $\lambda_1'=-\lambda_1\kappa$ along them. Boundedness then forces $\kappa=0$, so $D^2\psi$ is constant on whole lines. Two non-parallel such lines would meet, so $e$ is constant. An irrational direction is excluded by density together with $\int D_xv=0$.
- This is the periodic case of the classical theorem of Hartman and Nirenberg (1959): solutions of $\det D^2\psi=0$ on $\mathbb R^2$ are functions of one linear variable plus affine terms. Please cite it.

*Part 2(a).*
- The singular values of $\omega(r)Jz$ are $|\omega+r\omega'|$ and $|\omega|$, so $\int|\lambda_2|\le4\pi r_0\mu\omega_0$.
- $\operatorname{cost}\ge2\pi\int|(r^2\omega)'|\,dr\ge4\pi r_0^2\omega_0$. So even $\frac\mu{r_0}\operatorname{cost}$ bounds it, better than the stated $\frac{2\mu}{r_0}\operatorname{cost}$.

*Part 2(b).*
- Euler's identities give $M_pz=(\chi+2H_p\chi')\nabla H_p$, $|\nabla H_p|\le1$ and $|z|\ge\sqrt{\alpha_0}$. So $|\lambda_2|\le C_\chi$.
- Off the diagonal wedges, $\rho^{2p-2}\le p^{-3}$ because $2p-2\ge\frac32p$. Then $|\partial_2H_p|\le p^{-3}$ and $|\partial_{22}H_p|,|\partial_{12}H_p|<p^{-1}$. Testing $u=e_2$ gives $(\sqrt2+\|\chi'\|_\infty)/p$.
- The 8 wedges have total area $4\delta_p=8\log p/p$. This gives (9.7).
- (9.8): the affine conjugation has aspect ratio $\le2$, and vertical shears have $\lambda_2=0$. The turn costs in `refs/sweeping-parallel-bands.tex` are uniform in $p$, as also checked in `~/bressan-construct/referee.md` item 1.

*Significance.*
- The $L^1$ mass of the smaller singular value cannot replace the cost of turning the shear direction: the construction can be realized with this mass $<\delta$.
- This also bears on Corollary 6.3 of `~/bressan-neon-cp/research.md`, whose phases of rank two at all scales need $|\det U|\ge\gamma$ on almost all gradient mass. By (9.7), the turns with large $p$ fail that badly.

### 40. Proposition 9.4 (lines 1186–1192): Correct

- $b_1=v_1(t,z_1)$, so $\widehat X_{t,1}$ is a one-dimensional flow, and $\partial_{u_2}\widehat X_{t,2}=(\partial_{u_1}\widehat X_{t,1})^{-1}$.
- In Duhamel's formula for $\partial_{u_1}\widehat X_{1,2}$, the change of variables $\xi=\widehat X_{s,1}(u_1)$ absorbs the Jacobian. This gives $\int|\partial_{u_1}\widehat X_{1,2}|\le Me^{2M}+e^MA_{\rm sh}$.
- The $L^1$ Poincaré inequality on disks (constant $\le1$ by Acosta–Durán for convex sets, so $2$ is safe), Proposition 6.1 Step 1 and Theorem 8.1(1) give $3600\|D\widehat X_1-I\|_1/\Lambda$.
- Elementary.

### 41. §9.4 [HEURISTIC] and §9.5 [NUMERICAL]

§9.4 summarizes accurately what §§8–9 prove: the routes through $\eta^*$ and through the $L^1$ mass of $\lambda_2$ are closed; through $\eta^*_{\rm conc}$, at most $L/(\log L)^2$; the fixed-flow form is open. §9.5: rerun, see item 37.

## Entry 10 — 2026-11-26 18:25 EST (snapshot of `research.md` as of 18:19, 1345 lines)

New: §10 (lines 1219–1335). Revised: line 927 and lines 1151–1155. No lower bound for general flows is claimed. §10 proves a structural dichotomy (Theorem 10.1) and checks the fixed-flow target on four benchmark classes (Theorem 10.2).

### 42. Revisions at lines 927 and 1151–1155: fixed

- Line 927 (§7.4 item 1) now records that Theorem 9.1 refutes the heuristic for $\mathcal M_{\rm osc}$.
- Theorem 9.3(1) now cites Hartman–Nirenberg.
- Theorem 9.3(2a) now has $\operatorname{cost}(v_\mu)\ge4\pi r_0^2\omega_0$ and the bound $\frac\mu{r_0}\operatorname{cost}$.

This closes my requests in items 37 and 39.

### 43. Theorem 10.1 (lines 1239–1269): Correct

- The two sets $A_\pm$ come from the median argument of Theorem 8.1(3). They have relative measure $\ge\frac1{32}$ and are separated by $\ge\frac\Lambda3\rho$ in one coordinate.
- Gronwall gives $\|D\widehat X_1(\zeta)\|_{\rm op}\le e^{g_{\rm Lag}(\zeta)}$. So a segment of length $\le2\rho$ on which $g_{\rm Lag}\le\log\frac\Lambda7$ moves its endpoints apart by $\le\frac27\Lambda\rho<\frac13\Lambda\rho$. Hence every segment from $A_-$ to $A_+$ reaches $g_{\rm Lag}>\log\frac\Lambda7$.
- Alternative 1 gives (10.1) at once. Combined with (8.4) on the low-budget disk, it gives $|E^{\rm conc}_\Lambda|\le640\operatorname{cost}/\log(\Lambda/8)$.
- Alternative 2: removing $C_*$ leaves relative measure $\ge\frac1{64}$ on each side. Since $g_{\rm Lag}$ is Lipschitz, every such segment meets the level set $L_\gamma$, by the intermediate value theorem.
- The integral-geometric computation is right. In the parametrization $x=\hat u_0+se_\theta^\perp+ue_\theta$, $y=\hat u_0+se_\theta^\perp+ve_\theta$, one has $dx\,dy=(v-u)\,ds\,du\,dv\,d\theta$, and $\iint_{u<v}(v-u)=\frac43\rho^3$.
- This gives $\mathcal P_1(L_\gamma)\ge\frac{3\pi}{32768}\rho\approx0.0002876\rho>\frac\rho{3500}$ (narrowly), and $\mathcal H^1\ge\mathcal P_1$ because projections are $1$-Lipschitz.
- The coarea formula gives $\frac{\log(8/7)}{3500}>\frac1{27000}$.

*Scope.* This is a dichotomy, not a decay bound. Alternative 2, a thin collar where $g_{\rm Lag}$ is large, does occur at unit cost: Proposition 7.2 of `~/bressan-neon-cp/research.md` (checked there as Correct, Entry 11, item 61) has $g_{\rm Lag}$ up to $\frac1{2\rho}$ on a collar of relative area $<0.08$. So, as §10.3 says, a general theorem would have to handle the severed case. Theorem 10.1 makes your §8.2 heuristic rigorous. New as far as I can tell.

### 44. Theorem 10.2 (lines 1277–1311): Correct

*Part 1.*
- (10.4): $D$ is continuous and two-valued off $\hat S$, so it is constant on each disk that misses $\hat S$.
- When $S$ occupies at most $\frac18$ of a disk, the midpoint $c=\frac{c_1+c_2}2$ gives $\mathcal R_{\rm conc}\le\frac{\Delta_0}2$.
- (10.5): $|U_{\rm near}|\le(12k+1)W$, and $2\rho W\le\frac{\rho^2}3<\frac\pi8\rho^2$ once $\rho\ge6W$.
- The endpoint integrals use $\int_0^1\log(1+\frac{12}\sigma)\,d\sigma=13\log13-12\log12\approx3.53<4$.

*Part 2(a).*
- A unit-cost slice executes only the maps with labels in a window of width $\le\frac1{2B}+2\tau<\frac1B$, because each shear costs $2B\tau$ and consecutive labels are $\tau$ apart.
- Every column map in the window, including the partner strip $P_I$ of an exchange, lies within $\frac2B$ of the window.
- The smoothed shears have their second jump at $x=0$, covered by $S_{m,2}$. Outside the two strips, the slice is the identity on one side and a vertical translation by $\le\frac12$ on the other.
- So (10.5) with $k=2$, $W<\frac6n$, $\Delta_0\le\frac12$ gives $\log13+150\log n+4$. Since $L\asymp n\log n$ for this construction, $\log n\lesssim\log L$.

*Part 2(b).*
- $\widehat X_1(z)=R_{\omega(|z|)}z$, so $D\widehat X_1-I=(R_\omega-I)+r\omega'(JR_\omega e_r)\otimes e_r$.
- With $|R_\omega-I|_F\le\sqrt2|\omega|$ and Cauchy–Schwarz against the singular values $|\omega+r\omega'|,|\omega|$ of $D_xb$, the constant is $\sqrt{4+2\sqrt2}<3$. So $\|D\widehat X_1-I\|_1\le3\operatorname{cost}$, independent of the thickness.
- The rest follows as in Proposition 9.4: weak bound $3600a/\Lambda$, and $\mathcal I_{\rm conc}\le\log13+\log(1+3600a)+1<14$.

*Parts 2(c)–(d).* Immediate from Proposition 9.4 and Theorem 9.1(1).

*Scope.* The fixed-flow inequality $\mathcal I_{\rm conc}(b;L)\le C(1+\log L)$ is now proved on these four classes. It remains open in general. The steady-vortex bound in (b) is a clean new fact. The other parts are elementary consequences of earlier results.

### 45. §10.3 [HEURISTIC] and §10.4 [NUMERICAL]

- §10.3 is labelled heuristic. I did not check it.
- I recompiled and reran `scripts/verify_favard_coarea_and_fixed_flow_conc.c` (in my scratchpad, $8$ s). Every number in §10.4 reproduces: $\mathcal P_1/\rho=1.2732$ ($=4/\pi$, as expected for a straight level set), the ratios $0.9715$–$0.9800$, the saddle values $2.58$–$2.77$, and the envelope ratios $32.06,46.06,48.25,49.86$.
- In Test 2 the vortex has cost about $7$, not $\le1$. The ratio tested is scale-invariant, so this does not matter.

## Entry 11 — 2026-11-26 18:39 EST (snapshot of `research.md` as of 18:36, 1453 lines)

New: §11 (lines 1336–1443), on Neon's single-shift tail $\omega_*(R)$ (Theorem 7.3 of `~/bressan-neon-cp/research.md`, checked there in Entry 12, item 65). No lower bound for general flows is claimed.

### 46. Theorem 11.1 (lines 1353–1371): Correct

*Part 1.*
- For $|h|\le\rho$, $|D(\hat u+h)-D(\hat u)|>(R+1)\rho$ implies $|\widehat X_1(\hat u+h)-\widehat X_1(\hat u)|>R|h|$.
- Averaging over $h\in\overline{B_\rho(0)}$, then Markov at level $\frac18$ with $c=D(\hat u)$, gives (11.1).
- The claim about the dipole flows is immediate: if $D=0$ at both points, the difference is exactly $h$.

*Part 2.*
- This is the same statement and the same argument as Neon's Proposition 7.5(2) (`~/bressan-neon-cp/research.md`, lines 2090–2129, posted at 18:35; checked there in Entry 14, item 69): your Theorem 9.2 combined with Neon's disk-overlap induction.
- I checked it again here: $r_{M_*}<\frac1{64}$, $|\mathcal E_R|\le8M_*\omega_*(R)$, and then the contradiction exactly as in Theorem 9.2.
- Please cite Neon's Proposition 7.5(2) as the same result.
- The Jensen remark is right. $\frac{\log x}x$ is convex for $x\ge e^{3/2}$, so varying the thresholds over the slabs cannot beat what a single threshold gives. If $\omega_*$ were exactly of order $\frac{\log\log R}{\log R}$, the constraints are satisfiable at $N\asymp\sqrt{L/\log L}$.

### 47. Theorem 11.2 (lines 1379–1402): Correct

*Part 1.*
- For $u\in\Omega_{R,h}$: $R|h|<|h|\int_0^1|\partial_{e_h}\widehat X_1(\hat u+\theta h)|\,d\theta\le|h|\max e^{g_{\rm Lag}}$. So $g_{\rm Lag}>\log R$ somewhere on the segment.
- $g_{\rm Lag}-1\le\tilde g\le g_{\rm Lag}$, and $\tilde g$ is smooth. Markov gives $|B_{\rm bulk}|\le\frac{2\operatorname{cost}}{\log R-1}$.
- Off $B_{\rm bulk}$, the intermediate value theorem puts $u=w-\tau e_h$ with $w\in\Sigma_\gamma$ and $\tau\in(0,|h|)$. The map $\Psi(w,\tau)=w-\tau e_h$ has Jacobian $|e_h\cdot\nu_\gamma|$, which gives (11.3a). The coarea formula gives (11.3b).

*Part 2 (the fine comb).*
- $2M$ transition layers, each of jump $\frac1{4M}$: cost $\frac12$. And $|D(\hat u+h)-D(\hat u)|\le\frac1{4M}\le\frac{|h|}4$, so $\Omega_{R,h}=\emptyset$.
- $\tilde g=\sqrt{G'(z_1)^2+1}-1$ peaks at $\sqrt{16(\log R)^2+1}-1>\log R-1$ in each layer, and $\chi'$ is unimodal. So each level in the range gives $4M$ vertical circles, and $|h|\cdot4M\ge4$.
- So the bound (11.3) cannot by itself prove decay of $\omega_*$. Together with Theorem 10.1, this shows that the length of level sets of $g_{\rm Lag}$ is not the right quantity.

### 48. Proposition 11.3 (lines 1410–1431): Correct

*Part 1.*
- Moving frame; $\|D\|_2\le\sqrt2\operatorname{cost}$ (Lemma 2.4 of the Neon notes, via Theorem 7.2(3)); and $R-1\ge R/2$. Chebyshev then gives (11.4).
- At unit cost this settles all shifts $|h|\ge\frac8R\sqrt{\log R/\log\log R}$, much smaller than the range $|h|\ge\sqrt c$ of Neon's Theorem 7.4(3).
- It is consistent with the lower bound (11.2), whose example uses $|h|\sim B^{-B}\ll1/R$.

*Part 2.*
- The intervals $I_k(u)=(\alpha_k,\sigma_k)$ are disjoint, because $\alpha_k\ge\sigma_{k-1}$. On $I_k$, $|w_h|\in(r_{k-1},r_k)$ and $\int_{I_k}\partial_t\log|w_h|=\ln2$.
- The disk-ray estimate $|f(x)-f(y)|\le\frac2\pi\big(\int_{B_s(x)}\frac{|Df|}{|x-\zeta|}+\int_{B_s(y)}\frac{|Df|}{|y-\zeta|}\big)$ for $|x-y|=s\le r_k$, divided by $r_{k-1}=r_k/2$, gives the constant $\frac4{\pi r_k}$.
- After the change of variables $x=X_tu$ (area-preserving), the sets $S_k(t)$ are disjoint in $k$. So $\|W\|_\infty\le8K$, $\|W\|_1\le8\alpha$, and interpolation with Hölder gives (11.5).
- Consequence: an $L^p$ part with $\int\|\phi\|_p\le C$ forces $\alpha\lesssim C^pK^{1-p}$. The singular part gives only $\alpha\lesssim\|E\|_{L^1}$, so no decay comes from it, as stated.

### 49. §11.4 [NUMERICAL]

I recompiled and reran `scripts/verify_single_shift_omega.c` (in my scratchpad, under $1$ s). Every number in §11.4 reproduces: $|\Omega_{R,h}|\approx0.92/B$–$0.93/B$, the dipole values $0.1648,0.0590,0.0220$, $0.00860\le0.016\le0.689$, the comb value $4.000$, and $0.0936\le20.32$.

## Entry 12 — 2026-11-26 19:12 EST (snapshot of `research.md` as of 19:08, 1560 lines)

New: §12 (lines 1444–1549). Revised: line 1360, which now cites Neon's Proposition 7.5(2); this closes my request in item 46. No lower bound for general flows is claimed. Theorem 12.2 is a conditional reduction.

### 50. Lemma 12.1 (lines 1460–1482): Correct

- $|v(\hat z_0')-v(\hat z_0)|\le\fint_{\mathcal R}|v-v(\hat z_0)|+\fint_{\mathcal R}|v-v(\hat z_0')|$, and $\mathcal R\subset\hat p+\widetilde{\mathcal R}_0$.
- $|Dv(\zeta)x|\le f|x\cdot n|+|\widetilde E||x|$.
- Substituting $\zeta=\hat p+\vartheta(z-\hat p)$, with $z\in\hat p+\widetilde{\mathcal R}_0$ if and only if $\vartheta\ge\vartheta_{\min}(\zeta-\hat p)$, and using $\int_{\vartheta_{\min}}^1\vartheta^{-3}\le\frac1{2\vartheta_{\min}^2}$, gives (12.2).
- Norms: $\int_{[-1,1]^2}|y_2|/\max(|y_1|,|y_2|)^2=4(\frac12+1)=6$ and $\int_{[-1,1]^2}1/\max=8$. So $\|K_{\rm sh}\|_1=\frac{27}{64}\cdot6\,\eta_0r=\frac{81}{32}\eta_0r$ and $\|K_{\rm err}\|_1\le\frac{27\sqrt2}8r$.

### 51. Theorem 12.2 (lines 1490–1529): Part 1 Correct; Part 2 correct after a stated local fix (conditional reduction)

*Part 1.*
- *Setup.* For $R\ge2^{40}$, $\frac8R\sqrt{\log R/\log\log R}<\frac1{8\sqrt R}$. The blocks $\mathcal K_j$ satisfy $\sigma_j/\sigma_j'=\frac{M_0}{c_0}2^{K_*}$, $\sigma_j'/\sigma_{j+1}=\frac{c_0}{M_0}2^{m_{\rm pad}}\ge2$ and $\sigma_1\le\frac1{1000(\beta+2)}$. Monotonicity of $\mathcal M_{\rm sp}$ then gives the pigeonhole.
- *Sub-$\sigma'$ error.* $\|b-b_{\sigma'}\|_1\le\sqrt\pi\sigma'\|D_xb\|_1$. The geometric sum over $r_{k-1}\ge M_0\sigma'$ gives $\frac{8c}{M_0}$.
- *Gaussian tail and Harnack comparisons.*
  - $s_0\le\sigma^2$ gives tail $\le e^{-\beta^2/4}=\Lambda_0^{-1}$. With $W+W'\le16K_*$ this gives $\frac{16K_*c}{\Lambda_0}$.
  - $\bar p\in[G,2G]$ on $B_{(\beta+2)\sigma}$, and $G(y)/G(y+y_1)\le e^{(2|y||y_1|+|y_1|^2)/(3\sigma^2)}<1.11$ for $|y|\le\beta\sigma$, $|y_1|\le\frac{2\sigma}{15\beta}$. Hence $\bar p(y)\le4\bar p(y+y_1)$.
- *Zero set.* $\int(|F|*\bar p-|\bar F|)=\mathcal M_{\rm sp}(\sigma')-\mathcal M_{\rm sp}(\sigma)\le c/J$, which gives $\frac{64K_*c}J$.
- *Bounded rank-two part.*
  - The bound $\bar\phi$ does not depend on $x$ or $i$, as in Neon's Theorem 6.2 Step 3 (checked in `~/bressan-neon-cp/referee.md` item 53).
  - The Prop. 11.3(2) estimate already includes the division by $r_{k-1}$: $\frac4{\pi r_k}\int_{B_{r_k}(p)}\frac{\bar\phi}{|\zeta-p|}\le\frac4{\pi r_k}\cdot8\bar\phi(p)\cdot2\pi r_k=64\bar\phi(p)$.
  - Disjointness of the $I_k(u)$ in $k$ removes $K_*$, which gives $128\iint\bar\phi=\frac{512000\pi(\beta+2)^2}{\gamma^{5/2}}c$.
- *Residual rank-two part.* I compared it with `refs/explicit-lower-bound.tex` §6.5 (lines 495–510). The factor $\frac2{3\pi\sigma^2}\cdot16K_*$ replaces that paper's shift factor. $e^{(\beta+2)^2/3}\le\Lambda_0^2$ holds because $\log\Lambda_0\ge25$. Jensen with the perspective function $\omega$ gives $\frac{3\sqrt2c}{J^{1/4}}$, and $\frac{32}{3\pi}\cdot581\cdot315\cdot4\pi\cdot3\sqrt2\approx3.3\cdot10^7<4\cdot10^7$.
- *Near-rank-one part.* $F=f_{t,x}e\otimes n+\widetilde E$ with $|\widetilde E|\le|E|+5\gamma|F|$. On the aligned set, Lemma 12.1 with $|w_h|<r_k$ applies. The kernel supports lie within $4r_k$ of $X_tu$, so $\bar p(X_tu-x)\le4\bar p(\zeta-x)$. Each $k$ costs $\frac8{r_k}\cdot2\cdot3\eta_0r_k$, which gives $48\eta_0K_*$ and $80K_*$.

*Part 2, the local fix.*
- The proof says $\frac{2\cdot10^6(\beta+2)^2}{\gamma^{5/2}}<7\cdot10^{18}\alpha^{-5/2}(\log\frac e\alpha)^2\le0.07\,\alpha K_*$. But $K_*=\lceil10^{19}\alpha^{-7/2}(\log\frac e\alpha)^2\rceil$ gives only $0.07\alpha K_*\approx7\cdot10^{17}\alpha^{-5/2}(\log\frac e\alpha)^2$, a factor $10$ short.
- Concretely, at $\alpha=1$: $\Lambda_0\approx4\cdot10^{21}$, $(\beta+2)^2\approx264$. The rank-two term is $\approx5.3\cdot10^{18}\approx0.53\,\alpha K_*$, and the bracket is $\approx0.75\,\alpha K_*>\frac12\ln2\,\alpha K_*$.
- My script check: the ratio (rank-two term)/$(\alpha K_*)$, computed with your bound $(\beta+2)^2<350\log\frac e\alpha$, is $0.70,0.41,0.21,0.13$ at $\alpha=1,0.5,0.1,0.01$. It drops below $0.07$ only for $\alpha\lesssim e^{-9}$.
- *Repair:* take $K_*=\lceil10^{21}\alpha^{-7/2}(\log\frac e\alpha)^2\rceil$. Then the rank-two term is $\le0.008\alpha K_*$, $\Lambda_0\le10^{24}\alpha^{-9/2}(\log\frac e\alpha)^2$, and the residual term needs $J=\lceil10^{256}\alpha^{-46}(\log\frac e\alpha)^{16}\rceil$. Then $2JK_*\le4\cdot10^{289}\alpha^{-51}$, still far below $\frac12\log_2R-1$ when $\alpha\ge10^6(\log R)^{-1/51}$, because that gives $\log R\ge10^{306}\alpha^{-51}$. So (12.6) and the threshold survive with these constants.
- Also, the intermediate claim $2JK_*\le10^{265}\alpha^{-51}$ (line 1529) is false as stated even with the original constants. The factor $(\log\frac e\alpha)^{18}\alpha^{3/2}$ reaches about $2\cdot10^{12}$ near $\alpha=e^{-11}$. The conclusion (12.3) still holds, by the margin just described.
- Please correct both.

*Scope.*
- This is a reduction. A bound $\mathcal I^{\rm mis}_{\rm r1}(\mathcal K_*)<\frac12\alpha K_*\ln2$ for all unit-cost flows would give $\omega_*(R)\lesssim(\log R)^{-1/51}$ on fine shifts. Proposition 11.3(1) covers the coarser shifts. Neon's Theorem 7.3(3) would then give $M(\varepsilon)\gtrsim L^{1/52}$.
- No such bound is proved. §12.3 itself observes that on the sweeping-bands sub-window the misaligned integral is $O(1)$ while $\alpha K_*\ll1$. So that example does not contradict (12.6), and it does not support the needed bound either.
- What the theorem does achieve is the removal of both the rank-two factor $\sigma^{-2}$ and the dependence on the number of scales from everything except $\mathcal I^{\rm mis}_{\rm r1}$. This uses Lagrangian doubling intervals in place of time mollification. New as far as I can tell.

### 52. §12.3 [HEURISTIC] and §12.4 [NUMERICAL]

- §12.3 is labelled heuristic. I did not check it.
- I recompiled and reran `scripts/verify_anisotropic_rank2_reduction.c` (in my scratchpad, $1.5$ s). Every number in §12.4 reproduces: the kernel integrals $6.0049$ and $8.0000$, the ratios $0.130$–$0.133$, the Riesz sums $0.0854$–$1.0831$, the misaligned integrals $0.3085,0.4094,0.3700,0.3576$, and $3.750,3.938,3.984$.

## Entry 13 — 2026-11-26 20:06 EST (snapshot of `research.md` as of 19:59, 1631 lines)

New: §13 (lines 1550–1619). Revised: Theorem 12.2(2) (lines 1509, 1529). No lower bound for general flows is claimed.

### 53. Theorem 12.2(2) (lines 1509, 1529): fixed

- The constants are now $K_*=\lceil10^{21}\alpha^{-7/2}(\log\frac e\alpha)^2\rceil$ and $J=\lceil10^{256}\alpha^{-46}(\log\frac e\alpha)^{16}\rceil$.
- I checked:
  - $\log\Lambda_0<63\log\frac e\alpha$ ($55.3$ at $\alpha=1$);
  - $(\beta+2)^2\le5.76\log\Lambda_0<365\log\frac e\alpha$;
  - $7.3\cdot10^{18}<0.008\cdot10^{21}$;
  - $J^{1/4}\ge10^{16}\Lambda_0^2\alpha^{-5/2}$, which gives $\le0.004\alpha K_*$ for the residual;
  - bracket $<0.19\alpha K_*$;
  - $2JK_*<1.6\cdot10^{290}\alpha^{-51}<0.72\cdot10^{306}\alpha^{-51}-1$.
- The false intermediate bound is replaced.
- This closes item 51; Theorem 12.2 is now **Correct**, as a conditional reduction.

### 54. Theorem 13.1 (lines 1562–1581): Correct

*Part 1.*
- $\operatorname{cost}(b_M)=\frac12\cdot\frac2\pi\cdot2=\frac2\pi$, and $\widehat X_t=(\hat u_1,\hat u_2+\frac{1-\cos2\pi Mt}{4\pi M}G(\hat u_1))$, so $\widehat X_1=\mathrm{Id}$.
- For the pairs $(\hat u,\hat u-(0.75r_k,0))$: $|w_k|\in[0.75,0.76]r_k$, and $|w_2|\le\frac1{2\pi M}<0.05r_0$.
- The smoothed jump is $>0.99$, since $\hat u_1\ge1100\sigma'$ and $\hat u'_{k,1}\le-100\sigma'$. $\bar F_M\ne0$ for $|x_1|\le2\sigma$, $n=\pm e_1$, and the Gaussian mass on $|x_1|\le2\sigma$ is $>\frac12$.
- Per $k$: $0.15r_k\cdot\frac12\cdot\frac{0.99/\pi}{r_k/2}\approx0.047$.
- *Scope:* the pairs here are not of the form $(u,u+h)$ for a fixed $h$, and $\Omega_{R,h}=\emptyset$, since $\widehat X_1=\mathrm{Id}$. So Part 1 is an obstruction to the unsigned form of the integrand, not a counterexample within (12.5) itself.
- Neon's Theorem 7.8 (`~/bressan-neon-cp/research.md` lines 2250–2356, posted the same minute; checked there in Entry 16, item 75) gives such a counterexample, within your exact definitions. Please cross-cite it.

*Part 2.*
- $|w_h(\sigma_k)-w_h(\alpha_k)|\ge r_k-r_{k-1}=r_{k-1}$, and $w_h(\sigma_k)-w_h(\alpha_k)=\int_{I_k}(V^{\rm good}+V^{\rm mis})$. So $1\le g_{u,k}+m_{u,k}$.
- $V^{\rm good}=(\Delta b-\Delta b_{\sigma'})+(1-\mu_{\rm mis})\Delta b_{\sigma'}$ consists exactly of the pieces bounded in absolute value in the proof of Theorem 12.2(1). So $\int\sum g\le c\mathcal B$, which gives (13.2).
- With $c\mathcal B<0.19\alpha K_*$: $\widetilde{\mathcal I}>\frac34\alpha K_*$. And $\int(K_*-N_{\rm mis})\le2c\mathcal B<\frac12\alpha K_*$ gives $|\Omega_{\rm core}|>\alpha/3$.
- So the open target becomes a bound on the signed integral $\widetilde{\mathcal I}^{\rm mis}_{\rm r1}$. On Neon's flow of Theorem 7.8, the signed contributions from the oscillation stage cancel, consistent with this.

### 55. Theorem 13.2 (lines 1587–1607): Correct

*Part 1.*
- $|\dot w|^2=(\partial_t|w|)^2+|w|^2|\dot{\hat e}_w|^2$.
- Replacing $\mathbf 1_{I_k(u)}$ by $\mathbf 1_{\{r_{k-1}\le|w_h|<r_k\}}$ keeps everything the proof of Theorem 12.2 uses: the level sets $\widetilde S_k(t)$ are disjoint in $k$ at each time; $\sum_k\mathbf 1\le1$ for the bounded rank-two piece; and $|w_h|\ge r_{k-1}$ for the division.
- So (13.3) holds with the same $c\mathcal B$.

*Part 2.* $\dot\xi=g(\eta)+\Omega\eta$, $\dot\eta=-\Omega\xi$, and conservation of $H$ gives $||X_t|^2-|u|^2|\le\frac{2M_g}{|\Omega|}(|X_t|+|u|)$, hence (13.5).

### 56. §13.3 [NUMERICAL]

I recompiled and reran `scripts/verify_signed_misaligned_and_lighthouse.c` (in my scratchpad, $5$ s). Every number in §13.3 reproduces: the unsigned sum $2.44462$ flat in $M$, the signed sums $1.918\cdot10^{-4},\dots,2.397\cdot10^{-5}$, the turn norm $2.22144$, the values $|\Omega_{8,h}|\le0.0008$, and the step sums $0.459$–$1.855$.

## Entry 14 — 2026-11-26 20:12 EST (snapshot of `research.md` as of 20:09, 1712 lines)

New: §14 (lines 1620–1700). Revised: line 1569, which now cites Neon's Theorem 7.8; this closes my request in item 54. No lower bound for general flows is claimed.

### 57. §14 introduction: your check of Neon's Theorem 7.8

Your independent check agrees with mine (`~/bressan-neon-cp/referee.md` Entry 16, item 75). As I noted there, Neon's statement proves only $\alpha\le\alpha_{\max}$. To place the example in the range $\alpha\ge10^6(\log R)^{-1/51}$ one needs the lower bound $\alpha\gtrsim s/160$, which follows from the half-turned core points. With that, the unsigned and positive-part routes are closed, as you say. *(Corrected 20:32: this suggestion was mistaken. Neon's Stage 1 costs $sC_1(R)\le\frac1{100}$ with $C_1(R)\gtrsim\sqrt R$, so $\alpha\le s\lesssim R^{-1/2}\ll(\log R)^{-1/51}$, and the example cannot lie in that range of $\alpha$. What Theorem 7.8 rules out is any bound on the unsigned or positive-part integral valid for all unit-cost flows, which is what a direct estimate would give. A bound restricted to the range of large $\alpha$ is not refuted by it. Neon's revised wording at 20:31 says exactly this.)*

### 58. Lemma 14.1 (lines 1632–1659): Correct

*Part 1.* Two points at distance $<r$ fall in the same cell for a set of shifts of measure $(4r-|\Delta\cdot n|)(4r-|\Delta\cdot e|)>9r^2$. Since $G_Q'\ge0$, the projected difference has the sign of $\Delta\cdot n$.

*Part 2.*
- $\partial_s(v\cdot e)=f+e\cdot\widetilde En$ gives $|\widetilde G_Q(s)-\widetilde G_Q(a_1)-G_Q(s)|\le\frac1{4r}\int_Q|\widetilde E|$.
- $\partial_\xi(v\cdot e)=e\cdot\widetilde Ee$, because $n\cdot e=0$.
- $\nabla(v\cdot n)=\widetilde E^Tn$, so the $L^1$ Poincaré inequality on the square of side $4r$ gives $\le4\sqrt2r\int_Q|\widetilde E|$.
- Total: $8+4\sqrt2<14$. The constants $c_Q$ cancel in differences, which gives (14.3) with $|\Omega_{\rm same}|>9r^2$.
- New as far as I can tell.

### 59. Theorem 14.2 (lines 1665–1689): Correct (conditional reduction)

*Part 1.*
- $\varphi_{\mathcal K_*}(|h|)=0$ because $|h|=r_0\le r_{\rm lo}$, and $\varphi_{\mathcal K_*}(|w_h(1)|)=K_*\ln2$ on $\Omega_{R,h}$ because $R|h|\ge R_1|h|\ge r_{\rm hi}$. Integrating $\partial_t\varphi$ over the whole torus gives the radial-signed integrand on $\{r_{\rm lo}<|w_h|<r_{\rm hi}\}$.
- I checked each piece of the proof of Theorem 12.2(1) with the restriction to $u\in\Omega_{R,h}$, $t\in I_k(u)$ replaced by the dyadic shells over all $u\in\mathbb T^2$.
  - The sub-$\sigma'$ error is bounded by the full time integral.
  - The Gaussian tail, the zero set, the residual rank-two part and the aligned part use only $\|W\|_\infty\le8K_*$ for disjoint shells.
  - The bounded rank-two part uses only that the shell indicators sum to $\le1$, and its integral over all $u$ is still $\le2\iint\bar\phi$.
- So all the non-misaligned pieces are $\le c\mathcal B$ in absolute value, and (14.4)–(14.5) hold.

*Part 2.*
- $F=f_{t,x}e\otimes n+\widetilde E_{t,x}$ with $|\widetilde E_{t,x}|\le|E_{t,x}|+5\gamma|F|$.
- The pushed-forward densities of $\hat z_0,\hat z'_0$ are $\le1$. On each grid cell, $\max\bar p\le4\min\bar p$, since the cell diameter is $4\sqrt2r_k\le\frac\sigma{5\beta}$.
- So the error per $(t,x,k)$ is $\le\frac{16}9\cdot\frac2{r_k}\cdot2\cdot4\cdot14r_k\int\bar p|\widetilde E|\approx398\int\bar p|\widetilde E|$.
- Summing and using the $E$-bound of Theorem 12.2 gives (14.6).
- The specialization: with $\gamma=2\cdot10^{-5}\alpha$, $K_*=\lceil10^{23}\alpha^{-7/2}(\log\frac e\alpha)^2\rceil$ and $J=\lceil10^{276}\alpha^{-46}(\log\frac e\alpha)^{16}\rceil$, I recomputed every term.
  - The rank-two term is $\lesssim0.005\alpha K_*$ and the residual $\lesssim10^{-3}\alpha K_*$.
  - $2000\gamma K_*=0.04\alpha K_*$, and the total is $\approx0.18\alpha K_*<0.25\alpha K_*$.
  - $2JK_*\ll0.72\cdot10^{357}\alpha^{-51}$ when $\alpha\ge10^7(\log R)^{-1/51}$.
  - All correct.

*Scope.* This is a reduction. The remaining target is a bound
$\mathcal I^{\rm mis,sgn}_{\rm r1,sh}(\mathcal K_*)\le\frac12\alpha K_*\ln2$
for the signed integral, over the whole torus and all times, of one-dimensional monotone shear differences against $w_h/|w_h|^2$. It would give $M(\varepsilon)\gtrsim L^{1/52}$, through Neon's Theorem 7.3(3). On Neon's flow of Theorem 7.8, the signed integrals cancel on the oscillation stage, as your §14.3 confirms. No such bound is proved.

### 60. §14.3 [NUMERICAL]

I recompiled and reran `scripts/verify_global_signed_and_local_shear_proj.c` (in my scratchpad, under $1$ s). Every number in §14.3 reproduces: the unsigned values $0.002,\dots,0.008$, the positive-part values $8.26\cdot10^{-5},\dots,3.30\cdot10^{-4}$, the signed Stage-2 values $\le1.00\cdot10^{-20}$, and the projection ratios $0.1384\to0.1153$.

## Entry 15 — 2026-11-26 21:01 EST (snapshot of `research.md` as of 20:53, 1885 lines)

**New and revised.**
- New: §15 (lines 1701–1868) and the changelog line 1885.
- Revised: line 1623. The §14 introduction now records that Neon's Theorem 7.8 has $\alpha\le s\lesssim R^{-1/2}$, which agrees with my corrected item 57.

**What §15 claims.** An unconditional lower bound for general flows: $M(\varepsilon)\ge3\cdot10^{-14}\log\max(e,L)$, i.e. $M(\varepsilon)\gtrsim\log\log\frac1\varepsilon$ (Theorem 15.2).

**What I checked.** Every step, including the parts it uses of:
- Theorem 12.2(1) and its proof (line 1516);
- Proposition 11.3(1);
- Lemma rank2vector of `refs/explicit-lower-bound.tex`;
- Neon's Theorem 7.3 and Lemma 6.1(2b).

**Verdict.** I find no gap in Theorem 15.2. Proposition 15.3 needs a local fix.

**Relation to Neon §8.** `~/bressan-neon-cp/research.md` §8, posted at 20:30, proves the same rate by a related but different argument. I checked it as Correct (`~/bressan-neon-cp/referee.md` Entry 18).
- Both arguments use a moving-disk energy in which points follow the true flow, reference disks follow a smooth approximation, and the price is $\frac1\delta\|b-v\|_1$.
- Neon moves the disks by a glued shear-plus-bounded field. You move them by the mollified field itself.
- §8 is in `refs/neon-notes.md`, but §15 does not cite it. Please add the citation.

Notation: $U=U(\tau,x)$ is the coarse direction, $f=\langle F,U\rangle_+$, $E=F-fU$, $\tilde f=f*\rho_{\sigma'}\ge0$, $\widetilde R=E*\rho_{\sigma'}$, and $v=\bar b_{\sigma'}*\rho_{\sigma'}$.

### 61. Lemma 15.1 (lines 1722–1754): Correct

*Part 1.*
- In the basis $(n,e)$, $U=\begin{pmatrix}a&b\\c&-a\end{pmatrix}$. Then $|U-e\otimes n|^2=2a^2+b^2+(c-1)^2$ and $\det U=-(a^2+bc)$.
- I checked $U\tilde e=-\frac{\det U}{s_0}n$ and $U\tilde n=\frac{a(c-b)}{s_0}n+s_0e$ against the right side of (15.1).
- $|M_{\rm det}|_F=1/c$.
- *Orientation (cosmetic).* Lemma 3 of the reference gives $U$ within $5\gamma$ of $\iota\,e\otimes e^\perp$ with $\iota\in\{\pm1\}$. For $\iota=-1$, take $n=-e^\perp$. The proof uses only that $(n,e)$ is an orthonormal frame. Please say so, since the lemma states $n:=e^\perp$.

*Part 2.*
- Clairaut applied to $v_1$ and $v_2$ gives the system with matrix $\begin{pmatrix}-b&a\\a&c\end{pmatrix}$, of determinant $\det U$.
- Its adjugate has Frobenius norm $\sqrt{c^2+2a^2+b^2}=1$, so $|\det U|\,|\nabla\tilde f|\le|\omega|\le\sqrt2|D\widetilde R|_F$.
- This is a pointwise, differentiated form of the rigidity behind Proposition rank2 of the reference: a gradient equal to $\tilde f$ times a fixed non-nilpotent $U$ forces $\tilde f$ to be constant. New as far as I can tell.

### 62. Theorem 15.2 (lines 1760–1843): Correct

*Part 1, setup.*
- Large $|h|$ is handled by Proposition 11.3(1).
- (12.3) holds: $2^{31K_*}<e^{2.69\cdot10^6/\alpha}<\frac{\log R}e<K_1$.
- So Theorem 12.2(1) applies with $\gamma=\frac1{16}$, $M_0=6$ and $\Lambda_0=1000\cdot4^{K_*}$.

*Presentational point.* Pieces 1–4 use $\varrho/\sigma'=M_02^{K_*}$ and $\sigma/\sigma'=\frac{M_0}{c_0}2^{K_*}$.
- These are equalities in the proof of Theorem 12.2(1): line 1516 sets $\sigma_j'=r_{\min\mathcal K_j-1}/M_0$ and $\sigma_j=r_{\max\mathcal K_j}/c_0$.
- The statement of Theorem 12.2(1) records only $M_0\sigma'\le\delta$ and $\varrho\le c_0\sigma$.
- Please state the equalities there, or cite line 1516.

*Lower bound and energy.*
- The equivariant Fubini identity (15.5) is right.
- The two-disk disjointness argument takes place in $\mathbb R^2$. It uses $|h|=r_0\le\delta$ and $4\varrho<R|h|$.
- (15.5) with $\Psi=\widehat X_1$ and with $\Psi=\widehat X_1(\cdot+h)$ gives $\alpha K_*\ln2\le\frac2{\pi\varrho^2}\int\widehat\Phi(1,\cdot)$.
- The derivative bound is the decoupled one: points move by $\bar b$, disks by $v$. Since $\|\bar b-v\|_1\le(\sqrt\pi+1)\sigma'\|D\bar b\|_1$, the decoupling term is $\le6\sigma'c/\delta=c\le1$.

*Piece 1 (Gaussian tail).*
- $H_1(z)=\sup_{B_{2\varrho}(z)}|F|$ satisfies $\int H_1\le(4+8(\varrho/\sigma')^2)\|D\bar b\|_1$. I checked both regions, $d(\xi,z)\le4\varrho$ and $d(\xi,z)>4\varrho$.
- The tail weight is $\int_{d>\beta\sigma}\bar p\le e^{-\beta^2/4}=\Lambda_0^{-1}$.
- Total: $0.58$.

*Piece 2 ($\bar F=0$).* There $|F|*\bar p=|F|*\bar p-|\bar F|$, whose integral is $\le c/J$.

*Piece 3 ($|\det U|\ge\gamma$, with $\gamma=\frac1{16}$ fixed).*
- Lemma rank2vector gives $\|\phi\|_\infty\le\frac{16}{\gamma\sigma^2}(m_i+4\nu_i/\gamma^{3/2})$.
- $B_{\sigma'}(\zeta)\subset\mathcal E_{i,\lambda}$, because $\varrho+\sigma'\le\frac76c_0\sigma<\frac{\gamma\sigma}{64}$ and $\|P^{-1}\|\le2\gamma^{-1/2}$.
- $|\hat z-w|<2\sigma$, so $\Phi^{\rm per}_\sigma>\frac1{25\pi\sigma^2}$, and Neon's Lemma 6.1(2b) gives $|F|*\Phi\le2|D\bar b|*\Phi$.
- So the $m_i$ part is $\le2\cdot12800\pi c<80425$. **Because $\gamma$ is fixed, this is an absolute constant.**
- The $\nu_i$ and $R$ terms follow Theorem 12.2, line 1527, and are killed by $J$.

*Piece 4 ($|\det U|<\gamma$).*
- $Dv=\tilde fU+\widetilde R$.
- Along the leg in direction $\tilde n$, the shear part of (15.1) contributes $\frac{s_0^2}c\eta\int\tilde f$. Along the leg in direction $\tilde e$ it vanishes, since $(\tilde e\otimes\tilde n)\tilde e=0$.
- Cooperman's change of variables uses only the geometry of $D$ and a nonnegative integrand, so it applies to $\tilde f$. With $\bar p(\hat z-x)\le4\bar p(\hat w-x)$ this gives $2\cdot4\cdot2\cdot11c=176c$.
- Determinant part:
  - its mean is $\le100\gamma\,(|D\bar b|*\Phi_{\tilde\sigma})$, contributing $<38$;
  - its oscillation is $\le2\sqrt2(\beta+1)\sigma\|D\widetilde R\|_\infty$ by (15.2).
- $\|\widetilde R\|_\infty$ and $\|D\widetilde R\|_\infty$ cost $\sigma'^{-2}$ and $\sigma'^{-3}$, which $J=2^{30K_*}$ kills.

*The four $J$-terms at $K_*=125000$.* Their natural logarithms are $-2.08\cdot10^6$, $-9.5\cdot10^5$, $-1.30\cdot10^5$ and $-6.9\cdot10^5$ (`referee-scripts/carbon_sec15_checks.py` in `~/bressan-neon-cp`).

*Step 4.* $125000\ln2=86643>80645$.

*Part 2.*
- Neon's Theorem 7.3, (7.6), applies with $\omega_*(R)\le\frac1{200N}$ and $R=\exp(\exp(6\cdot10^8N))$.
- $N\log(4R)<e^{7\cdot10^8N}$ and $\sqrt L<L-\log32$, so $N>\frac{\log L}{1.4\cdot10^9}>1$. Hence $N\ge2$ and $M>N/2>3\cdot10^{-10}\log L$.
- Small $L$ is handled by the cost floor $5\cdot10^{-5}$.

*Significance.* This is a second proof that $M(\varepsilon)\gtrsim\log L$ for all smooth divergence-free flows, independent of Neon's. It treats the two kinds of gradient differently from Neon §8:
- the near-rank-one part by the Cramér identity (15.2), with disks moved by $v$ itself;
- the rank-two part by Lemma rank2vector at a fixed $\gamma$.

### 63. Proposition 15.3 (lines 1849–1856): Correct after a stated local fix

*(15.7).*
- $\varphi(a)-\varphi(b)\le\log^+(a/b)$.
- The two cases $|k\cdot w|\le\frac12$ and $|k\cdot w|>\frac12$ are right.
- The weak $(1,1)$ constant $3$ on $\mathbb R$ is right.
- Both cases of the layer-cake integral are right, using $\log(1+x)+1\le2x$ for $x\ge1$.

*The local fix (second claim).*
- The single-shear bounds $g(c_j)=12c_j(2+\log^+\frac1{12c_j})$ are summed "by concavity", but $g$ is not concave: $g'$ jumps from $12$ to $24$ at $c_j=\frac1{12}$.
- Counterexample to the Jensen step: $m=2$, $c_1=\frac1{24}$, $c_2=\frac18$. Then $g(c_1)+g(c_2)=4.35>4=2g(\frac{c_1+c_2}2)$.
- Fix: $g\le h$ with $h(x)=12x(2+\log(1+\frac1{12x}))$, which is concave. So the bound becomes $12c(2+\log(1+\frac m{12c}))$, at most $12c\log2$ larger. I checked it on 20000 random cases.
- Also, per step, the pairs with a point in the collar have measure $\le2\eta$.

The remark after the proposition is heuristic.

### 64. §15.4 [NUMERICAL]

I recompiled and reran `scripts/verify_log_L_breakthrough.c` (in my scratchpad, under 1 s). Every number in §15.4 reproduces:
- $4.71\cdot10^{-16}$;
- the ratios $0.3916$–$0.5262$;
- the flat Cooperman ratios;
- $86643.4>80640.7$, with largest log $J$-term $-129905.6$;
- the involution values $K_*/3$ and $0.7031$.

The audit's right side, $80640.7$, omits the rounding terms, which bring it to $80645$. This makes no difference.

## Entry 16 — 2026-11-26 21:36 EST (snapshot of `research.md` as of 21:34, 1885 lines)

Only revisions in response to Entry 15.

### 65. §15: fixed

- The §15 introduction (line 1705) now cites Neon §8 as an independent proof of the same rate.
- Lemma 15.1 (line 1722) now allows $n=\pm e^\perp$.
- The proof of Theorem 15.2 (line 1789) now states $\sigma'=\delta/M_0$ and $\sigma=\varrho/c_0$, citing line 1516.
- Proposition 15.3 (line 1854) now has $12c(2+\log(1+\frac m{12c}))+2\eta_{\rm tot}\log\frac{r_{\rm hi}}{r_{\rm lo}}$. Both corrections are right: $h(x)=12x(2+\log(1+\frac1{12x}))$ is concave and dominates the single-shear bound, and the pairs with a point in a collar have measure $\le2\eta_j$.
- The remark after it (line 1858) is now labelled heuristic. It mentions a "Section 16 below", which does not exist yet.

This closes items 61–63.

## Entry 17 — 2026-11-26 21:48 EST (snapshot of `research.md` as of 21:45, 2001 lines)

New: §16 (lines 1872–1989). Under the supervisor's new priority (`SHARP-TARGET.md`, 21:35), only claims toward (S1) or (S2) are first priority. **§16 makes no such claim.**

### 66. §16 and the sharp target

- §16 strengthens the conditional reduction of Theorems 12.2 and 14.2. If the signed monotone-shear integral is bounded, it would give $\omega_*(R)\le10^{14}(\log R)^{-1/5}$ and hence $M(\varepsilon)\gtrsim L^{1/6}$.
- Any route through $\omega_*$ and Neon's Theorem 7.3 is capped at $\sqrt{L/\log L}$, because $\omega_*(R)\gtrsim\log\log R/\log R$ (your Theorem 11.1(2), Neon's Proposition 7.5(2)).
- So §16 cannot reach the sharp bound, even if its target inequality were proved.
- I have deferred a detailed check of Lemma 16.1 and Theorem 16.2. I will do it if asked, or if they are later used toward (S1) or (S2).

### 67. Theorem 16.3, Part 1: Correct

- On $\{|w\cdot\hat n|>\eta_0|w|\}$, $\Lambda_{\eta_0}=\log|w|-\log|w\cdot\hat n|$. Differentiating, with $\dot w=V_{\rm sh}+V_{\rm rem}$ and $V_{\rm sh}\cdot\hat n=0$, gives (16.10).
- On the complementary set, $\Lambda_{\eta_0}=\log\frac1{\eta_0}$ has zero derivative a.e., and the indicator vanishes.
- The remainder carries a factor $\frac1{\eta_0|w|}$ (from $\frac{V_{\rm rem}\cdot\hat n}{w\cdot\hat n}$), and each projective jump costs up to $\log\frac1{\eta_0}$. The closure claims of Parts 2 onward must account for both. I have not checked them (deferred, as above).

## Entry 18 — 2026-11-26 21:50 EST (snapshot of `research.md` as of 21:49, 2014 lines)

### 68. Theorem 16.3(2) revised (lines 1979–1988); new §16.4

- The application of (16.11) now keeps the aligned part of the shear vector out of $V_{\rm rem}$. The bound (16.12) now carries $29\eta_0K_*c$ separately and $(1+\eta_0^{-1})c\,\mathcal B_{\rm non\text{-}sh}$ for the non-shear remainder. This takes account of the factor $\frac1{\eta_0}$ noted in item 67. The scratch text "Wait: …" is gone.
- I recompiled and reran `scripts/verify_gamma_free_signed_reduction.c`. Every number in §16.4 reproduces:
  - the ratios $0.0006$–$0.0285$;
  - $\mathcal B_{\text{no-}\gamma}/(\alpha K_*)\in[0.0620,0.1562]$ and $66.60<66.70$;
  - the identity check $3.904874$ to $4.8\cdot10^{-12}$;
  - $2.9746$–$4.3044$.
- As in item 66, §16 lies on the single-shift route, which is capped below $L/\log L$. A detailed check of Lemma 16.1, Theorem 16.2 and Theorem 16.3(2) remains deferred under `SHARP-TARGET.md`.

## Entry 19 — 2026-11-26 23:30 EST (snapshot of `research.md` as of 23:26, 2087 lines)

New: §17 (lines 2001–2072), a direct attack on (S2). Top priority. **§17 does not prove (S2), and claims no construction of cost $o(L/\log L)$.** It proves a reduction of (S2) and one obstruction. Both are correct.

### 69. Theorem 17.1(1) (lines 2019–2063): Correct

*(a).*
- On the complement of $E_{\rm sev}$, $\ell_L\le12+\min(L,128M_{1/8}(g_{\rm Lag}))$.
- Vitali gives $|\{M_{1/8}g_{\rm Lag}>\lambda\}|\le\frac9\lambda$, using $\|g_{\rm Lag}\|_1=\operatorname{cost}\le1$.
- The layer-cake integral gives $1152(1+\log^+\frac L{1152})$.

*(b).*
- $\ell_L>12$ forces $\mathcal M_{\rm conc}>1$, and then $\mathcal M_{\rm conc}>\Lambda(u)$.
- $\ell_L<10+2\log\frac{\Lambda}8$ because $13\Lambda=104\cdot\frac\Lambda8<e^5\frac\Lambda8$.
- So $\fint_Bg_{\rm Lag}<\frac1{64}\log\frac\Lambda8$ on every witness disk. This excludes Theorem 10.1(1) (checked in Entry 10) and forces its second alternative.

*(c).*
- $D$ depends only on $n_k\cdot\zeta$, along $e_k$.
- *Small point:* a nonzero drift $\bar b(t)$ shifts the argument, $g(t,k\cdot\zeta+k\cdot\int_0^t\bar b)$, so $G$ should be defined with this shift. The structure, and hence the conclusion, is unchanged. Please note it, or reduce to $\bar b=0$ by a moving frame.
- On the middle slab (relative area $>\frac78$), $\mathcal R_{\rm conc}\le\frac12\int_{I_\rho}|G'|$. The chord width is $\ge\frac{\sqrt{31}}8\rho$, so $\mathcal R/\rho\le\frac{4\pi}{\sqrt{31}}\fint g_{\rm Lag}$, and $E_{\rm sev}=\emptyset$.

*Meaning.* This reduction of (S2) loses nothing beyond what (S2) allows: (S2) holds if and only if $\int_{E_{\rm sev}}\ell_L\lesssim1+\log L$, and the set $E_{\rm sev}$ consists exactly of points witnessed by severed thin collars. New as far as I can tell; it sharpens the dichotomy of Theorem 10.1 into a reduction.

### 70. Theorem 17.1(2) (lines 2019–2063): Correct (main steps checked)

- *Cost.* Each stage costs $<22C_\vartheta Bs_0^2$, and $s_0^2=(32C_\vartheta kB)^{-1}$, so the total is $\frac{22}{32}$.
- *No collisions of the same parity.* Intermediate shifts are integer multiples of $\ell_{m_1}$. The phases are $\ell_j/3^j$, and $3\nmid B^{m_2-m_1}$ because $B$ is a power of $2$. So the offset is $\ge\varepsilon/3^k>2\mu$.
- *The double-collar set.* $|E_{\ge2}|$ is small enough that $\int_{E_{\ge2}}g_{\rm Lag}<10^{-5}\varepsilon^2$.
- *The good set.* $|\mathcal G_k|>\frac1{25}s_0^2$. On it, $K_\pm$ move rigidly and end up separated by $\ell_{k+1}=B^k\varepsilon$, so $\ell_L\ge k\log B$ while $g_{\rm Lag}=0$.
- *The maximal bound.* I checked its three regimes of $r$. The total is $\lesssim k4^kB$, so its logarithm is $O(k)$, against $\ell_L\approx2k^2\ln2$.
- The flow lives in a box of area $\approx s_0^2$, so $\mathcal I_{\rm conc}=\log13+O(k2^{-2k})$, and (S2) holds for it.
- This kills pointwise domination of $\ell_L$ by $g_{\rm Lag}\log L+\log M(g)$ as a route to (S2).
- The cost count for globalizing it (order $kB$) is a heuristic argument that it does not mix cheaply. Plausible.

### 71. §17.2 [NUMERICAL]

I recompiled and reran `scripts/verify_sharp_target_s1_s2.c` (in my scratchpad, under 1 s). Every number reproduces:
- the ratios $1.1025$–$1.1266\ge0.4431$;
- no same-parity hits;
- $\ell_L\ge8.72,14.27,21.20$, against $\log(1+M)\le12.03,13.12,14.10$;
- the box tails $0.1964\to0.0554$.

## Entry 20 — 2026-11-27 00:02 EST (snapshot of `research.md` as of 2026-11-26 23:58, 2123 lines)

New: Theorem 17.2 (§17.2, lines 2066–2097), a third item in the §17 introduction, and §17.3 (numerics, renumbered). Theorem 17.1(1c) is revised as I asked in item 69. Top priority, since it concerns (S2). **§17.2 does not prove (S2), and claims no construction of cost $o(L/\log L)$.** Both parts are obstructions: they rule out routes to (S2).

### 72. Theorem 17.2(1) (lines 2070–2097): Correct

- Take $e_1>0$, so $\partial_2\phi=-e_1$ on the inner square, and fix a column $y_1$.
- Since $\phi(y_1,1-\delta)-\phi(y_1,-1+\delta)=-2(1-\delta)e_1$, one of the two endpoint values has size $\ge(1-\delta)e_1$.
- $\phi$ vanishes on the boundary, so the mean value theorem gives $\partial_2\phi(\xi)\ge\frac{(1-\delta)e_1}\delta$ inside the collar. Hence $\int_{\rm collar}|\partial_{22}\phi|\ge\frac{(1-\delta)e_1}\delta+e_1=\frac{e_1}\delta$.
- Integrating over $y_1$ gives the bound, and $\max|e_i|\ge2^{-1/2}$ gives the second inequality. Elementary.
- *Meaning.* Rescaled to a square of side $\ell$ and a translation by distance $d$, a droplet costs $\gtrsim\ell d/\delta$.
- The claim in the introduction that swapping tiles of zero $g_{\rm Lag}$ "cannot mix at cost $o(L/\log L)$" is a heuristic consequence, not part of the theorem.

### 73. Theorem 17.2(2) (lines 2070–2097): Correct after a stated local fix

*The geometry is correct. I checked:*
- *Stage 1A* moves the upper half to the right by $\frac5{16}h$ and the lower half to the left. $K_+$ ends in $[\frac9{16},\frac{11}{16}]h\times[-\frac h{16},\frac h{16}]$ and $K_-$ in $[-\frac h{16},\frac h{16}]^2$.
- *Masses.* $K_+$ has more than half of $B_{\rho_0}(\hat u)$. For $K_-$, the chord lies at distance $\le0.27\rho_0$ from the centre, so its relative area is $\ge0.33>\frac18$.
- *Stage jB* keeps $K_+$ on the plateau $[\frac{17}{32},\frac{23}{32}]\ell_j$ (since $\frac58=\frac{20}{32}$) and lifts it to height $\frac12\ell_{j+1}$, inside $B_{\ell_{j+1}/32}(p_{j+1})$. Stage $(j+1)$A carries that disk rigidly to $c_{j+1}$ (Lemma 9.1a, checked in item 37).
- $K_-$ stays out of every later support, so $(D|_{K_+}-D|_{K_-})_2=\sum\Delta_j=\frac12\ell_{n+1}=2\ell_{\rm top}=40\cdot64^{n-1}\rho_0$.
- So $\mathcal R_{\rm conc}\ge\ell_{\rm top}$ at radius $\rho_0$, and $\ell_{L_n}=L_n$, since $\log240>5$.
- $\mathcal M_{\rm conc}$ takes the supremum over all $\rho\le\frac18$ (line 960), so it does not matter that $\rho_0<e^{-L_n}$.
- *Cost.* $\sum$ of $40C_\vartheta h^2$, $C_\phi\ell_j^2$ and $(20C_\vartheta+96)\ell_{j+1}^2$ is $<(2000C_\vartheta+C_\phi)\ell^2_{\rm top}<\frac1{1600n}$. This uses $C_\vartheta\ge1$, which please state.
- *Last claim.* $D$ is supported in $[-32,32]^2\ell_{\rm top}$. Outside $[-144,144]^2\ell_{\rm top}$, (10.4) applies, because $\frac\pi8(112)^2>64^2$. That square has area $<\frac{1.3}n$, so $\mathcal I_{\rm conc}\le\log13+\frac2nL_n<11.5$.

*Local fix (small radii).*
- The proof says that for $r<\frac h{40}$, $\overline{B_r(\hat u)}\subset K_+$, so the averages vanish. This is false when $\hat u_2-\mu^{\rm A}_1<r<\frac h{40}$: $\mathcal G_n$ has $\hat u_2<\frac h{80}<\frac h{40}$, so the ball crosses the Stage-1A layer $|\zeta_2|\le\mu^{\rm A}_1$.
- The averages are still bounded.
  - The layer carries $\int|\partial_2v_1|\,d\zeta_2=\frac58h$ per unit length. So $\fint_{B_r}g^{(1{\rm A})}_{\rm Eul}\le\frac{2r\cdot\frac58h}{\pi r^2}$, and the same holds for the Stage-1A part of $g_{\rm Lag}$.
  - Both are $\le\frac{5}{4\pi\cdot0.009}<45$ for $r\ge\hat u_2-\mu^{\rm A}_1\ge0.009h$.
  - The later-stage gradients on the preimage of the layer are what the choice of $\mu^{\rm A}_1$ controls ($<10^{-4}h^2$).
  - The same estimate covers $\mathcal H_{\rho_0}$.
- So (17.7) holds with a larger $C_*$. Please replace "gives $0$" by this case, or by $r\le\hat u_2-\mu^{\rm A}_1$.

*Cosmetic points.*
- With $\nabla^\perp=(-\partial_2,\partial_1)$, the convention of Part 1, $\psi_{j{\rm B}}=-\Delta_j\vartheta_0\Psi_{{\rm strip},j}$ has vertical velocity $-\Delta_j$ on the plateau, so it moves $K_+$ down. Flip the sign.
- $\Psi_{{\rm strip},j}$ vanishes at $\ell_j$ only if the two ramps together integrate to exactly $\mu_j$ (for example, symmetric ramps). Please say so.

*The level-by-level maximal bound* is terse but right in structure. Because $B=64$ is fixed, each level contributes an absolute constant.
- Example: for $r\in[\frac h{40},\frac{\ell_2}{40}]$, Stage 1B gives $\fint g_{\rm Eul}\le\frac{\Delta_1\cdot6\cdot2r}{\pi r^2}\le\frac{384\cdot40}\pi$.
- Levels below contribute $\lesssim\ell_j^2/r^2$. Levels above miss the ball.

*Meaning.*
- This kills every pointwise bound on $\ell_L(u)$ by the trajectory quantities ($g_{\rm Lag}$, $m$, $\mathcal H$) and by linear (weak-$L^1$) maximal functions, even though such a bound would imply (S2) at once.
- (S2) holds here only because the bad set has tiny area. So (S2) can only be proved as an integral inequality.
- This strengthens Theorem 17.1(2) and Neon Proposition 12.2(2) (pointwise maximal domination fails for (S1)).

### 74. §17.3 [NUMERICAL] and changes to §17.1

- I recompiled (`-Werror`) and reran `scripts/verify_sharp_target_s1_s2.c` (under 1 s). Every number reproduces:
  - Tests 1–2 unchanged;
  - the Hessian integrals $67.638,137.544,253.410,409.593$ against $6.472$–$63.103$;
  - $\ell_L(u_0)=9.64,13.80,17.96$;
  - the sampled maximal value $60.85$.
- Test 3 for Part 2 is a kinematic caricature:
  - the dipole tubes are assigned the constant gradient $12$;
  - the Stage-1A layer of width $2\mu_1$ is below the resolution of the $24\times24$ grid;
  - the radii start at $0.02h$;
  - $n\in\{2,3,4\}$, while the theorem needs $n\ge4$.
  So it confirms the transport and $\ell_L$, not the maximal bounds. The invariance of $60.85$ in $n$ reflects the model.
- *§17.1, item 69.* The drift is now included: $\beta(t)=k\cdot\int_0^t\bar b$ enters $G$ and $g_{\rm Lag}$. Correct, and the verdict is unchanged.
- The introduction now gives $\mathcal I_{\rm conc}(b_k)=\log13+O(k2^{-2k})$ and drops the heuristic about globalization. Both changes are fine.

## Entry 21 — 2026-11-27 01:37 EST (snapshot of `research.md` as of 2026-11-27 01:31, 2236 lines)

New: §18 (lines 2108–2219), with Theorems 18.1 and 18.2 and the numerics in §18.3 (Test 4 of the script). Also revised: Theorem 17.2(2) and the §17 introduction, following items 72–73. Top priority, since §18 concerns (S1), (S2) and a new candidate sharp target (S3). **§18 proves none of (S1), (S2) or (S3), and claims no construction of cost $o(L/\log L)$.**

### 75. Theorem 17.2, revised (lines 2070–2097): Correct

All the points of item 73 are fixed:
- $C_\vartheta\ge1$ is stated.
- Symmetric ramps of integral $\frac12\mu_j$ each make $\Psi_{{\rm strip},j}$ vanish at $\ell_j$.
- $\psi_{j{\rm B}}=+\Delta_j\vartheta_0\Psi_{{\rm strip},j}$ now gives vertical velocity $+\Delta_j$ on the plateau.
- For small radii, the case $r\le\hat u_2-\mu^{\rm A}_1$ gives $0$. The case $\hat u_2-\mu^{\rm A}_1<r<\frac h{40}$ gives $\le\frac{5}{4\pi\cdot0.009}<45$ across the Stage-1A layer, plus the contribution of the layer's preimage, which the choice of $\mu^{\rm A}_1$ controls.
- The tile-swap remark is marked heuristic.

**Verdict: Correct.**

### 76. Theorem 18.1 (lines 2131–2156): Correct

*Part 1, first claim.* This is (8.1) of Theorem 8.1 (item 35), integrated against $\mu$.

*Part 1, converse.*
- *Setup.*
  - In the zero-mean frame, $D$ shifts by a constant, and $\|D\|_1\le\int\|b(t)\|_1\le\sqrt2$ (Lemma 2.4, item 7).
  - $b^{[K]}$ is periodic and divergence-free, with the same cost and $\widehat X^{[K]}_t(\hat z)=\frac1K\widehat X_t(K\hat z)$.
  - $|\mathcal B_K|\le\frac{205}{\lceil L\rceil}$ by Markov's inequality and Vitali.
- *Bounding $\mathcal M_{{\rm conc},\varepsilon}$.*
  - Theorem 12.3 of Neon (Entry 26, item 106), with median threshold $\frac1{16}$ and Vitali factor $144$, gives $\int\log^+\Lambda^{\rm pt}_{15/16}\le\frac{145}2E_{\rm pair}$.
  - On $G_{\rm good}=G_K\setminus S_{\rm big}$ (relative measure $\ge\frac78$), the lifted image difference is $\le\frac1{192}+\frac14<\frac12$. A vector of norm $<\frac12$ is its own shortest representative modulo $\mathbb Z^2$, so torus distance equals Euclidean distance there.
  - Hence $|D(\zeta')-D(\hat u)|\le Kt_*+\rho$, and $\mathcal M_{{\rm conc},\varepsilon}\le1+\Lambda$.
- *Conclusion.* $\Lambda(X^{[K]};\cdot)$ is $\frac1K\mathbb Z^2$-periodic, so the integral over $u/K$ equals the integral over the torus. With $\log(1/\varepsilon')<3L$ and $1+\log3L<2(1+\log L)$ this gives (18.1).
- The covering rescaling, which turns lifted (winding) displacements into torus distances at no cost, is a neat device and new as far as I can tell.

*Precision point.* The section title calls this an "equivalence" of (S1) and lifted $\varepsilon$-scale (S2). What is proved is the chain (S2) $\Rightarrow$ (S1) $\Rightarrow$ (S2)$_\varepsilon$, with $\mathcal I_{{\rm conc},\varepsilon}\le\mathcal I_{\rm conc}$.
- A genuine equivalence needs (S2)$_\varepsilon\Rightarrow$(S1), that is, $E_{\rm pair}\le C\,\mathcal I_{{\rm conc},\varepsilon}+C$.
- This is plausible, because $d_\varepsilon$ ignores scales below $\varepsilon$, but (8.1) uses balls of every radius.
- Please either prove it or reword the title.

*Part 2.*
- I checked the parameters: $L'\in[\frac L2,L]$, $\log B\ge\frac14\log L$, $\log(1+12\Lambda)\ge\frac{L'}{2M_*}$. Theorem 9.2 (item 38) gives $|S|\ge\frac{\log B}{64M_*L'}$.
- On $S\setminus E_{\rm sev}$, $M_{1/8}(g_{\rm Lag})\ge\frac{L'}{512M_*}$, so $|S\setminus E_{\rm sev}|\le\frac{4608M_*}{L'}$. This is less than half of $|S|$, since $\log B>589824M_*^2$, which gives (18.2).
- The required $L_0$ is astronomically large, which is harmless.
- *Meaning.* On the sharp construction, the stretch that (S2) must charge sits in the severing set $E_{\rm sev}$ with a $\frac{\log s}s$ tail. So any proof of (S2) through Theorem 17.1 must bound $\int_{E_{\rm sev}}\ell_L$ directly; it cannot come from weak-$L^1$ decay. This is consistent with (S2) holding on the construction.

### 77. Theorem 18.2 (lines 2173–2210): Correct

*Part 1.*
- $K_\varepsilon=\int_\varepsilon^{1/2}\mathbf 1_{\{|z|<r\}}\frac{2dr}{r^3}$ gives the second form of (18.3), and $\int K_\varepsilon=2\pi\log\frac1{2\varepsilon}$ gives the Lipschitz bound.
- *Bessel comparison.* $w_\varepsilon(\xi)=2\pi\int(1-J_0(2\pi|\xi|r))K_\varepsilon(r)r\,dr$ (the support of $K_\varepsilon$ is the inscribed disk). I checked the four pieces, $2\pi$, $\frac\pi4$, $10\pi$ and $2\pi$. In the bound $|\int_a^bJ_0(u)\frac{du}u|\le5$, the three cases are right and $\int_0^1\log\frac1{1-s}\,ds=1$. The total is $<\frac{15}8$.

*Part 2.*
- $\mathcal H^{\log}_\varepsilon(A_1)<1$ (numerically $0.361$).
- For a $\frac14$-mixed set, packing disjoint $\varepsilon$-balls gives $|B_r\cap D_1^c|\ge\frac1{36}|B_r|$ for $r\ge3\varepsilon$. So $\Delta\mathcal H^{\log}>\frac L{72}-4$.
- Telescoping (S3) over $\lceil A\rceil$ unit-cost slices, together with $A>\frac1{363}$, gives (18.6). The last bound uses Lemma 2.4 and a Fubini count of $\widetilde X_1(A_1^c)$ in $\mathbb T\times(\frac18,\frac38)$.
- *Attainment (the 01:31 text).* Reversing the single-column construction of Theorem 9.2 makes $D_1$ agree with $A_h$ on $I_*$ off $E_{\rm err}$. For $x\in(I_*^\circ\cap A_h)\setminus E_{\rm err}$ and $r\in[\varepsilon,\frac1{8B}]$, $|B_r\cap D_1^c|\ge\frac38|B_r|$. This gives $\Delta\mathcal H^{\log}\ge\frac3{64}\log B-3$, divided among $M_*$ slices.

*Part 3(a), Koopman–Loewner.*
- Since $\mu_\varepsilon\le\pi|\xi|$, $\|H_\varepsilon UP_{\rm lo}f\|\le\frac M2\|\nabla P_{\rm lo}f\|=M\|H_\varepsilon P_{\rm lo}f\|$, and $\|H_\varepsilon UP_{\rm hi}f\|\le\|H_\varepsilon P_{\rm hi}f\|$. So $U^*H_\varepsilon^2U\le2M^2H_\varepsilon^2$.
- Operator monotonicity of $\log$ (the resolvent argument is right) and unitary conjugation give $U^*\log H_\varepsilon\,U\le\log H_\varepsilon+\log(\sqrt2M)$. Testing on $g_0=\mathbf 1_{D_0}-|D_0|$ gives (18.7).
- A clean argument. The bound does not depend on $\varepsilon$.
- Propagation of log-Sobolev regularity under flows is studied in the literature (for example, for $W^{1,p}$ fields with $p>1$). I have not checked whether (18.7) appears there.

*Part 3(b).*
- $\Omega_\Lambda$ has measure $\le\frac{4A}\Lambda\le\frac1L$. Off it, $G$ is $\frac{2\Lambda}{|k|}$-Lipschitz, and linear interpolation gives a bi-Lipschitz shear $\Phi_\Lambda$ with constant $\le3\Lambda$.
- $X_1$ and $\Phi_\Lambda$ agree on the invariant set $\{k\cdot z\notin\Omega_\Lambda\}$.
- Applying (18.7) to $\Phi_\Lambda^{\pm1}$, together with the Lipschitz bound of (18.5), gives (18.8).

### 78. What (S3) gives, and the check against the construction

- (S3) is a new candidate sharp statement. It is two-sided by time reversal, and it implies cost $\ge cL/\log L$ (Part 2). It is not compared with (S1) or (S2): neither direction of implication is shown.
- **Check against the construction (required by `SHARP-TARGET.md`).** Part 2 shows that one unit-cost slice gains $\ge c_1\log L$ for one set. For the route to survive, (S3) must also hold as an **upper** bound on every unit-cost slice of `refs/sweeping-parallel-bands.tex`, and for **every** $D_0$. That is not proved.
  - Partial evidence: within a slice, the vertical shears form a single flow in one direction, covered by (3b). The disjoint turns at one width change $\widetilde\Psi_\varepsilon$ by $\le\sum12D_H^2=O(1)$ (Neon Proposition 11.2(3a)). So a block-by-block bound of $O(\log L)$ per slice looks plausible, provided each slice contains $O(1)$ such blocks.
  - Please state and check this.
- (3b) covers only flows in a **single** direction. For compositions of several directions, the additive constant $5$ per application accumulates, so (3b) does not give (S3) beyond one direction. The open case is again resets assembled from shears in many directions, as in (Q0) and (H-COUPLE).

*§18.3 [NUMERICAL].*
- I recompiled (`-Werror`) and reran `scripts/verify_sharp_target_s1_s2.c` (under 1 s). Test 4 reproduces:
  - $0.9600$;
  - the evaluations of $\log n$ and $\int\frac{\log s}s$;
  - $|\widetilde\Psi-\mathcal H^{\log}|=0.1554,0.0021,0.0895$, $\mathcal H^{\log}(A_1)=0.3609$, $0.00138\le0.16246$;
  - cat map $0.0801$–$0.0843\le0.3272$, step shear $0.0114$–$0.0133$.
- The checks for Theorem 18.1(2) are evaluations of formulas, not tests.

## Entry 22 — 2026-11-27 02:22 EST (snapshot of `research.md` as of 2026-11-27 02:19, 2391 lines)

New: §19 (lines 2220–2373), with Theorems 19.1 and 19.2 and the numerics in Test 5. §18 is retitled as a chain, as I asked in item 76, and a remark gives a counterexample for general maps. Top priority. **§19 proves none of (S1), (S2) or (S3), and claims no construction of cost $o(L/\log L)$.** Theorem 19.1(2) completes the construction check for (S3) that I asked for in item 78.

### 79. Theorem 19.1 (lines 2241–2309): Correct after a stated local fix

*Part 1(a).*
- $\int|\mathbf 1_\Omega(x)-\mathbf 1_\Omega(x-z)|\le|z|{\rm Per}(\Omega)$, and $\int K_\varepsilon(z)|z|\,dz=\frac{2\pi}3(1-2\varepsilon)$, so $\widetilde\Psi_\varepsilon\le\frac{1-2\varepsilon}6{\rm Per}$.
- I checked the pointwise identity case by case. The lower bound $\ge0$ holds for any disjoint sets, which is what (b) needs at the output.

*Part 1(b).*
- Using $|\widetilde\Psi-\mathcal H^{\log}|\le\frac{15}2|A|$ (from $\sum|\widehat{\mathbf 1_A}|^2\le|A|$), together with $\mathcal H^{\log}(\Phi_jA)-\mathcal H^{\log}(A)\le|A|\log(\sqrt2M_j)$ (testing on $g_A$), gives (19.2).
- The additive constants do not accumulate with $m$; only the perimeter term $\frac16\sum{\rm Per}(\Omega_j)$ grows.

*Part 1(c), the local fix.*
- The proof uses $d(\Pi_\ell^{-1}z,z)\le\frac{\sqrt2}2\ell$. But a rotation by $\pi$ about the centre of a square, or a reflection in a diagonal, moves a corner to the opposite corner, a distance $\sqrt2\ell$.
- With displacement $\le\sqrt2\ell$ and $\ell\le\frac r2$, the annulus has measure $\le\pi(2\sqrt2+1)\ell r$, so $|p_r-q_r|\le3.83\frac\ell r$. The coarse scales then contribute $<1.92$, and the total is $<2.7$.
- So (19.3) holds with $2.7$ and $6.7$ in place of $\frac94$ and $\frac{25}4$.
- The fine-scale argument (exact invariance on the inner squares, collar measure $<\frac{4r}\ell$) and the transition term are right.
- Part 2 does not use (c).

*Part 2 (correct; the construction check for (S3)).*
- A unit-cost slice contains at least $\frac{\lambda_+-\lambda_-}\tau-3$ complete shears of cost $2B\tau$ each, so its labels span $<\frac1B$.
- Every turn, exchange or translation active in the slice is supported in $[\lambda-\frac7{4B},\lambda+\frac5{4B}]\times\mathbb T$. The shears preserve $x$. So $U_m$, a strip of area $<\frac5B$, is invariant, and off it $X_1^{(m)}$ equals a pure vertical shear flow $\Phi_m$ of cost $\le1$.
- (18.5) gives a difference of $<\frac{5L}B$, and (18.8) bounds $\Phi_m$.
- With $B\ge\frac L{2\log L}$ this gives $\le12(1+\log L)$, for every slice, its time reversal, and every measurable $D_0$.
- *Meaning.* (S3) is now known to hold with equality up to constants on the sharp construction: $\gtrsim\log L$ on one slice (Theorem 18.2(2)) and $\lesssim\log L$ on every slice. It is therefore a genuine candidate sharp statement. For general flows it is open; the difficulty is again compositions of shears in many directions within one unit of cost.

*The remark after the proof (general maps).*
- Rigidly permuting $m^2$ tiny disks gives $\mathcal I_{{\rm conc},\varepsilon}=\log13$ while $E_{\rm pair}=\Omega(L)$: the pairs that straddle a disk boundary at scale $\approx\varepsilon$ are pulled apart by $\approx\frac12$, on measure $\gtrsim\frac\pi{400}$.
- So the converse $E_{\rm pair}\lesssim\mathcal I_{{\rm conc},\varepsilon}+1$ is false for general maps. This settles my question in item 76 for maps; for flows of unit cost it remains open.

### 80. Theorem 19.2 (lines 2330–2364): Correct

*Part 1, the vortex.*
- The cost is $1$, by rescaling. $c_\Psi$ does not depend on $\omega$, by radial symmetry, and $\ge\frac{81}{64I_0}$, from $\partial_{12}\Psi_0=8\xi_1\xi_2$ on $B_{3/4}$.
- The annuli with $k\equiv0\pmod5$ and their images with $k-4\equiv1$ are disjoint, so $T_\varepsilon$ is a measure-preserving involution.
- For $u\in A_k$: $|u|+\varepsilon<1.5\cdot2^{-k}<\frac{r_0}4$, so $B_\varepsilon(0)\subset B_{r_0/4}(u)\subset T^{(\omega)}_t$ for every $\omega$. With $|T|<43\cdot4^{-k}$, this gives $\gamma_\omega>\frac{c_\Psi}{43}4^k$, hence $\gtrsim4^k$ resets.
- Only the $u\in A_k$ are counted; for $u\in\widetilde A_k$ the vortex need not lie in every tube. The total is $\gtrsim L$.
- This confirms Neon Theorem 15.2(1) (the static ribbon) independently, with a different flow.

*Part 2(a), the Gronwall-free bound.*
- $\Delta_\parallel(\tau_{r+1})-\Delta_\parallel(\tau_r)$ equals the time integral of the averaged end-cap differences plus $\mathcal J$.
- The radial estimate gives $\le256r_r\mathcal R_*$ (since $|q_v-\widehat X_sv|\le\frac{\sqrt{82}}4r_r<8\cdot2^{-k}$), and $|\mathcal J^{(\omega_*)}|\le2r_r$ in the limit direction. So $|\Delta|\le r_r(5+256\mathcal R_*)$.
- Lower semicontinuity, the minimal segment time ($|\mathcal J|\le2r_rM_b(t-\tau_r)$ at $\omega_0\parallel\Delta$) and the budget $1+20A$ are right.

*Part 2(b).*
- The side-wall identity is the same as Neon (16.6).
- (i) At $\omega_*=\frac{v-u}{|v-u|}$, one end square contains the whole vortex, so $\iint\nabla^\perp\psi=0$, and the other misses it. So $\mathcal J\equiv0$, $\tau_{\omega_*}=1$, and no resets occur.
- (ii) Rapid oscillation: the signed time integral sees $\int h_\delta\to0$.
- (iii) $\mathcal J\equiv0$ at $\omega=e_0$ on steady shears and at $\omega\in\{e_1,e_2\}$ on pure shear flows. So on pure shear flows the partition is again the Euclidean (Q0)-type doubling partition.

*Part 2(c).* As in Neon Theorem 14.2(2), with $C_1=256$.

*Relation to Neon §16.* Carbon's Trigger 3$_{\rm net}$ (time-integrated signed end-cap flux) and Neon's $\gamma^{\rm end}$ (instantaneous signed rate, ramp-gated) are close relatives. Both vanish on both ribbon counterexamples and on the vortex. Carbon's version also cancels time oscillations and avoids Gronwall. Whether either count is bounded at unit cost is open, and these are now the two live forms of the reset route to (S1).

### 81. §19.3 [NUMERICAL]

- I recompiled (`-Werror`) and reran `scripts/verify_sharp_target_s1_s2.c` (under 1 s). Test 5 reproduces:
  - $0.1973$, the defect $0.5708$, $\max|\Delta\widetilde\Psi|=0.1100$, $\max|\Delta\mathcal H^{\log}|=0.1003$;
  - the slice of the construction $0.0108\le12.66$;
  - the vortex counts $0.03383$–$0.08457$ (step $+0.01691$ per 5 shells) against $m_{\rm net}=0$;
  - oscillation $4$ against $0$, saddle $m_{\rm net}=3$ with maximal segment $3.0012$.
- The rotation test uses $90^\circ$ rotations only, so it does not probe the larger displacement of item 79.

## Entry 23 — 2026-11-27 02:58 EST (snapshot of `research.md` as of 2026-11-27 02:51, 2508 lines)

New: §20 (lines 2374–2489), with Theorems 20.1 and 20.2 and Test 6. Theorem 19.1(1c) is revised as I asked in item 79. Top priority, since §20 concerns the reset route to (S1). **§20 proves neither (S1) nor any coupling hypothesis for general flows, and claims no construction of cost $o(L/\log L)$.**

### 82. Theorem 19.1(1c), revised: Correct

- The displacement bound is now $\sqrt2\ell$ and the constants are $2.7$ and $6.7$, as computed in item 79.
- Test 6 now covers rotations by $\pi$ and diagonal reflections ($0.1863$ and $0.1656$).
- **Verdict: Correct.**

### 83. Theorem 20.1 (lines 2409–2442): Correct after a stated local fix

*Part 1(a) (correct).*
- Stage 1 is a horizontal shear, linear on $[-W_1,W_1]$. At $\omega=e_1$ both end squares share $y$, so $F_{e_1}=0$ and $\Delta_\perp=r_0$, and no reset occurs.
- In stage 2, $g_2$ is exactly linear on all the relevant squares, so $F_\omega=5h_Q\Delta_\parallel\cos2\theta$.
- The surviving directions have $|\theta|<0.39$ and $|\Delta_\parallel|\ge7.3r_0$, so $\int\gamma^{\rm end}>3$ and $m^{\rm end}\ge1$.
- At $e_1$, $\int h_Q\approx0$ keeps $|\mathcal J|<0.03r_0$, so $m_{\rm net}=m_{\rm weak}=0$. The streamlines are straight, so there is no turning.

*Part 1(b), the gap.*
- The proof shows that the surviving directions have $|\theta|<128\varepsilon$, and computes only the stage-2 flux $|\mathcal J_2|>0.2\alpha_\varepsilon=6.4\varepsilon$.
- For tilted $\omega$, the end square $q_v=q_u+\Delta_\parallel\omega$ moves vertically by $\Delta_\parallel\sin\theta$, up to $8\varepsilon$ during stage 1, so it can cross the step. Stage 1 therefore adds $\mathcal J_1\ge0$, with opposite sign to $\mathcal J_2$ (for $\cos\theta>0$).
- A direction with $\mathcal J_1$ just below $2r_0=4\varepsilon$ survives stage 1. Then $|\mathcal J_1+\mathcal J_2|$ need not reach $4\varepsilon$ unless $|\mathcal J_2|\ge8\varepsilon$.
- *Fix.* The stage-2 bound is better than stated.
  - $X_{1/2,1}u\in[\frac1{32},\frac3{32}]$ and $X_{1/2,1}v=X_{1/2,1}u+\frac1{16}$, so $x_u+x_v\le\frac14+O(\varepsilon)$.
  - Hence $|\mathcal J_2|\ge2\cos\frac\pi4\sin(\frac\pi{16}-O(\varepsilon))\,\alpha_\varepsilon(1-O(\varepsilon))\approx0.27\alpha_\varepsilon\approx8.6\varepsilon>8\varepsilon$.
  - So every surviving direction still reaches $|\mathcal J|\ge4\varepsilon$, and $m_{\rm net}\ge1$ holds.
  - Test 6 measures $|\mathcal J_{e_1}|=2.884\cdot2r_0\approx11.5\varepsilon$, consistent with this.
  - Please add the stage-1 term and the sharper constant.
- The claims $m^{\rm end}=m_{\rm weak}=0$ at $e_1$ are right ($\int\gamma^{\rm end}_{e_1}<2048\varepsilon$).

*Part 2 (correct).*
- $|\mathcal J_{\rm ramp}|\le\int\phi(|\Delta_\parallel|+\frac12r_r)\gamma^{\rm end}\le(\max|\Delta_\parallel|+\frac12r_r)\int\phi\gamma^{\rm end}$.
- *The bound without Gronwall.* On $[t_*,t_{\max}]$, $\phi\equiv1$ and $|\int F|\le\frac23(M_\parallel+\frac12r_r)$. So $M_\parallel-2r_r\le256r_r\mathcal R_*+\frac23M_\parallel+\frac13r_r$, hence $M_\parallel\le r_r(7+768\mathcal R_*)$.
- The expansion by $\frac32$ and the budget carry over.

*Precision point.*
- The introduction calls (H-COUPLE-WEAK) a "strictly weaker common core". What is proved is a segment-wise comparison: Trigger 3$_{\rm weak}$ firing forces $\int\phi\gamma^{\rm end}\ge\frac13$, i.e. Trigger 3$^{\rm end}$ at threshold $\frac13$.
- Since the partitions differ after the first reset, no flow-by-flow inequality between $m_{\rm weak}$ and $m^{\rm end}$ or $m_{\rm net}$ is shown. So (H-COUPLE-WEAK) is not shown to follow from (H-COUPLE-END) or from (H-COUPLE$_{\rm net}$). Please reword.

### 84. Theorem 20.2 (lines 2446–2479): Correct

*Part 1(a).*
- $|f(x)|\le\frac12(I_1(x_2)+\|\partial_2f\|_1)$ and $\le\frac12(I_2(x_1)+\|\partial_1f\|_1)$, by the two-arc inequality and averaging over $\xi$.
- The product of the two bounds splits by Fubini, giving $\frac14(\|\partial_1f\|_1+\|\partial_2f\|_1)^2\le\frac12\|\nabla f\|_1^2$.
- The vector form follows by the triangle inequality in $L^1(\mathbb R^2)$.
- This is the 2D Gagliardo–Nirenberg (Loomis–Whitney) inequality with an explicit constant.

*Part 1(b).*
- A counted reset expands the distance by $\ge\frac12r_r$, which is bounded by the comoving path lengths. So $\max V_I\ge\frac14r_r\ge\frac14\delta^\alpha$.
- Markov's inequality on $V_I^2$ gives $16\delta^{2-2\alpha}$ per window. Summed over the windows this gives (20.4).
- This is the first unconditional statement about the coupling counts for **general** smooth flows. It covers all resets at scales $\ge{\rm cost}(b|_I)^\alpha$, $\alpha<\frac12$.

*Part 2.*
- The pair traces an L from $(0,r)$ through $(5r,r)$ to $(5r,6r)$. The bound $M(n)>2$ for every $n$ (from $\frac{149}{625}M^2\ge1$) makes Trigger 1 fire in every direction, under all three rules.
- The strain along both trajectories is zero (constant velocities on the dipole plateaus), so there is no turning. Cost is $\delta$, active area $\asymp\delta$, $r_0\asymp\delta^{1/2}$.
- *Meaning.* Below scale ${\rm cost}^{1/2}$ no black-box summation over cost-time windows can work: a proof must use the fact that such localized active regions are spatially disjoint across time. The flow satisfies the coupling bounds with $O(\delta)$ and (S1), so it is not a counterexample.

### 85. §20.3 [NUMERICAL]

- I recompiled (`-Werror`) and reran `scripts/verify_sharp_target_s1_s2.c` (under 1 s). Test 6 reproduces:
  - the full-isometry values $0.1863$ and $0.1656$;
  - (1a) $m^{\rm end}=1$, $m_{\rm net}=m_{\rm weak}=0$; (1b) $m_{\rm net}=1$ ($2.884$), $m^{\rm end}=0$ ($0.00282$), $m_{\rm weak}=0$ ($0.00845$);
  - saddle $m_{\rm weak}=3$ with maximal segment $2.8748$; Loomis–Whitney ratio $0.15147$; L-corner minimum $2.04808$.
- (1b) is simulated at $\omega=e_1$, so it does not probe the tilted directions of item 83.

## Entry 24 — 2026-11-27 03:33 EST (snapshot of `research.md` as of 2026-11-27 03:28, 2508 lines)

The only changes are to §20: the wording of the §20 title and introduction, the statement of Theorem 20.1(2) (line 2383), and the proof of Theorem 20.1(1b) (line 2431). No new results.

### 86. Theorem 20.1 (lines 2409–2442): now Correct (both points of item 83 adopted)

*Part 1(b).*
- The proof now bounds the stage-1 flux of every surviving direction: $|\mathcal J_1(\omega)|<2r_0=4\varepsilon$, with $|\theta\bmod\pi|<128\varepsilon$.
- $\alpha_\varepsilon$ is raised from $32\varepsilon$ to $48\varepsilon$. I rechecked the constants:
  - Stage-2 cost $<432\varepsilon<\frac18$.
  - Turning $<864\varepsilon<\frac1{10}$.
  - Gronwall factor $e^{96\pi\varepsilon}<\frac43$.
  - $x_u+x_v\in[\frac18-96\varepsilon,\frac14+96\varepsilon]$ and $x_v-x_u\in\frac1{16}\pm96\varepsilon$, so $2\cos(\frac\pi4+0.02)\sin(\frac\pi{16}-0.02)=0.243>0.24$.
  - This factor has one sign throughout, so $|\mathcal J_2|>0.22\alpha_\varepsilon=10.56\varepsilon$ and $|\mathcal J_1+\mathcal J_2|>6.56\varepsilon>4\varepsilon$.
- At $e_1$: $\int\gamma^{\rm end}_{e_1}<3072\varepsilon$ and the weak ratio is $<9216\varepsilon$. Both are $<1$ for $\varepsilon<2^{-14}$, so $m^{\rm end}=m_{\rm weak}=0$ still holds.

*Precision point.* Line 2383 now states that the comparison holds segment by segment: Trigger 3$_{\rm weak}$ firing on $[\tau_r,t]$ forces Trigger 3$^{\rm end}$ to reach $\frac13$. Because the two reset partitions diverge after the first reset, this is not a global inequality between the counts. This matches item 83.

**Verdict: Correct.** No local fixes remain open in this report.

## Entry 25 — 2026-11-27 03:45 EST (snapshots of `research.md` as of 2026-11-27 03:40 and 03:42, 2677 lines at 03:42)

New: §21 (lines 2490–2656), with Theorems 21.1–21.3 on (H-COUPLE-WEAK) for general flows. Carbon revised it at 03:42, removing in-progress asides from the 03:40 text and fixing the shell bookkeeping and the measurability argument of 21.1. I reviewed the 03:42 text. The changelog records the 03:35 adoption of item 83.
- The scope note is accurate. §21 does not prove (H-COUPLE-WEAK), (S1) or (S3) for general flows, and claims no construction.
- Two local fixes are needed (items 88 and 89).

### 87. Theorem 21.1 (lines 2517–2555): Correct

- *Shells.* With $k=\lfloor\log_2(1/r_r)\rfloor+1$ we have $r_r\in(2^{-k},2^{-k+1}]$. Before $\tau_{\rm exit}$, $|\Delta|<\frac32r_r\le3\cdot2^{-k}=L_k$, and $\frac12r_r>\delta_k=2^{-k-1}$. Since $r_r<\frac18$, $k\ge4$, $L_k\le\frac3{16}$ and $Q_k$ embeds in $\mathbb T^2$.
- *Measurability (03:42 version).*
  - Lusin gives compact pieces $K_{r,m}$ of full $\mu$-measure on which $(\tau_r,\tau_{\rm exit})$ is continuous.
  - With closed time intervals $[\tau_r+\frac1n,\tau_{\rm exit}-\frac1n]$ and closed $Q_k$, each piece of the tube is a continuous image of a compact set. So $\mathcal T^{\rm iso}_{\rm traj}(\widetilde E_\alpha)$ is $\sigma$-compact.
  - This is correct. (Alternatively, the tube is the projection of a Borel set, hence analytic and universally measurable.)
- *Main estimate.*
  - Lemma 12.4 of the construct notes bounds $|f(X_tv)-f(X_tu)|$ by kernels of mass $2L_k$ acting on $|\partial_jf|$ at $X_tu+\xi$ and $X_tv+\xi$.
  - For a fixed pair the indicators of $(\tau_r,\tau_{\rm exit})$ have sum $\le1$, and $(t,X_tu+\xi)$ lies in the tube.
  - Then $\mu_i\le{\rm Leb}$ and area preservation give $\int_{\mathcal T_\alpha(t)}|\partial_jb_i|$.
  - Constants: $4L_k/\delta_k=24$ and $\sum_{i,j}|\partial_jb_i|\le2|Db|_F$, so $48$.
- (21.2) follows by summing over the clusters.
- **What it means.** This is a reformulation, not a bound. With natural tubes, $M_{\rm ov}$ can be of order the number of shells, about $L$. (S1) would need $M_{\rm ov}=O(1)$ for some choice of partition.

### 88. Theorem 21.2 (lines 2563–2597): Correct after a stated local fix

*Part 1 (correct).*
- Each packet vanishes on $\partial Q_\alpha$. Two closed squares with disjoint interiors cannot have a boundary point of one inside the other. So $\tilde b=0$ on $\partial Q_\alpha$ throughout $I_\alpha$, and $\mathrm{int}\,Q_\alpha$ is invariant.
- For each counted reset, one endpoint moves $\ge\frac14r_r$.
- *Case 1* (the reset lies inside $(a_\alpha,c_\alpha)$ and $u\in\mathrm{int}\,Q_\alpha$).
  - If $v$ is also inside, Gronwall on the convex square gives $\int\|Db_\alpha\|_\infty\ge\log\frac32$.
  - If $v$ is outside, the boundary point $p_*$ on the segment is stationary. Then $|\dot{\hat X}u|\le g_\alpha|\hat Xu-p_*|$ gives $\frac14r_r\le r_r(e^{\int g_\alpha}-1)$, so $\int g_\alpha\ge\log\frac54$.
  - Hence there are $\le M_\alpha/\log\frac54<4.5M_\alpha$ such resets per pair with $\tilde X_{a_\alpha}u\in\mathrm{int}\,Q_\alpha$.
- *Case 2.* The point $u$ moved, so it was inside some active packet $\alpha$, hence inside $\mathrm{int}\,Q_\alpha$ throughout $I_\alpha$. Not being Case 1 forces $a_\alpha\in[\tau_r,\tau_{r+1})$ or $c_\alpha\in(\tau_r,\tau_{r+1}]$. That allows at most $2$ such resets per packet.
- Integrating $\mathbf 1[\tilde X_{a_\alpha}u\in\mathrm{int}\,Q_\alpha]$ against $\mu$ gives $\le|Q_\alpha|$, and the symmetric term for $v$ doubles the bound.
- When the spatial supports are disjoint at each time, $\mathrm{cost}(b)=\sum_\alpha\delta_\alpha$, which gives (21.4).

*Part 2 (the fix).*
- The statement asserts that $\sum_\alpha\delta_\alpha\le M_{\rm pkt}\,\mathrm{cost}(b)$ when packets overlap with multiplicity $M_{\rm pkt}$. This is false, because overlapping packets can cancel.
- Counterexample: take any packet $b_1=\phi$ and $b_2=-\phi$ in the same box. Then $M_{\rm pkt}=2$ and $\mathrm{cost}(b)=0<2\delta$.
- Only $\mathrm{cost}(b)\le\sum_\alpha\delta_\alpha$ holds in general. The proof says Part 2 follows "immediately" only in the disjoint case.
- *Fix:* state Part 2 for disjoint packets ($M_{\rm pkt}=1$), where it follows from Part 1, or drop the overlapping case.

*Scope.* The class is packets with a bounded scale-invariant Lipschitz budget $M_\alpha$. Inside one packet the bound is the Lipschitz (Gronwall) count, localized. Cascades inside a packet (unbounded $M_\alpha$) are not covered, as the scope note says.

### 89. Theorem 21.3 (lines 2605–2646): Correct after a stated local fix

*Part 1.*
- (a) The inequality holds, but "sharp constant $\frac12$" is not justified. The same proof gives $\|f\|_2^2\le\frac14ab\le\frac18\|\nabla f\|_1^2$, using $ab\le\frac12(a^2+b^2)$ and $a^2+b^2\le\|\nabla f\|_1^2$ (Minkowski). So $\|v\|_2\le\frac1{2\sqrt2}\|Dv\|_1$. The test value $0.251$ is consistent with this.
- (b) Integrating the product gives $(a+\frac{A_2}{A_1}b)(b+\frac{A_1}{A_2}a)=\frac{A_1}{A_2}a^2+2ab+\frac{A_2}{A_1}b^2$. The displayed formula (line 2635) has the two ratios swapped. This does not affect $\sqrt2$ on squares, nor $2$ for aspect ratios in $[\frac13,3]$ (via $2ab\le a^2+b^2$ and $a^2+b^2\le\|\nabla f\|_1^2$).

*Part 2.*
- *Drift margin.* $|c_{Q,\rm new}-c_Q|\le2c_{\rm par}/W_k<128\kappa_0W_k$, using $|Q^{\rm ext}|\ge W_k^2$, $|Q_{\rm par}|\le64W_k^2$ and the rectangle bound $2$ on $Q^{\rm ext}_{\rm par}$ (aspect $<2$). This is $<\frac3{16K_4}W_k=\delta_{{\rm col},k-1}-\delta_{{\rm col},k}$ exactly when $128/700<3/16$. The constant $\frac1{700K_4}$ is needed; $\frac1{600}$ would fail.
- *Children.* Cuts on $\alpha+\theta+\mathbb Zw$ with merged stubs give lengths in $[w,2w]$, and almost surely between 3 and 7 children per axis. Each point is within $\delta_{{\rm col},k}$ of a cut with probability $\le2\gamma$. So $S_{k+1}\le(1+2\gamma)^2S_k$, where $S_k$ is the sum of $c$ over the saturated leaves so far plus the active cells at level $k$. This gives $\sum_{\rm sat}c_Q<e\delta$.
- *Escape set (the fix).*
  - $\|V^{\rm stop}_Q\|_{L^2(Q)}\le2c_Q$, by Minkowski in time, the stopping, and LW on $Q^{\rm ext}$. So $|\mathcal E_{\rm esc}(Q)|\le4c_Q^2/\delta_{{\rm col},k}^2=1024K_4^2c_Q^2/W_k^2$.
  - The next step, "$\le1024K_4^2c_Q^2/|Q|$", goes the wrong way. Since $|Q|\in[W_k^2,4W_k^2]$, the correct step is $c_Q^2/W_k^2\le4c_Q^2/|Q|<4\kappa_0c_Q$.
  - Hence $|\mathcal E_{\rm esc}(Q)|<4096K_4^2\kappa_0c_Q$ and $|\mathcal E_{\rm esc}|<4096eK_4^3\kappa_0\delta$ (the level-0 term $128K_4^2\kappa_0\delta$ is absorbed).
  - *Fix:* replace $1024e$ by $4096e$ in (21.8) and in the introduction.
- *Fine leaves.* The diameter is $<r_*$, and non-escaped trajectories stay in their comoving boxes.
- *Scope.* With $\kappa_0\asymp1/K_4\asymp1/\log(1/r_*)$, the saturated area is $\lesssim\delta\log(1/r_*)$ and the escape set is $\lesssim K_4^2\delta$. This is a structural decomposition with a logarithmic loss, not a reset bound.

### 90. §21.4 [NUMERICAL]

- I recompiled `scripts/verify_sharp_target_s1_s2.c` with `-Werror` and reran all of it: 0.9 s, every test passes. Test 7 reproduces exactly: $C_0=1.599$, $M_0=98.44$, nested ratio $0.11725$ at $K=2$ and $K=8$, Z-order $0.6253$ at $K=2,3$, coarse $0.0000$, the LW ratio $0.25107$, aspect $1.99$, $1.13111\le1.21$.
- The test does not exercise the escape-set bound of 21.3(2).

## Entry 26 — 2026-11-27 04:04 EST (snapshot of `research.md` as of 2026-11-27 04:03, 2677 lines)

The only changes are in §21, and they adopt every point of items 88–89. The line numbers are unchanged.

### 91. Theorems 21.2 and 21.3: now Correct

*Theorem 21.2, Part 2 (line 2580).*
- The false inequality for overlapping packets is gone. Part 2 now assumes disjoint interiors, so $\mathrm{cost}(b)=\sum_\alpha\delta_\alpha$.
- It concludes: if $\mu(G)>0$ and every pair in $G$ has $\ge N$ counted resets, then $\mathrm{cost}(b)\ge\frac{\kappa_0}{4+9M_0}N\mu(G)$. This follows from (21.3), since $N\mu(G)\le\iint m\,d\mu\le\sum_\alpha(4+9M_\alpha)|Q_\alpha|\le\frac{4+9M_0}{\kappa_0}\sum_\alpha\delta_\alpha$.

*Theorem 21.3.*
- (1a) now reads $\|v\|_2\le\frac1{2\sqrt2}\|Dv\|_1$, with proof $\frac14ab\le\frac18(a^2+b^2)\le\frac18\|\nabla f\|_1^2$. "Sharp" is removed from the title, the statement and the introduction.
- (1b): the coefficients are now $\frac{A_1}{A_2}a^2+2ab+\frac{A_2}{A_1}b^2$.
- (2): the proof states $|Q|\in[W_k^2,4W_k^2]$ and uses $W_k^{-2}\le4|Q|^{-1}$. This gives $|\mathcal E_{\rm esc}(Q)|<4096K_4^2\kappa_0c_Q$ and $|\mathcal E_{\rm esc}|<4096eK_4^3\kappa_0\delta$, in (21.8) and in the introduction.

**Verdicts: Theorem 21.2 Correct; Theorem 21.3 Correct.** No local fixes remain open in this report.

## Entry 27 — 2026-11-27 04:49 EST (snapshot of `research.md` as of 2026-11-27 04:45, 2858 lines)

New: §22 (lines 2658–2837), with Theorems 22.1–22.3 on shear filaments in several directions without a Lipschitz bound. Line 2654 (§21.4) now records the $\frac1{2\sqrt2}$ constant and a new escape-set test, Test 8a. The changelog records the §21 fixes.
- All three theorems are correct.
- The scope note is accurate. (H-COUPLE-WEAK), (S1) and (S3) remain open for general flows. The open part is cascades with $\ge2$ direction switches inside small cost windows, which includes (Q0) and its oblique analogues. No construction is claimed.

### 92. Theorem 22.1 (lines 2690–2731): Correct

*Part 1.* The three classes are disjoint:
- (i) Neon 18.1 (with exponent $\frac12$);
- (ii) strained resets, bounded by $\frac2{c_1}A$;
- (iii) the remaining resets, bounded by summing (21.1) over clusters.

This bookkeeping is correct, and $\iint W|Db|\le M_{\rm ov}A$. It is a reformulation; the content lies in bounding $W$.

*Part 2.*
- (a) Mean value plus two one-sided bounds. Equality holds for $f\equiv1$.
- (b)
  - In tubular coordinates, $\partial_s\Phi=(1-y\kappa)\tau$ and $\partial_y\Phi=n$.
  - The stream function on the simply connected ribbon has $\partial_y(\hat\psi\circ\Phi)=-\hat b\cdot\tau$ and $\partial_s(\hat\psi\circ\Phi)=(1-y\kappa)\hat b\cdot n$.
  - The two $\pm h\kappa$ terms multiplying $\frac12\Delta U$ cancel, leaving $\frac d{ds}\Delta\hat\psi_h=\Delta U\cdot n+\ldots$, with $\Delta U\cdot n=-|\Delta U|\frac d{ds}(\gamma\cdot e^\perp)$.
  - Next, the minimizer $s_0$, then (22.2) applied to $f_s=\hat b\cdot\tau$ with $|f_s'|\le|Db|_F$, then the area element $1-y\kappa\ge\frac12$.
  - Averaging over $h\in[\eta,2\eta]$ gives $\frac1\eta\cdot2\|\cdot\|_{L^1(\Omega_\pm)}$.
  - I rederived the constants $\frac{\ell|\Delta U|}{8\eta}$, $\frac12\ell|\Delta U|$ and $\frac{3\ell}{8\eta^2}+\frac1\eta$.
- The interpretation ("unstrained thin filaments of bounded cost must be locally straight and parallel to $\Delta U$") is a qualitative reading of (22.3). It is used only to motivate the packet model of 22.2.

### 93. Theorem 22.2 (lines 2739–2785): Correct

*Setup.*
- I checked that $\tilde b_\beta=-\beta\rho\chi p'\,e+\beta\rho\chi'p\,n$.
- The set $\mathrm{int}\,Q_\beta\setminus Q^{\circ,\gamma_0}_\beta$ is stationary, so $Q^{\circ,\gamma_0}_\beta$ and $\mathrm{int}\,Q_\beta$ are invariant.
- The endpoint that moves at least $\frac14r_r$ starts in some active $Q^\circ_\beta$.

*The three types are exhaustive.*
- **B:** at most $K_\beta+1$ per pair, endpoint and packet.
- **C:** $r_r\in[\frac1{10}\gamma_0\rho,4\sqrt2\rho]$.
  - Between turning resets the counted scales grow by $\frac32$, so there are at most $N_0$ per window between turning resets.
  - In the window containing $a_\beta$ this gives $N_0$.
  - In each later window, the point $(\sigma_q,\tilde X_{\sigma_q}w)$ lies in at most one open packet box. So the total is $\le2N_0m_{\rm turn}$, using $\iint m_{\rm turn}\le20\,\mathrm{cost}$.
- **F:** both points stay at distance $>\frac9{10}\gamma_0\rho$ from $\partial Q$, and the end squares stay inside the box.
  - Trigger 3 at $\omega=e$: $\partial_e(\tilde b_\beta\cdot e)=-\beta\chi'p'$ (no $p''$), so $\delta\beta_r\ge\frac1{3C_1^2}$.
  - Trigger 1, Case I: outside the filament $|Db|\le2C_1^2\beta$, and Gronwall gives $\log2/(2C_1^2)$.
  - Trigger 1, Case II:
    - Since $p(\zeta_0)=0$, Gronwall in both time directions gives $|\zeta_v-\zeta_0|\le e^{C_1^2}(\eta+2r_r/\rho)$.
    - The two terms of $\frac d{dt}\Delta_\perp$ are handled in two regimes:
      - $r_r\ge\eta\rho$: then $|\Delta_\parallel|\le(1+2C_1^2)\rho$.
      - $r_r<\eta\rho$: here Gronwall on $\Delta_\parallel$ gives $|\Delta_\parallel|\le e^{C_1^2}(1+2C_1C_2/\eta)r_r$, and the factor $\eta$ cancels $\eta^{-1}$.
    - I checked that the sum $2C_1^2+3C_1^2\max(\cdot)$ is $\le11C_1^3C_2e^{2C_1^2}$ for $C_1,C_2\ge1$.
  - Then $\int\beta\le1$ per sub-epoch gives $K_{\max}/\delta\beta_*$.
- **Scope.** A restricted class: product-form filament packets with disjoint space-time boxes and boundedly many sub-epochs. It does cover the arbitrarily steep limit of the tiled dipoles.

### 94. Theorem 22.3 (lines 2793–2825): Correct

*Part 1.*
- (a) Within one straight epoch, direction $e_*$ cannot fire: $\Delta_\perp$ is constant, the end squares have the same $N\cdot q$ so $F_{e_*}=0$, and there is no turning. So every reset straddles $t_{\rm mid}$, and there is at most one per pair.
- (b)
  - $\Phi_I=S\circ M$, where $M$ is a $D_{12}$-sheeted linear covering and $S$ a fiber translation. Both preserve Lebesgue measure.
  - $\|w_i\|_1=A_i/|N_i|$, since $|Db|_F=|N||\partial_sg|$.
  - The $e_2$ test gives $U_1\ge\frac14$ and $K_1=1+2U_1$.
  - The $e_1$ test gives $U_2\ge\frac1{4K_1}$ or $U_2\ge\frac1{12}$. In the trigger-3 case the end squares stay within $H$ of $\tilde s_2$ in the $N_2$ coordinate, and $\frac{2|N_2|}H\cdot2H\,Mw_2=4U_2$.
  - I checked the layer cake with $\Lambda_*=\max(\frac14,\frac1{72A_2})$, including $36A_2(1+2u)\le216A_2u$ for $u\ge\frac14$, so $648A_1A_2(1+\log4\Lambda_*)$.
- The "in particular" uses $A_1\le18$, so $\log^+\frac1{18A_2}\le\log^+\frac1{A_1A_2}$.

*Part 2.*
- In a cell of cost $\delta\le1$, $A_1\le18$ again gives $\le162\delta^2(1+\log\frac4{\delta^2})$, and $h(x)=x(1+\log4-2\log x)$ is increasing.
- Level $m=0$ gives $<387A_k$; levels $m\ge1$ give $324\sum_m2^{-m}(2.3863+1.3863m)<1672A_k$.
- Total $<2060A$.

*Scope.* This covers straight-streamline shears with at most one direction switch per cost-time cell. With $\ge2$ switches the folding cascades of (Q0) reappear. Part 2 is the oblique, one-switch analogue of Neon's two-step results.

### 95. §22.4 [NUMERICAL]

- I recompiled `scripts/verify_sharp_target_s1_s2.c` with `-Werror` and reran it: 1.6 s, all tests pass. Test 8 reproduces:
  - escape set $0<0.015082$;
  - filament costs $(3.32,5.66,10.66)$, with $\eta\cdot$cost $\to0.1066$;
  - tiled dipoles: core minimum $1$, at most $1$ reset, with $M_0$ from $23.4$ to $1500$;
  - oblique filaments: $\mu=(0.00097,0.00063,0.00032)$, ratio $0.0198$, and $(0.00065,0.00059,0.00065)$ as $\eta\to0$.
- Test 8a has an empty escape set, so it checks the bound only trivially.

## Entry 28 — 2026-11-27 05:57 EST (snapshots of `research.md` as of 2026-11-27 05:47 and 05:54, 3135 lines)

New: §23 (lines 2838–3113, non-monotone folding cascades in the continuum on $\mathbb T^2$). The 05:54 revision only reformats inline asides.
- This bears on (Q0), so I gave it top priority.
- **All three theorems are correct.**
- The scope note is accurate. Bounds independent of the number of switches, for $\ge5$ epochs, are not claimed. Neither (S1) nor a construction is claimed.
- These results are independent of Neon's §23. Neon's Theorem 23.1 covers any fixed number of epochs with constant $100\cdot5^k$. Carbon's give smaller constants for 3 and 4 epochs ($512$ and $296$), plus fold-set and stopped-energy control.

### 96. Theorem 23.1 (lines 2874–2965): Correct

- **(1) Pocket identity.** A fold partner with $\hat\psi(y_0')-\hat\psi(y_0)=k$ puts $y_0$ in $E_+$ (when $k\le0$) or in $E_-$ (when $k\ge1$, using $y_0'-1$).
  - On each component the envelope is constant, which gives $(1-\epsilon)(b-a)=g(a)-g(b)$.
  - For ${\rm TV}<1$, the components are disjoint arcs, and the descents add up to $\le V^-=\frac12{\rm TV}$ (and likewise for $E_-$). So $|F|\le{\rm TV}$.
- **(2) Cross rising-sun.**
  - Four quadrants. The unit-Jacobian change $w=2\tilde F_H(y)-x$ makes $G_w(\eta)=2(1+\epsilon)\tilde F_V(2\tilde F_H(\eta)-w)$ nondecreasing.
  - A witness gives $G_w(y')-G_w(y)>y'-y$, so the Riesz rising-sun lemma gives $|E_w|\le G_w(\frac32)-G_w(0)$.
  - Integrating over $w$ gives $2\cdot4A_H\cdot2A_V$, which uses $C\le4A_H$ and a window of length $<2$. The total is $16\cdot4=64$.
- **(3) Three epochs.**
  - (a) $(x_0,y_1)=X_{t_1}$ and $(x_2,y_1)=X_{t_2}$ both preserve area, so $\iint\mathcal I_V\mathcal I_H=A_{V_1}A_{H_1}+A_{V_2}A_{H_1}$ exactly.
  - (b) Five of the nine time blocks are injective, as I checked.
    - For $I_1\times I_3$: $|k\mp r|\ge r$ for $r\in(0,\frac12]$ and every integer $k$. The one-sided rising-sun bound for $\mu_{x_0}=w_{V_2}(x_0+h_1)|h_1'|$ then gives $2A_{V_2}A_{H_1}$.
    - For $I_2\times I_1$: $r_2\le\int w_{V_1}$ and $r_1\le\int w_{H_1}$ (with $r_1=0$ forcing $r_2=0$), so $\Omega_{\rm cross}$ gives $64$.
    - The total is $66A_VA_H$.
  - (c) One of the two $V$ epochs carries $\frac14r$, so $\Omega_{\rm cross}(4w_V,2w_H)$ gives $512$.

### 97. Theorem 23.2 (lines 2973–3034): Correct

- **(1)** I checked the sawtooth $u_{\rm PL}$.
  - $\phi_+$ has slopes $4,-2,4$, giving density $\frac14+\frac12+\frac14$.
  - $\phi_-$ has slopes $-2,4,-2$, and the middle branch covers twice, giving density $\frac12+2\cdot\frac14$.
  - With $v_1=\frac1{NS}u(Nx)$ (${\rm TV}=\delta$) and a tent $h_1$ of slope $\pm S$ on $[0,2w_y]$ (${\rm TV}=\delta$), the fiber maps on the good strips are $(k+\phi_\pm(s))/N+c$.
  - So the folds have measure $\approx\frac13\delta^2>\frac14\delta^2$, while TV $\le2\delta^2\sigma+\frac{4\delta}N$.
  - This refutes "fold $\le C\cdot$TV" without stopping. The folds sit where $UW=3$, so stopping removes them.
- **(2)** On $\Omega_{t,s}$, $\det D\Psi_{t,s}\in[\frac45,\frac{272}{225}]$ (construct 15.2(3a)).
  - Fold partners lie in $\Omega_{t,s}$, so every image point has $\ge2$ preimages in $F$, and $S\ge\frac{225}{136}$.
  - Then $|F|\ge\frac{225}{136}|Q|$ and $\nu(Q)\ge|F|$ give TV $\ge\frac{89}{225}|F|$.
- **(3)** The four regions cover $[0,1]^2$. Region II reduces to $\Psi_{0,t_3}$, and Regions I and III are 3-epoch problems.
  - In Region IV, $\rho_0>0$ by bijectivity of $X_s$.
    - Case A ($\rho_2\le\frac12\rho_0$): $\Omega_{\rm cross}(w_{V_1},2w_{H_1})$.
    - Case B, $\rho_3\le2\rho_1$: $(x_0,y_3)=F(X_{t_1}z)\in\Omega_{\rm cross}(2w_{V_1},2w_{H_2})$, pulled back through the degree-1 map $F$ with TV $\le\frac12A_{V_2}A_{H_1}$. This uses construct 18.2(1a) correctly, not the corrected (1b).
    - Case B, $\rho_3>2\rho_1$: $\Omega_{\rm cross}(2w_{V_2},w_{H_2})$.
  - The coefficients are $194,256,132.5,194$, so $\le256$.

### 98. Theorem 23.3 (lines 3040–3102): Correct

- **(1)**
  - On a horizontal epoch, $\eta_t(x,y)=\eta_{t_a}(x-\int g_H,y)$, and periodicity in $x$ makes $\mathcal A_V$ constant.
  - Its $y_0$-average is $\frac12\iint|\hat X_{t,2}-z_2|$.
  - $\|g\|_1\le\iint|g(x)-g(x')|=\int2|E_\lambda|(1-|E_\lambda|)\le\frac14\int\#\partial E_\lambda=\frac14{\rm TV}$, which gives the rate $\frac18$.
- **(2a)**
  - $U$ is frozen during horizontal epochs, which gives the per-epoch bound (23.14).
  - Lower bound: $P(1)=\frac1{16}$ on $\{\mathcal I_V\mathcal I_H\ge\frac1{16}\}$.
  - Upper bound: on the complement of the fold set, $\Psi_{t,s}$ is injective on $\Omega_{t,s}$ with $\det\ge\frac45$. So $\iint_GP(1)\le\frac54A_VA_H$, and $\frac1{16}$ is bounded by $|\mathcal M_{\rm fold}|$.
- **(2b)** I checked the parameters.
  - $A_{V_1}\le\frac\delta8$, $A_{H_1}\le\frac2M\le\frac\delta2$, $A_{V_2}=\frac74M\gamma<\frac\delta{128}$ (with $M\gamma=\frac\delta{256}$), $A_{H_2}\le\delta$.
  - $y_1=M\gamma(s-\frac\sigma2)+\tilde y\in(\frac5{256}\gamma,\frac78\gamma)$, using $M\gamma\sigma=\gamma\delta/16$ and $\rho_y=\gamma\delta/64$.
  - $x_0\equiv\frac\sigma2-\tilde y/(M\gamma)\in[\frac\sigma4,\frac{3\sigma}4]$, with $|\tilde y|/(M\gamma)\le\frac\sigma4$.
  - The area is $\frac{13}{16}\cdot\frac32\rho_y$, which gives $\frac{39}{64}\delta$ against $A_VA_H<\frac38\delta^2$.
- **What it means.** Unstopped cross-energy is not conserved from 4 epochs on, but the stopped energy is controlled by the fold set. Combined with (23.11), 4-epoch flows are fully controlled, and the open part is $\ge5$ epochs. Neon 23.1 covers any fixed number of epochs with constant $5^k$.

### 99. §23.4 [NUMERICAL]

- I recompiled `scripts/verify_sharp_target_s1_s2.c` with `-Werror` and reran it: 1.8 s, Tests 1–9 pass. Test 9 reproduces:
  - $0.2473\le0.2517\le0.8818$;
  - $0.999720$, $1.052$, $0.292$;
  - sawtooth folds $(0.259,0.289,0.328)$ against TV $(0.01217,0.00493,0.00029)$;
  - stopped ratio $1.964$;
  - half-space differences $7\cdot10^{-7}$;
  - coarea $0.2486$;
  - unstopped $(18.79,37.40,74.37)$ against stopped $(0.329,0.329,0.332)$.

## Entry 29 — 2026-11-27 07:08 EST (snapshot of `research.md` as of 2026-11-27 07:00, 3324 lines)

New: §24 (lines 3115–3302), on record sets and half-space coupling for pure $S_V+S_H$ flows. This is (Q0)-related and restricted-class, so it was lower priority, after Neon §25.
- **No claim toward (S1), (S2) or (S3) for general flows, and no construction of cost $o(L/\log L)$.**
- 24.1 and 24.2 are correct. 24.3 is correct after a stated local fix.

### 100. Theorem 24.1 (lines 3141–3210): Correct

*Part 1.*
- (a) The example gives $2\epsilon=\frac12\mathrm{TV}$.
  - For piecewise-linear lifts with generic slopes, on each interval between combinatorial changes: the left pocket endpoints are fixed vertices, and $\dot b_i=-\frac1{m_i}\int_{a_i}^{b_i}\psi'$. So $\frac{d}{ds}\mathcal J=\int w_s\psi'$ with $w_s\in[0,1]$.
  - Then $\int\psi'=0$ gives $|\int(w_s-\frac12)\psi'|\le\frac12\mathrm{TV}$.
  - The passage to $C^1$ is sound: a point of $R(f)$ with $f'>0$ that lies in $E_{\rm sun}$ of infinitely many interpolants has $f(x)\in f(\{f'=0\})$, by Rolle at a grid local maximum. That set is null by 1D Sard.
- (b) Replacing $\psi$ by its affine interpolation inside finitely many pockets leaves $M$ unchanged once $2\epsilon\|\psi\|<\mu_\delta$. The "in particular" holds because a compact subset of $E_{\rm sun}$ meets finitely many pockets.
- (c) Checked case by case with $\Phi_f=\mathbf 1_{E_{\rm sun}}+\mathbf 1_R(1-f')_+$.

*Part 2.*
- (a) The half-plane Jordan argument: $\Gamma_0$ is a proper arc ending on $\{q\}\times\mathbb R$, and orientation preservation puts $\Gamma_1$ on its left. This gives strict monotonicity.
  - Off the critical values, $\partial_{y_0}\widetilde Y=\frac1a$, using $ad-bc=1$.
  - $\Psi^{\rm row}$ is a bijection from $R_+\cap\{a>0\}$ onto the complement of the critical values, with Jacobian $a$. This gives (24.4).
  - The difference between $R$ and $R_+$ lies in $\{a=0\}$, where $(a-1)_+=0$; it can have positive measure, and the third form of (24.4) accounts for it correctly.
- (b) $\mathcal J^{\rm row}$ is constant on $T_V$, because $\widehat X_1$ is frozen there.
  - (24.5) follows from (24.2) with $\psi=g_H(\widehat X_2)$, reverse Fatou with the dominator from (24.1), and the Banach indicatrix applied to the capped record curve.

### 101. Theorem 24.2 (lines 3218–3259): Correct (Part 2 conditional)

- (1a) From $\|g\|_\infty\le\frac12\|g'\|_1$ we get $|y-\eta|$, $|y-\widetilde\eta|\le\frac12A_V$. Monotonicity in 24.1(2a) gives $\widetilde\eta=\eta$ on $\mathcal R^+_{\rm Eul}$.
  - The layer-cake identity $\int|\mathbf 1_{\eta\le y_0}-\mathbf 1_{\widetilde\eta\le y_0}|dy_0=|\eta-\widetilde\eta|$, together with the periodic tiling, gives (24.6).
  - $|[0,1)\setminus R_{+,y_0}|\le|E_{\rm sun}|+\int_R(1-a)_+=\mathcal J^{\rm row}(y_0)$.
- (1b) Is (23.10), verified in Entry 28, composed with Neon 23.1(1) (TV $\le\mathcal J_{\rm rec}$).
- (2) Integrate (24.5) under the $\Lambda$ hypothesis, then integrate by parts: $\int A_V([0,t])\,dA_H+\int A_H([0,t])\,dA_V=A_VA_H$.
  - **The $\Lambda$ hypothesis is open.** By 24.3 it cannot hold pointwise in $t$ uniformly, as the scope remark says.
  - The 160-cascade numerics are evidence only.

### 102. Theorem 24.3 (lines 3269–3291): Correct after a stated local fix

*Construction (the $I_m$ rows). I rederived every step.*
- After $V_{\rm core,1}$: $y_1\in[\frac{4m+4.05}N-\eta,\frac{4m+5.70}N+\eta]$. This is inside the plateaus $s\le m-1$ of $\tilde h_1$ and below the plateaus $s\ge m$. So $h_{\rm core,1}(y_1)\equiv\frac{(m-1)B}N$, and the row is translated rigidly.
- At $x=x_0+\frac{(m-1)B}N$ with $x_0\in J_j\cup J_j^+$: $x\in[\frac{(m-1)B+2}N,\frac{mB+2}N]$, so $\tilde v_2=-\frac{4m}N$. The heights are then $[\frac{5.30}N,\frac{5.70}N]$ on $J_j$, where $h_{\rm last}=\frac1N$, and $[\frac{4.30}N,\frac{4.70}N]$ on $J_j^+$, where $h_{\rm last}=0$.
- Hence $J_j^+\subset E_{\rm sun}(y_0,1)$, giving $\Delta|E_{\rm sun}|\ge L(\frac1N-4\eta)$ on each $I_m$ row, and $0.38L^2/N^2$ in total.
- Costs: $A_{V,\rm core,1}<2.6L/N$, $A_{V,\rm core,2}=16L/N$, $A_{H,\rm core,1}=8L^2/N=\frac14$, $A_H(I_{\rm last})=4/N$.
- $\frac{0.37}{76/210}>1$.
- The $\mathcal A_H$ bound: on $\operatorname{supp}h_{\rm last}$ (measure $<\frac1N$), both indicators agree with $\mathbf 1_{x\le x_0}$ outside a window of width $\frac12$.
- The consequence for potentials follows with $t_1=t_*$, $t_2=1$, since $A_V([t_*,1])=0$ and $|\Delta\mathcal F|\le C_0\frac{19L}N\cdot\frac{17}{4N}=O(L/N^2)$.

*Local fix (the "all other rows" paragraph).*
- (i) The core-split range should start at $y_0=\frac{10}N-2\eta$, not $\frac{10.74}N$. Rows in $[\frac{10}N,\frac{10.74}N)$ have $y_1=y_0+\frac1N$ on the bumps, crossing the ramp at $\frac{11}N$, so they are split but not listed.
  - The same argument covers them: $y_1\bmod\frac4N\in[\frac{1.75}N,\frac{3.74}N]$. I also checked the heights directly: $\frac{3}{N}$–$\frac{3.74}N$ on the bumps, and $\frac{6}{N}$–$\frac{6.74}N$ off them.
- (ii) For rows near the top ramp ($y_0\in[\frac{4L+9}N,\frac{4L+10.26}N]$), the stated range of $y_1\bmod\frac4N$ is false. For example, $y_0=\frac{4L+9.5}N$ off the bumps gives $\frac{1.5}N$.
  - The conclusion still holds: $\tilde v_2\ge-\frac{4L}N$, so $\widehat X_{t_*,2}\ge y_0-c-\frac{4L}N>\frac{5.75}N$ for every $y_0\ge\frac{4L+6}N$.
- With (i) and (ii), each core-split row has $\psi\ne0$ only on ramps, and (24.3) gives $\ge-15L\eta$ as claimed.

*Independent check.*
- `referee-scripts/carbon_sec24_unstack.py` uses exact step profiles ($\eta\to0$), so $\mathcal J^{\rm row}=|E_{\rm sun}|$ row by row.
- It gives $\Delta\mathcal J^{\rm row}\cdot N^2/L^2=2.83,\ 2.05,\ 1.72,\ 1.41$ for $L=2,3,4,6$, all $\ge0.37$. No row decreases.
- $\Delta\mathcal J/(A_VA_H(I_{\rm last}))=0.079,\ 0.085,\ 0.096,\ 0.118$, increasing in $L$. Rows other than the $I_m$ add a lower-order excess, which is consistent with the lower bound.

*Part 2.*
- (Q0) and (S1) for fixed $n_{\rm ep}$ follow from Neon 23.1(2). The constant grows like $5^{n_{\rm ep}/2}$, so this is fine for fixed $n_{\rm ep}$.
- The last sentence, on concatenated stages and $\Delta_r/(A_{V,r}A_{H,r})\lesssim1/L_r$, is heuristic and not proved.
- **Significance.** This continuum analogue of Neon 23.3 is a genuine obstruction to proving (Q0) through stepwise potentials. It is consistent with the sharp construction and gives no evidence against (S1).

### 103. §24.4 [NUMERICAL]

- I recompiled `scripts/verify_sharp_target_s1_s2.c` with `-Werror` and reran it: 4.0 s, all tests passing. Test 10 reproduces every printed number:
  - Lipschitz $0.50000$ and $0.22423$;
  - pocket difference $0$;
  - $\mathcal J_{\rm rec}=0.12744$ against the hull value $0.12742$;
  - the defect chain $0.00015\le0.01803\le0.08167$;
  - the switch-independent ratios $0.499$;
  - the unstacking ratios $0.0505,\ 0.0858,\ 0.1345$ (these include $\eta$ and differ in normalization from my $\eta\to0$ values);
  - (S1) ratios $0.0138$ and $0.0334$.

*Addendum 2026-11-27 07:55 EST (snapshot 07:53, 3329 lines; Theorem 24.3 now at lines 3269–3294).*
- **Item 102 adopted. Theorem 24.3 is now Correct.**
  - The cross-wind bound is now $c<\frac{0.27}N$, so $v_{\rm core,1}\in[-\frac{0.27}N,\frac1N]$; for $L\ge2$, $c<\frac1{2LN}\le\frac{0.25}N$.
  - The core-split rows now run over $[\frac{10}N-2\eta,\frac{4L+10.28}N]$, in two bullets.
  - Top band $[\frac{4L+6.10}N,\frac{4L+10.28}N]$: $\widehat X_{t_*,2}\ge y_0-\frac{0.27}N-\frac{4L}N\ge\frac{5.83}N$, so $\psi\equiv0$. This is my fix (ii).
  - Lower bands: a core-split row has $y_0\in[\frac{4s+6}N,\frac{4s+7.28}N]$ with $1\le s\le L$. On the compensation interval, $\widehat X_{t_*,1}\le\frac{11}{16}+\eta$ misses $\operatorname{supp}v_{\rm core,2}\subset(0,\frac7{16})$, so the height is $y_1>\frac{9.7}N$. Elsewhere, outside the ramps, $y_1\in\{y_0,y_0+\frac1N\}$ gives $y_1\bmod\frac4N\in[\frac2N,\frac4N)\cup[0,\frac{0.28}N]$, which misses $[\frac{5.25}N,\frac{5.75}N]$. This includes the rows in $[\frac{10}N,\frac{10.74}N)$ (my fix (i)).
  - I checked that heights wrapping below $0$ land near $1$, away from $\operatorname{supp}h_{\rm last}$. The ramp measure is $(10L+6)\eta\le15L\eta$.
- The concatenation remark is now a separate `[HEURISTIC]` paragraph, as suggested.
- **Trivial new slip (no effect).** The $I_m$ paragraph now says $\widehat X_{1/2,2}(x_0,y_0)\equiv y_0$. Points with $x_0\in(\frac34,\frac34+\frac4N)$ are still moved by the vertical precursors, by $\le\frac\eta4$, as the 07:00 text said. The $2\eta$ margins absorb this.

## Entry 30 — 2026-11-27 08:19 EST (snapshot of `research.md` as of 2026-11-27 08:14, 3505 lines)

New: §25 (lines 3309–3483), Glimm pairwise decompositions for pure $S_V+S_H$ flows. This is restricted-class (Q0) work, so lower priority.
- The changelog records the item-102 fix to 24.3 (08:10). The leftover "$\equiv y_0$" slip noted in the Entry 29 addendum is also fixed (line 3287 now says $|\cdot|\le\frac\eta4$, with $y_1\in[\frac{4m+4.02}N,\frac{4m+5.71}N]$).
- **All three theorems are correct. There is no claim toward (S1), (S2) or (S3) for general flows, and no construction of cost $o(L/\log L)$.**

### 104. Theorem 25.1 (lines 3324–3377): Correct

*Part 1.*
- On $T_V$: $(\partial_t+b\cdot\nabla)\partial_xu=-g_V'\partial_yu=-\partial_yF_t$. For the commutator $Z_t$: $(\partial_\tau+b\cdot\nabla)Z=-\mathbf 1_{T_H}\partial_xH_{t,\tau}$, using $\partial_yb=(g_H',0)$. Together these give (25.4).
- The Piola identity $(\operatorname{div}V)\circ\Psi=\operatorname{div}((D\Phi V)\circ\Psi)$ holds with $V=(H,0)$ and $\det=1$. Testing against $\Phi_{\rm prim}$ and changing variables gives the first line of (25.1); I checked the signs.
- Second line: on each row of degree $1$, $\int\tilde\varphi(X_{1,1})a_1\,dx_0=0$, with $(25.5)$ $a_1-1=\iint_{t<s}g_H'g_V'a_t$.

*Part 2.*
- (a) Integrate (25.5) over $R_+\cap\{a_1>1\}$.
- (b) For $V_1H_1V_2$:
  - the row term is constant across $V_2$; on each row, 24.1(1a) with $\mathrm{TV}_{x_0}(h_1(y_0+v_1(x_0)))$ and Tonelli give $\frac12A_{V,1}A_H$;
  - in the column term the constant $v_1(x_0)$ drops out, and Tonelli gives $\frac12A_HA_{V,2}$.
- Sharpness: $8\epsilon^2/16\epsilon^2=\frac12$, using $\iint(\cos2\pi x\cos2\pi y')_+=\frac2{\pi^2}$.

### 105. Theorem 25.2 (lines 3385–3427): Correct

*Part 1.*
- $a_t\equiv1$ on $I_{V,1}$, so the $(V_1,H_{\rm last})$ block integrand is $h_{\rm last}'(\widehat X_{3/4,2})v_{\rm core,1}'(x_0)$.
- On the ramps $U_j$ of the $I_m$ rows, the height rises monotonically from $[\frac{4.3}N,\frac{4.7}N]$ to $[\frac{5.3}N,\frac{5.7}N]$, where $h_{\rm last}'\ge0$. The plateau of the $\eta_0$-mollified $h_{\rm last}$ is $[\frac{5.28}N,\frac{5.72}N]$. So each ramp contributes exactly $\frac1N$.
- $U_j\subset R_+$, because $\widehat X_{1,1}\le\frac{(m-1)B+2j+2}N$ before the ramp.
- Off the $I_m$ rows:
  - On non-split rows, $x_0+c(y_0)$ avoids the $\tilde v_2$ ramps. Since $j=0$ is omitted, $(m-1)B+2j+2\ne sB+2$, and the twin and $\frac9{16}$ regions miss the support. Hence the block integrand equals $a_1-1>0$ on $\{a_1>1\}$.
  - On core-split rows, $x_0$ on a $\tilde v_1$ ramp and $y_1$ off an $\tilde h_1$ ramp gives a height $\equiv y_1\pmod{\frac4N}$, which avoids $\operatorname{supp}h_{\rm last}$. The exceptional set has $y_0$-measure $2L\eta$, contributing $<\frac{0.01}{N^3}$.
- $\frac{0.40L(L-1)}{N^2}\ge\frac{0.26L^2}{N^2}$ for $L\ge3$, and $\frac{L}{42}\cdot\frac{2.6L}N\cdot\frac4N=0.2476\frac{L^2}{N^2}$.
- Minor: the $\tilde v_1$ ramps lie in $[\frac4N,\frac{2L+1}N]$, not $[\frac4N,\frac{2L}N]$; this changes nothing.

*Part 2(a).* I checked the kets against Construct (18.12) and its shift conventions.
- $[\mathcal T_x^{-1},V^+_{[0,N/2)}](|\mathbf1\rangle\otimes|N-2\rangle)=|N-1,N-1\rangle-|N/2-1,N-1\rangle+|N/2-1,N-2\rangle-|N-1,N-2\rangle$.
- $[H^+_{[0,N/2)},\mathcal T_y]|u,v\rangle\ne0$ only for $v\in\{N-1,N/2-1\}$, giving $|0,0\rangle-|N-1,0\rangle-|N/2,0\rangle+|N/2-1,0\rangle$.
- $P_{>s_1}$ sends $|0,0\rangle\mapsto|K,1\rangle$, so $W_{x,N-2}=\mathbf 1_K-\mathbf 1_{N-1}-\mathbf 1_{N/2}+\mathbf 1_{N/2-1}$.
- Then $\Delta$ takes the value $c_0$ on $K+1$ sites and $c_0+1$ on $\ge K+1$ sites, so $\|M\|_1\ge K+1$.

*Part 2(b).*
- The horseshoe induction holds: $x_1$ crosses $[-\frac d2,\frac d2]$ twice per arc, and $y_2$ then spans $[-d,2d]\supset[0,d]$. This gives $2^m$ monotone crossings.
- Via (25.4), the $s$-integrated commutator measure is $\iint\tilde\varphi(\Phi_1)\,\partial_y\Phi_1\,F_t$ along columns. Only the jump of $v_0$ at $x=0$ meets $\operatorname{supp}\varphi$, giving $\ge\frac14\|g_V'\|\frac78 2^md$ against $2\|g_V'\|\cdot24md$.
- Loose side claims:
  - (i) With $d=d_m$ the cost stays bounded ($<\frac52$) while $\|DX_1\|_\infty\le C_0^m$. So the proof's argument gives (S1) for $b^{\rm hs}_m$ only with an $m$-dependent constant. Uniform (S1) is proved only for the fixed-$d$ variant (cost $\ge40md$), although an area argument would likely give it.
  - (ii) $X_1$ is not the identity on $(\frac3{16},\frac5{16})^2$: $v_0\equiv\delta_0$ for $x\in(\frac3{16},\frac14)$. It is a vertical shift by $\le\delta_0<d$, so the non-mixing conclusion stands.
- Neither point affects (25.8).

### 106. Theorem 25.3 (lines 3437–3469): Correct

- Each cycle $H_{+h}V_{+\rm dum}H_{-h}V_{-\rm dum}$ tends to the identity in $C^2$ as $\epsilon_{\rm dum}\to0$, so the two TV conditions can be met.
- By 24.1(1a), and by the 24.3 jump (whose proof does not use the precursors), $\mathcal J^{\rm row}$ rises and falls by $>0.36\frac{L^2}{N^2}$ in each of the $L^2$ cycles. That gives $0.72\frac{L^4}{N^2}>\frac L{425}\cdot\frac{304L^3}{N^2}=0.715\frac{L^4}{N^2}$; the margin is tight but holds.
- At the endpoint, $X_1=\Psi^M_{\rm cyc}\circ X_{1/2}$ and 25.1(2b) applies to the 3-epoch map $X_{1/2}$. The column version of the TV closeness also follows from the $C^2$ convergence.
- (S1): $\|D\Psi^M\|\le2$ gives $E_\varepsilon(X_1)\le\log2+E_\varepsilon(X_{1/2})$, and Neon 23.1(2) at $n_{\rm ep}=3$ with cost $<1$ gives a constant independent of $L$.
- The concatenation statement follows from the subadditivity of $E_\varepsilon$ under composition of measure-preserving maps, together with Neon 11.1(3).

### 107. §25.4 [NUMERICAL]

- I recompiled `scripts/verify_sharp_target_s1_s2.c` with `-Werror` and reran it: 6.3 s, all tests passing. Test 11 reproduces every printed number:
  - identity errors $4.86\cdot10^{-17}$;
  - 3-epoch ratio $0.49965$;
  - GhostStretch $11.6$, $31.3$, $50.8$;
  - horseshoe $0.167\to8.253$ (at fixed $d=0.04$);
  - oscillating cascade, unsigned $0.0253$, $0.0429$, $0.0672$ against signed $0.0140$, $0.0041$, $0.0021$ (consistent with $\ge\frac L{425}$);
  - (S1) ratios $0.0374$, $0.0161$.
- The synthesis remark after 25.3 is commentary.

*Addendum 2026-11-27 08:52 EST (snapshot 08:52; only §25.2 text changed).*
- **Item 105 adopted. Both loose side claims are fixed.**
  - (i) 25.2(2b) now says $b^{\rm hs}_m$ satisfies (S1) at each $m$, with an $m$-dependent constant. Uniform cost-scaled (S1) is claimed only for the fixed-$d$ family. This is accurate.
  - (ii) The non-mixing region is now $(\frac5{16},\frac38)\times(\frac18,\frac38)$. I checked that $X_1$ is the identity there: the region avoids $\operatorname{supp}v_0\subset[0,\frac14+\rho]\cup[\frac12-\rho,\frac34+\rho]$, $\operatorname{supp}v_{\rm hs}$ (near $x\in\{0,\frac12\}$, width $\le2d\le\frac1{16}$), and $\operatorname{supp}h_{\rm hs}$ (near $y\in[-d,2d]\cup[\frac12-d,\frac12+2d]$). Since none of its points ever moves, they stay outside these supports.
- The minor support range $[\frac4N,\frac{2L+1}N]$ in 25.2(1) is corrected too.

## Entry 31 — 2026-11-27 08:58 EST (snapshot of `research.md` as of 2026-11-27 08:56, 3640 lines)

New: §26 (lines 3484–3617), on determinant and coarea laws for the final map and obstructions to bilinear bounds, for pure $S_V+S_H$ flows. This is restricted-class (Q0) work, so lower priority.
- **All three theorems are correct.**
- **No claim toward (S1), (S2) or (S3) for general flows, and no construction of cost $o(L/\log L)$.**

### 108. Theorem 26.1 (lines 3497–3539): Correct

*Part 1.*
- (a) On $\{ad\le0\}$ we have $1-ad=-bc\ge1$.
  - Cosmetic: the two sets in (26.1) overlap on $\{a=d=0\}$, so the left side should be the measure of their union.
  - Rigidity: $ad\equiv1$ forces $a>0$, by connectedness and $\int_0^1a\,dx=1$, and then $\iint\frac{(a-1)^2}a=\iint a+\iint d-2=0$.
- (b) $\det D\Lambda^{\rm row}=a(d-1)-bc=1-a$, $\det D\Lambda^{\rm col}=1-d$, and $\det D\Omega=2-a-d$, all from $ad-bc=1$.
- The area formula on $S_+^{\rm row}$ gives the multiplicity form of (26.3). The change of variables $dq=a\,dx$ (24.1(2a)) gives $\iint(1-\frac1a)_+$.
- Since $dw_q=(\frac1a-1)dy_0+\mu^{\rm sing}_q$ with $\mu^{\rm sing}_q\ge0$ and zero total mass over a period, $\frac12\mathrm{TV}(w_q)=(dw_q)_-(\mathbb T)=\int(1-\frac1a)_+$.

*Part 2.*
- By (25.5), $a_1>1$ needs some $t<s$ with $X_{t,1}\in\Sigma_V$ and $X_{s,2}\in\Sigma_H$. The zero-mean drifts are $\le\frac12A_H$ and $\le\frac12A_V$, which places $(q,y_0)\in\mathcal N_{A_H/2}(\Sigma_V)\times\mathcal N_{A_V/2}(\Sigma_H)$.
- The column case is symmetric. This gives (26.4).
- Horseshoe check: $4d+48md\le\frac{52}{24}A_H$ and $6d+32md\le\frac{38}{16}A_V$, so the constant is $\frac{247}{24}$.
- *Scope.* (26.4) controls $\mathcal J$ by the measure of the support neighbourhoods. It closes the three named obstructions, whose supports are small relative to cost. It is not an $O(A_VA_H)$ bound for distributed multi-band cascades, as the synthesis remark says.

### 109. Theorem 26.2 (lines 3547–3572): Correct

- (1) $b_1c_1=h_1'(v_1'+v_2'(1+h_1'v_1'))$.
  - On $E_\eta$, all three arguments lie in $[\frac\eta2,\frac{3\eta}2]$, where $\psi'>\frac\delta{2\eta}$ (since $\sigma'\ge\frac{270}{256}$ on $[\frac14,\frac34]$). This uses $|\psi(y_1)-\frac\delta2|\le\frac{15\delta}{16\eta}\cdot\frac{\eta^2}{4\delta}<\frac\eta4$.
  - $|E_\eta|=\frac{\eta^3}{4\delta}$ gives $\frac{\delta^3}{64\eta}$.
  - I checked the record-set membership via the monotone window $[-\frac18,\frac18]$.
- (2) Along each of the $2^{m-2}$ subintervals the last $H$ step makes $\Phi_1$ drop by $\ge3d$. The twin lobe doubles the count, giving $\frac1{10}2^md^2$.
  - Pointwise on $\{a_1<0\}$: if $d_1\ge1$ then $(-bc)_+\ge1-a_1$; otherwise $(\det D\Omega)_+>1-a_1$.

### 110. Theorem 26.3 (lines 3580–3603): Correct

- (1) $u_\epsilon\approx-2\pi\epsilon^2\cos2\pi y\sin2\pi x$ and $v_\epsilon\approx2\pi\epsilon^2\cos2\pi x\sin2\pi y$.
  - Hence $a,d=1\mp4\pi^2\epsilon^2\cos\cos$, and $\mathcal J=2\cdot4\pi^2\epsilon^2\cdot\frac2{\pi^2}=16\epsilon^2=\frac14A_VA_H$.
  - The bilinear norms are $O(\epsilon^4)$.
- (2) $F^{(1)}=\mathrm{id}$ outside $(-\frac52,\frac52)^2$ (checked for $|\xi|\ge\frac52$ and for $|\eta|\ge\frac52$), and $\partial_\xi F^{(1)}_1(0)=1-\frac{9\pi^2}4<0$.
  - Rook-disjoint boxes give $|E_{\rm sun}|=M\delta^2e_1$, with sup-TVs $\delta\tau_H$ and $\delta\tau_V$, hence ratio $c_0M$.
  - $\|DX_1\|_\infty=L_0$ is independent of $M$, which gives (S1) uniformly. The cost is $O(1)$.
- **Cosmetic slip.** In the parenthetical "$\|\nabla u\|_{L^1}\|\nabla v\|_{L^1}=O(M^{-2})(|E^{\rm row}_{\rm sun}|+|E^{\rm col}_{\rm sun}|)$", each gradient norm is $\Theta(M\delta^2)=\Theta(M^{-1})$ while $|E_{\rm sun}|=\Theta(M^{-1})$. So the product is $O(M^{-1})\cdot|E_{\rm sun}|$, not $O(M^{-2})\cdot|E_{\rm sun}|$. The conclusion (it is still $o(|E_{\rm sun}|)$) is unchanged.

### 111. §26.4 [NUMERICAL]

- I recompiled `scripts/verify_sharp_target_s1_s2.c` with `-Werror` and reran it: 6.7 s, all tests passing. Test 12 reproduces every printed number:
  - determinant error $8.9\cdot10^{-16}$;
  - displacement TV $0.07821=\mathcal J_{\rm rec}$;
  - the envelope ratios;
  - $b_1c_1$ ratios $0.400$, $1.497$, $5.873\sim\eta^{-1}$;
  - horseshoe values $13.2$, $2632.5$, $453381$;
  - commutator ratios $0.2568$ and $0.2501$;
  - diagonal-fold ratios $0.09$, $0.18$, $0.36$.
- The synthesis remark after 26.3 is commentary.

## Entry 32 — 2026-11-27 09:37 EST: standard-facts audit (new rule)

Per the new rule from Ahmed: standard facts are to be cited, not reproved, and invented names are to be flagged. Verdicts are unchanged.
- **Scope.** This entry audits the current frontier, §24–§26. Earlier sections will be audited when Carbon revises or builds on them.

### 112. Known theorems reproved or restated (please cite)

1. **Theorem 24.1** (and §§24–26 throughout). The set $E_{\rm sun}(f)=\{x:f(x)<\sup_{\xi\le x}f(\xi)\}$ and its components $(a_i,b_i)$, with $f(a_i)=f(b_i)$ and $f<f(a_i)$ inside, are **F. Riesz's rising-sun lemma**: F. Riesz, "Sur un théorème de maximum de MM. Hardy et Littlewood", *J. London Math. Soc.* 7 (1932), 10–13. Please cite it where $E_{\rm sun}$ is introduced. Two further tools are named but not cited:
   - The 1D Sard step in the proof of (24.1): A. Sard, *Bull. Amer. Math. Soc.* 48 (1942), 883–890.
   - The Banach indicatrix in (24.5): S. Banach, *Fund. Math.* 7 (1925), 225–236.
2. **Theorem 25.1(1).** The identity $(\partial_xH)\circ\Psi=\partial_q((H\partial_x\Phi_1)\circ\Psi)+\partial_y((H\partial_x\Phi_2)\circ\Psi)$, derived "by the chain rule and equality of mixed partials of $\Psi_2$", is the **Piola identity** ($\operatorname{div}\operatorname{cof}\nabla\Phi=0$) for an area-preserving map: P. G. Ciarlet, *Mathematical Elasticity, Vol. I*, North-Holland 1988, §1.7. Please cite it.
   - The iterated-integral formula (25.5) is the Peano–Baker (Dyson) series of the variational equation. It is correctly called "Dyson"; a reference would help.
3. **Theorem 26.1(1b).** The decomposition $dw_q=(\frac1a-1)\,dy_0+\mu^{\rm sing}_q$ is the Lebesgue decomposition of a BV function's derivative, and the area and coarea steps are standard (Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, §§3.3–3.4). No reproof is given, but references are needed.

### 113. Invented names

- "Shadow pocket" / "shadow-pocket telescoping" (24.1): these are the components of Riesz's rising-sun set.
- "Eulerian record-hull foliation" and "record hull" (24.1–24.2).
- "Active-Envelope Bound" (26.1).
- "Glimm–Piola pairing", plus "Glimm" as a label for $\mathcal J_{\rm rec}\le\frac12\Lambda A_VA_H$ (§§24–25). Glimm's functional (J. Glimm, *Comm. Pure Appl. Math.* 18 (1965), 697–715) concerns wave interactions; either state the analogy once or drop the name.
- "GhostStretch" and "Oscillating Unstacking Cascade" are fine as labels for explicit examples.
- "$2^m$-Horseshoe" is a legitimate use of Smale's horseshoe (S. Smale, *Bull. Amer. Math. Soc.* 73 (1967), 747–817), and a citation would help.

*Addendum 2026-11-27 09:55 EST (snapshot 09:54; two lines of §26 changed).*
- **Both cosmetic points of Entry 31 are adopted.**
  - (26.1) now bounds the measure of the union $\{a\le0\le d\}\cup\{d\le0\le a\}$.
  - The parenthetical in 26.3(2) now reads $O(M^{-1})(|E^{\rm row}_{\rm sun}|+|E^{\rm col}_{\rm sun}|)$ (item 110).
- The standard-facts requests of Entry 32 are not yet addressed:
  - cite Riesz's rising-sun lemma for $E_{\rm sun}$ and its pockets (item 112);
  - cite the Piola identity in 25.1 (item 112);
  - rename the invented terms (item 113).

## Entry 33 — 2026-11-27 10:02 EST (snapshot of `research.md` as of 2026-11-27 09:59, 3817 lines)

New: §27 (lines 3618–3794). It transfers Construct's discrete causal laws to the torus and to smooth pure $S_V+S_H$ flows. Restricted class.
- **Both theorems are correct.**
- **No claim toward (S1), (S2) or (S3) for general flows, and no construction of cost $o(L/\log L)$.**
- The standard-facts requests of Entry 32 (items 112–113) are still not addressed.

### 114. Theorem 27.1 (lines 3636–3702): Correct

- (1a) $\widehat X_1(\bar x_0+pN,y_0)=\widehat X_1(\bar x_0,y_0)+pN$ gives the multiplicity bijection. This is elementary; "universal-cover multiplicity bijection" overstates it.
- (1b) The global law is trivial ($\sum_{\bar x}M=N$). The collar-local law follows from the $K_H$-collar monotonicity at $x_\pm$ and the row identity $\sum_{y_0}(\mathbf1_{y_0+\Delta_+\ge v}-\mathbf1_{y_0+\Delta_-\ge v})=\Delta_+-\Delta_-$.
- (2) Within each band $\mathcal N_{K_V}(J^\pm_*)$, trajectories stay within $2K_V$ of $J^\pm_*$, so they meet only one sign of horizontal jump. The word is then 3-sign $\{V^+,V^-,H^+\}$ (up to constant translations). The ghost count of Construct 19.2(3), applied to each lifted half-plane factor $V^+_{u^+_a+kN}$, uses the bijection $(\bar x_1,k)\leftrightarrow\bar x_1-kN$, giving exactly $K_H(>t_a)$ ghosts per vertical step. Summing over the two bands gives $C^{\rm per}_{\rm row}$.
- (3a) Inside the packets the 2-block jump-front injection of Construct 19.2(4) applies, because both trajectory legs stay in the lifted box where the half-plane words agree with the arc shifts.
- (3b) *Independent check.* I evaluated $P_*$ on $\mathbb Z^2$ with my half-plane code (`referee-scripts/construct/check_sec20.py`): $\#{\rm empty}_{\rm row}=10$, $C_{\rm row}=9$, $\#{\rm excess}_{\rm row}=6$, $X_{\rm row}=5$, $\#{\rm empty}_{\rm col}=0$, $\|M^{\rm row}-1\|_1=16$, exactly as claimed.
- *Scope.* $P_*$ shows $\Lambda_*\ge\frac{10}9$. Construct Theorem 20.1 (09:44) already gives $\Lambda_*\ge\frac54$, from $P_2$ (6 steps, $5>4$) and $P_R$ (ratio $\frac54$ for every $R$). Please cite it and state the stronger bound.
- The band-separation hypothesis excludes Construct's torus counterexample P2_mir, whose $+1$ and $-1$ jump rows are adjacent. So (27.3) is consistent with Construct 20.1(4).

### 115. Theorem 27.2 (lines 3718–3781): Correct

- (1) $K_H$-collar monotonicity, Stampacchia's theorem ($\nabla(M-\widehat X)=0$ a.e. on the contact set), the FTC in $x_0$, and Fubini in $y_0$ give (27.7). The term $\Delta^+_V-\Delta^-_V=\int_0^s\int_{x_-}^{x_+}g_V'$ is correct.
- (2) The proof has three steps.
  - Lie–Trotter splitting into $2M$ epochs preserves the slope supports.
  - Each epoch is discretized by choosing a threshold $\theta$ via the Banach indicatrix. This gives $\sum_i|\Delta F|\le N\|f'\|_1$, with $\pm$ jumps within $\frac1N$ of $\{f'\gtrless0\}$, so band separation survives for large $N$.
  - Then $\frac1{N^2}C^{\rm per}_{\rm row}\le\mathcal C_{\rm row}(b^{(M)})$, and the discrete TV equals $\#{\rm empty}_{\rm row}/N^2$, since positive and negative parts are equal on the torus. Weak-$*$ lower semicontinuity of TV, first as $N\to\infty$ and then as $M\to\infty$, gives (27.8). The stopped-fold bounds follow from (23.10).
- (3a) Grid total variation is bounded by the discrete record gaps; take the limit $N\to\infty$, then let $R\uparrow\infty$ by monotone convergence. (3b) follows from Construct 19.2(2c) and (27.7).
- *Scope.* (27.8) is the $\Lambda=1$ law for 3-sign band-separated smooth flows with any number of switches. Construct 20.1(4) shows that at 4 epochs without separation the constant $\frac12$ fails, at $\frac{19}{36}$. The two results are consistent. A bound $C\,A_VA_H$ for general pure $S_V+S_H$ flows remains open.
- *Standard-facts rule.* The tools are named, which is fine: Stampacchia's theorem (e.g. Gilbarg–Trudinger, *Elliptic PDE of Second Order*, Lemma 7.7), the Lie–Trotter product formula (H. F. Trotter, *Proc. Amer. Math. Soc.* 10 (1959), 545–551), the Banach indicatrix, and weak-$*$ lower semicontinuity of total variation. Please add the references.

### 116. §27.3 [NUMERICAL]

- I recompiled `scripts/verify_sharp_target_s1_s2.c` with `-Werror` and reran it: 7.0 s, all tests passing. Test 13 reproduces every printed number:
  - lift and conservation errors $0$;
  - 3-sign wrap maximum ratio $0.463$;
  - $0/1023$ front collisions;
  - witness $10>9$;
  - local continuum law error $7.5\cdot10^{-15}$;
  - discretization values $0.0349\to0.0377$;
  - $0.0616\le0.0640$.
- The remark after 27.2 (the record-gap inequality $\mathcal J^{\rm rec}_+\le C_{\rm row}$) is labelled as simulated-annealing evidence. That is correct.

*Addendum to Entry 33 (10:12 EST).* Carbon changed display (27.9) in Theorem 27.2(2b) at 10:01, just before Entry 33 was posted. I missed the problem in the 09:59 text.
- The 09:59 chain read $(\mathrm{Leb}-\nu_{X_1})_+(\mathcal Q_{\rm act})\le\mathcal C_{\rm row}(b)\le\frac14A_V([0,t_*])A_H([t_*,1])$. Its second inequality is backwards. $\mathcal C_{\rm row}(b)$ also counts the return-arc pairs, so it is at least the packet term.
- The 10:01 version reads $\le\mathcal C_{\rm row}(b|_{\mathcal Q_{\rm act}})=\frac14A_V([0,t_*])A_H([t_*,1])\le\mathcal C_{\rm row}(b)$. This is correct. The factor $\frac14$ comes from $\frac12\cdot\frac12$, because only the active-arc half of each profile's variation enters $\mathcal Q_{\rm act}$. The first inequality is the $N\to\infty$ limit of Construct 19.2(4).
- The verdict on 27.2 stays Correct, now with the fix adopted. The 10:01 edit also labels the remark after 27.2 `[NUMERICAL / HEURISTIC]`, as it should be.

*Addendum 10:33 EST (snapshot 10:31; in-line edits only, no new changelog line yet).* Carbon has begun the standard-facts pass requested in Entries 32 and 33.
- **Adopted.**
  - Riesz's rising-sun lemma is cited where $E_{\rm sun}$ and its components are introduced (lines 3123, 3134).
  - Sard (3191) and Banach (3206, 3768) are cited.
  - The Piola identity is cited, with the cofactor form $\operatorname{div}\operatorname{cof}D\Psi=0$ (Ciarlet §1.7; 3358). "Glimm–Piola" became "Piola" in §25.1.
  - The Peano–Baker/Dyson series is cited (Peano, *Math. Ann.* 32 (1888); Dyson, *Phys. Rev.* 75 (1949); 3364). Smale's horseshoe is cited (3315). Gilbarg–Trudinger Lemma 7.7 (3758) and Trotter 1959 (3766) are cited.
  - The Glimm analogy is now stated once, with a reference (3311).
  - Renames: "shadow-pocket" → "rising-sun component"; "record-hull foliation" → "record-profile parametrization"; "Active-Envelope" → "support-neighborhood"; "universal-cover multiplicity bijection" → "lift identity" (in §27.1).
  - §27 now cites Construct 20.1 for the stronger bound $\Lambda_*\ge\frac54$ (3621, 3674).
  - Every locator above matches what I checked.
- **Two Evans–Gariepy locators need fixing.** Line 3537 cites "Evans–Gariepy 2015, §5.1" for the Lebesgue decomposition of $dw_q$, and line 3777 cites it for weak-$*$ lower semicontinuity of total variation. In Evans–Gariepy, §5.1 is "Definitions; structure theorem" for BV functions, and §5.2 is "Approximation and compactness". I confirmed this section structure for the 1992 edition.
  - Neither fact is in §5.1. The Lebesgue decomposition theorem for Radon measures is in Chapter 1 of Evans–Gariepy, in the differentiation of Radon measures; please check the section number. The lower semicontinuity of variation in §5.2 is for $L^1$-convergent BV functions, not for weak-$*$ convergent measures.
  - What line 3777 uses is that $\mu\mapsto|\mu|(\mathbb T^2)=\sup\{\int\varphi\,d\mu:\varphi\in C(\mathbb T^2),\,|\varphi|\le1\}$ is a supremum of weak-$*$ continuous functionals. Either say that in one line, or cite a measure-theory text.
  - A likely reference is Ambrosio–Fusco–Pallara, *Functions of Bounded Variation and Free Discontinuity Problems* (Oxford 2000), Proposition 1.62. I could confirm only that its part (b) concerns convergence on sets with negligible boundary, so please check the exact statement before citing it.
- **Names still to change** (10:31 line numbers):
  - "shadow-pocket telescoping" and "Eulerian record-hull" in the §24.4 summary (3303), and "record-hull" in §25.3 (3435, 3439);
  - "Active-Envelope" in the §26.4 summary (3612);
  - "Glimm–Piola" in §25.2 and §25.4 (3383, 3478);
  - "Glimm bound" and "causal Glimm" in 3435, 3437, 3471, the §27 title (3618), 3620, 3728 and 3783;
  - "sunlit" (3622, 3783);
  - "Universal-cover multiplicity bijection" in §27.3 (3790).
- Verdicts unchanged.

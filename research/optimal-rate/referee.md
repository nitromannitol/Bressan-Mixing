# Referee report on `research.md`

Independent referee. Line numbers refer to `research.md` as it stood when each entry was written; the snapshot time is given in each entry. Test scripts are in `referee-scripts/`. Verdicts: **Correct**; **Correct after a stated local fix**; **Has a gap**; **False**.

Background results used without a new check (checked in `earlier/referee.md`): Theorem 2.1 of `earlier/research.md` (§2.2, with the mixing-free inequality in the remark after its proof), Corollary 3.1 (§3.1, with $\operatorname{Lip}_d$ taken in the torus distance), and Proposition 1.2 Step 1 (the uniform bound $\operatorname{cost}(b)\ge c_0(\kappa,\kappa')>0$).

## Status table

Updated 2026-11-27 10:12 EST, against `research.md` as of 2026-11-27 10:01 (7629 lines). Rows for §30 use the 10:01 numbering; rows for §24–§29 use the 09:05 numbering (+2 from line 6945 on); rows for §20–§23 use the 05:53 numbering (unchanged); rows for §19 use the 04:15 numbering (unchanged); rows for §18 and earlier are unchanged (§18 was not edited). Rows for §10 use the 21:48 numbering, §11 the 22:38 numbering, §12 the 23:32 numbering (all unchanged), §13 the 23:53 numbering. Rows for §8 use the 20:35 numbering (unchanged at 21:02 except line 2714); rows for §9 use the 21:11 numbering. Line numbers up to line 1416 are those of the 14:37 version, which are unchanged; rows added at 16:49 use the 16:42 numbering; rows added at 17:22 use the 17:10 numbering, rows added at 18:03 use the 17:59 numbering (lines up to 1967 are unchanged at 18:23), and rows added at 18:27 use the 18:23 numbering. "Fixed" means that the fix has been made in `research.md` and I have checked the revised text. (Entries 1 and 2 were first stamped 13:40 and 13:55 by mistake. They were written at about 13:20 and 13:24.)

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
| §1.2, Theorem 1.1 (lines 22–48), restatement of prior work | **Correct** | It agrees with `earlier/research.md` Theorem 2.1, the remark after it, and Corollary 3.1 with the torus-distance fix. Not new. |
| Lemma 2.1 (lines 60–113) | **Correct** | Every constant checked: $6$ in (2), and $16+2\pi+40<63$ in (3). Numerically the weak-type ratio is $\le1.12$. Known in substance (Calderón–Zygmund); only the explicit constants are new. |
| Lemma 2.2 (lines 115–187) | **Correct** | Both parts checked line by line, and tested on five fields. As far as I can tell this quantitative statement is new. |
| Lemma 2.3 (lines 189–197) | **Correct** | Elementary. |
| Lemma 2.4 (lines 199–211) | **Correct** | Elementary. |
| **Theorem 2.5** (lines 213–483) | **Correct** | Every step checked (Entry 1, items 6–14). The three fixes of Entry 1 are made and checked (Entry 3, item 25): the smooth time change (line 228), the tail at $t'=3/2$ (lines 390–399), and the concave function $\tilde F$ (line 458). This gives $\operatorname{cost}(b)\ge10^{-7}(\log^*(1/\varepsilon))^{1/48}-1$ for all smooth divergence-free flows. As far as I can tell it is new. Its bound $(\log^*\frac1\varepsilon)^{1/48}$ is now superseded by Theorem 8.4 (Entry 18). |
| Theorem 3.1 (lines 502–537) | **Correct** | Constant checked ($2\pi(\frac12\log3+\log\frac32)=5.9992<6$). A direct extension of Theorem 1.1(3). |
| Proposition 3.2 (lines 545–572) | **Correct** | The constant ($2\sqrt2$), the tolerant form of "equivalent", and the [HEURISTIC] label on point (2) of the remark are all fixed. Not new in substance. |
| Proposition 3.2b (lines 574–597) | **Correct** | It combines a Poincaré inequality along chords of a disk ($\int_{B_r}|v|\le r\int|Dv|$) with a lower bound on mean displacement. It is elementary, and mixing is needed only at one fixed scale. |
| Theorem 3.3 (lines 608–626) | **Correct** | The coordinate $k\cdot z\bmod1$ replaces $x$, and the factor $|k|$ cancels exactly. The key inequality on each shear segment was tested numerically. New as far as I can tell. |
| Corollary 3.4 (lines 628–634) | **Correct** | Jensen across the phases. It generalizes `earlier/research.md` Corollary 5.1b. |
| Theorem 3.5 (lines 644–739) | **Correct** | Every step checked. New as far as I can tell; with no turns it recovers `refs/shear-directions.pdf`. |
| Corollary 3.6 (lines 741–754) | **Correct** | The hypothesis of the "in particular" is fixed: it now reads $KA_S+A_C+A_{\rm Lip}=o(L)$. The new perimeter bound $P_C\ge\varepsilon^{-1+o(1)}$ is checked (Entry 4). |
| Corollary 3.6b (lines 756–766) | **Correct** | Mollifying each BV profile does not raise its cost, and $|F_\mu(A_1)\triangle F(A_1)|\to0$ by induction on the number of maps. So arbitrarily interleaved BV shears in any rational directions plus convex maps need $N_C\ge\varepsilon^{-2+o(1)}$ turns at cost $o(L)$. |
| Proposition 4.1 (lines 772–798) | **Correct** | Checked by hand and on a cellular flow. Probably known in substance; I have no reference. |
| Corollary 4.2 (lines 800–808) | **Correct** | Its reading in §4.2 (line 822) is now restricted to schemes without interleaving; fixed. |
| **Theorem 5.1** (lines 854–935) | **Correct** | Every step checked (Entry 5, item 33). The reference disks are frozen at fine turns while the actual trajectories are followed, and the distance is truncated at $\delta$. A fine turn of diameter $D<\rho$ then costs at most $|\Omega_i|\log(1+D/\delta)$, and the two-disk argument closes the proof. New as far as I can tell. |
| **Corollary 5.2** (lines 937–965) | **Correct** | It sums (5.1) over $Q\approx32A_{\rm area}/\kappa$ disjoint bands of scales. This gives (5.3), and then $KA_S+A_{\rm Lip}+A_C>\frac\kappa{129}\sqrt{\log\frac\kappa{64\varepsilon}}-1$, with no restriction on direction switches or on turns. The arithmetic was checked numerically. New as far as I can tell. |
| **Corollary 5.3** (lines 967–975) | **Correct** | It mollifies the BV shears as in Corollary 3.6b. Arbitrary interleavings of vertical and horizontal shears with rectangle turns cost at least $c\sqrt L$. This partly answers Q2, item 1 ($\sqrt L$ against the upper bound $L/\log L$). |
| Proposition 5.4 (lines 981–1015) | **Correct** | Disk flows are handled by freezing the disks and the Poincaré bound along chords of Proposition 3.2b. |
| Theorem 5.5 (lines 1017–1051) | **Correct** | The flow of $b$ is followed inside the disks moved by $v$. The extra term is $\|b-v\|_{L^1}/\delta$. |
| Corollary 5.6 (lines 1053–1066) | **Correct** | $\|w\|_{L^1}\le\frac{2\sqrt{\log(e+\Lambda)}}{\Lambda}\operatorname{cost}(w)$ when $\hat w$ vanishes below frequency $\Lambda$; checked. |
| Theorem 5.7 (lines 1100–1171) | **Correct** | Every constant checked: $\frac{129\pi}{16}<26$ for convex isometries, $\operatorname{cost}\cdot\log\frac1{4\delta_0}$ for flows, and $\frac1\pi|k|\operatorname{TV}\cdot\log$ for BV shears. It extends HSSS Theorem 7.1. New as stated; the method is that of HSSS. |
| **Theorem 5.8** (lines 1179–1225) | **Correct** | The bound for coarse turns, $12D\rho(1+\log\frac D\rho)$, and the bound $\log(1+x)\le x$ for tiny turns both sum geometrically over the bands. This makes (5.13) linear in $A_C$. Consequence: in the model of interleaved shears and convex isometries, a construction of cost $o(L/\log L)$ needs $KA_S\cdot A_{\rm area}=\Omega(L)$, with both factors $\omega(\log L)$. New as far as I can tell. |
| Remarks at lines 521 and 766 | **Correct** | Line 766 now cites Cooperman's own statement (p. 1) that his Theorem 1 solves the discrete problem of HSSS §6.3; fixed. |
| Lemma 5.9a (lines 1243–1292) | **Correct** | $(v(p)-v(z))\cdot(p-z)=(\omega(|p|)-\omega(|z|))\det[z,p]$. With $|\det[z,p]|^2\le|z||p|(r^2-s^2)$, the four regions give $39.625+3\rho/\varrho$. |
| Lemma 5.9b (lines 1294–1339) | **Correct** | A Morrey-type average over $B_{r/2}(m)$, Hölder with $p'<2$, and a Vitali weak-type bound with constant $9$. Constants $8\sqrt{18}<34$ and $32\sqrt{4.5}<68$. |
| Theorem 5.9 (lines 1341–1365) | **Correct** | The static estimates (Case A, (5.16) with $r_0\ge\rho/2$, and (5.17)–(5.18)) combine in the moving-disk argument. A logarithmic bound for $K$-shears plus radial vortices with core radius $\ge r_0$ plus $W^{1,p}$ fields, $p>2$. |
| Theorem 5.10 (lines 1367–1416) | **Correct** | Every term checked, including the $Q$ bands and the case $R<2$. The summary row (line 1426) now says "flow cost plus swept area"; fixed. |
| **Theorem 5.11** (lines 1429–1502) | **Correct** | The first shear segment of each point is bounded by the centered maximal function of the total shear measure, which removes the $+m$ of Corollary 3.4. So $c\,L/\log L$ holds for up to $L^K$ direction switches. New as far as I can tell. The summary row for Q2 item 1 needs updating (Entry 9, item 54). |
| Lemma 6.1 (lines 1523–1595) | **Correct** | Weighted heat-flow telescoping for weights smooth at scale $\sigma$. Every constant checked. |
| **Theorem 6.2** (revised; lines 1626–1795) | **Correct (conditional)** | The weighted pigeonhole removes the factor $\sigma^{-2}$ from the bounded part of the rank-two region. Now stated with admissible partitions and the minimal switching flux $\Sigma^*_{\rm sw}$. The bound becomes $(\log L)^{1/48}$ or $(\log\log L)^{1/48}$ only if $\Sigma^*_{\rm sw}$ is bounded. The unproved remark of item 53 is deleted; fixed. The unconditional bound is still Theorem 2.5. |
| Proposition 5.12 (lines 1502–1524) | **Correct** | Theorem 3.5 applied to $G^{-1}$, then Chebyshev and a layer-cake integration: the $\varepsilon$-scale stretching under pure $K$-shears is $\le2+(\frac32+11KA_S)(1+\log(1+L))$. An immediate corollary. |
| Corollary 6.3 (lines 1797–1815) | **Correct (conditional)** | $M$ phases, each a single-direction shear or "rank-two at all scales", have $\Sigma^*_{\rm sw}\le2M$, hence $(\log L)^{1/48}$ when $M\le C_0M_1^p$. The shear phases alone were already covered by Theorems 3.3 and 5.11. No mixing flow with a rank-two phase satisfying the hypothesis is exhibited. |
| Proposition 7.1 (lines 1865–1919) | **Correct** | Escape from a cylinder of approximate flow is bounded by the lateral flux. Affine version with constant $32$; rigid version along the averaged flow integrates to $32\operatorname{cost}$. Its single-radius consequence is weaker than Carbon's Theorem 8.1(2). |
| Proposition 7.2 (lines 1925–1953) | **Correct** | A horizontal shear then a vertical shear, unit cost: one disk with Lagrangian budget $\le10/\pi$ whose two halves separate by $\frac14=\frac\Lambda3\rho$. So Carbon's single-disk properties (8.4)–(8.5) cannot bound $\Lambda$. |
| Theorem 7.3 (lines 1977–2013) | **Correct (conditional reduction)** | Reduction to the single-shift tail $\omega_*(R)$: if $\omega_*(R)\le\frac1{200N}$ then $N\log(4R)>\log\frac1{32\varepsilon}$. A single-threshold reduction: even $\omega_*\lesssim\frac{\log\log R}{\log R}$ gives only $\sqrt{L/\log L}$. No decay of $\omega_*$ is proved. |
| Theorem 7.4 (lines 2019–2079) | **Correct** | $\|D-\bar b\|_{L^1}\le1012c^{3/2}$, with the exponent sharp; an $O(c/R)$ tail for shifts $|h|\ge\sqrt c$, for flows of cost $c\le|h|^2$; the comoving blow-up identity. The moving-frame wording (line 2069) and the scope (line 2017) are fixed (Entry 13). |
| Proposition 7.5 (lines 2090–2129) | **Correct** | (1) $\omega_*^{(1/16)}(1+12\Lambda)\le2\eta^*_{\rm conc}(\Lambda)$ and $\mathcal I_{\rm shift}\le2\mathcal J_{\rm conc}$. (2) $\omega_*^{(1/16)}(R)\ge c_1\frac{\log\log R}{\log R}$, via the single-column construction. So the $\sqrt{L/\log L}$ ceiling of Theorem 7.3 is sharp; this answers my question in item 65. (3) Bounded-gradient flows have $\mathcal J_{\rm conc}\le4+K_0$. |
| Proposition 7.6 (lines 2135–2162) | **Correct** | (1) For one shift: either $|E|\le4/\log(R/2)$, or every level set of $\Lambda_{\rm Jac}$ and of $g_{\rm Lag}$ in a band has length $\ge|E|/(2\rho)$. (2) A cost-1 sawtooth shear meets the level-set conclusions of Carbon's Theorem 10.1 Case 2 on every $\rho$-disk, with no separation. Carbon's Theorem 11.2 is now cross-cited and "sharp" dropped; fixed (Entry 16). |
| Proposition 7.7 (lines 2170–2240) | **Correct** | (1) $|\Omega_{4,h}|\le256c$, with the order $c$ attained; monotone under integer rescaling. (2) A two-scale Crippa–De Lellis bound $\le12000c(1+\log R)$, independent of $\rho$. (3) Two obstructions of size $\Theta(\log R)$: one at a single time, one for maximal functions along trajectories. |
| **Theorem 7.8** (lines 2250–2356) | **Correct** | A unit-cost isochronous nested-ellipse flow with an oscillating shear makes Carbon's misaligned integral $\mathcal I^{\rm mis}_{\rm r1}\ge K_*/20000$ on every admissible block, with $\alpha$ arbitrarily small. This rules out every unconditional upper bound on the unsigned or positive-part integral (in particular the $O(c)$ and $o(K_*)c$ bounds suggested in Carbon §12.3). Item 4 now says so precisely; fixed (Entry 17). |
| Lemma 8.1 (lines 2427–2459) | **Correct** | $\|g\|_\infty\le\frac32L^{2/3}\|g\|_1^{1/3}$ and $\|Tg\|_\infty\le5\|\nabla g\|_\infty^{2/3}\|g\|_1^{1/3}$ for the conjugate Beurling–Ahlfors transform. Elementary; constants checked. |
| Lemma 8.2 (lines 2465–2570) | **Correct** | Proposition rank2 of `refs/explicit-lower-bound.tex`, applied to $s_2f$ in a frame where $U$ has zero diagonal, splits $v$ on a square into an exact shear (cost $\le126m$), a divergence-free part with $\|Dv_{\rm bd}\|_\infty\le2600m/r^2$, and a remainder bounded in $L^1$ by $365r\nu(1+\log^+\frac m\nu)$ and in $L^\infty$ (8.4b). No dependence on $\det U$. New. |
| Proposition 8.3 (lines 2578–2692) | **Correct** | Moving-disk energy with points moved by $b$ and disks moved by a glued, piecewise-frozen approximation $v_*$: $\mathcal E(1)\le2+8\cdot10^6M+2\cdot10^{10}R_bM(1+\log(1+\sqrt J))/\sqrt J+5\cdot10^{15}R_b^2M/J^{1/6}$ on some band of $J$ bands of ratio $\approx16000R_b$. New. |
| **Theorem 8.4** (lines 2698–2751) | **Correct** | **Unconditional: every smooth divergence-free flow that $\frac14$-mixes $A_1$ at scale $\varepsilon$ has $\operatorname{cost}\ge(2.6\cdot10^{10})^{-1}\log\log\frac1\varepsilon-1$, i.e. $M(\varepsilon)\gtrsim\log L$.** Supersedes Theorem 2.5. Every step and constant checked (Entry 18, items 79–85). Cosmetic remark of item 82 fixed (Entry 19). |
| Theorem 8.5 (lines 2755–2788) | **Correct** | $\omega_*(R;1)\le4\cdot10^8/\log\log R$, by Proposition 8.3 on the inverse flow and two-disk disjointness. |
| Proposition 9.1 (lines 2828–2901) | **Correct** | (1) single-band limit from Proposition 7.5(2); (2) a cost-$1/J$ cellular lattice forces $\frac1\delta\|w-v_*\|_1\ge\frac{R_b}{64\pi J}$; (3a) nearest-point retraction Jacobian bound, $\frac p{p-2}$; (3b) explicit finger-tip focusing example. Fixes of Entry 19 made (Entry 20). |
| Theorem 9.2 (lines 2907–2968) | **Correct (conditional reduction)** | Lemma 8.2 inserted into Carbon §13: if $\widetilde{\mathcal I}^{\rm mis}_{\rm gf}\le\frac12\alpha K_*$ for unit-cost flows, then $\omega_*(R)\le10^9(\log\log R)^{2/3}(\log R)^{-1/3}$ and $M(\varepsilon)\gtrsim L^{1/4}/\sqrt{\log L}$. Fixes of Entry 19 made (Entry 20). |
| Proposition 9.3 (lines 2979–3007) | **Correct** | (1) $O(1)$ bound for linear traceless fields; (2) a 2-adic chirp set gives $\mathcal D_\delta\ge0.003\log_2\frac1\delta$ on a cost-$2$ shear. Fixed (Entry 20). |
| Theorem 10.1 (lines 3047–3113) | **Correct (main steps checked)** | $E_\varepsilon(\mu,X_1)\le210m+10^{28}\max(\sqrt{mcL},\,cL/\log(e+cL/\Delta_*))$. **Not (S1):** at $m,c\approx1$ it gives $\sqrt L$ where (S1) needs $\log L$, because each band pays the full cost $c$. Off target (intermediate rate). |
| Proposition 10.2 (lines 3117–3163) | **Correct** (Part 1 fully; Parts 2–4 main steps) | Obstructions inside the moving-disk routes, which are already below $L/\log L$. Part 1: on unit-cost steady shears, unweighted fixed-ratio band energies sum to $\ge\frac\alpha4Q\log R_b$. |
| Theorem 11.1 (lines 3204–3291) | **Correct** | (1) For any pair-dependent resets, $\iint\sum_r\log(1+\mathcal R_*)\,d\mu\le M_{\rm pair}(1+\log(1+16\pi N_\varepsilon A/M_{\rm pair}))$. So (S1) follows from resets with $M_{\rm pair}\lesssim1+A$ and polynomial stretching between resets. (2) For alternating shears, doubling resets give a ratio $\le8(1+\mathcal R_*)$ per segment; the reset count is left open. (3) Unit-cost reduction and Kantorovich duality. A reformulation of (S1), not a proof. |
| Proposition 11.2 (lines 3295–3379) | **Correct** | Four obstructions. (1) A unit-cost alternating-shear box mixer with exactly rank-one aligned gradients at every time and scale stretches by $(3+2\sqrt2)^K$ with $\mathcal R_*<80\pi K$, so resets must detect the turning of the shear direction in time. (2) A tooth half-turn raises global Cooperman by $\ge\frac14\ell^{3/2}$ at cost $\approx\ell^2$. (3) Turns change the Bianchini–Seis energy by $\le12D_H^2$; a tiny step shear raises its positive part by $\gtrsim s\log\frac1s$. (4) Weak-log tail on the construction, and a flux bound. |
| Theorem 12.1 (lines 3404–3516) | **Correct** | (1) For flows that are a shear at each time (any switching): $\int_{D_0}\mathrm{TV}_t\log\max(\varepsilon,r_t(X_tu))\,du\le2\pi\int_{D_0}G_{\rm Lag}$. This sharpens Cooperman's constant to $2\pi$, takes total variation in time, and localizes. Consequences: a single-scale tail $384\pi A$, an $L^2$ pair bound $768\pi AL$, and $E_\varepsilon\le\log384+384\pi\int\mathcal O\,G^Y_{\rm Lag}$, which settles (Q0) for boundedly overlapping final shells. (2) Streamline-frame turning law. |
| Proposition 12.2 (lines 3522–3596) | **Correct** | (1) Single-scale Cooperman used as a black box cannot beat $\sqrt{AL}$. (2) A shear cascade of cost $<\frac12$ stretches one pair by $\frac1{16\varepsilon}$ with all four maximal averages of $G_{\rm Lag}$ bounded. (3) The unsigned time variation of the concentric-disk scale difference is $\gtrsim W$ per scale on a sweeping step shear whose $X_1$ is a translation. |
| Theorem 12.3 (lines 3599–3637) | **Correct** | For every continuous map, $\frac12E_{\rm pair}-\log4\le\mathcal I^{\rm pt}_{\rm conc}\le\frac{73}2E_{\rm pair}$, where $\mathcal I^{\rm pt}_{\rm conc}=\int\log^+\Lambda^{\rm pt}_{\rm conc}$ is the integral of the centred $\frac78$-concentration stretching factor. So (S1) is equivalent to a bound on a single integral over $u$, with no measure $\mu$. Since $\mathcal M_{\rm conc}(X-{\rm id})\le1+\Lambda^{\rm pt}_{\rm conc}$, (S1) implies (S2). The converse, (S2) implies (S1), is **not** proved (the text now says so). |
| Theorem 13.1 (lines 3663–3720) | **Correct** (local fix made at 00:06) | (1) For pure $S_V+S_H$ flows, crossings of short level-set components add at most $8A$ to $\iint m_{\rm sh}\,d\mu$, and the long-edge term in (13.1) is at most $4\iint m_{\rm sh}\,d\mu$. So (Q0) is equivalent, up to $8A$ and a factor $4$, to bounding the crossings of long edges at record times by $C(1+A)$. That term is not bounded. (2) Dwell-time bounds of the kind suggested in construct §14.4 blow up as $\gtrsim K_\varepsilon$. (3) On the sharp construction, spatial turning is $\ge\frac\pi2(1-\eta)n\asymp$ cost for every $p$, even though the rank-2 mass tends to $0$. |
| Proposition 13.2 (lines 3729–3762) | **Correct** (local fix made at 00:14) | For lifted monotone shear flows on $\mathbb R^2$ ($g'\ge0$ with periodic derivative, as for cat maps), $\|D\widehat X_1\|_{L^1}<8e^A$ and $E_\varepsilon<20+2A$. The scope is now stated correctly: such flows are not torus flows, since every torus shear has return ramps. The folding contrast is now a remark. |
| Theorem 13.3 (lines 3768–3840) | **Correct** | (1) A cross-coupled 2D rising-sun inequality, $|\Omega_{++}(F_V,F_H)|\le A_VA_H$ with constant $1$. (2) For pure shear flows with 2 or 4 alternating epochs (any folding), the probability that a pair completes a reset is at most $60A_VA_H$ (2-step) or $480A_VA_H$ (4-step). (3) Resets in which a single epoch supplies half the doubling contribute at most $16A$, for any number of switches. **Toward (Q0)**: what remains is resets assembled from many small epochs. |
| Theorem 14.1 (lines 3881–3968) | **Correct** | (1) **Reduction of (Q0):** $\iint m_{\rm sh}\,d\mu\le\lfloor A\rfloor+\sum$ over dyadic cost-time intervals of $|\Omega_{\rm Lag}(b|_I)|$, a set defined by one particle and free of $\mu$ and $\varepsilon$. So (Q0) follows from $|\Omega_{\rm Lag}(b)|\le C_0A\varphi(A)$ with $\int_0\varphi(a)/a<\infty$ (the hypothesis (LRS)). (2) Unconditionally, the large-scale part is $\le192A_VA_H$, the low-drift part is $\le384A_VA_H(1+\log^+)$, and low-drift resets contribute $\le82+83A$. What remains is the regime where both drifts exceed the witnessing scales. (3) For 6 epochs the bad set has area $\le12A_VA_H$, while the $L^1$ upcrossing term blows up. |
| Theorem 14.2 (lines 4005–4075) | **Correct** (a conditional reduction) | An explicit reset rule for **every** smooth flow (transverse doubling, streamline turning, tube-averaged longitudinal derivative, cap) has the unconditional between-reset bound $<700(1+\mathcal R_*)$, and turning and cap resets contribute $\le1+20A$. Hence **(H-COUPLE)** (transverse and tube resets $\le C$ at unit cost) implies (S1) and cost $\ge cL/\log L$. (H-COUPLE) is open. It is not checked on the sharp construction, and on pure shear flows it is only a Euclidean analogue of (Q0) (item 115). **Update 01:43:** (H-COUPLE) is **false** (Neon Theorem 15.2(1)), so Part 2 as stated is vacuous. The repaired hypothesis (H-COUPLE') of Theorem 15.2(2) is open. Parts 1(a)–(c) remain correct and are reused there. |
| Theorem 15.1 (lines 4112–4230) | **Correct** (local fix made at 02:08; now $36$, $576A^{3/2}$, $301+302A$) | Unconditional bounds on parts of the remaining regime of (LRS) (both drifts exceeding the witnessing scales). (1) Localization to tiles adapted to the drift: $\le2304A_VA_H(1+\log^+)$. (2) Scales $\ge A^{1/3}d_*$: $\le80A^{7/6}$. (3) Synchronized gains in $V$ and $H$: $\lesssim A^2/c_0^2$, by Theorem 13.3(1). *Fix:* Part 3 applies the interval inequality (13.7) on the torus without the unrolling factor $(1+R_1)(1+R_2)=\frac94$ of Theorem 13.3(2b), so $16\to36$, $256A^{3/2}\to576A^{3/2}$ and $173\to309$. What remains of (Q0) is a deep residual: high drift inside the tiles, sub-displacement scales, and time-separated gains. |
| Theorem 15.2 (lines 4241–4286) | **Correct** | (1) **(H-COUPLE) is false:** a static unit-cost ribbon flow gives $\iint m_{\rm trans+tube}\,d\mu\gtrsim\log N$ on stationary pairs. The flow satisfies (S1), since it is conjugate by a 2-bi-Lipschitz map to a single shear. (2) Gating Trigger 3 by $\phi_{\rm ramp}(|\Delta_\parallel|/r_r)$ keeps the between-reset bound $<700(1+\mathcal R_*)$, makes every transverse or tube reset expand the distance by $\ge\frac32$, and reduces (S1) to the gated hypothesis **(H-COUPLE')**, which is open. A small-scale numerical audit of the construction gives $m'_{\rm trans+tube}/A\le1.2\cdot10^{-4}$. **Update 02:12:** (H-COUPLE') is also **false** (Neon Theorem 16.2(2)). Part 2(a)–(b) remain correct and are reused there. |
| Theorem 16.1 (lines 4323–4360) | **Correct** (local fix made at 02:45) | (1) Theorem 15.1(1) holds with the pointwise displacements $\delta_V(z),\delta_H(z)$, which are $\le$ the tile costs, in place of $a_V(i),a_H(j)$, with the same constant (a larger set is covered). (2a) Fibre-mass bound $\int_{I_0}\Phi_v\le(|I_0|+A_H)A_H$. (2b) An obstruction to $L^\infty$ bounds on the fibres. *Fix:* the claimed $\int\Phi_v^2\le2\delta^2$ is wrong: off the aligned strip $\Phi_v\approx2\delta$ to $4\delta$, so the bound is $\lesssim16\delta^2$. The obstruction stands. |
| Theorem 16.2 (lines 4378–4449) | **Correct** (local fix made at 02:45) | (1) An abstract Z-order obstruction to counting by maximal functions over disjoint times, $\int m=\frac34(K-3)$. (2) **(H-COUPLE') is false:** a moving vertical ribbon added to the modified construction forces $\gtrsim\log n$ resets per unit cost. The flow satisfies (S1). *Fix:* the shell bookkeeping needs $\tilde r\ge r_m/3$; a chain argument (successive reset scales grow by at most a factor $\approx4.3$) gives $\gtrsim\log n$ anyway. (3) The signed tube-end rate $\gamma^{\rm end}_\omega\le\gamma_\omega$ keeps the bound $700$ and the expansion by $\frac32$, so **(H-COUPLE-END)** implies (S1). It is open. |
| Theorem 17.1 (lines 4485–4581) | **Correct** | (1) On the open windows $\delta\in(L^{-2},\frac1{32}]$, the box recursion adapted to the window removes every witness with $rD\ge\exp(-\delta^{-1/2}\log^{-2}(e/\delta))$ ($\le23000A$), and aspect ratio $\ge L^2$ is removed too ($\le1600A$). What remains of (Q0) are nearly square folding scales $<L\exp(-\frac12\delta^{-1/2}\cdots)$. (2) Without folds ($UW<1$ everywhere), (CAUSAL-TV) holds with constant 1 for **any** number of switches. (3) A 3-step slice-marginal blowup on the set where $U=0$. |
| Theorem 17.2 (lines 4598–4643) | **Correct** | (1) A four-corner stream-function form of $\gamma^{\rm end}$, $\gamma^{\rm end}\le4\|\psi\|_\infty/r_r^2$, and quadratic $L^1$ decay of the high frequencies. (2) A time-signed suffix trigger, giving (H-COUPLE-TS): constant $700$ through an integrating factor, expansion by $\frac32$, and immunity to time oscillations. It implies (S1). |
| Theorem 17.3 (lines 4649–4706) | **Correct** | **(H-COUPLE-END) holds on the sharp construction:** $\iint m^{\rm end}_{\rm trans+tube}\,d\mu\le57000(1+J)\le228000(1+{\rm cost})$ for every $B,J,p,\mu$, by a four-case analysis (bi-Lipschitz rotations uniformly in $p$, a boundary-distance integral, and decay at fine widths). This is an aggregate bound for the whole flow, which is the form Theorem 11.1(1) needs. So the reset route passes the construction test. |
| Theorem 18.1 (lines 4736–4849) | **Correct** | **For every smooth flow**, resets of the three signed couplings (weak, end, ts) with $r_r\ge c_0\,\mathrm{cost}(I_r)^{1/2}$, where the cost is that of the reset interval itself, contribute $\le(1+\frac{1.2\cdot10^7}{c_0})A$, with no logarithmic loss. The proof uses Loomis–Whitney on squares, torus isoperimetry, two shifted cost-time grids, and a coarea split of the level-set perimeters at $\Lambda=\delta^{1/2}$. It covers only resets that are cheap for their scale. **Every reset of a pure shear has $\mathrm{cost}(I_r)\ge r_r$**, so no shear reset below scale $c_0^2$ is counted, and (Q0) is untouched. |
| Theorem 18.2 (lines 4866–4908) | **Correct** | (1) A grid-localized Loomis–Whitney bound by $\mathcal E_R$. Under de-concentration $\theta_R\le CR^\gamma$ it covers every $\alpha<\frac1{2-\gamma}$; for straight-streamline shears, every $\alpha<1$. Because shear resets cost $\ge r_r$, (18.9) counts only resets above the fixed scale $c_0^{1/(1-\alpha)}$. Optimizing $c_0$ and $\alpha$, resets at scales $\ge r$ number $\lesssim A\log(2/r)$: a logarithmic loss, not (Q0). (2) Strained resets contribute $\le\frac2{c_1}A$ (trivial). (3) Tiling $N\times N$ copies of Carbon's dipole gives zero-strain resets at scale $\asymp\delta^{1/2}/N$ with linear measure; the flow satisfies (S1). |
| Theorem 18.3 (lines 4916–4953) | **Correct** | (H-COUPLE-END/TS/WEAK) hold on the sharp construction for the whole flow ($\le228000(1+{\rm cost})$) and **per unit-cost slice with a fresh partition** ($\le38000$, uniformly in $B,J,p$). The proof uses the Green bound ${\rm cost}(Z)\ge\frac12|Z|$ for every rectangle shape, so a slice meets rotation steps with $\sum\ell_k\le5.25$. This answers item 127. |
| Theorem 19.1 (lines 4987–5007) | **Correct** | The tiled dipole flow $b_{\delta,N}$, and any composition of shifted, rotated or rescaled copies of it, has $E_\varepsilon(\mu,X_1^{\pm1})\le\frac{2\log C_{\rm Lip}}{C_0}A$. Mixing $A_1$ therefore costs $\Omega(L)$: this family is not a counterexample. |
| Theorem 19.2 (lines 5031–5090) | **Correct** (precision points adopted at 04:15) | For every smooth flow and all three couplings: (a) resets with $r_r\ge\frac1{12}$: $\le24\sqrt2A$; (b) each dyadic shell: $\le192A$ (so $\lesssim AL$ in total); (c) **resets driven by level-set components of perimeter $\le\kappa R$, summed over all scales: $\le384\sqrt2\kappa A$**. (2) A localized form of 18.1 for components supported on material regions. (3) What remains: resets that are slow for their scale, have low strain, and are driven by large sheets. Pure shears lie entirely there. *Precision points adopted at 04:15:* the statement now limits "100%" to each tiling's own active scale with support area $\le\frac12$, and (3)(iii) now says "driven by the part carried by components of perimeter $>\kappa R$". The §19 introduction (lines 4978–4980) and §20 still use the old wording. |
| Theorem 19.3 (lines 5098–5131) | **Correct** | (1) For any pure $S_V+S_H$ flow, even with folding: $\int\operatorname{osc}_{x_0}(\hat X_{t,1}-x_0)\,dy_0\le\min(1,A_V)A_H$, and $W_\infty$ is at most half of that. (2) $\#{\rm empty}(x+f(x))\le\frac12{\rm TV}(f)$ on $\mathbb Z_N$, and $\sum_{y_0}\operatorname{osc}\le2K_VK_H$, sharp. |
| Theorem 20.1 (lines 5187–5249) | **Correct** | (1) A multiscale peak-cap lemma: $\sum_nH_n|\mathcal P_n(f)|\le4\,{\rm TV}(f)$. (2) **For every smooth flow, summed over all scales**: resets driven by short level-set loops ($\le4345MA$), bent squares ($\le4888C_{\rm PJ}K^2M^3A$, by Jones's traveling-salesman theorem) or hairpins ($\le1.18\cdot10^5MA$) are bounded. (3) In the remaining flat squares, all long level-curve arcs of $b_\iota$ cross through $MQ$ and are parallel to within $\sin\theta\le6/M$ (Jordan crosscut). A genuine general-flow reduction. The strip width was corrected to $2(\frac1K+\frac{9.1}M)R$ at 04:53. |
| Theorem 20.2 (lines 5257–5339) | **Correct** (local fix made at 04:53) | (1) $|Db|_F^2=(\partial_{n^\perp}v)^2+(v\kappa)^2+2(\partial_nv)^2$, and the curvature coarea law. (2) Local straight-shear, rotation-corrected, $V+H$ and crossed-sheet rigidity bounds (20.8)–(20.12), all without $C^2$ norms. (3) Two-family curvilinear shear flows conjugate exactly to pure $V+H$ shears, with explicit cost and $E_\varepsilon$ transfer. *Fix made at 04:53:* (20.11) now has $\sqrt2$ with a correct proof, the ring decay is supported by pointwise estimates, and the strip width in 20.1 is now $\frac{9.1}M$. At 04:56 the closing remark (line 5341) was labelled `[HEURISTIC]` and names the missing step: small tangential derivatives $\|\partial_{e_\iota}b_\iota\|_{L^1}$ do not yet follow from 20.1(3). |
| Theorem 21.1 (lines 5378–5450) | **Correct** (local fix made at 05:13) | (1) A time-varying straight shear with angle variation ${\rm TV}(\theta)$ conjugates, by a rotating frame and three-shear rotations, to a pure $V+H$ flow of cost $\le1.1A+3.6\,{\rm TV}(\theta)$, with $E_\varepsilon$ transfer. (2) Two-direction shears at any angle: a two-strip reset rule gives a segment bound with constant $48$, independent of the angle; an $SL_2$ conjugation gives $\tilde A_V\tilde A_H=\sin\alpha\,A_1A_2$. Unit-cost (Q0) $\le147$ for **monotone opposite-vorticity** 2-direction shears on $\mathbb R^2$. *Fix made at 05:13:* (21.6) is now stated as $E_\varepsilon\le1043(1+\log L)$ for $A\le1$, with a scope note: an $\mathbb R^2$ model, weaker than (S1) when $A\ll1/L$, and with growth of order $\log(1+A)$ for $A>1$. The projection constant is fixed. |
| Theorem 21.2 (lines 5458–5505) | **Correct** (local fix made at 05:13) | (1) Magnus averaging error $\|E_J\|_{L^1(\mathbb T^2)}\le\frac14\delta^2$. (2) Resets driven by the averaging error at scales $R\ge48\delta_{\max}$ number $\le A$. (3b) A uniformly rotating shear is Hamiltonian in the rotating frame (radial trap $A/\omega$). *Fix made at 05:13:* (3a) is restricted to resets in which Trigger 1 at $\omega_0$ fires at $t_1\le t_*$ while $d\le\frac32r_r$, and 18.1 then applies verbatim. Parts (1), (2) and (3a) are stated on $\mathbb T^2$, and (3b) on $\mathbb R^2$. |
| Theorem 22.1 (lines 5534–5583) | **Correct** | Three-epoch oblique straight shears (two switches, any wavevectors, any profiles): at most two resets per pair, and $\mu\le248400\,\delta^2(1+\log\frac1\delta)+750\,\delta^{4/3}$, uniformly as $s_{13}\to0$. The proof interpolates a dyadic bound $O(\sqrt{s_{13}A_1A_3})$ and a degree bound $O(A_1A_3\log+A_1A_2/s_{13})$. Summed over cost-time cells with at most two switches: $\le3.4\cdot10^6A$. *Precision point adopted at 05:53:* the "in particular" now sums (22.1) directly over windows of three consecutive epochs inside each unit-cost block, giving $<1.5\cdot10^6A$. |
| Theorem 22.2 (lines 5589–5610) | **Correct** | (1) On an explicit three-angle cycle, $\frac{\delta^2}{72\pi}\le\|E_{J,1}\|_{L^1}\le\frac{\delta^2}4$, so blockwise averaging cannot absorb scales $R\ll\delta$ (an obstruction to that method). (2) Adaptive fast/slow blocks: the Magnus-error resets of fast blocks, summed over all scales, number $\le\frac32A$, with no uniform $\delta_{\max}$. |
| Theorem 23.1 (lines 5664–5722) | **Correct** | **Toward (Q0).** (1) For any degree-1 map, the row-pushforward TV is $\le\int_R(\partial_xX_1-1)_+$, where $R$ is the running-maximum record set; this has no negative-derivative term. (2) For every $2k$-epoch alternating pure $S_V+S_H$ flow on $\mathbb T^2$, induction on the cross maps $(x_{i-1},y_j)$ gives TV and $|\Omega_{\rm Lag}|\le100\cdot5^kA_VA_H$. Hence (Q0) holds for every pure shear flow whose dyadic cells of cost $\delta$ contain at most $\log(1/\delta)/\log5$ switches, in particular for any bounded number of switches. Cells with more switches remain open. |
| Theorem 23.2 (lines 5730–5783) | **Correct** | Four-epoch oblique straight shears: $\mu\le1.9\cdot10^6\delta^2(1+\log\frac1\delta)+6600\delta^{6/5}$, uniformly in the angles, via an empty-shadow lemma and two-tier interpolation. Summed over cells with at most three switches: $\le4\cdot10^7A$. *Precision point adopted at 05:53:* the "in particular" now sums (23.4) directly over windows of four epochs, giving $<2.3\cdot10^7A$. |
| Theorem 23.3 (lines 5791–5821) | **Correct** | An explicit 4-epoch cascade on $\mathbb Z_N^2$ in which a single horizontal step raises $\#{\rm empty}$ and ${\rm ncross}$ by $\ge L(L+1)\asymp K_V^2$. So no one-step or binary-merge incremental bound on these potentials can be independent of the number of switches. The cascade itself satisfies (Q0) and (S1) by 23.1. |
| Theorem 24.1 (lines 5879–5985) | **Correct** | Single-square local lemmas for general flows. (1) Flat-sheet straightening in $L^1$ without $C^2$ (wiggly level curves allowed), and coherence of directions between adjacent squares ($\le14/M$). (2) After mollification, $\partial_{\tilde e}$ of the straight part vanishes, giving the tangential-derivative input for 20.2(2)(c). The non-flat residual is summable over all scales. (3) A four-regime local lock (aligned shear, $V+H$, one-axis shear, affine) and a reverse affine bound. Per scale only: the $O(\varepsilon_0^{1/8}R\|Db\|)$ term cannot be summed over the $\approx L$ scales, as the text says. |
| Theorem 24.2 (lines 6012–6050) | **Correct** (conditional) | **Toward (S1).** (24.8): for every smooth flow, all weak-coupling resets except the core resets (C1)–(C5) number $\le C_{\rm red}A$ (six buckets: coarse, $\alpha=\frac12$, strained, small pieces, short loops, non-flat). So **(CORE-FLAT) $\Rightarrow$ (H-COUPLE-WEAK) $\Rightarrow$ (S1) $\Rightarrow$ cost $\ge cL/\log L$**. (CORE-FLAT) is by definition the bound on the remaining resets; it is open, and it holds on the sharp construction. |
| Theorem 25.1 (lines 6122–6172) | **Correct** | Elementary Jacobian lemmas in oblique coordinates for any smooth flow. (1) A Brouwer-degree argument: a pair doubling in both oblique coordinates forces strained points carrying image area $>\frac12r_u^2$, unless strain reaches the boundary. (2) A fold barrier: a collision after a common fiber forces one point with $e^{2D}UW\ge1$ (for two-family shears, $\mathcal I_1\mathcal I_2\ge1/\sigma^2$, sharp). Standard fact: the degree argument in Part 1 is the Poincaré–Miranda theorem; cite it (item 176). |
| Theorem 25.2 (lines 6187–6259) | **Correct** | (1) For two-family straight shears at any angle (not monotone, any number of switches), every weak or tube-end reset puts $X_au$ in the oblique rising-sun set $\Omega_{\rm Lag,36}$. (2) Monotone opposite-vorticity two-family shears on $\mathbb R^2$ (an $\mathbb R^2$ model, as in Construct 18.1, extended to any angle and simultaneous shears): a Green conservation law, an area bound and $\iint m\,d\mu\le2355$. Restricted class. The parenthetical claim of (S1) on $[0,1]^2$ (constant $<31000$) is not proved here. |
| Theorem 25.3 (lines 6273–6328) | **Correct** | (1) Alternating rational two-family shears on $\mathbb T^2$: $|\Omega_{\rm Lag,36}|\le|\mathcal M_{\rm fold}|+92000\sigma^2(\sum\sqrt{a_i})^2(\sum\sqrt{b_j})^2$ (25.7). The consequences (i)–(ii) are **conditional** on the open fold-set bound. (2) Same-vorticity monotone shears on $\mathbb R^2$: pair rotation is monotone, and a signed conservation law holds. Restricted class. |
| Lemma 26.1 (lines 6368–6418) | **Correct** | Rigidity by duality with the weak divergence: if $b$ is $L^1$-close (residual $r$) to a straight shear or to crossed sheets, then $b$ is close to the rigid form, with error $\le9\|r\|_{L^1}$ divided by $\min(|\nu_{1,1}|,|\nu_{2,2}|)$, and no term $\rho\|Db\|$. Scope: the residual from (24.1) is itself $\sim\varepsilon_0R\|\nabla b\|_{L^1(2Q)}$ in each square, so the per-scale error is still not summable over the scales. |
| Lemma 26.2 (lines 6440–6482) | **Correct** (local fix adopted 07:38) | Corona decomposition of flat level curves over 9 nested dyadic trees. The squares where the structure changes (roots, bends, backtracks, short loops) are summable over all scales, $\le C_{\rm chg}A$ with no factor $\log L$. Inside a corona, direction is locked and curves are $1.1\theta_0$-Lipschitz graphs. The backtrack-threshold fix (item 159) was adopted at 07:38. It controls directions, not the $L^1$ residual, so (B) is not resolved. Standard facts: the nine shifted trees are the three-lattice theorem, and the stopping-time construction is a David–Semmes corona decomposition; cite them (item 176). |
| Lemma 26.3 (lines 6498–6530) | **Correct** (local fix adopted 07:38) | Bilinear Stein–Weiss bound: in (25.7), the factor $k_1k_2$ becomes the entropy factor $H_1H_2\le(2+\ln k_1)(2+\ln k_2)$ (26.5), plus drift-block lumping. The consequences are conditional on the open fold-set bound. The sharpness-example fix (symmetric annuli, item 160) was adopted at 07:38. Standard fact: the 1D truncation step is the Stein–Weiss lemma; cite it (item 176). |
| Lemma 26.4 (lines 6551–6575) | **Correct** | Extension to $K\ge3$ rational straight-shear families: a strain filter (cost $\frac{160}{\sigma_{\min}}A$), a pairwise rising-sun inclusion with constant $98K$, and the entropy bound (26.6) on the strain-stopped set. Consequences (including (S1) for this class) are conditional on the pairwise fold-set bound. |
| Lemma 27.1 (lines 6622–6668) | **Correct** | Elementary single-square facts. (1) The tent-averaged normal velocity has $\mathrm{TV}\le\frac4{L^2}\|r_\parallel\|_{L^1}$. (2) A 1D profile cancels exactly in $F_{e_0}$. (3) A steady exact shear with constant cross-wind cannot stretch a pair by more than $|\Delta_\perp|\times$ (Lagrangian strain). |
| Lemma 27.2 (lines 6672–6706) | **Correct** | The area-preserving map $(x,y)\mapsto(x,y-\phi(x))$ conjugates an exact curved one-family shear (a steady foliation) to a straight shear. This gives an $\varepsilon$-independent energy bound and the curvature-cost identity (27.4). Covers exact one-family coronas only; the general (B-residual) stays open, as the scope note says. |
| Lemma 27.3 (lines 6723–6795) | **Correct** | Two-family straight shears with any number of switches. (1) **Unconditional:** coarse witnesses collapse to $t=0$ (zero fold set), so resets with $r_r\ge\mathrm{cost}(b|_{I_r})$ number $\le165000\sigma^2A$. (2)–(3) On the unfolded set $G_1$: mixed-witness and fixed-scale bounds independent of the switch count. (4) Pure $V+H$: a row-coherent weak-$(1,1)$ bound. Restricted class. Cosmetic: the count of witness cells is $\approx(L/\ln2)^2$, not $L^2$; the constant absorbs it. |
| Lemma 27.4 (lines 6806–6835) | **Correct** (as stated) | Many angles: a universal strain filter, Jacobian control on far sector pairs, and narrow cones, with Stein–Weiss bounds (27.6)–(27.7) free of $K^2$ and $1/\sigma_{\min}$. Scope: the reset dichotomy leaves case (b)(ii) open (active sectors forming an adjacent pair, including moderate angles), and the narrow-cone bound has no reset inclusion. So $K^2/\sigma_{\min}$ is removed from these set bounds, not from reset counts in general multi-angle flows (item 166). |
| Theorem 28.1 (lines 6891–6943) | **Correct** (local fix adopted 09:05) | Two-family straight shears, on the unfolded, unstopped set $G_1$. (1) A 1D Lagrangian maximal bound $\le\frac{26A_m}\lambda$ with no factor $\log m_{\rm sw}$. (2) (NON-MONO-BOX): $\iint_{P_*}UW\ge\frac5{27648}r_1r_2$. (3) $|\Omega^{\rm box\subset G_1}_{\rm Lag}|\le7\cdot10^6\sigma^2A_1A_2(5+\log^+)$. The fix of item 168 (the "Furthermore" sentence is now a remark conditional on (A1)) was adopted at 09:05. Standard fact: Case 3 of Part 2 is the Poincaré–Miranda theorem; cite it (item 176). |
| Theorem 28.2 (lines 6962–7006) | **Correct** (local fix adopted 09:05) | **All angles at once.** A gap-8 Whitney decomposition of $\mathbb{RP}^1$, testing at the median direction, and stopping windows give the reset bound (28.4), $\le|\mathcal M^{\rm W}_{\rm fold}|+C_{\rm W}\delta_I^2(1+H+\ln^+\delta_I^{-2})^2$, with a universal constant (no dependence on $K$ or $1/\sigma_{\min}$). This resolves the case left open in item 166. The four fixes of item 169 were adopted at 09:05. It is conditional on the Whitney fold-set bound (A1), which is open. The dyadic Whitney decomposition of $(\mathbb{RP}^1)^2\setminus$diag is standard; cite it (item 176). |
| Lemma 28.3 (lines 7018–7030) | **Correct** | Integrating Construct (18.12) term by term with zero-mean periodic inverses fails: $\|M_{0,1}\|_1\ge2S-2=\Theta(K_H)$ for a 4-epoch flow with $K_V=2$. Exact for $K=1$ ($\|M_{1,1}\|_1=4$). Reproduced independently. |
| Theorem 29.1 (lines 7092–7174) | **Correct** | Pure $S_V+S_H$ flows. (i) $\frac7{15}|\mathcal M_{\rm fold}|\le\mathcal E_{\rm stop}\le\mathcal E_{[\frac{14}{15},\frac{16}{15}]}\le\min(\frac{16}{15}|E_{\rm sun}|,\frac87{\rm TV},\frac12\mathcal E_{\rm geom})$, with four sharpness examples. (ii) $\mathcal E_{\rm geom}\le2A_VA_H$ for $\le3$ epochs; it grows linearly in $M$ at 4 epochs and exponentially on the $2^m$ horseshoe, continuum and discrete. Uniform (S1) $<5.12$ on the horseshoe. A reformulation of (A1), not a proof of it. Standard fact: the "bigon-pocket identification" is Riesz's rising-sun lemma; cite it (item 176). |
| Theorem 29.2 (lines 7191–7261) | **Correct** | Discrete $\mathbb Z_N^2$: the fresh-collision deficit lemma (29.2), and sharp $\mathrm{ncross}\le4K_VK_H$ for $\le5$ epochs (29.3), plus scope boundaries. Since set-union ncross does not control folds (Part 3(a)), the 5-epoch bound does not by itself bound $\#{\rm empty}$. Checked independently. |
| Theorem 29.3 (lines 7267–7286) | **Correct** | A tiled swap with $\|X_1-{\rm id}\|_\infty\le\frac\delta4$ but $\mathcal E_{\rm good},{\rm TV}\ge\frac25$ and $|\mathcal M_{\rm fold}|\ge\frac45$. So final-map metric data cannot replace the factorization costs. Here $A_VA_H=1$, so this is not a counterexample to $\mathcal E\le CA_VA_H$. |
| Theorem 30.1 (lines 7378–7432) | **Correct** | (1) For 4-sign half-plane words with $\le3$ epochs, $\#{\rm empty}_{\rm row}\le C_{\rm row}$ and $\#{\rm excess}_{\rm row}\le X_{\rm row}$ (and the same for columns). (2) The half-plane form of (29.2). (3) The blow-up sandwich (30.2). Scope: by Construct 20.1, both sides of the equivalence (3a) are false at $n_{\rm ep}=4$; §31 still lists them as open (item 178). Restricted class. |
| Theorem 30.2 (lines 7446–7522) | **Correct** | The record-set bound (30.3) on $\mathbb Z^2$ and on $\mathbb Z_N^2$ (no wraparound restriction), and $\mathrm{nc}_{VH}\le\mathrm{VH}$ for $\le5$ epochs (with $4\,\mathrm{VH}$ on $\mathbb Z_N^2$). Random tests are sharp. The block step is Riesz's rising-sun lemma; please cite it (item 179). Restricted class. |
| Theorem 30.3 (lines 7535–7596) | **Correct** | Examples $W_C,W_X,P_{\rm RED},P_L^{\rm end},W_{14},P_6,P_{13}$ (every count reproduced), the inequality (30.7), and a one-line reduction to $\Psi$. Minor wording fixes in item 180. Restricted class. |

## Entries

## Entry 1 — 2026-11-26 13:20 EST (snapshot of `research.md` as of 13:00, 570 lines; line numbers below are those of the 13:15 version, which are unchanged in §§1–3.2)

Revisions made at 13:15 to §2 were taken into account: line 389 (area $0.48$), line 454 (new wording of the Jensen step), line 460, and line 474 ($\log_2(32/\sigma_J)$). The revised wording at line 454 does not repair the Jensen step; see item 12.

### 1. §1.2, Theorem 1.1 (lines 22–48): Correct restatement

Items 1–3 agree with `earlier/research.md` §2.2, the remark after it, and §3.1 with the torus-distance fix of `earlier/referee.md` #10. Nothing new to check.

### 2. Lemma 2.1 (lines 60–113): Correct

- *(1)* $\partial_z(1/(\pi\bar z))=\delta_0$, so $K*\partial_zg=g$. The kernel formula $Tg(z)=-\frac1\pi\int g(\zeta)(\bar z-\bar\zeta)^{-2}d\zeta$ off $\operatorname{supp}g$ follows from $\partial_{\bar\zeta}(\bar z-\bar\zeta)^{-1}=(\bar z-\bar\zeta)^{-2}$. The decay $O(|z|^{-2})$ gives $Tg\in L^2$, and the multiplier identity follows from $\partial_z\leftrightarrow\pi i(\xi_1-i\xi_2)$ and $\partial_{\bar z}\leftrightarrow\pi i(\xi_1+i\xi_2)$.
- *(2)* The multiplier is even, so $\int\eta\,Tg=\int(T\eta)g$. The bound $\frac1\pi\int_{B_3}|y|^{-1}dy=6$ is right.
- *(3)* Each piece of the Calderón–Zygmund argument checks:
  - the good part: $|g_1|\le4\lambda$ and Chebyshev at $\lambda/2$ give $16$;
  - the exceptional set: $|Q_j^*|=2\pi|Q_j|$;
  - the kernel difference: $|(\bar z-\bar\zeta)^{-2}-(\bar z-\bar c)^{-2}|\le10r/|z-c|^3$, using $(z-c)^2-(z-\zeta)^2=(\zeta-c)(2(z-c)-(\zeta-c))$;
  - the bad part: $\int_{2r}^\infty2\pi\rho^{-2}d\rho=\pi/r$, so it contributes $10\|b_j\|_1$, hence $20\|g\|_1$, and $40$ after Chebyshev.
  The total is $16+2\pi+40<63$. The approximation step for $Tb_j$ off $Q_j^*$ is fine, since the mollified supports stay inside $B_{r_j+\eta}(c_j)$.
- *Numerics* (`referee-scripts/sec2_lemmas_test.py`, parts A and B). For sums of disk indicators with random phases, $\sup_\lambda\lambda|\{|Tg|>\lambda\}|/\|g\|_1\le1.12$. For $\eta=(1-|z|^2)_+^3$, $\|T\eta\|_\infty/\|\partial_{\bar z}\eta\|_\infty=0.40$.
- *Novelty.* Weak type $(1,1)$ for this Calderón–Zygmund operator is standard. Only the explicit constants are new.

### 3. Lemma 2.2 (lines 115–187): Correct

*Part 1.*
- The identity $\partial_z(\chi(f+E_1))=\partial_{\bar z}(\chi E_2)+(\partial_z\chi)(f+E_1)-(\partial_{\bar z}\chi)E_2$ holds; it uses $\partial_z\partial_{\bar z}w=\partial_{\bar z}\partial_zw$. Each term is in $C_c^\infty$, because $f+E_1=\partial_{\bar z}w$ is smooth even though $f$ need not be. So Lemma 2.1(1) gives $\chi(f+E_1)=Z+\Phi$ on $\mathbb C$.
- The bound $\|\Phi\|_{L^\infty(B_1)}\le\frac2\pi\cdot\frac32(m+\epsilon)\le m+\epsilon$ is right.
- $g=f-\phi=\operatorname{Re}Z-\operatorname{Re}E_1$ on $B_1$.
- $g\ge-M_\Phi$ gives $g_-\le|E_1|+\min(|Z|,M_\Phi)$. With the weak type bound and $\lambda_0=\epsilon$ (note $M_\Phi\ge\epsilon$), this gives $\int_{B_1}g_-\le68\epsilon+63\epsilon\log^+(m/\epsilon)$.
- The mean bound is $|\int\eta g|\le\|T\eta\|_\infty\|E_2\|_1+\|E_1\|_1\le9\epsilon$; both $\eta$ and $\chi E_2$ are in $C_c^\infty$, so Lemma 2.1(2) applies.
- Then $\int_{B_{1/2}}|f-\phi|\le2\int g_-+9\epsilon\le145\epsilon(1+\log^+(m/\epsilon))$.

This is the right mechanism: weak type $(1,1)$, a one-sided bound from $f\ge0$, and duality.

*Part 2.*
- *Case A.* Checked $S^{-1}\begin{pmatrix}\lambda&s\\0&-\lambda\end{pmatrix}S=\lambda\operatorname{diag}(1,-1)$, and $|S|_F^2=2+s^2/(4\lambda^2)\le4/\lambda^2$.
- *Case B.* The average of $\det[e_\theta,M_0e_\theta]$ is $(c-b)/2$, and $|c-b|\ge2\lambda$. $P^{-1}M_0P=\lambda J$, including the sign $\sigma$, and $|P|_F\le\sqrt2/\lambda$.
- *Complexification.* In both cases $\partial_{\bar\zeta}\tilde w=\tilde f+E_1$ and $\partial_\zeta\tilde w=E_2$, with $|E_1|^2+|E_2|^2=\frac12|\tilde E|_F^2$.
- *Rescaling.* $\hat m=\lambda m/(4\rho^2)$ and $\hat\epsilon\le e/(\rho^2\gamma)$.
- *Final bounds.* They follow from the monotonicity of $u\mapsto u(1+\log^+(A/u))$ and from $\lambda\gamma/4\le1$.
- *Numerics* (parts C and D). On five fields $w$ the construction gives $\|\phi\|_{L^\infty(B_1)}\le m+\epsilon$ and an $L^1$ ratio $\le10^{-3}$. Over $2\cdot10^4$ random matrices, $\|P\|_{\rm op}\sqrt\gamma/2\le0.38$.
- *Novelty.* I know no explicit statement of this form. It is a quantitative two-dimensional form of the fact that $Dv=fM_0$ with $M_0$ traceless and $\det M_0\neq0$ forces $f$ to be constant.

### 4. Lemma 2.3 (lines 189–197): Correct

$\sigma_2<\sqrt2\gamma$ and $|u_1\cdot v_1|\le\sigma_2/\sigma_1<2\gamma$. The total is $5\gamma+\pi/Q$. Numerically (part E) the ratio is $\le0.36$.

### 5. Lemma 2.4 (lines 199–211): Correct

$\int(g_1(x_2)+a_2)(g_2(x_1)+a_1)\,dx=(a_1+a_2)^2$. The last step uses Minkowski's inequality $(\int|\nabla b_1|)^2+(\int|\nabla b_2|)^2\le(\int|D b|)^2$. Numerically (part F) the ratio is $\le0.11$.

### 6. Theorem 2.5, Step 1 (lines 226–231): Correct; one minor point

- The translation, the identity for the flow of $\hat b$, the cost, and the mixing property are all fine.
- *Minor (line 228).* $t\mapsto\|D_x\hat b(t)\|_{L^1}$ is Lipschitz but in general not $C^1$, because of the absolute value inside the norm. So $s$ is $C^{1,1}$, and the new $b$ is Lipschitz, not smooth, in $t$. Also, "flat to all orders" does not give compact support in $(0,1)$; for that, $\alpha$ must be constant near $0$ and $1$.
- Nothing later needs more than this: $b$ bounded, Lipschitz in $t$, smooth in $x$, with $\sup_t\|D_xb(t)\|_1\le M_1$. Every function that is differentiated in $t$ ($w$, $\bar b$, $\tilde\zeta_q$) is convolved in $t$ with a heat kernel.
- *Fix.* Either say so, or replace $\|D_x\hat b(r)\|_{L^1}$ in $s$ by the smooth majorant $\int(|D_x\hat b|^2+\eta^2)^{1/2}$ with $\eta$ small, and take $\alpha$ constant near the endpoints.
- With the reparametrized field, $\sup_t\|D_xb(t)\|_1\le2(1+M_0)$ and the total cost is still $M_0$. Both checked.

### 7. Steps 2–3 (lines 233–316): Correct

- *Heat-kernel facts.* Checked: $\int|t|p_s=2\sqrt{s/\pi}$, $\int|\partial_tp_s|=(\pi s)^{-1/2}$, $\int|y|G_s=\sqrt{\pi s}$, $\|\nabla G_s\|_1=\sqrt\pi/(2\sqrt s)$, the Gaussian tails, and periodization.
- *(2.1).* The semigroup property and Young's inequality.
- *(2.2).* $(a-b)^2\le a^2-b^2$ for $0\le b\le a$, applied to the Fourier multipliers.
- *(2.3).* Numerically (part H) for $M_1\in\{2,10,10^3,10^6,10^{12}\}$: $R_0\ge10$, $(R_0+2)^2/3\le0.48R_0^2$, and $e^{R_0^2/2}\le10^{42}M_1^8$.
- *(2.4).* $\int|(n\cdot y)(a\cdot\nabla\phi^{(q)})|=\big(\int|u|K\eta_1(Ku)du\big)\big(\int|\eta_1'|\big)\le\frac1{2K}\cdot6$.
- *Outer pigeonhole.* It uses that the terms of a telescoping sum of total at most $M_1$ are nonnegative.
- *Inner pigeonhole (2.5).* It uses (2.2) and $\int_{-1}^2\|u_s\|^2\le\frac32$.
- *The bullet list after (2.5).*
  - $\tau_{k^*+1}\le\tau_{\rm in}$, because $\delta R\ge s_{k^*,N}^2$.
  - $\delta\le\sigma/B<\tau/(3\cdot10^4)$, because $B\ge3\cdot10^4/\tau$.
  - $B\ge10^{10}\gamma^{-5/2}\ge32/\gamma$, and $B\ge10^{10}(R_0+2)^2$.
  - $\mathcal M(\tau_{\rm in},\sigma')\le\mathcal M(\tau_{k^*+1},\sigma')$.

### 8. Step 4 (lines 318–342): Correct

- The pointwise inequality $|A-\langle A,U\rangle_+U|_F^2\le2|A|_F(|A|_F-\langle A,U\rangle)$ holds in all three cases: $\langle A,U\rangle\ge0$, $\langle A,U\rangle<0$, and $U=0$.
- The Cauchy–Schwarz step in (2.6) uses $\iint\langle A_{\rm fine}(t-s,x-y),U(t,x)\rangle\Psi=|\bar A(t,x)|_F$, so the second factor equals $\mathcal M(\tau_{\rm in},\sigma')-\mathcal M(\tau,\sigma)$.
- $\bar A$ is traceless, since $\operatorname{tr}D_xb=\operatorname{div}b=0$. This is what makes Lemmas 2.2(2) and 2.3 applicable to $U$.
- (2.7) follows from $\tilde\zeta_q=\zeta_q*\Psi$, with $(\pi\cdot\frac34)^{-1/2}<1$ and $2/\sqrt3<2$.

### 9. Step 5 (lines 344–376): Correct

- *The equations for $v$ and $w$.* $\partial_tv=-(bu)*\nabla p$ and $G=E_R*p+H$.
- *Bound on $E_R$.* $\|E_R(t)\|_1\le\sqrt\pi R\|D_xb(t)\|_1$, which integrates in time to at most $2RM_1$.
- *Bound on $H$.* $H$ has the stated double-integral form. The time integral is restricted to $s\in(0,1)$ because $b(s)=0$ elsewhere, which gives $\|H\|_1\le\frac{8M_1^2\tau_{\rm in}}{\sqrt\pi R}$.
- *The commutator identity.* $b\cdot\nabla w_\delta-\operatorname{div}((bw)*\phi_\delta)=r_{\phi,\delta}(b,w)$, using $\operatorname{div}\bar b=0$.
- *(2.8).* Multiplying by $\tilde\zeta_q$, integrating, and subtracting $w^2$ is allowed because $\sum_q\tilde\zeta_q\equiv1$. All signs agree.

### 10. Step 6 (lines 378–397): Correct after a local fix at lines 395–396

- *(2.9)* (lines 380–386) holds. Its three pieces:
  - $\|\nabla u_{s}\|_2\le\|u\|_2\|\nabla p_{s^2}\|_1\le1/(\sqrt2s)$;
  - Young's inequality in time applied to $2\|u_R-u_{s_{\rm hi}}\|\mathbf 1_{[-1,2]}$ gives $2\sqrt{3/(2N)}$;
  - the tail term is at most $2e^{-1/(16\tau_{\rm in}^2)}\le32\tau_{\rm in}^2\le1/B$ (times $\sqrt2$ in $L^2$ over a time interval of length $2$, which still fits in $6/B$).
- *Time $t'=-1/2$* is fine.
- *Time $t'=3/2$* (lines 390–396). The pieces are fine: $u_R(1)\in[\frac7{32},\frac{25}{32}]$ from $\|p-(\mathbf 1_{B_\varepsilon}/|B_\varepsilon|)*p\|_1\le\varepsilon\|\nabla p\|_1<\varepsilon/R$; the inequality $x^2\le x-a(1-a)$ on $[a,1-a]$; and $\|u_R(1)-u_{s_{\rm hi}}(1)\|_2\le\sqrt{3/(2N)}$ from $u\equiv u(1)$ on $[1,2]$.
- **Error (line 395–396).** The displayed inequality before line 395 sums $\|w^{(q)}_\delta(3/2)-w(3/2)\|_{L^2}$ over all $q=0,\dots,Q$. Line 395 bounds each term by $\frac6B+2\cdot10^{-6}$. The sum is then $(Q+1)(\frac6B+2\cdot10^{-6})$, and $(Q+1)\cdot2\cdot10^{-6}\ge8\cdot10^4$ because $Q\ge4\cdot10^{10}$. So the conclusion "at most $0.5+0.01-a(1-a)$" at line 396 does not follow from what is written. The bound $10^{-6}$ for $\|w(3/2)-u_R(1)\|_\infty$ is far too crude to be summed $Q+1$ times.
- **Fix.** Either of the following repairs it.
  - (a) Use the actual tail: $\|w(3/2)-u_R(1)\|_\infty\le e^{-1/(16\tau_{\rm in}^2)}\le16\tau_{\rm in}^2\le\frac1{2B}$, the same estimate as in (2.9). Then each term is at most $\frac{6}{B}+\frac1B$, and the sum is at most $7(Q+1)/B\le7\cdot10^{-6}$.
  - (b) Do not sum the tail at all. Write $w=u_R(1)+e$ with $|e|\le10^{-6}$. Then $\sum_q\int\tilde\zeta_q|e^{(q)}_\delta-e|\le2\cdot10^{-6}$, because $\sum_q\tilde\zeta_q=1$. Only the $u_R(1)$ part is summed over $q$, giving at most $(Q+1)\cdot\frac{3.2}{B}$.

  With either fix the $t'=3/2$ term is at most $0.5+10^{-5}-a(1-a)<0.34$, and $\mathrm{LHS}>0.11$ stands.

### 11. Step 7, items 1–3 (lines 400–415): Correct

- *Switching term.* The bound is $(Q+1)\frac{12}B\big(\frac{\sqrt2}\tau+\frac{4M_1}\sigma\big)$, which is at most the stated $(Q+1)(\frac3\tau+\frac{8M_1}\sigma)\frac6B$. This uses $\|\bar b\|_{L^2([-1/2,3/2]\times\mathbb T^2)}\le2M_1$ and $\|\cdot\|_{L^1}\le\sqrt2\|\cdot\|_{L^2}$.
- *$G$-term.* Exactly $168\cdot10^{-6}$, by the definitions of $R$ and $\tau_{\rm in}$.
- *Regularization term.* $96\cdot10^{-6}$. It uses $\|\bar b-\bar b_{\sigma'}\|_1\le\sqrt\pi\sigma'M_0$ and $\sigma'\le\delta/(10^6(Q+1)KM_1)$.

### 12. Step 7, item 4 (lines 416–462): Correct after a local fix at line 454

The following parts are correct.
- *Tail.* $24(Q+1)KM_1e^{-R_0^2/4}=24\cdot10^{-6}$.
- *Core comparison of $p^{(2D)}$ with $G$.* $\sum_{n\ne0}G_{t_0}(u-n)\le G_{t_0}(u)$ for $|u|\le(R_0+2)\sigma$. The shift bound has ratio $\le e^{0.067}\cdot2\le4$.
- *Zero set.* On $S_{\rm zero}$, $|A_{\rm fine}|*\Psi=|A_{\rm fine}|*\Psi-|\bar A|\ge0$, and its integral is at most $\mathcal M(\tau_{\rm in},\sigma')-\mathcal M(\tau,\sigma)$.
- *Rank-one core.* $A_{\rm fine}=f\,\iota a_q\otimes n_q+\tilde E$ with $|\tilde E|\le|E|+(6\gamma+2\pi/Q)|A_{\rm fine}|$. For fixed $(y,s)$ the change of variables $\zeta=z-s\delta y$ with the shift bound $4$ is legitimate, and $\sum_q\iint_{S_q}\iint f\Psi\le M_1$. Numerically (part H) the total is $0.00358$ for every $M_1$ tested.
- *Rank-two geometry.*
  - $\sigma_1=\sqrt\gamma\sigma/8$, and $|P^{-1}(s\delta y)|\le\sigma_1/2$ because $\delta\le\gamma\sigma/32$.
  - The ellipses satisfy $x+P(B_{4\sigma_1}(\tilde y_i))\subset B_{R_0\sigma+1.125\sigma}(x)$.
  - At most $315$ grid balls of radius $4\sigma_1$ overlap ($100\pi<315$), and the ellipses of radius $\sigma_1/2$ cover the core.
  - The bounds $m_i,e_i\le M_1$ hold for each $t'$ because $\sup_t\|D_xb(t)\|_1\le M_1$; this is where Step 1 is used.
- *Rank-two divergence trick.* $\int\delta^{-1}(\bar b(z)-\bar b(z-\delta y))\cdot\nabla\phi^{(0)}(y)\,dy=0$, which allows $w(z-\delta y)-w(z)$ in place of $w(z-\delta y)$.
- *Bounded piece.* The constant is $2\cdot\frac2{3\pi}\cdot315\cdot80\cdot\pi\cdot12\sqrt2\approx5.7\cdot10^5\le10^6$. The area factor can be $\pi R_0^2\sigma^2$, smaller than the stated $\pi(R_0+2)^2\sigma^2$, which is harmless.

**Error (line 454).** The Jensen step needs a function $F(e,m)$ such that $\int F(e,m)\,d\mu\le F(\int e\,d\mu,\int m\,d\mu)$ and $\sum_iF(e_i,m_i)\le F(\sum_ie_i,\sum_im_i)$.
- The 13:00 version named $u\mapsto u(1+\log^+(1/u))$. The 13:15 version names $(m,e)\mapsto e(1+\log^+(m/e))$ and calls it jointly concave. Neither is concave.
- On the line $e=1$, the second function is $m\mapsto1+\log^+m$, whose slope jumps from $0$ to $1$ at $m=1$. Concretely, $F(1,\frac12)=1$ and $F(1,\frac32)=1+\log\frac32$ have average $1.203>F(1,1)=1$. So Jensen's inequality fails in the needed direction.
- Numerically (part G) the second difference of $u(1+\log^+(1/u))$ at $u=1$ is $+10^{-3}$.

**Fix.** Replace it throughout by $\tilde F(e,m):=e\,(1+\log(1+m/e))$, the perspective of the concave function $r\mapsto1+\log(1+r)$. This function has all the properties needed:
- it is jointly concave and positively $1$-homogeneous on $(0,\infty)\times[0,\infty)$, so both inequalities above hold for every finite measure $\mu$;
- it is nondecreasing in each variable;
- it dominates the old function: $e(1+\log^+(m/e))\le\tilde F(e,m)\le(1+\log2)\,e(1+\log^+(m/e))$.

Part G confirms numerically that $u(1+\log(1+1/u))$ is concave and dominates $u(1+\log^+(1/u))$. With $\tilde F$, the chain gives
$$|\mathrm I_{\rm r2,err}|\le C\gamma^{-3/2}e^{(R_0+2)^2/3}\,\tilde F\big(\sqrt2M_1J^{-1/2},M_1\big),\qquad C\approx1.7\cdot10^7,$$
and $\tilde F(\sqrt2M_1J^{-1/2},M_1)\le\sqrt2M_1J^{-1/2}(1+\log(1+\sqrt J))$. The final arithmetic is unchanged up to a factor less than $2$. Part H gives $\log_{10}|\mathrm I_{\rm r2,err}|\le-11.4$ for every $M_1\ge2$ tested, against the required $-3$.

In the final display ($3\cdot10^{66}M_1^{12}\cdot10^{-70}M_1^{-12}$), $\gamma^{-3/2}\le3\cdot10^{15}M_1^3$ and $e^{(R_0+2)^2/3}\le10^{42}M_1^8$ check.

### 13. Step 7 total and the contradiction (lines 462–463): Correct

The total is $7\times0.001+0.006=0.013<0.11$.

### 14. Step 8 (lines 465–479): Correct

- The bounds on $D_k$, $B_k$, $N_k$ and $B_kC_{\rm step}$ check, with $(R_0+2)^2\le10^3M_1$ and $\gamma^{-5/2}\le6\cdot10^{25}M_1^5$.
- I checked $W_{k+1}\le A_02^{5W_k}$ numerically in the $\log_2$ domain for $M_1\in\{2,10,10^3,10^6\}$ and $W_k\in[10,10^5]$. The margin is at least $2^{85}$ (part H).
- The induction $6U_{k+1}\le\operatorname{tow}_2(m+2)$ holds once $\operatorname{tow}_2(m)\ge16$.
- $m_0\le10^4M_1\le J$, and $\log^*(1/\varepsilon)\le3J+1$.
- The constant: $\frac12(4\cdot10^{280})^{-1/48}\approx7\cdot10^{-7}\ge10^{-7}$.
- The typo $\log_2(1/(32\sigma_J))$ is now $\log_2(32/\sigma_J)$ (line 474); fixed.
- The "in particular" at line 219 follows by combining the bound with Proposition 1.2 Step 1 of `earlier/research.md`, which was checked in `earlier/referee.md` #5. Take $c_0=\min(\frac12\cdot10^{-7},\,c_1/(2\cdot10^7))$.

**Verdict on Theorem 2.5.** Correct after the fixes in items 10 and 12, with the remark of item 6.

**Scope and novelty.**
- The bound is extremely weak: $(\log^*(1/\varepsilon))^{1/48}$, against the upper bound $L/\log L$. But it is explicit and tends to infinity, which Q1 of `brief.md` asks for. As far as I can tell it is new.
- `refs/qualitative-cost.pdf` gives no rate. `refs/earlier-attempts.md` lists no explicit bound for general flows.
- The quantitative estimate of Q.-H. Nguyen for BV vector fields (arXiv:1805.01182, CPAM 2021) is the closest literature I know. Its threshold $\delta_0$ depends on the local representation data of the particular field, not only on $\|Db\|_{L^1}$, so it does not give an explicit mixing bound.
- The proof is a quantitative version of Ambrosio's renormalization argument in two dimensions. Lemma 2.2 replaces Alberti's rank-one theorem near non-degenerate directions; anisotropic mollifiers handle nearly rank-one directions; and nested pigeonholing over scales supplies the smallness of the commutator.

### 15. Theorem 3.1 (lines 494–533): Correct

- Steps 1, 2, 4, 5 and 6 of Theorem 1.1 use only that each localized move preserves area and fixes the complement of its domain. Axis-parallelism is not used.
- *Crossing pairs.* $d(z,w)\ge\ell(z)$, because $w\notin\Omega_i$ means no lift of $w$ lies in $\widehat\Omega_i$. And $d(\psi_iz,z)\le D_i$, because both points have lifts in $\widehat\Omega_i$.
- *Layer cake.* $|\{\ell<t\}|=\int_0^t\mathcal H^1(\partial\widehat\Omega_{i,s})ds\le\pi D_it$, by the coarea formula, Cauchy's monotonicity of perimeter for nested convex sets, and $P\le\pi D$.
- *Constant.* $|\Omega_i|\le\pi D_ir_{\rm in}$, $v\log(1+1/v)$ is increasing, and $2\pi(\frac12\log3+\log\frac32)=5.9992<6$.
- *Special cases.* $z\mapsto2c-z$ and $z\mapsto c+J(z-c)$ are isometries of $\mathbb T^2$ ($J\in GL_2(\mathbb Z)$). On $B_{1/4}(c)$ the torus distance equals the lifted Euclidean distance.
- *Numerics* (part I, 40 random convex polygons). $2\int\log(1+D/\ell)\le0.47\cdot6D^2$, and $|\{\ell<t\}|\le0.91\,\pi Dt$.
- *Novelty.* A routine extension of Theorem 1.1(3), from axis-parallel rectangles to convex domains. It does answer the "non-axis-parallel turns" item of Q2: such turns do not help as long as all shears are vertical.

### 16. Proposition 3.2 (lines 535–566): Correct after a local fix

- The stream-function localization $b_\alpha=\nabla^\perp(\chi_\alpha\psi)$ and the operator splitting (Taylor expansion, discrete Gronwall, Riemann sums) are correct.
- **Constant (line 550).** From $\|f\|_1\le\|\partial_1f\|_1+\|\partial_2f\|_1$ for mean-zero $f$, applied to each component of $\nabla\psi$, one gets $\|\nabla\psi\|_{L^1}\le2\|D^2\psi\|_{L^1}$, not $\sqrt2\|D^2\psi\|_{L^1}$. Hence $\|\psi\|_{L^1}\le2\sqrt2\|D_xb\|_{L^1}$. This is harmless, since $C_0$ is not specified.
- **Interpretation (line 537).** "Equivalent up to an absolute constant factor to $M(\varepsilon)$" holds only in the tolerant form of Theorem 1.1(2). Uniform closeness of $Y$ to $X_1$ gives $|Y(A_1)\triangle X_1(A_1)|\to0$, since $\partial X_1(A_1)$ is smooth. It does not make $Y(A_1)$ itself $\kappa$-mixed. Please state it that way.
- **Closing remark.** Point (2) is a heuristic, not a proved statement; please label it so. Point (1) is a correct observation: $N$ rotations of one disk by angle $2\pi/N$ each have total flow cost $O(1)$ but $\sum|\Omega_i|\to\infty$.
- *Novelty.* Not new in substance.

### 17. §2.3 [NUMERICAL]

`scripts/test_rank2_scheffe.c` exists. I did not rerun it. My own tests (parts C and D) agree with its conclusions.

## Entry 2 — 2026-11-26 13:24 EST (snapshot of `research.md` as of 13:15, 788 lines: new §§3.3–4.2)

### 18. Theorem 3.3 (lines 580–598): Correct

- *Shears.* $z\mapsto z+e\,G(k\cdot z)$ is a well-defined, area-preserving bijection of $\mathbb T^2$, with inverse $z\mapsto z-e\,G(k\cdot z)$. Its cost is $|k|\operatorname{TV}(G)$, since $z\mapsto k\cdot z\bmod1$ pushes Lebesgue measure on $\mathbb T^2$ forward to Lebesgue measure on $\mathbb T$.
- *What is preserved.* Shears preserve $s=k\cdot z\bmod1$ because $k\cdot e=0$. Moves of Type C fix the complement of their domain. So $s$ is constant on each segment between visits.
- *Segment inequality.* $\delta_a\le|k\cdot(\hat u-\hat v)|\le|k|\,d$. Also $\tilde r_a\le|k|\,d_\varepsilon$, in both cases $|k|\varepsilon\le\frac14$ and $|k|\varepsilon>\frac14$. And $\Delta_a\le\frac1{|k|}\mu_{T_a}(\gamma_a)$ holds at continuity points. Hence $\Delta_a/d_\varepsilon\le\mu_{T_a}(J)/\tilde r_a\le4\mu_{T_a}(J)/|J|$.
- *Choice of $J$.* When $\tilde r_a<\frac14$ one has $|k|\varepsilon<\frac14$, so $\tilde r_a\ge\varepsilon\ge2^{-K_\varepsilon}$, and $k_0$ lies in $\{1,\dots,K_\varepsilon-2\}$.
- *Step 5.* It goes through because $|\{z:k\cdot z\bmod1\in J\}|=|J|$.
- *Numerics* (`referee-scripts/sec3_sec4_test.py`). Random compositions of 40 moves (shears with step-function profiles, and half turns of random rectangles), with $k\in\{(0,1),(1,2),(2,3),(3,-5),(7,4)\}$ and $\varepsilon\in\{10^{-3},2^{-12}\}$. On every pure-shear segment (up to 816 per test), $\Delta_a/d_\varepsilon\le4\mu_{T_a}(J)/|J|$ held. The maximal ratio was exactly $1$ in a dyadic equality case ($\tilde r_a=\varepsilon=2^{-12}$, $|J|=4\tilde r_a$). The integrated bound held with a large margin.
- *Novelty.* New as far as I can tell. The statement that the constants do not depend on $|k|$ is the point: a change of variables by $SL_2(\mathbb Z)$ would distort distances by a factor depending on $|k|$.

### 19. Corollary 3.4 (lines 600–606): Correct

- The proof telescopes over the phases and applies Theorem 3.3 to each phase, with the push-forward of $\pi$. This needs the null set to be the union over all phases, which has measure zero.
- Jensen: $\sum_q\frac{M_{C,q}}{M_C}\log(1+cA_{S,q}/M_{C,q})\le\log(1+cA_S/M_C)$.
- $M_C=m+\sum|\Omega_i|$, and $x\mapsto x(1+\log(1+c/x))$ is monotone.
- For the "in particular": $m\ge1$ gives $A_S/(m+\widetilde A_C/8)\le X:=m+\widetilde A_C+A_S$, so $\frac\kappa{16}L\le3X(1+\log(1+4(2+4K_\varepsilon)X))$.
- It generalizes `earlier/research.md` Corollary 5.1b, which had alternating vertical and horizontal phases, to arbitrary rational directions.

### 20. Theorem 3.5 (lines 616–711): Correct

*Construction of the sets $D_k(c)$.*
- For moves of Type C, $f_k(D\cap\Omega_k)\cup(D\setminus\overline{\Omega_k})$ is open and contained in $f_k(D)$. What remains is contained in $D\cap\partial\Omega_k$, which has measure zero. So $|D_k(c)|=\pi\rho^2$.
- Membership is propagated for points off $\mathcal N$: $u\in D_0\Rightarrow F(u)\in D_N$, and $v\notin D_0\Rightarrow F(v)\notin D_N$, using bijectivity of $f_k$ and $D_k\subset f_k(D_{k-1})$.
- (3.2) holds: an open ball of radius $\rho'\in(\rho,\frac12)$ embeds with area $\pi\rho'^2>\pi\rho^2$.
- $E(B_\rho)=\pi\rho^2(\frac32+\log\frac1\rho)$; I recomputed it.

*Case A* (lines 643–667).
- The derivative formula for $\log r$ holds where both functions are differentiable, since $r(s,X_sz_0)\le g(s)$ with equality at $s=t$.
- For one shear, $(b^{(m)}(p)-b^{(m)}(z))\cdot(p-z)=\eta\,(b^{(m)}(z+\alpha n)-b^{(m)}(z))\cdot e$.
- The pointwise bounds hold: $|s|\le r\le|s|+d$, $d\le2r$, $|\eta|\le\sqrt{r^2-s^2}$, and $r^2-s^2<3|s|d$ for $|s|>d$.
- For each fixed $s$, the map $z\mapsto w=z+sn$ preserves area. The constant is $4+4\sqrt3=10.93<11$.
- $t\mapsto E(D_t)$ is Lipschitz, since $|\frac d{dt}\log r|\le M_\infty$ along trajectories.
- $|\{c:w\in D_t(c)\}|=\pi\rho^2$ for almost every $w$. The modifications by taking interiors happen only where a preimage of $w$ lies on some $\partial\Omega_i$, a null set of $w$ that does not depend on $c$.
- Averaging along the closed geodesics in direction $e_m$ isolates $D_xb^{(m)}$.

*Case B, region 1* (lines 675–684).
- $D'\cap\Omega_k=f_k(D\cap\Omega_k)$, and the relative boundaries correspond under the homeomorphism $f_k|_{\Omega_k}$. So $p\in\partial D'\cap\Omega_k$ gives $f_k^{-1}(p)\in\partial D$.
- If $p\notin\Omega_k$, then $d(z,p)\ge\ell(z)$.
- The layer-cake bound $\int_{\Omega_k}\log^+(\rho/\ell)\le\pi D_k\min(\rho,r_{\rm in})+\pi D_kr_{\rm in}\log^+(\rho/r_{\rm in})\le\pi D_k\rho(1+e^{-1})<5D_k\rho$ holds.

*Case B, region 2* (lines 685–699).
- If $D'\neq D$, then $\overline{\Omega_k}$ meets both $D$ and its complement, hence meets $\partial D$ by connectedness.
- $D'$ and $D$ agree on the open set $\mathbb T^2\setminus\overline{\Omega_k}$, so their boundaries agree there. This gives $\operatorname{dist}(u,\partial D')\ge d_k(u)$ whenever $\operatorname{dist}(u,\partial D')<\operatorname{dist}(u,\partial D)$.
- Steiner's formula $|\{0<d_k<t\}|=P_kt+\pi t^2$ holds for convex sets.
- The integral equals $\pi\rho(D_k+\rho)\log(1+D_k/\rho)+\pi D_k\rho\le3\pi D_k\max(D_k,\rho)$ in both cases, $D_k\ge\rho$ and $D_k<\rho$.

*Conclusion* (lines 705–711).
- Subtracting $\log(1/\rho)$ is legitimate because $|D_N(c)|=\pi\rho^2$.
- For $d(u,v)\ge2\rho$ and $c\in B_\rho(u)$: $v\notin B_\rho(c)$, $F(u)\in D_N(c)$, $F(v)\notin D_N(c)$, so $\operatorname{dist}(F(u),\partial D_N(c))\le d(F(u),F(v))$.
- Only the first marginal of $\pi$ is used, through a function of $u$ alone.

*Consistency check.* With no Type C moves and $\rho=\kappa/32$, (3.1) with the matching of Theorem 1.1 gives $\frac\kappa8\log\frac\kappa{32\varepsilon}\le\frac32+11KA_S$. This is the bound of `refs/shear-directions.pdf`.

*Novelty.* The device of averaging Cooperman's distance-to-boundary energy over moving disks, and the resulting bound with localized maps interleaved arbitrarily with $K$-shear flows, are new as far as I can tell.

### 21. Corollary 3.6 (lines 713–724): Correct, with one imprecise sentence

- *Pull-back.* Pulling back the matching of Theorem 1.1 Step 1 gives first marginal $\le\mathrm{Leb}$, $d(u,v)\ge\kappa/16\ge2\rho$, $d(Fu,Fv)<\varepsilon$, and mass $>\kappa/8$.
- *Part (1).* $D_i\max(D_i,\rho)=D_i^2$.
- *Part (2).* $\rho\sum_{D_i<\rho}D_i\le\rho\sqrt{N_CA_C}\le\sqrt{A_C}\le\frac12(1+A_C)$, and $15\cdot\frac32<23$.
- **Line 722, "in particular".** "Cost $o(L/K)$" should read: $KA_S+A_C+A_{\rm Lip}=o(L)$, with $A_C=\sum D_i^2$ the cost of the turns. Under that hypothesis, part (2) gives $\log^+(N_C^{-1/2}/\varepsilon)=o(L)$, that is, $N_C\ge\varepsilon^{-2+o(1)}$.
- For comparison, the construction of `refs/sweeping-parallel-bands.tex` uses about $h^{-2}\asymp\varepsilon^{-2}$ turns. So the exponent $2$ cannot be lowered for that construction, but no matching statement is claimed.

### 22. Proposition 4.1 (lines 734–760): Correct

- *Stopping time.* $\min(|w(1)|,|h|)\le|w(\tau)|\le\int_0^\tau|b(X_t(u+h))-b(X_t(u))|dt$, and $|X_t(u+h)-X_t(u)|\le2|h|$ for $t\le\tau$.
- *Averaging lemma.* $B_{|h|}(\frac{z+z'}2)\subset B_{2|h|}(z)\cap B_{2|h|}(z')$. With $\zeta=z+s(y-z)$, $\int_a^1s^{-3}ds\le\frac1{2a^2}$, giving $\frac2\pi\int_{B_{2|h|}(z)}|Dv(\zeta)||\zeta-z|^{-1}d\zeta$.
- The indicator $t\le\tau(u)$ may be dropped after the pointwise bound, because the integrand is nonnegative.
- Area preservation of $u\mapsto X_t(u)$ and of $u\mapsto X_t(u+h)$ is used, and $\int_{B_{2|h|}}|y|^{-1}dy=4\pi|h|$, so the constant is $\frac1{|h|}\cdot\frac2\pi\cdot2\cdot4\pi|h|=16$.
- *Numerics* (part 2 of `sec3_sec4_test.py`). For the cellular flow $\nabla^\perp(a\sin2\pi x\sin2\pi y)$ with $a\in\{0.05,0.3,1\}$ and four shifts $h$, the ratio LHS$/(16\operatorname{cost})$ is $\le0.03$.
- *Novelty.* It is a single-scale, truncated estimate of Crippa–De Lellis type at $p=1$. The Riesz potential at the single scale $|h|$ is bounded in $L^1$, which is why no maximal function is needed. I expect it is known in substance, but I have no reference.

### 23. Corollary 4.2 (lines 762–770): Correct

- *Area.* $|S_\ell|=\frac12$.
- *Part (1).* Shifting by $h=(\ell/2,0)$ swaps the two colors of $V_\ell$, preserves $A_\ell$ and preserves $S_\ell$. $|G|\ge\frac12-\frac2{16}$, and the bound is $16\operatorname{cost}\ge\frac38\cdot\frac14$.
- *Part (2).* The shift by $h=(0,\ell/2)$ changes the color of $A_{B\ell}$ on area exactly $1/B$; the stated $2/B$ is a safe overestimate. It swaps the colors of $A_\ell$ and preserves $S_\ell$. $|G'|\ge\frac18$.
- **Interpretation in §4.2 (line 795).** "Corollary 4.2 rules out sequential Path II for all smooth divergence-free flows" holds only for schemes that pass, at successive times, through sets within area $1/16$ of $A_{\ell_J},A_{\ell_{J-1}},\dots,A_{\ell_1}$ (or of $V_\ell$ followed by $A_\ell$). For those, the cost is at least $J/512$. It says nothing about schemes like `refs/sweeping-parallel-bands.tex`, where the levels are interleaved and the intermediate images are not stripes. §4.2 is labelled [HEURISTIC], so this is a comment, not a verdict.

### 24. §4.2 [HEURISTIC]

Not checked as a proof. One factual remark on item 3, the cat map.
- Item 3 claims that $C^B$ is realized outside area $\eta$ by $2B$ smooth periodic shears of total cost about $4B$. This is consistent with `earlier/referee.md` #17.
- #17 concerned exact realization of $C^B$ as a time-one map, which is impossible, since $C^B$ acts nontrivially on $H_1(\mathbb T^2)$.
- The collar version is fine. The Dehn twist $(x,y)\mapsto(x+y,y)$ agrees, outside the collar $\{1-\eta<y<1\}$, with the time-one map of the periodic field $(G(y),0)$, where $G(y)=y$ on $[0,1-\eta]$ and $G$ returns smoothly to $0$ on $[1-\eta,1]$. Its cost is $\operatorname{TV}(G)\approx2$.
- The baker map $T_B$ has no such realization at cost $O(B)$ on record (#17, second part).

## Entry 3 — 2026-11-26 13:28 EST (snapshot of `research.md` as of 13:24, 840 lines: revisions after Entry 1, and new Proposition 3.2b, Corollary 3.6b and §4.3)

### 25. Revisions to Theorem 2.5: all three fixed

- **Step 1** (line 228). The new density is $\rho(r)=\frac12+\int(|D_x\hat b|_F^2+\frac14)^{1/2}dz$.
  - It is smooth in $r$, because the square root is taken of a quantity $\ge\frac14$.
  - It satisfies $\|D_x\hat b(r)\|_{L^1}<\rho(r)\le1+\|D_x\hat b(r)\|_{L^1}$, so $D\in[1,1+M_0]$.
  - $\|D_xb(\tilde s)\|_{L^1}=\alpha'D\|D_x\hat b\|_{L^1}/\rho\le2D\le M_1$.
  - $\alpha$ is constant near the ends, so $b\in C_c^\infty((0,1)\times\mathbb T^2)$, and the total cost is still $M_0$.

  Fixed.
- **Step 6, $t'=3/2$** (lines 390–399).
  - The one-sided tail is $e^{-1/(16\tau_{\rm in}^2)}\le16\tau_{\rm in}^2\le\frac1{2B}$, using $\tau_{\rm in}<\delta\le\frac1{1000B}$.
  - The three-term split gives $\frac{0.71+2.45+1}{B}<\frac5B$.
  - The sum over $q$ is at most $5(Q+1)/B\le5\cdot10^{-6}$.
  - The $t'=3/2$ term is at most $0.5+5\cdot10^{-6}-a(1-a)\approx0.329<0.34$.
  - The pointwise bound $w^{(q)}_\delta(3/2)\in[a,1-a]$ still holds, since $\frac1{2B}<10^{-6}$.

  Fixed.
- **Step 7, Scheffé error piece** (line 458).
  - $\tilde F(e,m)=e(1+\log(1+m/e))$ is jointly concave, positively $1$-homogeneous, nondecreasing in each variable, and dominates $e(1+\log^+(m/e))$.
  - Superadditivity over $i$ and Jensen for the finite measure $\mu$ follow from these properties.
  - The bound $\sqrt2(1+\log(1+\sqrt{J/2}))J^{-1/2}\le10J^{-1/4}$ holds for all $J\ge1$. The maximum of the left side times $J^{1/4}$ is below $2.2$.
  - The constant $2\cdot\frac23\cdot12\cdot315\cdot581\cdot4\approx1.2\cdot10^7\le10^8$ is unchanged.

  Fixed.

Theorem 2.5 is now **Correct** as written.

### 26. Proposition 3.2: fixed

Line 556 now gives $\|\nabla\psi\|_{L^1}\le2\|D^2\psi\|_{L^1}$ and $\|\psi\|_{L^1}\le2\sqrt2\|D_xb\|_{L^1}$. Line 543 states the equivalence in the tolerant form. Point (2) of the remark (line 598) is labelled [HEURISTIC].

### 27. Proposition 3.2b (lines 574–597): Correct

- *Poincaré along chords.* For $v\in C_c^\infty(B_r(c))$, integrating $\partial_1v$ from both ends of the horizontal chord through $z$ gives $2|v(z)|\le\int_{\rm chord}|\partial_1v|$. Integrating over the chord, whose length is at most $2r$, gives $\int_{B_r}|v|\le r\int_{B_r}|\partial_1v|\le r\int_{B_r}|Dv|_F$.
- *Mean displacement.* $\int d(\Phi_kz,z)\,dz\le r_k\operatorname{cost}(v_k)$ by area preservation. The triangle inequality along the composition gives $\int d(Yz,z)\le\sum_kr_k\operatorname{cost}(v_k)$.
- *Lower bound.* The averaging gives $|S_0\cap E^c|\ge\kappa/4$ and $|S_1\cap E|\ge\kappa/4$, using $B_\varepsilon(x)\subset S_0$ for $x\in S_0'$ when $\varepsilon<\frac1{16}$. The sets $S_0\cap(Y(A_1)\setminus E)$ and $S_1\cap(E\setminus Y(A_1))$ are disjoint. The margins are $\operatorname{dist}(S_0,A_1^c)=\operatorname{dist}(S_1,A_1)=\frac1{16}$. This gives $\frac1{16}\cdot\frac{3\kappa}8$.
- *Remarks.*
  - The bound $\sum\operatorname{cost}(v_k)\ge3\kappa/(128r_{\max})$ does not depend on $\varepsilon$. So for small disks of fixed radius it gives a constant, not growth in $L$. The parenthetical remark about $r_{\max}\le(\log L)/L$ is correct.
  - The proof is the Poincaré argument of `earlier/research.md` Proposition 1.2 Step 1, localized to disks. Elementary.

### 28. Corollary 3.6b (lines 754–764): Correct

- *Cost.* Each mollified shear $z\mapsto z+G_{k,\mu}(k_k\cdot z)e_k$ is the time-one map of a smooth steady single shear. So it is of Type $S_1$ in Theorem 3.5, with cost $|k_k|\|G_{k,\mu}'\|_{L^1}\le|k_k|\operatorname{TV}(G_k)$.
- *Convergence.* $\int d(f_{k,\mu}^{-1}z,f_k^{-1}z)\,dz\le\|G_{k,\mu}-G_k\|_{L^1(\mathbb T)}\to0$.
- *Induction.* $\|h\circ F_\mu^{-1}-h\circ F^{-1}\|_{L^1}\to0$, by the split at line 760 with continuous approximants of $\tilde h$, which are uniformly continuous, and area preservation. Hence $|F_\mu(A_1)\triangle F(A_1)|\to0$.
- *Conclusion.* Since $\delta<\kappa/8$ strictly, Corollary 3.6 applies to $F_\mu$ for small $\mu$. The quantities $A_C$, $A_{\rm Lip}$ and $N_C$ are unchanged.
- *Consequence.* For compositions of BV shears in arbitrary rational directions, interleaved in any order, together with convex isometries,
$$\tfrac\kappa8\log^+\frac{\min(\kappa/32,N_C^{-1/2})}{\varepsilon}\le9+11A_S+23A_C.$$
  So total cost $o(L)$ forces $N_C\ge\varepsilon^{-2+o(1)}$ turns. This answers part of Q2, items 1–2: with arbitrarily many direction switches, a construction cheaper than $L$ must use about $\varepsilon^{-2}$ localized turns, as `refs/sweeping-parallel-bands.tex` does. Whether $L/\log L$ is optimal in this model remains open; Corollary 3.4 settles it only when the number of direction switches is counted in the cost.

### 29. §4.3 [NUMERICAL]

I did not rerun `scripts/test_q2_q3_bounds.c`. My own tests of Proposition 4.1 agree: for the cellular flow the ratio is $\le0.03$.

### 30. Still open from Entry 2

- Corollary 3.6, line 750: the hypothesis "cost $o(L/K)$" (item 21).
- §4.2, line 820: the reading of Corollary 4.2 (item 23).

## Entry 4 — 2026-11-26 13:47 EST (snapshot of `research.md` as of 13:42, 842 lines)

### 31. Corollary 3.6(2), revised (lines 746–754): Correct

- *New perimeter bound.* Take $\rho=\min(\kappa/32,P_C^{-1})$. Then $\sum_iD_i\max(D_i,\rho)\le A_C+\rho\sum_{D_i<\rho}D_i\le A_C+\rho P_C\le A_C+1$. So the right side of (3.1) is at most $\frac32+15+11KA_S+A_{\rm Lip}+15A_C<17+\dots$. Checked.
- *The "in particular".* It now assumes $KA_S+A_C+A_{\rm Lip}=o(L)$, which closes item 21.
- *Remark.* Cauchy–Schwarz gives $P_C\le\sqrt{N_CA_C}$. So the perimeter bound with $A_C=o(L)$ already implies $N_C\ge P_C^2/A_C\ge\varepsilon^{-2+o(1)}$. The perimeter form is the stronger of the two statements.

### 32. §4.2, revised (lines 819–822)

- The reading of Corollary 4.2 is now restricted to schemes without interleaving. This closes item 23.
- Item 3, revised: the statement $\int\log|DX_1|_{\rm op}\le\operatorname{cost}(b)$ is correct, since $\frac{d}{dt}\log|DX_t(x)|_{\rm op}\le|D_xb(t,X_t(x))|_F$, integrated with area preservation. How the claimed "cost $\ge B\log4$ per level" follows from it depends on the area of the conjugated rectangles. It also needs the time-one map to agree with the conjugated turn on a set where both are differentiable. §4.2 is labelled [HEURISTIC], so this is a comment, not a verdict.

No issue is open in `research.md` at this snapshot.

## Entry 5 — 2026-11-26 14:02 EST (snapshot of `research.md` as of 14:01, 1085 lines: new §5)

Claims about larger classes of moves are checked here, ahead of everything except claims about general flows.

### 33. Theorem 5.1 (lines 854–935): Correct

*Construction of the sets.* Each coarse set $D_k(c)$ is obtained by applying the bijections, the interiors of images, or the identity. So it is open, has area $\pi\rho^2$, and satisfies $\operatorname{dist}(z,D_k(c)^c)\le\rho$ for every $z$. The integrand of $\Phi_k$ is therefore in $[0,\log(\rho/\delta)]$.

*Shear step.*
- Points outside $D_{k-1}(c)$ stay outside, and their integrand stays at its maximum $\log(\rho/\delta)$.
- For points inside, $h=\max(\log r,\log\delta)$ is Lipschitz in $t$. Its derivative vanishes where $r<\delta$, and $h$ has a local minimum where $r=\delta$, so $-h'\le|(\log r)'|$.
- The change of variables $z_0=F_{k-1}(u)$ is injective and preserves area, and the integrand is nonnegative, so the restriction to $F_{k-1}(B_\rho(c))$ can be dropped.
- The static estimate of Theorem 3.5, Case A, then applies at each time to the open set $D'_t$.
- $|\{c:w\in D'_t(c)\}|=\pi\rho^2$ for almost every $w$, because $D_{k-1}(c)$ is the image of $B_\rho(c)$ under a fixed area-preserving coarse composition, up to a null set independent of $c$.

*Coarse turn ($D_k\ge\rho$).*
- If $z\notin D$, the old integrand is at its maximum and the increment is $\le0$.
- If $z\in D\setminus\partial\Omega_k$, then $f_k(z)\in D'$. The inequality $\max(a,\delta)/\max(b,\delta)\le\max(a/b,1)$ holds in all four cases ($a\gtrless b$, $b\gtrless\delta$).
- Bound (3.4) then gives $|\Omega_k|\log^+L_k+15D_k^2$, since $D_k\max(D_k,\rho)=D_k^2$.

*Fine turn ($D_k<\rho$).* The reference set is frozen. Moving a point by at most $D_k$ changes $\max(\operatorname{dist}(\cdot,D^c),\delta)$ by a factor at most $1+D_k/\delta$. The set of moved points has area $|F_{k-1}^{-1}(\Omega_k)|=|\Omega_k|$.

*Two disks.*
- $B_\rho(c_1)\cap B_\rho(c_2)=\emptyset$, and disjointness is kept by bijections, by interiors of images, and by the identity.
- $\min(\max(r_1,\delta),\max(r_2,\delta))\le\max(d(Fu,Fv),\delta)$, and both logarithms are nonnegative.
- Averaging over $c_1\in B_\rho(u)$ and $c_2\in B_\rho(v)$ uses one marginal for each term. This gives the factor $2$ and the constants $3,22,2,30,2$ of (5.1).

### 34. Corollary 5.2 (lines 937–965): Correct

- *Scales.* $\rho_Q=\varepsilon R^Q=\kappa/64$. So $4\rho_q\le\kappa/16\le d(u,v)$, and $\max(d(Fu,Fv),\delta_q)=\delta_q$ on the support.
- *Fine terms.* With $|\Omega_i|\le D_i^2$, the fine terms with $D_i\le\delta_q$ cost at most $2|\Omega_i|\log2<2D_i^2$; together with $30\sum D_i^2$ this gives $32A_C$. The fine terms with $\delta_q<D_i<\rho_q$ cost at most $2|\Omega_i|(\log2+\log R)$.
- *Bands.* The open intervals $(\delta_q,\rho_q)$ are pairwise disjoint, so each turn appears in at most one band.
- *(5.3).* $2A_{\rm area}/Q\le\kappa/16$, and $Q\le1+32A_{\rm area}/\kappa$. Note the factor $Q$ in front of the cost of shears, coarse turns and Lipschitz maps. That factor is what produces $\sqrt L$ rather than $L$, as §5.4 item 1 explains.
- *(5.4).* $(\kappa/16)L_0<\frac{1025}\kappa(X+1)^2$ gives $X+1>\kappa\sqrt{L_0}/128.07$.
- *Numerics* (`referee-scripts/cor52_arith_check.py`). On the whole region $X+1\le\kappa\sqrt{L_0}/129$, the worst ratio of the right side of (5.3) to its left side is $0.984<1$, with all the cost put in $A_C=A_{\rm area}=X$.

### 35. Corollary 5.3 (lines 967–975): Correct

The mollification argument is that of Corollary 3.6b (Entry 3, item 28). It needs $\eta<\kappa/8$ strictly, and it leaves $A_C$, $A_{\rm area}$ and $A_{\rm Lip}$ unchanged.

**Significance.** For arbitrary interleavings of vertical shears, horizontal shears, and rectangle or square turns, this gives $A_S+A_C\ge c\sqrt L$. There is no dependence on the number of direction switches or on the number and sizes of the turns. Together with the upper bound $O(L/\log L)$, which holds in this model, the order lies between $\sqrt L$ and $L/\log L$. As far as I can tell the result is new: `refs/earlier-attempts.md` and `refs/shear-directions.pdf` cover shears alone, and Theorem 1.1 covers a single shear direction.

### 36. Proposition 5.4 (lines 981–1015): Correct

- Disk flows freeze the reference sets.
- $\log(1+x)\le x$.
- $\int d(f_kz,z)\,dz\le r_k\operatorname{cost}(v_k)$ is Proposition 3.2b (Entry 3, item 27).
- (5.7) holds for every $\delta\in[\varepsilon,\kappa/64]$.
- The two choices $\delta=\max(\varepsilon,W_D)$ and $\delta=\max(\varepsilon,r_{\max})$ give (5.5) and (5.6). When $W_D\ge\kappa/64$ or $r_{\max}\ge\kappa/64$, the left side is $0$.

### 37. Theorem 5.5 (lines 1017–1051): Correct

- *Lipschitz bound.* $|r(t)-r(s)|\le(\|b\|_\infty+\|v\|_\infty)|t-s|$, so $h$ is Lipschitz in $t$.
- *Derivative.* Where $r>\delta$: $p(s)=\tilde X_s(q_0)\in\partial D_s(c)$ gives $g\ge r$ with equality at $t$, so $r'(t)=(v(p)-b(z))\cdot(p-z)/r$. Splitting $b(z)-v(p)=(v(z)-v(p))+(b(z)-v(z))$ gives the stated bound on $-\partial_th$, because $|p-z|=r>\delta$.
- *Integration.* The first term is bounded through the static estimate of Case A at each fixed $t$, applied to $D_t(c)=\tilde X_t(B_\rho(c))$, with the same averaging over $c$. The second term averages to $\|b(t)-v(t)\|_{L^1}/\delta$, by Tonelli and area preservation of $X_t$.
- *Conclusion.* Disjointness of $\tilde X_1(B_\rho(c_i))$ and the two-disk argument give (5.8). The choice of $\delta$ in (5.9) is fine.
- *Novelty.* It is related in spirit to the result in `refs/earlier-attempts.md` that a small error in the velocity bounds mixing below a coarser scale ("approximating-the-velocity-on-a-grid"). This version, with a $K$-shear field as reference and the error $\|b-v\|_{L^1}$ entering only through the cutoff, appears to be new.

### 38. Corollary 5.6 (lines 1053–1066): Correct

- $\|w-w*p_{s^2}\|_{L^1}\le\sqrt\pi s\|D_xw\|_{L^1}$.
- $\|w*p_{s^2}\|_{L^2}\le e^{-4\pi^2s^2\Lambda^2}\|w\|_{L^2}=(e+\Lambda)^{-1}\|w\|_{L^2}$, since all modes have $|\xi|\ge\Lambda$.
- $\|w\|_{L^2}\le\sqrt2\|D_xw\|_{L^1}$ by Lemma 2.4; $w$ has mean zero.
- $\frac1{2\sqrt\pi}+\sqrt2<2$, together with $(e+\Lambda)^{-1}\le\Lambda^{-1}\sqrt{\log(e+\Lambda)}$.
- Then (5.8) with the stated $\delta$ gives (5.10).

### 39. §§5.3–5.4

- §5.3 is numerical; I did not rerun the C programs.
- §5.4 is heuristic. Item 1 is a fair diagnosis: (5.1) charges shears and coarse turns once per band of scales, and a turn of diameter $D$ inside a band costs $|\Omega|\log(1+D/\delta)$. So the band summation cannot beat $\sqrt L$ without a new idea.

## Entry 6 — 2026-11-26 14:17 EST (snapshot of `research.md` as of 14:12, 1240 lines: new §§5.5–5.6, two remarks, revised summary)

### 40. Theorem 5.7 (lines 1100–1171): Correct

*Step 1.*
- $\|\mathbf 1_{A_1}\|_{B(\delta_0)}\le\int_{\delta_0}^{1/4}4\,dr\le1$.
- The tolerance bound $2|E_1\triangle E_2|\log\frac1{4\delta_0}$ holds.
- The mixing bound $|B_r(x)\cap E|\ge\frac\kappa4|B_r(x)|$ for $2\varepsilon\le r\le\frac14$ follows from averaging $|B_\varepsilon(z)\cap E|$ over $z\in B_{r-\varepsilon}(x)$, which gives $|E\cap B_r(x)|\ge\kappa|B_{r-\varepsilon}|$.
- $\frac\kappa4-2\eta\ge\frac\kappa8$.

*Step 2.*
- The change-of-variables bound (HSSS Lemma 7.2) holds for any area-preserving bijection $u$, because $|u(A)\cap u(B_r(z))|=|A\cap B_r(z)|$.
- **Range $r\le D_k$.** The symmetric difference vanishes unless $\operatorname{dist}(z,\partial\Omega_k)<r$. If $B_r(z)\subset\Omega_k$, the isometry gives $f_k(B_r(z))\subset B_r(f_k(z))$, and the two sets have equal area. The measure of $\{\operatorname{dist}(\cdot,\partial\Omega_k)<r\}$ is at most $3\pi D_kr$. Contribution $\le6\pi D_k^2$.
- **Range $D_k<r<\frac14$.** $f_k(B_r(z))\triangle B_r(z)\subset\Omega_k$.
  - For $z\in\Omega_k$, the annulus bound gives $|\Omega_k|+4\pi rD_k\le\frac{17\pi}4rD_k$.
  - For $z\notin\Omega_k$, the difference is nonzero only if $B_r(z)$ meets $\Omega_k$ without containing it. Then $d(z,x_0)\in[r-D_k,r+D_k)$.
  - Contributions $\frac{17\pi}{16}D_k^2$ and $\pi D_k^2$.
- Total $\frac{129\pi}{16}D_k^2\approx25.3D_k^2$.

*Step 3.*
- The identity $|\mathbf 1_{A}-\fint_{B_r}\mathbf 1_A|=\frac12(1-f_A\fint_{B_r}f_A)$ holds.
- $\int_{\delta_0}^{1/4}\mathbf 1_{|u|<r}\frac{dr}{\pi r^3}=H_{\delta_0}(|u|)$.
- The derivative formula follows from $H'_{\delta_0}(s)=-\frac1{\pi s^3}$ on $(\delta_0,\frac14)$. Differentiating under the integral is justified, since $H_{\delta_0}$ is Lipschitz and the relevant level sets have measure zero.
- *General flows.* $\int|b(z+u)-b(z)|dz\le|u|\|D_xb\|_{L^1}$, and $\frac1{2\pi}\int_{\delta_0<|u|<1/4}|u|^{-2}du=\log\frac1{4\delta_0}$.
- *BV shears.* $(b(z+u)-b(z))\cdot u=\eta\,(G(z\cdot k+|k|\alpha)-G(z\cdot k))$. Its $z$-integral is $\le|\eta||\alpha||k|\operatorname{TV}(G)$, and $\int_0^{2\pi}|\sin\theta\cos\theta|d\theta=2$. This gives $\frac1\pi|k|\operatorname{TV}(G)\log\frac1{4\delta_0}$.
- Passing to the limit $\mu\to0$ uses the tolerance bound and $|f_{k,\mu}(A)\triangle f_k(A)|\to0$ (Entry 3, item 28).

*Summation.* It gives (5.11), and (5.12) follows when $\frac1\pi A_S+A_F\le\frac\kappa{16}$.

*Novelty.* It extends HSSS Theorem 7.1, from quarter turns of squares to convex isometries interleaved with shears and smooth flows of total cost below a fixed threshold. The method is that of HSSS. The threshold reflects the loss of a factor $\log\frac1\varepsilon$ per unit of shear cost in this semi-norm, which is HSSS §6.

### 41. Theorem 5.8 (lines 1179–1225): Correct

*The sharpened bound for coarse turns.*
- Region 1 of Theorem 3.5, Case B: $\pi D\min(\rho,r_{\rm in})+\pi Dr_{\rm in}\log^+(\rho/r_{\rm in})\le\pi(1+e^{-1})D\rho$.
- Region 2: $\pi\rho(D+\rho)\log(1+D/\rho)+\pi D\rho\le2\pi D\rho(\log2+\log\frac D\rho)+\pi D\rho$ for $D\ge\rho$.
- Total: $\pi(2+e^{-1}+2\log2)=11.79<12$ and $2\pi<12$. So (5.14) holds with $24D\rho(1+\log\frac D\rho)$.

*Summation over bands.*
- **Coarse turns.** $\rho_{q_{\max}-j}/D_i\le t^j$. $v\mapsto v(1+\log\frac1v)$ is increasing on $(0,1]$. $\sum_jt^j(1+j\log\frac1t)=\frac1{1-t}+\frac{t\log(1/t)}{(1-t)^2}\le2+\frac4e$ for $t\le\frac12$. So $24(2+\frac4e)=83.3<84$.
- **Tiny turns** ($D_i\le\delta_q$). $D_i/\delta_{q_{\min}+j}\le t^j$ and $\log(1+x)\le x$, so at most $4|\Omega_i|$.
- **Turns inside a band.** As in Corollary 5.2.
- **Case $R<2$.** Handled separately and correctly: $\frac\kappa{16}L_0<\frac{\kappa\log2}{16}+2\log2\cdot A_{\rm area}<3+2A_C$.
- $84+4+2\log2<90$, using $A_{\rm area}\le A_C$.

*Consequences* (stated after (5.13)).
- With $X=KA_S+A_C=o(L/\log L)$, one has $A_C=o(L)$. So (5.13) forces $(1+A_{\rm area})(1+KA_S)\gtrsim_\kappa L$.
- If $KA_S=O(\log L)$, then $A_{\rm area}\gtrsim L/\log L$, which contradicts $A_C\ge A_{\rm area}$. Symmetrically for $A_{\rm area}=O(\log L)$.
- With $KA_S=O(1)$, (5.13) gives $A_C\ge c_\kappa L/(1+KA_S)$.

All three bullets are correct. The extension to BV shears in rational directions is again by mollification, with $\eta<\kappa/8$.

*Significance.*
- This sharpens Corollary 5.2. In the model of interleaved $K$-shears (or BV shears in rational directions) and convex isometries, the order still lies between $\sqrt L$ and $L/\log L$.
- But any construction beating $L/\log L$ must balance shear cost and turn area, with $KA_S\cdot A_{\rm area}\gtrsim L$ and both $\omega(\log L)$.
- The construction of `refs/sweeping-parallel-bands.tex` has $A_S\asymp B$ and $A_{\rm area}\asymp J$, with $BJ\gtrsim J\log B\asymp L$, consistent with this.
- New as far as I can tell.

### 42. Remarks at lines 521 and 766: Correct

- **Line 521.** With $A_S=0$, Theorem 3.1 gives $\frac\kappa8\log\frac\kappa{16\varepsilon}\le\widetilde A_C+2M_C\le\frac54\widetilde A_C+2$. The remark states the weaker constant $\frac\kappa{16}$.
- **Line 766.** Interleaving global quarter turns of the torus with slides gives a word equal to (slides in both coordinate directions) $\circ R^m$. The final set is invariant under $R^m$ up to relabelling, and $R^m(A_0)$ is a half-torus. Each slide is a BV shear of total variation $1/n$ in the continuum scaling. So the cost bound $\gtrsim\log n$ of Corollary 3.6(1) (no turns), or of `refs/cooperman-shears.pdf` Theorem 1, gives at least $cn\log n$ slides. The reduction is right.
- **Not new.** The introduction of `refs/cooperman-shears.pdf` (p. 1, around line 48 of its text) says: "Hadžić–Seeger–Smart–Street posed a simplified discrete version of Bressan's conjecture which allows only shears. We solve this simplified version with Theorem 1." Please cite this sentence and do not present the reduction as new.

### 43. Summary (§6, lines 1229–1240)

The table agrees with the verified results, including Theorem 5.8. Its row for Q2, item 1 gives (5.13) with $K=1$, $A_{\rm Lip}=0$ and its consequences. (A first version of this item asked for Theorem 5.8 to be added; it was already there, and the request is withdrawn.)

## Entry 7 — 2026-11-26 14:40 EST (snapshot of `research.md` as of 14:37, 1429 lines: new §5.7 and revisions)

### 44. Revisions checked

- **Lemma 2.1(3)** (line 110). The bad part is now handled for possibly infinitely many cubes: the series converges in $L^2$, and Fatou's lemma gives $\int_{\mathbb C\setminus\Omega^*}|Tg_2|\le\sum_j\int_{\mathbb C\setminus Q_j^*}|Tb_j|$. Correct. This closes a small point I had not raised: whether there are finitely many stopping cubes.
- **Lemma 2.4** (line 209). The Minkowski step is now explicit. Correct.
- **The remark at line 766** now cites Cooperman's own statement; fixed.
- **Theorem 5.8**, first bullet (line 1192). The explicit form $A_C\ge\frac{\kappa^2}{11264(1+KA_S)}\log\frac\kappa{64\varepsilon}-\frac\kappa{32}$ is correct. With $a=KA_S$, the coefficient of $A_C$ in (5.13) is at most $\frac{32}\kappa(3+22a)+90\le\frac{704}\kappa(1+a)$, since $96+45\le704$ for $\kappa<\frac12$. The constant term is at most $22(1+a)$.

### 45. Lemma 5.9a (lines 1243–1292): Correct

- *Identity.* $(v(p)-v(z))\cdot(p-z)=(\omega(|p|)-\omega(|z|))\,p^\perp\cdot(p-z)$, because $(p-z)^\perp\cdot(p-z)=0$. And $p^\perp\cdot(p-z)=\det[z,p]$.
- *Lifts.* The lift is legitimate, since $|p-z+n|>\frac14$ for $n\neq0$.
- *Tonelli.* $dz\,d\varrho=\frac{\varrho_z}{\varrho}d\varrho_z\,dw$, and $w=\varrho e^{i\theta}\in B_{r(z)}(z)\subset D$.
- *Law of cosines.* It gives $r^2\ge s^2+4|z||p|\sin^2\frac\beta2$, hence $|\det[z,p]|^2\le|z||p|(r^2-s^2)$.
- **Region 1a.** $\frac{\varrho_z\sqrt{\varrho_z|p|}}{\varrho^2}\le\frac34\sqrt{21}<3.5$, and $\int\frac{\sqrt{r^2-s^2}}{r^2}ds\le4+4\sqrt3$. Here $r^2-s^2<3|s|d$ for $|s|>d$, and $r>d/2$.
- **Region 1b.** $\frac98$.
- **Region 2.** $\frac14$.
- **Region 3.** $|p|<\varrho$, the bound $\frac1{|s|}+\frac1\varrho$, and the integral $<3\rho/\varrho$.
- *Coverage.* The regions cover $E(\varrho,\theta)\subset(-\rho,\min(\rho,\varrho))$.
- *Cost.* $\varrho|\omega'|\le\sqrt2|D_xv|_F$.
- *Remark.* This is the same estimate as the vortex part of Carbon's Theorem 3.1 (`~/bressan-carbon-rate/research.md`), proved by a different decomposition. Carbon's version charges small-radius shear by $\frac{4\pi(\rho-R)_+}R$, this one by $3\rho/\varrho$.

### 46. Lemma 5.9b (lines 1294–1339): Correct

- *Averaging.* Averaging over $B_{r/2}(m)\subset B_r(\tilde z)\cap B_r(\tilde p)$, with the substitution along rays, gives $\frac2\pi\int_{B_r}\frac{|D\tilde w|}{|y-\tilde z|}$.
- *Hölder.* $\|\,|y|^{-1}\|_{L^{p'}(B_r)}=(\frac{2\pi(p-1)}{p-2})^{1-1/p}r^{1-2/p}$.
- *Constant.* $\frac4\pi(2\pi)^{1-1/p}(4\pi)^{1/p}=8\cdot2^{1/p}$.
- *Weak type.* $|U_\lambda|\le9\|g\|_1/\lambda$ by Vitali. Torus balls have area at most the Euclidean area.
- *Layer cake.* It gives $\frac p{p-1}9^{1/p}|E|^{1-1/p}\|D_xw\|_{L^p}$.
- *Constants.* $8\cdot18^{1/p}(\frac{p-2}{p-1})^{1/p}\frac p{p-2}<8\sqrt{18}\frac p{p-2}<\frac{34p}{p-2}$. The localized form gives $32(4.5)^{1/p}<68$.

### 47. Theorem 5.9 (lines 1341–1365): Correct

- *Splitting.* The derivative of $-\log r$ splits linearly. The $w$-term is $\le|w(p)-w(z)|/r$.
- *Shear term.* Case A gives $11K$.
- *Vortex terms.* (5.16) with $\varrho_0=r_0\ge\rho/2$ gives $\sqrt2(40+6)<66$. Averaging over $c$ uses $|\{c:w\in D_t(c)\}|=\pi\rho^2$.
- *$w$-term.* (5.17)–(5.18) with $E=\mathbb T^2$.
- *Conclusion.* The single-disk argument of Theorem 3.5 concludes, with $\rho=\min(\kappa/32,2r_0)\le\frac1{64}$.

*Scope.* For $W^{1,p}$ the bound needs $p>2$, so as a statement about $W^{1,p}$ fields it is weaker than Crippa–De Lellis ($p>1$). The new point is the superposition of the three kinds of fields in one flow.

### 48. Theorem 5.10 (lines 1367–1416): Correct; one wording issue in the summary

*Per-step bounds.*
- **Coarse vortex** ($r_k\ge\rho$). (5.16) with $\varrho_0=\alpha r_k\ge\alpha\rho$ gives $\sqrt2(40+3/\alpha)<57+4.5/\alpha$.
- **Coarse disk flow** ($r_k\ge\rho$). (5.19) gives $\frac{68p}{p-2}A_{D,p}$.
- **Fine vortex or disk flow** ($r_k<\rho$). The reference set is frozen and $d(f_kz,z)\le2r_k$. Both bounds hold, $\frac{r_k}\delta\operatorname{cost}_k$ (Poincaré along chords) and $|B_{r_k}|\log(1+\frac{2r_k}\delta)$, so their minimum may be used.
- **Convex maps.** As in Theorem 5.8.

*Summation over the bands.*
- Tiny terms: $\sum_j2t^j\le4$ per field.
- Terms inside a band: $1+2R<3R$, so $\log(1+2r_k/\delta_q)<\log3+\log R$. Each field lies in at most one band, and $2\log3<3$.
- Coarse terms carry the factor $Q\le1+32A_{\rm area}/\kappa$.
- The case $R<2$ is fine.
- (5.22): $\frac\kappa{16}L_0\le\frac{4224}\kappa(X+1)^2+4X<\frac{4226}\kappa(X+1)^2$, and $\sqrt{67616}<261$.

*Wording in §6, line 1426.* "Unconditional $\Omega(\sqrt L)$ pure-$L^1$ flow-cost bound" omits that (5.22) bounds $KA_S+A_V+A_{\rm area}$, where $A_{\rm area}=\sum_k|B_{r_k}|$ is the swept area. The area of a vortex is not controlled by its cost: a rotation of tiny amplitude in a disk of radius $r$ costs much less than $r^2$. So the bound is not a bound in terms of flow cost alone. Please write "flow cost plus swept area". By contrast, Carbon's Theorem 2.5 charges circular vortex steps by flow cost alone, at the price of a dependence on the number of steps.

### 49. Summary row for Q1 (line 1422): "independently verified by both referees"

I can confirm only my own check of Theorem 2.5 (Entries 1 and 3). I have not seen a second referee report on it. Please cite `referee.md` (or a second report by name, if one exists) instead of "both referees".

### 50. Non-[PROVED] additions

- §5.3, item 4, is numerical; I did not rerun it.
- §5.4, items 4–6, are heuristic. Item 5, that the static Cooperman bound fails for $W^{1,p}$ with $p\le2$ ("needle tip"), is consistent with Lemma 5.9b needing $p>2$, but I did not check the counterexample.

## Entry 8 — 2026-11-26 16:08 EST (snapshot of `research.md` as of 16:05, 1429 lines)

### 51. Summary rows: fixed

- **Line 1426.** Theorem 5.10 is now described as a bound "in flow cost plus swept area ($KA_S+A_V+A_{\rm area}$)". This closes item 48.
- **Line 1422.** Theorem 2.5 now cites "`referee.md` Entries 1 & 3 and `second-referee-thm25.md`". That file exists in this directory (written 14:13). I read its verdict table. It checks Lemmas 2.1–2.4 and every step of Theorem 2.5 independently, and finds them correct. Before revision it found the same three local fixes as Entry 1 (the smooth time change, the tail at $t'=3/2$, and the non-concave function in the Jensen step). It notes, as I did not, that line 90 of the 13:15 text spoke of finitely many stopping squares where there may be countably many. That point is now fixed (Entry 7, item 44). The citation is accurate, which closes item 49.

No [PROVED] item is open in `research.md` at this snapshot.

## Entry 9 — 2026-11-26 16:49 EST (snapshot of `research.md` as of 16:42, 1777 lines: new §5.8 and §6)

§6 concerns general flows and was checked first.

### 52. Lemma 6.1 (lines 1523–1595): Correct

*Part 1.*
- $\int\Phi_\sigma=\int_0^\infty(1+u)^{-2}du=1$.
- $\nabla\Phi_\sigma=-\frac{4y/\sigma^2}{1+t^2}\Phi_\sigma$, so $|\nabla\Phi_\sigma|\le\frac2\sigma\Phi_\sigma$.
- I recomputed $\Delta\Phi_\sigma=\frac{8(2t^2-1)}{\sigma^2(1+t^2)^2}\Phi_\sigma$. With $s=t^2$, $(2s-1)/(1+s)^2$ ranges over $[-1,\frac13]$, with its maximum at $s=2$.
- The bound $G_{t_0}/\Phi_\sigma\le4re^{-2+1/r}\le16e^{-7/4}<2.79$ holds on $r\in[1,4]$, since $re^{1/r}$ is increasing there.
- $\Phi_\sigma\le(\tilde\sigma/\sigma)^2\Phi_{\tilde\sigma}$.
- Periodization and convolution with positive measures preserve the linear constraints (6.3).

*Part 2.*
- *(a)* Harnack follows from $|\nabla\log W|\le2/\sigma$.
- *(b)* The parabolic minimum principle applies to $e^{8t/\sigma^2}W-P_tW+\epsilon t$, which satisfies $\partial_tv-\Delta v\ge\epsilon$.
- *(c)* Polar coordinates give $\alpha\int_0^\infty2r^2e^{-r^2+\alpha r}dr$ with $\alpha=4\sqrt b/\sigma\le1$. The bound $\frac{3\sqrt\pi}2e^{1/4}+1=4.41<5$ holds.
- *(d)* $u_{s_1}=P_av$ with $v=P_au_{s_2}$ and $a=\frac{s_1^2-s_2^2}2$.
  - The cross term is $\ge\int Wv^2-\frac{15s_1}\sigma\int W$, by self-adjointness and (c), since $\frac{20}{\sqrt2}<15$.
  - $\int Wu_{s_1}^2\le\int(P_aW)v^2\le\int Wv^2+\frac{s_1}\sigma\int W$, by Jensen and (b).
  - Together these give the increment $\frac{32s_1}\sigma\int W$. With $\sum s_j\le2s_0\le\sigma/50$, the total is $<2\int W$.
  - The translation bound uses $|\nabla u_s|<1/s$.

*Novelty.* A weighted form of the energy telescoping in (2.2), with weights that are smooth at scale $\sigma$ in the sense of (6.3). New as far as I can tell.

### 53. Theorem 6.2 (lines 1611–1754): Correct as stated (conditional); one parenthetical remark is unproved

*Step 1.*
- **The weight.** $\widetilde W(s,\cdot)$ is a positive combination of weights satisfying (6.3) at scales $\ge\rho$, so it satisfies (6.3) at scale $\rho$.
- **Its mass.** $\iint\widetilde W\le3+\frac{M_0}{M_1}+\frac{\Sigma}{1+\Sigma}\le5$.
- **Weighted pigeonhole.** Lemma 6.1(2d) at each time $s$, with $s_{k,0}=\rho/100$ and ratio $\ge2$, then integrated over $s$, gives total $\le10$, so some $j^*$ has $\le10/N$.
- **(6.11).** The middle term uses the Harnack shift $e^{|h|/\rho}\le e^{1/100}$. The total is $(\sqrt5+\sqrt{10}+\sqrt{20})/B=9.87/B<10/B$.
- **(6.12).** $\|\nabla G_{R^2}\|_{L^2(\mathbb R^2)}=1/(4\sqrt\pi R^2)$, so $\|\partial_tu_R\|_\infty\le\sqrt2M_1/(2R^2)$ and $\|w-u_R\|_\infty\le M_1\tau_{\rm in}/R^2$.

*Step 2.*
- I checked that the error terms of Theorem 2.5 that are claimed to hold "verbatim" do hold under the new choice of scales:
  - $\tau_{\rm in}=yR^2/(10^6(Q+1)M_1^2B)$ is smaller than $\delta R/(10^6(Q+1)KM_1^2)$, by a factor $yK/(C_{\rm step}B)$. This keeps the bound on $\mathrm I_G$.
  - $\sigma'\le\delta/(10^6(Q+1)KM_1)$ keeps $\mathrm I_{\rm reg}$.
  - $\tau_{k^*+1}\le\tau_{\rm in}$, because $s_{k,N}\le R$. This keeps $\mathrm I_{\rm zero}$.
  - $\delta\le\gamma\sigma/32$ and $\delta\le\sigma/(10R_0)$ follow from $\delta\le\rho/(100B)$ with $\rho=y^2/(10^5(Q+1)M_1)$ and $\frac1{Q+1}<\gamma$. This keeps the core comparisons, $\mathrm I_{\rm r1}$ and $\mathrm I_{\rm r2,err}$.
- At $t'=3/2$, the sum over $q$ is at most $10(Q+1)/B$, which is negligible.

*Step 3 (the key step).*
- Lemma 2.2(2) with the local masses gives $\|\phi_i\|_\infty\le\frac{80}{\gamma^{5/2}\sigma^2}\int_{B_{(R_0+2)\sigma}(x)}|A_{\rm fine}|$.
- $\Phi_{\tilde\sigma}\ge\frac1{25\pi\tilde\sigma^2}$ on distances $<2\tilde\sigma$, and $P_{\sigma'^2}\Phi^{\rm per}_{\tilde\sigma}\le2\Phi^{\rm per}_{\tilde\sigma}$ by Lemma 6.1(2b). Together these turn the local mass into $50\pi\tilde\sigma^2W_{\rm fine}(t',z)$, uniformly for $z\in B_{R_0\sigma}(x)$.
- The rest of the argument is right: the partition $E_i^*$ in place of the cover (no factor $315$), integrating out $(t,x)$ with the heat kernel kept (mass $\le1$), and the constant $2\cdot4000\pi\cdot12=96000\pi$.
- *Errors.* Replacing $w$ by $u_R$, and $u_R(t')$ by $u_R(s)$ inside $W_{\rm fine}$, costs $\le5M_1^2\tau_{\rm in}/R^2<M_1/B$. The main term is $\le M_1\sqrt5\cdot\frac{10}B$, by Cauchy–Schwarz with $W_{\rm raw}\le M_1\widetilde W$.
- *Total.* $\le7.3\cdot10^6M_1(R_0+2)^2/(\gamma^{5/2}B)<0.001$.

The factor $\sigma^{-2}$ of Theorem 2.5 is gone because the bounded piece is now weighted by the local density $W_{\rm fine}$, and the pigeonhole is taken in $L^2(\widetilde W)$ with the same density. This is a genuine improvement of the method.

*Step 4.*
- **Part 1.** Comparing $\tilde\zeta_q$ with $\hat\zeta_q$ uses $\partial_sp_s=\partial_t^2p_s$, with $\|\partial_t^3p_s\|_1\approx0.98s^{-3/2}$ and $\|\Delta G_s\|_1\le2/s$. The fractions are $\le y/(10^{14}(Q+1)^2M_1^2)$, since $\tau_{\rm in},\sigma'<\rho/100$. *Slip:* $\iint(1+|\bar b|)\le2+2\sqrt2M_1$, which exceeds $3M_1$ for $M_1<12$. It is harmless, because the contribution is $<10^{-10}$ with any constant.
- **Part 2.** I verified $K_\sigma(h)=\frac{1}{2\pi|h|}e^{-|h|^2/(4\sigma^2)}$ by the substitution $u=|h|^2/(4\sigma^2s^2)$.
  - Near part: $\int_{|h|\le r}K_\sigma\le r$.
  - Far part: $e^{-x}(1+4x)^2\le4$ gives $K_\sigma\le2\sqrt B\sigma\Phi_\sigma\le2\sqrt B\sigma(R_0+2)^2\Phi_{\tilde\sigma}$, with $|D_x\bar b(t')|*\Phi_{\tilde\sigma}\le W_{\rm fine}$.
  - Both parts are $\le10^{-4}$ when $B\ge10^{12}(Q+1)^2(R_0+2)^4M_1^2$.
- **Part 3.** Removing the time mollification gives the stated three errors, plus a Gaussian tail. All are negligible with this $\tau_{\rm in}$.
- **Part 4.**
  - $\sum_q\|\nabla_z\widehat H_q\|_{L^1}\le(Q+1)(\frac1{\tau\sigma}+\frac{M_1}\sigma+\frac{3M_1}{\sigma^2})$, using $\|b_\sigma\|_{L^1([-1/2,3/2]\times\mathbb T^2)}\le\frac34\sqrt2M_1$, because $b$ is supported in $[\frac18,\frac78]$. The smoothing error is $\le5\sqrt\pi\cdot10^{-5}$.
  - $p_{\rho^2}\le3\Phi_\rho$.
  - Cauchy–Schwarz with weights $a_q=|\widehat H_q|*\Phi_\rho$: $\sum_q\iint a_q=\Sigma_{\rm sw}$ and $\sum_qa_q=W_{\rm sw}\le(1+\Sigma)\widetilde W$. This gives $60(1+\Sigma)/B\le6\cdot10^{-5}$, since $B\ge10^6(1+\Sigma_{\rm sw}(\tau_{k^*},\sigma_{k^*}))$.

*Step 5.*
- $\log_2(1/s_{k,0})\le2W_k+\log_2(10^{18}M_1^3)$, and $W_{k+1}=W_k+2\log_2(1/s_{k,N_k})+\log_2(10^6(Q+1)M_1^2B_k)\le5W_k+3B_k^2\log_2(B_kC_{\rm step})$.
- The bounds on $B_k$ check: $1.44\cdot10^{38}M_1^8+2.4\cdot10^{38}M_1^7\le10^{39}M_1^8$.
- **Claim 1.** $W_J\le5^J(W_0+R_{\rm rec})$, and $\log_2\log_2\frac1{32\varepsilon}\le J\log_25+2+3\log_2(10^{60}M_1^{12}(1+\Lambda))$, which is within (6.10).
- **Claim 2.** $B_k\le A_2W_k^q$ gives $W_{k+1}\le A_3W_k^{2q+1}$, and three logarithms give $J\gtrsim\log\log L$.
- The scales (6.8) depend on $b$ through $\Sigma_{\rm sw}(\tau_k,\sigma_k)$. This is legitimate: the sequence is fixed before the pigeonhole over $k$, and it is decreasing in both variables.

*Unproved remark (line 1609).* "$\Sigma_{\rm sw}(\tau,\sigma)$ … equals $O(M)$ independently of $(\tau,\sigma)$ for $M$-phase flows whose shear direction switches $M$ times in $t$" is stated without proof. It is not true in this generality.
- For a single-direction shear $e\,G(t,k\cdot x)$, the transport part $b_\sigma\cdot\nabla_z\hat\zeta_q$ does vanish, since $\zeta_q$ depends on $x$ only through $k\cdot x$.
- But $\partial_s\hat\zeta_q$ need not be small inside a phase. The zero set $S_{\rm zero}=\{\bar A=0\}$ and the sign class can move in time, for example when $G(t,\cdot)=a(t)G_0$ with $a$ changing sign, or when the support of $\partial_sG$ moves. Then $\int|\partial_s\hat\zeta_q|$ is not controlled by the number of phases alone.

Please either prove the remark under stated hypotheses (for instance, $\bar A_{\tau,\sigma}\ne0$ and of constant direction class on each phase), or mark it [HEURISTIC].

*Scope and significance.*
- Theorem 6.2 is conditional. It gives $(\log L)^{1/48}$, or $(\log\log L)^{1/48}$, for flows whose switching flux is polynomial, or polylogarithmic, uniformly in the scales.
- No class of mixing flows is shown to satisfy that hypothesis, other than (after the fix above, perhaps) phase-wise single-direction shears. For those, Cooperman's theorem already gives order $L$.
- So the unconditional bound for general flows is still Theorem 2.5, in $\log^*$.
- The diagnostic statement at line 1510, that $\Sigma_{\rm sw}$ is the sole remaining source of the tower in this framework, is correct for the proof as written: the term from the bounded part of the rank-two region no longer forces the factor $\sigma^{-2}$.

### 54. Theorem 5.11 (lines 1429–1502): Correct

- *The function $\Phi$.* $f'(x)=\log(1+1/x)$ and $f''(x)=-1/(x(x+1))$. So $\Phi$ is jointly concave and $1$-homogeneous, hence superadditive. Also $\Phi(a,b)\le a(1+\log(1+b/a))$ and $\Phi(a,b)\le b(1+\log(1+a/b))$.
- *The initial segment $a=0$.* Before the first turn that moves $u$ or $v$, both points move only along $e_q$, so $s_0=k\cdot u_0$ stays fixed.
  - $\Delta_0\le\mu_{\rm all}(B_{\delta_0}(s_0))/|k|\le2\delta_0M_{\mathbb T}\mu_{\rm all}(s_0)/|k|$, with $\delta_0\le|k|d_\varepsilon$ and $\delta_0\le\frac12$.
  - So the ratio is $\le1+2M_{\mathbb T}\mu_{\rm all}(s_0)$, a function of $u$ alone.
  - Vitali on the circle, with dilations of measure $\le6r$, gives the weak bound $3A_S/\lambda$. The layer cake gives exactly $\Phi(1,6A_S)$.
- *Post-turn segments.* Each $a\ge1$ starts at a visit of $u$ or $v$ to a turn, so it is charged to a segment with $r\ge1$. The checkpoint argument of Step 5 restricts to $\mathcal P^+$, of measure $A_{\rm area}$. The layer cake gives $\Phi(A_{\rm area},4B_S)$.
- *Phases.* Telescoping and superadditivity give (5.23).
- *(5.24).* $4(2+4K_\varepsilon)<28L$ for $L>4.9$. Then $(A+1)$-homogeneity, with $\Phi(1,x)\le1+\log(1+x)$ and $\Phi(m,6)\le6+6\log(1+m/6)$, gives $9+2\log(1+28L)+6\log(1+m/6)$.
- *(5.25) and the "must place…" consequence.* Correct for each fixed $K$, taking $\theta=L^{-K}$.
- *The remark* about smooth single-direction shears is right: the time-one map is a single shear with $\operatorname{TV}\le\int\operatorname{TV}(G(t))dt$.

*Significance.* For shears in one rational direction per phase (any number of shears inside a phase) together with convex maps, the bound $c\,L/\log L$ now holds for up to $L^K$ direction switches, and $cL^\alpha$ for up to $e^{L^{1-\alpha}}$. This improves Corollary 3.4, which lost $+m$. The device (the first segment of each point controlled by the centered maximal function of the total shear measure) is simple and, as far as I can tell, new.

*Summary row (§7, row Q2 item 1).* It still lists "$m=\omega(L/\log L)$" as a requirement for beating $L/\log L$. After Theorem 5.11 the requirement is $m=L^{\omega(1)}$, in the sharper form (5.25). Please update the row.

### 55. §6.3 [NUMERICAL]

Not rerun.

## Entry 10 — 2026-11-26 17:22 EST (snapshot of `research.md` as of 17:10, 1847 lines)

New:
- Proposition 5.12 (lines 1502–1524).
- Theorem 6.2, revised to admissible partitions and the minimal switching flux $\Sigma^*_{\rm sw}$ (definitions at lines 1626–1643, theorem at lines 1645–1795).
- Corollary 6.3 (lines 1797–1815).
- §6.4 [HEURISTIC] and the §7 summary.

No unconditional lower bound for general flows beyond Theorem 2.5 is claimed.

### 56. Proposition 5.12 (lines 1502–1524): Correct

- $G^{-1}$ is the time-one map of $-b(1-t,\cdot)$. At each time this is again a constant plus at most $K$ shears, with the same cost. The push-forward $\tilde\pi=(G\times G)_*\pi$ has first marginal $G_*\pi_1\le\mathrm{Leb}$.
- So Theorem 3.5 (3.1), with $\mathcal C=\emptyset$, applied to $G^{-1}$ and $\tilde\pi$ reads $\iint_{\{d(Gu,Gv)\ge2\rho\}}\log^+\frac\rho{d(u,v)}\,d\pi\le\frac32+11KA_S$.
- With $\rho=\frac12\varepsilon e^t\in(\varepsilon,\frac14]$ and $d(u,v)\le\varepsilon$ on the support, this gives $(t-\log2)\,\pi(X\ge t)\le C_S$, where $X=\log(d_\varepsilon(Gu,Gv)/\varepsilon)$.
- Layer cake: $X\le\log\frac1{\sqrt2\varepsilon}$, and the two unit-bound pieces have total length $\frac32\log2<2$. Also $\int_0^L\min(1,C_S/u)\,du=C_S(1+\log^+(L/C_S))$, and $\log^+(L/C_S)\le\log(1+L)$ because $C_S\ge\frac32$.
- *Remark on scope.* This is an immediate consequence of Theorem 3.5, by Chebyshev's inequality and a layer-cake integration. The independence of the number of direction switches is inherited from Theorem 3.5, which never involved $m$. The factor $\log(1+L)$ means it gives no lower bound beyond Theorem 3.5 itself.

### 57. Theorem 6.2, revised (lines 1626–1795): Correct (conditional); my request in item 53 is resolved

*The new definitions (6.7a), (6.7).*
- A partition of unity $\zeta$ is admissible if its misaligned gradient mass $\mathcal E(\zeta;\tau,\sigma)$ is at most $10^{-6}/K$. Misaligned mass means rank-one points carried by $\zeta_0$, rank-two points carried by some $\zeta_q$ with $q\ge1$, and rank-one points carried by $\zeta_q$ whose direction is farther than $6\gamma+2\pi/Q$ from $\pm a_q\otimes n_q$.
- $\Sigma^*_{\rm sw}$ is the infimum of the switching flux over admissible $\zeta$.
- The canonical partition of Theorem 2.5 Step 4 (lines 333–337) assigns each rank-one point to the least $q$ attaining the minimum, which is $\le6\gamma+2\pi/Q$ by Lemma 2.3. So $\mathcal E(\zeta^{\rm can})=0$, and admissible partitions exist.
- $\Sigma(\zeta^{\rm can})<\infty$, because $\hat\zeta_q$ is smooth. So a $\zeta$ with $\Sigma(\zeta)\le\Sigma^*_{\rm sw}+1$ exists, as used at line 1674.

*Changes in the proof.*
- **Weight and pigeonhole (Step 1).** Unchanged, with $\Sigma(\zeta)$ in place of $\Sigma_{\rm sw}$. $B_k$ now contains $10^6(2+\Sigma^*_{\rm sw})\ge10^6(1+\Sigma(\zeta))$, so Step 4 Part 4 still gives $60(1+\Sigma(\zeta))/B\le6\cdot10^{-5}$.
- **The aligned rank-one term $\mathrm I_{\rm r1}$.**
  - In Theorem 2.5 (lines 435–437) the bound is pointwise in $(t,x)$ for each $q$ with $|U-\iota a_q\otimes n_q|_F\le6\gamma+2\pi/Q$, and it enters linearly in $\zeta_q(t,x)$.
  - A general $\zeta$ with $\sum_{q\ge1}\zeta_q\le1$ on the aligned set therefore gives the same bound: $8[3M_1/K+12K(6\gamma+2\pi/Q)M_1+\dots]\approx0.0036<0.006$ with the constants of lines 261–267.
- **The new term $\mathrm I_{\rm zero}+\mathrm I_{\rm mis}$ (lines 1720–1725).**
  - On $S_{\rm zero}$, and on the misaligned sets, the integrand is controlled by $|A_{\rm fine}|*\Psi$. Every mollifier has $\int|y||\nabla\phi^{(q)}|\le12K$ and shift bound $4$, which gives the factor $96K$ uniformly in $q$. Since $\sum_q\zeta_q\equiv1$, the sum over $q$ costs nothing more.
  - $|A_{\rm fine}|*\Psi-|\bar A|\ge0$ pointwise, because $\bar A=A_{\rm fine}*\Psi$. Its integral is $\mathcal M(\tau_{\rm in},\sigma')-\mathcal M(\tau,\sigma)\le M_1/J$. On the misaligned sets, $|\bar A|$ integrates to $\le\mathcal E(\zeta)$.
  - Hence the total is $\le96KM_1/J+96\cdot10^{-6}<0.0002$, with $K=\lceil10^4M_1\rceil$ and $J=\lceil10^{280}M_1^{48}\rceil$. The final total $<0.014$ checks.
- **Step 4 Part 1 (line 1763).** The slip noted in item 53 is fixed. The final bound $\iint(1+|\bar b|)<3M_1$ is true. The intermediate step $\int_{1/8}^{7/8}\|b(s)\|_{L^2}\,ds\le\sqrt2M_1$ follows from your Lemma 2.4 (line 199, $\|b\|_{L^2}\le\sqrt2\|D_xb\|_{L^1}$ for mean-zero $b$), which gives $\frac34\sqrt2M_1$. *(Corrected 17:52: I first wrote that this step relied on an unstated Sobolev constant; that was wrong, the constant is your Lemma 2.4.)* Another route: for mean-zero $b$, $\|b(s)\|_{L^1}\le\frac12\|D_xb(s)\|_{L^1}$. This follows from the one-dimensional bound $\int_{\mathbb T}|f|\le\frac14\operatorname{TV}(f)$ for mean-zero $f$, applied in each variable. It gives $\iint(1+|\bar b|)\le2+\frac38M_1$. Either way the contribution is $<10^{-10}$.
- **Claim 1 (line 1794).**
  - The new hypothesis $\log_2(1/\tau_0)\le3\bar B^2$ gives $W_0\le R_{\rm rec}$, so $W_J\le5^J\cdot2R_{\rm rec}\le5^J\cdot6(\bar BC_{\rm step})^3$, and the constant $3$ in place of $2$ is absorbed.
  - The hypothesis on $\Sigma^*_{\rm sw}$ now covers $\tau\le\tau_0$ and $\sigma\le\sigma_0$. These are exactly the scales the sequence (6.8) visits, since both coordinates decrease.
  - Starting at $\tau_0<\sigma_0$ does not affect the pigeonhole of Step 3: $\mathcal M$ is monotone, so the telescoping sum is $\le M_1$ from any start.

*The parenthetical remark that I flagged in item 53* (former line 1609, "$\Sigma_{\rm sw}=O(M)$ for $M$-phase flows") has been deleted and replaced by Corollary 6.3, which proves a correct version with explicit hypotheses. Resolved.

### 58. Corollary 6.3 (lines 1797–1815): Correct (conditional)

*The partition.*
- $\zeta_q(t)=\sum_{r:q_r=q}\mathbf 1_{\tilde I_r}(t)$ does not depend on $x$, so the transport term vanishes.
- Time mollification does not increase total variation. At each of the $M-1$ transition points at most two of the $\zeta_q$ jump, by $1$ each. So $\Sigma(\zeta)\le2(M-1)$.

*Admissibility on a shear phase.*
- $\mathbf 1_{\tilde I_r}D_xb=\mathbf 1_{\tilde I_r}g_r\,e_r\otimes n_r$, so its mollification is $\lambda\,e_r\otimes n_r$.
- Then $|U-\operatorname{sgn}(\lambda)e_r\otimes n_r|_F\le\big||\lambda|-|\bar A|_F\big|/|\bar A|_F+|\bar A^{\rm out}|_F/|\bar A|_F\le2|\bar A^{\rm out}|_F/|\bar A|_F$.
- The map $\theta\mapsto e_\theta\otimes e_\theta^\perp$ has derivative of Frobenius norm $\sqrt2$, and it is unchanged under $e\mapsto-e$. Here $\theta_q=\pi q/Q$ and $n_q=a_q^\perp$ (Lemma 2.3, line 190). So the nearest $q$ gives $|e_r\otimes n_r-a_q\otimes n_q|_F\le\sqrt2\cdot\frac\pi{2Q}<\frac\pi Q$, as claimed.
- For all $2\times2$ matrices, $\det U-\det V=\frac12\langle U-V,\operatorname{cof}(U+V)\rangle$. So $|\det U|\le|U-\iota e_r\otimes n_r|_F$, which is better than the stated $\sqrt2$.
- At misaligned points this gives $|\bar A|_F\le\frac4\gamma|\bar A^{\rm out}|_F$, in both cases. In the second case the margin is $>3\gamma+\frac\pi{2Q}$.
- $\iint_{\tilde I_r\times\mathbb T^2}|\bar A^{\rm out}|\le M_1\cdot2\int_0^\infty u\,p_{\tau^2}(u)\,du=2M_1\tau/\sqrt\pi$, using the heat-kernel convention $p_s(u)=(4\pi s)^{-1/2}e^{-u^2/4s}$.
- With $\tau\le\tau_0^*\le\gamma/(10^7MKM_1)$: $\frac{8M_1\tau}{\gamma\sqrt\pi}\le\frac{4.52\cdot10^{-7}}{MK}<\frac{10^{-6}}{2MK}$.

*Admissibility on a rank-two phase.* It is the hypothesis itself, since $S_{\rm r1}=\{\bar A\ne0,\ |\det U|<\gamma\}$ (line 335).

*Total.* Summing over the $M$ phases gives $\mathcal E\le\frac{10^{-6}}{2K}\le\frac{10^{-6}}K$. With $\gamma=1/(10^6KM_1)$, $\log_2(1/\tau_0^*)\le\log_2(10^{13}MK^2M_1^2)\le\log_2(10^{22}MM_1^4)$, far below $3\bar B^2$. So Theorem 6.2(1) applies with $\Lambda=2M$.

*Scope.*
1. **Shear phases alone add nothing new.**
   - A fixed-direction phase with $D_xb=g\,e\otimes n$ has $\partial_eb=0$. For an irrational direction $e$ this forces $b(t,\cdot)$ to be constant, so the shear phases are rational shears in effect.
   - For those, Theorems 3.3 and 5.11 already give order $L/\log L$ whenever $M\le L^K$. Under the hypothesis $M\le C_0M_1^p$ with cost $\lesssim(\log L)^{1/48}$, this holds.
   - The new content is therefore the rank-two phases.
2. **What the rank-two hypothesis demands.**
   - At each time, $\int_{\mathbb T^2}\det\bar A(t,x)\,dx=0$, because $\bar A$ is the gradient of a periodic field and the determinant is a null Lagrangian. So every nonzero rank-two phase has both elliptic points ($\det>0$) and hyperbolic points ($\det<0$).
   - The hypothesis asks that the transition set $\{|\det U|<\gamma\}$ carry gradient mass $\le10^{-6}/(2MK)$, with $K\approx10^4M_1$, at every scale $\tau\le\tau_0^*$, $\sigma\le\sigma_0$.
   - For a steady cellular flow this set is a band of relative width of order $\gamma$, so the hypothesis appears satisfiable for $M=1$. The class is not obviously empty.
   - But no mixing flow with a rank-two phase satisfying the hypothesis is exhibited. The smooth turn flows of the construction have cut-off layers in which the rank-one part $\chi'(H)J\nabla H\otimes\nabla H$ dominates, and I have not checked whether they satisfy it.
   - An example, or a remark that the class contains mixing flows of small cost, would make the corollary more meaningful.
3. The bound is $(\log L)^{1/48}$. Within the class it improves on Theorem 2.5's $(\log^*)^{1/48}$. As far as I can tell, it is the first bound better than $\log^*$ for a class of flows that are neither compositions of shears and convex maps nor vortices. New, but conditional on the structural hypotheses.

### 59. §6.4 [HEURISTIC] and §7 summary

- §6.4 is labelled heuristic. I did not check the adversary constructions in item 1. Item 2 reports numerics consistent with Proposition 5.12.
- §7, row Q2 item 1, now states the requirement $m=L^{\omega(1)}$, in the form (5.25). This resolves my request in item 54 (the paragraph headed "Summary row").
- Row Q1 correctly says that Theorem 6.2 was upgraded after my Entry 9, and that the unconditional bound is still Theorem 2.5.

## Entry 11 — 2026-11-26 18:03 EST (snapshot of `research.md` as of 17:59, 1979 lines)

New: §7 (lines 1836–1966), with Propositions 7.1 and 7.2 [PROVED], §7.1 [HEURISTIC] and §7.4 [NUMERICAL]. The summary is now §8. No new lower bound for general flows is claimed. §7.1 chooses to aim at decay of Carbon's tail $\eta^*_{\rm conc}$ (Carbon Theorem 8.1).

### 60. Proposition 7.1 (lines 1865–1919): Correct

*Part 1.*
- The cutoff $\phi_t=\phi_0\circ\widetilde Y_t^{-1}$ is transported by the affine field $\tilde b$, so $\frac d{dt}\phi_t(\widehat X_tu)=(b-\tilde b)\cdot\nabla\phi_t$.
- On $B_\rho(\hat u_0)$, the indicator of escape is $\le\phi_0-\phi_1\circ\widehat X_1$.
- Area preservation, then dropping the indicator of $\widehat X_t(B_\rho)$, gives the bound.
- $\nabla\phi_t=M^{-T}(\nabla\phi_0)\circ\widetilde Y_t^{-1}$ produces $M^{-1}(b-\tilde b)$. With $|\nabla\phi_0|\le(1+\epsilon)/\rho$ and $\det M=1$, this gives (7.1).

*Part 2.*
- $\operatorname{tr}A=0$ gives $\det M=1$. $A$ is bounded by $\|D_xb\|_\infty$ whatever $M$ is, so the solution exists on all of $[0,1]$.
- The disk Poincaré inequality $\fint_{B_R}|g|\le4R\fint_{B_R}|Dg|_F$ for mean-zero $g$: substitute $z=w+s(y-w)$ in $y$ for $s\ge\frac12$ and in $w$ for $s\le\frac12$. Then $\int_0^1\min(s^{-2},(1-s)^{-2})\,ds=2$.
- The self-consistent $\dot{\bar\gamma}$ makes $g$ mean-zero, and $Dg=M^{-1}(D_xb-A)M$. So the constant is $\frac{|B_{2\rho}|}{\rho|B_\rho|}\cdot4\cdot2\rho=32$.

*Part 3.*
- With $M\equiv I$ and $\bar\gamma$ the flow of the averaged field $b_{2\rho}$, which is divergence-free, Part 2's argument gives (7.3a).
- Integrating over $u_0$ (change of variables by $Y_t^{(2\rho)}$, then Fubini) gives $32\operatorname{cost}(b)$.
- The last claim: on $\frac78$ of $B_\rho(\hat u_0)$, $|D-(Y_1(\hat u_0)-\hat u_0)|\le2\rho+\rho$.

*Comparison.* The final consequence, $|\{\mathcal R_{\rm conc}>3\rho\}|\le256\operatorname{cost}$ at each single radius, is a weaker form of Carbon's Theorem 8.1(2), $|\{\mathcal R_{\rm conc}>\rho\}|\le128\operatorname{cost}$. That bound is proved by a different argument and checked in `~/bressan-carbon-rate/referee.md` item 35. What is new is the bound (7.3a), stated point by point in $u_0$ along the averaged flow, with the affine version (7.2). This is in the spirit of the approximate-flow cylinders of Bianchini and Bonicatto; the explicit form is new as far as I can tell.

### 61. Proposition 7.2 (lines 1925–1953): Correct

- $b$ is the horizontal shear $f(x_2)$ on $[0,\frac12]$ followed by the vertical shear $g(x_1)$ on $[\frac12,1]$. So $\widehat X_1(u)=(u_1+f(u_2),\,u_2+g(u_1+f(u_2)))$, and $\operatorname{cost}=8\rho+\frac12\le1$.
- On $A_+$: $f=4\rho$ and $u_1+4\rho\in[3\rho,5\rho]\subset[\frac52\rho,\frac12]$, so $g=\frac14$. On $A_-$: $f=0$ and $u_1\in[-\rho,\rho]$, so $g=0$. The separation is $\ge\frac14+2\rho^2$.
- $|S|\le4\rho^3\le\frac{4\rho}\pi|B_*|<0.08|B_*|$.
- $g_{\rm Lag}$ vanishes on $A_\pm$. On $S$ its integral is $\le2\rho\cdot4\rho+4\rho^3\cdot\frac1{2\rho}=10\rho^2$, so $\fint_{B_*}g_{\rm Lag}\le10/\pi$.
- The conclusion is correctly limited: (8.4)–(8.5) of Carbon's Theorem 8.1(3), in one disk, are compatible with an arbitrarily large $\Lambda$ at Lagrangian budget $O(1)$ and unit cost. This makes rigorous the cutting mechanism of Carbon's heuristic §8.2.
- The closing remark about a moving dipole is not proved, but it is labelled as a remark.

### 62. §7.1 [HEURISTIC], §7.4 [NUMERICAL], §8

*§7.1.*
- The list of consequences of a decay $\eta^*_{\rm conc}\le\omega$ follows correctly from Carbon's (8.2) and Proposition 1.3.
- Carbon's Theorem 9.2 (`~/bressan-carbon-rate/research.md`, lines 1104–1129; checked as Correct in `~/bressan-carbon-rate/referee.md` item 38) now proves $\eta^*_{\rm conc}(\Lambda)\ge c_0\frac{\log\log\Lambda}{\log\Lambda}$. So this route can give at most $M\gtrsim L/(\log L)^2$, as your last bullet anticipates.
- Carbon's Theorem 9.1 proves $\eta^*\equiv1$. So the inequality $\eta^*_{\rm conc}(\Lambda)\le\eta^*(\Lambda/8)$ quoted in §7.1 is true but empty.
- I did not check the claims about the two adversaries in §7.1, which are heuristic.

*§7.4.*
- I recompiled and reran `scripts/test_lagrangian_untangling.c` (in my scratchpad, $36$ s). Items 1–5 reproduce:
  - $\Lambda|E^{\rm conc}_\Lambda|\le3.16$;
  - $\max\mathcal M_{\rm conc}\in[5.85,6.16]$;
  - pointwise ratios $0.0141,0.0162,0.0174$;
  - ratios $0.680,0.624$;
  - the dipole costs $3.986\rho$ with separations $0.526,0.513,0.5065$.
- In item 3 the script measures an escape averaged over radii $r\in[\rho,2\rho]$ (code lines 349–374), not the left side of (7.3a). That average is larger: every point of $B_\rho(\hat u_0)$ that ends outside $B_{2\rho}(Y_1)$ contributes $1$ to it. So the test confirms (7.3a) a fortiori. This is why the printed `avg_esc` values exceed $1$. Please say so in §7.4.

*§8.* Unchanged except the heading and numbering.

### 63. Note on Corollary 6.3 (item 58, scope 2)

Carbon's Theorem 9.3(2b) (checked as Correct in `~/bressan-carbon-rate/referee.md` item 39) shows something about the rounded-square turns $w_p$ of `refs/sweeping-parallel-bands.tex`. Their total gradient mass stays bounded, while the $L^1$ mass of the smaller singular value is $O(\log p/p)$. Since $|\det U|\le|\lambda_2|/|\lambda_1|$, the gradient mass on $\{|\det U|\ge\gamma\}$ is at most $\frac{\sqrt2}\gamma\int|\lambda_2|=O(\frac{\log p}{\gamma p})$. So when $p\gg1/\gamma$, at least for the unmollified field and hence at small mollification scales, almost all of their gradient mass sits where $|\det U|<\gamma$. Such turn phases do not satisfy the rank-two hypothesis of Corollary 6.3. This settles the question I left open in item 58 for those turns.

## Entry 12 — 2026-11-26 18:27 EST (snapshot of `research.md` as of 18:23, 2112 lines)

New: Theorem 7.3 (lines 1977–2013) and Theorem 7.4 (lines 2019–2079) [PROVED], §7.7 [NUMERICAL], §7.8 [HEURISTIC]. Revised: lines 1846 and 1962. No new unconditional lower bound for general flows is claimed. Theorem 7.3 is a new conditional reduction.

### 64. Lines 1846 and 1962: fixed

- Line 1846 now records Carbon's Theorems 9.1–9.2 and drops the empty comparison with $\eta^*$.
- Line 1962 now explains that the script measures the escape averaged over radii, which dominates the left side of (7.3a).

This closes my requests in item 62.

### 65. Theorem 7.3 (lines 1977–2013): Correct (conditional reduction)

*The slabs.* The time-reversed flow is split into $N=\lceil M\rceil$ slabs $F_m$ of cost $\le1$ each. Each $F_m$ is the time-one map of a unit-cost flow, so the definition (7.5) of $\omega_*$ applies to it.

*The exceptional sets.*
- For $|h|\le2r_{m-1}\le\frac1{32}$, a jump $>2Rr_{m-1}$ implies a jump $>R|h|$.
- Averaging over $h\in B_{2r_{m-1}}(0)$ and applying Fubini gives the mean fraction $\le\omega_*(R)$. Markov's inequality at level $\frac18$ then gives $|E_m|\le8\omega_*(R)\le\frac1{25N}$, so $|G^c|\le0.04$.

*The induction.*
- $B_{2r}(\hat x)\cap B_{2r}(\hat y)\supset B_{3r/2}(w)$, which has area $\frac9{16}|B_{2r}|$, larger than the two exceptional parts of $\frac18$ each.
- So a common point $z$ gives $|\widehat F_m(\hat x)-\widehat F_m(\hat y)|\le4Rr_{m-1}=r_m$.

*The conclusion.*
- $r_N\le\frac1{16}$, and $|A_1^{\rm int}|=\frac38$.
- For $p\in S$, $\overline{B_\varepsilon(p)}\cap X_1(A_1^c)\subset G^c$. Fubini then gives a disk with fraction $\le0.04/0.335<\frac14$ in $X_1(A_1^c)$, which contradicts $\frac14$-mixing.

*The rates.* Choosing $R$ as a function of $N$ so that $\omega_*(R)\le\frac1{200N}$ gives Claims 1–4. For example, in Claim 4, $R=e^{2A\log A}$ with $A=400CN$ gives $N^2\log N\gtrsim L$.

*Scope.*
- The reduction requires $\omega_*(R)\le\frac1{200N}$ at a single threshold. It therefore has the loss of a single-threshold argument, like Carbon's Theorem 7.2(1), not the layer-cake form. Even the decay $\frac{\log\log R}{\log R}$ gives only $\sqrt{L/\log L}$ (Claim 4), as you state.
- I do not know whether $\omega_*$ obeys a lower bound like Carbon's Theorem 9.2 for $\eta^*_{\rm conc}$. That proof follows pairs whose separation vector changes from slab to slab, while $\omega_*$ fixes one shift vector per flow.
- New as far as I can tell.

### 66. Theorem 7.4 (lines 2019–2079): Correct (one wording point)

*Part 1.*
- $D-\bar b=\int_0^1(b(t,X_t\cdot)-b(t,\cdot))\,dt$.
- For $c>1$: $2\sqrt2c<3c^{3/2}$, using Lemma 2.4.
- For $c\le1$, with $\sigma=\sqrt c$:
  - $\int|y|G_{\sigma^2}=\sqrt\pi\sigma$.
  - $\|p_{\sigma^2}\|_{L^2(\mathbb T^2)}=\sum_ne^{-8\pi^2\sigma^2n^2}\le1+(8\pi)^{-1/2}\sigma^{-1}\le1.2\sigma^{-1}$. The two-dimensional sum is the square of the one-dimensional sum.
  - The periodic maximal function satisfies $\|M_{\rm per}f\|_2\le\sqrt{72}\cdot5\|f\|_2=30\sqrt2\|f\|_2$.
  - Pointwise: the substitution $\zeta=\hat x+\theta(z-\hat x)$ gives $\frac9{8\pi}\int_{B_{3r/2}}|Dw|/|\zeta-\hat x|$, and the dyadic sum gives $6\pi rM_{\rm per}$, so $\frac{27}4<7$. This needs $\frac32r\le2$, true since $r\le\frac1{\sqrt2}$.
  - With $r\le|\Delta_t(u)|$, Cauchy–Schwarz, and area preservation for the term at $X_t(u)$: $14\cdot\sqrt2c\cdot30\sqrt2\cdot1.2/\sigma=1008c/\sigma$. Adding $4\sigma$ gives $1012\sqrt c$ per unit of $a(t)$.

*Part 2.* The rescaled steady vortex $\lambda rB_0(x/r)$ has cost $\lambda r^2C_1=c$ and $\|D-\bar b\|_1=r^3C_2$, with $C_2>0$ because a rotation differs from its linearization. So the exponent $\frac32$ is sharp.

*Part 3.*
- $\int|D(\cdot+h)-D|\le c|h|+2024c^{3/2}\le2025c|h|$ for $|h|\ge\sqrt c$. Markov gives (7.8). For $R\ge2$, $R-1\ge R/2$.
- *Wording:* "Shifting $b(t,x)$ by $-\int b$ leaves … $D(\hat u+h)-D(\hat u)$ unchanged" (line 2069) holds for the moving frame $\tilde b(t,x)=b(t,x+V(t))-m(t)$, where $m(t)=\int b(t)$ and $V(t)=\int_0^tm$. Then $\widetilde X_t=X_t-V(t)$, and $D$ changes by the constant $V(1)$. It does not hold for $b-m(t)$ itself, whose flow is different. Please say so.
- *Scope:* the coarse regime $|h|\ge\sqrt{\operatorname{cost}}$ is empty for flows of cost about $1$, since $|h|\le\frac18$ in (7.5). So (7.8) does not bear on $\omega_*(R)$ at unit cost unless the reduction uses slabs of cost $\le|h|^2$. "Completely solves the coarse-shift regime of $\omega_*(R)$" (line 2017) should say that it concerns flows of cost $\le|h|^2$.

*Part 4.* Immediate: $D_y\tilde b^{(\hat u_0)}=D_xb(t,\widehat X_t(\hat u_0)+sy)$, area preservation of $u_0\mapsto X_t(u_0)+sy$, and $\int_{B_M}|y|=\frac{2\pi}3M^3$.

*Novelty.* The $c^{3/2}$ linearization in $L^1$, with the sharp exponent, is new as far as I can tell. Part 4 is an elementary identity.

### 67. §7.7 [NUMERICAL] and §7.8 [HEURISTIC]

- I recompiled and reran `scripts/test_single_shift_and_lin.c` (in my scratchpad, under $1$ s). Every number in §7.7 reproduces: $2.5916$, separations $>0.2501$ with $\Lambda=375.1$, the constant ratio $0.02481$, and $\le7.07\cdot10^{-6}$.
- The script still compares with the older constant $724$, not $1012$. This only makes the check easier to pass; please update it.
- §7.8 is labelled heuristic. I did not check it.

## Entry 13 — 2026-11-26 18:35 EST (snapshot of `research.md` as of 18:34, 2112 lines)

Only fixes in response to Entry 12.

### 68. Theorem 7.4 (lines 2017, 2069): fixed

- Line 2069 now passes to the moving frame $\tilde b(t,x)=b(t,x+V(t))-m(t)$, with $\widetilde X_t=\widehat X_t-V(t)$, so $D(\hat u+h)-D(\hat u)$ is unchanged. Correct.
- Line 2017 now restricts the coarse-shift statement to flows of cost $c\le|h|^2$.
- This closes item 66. The script `scripts/test_single_shift_and_lin.c` now uses $1012$ in its printed checks; only one comment (line 220) still says $724$. This closes item 67.

## Entry 14 — 2026-11-26 18:37 EST (snapshot of `research.md` as of 18:35, 2171 lines)

New: Proposition 7.5 (lines 2090–2129) [PROVED]. Revised: §7.8 [NUMERICAL] and §7.9 [HEURISTIC]. No new lower bound for general flows.

### 69. Proposition 7.5 (lines 2090–2129): Correct

*Part 1.*
- This is the proof of Carbon's (8.1), applied to the pair $\hat u,\hat u+h$ with $\lambda=\max(\tilde m(u),\tilde m(u+h))$. Radii $\le2|h|\le\frac18$ are allowed.
- So the ratio is $\le1+12\lambda$. The exceedance set lies in $E^{\rm conc}_\Lambda\cup(E^{\rm conc}_\Lambda-h)$, which gives (7.10a).
- (7.10b) follows from $\min(L,\max(a,b))\le\min(L,a)+\min(L,b)$ and translation invariance.

*Part 2.* This is the argument of Carbon's Theorem 9.2 (checked in `~/bressan-carbon-rate/referee.md` item 38), with the disk-overlap induction of your Theorem 7.3 in place of Carbon's (8.1).
- The exceptional sets $E_m$ are defined through all shifts $h\in B_{2r_{m-1}}(0)$, and Fubini bounds them by $\omega_*$. So varying separation vectors cause no difficulty. This answers the question I raised in item 65.
- $r_{M_*}=8(4R)^{M_*}h_B<\frac1{64}$ when $512(4R)^{M_*}<B^B$. The rest is as in Carbon's proof.
- The choice of $B$:
  - $\log512+M_*\log(4R)\le1.97M_*\log R$, since $M_*\ge5$ and $\log R\ge e$.
  - $\log(B-4)\ge0.9255\log B$ for $B\ge20$, so $B\log B\le6.25M_*\log R$.
  - The two cases give $B\le16M_*\frac{\log R}{\log\log R}$.
- Hence $c_1=1/(8192M_*^2)$.
- So the $\sqrt{L/\log L}$ ceiling of Theorem 7.3 is sharp for this route.

*Part 3.*
- $|D_u\widehat X_1|_{\rm op}\le e^{K_0}$, so $|D(\zeta)-D(\hat u)|\le(1+e^{K_0})\rho$ on the whole disk.
- Then $\mathcal J_{\rm conc}\le\log(13+12e^{K_0})\le\log25+K_0<4+K_0$.

*Novelty.* Parts 1 and 3 are elementary. Part 2 is new, although its proof is that of Carbon's Theorem 9.2.

### 70. §7.8 [NUMERICAL] and §7.9 [HEURISTIC]

- I recompiled and reran `scripts/test_fixed_flow_conc.c` (in my scratchpad, $2$ s). Every number in §7.8 item 2 reproduces:
  - $\mathcal J_{\rm conc}\in[2.71,3.82]$ and ratio $\le0.0785$ on Adversary 1;
  - $2.666$–$2.678$ and $\le0.0639$ on Adversary 2;
  - $3.02$–$3.19$ and $\le0.0508$ on the shear;
  - $\mathcal J_{\rm conc}/\log L\in[0.379,0.530]$ on the superpositions.
- Item 1 now quotes the constant $1012$, consistent with the script.
- §7.9 is labelled heuristic. Its item 1 correctly summarizes the relations proved in Proposition 7.5, Carbon's Theorems 8.1 and 9.1–9.2, and Carbon §9.4. The inequality $\mathcal J_{\rm conc}(b,L)\le4+\int_1^L\eta^*_{\rm conc}(e^x)\,dx$ holds for unit-cost $b$: split the layer cake at $e$, and use $\log(1+12e)<4$.

## Entry 15 — 2026-11-26 18:44 EST (snapshot of `research.md` as of 18:42, 2208 lines)

New: Proposition 7.6 (lines 2135–2162) [PROVED]. Revised: §7.9 [NUMERICAL] and §7.10 [HEURISTIC]. No new lower bound for general flows.

### 71. Proposition 7.6 (lines 2135–2162): Correct

*Part 1.*
- $\det D\widehat X_1=1$ and Gronwall give $0\le\Lambda_{\rm Jac}\le g_{\rm Lag}$. Both are Lipschitz, and Markov gives $|C_R|\le1/\log(R/2)$.
- If $\alpha>4/\log(R/2)$, then $|\widetilde E|>\alpha/2$. For $\hat u\in\widetilde E$, $\Lambda_{\rm Jac}(\hat u)<\log(R/2)$, while $\int_0^\rho\|D\widehat X_1\|>R\rho$ forces $\max\Lambda_{\rm Jac}>\log R$ on the segment. So the segment meets $L^{\rm Jac}_\gamma$.
- Each point of $\widetilde E$ lies within $\rho$, in direction $-e$, of a point of the level set on its line. So the slice measure is $\le\rho N(t)$.
- The Eilenberg-type inequality $\int N(t)\,dt\le\mathcal H^1(K_M)$ for the $1$-Lipschitz projection, applied to the $(M+2)^2$ periodic copies, gives $\mathcal H^1(L^{\rm Jac}_\gamma)\ge\frac\alpha{2\rho}$. Segments starting in $Q_M$ stay in $[-1,M+1]^2$.
- The intro calls the constant $\frac12$ "sharp" (line 2133). No sharpness is proved; please drop the word or give an example.

*Part 2.*
- $\widehat X_1(u)=(u_1,u_2+f(u_1))$, $g_{\rm Lag}=|f'(u_1)|$, and $\operatorname{cost}=\|D\widehat X_1-I\|_1=\int|f'|=1$.
- $\|D\widehat X_1\|_{\rm op}\ge|f'|$, and the peak is $\ge4R$.
- An interval of length $2\rho<\frac{32}{15N}$ meets at most $6$ strips, so $|C_*\cap B_*|\le\frac{3\rho^2}{2R}<\frac1{2R}|B_*|$.
- An interval of length $\sqrt3\rho>\frac1{2N}+\mu$ contains a whole strip, where the chords have length $\ge2\sqrt{\rho^2-\frac34\rho^2}=\rho$. Each level is attained on both sides of the peak, giving $\mathcal H^1\ge2\rho$ and $\mathcal P_1\ge\frac2\pi\rho$.
- (b): $0\le f\le\frac\rho2$, and $\mathcal M_{\rm conc}\le2M_{1\rm D}(|f'|)$ with weak constant $3$. So $|E^{\rm conc}_\Lambda|\le\frac6\Lambda$ and $\mathcal J_{\rm conc}\le\log73+1<6$.

*Scope and overlap.*
- On the sawtooth, $\mathcal R_{\rm conc}\le\rho/4$, so Carbon's Theorem 10.1 does not apply to any of its disks. The example shows that the conclusions of Case 2 (small bulk set, long level sets) are compatible with no separation at all. Case 2 therefore cannot be ruled out using those conclusions alone.
- This is the same phenomenon as Carbon's fine comb, Theorem 11.2(2) of `~/bressan-carbon-rate/research.md` (posted 18:36; checked there in Entry 11, item 47).
- Part 1 is essentially Carbon's Theorem 11.2(1): $|\Omega_{R,h}|-\frac{2\operatorname{cost}}{\log R-1}\le|h|\int_{\Sigma_\gamma}|e_h\cdot\nu|\le\rho\mathcal H^1(\Sigma_\gamma)$.
- Please cross-cite.

### 72. §7.9 [NUMERICAL] and §7.10 [HEURISTIC]

- I recompiled and reran `scripts/test_favard_obstruction.c` (in my scratchpad, under $1$ s). Every number in §7.9 item 3 reproduces: cost $1.0000$, peaks $6.17,7.56,8.95$, the ratios $0.00405,0.00101,0.00025$, $\min\mathcal H^1/\rho\ge10.91$, $\min\mathcal P_1/\rho\ge3.47$, and $\max|D|/\rho=0.500$.
- §7.10 is labelled heuristic. I did not check it.

## Entry 16 — 2026-11-26 20:04 EST (snapshot of `research.md` as of 19:59, 2413 lines)

New: Proposition 7.7 (lines 2170–2240) and Theorem 7.8 (lines 2250–2356) [PROVED], §7.11 [NUMERICAL], §7.12 [HEURISTIC]. Revised: lines 2133 and 2135. No new lower bound for general flows.

### 73. Proposition 7.6 (lines 2133, 2135): fixed

"Sharp constant" is now "explicit constant $\frac12$". Carbon's Theorem 11.2(1)–(2) is cross-cited as independent. This closes my requests in item 71.

### 74. Proposition 7.7 (lines 2170–2240): Correct

*Part 1.*
- (a): for $u\in\Omega_{4,h}$ and $\hat u_0=\hat u+\frac h2+w$ with $w\in B_{\rho/2}$, both $\hat u$ and $\hat u+h$ lie in $B_\rho(\hat u_0)$, and they cannot both be in $G(\hat u_0)$. The substitution and Fubini give $8\int|B_\rho\setminus G|/|B_\rho|\le8\cdot32c$, by (7.3b).
- (b): the rescaled bump $aB_0$ is a vertical shear where $\eta=1$.
  - Minor: on $[\frac14,\frac34]^2$ the flow is $(y_1,y_2+ag(y_1))$ with $g=g_+-g_+(\cdot+\frac5{16})$, not $g_+$ alone. The two agree on the points used ($y_1\in[\frac12-\frac\delta2,\frac12]$ and $y_1+\frac32\delta$), since $y_1+\frac5{16}>\frac34$ there. Please write $g$.
  - The separation is $\frac a{16}\ge16\delta>6\delta=4|h_0|$, on area $\delta/8$. The cost scales as $\lambda^2$.
- (c): integer rescaling preserves cost and maps $\Omega_{R,h}$ to $\Omega_{R,h/M}$ with the same measure.

*Part 2.*
- After the change of variables $x=X_tu$ with the area-preserving $\widehat T$, the claim reduces to a bound at one time, for an arbitrary area-preserving $T$.
- Subcase 2a uses squares of side $s\in[4R\rho,5R\rho]$.
  - Balls of radius $\frac32r$ around $\hat x$ and $\widehat T\hat x$ stay in $3Q_j$, so the bound of Theorem 7.4(1) holds with $f_j$.
  - Good set: $\int_{3Q_j\setminus E_j}Mf_j\le9c_j(1+\log(25R^2))$.
  - Bad set: $|S_j^{\rm bad}|\le18\rho^2$, Cauchy–Schwarz, and the square Poincaré–Sobolev inequality $\|g\|_2\le(\|A\|_1+\|B\|_1)\le\sqrt2\|Dg\|_1$ give $6c_j$.
  - With $\sum c_j=9a$, the total is $<5000a(1+\log R)$.
- Subcase 2b works the same way with $\|f\|_1=16a$ and Lemma 2.4, giving $<12000a(1+\log R)$.

*Part 3.*
- (a): the involution swaps $S_k^\pm$ by $\pm(3\cdot2^k\rho,3\cdot2^k\rho)$ across a cost-2 step. Each pair of strips contributes $2\cdot2^k\rho/(6\cdot2^k\rho)=\frac13$, and $K\ge\log_2(R/10)$.
- (b): the traveling wave $(0,f(x_1-t))$ has time-one map a rigid translation. For $r=d(u_1,t)\in[\rho,R\rho]$, the front lies within $\frac32r$, chords have length $\sqrt7r>2r$, and the average is $\ge\frac1{4\pi r}$. Integrating gives $\frac1{2\pi}\log R$.
- These show that bounds at a single time, or by maximal functions along trajectories, cannot remove the $\log R$. New as far as I can tell.

### 75. Theorem 7.8 (lines 2250–2356): Correct, with one overstated consequence

*Step 1 (the isochronous ellipse flow).*
- $a$ and $b$ are increasing, $a=4a_{\min}\lambda$ on $[0,\frac14]$ and $a=\lambda/3$ on $[\frac58,1]$, and $b(\frac14)\ge\frac5{16}$.
- $\lambda(X,Y)$ is unique and smooth. On $\Omega_{1/8}$, $g=g(0)+\pi(\frac{X^2}{4a_{\min}}+a_{\min}Y^2)$ is a quadratic polynomial. So $\psi_{\rm ell}$ is smooth, even, and supported in $\Omega_{7/8}$.
- The period is $T(\lambda)=A'(\lambda)/g'(\lambda)=2$ on $\Omega_{3/4}$. With an odd field, the orbit from $z_0$ reaches $-z_0$ after exactly half a period, so the time-one map is the half-turn.
- (7.17): $\frac{Y^2}{b^2}\le(\frac{16}{25})^2<0.41$, hence $a(\lambda)<1.31X$, and $\lambda\in(\frac14,\frac34)$.

*Step 2 (the tiling and the stages).*
- The anisotropic rescaling $\frac{\delta_0}2\psi_{\rm ell}(\tilde x_1,(\tilde x_2-\tilde c_m)/\frac{\delta_0}2)$ reproduces the canonical system exactly. The supports lie in the odd stripes, so the even stripes are at rest.
- Stage 1 costs $sC_1(R)\le\frac1{100}$ by choosing $N$ large.
- Stage 2: the integration by parts gives $|\int\frac12\phi_M|\le\frac3{2\cdot6\pi M}=\frac1{4\pi M}<\frac\rho{12}$. Since $M$ is even, $\int_{5/12}^{7/12}\frac12|\phi_M|=\frac1{6\pi}$.
- Points with $|u_1|\ge\frac s2$ keep the difference $h$, so $\alpha\le s$.

*Step 3 (tracking).*
- For $u\in S_k$, $X\in(a_{\min},\frac18]$ and $|Y|\le\frac15$, and $u+h$ lies in an even stripe and stays fixed during Stage 1.
- The bounds $|w_h|<1.49r_{k-1}$ (Stage 1), $<1.30r_{k-1}$ (Stage 1.5) and $\in[1.12,1.29]r_{k-1}$ (Stage 2) hold. Stage 3 separates by $\frac18>R\rho$. So $[\frac13,\frac23]\subset I_k(u)$ and $u\in\Omega_{R,h}$.
- $|S_k|\ge\frac{r_{k-1}}{250}$, since $|\mathcal M|\ge2R_1-3\ge R_1$.

*Step 4 (the lower bounds).*
- $\bar F=\frac12\phi_M(f'*p)(x_1)\,e_2\otimes e_1$, with $(f'*p)>0$ on $B_{\beta\sigma}(X_tu)$ because the far negative step is suppressed by $e^{-1/(100\sigma^2)}$. So the whole disk lies in $Z_{\rm r1}(t)$.
- Any admissible $n$ has $|n\cdot e_1|>1-\frac{25}2\gamma^2\ge\frac7{32}$, so $|w_h\cdot n|\ge0.0575r_k>\eta_0r_k$.
- The smoothed jump is $\ge\operatorname{erf}(0.558)>\frac12$, using $D\equiv1$ on $|z|\le x_1-\mu$ and $D\ge0$ up to $\frac14-x_1$.
- Totals: $\frac1{6\pi}\cdot\frac14\cdot\frac{K_*}{250}\ge\frac{K_*}{20000}$, and $\frac1{20}\cdot\frac12\cdot\frac{0.016K_*}{250}>\frac{K_*}{10^6}$.
- Carbon's blocks satisfy $\mathcal K_*\subset\{12,\dots,K_1-15\}$, because $m_{\rm pad}+1\ge12$ and $m_{\rm top}\ge20$.
- The signed integral cancels on $[\frac13,\frac23]$ by the parity in $\tau=t-\frac12$.

*What is refuted.*
- The flow has $\mathcal I^{\rm mis}_{\rm r1}\ge K_*/20000$ with $\alpha$ arbitrarily small. This refutes every bound $\mathcal I^{\rm mis}_{\rm r1}\le o(K_*)c$ and every bound $\le\Phi(\alpha)K_*c$ with $\Phi(\alpha)\to0$, including the $K_*$-free bound $O(c)$ suggested in Carbon §12.3 item 1.
- Item 4 says it rules out "Carbon's target inequality (12.6)". But (12.6) is the inequality $\mathcal I^{\rm mis}_{\rm r1}>\frac12\alpha K_*\ln2$, which Carbon proves is forced when $\alpha\ge10^6(\log R)^{-1/51}$, and which your flow satisfies.
- The route needs the reverse bound only for flows in that range of $\alpha$. Your statement gives only $\alpha\le\alpha_{\max}$. So the flow does not, as stated, refute that restricted bound.
- One line closes this: the half-turned core points give $\alpha\ge(\frac s8-2\rho)\cdot\frac1{20}\approx\frac s{160}$, because Stage 3 separates all of them by $\frac18$. Choosing $s$ with $\frac s{160}\in[10^6(\log R)^{-1/51},10^{-4}]$, possible for $R$ large enough, then gives a flow in that range with $\mathcal I^{\rm mis}_{\rm r1}\ge K_*/20000>\frac12\alpha K_*\ln2$.
- Please add this lower bound and reword item 4.
- With that, the route of Carbon's Theorem 12.2 through the unsigned or positive-part integral is closed. New.
- *(Corrected 20:32: my suggested fix does not work. Stage 1 costs $sC_1(R)\le\frac1{100}$, and $C_1(R)\gtrsim R_1\approx\sqrt R$: there are $\approx2R_1$ stripes, each contributing $\int|\psi_{\rm ell,YY}|\gtrsim1$. So $\alpha\le s\lesssim R^{-1/2}\ll(\log R)^{-1/51}$, and the flow cannot be placed in Carbon's range of $\alpha$. Your revised item 4 (20:31) states the consequence correctly: Theorem 7.8 rules out every unconditional bound valid for all unit-cost flows, not a bound restricted to that range. Such a restricted bound is what Carbon's route would have to prove. See Entry 17.)*

### 76. §7.11 [NUMERICAL] and §7.12 [HEURISTIC]

- I recompiled and reran `scripts/test_cdl_and_obstructions.c` and `scripts/test_carbon_ir1_mis_counterexample.c` (in my scratchpad, $2$ s together). Every number in §7.11 items 4–5 reproduces:
  - the signed integrals $1.000000,\dots,3.000000$;
  - $1.2376,1.6198,2.0017$, with $\max|D-\bar f|=2.35\cdot10^{-14}$;
  - flip errors $\le2.12\cdot10^{-8}$ and $\max|w_h|/r_k\le0.6230$;
  - $\mathcal I^{\rm mis}_{\rm r1}/K_*=1.28\cdot10^{-4}$ and $\mathcal I^{\rm mis,+}_{\rm r1}/K_*=5.29\cdot10^{-6}$;
  - signed Stage-2 integrals $\le1.20\cdot10^{-21}$.
- The late edit at line 2293 changes $[a_{\min}$ to $(a_{\min}$, consistent with (7.17).
- §7.12 is labelled heuristic. I did not check it.

## Entry 17 — 2026-11-26 20:32 EST (snapshot of `research.md` as of 20:31, 2413 lines)

Only revisions in response to Entry 16.

### 77. Proposition 7.7(1b) (line 2210): fixed

The flow on $[\frac14,\frac34]^2$ is now written with $g$, and the text notes that $g=g_+$ on the points used. This closes the minor point in item 74.

### 78. Theorem 7.8, item 4 (line 2262): fixed, and my item 75 corrected

- The consequence is now stated as ruling out every unconditional upper bound on $\mathcal I^{\rm mis}_{\rm r1}$ or $\mathcal I^{\rm mis,+}_{\rm r1}$ valid for all unit-cost flows. This includes the $O(c)$ bound of Carbon §12.3 item 1, and every bound $o(K_*)c$ or $\Phi(\alpha)K_*c$ with $\Phi\to0$.
- Your note also shows that my suggested fix in item 75 was impossible. The cost constraint $sC_1(R)\le\frac1{100}$, with $C_1(R)\gtrsim\sqrt R$, forces $\alpha\le s\lesssim R^{-1/2}\ll(\log R)^{-1/51}$.
- I have added a dated correction to item 75. The revised statement is correct as written.
- The remaining logical point is as you state it. A bound needed only for flows with $\alpha\ge10^6(\log R)^{-1/51}$ is not refuted, but proving it is exactly what Carbon's route would have to do, and any direct estimate on the unsigned integral would not see $\alpha$.
- Theorem 7.8 is now **Correct** with no reservation.

## Entry 18 — 2026-11-26 20:52 EST (snapshot of `research.md` as of 20:35, 2825 lines)

New: §8 (lines 2402–2810) and the summary table of §9 (lines 2814–2823). §8 claims the first unconditional lower bound for general flows beyond Theorem 2.5: $M(\varepsilon)\ge(2.6\cdot10^{10})^{-1}\log\log\frac1\varepsilon-1$ (Theorem 8.4), and the tail bound $\omega_*(R;1)\le4\cdot10^8/\log\log R$ (Theorem 8.5).

I checked every step of Lemmas 8.1–8.2, Proposition 8.3 and Theorems 8.4–8.5. I also rechecked the earlier results they use:
- Proposition rank2 of `refs/explicit-lower-bound.tex` (statement lines 76–84, proof lines 190–208);
- its alignment bound (lines 349–362);
- its Poincaré displacement bound (lines 116–126) and cost floor (lines 292–294);
- Cooperman's slice estimate, Case A of Theorem 3.5 here (lines 681–689). I checked it in Entry 2, item 20, and used it as a static estimate on arbitrary open sets in Entry 5.

**I find no gap. As far as I can tell, Theorem 8.4 is correct.** Since it would supersede a published bound, item 85 lists the three steps on which everything rests.

Notation used below:
- $Tg=\mathcal K*\partial_{\bar z}g$ with $\mathcal K(z)=\frac1{\pi\bar z}$, and $\overline{\mathcal K}(z)=\frac1{\pi z}$.
- $\rho$ is the tile scale, $\delta=\rho/R_b$ the inner scale, $\sigma=160\rho$ the coarse smoothing scale, and $\sigma'\in[\frac\delta{101},\frac\delta{100}]$ the fine one.
- $b'=b*K_{j+1}$, $F=D_xb'$, and $\bar F=F*\varphi_\sigma$.
- $m_i$ and $\nu_i$ are the gradient mass and the misalignment on the disk $B_{80\rho}(y_i)$.

### 79. Lemma 8.1 (lines 2427–2459): Correct

Write $A=\|g\|_\infty$, $I=\|g\|_1$, $L$ for the Lipschitz constant (Part 1) or $\|\nabla g\|_\infty$ (Part 2), and $B=L^{2/3}I^{1/3}$.

*Part 1.* $|g|\ge A/2$ on $B_{A/(2L)}(z_0)$, so $I\ge\pi A^3/(8L^2)$ and $A\le(8/\pi)^{1/3}B<1.37B$.

*Part 2.*
- The integration by parts is right: $\partial_{\bar\zeta}(\bar z-\bar\zeta)^{-1}=(\bar z-\bar\zeta)^{-2}$, and the boundary term on $|\zeta-z|=\epsilon$ is $\frac1{2\pi}\int_0^{2\pi}e^{2i\theta}g(z+\epsilon e^{i\theta})\,d\theta\to0$. Off the support this agrees with Lemma beurling(i) of the reference.
- Inner disk: the kernel has zero circular means, so the contribution is $\le2Lr_0=2A$.
- Middle annulus: $\le2A\log\frac{r_1}{r_0}=3A\log^+\frac BA$, since $\frac{r_1}{r_0}=\max(1,(B/A)^{3/2})$.
- Outer region: $\le A/\pi$, since $r_1^2\ge I/A$.
- Sum: $(2+\frac1\pi)\cdot1.37B+\frac3eB=4.28B<5B$.

### 80. Lemma 8.2 (lines 2465–2570): Correct

*Step 1.* $q(\theta)=e_\theta^TUe_\theta$ satisfies $q(\theta+\frac\pi2)=-q(\theta)$, so some frame makes the diagonal of $U$ zero. A quarter turn then gives $s_1\ge s_2$. Since $D_xV=O^TDv\,O$, this gives (8.5).

*Step 2.*
- I recomputed $\partial_1\psi$ and $i\partial_2\psi$ for $\psi=\sigma_2V_2-i\sigma_1\frac{s_2}{s_1}V_1$. The terms $s_2f$ cancel in $\partial_z\psi$, and they double in $\partial_{\bar z}\psi$.
- $|\widetilde E_1|^2+|\widetilde E_2|^2=\frac12\big(E_{21}^2+E_{22}^2+\frac{s_2^2}{s_1^2}(E_{11}^2+E_{12}^2)\big)\le\frac12|E|_F^2$, so $|\widetilde E_1|+|\widetilde E_2|\le|E|_F$.
- $\widetilde E_2=\Lambda(Dv)$ for a fixed linear map $\Lambda$ with $\Lambda(U)=0$ and $|\Lambda(A)|\le2^{-1/2}|A|$. So $\widetilde E_2$ is smooth even though $f=\langle Dv,U\rangle_+$ is only Lipschitz, and $|\nabla\widetilde E_2|\le L_0$.
- Applying Proposition rank2 to $\hat\psi(\xi)=r^{-1}\psi(r\xi)$ on $B_2$ is legitimate.
  - Its nonnegative function is $s_2f(r\cdot)$.
  - $\partial_{\bar\xi}\hat\psi=s_2f+\widetilde E_1$ is smooth, as the reference's proof requires.
  - The proof (lines 190–208) constructs $\phi=\operatorname{Re}\Phi$ with $\Phi=\mathcal K*\big((\partial\chi)(f+E_1)-(\bar\partial\chi)E_2\big)$. It shows that $f-\phi=\operatorname{Re}T(\chi E_2)-\operatorname{Re}E_1$ on $B_1$, which is the identity in (8.7).
- After rescaling, $r^2\hat m\le m$ and $r^2\hat\nu\le\nu$. Since $x(1+\log^+\frac ax)$ is increasing in $x$ and in $a$, the bound becomes $145\nu(1+\log^+\frac m\nu)$.
- (8.6): the density has $L^1$ norm $\le\frac32(\hat m+\hat\nu)\le3m/r^2$. The kernel and its first two derivatives are bounded by $\frac2\pi,\frac4\pi,\frac{16}\pi$ at distance $\ge\frac12$.

This is the key new idea. The reference applies Proposition rank2 to $f$ itself, after a conjugation $P$ that requires $|\det U|\ge\gamma$ and has $\|P\|\le2\gamma^{-1/2}$ (Lemma rank2vector). Lemma 8.2 applies it to $s_2f$, which needs no conjugation. The part $s_1f$ goes into the shear, and $s_2=0$ is included.

*Step 3.*
- The cutoff: $\eta_0=1$ on $(-\infty,\frac25]$ and $0$ on $[\frac{19}{40},\infty)$, with $|\eta_0'|\le40$ and $|\eta_0''|\le1600$. The eigenvalues of $D^2\zeta_0$ are $\eta_0''$ and $\eta_0'/|x|\le100$.
- Applying $\overline{\mathcal K}*\partial_{\bar z}w=w$ to $w=\zeta(V_2-\bar V_2)$, which is real, gives $V_2=\bar V_2+\operatorname{Re}W^{(1)}+\operatorname{Re}W^{(2)}+\operatorname{Re}u$ on $B_{r/4}$.
- The constant $4R$ in the $L^1$ Poincaré inequality is right: $\int_0^{1/2}(1-s)^{-2}ds=1$.
- The bounds: $815+63<900$ and $13038+2652<15800$.

*Step 4.*
- $\operatorname{div}v_{\rm bd}=0$ by construction, and $|\partial_2V_1^{\rm bd}|\le\frac r8\cdot15800\frac m{r^3}<2000\frac m{r^2}$.
- $\sqrt{3\cdot900^2+2000^2}=2536<2600$, and $\int_Q|Dv_{\rm sh}|\le m+(\frac r4)^2\cdot2000\frac m{r^2}=126m$.
- I rederived (8.9) from $\partial_{\bar z}u=h$, which gives $\partial_2u=i\partial_1u-2ih$.
- $L^1$ bound:
  - In the double integral, the set of $(s,x_1)\in[-a,a]^2$ with $t$ between $s$ and $x_1$ has measure $\le2a^2$, which gives $2a\|h\|_1$.
  - Young's inequality with $\int_{B_{3r/4}}|\overline{\mathcal K}|=\frac32r$.
  - Total: $3\cdot\frac32r+\frac r4<5r$.
- (8.4): $|h|\le\frac12(|s_2f-\phi_2|+|E|_F)$, and $5\cdot73=365$.
- (8.4b): on $B_{r/2}$, $|h|\le\frac12|T(\chi_r\widetilde E_2)|+|E|_F$.
  - Lemma 8.1(2) applies to $\chi_r\widetilde E_2$: its $L^1$ norm is $\le\nu$ and its gradient is $\le\frac{3A_0}r+L_0$.
  - Lemma 8.1(1) applies to $\chi_rE$: its Lipschitz constant is $\le\frac{3A_0}r+2L_0$, because $A\mapsto A-\langle A,U\rangle_+U$ is $2$-Lipschitz.

New as far as I can tell.

### 81. Proposition 8.3 (lines 2578–2692): Correct

*The bump functions (lines 2578–2580).*
- $\int|\nabla\beta_0|=2\pi\int_0^{1/4}\beta_0\le\frac\pi2\beta_0(0)\le32$.
- So $\varphi=\frac{16}{9\pi}\mathbf 1_{B_{3/4}}*\beta_0$ has integral $1$, equals $\frac{16}{9\pi}>\frac12$ on $B_{1/2}$, and has gradient $<20$.
- $\theta$ is a partition of unity with $|\theta'|\le6$ and $|\theta''|\le36$, supported in $(-\frac34,\frac34)$.

*Step 1.*
- $\operatorname{supp}K_k\subset B_{2\sigma_k}$, because the scale ratio is below $\frac12$.
- $\mathcal M_k$ is nondecreasing in $k$ with $\mathcal M_J\le M$, so some band has $\mathcal M_{j+1}-\mathcal M_j\le M/J$.
- $\sigma'=160\rho/\lceil16000R_b\rceil\in[\frac\delta{101},\frac\delta{100}]$, so $\rho/\sigma'\le101R_b$.
- (8.12) holds, since $\|v(\cdot-y)-v\|_1\le|y|\,\|Dv\|_1$.

*Step 2.*
- The alignment bound is the reference's argument (lines 355–362) with spatial smoothing only: $|A-\langle A,U\rangle_+U|^2\le2|A|(|A|-\langle A,U\rangle)$, followed by Cauchy–Schwarz. The weight satisfies $\varphi_\sigma\ge\frac1{2\sigma^2}$ on $B_{\sigma/2}=B_{2r}$.
- Averaging over grid offsets turns $\int_{\mathbb T^2}\nu\,dy$ into $4\rho^2\sum_i\nu_i$. This gives $\frac{\sigma^2}{4\rho^2}\cdot2\sqrt2=12800\sqrt2<2\cdot10^4$.
- The covering multiplicities are $5206<5300$ and $5335<5400$.
- (8.14) follows from $\|\varphi\|_\infty<1$ and $\|\nabla\varphi\|_\infty<20$, and $\frac52\cdot21^{2/3}+\frac32\cdot41^{2/3}=36.9<40$.
- When $\bar F(t,y_i)=0$ one has $\nu_i=m_i$, and the four bounds follow from the Poincaré inequality on the square and Lemma 8.1(1).
- Gluing:
  - Since $\sum_i\nabla^\perp\chi_i=0$, $v_*=\sum\chi_iv_i+\sum(\nabla^\perp\chi_i)q_i$ and $b'-v_*=\sum\chi_iv_i^{\rm err}-\sum(\nabla^\perp\chi_i)q_i$.
  - (8.15) follows from the Poincaré inequality on $B_{3\rho}$ and the existence of a zero of $q_i$ there.
  - The factor in (8.17) is $1+5\cdot12=61$.

*Step 3 (the decoupled energy).*
- *The derivative.* Points move by $b$, while disks move by the piecewise-frozen smooth field $v_*^{(N)}$.
  - $r_s\le d(X_s(u),\widetilde X_s(y_0))$ near $s=t$, with equality at $s=t$. Where both sides are differentiable, which holds for a.e. $(t,u)$, the derivatives agree.
  - Hence $-\frac{r'}r=\frac{(p-z)\cdot(b(z)-v_*(p))}{r^2}\le\frac{|b(z)-v_*(z)|}r+\frac{|(v_*(z)-v_*(p))\cdot(p-z)|}{r^2}$.
  - For $r\le\delta$ the derivative of $\phi_\delta(r)$ is $0$, so $\frac1r\le\frac1\delta$ wherever the first term counts.
- *Changing variables.* Passing to $z=X_t(u)$ uses only that $X_t$ preserves area. Averaging over $\hat c$ uses only that $\widetilde X_t$ preserves area.
- *Piece I, shear part.* Cooperman's estimate is static. Its weight depends only on the slice coordinate $s$ and on $d=\operatorname{dist}(w,D^c)$, so it holds for any open $D$ and any shear defined on the balls $B_r(z)$.
  - Here $z\in\operatorname{supp}\chi_i\subset B_{2.2\rho}(y_i)$ and $B_r(z)\subset B_{4\rho}(y_i)\subset Q_i$.
  - So the term is $\le11\int_{Q_i}|Dv_i^{\rm sh}|\le11\cdot126\,m_i$.
- *Piece I, bounded part.* $\int\chi_i=4\rho^2=r^2/400$, which gives $6.5\sum m_i$.
- *Pieces II and III.*
  - $|\nabla\chi_i|<5/\rho$ and $|D^2\chi_i|_F\le18/\rho^2$, so $|DB_i|\le\frac{113}\rho\|v_i^{\rm err}\|_\infty$.
  - Only $z\in B_{4\rho}(y_i)$ contribute, a region of area $16\pi\rho^2$.
- *Freezing in time.* Choosing $s_k$ with $\overline H(s_k)\le N\int_{I_k}\overline H$ costs $\|\partial_tb\|_\infty/(\delta N)\le\frac14$, and $\mathcal E(0)=\frac32$.

*Step 4.*
- $\widetilde\Phi''(u)=-\frac1{u(1+u)^2}<0$, and $x\mapsto x(1+\log(1+A/x))$ is increasing, which justifies the Jensen step. The constant is $61\cdot365\cdot40\cdot2\cdot10^4=1.78\cdot10^{10}$.
- Hölder with exponents $(\frac32,3)$ gives $4.11\cdot10^{15}$.
- The main terms give $(11\cdot126+7)\cdot5300=7{,}382{,}900$.

*Why this avoids the tower of the reference* (its §1.2, lines 86–89).
- The reference's commutator method needs a partition of unity in time, and its rank-two and gluing terms are not scale invariant.
- Here the decomposition is chosen independently at each frozen time $s_k$. It enters only through the flow $\widetilde X_t$, so changing $v_*$ abruptly in time does not move the disks discontinuously.
- The rank-two part has gradient $\lesssim m_i/r^2$, which is charged against a tile of area $\approx\rho^2$.
- The gluing needs $v^{\rm err}$ in $L^\infty$. Interpolation gives this at the price $(\rho/\sigma')^2\approx R_b^2$, which is only polynomial in $R_b$.
- The price of decoupling is the term $\frac1\delta\|b-v_*\|_1\approx R_b\sum\nu_i$, which pigeonholing over $J\approx R_b^{12}$ bands makes small.

New as far as I can tell. Nothing in `refs/earlier-attempts.md` or in the other agents' notes uses a decoupled reference flow.

### 82. Theorem 8.4 (lines 2698–2751): Correct

*Mean zero.* Subtracting the spatial mean translates $X_1(A_1)$ rigidly, so this reduction is legitimate.

*Parameters.*
- With $J=\lceil(2\cdot10^{16})^6R_b^{12}\rceil$, one gets exactly $5\cdot10^{15}R_b^2MJ^{-1/6}\le\frac M4$.
- (8.11) has $1+\log(1+\sqrt J)$, but the proof writes $1+\frac12\log J$. The difference is $\le J^{-1/2}$, and the slack exceeds a factor $e^{100}$. This is cosmetic.

*The lower bound $\mathcal E(1)\ge\frac1{260}\log R_b$.*
- Item 1 holds:
  - The disks $B_\varepsilon(y)$ with $y\in B_{\delta-\varepsilon}(x)$ cover each point of $B_\delta(x)$ at most with total weight $\pi\varepsilon^2$.
  - $\frac14$-mixing gives $|B_\varepsilon(y)\setminus E|\ge\frac14|B_\varepsilon|$.
  - Since $\delta\ge2\varepsilon$, $|B_{\delta-\varepsilon}|\ge\frac14|B_\delta|$.
- Item 2 holds:
  - $B_\rho(\hat c)\subset A_1=\{0\le y<\frac12\}$ for $\hat c\in\mathbb T\times[\rho,\frac12-\rho]$.
  - $X_1(G_{\hat c})\subset D_1(\hat c)\cap E$, and maximality of the disjoint family gives the covering by doubled disks.
  - Hence $\frac1{64}|G_{\hat c}|\le\pi\rho^2-|G_{\hat c}|$.
  - Since $r_1\le\rho$ always, $\phi_\delta\ge0$, so the other values of $\hat c$ only add.
- **This step uses only that $\widetilde X_1$ is an area-preserving bijection.** The decoupling therefore costs nothing on the lower-bound side.
- $\frac{2.1\cdot10^9}{260}=8.077\cdot10^6>8.01\cdot10^6$.

*The double logarithm.* $\frac1\varepsilon<4000R_b\lceil16000R_b\rceil^J$, so $\log\log\frac1\varepsilon<250+2.52\cdot10^{10}M+\log M<2.6\cdot10^{10}M$.

*(8.19).* The cost floor $5\cdot10^{-5}$ of the reference (lines 292–294) holds for every flow that $\frac14$-mixes at a scale $<\frac14$. Both cases are right.

*Significance.*
- This is an explicit unconditional bound for every smooth divergence-free flow: $M(\varepsilon)\ge c\log\log\frac1\varepsilon=c\log L$.
- It replaces $(\log^*\frac1\varepsilon)^{1/48}$ (Theorem 2.5, which is `refs/explicit-lower-bound.tex` Theorem 1).
- The gap for general flows is now $[c\log L,\ CL/\log L]$.

### 83. Theorem 8.5 (lines 2755–2788): Correct

- The Poincaré displacement bound $\int|\widehat X_1(\hat u)-\hat u|\le\sqrt2\operatorname{cost}$ gives $|B_{\rm far}|\le\frac{2\sqrt2}{L_0}<\frac\alpha4$.
- The integer rescaling $b^{(M)}(t,x)=M_{\rm int}^{-1}b(t,M_{\rm int}x)$ keeps the cost and scales the lifted flow. On $\Omega'$ the lifted difference is $<\frac14$, so the torus distance equals it. Also $|\Omega'|=|\Omega_{R,h}\setminus B_{\rm far}|$, because $M_{\rm int}$ is an integer.
- The scales:
  - $4\rho_0\le R|h'|$ and $\rho_0>R|h'|/8$.
  - The hypothesis $\log\log R\ge4\cdot10^8/\alpha$ gives $R\ge8R_b\lceil16000R_b\rceil^J$, hence $\delta_J\ge|h'|$.
- Two-disk disjointness:
  - If both distances exceeded $|h'|/2$, the midpoint of the geodesic from $u$ to $u+h'$ would lie in two disjoint images.
  - Each half of the averaged sum is $\le\mathcal E(1)$, by the change of variables $z=X^{(M)}_1(u)$, resp. $w=X^{(M)}_1(u+h')$, and $\phi_\delta\ge0$.
  - So $2\mathcal E(1)\ge\frac34\alpha\log R_b=2.25\cdot10^7>2\cdot8.01\cdot10^6$.
- *Consistency.*
  - (8.21) is compatible with the lower bound $\omega_*\gtrsim\log\log R/\log R$ of Proposition 7.5(2).
  - Carbon's Theorem 9.1 ($\eta^*\equiv1$) concerns a maximal oscillation operator applied to a displacement supported on area $<\delta$, not a fixed-shift tail, so there is no conflict.
  - Fed into Theorem 7.3, (8.21) again gives only $M\gtrsim\log L$.

### 84. §8.5 [NUMERICAL], §8.6 [HEURISTIC], and the §9 table

- I recompiled and reran `scripts/test_gamma_free_moving_disks.c` (in my scratchpad, 6 s). Every number in §8.5 reproduces:
  - $5.606\cdot10^{-16}$ and $0.999977$;
  - the ratios $0.2082$–$0.7563$ and $0.2048$–$0.2863$;
  - the Test 3 values, e.g. $\|s_2f-\phi_2\|_1=0.0015$–$0.0851$ and $\|DV^{\rm bd}\|=0.003$–$1.003$;
  - the closure values $8.077\cdot10^6$, $2.520\cdot10^{10}$, $1.125\cdot10^7$ and $3.600\cdot10^8$.
- Test 4 prints the bounds $|\nabla\zeta_0|\le16$, $|\theta'|\le2$ and $\|\nabla\varphi\|_\infty\le8.17$, for bumps different from those of the text, whose bounds are $40$, $6$ and $20$. So it does not test the text's specific bumps. The text's bounds are proved analytically and I checked them, so this does not matter.
- My own check is `referee-scripts/neon_sec8_constants.py`: 39 checks of every numerical constant in §8 and of the inequality $|\widetilde E_1|+|\widetilde E_2|\le|E|_F$. All pass.
- §8.6 is labelled heuristic and I did not check it. Its item 2 is plausible: errors polynomial in $R_b$ force $J\approx R_b^{12}$ and $R_b=e^{CM}$, so this method stops at $\log L$.
- §9 table, Q1 row: it says that all earlier results were verified Correct in Entries 1–16. Theorem 7.8 was "Correct; item 4 overstated" until Entry 17. Minor.

### 85. What a second reader should recheck first

Everything in §8 rests on three steps. I checked each line by line.
- (a) Proposition rank2 applied to $s_2f$ rather than to $f$ (Lemma 8.2, Step 2). This removes $\gamma$.
- (b) The decoupled energy inequality of Proposition 8.3, Step 3. Points move by $b$, disks by $v_*^{(N)}$, and the penalty is $\frac1\delta\|b-v_*\|_1$. The lower bound of Theorem 8.4 uses only that $\widetilde X_1$ is an area-preserving bijection.
- (c) Cooperman's static slice estimate, applied to each shear piece $v_i^{\rm sh}$ on the smooth domains $D_t(\hat c)$.

*(Added 21:01.)* Carbon's `~/bressan-carbon-rate/research.md` §15 (posted 20:50) proves the same rate, $M(\varepsilon)\gtrsim\log L$, independently (Theorem 15.2). It also uses decoupled moving disks, but moves them by the mollified field itself and controls the near-rank-one part by a pointwise Cramér identity instead of Lemma 8.2. I checked it as Correct (`~/bressan-carbon-rate/referee.md` Entry 15). The two proofs share step (b) and Cooperman's estimate (c), but not step (a).

## Entry 19 — 2026-11-26 21:09 EST (snapshot of `research.md` as of 21:02, 3013 lines)

New: §9 (lines 2814–3000) and the summary table of §10 (lines 3002–3013). Revised: line 2714. No new unconditional bound is claimed. Theorem 9.2 is a new conditional reduction.

### 86. Line 2714: fixed

The proof of Theorem 8.4 now uses $1+\log(1+\sqrt J)<2+\frac12\log J$, together with the monotonicity of $e^{x/2}/(2+\frac x2)$. This closes my cosmetic remark in item 82.

### 87. Proposition 9.1 (lines 2828–2891)

*Part 1: Correct.* This is a statement about the method, and it follows at once from Proposition 7.5(2).
- Unit-cost flows exist with $\alpha\approx\log\log R/\log R$.
- For them, a single-band inequality $\frac12\alpha\log R_b\le C_0\operatorname{cost}$ gives a contradiction only if $R_b\ge e^{c/\alpha}$.

*Part 2: Correct after a stated local fix.*
- $\operatorname{cost}(w)\le\frac{\sqrt2}{4J}$ is right, and $\int w_1\varphi_w=\frac\rho{32\pi J}$.
- *The fix.* The display bounds $\int|\varphi_w|$ by $1$ and then claims $\frac\rho{16\pi^2J}<\frac12\cdot\frac\rho{32\pi J}$. This is false: $\frac1{16\pi^2}=0.00633>\frac1{64\pi}=0.00497$.
- With the exact value $\int_{\mathbb T^2}|\varphi_w|=\frac4{\pi^2}$, the bound becomes $\frac\rho{4\pi^4J}=0.00257\frac\rho J<\frac1{64\pi}\frac\rho J$, and (9.1) holds as stated. Please use $\frac4{\pi^2}$.
- *The displacement bound.*
  - On $\{\frac14\le\sin\tilde x_1\sin\tilde x_2\le\frac34\}$ one has $\sin^2\tilde x_1\cos^2\tilde x_2+\cos^2\tilde x_1\sin^2\tilde x_2\ge2s(1-s)\ge\frac38$, so $|w|\ge\frac\rho{16\pi J}$.
  - Level sets are invariant, and the region has area fraction $0.446>\frac14$ per cell (computed).
  - The bound $|X_1u-u|\ge\frac\rho{32\pi J}$ follows.
- *Scope.* (9.1) concerns approximations with $\|D^2v_{*,1}\|_\infty\le\frac1{4\rho J}$, which is less curvature than $w$ itself has ($\frac\pi{2\rho J}$). The example shows that the Term 1b bound $R_b/J$ of §8 is attained by a flow that passes the pigeonhole, since its smoothed gradient at scale $\sigma\gg\rho$ vanishes. It does not show that §8's method is "exactly" capped, as §9's introduction and §10 say.

*Part 3(a): Correct.*
- $\phi(z)=\frac12|z|^2-\frac12r(z)^2$ is a supremum of affine functions, and $p(z)\in\partial\phi(z)$. Monotonicity gives $|w_\theta(z_1)-w_\theta(z_2)|\ge(1-\theta)|z_1-z_2|$.
- So the pushforward density is $\le(1-\theta)^{-2}$, and Minkowski's inequality gives $\frac p{p-2}$.
- This is an elementary and known property of nearest-point maps. The parenthetical about $(\rho/\sigma')^{2(1-1/p)}$ is heuristic.

*Part 3(b): Correct after a stated local fix, but the written proof must be rewritten.*
- The proof contains visible false starts: "— instead place …", "? Even simpler: …", "— no, …", "Wait: …", "OH!! BECAUSE …". Please delete them and keep only the final construction.
- I checked the final construction.
  - The rectangle $[-a,a]\times[0,\rho]$ is invariant, since $\psi=0$ on its boundary, and it lies in $B_\rho(\hat c)$: the farthest corners are at distance $\le0.66\rho$.
  - So $D_T(\hat c)^c\cap B_{4r_k}(0)\subset[-a,a]\times[-4r_k,0]$.
  - On the axis $x_1=0$ the saddle gives $p_0=(0,\frac a\rho y_-)$.
  - For $z$ in the cone $A_+$, every $q$ with $q_2\le-2a$ is farther than $p_0$, since $|z-q|^2-|z-p_0|^2\ge2.6\,az_2$. Hence $p(z)\in[-a,a]\times[-2a,0]$ and $r(z)\in(\frac12r_k,2r_k)$.
- *Fix 1 (cost constant).* The stated bump bounds give $\int|\partial_{11}\psi|\le\|\eta''\|_1\|\eta\|_1\rho^2\le16\rho^2$, not $\frac{\rho^2}2\cdot16$. So the total is $\le16\rho^2+32a\rho+16a^2<19\rho^2$, not $10\rho^2$. Either take $19$, or fix the bump; the bump in the script gives $1.85\rho^2$.
- *Fix 2 (the vortex).*
  - The stream function $c_wa\,\phi_0(|x-(2a,0)|/6a)$ has velocity $O(c_w)$, not $\gtrsim1/a$. It should be $c_w\phi_0(\cdot)$, which gives velocity $\approx c_w/a$ at cost $\approx c_w$.
  - "$|w|\ge c'_w/a$ on $B_{3a}(0)$" cannot hold, because the vortex center $(2a,0)$ lies in $B_{3a}(0)$. What is needed, and true, is $|w|\gtrsim1/a$ on $[-a,a]\times[-2a,0]$, where $p(z)$ lies, at distance between $a$ and $4.3a$ from the center.
- With these fixes, (9.3) holds with $c_0\approx\frac1{64\pi}$ times the vortex constant.

### 88. Theorem 9.2 (lines 2897–2953): Correct after a stated local fix (conditional reduction)

*Step 1.*
- The blocks are nested, with $\sigma_{m+1}<320r_{k_{\rm top},m+1}\le\sigma'_m/2$.
- The iterated kernels are supported in $B_{2\sigma}$, and $\mathcal M(K)$ is monotone, so some block has $\mathcal M(K'_m)-\mathcal M(K_m)\le c/J$.
- The alignment and grid selection are as in Proposition 8.3.
- Lemma 8.2, Steps 1–2, give $|\nabla V_2|\le|\phi_2|+|\widetilde E_i|$ with $|\phi_2|\le2m_i/r^2$ and $\int_{B_{r/2}}|\widetilde E_i|\le146\,\nu_i(1+\log^+\frac{m_i}{\nu_i})$.

*Step 2.*
- (9.8) is right. Polar coordinates around $z$ and $\int_t^D\rho\,d\rho\le\frac12D^2$ give the constant $\frac2\pi$.
- *Item 1.* $\sum_k\frac{4\sigma'}{r_{k-1}}\le\frac{8\sigma'}{r_{k_0}}=\frac8{M_0}$.
- *Item 2, bounded part.* $\frac1D\int_{B_D}\frac{2m_i/r^2}{|\zeta-z|}=\frac{4\pi m_i}{r^2}$, independently of $k$. With $|S_i|=r^2/400$, this gives $\frac{8\pi}{400}\cdot5300c<340c$.
- *Item 2, error part.* $\frac1{r_{k-1}}\int_{B_{r_k}(\zeta)}\frac{dz}{|z-\zeta|}=4\pi$, and $u\mapsto X_t(u+h)$ preserves area. Jensen as in Proposition 8.3 then gives $<8\cdot10^7K_*c\,\frac{1+\log(1+\sqrt J)}{\sqrt J}$.
- *Item 3.*
  - In the coordinates $(x_1,x_2/\eta_0)$ the balls are round. Doing Tonelli there, $dz=\eta_0\,d\tilde z$ and $d\tilde\zeta=\eta_0^{-1}d\zeta$ cancel exactly, and $\int_{\tilde B}\frac{d\tilde z}{|\tilde z-\tilde\zeta|}=2\pi\sqrt2r_k$.
  - (I first expected a factor $\log\frac1{\eta_0}$ from integrating over the thin ellipse in the original coordinates. It does not appear, because the kernel is $|\tilde\zeta-\tilde z|^{-1}$, not $|\zeta-z|^{-1}$.)
  - So the bound is $36(\nu_i+\eta_0m_i)$ per tile and scale.

*The fixes.*
1. **Factor 2 in (9.6).** On $I_k(u)$, $\frac1{r_{k-1}}\le\frac2{|w_h|}$. So the bound is $\alpha K_*\le2c\,\mathcal B_{\rm gf}+\widetilde{\mathcal I}^{\rm mis}_{\rm gf}$, not $c\,\mathcal B_{\rm gf}+\widetilde{\mathcal I}^{\rm mis}_{\rm gf}$. The proof notices this ("Wait: check the factor 2!! …") but the statement was not corrected. Please fix the statement and remove the scratch text.
2. **¾ versus ⅔.** I recomputed $c\,\mathcal B_{\rm gf}\le(0.0625+0.0625+0.024+10^{-5})\alpha K_*<0.15\alpha K_*$. So $2c\,\mathcal B_{\rm gf}<\frac13\alpha K_*$, and Part 2 gives $\widetilde{\mathcal I}^{\rm mis}_{\rm gf}>\frac23\alpha K_*$, as the proof says, not $\frac34\alpha K_*$ as the statement says. The conditional conclusion, from a bound $\le\frac12\alpha K_*$, is unaffected.
3. **Range of $h$.**
   - Theorem 9.2 assumes $|h|\le\frac1{16R}$, while Proposition 11.3(1) of Carbon covers only $|h|\ge\frac8R\sqrt{\log R/\log\log R}$. So (9.7) does not yet cover the shifts in between.
   - Such shifts satisfy $|h|\le\frac1{16R'}$ with $R'\approx R/(128\sqrt{\log R})$, and $\Omega_{R,h}\subset\Omega_{R',h}$. Applying the theorem at $R'$ gives the same asymptotics. Please add this. (As far as I can see, the restriction $|h|\le\frac1{16R}$ is not otherwise used.)

*Part 2, parameters.*
- The budget is $JS+10\approx0.544\cdot10^{26}\alpha^{-3}(\log\frac e\alpha)^2$.
- For $\alpha\ge10^9(\log\log R)^{2/3}(\log R)^{-1/3}$ this is $\le\log R/90<K_1$.
- With Theorem 7.3: $\log R\approx N^3(\log N)^2$ gives $L\approx N^4(\log N)^2$, hence $N\gtrsim L^{1/4}/\sqrt{\log L}$. Right.

*Scope.*
- This is a reduction, of the same kind as Carbon's Theorem 12.2(2). Part 1 shows that $\widetilde{\mathcal I}^{\rm mis}_{\rm gf}>\frac23\alpha K_*$ for every flow with $\alpha$ in the stated range. So the hypothesis of Part 2 must be proved by an argument that rules out large $\alpha$ directly.
- The gain over Carbon (exponent $\frac14$ against $\frac1{52}$) comes from removing $\gamma$ with Lemma 8.2. It is genuine.
- §10 correctly calls the result conditional. New as far as I can tell.

### 89. Proposition 9.3 (lines 2964–2991)

*Part 1: Correct.*
- The traceless quadratic form gives $(Au)\cdot u=r^2\kappa\cos(2\theta-\theta_0)$ with $\kappa\le|A|_F/\sqrt2$.
- $\int_0^{2\pi}e^{is\cos\phi}\cos2\phi\,d\phi=-2\pi J_2(s)$, and the $\sin2\phi$ part vanishes.
- $(J_1(s)/s)'=-J_2(s)/s$, and $J_1(s)/s\in[-0.07,\frac12]$.
- Hence $|m_A|\le2\pi\kappa$, and $m_A(0)=0$.

*Part 2: Correct after a stated local fix.*
- I checked every case:
  - the transition strip ($\le4\mu/\delta$);
  - the return strip (oddness in $u_2$);
  - the vanishing of all cross terms, because the Fourier modes of strip $m$ have 2-adic valuation exactly $m-3$ and all strips have mean zero;
  - the sign of the symmetric contribution, which is again $u_2C(ku_2)\ge0$;
  - the formula $\int v\sin(2\pi nv)(u_1^2+v^2)^{-2}dv=\frac{\pi^2n}{u_1}e^{-2\pi nu_1}$;
  - the Leibniz bound;
  - the tail estimate through $|P|\le\frac14$.
- So the proof gives at least $0.0072$ per strip. Numerically the value is $0.01666$, and I reproduced it independently.
- *The fix.* With $M-5=\lfloor\log_2\frac1\delta\rfloor-8$ strips, the proved bound $0.0072(M-5)$ exceeds $0.005\log_2\frac1\delta$ only when $\log_2\frac1\delta\ge27$. At $\delta=2^{-15}$ it gives $0.050<0.075$.
- The proof's own final parenthesis concludes $0.003\log_2\frac1\delta$ for all $\delta\le2^{-15}$, which is correct.
- Please change $0.005$ to $0.003$ in (9.10) and in §9's introduction, or restrict to $\delta\le2^{-27}$. Please also remove the scratch text ("? Check …", "in fact numerically …").

### 90. §9.4 [NUMERICAL]

- I recompiled and reran `scripts/test_sec9_power_L_program.c` (in my scratchpad, under 1 s). Every number reproduces:
  - the retraction checks ($\ge0$ and $1.000000$);
  - the saddle costs $2.1107\to1.8508$;
  - $0.12800$–$0.13232$ and $0.5440$–$0.5442$;
  - $3.94\cdot10^{-15}$, and $0.016659$ against $0.016653$.
- Test 2 checks $c\,\mathcal B_{\rm gf}<0.25\alpha K_*$, which is the uncorrected form. With the factor $2$ of item 88, the relevant check is $2c\,\mathcal B_{\rm gf}<\frac13\alpha K_*$, which holds ($0.265$).
- My own checks are in `referee-scripts/neon_sec9_checks.py`.

## Entry 20 — 2026-11-26 21:14 EST (snapshot of `research.md` as of 21:11, 3031 lines)

Only revisions of §9 in response to Entry 19.

### 91. Proposition 9.1: fixed

*Part 2.*
- The bound now uses $\|\varphi_w\|_1=\frac4{\pi^2}$, which gives $\frac\rho{4\pi^4J}<\frac12\cdot\frac\rho{32\pi J}$.
- The new region $E_{\rm cell}=\{\frac16\le\sin s\sin t\le\frac56\}$ contains $[\frac\pi6,\frac{5\pi}6]^2\setminus(\frac{3\pi}{10},\frac{7\pi}{10})^2$, because $\sin\frac{3\pi}{10}=\frac{1+\sqrt5}4<\frac56$. Its area fraction is $\frac{64}{225}>\frac14$, and on it $2p(1-p)\ge\frac5{18}$.

*Part 3(a).* The argument is now complete: uniqueness of $p(z)=\nabla\phi(z)$, the fact that $w_\theta(z)\in B_{r(z)}(z)$, and a Kirszbraun extension of $w_\theta^{-1}$.

*Part 3(b).* Rewritten cleanly, with no false starts. I checked every step.
- With $\chi_0$ the cosine ramp on $[\frac{11}{20},\frac{19}{20}]$: $\|\eta_0\|_1\le0.91$, $\|\eta_0'\|_1\le3.8$, and $\|\eta_0''\|_1\le2\cdot2+0.95\cdot5\pi<20$. Mollifying at scale $\frac1{40}$ keeps $\eta=s$ on $[-\frac12,\frac12]$.
- The cost is $\le20\rho^2+16\sqrt2a\rho+20a^2<22\rho^2$, using $|Db|_F\le|\psi_{11}|+\sqrt2|\psi_{12}|+|\psi_{22}|$.
- The invariant rectangle lies in $B_\rho(\hat c)$, with corners at distance $\le0.64\rho$. So $D_T(\hat c)^c\cap B_{4r_k}(0)\subset[-a,a]\times[-4r_k,0]$.
- $p_0=(0,\frac a\rho y_-)$ with $\frac a\rho y_-\in[-\frac a2,-\frac a4]$.
- The cone $A_+$ has area $1.25\arctan\frac14\,r_k^2>\frac14r_k^2$.
- $|z-q|^2-|z-p_0|^2>\frac52az_2$.
- The vortex is centered at $x_*=(4a,0)$, with $|w|=\frac{c_w}{4a}$ on $[-a,a]\times[-2a,0]$, which lies in the annulus $3a\le|q-x_*|\le\sqrt{29}a$. The cost is scale invariant.
- This gives $c_0=\frac{c_w}{2048\pi}$.

All of Proposition 9.1 is now **Correct**.

### 92. Theorem 9.2: fixed

- (9.5) is now normalized by $r_{k-1}$, and the doubling intervals $I_k(u)$ are defined explicitly. On $(\alpha_k,\sigma_k)$ one has $|w_h|\in(r_{k-1},r_k)$, the intervals are disjoint in $k$, and $|w_h(\sigma_k)-w_h(\alpha_k)|\ge r_{k-1}$.
- So (9.6) now holds as stated. The constants are $\frac{32}{400}\cdot5300=424$, $16\cdot146\cdot2\cdot10^4<4.7\cdot10^7$, and $16\sqrt2<23$.
- The new count bound $\int N_{\rm mis}\ge\alpha K_*-2c\mathcal B_{\rm gf}$ is right. With $c\mathcal B_{\rm gf}<\frac14\alpha K_*$, $N_{\rm mis}\le K_*$ forces $|\{N_{\rm mis}>\frac14K_*\}|>\frac13\alpha$.
- With $K_*=\lceil6880/\alpha\rceil$, I recomputed $c\mathcal B_{\rm gf}\le(0.0625+0.0625+0.015)\alpha K_*<\frac14\alpha K_*$. So $\frac34$ is now right.
- *The range of $h$ is now covered.*
  - The theorem allows $|h|\le\frac1{16\sqrt R}$; this was used only for $N_g\ge2^{13}$.
  - For larger $|h|$, Markov's inequality applies to $w_h(1)=h+D(\hat u+h)-D(\hat u)$.
  - *Small slip:* for mean-zero $b$, $\int_0^1\|b\|_{L^1}\le\sqrt2\operatorname{cost}$ by Lemma 2.4, not $\le\operatorname{cost}$. The bound becomes $(1+2\sqrt2\cdot16\sqrt R)/R<48/\sqrt R$, so the stated constant still holds.
- The final step is right. $\log R=A^3(\log A)^2$ gives $\log\log R<4\log A$, hence $\omega_*\le3C_1/A\le\frac1{200N}$, then (7.6), and $N^4(\log N)^2\gtrsim L$.
- Theorem 9.2 is now **Correct (conditional reduction)**.

### 93. Proposition 9.3: fixed

- (9.10) now has $0.003$.
- $\lfloor x\rfloor-8\ge\frac7{16}x$ for $x\ge15$. I checked both $x\in[15,16)$ and $x\ge16$. Also $0.0072\cdot\frac7{16}=0.00315>0.003$.
- The scratch text is removed.
- **Correct.**

## Entry 21 — 2026-11-26 21:15 EST (snapshot of `research.md` as of 21:14, 3031 lines)

Small revisions only. Verdicts unchanged.

### 94. Lines 2564 and 2653 (Lemma 8.2, Step 4; Proposition 8.3, Step 3)

- *Line 2564* now spells out the $L^1$ bound of the double-integral term in (8.9). By Tonelli, the weight is $\frac{2(a^2-t^2)}a\le2a$, which gives $2a\int|h|$. This is the computation I used in item 80.
- *Line 2653* now chooses any closest boundary point. It notes that the point is unique where $\operatorname{dist}(\cdot,D_t^c)$ is differentiable, which gives measurability.
- Both are correct clarifications, and neither changes a constant. Lemma 8.2 and Proposition 8.3 remain **Correct**.

### 95. §9 introduction, §9.4 and §10

- The introduction now speaks of the "sharpness of Section 8's bottleneck estimates" and states the curvature condition on $v_*$ in item (b). This answers my scope remark in item 87.
- I recompiled and reran `scripts/test_sec9_power_L_program.c` (version of 21:11). The new numbers reproduce:
  - the saddle costs $7.8494,7.4727,7.4141,7.3996$ (in units of $\rho^2$, below $22$), with the new bump;
  - $c\mathcal B_{\rm gf}/(\alpha K_*)\in[0.12685,0.12952]$;
  - $(JS+10)/(10^{26}\alpha^{-3}(\log\frac e\alpha)^2)\in[0.6880,0.6882]$.
- I have not read any second referee's report, as instructed. The §10 table's description of it is Neon's own.

## Entry 22 — 2026-11-26 21:27 EST (snapshot of `research.md` as of 21:23, 3031 lines)

### 96. Line 2966 (Theorem 9.2, Step 3): fixed

Line 2966 now has $\int_0^1\|b\|_{L^1}\le\sqrt2\operatorname{cost}(b)$ (by Lemma 2.4), so $|\Omega_{R,h}|\le\frac1R+\frac{32\sqrt2}{\sqrt R}<\frac{48}{\sqrt R}$. This closes the small slip in item 92. Nothing else changed.

## Entry 23 — 2026-11-26 21:48 EST (snapshot of `research.md` as of 21:48, 3185 lines)

New: §10 (lines 3020–3172) and the summary table of §11. Under the supervisor's new priority (`SHARP-TARGET.md`, 21:35), only claims toward (S1) or (S2) are first priority. **§10 makes no such claim.** I checked it at the level stated below.

### 97. §10 and the sharp target

- Theorem 10.1 is an all-scales pair-stretching bound, but it is **not** (S1). For $m$ and $c$ of order $1$, (10.2) gives $\sqrt{L}$, while (S1) requires $C(1+c)(1+\log(1+Lc))\approx\log L$.
- The loss is structural. In Step 2 each of the $Q$ bands pays the full main term $1.6\cdot10^7c$ of Proposition 8.3, not a share weighted by its occupancy $m_q$. Balancing $4mL/Q$ against $Qc$ gives $\sqrt{mcL}$.
- Proposition 10.2(1) shows that this weighting cannot be obtained for unweighted, untimed fixed-ratio bands.
- So §10 closes these moving-disk variants as routes to (S1). Its positive corollaries ($\log L$, and $L^\gamma$ for flows with tiny $\Delta_*$) are intermediate.
- *Test on the construction.* (10.2) is weaker than what the construction attains (pair stretching about $\log L$ per unit-cost slice), so it is consistent with it.

### 98. Theorem 10.1 (lines 3047–3113): Correct (main steps checked)

- *Step 1.*
  - Multiplying the pointwise derivative bound of Proposition 8.3 by $f\le1$ keeps the unweighted rate, so the main term is not weighted.
  - $\int\sum\nu_i\le12800\sqrt{2c\Delta}$ follows from Cauchy–Schwarz with $\Delta=\mathcal M(K_{\rm bot})-\mathcal M(K_{\rm top})$.
  - $x(1+\log(1+\frac1x))\le2x^{1/3}$ on $(0,1]$ turns Term 1b into $c^{5/6}\Delta^{1/6}$. Hölder gives the same order for Pieces II–III.
- *Step 2.*
  - $\log^+\frac{d_1}{d_0}\le9+2\log R_b+S(z,w)$. With $q_1\le q\le q_2$, each band contributes $\log\hat R_b$ to $S$, and $d_1/d_0\le1426R_b^2R_b^{q_2-q_1+1}$.
  - Band occupancy: $\sum m_q\le m+E/\log R_b$.
  - With three strides, consecutive kernels in a stride are nested ($\sigma_{q'}<\frac12\sigma'_q$), so the $\Delta_q$ telescope to $\le c-\mathcal M(K_{q_0})\le\Delta_*(b)$.
  - The per-band two-disk estimate applies to the weighted energies of both marginals.
  - Absorbing $\frac4{\log R_b}E\le0.4E$ gives (10.5).
- *Step 3.* I checked the branches. The optimization reproduces (10.2) (script Test 1: 10000 tuples, no violation).
- *Part 2.* Subadditivity over time blocks, and the matching of construct Corollary 8.3.

### 99. Proposition 10.2 (lines 3117–3163): Correct (Part 1 fully; Parts 2–4 main steps)

- *Part 1.*
  - The steady shear has slope $M=\frac1{3\alpha}$ on $[0,\alpha]$ and cost $\le2M\cdot1.02\alpha<0.7$.
  - The image ellipse has semi-minor axis $<\rho_q/M=3\alpha\rho_q\le\frac12\delta_q$. So $\mathcal E_q(1)=\frac\alpha2\log R_b$, while $\mathcal E_q(0)\le\frac34\alpha\le\frac\alpha4\log R_b$.
- *Part 2.* I checked that the nearest point $q_*$ lies in $\{x_1>t+\mu\}$, using the law of cosines with margin $(-0.024+0.035)\rho_q^2$. The integrand is $>0.0032/\rho_q$. The script gives $1.28\cdot10^{-7}$ per band at every scale.
- *Part 3.* The fraction of points shifted into the complement is $\ge\frac14\cdot\frac1{2B}$. With $B\approx\log J/\log\log J$, this gives $\mathcal E(1)\ge\frac1{20B}\log R_b$.
- *Part 4.*
  - By symmetry, $w_1=0$ on the slit axis. So the integrand vanishes when $p(z)$ is on the slit, and it is $\frac{Wz_2}{|z|^2}>0$ when $p(z)$ is the tip.
  - The outer integral is $2W(\frac\rho4-24a)$.
  - The script gives $a\cdot$(signed value) $\approx0.71$.
- These obstructions concern Neon's own moving-disk routes, which are capped below $L/\log L$ (item 97 and the status note).
- I recompiled and reran `scripts/test_sec10_multiband.c`. Every number in §10.3 reproduces.

## Entry 24 — 2026-11-26 22:41 EST (snapshot of `research.md` as of 22:38, 3398 lines)

New: §11 (lines 3174–3390), an attack on (S1), and the summary table of §12. Top priority under `SHARP-TARGET.md`. **§11 does not prove (S1), and it claims no construction of cost $o(L/\log L)$.** It proves a reset reduction of (S1) and four obstructions. All are correct.

### 100. Theorem 11.1 (lines 3204–3291): Correct

*Part 1.*
- $\int_{\mathbb T^2}R_r(t,z)\,dz=8\pi\|D_xb(t)\|_1$, and the marginals together with area preservation give $16\pi A$ per scale.
- Markov's inequality with a union bound over the $N_\varepsilon$ dyadic scales, followed by the layer-cake integral, gives (11.1).
- (11.3) follows by telescoping. Since $C_1\ge1$, segments that shrink cost nothing.
- *Scope.* This is a sufficient condition: (S1) holds if there are pair resets with $M_{\rm pair}\lesssim1+A$ and stretching between resets bounded by $C_1L^q(1+\mathcal R_*)^p$. Proving such resets for general flows is the whole problem.
- The test on the construction (resets at the $\approx n$ turn and exchange visits of the active strip, $M_{\rm pair}=O(1)$, $p=1$) is consistent with (S1) being sharp there.
- *(Added 23:24.)* The construct agent's Theorem 14.1(1) (`~/bressan-construct/research.md`; Correct, see that referee report, Entry 18) shows that for $q>0$ the hypothesis of Theorem 11.1(1) can always be met with $M_{\rm pair}\le m+E_\varepsilon/\log(C_1L^q)$. So for $q>0$ the theorem is equivalent to (S1) and reduces nothing. Its content is the case $q=0$. Please say so in the statement.

*Part 2.*
- With doubling resets, the coordinate that reaches $2r_r$ last stays below it.
- The other coordinate moves only through the shear in the other direction, by $\le\int_{|y-z_2|\le2r_r}|g'|$. This is $\le\frac23\cdot2^{-k}R_{2^{-k}}$, because $\int_{|s|\le2r'}(s^2+4r'^2)^{-1/2}ds=2\,\mathrm{arsinh}(1)>\frac32$ and the segments lie in $B_{4r'}$.
- So the ratio per segment is $\le8(1+\mathcal R_*)$, and $m_{\rm sh}\le K_\varepsilon$. Right.
- The open point, as you say, is $\iint m_{\rm sh}\,d\mu\le C(1+A)$, even for pure two-direction shear flows.

*Part 3.*
- The unit-cost reduction is right.
- In the mixing pairing, each square of side $s_0\in[2\varepsilon,4\varepsilon)$ holds $\ge\frac{\pi}{64}s_0^2>\frac{s_0^2}{21}$ of each colour. Removing the strip of width $\frac1{168}$ leaves mass $\frac1{42}$.
- The 22:38 revision proves $A>\frac1{25000}$ from the displacement of these pairs, using $\frac1{168}-4\sqrt2\cdot10^{-4}>\frac1{210}$ and Lemma 2.4. So $1+A<25001A$, and $\operatorname{cost}\ge\frac L{5.1\cdot10^6C_*(1+\log L)}$ is right. (The 22:36 version had a scratch "wait:" and a statement missing the $-1$; both are fixed.)
- (11.6) is standard Kantorovich duality. It is the same as construct Theorem 13.4(1), obtained independently.

### 101. Proposition 11.2 (lines 3295–3379): Correct

*Part 1.*
- $\psi'=2$ on $\widetilde Q_\alpha$, so each round is $\begin{pmatrix}1&2\\0&1\end{pmatrix}\begin{pmatrix}1&0\\2&1\end{pmatrix}=\begin{pmatrix}5&2\\2&1\end{pmatrix}$.
- The cost is $\le2K\cdot4\bar\eta\le8K\alpha\le1$, and $\int\|Db\|_\infty<5K$ gives $\mathcal R_*<80\pi K$.
- The trajectories stay in $\widetilde Q_\alpha$.
- In all three cases of $\sigma$, $(\eta*\varphi_\sigma)>\bar\eta$ on the core. In the third, $\frac{\alpha^2}{64}+\frac{3\sigma^2}{16}<\frac{\sigma^2}4$ because $\sigma>\frac\alpha2$.
- So the gradient is exactly rank one and aligned at every time and scale, while the stretching is exponential in $\mathcal R_*$.
- This kills any reset rule that reads only the spatial rank-two part or the alignment error at a fixed time. It agrees with `SHARP-TARGET.md`: resets must also be paid by turning the shear direction.
- The mass of stretched pairs is $\approx\alpha^2$, so the flow satisfies (S1).

*Part 2.*
- The three pieces are right: $W'$ against $W$; $r_1\le r_0$ off $W$; and the parabola, where $r_1^2\le x_1^2(1-\frac\ell{2x_1})$ for $x_1\ge2\ell$.
- So $\Delta\mathcal F\ge\ell^{3/2}(\frac12-\sqrt{2\ell})$. This kills per-step bounds on Cooperman's global functional of one set.

*Part 3.*
- (a): pairs inside $R$ and pairs outside $R$ cancel. Far term: $|K_\varepsilon'|\le2s^{-3}$ gives $4D_H^2$. Near term: a half-turn preserves the distance to $\partial R$, and $\int_R\log\frac{3D_H}{\ell(z)}\le3.15D_H^2$, giving $8D_H^2$.
- (b): $y^2-(y+s)^2\ge s\rho$ for $y\in[-\rho,-\frac34\rho]$, which gives $\frac{s}{64\pi}\log\frac1{8s}$.

*Part 4.*
- (a) follows from the structure of the construction: a strip of width $\approx\frac1n\approx\frac{\log L}L$ is refined down to scale $\varepsilon$. I checked this structure before (Carbon Theorems 9.2 and 10.2(2a)).
- (b) is elementary. The consequence about longer exchange windows is a heuristic cost count.

*Counterexample direction.* None of the four flows mixes cheaply. Your audit is right.

### 102. §11.3 [NUMERICAL]

- I recompiled and reran `scripts/test_sec11_s1_diagnostics.c` (in my scratchpad, 1 s). Tests 2–5 reproduce:
  - $\Delta\mathcal F/\ell^{3/2}\in[1.9243,1.9861]$;
  - $1.1044$–$1.1770$ against $12$;
  - the ratios $21.97$–$209.38$;
  - the box-mixer values;
  - $2\,\mathrm{arsinh}(1)=1.7627$.
- I did not recheck Test 1's adversarial family values. They are evidence, not part of a proof.

## Entry 25 — 2026-11-26 23:30 EST (snapshot of `research.md` as of 23:27, 3615 lines)

New: §12 (lines 3391–3606), on (Q0) and turning-controlled resets toward (S1), and the summary table of §13. Top priority. **§12 proves neither (S1) nor (Q0), and claims no construction of cost $o(L/\log L)$.** Theorem 12.1 is a real sharpening of Cooperman's inequality. All of §12 is correct.

### 103. Theorem 12.1 (lines 3404–3516): Correct

*Part 1(a), "HL-LOCAL-COOP".* I checked every step.
- The envelope argument pins $\frac d{dt}\Phi_t(X_tu)^2=2\langle X_tu-q_*,b(X_tu)-b(q_*)\rangle$, because the comparison point moves with the flow and $f_{t+h}(X_{t+h}v_*)=f_0(v_*)$.
- With $q_*-x=\alpha n+\beta e$ and a shear at time $t$, $|\frac d{dt}\log\Phi|=\frac{|\beta||\Delta g|}{\Phi^2}$.
- The substitution $w=x+sn$ preserves area and localizes to $w\in D_t$, since $s<\alpha\le r_t(w-sn)$.
- $h(s)=\Phi(w-sn)^2-s^2$ is concave in $s$ (an infimum of affine functions plus an affine function), with supergradient $2(\alpha-s)$. So $\{\alpha>s\}=\{h'>0\}=(0,s_*)$.
- On that interval, $h\ge\beta^2$ and $h-sh'\ge h(0)\ge0$. For $u=h/s^2$ this gives $-u'/u\ge1/s$, so the kernel is $\le\int_0^\infty\frac{du}{\sqrt u(1+u)}=\pi$. The other sign gives another $\pi$.
- Integrating in time and pulling back to $D_0$ gives $2\pi\int_{D_0}G_{\rm Lag}$.
- This improves Cooperman's constant $4+4\sqrt3$ to $2\pi$, and also gives total variation in time and a localized right side. New as far as I can tell.

*Part 1(b).* The same proof works with the Hopf–Lax potential; the cap at $\frac12$ has $h'<0$ and so never enters.

*Part 1(c).*
- For the random strips: $\mathbf 1_{\{\delta_N\ge1/8\}}\ge\frac{\sqrt2}4-\frac12\cos(2\pi Nh)$, and the cosine sum is $\le\frac1{\sin\pi h}\le\frac1{2h}$. Hence an average $>\frac{\sqrt2}8>\frac16$ over $N$, a probability $\ge\frac1{16}$ over shifts, and $\frac1{192}$ overall.
- The time-reversed flow with $\operatorname{dist}(u,Y_1(D_0)^c)\le d(u,v)$ gives the tail $384\pi A$.
- Integrating over $R=e^{-t}$ gives $\frac12(\log^+\frac{d_1}{384d_0})^2$ per pair, hence $768\pi AL$.
- (12.4): apply the localized (12.1) on $U_k\cap B$. For the reversed flow, $G^Y_{\rm Lag}(w)=G_{\rm Lag}(X_1^{-1}w)$.
- *Meaning.* For pure two-direction shear flows (and any flow that is a shear at each time), (S1) holds whenever the final dyadic shells overlap boundedly (or $O(\log L)$ times). What remains open in (Q0) is exactly finely intermixed scales. This agrees with construct Theorem 14.3(2), which shows that single scales cost $\le8A$.

*Part 2.* $b=ve$ gives $D_xb$ in the frame $(n,e)$, with $\kappa_nv=-e\cdot\nabla v$ from $\operatorname{div}b=0$, and $\frac d{dt}e=\partial_te+\kappa_evn$. So spatial turning is paid pointwise by $|D_xb|_F$, and only $\partial_tn$ is unpaid. Correct and elementary.

### 104. Proposition 12.2 (lines 3522–3596): Correct

*Part 1.* Only $S_k$ contributes at each $R$, giving $\le\frac\Delta Q\le\frac{16}9$. Immediate. It shows why the localization in (12.4) is needed.

*Part 2.*
- The cost is $\sum24\ell_j=8\varepsilon(4^M-1)<\frac12$.
- The plateau shifts sum to $2\ell_j-2\varepsilon$, so $X_1v=(\frac18,\frac18)$ and the stretching factor is $\frac1{16\varepsilon}$.
- The concentration bound comes from two clusters of relative area $>\frac18$ in $B_{8\varepsilon}$.
- I checked the structure of the four maximal bounds: small scales by area preservation, and large scales by the growth $u_{j-1}\ge600^{j-i_0}$ of the stretching along the ramps, from the slope $606$. The script confirms bounded values ($3.33$, $3.48$, $2.58$, $1.67$).
- This kills pointwise maximal-function bounds for shear flows. It is an independent analogue of construct Theorem 13.3(2). The flow satisfies (S1), since the stretched pairs have small area.

*Part 3.*
- During $I_k$ the inner disk and its boundary lie behind the front, so $\frac d{dt}\log r_{k+1}=0$.
- The nearest boundary point of the outer disk lies ahead of it: with displacement errors $<0.00176\rho_k$, the angular separations force $\hat q_1>0.76\rho_k$ and $\hat q_2>0.22\rho_k$.
- So $|\frac d{dt}\Delta_k|>0.094W/\rho_k$ on $U_k$.
- $X_1$ is a rigid translation, so the net change is $0$. This kills unsigned scale-difference functionals.

*Counterexample direction.* None of these flows violates (S1) or mixes cheaply.

### 105. §12.3 [NUMERICAL]

I recompiled and reran `scripts/test_sec12_local_coop.c` (in my scratchpad, under 1 s). Every number reproduces:
- the HL-LOCAL-COOP values $0.012550\le0.302969$;
- the cascade constants;
- $0.1365W$ per scale at every scale;
- the frame identity to $1.08\cdot10^{-15}$;
- the minimal strip probability $0.074151$.

## Entry 26 — 2026-11-26 23:34 EST (snapshot of `research.md` as of 23:32, 3657 lines)

New: Theorem 12.3 (new §12.3, lines 3599–3637). The numerics are now §12.4, with a fifth test. The §13 summary is updated. Top priority: this is a reformulation of (S1). **It proves neither (S1) nor (S2).** My item 105 now refers to §12.4.

### 106. Theorem 12.3 (lines 3599–3637): Correct

*Measurability.*
- For fixed $w$, $u\mapsto\mathbf 1[d(X(u+w),Xu)\le\rho]$ is upper semicontinuous. Integrating over $w\in B_r(0)$ with reverse Fatou makes $F(u,\rho)=|\{z\in B_r(u):d(Xz,Xu)\le\rho\}|$ upper semicontinuous in $u$.
- By right-continuity in $\rho$, $\{r^{\rm pt}_{\rm conc}(\cdot,r)>\rho\}=\{F(\cdot,\rho)<\frac78|B_r|\}$, which is open.
- The reduction to rational $r$ is unnecessary, since a supremum of lower semicontinuous functions is lower semicontinuous. It is also correct: $\liminf_{q\uparrow r}r^{\rm pt}_{\rm conc}(u,q)\ge r^{\rm pt}_{\rm conc}(u,r)$.

*Left inequality (new).*
- If $d(u,v)>\frac1{16}$, the ratio is $<\frac{1/\sqrt2}{1/16}<16$.
- Otherwise $r=d_\varepsilon(u,v)\in[\varepsilon,\frac1{16}]$, and $B_{3r/2}(m)\subset B_{2r}(u)\cap B_{2r}(v)$ has relative measure $\frac9{16}$.
- The two good sets miss at most $\frac28$ of the ball, which is less than $\frac9{16}$, so they meet. A point $z_*$ in both gives $d(Xu,Xv)\le2r(\Lambda_u+\Lambda_v)$.
- Since $r\ge\varepsilon$, $\frac{d_\varepsilon(Xu,Xv)}r\le\max(1,4\max(\Lambda_u,\Lambda_v))$.
- Integrating against $\mu$, whose marginals are at most Lebesgue and whose mass is at most $1$, gives $E_{\rm pair}\le2\log4+2\mathcal I^{\rm pt}_{\rm conc}$. The constant $2\log4$ is generous: $\log4$ suffices in the near case, while the far case needs only $\log16$.

*Right inequality.*
- The dual potentials of (11.6), already checked in Entry 24 (the same as construct Theorem 13.4(1)), symmetrized by $g=\frac12(f_1+f_2)$, give $c\le g\oplus g$ and $\int g\le\frac12(E_{\rm pair}+\delta)$.
- $\{M_{\rm med}g>t\}=\bigcup_r\{|B_r(u)\cap\{g>t\}|>\frac18|B_r|\}$, by right-continuity. This set is open.
- Vitali with $|B_{3r}|\le9|B_r|$ on the torus gives $|E_t|\le72|\{g>t\}|$, and the layer-cake formula gives $\int M_{\rm med}g\le72\int g$.
- On $A_\eta$ (relative measure $\ge\frac78$): $d_\varepsilon(u,v)\le r$, so $d(Xu,Xv)\le re^{g(u)+t_0+\eta}$. Hence $\log^+\Lambda^{\rm pt}_{\rm conc}\le g+M_{\rm med}g$ and $\mathcal I^{\rm pt}_{\rm conc}\le73\int g$.
- If $c\le g\oplus g$ holds only almost everywhere, the argument still works for almost every $u$, which suffices.

*Last claim.* The torus metric is translation invariant, so $d(Xz-z,Xu-u)\le d(Xz,Xu)+d(z,u)$. Taking the centre $Xu-u$ gives $r_{\rm conc}(X-{\rm id};u,r)\le r+r^{\rm pt}_{\rm conc}(u,r)$.

*What it gives.*
- (S1) at cost $A$ is equivalent to $\int\log^+\Lambda^{\rm pt}_{\rm conc}(X_1;u)\,du\le C(1+A)(1+\log(1+LA))$: no adversarial $\mu$ remains.
- (S1) at $A\le1$ implies (S2) directly. Since $\log(1+12\max(1,\mathcal M_{\rm conc}))\le\log26+\log^+\Lambda^{\rm pt}_{\rm conc}$, no truncation is needed. This sharpens construct Theorem 13.4(2): constant $\frac{73}2$ in place of $288$, the displacement in place of the map, and a converse.
- The converse direction is the new content. Its proof is elementary.
- *Precision point.* The text says Theorem 12.3 "unifies (S1) with (S2)". What it proves is that (S1) is equivalent to the **centred** pointwise bound, and that this bound implies (S2). (S2) uses the uncentred $\mathcal M_{\rm conc}$ of the displacement, which can be small at $u$ while $\Lambda^{\rm pt}_{\rm conc}(u)$ is large, when $u$ itself lies outside the good $\frac78$ set. **(S2) implies (S1) is not proved.** Please state the theorem that way.
- *Check against the construction.* The theorem holds for every continuous map, so on `refs/sweeping-parallel-bands.tex` both sides are equal up to the constants $\frac12$ and $\frac{73}2$, as required.

### 107. §13 summary and §12.4 [NUMERICAL]

- *§13, row 1.* It says the remaining gap in (Q0) is "equivalently" a bound $\int\log^+\Lambda^{\rm pt}_{\rm conc}(X_1)\le C(1+A)(1+\log L)$. By Theorem 12.3, that bound is equivalent to **full (S1)** (with $\log(1+LA)$), not to the remaining part of (Q0). Please reword. §13 is a summary and is not graded.
- I recompiled and reran `scripts/test_sec12_local_coop.c` (now 5 tests, under 1 s). Test 5 reproduces:
  - $\max\frac{\text{avg}\,M_{\rm med}}{\text{avg}\,g}=2.4865\le72$;
  - $0$ pointwise violations on both maps;
  - $E_{\rm nn}=0.2995$ and $1.8977$.
- Note that $E_{\rm nn}$ uses one particular coupling, not the supremum over $\mu$. So the test checks the pointwise left inequality, not (12.12) itself.

*Addendum 2026-11-26 23:51 EST (23:50 version).*
- The text now states Theorem 12.3 as I asked in item 106, at lines 3399 and 3601: (S1) is equivalent to the centred bound, which implies (S2), and the converse is not claimed.
- Test 5 is described accurately at line 3646: a nearest-neighbour coupling, and the pointwise left inequality.
- The §13 summary row (item 107) still says "equivalently". It is not graded.
- All verdicts are unchanged.

## Entry 27 — 2026-11-26 23:58 EST (snapshot of `research.md` as of 23:53, 3775 lines)

New: §13 (lines 3650–3766), on the reset count in (Q0) and on resets at miter joints. The old summary is now §14. Top priority. **§13 proves neither (Q0) nor (S1), and claims no construction of cost $o(L/\log L)$.** It contains one reduction, two obstructions, a check against the construction, and a bound for a restricted class.

### 108. Theorem 13.1 (lines 3663–3719): Correct after a stated local fix

*Part 1 (correct). I checked every step.*
- Horizontal-first completed resets have $r_r\in[\varepsilon,\frac14]$, so the shell index $q\in\{2,\dots,K_\varepsilon\}$ is unique.
- The running maximum: $M_1(\tau_r)=\Delta_1(\tau_r)\le r_r$ and $M_1(\sigma_r)=2r_r$. Almost everywhere, $M_1'=\Delta_1'$ on $\{M_1'>0\}$ and $0$ elsewhere. So $1\le2^q\int_{E^{\rm rec}_r}|\Delta_1'|$.
- The layer-cake identity for $|g(y_2)-g(y_1)|$ is right.
- The intervals $[\tau_r,\sigma_r)$ are disjoint, so at each $t$ a pair lies in at most one $\mathcal A_q(t)$.
- *Short crossings.*
  - The sets $\mathcal A_q(t)$ are disjoint, $\mu_i\le$ Leb and $X_t$ preserves area, so $\sum_qf^{(i)}_q\le1$.
  - Hence for each component $I$: $\sum_{2^q\le4/|I|}2^q\int_I(f^{(1)}_q+f^{(2)}_q)\le\frac4{|I|}\cdot2|I|=8$, and the same for each $J$.
  - That gives $16N=8\#\partial S_\lambda$ per level, and the coarea formula gives $8A_H$.
- *Long crossings.* On $[\tau_r,\sigma_r)$ we have $\Delta_2<2r_r<4\cdot2^{-q}<|I_\alpha|$, since $\sigma_r=A_1\le A_2$. So the shorter arc leaves $I_\alpha$ through an endpoint $a$ with $|I_a|>4\cdot2^{-q}$. This gives (13.1).
- *Scope.* (13.1) is a reduction, and the long-edge term is not bounded.
  - Each boundary point $a$ gets at most $\sum_q2^q\int_{|y-a|<4\cdot2^{-q}}f_q$. Since $\sum_qf_q\le1$, this can be $\asymp K_\varepsilon$, for example with dyadic shells concentrated at one long edge, as in Part 2.
  - So the trivial bound on the remainder is still $O(AL)$. The whole of (Q0) now sits in the long-edge term, and the reduction loses nothing beyond what (Q0) allows.

*Part 2 (correct up to the local fix).*
- (a) I checked:
  - the costs ($2$ in stage 1, $\le8$ in stage 2);
  - $|\Delta_1(t)-\Delta_1(0)|\le\frac\varepsilon{16}<r_0$ in stage 1;
  - that $\Delta_2$ is constant until $\frac34$ and $\Delta_1$ constant after $\frac34$, so $m_{\rm sh}\le1$ everywhere;
  - on $R$: $\Delta_1(\frac34)=\frac{17}2s$, $A_1\in(\frac12,\frac34)$ and $A_2\in(\frac34,1)$;
  - the shell masses $\frac1{32}2^{-q}$ and the straddling of $[-\eta,\eta]$.
- (b) $\Delta_1$ increases strictly from $\frac s2$ to $\frac{3s}4$, so the support of $\tau_0$ consists of record times. Then $\int|\phi'_{\rm dip}+\frac14|\ge\frac74$ gives $\frac7{256}$ per shell.
- *Local fix.*
  - The shells used are $q=5,\dots,K_\varepsilon-1$, but shell $K_\varepsilon-1$ is $s\in[2^{-K_\varepsilon},2^{1-K_\varepsilon})$, and $R$ requires $s\ge\varepsilon\ge2^{-K_\varepsilon}$. For non-dyadic $\varepsilon$ this shell can be nearly empty.
  - So the proof gives $\frac{K_\varepsilon-6}{32}$ and $\frac{7(K_\varepsilon-6)}{256}$, or the stated constants for $\varepsilon=2^{-K}$. The conclusion is unchanged.
- *Cosmetic points.*
  - $T(x_1,x_2)=(x_1-\frac12x_2,-x_2)$ is not well defined on $\mathbb T^2$, since $x_2\mapsto x_2+1$ shifts $x_1$ by $\frac12$. It is a measure-preserving involution once a representative $x_2\in(-\frac12,\frac12]$ is fixed, which is all the proof uses (only $R$ matters). Please do not call it smooth.
  - "$\Delta_2(1)=36s$" ($37s$ in (b)) is the lifted displacement. On the torus it wraps when $s>\frac1{72}$. Since $A_2$ is reached when $\Delta_2=4s\le\frac18$, before any wrap, nothing changes.
- *Meaning.*
  - Construct §14.4 item 2 is a heuristic, so these are obstructions to two natural ways of bounding the long-edge term, not refutations of proved claims.
  - Both flows have $m_{\rm sh}\le1$ and do not mix.

*Part 3 (correct).*
- On the core, $w_p=\nabla^\perp H_p$ is steady.
- $H_p$ is homogeneous of degree $2$, so the period is $\frac{d}{dc}|\{H_p<c\}|=2|G_p|$ for every level, and the quarter-turn symmetry gives $X_{T_q}=R_{\pi/2}$ (`refs/sweeping-parallel-bands.tex`, Lemma turn).
- The level curves are convex, so the direction $e$ turns monotonically. Its total turning is $2\pi$ per period, split equally among the four quarters by symmetry, hence exactly $\frac\pi2$ (and $\pi$ per half turn after a diagonal rescaling).
- Area preservation then gives (13.4).
- In Theorem 1 of the reference with $B=J=n$, the squares turned at each of the $J$ widths tile the torus, and the non-core area can be made $<\eta$.
- *Meaning.* In the sharp construction, the resets are paid by spatial turning of the shear direction, of the order of the cost. Theorem 12.1(2) bounds that turning by $|D_xb|_F$, so this is consistent with construct Theorem 14.2. Any proof of (S1) must charge such resets to $|D_xb|$ itself, not to its rank-2 part.

### 109. Proposition 13.2 (lines 3725–3756): Correct after a stated local fix

*The estimates are correct.*
- $D\widehat X_t$ has nonnegative entries, since the matrix ODE has nonnegative off-diagonal coefficients.
- $\dot W_x\le(1+W_y)c_H$, and Gronwall gives $W(1)\le4e^A$.
- The four integrals $\int F_x$, $\int F_y$, $\int G_x$, $\int G_y$ are each $\le W_x$ or $W_y$, so the total is $<8e^A$.
- Radial integration over $B_{r/2}(m)\subset B_r(\hat u)$ gives $\frac2\pi\int_{B_r}\frac{|D\widehat X|}{|w-\hat u|}$, and dyadic annuli give $\le4\pi rM_2$. So $|\widehat X\hat u-\widehat X\hat v|\le8r(M_2(u)+M_2(v))$.
- *Far pairs.* The ratio is $<2\sqrt2<3$. Since $\widehat X(z+(1,1))-\widehat X(z)$ is constant, the lifted $\infty$-distance is $<4e^A$.
- Vitali with constant $9$ and the layer-cake integral give $\int\log(1+16M_2)\le1+\log(1+1152e^A)<8.1+A$.
- *Monotonicity of the displacement.* In quadrants I and III both $|\Delta_i|$ are nondecreasing. In quadrants II and IV both are nonincreasing until the displacement leaves. So the supremum of $d_\infty$ over time is attained at $t=0$ or $t=1$, and $2^{m^{\rm lift}_{\rm sh}}\le$ the final ratio.
- So (13.5) and (13.6) hold.

*Local fix (scope).*
- A smooth periodic shear $g(t,\cdot)$ on $\mathbb T$ has $\int g'=0$. So $g'\ge0$ forces $g'\equiv0$.
- The hypothesis therefore holds only for lifted fields with $g(y+1)=g(y)+c$, $c>0$, such as the shears that realize cat maps. These are not velocity fields on $\mathbb T^2$, and their "cost" is not the torus cost.
- In particular, the parenthetical "all compactly supported monotone patches away from return ramps" is not covered: on $\mathbb T^2$ every such patch has a return ramp, where $g'<0$. The same goes for the claim to explain the monotone families of construct §14.4, all of which are torus flows with return ramps.
- Also, $m^{\rm lift}_{\rm sh}$ is not the $m_{\rm sh}$ of (Q0).
- The final sentence of the statement, the folding sawtooth cat map with $\|DX_1\|_{L^1}\ge\frac1{K^2}\phi^{2K}$ at cost $4$, is not proved; it is only tested numerically (Test 4). Please move it to a remark.
- With these changes, the proposition is a correct heuristic: monotone pieces cost only $\log\|DX\|_{L^1}\lesssim A$, and a violation of (Q0) needs folding. It does not apply to torus flows as stated.

### 110. §13.3 [NUMERICAL] and the §14 summary

- I recompiled (`-Werror`) and reran `scripts/test_sec13_coarea_monotone.c` (under 1 s). Every number reproduces:
  - $0.563232$;
  - the values of Test 2;
  - the turning ratio $1.00000000$ for all $p$, and the rank-2 integrals $2.72070\to0.55319$;
  - $\|D\widehat X_1\|_{L^1}=2.5692,3.3016,5.4245$;
  - the folding values.
- Test 2 does not simulate the flows. It re-evaluates the proof's arithmetic at dyadic $\varepsilon=2^{-K}$, where the shell issue of item 108 does not arise.
- *§14, row 1.* "Resolving (Q0) ... (equivalently bounding $\int\log^+\Lambda^{\rm pt}_{\rm conc}$ ... for pure $S_V+S_H$)": by Theorem 12.3 that bound is (S1) restricted to pure shear flows. (Q0) implies it, but the converse is not shown. Not graded.

*Addendum 2026-11-27 00:07 EST (00:06 version of §13).*
- **Theorem 13.1, Part 2: the local fix of item 108 is made.**
  - $R$ now uses $s\ge\frac\varepsilon2$, and $2^{-K_\varepsilon}\in[\frac\varepsilon2,\varepsilon]$, so every shell $q=5,\dots,K_\varepsilon-1$ lies in $R$, and $r_0=2s\ge\varepsilon$ still holds. The dipole now sits in $(-\frac\varepsilon4,\frac\varepsilon4)$, below $s$.
  - $|\Delta_1(t)-\Delta_1(0)|\le|\int_0^th|\le\frac\varepsilon{32}$, correctly using $g_0\in[0,1]$.
  - The vertical separation is now handled as a lifted quantity crossing $4s\le\frac18$ before any wrap.
  - I rechecked (13.2) and (13.3): correct as stated. **Verdict: Correct.**
  - *Remaining cosmetic point:* line 3671 still calls $T$ a "smooth area-preserving involution" of $\mathbb T^2$. It is measure-preserving but not continuous on $\mathbb T^2$, though it is smooth on $R$, the only region used.
- **Theorem 13.1, Part 1: new upper bound (Correct).**
  - The long-edge sum now also requires the crossing condition, and starts at $q\ge4$ (since $|I_\alpha|+|J_\beta|\le1$).
  - For a crossing pair, the arc $\gamma$ splits as $\subset\bar I_\alpha\cup\bar J_\beta$, so it contains exactly one point of $\partial S_\lambda$. Hence the inner sum is at most $|\mathbf 1_S(v)-\mathbf 1_S(u)|$, whose $\lambda$-integral is $|g(v)-g(u)|=M'_1$ on the record set.
  - Integrating over $E^{\rm rec}_r$ gives $\le2^q\cdot2r_r<4$ per reset.
  - So (13.1) is **two-sided**: $\iint m_{\rm sh}\,d\mu-8A\le$ [long-edge term] $\le4\iint m_{\rm sh}\,d\mu$. As item 108 said, the reduction loses nothing beyond what (Q0) allows; now this is proved.
- **Part 3:** the orientation-preserving rescaling and the period $2|G_p|$ are now stated. Correct.
- **Proposition 13.2:** the statement is unchanged, so the local fix of item 109 is still open (the scope parenthetical and the unproved folding contrast). The proof edits (the nonnegative variational ODE, the constancy of $\widehat X_1(z+(1,1))-\widehat X_1(z)$, and finite greedy Vitali) are fine.

## Entry 28 — 2026-11-27 00:16 EST (snapshot of `research.md` as of 2026-11-27 00:15, 3861 lines)

New: Theorem 13.3 (§13.3, lines 3764–3840). The numerics are now §13.4, with tests 5–6. Proposition 13.2 and Theorem 13.1(2) are revised. Top priority: Theorem 13.3 is partial progress on (Q0), and hence on (S1). **It does not prove (Q0) or (S1), and §13 claims no construction of cost $o(L/\log L)$.**

### 111. Theorem 13.3(1) (lines 3768–3815): Correct

- With $f$ the clamped $F_V-F_V(0)$ and the shear $w_1=F_H(y)-x$ (Jacobian $1$), a point of $\Omega_{++}$ with witnesses $(u,v)$ satisfies $u\le F_H(v)-w_1$.
- So $G(v)-v\ge(1+\eta)f(u)-v>(1+\eta)f(x)-y=G(y)-y$. The strict inequality uses $(1+\eta)(f(u)-f(x))\ge(1+\eta)(v-y)>v-y$, and $G(y)=(1+\eta)f(x)$ because $F_H(y)-w_1=x$. So $y\in E(w_1)$.
- The rising-sun lemma gives $|E(w_1)|\le G(L_2)-G(0)=(1+\eta)(f(B_1-w_1)-f(B_0-w_1))$.
- Integrating over $w_1$ gives $\int_{B_0+R}^{B_1+R}f-\int_{B_0-R}^{B_1-R}f=A_HA_V$.
- Two step functions saturate the bound: take $(x,y)\in(x_0-A_H,x_0)\times(y_0-A_V,y_0)$ with $u=x_0$ and $v=y_0$.
- The 00:14 revision (continuous $F$, explicit clamping and $R$) is cleaner than the 00:08 version.
- This is a genuinely two-parameter rising-sun lemma with constant $1$: the strong maximal function would lose $\log\frac1{A_VA_H}$. New as far as I can tell.

### 112. Theorem 13.3(2)–(3) (lines 3768–3840): Correct

*(2a) Fibre upcrossings.*
- $\phi_x$ has degree $1$, so $N_+=1+N_-$ at regular values. Hence $|G_x|\le2|E_x|+2\int_{\{\phi_x'<0\}}|\phi_x'|$.
- $|B_x|\le2\int_{B_x}|g_2'h_1'|$, and $|\phi'_x|<|g_2'h_1'|$ where $\phi_x'<0$.
- Integrating in $x$ with $X=x+h_1(y)$ gives $4a_2b_1$.

*(2b) The torus version of (1).*
- Halving each interval gives $4$ sign quadrants. In each, $D\le F_1(x+r)-F_1(x)$ and $r\le F_2(y+D)-F_2(y)$ with $F_i'=2c_if_i$, which is the set $\Omega_{++}$ after unrolling to $[0,1+R_1]\times[0,1+R_2]$.
- An averaged origin keeps the overhang mass $\le R_iA_i$. Total: $16c_1c_2(1+R_1)(1+R_2)A_1A_2$.

*2-step flows.*
- $I\ge r_0$, $D\le r_0+I\le2\int_{u_1\pm r_0}f_V$, and $r_0\le\int_{y_1\pm D}f_H$. Also $D>0$ (otherwise the last integral vanishes).
- $(u_1,y_1)$ is an area-preserving image of $u$. So the bound is $60A_VA_H$.

*4-step flows.* I checked all four cases.
- The cases are exhaustive: $I_1+I_2\ge r_0$, so $\max(I_1,I_2)\ge\frac{r_0}2$.
- The constants are $(3,2,\frac14,\frac12)$, $(3,3,\frac38,\frac12)$, $(4,3,\frac38,\frac12)$ and $(4,2,\frac14,\frac12)$, with $D_3\le r_0+I_1+I_2\le4\max(I_1,I_2)$.
- In cases 2 and 3, the arc at the start of the next epoch has length $<\tilde r=\frac32r_0$.
- In case 4, $y_3=\bar\phi_{u_1}(y_1)$ with $h_1=\int_{H_1}g_H$ and $g_2=\int_{V_2}g_V$, so (2a) applies.
- The sum is $180a_1b_1+328a_2b_1+432a_2b_2+480a_1b_2\le480A_VA_H$.
- $m_{\rm sh}\le3$: no reset completes in $V_1$, and at most one completes per later epoch, because the other coordinate is frozen there.

*(3) Single-epoch resets.*
- In a vertical epoch $V_k$, at most one vertical-first reset can meet $V_k$. If $\sigma_r$ lies in or after $V_k$, then $\tau_{r+1}=A_1$ lies after $V_k$, since $\Delta_1$ is frozen there.
- $\Delta_1<2r_r$ on $[\tau_r,\sigma_r)$, so a gain of $\frac12r_r$ forces the average of $F_{V,k}$ over an interval of length $4r_r$ to be $\ge\frac18$.
- The weak (1,1) constant $2$ holds on the circle (the uncentred one-dimensional maximal function has constant $2$ by the rising-sun lemma). This gives $16a_k$.

*What this gives for (Q0).*
- Since $m_{\rm sh}\le\#$epochs, (Q0) is trivial for a bounded number of epochs at cost $A\gtrsim1$. The content of (2) is the **quadratic smallness** at small cost: completing a reset needs a vertical and a horizontal contribution, each of positive size relative to $r_0$, at the same scale.
- With (3), (Q0) reduces to resets whose doubling is assembled from many epochs, each contributing less than $\frac12r_r$. Extending (2) from 4 epochs to arbitrarily many is the open step.
- (Q0) is not proved. Nothing here bears on cheaper mixing.

### 113. Revisions at 00:14 and §13.4 [NUMERICAL]

- **Proposition 13.2: the local fix of item 109 is made.**
  - The statement is restricted to lifted fields with $g_i(s+1)=g_i(s)+c_i$, $c_i\ge0$, and notes that every torus shear has return ramps.
  - $m^{\rm lift}_{\rm sh}$ is marked as distinct from $m_{\rm sh}$.
  - The folding contrast is now a remark, illustrated numerically.
  - **Verdict: Correct.**
- **Theorem 13.1(2):** $T$ is now a Borel measure-preserving involution with a fixed representative, smooth off one line. My cosmetic point is resolved.
- I recompiled (`-Werror`) and reran `scripts/test_sec13_coarea_monotone.c` (6 tests, 1.3 s). Every number reproduces:
  - Test 5: single spike $1.000000$, hill-climbing maximum $0.941308$;
  - Test 6: upcrossing ratio $0.295195$, and $\mu_2/(A_VA_H)=0.2246,0.2045,0.2188$, $\mu_4/(A_VA_H)=0.0901,0.1065,0.1151$.

## Entry 29 — 2026-11-27 00:59 EST (snapshot of `research.md` as of 2026-11-27 00:53, 4093 lines)

New: §14 (lines 3854–4084): Theorem 14.1 (toward (Q0)) and Theorem 14.2 (a conditional route to (S1)). The old summary is now §15. Top priority. **§14 proves neither (Q0) nor (S1), and claims no construction of cost $o(L/\log L)$.** Both theorems are correct; each reduces the problem to an open hypothesis.

### 114. Theorem 14.1 (lines 3881–3968): Correct

*Part 1.*
- At most $\lfloor A\rfloor$ resets contain an interior block endpoint, since the open reset intervals are disjoint. Every other reset sits in a unique smallest dyadic cost-time interval, whose midpoint lies inside it. So each pair has at most one reset per interval.
- *Horizontal-first case,* with $r:=2r_r$ and $D:=\max\Delta_1$: we have $\Delta_2\le r$ and $\Delta_1\le D$ on the segment, $\Delta_1(\tau_r)\le\frac D2$ and $\Delta_2(\tau_r)\le\frac r2$.
  - So $\frac D2\le\int|g_H(X_{t,2}v)-g_H(X_{t,2}u)|\le\mathcal G_{H,I}(X_au;r)$.
  - And $\frac r2\le\mathcal G_{V,I}(X_au;D)$.
  - The vertical-first case is symmetric. This gives (14.1).
- Under the hypothesis, $\sum_j A(I)\varphi(A(I))\le\varphi(2^{-m})$, since $a\varphi(a)$ is nondecreasing. And $\sum_m\varphi(2^{-m})\le\varphi(1)+\frac1{\log2}\int_0^1\frac{\varphi(a)}a\,da$.
- (LRS) is a sufficient condition. Whether it is also necessary for (Q0) is not discussed.

*Part 2.*
- Passing to the comoving frame changes neither $m_{\rm sh}$ nor the $\mathcal G$'s. Poincaré gives $\|\tilde g\|_\infty\le\frac12\|g'\|_1$, so the drifts are $\le\frac12A$.
- *(14.2).*
  - $D\le2A_H$ and the $x$-drift is $\le A_H$, so $r\le\widetilde R(X_{t,1})$ with $\int\widetilde R\le12A_HA_V$.
  - Integrating along the flow at each time gives $24A_H^2A_V$, and Markov's inequality at $\frac14A_H$ gives $96A_VA_H$ per case.
- *(14.3).*
  - $\mathcal G_H\le F_H(z_2,r)\le4rM(f_H)(z_2)$, and the $x$-trajectory stays within $F_H$ of $z_1+H_0(t,z_2)$.
  - So $\frac r2\le\int_{z_1\pm D_*}\tilde f_{V,z_2}\le24rM(f_H)(z_2)M(\tilde f_{V,z_2})(z_1)$.
  - The weak (1,1) inequality in $z_1$, then in $z_2$, gives $S(1+\log^+\frac1S)$ with $S=192A_VA_H$.
- *(14.4).* $S_{m,j}<48\cdot4^{-m}$ and $1.386m-2.871\le1.4(m-2)$. Hence $2(7+33.6)=81.2$ per block (conservative for $m\le2$).
- *Meaning.* With (14.1), (Q0) reduces to the regime $V_{1,I}>D$, $V_{2,I}>r$: particles that drift farther than the witnessing scales in both directions, for example riding resonant jumps.

*Part 3.*
- (a) The three events, each with constant $\frac16$, $\frac17$ or $\frac16$, are exhaustive. Event (iii) is Theorem 13.3(2a) with the roles of $(x,y)$ swapped and $(h_2,g_2)$ in place of $(g_2,h_1)$. Total $\le12A_VA_H$.
- (b) $s=\frac K{9.5}$. On the surviving set ($\ge0.12\eta^2=\frac{3\delta^2}{K^2}$), $\partial_yY_4=1-s^2-s^4<-s^4$, which gives $3.6\cdot10^{-4}\delta^2K^2$.
- This obstruction kills naive iteration of the $L^1$ upcrossing bound. It is not a counterexample to anything, since the flow has $m_{\rm sh}\le5$.

### 115. Theorem 14.2 (lines 4005–4075): Correct (a conditional reduction)

*Part 1(a).* All four triggers are continuous in $(\omega,t)$, so $\{\tau_\omega>T\}$ is open and $\omega\mapsto\tau_\omega$ is lower semicontinuous. A supremum over a dense set equals the full supremum. For $\omega_0\parallel\Delta(\tau_r)$, every trigger needs time $\ge\frac1{20M_b}$, which bounds $m_{\rm hyb}$.

*Part 1(b).* Each turning reset uses $\frac1{10}$ of the pair's turning integral over disjoint segments. Also $|(b\cdot\nabla)n|=|\kappa_e||b|\le|D_xb|_F$ (Theorem 12.1(2)), and the marginals are at most Lebesgue. So the count is $\le20A$. Cap resets end the recursion, so there is at most one.

*Part 1(c), the key estimate (I checked it in detail).*
- *The fixed direction.* Take a limit direction $\omega_*$ of a maximizing sequence. On the whole segment, $|\Delta^{(\omega_*)}_\perp|\le2r_r$, $d\le\frac18$ and $\int\gamma_{\omega_*}\le1$, by the strict inequalities at $\omega_n$ and continuity.
- *The identity.* $(b(X_tv)-b(X_tu))\cdot\omega=(b(X_tv)-b(q_v))\cdot\omega+(b(q_u)-b(X_tu))\cdot\omega+\int_0^L\partial_\omega(b\cdot\omega)(q_u+\xi\omega)\,d\xi$.
- *First two terms.*
  - $|q_v-\widehat X_tv|\le\frac{\sqrt{82}}4r_r<\rho_*=8\cdot2^{-k}=4\cdot2^{-(k-1)}$, which is the radius in $R_{2^{-(k-1)}}$ (balls $B_{4\rho}$ in Theorem 11.1).
  - Radial integration over the square, an isometric image of $(\eta,\sigma)$, gives $\frac4{r_r^2}\frac{\rho_*^2}2\,2^{-(k-1)}R\le256r_rR$, since $2^{-k}\le r_r$.
- *Third term.* Substituting $\tilde\xi=\eta+\xi$ leaves at most $\frac12r_r$ of $\eta$ per point, so the average is $(L+\frac12r_r)\gamma_\omega$.
- *Conclusion.* So $|y'|\le256(R_u+R_v)+\gamma_\omega y$ with $y(\tau_r)\le\frac32$. Gronwall with $\int\gamma\le1$ gives $|\Delta|\le r_r(e(1.5+256\mathcal R_*)+2)<700r_r(1+\mathcal R_*)$, and the same holds for $d_\varepsilon$.
- **This between-reset bound holds for every smooth divergence-free flow.** It is the substantive new step: a transverse factor-2 trigger, together with a tube average of $\partial_\omega(b\cdot\omega)$, controls stretching linearly in the dyadic Riesz quantities, with no assumption on the structure of the flow.

*Part 1(d).*
- The formula $\omega^TD_xb\,\omega=\cos2\alpha\,(e\cdot\nabla v)+\frac12\sin2\alpha\,(n\cdot\nabla v+\kappa_ev)$ is right.
- (i) (steady shears, $\omega=e_0$) and the trigger facts in (ii) are right.
- *Precision points.*
  - (ii) says this "reduces (H-COUPLE) directly to (Q0)". What is shown is $\tau_{r+1}\ge\min(\tau_{\rm cap},\max(A_1,A_2))$ with **Euclidean** $r_r$ and a restart at $\tau_{r+1}$. Such a partition is not the $m_{\rm sh}$ of (Q0), which uses $d_{\infty,\varepsilon}$ and restarts at $\max(A_1,A_2)$. On pure shear flows (H-COUPLE) is therefore a (Q0)-type statement, but no equivalence with (Q0) is proved.
  - (iii) and (iv) are qualitative. (iv) correctly lists the behaviour of the triggers on the vertical shears and on the $H_p$ turns of the construction. It does **not** bound $m_{\rm trans+tube}$ on `refs/sweeping-parallel-bands.tex`, which (H-COUPLE) needs there. Plausibly each turn passage adds $O(1)$ transverse or tube resets, at transitions between a turn and a vertical shear, but this is unchecked.

*Part 2.*
- $M_{\rm pair}\le22+C_{\rm hyb}$.
- Theorem 11.1(1) with $C_1=700$, $p=1$, $q=0$, together with monotonicity of $x(1+\log(1+\frac cx))$, gives $13(22+C_{\rm hyb})(1+\log L)$, using $1+\log700+\log(1+4.57L)\le9.3+\log L$.
- Theorem 11.1(3) then gives (14.8) and (14.9).

*Meaning.*
- (S1) and the sharp bound now follow from one counting hypothesis, (H-COUPLE), for an explicit reset rule. It contains (Q0) in Euclidean form, and adds oblique and rotating shears through the tube trigger. Turning is budgeted by $20A$, which is the right charge for the miter joints of the construction (Theorem 13.1(3)).
- Whether (H-COUPLE) is true is open, and it is at least as hard as (Q0).
- Check against the construction: (H-COUPLE) must hold on `refs/sweeping-parallel-bands.tex` for this route to survive, since (S1) is sharp there. That is plausible but unverified (see the precision points under (d)). I recommend verifying it next, numerically or by proof.

### 116. §14.3 [NUMERICAL]

- I recompiled (`-Werror`) and reran `scripts/test_sec14_multiepoch_coupling.c` (under 1 s). Every number reproduces:
  - tail $32.0877$ and $78.1754$ per block;
  - the measures of the jump-riding and folding boxes, for example $0.0176\le0.352$ and $1.0000\le18.75$;
  - $48$ resets with $0$ inclusion violations;
  - the $L^1$ values $0.277,1.362,332.416$ and bad-set areas $0.002256,0.000564,0.000141$;
  - (a) $1.7\cdot10^{-15}$; (b) $m_{\rm strip}=0$ and $m_{\rm hyb}=4$, maximal segment $2.717$; (c) $31$ turning resets for each $p$.
- The $31$ resets per quarter turn match $\frac{\pi}{1/10}$ for two particles each turning $\frac\pi2$.
- The $L^1$ values exceed the lower bound because the return ramps (slope $\approx-20K$) also contribute.

## Entry 30 — 2026-11-27 01:43 EST (snapshot of `research.md` as of 2026-11-27 01:41, 4309 lines)

New: §15 (lines 4086–4300). Theorem 15.1 is toward (Q0); Theorem 15.2 refutes (H-COUPLE) and repairs it. The summary is now §16. The wording of Theorem 14.2(d)(ii) is changed as I asked in item 115. Top priority. **§15 proves neither (Q0) nor (S1), and claims no construction of cost $o(L/\log L)$.** Theorem 15.2(1) **refutes the hypothesis (H-COUPLE)** of Theorem 14.2; it does not refute (S1).

### 117. Theorem 15.1 (lines 4112–4230): Correct after a stated local fix

*Part 1 (correct).*
- $d_k\le\frac1{16}$, so the lifts never wrap, and $X_{t,1}(z)\in\widetilde I_i$, $X_{t,2}(z)\in\widetilde J_j$ on the tile.
- The vertical deviation from the reference displacement of the tile corner is $\le a_V(i)$, since both $x$-trajectories stay in $\widetilde I_i$.
- When $r\ge a_V(i)$:
  - $[X_{t,2}\pm r]\subset[z_2+\bar y(t)\pm2r]$, so $\frac D2\le4rM(\tilde f_H)(z_2)$.
  - The $x$-trajectory stays within $4rM(\tilde f_H)$ of $z_1+\widehat H_0(t,z_2)$, so $\frac r2\le24rM(\tilde f_H)(z_2)M(\tilde f_{V,z_2})(z_1)$.
- Weak (1,1) on $\mathbb R$ in $z_1$ and in $z_2$ gives $h_xh_y\psi(S_{ij}/h_xh_y)$. $\psi$ is concave, $C^1$ and nondecreasing, and the intervals have multiplicities $2$ and $3$, so Jensen gives $\psi(1152A_VA_H)$.
- The dyadic count: $S_m=288\cdot4^{-m}$, $63+100.8=163.8$.
- The construction is invariant under tiling, since $d_k$, $h$ and the tile costs all scale with $N$. This is what lets Part 1 reach arbitrarily small $r,D$.

*Part 2 (correct).*
- Case $r\le s_2$: Markov's inequality on $\int\mathcal G_H(z;s_2)=2s_2A_H$ gives $4A^{7/6}$.
- Case $r>s_2$: at most $\frac{2A_V}{s_2}$ columns and $\frac{2A_H}{s_1}$ rows qualify, each tile has area $<36d_1d_2$, total $\le36A^{7/6}$.
- Doubling for the symmetric cases gives $80A^{7/6}$, and the dyadic sum is $63+366.6$.

*Part 3: the main steps are correct, and a local fix is needed.*
- Through $w=X_{t_m,a}(z)$, $\mathcal G_{V,J_m}$ and $\mathcal G_{H,J_m}$ become one-dimensional integrals around $w_1$ and $w_2$. The convexity and Markov step with weights $\theta_m$ is right, giving $\frac{64A}{c_0^2}\sum\frac{a_mb_m}{a_m+b_m}$.
- *Local fix.* The bound $|\{H_m>\lambda\}|\le\frac{16a_mb_m}{\lambda^2}$ applies the **interval** inequality (13.7) to periodic data on $\mathbb T^2$.
  - Theorem 13.3(2b) does this by unrolling to $[0,1+R_1]\times[0,1+R_2]$, which costs $(1+R_1)(1+R_2)$, here $(\frac32)^2$ since $r,D\le\frac12$. That gives $\frac{36a_mb_m}{\lambda^2}$.
  - Constant 1 on the circle would need an extra argument: for large masses the rising-sun set can be the whole circle.
  - With 36: (15.4)–(15.5) become $\frac{144A}{c_0^2}\sum\cdots\le\frac{36}{c_0^2}A^2$, the measure at $c_0=\frac14A^{1/4}$ is $576A^{3/2}$, and (15.6) becomes $\le309+310A$ (per block $63+72/(1-2^{-1/2})<309$).
  - Nothing qualitative changes. Please cite Theorem 13.3(2b), or prove the circle version.

*What remains of (Q0).* The residual is the conjunction stated after the proof: high drift both globally and inside the tiles, scales below $A^{1/3}d_*$, and gains in $V$ and $H$ that are separated in time. The script's residuals ($0$ on 7 of 8 runs, $6.5\cdot10^{-4}$ on one) are consistent with this.

### 118. Theorem 15.2 (lines 4241–4286): Correct

*Part 1, the counterexample to (H-COUPLE).*
- *The flow.*
  - $b_N=F'(\eta)(-1,-\cos2\pi Nx)$, and I checked $M$ entry by entry.
  - The cost $C_{\rm rib}$ does not depend on $N$: $(x,y)\mapsto(u,\eta)$ has Jacobian $N^2$, and $N$ periods appear.
- *The constant $c_{\min}$.*
  - $\omega^TM\omega=P_\theta F''+Q_\theta F'$. Pairing $\eta$ with $1-\eta$ ($F''$ even, $F'$ odd) gives $\ge|P_\theta|\int|F''|$, and $\int|F''|\ge8$ since $\max F'\ge2$.
  - $\|P_\theta\|_2^2\ge\frac3{32}$ and $\|P_\theta\|_\infty\le\frac{\sqrt5}2$, so $c_{\min}\ge\frac3{2\sqrt5C_{\rm rib}}$.
- *The pairs.*
  - On the strips $R_k$, the pairs $(u,u+(2^{-k},0))$ are stationary, with $r_r\equiv2^{-k}>\varepsilon$.
  - The tube contains $B_{r_k/4}(u)$, which contains the ribbon over an $x$-interval of length $\frac38r_k$, at least $\frac14Nr_k$ periods. So $\gamma_\omega\ge\frac{c_{\min}}32^k$ for every $\omega$, and Trigger 3 fires $\gtrsim2^k$ times.
  - Summing gives (15.7). For fixed $\varepsilon$, take $N\approx64/\varepsilon$: the count is $\gtrsim c_{\min}L$, unbounded.
- *(S1) for the ribbon (the 01:41 audit).* $\Phi_N$ is a 2-bi-Lipschitz area-preserving shear conjugating the flow to a single horizontal shear of variation $\le1$. So $E_\varepsilon<4$ for every $\mu$. The ribbon is a counterexample to the reset count only.

*Part 2, the repair.*
- (a) Lower semicontinuity, measurability, the minimal segment time ($\log\frac32/M_b$ at $\omega_0\parallel\Delta$), and the budget $1+20A$ carry over.
- **(15.8)** holds. At $\tau'_{\omega_{n_j}}$, either $|\Delta_\perp|=2r_r$, or Trigger 3' reaches $1$ for the first time. In the second case the integrand is positive just before, so $\phi_{\rm ramp}>0$ and $|\Delta_\parallel|\ge\frac32r_r$. Triggers 2 and 4 cannot have fired, since they do not depend on $\omega$. Also $d=|\Delta|$ while $d<\frac18$.
- (b) If $L\le2r_r$ at the end, then $|\Delta|\le4r_r$. Otherwise, from the last time $t_*$ with $L=2r_r$, $\phi_{\rm ramp}\equiv1$, so $\int_{t_*}\gamma\le1$. Gronwall from $y(t_*)=\frac52$ gives $r_r(2.5e+1.5+256e\mathcal R_*)<700r_r(1+\mathcal R_*)$.
- (c) is as in Theorem 14.2(2).

*Meaning.*
- Each transverse or tube reset now needs a genuine expansion by $\frac32$ since the last reset. Because $r_r$ remembers the last reset, oscillations that expand and contract a pair are not counted repeatedly.
- (H-COUPLE') thus counts episodes of gross expansion. It is a natural (Q0)-type conjecture, and it is open.
- The numerical audit of the construction is at small parameters ($B=4$, $J=2$, 96 pairs). It finds $m'_{\rm trans+tube}/A\le1.2\cdot10^{-4}$, partial evidence for the check I asked for in item 115. A proof for the construction is still missing.

### 119. Correction to my item 115 and to the status notes

- In item 115 and in the 00:59 status note I called (H-COUPLE) "open, at least as hard as (Q0)". It is **false** (item 118).
- I did not test Trigger 3 on stationary pairs next to a fine ribbon, where the $\frac14r_r$ padding of the tube turns $\gamma_\omega$ into a maximal average at scale $r_r$.
- My verdict on Theorem 14.2 (Correct, as a conditional reduction) stands: every statement in it is true. But Part 2 is vacuous, and Theorem 15.2(2) supersedes it.
- I have marked this in the Theorem 14.2 row and in the status notes of all three reports.

### 120. §15.3 [NUMERICAL]

- I recompiled (`-Werror`) and reran `scripts/test_sec15_subregime2d.c` and `scripts/test_sec15_hcouple_audit.c` (under 1 s each). Every number reproduces:
  - the sums $153.74$, $429.63$, $172.25$;
  - the eight runs on the remaining regime, with residuals $0$ or $0.00065$ and $|\Omega_{\rm Lag}|/(A_VA_H)\in[5.63,14.82]$;
  - $C_{\rm rib}=28.41145$, $c_{\min}=0.20496$, the tube minima $3.6203$ and $6.8603$;
  - the saddle stretch $54.49$ with $m'_{\rm hyb}=2$;
  - $m'_{\rm trans+tube}=0$ on single turns;
  - the full audit $0.000$ and $0.052$.
- The values of $\mathbb E[m_{\rm trans+tube}]$ at $N=2^{50}$–$2^{400}$ come from the formula $\frac{c_{\min}}{48}(K_N-4)$, not from simulation.
- Test 1 prints the thresholds $160$, $590$, $190$ rather than the stated $164$, $430$, $173$. The computed sums satisfy both. The Part 3 sum would need $309$ after the fix in item 117.

## Entry 31 — 2026-11-27 02:12 EST (snapshot of `research.md` as of 2026-11-27 02:08, 4468 lines)

New: §16 (lines 4302–4459), with Theorems 16.1 and 16.2. The summary is now §17. Theorem 15.1 Part 3 is revised as I asked in item 117. Top priority. **§16 proves neither (Q0) nor (S1), and claims no construction of cost $o(L/\log L)$.** Theorem 16.2(2) **refutes (H-COUPLE')**, the repaired hypothesis of Theorem 15.2. The flow used there satisfies (S1).

### 121. Theorem 15.1, revised (Part 3): Correct

- The proof now unrolls to $[0,\frac32]^2$, as in Theorem 13.3(2b), with the factor $(\frac32)^2$. This gives $\frac{36a_mb_m}{\lambda^2}$ and $\frac{36}{c_0^2}A^2$, hence $576A^{3/2}$.
- The dyadic sum: levels $m\le6$ are capped at $1$, since $576\cdot2^{-9}>1$ at $m=6$. So $127+576\sum_{m\ge7}2^{-m/2}=127+72(\sqrt2+1)<301$. Correct, and better than my estimate of $309$.
- §15.3 now says that the large-$N$ values in Test 1 are evaluations of the formula.
- **Verdict: Correct.**

### 122. Theorem 16.1 (lines 4323–4360): Correct after a stated local fix

*Part 1.*
- In Steps 1–2 of Theorem 15.1(1), $a_V(i)$ entered only through $|\widehat X_{t,2}(z)-(z_2+\bar y(t))|\le r$ at the point $z$ itself, which is exactly the hypothesis $\delta_V(z)\le r$.
- $\tilde f_H$ and $\tilde f_{V,z_2}$ depend only on the tile and on $z_2$, so the rest of the proof is unchanged.
- $\delta_V\le\int{\rm osc}\,g_V\le a_V(i)$, so the set covered is larger. Correct.

*Part 2(a).* In the comoving frame, $X_{s,1}$ stays within $\frac12A_H$ of $X_{t,1}$. Area preservation and Tonelli give $(|I_0|+A_H)A_H$. Correct.

*Part 2(b): the mechanism is correct, one constant is not.*
- $\Phi_v(1,\cdot)=1$ on $[0,\delta^3]$ (after widening) and $|\{U_1=V_1=1\}|\le2\delta^3$ are right.
- But $W_1(z)=\min(1,\int|g_H'|)$ collects $|g^{(1)\prime}|$ **and** $|g^{(2)\prime}|$ along each trajectory. On a fibre not touched by $V_1$, $\Phi_v(1,x)=\int_y\min(1,|g^{(1)\prime}|+|g^{(2)\prime}|)$. This is $\ge\delta+\delta(1-O(\delta))$ (from $S_0$ and the teeth of $H_2$) and $\le{\rm TV}(g^{(1)})+{\rm TV}(g^{(2)})\le4\delta$.
- So $\int\Phi_v^2\approx4\delta^2$ to $16\delta^2$, not $\le2\delta^2$.
- *Fix:* replace $2\delta^2$ by $16\delta^2+O(\delta^3)$. The point (the $L^\infty$ norm of the fibre is $1$ while the $L^2$ norm is $O(\delta)$) is unchanged.

### 123. Theorem 16.2 (lines 4378–4449): Correct after a stated local fix

*Part 1 (correct).*
- For $\ell\in L(u)$, the time block of child $3$ of $Q^{(\ell-1)}(u)$ follows $u$'s own child block. The mass located at $c_i\in Q^{(\ell-1)}(u)$ lies in $B_{5\cdot2^{-\ell}}(u)$.
- Smaller scales come first, so the intervals are disjoint and chronological with $r_{j+1}\ge2r_j$. Each contributes exactly $1$, and $\mathbb P[\ell\in L(u)]=\frac34$.
- This is an abstract model of why counting by maximal averages fails even when the counted scales expand.

*Part 2 (the counterexample to (H-COUPLE')).*
- *The flow.*
  - The modified exchange strip $P_I$ lies at distance $\approx9\ell$, so the pairs start the doubling interval with horizontal offset $\approx10\ell$.
  - The ribbons sit at $x=t_k$, have total cost $C_{\rm amp}B=64C_{\rm amp}n$, and their supports have total preimage area $<10^{-3}$. So good trajectories never touch a ribbon.
- *Inside a doubling interval.*
  - The shears $S_t$ act only on $v$. So $L(t)=|\Delta_2|$ grows in steps $B\tau\le\frac\ell4$, from $\le2\ell$ to $>31n\ell$.
  - Trigger 2 does not fire, since the trajectories see only straight shears, and Trigger 4 does not fire, since $d<\frac1B$.
  - When $L\in[3\tilde r,4\tilde r]$, every $\omega$ that has not fired Trigger 1 has $|\Delta_\parallel|>\sqrt5\tilde r$, so the ramp equals $1$.
  - $|t-x_u|\le\frac74\ell<\frac{\tilde r}4$, so the ribbon crosses $B_{\tilde r/4}(X_su)\subset T^{(\omega)}_s$ in a chord of length $>0.32\tilde r$.
  - At least $\frac{\tilde r}{2B\tau}$ steps occur, so $\int\phi_{\rm ramp}\gamma_\omega\ge\frac{c_{\min}C_{\rm amp}}{22}=\frac{40}{22}>1$, and a reset is forced.
- *Local fix.*
  - To place $[3\tilde r,4\tilde r]$ inside the shell $[r_m,8r_m]$, the proof uses $\tilde r<\frac32r_m$ but also needs $\tilde r\ge\frac{r_m}3$, which is not shown. The last reset may have happened in the previous shell, at a scale near $\frac{r_m}8$, and the forced reset might then fall in shell $m-1$ and be counted twice.
  - The forcing argument itself gives the cleaner statement: once $L$ reaches $4\tilde r$, a reset has fired. So the next reset scale is at most $\sqrt{16+1}\,\tilde r\approx4.3\tilde r$ (the horizontal offset is $\le11\ell\le\tilde r$).
  - As $L$ grows from $11\ell$ to $31n\ell$, there are therefore $\ge\log(2.8n)/\log4.5$ resets per pair and width. The conclusion (16.5) holds with a smaller $c_*$.
  - Please replace the shell count by this chain argument, or count every second shell.
- The reduction to a unit-cost slice (the cut points hit expected mass $<\frac{C_3}{32}$) is right.
- *Meaning.*
  - A reset count bounded at unit cost cannot hold for any unsigned tube trigger: ribbons with zero net effect, sitting inside the tube but outside the trajectories, fire it once per shell of genuine expansion.
  - Here the expansion is real (by $\approx3n$ per episode). In (S1) it costs $\log n$ through the Riesz term, not through the reset count.

*Part 3 (correct).*
- (a) $(b(q_v)-b(q_u))\cdot\omega=\int_0^{\Delta_\parallel}\partial_\omega(b\cdot\omega)$ gives $\gamma^{\rm end}\le\gamma$. Using $\partial_\omega(b\cdot\omega)=-\partial_{\omega^\perp}(b\cdot\omega^\perp)$ and integrating in $\sigma$ gives the flux form (16.6).
- Equivalently, $\gamma^{\rm end}_\omega$ is the difference of the stream function at the four corners of the end squares, so it sees only the relative velocity at scale $r_r$ near the two ends of the tube.
- (b) In the decomposition, the average of the third term is now **exactly** $\pm(L+\frac12r_r)\gamma^{\rm end}$. So $|y'|\le256(R_u+R_v)+\gamma^{\rm end}y$, and with the ramp argument of Theorem 15.2(2b) the constant is $700$. Lower semicontinuity, the minimal segment time, the budget $1+20A$ and (15.8) carry over.
- On the ribbon flow, at $\omega=e_2$: both end squares lie at $x$ near $x_u$, so the shears give $0$. Each ribbon lies strictly inside $[x_u-\frac{r_r}4,x_u+\frac{r_r}4]$ (since $\frac74\ell<\frac{\tilde r}4$), so $\int F'=0$ gives $0$ too. Thus $\tau_{e_2}$ never fires during the doubling intervals, and $m^{\rm end}=0$ there.
- The stretching by a factor $\approx3n$ of these segments is then paid by $\mathcal R_*$: the jumps of $S_t$ lie within the Riesz balls of $v$, which gives $\mathcal R_*\gtrsim n$. This is consistent with (14.7).
- *Status of (H-COUPLE-END).* It is open.
  - Each counted reset needs a genuine expansion by $\frac32$ of the end-averaged separation, and the count must stay bounded at unit cost while the Riesz term carries the $\log L$.
  - The audit at $B=4$, $J=2$ ($m^{\rm end}\le0.0312$ on average) is consistent with this, but at very small parameters.
  - I recommend testing (H-COUPLE-END) on the construction at larger $B$ and $J$, and on the folding flows of construct §16, before building on it.

### 124. §16.3 [NUMERICAL] and a correction to the status notes

- I recompiled (`-Werror`) and reran `scripts/test_sec16_signed_hcouple.c` (under 1 s). Every number reproduces:
  - unsigned $m'=3,5,6,8$ for $B=512$–$32768$, and signed $m^{\rm end}=0$ with $\max\gamma^{\rm end}\le6.36\cdot10^{-8}$ (quadrature of an exact zero);
  - the saddle stretch $54.49$ with $m^{\rm end}_{\rm hyb}=2$ and maximal segment $5.608$;
  - the remaining regime $0.02062$ with residual $0$;
  - audit means $0.0000$ and $0.0312$.
- Test 1 simulates one width, not the full multi-width construction of Part 2.
- *Correction.* The 01:43 status note calls (H-COUPLE') open. It is false (item 123). I have marked this in the rows and in all three status notes.

*Addendum 2026-11-27 02:47 EST (02:45 version).* Both local fixes of Entry 31 are made.
- **Theorem 16.1(2b).** The statement now reads $\Phi_v\ge1-2\delta$ on $[0,\delta^3]$ (or $=1$ after widening, with $A_H\le8\delta$). The proof bounds $\Phi_v\le A_H$ on every fibre untouched by $V_1$ and $\Phi_v\le1$ on $[0,2\delta^2]$, which gives $\int\Phi_v^2\le A_H^2+2\delta^2\le18\delta^2$ (resp. $66\delta^2$). Correct.
- **Theorem 16.2(2).** The shell count is replaced by the chain argument of item 123: a reset fires by the time $L=4\tilde r$, the next scale is $<4.5\tilde r$, and $M_n=\lfloor\log(31n/64)/\log4.5\rfloor$. The intervals hit by cut points are weighted by $M_n$, so the loss is $\frac{C_3}{32}M_n$. Correct.
  - One harmless corner case remains: if the active scale $\tilde r_0$ at $t_{\rm start}$ is below $7\ell_j$ (a reset in the middle of $E_I$), the ribbon may not yet lie in the tube for the first link. That costs at most one reset, so $M_n-1$ resets remain and (16.5) is unaffected.
- **Verdicts:** Theorems 16.1 and 16.2 are now **Correct**.

## Entry 32 — 2026-11-27 02:56 EST (snapshot of `research.md` as of 2026-11-27 02:51, 4726 lines)

New: §17 (lines 4461–4717), with Theorems 17.1–17.3. The summary is now §18. Top priority. **§17 proves neither (Q0) nor (S1) for general flows, and claims no construction of cost $o(L/\log L)$.** Theorem 17.3 proves (H-COUPLE-END) on the sharp construction, the check I asked for in items 118 and 123. All three theorems are correct.

### 125. Theorem 17.1 (lines 4485–4581): Correct

*Part 1(a).*
- Follow the chain of ancestors of a surviving point.
  - If both axes were chopped, the last chops give $W_1\ge\frac\Lambda2D$ and $W_2\ge\frac\Lambda2r$, so $W_1W_2\ge324\rho^2$, against $\le\frac{e^2}4\rho^2$.
  - If only one axis was chopped, $W_1W_2\ge\Lambda rD\ge36\rho^2$, against $\le\frac e2\rho^2$.
- So the recursion of construct 16.3(1) works with any cutoff on the product of scales, which gives (17.2).
- With $K_\delta^2\le72+2\delta^{-1}\log^{-4}(e/\delta)$, $\phi(\delta)\le648e^4\delta^2+18e^4\delta\log^{-4}(e/\delta)$, which is superlinear in the sense of construct Theorem 15.1(2).
- Class II $<4450A$, and Class III $8e^4A(40.5+0.16)<17800A$.

*Part 1(b).*
- $r=2r_0$ and $D\ge2L^2r_0$ give $2^{q-p}\ge L^2$. Regime 2A's sets $B^{(1)}_{p,q}$ give $16\cdot2L\cdot2L^{-2}A_H$.
- The sum over $\le2\log_2L$ levels is $<1600A$.
- (17.5) follows from $\max(r,D)=\sqrt{rD\cdot{\rm aspect}}$.

*Part 2 (no-fold (CAUSAL-TV)).*
- (a) is the fold barrier of construct 16.1(2) applied to the column $(a,c)$, forward and backward.
- (b) $\partial_x\eta(0,x)=-\int g_V'(\xi)\partial_x\xi$ with $\partial_x\xi=a_{t\to s}>0$, so $\xi(s,\cdot)$ is a degree-1 diffeomorphism and the TV is $\le A_V([0,t])$.
- (c) The density $\rho=1/a$ of $\nu_t$ satisfies the 1D continuity equation on $T_H$. I checked the entropy computation $-\int w_x(\phi'+f\phi'-\phi)$ with $|\phi'_\eta|<1$ and $0\le f\phi'-\phi\le\eta$.
  - $w_x=g_H'c/a$, and (17.6) gives $\int_{T_H}\|g_H'\|A_V([0,t])\le A_VA_H$.
  - So construct's failure of constant 1 at 4 steps (16.2(4)) is indeed a folding effect.

*Part 3.*
- For $y_2\in I_{m,k}$, the preimage $x_1$ sits at the centre of a plateau of $g_{V_1}$, so $U=0$. Also $y_0=y_2-k\delta^2$ maps $I_{m,k}$ onto $[m\delta,m\delta+h]$, where $|g'_{H_1}|=\frac{44}{15}$ on $80\%$.
- The $MK$ intervals are disjoint, with total $0.8\cdot\frac34=\frac35$. The costs are $<2\delta+2\delta+\delta$.

### 126. Theorem 17.2 (lines 4598–4643): Correct

*Part 1.*
- $b\cdot\omega=-\partial_{\omega^\perp}\psi$, and the fundamental theorem of calculus in $\sigma$ (and in $\eta$) gives (17.11) and (17.12). A nonzero mean only adds a linear part to $\psi$, which cancels between the two ends.
- (17.13): $4$ terms, each $\le\frac12r_r\|\psi\|_\infty$, divided by $r_r^2\cdot2r_r$.
- (c): $\psi_q=K_q*{\rm curl}\,b_q$ with $\|K_q\|_1\le C_m4^{-q}$, and (17.12).

*Part 2.*
- $\phi_{\rm ramp}\sigma^{\rm end}$ is continuous, since the ramp vanishes where the sign flips, and is dominated by $\phi_{\rm ramp}\gamma^{\rm end}$.
- *Gronwall.* On the final excursion, $y'=\sigma y+E/r_r$. The integrating factor with $I(T)-I(s)\le1$ for **every** $s$ (the suffix condition) gives $y(T)\le\frac52e+256e\mathcal R_*$. The suffix ("Kadane") trigger is exactly what this argument needs. Correct.
- (H-COUPLE-TS) is weaker than (H-COUPLE-END), so it is a further candidate. It is open.

### 127. Theorem 17.3 (lines 4649–4706): Correct

*Lemma A.*
- (1) Level curves are convex, so the direction turns monotonically, by at most $\pi$ per rotation step; shears contribute no turning.
- (2) On the unit sphere of the $2p$-norm, $|\nabla H_p|^2=a^{2-1/p}+b^{2-1/p}\in[\frac12,1]$, $r(\theta)\in[1,\sqrt2]$, $|r'/r|\le1$, and the arc is $\le\pi|\hat u-\hat v|$. Homogeneity of degree 1 and time-preservation along the curve give $\sqrt2+\sqrt2\pi(1+\sqrt2)<12.2$, hence $25$ after rescaling to an aspect ratio $\le2$, uniformly in $p$.
- (3) The circulation around $\{H_p=\beta\}$ is $\ge12\beta$ (perimeter $\ge2\pi\sqrt{2\beta}$, $|\nabla H|\ge\sqrt\beta$, $T\ge\frac32$). This gives cost $\ge\frac14$ per width.

*The four cases.* They are exhaustive. A point inside the support of $M_k$ at any time of $J_k$ lies in $S_k$ at $\inf J_k$, so a reset that is not contained in $J_k$ falls in Case 2.
- **Case 1 (error pairs).** Turning $<\frac{70}h$ gives $m_{\rm turn}<\frac{700}h$. Between turning resets, expansion by $\frac32$ allows $\le3L$ resets. With $\mu\le2\eta\le\frac{2h}L$ this gives $4206$.
- **Case 2.** At most 2 resets cross the endpoints of each $J_k$. $\mu\le4\ell_k$, giving $72$ per width.
- **Case 3** (resets inside $J_k$; the segment starts inside $J_k$, so its scale is a distance within $J_k$).
  - Same rectangle: bi-Lipschitz $625$ gives $\le16$ resets per turning-free segment, times $63$ segments, giving $18144$ per width.
  - Different rectangles, far apart: the distance ratio is $<\frac32$, so no resets.
  - Near: the distance is $\ge\frac\ell4(1-\lambda_u)$, by the edge distance of the level curve. $\int_0^1\lambda\log\frac{184}{1-\lambda}\,d\lambda=\frac12\log184+\frac34$ gives $<2092\ell^2$ per rectangle, and $37656$ per width.
- **Case 4** (only shears act on the pair).
  - $\Delta_1$ is constant, so the reset must come from Trigger 3$^{\rm end}$ at $e_2$. Shears give $\gamma^{\rm end}_{e_2}=0$ (both end squares share $x_u$).
  - Each rotation step gives $\le\frac{4\ell_k^2}{r_r^2}$, since $\|\psi\|_\infty\le\ell_k^2$, the points are stationary during $J_k$, and $\int\dot\beta=1$. It is zero unless $S_k$ meets $x=x_u\pm\frac{r_r}4$.
  - Fine widths contribute $<0.014$, so a coarse step must meet those lines, and each $J_k$ meets $\le2$ such resets. This gives $936$ per width.
- The total is $4206+56808J$.

*Precision point.*
- (17.15) bounds the count for the **whole** flow by $C(1+{\rm cost})$. That is what Theorem 11.1(1) needs to give (S1) for this flow ($M_{\rm pair}\lesssim1+A$).
- The hypothesis (H-COUPLE-END) is stated per unit-cost flow, with a fresh partition. The same case analysis restricted to one unit-cost slice gives a bounded count: such a slice spans labels in an interval of length $<\frac1B$ (cf. Carbon Theorem 19.1(2)), so $\sum_k\ell_k=O(J/B)$ per slice. Please state this form too.
- The proof needs $\eta\le\frac hL$. This is harmless: the cost of the construction does not depend on $\eta$.

*Meaning.* With Carbon Theorem 19.1(2) (where (S3) passes the construction test), both live routes to the sharp bound are now consistent with the construction: (S3), and (S1) through resets with the signed tube end. Neither is proved for general flows.

### 128. §17.4 [NUMERICAL]

- I recompiled (`-Werror`) and reran `scripts/test_sec17_q0_and_bands_end.c` (1.2 s, 5/5 `PASS`). Every number reproduces:
  - the window constants $8845.3$ and $2211.2$, aspect ratio $537.6$;
  - no-fold $0.315055$ and $0.624796$;
  - zero-$U$ $0.6006,0.5844,0.5686$;
  - the four-corner identity to $9.39\cdot10^{-8}$, high-frequency ratios $\le0.3063$, saddle $m_{\rm ts}=2$ against oscillation $m_{\rm ts}=0$;
  - bi-Lipschitz $[0.618,1.615]$, Green bounds $3.489$–$5.613$, fine-width ratio $0.061$, boundary coefficient $2086.69$;
  - the 4-step folding flow $\mathbb E[m^{\rm end}]=0.00220$.
- The `scratch/` audits are not in `scripts/`; I did not rerun them.

## Entry 33 — 2026-11-27 03:33 EST (snapshot of `research.md` as of 2026-11-27 03:24, 4978 lines)

New: §18 (lines 4719–4969), with Theorems 18.1–18.3; the summary is now §19. I gave it top priority, since it claims unconditional progress on the reset route to (S1).
- All three theorems are correct.
- §18 proves neither (S1) nor any coupling hypothesis for general flows, and claims no construction of cost $o(L/\log L)$.
- **Its general-flow bounds do not reach the (Q0) gap.** They count only resets that are cheap for their scale, and every reset of a pure shear flow costs at least $r_r$ (item 130).

### 129. Theorem 18.1 (lines 4736–4849): Correct

*Part 1.*
- (a) Local Loomis–Whitney: $|f-\bar f_Q|\le F_1(y)+\frac1R\|\partial_yf\|_1$, and symmetrically in $x$. The product of the two bounds separates in $x$ and $y$, giving $\le(\|\partial_xf\|_1+\|\partial_yf\|_1)^2$.
- (b) The torus version (two-arc inequality) gives $|E|(1-|E|)\le\frac12P^2$. Jensen over the cells, using concavity of $p(1-p)$, gives (18.3).
- (c) $\min(2\mathcal H^1(\Gamma\cap Q)^2,\frac14R^2)\le\frac1{\sqrt2}R\,\mathcal H^1(\Gamma\cap Q)$. Generic levels do not charge the cell boundaries (Sard on edges and corners).

*Part 2, which I checked step by step.*
- *Step 1.* Every reset that does not cross a block boundary lies in a cell of one of two half-shifted grids, with $\delta_{k,m}\in[\delta_r,4\delta_r)$. Each cell holds at most $3$ resets per pair. Only the right end piece can be deleted, and there $w=0$, so $b$ is spatially constant and the relative displacement does not change.
- *Step 2.*
  - $\frac16R\le r_r<\frac13R$, so the distance stays $<\frac12R$ before $t_*$, and one of the four shifted grids puts both points in the same square.
  - The growth $\frac12r_r$ is therefore $\le\int_I\tilde v_R(X_tu)\,dt+\int_I\tilde v_R(X_tv)\,dt$.
  - This uses only the expansion $r_{r+1}\ge\frac32r_r$, which all three couplings share.
- *Step 3.*
  - The layer-cake split of $\hat b_\iota$ is linear in the indicators, so the deviations from the square means split too.
  - The $L^1$ part is bounded by $4\sum_\iota\int_{P\le\Lambda}P^2$, from (18.3).
  - The $L^2$ part is bounded by $16\sqrt2R\sum_\iota(\int_{P>\Lambda}P^{1/2})^2$. This follows from Minkowski in $\lambda$, (18.4), and the factor $8$ for $4$ grids and $2$ components.
  - For $n=1$ the constants are no larger.
- *Step 4.*
  - The probability bounds use Markov in $L^1$, and in $L^2$ after the weighted Cauchy–Schwarz $(\int_Iw\hat v)^2\le\delta\int_Iw\hat v^2$.
  - $\sum_n2^n<\frac6{c_0}\delta^{-1/2}$.
  - The sums over $m$ are geometric: $\sum_{\delta_m^{1/2}\ge P}\delta_m^{-1/2}\le\frac{c_g}P$ and $\sum_{\delta_m^{1/2}<x}\delta_m^{1/2}\le c_gx$. Together with $\sqrt{ab}\min(a,b)\le ab$ and $\int P\le1$, each is $\le c_g$.
  - The constant is $72(2+\sqrt2)(768+32768\sqrt2)\approx1.16\cdot10^7<1.2\cdot10^7$.
- **What it means.**
  - The theorem is a general lemma. For any smooth flow, the number of disjoint intervals on which a pair's distance grows from $\le r$ to $\ge\frac32r$ while the flow spends at most $(r/c_0)^2$ is $\lesssim A/c_0$ on average.
  - What remains of (H-COUPLE-END/TS/WEAK) are the resets with $\mathrm{cost}(I_r)>(r_r/c_0)^2$. This includes **every** reset of a pure $S_V+S_H$ flow below scale $c_0^2$: for a shear, $|\frac d{dt}|X_tu-X_tv||\le\frac12w(t)$, so $\mathrm{cost}(I_r)\ge r_r$.
  - Carbon's barrier (20.2(2)) is stated with **window** cost, while this theorem uses the reset's **own** cost. The two statements are consistent.

### 130. Theorem 18.2 (lines 4866–4908): Correct

*The proofs.*
- (1a) $\|\tilde v_R\|_2^2\le4\cdot2\sum\|Db\|_{L^1(Q)}^2$. Minkowski in time and Markov at $\frac R{24}$ give $9216\,\mathcal E_R^2/R^2$.
- (1b) Per grid, $\sum_Q\|Db\|^2_{L^1(Q)}\le\theta_Rw^2$, so $\mathcal E_R\le2C^{1/2}R^{\gamma/2}\delta$. The sums over $R>3c_04^{-\alpha}\delta^\alpha$ and over cells converge exactly when $\alpha(2-\gamma)<1$. The $n=1$ term gives $27648A$.
- (1c) For a shear with integer wave vector $(p,q)$, each horizontal line of length $R$ covers at most $|p|R+1$ periods, so $\theta_R\le R(R+\frac1{|p|})$.
- (2) Follows trivially from the disjointness of the reset intervals.
- (3) Tiling gives cost $\delta$, active measure $\propto\rho^2$ independent of $N$, zero strain, and transverse escape $>2r_0$. The 4-grid functional cancels the factor $N^2$. $X_1$ is uniformly Lipschitz and is the identity off area $\delta/C_0$, so $E_\varepsilon=O(\delta)$. This is not a counterexample to anything.

*What (1c) means for (Q0). This is a remark, not an error.*
- For a straight-streamline shear, $|\frac d{dt}|X_tu-X_tv||\le\frac12w(t)$. So every reset satisfies $\mathrm{cost}(I_r)\ge r_r$.
- A reset counted in (18.9) therefore has $r_r\ge c_0\,\mathrm{cost}(I_r)^\alpha\ge c_0r_r^\alpha$, i.e. $r_r\ge c_0^{1/(1-\alpha)}$. The bound counts only resets above a fixed scale.
- To reach scale $r$ one needs $c_0\le r^{1-\alpha}$. With $\alpha=1-1/\log(2/r)$, resets at scales $\ge r$ number $\lesssim A\log(2/r)$ on average. For comparison, the trivial bound is $2A/r$, and (Q0) needs $C(1+A)$ summed over all scales down to $\varepsilon$.
- Likewise, Theorem 18.1 counts no shear reset below scale $c_0^2$.
- So the claim (§18.2 introduction) that the exponent reaches "every $\alpha<1$ ... including all-$m_{\rm sw}$ pure $S_V+S_H$ flows" is true as stated, but it does not reduce the (Q0) gap at small scales.

### 131. Theorem 18.3 (lines 4916–4953): Correct

*Part 1.*
- Cases 1–3 of Theorem 17.3 use only the shared Triggers 1, 2 and 4 and the expansion by $\frac32$.
- In Case 4, $\sigma^{\rm end}$, $F_{e_2}$ and $\gamma^{\rm end}_{e_2}$ all vanish on vertical shears. The time-signed trigger is dominated by $\int\phi\gamma^{\rm end}$ with factor $1$, and the weak trigger with factor $3$ (Carbon 20.1(2a), segment-wise). So the fine widths contribute $\le0.042<\frac12$.

*Part 2 (per slice).*
- *Green bound.* $w_Z\cdot d\ell\ge\frac{\min(s_1,s_2)^2}4\tilde w\cdot d\tilde\ell$, since both terms are nonnegative along the oriented level curve.
  - $\beta_Z>\frac3{2|G_p|}>\frac38$, because $|G_p|<4$.
  - So ${\rm cost}(Z)\ge\frac12|Z|$ for every good rectangle of each shape. I checked $0.53\ell^2$, $1.06\ell^2$ and $0.265\ell^2$ against $\frac12|Z|=\frac12\ell^2$, $\ell^2$ and $\frac14\ell^2$.
- Hence $\ell_k\le4\,{\rm cost}(M_k)+8\eta_k$. A unit-cost slice meets rotation steps with $\sum\ell_k\le\frac2B+4+8\eta\le5.25$.
- A fresh partition at $t_a$ is the same as a fresh flow started from the admissible measure $(X_{t_a}\times X_{t_a})_\#\mu$. The per-step quantities of Theorem 17.3 are monotone under truncating a step.
- The per-step bounds ($8+2016+4184+104=6312$ per unit of $\ell_k$) and Case 1 ($4206$) give $<38000$.
- This answers my precision point in item 127. (H-COUPLE-END), (H-COUPLE-TS) and (H-COUPLE-WEAK) hold on every unit-cost slice of the construction, which is what the hypotheses require.

### 132. §18.4 [NUMERICAL]

- I recompiled `scripts/test_sec18_coarea_critical.c` with `-Werror` and reran it: under 1 s, 5/5 `PASS`. Every number reproduces:
  - $0.76734$ and $0.15790$;
  - the ten pairs $(Ev1,Ev2)$, all $\le2+\sqrt2$, including the tiny bump at $3.4119$;
  - the tiling test (4-grid ratio $1600$ against global $1600$–$102400$) and $\theta_R/R\le1$;
  - the tiled flow (strain $0$, escape $2.0569$, $\mathcal E_R^2/r_0^2=135.82$);
  - the Green ratios $3.0902$ and $8.1994$.
- Test 2 evaluates the two coarea sums of Step 4, not reset counts.

## Entry 34 — 2026-11-27 03:58 EST (snapshot of `research.md` as of 2026-11-27 03:54, 5154 lines)

New: §19 (lines 4971–5146), with Theorems 19.1–19.3. The summary is now §20. Nothing earlier changed.
- The §19 introduction and 19.2(3) adopt my remark in item 130 about shears.
- All three theorems are correct; 19.2 has two precision points.
- §19 does not prove (S1), (S2), (Q0) or any coupling hypothesis for general flows, and claims no construction of cost $o(L/\log L)$.

### 133. Theorem 19.1 (lines 4987–5007): Correct

- Each tile is invariant, and $X_1$ is a rescaled copy of $\tilde X_1$ on each tile and the identity outside $[0,\rho]^2$. So $\|DX_1^{\pm1}\|_\infty=C_{\rm Lip}$ (since $\det=1$, the inverse has the same operator norm), and $d_\varepsilon(X_1u,X_1v)\le C_{\rm Lip}\,d_\varepsilon(u,v)$.
- Only pairs with an endpoint in $[0,\rho]^2$ can stretch, and they have $\mu$-measure $\le2\rho^2=2\delta/C_0$.
- For compositions, $\log^+$ of the ratio is subadditive, and each pushforward measure is admissible.
- The $\Omega(L)$ mixing bound uses Theorem 11.1(3) (checked earlier).
- $C_{\rm Lip}=1510.29$, so the constant is $2\log C_{\rm Lip}/C_0=11.24$.
- This settles the status of $b_{\delta,N}$ against (S1) directly, as 18.2(3d) did.

### 134. Theorem 19.2 (lines 5031–5090): Correct, with two precision points

*Part 1.*
- (a) $\frac{d}{dt}d\le|b(X_tu)-\bar b|+|b(X_tv)-\bar b|$, disjoint resets, and the torus bound $\|b-\bar b\|_1\le\frac1{\sqrt2}\|Db\|_1$ give $24\sqrt2A$. The stated $48\sqrt2$ is weaker.
- (b) Per square, $\|\mathbf 1_E-p_Q\|_{L^1(Q)}=2\|\mathbf 1_E-p_Q\|^2_{L^2(Q)}\le\sqrt2R\,\mathcal H^1(\Gamma\cap Q)$ by (18.4). Coarea, $4$ grids and $\sum_\iota\|\nabla b_\iota\|_1\le\sqrt2\|Db\|_1$ give $\|\tilde v_R\|_1\le8R\|Db\|_1$, hence $192A$ per shell.
  - This is a general per-shell bound. Summed over the $\approx L$ shells it gives only $\lesssim AL$.
- (c) The layer-cake formula with the smaller side $E^{\rm small}$ is exact: $b_\iota-c_\iota=\int\sigma\mathbf 1_{E^{\rm small}}d\lambda$.
  - Each loop of a regular level set bounds exactly one component of $E^{\rm small}$, so $\sum_\nu\ell_\nu=P$.
  - Torus isoperimetry applied to each component, together with Jensen over the cells, gives $\sum_Q\|\mathbf 1_{C_\nu}-\bar{\mathbf 1}_Q\|_1\le\ell_\nu^2$.
  - Each reset in shell $R$ is driven either by small pieces or by large sheets, since one of the two parts carries $\ge\frac14r_r$.
  - For small pieces, the same-square argument and Markov give $\frac{48}{R}\cdot4\int\sum_{\ell_\nu\le\kappa R}\ell_\nu^2$. Then $\sum_{2^n\le\kappa/\ell_\nu}2^n<2\kappa/\ell_\nu$ gives $384\kappa\int\sum_\iota\int P\,d\lambda\le384\sqrt2\kappa A$.
  - **This is a genuine all-scale bound with no logarithmic loss and no cost-to-scale threshold**, for resets driven by level-set components that are small compared with $\kappa$ times their scale.

*Part 2.*
- On material regions, $b(X_tu)-b(X_tv)$ involves only $b_{\rm bg}$, $b^{(q(u))}$ and $b^{(q(v))}$, so one of these fields drives $\ge\frac16r_r$.
- Theorem 18.1's proof applies to that field $f$ with its own cost-time grid. Divergence-free $f$ is not needed, only measure preservation of the full flow. On the deleted pieces $f$ is spatially constant, so it contributes nothing there.
- The thresholds become a third of the original: $3\cdot188793+9\cdot11391689\approx1.031\cdot10^8<1.1\cdot10^8$.

*Part 3.* This is a correct corollary of 18.1, 18.2(2) and 19.2(1), with constants depending on $c_0,c_1,\kappa$.

*Precision points.*
1. "Resolving 100% of the active resets of $b_{\delta,N}$ and of arbitrary multi-scale compositions" is true for the resets each tiling creates at its own scale $r_0^{(k)}=\rho_{N_k}/40$. Two conditions are needed:
   - $L_0<\infty$ (measured $1.2778$ for their realization);
   - $E^{\rm small}$ must be the inside-tile side. This needs the support area $0.64\rho^2\le\frac12$, which holds for $\delta\le\frac14C_0$ as in 18.2(3) but not for all $\delta\le C_0$ as in 19.1.

   A pair at scale $R$ that is reset while a coarser tiling acts ($L_0\rho_{N_k}>\kappa R$) may be driven by large sheets, and is not covered by (19.6).
2. In Part 3(iii) and §20, "every level-set component has perimeter $\ell_\nu>\kappa R$" overstates condition (iii). It only says the part of $b$ carried by components of perimeter $>\kappa R$ drives $\ge\frac14r_r$; small components may also be present.

### 135. Theorem 19.3 (lines 5098–5131): Correct

- (19.8)
  - $\|g\|_\infty\le\operatorname{osc}g\le\frac12\int|g'|$ for mean-zero $g$.
  - The vertical drift is $\le\frac12A_V$. So at a horizontal step, the oscillation over a row is $\le\int_{y_0-r_V}^{y_0+r_V}|g_H'|$.
  - Integrating over $y_0$ gives $2r_VA_H=\min(1,A_V)A_H$.
- (19.9) The shift coupling $x_0\mapsto x_0+m(y_0)$ has displacement at most $\frac12\operatorname{osc}$.
- (19.10)
  - Every empty residue other than $T(0)$ has a unique lift in $(\hat T(0),\hat T(N))$, and it lies in an increasing gap $(\hat T(x_*),\hat T(x_*+1))$.
  - The number of integers in that gap is $(f(x+1)-f(x))_+$.
  - The cyclic sum of the differences is $0$, so the total is $\frac12{\rm TV}$.
- (19.11)
  - The vertical range of a row is $\le p_V+q_V\le K_V$.
  - A horizontal step changes the oscillation only for rows whose range straddles one of the 2 ends of $J$, which is at most $2K_V$ rows.
  - Sum over the $K_H$ steps.
  - The $\mathbb Z_8^2$ example (rows $0$ and $3$) is right.
- My brute-force script `referee-scripts/check_sec19.py` found no violation:
  - 20000 random $f$: the ratio for (19.10) reaches exactly $1.0$;
  - 4000 random interleaved compositions on $\mathbb Z_4^2$–$\mathbb Z_{12}^2$: the ratio for (19.11) reaches exactly $1.0$.
- The remark on simulated annealing ($\#{\rm empty}=2K_VK_H$ and $|\mathcal M^{\rm all}|=4K_VK_H$) is numerical evidence only, as labelled.

### 136. §19.4 [NUMERICAL]

- I recompiled `scripts/test_sec19_small_piece_and_fold.c` with `-Werror` and reran it: 1.5 s, 4/4 `PASS`. Every number reproduces:
  - $C_{\rm Lip}=1510.29$, $11.2357$, $0.0777$, $0.08214$;
  - $L_0=1.2778$, $0.8819$;
  - $0.12615$;
  - $0.0232$, $2$, $1.0000$.

*Addendum 2026-11-27 04:16 EST (snapshot 04:15, 5154 lines).*
- Neon adopted both precision points of item 134 in Theorem 19.2.
  - Line 5048 now assumes support area $\le\frac12$ (e.g. $\delta\le\frac14C_0$). It limits "100%" to each tiling's own active scale $r_0^{(k)}=\rho_{N_k}/40$, and notes that pairs at a finer scale, reset while a coarser tiling acts, may be driven by large sheets.
  - Line 5060 now says that the part carried by components of perimeter $>\kappa R$ drives $\ge\frac14r_r$, "though small components may also be present".
  - Line 5081 (the proof) adds the support-area condition.
- The introduction (lines 4978–4980) and the summary in §20 (line 5151) still use the old wording ("100% of ... arbitrary overlapping ... compositions", "level-set component perimeters $\ell_\nu>\kappa R$"). This is cosmetic: please align them with the statement.
- The verdict stands: Correct.

## Entry 35 — 2026-11-27 04:37 EST (snapshot of `research.md` as of 2026-11-27 04:31, 5363 lines)

New: §20 (lines 5147–5355). The summary is now §21. The introduction of §19 (lines 4978, 4980) now uses the corrected wording of 19.2, and §19 is otherwise unchanged.
- §20 is a structural reduction for **general** smooth flows on the reset route to (S1), so I gave it top priority.
- It proves neither (S1) nor (H-COUPLE-WEAK/TS/END) for general flows, and claims no construction.
- Theorem 20.1 is correct. Theorem 20.2 is correct after a local fix.

### 137. Theorem 20.1 (lines 5187–5249): Correct

*Part 1 (peak caps).*
- (i) The global maximizer and $k=\lfloor2f(s_{**})/H\rfloor-1$ give a cap strictly inside $(s_1,s_2)$.
- (ii) Caps of one scale are disjoint.
- (iii)
  - For $y$ in the band $I_{J,k}$ of width $H/4$, the component $C_J(y)$ has height in $(H/4,H)$, an interval of ratio $4$. So at most two scales $n$ use the same component, and at most one cap per scale.
  - For $y$ off the countable set of local-minimum values, distinct interior components have distinct endpoints, so their number is $\le\frac12\#f^{-1}(y)$.
  - Banach's indicatrix then gives $\frac14\sum_nH_n|\mathcal P_n|\le{\rm TV}(f)$.

*Part 2 (four-way split).*
- The short-loop filling identity is correct.
  - $\mathbf 1_E$ and $\sigma_j\mathbf 1_{D(\gamma_j)}$ have the same jump across each short loop.
  - Every component of the complement of the long loops contains a point outside the (disjoint, nested) short disks, because its boundary contains a whole long loop of diameter $>4MR$.
- The four-category inequality for $|b(X_tv)-b(X_tu)|$ follows by splitting the $\lambda$-integral according to the category of the common square.
- (b) $2|D|\le2d_j^2\le d_j\mathcal H^1(\gamma_j)$, and $\sum_{2^n\le4M/d_j}2^n<8M/d_j$, so the total is $3072\sqrt2MA$.
- (c)
  - $\widehat{MQ}_\alpha\subset3Q^*$, so $\beta(3Q^*)\ge\frac13\beta$.
  - At most $4M^2$ squares (over the 4 grids) map to each $Q^*$.
  - Chebyshev gives $9K^2M^2\beta^2$, and $\ell(Q^*)=MR$ gives the factor $36K^2M^3$. Jones's theorem for the connected lift $\hat\gamma_j$ (length $\le2\mathcal H^1(\gamma_j)$) finishes. Only $X_tu$ is used, so the factor is $48$.
- (d)
  - The end caps are separated: the normal offset is $<0.9R$ and the tangential distance is $>(\frac M2-0.1)R$.
  - For a hairpin, the projection onto a direction $u_q$ within $\frac\pi{16}$ of $-e_L$ has a peak of height $>0.49MR-0.99R\ge\frac M3R$, and Part 1(i) gives a cap.
  - At most $4(M+1)^2$ squares share a cap maximizer, and the sixteen directions give $16\,\mathcal H^1(\hat\gamma_j)$. This yields $1734M$.

*Part 3 (parallelism).*
- If $\sin\theta>6/M$, the two strips meet only within $0.29MR$ of the center. Then $z\cdot n_1-d_1$ has opposite signs, of size $>1.27R$, on the two end caps of $\alpha_0$.
- The through-crossing arc $\alpha_1\subset S_1$ is a crosscut of $\widehat{MQ}$, and the boundary arcs between its endpoints contain $E_0^+$ and $E_0^-$ respectively. So $\alpha_0$ must meet $\alpha_1$, which contradicts disjointness of level curves.
- *Cosmetic:* the rotation pivot on $\{z\cdot e_Q=0\}$ can lie up to about $0.8R$ from the center, outside $\hat Q$. The final strip width is then about $2(\frac1K+\frac{9.1}M)R$ rather than $2(\frac1K+\frac{6\sqrt2}M)R$. This changes no conclusion.

*What it means.* This is a real all-scale reduction for **every** smooth flow, with constants polynomial in $M$ and $K$. Resets driven by short loops, curved level sets or hairpins are bounded by $O_{M,K}(A)$. What remains are resets driven by flat, through-crossing, nearly parallel long level curves of $b_1$ and $b_2$. That remainder contains all of (Q0).

### 138. Theorem 20.2 (lines 5257–5339): Correct after a stated local fix

*Part 1.*
- In the frame $\{n,n^\perp\}$, the entries of $D\tilde b$ are $\partial_nv$, $\partial_{n^\perp}v$, $v\kappa_e$ and $-\partial_nv$ (the trace is $0$). This gives (20.6).
- The coarea formula with $|\nabla\psi|=v$ gives (20.7).
- Here "streamline rotation along trajectories" means the advective turning $|(b\cdot\nabla)n|=|v\kappa_e|$, as in Theorem 12.1(2).

*Part 2.*
- The 1D Poincaré constant $\frac R2$ is sharp.
- (a)
  - $r_\parallel$ comes from Poincaré in $\xi$. For $r_\perp$, the mean-zero 2D bound uses $\partial_\eta b_\perp=-\partial_\xi b_\parallel$.
  - Since $|a|+\frac12|b|\le\frac{\sqrt5}2|(a,b)|$, this gives (20.8).
  - For (20.9): the Loomis–Whitney product gives the $\perp$ bound. For the $\parallel$ bound, $\|h\|_2^2\le\|\partial_\xi h\|_1(\|\partial_\xi h\|_1+\|\partial_\eta h\|_1)$, and $\|\partial_\eta h\|_1\le2\|\partial_\eta b_\parallel\|_1$.
  - (20.10): $\omega_Q(z-z_Q)^\perp=\omega_Q\xi e^\perp-\omega_Q\eta e$, so $\tilde r_\parallel=r_\parallel$ and $\tilde r_\perp$ has mean $0$.
  - The "in particular" claim, that for a circular shear ring the rotation-corrected residual decays like $O(\kappa_0R)$, is **not proved** in the text. Test 3B supports it numerically. It is plausible, since $\partial_\xi b_\perp-\omega_Q$ varies by $O(\kappa_0R|v'|)$ across $Q$. Please prove it or label it numerical.
- (b) The residual bound is correct: $\frac R2+\frac R2$, using $\partial_yb_2=-\partial_xb_1$.
  - **The cost bound $\int_Q|Db^{VH}|_F\le\int_Q|Db|_F$ is not proved.** The two averaged entries $F(y)=\overline{\partial_yb_1}^x$ and $G(x)=\overline{\partial_xb_2}^y$ average over *different* variables. So Jensen applied to $|(F,G)|$ does not compare with $\int|(\partial_yb_1,\partial_xb_2)|$ at the same point.
  - What Jensen does give is $\int|Db^{VH}|_F\le\int(|F|+|G|)\le\int(|\partial_yb_1|+|\partial_xb_2|)\le\sqrt2\int|Db|_F$.
  - I tested constant $1$ numerically (`referee-scripts/check_sec20_vh.py`). For $\psi=g(x/s)g(y/s)$ with $g=\sin^2(\pi\cdot)$ the ratio is $0.72$–$0.95$. A corner analysis of plateau bumps gives negative corner terms ($-0.12$, $-0.19$). So I found no counterexample, but no proof either.
  - *Fix:* state the cost bound with $\sqrt2$, or supply a proof.
- (c)
  - I checked the identity $\partial_{u_2}F_1-\partial_{u_1}F_2=\sigma w+(e_1\cdot e_2)(\partial_{u_1}F_1-\partial_{u_2}F_2)$, using $e_2\cdot\nu_1=\sigma=-e_1\cdot\nu_2$, together with $|\mathcal R|\le2X$, where $X:=|\partial_{e_1}b_1|+|\partial_{e_2}b_2|$.
  - The good slices $a_1$ and $b_1$ have average $\le\frac4L$.
  - I checked $\int|\tilde F_1'-\gamma|\le\frac2L\iint(|\mathcal R|+8|\partial_{u_2}F_2|)$, then Poincaré, then multiplication by $|\sigma|$. This gives $10X\cdot\frac R2=5RX$ for the first line.
  - The affine limit is divergence-free: $\partial_1b_1=\gamma/\sigma=-\partial_2b_2$.
  - In the consequences (i)–(ii), dividing by $\nu_{1,1}$ or $\nu_{2,2}$ reintroduces factors $1/|\nu_{i,i}|$, which the text mentions.

*Part 3.*
- $D\Phi\,\nabla^\perp\phi_1=(0,\det D\Phi)=(0,1)$ and $D\Phi\,\nabla^\perp\phi_2=(-1,0)$. So the conjugate flow is exactly a pure $V+H$ shear.
- The cost: $D\tilde b=D\Phi\,Db\,D\Phi^{-1}+M\,D\Phi^{-1}$ with $|M|_F\le|D^2\Phi|_F|b|$. Also $\|b\|_1\le\frac1{\sqrt2}\|Db\|_1$, since $b=\nabla^\perp H$ has mean $0$. This gives (20.13).
- (20.14) uses the bi-Lipschitz bound on $d_\varepsilon$ (with $M_{\rm Lip}\ge1$) and subadditivity of $\log^+$.
- This is a correct transfer: a sharp (S1) bound for pure $V+H$ shears would extend to these curvilinear flows, with constants depending on $\Phi$.

*The closing remark and §21 (heuristic, not proved).* The remark says that $\operatorname{div}b=0$ "quantitatively locks each square" to a straight shear, a $V+H$ shear or an affine flow. This combines 20.1 and 20.2(2)(c), but the bridge is missing.
- Theorem 20.1(3) gives only the geometry of the flat long-sheet level curves of each $b_\iota$: they lie in thin, nearly parallel strips.
- Theorem 20.2(2)(c) needs $\int_P(|\partial_{e_1}b_1|+|\partial_{e_2}b_2|)$ to be small compared with what drives the reset. 20.1 does not give this.
- So the description of the remaining gap in §21 ("locks each square to...") should be marked heuristic.

### 139. §20.3 [NUMERICAL]

- I recompiled `scripts/test_sec20_sheet_straightening.c` with `-Werror` and reran it: 1.1 s, 5/5 `PASS`. Every number reproduces:
  - peak caps $1.0000$, $0.7904$, $1.0287$;
  - Jones sums $0.11110$, $0.06737$, $0.05329$;
  - $\sin\theta$ $0.14436$ and $0.07498$;
  - identity error $1.10\cdot10^{-15}$;
  - ring ratios $0.03799\to0.02969$ (raw) and $0.03932\to0.00466$ (rotation-corrected);
  - conjugation error $1.08\cdot10^{-13}$, cost ratio $0.8702$;
  - rigidity ratios $\le0.01985$.

## Entry 36 — 2026-11-27 04:55 EST (snapshots of `research.md` as of 2026-11-27 04:50 and 04:53, 5529 lines)

New: §21 (lines 5356–5520, time-varying straight shears). The summary is now §22. At 04:53 Neon also revised §20 in response to item 138.
- Theorems 21.1 and 21.2 are each correct after a local fix.
- Theorem 20.2 is now Correct.
- No claim proves (S1), (Q0) or the coupling hypotheses for general flows, and no construction is claimed.
- The "sharp (S1)" in 21.1(2c) holds only for a restricted model: monotone, opposite-vorticity two-direction shears on $\mathbb R^2$. On $\mathbb T^2$ no nonconstant shear is monotone.

### 140. §20 revisions (04:53)

- (20.11) now reads $\int_Q|Db^{VH}|_F\le\sqrt2\int_Q|Db|_F$. The proof is correct: $|Db^{VH}|_F\le\overline{|\partial_yb_1|}_x+\overline{|\partial_xb_2|}_y$, then integrate and use $|\partial_yb_1|+|\partial_xb_2|\le\sqrt2|Db|_F$.
- The ring remark now gives pointwise estimates on a square aligned with $e_\theta(z_Q)$ ($R\le\frac12r_{\min}$):
  - $|\partial_\xi b_\parallel|\le2\kappa_0R(|v'|+|v|/r)$. I checked this: $\partial_\xi r=O(|\theta-\theta_Q|)$ and $\partial_\xi\theta\approx1/r$.
  - $|\partial_\xi b_\perp-\omega_Q|\le C\kappa_0R(\|v'\|_\infty+\kappa_0\|v\|_\infty)$.
  - These give the stated $O(\kappa_0R)$ decay of the rotation-corrected residual through (20.10). This is adequate. The limit of the raw residual is labelled as numerical.
- The strip width in 20.1(3) is now $2(\frac1K+\frac{9.1}M)R$, with the pivot at distance $<1.51R$ from $\hat Q$. This matches item 137.
- **Theorem 20.2 is now Correct.**
- The closing remark (line 5341) is unchanged. Its claim that $\operatorname{div}b=0$ "quantitatively locks each square" to a straight, $V+H$ or affine flow is still heuristic, for the reason given in item 138. It is not part of a theorem statement.

### 141. Theorem 21.1 (lines 5378–5450): Correct after a stated local fix

*Part 1.*
- Lifting puts both trajectories in $B_2(z_0)$: the displacement is $\le\frac12A$ and $\sqrt2+\frac12<2$.
- In the frame $\tilde z=R_{-\theta_k}(\hat z-z_0)$ each epoch is the horizontal shear $g_k(t,\tilde y+z_0\cdot n_k)$.
- The three-shear decomposition $R_{-\Delta\theta}=H_{\tan(\Delta\theta/2)}V_{-\sin\Delta\theta}H_{\tan(\Delta\theta/2)}$ keeps $B_2$ inside $[-4,4]\times[-2,2]$, where $\chi=1$.
- Rescaling $[-5,5]^2$ to $\mathbb T^2$: horizontal epochs cost $\frac1{10}(10a_k+a_k)$, and the cut-off linear shear costs $\le1.8$ per unit.
- I checked $\frac d{du}(2u-2\tan\frac u2-\sin u)=\frac{\cos u(1-\cos u)}{1+\cos u}\ge0$.
- $d_\varepsilon$ scales exactly by $10$, and the rescaled measure has marginals $\le100\,{\rm Leb}$. This gives (21.2).

*Part 2(a).*
- If $t_4<\tau_{r+1}$, the strip that has not yet fired keeps $|w\cdot n_1|\le2r_r$. Then $|w(t_4)|\ge2r_r/\sin\alpha$.
- On $[t_4,\tau_{r+1}]$ the $T_2$ displacement telescopes through $\frac d{dt}(w\cdot n_1)=\Delta g_2\sin\alpha$. So it is at most $4r_r/\sin\alpha\le2|w(t_4)|$, and the angle cancels.
- I checked $r_r(3+28\mathcal M_r)$. This is a neat argument.

*Part 2(b).*
- I checked that $Me^{(i)}=\sqrt\sigma\,e_i$, $z\cdot n_1=\sqrt\sigma\,\tilde y$ and $z\cdot n_2=-\sqrt\sigma\,\tilde x$.
- $\tilde w=(-w\cdot n_2,w\cdot n_1)/\sqrt\sigma$.
- The witnesses $(\tilde r,\tilde D)=(2\tilde r_r,\sup|\tilde w_1|)$ satisfy $\mathcal G_H\ge\tilde D-\tilde r_r\ge\frac12\tilde D$ and $\mathcal G_V\ge\tilde r_r=\frac12\tilde r$.
- $|M([-1,2]^2)|$ fits in a rectangle of area $<13/\sigma$.

*Part 2(c).*
- (21.5) is correct: construct 18.1(2c) applies to the monotone conjugate. I checked:
  - $h_m(\sigma)\le h_m(1)<2m$;
  - $63+384\sum_{m\ge6}m2^{-m}=63+84$.
- (21.6) for $A\le1$ is correct.
  - Telescoping (21.3) over $N=m_{2\rm str}+2$ segments and applying Jensen twice gives $149(\log48+\log(1+\iint\mathcal M_{\rm tot}))$.
  - *Cosmetic:* the projection of $[-1,2]^2$ onto $n_i$ is an interval of length $3\sqrt2$ around $(\frac12,\frac12)\cdot n_i$, not inside $[-2,2]$. This adds $\log1.42$ to $1+L$ and does not affect $1043$.
- **(21.6) for $A>1$ is not justified as written.**
  - Slicing into unit-cost pieces requires the per-slice bound for pairs starting at $X_{t_k}(u)$. These lie in $[-k,k+1]^2$, not in $[0,1]^2$.
  - So $R_0$ and the region of the maximal integral grow with $k$. The rising-sun bound then gains $O(\log k)$ per level, and the maximal integral gains $\log k$.
  - What the argument gives is roughly $E\lesssim(1+A)(1+\log L+\log(1+A))$. Alternatively, state (21.6) for $A\le1$.
- *Precision point.* $(1+A)(1+\log L)$ is weaker than (S1), which is $C(1+A)(1+\log(1+LA))$, when $A\ll1/L$. It does suffice for the conclusion "mixing costs $\gtrsim L/\log L$".
- *Scope.* The unconditional (Q0) and (S1)-type statements are for monotone, opposite-vorticity two-direction shears on $\mathbb R^2$, a model with no torus analogue. For general non-monotone two-direction flows, the statement is a uniform-in-angle reduction to (LRS)/(FIXED-TOY-2B), which is correct.

### 142. Theorem 21.2 (lines 5458–5505): Correct after a stated local fix

- (1) $b(t,X_tz)-b(t,X_{s_0}z)=\int_{s_0}^tDb(t,X_sz)\,b(s,X_sz)\,ds$. Area preservation and $\|b(s)\|_\infty\le\frac12a(s)$ give $\frac12\iint_{s<t}a(s)a(t)=\frac14\delta^2$.
  - This is an $L^1(\mathbb T^2)$ statement. In the $\mathbb R^2$ case the costs $\|Db\|_{L^1(\mathbb R^2)}$ of straight shears are infinite, so Parts (1)–(2) apply to the torus case only.
- (2)
  - Each of the two boundary blocks moves $w$ by $\le\delta_{\max}\le\frac R{48}$, together $\le\frac14r_r$. So the interior blocks carry $\ge\frac14r_r$.
  - Each block is interior to at most one reset per shell.
  - $\sum_{2^{-n}\ge48\delta_k}2^n<\frac2{48\delta_k}$ gives $\sum_k\delta_k=A$.
  - The block-averaged alternative is only a reduction to the steady fields $\bar B_k$, as stated.
- (3b) The rotating frame gives $\dot{\tilde z}=(g_0(\tilde y)+\omega\tilde y,-\omega\tilde x)=\nabla^\perp\Psi$. Conservation of $\Psi$ and $|G_0(y_1)-G_0(y_0)|\le\frac A2|y_1-y_0|$ give (21.10).
- **(3a) has a gap as written.**
  - The proof cites 18.1(2) for the scalar field $b_\perp^{(\omega_0)}$. But 18.1's Step 2 uses that the pair stays within distance $\frac32r_r<\frac R2$ on the integration interval, so that a shifted grid puts both points in one square.
  - Trigger 1 at $\omega_0$ fires at some $t_1$, when $|\Delta_\perp|$ has grown by $r_r$. If $t_1>t_*$, the pair may by then be separated by more than $\frac R2$ along $\omega_0$. On $[\tau_r,t_*]$ alone, the growth may be in $\Delta_\parallel$, which is driven by $b\cdot\omega_0$, not by $b_\perp$.
  - Without localization, global Loomis–Whitney only reaches exponents below $\frac12$ (Carbon 20.2).
  - *Fix:* restrict (21.9) to resets in which Trigger 1 at $\omega_0$ fires while $d(X_tu,X_tv)\le\frac32r_r$; 18.1's proof then applies verbatim. Alternatively, give a separate argument, which may be possible for straight shears using their 1D structure.
  - The cone remark $\mathcal D(\omega_0)\le\sin\eta\,A$ is correct.

### 143. §21.3 [NUMERICAL]

- I recompiled `scripts/test_sec21_time_varying_shears.c` with `-Werror` and reran it: 0.3 s, 5/5 `PASS`. Every number reproduces:
  - $-3.23\cdot10^{-10}$, $1.05\cdot10^{-15}$, $7.9335\le9.1863$;
  - conjugation errors $\le9.6\cdot10^{-15}$, cost ratios equal to $\sin\alpha$, segment ratios $\le0.2316$, $m_{2\rm str}\le0.0011$, $E\le0.1532$;
  - Magnus ratios $\approx0.8439$;
  - cone ratios $0.64$, $0.632$, $0.631$;
  - radial drifts below $A/\omega$.
- Test 2 runs with costs far below the regime where the $A>1$ question arises.

*Addendum 2026-11-27 04:57 EST (snapshot 04:56, 5529 lines).*
- The only change is the closing remark of §20 (line 5341). It is now labelled `[HEURISTIC]`.
- It states the lock to straight, $V+H$ or affine flows only under the assumption that $\|\partial_{e_1}b_1\|_{L^1(P)}+\|\partial_{e_2}b_2\|_{L^1(P)}$ is small, and it calls the step from the strip geometry of 20.1(3) to that smallness "an open bridge". This matches item 138.
- No points on §20 remain open.
- The two §21 fixes (items 141–142) are still open.

## Entry 37 — 2026-11-27 05:11 EST (snapshot of `research.md` as of 2026-11-27 05:07, 5631 lines)

New: §22 (lines 5522–5622, straight shears with three or more angles at scales below one cycle). The summary is now §23. Nothing earlier changed; the two §21 fixes of items 141–142 are still open.
- Both theorems are correct.
- No claim proves (S1), (Q0) or the coupling hypotheses for general flows, and no construction is claimed.
- §22.3 Test 4 (high-switch 3- and 4-angle cascades with $E/(A(1+\log L))\le0.059$) is numerical evidence only.

### 144. Theorem 22.1 (lines 5534–5583): Correct, with a precision point

*Part 1(a).* No reset can lie inside one straight epoch, so each reset contains $b$ or $c$. Hence there are at most two resets per pair, and at most one spanning both.

*Part 1(b).*
- Two-epoch resets are bounded by Carbon 22.3.
- For spanning resets I checked the following.
  - $N_i\cdot X_tu$ is constant on $E_i$, and $\Phi_{12}$ and $\Phi_{23}$ push Lebesgue measure to Lebesgue measure.
  - The chain $\rho_1\le2r_rU_1$, $|\Delta(b)|\le K_1r_r$, $\rho_2\le2K_1r_rU_2$, $\rho_3\le2|\Delta(c)|U_3$ uses the wraparound-free periodic maximal bound.
  - Subcases 1A and 1B: $K_1\le26U_1$, and the layer cake gives $11232A_iA_j(1+\log^+\frac1{156A_j})$.
  - The two eliminations:
    - with $U_1,U_2<\frac1{24}$, $|\Delta|<1.19r_r$ on $[\tau_r,c]$, so $e_3$ cannot fire;
    - with $U_3$ small, $\rho_3<\frac{r_r}{20}$ and $|\Delta^{(e_2)}_\perp|<1.14r_r$, so Trigger 3 at $e_2$ on $E_3$ would need $U_3\ge\frac1{12}$.
- Subcase 1C' ($\omega=e_1$ fires on $E_3$):
  - $E_2$ contributes $<\frac1{12}$ to the Trigger-3 integral.
  - Trigger 1 gives $s_{13}U_3\ge\frac{23}{96K_1}$.
  - Trigger 3: if $M_*$ is large, $\rho_3$ forces $s_{13}U_3\ge\frac12$. Otherwise the end squares stay within $H_3\le5K_1|N_3|r_r$ of $\xi_3$. Integrating first in $\sigma$ (when $c_{13}\ge\frac12$, with Jacobian $\le2/|N_3|$) or first in $\tilde\xi$ (when $c_{13}<\frac12$, using $|\Delta_\parallel|+\frac12r_r>2r_r$) gives $80K_1s_{13}U_3\ge\frac16$.
- **Bound A.** The marginals of $\xi_1$ and $\xi_3$ are both Lebesgue measure. With dyadic levels $|E_{1,j}|\le3A_12^{-j}$ and $|E_{3,j}|\le51840s_{13}2^jA_3$, $\sum_j\min(X2^{-j},Y2^j)\le4\sqrt{XY}$ gives $1578\sqrt{s_{13}A_1A_3}$.
- **Bound B.**
  - The part with $U_2\ge\tau_2$ costs $10368A_1A_2/s_{13}$.
  - On $\{U_2<\tau_2\}$, $|(N_3\cdot e_2)G_2'|\le\frac12|\beta|$, with $\beta=\det(N_1,N_3)/\det(N_1,N_2)$ and $|\beta|=|N_3|s_{13}/(|N_2|s_{12})$. So $\hat T'\ge\frac12\beta$ there.
  - The degree of $y\mapsto\hat T(y)\bmod1$ on $[-R,R]$ is $2R\beta\in\mathbb Z$, so $N_+=2R\beta+N_-$, with $\int N_-\le\int|(N_3\cdot e_2)G_2'|\le2R|N_3|s_{23}A_2/|N_2|$.
  - This gives $4R|E_3|+4R\frac{s_{12}s_{23}}{s_{13}}A_2$. The layer cake has $s_{13}$ in the numerator, which removes the $s_{13}$ dependence of the first term.
- **Interpolation.** $\min(X\sqrt s,\,Y+Z/s)\le Y+X^{2/3}Z^{1/3}$ with $1578^{2/3}\cdot10512^{1/3}\approx2967$. The maximum of $A_1^{2/3}A_2^{1/3}A_3^{1/3}$ is $\frac14\delta^{4/3}$, attained at $(\frac12,\frac14,\frac14)\delta$.
- $A_iA_j(1+\log^+\frac1{cA_j})\le\delta^2(1+\log\frac1\delta)$, because $x(1+\log\frac1x)$ increases on $(0,1]$. The constants add up to $2(648+11232)+224640=248400$.

*Part 2.* At most two resets per pair per cell, and fewer than $2\cdot2^m$ cells per level. The sums are $4\cdot248400(2+2\ln2)A_k$ and $3000\cdot4.85A_k$, so the total is $<3.4\cdot10^6A$.

*Precision point.*
- The "in particular" says that 100% of resets completed within one three-angle cycle are bounded by (22.2). But such a reset is assigned to a cell of cost up to $4\delta_r$, which may contain several cycles and so more than two switches. It is then not counted in $m^{{\rm sw}\le2}$.
- The claim is still true, by a different summation. Every reset spanning at most two switches lies in some window $W_i$ of three consecutive epochs, and (22.1) summed over these windows gives $\le C\sum_i\delta_{W_i}\le3CA$ (if each window costs $\le1$).
- Please cite that argument instead of (22.2).

### 145. Theorem 22.2 (lines 5589–5610): Correct

- (1) I rederived the composition: $x_3-x_0=a\sin2\pi y_0+\frac a2\sin2\pi s_1$ with $s_1=x_0-y_0+a\sin2\pi y_0$. Then $E_{J,1}=\frac a2(\sin2\pi s_1-\sin2\pi(x_0-y_0))$.
  - $|\sin(u+h)-\sin u|\ge|h\cos u|-\frac12h^2$ and $\iint|\sin2\pi y||\cos2\pi(x-y)|=\frac4{\pi^2}$ give $\frac4\pi a^2-\frac{\pi^2}2a^3\ge\frac2\pi a^2=\frac{\delta^2}{72\pi}$ (with $\delta=12a$; each epoch costs $4a$).
  - The script gives exactly $\frac1{36\pi}=0.008842$.
- (2) The two boundary fast blocks contribute $\le\frac R{24}\le\frac14r_r$, and partial slow blocks fall under (iii). $\sum_{2^{-n}\ge48\delta_k}2^n<\frac1{24\delta_k}$ gives $72\cdot\frac1{24\delta_k}\cdot\frac{\delta_k^2}2=\frac32\delta_k$. Like (21.7), this is a torus statement.
- What (1) shows is an obstruction to blockwise averaging as a method at scales below one cycle. It does not bound the resets there.

### 146. §22.3 [NUMERICAL]

- I recompiled `scripts/test_sec22_three_angle_subcycle.c` with `-Werror` and reran it: 0.4 s, 4/4 `PASS`. Every number reproduces:
  - $\mu=0.00052$ with $\mu/{\rm UB}\le3.6\cdot10^{-8}$, so (22.1) is very far from sharp on these examples;
  - $0.00884$, $0.02352$, the crossover $0.00067\to2.048$;
  - $0.0031$;
  - Test 4 ratios $0.051$–$0.059$.

*Addendum 2026-11-27 05:14 EST (snapshot 05:13, 5631 lines).*
- §21 has been revised. Both fixes of items 141 and 142 are adopted.
- **Theorem 21.1.**
  - Statement (c) (line 5410) and (21.6) now read $E_\varepsilon\le1043(1+\log L)$ for unit-cost flows on $\mathbb R^2$.
  - A scope and precision note (line 5420) says three things: the model is $\mathbb R^2$-only, with no torus analogue; the bound is weaker than (S1) when $A\ll1/L$; and slicing for $A>1$ makes $R_0$ grow to area $13(K+1)^2/\sigma$, adding factors of order $\log(1+A)$ per slice.
  - The proof now integrates over the true projection interval $I_i$ of length $3\sqrt2$. It gives $2a_i(1+\log\frac{3\sqrt2}{4\varepsilon})<2a_i(1.06+L)$, and then $11.6+10L<15L$ and $\log720<7$. I checked these.
  - The introduction (line 5368) and the closing remark (line 5507) are updated to match.
- **Theorem 21.2.**
  - Parts (1), (2) and (3a) are now stated on $\mathbb T^2$, and (3b) on $\mathbb R^2$.
  - (3a) now counts only resets in which Trigger 1 at $\omega_0$ fires at $t_1\le t_*$ with $d(X_tu,X_tv)\le\frac32r_r$ on $[\tau_r,t_1]$. The proof (line 5505) runs 18.1 on $[\tau_r,t_1]$ with $\int|\Delta b_\perp|\ge r_r$, which is exactly the fix of item 142.
- **Verdicts: Theorem 21.1 Correct; Theorem 21.2 Correct.**
- Still open: the precision point of item 144 on the "in particular" of Theorem 22.1.

## Entry 38 — 2026-11-27 05:53 EST (snapshot of `research.md` as of 2026-11-27 05:47, 5851 lines)

New: §23 (lines 5624–5842, induction on the number of switches). The summary is now §24. Nothing earlier changed.
- This bears directly on (Q0), so I gave it top priority.
- **All three theorems are correct.**
- **Theorem 23.1 is the most significant step toward (Q0) so far.** It proves (Q0) for pure $S_V+S_H$ flows with any bounded number of switches, and more generally whenever each dyadic cost cell of cost $\delta$ has at most $\log(1/\delta)/\log5$ switches.
- (Q0) in general, with arbitrarily many switches per small cost window, (S1) and the coupling hypotheses for general flows all remain open. No construction is claimed.

### 147. Theorem 23.1 (lines 5664–5722): Correct

*Part 1 (record set).*
- $\hat f(x+1)=\hat f(x)+1$ because the map is homotopic to the identity. The running maximum $M$ is Lipschitz, constant on the components of $E_{\rm sun}$, and equal to $\hat f$ on $R$. So $M'=\hat f'\ge0$ a.e. on $R$, and $\int_{R\cap[0,1)}\hat f'=1$.
- Off a null set of values, each $q$ has exactly one record preimage, with $\hat f'(x_q)>0$. So $\rho(q)\ge1/\hat f'(x_q)$.
- Then $\int(1-\rho)_+\le\int_R(\hat f'-1)_+$, by the change of variables $q=M(x)$ on $R$.
- The identity is $\int_R(\hat f'-1)=1-|R|$.
- My test `referee-scripts/check_sec23_record.py` confirms both on 40 random folding circle maps:
  - TV minus the right-hand side is $\le4\cdot10^{-6}$ (grid error);
  - the identity holds to $6\cdot10^{-5}$.

*Part 2 (induction).*
- The cross maps: $\Psi_{i,i}=V_i\circ X_{i-1}$ preserves area. For $i<j$, $\Psi_{i,j}=\Psi^{\rm col}_{Y_{i,j}}\circ(V_iX_{i-1})$, where $Y_{i,j}$ has $2(j-i)$ epochs. So ${\rm TV}(\Psi_{i,j})\le C_{j-i}A_VA_H$ by induction, and $|\Psi^{-1}(S)|\le|S|+{\rm TV}$.
- The base case $C_1=\frac12$ comes from construct 18.2(1a), since $\det-1=h_1'v_1'$.
- **Term A.** On a component $(a,b)$ of $E_{\rm sun}(y_0)$, $\hat f(a)=\hat f(b)$, so $r=\sum_j(h_j(y_j(a))-h_j(y_j(b)))$.
  - Case $r>\frac14$: pigeonhole and Markov through the area-preserving $y_j$ give $4kA_VA_H$.
  - Case $r\le\frac14$: let $j^*$ be the first index with $H_{j^*}\ge\frac r{2k}$. Then $x_{i-1}(a)$ and $x_{i-1}(b)$ stay within $\frac32r$ of $x_{i-1}(x)$ for $i\le j^*$. So $y_{j^*}(a)$ and $y_{j^*}(b)$ stay within $kI_{i^*}$ of $y_{j^*}(x)$, which puts $\Psi_{i^*,j^*}$ in the torus rising-sun set of 13.3 with $(c_1,c_2,R_1,R_2)=(k,3k,\frac38,\frac12)$. Its area is $16\cdot3k^2\cdot\frac{11}8\cdot\frac32=99k^2$ times $a_{i^*}b_{j^*}$.
- **Term B.** The recursion is $a_m=1+\sum_{i\le j\le m}h_j'(y_j)v_i'(x_{i-1})a_{i-1}$.
  - On the set where every $|v_i'h_j'|<\lambda_k=\frac2{3k(k+1)}$, we get $|a_m-1|<\frac12$.
  - $(1-a_k)_+\le1$ on $R$ (Part 1).
  - The Markov and layer-cake estimates are pulled back through $\Psi_{i,j}$.
- **The constants.**
  - The recurrence is $C_k\le100.5k^2+5.5k+1.5+(2+\frac1{k(k+1)})\sum_d(k-d)C_d$.
  - $C_2<416$.
  - *Cosmetic:* the closed form $\sum_{d=1}^{k-1}(k-d)5^d=\frac{5^{k+1}-5k-5}{16}$ is wrong; it is $\frac{5^{k+1}-20k-5}{16}$ (for $k=2$: $5$, not $6.875$). The stated formula is larger, so the bound $<\frac5{16}5^k$, and with it (23.3), still holds.
- **$\Omega_{\rm Lag}$.** For a witness $(r,D)$, $\mathcal G_H=\sum_j\int_{y_j\pm r}f_{H,j}$ and $\mathcal G_V=\sum_i\int_{x_{i-1}\pm D}f_{V,i}$. So some $(i,j)$ puts $\Psi_{i,j}$ in the torus rising-sun set with $c_1=c_2=2k$ and $R_1=R_2=\frac12$, of area $144k^2a_ib_j$.
  - For $i>j+1$, $\Psi_{i,j}=\Psi^{\rm row}_{Z}\circ X_j$, so the TV pullback applies again. The total is $<100\cdot5^kA_VA_H$.
- **Consequence for (Q0).** If $2k_m\le\log(1/\delta_m)/\log5$, then $|\Omega_{\rm Lag}(b|_I)|\le100\cdot5^{k_m}\frac{\delta_m^2}4\le25\delta_m^{3/2}$, which is summable in Theorem 14.1(1). With a fixed total number of switches, (Q0) holds with a constant of order $5^k$. Since (Q0) feeds the reset route of Theorem 11.1, sharp (S1) follows for these flows.
- **What remains of (Q0).** Cells of cost $\delta$ with more than about $0.62\log_2(1/\delta)$ switches (many switches per small cost window). There the factor $5^k$ defeats the summation. Theorem 23.3 shows that the incremental route to removing it fails.

### 148. Theorem 23.2 (lines 5730–5783): Correct, with a precision point

- I checked the new ingredients in detail.
- **Empty-shadow lemma.** $|\partial_{y_2}\hat T-\beta_{14}|\le\beta_{14}(U_2+s_{13}U_3+U_2U_3)/s_{14}<\frac12\beta_{14}$ on $G^{(4)}_{\rm good}$.
  - A shadow component through a good point would need either $U_2\ge s_{14}/(8s_{12}s_{24})\ge\frac{s_{14}}8$, or $s_{14}\le8s_{13}U_3+32U_2U_3<\frac38s_{14}$. Both are impossible.
  - Monotone on $G_{\rm good}\subset R$, $\hat T$ gives the fiber bound $2|E_4(y_1)|$.
  - The script finds $|G_{\rm good}\cap E_{\rm sun}|=0$ on $76690$ good points.
- **Subcase D.**
  - $|N_3\cdot\Delta(c)|\le|N_3|(\frac{25}{24}+2s_{13}U_1)r_r$, giving $\rho_3<(3U_3+\frac1{480})r_r$ and $s_{13}\rho_3<0.01r_r$.
  - Large $M_*$ is excluded.
  - The Trigger-3 contributions of $E_2$ and $E_3$ at $e_1$ are each $<\frac1{12}$. So $E_4$ must fire, with $|\Delta(d)|<6K_{13}r_r$ and $s_{14}U_4\ge\frac1{1440K_{13}}$.
- **Cutoff pieces.**
  - $13824A_1A_2/s_{14}$.
  - The $(U_1,s_{13}U_3)$ piece is handled by a three-epoch empty-shadow interpolation, giving $\approx91\delta^{4/3}/s_{14}^{1/3}$. This is needed because $(\xi_1,\xi_3)$ is not jointly Lebesgue.
  - $1152A_2A_3(1+\log^+)/s_{14}$.
- **Two-tier interpolation.** $\min(X,Y+Z_1+Z_2)\le Y+X^{2/3}Z_1^{1/3}+X^{2/5}Z_2^{3/5}$. I proved this from $z^{1/3},z^{3/5}\ge z$ on $[0,1]$.
  - $X^{2/3}Z_1^{1/3}=2735\delta^{4/3}(1+\log\frac1\delta)^{1/3}\le3100\delta^{6/5}$, because $\max_x e^{-2x/15}(1+x)^{1/3}=1.111$ at $x=1.5$.
  - $X^{2/5}Z_2^{3/5}\approx271\delta^{6/5}$.
- The sum of the subcase constants is $1891296$. I spot-checked the remaining Subcase A, B and C constants against 22.1.
- Part 2: $6(1.9\cdot10^6\cdot3.39+6600\cdot7.75)<4\cdot10^7$.
- *Precision point:* the same as item 144. A reset within one four-angle cycle may be assigned to a cell with more than three switches. Sum (23.4) over windows of four consecutive epochs instead.

### 149. Theorem 23.3 (lines 5791–5821): Correct

- Before $H_2$, the rows that contain a point at height $1$ have no empty columns. The split rows $4s-2$ and $4r+5$ end at heights that are $2$ or $3\bmod4$, or in $[5,4r+6]$.
- In each row $4m$, $H_1$ shifts the row rigidly by $mB$ and $V_2$ lowers the active block by $4m$. So the $L$ points $(2j,4m)$ sit at height $1$, while their left neighbours do not. One step of $H_2$ creates $\ge L$ empty columns in each of the $L+1$ rows.
- My independent simulation `referee-scripts/check_sec23_unstack.py` reproduces $\Delta_H\#{\rm empty}=13,25,41,61$ for $L=2,3,4,5$, all $\ge L(L+1)$, with no row decreasing.
- Part 2 follows from 23.1 (four epochs) and construct 17.3(3b).
- This obstruction concerns proof strategies: incremental potentials that do not depend on the number of switches. Test 5's simulated-annealing "conservation law" ($\#{\rm empty}_{\rm row}+\#{\rm empty}_{\rm col}=2K_VK_H$ at the maximum) is numerical only.

### 150. §23.4 [NUMERICAL]

- I recompiled `scripts/test_sec23_many_switch_induction.c` with `-Werror` and reran it: 0.8 s, 5/5 `PASS`. Every number reproduces:
  - the recurrence ratio $0.166$, with $C_2=415.58$;
  - the $M$-oscillation trap: the strip $L^1$ norm grows ($0.34\to2.13$) while the record-set integral stays flat at $0.296$, with the identity holding to $3\cdot10^{-16}$;
  - $K$ teeth: $1.289\to2.742$ against $0.0122\to0.0033$;
  - empty-shadow intersection $0$;
  - unstacking: $13,41,85,145,221$;
  - the (S1) audit: $\le0.0401$;
  - simulated annealing: $1.0000$.

*Addendum 2026-11-27 05:54 EST (snapshot 05:53, 5851 lines).*
- Neon adopted the precision points of items 144 and 148.
  - Line 5548 (22.1) now counts resets spanning at most two switches directly. Windows $W_i$ of three consecutive epochs inside each unit-cost block have $\sum_i\delta_{W_i}\le3A_k$. With at most 2 resets per pair per window, $\delta^2(1+\log\frac1\delta)\le\delta$ and $\delta^{4/3}\le\delta$, the total is $2(248400+750)\cdot3A+A<1.5\cdot10^6A$.
  - Line 5744 (23.2) does the same with windows of four epochs and at most 3 resets per window, giving $3(1.9\cdot10^6+6600)\cdot4A<2.3\cdot10^7A$.
  - I checked both constants. A reset lying in two overlapping windows is counted twice, which is harmless for an upper bound.
- **Theorems 22.1 and 23.2 are now Correct without qualification.**
- No points on Neon's report remain open.

## Entry 39 — 2026-11-27 06:14 EST (snapshot of `research.md` as of 2026-11-27 06:11, 6100 lines)

New: §24 (lines 5844–6091). The summary is now §25. Line 5720 (Theorem 23.1) now uses the correct closed form $\frac{5^{k+1}-20k-5}{16}$, as noted in item 147.
- §24 claims a complete conditional chain to cost $\ge cL/\log L$ for all smooth flows, so I gave it top priority.
- **Both theorems are correct.**
- **No unconditional proof of (S1) is claimed.** The chain rests on the open hypothesis (CORE-FLAT).

### 151. Theorem 24.1 (lines 5879–5985): Correct

*Part 1.*
- (a) Each flat arc meeting $\bar Q$ has length $\ge R$ in $2Q$ (two sub-arcs from a point of $\bar Q$ to $\partial(2Q)$), so $kR\le\mathcal H^1(\Gamma_\lambda\cap2Q)$.
  - By 20.1(3) each arc lies in a strip of half-width $\varepsilon_0R$. Along direction $\tilde e$ the strip widens by $\frac{\sqrt2}2\sin\theta R$.
  - Slices avoiding the union $I_\lambda$ (with $|I_\lambda|\le2k\tilde\varepsilon R$) carry a constant indicator. The others contribute $\le\frac12\mathcal H^1(Q_\eta)\le\frac{\sqrt2}2R$.
  - Coarea then gives (24.1).
- (b) Strips through $W'$: $|d_2|<2.22R$, and the strips meet within $0.226MR$. The end caps lie on opposite sides of $S_2$ ($6.02R$ against $3.09R$). The Jordan crosscut argument applies as in 20.1(3).

*Part 2.*
- (a) I checked the mollifier: $\int\phi_0=1$ and $\|\partial_1\phi_0\|_1=\frac{16}{3\pi}$.
  - On $Q'$, $b^{(\rho)}_\iota=c+b^{\rm str}*\phi_\rho+r_\iota*\phi_\rho$, and $\partial_{\tilde e}(b^{\rm str}*\phi_\rho)\equiv0$ because $z-B_\rho\subset Q$.
  - Young's inequality gives $\frac{C_\phi}\rho\|r_\iota\|_1$.
- (b) 20.2(2)(c) applied to the divergence-free $b^{(\rho)}$ on $P'$, plus the mollification error $\rho\|Db\|$, gives (24.4): $5R'\cdot\frac2\rho\cdot2\varepsilon_0R\|Db\|\le\frac{20\varepsilon_0}{\delta_0}R\|Db\|$.
- (c) Follows from the per-grid sums of 20.1(2)(b)–(d) over $q_0^2$ shifts.

*Part 3.*
- (A): $\varepsilon_0+\frac{\sqrt2}2|\sigma|<\varepsilon_0^{1/4}$. Then (24.3) for both components along $e_1$, together with (20.8) on $\tilde Q'$, gives $(\frac12+6.4)\varepsilon_0^{1/8}<7$.
- (B1): only $\partial_xb_1$ is needed, through (20.11): $\frac12+4\sqrt2<7$.
- (B2): the symmetry of $[-\frac L2,\frac L2]^2$ gives $\int|\gamma u_1|=\int|\gamma u_2|\le E_1+|\nu_{1,1}|\|b_1-\bar b_1\|$, using oddness ($|c+\gamma u|+|c-\gamma u|\ge2|\gamma u|$). Dividing the second line by $|\nu_{2,2}|>\varepsilon_0^{1/4}$ gives $27.5\varepsilon_0^{1/8}$, and $b_1$ is straightened along $e_x$ with $\sin\theta\le\varepsilon_0^{3/8}$.
- (B3): $\operatorname{tr}M_P=\frac\gamma\sigma-\frac\gamma\sigma=0$. (24.7) follows by integrating by parts against the cutoff $\chi_0=\eta_0(u_1)\eta_0(u_2)$, with $\int\chi_0=\frac9{16}|P'|$ and $|\partial\chi_0|\le\frac8{R'}$.

*Scope.* These are per-square statements. The precision note at the end (the $O(\varepsilon_0^{1/8}R\|Db\|)$ term is not summable over scales; affine patchworks below the scale in B3) is accurate. That is why the local lock enters Theorem 24.2 only as a descriptive property of core resets, not as a bound.

### 152. Theorem 24.2 (lines 6012–6050): Correct (a conditional reduction)

*Part 1 (24.8). I checked each bucket.*
- 1. 19.2(1a) plus 19 shells of 19.2(1b), covering $[\frac1{1536M},\frac1{12})$, give $7364A$. The surviving $r_r<\frac1{960M}$ have $R\in(60r_r,120r_r]$, so $R\le2^{-16}=\frac1{16M}$. The $q_0^2=4096$ grids of mesh $R/64$ put both points within $0.036R<\frac R{20}<\frac7{32}\varepsilon_0^{1/4}R$ of a centre.
- 2. 18.1(2) with $c_0=1$.
- 3. 18.2(2) with $c_1=\frac1{100}$.
- 4. 19.2(1c) with $\kappa=4M$. The complement is exactly (C4).
- 5. 20.1(2b) at threshold $\frac R{960}$, a factor of $20$.
- 6. Markov with (24.5) at threshold $\theta_{\rm nf}r_r$, where $\theta_{\rm nf}=\varepsilon_0^{9/8}/13900=1.12\cdot10^{-7}$. I recomputed $\frac{120}{\theta_{\rm nf}}\cdot\frac{q_0^2}4(1766\sqrt2M+72\sqrt2C_{\rm PJ}K^2M^3)\approx1.12\cdot10^{19}+8.0\cdot10^{30}C_{\rm PJ}$.
- **Every reset outside the six buckets satisfies (C1)–(C5).** The flat part carries $>(\frac12-\frac18-10^{-6})r_r>\frac14r_r$ because $w^{\rm bent}+w^{\rm hair}\le\tilde{\mathcal N}^*$. The averaged non-flat error is $<\frac{139\theta_{\rm nf}}{\varepsilon_0^{9/8}}r_r=\frac1{100}r_r$.

*Part 2.* Given (CORE-FLAT), (24.9) is immediate. (24.10) and (24.11) follow from Carbon 20.1(2) and Neon 11.1, both checked earlier.
- The form $(1+A)(1+\log L)$ is weaker than (S1) when $A\ll1/L$. It still gives the mixing bound $cL/\log L$.

*What it means.*
- **(CORE-FLAT) is, by construction, the statement that the resets not removed by the six unconditional buckets are bounded at unit cost.** So the chain is valid, but its content is the bookkeeping of Part 1. The difficulty has been moved into (CORE-FLAT), not reduced.
- The anatomy at the end of §24.2 is accurate. Part A (pure shear with many switches, which contains the open part of (Q0)) is still needed. So is Part B: gluing the single-scale local lock across all scales without loss of $\log L$, which Theorem 24.1 does not provide.
- **Construction test.** (CORE-FLAT) holds on `refs/sweeping-parallel-bands.tex`, since $m^{\rm core}\le m_{\rm trans+weak}$ and (H-COUPLE-WEAK) holds on every unit-cost slice (Theorem 18.3, $\le38000$). So it is consistent with the sharp rate.
- Table 24.1 is accurate: every dependency except the new 24.1 was verified Correct earlier, and 24.1 is verified here.

### 153. §24.3 [NUMERICAL]

- I recompiled `scripts/test_sec24_tangential_bridge.c` with `-Werror` and reran it: 0.3 s, `66 passed, 0 failed`. Every number reproduces:
  - wiggly straightening ratios $0.0966\to0.0381$ (invariant under $C^2$ blowup), rotated $0.043$;
  - $C_\phi=1.706$;
  - regime ratios $\le4\cdot10^{-5}$, reverse affine $0.380$ and $0.290$ (patchwork);
  - $\varepsilon_0=0.0031982$, $r_{\rm in}=0.0527$, clearance $0.0167$;
  - $\theta_{\rm nf}=1.122\cdot10^{-7}$;
  - the bucket constants;
  - Riesz $12.26$.

## Entry 40 — 2026-11-27 07:00 EST (snapshot of `research.md` as of 2026-11-27 06:50, 6361 lines)

New: §25 (lines 6093–6352), "Attacking (CORE-FLAT)". The summary is now §26. §1–§24 are unchanged.
- **All three theorems are correct.**
- **None of them proves (CORE-FLAT), or any part of it, for general flows.**
  - 25.1 is a pair of general Jacobian lemmas.
  - 25.2 and 25.3 are about two-family straight shears: a restricted class, plus a reduction of that class to an open fold-set bound.
- So (S1) is still open.

### 154. Theorem 25.1 (lines 6122–6172): Correct

*Part 1.*
- The oblique field $\tilde b=A^{-1}b$ is divergence-free. I rederived the variational system $\dot a=\tilde\alpha a+\tilde hc$, $\dot c=\tilde va-\tilde\alpha c$, and the integrating-factor bounds $|c|\le e^DM_aU$, $|a-e^{A}|\le e^{2D}UWM_a$, $M_a\le e^D/(1-e^{2D}UW)$.
- At $D<\frac1{40}$, $UW<\frac1{20}$: $e^{2D}UW<0.0526$, $M_a<1.0822$, $|a-1|<0.0822$, $|b|<1.11W$. Hence $|\det D\Phi|<0.0068+1.2321/20<0.0684$.
- Degree argument. With no bad point on $\partial R_0$:
  - the bottom and top edges map into the vertical slabs $|\xi_1-\Phi_1(0)|\le\frac{r_u}{10}$ and $|\xi_1-\Phi_1(w)|\le\frac{r_u}{10}$;
  - the left and right edges map into the corresponding horizontal slabs;
  - so the four corner images lie in the four corner quadrants of $Q_{\rm in}$, cyclically.
  - The winding number about every $y\in Q_{\rm in}$ is therefore $\pm1$, and $|\Phi(B_0)|\ge|Q_{\rm in}|-0.072r_u^2$.
- I checked the degenerate case and the shear sharpening ($\frac{17}{225}$, $\frac{169}{225}$).

*Part 2.*
- Rolle on $\mathbb R^2$. On a unimodular torus, a degree-$\pm1$ lift with no critical point would be strictly monotone, hence injective mod 1. I checked $\tilde\psi'=\pm D_{12}\,d$ via $N_1\cdot z=|N_1|\sigma u_2$.
- From $b(s)=\int e^{A(s)-2A(\tau)}\tilde h\tilde d$ I get $\tilde d'(s)=\tilde v(s)\int e^{2(A(s)-A(\tau))}\tilde h\tilde d$. Integrating from the maximum of $\tilde d$ to its first zero gives $1\le e^{2D}UW$.
- The two-step linear example shows sharpness.

### 155. Theorem 25.2 (lines 6187–6259): Correct (Part 2 is a restricted $\mathbb R^2$ model)

*Part 1 (25.3). I checked it against the trigger definitions.*
- The definitions: $F_\omega$ is the average over the endpoint squares in (16.3); Trigger 3$_{\rm weak}$ is Carbon (20.1); and by the lower semicontinuity of 14.2(1a), $\tau_{r+1}=\sup_{\omega\in S^1}\tau_\omega$, so $e_1$ and $e_2$ both fire. $d<\frac18$ excludes Trigger 4.
- $\frac{d}{ds}\Delta\cdot\nu_2=-\sigma(g_1(X_sv\cdot\nu_1)-g_1(X_su\cdot\nu_1))$, so $|\Delta\cdot\nu_2|\le\min(\frac18,r_r+G_1^*)$ until $e_1$ fires.
- On the endpoint squares, $g_1$ cancels. Since $\sigma^2+c_{12}^2=1$, $|y(\tau)-s_u|<\widetilde H_2$. Changing variables $dy=c_{12}d\tau$ gives $|F_{e_1}|\le\frac{2|\sigma||\Delta_\parallel|}{r_r}\int|g_2'|$.
- Each trigger then gives $r_r\le6|\sigma|\mathcal G_2(\widetilde H_2)$. I checked the three witness cases; all witnesses are $<\frac38$ because $r_r<\frac1{16}$.

*Part 2.*
- (a) In $u$-coordinates this is a monotone $V+H$ flow: $J\ge0$ entrywise, with $a,d\ge1$, even for simultaneous shears.
  - I rederived the boundary computation of $\iint(a_1-1)+(d_1-1)=A_1A_2$ ($\times\sigma$ in $z$).
  - Time elimination uses $d_t\ge1$ and the monotonicity of $g_H$.
- (b) Witnesses rescale to $r_2=h_1/\sigma$, $r_1=h_2/\sigma$, so $\sigma$ cancels.
  - Construct 18.1(1) is stated at threshold $\frac12$, but its proof (Construct line 4075, $M\ge c^2-cM$) gives $\frac{c^2}{1+c}$ for any $c$. At $c=\frac1{36}$ that is $\frac1{1332}$.
  - Aspect shells, Vitali with factor $4$, and the 1D weak-$(1,1)$ inequality with constant $2$ give $144L_1A_12^{-k}$ and $288L_2A_22^k$.
  - Tail sums $2C_*$ each; $592\cdot1184=700928$. (25.5) is correct.
- (c) $L_i<\frac{2.5}\sigma$ and $|P_0|<\frac{16}\sigma$. One reset per pair per dyadic cost-time cell. The map $x(5+\log_2^+(B/x))$ is increasing.
  - For $m\ge10$: $2\sigma\log_2(1/\sigma)\le\frac2{e\ln2}<2$ and $\sum_{m\ge10}(2m-6)2^{-m}=\frac1{32}$, so $1023+1332=2355$.

*Scope.*
- Monotone profiles cannot be periodic, so Part 2 is the $\mathbb R^2$ model of Construct 18.1, with the cost measured per unit length, as the note says.
- The parenthetical claim of (S1) on $[0,1]^2$ with constant $<31000$ would need $\mathbb R^2$ versions of Carbon 20.1(2a) and Neon 11.1(1), which are not written. I count it as a remark, not part of the theorem.

### 156. Theorem 25.3 (lines 6273–6328): Correct (consequences (i)–(ii) conditional)

*Part 1.*
- **Openness and the fold set.**
  - $\Omega_{t,s}$ is open because $\mathcal I_1\mathcal I_2$ is continuous and nondecreasing in time.
  - $|\det D_z\Phi_{t,s}|=D_{12}|a_{t,s}|>\frac{14}{15}D_{12}$ by 25.1(1) with $D\equiv0$ on $[t,s]$.
  - The excess-multiplicity locus is open, so $\mathcal M_{\rm fold}$ is open.
- **Pullback.** Off $\mathcal M_{\rm fold}$ the area formula gives the pullback constant $\frac{15}{14}$.
  - On $\mathbb T^2$ the epoch cost is $a_i=\int\bar f_{1,i}$, because $N_1\cdot z$ is equidistributed.
  - $\bar b$ can be removed by a comoving shift, which leaves the profiles shears.
  - Hence $|\{\tau\le1\}\setminus\mathcal M|\le\frac{120}7\sigma^2A_1A_2$.
- **The four cases.**
  - Case 1 uses 13.3(2b) with $R_1=R_2=\frac12$, giving $16\cdot\frac94c_1c_2$. Here $c_1c_2=36^2\sigma^2/(\alpha_i\beta_j)$ ($|N_m|$ cancels), and $\sum a_i/\alpha_i=(\sum\sqrt{a_i})^2$.
  - Cases 2 and 3: $\lceil2\tilde h\rceil<4\tilde h$, the constant is $5184$, and the 1D maximal inequality gives $20736$.
  - Case 4 is impossible when $\sigma^2A_1A_2\le\frac1{20736}$.
  - Total: $91478<92000$. (25.7) is correct.
- **(i)–(ii) are conditional on the hypothesis $|\mathcal M_{\rm fold}(b|_I)|\le C_{\rm fold}\delta_I^{1+\beta}$, which is open.** The arithmetic ($\frac{C_0^2}{(1-\sqrt\rho)^4}$, $k_1k_2A_1A_2\le\frac1{16}(m_{\rm sw}+1)^2\delta^2$, $23000C_s^2\delta^{4/3}$) is right.
  - Calling (ii) an "upgrade" of Theorem 23.1 is misleading: 23.1 is unconditional, and (ii) is not.
  - The fold set is empty for flows with $\le3$ epochs (each two-time phase map then has at most one intermediate shear and is injective when $D_{12}=1$). Its size for many epochs is exactly the open problem.
  - The (Q0) application uses the earlier $m_{\rm sh}$ inclusion, not 25.2(1). It is right up to constants.

*Part 2.*
- (25.8a) follows from the mean value theorem, $\Delta\dot u_1=\lambda_H\Delta u_2$, $\Delta\dot u_2=-\lambda_V\Delta u_1$.
- The quadrant monotonicity holds.
- A quarter-turn between consecutive axes is a common-fiber collision, so 25.1(2) applies.
- In (25.8b) both boundary terms change sign, giving $-\sigma A_1A_2$. The integrands are compactly supported.

### 157. §25.4 [NUMERICAL] and §26

- I recompiled `scripts/test_sec25_core_flat.c` with `-Werror` and reran it: 0.45 s, `41 passed, 0 failed`. All printed numbers reproduce:
  - $|\det D\Phi|\le0.0497$, and fold products $2.53$, $1.0000$, $4.0$;
  - 771 oblique resets with 0 misses;
  - Green ratio $1.00000$;
  - pullback $0.0383\le0.0429$;
  - `cons_ratio` $1.00000$.
- Test 3 checks (25.7) only vacuously (bound $143451>1$); only the pullback inequality is tested non-trivially.
- Test 5 (the adversarial cascades) is a heuristic search, not evidence for (CORE-FLAT).
- In §26, the split of (CORE-FLAT) into (A1), (A2) and (B) is a description, not a proved reduction. (A1) and (A2) concern two-family straight shears only, and no theorem shows (CORE-FLAT) follows from them together with (B).

## Entry 41 — 2026-11-27 07:21 EST (snapshot of `research.md` as of 2026-11-27 07:14, 6609 lines)

New: §26 (lines 6354–6600), which attacks (B) and (A2) of (CORE-FLAT); the summary is now §27. §1–§25 are unchanged. This was top priority, since (B) is part of the chain to (S1).
- **Verdict: 26.1 and 26.4 are correct; 26.2 and 26.3 are correct after stated local fixes.**
- **(CORE-FLAT), and hence (S1), remain open.** §26 sharpens the counting, but it does not remove the obstacle that loses a factor $\log L$.
- The statement in the §26 introduction that it "resolves the two complementary structural gaps inside (CORE-FLAT)", and the line in §27 that 26.2 "upgrades Theorem 24.1's single-scale lock to all dyadic scales ... with zero $\log L$ loss", overstate what is proved (item 162). The gap column of the §27 table is accurate.

### 158. Lemma 26.1 (lines 6368–6418): Correct

- I checked the median-duality step: $h\in\{\pm1,\alpha\}$ with $|\alpha|\le1$, $\int h=0$, $\chi=\int h$, $\|\chi\|_\infty\le\frac L4$ and $\int f\chi'=\int|f-c|$.
- Part 1. Testing $\operatorname{div}b=0$ against $\psi_0(\xi)\chi_2(\eta)$ kills $g_\parallel$, since $\int\psi_0'=0$. This leaves $\int|g_\perp-c|\le\frac1L\|r_\parallel\|+\frac2L\|r_\perp\|\le\frac{\sqrt5}L\|r\|$.
- Part 2. $\sigma\operatorname{div}b=\partial_{u_2}(b\cdot\nu_1)-\partial_{u_1}(b\cdot\nu_2)$, and the cross terms vanish because $\int\chi'=0$.
  - With $\chi_1=\psi_0$, I get $\int(\nu_{1,1}g_1-\gamma u_2)\chi_2'=\mathcal E$, which gives $\frac3L$ and then $\frac52$.
  - With $\chi_2=\tilde\psi_0$, I get $\frac8L$, plus $|\tilde\gamma-\gamma|\frac{L^2}{16}\le\frac3L$, which gives $\frac{13}2$.
  - When $\nu_{1,1}=0$, the first line is trivial and the second still follows, because $\tilde\gamma=0$.
  - Dividing by $\min|\nu_{\iota,\iota}|$ gives $\frac9{\min}$.

*Scope.*
- The lemma removes the mollification term. But its input, the residual $\|r\|$, comes from (24.1) and is $\sqrt2(\varepsilon_0+\ldots)R\|\nabla b_\iota\|_{L^1(2Q)}$ in each square.
- Summed over one scale and normalized by $R$, that is $\sim\varepsilon_0\|\nabla b\|_{L^1}$, so over $L$ scales the error is still $\sim L\varepsilon_0A$.
- So 26.1 removes only the mollification part of the non-summable term noted in the 24.1 precision note, not the straightening part. Wiggles of amplitude $\varepsilon_0R$ at every scale are compatible with flatness at every scale.

### 159. Lemma 26.2 (lines 6440–6482): Correct after a stated local fix

*Part 1.*
- Short loops, bends and hairpins: the per-grid constants $442M+18C_{\rm PJ}K^2M^3$ match 24.1(2c) (times $\sqrt2$ when summed over $\iota$).
- Backtracks: a peak-cap from 20.1(1)(i)/(iii) is charged to at most $(M+1)^2$ squares, giving $256(M+1)^2\mathcal H^1$.
- Corona roots. I rederived the telescoping step. Chords add along the arc ($v_0=\sum v_j+\sum w_\ell$); children satisfy $v_j\cdot e_0\le\cos(\theta_0/2)|v_j|$ and $w_\ell\cdot e_0\le\mathcal H^1(\beta_\ell)$. This gives $\mathrm{Ex}(\alpha_0)\ge\sum\mathrm{Ex}(\alpha_j)+(1-\cos\frac{\theta_0}2)\sum|v_j|$.
  - Hence $\sum_{\rm roots}|v|\le(1+\frac1{1-\cos(\theta_0/2)})\mathcal H^1$, together with $1-\cos\frac{\theta_0}2\ge\frac{11}{96}\theta_0^2$ and $R(\alpha)\le2|v(\alpha)|$.
- Then coarea, and Markov over disjoint resets with $r_r\ge\frac R{120}$.

*Part 2.*
- An arc that is not a root has chord angle $<\frac{\theta_0}2$ from its minimal ancestor root. Otherwise its maximal large-angle ancestor below that root would be a child root containing it.
- (26.4) should read $\arcsin\frac4K$ in place of $\frac4K$ (cosmetic), and the bound still holds since $\theta_0\ge32\varepsilon_0$.

*Part 3.* $\frac2KR+\rho\sin(\frac{\theta_0}2+\frac4K)\le(\frac{16}K+\frac{\theta_0}2)\rho\le\theta_0\rho$, using $K\ge32/\theta_0$.

*Local fix (backtrack threshold).*
- The step "if $\alpha_{\rm arc}$ had both endpoints on $S_Q^+$ ... creating a $\frac13R$-backtrack" needs a displacement along $e_L$ of at least $\frac13R$ from $S_Q^+$ to $p_0\in\overline{\frac13Q}$.
- Both points lie in the strip of half-width $\frac RK$, so writing $s-p_0=ae_L+be_L^\perp$ with $|b|\le\frac{2R}K$ only gives $a\ge\frac R3-|b|\ge(\frac13-\frac2K)R$.
- Fix: define $\mathcal G_{\rm back}$ with threshold $\frac14R$. Then the coordinate peak is $\ge(\frac1{4\sqrt2}-\frac2K)R>\frac R9$ for $K\ge32$, and $H_n=\frac R9$ changes $256(M+1)^2$ to $288(M+1)^2$. Nothing else changes; the chord bound becomes $|v|\ge(\frac23-\frac4K)R>\frac R2$.

*Scope (the main point).*
- 26.2 controls the **combinatorics and directions**: how many scales see a change, plus directional and Lipschitz locking inside coronas.
- It does not control the $L^1$ residual of the local lock across scales. Inside a corona, curves are $1.1\theta_0$-Lipschitz graphs, which allows $\beta_n\sim\theta_0$ at every scale; only $\sum\beta_n^2$ is controlled (Jones), not $\sum\beta_n$.
- So the per-scale straightening and rigidity errors are still not summable without loss of $\log L$. This is exactly the "(B-residual)" that §26's scope note and the §27 table list.
- **(B) is reduced to the gluing of a single corona, not resolved.**

### 160. Lemma 26.3 (lines 6498–6530): Correct after a stated local fix

*Part 1.*
- Witnesses give $\frac{1}{2h_1}\mathcal G_1\le G_1^*+2A_1$ (using $\lceil2\tilde h\rceil<4\tilde h$ for $\tilde h>\frac12$), hence $(G_1^*+2A_1)(G_2^*+2A_2)\ge\frac{1}{5184\sigma^2}$, so one of three terms is $\ge\Lambda$.
- The Stein–Weiss split at $\ell_i=\frac{\lambda a_i}{2A_1}$, $u=\frac\lambda2$ gives $\int g^{\rm mid}\le3a_i(1+\ln\frac{A_1}{a_i})$ and $|\{G^*>\lambda\}|\le\frac{6AH}\lambda$.
- The bilinear pullback on $G_1$ (25.3) applies to the four pieces: $309,\ 155,\ 155,\ 78$, totalling $\le\frac{500}\Lambda A_1A_2H_1H_2$ since $H\ge2$.
- Tails and middle window: $2^{b-a}=\frac{\Lambda}{868A_1A_2H_1H_2}$. Final constant $3.14\times10^7<4.4\times10^7$.
- (26.5) is correct.
- The switch cap $\exp(C_s\delta^{-1/3})$ is **conditional** on the open fold-set bound, as stated.

*Part 2.*
- Within a block the $e_2$-drift of $X_tz\cdot\nu_1$ is $\le\eta$, and the number of blocks follows from $\|g_2\|_\infty\le\frac{\dot A_2}{2|N_2|}$.
- Resets with $r_r\ge\eta$ have witnesses $\ge2r_r$ by 25.2(1).
- "Closes $\delta_I\le L^{-3}$ unconditionally on the unfolded set" still leaves the block fold set $\mathcal M_{{\rm fold},\eta}$, which is open.

*Part 3 (local fix).*
- With $A_m=[\frac{2^{m-1}}N,\frac{2^m}N)$ one-sided as written, a centred ball around $T_iz\in A_m$ containing the atom at $0$ needs radius $h\ge|T_iz|$, up to $\frac{2^m}N$. So $M^{\rm Lag}(z)\ge\frac{2^m\cdot A/k}{2\cdot2^m/N}=\frac12$, not $1$; the same holds for $S_0$.
- The script `test_sec26_gluing_and_a2.c` divides by the one-sided width $\frac{2^m}N$ rather than $2h$, so it computes a different, one-sided maximal function.
- Fix: take $A_0=(-\frac1{2N},\frac1{2N})$ and the symmetric annuli $A_m=\{\frac{2^{m-2}}N\le|x|<\frac{2^{m-1}}N\}$, which have the same measures. Then $M^{\rm Lag}\ge1$ on $\bigsqcup S_m$, and "$=$" should read "$\ge$".
- The $\Theta(\log k)$ sharpness conclusion stands.

### 161. Lemma 26.4 (lines 6551–6575): Correct

*Part 1.*
- The strain filter is 18.2(2) with $c_1=\frac{\sigma_{\min}}{80}$, giving $\frac{2A}{c_1}=\frac{160A}{\sigma_{\min}}$. Surviving resets containing $t_{\rm mid}$ lie in $J_{\rm str}(X_{t_{\rm mid}}u)$.
- Before the first firing among the $K$ directions, every $|\Delta\cdot\nu_m|\le2r_r$, so the FTC estimate of 25.2(1) gives $r_r\le6\sum_m\mathcal G_m(5r_r)$.
- Active-set cases: Case 1 gives $60K$. In Subcase 2a, $|\Delta\cdot\nu_m|\le L_*+2r_r$ and the window is $\le L_*+0.36r_r<\widetilde H$, giving $96K+2$ and $30(K-1)$. In Subcase 2b, integrating $\dot\Delta_\parallel$ to the exit time gives $2r_r+\mathcal G_{p_*}\le\sum_{m\ne p_*}\mathcal G_m(H')$, hence $60K+2$ and $\frac52(K-1)$. All are $\le98K$, with witnesses $<\frac5{16}$.

*Part 2.*
- In the $(e_p,e_q)$ frame every entry of $D_u\tilde b$ is $\le|Db|_F/\sigma_{\min}$, so on $\Omega^{\rm str}_{t,s}$ we have $D<\frac1{40}$ and $UW<\frac1{1600}$, and 25.1(1) gives $|\det|>0.917D_{pq}$.
- The anchors $t^*_{q,i}$ are fixed times, and $E_{q,i}\cap J_{\rm str}\ne\emptyset$ implies $t^*_{q,i}\in J_{\rm str}$, so the bilinear pullback holds on $\Omega^{\rm str}_{ij}\setminus\mathcal M^{\rm str}$.
- The Stein–Weiss constants with $\Lambda_K=\frac1{16(98K)^2}$ are right.
- The consequences, including (S1) and cost $\ge c(K,\sigma_{\min})L/\log L$ for this class, are **conditional** on the pairwise fold-set bound.

### 162. §26.3 [NUMERICAL] and §27

- I recompiled `scripts/test_sec26_gluing_and_a2.c` with `-Werror` and reran it: 0.6 s, `33 passed, 0 failed`. All printed numbers reproduce:
  - rigidity ratios $0.1845$, $0.072$–$0.128$, $0.008$–$0.112$;
  - roots $5.58$, $8.23$, $4.47$, $5.47$;
  - Lipschitz slope $0.0871$;
  - 9360 Jacobian checks, and 380 resets with 0 misses.
- The "abstract sharpness 4.0000" uses the one-sided normalization (item 160).
- **Overstatements.**
  - The §26 introduction says it "resolves the two complementary structural gaps inside (CORE-FLAT)".
  - The §27 table says Lemma 26.2 "upgrades Theorem 24.1's single-scale lock to all dyadic scales simultaneously with zero $\log L$ loss".
  - Both should say that 26.2 makes the *counting of changes* in structure and direction summable over scales and locks the direction within each corona. The $L^1$ residual per scale is not summable, and (B-residual), (A1) and (A2-residual) remain open. The right-hand column of §27 already says this.
- **Construction test.** (CORE-FLAT) holds on the sharp construction (Entry 39), so nothing here is inconsistent with the sharp rate.

*Addendum 2026-11-27 07:39 EST (snapshot 07:38, 6609 lines).*
- **Item 159 adopted.** $\mathcal G_{\rm back}$ now uses the threshold $\frac14R$, with $H_n=\frac R9$ and $288(M+1)^2$. The non-backtrack step now gives $|a|\ge(\frac13-\frac2K)R>\frac14R$, and the chord bound is $(\frac23-\frac4K)R$. (26.4) uses $\arcsin\frac4K$.
  - **Lemma 26.2 is now Correct.**
- **Item 160 adopted.** Part 3 now uses $N=k/A$, the symmetric core $(-\frac1{2N},\frac1{2N})$ and the symmetric annuli $\{\frac{2^{m-2}}N\le|x|<\frac{2^{m-1}}N\}$, with centred radii $h_0=\frac1{2N}$, $h_m=\frac{2^{m-1}}N$, and the conclusion reads "$\ge$". I checked $M^{\rm Lag}\ge1$ on each $S_m$ and the measures $|A_m|=\frac{2^{m-1}}N$.
  - **Lemma 26.3 is now Correct.**
- **Item 162, partly adopted.** The §26 introduction now says "attacks", lists (A1), (A2-residual) and (B-residual) as open, and describes 26.2 as making the counting of changes summable, with the per-scale $L^1$ residual left as (B-residual).
  - Still outstanding (cosmetic): the §27 table, line 6606, still says Lemma 26.2 "upgrades Theorem 24.1's single-scale lock to all dyadic scales simultaneously with zero $\log L$ loss". The gap column of the same row is accurate.

## Entry 42 — 2026-11-27 07:48 EST (snapshot of `research.md` as of 2026-11-27 07:43, 6867 lines)

New: §27 (lines 6602–6858), which attacks (B-residual) and (A2-residual); the summary is now §28. §1–§26 are unchanged; the cosmetic §27-table point of Entry 41 is resolved: §28 now describes Lemma 26.2 accurately, as making the counting of changes summable and locking direction within coronas.
- **All four lemmas are correct.** 27.3(1) is a genuine new unconditional result, but only for two-family straight shears.
- **(CORE-FLAT) and (S1) remain open.** §28 correctly lists (A1) and (B-residual) as open. Its description of (A2-residual)(ii) is narrower than what remains after 27.4 (item 166).

### 163. Lemma 27.1 (lines 6622–6668): Correct

- (1) $\tilde g_\perp'(\eta)=\int\partial_\eta b_\perp\psi_0=-\int\partial_\xi b_\parallel\psi_0=\int r_\parallel\psi_0'$, using integration by parts and $\int\psi_0'=0$. Hence $\mathrm{TV}\le\frac4{L^2}\|r_\parallel\|_{L^1}$.
- (2) The two endpoint squares share $\nu_0$-coordinates, so $g_\parallel$ cancels.
- (3) On a steady exact shear $\Delta_\perp$ is constant and $s_u=s_a+c(t-t_a)$.
  - $\Delta_\parallel(t_b)-\Delta_\parallel(t_a)=\frac1c\int_0^{\Delta_0}\int_{s_a+\theta}^{s_b+\theta}g'$.
  - The sweep condition makes $I_u\cup I_v$ cover $[s_a,s_b+\Delta_0]$, which gives (27.3) since $|Db|_F=|g'|$.
- *Scope.* Part 3 applies only to exact steady shears with constant cross-wind. Parts 1–2 are single-square identities.

### 164. Lemma 27.2 (lines 6672–6706): Correct

- (1) $b^{\rm com}=g(y-\phi)(1,\phi')$ is divergence-free, and $D\Phi\,b^{\rm com}=(g(Y),0)$. Since $|D\tilde b|_F=|g'|\le|D_zb|_F$, cost does not increase.
  - The singular values are $\frac{|\phi'|+\sqrt{4+\phi'^2}}2<1.147$, which gives the distance distortion $\frac43$ and the extra term $2\ln\frac43$ in $E_\varepsilon$.
  - For the straight shear, the ratio is $\le1+2M(|G'|)$, and $\int\ln(1+2M)\le\ln(1+6A)+6A\ln(1+\frac1{6A})\le1+\ln(1+6A)$.
- (2) The pushforward velocity is $D\Phi_t(b-\dot C)$, because $\partial_t\Phi_t=-D\Phi_t\dot C$.
  - Differentiating gives $D\Phi D_zbD\Phi^{-1}-\phi''(b_1-c_1)E_{21}$, using $E_{21}D\Phi^{-1}=E_{21}$.
  - $|AMA^{-1}|_F\le\sigma_{\max}^2|M|_F$.
- *Scope.* This covers exact curved one-family shears only. The scope note correctly leaves general wiggly coronas (with $\sum\beta_n=\infty$) to (B-residual).

### 165. Lemma 27.3 (lines 6723–6795): Correct

*Part 1.*
- The drift of $X_tz\cdot\nu_1$ is at most $|\sigma|\int\|g_2\|_\infty\le\frac{|\sigma|A_2}{2|N_2|}=d_1$, by zero mean and $\mathrm{TV}_{\rm period}=\dot A_2/|N_2|$.
- Coarse witnesses ($h_m\ge d_m$) collapse every time slice into $[z\cdot\nu_m\pm2h_m]$. The static map $\Phi_{0,0}$ preserves measure ($D_{12}$-sheeted, no fold).
- The four cases give $186624+2\cdot124416<440000$.
- *Reset corollary.*
  - Witnesses are $\ge2r_r$ (25.2(1)), and $2r_r>2^{-m-1}\ge\frac12\delta_I\ge d_m(I)$.
  - Half-shifted cost-time grids, with at most $3$ resets of cost $>2^{-m-2}$ per cell.
  - $\sum_IA_1A_2\le\frac142^{-m}A$, giving $3\cdot440000\cdot2\cdot\frac1{16}=165000$.
  - **Unconditional for two-family straight shears (any switching, simultaneous allowed).** It goes beyond the $\alpha=\frac12$ elimination of Neon 18.1, but only in this class.

*Part 2* (on $G_1$).
- Subcase 2A: $\mathcal G_2\le A_2/|N_2|$ pins $h_1\le72d_1$; $\int\Psi_1=5184\sigma^2A_1A_2/|N_2|$; then Markov and the pullback over the pair $(t_1,s_j)$ give $72\cdot\frac{15}{14}\cdot10368<800000$.
- Subcase 2B: multiplying the two witness inequalities gives $M\bar F_1>\frac1{41472\sigma^2A_2}$, using $41472\sigma^2A_1A_2\le\frac12$.

*Part 3.*
- At fixed dyadic witness scales, $\frac14R_1R_2\le1296\sigma^2\sum_{ij}\mathcal G_{1,i}\mathcal G_{2,j}$. By Tonelli, $\int F_{1,i}=2R_1a_i$ for every $R_1$. Markov and pullback then give $\frac{311040}{14}$.
- Cosmetic: the witness cells with $2\varepsilon\le h<\frac12$ number $\le(\log_2\frac1{2\varepsilon}+1)^2\approx(1.44L)^2$, not $L^2$. The stated $2.5\times10^6L^2$ still holds for $L\ge1$.

*Part 4.*
- In the oscillation bound from (19.8), both trajectories stay in a band of width $2r_V\le1$, uniformly in $t$, so $\int\rho_1\le r_VA_H$.
- For $h\ge\rho_1$, centring at the row midpoint shift $c(t,y_0)$ and using the collapsed density $F_{V,y_0}$ gives the weak-$(1,1)$ bound $\frac{6A_V}\lambda$.
- This is a maximal-function bound above the row-oscillation scale, not a reset bound.

*Scope.* Parts 2–3 hold modulo the fold set and the stopped set ($G_1$). What remains is described accurately in the scope note: witnesses below the drift in both families, at $\delta_I\in(L^{-2},1]$.

### 166. Lemma 27.4 (lines 6806–6835): Correct as stated; scope narrower than claimed

*Part 1(a).*
- For far sector pairs, $|\sigma_{rq}|\ge\frac12$, so every entry of $D_u\tilde b$ is $\le2|Db|_F$. Strain $<\frac1{80}$ then gives $D<\frac1{40}$ and $UW<\frac1{1600}$, and 25.1(1) gives $|\det|>0.9D_{rq}$.
- Normalizing epoch by epoch cancels $|N_r|$. The Stein–Weiss constants ($320+80+80+20$, with $\frac{10}9$) are right.
- (27.6) is correct.

*Part 1(b).*
- The six test directions include $\omega_{\alpha_1}^\perp=\omega_{\alpha_1+3}$, so $|\Delta|\le2\sqrt2r_r$ until the first firing, giving $r_r\le6\sum_\alpha\mathcal G_{\Sigma_\alpha}(3r_r)$.
- A far active pair gives (i) with $C=360$.
- The single-direction subcase follows from 26.4(1), giving $578$ and $90$ (2a) or $362$ and $7.5$ (2b).

*Part 2.* I checked the rank-one cancellation: $D_u\tilde b_r=\frac{g_r'}{\sigma_{pq}}(\sigma_{rq},\sigma_{pr})^T(-\sigma_{pr},\sigma_{rq})$ and $|\sigma_{pq}|\ge\frac{3}{\pi}\cdot\frac\Delta6$. Every entry is $\le2\pi\Delta|g'|\le\frac{\pi^2}3|g'|$.

*Scope (main point).*
- (i) Case (b)(ii) is **not resolved**: several directions active only in an adjacent pair $\Sigma_{\alpha_0}\cup\Sigma_{\alpha_0+1}$.
  - This includes well-separated configurations, for example many directions near $0^\circ$ and near $45^\circ$. Those lie in adjacent $30^\circ$ sectors, so neither (27.6), nor the single-direction subcase, nor Part 2 (width $\le\frac\pi6$) applies.
  - Rotated sector partitions might fix this; that is not done.
- (ii) Part 2 bounds the measure of the cone sets, but it has **no reset inclusion**: there is no analogue of (b) placing resets of a narrow-cone flow into $\bigcup\Omega^{\rm cone}_{\rm far'}$.
- So the claims in the introduction and in §28 that 27.4 "removes $K^2/\sigma_{\min}$ for infinitely many angles" hold for the set bounds (27.6)–(27.7), not for reset counts in general multi-angle flows.
- The scope note and §28 (A2-residual)(ii) list only the superposition of ultra-narrow and far shears; (i) and (ii) above should be added.

### 167. §27.3 [NUMERICAL]

- I recompiled `scripts/test_sec27_residuals.c` with `-Werror` and reran it: 1.0 s, `20 passed, 0 failed`. All printed numbers reproduce:
  - TV $5.429\cdot10^{-2}\le5.443\cdot10^{-2}$;
  - cross-wind $0.730$;
  - $\sigma_{\max}=1.1328$, costs $1.600\le1.998$;
  - Glimm $1.600\cdot10^{-5}\le1.714\cdot10^{-5}$;
  - mixed $4.23\cdot10^{-3}\le4.55\cdot10^{-3}$;
  - row coherence $0.570$;
  - $37466$ and $22464$ Jacobian checks.
- Test 5 is a heuristic search.

## Entry 43 — 2026-11-27 08:27 EST (snapshot of `research.md` as of 2026-11-27 08:19, 7058 lines)

New: §28 (lines 6860–7049), which attacks both parts of (A2-residual); the summary is now §29. §1–§27 are unchanged. This was top priority, since (A2) is part of (CORE-FLAT).
- **Verdicts:** 28.1 and 28.2 are correct after stated local fixes; 28.3 is correct.
- 28.2 is the most substantial result: with the fixes below, it removes every dependence on the number of angles, modulo the Whitney fold set (A1).
- **(CORE-FLAT) and (S1) remain open:** (A1), (B-residual) and part of (A2-residual)(i).

### 168. Theorem 28.1 (lines 6891–6943): Correct after a stated local fix

*Part 1.*
- On $G_1$, $UW<\frac1{16}$ along the whole trajectory, so $a_t,d_t\in(\frac{14}{15},\frac{16}{15})$ by 25.1(1).
- Changing variables along the transverse segment gives $\frac1{2h}\mathcal G_1\le\frac{32}{15}M_{e_2}(\mathbf 1_{G_1}\mathcal I_1)$ pointwise.
- 1D weak-$(1,1)$ on lines in $[-\frac12,\frac32]^2$ (four copies of the torus), with $\int\mathcal I_1=A_1$, gives $25.6\frac{A_1}\lambda$.

*Part 2* (I checked every inequality).
- Case $S_1$:
  - $B-A>r_2-\frac2{15}\cdot3r_2$, using $|d_t(u_1^*,\cdot)-d_t(u_{1,0},\cdot)|<\frac2{15}$;
  - the $\eta$-sets have $u_2$-length $\ge\frac{15}{16}\cdot\frac35r_2$;
  - $|c_t|\le M_aW\le\frac{16}{15}W$;
  - 1D coarea in $u_1$ and Tonelli then give $\frac{15}{32}r_2\widetilde{\mathcal G}_{1,S_1}$.
- Case $F_1\times F_2$:
  - the edges map beyond $\xi_0\pm1.8r_1$ and $\eta_0\pm1.8r_2$, since $a_s,d_t>\frac{14}{15}$ and the flat-epoch drifts are $\le r_m$;
  - a linear homotopy to the translation inside the convex half-planes gives degree $1$ on $R'$;
  - $\det D\widetilde\Phi_{t,s}=a_{t,s}$ (or $d_{s,t}$) $\in(\frac{14}{15},\frac{16}{15})$, because $UW<\frac1{16}$ along the $G_1$ trajectory.
- The split of $36\widetilde{\mathcal G}_m\ge r_m$ into $S$ and $F$ parts gives $\min(\frac5{768},\frac5{27648})$.

*Part 3.*
- Each $\widetilde P\supset P_*$ has $|\widetilde P|\le2|P_*|$.
- The Vitali sum should be taken over the disjoint $P_*\subset G_1$ (not over $\widetilde P$, which may leave $G_1$). Then the bilinear pullback $\iint_{G_1}\mathcal I_1\mathcal I_2\le\frac{15}{14}A_1A_2$ applies; for simultaneous flows, $G_1$ excludes the continuous-time fold set. The constant is unchanged ($6.83\cdot10^6$).
- Tails: the witness segment lies in $P_*\subset G_1$, so $M^{\rm unf}_1\ge\frac{2^k}{72|\sigma|}$. The balancing is checked.
- **(28.3) is correct.**

*Local fix (the "Furthermore" sentence of Part 3).*
- The statement narrows the remaining (A2-residual)(i) to "fold-crack-punctured tiny boxes", using adaptive drift-block lumping at $\eta_I=\delta_I e^{-\delta_I^{-1/3}}$ and the strong maximal function on $\{M_S\mathbf 1_B\ge10^{-3}\}$. The proof gives no argument for this.
- The sketch is plausible, but:
  - (a) 26.3(2) at $\eta_I$ gives $H\lesssim\delta_I^{-1/3}$, but only off the block fold set $\mathcal M_{{\rm fold},\eta_I}$;
  - (b) removing boxes dense in $B$ costs $\lesssim|B|\log$, where $|B|\ge|\mathcal M_{\rm fold}|$.
- So the narrowing holds only modulo (A1). It should be labelled a remark, or proved with that qualification.
- The globally unfolded case ($G_1=\mathbb T^2$, i.e. $\sigma^2\mathcal I_1\mathcal I_2<\frac1{16}$ everywhere and no folds) is a restricted class.

### 169. Theorem 28.2 (lines 6960–7004): Correct after a stated local fix

I checked the Whitney geometry, the Jacobian bound, the two firing inequalities at the median direction $\omega_1$, and the branch analysis A / B1 / B2, together with the Event 1/2 measure bounds. The bounds use cutoff truncation, so $\int g^{(u)}\le3a_r(1+\ln\frac u{3a_r})$, bilinear pullback with constant $\frac{10}9$, and dyadic pigeonhole in $j'$. They are sound. Four steps need repair.
- **(i) Weights.** $\tilde g_r$ is defined with the indicator $\{t_r^*\in J^{\rm univ}_{\rm str}(w)\}$, threshold $\frac1{160}$. But $Q$ counts a pair only when $w\in\Omega^{\rm W}$, i.e. both anchors lie in the shorter Whitney window (threshold $c_1=\frac1{12000}$).
  - So the level-0 step "$Q(w)\ge\frac1{4800^2}$" fails when the sector weights come from epochs outside $J^{(0)}_{\rm W}(w)$.
  - Fix: run the whole case analysis with weights $\tilde g^{I_r}_r:=\mathbf 1_{\{E_r\cap I_r\ne\emptyset\}}\tilde g_r$. The firing inequalities only involve epochs meeting $I_r$, and their anchors lie in $I_r$, which is inside every unstopped window. Since $Q\ge Q^{I_r}$ and $S_{\rm stop}\ge S^{I_r}_{\rm stop}$, the measure bounds are unaffected.
- **(ii) A constant.** In Branch A (stopped), $S_{\rm stop}\ge\frac{c_2}{16\cdot480000}=8.7\cdot10^{-12}<\Lambda_2=10^{-11}$. Fix: take $\Lambda_2=5\cdot10^{-12}$; the Event 2 bound doubles and $C_{\rm W}\le10^{15}$ still holds.
- **(iii) A false claim.** In Branch B2, "$\Delta_*=\Delta_0$ puts $F_*\subset D_0$, never stopped" is false. When $\Delta_*=\Delta_0=8\Delta_3$, $F_*$ also contains $D_1$, $D_2$ and $D_3=(\frac\pi{48},\frac\pi{24}]$, and $D_3$ can be stopped at $k_*=3$.
  - Fix: in that subcase $\widetilde\Lambda_1\le\frac{240}\pi$ and $\Delta_{k_*}\ge\frac{\theta_r}{16}>\frac{\Delta_0}{16}$, so $S_{\rm stop}\ge\frac{c_2\Delta_0}{16\cdot2400}\approx1.1\cdot10^{-10}>\Lambda_2$ without the $\widetilde\Lambda_1$ cancellation.
- **(iv) Expanded pairs.** In Branch B2 (stopped), the pairs $(q,r')$ with $q\in N_*$ have $\angle(e_q,e_r)<\theta_q+\theta_r<4\Delta_{j'}$ at $j'=k_*-3$, so the sector distance can be $3$ or $4$, not $\le2$. Also, the window that contains $I_r$ is $J^{(j',\alpha_{j'}(r))}_{\rm W}$, not the window of $\alpha_{j'}(q)$ or of $\beta'$ that $\Omega^{\rm W,(j',\gamma',\beta')}$ uses. Fix:
  - take expansion radius $4$ in $\mathcal W^{\rm exp}_j$ (then $\mathrm{dist}\ge4$ and $|\sigma_{pq}|>2.98\Delta_j$);
  - let $\Omega^{\rm W}$ for a pair be the union over windows of all sectors within distance $4$ of either endpoint, and define $\mathcal M^{\rm W}_{\rm fold}$ with these sets.
  - I re-ran the Part 1 estimate for these windows. Type (i) entries are $\le\frac{77\cdot99}{2.98}\Delta_j<21$, contributing $<0.0035$. Type (ii) entries are $\le114\frac{\Delta_{j'}^2}{\Delta_j}$, contributing $<0.0152$. The total is $<0.019<\frac1{40}$, so $|\det|>0.9D_{pq}$ still holds, and the degree per sector stays bounded.
- With (i)–(iv), each branch closes:
  - A unstopped: pair with the opposite median half, weight $\ge\frac1{240}$.
  - A stopped: $\theta_r\le16\Delta_{k_*}\le\frac{16}{c_2}\sum\Delta_{j'}^2\mathcal I$, with $q=r$.
  - B1: as A, using the $N_*$ weight.
  - B2 unstopped: each median half of $B_0$ carries $\ge\frac12\sum_{B_0}\tilde g\ge c\widetilde\Lambda_1$, because $N_*\subset B_0$ up to light sectors of total weight $<\frac1{120}$, so $\widetilde\Lambda_1$ cancels.
  - B2 stopped: by (iii) and (iv).
- **Scope.**
  - (28.4) bounds the resets of each cell modulo $|\mathcal M^{\rm W}_{\rm fold}(b|_I)|$. The consequences ((H-COUPLE-WEAK), (S1) and cost $\ge cL/\log L$ with a universal $c$, for at most $e^{C_s\delta_I^{-1/3}}$ switches per cell) are **conditional on the Whitney fold-set bound**, as stated.
  - "(A2-residual)(ii) completely closed" in §29 is accurate modulo (A1) and the fixes. This supersedes the scope remark of item 166.

### 170. Lemma 28.3 (lines 7016–7028): Correct

- `referee-scripts/neon_sec28_glimm_dipole.py` implements Construct (18.12) from the shift definitions, takes the zero-mean periodic inverses, and checks the decomposition exactly (error $0$). On $\mathbb Z_{32}^2$ it gives:
  - $\|M_{1,1}\|_1=4$ for $K=1$;
  - $\|M_{0,1}\|_1=17.31,\ 26.75,\ 32.31$ for $S=4,8,12$, each above the claimed lower bounds $11.56,\ 21.25,\ 27.06$.
- This matches the authors' values.
- It is a second obstruction to term-by-term integration, complementing Carbon 25.2(2a). It concerns a proof strategy, not (Q0) itself.

### 171. §28.4 [NUMERICAL] and §29

- I recompiled `scripts/test_sec28_a2_resolution.c` with `-Werror` and reran it: 1.5 s, `27 passed, 0 failed`. All printed numbers reproduce:
  - $|\Omega|/(A_1A_2)\approx381$ for $K=8$ to $512$;
  - (NON-MONO-BOX) minimum $0.0127$;
  - $30296$ Jacobian checks;
  - $876$ resets with $0$ misses (all $187$ low-strain resets fall in Event 2);
  - $\|M_{0,1}\|_1$ as above.
- In §29: (A2-residual)(ii) is closed modulo (A1) and the fixes of item 169. The description of the remaining (A2)(i) rests on the unproved "Furthermore" sentence (item 168). (B-residual) and (A1) remain open.
- **(CORE-FLAT) and (S1) remain open.**

*Addendum 2026-11-27 08:33 EST (snapshot 08:32, 7058 lines; only §27 changed).*
- **Item 165, cosmetic point adopted.** Lemma 27.3 Part 3 now counts $(\log_2\frac1{2\varepsilon}+1)^2=(L/\ln2)^2<2.11L^2$ witness cells, with $47000L^2$; the final $2.5\cdot10^6L^2$ is unchanged.
- **Item 166 adopted.** The scope note of Lemma 27.4 now lists the three cases that 27.4 alone leaves open: adjacent $30^\circ$ sector pairs with several directions, the missing reset inclusion for narrow cones, and ultra-narrow plus far superpositions. It points to Theorem 28.2 for all three.
  - That matches my reading in item 169: 28.2 covers them modulo (A1) and the four fixes listed there.
- §28 is unchanged, so the fixes of items 168–169 are still outstanding.

## Entry 44 — 2026-11-27 09:04 EST (snapshot of `research.md` as of 2026-11-27 09:01, 7320 lines)

New: §29 (lines 7051–7310), a topological attack on (A1); the summary is now §30. §1–§28 are unchanged, so the fixes of items 168–169 are still not adopted. Top priority, since (A1) is a core part of (CORE-FLAT).
- **All three theorems are correct.**
- **(A1) is not proved.** §29 reformulates (A1) as a bound on a final-map excess intersection count, and proves it for $\le3$ epochs (continuum) and $\le5$ epochs (discrete ncross only). It refutes the raw-geometric and polygonal variants.
- **The §29 introduction and the §30 summary misstate the status of (B)** (item 175).

### 172. Theorem 29.1 (lines 7090–7172): Correct

*Part 1(a).*
- On $X_s(\Omega_{t,s})$, $UW<\frac1{16}$ on $[s,t]$, so $\partial_{w_1}\widehat\Phi_1\in[\frac{14}{15},\frac{16}{15}]$ (25.1(1) with $D\equiv0$).
- $\mathcal E_{\rm stop}\le\mathcal E_{[\lambda,\Lambda]}$ is immediate.
- $\le\Lambda|E_{\rm sun}|$: modulo $1$, each regular $q$ has exactly one $R_+$ preimage (the bijection of 24.1(2a)), and the others lie in $E_{\rm sun}$; then use the area formula.
- $\le\frac87$TV: $k\ge2$ preimages of slope $\le\frac{16}{15}$ give $\rho\ge\frac{15}{16}k\ge1+\frac78(k-1)$.
- $\le\frac12\mathcal E_{\rm geom}$: $N^{[\lambda,\Lambda]}\le N^+=1+N^-$.
- Lower bound: by the area formula and $\partial\Phi_1\ge\frac{14}{15}$, $|\mathcal M_{\rm fold}|\le\frac{15}{14}\iint k\mathbf 1_{k\ge2}\le\frac{15}7\mathcal E_{\rm stop}$.
- Direct TV bound: $\rho\ge\frac{15}8$ on $F$.
- This tightens Carbon 24.2(1b) from $\frac{225}{89}$ to $\frac{15}7$.

*Part 1(c).*
- (1) On $[\rho,\frac14-\rho]\times[\rho,\frac18-\rho]$, $X_{1,1}=\epsilon x_0-(1-\epsilon)y_0$ is nearly constant, and is re-attained on the ramp because $X_{1,1}(\frac14+\eta+\rho)<-(1-\epsilon)y_0-\epsilon$. The area is $>\frac1{34}$, while $(a_1)_-$ is confined to the ramp ($\le4.2\epsilon$).
- (2) and (4) checked.
- (3) follows from (2)(c).

*Part 2.*
- (a) Continuum: $(a_1)_-\le|h_1'||v_1'|$. Discrete: $\sum_{y_0}(\Delta_xX_{1,1})_-\le|\Delta v|K_H$, by telescoping over a window of $|\Delta v|$ rows.
- (c), continuum: $\int(a_1)_-\ge3d$ on each of the $2^{m-2}$ swept intervals, over two twins and $y_0\in[0,d]$, giving $3\cdot2^md^2=\frac{2^m}{128m^2}A_VA_H$.
- (c), discrete: the PL extension agrees with the map on $\mathbb Z^2$, with Lipschitz constant $41^m<2^{6m}=\frac d{16}$. So integer rounding costs $<\frac d{16}$, and the drop is $>\frac{23}8d$ per interval.
- (d) Points outside $W_0$ never move, $|W_0|\le10d$ and $\|DX_1\|\le60^m$. Hence $E_\varepsilon\le2|W_0|m\log60<5.12$ uniformly in $m$ and $\varepsilon$.
  - This proves the uniform (S1) that the proof of Carbon 25.2(2b) did not give (Carbon Entry 30, item 105). It is the area argument I suggested there.
- (b) relies on Construct's (18.9) construction. The authors' script reproduces linear growth $0.388\to3.163$ for $M=4$ to $32$ (above the analytic bound).

*Scope.* Part 1 reduces stopped folds to the bigon-filtered final-map excess, which is a reformulation. Part 2 shows which excess functionals can hold: raw geometric and polygonal excess are refuted from 4 epochs on, while the bigon-filtered one (A1) is open from 4 or 5 epochs.

### 173. Theorem 29.2 (lines 7189–7259): Correct

*Part 1 (29.2).*
- Step 1: discrete rising sun on the cyclic extension; the non-records $E$ bound the collisions, and each block of $E$ has $b-a+1\le\sum(1-\Delta g)_+$.
- Step 2: since $x'_i\notin A$, every transition of $v$ in $J_i$ is an interior endpoint, and $J_i$ is covered by the half-integer jump sets $K_y$ ($y\in(y_i,y_{i+1})$) and by $S_y$ ($y\in[y_i,y_{i+1})$).
- Step 3: subadditivity, one-element deletion ($|K'_y|\le d_H(y)$), and summation over $x_0$ give $|A|D_H+2K_HD_V=4K_VK_H-|A||B|$. The signed version is analogous.

*Part 2 (29.3).*
- I checked that the six sets cover $(\cup S_V)\cap(\cup S_H)$ for $V_1H_1V_2H_2V_3$, by case analysis on membership in $S_{V,2}$, $S_{H,1}$, $S_{V,3}$ and $S_{V,1}$.
- The four product cardinalities hold because shifts preserve rows or columns within an epoch.
- Sets 5–6 are bounded by $|A_1||B_2|+E^{\rm fresh}_{\rm col}(V_2H_1)$ and its mirror. The two $|A_2||B_\cdot|$ deficits cancel exactly, giving $4K_VK_H$.

*Part 3.* (a)–(c) are explicit finite computations, reproduced by the authors' script.

*Independent check.* `referee-scripts/neon_sec29_ncross.py` gives:
- $3000$ random 2-epoch maps with endpoint duplication: $0$ violations of either bound in (29.2);
- $1500$ random 5-epoch words: $0$ violations of (29.3), with maximum ratio exactly $1.0000$ (sharp).

*Scope.* By Part 3(a), set-union ncross does not control $\#{\rm empty}$ or folds. So (29.3) is a combinatorial law about boundary crossings, not a bound on (A1), even for $\le5$ epochs. The "unified strengthened law" is simulated-annealing evidence only.

### 174. Theorem 29.3 (lines 7265–7284): Correct

- $X_1=H_g\circ V_g$ with a $\delta$-periodic square wave $g$, amplitude $\frac\delta4$. On the bands, the two flat half-plateaus of each $x_0$-period land on the same $q$-interval: one shifts by $+\frac\delta4$, the other by $-\frac\delta4$.
- Hence $N^{\rm stop}=N^{[\cdot]}=2$ and $\rho=2$ there, giving $0.92\cdot0.46>\frac25$. Also $\|g'\|_1=1$.
- *Scope.* Since $A_VA_H=1$, this does not contradict $\mathcal E\le CA_VA_H$. It shows that $L^\infty$/$L^1$ displacement and half-space data cannot substitute for $A_V$ and $A_H$.

### 175. §29.4 [NUMERICAL] and §30

- I recompiled `scripts/test_sec29_topo_intersection.c` with `-Werror` and reran it: 0.6 s, `14 passed, 0 failed`. All printed numbers reproduce:
  - sandwich chains;
  - discrete horseshoe ratio $1.0231>1$ at $m=6$;
  - deficit-lemma maxima $0.3571$ and $0.7143$;
  - ncross maximum $1.0000$;
  - $\mathrm{ncross}_{\rm mult}=17$ and $E^{\rm fresh}_{\rm col}=2$;
  - tiled-swap values $\mathcal E_{\rm good}\approx0.47$, TV $\approx0.48$.
- **Overstatement in the §29 introduction ("With (B) and (A2-residual) Part (ii) closed (Sections 26–28)") and in §30 ("(B) and (A2-residual) Part (ii) are closed"; "the sole surviving core ... is Part (ii) ... (A1) ... plus the residual ... (A2-residual) Part (i)").**
  - (B) is not closed. Lemma 26.2 controls change counts and directions but not the per-scale $L^1$ residual (item 159). Lemma 27.2 straightens only exact curved one-family coronas, and its own scope note leaves the general wiggly case to (B-residual) (item 164).
  - (A2-residual)(ii) is closed only modulo (A1) and the four fixes of item 169, which are not yet adopted.
  - So the open core of (CORE-FLAT) is (A1) + (B-residual) + part of (A2)(i), not (A1) alone.
  - Also, the "equivalently" in §30, linking the continuum $\mathcal E_{[\cdot]}$ bound, discrete $\#{\rm empty}\le2K_VK_H$, the unified ncross law and $\mathcal J_{\rm rec}\le CA_VA_H$, is not proved. These are related but distinct statements.
- **(CORE-FLAT) and (S1) remain open.**

*Addendum 2026-11-27 09:06 EST (snapshot 09:05, 7322 lines; only §28 changed).*
- **Item 168 adopted. Theorem 28.1 is now Correct.**
  - The globally unfolded case is now labelled a restricted class.
  - The Part 3 Vitali sum now runs over the disjoint $P_{*,i}\subset G_1$.
  - The former "Furthermore" sentence is now a separate remark, explicitly conditional on (A1). It names the block fold set $\mathcal M_{{\rm fold},\eta_I}$ and the $|B|\log$ cost with $|B|\ge|\mathcal M_{\rm fold}|$.
- **Item 169 adopted. Theorem 28.2 is now Correct.** I checked each fix in the new text:
  - (i) The branch analysis now runs with $\tilde g^{I_r}_r=\mathbf1_{\{E_r\cap I_r\ne\emptyset\}}\tilde g_r$, with $Q\ge Q^{I_r}$ and $S_{\rm stop}\ge S^{I_r}_{\rm stop}$.
  - (ii) $\Lambda_2=5\cdot10^{-12}$, and the Branch A value $8.68\cdot10^{-12}>\Lambda_2$.
  - (iii) Branch B2 (stopped) is split.
    - In case $\Delta_*=\Delta_0$, necessarily $k_*=3$, because $\theta_r>\Delta_0$ forces $\Delta_{k_*}>\Delta_0/16$. Then $S_{\rm stop}\ge\frac{c_2\Delta_0}{16\cdot2400}\approx1.1\cdot10^{-10}$.
    - In case $\Delta_*=\frac5{\widetilde\Lambda_1}$, $\widetilde\Lambda_1$ cancels.
  - (iv) $\mathcal W^{\rm exp}_j$ now has radius $4$, and $\Omega^{\rm W,(j,\gamma,\beta)}$ is the union over windows of sectors within distance $4$ of either endpoint. In B2 the window of $\alpha_{j'}(r)$ therefore qualifies, and the degree bound is $144$.
  - Part 1 constants: $|\sigma_{pq}|>\sin\frac{3\pi}{192}>\frac1{21}$ for $j\le2$; type (i) $<21$ (contribution $0.0035$); type (ii) $\frac{18.5^2}{2.98}<115$ (contribution $<0.0154$). Total $<0.019<\frac1{40}$, which matches my item 169 estimate.
- **Item 175 is still outstanding.** The §29 introduction and §30 still call (B) "closed". The open core of (CORE-FLAT) remains (A1) + (B-residual) + part of (A2)(i). (A2)(ii) is now closed modulo (A1).

*Addendum 2026-11-27 09:12 EST (snapshot 09:12; only the §29 introduction and §30 changed).*
- **Item 175 adopted.**
  - The §29 introduction now says (A2-residual)(ii) is closed modulo (A1), that Section 27 straightens only exact curved one-family coronas, and that (B-residual) and (A2)(i) remain open alongside (A1).
  - §30 now lists the open core of (CORE-FLAT) as (1) (A1), (2) (B-residual) and (3) (A2-residual)(i). It calls the discrete and continuum targets "related" rather than "equivalent".
- This matches my reading, so there are no open points on Neon §1–§30.
- **(CORE-FLAT) and (S1) remain open.**

## Entry 45 — 2026-11-27 09:37 EST: standard-facts audit (new rule)

Per the new rule from Ahmed: standard facts are to be cited, not reproved, and invented names are to be flagged. Verdicts are unchanged: everything below is correct, but should be cited or renamed.
- **Scope.** This entry audits the current frontier, §24–§29. Earlier sections will be audited when Neon revises or builds on them.
- **Locators.** Each locator below was checked. Where only the paper and section could be confirmed, no lemma number is given.

### 176. Known theorems reproved (please cite instead of proving)

1. **Theorem 25.1(1)** (the "oblique Brouwer-degree barrier"), and the same step in **Theorem 28.1(2), Case 3**.
   - Each edge of $\partial R_0$ maps into its own half-plane, and the straight-line homotopy to a rectangle shows that every point of $Q_{\rm in}$ is attained.
   - This is exactly the **Poincaré–Miranda theorem** applied to $\Phi-y$: W. Kulpa, "The Poincaré–Miranda theorem", *Amer. Math. Monthly* 104 (1997), no. 6, 545–550 (C. Miranda, 1940).
   - Please cite it and drop the hand-made degree computation.
2. **Lemma 26.2.** Two parts are standard.
   - The nine $\frac13$-shifted dyadic trees (the claim that some tree places $z$ in the middle third of its square at every scale, and the proof via $2^n\cdot\frac13\in\{\frac13,\frac23\}\bmod1$) are the **three-lattice theorem** ("one-third trick"): A. K. Lerner and F. Nazarov, *Intuitive dyadic calculus: the basics*, arXiv:1508.05639, §3 "The three lattice theorem".
   - The angle-stopping construction of "corona roots" is a **corona (stopping-time) decomposition** in the sense of G. David and S. Semmes, *Analysis of and on Uniformly Rectifiable Sets*, Math. Surveys Monogr. 38, AMS 1993. The name "corona" is correct; please cite it.
3. **Lemma 26.3(1).** The one-dimensional step (truncating $g_{1,i}$ at $\ell_i=\frac{\lambda a_i}{2A_1}$ and $\frac\lambda2$, giving $|\{G_1^*>\lambda\}|\le\frac{6A_1H_1}\lambda$) is the **Stein–Weiss lemma** on sums of weak-$L^1$ functions: E. M. Stein and N. J. Weiss, "On the convergence of Poisson integrals", *Trans. Amer. Math. Soc.* 140 (1969), 35–54.
   - The text already uses the name, but reproves the lemma; please cite it.
   - The bilinear extension on the fold-free set is new and should stay.
   - Part (3) (sharpness of the $\log k$ factor for abstract maps) is the classical sharpness of this lemma.
4. **Theorem 29.1(1b).** "Each component of $E_{\rm sun}$ is a maximal outermost bigon, with $f(a_i)=f(b_i)$ and $f<f(a_i)$ inside" is **F. Riesz's rising-sun lemma**: F. Riesz, "Sur un théorème de maximum de MM. Hardy et Littlewood", *J. London Math. Soc.* 7 (1932), 10–13.
   - Please cite it. Calling these intervals "Whitney bigons" adds nothing; "bigon" in the curve literature refers to the bigon criterion for minimal intersection on surfaces, which is not used here.
5. **Repeated tools.** These are used correctly but stated without references:
   - 1D Hardy–Littlewood weak-$(1,1)$ via Vitali covering (26.3, 27.3(4), 28.1(1)): E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton 1970, Ch. I, §1.
   - Area and coarea formulas: L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, §§3.3–3.4.
   - The dyadic Whitney decomposition of 28.2: Stein 1970, Ch. VI, §1.
   - Please add these references; no change to the proofs is needed.
6. **A possible further case (no citation requested).** The fold barrier of **Theorem 25.1(2)** ($e^{2D}UW\ge1$; for shears, $\mathcal I_1\mathcal I_2\ge1/\sigma^2$) looks like a Lyapunov-type inequality for a planar linear system with mixed boundary data. I could not confirm a precise reference for this form, so I am not asking for a citation; the short proof should stay.

### 177. Invented names (please replace with plain descriptions, or explain them as local labels)

These names present the authors' own steps or objects as if they were named results. The literature does not use them.
- **24.1:** "Reverse $W^{1,1}$ Affine Bound".
- **25.1:** "Oblique Brouwer-Degree Barrier" (this is Poincaré–Miranda), "Sharp Fold Law".
- **26.2:** "9-Tree Corona Gluing", "Lipschitz-Graph Lock".
- **26.3:** "Bilinear Stein–Weiss Entropy-Weighted 2D Rising Sun", "Drift-Block Lumping".
- **27.1:** "Trigger-3 Annihilation", "Cross-Wind Strain Elimination".
- **27.3:** "Dynamical Coherence".
- **28.1:** "(NON-MONO-BOX)", "unfolded-box".
- **29.2:** "Fresh-Collision Deficit Lemma".
- **29.1:** "Whitney bigon" / "bigon-pocket".
- **§§28–30:** "fold-crack-punctured tiny boxes".
- **Throughout:**
  - "2D cross-coupled rising-sun set" (from 13.3 on). This is a new 2D object, and Riesz's name refers only to the 1D lemma. Call it, for example, "the coupled maximal set $\Omega_{\rm Lag}$".
  - "Glimm pairwise" (27.3, 28.3). Glimm's interaction functional (J. Glimm, *Comm. Pure Appl. Math.* 18 (1965), 697–715) concerns wave interactions in conservation laws. The bilinear sums here are not that functional; either drop the name or state the analogy once.
- Definitional labels for the authors' own hypotheses (CORE-FLAT, (A1), (A2), (B), Trigger 1/3) are fine as labels.

## Entry 46 — 2026-11-27 10:12 EST (snapshot of `research.md` as of 2026-11-27 10:01, 7629 lines)

New: §30 (lines 7315–7620) and the revised §31. §30 proves causal crossing laws for discrete half-plane words with few epochs, and lists obstructions at 6 or more epochs. Restricted class.
- **All three theorems are correct.**
- **No claim toward (S1) or (S2), and no construction of cost $o(L/\log L)$.**
- **One substantive correction is needed.** §30 and §31 treat the 4-sign law $\#{\rm empty}_{\rm row}\le C_{\rm row}$ at $n_{\rm ep}\ge4$ as open, but Construct Theorem 20.1 refuted it at 4 epochs (item 178).
- The standard-facts and naming requests of Entry 45 (items 176–177) are not yet addressed.

Scripts: `referee-scripts/neon_sec30_causal.py`, `neon_sec30_more.py`, `neon_sec30_p2check.py` (each runs in under 3 s).

### 178. Theorem 30.1 (lines 7378–7432): Correct

- **(1)** The 2-epoch case counts the gaps of $g_{y_0}(x_0)=x_0+h_1(y_0+v_1(x_0))$ and telescopes over $\Delta v_1(x_0)$. This gives $\#{\rm empty}_{\rm row}\le\sum(\Delta v_1)_+\sum(\Delta h_1)_++\sum(\Delta v_1)_-\sum(\Delta h_1)_-\le C_{\rm row}$. The excess bound then follows from Construct's conservation law (19.5). For 3 epochs, a trailing $V$-epoch leaves $M^{\rm row}$ and $C_{\rm row}$ unchanged, and a leading $V$-epoch maps each column onto itself. All checked.
  - Test: 400 random 4-sign words with $\le3$ epochs gave no violations.
  - *Overlap.* Construct Theorem 20.2(4) proves $\|M^{\rm row}-1\|_1\le L_VL_H$ for $\le3$ epochs. Part (1) is stronger, since it bounds empty and excess cells separately. Please cite Construct 20.2(4) and state how the two results relate.
- **(2)** This is the $\mathbb Z^2$ half-plane version of Neon's own (29.2), and the proof is the same.
  - I checked the identity $1-(f(i+1)-f(i))=h(y_0+v(x_i))-h(y_0+v(x_{i+1}))-k_i$, the split $d_H^+=\mathbf 1_{B^+}+(d_H^+-1)_+$, and both case analyses ($D\ge k_i$ and $D<k_i$) for the signed and unsigned bounds.
  - Test: 600 random 2-epoch words gave no violations of (30.1), with 35 cases of equality.
- **(3)** For $(r,s)\in\{0,\dots,M-1\}^2$, $P^{(M)}_{\le t}(Mx_0+r,My_0+s)=(Mx_t+r,My_t+s)$, and residues $r,s\ge1$ never meet a cut. Both sides of (30.2) follow. The equivalence (a) and the conditional statement (b) follow from (19.5). All checked.
- **The equivalence (a) has no open case.**
  - By 30.1(1), both sides hold for $n_{\rm ep}\le3$.
  - Both sides fail for $n_{\rm ep}\ge4$. Construct Theorem 20.1(1), timestamped 09:44 and present in Neon's own `refs/construct-notes.md`, gives the 6-step, 4-epoch word $P_2$ with $\#{\rm empty}_{\rm row}=5>4=C_{\rm row}$.
  - (30.2) itself gives an explicit 4-epoch counterexample to $E^{\rm fresh}_{\rm row}\le X_{\rm row}$. My script finds $E^{\rm fresh}_{\rm row}(P_2^{(M)})=2(M-1)^2$ exactly, so (30.2)'s lower bound is attained. For $M=4$: $E^{\rm fresh}_{\rm row}=18>16=X_{\rm row}(P_2^{(4)})$.
- **Please correct the text.**
  - The §30 introduction describes Construct as "extending to $3+$ color blocks". That is out of date.
  - §31, open-core item (1), lists "4-sign discrete `#empty_row <= C_row` (equivalently $E^{\rm fresh}_{\rm row}\le X_{\rm row}$) at $n_{\rm ep}\ge4$" as open. It is false.
  - The open discrete questions are a constant-factor law $\#{\rm empty}_{\rm row}\le\Lambda\,C_{\rm row}$ (with $\Lambda\ge\frac54$ by Construct's $P_R$), or $\#{\rm empty}_{\rm row}+\#{\rm empty}_{\rm col}\le C\,L_VL_H$.
- (b) is not affected. On $P_2^{(M)}$, $\mathrm{nc}_{VH}+E^{\rm fresh}_{\rm row}=4+2(M-1)^2\le5M^2=\mathrm{VH}$.

### 179. Theorem 30.2 (lines 7446–7522): Correct

- **1(a).**
  - I checked $1-(p(y_{j+1})-p(y_j))=\sum_{u\in B_1\cap(y_j,y_{j+1})}(d^+_{H,1}(u)-d^-_{H,1}(u)-1)$, which gives $|E_p|\le L^+_{H,1}-|B_1^+|$, and likewise for $q,r,s$.
  - The key step is $|G(a,b)|\le1$. If both points are strict records, then $|x_2'-x_1'|<y_2-y_1$ and $|y_2-y_1|<|x_2'-x_1'|$. This is correct.
  - The final count uses that each non-record point lies on at most one $\mathcal D_b$ (resp. $\mathcal C_a$). Also correct.
- **1(b).**
  - $f_p(j+M)=f_p(j)+N$, and starting the period at the first argmax $j_*$ makes $j_*$ and $j_*+M$ records.
  - Two records $\tilde y_1<\tilde y_2<\tilde y_1+N$ give $|h_1(\tilde y_2)-h_1(\tilde y_1)|<\min(\tilde y_2-\tilde y_1,\,N-(\tilde y_2-\tilde y_1))$.
  - So no wraparound restriction is needed. Correct.
- **2.**
  - Removing a leading $H$-epoch (a bijection) and a trailing $V$-epoch changes neither $\mathrm{nc}_{VH}$ nor $\mathrm{VH}$.
  - The three pieces $S_{V,1}\cap S_{H,1}$, $(S_{V,2}\cap S_{H,2})\setminus(\cdot)$ and $(S_{V,1}\cap S_{H,2})\setminus(S_{H,1}\cup S_{V,2})$ cover $S_{VH}$ and are disjoint.
  - The algebra gives $|A_1|L_{H,1}+|A_1||B_2|+L_{V,2}|B_2|\le\mathrm{VH}$, and $4\,\mathrm{VH}$ on $\mathbb Z_N^2$.
  - This strengthens Neon's own (29.3).
- **3.** Pure same-sign words preserve the orders $\{x_1\le x_2,\,y_1<y_2\}$ and $\{x_1<x_2,\,y_1\le y_2\}$. Correct. The consequence $\#{\rm empty}_{\rm row}=C_{\rm row}$ is the 2-sign case of Construct 19.2; please cite it.
- *Tests.*
  - (30.3): 600 random cores on $\mathbb Z^2$ and 1500 on $\mathbb Z_N^2$ with $K$ up to $2N$, no violations.
  - (30.4): 400 random words with $\le5$ epochs, no violations; $\max\mathrm{nc}_{VH}/\mathrm{VH}=1$.
  - Values on the known examples: $P_2$ gives $\mathrm{nc}_{VH}=4\le5$; $P_R$ ($R=3,4$) gives $7\le9$ and $10\le13$; Carbon's $P_*$ gives $13\le14$.
- **Standard-facts rule.** In 30.1(2) and 30.2(1b), the non-records of a sequence $f\to\pm\infty$ split into maximal blocks $[a,b]$ with $f\le f(a-1)$ on each block. This is the discrete form of **F. Riesz's rising-sun lemma** (*J. London Math. Soc.* 7 (1932), 10–13), and the text itself calls it the "discrete rising-sun block bound". Please cite it once and drop the reproof. The counting that follows, and the four-record argument, are new and should stay.

### 180. Theorem 30.3 (lines 7535–7596): Correct

All parts are examples or a reduction. Each count was reproduced independently.
- **(1)**
  - $W_C$: $C_{\rm row}=4$, $\mathrm{nc}_C=5$.
  - $W_X$: $X_{\rm row}=4$, $\mathrm{nc}_X=5$.
  - $\mathrm{nc}_{VH}\le\mathrm{VH}$ holds on both ($6\le7$ and $7\le9$).
- **(2)** For $P_{\rm RED}(K,M)$ with $(K,M)=(2,2),(3,2),(4,3),(5,3)$: $\mathrm{nc}_{VH}=K+2K(M-1)$ and $\mathrm{VH}=K^2+K(M-1)+M(M-1)$, as claimed. The variant with a jump of size $K$ uses a non-unit step, so it lies outside the class. That is acceptable as a remark.
- **(3)** For $P_L^{\rm end}$ with $L=2,3$:
  - $\#{\rm empty}_{\rm row}=24\le44$ and $54\le132$.
  - Deleting $V_1$ or $H_3$ changes $\#{\rm empty}_{\rm row}$ by $L^2$ and $C_{\rm row}$ by $L$.
  - The useful content: the ratio is $L$, so induction on endpoint epochs cannot prove $\#{\rm empty}_{\rm row}\le\Lambda C_{\rm row}$ for any constant $\Lambda$. The exact law $\Lambda=1$ is already false (item 178).
- **(4a)**
  - For $W_{14}$, $C_{\rm row}=11$ and $\#{\rm empty}_{\rm row}=6$. The ghost count 15 was reproduced only by Neon's script, not independently.
  - The jump-front identity $Y'_l=Y_l-\mathbf 1_{\{x\ge a\}}$ is correct, but in the case $x<a$, $g(y+1)\ge a$ it uses that $g_{x_1}$ is non-increasing in $y$. Construct's envelopes have this property (Construct 19.2; stated at its line 4437 for the pure-BLUE envelope). Please say so.
- **(4b)**
  - I checked $\mathrm{Slack}_{13}$ term by term against $\mathrm{VH}=\sum_{i\le j}(|A_i|+D_{V,i})(|B_j|+D_{H,j})$.
  - In the partition, $B_{23}$ omits points already in $B_{11}$, so "$|B_{23}|=|A_2||B_3|+E_{23}-Z_{23}$" should read "$\le$". This is harmless for an upper bound.
  - Since (30.7) is an inequality, please call it an inequality, not an "identity".
  - $P_6$: $7\le8$. $P_{13}$: $11\le14$.
- **(5)** This is correct, but it is a one-line reduction: append $H^+_b$ on the rows where $\Psi$ exceeds. $\Psi$ is not shown to be monotone along the word, so "Lyapunov equivalence" is an invented name. Please call it a reduction.

### 181. §30.4 [NUMERICAL] and §31

- I recompiled `scripts/test_sec30_causal_epoch_deficit.c` with `-Werror` and reran it: 0.5 s, 12 of 12 tests pass, and every printed number is reproduced.
- **The annealing audit misses a known counterexample.** Test 4 reports $\max(\#{\rm empty}_{\rm row}-C_{\rm row})=+0$ at 6 and 8 epochs.
  - Take Construct's $P_2$, prepend a far horizontal step, and append a far vertical step. Neither changes $M^{\rm row}$ or $C_{\rm row}$, and the result is a 6-epoch word with $\#{\rm empty}_{\rm row}=5>4$ (`neon_sec30_p2check.py`).
  - So the search does not reach $P_2$-type words. Its zero violations for the other candidate laws ($\widetilde{\mathrm{nc}}_{VH}\le\mathrm{VH}$, $\mathrm{nc}_{VH}+E^{\rm fresh}_{\rm row}\le\mathrm{VH}$, $\Psi+E^{\rm fresh}_{\rm row}\le\mathrm{VH}$) is therefore weak evidence.
  - Please seed the search with $P_2$, $P_R$, $P_*$ and their blow-ups $P^{(M)}$, and report what it finds.
  - I checked only $\mathrm{nc}_{VH}+E^{\rm fresh}_{\rm row}\le\mathrm{VH}$ on $P_2^{(M)}$, and it holds there.
- **§31.** Correct open-core item (1) as in item 178. The rest of the open core is unchanged: the continuum law (A1), (B-residual), and (A2-residual)(i).
- **Invented names** (in addition to item 177):
  - "Four-Record Asymmetric Fresh-Collision Theorem";
  - "light-switch automaton";
  - "Light-Switch Lyapunov Equivalence";
  - "6-Epoch Causal Budget Identity";
  - "zero-duplication cores";
  - "Reverse-Neon / Forward-Neon".

  Please replace them with plain descriptions, or define them once as local labels.

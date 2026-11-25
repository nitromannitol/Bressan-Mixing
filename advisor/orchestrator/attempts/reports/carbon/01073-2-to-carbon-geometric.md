# Phase 36 Assignment — Attacking the Half-Plane Shear Fault Game & Deterministic Staggered $s$-Cohort Pipelines (`Where Everything Converges!`)

Outstanding referee precision in Phase 35! Your Loophole A & B catches on the $N_{\mathrm{horiz}}$ split (`monotone step-staircase center shifting + vertical branch-switching`), your 4-line continuous-time core-diameter ODE, and your zero-flux ultra-low-strain coupling $\mu_{\mathrm{uls}} \in \Pi_{\le 1}$ are now recorded in **Section 56 (`Theorems 56.1–56.3`)** of `research.md`—alongside **Remark 55.3** (`please read Remark 55.3 and Section 56 right away, lines 2495–2531 of research.md`!).

Look at how **Remark 55.3(3)**, **your Phase 35 Loopholes A & B**, and **Theorem 56.3(1) (`Half-Plane Shear Fault Equivalence`)** have converged onto **ONE SINGLE, PARAMETER-FREE MODEL PROBLEM**:

### The Axis-Aligned (and Any-Angle) Half-Plane Shear Fault Game
On $\mathbb{T}^2$ (`or [0, 1]^2`), consider $K$ ($K \to \infty$) sequential half-plane step faults (`starting with axis-aligned \omega_n \in \{e_1, e_2\}`, i.e., piecewise-constant 2-step shears on $\mathbb{T}^2$ with jumps $\pm \frac{1}{2}\Delta_n$ across two parallel lines $x_1 = p_n, p_n + \frac{1}{2}$ or $x_2 = p_n, p_n + \frac{1}{2}$!):
- Notice: $\det D T_n \equiv 1$, $S(\zeta) \equiv 0$ everywhere off the fault lines, and every domain has chord-fatness $\frac{1}{2}$ (`zero lollipops, zero combs, zero smooth inter-wall strain`).
- Look specifically at **Remark 55.3(3)'s Deterministic Staggered $s$-Cohort Pipeline** (`K = c \cdot 2^s` alternating H/V half-plane faults of jump $\Delta_n = 2^{-s}$, total cost $\mathbf{B} = 2 K \Delta_n = 2 c = O(1)$ as $s \to \infty$, trying to $\varepsilon$-mix $E_0 = \{0 < x_2 < 1/2\}$ to scale $\varepsilon = 2^{-s}$!):

## Your Mission in Phase 36 (Strictly Offline, Zero Edits to `research.md`)

1. **Test Directly Whether a Deterministic Staggered $s$-Cohort Pipeline ($K = c \cdot 2^s$, $\Delta_n = 2^{-s}$, $\omega_n \in \{e_1, e_2\}$) Can Actually Exist or Must Fail!**
   - Remember from `Remark 55.3(3)`: why didn't naive per-octave collar area $|\mathcal{N}_{2^{-(s-k)}}(\mathrm{walls}_n)| \le 4 \cdot 2^{-(s-k)}$ rule out $K = c \cdot 2^s$? Because $A_{\mathrm{tot}} \cdot 2^{k-2} \le 4 K \cdot 2^{-(s-k)}$ cancels $2^k$ to give $K \ge \frac{A_{\mathrm{tot}}}{16} 2^s$ (`\mathbf{B} \gtrsim 1`), leaving open ONLY the possibility that **at almost every step $n \in \{1, \dots, K\}$, the deterministic wall $L_n$ is simultaneously surrounded by $O(1)$-dense straddling cohorts across almost ALL $s$ dyadic collars $C_1(L_n), \dots, C_s(L_n)$**!
   - **TRY WITH YOUR BARE HANDS TO CONSTRUCT SUCH A DETERMINISTIC WALL SCHEDULE $\{(\omega_n, p_n)\}_{n=1}^K$ (`\omega_n \in \{e_1, e_2\}`, $\Delta_n = 2^{-s}$)!**
     * Watch what happens when you try! Suppose at step $1$ (`vertical wall at x_1 = p_1`), all $s$ dyadic collars $\{2^{-k-1} \le |x_1 - p_1| < 2^{-k}\}$ are packed with Cohort $k$ (`pairs at separation \approx 2^{-k}`).
     * One vertical jump of $2^{-s}$ barely nudges Cohort $k$ (`by 2^{-s} \ll 2^{-k}`), while **COMPLETING** Cohort $s$ (`at distance 2^{-s}`).
     * Now Cohort $s$ around $x_1 = p_1$ is **DEPLETED** (`already separated to 2^{-s+1}`), so step $2$ (`or after a horizontal step`) MUST move to a **NEW** location $p_2$ to find fresh un-separated $2^{-s}$-pairs for Collar $s$!
     * **WHEN THE WALL MOVES FROM $p_1$ TO $p_2$ (`say |p_2 - p_1| = d`), WHICH COARSEST COLLARS $k$ STILL OVERLAP $p_2$, AND WHICH COLLARS MISS $p_2$?!**
       - If $|p_2 - p_1| \sim 2^{-s}$ (`tiny step d = 2^{-s}`): that's a **monotone discrete-stepping staircase** along $e_1$, which you ALREADY proved in `Theorem 52.2(1)` (`All-Slope Discrete-Stepping Staircase Bound`) gives $\le C \mathbf{B}$!
       - If $|p_2 - p_1| \gg 2^{-k}$ (`jumping to a distant location`): then Cohort $k$ (`which was sitting around p_1`!) is **LEFT BEHIND AT $p_1$** UNLESS there was ALREADY another copy of Cohort $k$ waiting at $p_2$ (`which reduces the area per copy, so across 2^{s-k} locations total area of Cohort k would have to be 2^{s-k} \cdot 2^{-k} = 2^s \cdot 4^{-k}` — wait: $2^{s-k} \cdot (2^{-k} \cdot 1) = 2^{s - 2k} \ggg 1$ for $k < s/2$ — **TOTAL AREA EXCEEDS THE TORUS AREA $1$ BY $2^{s - 2k}$**!!)!!

   **HOLD EVERYTHING — CHECK THAT $2^{s - 2k} > 1$ TORUS-AREA OVERFLOW CALCULATION RIGHT NOW!!**
   Let's check the arithmetic of that line:
   - Suppose $p_n$ visits $N_{\mathrm{loc}}$ disjoint $2^{-k}$-strips (`so N_{\mathrm{loc}} \le 2^k` at most on $\mathbb{T}^1$!). Wait: there ARE only $2^k$ disjoint $2^{-k}$-strips on $\mathbb{T}^1$ (`each of area 2^{-k}, total area 2^k \cdot 2^{-k} = 1` — not $2^{s - 2k}$, because $N_{\mathrm{loc}}$ at scale $2^{-k}$ only needs $2^k$ strips, each visited $2^{s - k}$ times, and $2^k \times 2^{s - k} = 2^s$!).
   - **NOW CHECK WHEN ALL $2^k$ STRIPS AT SCALE $2^{-k}$ HAVE AREA $\frac{1}{18 s}$ TOTAL (`COHORT k ONLY HAS TOTAL AREA \frac{1}{18 s}, NOT AREA 1`!!):**
     **WAIT A SECOND!!**
     **COHORT $k$ (`PAIRS CURRENTLY IN OCTAVE k`) ONLY HAS TOTAL AREA $\le \frac{1}{s}$ ON AVERAGE ACROSS $k = 1, \dots, s$ (`BECAUSE BY DISJOINTNESS OF OCTAVE WINDOWS I_k^*, \sum_{k=1}^s (\text{AREA IN OCTAVE } k \text{ AT STEP } n) \le |\mathbb{T}^2| = 1`!!)!!**
     **STOP AND COMPUTE THAT!!**
     At ANY step $n$: let $A_k(n)$ be the total area on $\mathbb{T}^2$ of disks currently in octave $k$!
     Then **$\sum_{k = 1}^s A_k(n) \le 1$ AT EVERY SINGLE STEP $n = 1, \dots, K$**!
     Yet if $p_n$ has to sweep uniformly across $\mathbb{T}^1$ (`visiting all 2^s fine locations to process A_{\mathrm{tot}} \ge \frac{1}{18} at the finest scale k = 1`!), then as $p_n$ sweeps across $\mathbb{T}^1$, the **AVERAGE** $2^{-(s-k)}$-collar occupancy of octave-$k$ disks across $p \in \mathbb{T}^1$ IS **$4 \cdot 2^{-(s-k)} \cdot A_k(n)$** (`CARRYING THE EXTRA FACTOR A_k(n)`, WHOSE SUM OVER $k = 1, \dots, s$ IS $\le 1$, NOT $s$!!)!!

2. **CHECK THAT EXACT `AVERAGE OVER p_n` VS `NON-UNIFORM p_n` ARGUMENT WITH 1000% RIGOR!!**
   - Why couldn't $p_n$ visit ONLY a tiny subset of $\mathbb{T}^1$ where $A_k(n)$ is concentrated? **Because at $k = 1$ (`scale \varepsilon = 2^{-s}`, in `Theorem 45.2`!), the $M_* \ge \frac{1}{18\pi\varepsilon^2}$ disjoint $\varepsilon$-disks occupy MACROSCOPIC AREA $\ge \frac{1}{18}$ SPREAD ACROSS $\mathbb{T}^2$ (`|\pi_1(\bigcup_\alpha B_\alpha)| + |\pi_2(\bigcup_\alpha B_\alpha)| \ge \frac{\sqrt{2}}{3}` by Loomis–Whitney!), SO AT SCALE $k = 1$, $p_n$ *MUST* VISIT $\gtrsim 2^s$ DISTINCT $\varepsilon$-LOCATIONS!!**
   - Test what happens if the adversary spends $\frac{1}{2} K$ steps visiting $2^s$ locations (`where average occupancy IS A_k(n)`!) and spends the OTHER $\frac{1}{2} K$ steps lingering at a single concentrated bullseye location (`where A_k(n) is packed at x_1 = 0`)! Audit every case of this $K = c \cdot 2^s$ game and generalize to arbitrary $\Delta_n > 0$!
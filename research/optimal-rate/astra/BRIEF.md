# The core inequality behind the optimal rate in Bressan's mixing problem

## Background (one paragraph)

On the torus T^2 let A_1 = {0 <= y < 1/2}. For a smooth divergence-free velocity field b on [0,1] x T^2 with flow X_t, the cost is int_0^1 int |D_x b| dx dt (Frobenius norm). Let M(eps) be the least cost of making X_1(A_1) 1/4-mixed at scale eps (every disk of radius eps holds between 1/4 and 3/4 blue), and L = log(1/eps). Bressan (2003) conjectured M(eps) >= cL; that is false. Known now: c log L <= M(eps) <= C L/log L (upper bound: `papers/sweeping-parallel-bands.tex`; lower bound: `papers/double-logarithmic-lower-bound.tex`; the rate L/log L is optimal among compositions of rectangle turns and vertical shears: `papers/turns-and-shears.tex`). **The goal is to settle the rate.** Every test so far supports L/log L, and a long chain of refereed reductions has brought the sharp lower bound down to one core inequality about cascades of vertical and horizontal shears, stated below.

## The core problem (discrete form; this is your main target)

Half-plane unit shifts on Z^2: for a, b in Z,

    V_a^+(x, y) = (x, y + 1[x >= a]),   V_a^-(x, y) = (x, y - 1[x >= a]),
    H_b^+(x, y) = (x + 1[y >= b], y),   H_b^-(x, y) = (x - 1[y >= b], y).

Let P = S_m o ... o S_1 be any finite composition of such shifts (any order, any number of switches between vertical and horizontal), with L_V^+, L_V^-, L_H^+, L_H^- the numbers of shifts of each type and L_V = L_V^+ + L_V^-, L_H = L_H^+ + L_H^-. Write P = (X_1, Y_1). For each initial row y_0 and column x let

    M^row_{x, y_0} = #{ x_0 in Z : X_1(x_0, y_0) = x },
    #empty_row(P) = sum over x, y_0 of (1 - M^row_{x, y_0})_+     (columns missed by the image of row y_0),

and symmetrically M^col and #empty_col for initial columns. (The sums are finite, because far from the origin each shift acts as a translation.)

**Conjecture (CORE).** There is an absolute constant C such that for every finite composition P of half-plane unit shifts,

    #empty_row(P) <= C L_V L_H     (and the same for columns).

Equivalently (by the exact conservation law below), ||M^row(P) - 1||_1 <= C' L_V L_H. On the torus Z_N^2 with shifts of arcs of columns or rows, an interval shift is two half-plane shifts, so (CORE) is the statement #empty_row + #empty_col <= C K_V K_H for K_V vertical and K_H horizontal interval shifts.

**Continuum form (also wanted).** For a smooth flow on T^2 that is at each time either a vertical shear (0, g_V(t, x)) or a horizontal shear (g_H(t, y), 0), with A_V = int int |d_x g_V| and A_H = int int |d_y g_H|, and time-one map X = (X^1, X^2), let nu_row be the pushforward of Lebesgue measure under (x_0, y_0) -> (X^1(x_0, y_0), y_0), and nu_col likewise. The continuum form is ||nu_row - Leb||_TV + ||nu_col - Leb||_TV <= C A_V A_H, and, more strongly, the same bound for the record-set integral J_rec^row(X) = int int 1_R (d_x X^1 - 1)_+ (R = points where the lifted image of the row attains its running maximum), which controls the fold set (see `notes/continuum-core-sections-23-26.md`, Theorems 24.1-24.2, and `notes/reduction-chain-sections-23-24.md`, Theorem 23.1).

## Why it matters

`notes/reduction-chain-sections-23-24.md`, Section 24.2, Theorem 24.2 (refereed correct, conditional): a statement called (CORE-FLAT) implies the sharp bound cost >= c L/log L for every smooth flow. The later analysis (`notes/topological-section-29.md` and the summaries there) reduces (CORE-FLAT) to this fold-set core for pure two-direction shear flows, plus two smaller residual pieces on which other agents are working, and the transfer from the discrete model to the torus and the continuum is also being worked on. So (CORE), in its discrete and continuum forms, is the main remaining obstacle to the sharp bound.

## What is known (all refereed correct; details in `notes/discrete-core-sections-17-20.md`)

- **Exact conservation law (Theorem 19.2(1)):** #empty_row - #excess_row = C_row - X_row, where C_row counts pairs (V_a^+ before H_b^+) and (V_a^- before H_b^-), X_row counts (V_a^- before H_b^+) and (V_a^+ before H_b^-), and #excess_row = sum (M^row - 1)_+.
- **Two signs:** if only {V^-, H^+} or only {V^+, H^-} occur, #empty_row = #empty_col = 0.
- **Any three signs, any number of switches:** #empty_row <= C_row <= L_V L_H (an injective charging of empty cells to causal pairs through a backward "ghost point" envelope).
- **All four signs in two blocks** (BLUE o RED or RED o BLUE, where BLUE = {V^-, H^+}, RED = {V^+, H^-}): #empty_row <= L_V^+(R) L_H^+(B), by charging each empty cell injectively to an intersection of a non-increasing R-front and a non-decreasing B-front.
- **At most three epochs:** ||M^row - 1||_1 <= L_V L_H for all four signs.
- **All four signs, unconditional, but cubic (Theorem 20.2):** #empty_row <= C_row + min(L_V L_H^+ L_H^-, L_H L_V^+ L_V^-). The ghost envelope G_t satisfies an exact TV-contraction, #empty_row <= G_max, and G_max - U_max = C_row - X_row; empirically G_max <= 1.3945 L_V L_H in all attacks.
- **Continuum:** the sharp Lambda = 1 bound up to three epochs; a switch-independent bound (1/2) Lambda A_V A_H under a crossing-concentration hypothesis Lambda.

## What fails (do not repeat without addressing it)

- **The exact constants are false.** The 6-step word P_2 has #empty_row = 5 > 4 = C_row; a torus example P2_mir(D) and its smoothing give TV sum (19/36) A_V A_H > (1/2) A_V A_H. Only the constant fails: (CORE) with a constant C survives on all of them.
- **Stepwise accounting fails:** one horizontal step can raise #empty by about K_V^2 (Neon, Theorem 23.3), so no potential that grows by O(L_V) per horizontal step works.
- **Linear per-pair (Glimm-type) decompositions fail:** integrating the exact double-commutator identity (18.12) pair by pair forces terms of L^1 mass >= K + 1 (GhostStretch) or Theta(K_H); the continuum 2^m-horseshoe defeats pairwise bounds (continuum notes, Theorem 25.2).
- **Unsigned time integrals fail:** an oscillating cascade with 4L^2 + 3 epochs has unbounded time variation of J_rec while J_rec(X_1) stays small (Theorem 25.3).
- **Bilinear bounds on d_y X^1 d_x X^2 of the final map fail** (Theorem 26.2).
- The cubic bound loses because it sums per step; the remaining difficulty is all four signs with three or more alternating blocks and many switches.

The lesson so far: a proof must use a global quantity of the final map (or a global charging), with signed cancellation, not per-step or per-pair bookkeeping.

## Your task

Prove (CORE) with some absolute constant C, completely and rigorously, for all finite compositions of half-plane unit shifts with all four signs and any number of blocks and switches. Then, if you can, prove the continuum form. If instead you find compositions with #empty_row / (L_V L_H) unbounded, give the family explicitly, verify it by computer, and say what it implies.

How to work:
- Read `notes/discrete-core-sections-17-20.md` (Sections 19 and 20 especially) and the summaries at the ends of the other notes first. The referee verdicts are in `notes/referee-*.md`.
- Test every candidate argument by computer on small cases (exact integer arithmetic; keep computations small, since this machine has under 8 GB of free disk). The known counterexamples to the exact constants (P_2, P_R, P2_mir(D)) and the cubic-loss configurations are good tests.
- Never reprove a standard fact: if a step is a known theorem (a covering lemma, a planar-graph or lattice-path identity, a rearrangement inequality, and so on), cite it with a precise locator and keep only what is new. Do not invent names for arguments the literature does not name.
- Write the complete result to `PROOF.md` in this directory, as a self-contained proof an independent referee can check line by line, and a short summary to `RESULT.md` beginning with one of PROVED, COUNTEREXAMPLE or PARTIAL. Put scripts in `scripts/`.
- Work as long as you need. If a route fails, record why in `PROOF.md` and try another.

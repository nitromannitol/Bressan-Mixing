# The only target: settle the optimal rate (Ahmed, 26 November 2026)

The question is open in both directions, and both outcomes count equally:

- **the sharp lower bound** (below), or
- **a better counterexample**: smooth divergence-free flows that make X_1(A_1) 1/4-mixed at scale eps with cost o(L/log L).

Do not assume which is true. If an attempt at (S1) or (S2) produces a flow that violates it, do not just record an obstruction: ask at once whether that flow, or a scheme built from it, mixes more cheaply than L/log L, and pursue that.

The sharp lower bound: prove, for every smooth divergence-free velocity field b on [0,1] x T^2 whose flow makes X_1(A_1) 1/4-mixed at scale eps,

    cost(b) >= c L / log L,   L = log(1/eps),

with an absolute constant c > 0. By the construction of refs/sweeping-parallel-bands.tex, this lower bound, if true, would be sharp. Nothing else counts besides these two outcomes: no results for restricted classes of flows, no intermediate rates (log L, powers of L), and no reductions whose best possible outcome is below L/log L (for example the concentration-tail route eta*_conc, whose ceiling is L/(log L)^2). Record an obstruction only when it kills a route to the sharp bound, and then switch route at once.

Two precise inequalities each imply the sharp bound, by splitting a flow of cost M into about M pieces of cost at most 1 and adding:

(S1) Pair-stretching inequality, the smooth analogue of Theorem 1 of refs/turns-and-shears.tex. For every smooth divergence-free b of cost A and every measure mu on T^2 x T^2 with both marginals at most Lebesgue measure,
     integral of log^+( d_eps(X_1 x, X_1 y) / d_eps(x, y) ) dmu  <=  C (1 + A) (1 + log(1 + L A)),
     where d_eps = max(d, eps). In refs/turns-and-shears.tex the log(1 + L A) comes from a weak-type estimate over the O(L) dyadic scales; shears count once per scale between two "resets" of a pair, and resets are paid by turns. For smooth flows a reset must be paid by the rank-two part of D_x b or by turning the shear direction.

(S2) Fixed-flow concentration inequality (Carbon, research.md Section 9.4). For every smooth divergence-free b of cost at most 1,
     integral over T^2 of min( L, log(1 + 12 max(1, M_conc(D)(u))) ) du  <=  C (1 + log L).

The construction attains both up to constants, so either one, if true, is exactly the sharp statement. Test every candidate step on the construction first: it must not be violated there.

Rule from Ahmed: never reprove a standard fact. If a step is a known theorem in disguise (Poincare, Calderon-Zygmund, maximal inequalities, Vitali, Jensen, Fubini, and so on), cite it with a precise locator and keep only what is new. Never invent names for arguments or objects that the literature does not name.

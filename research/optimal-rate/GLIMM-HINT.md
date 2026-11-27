# Supervisor's suggestion for the core: a Glimm-type pairwise interaction decomposition

Observation. Carbon's switch-independent bound (Theorem 24.2) is
    (1/2) Lambda ( int_{T_H} A_V([0,t]) ||g_H'(t)||_1 dt + int_{T_V} A_H([0,t]) ||g_V'(t)||_1 dt ) = (1/2) Lambda A_V A_H,
which is exactly Glimm's interaction potential (hyperbolic conservation laws): each vertical jump is paired once with each horizontal jump, with weight the product of their sizes. The conjecture #empty_row + #empty_col <= 2 K_V K_H says that each pair (vertical unit step a, horizontal unit step b) contributes at most 2. The base case K_V = K_H = 1 attains exactly 2 (rows y0 at the two ends of J see the arc I shifted by one relative to its complement: one empty column each).

Neon's Theorem 23.3 rules out step-by-step accounting (appending one step can raise #empty by about K_V^2), because appending a step changes the interaction terms of all earlier pairs. So the accounting must be global, per pair, for the final composition.

Suggestion. Construct's exact double-commutator identity (18.12) writes the mixed second difference D_x D_y M of the row multiplicity matrix as a sum over exactly the K_V K_H pairs (a, b), each term being
    P_{>} [T_x^{-1}, V_{I_a}] P_{between} [H_{J_b}, T_y] P_{<}
with the two commutators supported on the two boundary columns of I_a and the two boundary rows of J_b. Try to "integrate" each term once in x and once in y, that is, to write M - 1 itself (not its increments) as a sum over the K_V K_H pairs of matrices M_{ab}, each the image under the composition of a fixed local pattern with L^1 mass at most 4 (so total #empty = (1/2)||M - 1||_1 <= 2 K_V K_H), and the analogous statement for columns. The periodicity of the torus is the delicate point in integrating; the zero row and column sums of each term should make the integration well defined. The continuum analogue is a pairwise decomposition of the record-set integral, with Lambda = 1 obtained by integrating in time rather than bounding pointwise in t.

Test the decomposition first on the K = 1 case, then on Neon's Theorem 23.3 cascade, where the pair terms must redistribute rather than all grow.

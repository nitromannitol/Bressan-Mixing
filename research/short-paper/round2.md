# Round 2

Both of you have finished round 1. Astra's results are in ../astra/PROOF.md and Sol's are in ../sol/PROOF.md. Read the other agent's PROOF.md in full.

1. Check the other agent's proofs line by line, especially:
   - Astra Section 4: the claim that every smooth divergence-free flow with ||f o X_1^{-1}||_{H^{-1}} <= eps ||f||_{H^1} for all mean-zero f costs at least cL (the entropy argument with smoothed marks), and the matching smoothed baker's map;
   - the sharing-of-shears argument and the smoothing lemma in each;
   - the optimality proof for turns and vertical shears in each.
   Report every error or gap precisely, with a suggested fix.
2. Literature. Search for whether the lower bound cL for mixing every H^1 function (in the H^1 -> H^{-1} operator norm, at one time, with the L^1 cost of the gradient) is known, in any form. Check at least Elgindi-Zlatos, Iyer-Kiselev-Xu, Lin-Thiffeault-Doering, Seis, Crippa-De Lellis, Leger, Brue-Colombo-Johansson, Bianchini-Zizza, Hadzic-Seeger-Smart-Street, and the literature on universal mixers and on Lagrangian entropy or log-Lipschitz estimates. Give exact locators for anything close, and say how it differs.
3. Simplify. For the short paper, find the simplest version of each proof. Adopt the other agent's argument wherever it is shorter or clearer. The paper's main line is: the counterexample (stripes, one family of shears, smoothing), H^{-1} for the half, optimality among turns and vertical shears, and the universal-mixing bound of order L if it survives your check. Describe the map as little as possible: the reader should see why one family of shears serves every scale.

Write PROOF2.md in your own folder. It should contain:
- at the top, your verdict on each of the other agent's results (correct / gap / wrong);
- the literature findings;
- the final statements and simplest complete proofs, each marked [PROVED] or [HEURISTIC].
Append to NOTES.md as you go. The rules of ../brief.md still apply.

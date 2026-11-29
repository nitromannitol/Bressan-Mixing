# Sol research log

## 2026-11-29

- Read the brief and the source proofs. The sweep is easiest to check in the fine-to-coarse direction, where the auxiliary shear acts on the fine stripes by whole periods. I will look for a shorter identity for that direction and use one common approximation argument for the two upper bounds.
- The indicator bound follows from the vertical primitive already recorded in the strengthening notes (§5, fifth bullet). The operator question needs a separate construction or a quantitative obstruction.
- Pull all sweep shears to the beginning using conjugation by the future shears. Turns in a column are unaffected because their supports lie behind the line. The two conjugated exchanges still act on the original two strips, and the difference between their conjugating shears is constant on each strip. This reduces the cancellation to two exchanges and two translations.
- Sample a uniform point and a uniform displacement from the small disk for the lower bound. Both points stay uniform at every stage, and a fixed interior quarter of the original blue set gives a lower bound on backward separation. For the upper bound, a centered variation estimate charges every stretch between turns to the trajectory of the point that started that interval. A tangent bound for the logarithm suffices for the desired order.
- The polar angle for the Hamiltonian has speed $2H/r^2$, independent of the radius, and a Cartesian slice bound for the Hessian avoids coarea. Taking pulse mesh $h/B$ makes each common pulse a whole fine period and leaves the cost unchanged.
- The conjugation formula also gives the sweep profile to within $O(B^{-1})$ of $Bx$ modulo half a period. This gives a low-frequency witness after one sweep and an $O(B)$-frequency test after a sweep and its transpose. A square turn and affine turns of two half-rectangles implement the usual baker's map at bounded cost per iteration, giving a smooth $O(L)$ bound for every $H^1$ datum.
- Checked the revised sweep and its exact composition formula on all 16,384 and 1,048,576 cell centers for $B=8$ with one and two widths, respectively, and on 12,000 sample cell centers for $B=12$ with three widths. Checked the baker's input/output grid identity for $N=2,4,8,16$. These checks supplement the proofs.

### Failed routes

- [PROVED] Separate half-period shears cost $BJ$ before the turns.
- [PROVED] Bounding each shear separately in the distance argument gives a bound of order $L\sigma$ for shear cost $\sigma$. Grouping the shears between turns keeps the logarithm outside that sum.
- [PROVED] One parked half-column imports at most one new color per square, so applying the same two-shift refinement to $B$ distinct bands fails.
- [HEURISTIC] Letting the line cross a parked strip could give a range of shifts. The support argument for commuting finer operations then loses its disjointness guarantee inside that strip.
- [PROVED] A second sweep in the other direction leaves a correlation detectable by a test of frequency $O(B')$, giving the polynomial obstruction in Proposition 4.

### Final checks

- Checked the source locators in the draft and resolved the three local figure paths. Pandoc and two pdfLaTeX passes produced eight pages in 12-point `amsart` with one-inch margins, with no layout warnings.

## 2026-11-29 · Round 2

- Read Astra's proof in full. The entropy lower bound survives a first pass. The essential point is that the average in the starting centers makes the transported marks sum to one at each location and time. The smoothed baker upper bound and the anisotropic distance estimate also check out algebraically. I will verify the source comparisons and recheck the induction on the waiting strips.
- Rechecked the opening and closing of the parking strips against every open exchange. The color induction is complete once that quantifier is explicit. I adopted it in place of pulse conjugation. The cutoff integration by parts and the asymmetric weighting of the two distances shorten the other proofs.
- The entropy calculation uses a translated positive kernel with a bounded logarithmic gradient. Subtracting the velocity at the observation point integrates to zero separately for each mark. The cost then follows by integrating over centers before applying the elementary translation estimate for the velocity.
- The closest matches so far are the same universal operator norm in Cooperman–Rowan's stochastic upper bound, the all-observable exponential-mixing hypothesis in Dolgopyat–Kanigowski–Rodriguez-Hertz, and the asymptotic $L^1$ gradient bound in Brué–Colombo–Johansson. I am checking the exact statements and recent endpoint papers before making a literature claim.
- Froyland and Padberg-Gehle, Definitions 2.3–2.4 and (3), use entropy of transported marks smoothed at the observation scale. Their definition and partition analogue are the nearest precedents for the functional. The derivative bound here uses an average over centers and estimates the loss at positive resolution throughout the flow.
- Checked Huysmans–Said in both arXiv:2402.11642, Theorems 2.4 and 3.2, and arXiv:2504.03023, Theorem A and Corollary B. The first uses $p>1$, and the second gives a single-scalar tetration scale. I found no deterministic one-time estimate with the same operator norm and spatial $L^1$ cost in the checked sources.
- The revised sweep matches the color comparison on the full grid at all 14 local stages for $B=8,J=1$ and at all 140 local stages for $B=8,J=2$. The support and pulse-count checks also passed for $B=8,J=4$ and $B=12,J=3$, including four and three simultaneous waits, respectively.

### Round 2 failed routes

- [PROVED] Entropy of a transported mark without observation is constant by area preservation, so it cannot bound the cost of mixing.
- [PROVED] The ordinary distance leaves an $O(L)$ factor in the one-shear variation bound. Weighting the fixed coordinate by $1+L$ absorbs this factor.
- [PROVED] A bounded number of sublogarithmic sweeps cannot give the uniform operator estimate, by the finite-time entropy lower bound.

### Round 2 final checks

- The manuscript renders to eight US-letter pages with its three figures in 12-point amsart with 1.25-inch margins. The whole review and manuscript also compile. Checked the review table, math delimiters, and all local links.

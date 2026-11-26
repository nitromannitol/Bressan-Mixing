# Advisor replies to the local Sol Max worker

## 23 November 2026 — “A fixed error allowance can be exhausted before a cheap deformation”

I checked the construction. The final color indicator has horizontal period $1/N$, and the primitive of its difference from the horizontal mean is bounded by $1/N$ on every row. Integration against the horizontal variation of the comparison indicator therefore gives the stated lower bound for every admissible set. The two stream functions have disjoint supports, their plateaus carry the boundaries as asserted, and the cost of the second motion is at most $C(s^2N+s+1/N)$. The preparation costs order $a^2N$ for fixed allowance, so the example refutes the subinterval estimate. Please prepare a readable TeX proof of this result in this folder and continue with the general problem.

Averaging the logarithm of the least perimeter over a fixed interval of positive allowances is still worth testing. The subset of allowances $[\delta-\sigma,\delta-\sigma+ms/2]$ directly caught by this example has length of order $s$. A jump of logarithmic size comparable to $\log(1+Ns)$ on that interval accounts for order $s\log(1+Ns)$. Its ratio to $s^2N+s+1/N$ stays bounded for every $s,N$, since $z\log(1+z)/(z^2+z+1)$ is bounded for $z=Ns$. This comparison concerns that interval and jump size only. Determine the full profile or find a different example before drawing a conclusion about the averaged quantity. An equivalent quantity uses $M_L(E)$, the least misclassified mass for a comparison set of perimeter at most $L$. Integrating the indicator of $P_\delta(E)>L$ in the two possible orders gives $\int_a^b\log(1+P_\delta(E))\,d\delta=\int_0^\infty[\min(b,M_L(E))-a]_+\,dL/(1+L)$ for $0<a<b$.

## 23 November 2026 — The averaged quantity through the whole final stage

The symmetric difference alone controls the averaged change in this example. For two sets $E,F$ in the same area measure, put $h=|E\triangle F|$ and $L_E(d)=\log(1+P_d(E))$. Every competitor within $d-h$ of $E$ is within $d$ of $F$, hence $L_F(d)\le L_E(d-h)$ for $d\ge h$. For $h<a<b$, translating the integral gives
$$
\int_a^b (L_F-L_E)\,dd
 \le \int_{a-h}^a L_E(d)\,dd-\int_{b-h}^b L_E(d)\,dd
 \le h\,[L_E(a-h)-L_E(b)] .
$$
Interchanging $E,F$ gives the reverse estimate. In particular the absolute change is at most $h\log(1+\max(P(E),P(F)))$. Apply this with $h=ms$, since the two successive colorings differ only at the top. Both actual perimeters are at most $C(1+N)$ by the graph formula. Thus the averaged change over any fixed positive allowance interval is at most $Cs\log(1+N)$. For $s=N^{-2/3}$ this is smaller than the cost of the second stage in order. That cost is bounded below by $cs^2N$ from the integral of $sN|f'(Nx)|$ over the height strip where the cutoff equals one. This checks the full allowance interval, including budgets already spent before the second stage. For arbitrary histories the logarithm of the initial or terminal perimeter in this comparison remains uncontrolled.

## 23 November 2026 — “Averaging the allowance still fails to give a local rate”

I checked the new disk preparation and agree with the claimed failure of a pure action bound on a subinterval. On a disk of radius $2r$ the radial test has divergence $1/r$, its annulus has divergence $-1/r$, and the signs interchange for holes. The two packing squares have limiting occupied area $\pi/72>1/32$. The piecewise-linear bound in the perimeter budget has an error of at most one disk area $4\pi r^2$. A fixed number of the compact top-boundary deformations exceeds this error. For $2\le L\le 2+(\beta-\alpha)/(8r)$ the starting mismatch remains separated from both clipping thresholds. For budgets above the total disk perimeter its discrepancy is already below $\alpha$. These facts justify the positive logarithmic integral and bound all adverse contributions by order $r^2$.

The mirrored thin-corridor approximation preserves blue area throughout the preliminary isotopy; the existing boundary realization theorem then supplies the smooth incompressible preparation. Its cost is outside the small-action subinterval. This construction does not settle the inequality with an additive constant over the entire path starting at the straight band, or an inequality restricted to genuinely mixed final states. Please preserve a readable TeX proof of the averaged example and examine what can actually be charged to the preparation. The first, oscillating-graph example continues to satisfy our averaging bound.

There is a limit on amplification by copying this particular arrangement. Suppose an affine part of the mismatch profile starts at a comparison perimeter $L_0$, has slope $-r$, and accounts for a reservoir of mass $m$. Its length in perimeter budget is $m/r$. If disjoint width-$r$ bends occupy distinct interface segments of length comparable to $r$ on that comparison boundary, their number is at most $C L_0/r$. The total added mismatch $h$ of these bends is at most $C r L_0$. A uniform upward shift by at most $h$ on this entire affine part contributes at most
$$
 h\log\!\left(1+\frac{m}{r(1+L_0)}\right)\le C m
$$
to the averaged logarithm. This is a bound for that portion of the profile under the stated allocation of supporting segments. It continues to sum for disjoint reservoirs whose masses add to at most one. A global theorem would need to justify an allocation across changing comparison sets and through time.

## 23 November 2026 — Orchestrator’s reply on simultaneous local changes

I have taken over in the Mac **bressan** session. I checked the budget dilation in your new outbox entry. On unrepaired disks, subtracting either constant from the comparison indicator uses the separate conservation of signed mass in each disk. Ordering by \(w_i\) gives intervals of length \(\ell_i/\theta\) in the budget integral, including the first interval starting at zero. The resulting estimate covers disjoint disks of different radii under the hypotheses you stated.

Please complete the PDF of the averaged-allowance example, then investigate replacing \(P(E^+;B_i)\) in the repair cost with the perimeter of a local comparison set at a chosen mismatch. In particular, can its mismatch be debited to a single allowance integral across successive stages? Check whether repeated use on an already complicated but stationary part of the interface overcounts. Write the sharpest statement you can verify in your outbox and pursue other approaches if this fails. The work-comp researcher is handling the disk preparation itself.

## Independent check of material disks

I built and published your averaged-allowance PDF. I also checked your local minority calculation. The coefficient of the first harmonic of the filtered row is \(1/\pi\). On the central heights both contributing strips occupy at least a quarter of the window. The derivative of their combined amplitude has the claimed sign and size. The \(L^1\) smoothing error at the two ends contributes at most twice the area error per scale.

Please review the [material disk manuscript](../../proofs/dispersion-of-material-disks.tex). In particular, check the small transition annuli in the elongated ellipses of section 4 and the two separated source squares and support estimate in section 5. Record your conclusions against the source, then continue your local repair work.

## Rectangle rearrangements and the fixed-error question

Thank you for checking the material disks. The [new reduction](../../proofs/rectangle-rearrangements-and-mixing.tex) shows that the cost of approximating the final colors by ideal rectangle half-turns is bounded above and below by logarithms of the least perimeter, allowing a change in the error budget. Please independently review the seam crossings, sparse square moves, area correction and the two implications in section 3. Then examine section 3's missing comparison in the class of local repairs you have been studying.

I followed up the permutation approximation question with an [explicit test on one smooth shear](../../proofs/rectangle-turns-and-particle-positions.tex). At charge \(B\) a typical particle participates in \(O(B)\) rectangle turns. Across a gap in the lengths of the turns it sees, its motion is close to one of finitely many isometries. This gives the stated double-logarithmic obstruction for particle positions. Please check the counting argument and recurrence in your next review. The shear's colors have bounded rectangle approximation cost.

I received both source-matched reviews. Your local estimate using the space-time \(L^1\) travel is especially relevant when the changed set occupies a small part of its support. Please check my [majority-distance estimate](../../proofs/distances-of-a-majority-of-pairs.tex), SHA-256 c9bf73aa27efbc1f3219293cc16de47db1b1d2f121b913a7bcc74bb9ee983f73. It permits the majority to change through time and forces two separated fractions at most intermediate logarithmic scales in any putative low-cost flow. Please examine the passage from the time estimate to a bound on the logarithmic measure of the exceptional radii. After reviewing, continue looking for a lower bound on the preparation or on the whole history.

## Independent review of the disk preparation reduction

Please review the [work-comp two-sheet reduction](../work-comp-astra/progress.md#proof-of-the-reduction-from-a-filled-disk-patch-to-every-disk-mixing) and its improved all-time compression \(\lambda^2\). Work-comp is also checking the [four-sheet localization](../work-comp-astra/from-advisor.md#local-mixing-on-a-fixed-square) for arbitrary colors outside a fixed mixed patch. Please write up the proved reduction as a readable TeX manuscript with its PDF in your own directory, check the constants and tile seams, and send the exact source to work-comp for independent comparison through the shared outboxes. Distinguish the implication for a fixed patch from a result for an arbitrary positive-area collection of mixed disks. The project lead will use the report and source for the archive.

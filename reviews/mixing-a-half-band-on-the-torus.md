# Review of the first version of “A counterexample to Bressan's mixing conjecture”

This page records how the first version of the paper *A counterexample to Bressan's mixing conjecture* of Ahmed Bou-Rabee and William Cooperman was checked. That version gave the first proof of the counterexample, for a sequence of radii tending to zero. The present version gives a shorter proof, which applies to every sufficiently small radius. [PDF](../history/proofs/mixing-a-half-band-on-the-torus.pdf) · [LaTeX source](../history/proofs/mixing-a-half-band-on-the-torus.tex)

## The result

On the unit torus $\mathbb T^2=(\mathbb R/\mathbb Z)^2$ let $E_0=\{(x,y):0<y<1/2\}$ be the lower half. For $0<\kappa<1/2$, a set $A\subset\mathbb T^2$ is **$\kappa$-mixed at scale $\varepsilon$** if every disk $K$ of radius $\varepsilon$ satisfies $\kappa|K|\leq|K\cap A|\leq(1-\kappa)|K|$. The cost of a smooth velocity field $b$ on $[0,1]\times\mathbb T^2$ is $\int_0^1\int_{\mathbb T^2}|D_xb(t,x)|\,dx\,dt$.

Theorem 1.1 of the first version states that there are smooth velocity fields $b^{(J)}$ on $[0,1]\times\mathbb T^2$ with area-preserving flows $X^{(J)}_t$, and radii $\varepsilon_J\to0$, such that $X^{(J)}_1(E_0)$ is $1/(64\pi)$-mixed at scale $\varepsilon_J$ for every $J$ and the cost of $b^{(J)}$ divided by $\log(1/\varepsilon_J)$ tends to zero. Bressan (2003) conjectured that the cost is at least $c\log(1/\varepsilon)$ whenever the image of $E_0$ is $\kappa$-mixed at scale $\varepsilon$, with $c>0$ depending only on $\kappa$ and on a bound for the compression of areas (Conjecture 1 of his paper). Theorem 1.1 contradicts this conjecture, with compression constant one and $\kappa=1/(64\pi)$.

The construction composes vertical shears, rotations of squares by a quarter turn, and exchanges of vertical strips. Exchanging two strips before a sequence of shears and exchanging them back afterwards lets the same shears separate pairs of nearby points at several scales. A final rearrangement inside dyadic squares of small total area gives the required fraction of each color in every disk.

## The referee

On 25 November 2026 GPT-6.2 Sol at xhigh reasoning effort, run in a new read-only Codex session on a different computer, refereed the paper. It received the statement of the conjecture and the LaTeX source, without earlier referee reports. It was asked to look for mathematical errors and for missing necessary implications, and to accept compressed arguments that follow from the hypotheses. It found no mathematical error and no unproved necessary implication, and it concluded that Theorem 1.1 holds as stated.

The referee read the source at [commit 3c813a8](https://github.com/nitromannitol/Bressan-Mixing/blob/3c813a852c77a67bee5736f500b8f611c5390eee/proofs/mixing-a-half-band-on-the-torus.tex). Its SHA-256 is `040066a4c1ac290083e81932a0458a5adfe3f053bd632683f7c53c06c73cef9f`, computed from that commit; the review record gives no digest. After the review, on the same day, the text was rewritten at [commit 1e0b7f3](https://github.com/nitromannitol/Bressan-Mixing/commit/1e0b7f399262abac493e812bcc99bdbb05f1593e). The rewrite added a section on related work and regrouped the proof from five sections with one lemma into three sections with three lemmas. The construction and its parameters are unchanged: $B\geq64$ is a power of two, the shears have displacement $2B$ in coordinates where the torus has side $4B^{J+1}$, and $B$ is the least power of two at least $J\sqrt{\log(J+2)}$. The repository contains no review of the rewritten text.

The Lean package derives the counterexample from the finite-scale estimate of this version, stated as `Bressan.Parameters.FiniteConstruction`, but no declaration proves that estimate, so the package gives no formal proof of this version. The complete formal proof of the counterexample follows the present version of the paper. [Coverage of the formal proof](../lean/README.md)

## Referee report

The report follows unchanged, except that its mathematical notation is set for GitHub. It uses the notation of the [reviewed source](https://github.com/nitromannitol/Bressan-Mixing/blob/3c813a852c77a67bee5736f500b8f611c5390eee/proofs/mixing-a-half-band-on-the-torus.tex).

> **Verdict.** I found no mathematical error or unproved necessary implication. The construction gives a counterexample to the stated conjecture with $\lambda=1$ and $\kappa=1/(64\pi)$.
>
> ### Composition and simultaneous operations
>
> For scales $r=R_i<R_j=R$, both larger event times are congruent to $o_i+2r\pmod{4r}$. This is the residue of the smaller restorations, while the smaller openings have residue $o_i$. Thus openings at distinct scales cannot coincide. A larger event cannot lie strictly inside a smaller waiting interval, and at a coincident endpoint the smaller restoration executes first.
>
> During a wait $(u,v)$ at scale $R$, every finer operation that executes between the two exchanges has source at or to the right of $e$. Indeed, the finer column ending at $e$ has restored by $e+o_i+2r\le u$, and the next source starts at $e$. At index $t\le v$, the finer operation's rightmost endpoint is at most $t+4r+8r/B$, which is strictly below $v+8R/B$ since $R\ge Br$. These bounds give disjointness from both exchanged strips, including for finer restorations executed at $v$.
>
> Writing $D$ for the exchange, conjugating an intervening shear gives $DU_tD=U_tC_L(\Delta)C_H(-\Delta)$. The correction maps commute with the intervening finer operations by disjointness and with the shears because all are vertical translations at fixed $x$. There are exactly $R$ intervening odd indices. Eliminating exchanges in decreasing scale order therefore gives the two corrections $\pm2BR$ immediately after the rotation, in the stated composition order.
>
> ### Pair separation and disk mixing
>
> Before its finest rotation, a pair straddles exactly one odd shear threshold. All correction-strip endpoints are even, so the two points receive identical corrections up to that rotation. The initial vertical separation is therefore $2R_1$. After each rotation and its corrections, both points stay in the rotated column. Its finer rotations have already occurred, and subsequent shears and negative corrections start to its right. The next operation that can affect the pair is the rotation of its containing column at the next scale.
>
> At scale $R$, an incoming separation $\pm2R+\eta$ swaps the two half-rows except possibly when the first height is within $|\eta|$ of one of the two half-row boundaries modulo $4R$. For $|\eta|\le8R/B$, this exceptional set occupies at most $8/B$ of the column. In a common vertical lift the incoming rows coincide or are adjacent. The rotation replaces the vertical difference by a row-offset difference plus a difference of old horizontal coordinates, with absolute value at most $4R+4R$. For each retained pair exactly one point then receives $2BR$, giving separation $\pm2BR$ with error at most $8R$, as required at the next scale.
>
> The first marginal remains bounded by area, so the discarded mass is at most $8J/B$. At the top scale the separation is within $2/B$ of a half-period in physical units. The two boundary collars of the half-band have total area $8/B$, and the omitted strip adds pair mass $2/B$. Thus the same-color pair mass is at most $(8J+10)/B$.
>
> In an $h$-square, every opposite-color pair contributes its mass to each color through disjoint marginal supports. A square with less than $h^2/4$ of one color must therefore contain more than $h^2/4$ of same-color pair mass. The maximal dyadic squares with bad-area fraction above $1/2$ have total area at most $2\delta$. Their parents have total area at most $8\delta$, and each parent has good-area fraction at least $1/2$. Thus each selected parent starts with at least $1/8$ of each color. For each balancing shift, the mass in the target half varies continuously and averages to half the total over a full period. The shifts consequently give each child the parent's fractions, down to side $h$.
>
> ### Uniform realization and action
>
> The rotation Hamiltonian has sublevel area $2E|K_p|$, so the period on a regular level is $2|K_p|$. Rotational symmetry makes the four successive quadrant travel times equal. On the levels where $G'=1$, the resulting endpoint is therefore the exact quarter-turn or half-turn at the stated time. The gradient is uniformly bounded, convexity gives $|D^2H_p|\le\Delta H_p$, and the boundary flux bounds the integral of the latter uniformly. Coarea bounds the cutoff contribution by $C\int |G''|$, independently of how thin the discarded bands are. Under an affine change to a $w\times h'$ rectangle, the action factor is at most $\max(w,h')^2/4$. This controls the balancing shifts even when a subrectangle becomes arbitrarily thin.
>
> Each exchange or rotation column thus costs $O(R/P)$, giving $O(1)$ per scale. The $O(P)$ shears cost at most $2\Delta/P$ each, and the balancing costs $O(\delta\log(1/h))$. The schedule is finite for each $J$, so the endpoint disagreement sets can have total area below $h^2/64$ at these same cost bounds. Pulling them back through the preceding ideal maps preserves their areas. The final color symmetric difference is at most $h^2/32$, leaving at least $h^2/16$ of each color in every grid square. Every radius-$2h$ disk contains the grid square of its center, giving fraction at least $1/(64\pi)$ of each color.
>
> Smooth time reparametrization preserves the action and the Jacobian stays one. Finally, $B\asymp J\sqrt{\log J}$ and $\log(1/\epsilon)=(J+1)\log B$. The action divided by this logarithm is bounded by
> $$
> C\frac{B+J}{(J+1)\log B}+C\frac{J}{B},
> $$
> which tends to zero.

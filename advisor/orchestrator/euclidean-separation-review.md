# Bounded speed and separation in the plane

Astra's prescribed-translation construction is Theorem 2 of the [two-page paper](../../proofs/separating-close-sets-in-the-plane.pdf). The formal Lean package covers the torus mixing theorem and its strengthened disk-accuracy estimates. The bounded-speed lemma and the planar theorem have separate mathematical reviews.

## Review of the two-page argument

An independent referee checked that the two signed quarter-period shears give one vertical blue half in every preparation square, including those adjacent to height $1/4$ or $3/4$. All rows of the square and rectangle turns can act concurrently at uniform integrated speed $O(\ell)$ in a column of width $\ell$. After two preparations the remaining sweep costs $O(n)$ and adds $O(1/n)$ to the travel budget. The smooth majorant used to change time gives the claimed spacetime supremum. A disk centered at height $3/4$ supplies the matching limiting lower bound.

The target stripes have exact period $n^{-n}$. The smooth transported half-band approximates them in symmetric difference. This distinction matters because a smooth diffeomorphism preserves connectedness. The proof uses only the area estimate to select pairs. Every selected point is tested against its actual terminal height.

For planar localization the lifted stream function may have an affine part. On the fixed cutoff box its absolute value is bounded by a constant times the maximum speed after normalizing it at the origin. Differentiating the cutoff field controls its full-plane gradient by the torus action and integrated maximum speed. An odd half-period shift exchanges the fine colors. Choosing this shift in a fixed-factor interval and applying a bounded dilation gives an **exactly prescribed** translation length. Cutting the set of retained seeds by a line sets the initial area to one. Thereafter separation holds for every cross-pair even when the lifted endpoints occupy different unit boxes.

The earlier proof retained one of nine possible pairs of lifted height intervals by a pigeonhole argument. Astra's final version confines seeds to the central third in height and uses travel below $9/32$. Both heights remain in $(0,1)$, yielding the prescribed terminal half-planes directly. A final independent geometry audit bounded every selected lifted height between $5/96$ and $47/48$. It checked that the retained area exceeds $1/16$, the chosen area before dilation is at most $1/1024$, and the terminal heights after dilation lie strictly below $-1/2$ and strictly above $1/2$. The audit also checked the compact-set selection and the product extension to every fixed higher dimension. An exhaustive grid check of the first preparation at $n=8,12,16,32$ found zero color errors and no collisions on 95,232 grid centers in total.

## External review of the straight-lift proof

A fresh Sol xhigh session reviewed the two-page manuscript with the sweep and Bressan’s original source. The report below covers the sharp speed and the exact translation with pointwise separation. The central-third refinement and fixed half-planes were added subsequently. The period mentioned in the report is that of the ideal stripe target.

Both claims in `plane.tex` hold as written. The sharp asymptotic torus speed is \(1/4\), and the planar construction gives a counterexample to Bressan’s original Conjecture 2 with the prescribed translation \((0,\varepsilon)\).

**Torus.** The preparation’s \(\pm1/4\) shears put the color jumps on grid lines because \(4\mid n\). Mollification preserves the speed bound and does not increase variation. The rounded turns have uniform gradient-integral and running-time bounds as the exceptional area shrinks. Running the tile turns concurrently gives speed integral \(O(1/n)\). In the sweep, coarser events miss each exchange interval, finer events lie in the gap, and conjugation leaves the intended strip translation plus a residual shear by multiples of \(h\). The smoothed sweep has both action and speed integral \(O(B+J)\). The exceptional areas add under composition by area preservation. [Sweep proof](../../proofs/sweeping-parallel-bands.tex) · [Smoothing](../../proofs/sweeping-parallel-bands.tex)

Periodic compression by \(N\) preserves action and area error and divides the speed integral by \(N\). The two preparations and the sweep therefore give period \(n^{-n}\), action \(O(n)\), and speed integral \(1/4+O(1/n)\). The smooth clock gives the same bound on maximum speed. The chord estimate gives uniform mixing with \(h\le\varepsilon^2\) and error \(h^2\), at \(n=O(L/\log L)\). Any mixer must bring blue into the disk centered at height \(3/4\), which requires speed at least \(1/4-\varepsilon\) in unit time. [Torus proof](../../proofs/separating-close-sets-in-the-plane.tex)

**Plane.** The odd half-period shift flips the fine colors exactly. The two wrong-color losses sum to at most \(\eta\), and the collars cost at most \(4a\), leaving more than enough area to cut out \(\lambda^{-2}\). Bounded travel puts all selected lifted trajectories in one fixed box. Cutting off the planar stream function preserves those trajectories and adds at most \(C(\mathcal A(v)+V(v))\) in total localized action. The height gap is at least \(2a\) across all integer lifts. Dilation by \(\lambda=\varepsilon/d\in[16,32]\) gives unit areas, the exact translation, a terminal gap of at least one, and the action factor \(\lambda^2\). [Planar proof](../../proofs/separating-close-sets-in-the-plane.tex)

Bressan allows any measure-preserving matching with displacement at most \(\varepsilon\) and a nearly incompressible flow. Here the translation is that matching, incompressibility holds with \(\kappa'=1\), and separation holds at \(T=1\) for every pair. The action is \(o(|\log\varepsilon|)\), contradicting (2.4). [Original Conjecture 2, p. 4](../../references/bressan-2003.pdf#page=4)

## Independent annular proof

A separate GPT-6.2 Sol xhigh session on another machine checked the original source, the cylinder construction, its transfer to a compact planar annulus, and the pointwise matching and separation conditions. Its report below gives a second translation proof using a sector of the annulus. The torus construction and the annular transfer were also reviewed independently by another referee. The annular proof obtains displacements bounded by any requested small scale by taking the next finer period. The straight-lift proof above also realizes each requested displacement exactly.

**Verdict.** The annulus construction disproves Bressan’s Conjecture 2 in \(\mathbb R^2\), even with a single Euclidean translation as the matching. For \(n\ge 8\) divisible by four and \(h=n^{-n}\), the construction below gives Borel sets \(X,Y\) of area exactly one with
\[
Y=X+w,\qquad w=(0,128\pi h),
\]
and a smooth, compactly supported divergence-free field whose flow \(\Psi_t\) satisfies
\[
\det D\Psi_t\equiv 1\quad(0\le t\le 1),\qquad
|\Psi_1(p)-\Psi_1(q)|\ge 1\quad(p\in X,\ q\in Y).
\]
Its space-time \(L^1\) gradient on all of \(\mathbb R^2\) is at most \(Cn\), with \(C\) independent of \(n\). The matching is a measure-preserving bijection on the actual sets, and its displacement is \(128\pi h\) at every point. Thus the action divided by \(\lvert\log(128\pi h)\rvert\) tends to zero. This uses \(T=1\) and the exact incompressibility constant \(\kappa'=1\) in the original statement. [Bressan’s paper, p. 4](../../references/bressan-2003.pdf#page=4)

### The cylinder and the Euclidean action

I checked the sweep identity used by the extension. During an exchange of width \(\ell\), coarser event dates are multiples of \(\ell\), same-width events lie in other clock intervals, and finer intervening events of width \(r\le\ell/B\) have support within \(2r\) of their dates. Their supports therefore lie in the gap between the exchanged strips. Conjugating the intervening shears by the exchange adds the required translation \(B\ell/2\) on the left strip and its negative on the right. The right-strip corrections and the original sweep shears commute back past the earlier turns, which lie to their left. Their net vertical shift is a multiple of \(h\), so it preserves the fine colors. The remaining turns and left-strip translations give the exact refinements up to null boundaries. As a check on the timing and signs, I independently executed the ideal sweep on every grid cell for \((B,J)=(8,1),(8,2),(8,3),(12,2)\), with zero color mismatches. [TeX paper, sweep](../../proofs/sweeping-parallel-bands.tex)

The same elementary maps work on \((0,1)\times\mathbb T\), with \(x\) the first coordinate. The turns and the rectangles realizing exchanges fit within the radial edges. For a strip \(U\) and a shift \(s\), use \((0,s\chi_U(x))\), where \(\chi_U\) is smooth, supported inside \(U\), equals one except in arbitrarily thin end collars, and has total variation two. This costs \(2|s|\), including when \(U\) abuts a radial edge. The rounded turns retain their uniform bounds. For the finite composition, pull each elementary disagreement set back by the preceding ideal maps and sum its area. Consequently, for every \(\eta>0\) there is a smooth unmixing flow with time-one map \(U_1\) and
\[
|U_1^{-1}(A_1)\triangle A_h|<\eta,\qquad
\int_0^1\int |Du|\le C(B+J).
\]
The field \(u\) vanishes in a common neighborhood of both radial edges for the whole time interval. The neighborhood may shrink with the construction. [Annulus note](https://github.com/nitromannitol/Bressan-Mixing/blob/b419ccc/advisor/astra-strengthening/2026-11-25-attempts.md) · [TeX paper, smooth realization](../../proofs/sweeping-parallel-bands.tex)

Use the area-preserving embedding
\[
\Phi(x,y)=\sqrt{1+x/\pi}\,(\cos 2\pi y,\sin 2\pi y).
\]
Push \(u\) forward by \(\Phi\) and extend by zero. The radial collars make the resulting field \(f\) smooth on all of \(\mathbb R^2\). The field is divergence-free, so its global flow preserves Lebesgue measure at every time. The chain rule gives \(|Df|\circ\Phi\le C_\Phi(|Du|+|u|)\), with \(C_\Phi\) depending only on this fixed embedding. Since \(u(t,0,y)=0\), integration in \(x\) gives \(\int |u|\le\int|\partial_xu|\) on the cylinder at each time. The Euclidean action is therefore at most \(C(B+J)\), uniformly in the smoothing error and collar widths. Write \(F\) for the resulting time-one map before dilation.

### A fixed positive area of translation pairs

Set \(B=J=n\). Before dilation, take the single translation \(M(z)=z+(0,\pi h)\). Use seeds \(z=\Phi(x,y)\) with
\[
x\in[1/4,3/4],\qquad y\in[0,1/16),\qquad
y\bmod h\in[h/6,h/2).
\]
This seed set has area \(1/96\), since \(1/16\) is an integer multiple of \(h\). Every seed has the fine blue color.

To check its partner pointwise, write \(z=(p,q)\), \(r=|z|\), and \(s=\pi h\). On this patch \(q\ge0\), \(1\le r\le7/6\), and \(p\ge(9/10)r\). The change in the radial coordinate \(x=\pi(r^2-1)\) lies between \(0\) and \(\pi(2(7/6)s+s^2)<1/4\), since \(s\le1/40\). The partner stays in the annulus. Its change in normalized angle is
\[
\Delta y=\frac1{2\pi}\int_0^s\frac{p}{p^2+(q+t)^2}\,dt.
\]
The integrand is at most \(1\), since \(q\ge0\), and is at least \((9/10)/[(7/6)(41/40)^2]>2/3\), since \(|z+(0,t)|\le r+t\). Hence \(h/3\le\Delta y\le h/2\), and the translated phase belongs to \([h/2,h)\) for every seed. Every partner has the fine white color.

The rotation proposed in the note also works. Rotation by \(\pi h\) sends the entire fine blue set to the fine white set, giving a seed area of \(1/2\) and displacement at most \((7\pi/6)h\) before dilation. The trimming argument below works for either matching. [Annulus note](https://github.com/nitromannitol/Bressan-Mixing/blob/b419ccc/advisor/astra-strengthening/2026-11-25-attempts.md)

### Pointwise separation and exact normalization

Set \(\eta=\delta=2^{-10}\). Let the two target sectors \(K_+,K_-\) have normalized angles in \([\delta,1/2-\delta]\) and \([1/2+\delta,1-\delta]\), respectively. Keep a seed \(z\) precisely when \(F(z)\in K_+\) and \(F(Mz)\in K_-\). For each endpoint the wrong-color preimage costs at most \(\eta\) in area and the preimage of its coarse angular collars costs \(2\delta\). The matching preserves area, so the total loss of seeds is at most \(2\eta+4\delta\). Even for translation, the retained area exceeds \(1/96-6/1024>1/512\). The test uses actual membership in the target sectors, so every retained endpoint satisfies it, including at any exceptional boundaries of the ideal sweep.

Any two points in opposite target sectors have circular angular distance at least \(2\delta\) in normalized units. With both radii at least one, their Euclidean distance is at least \(2\sin(2\pi\delta)\ge8\delta=1/128\). Choose a Borel subset of the retained seeds of area \(128^{-2}\), for example by slicing at a vertical line and using continuity of the sliced area. Take its exact image under the matching as the other set. Dilate both sets and conjugate the flow by the factor \(128\). This gives area one for each set and separation at least one for **every** opposite-color pair. The dilation preserves incompressibility and multiplies the action by \(128^2\). For rotation the resulting displacement is at most \(128(7\pi/6)h\), which gives the same contradiction to the logarithmic lower bound.

Two stronger readings fail. The full fine colors have intersecting closures, so their images under any diffeomorphism have distance zero. Also, the full fine colors both have centroid zero by their rotational symmetry, so a translation carrying one entire color onto the other would have to be zero. The translation counterexample uses the trimmed sets constructed above, on which \(Y=X+w\) holds exactly.

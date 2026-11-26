# Reviews of “Mixing at bounded speed and separating nearby sets in the plane”

This page records how the paper *Mixing at bounded speed and separating nearby sets in the plane* of Ahmed Bou-Rabee and William Cooperman, the companion to *A counterexample to Bressan's mixing conjecture*, was checked. The versions of the paper that were reviewed were titled “Mixing at bounded speed and separating translates in the plane”, and they numbered the speed bound Lemma 1 and the separation theorem Theorem 2. The present version numbers them Theorem 2 and Theorem 1. Two referees wrote reports: one on the first version of the paper, and one on a second proof of its main theorem that uses an annulus in place of a fixed box. The paper is not formalized in Lean. [PDF](../../proofs/separating-close-sets-in-the-plane.pdf) · [LaTeX source](../../proofs/separating-close-sets-in-the-plane.tex)

On 26 November 2026 a Claude Opus agent rewrote the exposition of the present version. The statements and proofs are unchanged, apart from the numbering above. A separate session compared the two versions statement by statement and step by step.

## The results

For a velocity field $v$ write $\mathcal A(v)=\int_0^1\int|D_xv|\,dx\,dt$ for its cost and $V(v)=\int_0^1\|v(t,\cdot)\|_\infty\,dt$ for its integrated maximum speed. On the unit torus let $A_d=\{(x,y):0<y\bmod d<d/2\}$ for $1/d$ a positive integer. Thus $A_1$ is the lower half of the torus and $A_d$ consists of horizontal stripes of period $d$.

Theorem 2 of the paper states that, for every multiple of four $n\geq8$ and every $\eta>0$, there is a smooth divergence-free field $v$ on the torus whose time-one map $G$ satisfies $|G(A_1)\triangle A_{n^{-n}}|<\eta$, with $\mathcal A(v)\leq Cn$ and maximum speed at most $1/4+C/n$. Choosing $n$ as a function of $\varepsilon$ gives flows that mix the lower half of the torus at scale $\varepsilon$ in unit time, at cost $O(L/\log L)$ with $L=\log(1/\varepsilon)$ and with maximum speed tending to $1/4$. The speed $1/4$ cannot be lowered: the time-one map must carry part of the lower half into the disk of radius $\varepsilon$ centered at height $3/4$, and every point of that disk is at distance at least $1/4-\varepsilon$ from the lower half.

Theorem 1 states that there is an absolute constant $C$ such that, for every sufficiently small $\varepsilon>0$, there are a bounded open set $X\subset\mathbb R^2$ of area one and a smooth divergence-free velocity field $f$ supported in a fixed box such that, with $Y=X+(0,\varepsilon)$ and $P$ the time-one map of $f$, we have $|Pz-Pw|\geq1$ for all $z\in X$ and $w\in Y$, and $\mathcal A(f)\leq CL/\log L$. The theorem also gives $P(X)\subset\{y<-1/2\}$, $P(Y)\subset\{y>1/2\}$ and $\|f\|_\infty\leq C$. They can also be taken compact, and taking products with cubes gives the same result in every dimension at least two.

Bressan (2003) conjectured the following (Conjecture 2 of his paper). Let $X,Y\subset\mathbb R^n$ have measure one, and suppose there is a measure-preserving map $\phi:X\to Y$ with $|x-\phi(x)|\leq\varepsilon$ for every $x\in X$. If the flow $\Psi_t$ of a smooth velocity field $f$ changes the measure of every set by at most a fixed factor and satisfies $|\Psi_T(x)-\Psi_T(y)|\geq1$ for all $x\in X$ and $y\in Y$ at some time $T>0$, then $\int_0^T\int_{\mathbb R^n}|\nabla_xf|\,dx\,dt$ is at least a constant multiple of $|\log\varepsilon|$. In Theorem 1 the map $\phi$ is the translation by $(0,\varepsilon)$, the flow preserves area, and $T=1$, so the theorem contradicts this conjecture when the constant depends only on the dimension and on the bound for the compression.

## Review of the first version

On 25 November 2026 a separate GPT-6.2 Sol session at xhigh reasoning effort refereed the first version of the paper, the source at [commit 7d12c62](https://github.com/nitromannitol/Bressan-Mixing/blob/7d12c623c31d90ea8b1ed06ab85dfdb0ad044a9a/proofs/separating-close-sets-in-the-plane.tex) with SHA-256 `b9149739f0d4c1f27144025f0b1a835f758940b437a51c752d35ac1da4d6d34b`, computed from that commit. The report refers to this source by the file name `plane.tex`. The referee received this source, the source of the main paper, then titled “Mixing a half-band into parallel bands by a sweep of shears”, and the paper of Bressan (2003), without web access or contact with other agents. It was asked to try to falsify the bound on the speed and the separation theorem, in which the translation has length exactly $\varepsilon$, checking every normalization, smoothing, speed and localization argument, and to compare the theorem with Conjecture 2. It concluded that both statements hold as written. [Instructions to the referee](https://github.com/nitromannitol/Bressan-Mixing/blob/651c5edcff257952fc8415244315318dbfc240a0/advisor/orchestrator/manuscript-history/planar-review-brief.txt)

The first version differs from the present one in its constants and in how the two images are separated. The proof keeps the points whose heights at time one, and those of their translates, lie in two target intervals from which collars of width $a$ are removed; it allows an area error $\eta$ in the mixing flow, and it dilates the selected set by a factor $\lambda$ at the end. The first version used $a=1/32$, $\eta=1/32$ and $\lambda\in[16,32]$, and it selected the points from the whole unit square. The heights at time one of the lifts to the plane of a selected pair then lie in one of nine pairs of intervals, so one pair of intervals carries area greater than $1/36$, and a horizontal strip of width one separates the two images. The second version, at [commit 4b6f1c7](https://github.com/nitromannitol/Bressan-Mixing/commit/4b6f1c7e68aecf3191d68ef8dcc4c1e77dc415e0), which the present version keeps, uses $a=1/64$, $\eta=1/64$ and $\lambda\in[32,64]$. It selects the initial points at heights between $1/3$ and $2/3$, and the speed bound keeps both trajectories of each pair at heights between $0$ and $1$. This places the images in the half-planes $y<-1/2$ and $y>1/2$ directly.

The project log records that the following points in the first version were also checked, by a referee whose report is not in the repository.

- In the speed bound, translating the left and right halves of each column of width $1/n$ vertically by $1/4$ and $-1/4$ leaves exactly one vertical half of each square of side $1/n$ blue, including the squares next to the heights $1/4$ and $3/4$.
- All the rotations of squares in a column, and all the rotations of rectangles that perform one exchange of strips, can run at the same time, with integrated maximum speed $O(\ell)$ in a column of width $\ell$.
- After the two refinements in the proof of the speed bound, to stripes of period $1/n$ and then $1/n^2$, the remaining construction costs $O(n)$ and adds $O(1/n)$ to the integrated maximum speed.
- Reparametrizing time by $s(t)=\int_0^tg/\int_0^1g$, where $g$ is a smooth function with $g(t)>\sup_z|u(t,z)|$, turns the bound on the integrated maximum speed into the stated bound on the maximum speed over space and time, and the disk centered at height $3/4$ shows that $1/4$ cannot be lowered.
- The smooth image of the lower half approximates the stripes of period $n^{-n}$ only in the area of the symmetric difference, as it must, since a diffeomorphism maps the connected lower half to a connected set. The proof uses only this area estimate to select pairs, and checks the height at time one of each selected point.
- The stream function of the lifted velocity is a periodic function plus a linear function. Normalized to vanish at the origin, its absolute value on the fixed box where the cutoff acts is at most a constant times the maximum speed. Differentiating the cut-off field bounds its gradient on the whole plane by the cost and the integrated maximum speed of the torus flow.
- The vertical translation by an odd multiple of half the period exchanges the two colors of the stripes. Choosing this translation in an interval of fixed ratio and dilating by a bounded factor gives a translation of exactly the prescribed length. Cutting the selected set by a vertical line makes its area exactly one after dilation. The separation then holds for every pair $z\in X$, $w\in Y$, even when the lifted endpoints lie in different unit squares.

## Checks of the second version

The project log records a further independent check of the second version, without a separate report. It shows that every selected trajectory, lifted to the plane, stays at heights between $5/96$ and $47/48$. It checks that the selected area exceeds $1/16$, that the area $\lambda^{-2}$ chosen before dilation is at most $1/1024$, and that after dilation the terminal heights lie strictly below $-1/2$ and strictly above $1/2$. It also checks the choice of compact sets and the extension to higher dimensions by products.

A computation applied the maps of the first refinement in the proof of the speed bound, before smoothing, to the centers of the grid of side $1/(8n)$ for $n=8$, $12$, $16$ and $32$, $95{,}232$ points in all. Every point received the color of the stripes of period $1/n$, and no two points were sent to the same point.

## Report on the first version

The report follows unchanged, except that its mathematical notation is set for GitHub and its links to the paper point to the reviewed source. It uses the notation of that source, in which $a$ is the width of the height collars removed from each target interval and $\lambda$ is the final dilation factor. When the report speaks of the period $n^{-n}$, it means the period of the stripes that the smooth flow approximates.

> Both claims in `plane.tex` hold as written. The sharp asymptotic torus speed is $1/4$, and the planar construction gives a counterexample to Bressan’s original Conjecture 2 with the prescribed translation $(0,\varepsilon)$.
>
> **Torus.** The preparation’s $\pm1/4$ shears put the color jumps on grid lines because $4\mid n$. Mollification preserves the speed bound and does not increase variation. The rounded turns have uniform gradient-integral and running-time bounds as the exceptional area shrinks. Running the tile turns concurrently gives speed integral $O(1/n)$. In the sweep, coarser events miss each exchange interval, finer events lie in the gap, and conjugation leaves the intended strip translation plus a residual shear by multiples of $h$. The smoothed sweep has both action and speed integral $O(B+J)$. The exceptional areas add under composition by area preservation. [Sweep proof](../../proofs/sweeping-parallel-bands.tex) · [Smoothing](../../proofs/sweeping-parallel-bands.tex)
>
> Periodic compression by $N$ preserves action and area error and divides the speed integral by $N$. The two preparations and the sweep therefore give period $n^{-n}$, action $O(n)$, and speed integral $1/4+O(1/n)$. The smooth clock gives the same bound on maximum speed. The chord estimate gives uniform mixing with $h\le\varepsilon^2$ and error $h^2$, at $n=O(L/\log L)$. Any mixer must bring blue into the disk centered at height $3/4$, which requires speed at least $1/4-\varepsilon$ in unit time. [Torus proof](https://github.com/nitromannitol/Bressan-Mixing/blob/7d12c623c31d90ea8b1ed06ab85dfdb0ad044a9a/proofs/separating-close-sets-in-the-plane.tex)
>
> **Plane.** The odd half-period shift flips the fine colors exactly. The two wrong-color losses sum to at most $\eta$, and the collars cost at most $4a$, leaving more than enough area to cut out $\lambda^{-2}$. Bounded travel puts all selected lifted trajectories in one fixed box. Cutting off the planar stream function preserves those trajectories and adds at most $C(\mathcal A(v)+V(v))$ in total localized action. The height gap is at least $2a$ across all integer lifts. Dilation by $\lambda=\varepsilon/d\in[16,32]$ gives unit areas, the exact translation, a terminal gap of at least one, and the action factor $\lambda^2$. [Planar proof](https://github.com/nitromannitol/Bressan-Mixing/blob/7d12c623c31d90ea8b1ed06ab85dfdb0ad044a9a/proofs/separating-close-sets-in-the-plane.tex)
>
> Bressan allows any measure-preserving matching with displacement at most $\varepsilon$ and a nearly incompressible flow. Here the translation is that matching, incompressibility holds with $\kappa'=1$, and separation holds at $T=1$ for every pair. The action is $o(|\log\varepsilon|)$, contradicting (2.4). [Original Conjecture 2, p. 4](../../references/bressan-2003.pdf#page=4)

## A second proof through an annulus

A separate GPT-6.2 Sol session at xhigh reasoning effort, on another machine, refereed a second proof of the separation theorem. In this proof the construction of the main paper runs on the cylinder $(0,1)\times\mathbb R/\mathbb Z$ and is carried to a fixed annulus in the plane by an area-preserving map. The referee received a [note describing this argument](https://github.com/nitromannitol/Bressan-Mixing/blob/b419cccabcf52da2b9ae19734f99ea3ea2800f2d/advisor/astra-strengthening/2026-11-25-attempts.md), the source of the main paper and the paper of Bressan (2003), without web access or contact with other agents. It was asked whether the argument disproves Conjecture 2 in the plane and whether a single translation can serve as the measure-preserving map. [Instructions to the referee](https://github.com/nitromannitol/Bressan-Mixing/blob/651c5edcff257952fc8415244315318dbfc240a0/advisor/orchestrator/manuscript-history/separation-review-brief.txt)

The referee concluded that the argument disproves Conjecture 2 in the plane, with a translation as the measure-preserving map. For every multiple of four $n\geq8$ and $h=n^{-n}$, the argument gives Borel sets $X$ and $Y=X+(0,128\pi h)$ of area one and a smooth, compactly supported, divergence-free field of cost at most $Cn$ whose time-one map carries $X$ and $Y$ to sets at distance at least one. For a prescribed $\varepsilon$, the least $n$ with $128\pi n^{-n}\leq\varepsilon$ gives a translation of length at most $\varepsilon$, while Theorem 1 gives a translation of length exactly $\varepsilon$. The project log also records that another referee checked the construction on the cylinder and its transfer to the annulus; no separate report of that check is in the repository.

## Report on the second proof

The report follows unchanged, except that its mathematical notation is set for GitHub.

> **Verdict.** The annulus construction disproves Bressan’s Conjecture 2 in $\mathbb R^2$, even with a single Euclidean translation as the matching. For $n\ge 8$ divisible by four and $h=n^{-n}$, the construction below gives Borel sets $X,Y$ of area exactly one with
> $$
> Y=X+w,\qquad w=(0,128\pi h),
> $$
> and a smooth, compactly supported divergence-free field whose flow $\Psi_t$ satisfies
> $$
> \det D\Psi_t\equiv 1\quad(0\le t\le 1),\qquad
> |\Psi_1(p)-\Psi_1(q)|\ge 1\quad(p\in X,\ q\in Y).
> $$
> Its space-time $L^1$ gradient on all of $\mathbb R^2$ is at most $Cn$, with $C$ independent of $n$. The matching is a measure-preserving bijection on the actual sets, and its displacement is $128\pi h$ at every point. Thus the action divided by $\lvert\log(128\pi h)\rvert$ tends to zero. This uses $T=1$ and the exact incompressibility constant $\kappa'=1$ in the original statement. [Bressan’s paper, p. 4](../../references/bressan-2003.pdf#page=4)
>
> ### The cylinder and the Euclidean action
>
> I checked the sweep identity used by the extension. During an exchange of width $\ell$, coarser event dates are multiples of $\ell$, same-width events lie in other clock intervals, and finer intervening events of width $r\le\ell/B$ have support within $2r$ of their dates. Their supports therefore lie in the gap between the exchanged strips. Conjugating the intervening shears by the exchange adds the required translation $B\ell/2$ on the left strip and its negative on the right. The right-strip corrections and the original sweep shears commute back past the earlier turns, which lie to their left. Their net vertical shift is a multiple of $h$, so it preserves the fine colors. The remaining turns and left-strip translations give the exact refinements up to null boundaries. As a check on the timing and signs, I independently executed the ideal sweep on every grid cell for $(B,J)=(8,1),(8,2),(8,3),(12,2)$, with zero color mismatches. [TeX paper, sweep](../../proofs/sweeping-parallel-bands.tex)
>
> The same elementary maps work on $(0,1)\times\mathbb T$, with $x$ the first coordinate. The turns and the rectangles realizing exchanges fit within the radial edges. For a strip $U$ and a shift $s$, use $(0,s\chi_U(x))$, where $\chi_U$ is smooth, supported inside $U$, equals one except in arbitrarily thin end collars, and has total variation two. This costs $2|s|$, including when $U$ abuts a radial edge. The rounded turns retain their uniform bounds. For the finite composition, pull each elementary disagreement set back by the preceding ideal maps and sum its area. Consequently, for every $\eta>0$ there is a smooth unmixing flow with time-one map $U_1$ and
> $$
> |U_1^{-1}(A_1)\triangle A_h|<\eta,\qquad
> \int_0^1\int |Du|\le C(B+J).
> $$
> The field $u$ vanishes in a common neighborhood of both radial edges for the whole time interval. The neighborhood may shrink with the construction. [Annulus note](https://github.com/nitromannitol/Bressan-Mixing/blob/b419ccc/advisor/astra-strengthening/2026-11-25-attempts.md) · [TeX paper, smooth realization](../../proofs/sweeping-parallel-bands.tex)
>
> Use the area-preserving embedding
> $$
> \Phi(x,y)=\sqrt{1+x/\pi}\,(\cos 2\pi y,\sin 2\pi y).
> $$
> Push $u$ forward by $\Phi$ and extend by zero. The radial collars make the resulting field $f$ smooth on all of $\mathbb R^2$. The field is divergence-free, so its global flow preserves Lebesgue measure at every time. The chain rule gives $|Df|\circ\Phi\le C_\Phi(|Du|+|u|)$, with $C_\Phi$ depending only on this fixed embedding. Since $u(t,0,y)=0$, integration in $x$ gives $\int |u|\le\int|\partial_xu|$ on the cylinder at each time. The Euclidean action is therefore at most $C(B+J)$, uniformly in the smoothing error and collar widths. Write $F$ for the resulting time-one map before dilation.
>
> ### A fixed positive area of translation pairs
>
> Set $B=J=n$. Before dilation, take the single translation $M(z)=z+(0,\pi h)$. Use seeds $z=\Phi(x,y)$ with
> $$
> x\in[1/4,3/4],\qquad y\in[0,1/16),\qquad
> y\bmod h\in[h/6,h/2).
> $$
> This seed set has area $1/96$, since $1/16$ is an integer multiple of $h$. Every seed has the fine blue color.
>
> To check its partner pointwise, write $z=(p,q)$, $r=|z|$, and $s=\pi h$. On this patch $q\ge0$, $1\le r\le7/6$, and $p\ge(9/10)r$. The change in the radial coordinate $x=\pi(r^2-1)$ lies between $0$ and $\pi(2(7/6)s+s^2)<1/4$, since $s\le1/40$. The partner stays in the annulus. Its change in normalized angle is
> $$
> \Delta y=\frac1{2\pi}\int_0^s\frac{p}{p^2+(q+t)^2}\,dt.
> $$
> The integrand is at most $1$, since $q\ge0$, and is at least $(9/10)/[(7/6)(41/40)^2]>2/3$, since $|z+(0,t)|\le r+t$. Hence $h/3\le\Delta y\le h/2$, and the translated phase belongs to $[h/2,h)$ for every seed. Every partner has the fine white color.
>
> The rotation proposed in the note also works. Rotation by $\pi h$ sends the entire fine blue set to the fine white set, giving a seed area of $1/2$ and displacement at most $(7\pi/6)h$ before dilation. The trimming argument below works for either matching. [Annulus note](https://github.com/nitromannitol/Bressan-Mixing/blob/b419ccc/advisor/astra-strengthening/2026-11-25-attempts.md)
>
> ### Pointwise separation and exact normalization
>
> Set $\eta=\delta=2^{-10}$. Let the two target sectors $K_+,K_-$ have normalized angles in $[\delta,1/2-\delta]$ and $[1/2+\delta,1-\delta]$, respectively. Keep a seed $z$ precisely when $F(z)\in K_+$ and $F(Mz)\in K_-$. For each endpoint the wrong-color preimage costs at most $\eta$ in area and the preimage of its coarse angular collars costs $2\delta$. The matching preserves area, so the total loss of seeds is at most $2\eta+4\delta$. Even for translation, the retained area exceeds $1/96-6/1024>1/512$. The test uses actual membership in the target sectors, so every retained endpoint satisfies it, including at any exceptional boundaries of the ideal sweep.
>
> Any two points in opposite target sectors have circular angular distance at least $2\delta$ in normalized units. With both radii at least one, their Euclidean distance is at least $2\sin(2\pi\delta)\ge8\delta=1/128$. Choose a Borel subset of the retained seeds of area $128^{-2}$, for example by slicing at a vertical line and using continuity of the sliced area. Take its exact image under the matching as the other set. Dilate both sets and conjugate the flow by the factor $128$. This gives area one for each set and separation at least one for **every** opposite-color pair. The dilation preserves incompressibility and multiplies the action by $128^2$. For rotation the resulting displacement is at most $128(7\pi/6)h$, which gives the same contradiction to the logarithmic lower bound.
>
> Two stronger readings fail. The full fine colors have intersecting closures, so their images under any diffeomorphism have distance zero. Also, the full fine colors both have centroid zero by their rotational symmetry, so a translation carrying one entire color onto the other would have to be zero. The translation counterexample uses the trimmed sets constructed above, on which $Y=X+w$ holds exactly.

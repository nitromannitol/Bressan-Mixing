# Lean proof of the counterexample to Bressan's mixing conjecture

[![Lean build](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/lean.yml) [![Comparator](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Bressan-Mixing/actions/workflows/comparator.yml)

This directory contains a Lean 4 proof of the main theorem of the paper *A counterexample to Bressan's mixing conjecture* by Ahmed Bou-Rabee and William Cooperman, together with its consequences for disks of every radius. [Paper](../proofs/sweeping-parallel-bands.pdf) · [LaTeX source](../proofs/sweeping-parallel-bands.tex)

## The conjecture and the result

Color the lower half of the unit torus $\mathbb T^2=\mathbb R^2/\mathbb Z^2$ blue and the upper half white. Let $b(t,x)$ be a smooth velocity field on the torus for $0\leq t\leq1$, and let $X_t$ be its flow. Bressan (2003, Conjecture 1) conjectured the following. Suppose that, for some $\kappa'>0$, every measurable set $\Omega$ satisfies $\kappa'|\Omega|\leq|X_t(\Omega)|\leq|\Omega|/\kappa'$ for $0\leq t\leq1$. Fix $0<\kappa<1/2$. If at time one every disk of radius $\varepsilon$ is at least a fraction $\kappa$ blue and at least a fraction $\kappa$ white, then

$$
\int_0^1\int_{\mathbb T^2}|D_xb(t,x)|\,dx\,dt\geq C|\log\varepsilon|,
$$

where $C>0$ depends only on $\kappa$ and $\kappa'$.

The paper shows that this is false. Write $L=\log(1/\varepsilon)$. For every sufficiently small $\varepsilon$ there is a smooth flow that preserves area at every time, makes the blue fraction of every disk of radius $\varepsilon$ close to one half, and has cost at most a constant times $L/\log L$. The Lean proof covers this statement and the estimates for all radii described below. It does not cover the planar result on Bressan's second conjecture, which is discussed at the end.

## The formal statement

The file [Statement.lean](Bressan/Statement.lean) states the conjecture for flows that preserve area exactly. The torus is represented by $\mathbb Z^2$-periodic objects on the plane $\mathbb R^2$.

- A term of `Bressan.IncompressibleFlow` consists of a velocity $b(t,x)$ and trajectories $X_t(x)$, defined for every real $t$ and every $x\in\mathbb R^2$ and infinitely differentiable in $(t,x)$. The velocity is $\mathbb Z^2$-periodic in $x$, and $X_t(x+k)=X_t(x)+k$ for every $k\in\mathbb Z^2$. The trajectories start at the identity and satisfy $\partial_tX_t(x)=b(t,X_t(x))$ for $0\leq t\leq1$. For $0\leq t\leq1$ the differential of $X_t$ has determinant one at every point, and $X_t$ preserves Lebesgue measure.
- The cost `Bressan.cost` is $\int_0^1\int_{[0,1)^2}|D_xb(t,x)|\,dx\,dt$, where $|\cdot|$ is the Frobenius norm of a $2\times2$ matrix.
- The initial blue set is the periodic open set $H=\{x\in\mathbb R^2:\ x_2-\lfloor x_2\rfloor\in(0,1/2)\}$. The blue set at time one, `Bressan.finalColor`, is $X_1(H)$.
- The predicate `Bressan.mixed A κ ε` holds when every open Euclidean disk $K$ of radius $\varepsilon$ in the plane satisfies $\kappa|K|\leq|K\cap A|$ and $\kappa|K|\leq|K\setminus A|$. A disk of radius at most $1/2$ projects one-to-one onto the disk of the same radius on the torus, so these are the areas on the torus.
- The proposition `Bressan.LogLowerBound` asserts that there are $C>0$ and $\varepsilon_0>0$ such that $C\log(1/\varepsilon)\leq\mathrm{cost}(X)$ for every flow $X$ and every $\varepsilon\in(0,\varepsilon_0)$ for which $X_1(H)$ is mixed at fraction $1/(64\pi)$ and radius $\varepsilon$. This is Bressan's conjecture for area-preserving flows and the single fraction $\kappa=1/(64\pi)$, required only for small $\varepsilon$.
- The proposition `Bressan.Counterexample` asserts that there are flows $X^{(n)}$ and radii $\varepsilon_n\in(0,1/4)$ with $\varepsilon_n\to0$ such that $X^{(n)}_1(H)$ is mixed at fraction $1/(64\pi)$ and radius $\varepsilon_n$, and $\mathrm{cost}(X^{(n)})/\log(1/\varepsilon_n)\to0$.

The theorem `Bressan.counterexample_refutes_bound` in the same file proves that `Counterexample` implies the negation of `LogLowerBound`.

## Main theorems

In the table, the blue fraction of a disk $K$ at time one is $|K\cap X_1(H)|/|K|$, and $L=\log(1/r)$ or $L=\log(1/\varepsilon)$.

| Declaration | Statement |
| --- | --- |
| `Bressan.no_logarithmic_lower_bound` | `LogLowerBound` is false. [Counterexample.lean](Bressan/Counterexample.lean) |
| `Bressan.counterexample` | `Counterexample` holds. [Counterexample.lean](Bressan/Counterexample.lean) |
| `Bressan.all_small_radii` | There are $C>0$ and, for every $r\in(0,1/4)$ with $\log(1/r)\geq4$, a flow of cost at most $CL/\log L$ for which every disk of radius $r$ has blue fraction within $2/\sqrt L$ of one half and at least a quarter of each color. The largest distance from one half over all disks of radius $r$ tends to zero as $r\to0$. This is Corollary 2 of the paper. The statement is `Bressan.Chord.AllRadiusBandCorollary` in [Statement.lean](Bressan/Statement.lean). |
| `Bressan.Consequences.joint_accuracy` | There is $C>0$ such that, for all $\varepsilon>0$ and $0<\delta\leq1$ with $M=\log(1/(\varepsilon\delta))\geq4$, a single flow of cost at most $CM/\log M$ gives blue fraction within $\delta$ of one half in every disk of every radius $r\in[\varepsilon,1/2]$. This is Corollary 5 of the paper. [ConsequencesAccuracy.lean](Bressan/ConsequencesAccuracy.lean) |
| `Bressan.Consequences.exponent_accuracy` | For all $k\geq0$ and $\varepsilon>0$ with $L\geq4$, a single flow of cost at most $C(k+1)L/\log L$ gives blue fraction within $\varepsilon^k$ of one half in every disk of every radius $r\in[\varepsilon,1/2]$. This is the remark after Corollary 5 of the paper. [ConsequencesSuperpolynomial.lean](Bressan/ConsequencesSuperpolynomial.lean) |
| `Bressan.Consequences.superpolynomial_accuracy` | There is one family of flows $X^\varepsilon$ with $\mathrm{cost}(X^\varepsilon)/\log(1/\varepsilon)\to0$ as $\varepsilon\to0$ such that, for every integer $m\geq0$ and every sufficiently small $\varepsilon$, every disk of every radius $r\in[\varepsilon,1/2]$ has blue fraction within $\varepsilon^m$ of one half. This is not stated in the paper. [ConsequencesSuperpolynomial.lean](Bressan/ConsequencesSuperpolynomial.lean) |
| `Bressan.Consequences.parameter_price_lower` | For integers $B\geq1$ and $J\geq0$ with $\log(B^J)\geq e$, we have $\log(B^J)/\log\log(B^J)\leq B+J$. Theorem 1 of the paper bounds the cost of reaching stripes of period $B^{-J}$ by $C(B+J)$, so that bound cannot give a cost of smaller order than $L/\log L$. The statement concerns this bound only, not the cost of other flows. [ConsequencesParameterCost.lean](Bressan/ConsequencesParameterCost.lean) |

## Differences between the formal statements and the paper

- The paper's flows also preserve area at every time. Bressan's hypothesis then holds for every $\kappa'\in(0,1]$, so the formal statements need no compression constant.
- The propositions `Counterexample` and `LogLowerBound` use the fraction $1/(64\pi)$, which comes from the first version of the paper. The theorem `all_small_radii` gives the fraction $1/4$ and the bound $2/\sqrt L$. For another fixed fraction $\kappa<1/2$ the conclusion follows from that bound, but it is not stated as a separate declaration.
- The paper's Corollary 2 holds for every sufficiently small $\varepsilon$. The formal version makes this explicit as $r<1/4$ and $\log(1/r)\geq4$. The formal Corollary 5 assumes $M\geq4$ in place of "$M$ sufficiently large", and does not assume $\varepsilon<1/4$.
- The formal initial set is the open set $\{0<x_2<1/2\}$ modulo one, while the paper uses $\{0\leq x_2<1/2\}$. The two differ by a set of area zero, which an area-preserving map sends to a set of area zero.
- The formal velocity and trajectories are smooth for every real $t$. The flow equation and the area conditions are imposed for $0\leq t\leq1$.
- The paper chooses $B=J=n$ with $n$ the least multiple of four, at least eight, such that $n^{1-n}\leq\varepsilon$. The formal proof takes $n=4(\lceil L/\log L\rceil+2)$, which is `Bressan.SmallRadii.order`. Both choices give $n=O(L/\log L)$.
- The formal Theorem 1, `Bressan.Chord.FiniteBandConstruction`, bounds the area error by $\eta$ in place of "less than $\eta$". It describes the blue set at time one as the preimage of a subset of the torus.

## How the formal proof follows the paper

For $d=1/k$ with $k$ a positive integer, let $A_d$ be the set of points of the torus whose height modulo $d$ lies in $[0,d/2)$. Then $A_1$ is the lower half of the torus, and $A_d$ consists of horizontal stripes of period $d$. Fix $B\geq8$ divisible by four, $J\geq1$, and $h=B^{-J}$. Theorem 1 of the paper states that, for every $\eta>0$, there is a smooth divergence-free field whose time-one map carries $A_1$ to within area $\eta$ of $A_h$, at cost at most $C(B+J)$ for an absolute constant $C$. The formal proof has four parts.

1. The exact identity (Sections 2 and 3 of the paper). The paper composes rotations of squares by quarter turns, horizontal exchanges of strips and vertical translations of strips into a piecewise isometry $W$ of the torus with $W^{-1}(A_1)=A_h$. The theorem `Bressan.Bands.parallel_bands` in [Bands.lean](Bressan/Bands.lean) proves this identity up to a set of area zero. The step of Lemma 3 that removes the pairs of strip exchanges is `Bressan.Bands.all_exchanges` in [BandsSweep.lean](Bressan/BandsSweep.lean). The colors at each point off a fine grid are computed in `Bressan.Bands.exact_color` in [BandsExact.lean](Bressan/BandsExact.lean) and `Bressan.Bands.physical_color` in [BandsTorus.lean](Bressan/BandsTorus.lean). The theorem `Bressan.Bands.tileDiary_projection` in [BandsTileEndpoint.lean](Bressan/BandsTileEndpoint.lean) shows that the finite list of maps, each acting on a single square, rectangle or strip of the torus, composes to the same map up to a set of area zero.
2. Smooth rotations (Lemma 4 of the paper). For an integer $p\geq1$ let $H(z)=\frac12\|z\|_{2p}^2$ on the square $(-1,1)^2$. Every level set of $H$ below $1/2$ has the same period under the flow of $\nabla^\perp H$. After a cutoff, a fixed time of this flow therefore rotates the square by a quarter turn outside a set of small area, at a cost bounded independently of $p$ and of the cutoff. The file [RoundedFlow.lean](Bressan/RoundedFlow.lean) defines the flow and proves that each time map is a bijection (`Bressan.Smooth.flow_bijective`). The file [LiouvilleRotation.lean](Bressan/LiouvilleRotation.lean) proves that its Jacobian is one and that it preserves area. The file [SquareRealization.lean](Bressan/SquareRealization.lean) bounds the exceptional area and the integral of the gradient. An affine change of variables turns the square into a rectangle of sides $a$ and $b$. The file [AffineCost.lean](Bressan/AffineCost.lean) bounds the gradient after this change, and [AffineTiles.lean](Bressan/AffineTiles.lean) places the rectangle on the torus at cost at most $128\pi\max(a,b)^2$. The file [ShearFlow.lean](Bressan/ShearFlow.lean) smooths a vertical translation of a strip by $s$ at cost at most $2|s|$, outside a set of small area, and [EdgeShear.lean](Bressan/EdgeShear.lean) treats a strip that ends at the edge of the unit square.
3. Theorem 1 (Section 4 of the paper). The theorem `Bressan.Bands.Tile.implement_fitting` in [CalendarFitImplementation.lean](Bressan/CalendarFitImplementation.lean) realizes every map in the list by a smooth area-preserving flow, with one constant for all squares, rectangles and strips. The theorem `Bressan.Bands.tileDiary_price` in [BandsTileBudget.lean](Bressan/BandsTileBudget.lean) bounds the sum of their costs by a constant times $B+J$. The file [Concatenation.lean](Bressan/Concatenation.lean) joins smooth flows on consecutive time intervals. The theorem `Bressan.Chord.inverse_color_error` in [ChordMixing.lean](Bressan/ChordMixing.lean) shows that the reversed flow carries $A_1$ to $A_h$ up to the sum of the exceptional areas. The theorem `Bressan.Bands.finite_from_tiles` in [FromTiles.lean](Bressan/FromTiles.lean) combines these into Theorem 1.
4. Disks (Corollaries 2 and 5 of the paper). On every vertical segment the integral of $1_{A_h}-1/2$ is at most $h/4$ in absolute value (`Bressan.Chord.primitive_bounds` in [ChordPrimitive.lean](Bressan/ChordPrimitive.lean)). Integrating along vertical chords, every disk $K$ of radius $r$ satisfies $\bigl||K\cap A_h|-|K|/2\bigr|\leq hr/2$ (`Bressan.Chord.ideal_disk_discrepancy` in [ChordDisk.lean](Bressan/ChordDisk.lean)). An area error $\eta$ adds at most $\eta$ (`Bressan.Chord.realized_uniform_density` in [ChordMixing.lean](Bressan/ChordMixing.lean)). The file [SmallRadii.lean](Bressan/SmallRadii.lean) chooses the parameters. The theorem `Bressan.Chord.allRadius_of_finite` in [ChordCorollary.lean](Bressan/ChordCorollary.lean) gives Corollary 2, and [ChordConclusion.lean](Bressan/ChordConclusion.lean) chooses a sequence of radii. The file [Counterexample.lean](Bressan/Counterexample.lean) contains the four top-level theorems, and the two files of consequences prove Corollary 5 and the estimates that follow it.

## Results that are not formalized

- The companion paper *Mixing at bounded speed and separating nearby sets in the plane*. It bounds the maximum speed of the mixing flow and disproves Bressan's second conjecture by separating a planar set of area one from its translate by $\varepsilon$. [Paper](../proofs/separating-close-sets-in-the-plane.pdf) · [Review](../history/reviews/separating-close-sets-in-the-plane.md)
- The extension to Orlicz norms of the gradient slightly stronger than $L^1$. [Note](../proofs/stronger-gradient-norms.md)
- The first version of the paper. [PDF](../history/proofs/mixing-a-half-band-on-the-torus.pdf) The package still contains the files of an attempt to formalize it: those whose names begin with `Schedule`, `Pairs` or `Repair`, together with `Parameters.lean` and `Conclusion.lean`. The theorem `Bressan.Parameters.counterexample_of_finite_construction` derives `Counterexample` from the hypothesis `Bressan.Parameters.FiniteConstruction`, which asserts the finite-scale estimate of the six-page proof. No declaration in the package proves this hypothesis, so these files do not give a second proof. Some of them supply general lemmas that the four-page proof uses.

## Building and checking

The package pins Lean 4.32.0 and mathlib commit `81a5d257c8e410db227a6665ed08f64fea08e997`. The root file [Bressan.lean](Bressan.lean) imports every module, so `lake build` checks all 130 files in [Bressan/](Bressan/) together with [Solution.lean](Solution.lean). From this directory run

```sh
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

The last command prints the axioms of the five theorems `Bressan.counterexample`, `Bressan.no_logarithmic_lower_bound`, `Bressan.all_small_radii`, `Bressan.Consequences.joint_accuracy` and `Bressan.Consequences.superpolynomial_accuracy`. Each depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Checking the statements with comparator

The file [Challenge.lean](Challenge.lean) imports only Mathlib. It consists of a verbatim copy of [Statement.lean](Bressan/Statement.lean), which defines every object in the five theorems above, followed by the five statements with `sorry` in place of the proofs. The copy is verbatim because the comparator also compares the auxiliary lemmas that Lean generates while elaborating a definition, and their names depend on the preceding declarations of the file. The file [Solution.lean](Solution.lean) imports the library, which proves the five theorems under the same names. The [comparator](https://github.com/leanprover/comparator) builds both files, exports their environments with lean4export, and checks three things. Every definition used in the five statements is identical in the two environments. The proofs use no axioms other than `propext`, `Classical.choice` and `Quot.sound`. The Lean kernel and the independent nanoda kernel accept the proofs. A reader who trusts Mathlib and the comparator therefore needs to read only `Challenge.lean` to know what is proved. The configuration is [comparator.json](comparator.json).

To run the check, build [landrun](https://github.com/Zouuup/landrun) at commit `811cfff51ceaf3d9843708aa6d22e9b84ccac8b4`, [lean4export](https://github.com/leanprover/lean4export) at tag `v4.32.0`, [nanoda](https://github.com/ammkrn/nanoda_lib) at commit `68d5ca9db226849b41a6fff59d796ff19d0a8840` and the comparator at commit `575674928e239f5bc452aab72d1dd7b0f1326494`. With `landrun`, `lean4export` and `nanoda_bin` on the path, run `lake env path/to/comparator comparator.json` from this directory. It ends with `Your solution is okay!` when every check passes. The comparator README also recommends running it under `systemd-run` with Unix sockets disabled, which closes a known escape from the landrun sandbox; this matters only when the solution file may be adversarial.

## Continuous integration

Two GitHub Actions workflows run on every push to `main`, on a self-hosted Linux runner on one of the authors' computers, and the badges at the top of this file show the result of the latest run. The workflow [Lean build](../.github/workflows/lean.yml) downloads the Mathlib cache and builds the library and `Solution.lean`. It fails if any declaration uses `sorry`, if the library contains the word `sorry` or `admit` or declares an axiom, or if one of the five theorems depends on an axiom other than the three above. The workflow [Comparator](../.github/workflows/comparator.yml) builds the four tools at the versions above, keeps them for later runs, and runs the comparator on `comparator.json`, without `systemd-run`. Both workflows delete the compiled files of this package before building, so every run compiles the 130 files again; only the compiled Mathlib is kept between runs.

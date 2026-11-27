# Accuracy audit of the article *Bressan's mixing conjecture* (`site/` on `site/polish`)

Audited commit: `a1a97f6`. The corrections are in commit `da0feb9` ("Correct three inaccuracies found in an audit of the article"), pushed to `site/polish` and not merged.

Method: every claim on the page, in the captions and in the on-screen readouts was checked against its source. Local papers were read as text with `pdftotext` or from their LaTeX source. Bressan's 2006 prize note was downloaded from the link on the page. Metadata of cited papers that are not in the repository was checked against Crossref (by DOI) and the arXiv API; what the page attributes to those papers was checked against their abstracts, the Bianchini–Bonicatto preprint and the surveys of them in the local papers. All 34 Wikipedia links were resolved with the Wikipedia API. `node site/check.js` was run, along with its three `--break` modes. The page was then opened in headless Chrome (puppeteer-core), every figure was stepped through position by position with its counters recorded, screenshots were checked against the captions, and both light and dark mode were loaded. Disk fractions for Figure 2 were recomputed by quadrature.

Verdicts: **correct**, **corrected**, **removed**. Nothing was removed.

## Checks

### The conjecture (source: `references/bressan-2003.pdf` = arXiv:math/0302228)

| Item | Source | Verdict |
| --- | --- | --- |
| Statement: smooth field on the torus, nearly incompressible with constant κ′, constant depending only on κ and κ′, bound C\|log ε\| | Bressan, Conjecture 1, (2.2), (2.3) | correct |
| Mixing condition κ\|K\| ≤ \|K∩E\| ≤ (1−κ)\|K\| for every disk of radius ε, 0<κ<1/2 | Bressan §2 | correct |
| Quantifiers: 0<κ′≤1 (κ′≤1/κ′ forces κ′≤1), "for every measurable Ω and every t∈[0,1]" | Bressan (2.2) | correct |
| The range 0<ε<1/4 comes from Crippa–De Lellis's restatement | CDL Conjecture 6.1 | correct |
| Cost = ∫∫\|D_x b\|; Bressan specified no matrix norm and no range of ε; all norms on 2×2 matrices are equivalent | Bressan (2.3) | correct |
| Bressan's lower half is the closed set {0≤y≤1/2} | Bressan §2 | correct |
| "Nearly incompressible" is Bressan's term | Bressan §2 | correct |
| Time reversal −b(1−t,z): same cost, time-one map X₁⁻¹; Bressan's remark "Reversing time…" | Bressan §2 | correct |
| Lemma on sorting books: elementary transposition of adjacent black and white blocks at cost a+b; "well stirred up to scale ε" as more than κε and at most (1−κ)ε black in every segment, 0<κ<1; bound C_κ\|log ε\| | Bressan §1, (1.2), (1.3) | correct |
| Quotation "whether a continuous version of the above lemma can be true, for mixing vector fields on a compact manifold" | Bressan §2 | correct (verbatim) |
| Quotation "must be far from constant. Indeed, it should steer nearby points to quite different locations." | Bressan §2 | correct (verbatim) |
| Year 2003; *Rend. Sem. Mat. Univ. Padova* **110**: 97–102 | prize note, CDL ref. [7], HSSS ref. [4] | correct |

### The 2006 prize note (supervisor's item 1; source: https://sites.psu.edu/bressan/files/2023/07/prize1.pdf)

| Item | Source | Verdict |
| --- | --- | --- |
| Posted 20 February 2006; addendum of 15 January 2011 saying the problem had not been solved; it cites CDL | prize note | correct |
| Prize of US$500 "to the first person who provides a proof or a counterexample" | prize note | correct |
| Version: smooth divergence-free field, the left half {0≤x₁<1/2} and the right half {1/2≤x₁<1}, every open ball of radius ε contains at least 1/3 of its points from each, ε∈]0,1/4], any T>0 (equivalent to T=1, Remark 4), bound β\|ln ε\| | prize note | correct |
| Bressan's example (Remark 6): piecewise constant shears, alternately horizontal and vertical, each acting for one unit of time; a checkerboard of side 2⁻ⁿ at T=2n−1; total variation 2 or 4 at each time; after smoothing the cost is below 4(2n−1) < 8n | prize note | correct |
| **Sentence not in the papers:** "The same fields with the two coordinates exchanged contradict the version of 2006, which requires the fraction 1/3, because exchanging the coordinates preserves the divergence, the cost and the disks." | own verification | correct. With σ(x,y)=(y,x) and b̃(t,z)=σb(t,σz): div b̃ = tr(σ D b σ) = 0; the Frobenius norm and the integral over the torus are σ-invariant, so the cost is unchanged; σ maps A₁ onto the left half A and its complement onto A′, and maps disks of radius ε onto disks of radius ε, so the fraction of A in every disk tends to 1/2 and exceeds 1/3 for small ε; cost/\|ln ε\| → 0 contradicts any β>0. Open and closed balls have the same area. |

### Partial results

| Item | Source | Verdict |
| --- | --- | --- |
| CDL Theorem 6.2: p>1, constant depending on κ, κ′, p, ∫‖D_x b‖_{L^p} ≥ C\|log ε\| for 0<ε<1/4; proved in 2008 | `references/crippa-de-lellis.pdf` §6 | correct |
| CDL's method: logarithm of the distance between trajectories, maximal functions; the estimates do not cover Db∈L¹ | CDL §1–3; `turns-and-shears.tex` related work | correct |
| The mixing conjecture "can be considered as a quantitative version" of the compactness conjecture; statement of the compactness conjecture (‖b_k‖_∞+‖∇b_k‖_{L¹} bounded, C⁻¹≤det∇Φ_k≤C, strongly precompact in L¹_loc) | CDL Conjecture 1.2 and §1 | correct |
| YZ and ACM show the log rate cannot be improved with L^p norms (cited via [4]) | HSSS §1.2; arXiv abstracts 1407.4163, 1605.02090 | correct |
| Léger: a different proof for p>1 via a logarithmic Sobolev norm of the transported function | HSSS §1.3, §5.2; arXiv 1604.00907 abstract; `explicit-lower-bound.tex` §1 | correct |
| HSSS Corollary 1.2: the bound for divergence-free fields with the h¹ norm; Lᵖ ⊂ L log L ⊂ h¹ ⊂ L¹; proved in 2018 | `references/hadzic-seeger-smart-street.pdf` §1 | correct |
| HSSS Theorem 1.1 bounds the change of the Bianchini seminorm; Bianchini proposed it as a measure of mixing in a one-dimensional problem | HSSS §1.3 | correct |
| HSSS Section 6: the singular-integral estimate (47) fails for the L¹ norm; the example is a regularized vertical shear b=(0,±1) jumping across x₁=0 | HSSS §6 | correct |
| HSSS Theorem 7.1 and its cost convention: a rotation of a square of side 2r costs r², a quarter of its area; initial set (0,1/2)²; bound C⁻¹ log ε⁻¹ | HSSS §7 | correct |
| Cooperman Theorem 1: divergence-free fields that are a shear at each time, with the L¹ norm; 2023 | `references/cooperman-shears.pdf` | correct |
| Geometric versus functional mixing scale (negative Sobolev norm, e.g. H⁻¹) | Cooperman §1; BCJ §1.5; MMP abstract (mix-norm ~ H^{-1/2}); LTD (H⁻¹) | correct |
| Both logarithmic bounds (quarter turns, shears) are attained | `turns-and-shears.tex` related work; HSSS after Thm 7.1; Cooperman Thm 2 | correct |
| BCJ: asymptotic form for a fixed time-periodic divergence-free field in W^{1,p}, p>1; H⁻¹ norm ≥ exp(−C t ∫∫\|∇b\|) for t ≥ T(b, ρ_in); the same for the geometric mixing scale; no bound for fields depending on ε | `references/brue-colombo-johansson.pdf` Thm 1.5, (1.16), Remark 1.6 | correct |
| "a logarithmic lower bound is classical" for bounded gradients [16] | BCJ §1.5 | correct |
| Grönwall argument: Lip(X₁⁻¹) ≤ e^Λ, z₀=(0,1/4) at distance 1/4 from ∂A₁, so Λ ≥ log(1/(4ε)) | own verification | correct |
| Qualitative divergence: compactness, change of time, limit field in L¹_t BV_x, Bianchini–Bonicatto renormalization gives pq=0, mixing gives p,q>0; no rate | `history/proofs/qualitative-cost.tex` | **corrected** (see Correction 1) |
| Bianchini–Bonicatto: renormalization for nearly incompressible BV fields | preprint SISSA 15/2017 (abstract) | correct |
| Table of bounds (all seven rows and the caption) | sources above | correct |

### Construction (sources: `proofs/sweeping-parallel-bands.tex` §§1–4, Lemmas 3–4, Corollaries 2 and 5; `proofs/turns-and-shears.tex` Prop. 2)

| Item | Source | Verdict |
| --- | --- | --- |
| Theorem 1 (B≥8 a multiple of four, J≥1, h=B⁻ᴶ, cost ≤ C(B+J), \|X₁(A₁)△A_h\|<η) | paper Thm 1 | correct |
| Corollary 2, its proof (n least multiple of four, n≥8, n^{1−n}≤ε, η=h², bound h/(2πε)+h²/(πε²) ≤ 1/n, (n−5)log(n−4)<L) | paper Cor 2 | correct |
| Why it contradicts the conjecture (κ′=1, every κ<1/2); for B=J=n the cost is ≤2Cn and log(1/h)=n log n | paper §1 | correct |
| Numbering of Theorem 1, Corollary 2, Lemmas 3 and 4, identities (1) and (2) | paper (shared theorem counter; two numbered equations) | correct |
| Stripes A_d; vertical segments differ by ≤ d/2; disk bound d/(2πε); κ-mixed when d ≤ (1−2κ)πε; Figure 3's bound 1/(8π) for d=1/64, ε=1/16 | paper Cor 2 proof; own computation | correct |
| Columns I=[e−ℓ,e), R_I=[e−ℓ/2,e), Δ=Bℓ/2, Q_I clockwise in squares of A_{Bℓ} and counterclockwise otherwise, F_I = T_{R_I}(Δ)∘Q_I, identity (1) | paper §2 | correct |
| Forward refinement: translation by half a period, then the quarter turn that moves the half to the bottom; widths 1/B,…,h | paper §1.1 and Fig. 2 | correct |
| Cost at one width: 2/ℓ jumps of size Δ, total variation B; BJ in total; ℓ⁻² quarter turns at cost O(ℓ²) each | paper §1.1, §2 | correct |
| τ=h/4; shear S_t translates {x>t} upward by Bτ, label t=(k+½)τ; Q_I label t₁=e+ℓ/4; E_I exchanges R_I and P_I=[e+ℓ,e+3ℓ/2) at t₁ (just after Q_I) and t₂=e+3ℓ/4, for e≤1−2ℓ; T_{R_I}(Δ) at t₁ for the last two columns | paper §3 | correct |
| Order of composition (increasing labels, ties in order of introduction) | paper §3; `construction.js` `eventsW` | correct |
| 1/τ shears translate by B in total and cost 2B; Bτ=(B/4)h preserves A_h | paper §3, §4 | correct |
| (t₂−t₁)/τ shears between t₁ and t₂; they fix R_I and translate P_I by B(t₂−t₁)=Δ; the second exchange returns the content; the net effect is T_{R_I}(Δ)T_{P_I}(−Δ); these shears cost 2Δ | paper Lemma 3 Steps 1–2 | correct |
| Finer maps with labels between t₁ and t₂ lie in [e,e+ℓ] and commute with E_I | paper Lemma 3 Step 1 | correct |
| Lemma 3: W = F_{ℓ_J}∘…∘F_{ℓ₁}∘V, V a translation of each vertical line by a multiple of h; identity (2) W⁻¹(A₁)=A_h | paper Lemma 3, (2) | correct |
| W has 468 maps: 256 shears, 72 Q_I, 136 exchanges, 4 translations | own count; `check.js` | correct |
| Lemma 4 statement; H=½‖z‖²_{2p}, G={H<½}, ∇^⊥H counterclockwise, \|{H<λ}\|=2λ\|G\|, period 2\|G\|; χ with total variation 2 equal to 1 on [α,β]; the factor ¼max(s₁,s₂)² | paper Lemma 4 | correct |
| Exchange as half turns: 2ℓ×ℓ rectangle, then the two end pieces and the ℓ×ℓ square between them | paper proof of Thm 1 | correct |
| Smooth realization, error < η, time reversal | paper proof of Thm 1 | correct |
| Translations of the last two columns cost 2Bℓ per width and ≤ 2/(1−1/B) in total; turns and exchanges O(J); total C(B+J) | paper proof of Thm 1 | correct |
| W⁻¹ agrees a.e. with a composition of turns and vertical shears of cost ≤ 2B+15J+3 (quarter turns 1 per width, exchanges 7ℓ² per row, <14 per width, translations <3) | `turns-and-shears.tex` Prop. 2 | correct |

### Optimal rate and lower bounds

| Item | Source | Verdict |
| --- | --- | --- |
| Theorem (explicit lower bound): 0<ε<1/4, smooth divergence-free b, X₁(A₁) ¼-mixed; cost ≥ 10⁻⁷(log*(1/ε))^{1/48} − 1 and ≥ 10⁻¹²(log*(1/ε))^{1/48} | `explicit-lower-bound.tex` Thm 1 | correct |
| log* in base 2 as the number of applications of log₂ to reach ≤ 1 (equivalent to the paper's tower definition); log*(1/ε) ≤ 5 for ε ≥ 2⁻⁶⁵⁵³⁶ | `explicit-lower-bound.tex` §1, §1.2 | correct |
| Lead: "at least a quarter of each fluid", a power of the iterated logarithm | same | correct |
| Turns and vertical shears: turn cost (longer side)², shear cost = total variation of g; Theorem 1 with 0<ε<(κ/16)²: cost ≥ κL/(32(6+log(1+32L))) − 1 | `turns-and-shears.tex` §1, Thm 1 | correct |
| Description of the proof (log-distance of pairs as in CDL, turns change distance only when they move exactly one point, vertical motion between turns, maximal function of shear variations) | `turns-and-shears.tex` §1.3 | correct |
| Quarter turns alone and shears alone need order L; whether L/log L is optimal for smooth flows is open | `turns-and-shears.tex` abstract, related work | correct |

### Formalization (sources: `lean/README.md`, `lean/comparator.json`, `lean/Challenge.lean`)

| Item | Source | Verdict |
| --- | --- | --- |
| Theorem 1 and Corollary 2 proved in Lean 4 with Mathlib, with the lower bound for turns and vertical shears | README intro; comparator theorem list | correct |
| Torus represented by the plane with ℤ²-periodic velocity fields; Jacobian one for 0≤t≤1 | README "The formal statements" | correct |
| Formal Corollary 2: every ε with log(1/ε) ≥ 4 (this implies r<1/4), deviation ≤ 2/√L | README `all_small_radii` | correct |
| Statements on turns and shears formulated on (ℝ/ℤ)² | README "In Bressan.Turns" | correct |
| A file importing only Mathlib states the theorems; comparator checks the statements and the axioms propext, Classical.choice, Quot.sound | README comparator section; `comparator.json` `permitted_axioms` | correct |
| The README lists every difference from the papers | README "Differences…" | correct |
| The explicit iterated-logarithm bound is not formalized | `comparator.json` (not among the 17 theorems); README | correct |

### Infobox, lead, captions and readouts

| Item | Source | Verdict |
| --- | --- | --- |
| Infobox facts (field, Bressan 2003, Bou-Rabee and Cooperman 2026, Lean 4, open problem) | sources above | correct |
| Infobox image: image of A_h under the maps with labels ≤ 5/16, which is the image of A₁ at an intermediate time; to the right of x=5/16 it is A_{1/64} except in P_I=[3/8,7/16) of the column [1/8,1/4) | own derivation; paper Fig. 1 | correct |
| Figure 1: six sine shears of time 1/6, first vertical, displacement ≤ 0.22; area 0.500; cost 4·0.22 per shear, 5.28 in total | `explainer.js`; browser | correct |
| Figure 2: sets (stripes of height 1/16 = period 1/8, height 1/128 = period 1/64), grid of mesh 1/256 | `explainer.js` | correct |
| Figure 2: readout of the largest κ | exact quadrature | **corrected** (Correction 2) |
| Figure 4: six applications of the baker's map; each halves the period; stretch, compress, cut and stack | `explainer.js`; browser | correct |
| Figures 5–7: states A₁ → A_{1/8} → A_{1/64}; readouts (translated by 1/2 and 1/16); profile "16 jumps of size 1/2, total variation 8" and "128 jumps of size 1/16, total variation 8"; shear cost 16, turn cost 2·C; arrows of Q_I⁻¹ counterclockwise in squares of A_{Bℓ} | browser, scenes.js, construction.js | correct |
| Figure 8: 27 maps, 16 shears between t₁ and t₂, circles lifted by 16·Bτ = 1/2 = Δ, squares not lifted, 2Δ = 1, costs 1.5 and 1.875·C | browser | correct |
| Figure 9: 45 maps with labels in (e,t₂], 12 finer maps between t₁ and t₂ in the gap, triangle in R of [21/128,11/64), "1 + 6 × 1/8 = 1.75" | browser; own count | correct |
| Figure 10: 468 maps then their inverses; W(A_{1/64})=A₁ and back; shears and translations 18.25 = 2B+2B(h+1/B); turns 26.06·C | browser; own computation | correct |
| Figure 11: p=4 default, α=1/50, β=81/200, shading {H<α}∪{H>β}, dotted ∂G, counterclockwise quarter turn; period 7.8277 = 2\|G\| (matches 8Γ(9/8)²/Γ(5/4)) | browser; paper Fig. 4 | correct |
| Figure 12: BJ = n², one family 2B+2B(h+…+1/B), log(1/h)=n log n, turns n+14(n−2Σℓ_j) | `explainer.js`; own computation | correct |
| Notes on exactness and on what `check.js` verifies; the comparison program `proofs/figures/construction.py` draws the paper's figures | `site/README.md`, `proofs/figures/README.md` | correct |
| External link: film by William Cooperman | `git log` (commit "Add video" by Bill Cooperman) | correct |

### References (supervisor's item 2: metadata via Crossref/arXiv)

| Ref. | Item | Verdict |
| --- | --- | --- |
| [1] | Bressan 2003, Rend. Sem. Mat. Univ. Padova 110: 97–102, arXiv:math/0302228 | correct |
| [2] | Bressan, 20 Feb 2006, title, addendum of 15 Jan 2011, link resolves | correct |
| [3] | Crippa, De Lellis 2008, J. Reine Angew. Math. 616: 15–46, doi:10.1515/CRELLE.2008.016 | correct |
| [4] | Hadžić, Seeger, Smart, Street 2018, AIHP C 35(4): 921–943, doi:10.1016/j.anihpc.2017.09.001 | correct |
| [5] | Cooperman 2023, SIAM J. Math. Anal. 55(6): 7513–7528, doi:10.1137/22M1513861 | correct |
| [6]–[9] | Titles match the manuscripts and the citations in the papers; links resolve | correct |
| [10] | Mathew, Mezić, Petzold 2005, Physica D 211(1–2): 23–46, doi:10.1016/j.physd.2005.07.017 | correct |
| [11] | Lin, Thiffeault, Doering 2011, J. Fluid Mech. 675: 465–476, doi:10.1017/S0022112011000292 | correct |
| [12] | Yao, Zlatoš 2017, JEMS 19(7): 1911–1948, doi:10.4171/JEMS/709 | correct |
| [13] | Alberti, Crippa, Mazzucato 2019, JAMS 32(2): 445–490, doi:10.1090/jams/913 (online 2018, issue 2019) | correct |
| [14] | Léger 2018, M3AS 28(5): 829–849, doi:10.1142/S0218202518500215 | correct |
| [15] | Bianchini 2006, Banach Center Publ. 74, pp. 13–31, doi:10.4064/bc74-0-1 | correct |
| [16] | Brué, Colombo, Johansson 2025, arXiv:2510.02921 | correct |
| [17] | Bianchini, Bonicatto 2020, Invent. Math. 220(1): 255–393, doi:10.1007/s00222-019-00928-8 | correct |
| [18] | Lean formalization, README link | correct |
| Repository links | All 14 linked repository files exist on `main` and on `site/polish`, as does the folder of the film | correct |

### Wikipedia links (supervisor's item 3)

All 34 links resolve to existing articles, none through a redirect, and each matches its term: Fluid dynamics, Partial differential equation, Incompressible flow, Alberto Bressan, Torus, Camillo De Lellis, Ordinary differential equation, Flow (mathematics), Solenoidal vector field, Total variation, Convolution, Lp space, Sobolev space, Indicator function, Baker's map, Grönwall's inequality, Lipschitz continuity, Hardy–Littlewood maximal function, Hardy space, Singular integral, Symmetric difference, Piecewise isometry (defined there as finitely many Euclidean isometries acting on pieces), Hamiltonian vector field, Homogeneous function, Coarea formula, Bounded variation, Iterated logarithm, Proof assistant, Lean (proof assistant), Mixing (mathematics), Chaotic mixing, Advection, Measure-preserving dynamical system: **correct**. Matrix norm (for "Frobenius norm"): **corrected** to land on its section "Frobenius norm", which is where Wikipedia's own "Frobenius norm" redirect goes (Correction 3). The Hardy space article has no section on the local space h¹; it is still the right article.

### About this page (supervisor's item 4)

The note, including "a Claude Fable 5.2 agent edited the text", is unchanged.

### Animations

| Item | Verdict |
| --- | --- |
| `node site/check.js`: all 22 checks pass, including the cell-by-cell comparison with `proofs/figures/construction.py` | correct |
| `--break=turn`, `--break=exchange`, `--break=labels`: 5, 9 and 9 checks fail and the exit status is 1, as `site/README.md` states | correct |
| Headless Chrome, light and dark: the in-browser check of identity (2) passes (468 maps, 262,144 cells); no console errors or warnings, no failed requests, no KaTeX errors, no unrendered `$` | correct |
| Every figure stepped through at every position (Figure 10 at 13 positions), with screenshots at each state and mid-motion; turn directions, translations, markers, the line {x=t} and the diagrams agree with the captions and the paper | correct |
| Figure 2 readout at 375 px width after the correction: no horizontal scroll | correct |

## Corrections

### 1. Section 6, *Optimal rate*: the compactness argument

The paragraph is about nearly incompressible flows. In `history/proofs/qualitative-cost.tex` the objects that converge weakly and solve the continuity equation are the densities p_n, q_n of the two fluids, that is, of the transported area. These equal the indicator functions only when the flow preserves area. For a nearly incompressible flow the indicator function of X_t(A₁) solves the transport equation, whose weak limit is not controlled.

Old:
> …a subsequence of the velocity fields would converge to a field of bounded variation in space, and the indicator functions of the two fluids would converge weakly to two densities transported by the limit field.

New:
> …a subsequence of the velocity fields would converge to a field of bounded variation in space, and the densities of the two fluids would converge weakly to two densities transported by the limit field.

### 2. Figure 2: readout "E is κ-mixed at scale ε"

The readout takes κ from the range of fractions over a 48×48 grid of centers, with fractions counted on a 256×256 pixel grid. That grid misses the extreme disks, so in three of the six stripe cases the displayed κ is larger than the exact one, for which the set is not mixed. Exact values were computed by quadrature on vertical chords:

| Set, ε | Displayed | Exact largest κ |
| --- | --- | --- |
| period 1/8, ε=1/8 | 0.460 | 0.4593 |
| period 1/8, ε=1/16 | 0.392 | 0.3910 |
| period 1/64, ε=1/32 | 0.487 | 0.4852 |
| period 1/64, ε=1/8 and 1/16 | 0.498, 0.494 | 0.4981, 0.4947 |

The cases "for no κ > 0" (the lower half; period 1/8 with ε=1/32; the final set of Figure 1 at all three radii) are exact. For Figure 1's set, disks lying entirely inside or outside it were confirmed with 600×600 sampling.

Old (`site/explainer.js`): `'for κ ≤ ' + fmt(kappa, 3)`, displayed for example as "for κ ≤ 0.392".

New: `'for κ up to about ' + fmt(kappa, 3)`, displayed as "for κ up to about 0.392".

### 3. Link on "Frobenius norm" (Section 1)

Old: `https://en.wikipedia.org/wiki/Matrix_norm`

New: `https://en.wikipedia.org/wiki/Matrix_norm#Frobenius_norm`

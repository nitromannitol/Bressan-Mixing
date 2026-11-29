# Writing lessons from the drafts of *Stationary harmonic functions on lattices are constant*

Sources: `archive/`, the `paper/v4`–`v7` history in the Lean repository (compiled to count pages), and Ahmed's recorded feedback.

## 1. Versions

| Version | Date | Title | Pages | Abstract (words) | Structure |
|---|---|---|---|---|---|
| v1 | 21 Nov | *…fields on periodic graphs…* | 10 | none | One proof in seven "Step" subsections ("a polynomial mask") |
| v2 | 21 Nov | final title | 8 | 109 | Literature first; one section per tool |
| v3 | 21 Nov | same | 7 | 112 | New proof by large-scale analyticity and Remez |
| v4, first | 23 Nov | same | 11 | 115 | Conductance theorems added; estimate is Prop. 4.1; four remarks |
| v4, restructured | 23 Nov | same | 15 | 172 | Longest abstract |
| v4 `60593f4` | 24 Nov | same | 14 | 162 | Estimate is Thm 1.2; outline is a list |
| v4 `add4716` | 25 Nov | same | 14 | 84 | Opens with definitions; remarks moved to the Lean README; Formalization and AI subsections |
| v4 `019a087` | 25 Nov | same | 15 | 88 | Outline is prose that starts from polynomials |
| v7 `ce14cff` | 27 Nov | same | 16 | 81 | New planar §5.1 and figures |
| Final | 29 Nov | same | 17 | 86 | Introduction on pp. 1–4; Thm 1.2 on p. 1 |

New results made the paper longer, but the proof of the main theorem shrank from 8 pages (v1) to about 2, plus a one-page appendix.

## 2. Lessons

1. **The abstract opens with "We prove that" and the result, defining terms inside the sentence. No names, years or moment conditions.** Before: "Bounded harmonic functions are constant, and so are stationary ones whose positive part has finite mean. Without moment assumptions, Buhovsky, Logunov…" After: "We prove that a random harmonic function on $\mathbb Z^d$ whose law is invariant under translations is constant."

2. **The abstract states the mechanism as an estimate, not as a method.** Before (v3): "After multiplication by a polynomial that vanishes where it is large, such a function is close to a polynomial of low degree…" After: "a harmonic function that crosses the interval $(-1,1)$ along a positive fraction of the edges of a box is exponentially large on a positive fraction of a larger box."

3. **State the estimate for the natural object, already normalized, and let the deduction do the normalizing.** Before (Prop. 4.1): "Let $u$ satisfy $Su=0$, and suppose that, for some $t$, $a>0$ and $j$, …the pairs $\{x,x+e_j\}\subset Q_q$…" After: "let $u$ be harmonic, and suppose that …the edges $\{x,y\}\subset Q_{\rho N}$ satisfy (1.1)". The deduction says "By stationarity and a normalization, we may assume…".

4. **Prove the specific case first. The general case gets its own subsection, and its proof says only what changes.** Before (v1): "Theorem 1.1 is the simplest case of a statement about periodic graphs." After: "Both theorems extend to periodic networks." §4: "We repeat the proof of Theorem 1.2 for $u_i$, with $S$ in place of $\Delta$…"

5. **Open with the definitions, the question and what was known, and leave the question open-ended.** Before: "A harmonic function on $\mathbb Z^d$ takes, at each site, the average… By Liouville's theorem…" After: "Let $d\geq1$ and let $e_1,\dots,e_d$ be the standard basis vectors…" and "It was unclear whether the same holds on nonplanar graphs."

6. **Weaker earlier results get one sentence, after the deduction.** Before (v1, after Thm 1.1): "…if it can be written as $v-u$ with $u\geq0$ and $\sup_x\mathbb E v(x)^+<\infty$." After: "If $\mathbb E|h(0)|<\infty$, then Theorem 1.1 follows from an exercise on conditional expectations…"

7. **After a theorem, set it against the closest result, hypothesis against hypothesis and conclusion against conclusion. Cut defensive remarks.** Before: "The sign change in (1.1) cannot be replaced by a large gradient: the harmonic function $2x_1$…" After: "Theorem 1.2 differs from this lower bound in both its hypothesis and its conclusion. It assumes…, rather than…"

8. **Describe cited work only as far as the paper needs it.** Before (v1): "Weiss showed that every free measure-preserving action of $\mathbb C$ … carries a measurable function…" After: "In the continuum, there are nonconstant stationary harmonic functions on $\mathbb R^2$ [Weiss, …]."

9. **Write numbers rather than new letters, and coin no names.** Before: "if $c+1/c=6$, then $c^{x_3}(-1)^{x_1}\mathbf 1\{x_1=x_2\}$", "an $a$-crossing of $f$", "We call a site $x\in Q_N$ good". After: "$(3+2\sqrt2)^{x_3}(-1)^{x_1}\mathbf 1\{x_1=x_2\}$" and "every edge where (1.1) holds".

10. **The outline is prose, not a list. It starts from an elementary claim about the paper's own theorem, followed by "Indeed".** Before: "The main difficulty is that a stationary harmonic function need not have any moments… Its proof has three steps." After: "The proof of Theorem 1.2 starts with an observation: its hypothesis cannot be satisfied by a polynomial of degree less than a small multiple of $pN$. Indeed,…" (Ahmed: "so much better written".)

11. **In the outline, display what a cited tool gives and credit it, then name the main new step. Secondary results get two sentences.** Before: "As in the proof of [BCG, Lemma A.2], we approximate $u$…", then two paragraphs on correctors. After: "we first use large-scale analyticity, introduced by [AKS]… [display]", "The main new step, needed for the proof of Theorem 1.1, is…", "…outlined at the beginning of each part of Section 5."

12. **Section titles and openings name the result, not the devices.** Before (title "Products with polynomials and harmonic extension"): "We now extend Lemma 2.1 to products of harmonic functions with polynomials." After (title "Large-scale analyticity for polyharmonic functions"): "We extend large-scale analyticity for harmonic functions, Lemma A.1, to polyharmonic functions, that is,…"

13. **Cite standard tools without proof, and never describe how they are proved. Credits come after the proof.** Before (followed by a proof by induction): "We first apply the discrete Remez inequality one coordinate at a time, following the proof of [BCG, Prop. A.3]." After: "We use the discrete Remez inequality for polynomials of several variables; see, for example, the proof of [BCG, Proposition A.3]." The credit after the proof: "…as Carne did…"

14. **Look for one scalar object, and give each standard fact one clause.** Before: "We take the inner product of this polynomial with a unit vector… taking the supremum over unit vectors" and "the spectrum of $I+s\Delta$ on $\ell^2(\mathbb Z^d)$ lies in $[-1,1]$, since the Fourier multiplier…" After: "define $\varphi\colon\mathbb R\to\mathbb R$ by $\varphi(s):=\|\mathcal T_{|n|}(I+s\Delta)v\|^2$…" and "…is a contraction of $\ell^2(\mathbb Z^d)$"

15. **Write no setup paragraph. State each condition where it is used, make thresholds explicit, and open each step with its claim.** Before: "Put $\delta:=p/16$ and $B:=\max\{2,(C_d/(\delta\rho))^d\}$… Choose $\gamma$… so small that…" and "Let $N$ be sufficiently large". After: "$k:=\lfloor\gamma m\rfloor$ for a small constant $\gamma$… selected below", "Selecting $\gamma$ small enough gives $dk\leq m$", "Step 1: We prove that…", "Step 2: We conclude."

16. **Extensions leave the paper and are listed as bullets under Formalization.** Before: "It verifies every numbered statement, including the remarks, whose proofs are only sketched here." After: "It verifies every theorem, corollary and lemma of this paper. It also proves the following extensions…:"

17. **The AI statement tells the story in order, uses honest adjectives and skips the bookkeeping.** Before: "developed in November 2026 in collaboration with GPT-6.2 Astra, GPT-6.2 Sol and Gemini 4… The Gemini agents did not check proofs." After: "…without success since 2019…", "a shorter but less transparent proof", "The exposition was written by the author; Claude assisted with typesetting and with wording."

18. **A figure is only for a hard geometric step. It may show what a lemma rules out.** Before: v1's "The boxes $Q_N\subset Q_{2N}$ and the window $x+Q_{mR}$…". The 25 Nov figure for Thm 1.2 was cut, because that proof is algebra and counting. After: all five figures are in §5: "Figure 1 (left) shows what the lemma rules out. The function $\sin x\sinh y$ is harmonic but not stationary."

## 3. Skeleton of the final introduction

1. **Definitions:** "Let $d\geq1$ and let $e_1,\dots,e_d$ be the standard basis vectors of $\mathbb Z^d$."
2. **The question and what was known:** "In their work on the divisible sandpile, [LMPU] asked when…". This part ends with "It was unclear whether…".
3. **§1.1, the main results:** "Our main result answers this question for $\mathbb Z^d$ in every dimension." Theorem 1.1 follows. Then one sentence gives the estimate in words: "We deduce Theorem 1.1 from a deterministic estimate: …". Theorem 1.2 comes next, still on p. 1, and then a five-line "Proof of Theorem 1.1, assuming Theorem 1.2".
4. **Discussion, which never paraphrases the theorems:** "The proof uses stationarity only through…", "If $\mathbb E|h(0)|<\infty$…", "The closest result to Theorem 1.2 is…", "The Liouville theorem of [BLMS] fails…".
5. **§1.2 and §1.3, the extensions:** "Both theorems extend to periodic networks." and "For uniformly elliptic conductances, the answer depends on the dimension." One sentence bridges Theorems 1.5 and 1.6: "In dimensions three and higher, Theorem 1.5(a) fails…".
6. **§1.4, the outline,** in four paragraphs (381 words, down from 809 on 25 Nov):
   - the polynomial fact: "The proof of Theorem 1.2 starts with an observation: …";
   - the displayed cited tool: "To pass from polynomials to harmonic functions, we first use…";
   - the new step, in the active voice, section by section: "The main new step, needed for the proof of Theorem 1.1, is…";
   - the other theorems: "Theorem 1.3 follows from the same argument…".
7. **Closing subsections:**
   - Notation: "We write $|x|$, $|x|_1$ and $|x|_\infty$…"
   - Formalization: "A Lean 4 formalization of this paper is maintained at"
   - Use of artificial intelligence: "The author has worked on this problem without success since 2019…"
   - Acknowledgments: "Thank you to…"

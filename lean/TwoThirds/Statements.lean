import Superexponential.Statement
import Superexponential.Torus
import Superexponential.Appendix

/-!
# *Mixing at cost (log 1/ε)^(2/3+o(1))*: the statements

This file states the numbered results of the paper `proofs/two-thirds-upper-bound.tex` as
propositions, one `def …_statement : Prop` per result. The proofs are in other files of the library
`TwoThirds`; this file does not change once the statements are frozen.

| Paper | Statement |
|---|---|
| Theorem 1.2 | `theorem_1_2_statement` |
| Proposition 1.3 | `proposition_1_3_statement` |
| Lemma 2.1 | `lemma_2_1_statement` |
| Lemma 2.2 (a), (b) | `lemma_2_2_a_statement`, `lemma_2_2_b_statement` |
| Lemma 2.3 | `lemma_2_3_statement` |
| Lemma 2.4 | `lemma_2_4_statement` |
| (a)_t and (b)_t | `property_ab_statement` |
| Identity (3.9) | `identity_3_9_tree_statement` (and `step_1_arithmetic`, the arithmetic of Step 1 only) |
| Lemma 3.1 | `lemma_3_1_statement` |
| Lemma 3.2 | `lemma_3_2_statement` |
| The cost bound of Section 4 | `section_4_statement` |
| Lemma A.1 | `lemma_A_1_statement` |

## Conventions

* The torus is `Superexponential.TwoTorus = UnitAddCircle × UnitAddCircle` with its Haar measure of
  total mass one. `rep u ∈ [0, 1)` is the representative of a point `u` of the circle, and
  `pt a b` is the image of `(a, b) ∈ ℝ²`. A column is `Superexponential.column α β`, the image of
  `[α, β] × ℝ`, and `rect x y w h` is the image of the open rectangle `(x, x + w) × (y, y + h)`.
  The rows `A_h` are `Superexponential.stripes h`.
* "A sequence carries `X` to `Y` on `E`" is `AgreeOn (compose ms '' X) Y E`: the symmetric difference
  meets `E` in a null set. A sequence of moves is a list, made from its first element to its last.
* A point is to the left of a column `[α, β]` if `0 < rep x₁ < α`, and to its right if
  `β < rep x₁`. The line `x₁ = 0` is excluded on the left, since the paper's columns
  `([β, 1] × ℝ) mod ℤ²` contain it.
* The moves of Section 2: `Move.shift α β s` moves the column `[α, β]` down by `s` at cost `2|s|`;
  `Move.half x y w h` rotates `rect x y w h` by half a turn about its center at cost
  `max(w, h)²`; `Move.slide x y W h a cw` is the slide of `rect x y W h` by `a`, clockwise if `cw`
  and counterclockwise (the inverse) otherwise, at cost `aW + h²`. The slide moves each point along
  the boundary of the level rectangle `R_c` of the function `ψ` of Appendix A, at speed `a` on its
  horizontal sides and `h` on its vertical sides, for time one (`slideLocal`).
* Section 3 fixes a power of two `m = 2^k` and `J ≥ 1`; the numbers `K, V, Λ, Q, H_t, ρ_t, w_t,
  e_t, τ` are `Par.K k` etc. The phrase "`m` large" is `k₀ ≤ k` for some `k₀`, and `O(·)` is a
  constant `C` chosen before all parameters.
* An input (Section 3.1) is a list of segments, ordered from left to right. In the paper the moves
  of `refine_t(𝒮)` depend on the current set (the exponents `σ_k` of (3.2), the rows exchanged in
  Lemma 3.1 and in Section 3.4): the statements therefore choose the sequence after the set.
* The sequences `refine_{t+Q}` inside Lemma 3.1 are calls to an arbitrary family `R` of sequences
  with the properties (a)_{t+Q} and (b)_{t+Q} (`IsRefine`); a program (`Step`) is a list of moves
  and calls, and `run R ss X` is the sequence of moves it makes on the set `X`.
* In Lemma 3.2 a vertical exchange across `Y` at offset `θ` is, as in the paragraph before the
  lemma, a move of the part of the torus to the right of `Y` down by `θ`, then moves, then a move
  of that part down by `H - θ`; the finishes of parts of `Y` are replaced by these shifts, which
  have the same effect outside `Y` (`VStep`).
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus Plane stripes column project)

/-! ## Points, rectangles and agreement -/

/-- The representative in `[0, 1)` of a point of the circle. -/
def rep (u : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 u : ℝ)

/-- The point of the torus with coordinates `(a, b)`. -/
def pt (a b : ℝ) : TwoTorus := ((a : UnitAddCircle), (b : UnitAddCircle))

/-- The image in the torus of the open rectangle `(x, x + w) × (y, y + h)`. -/
def rect (x y w h : ℝ) : Set TwoTorus :=
  (fun p : ℝ × ℝ => pt p.1 p.2) '' (Ioo x (x + w) ×ˢ Ioo y (y + h))

/-- The image in the torus of the closed rectangle `[x, x + w] × [y, y + h]`. -/
def closedRect (x y w h : ℝ) : Set TwoTorus :=
  (fun p : ℝ × ℝ => pt p.1 p.2) '' (Icc x (x + w) ×ˢ Icc y (y + h))

/-- The point `z` moved down by `s`. -/
def down (s : ℝ) (z : TwoTorus) : TwoTorus := (z.1, z.2 - (s : UnitAddCircle))

/-- The point `z` moved up by `s`. -/
def up (s : ℝ) (z : TwoTorus) : TwoTorus := (z.1, z.2 + (s : UnitAddCircle))

/-- `X` agrees with `Y` on `E` up to a set of measure zero. -/
def AgreeOn (X Y E : Set TwoTorus) : Prop := volume ((X ∆ Y) ∩ E) = 0

/-! ## The moves of Section 2 -/

open scoped Classical in
/-- The slide of the rectangle `(0, W) × (0, h)` by `a` in local coordinates, clockwise if `cw`
and counterclockwise otherwise. The point `(u, v)` lies on the boundary of the rectangle
`R_c = [ac/h, W - ac/h] × [c, h - c]` with `c = min(v, h - v, hu/a, h(W - u)/a)`. It moves along
this boundary at speed `a` on the horizontal sides and `h` on the vertical sides for time one.
The time `σ` is measured clockwise from the lower right corner of `R_c`, and `P` is the time of a
full turn. -/
def slideLocal (W h a : ℝ) (cw : Bool) (u v : ℝ) : ℝ × ℝ :=
  let c := min (min v (h - v)) (min (h * u / a) (h * (W - u) / a))
  let L := a * c / h
  let R := W - a * c / h
  let B := c
  let T := h - c
  let th := (R - L) / a
  let tv := (T - B) / h
  let P := 2 * th + 2 * tv
  let s : ℝ :=
    if c = v then (R - u) / a
    else if c = h * u / a then th + (v - B) / h
    else if c = h - v then th + tv + (u - L) / a
    else 2 * th + tv + (T - v) / h
  let s' := if cw then s + 1 else s - 1
  let σ := if P = 0 then 0 else Int.fract (s' / P) * P
  if σ < th then (R - a * σ, B)
  else if σ < th + tv then (L, B + h * (σ - th))
  else if σ < 2 * th + tv then (L + a * (σ - th - tv), T)
  else (R, T - h * (σ - 2 * th - tv))

/-- The moves of Section 2: `shift α β s` moves the column `[α, β]` down by `s`; `half x y w h`
rotates `rect x y w h` by half a turn about its center; `slide x y W h a cw` is the slide of
`rect x y W h` by `a`, clockwise if `cw`, counterclockwise (the inverse slide) otherwise. -/
inductive Move
  | shift (α β s : ℝ)
  | half (x y w h : ℝ)
  | slide (x y W h a : ℝ) (cw : Bool)

/-- A column has width at most one; a rectangle has sides in `(0, 1]`; a slide has `0 < a ≤ h`. -/
def Move.Valid : Move → Prop
  | .shift α β _ => α ≤ β ∧ β ≤ α + 1
  | .half _ _ w h => 0 < w ∧ w ≤ 1 ∧ 0 < h ∧ h ≤ 1
  | .slide _ _ W h a _ => 0 < W ∧ W ≤ 1 ∧ 0 < a ∧ a ≤ h ∧ h ≤ 1

/-- The move is a half turn. -/
def Move.IsHalf : Move → Prop
  | .half .. => True
  | _ => False

open scoped Classical in
/-- The map of a move. Every move fixes every point outside its column or rectangle. -/
def Move.map : Move → TwoTorus → TwoTorus
  | .shift α β s => fun z => if z ∈ column α β then down s z else z
  | .half x y w h => fun z => if z ∈ rect x y w h then pt (2 * x + w) (2 * y + h) - z else z
  | .slide x y W h a cw => fun z =>
      if z ∈ rect x y W h then
        let q := slideLocal W h a cw (rep (z.1 - (x : UnitAddCircle))) (rep (z.2 - (y : UnitAddCircle)))
        pt (x + q.1) (y + q.2)
      else z

/-- The cost of a move: `2|s|` for a shift by `s`, the square of the longer side for a half turn,
and `aW + h²` for a slide. -/
def Move.cost : Move → ℝ
  | .shift _ _ s => 2 * |s|
  | .half _ _ w h => max w h ^ 2
  | .slide _ _ W h a _ => a * W + h ^ 2

/-- The map `ψ_N ∘ ⋯ ∘ ψ₁` of a sequence of moves `[ψ₁, …, ψ_N]`. -/
def compose (ms : List Move) (z : TwoTorus) : TwoTorus :=
  ms.foldl (fun z μ => μ.map z) z

/-- The total cost of a sequence of moves. -/
def totalCost (ms : List Move) : ℝ := (ms.map Move.cost).sum

/-! ## Section 1: Theorem 1.2 and Proposition 1.3 -/

/-- The scale `ε = exp(-M^{3/2} / (1 + log M)^3)` of Theorem 1.2. -/
def eps (M : ℝ) : ℝ := Real.exp (-(M ^ ((3 : ℝ) / 2) / (1 + Real.log M) ^ 3))

/-- Theorem 1.2 (`t.main`), in the form of `Superexponential.Main`: there is `C > 0` such that for
every `M ≥ 1` there is a smooth divergence-free velocity field with `‖D_x b‖_{L¹} ≤ C M` whose
flow satisfies `| |B ∩ Φ(1, A)| / |B| - 1/2 | ≤ ε` for every ball `B` of radius
`ε = exp(-M^{3/2} / (1 + log M)^3)`. -/
def theorem_1_2_statement : Prop :=
  ∃ C > (0 : ℝ), ∀ M : ℝ, 1 ≤ M →
    ∃ X : Superexponential.IncompressibleFlow,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, Superexponential.divergence (X.velocity t) p = 0) ∧
      Superexponential.cost X ≤ C * M ∧
      ∀ p : Plane, Superexponential.deviation X (eps M) p ≤ eps M

/-- Proposition 1.3 (`p.discrete`): there is `C > 0` such that for every `J ∈ ℕ` and every power
of two `m = 2^k ≥ C` there is a sequence of shifts, half turns and slides of total cost at most
`C (m² + J (log m)³ / m)` that carries `A = A_1` to `A_h`, up to a null set, for some
`h = 1/N ≤ 2^{-J}`. -/
def proposition_1_3_statement : Prop :=
  ∃ C > (0 : ℝ), ∀ J k : ℕ, C ≤ (2 : ℝ) ^ k →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧
      totalCost ms ≤ C * (((2 : ℝ) ^ k) ^ 2 + J * Real.log ((2 : ℝ) ^ k) ^ 3 / (2 : ℝ) ^ k) ∧
      ∃ N : ℕ, (2 : ℝ) ^ J ≤ N ∧
        volume ((compose ms '' stripes 1) ∆ stripes (1 / (N : ℝ))) = 0

/-! ## Section 2: the lemmas on moves -/

open scoped Classical in
/-- The exchange of `R` and `R'` by translations: `R` moves by `d` and `R'` by `-d`. -/
def exchange (R R' : Set TwoTorus) (d : TwoTorus) (z : TwoTorus) : TwoTorus :=
  if z ∈ R then z + d else if z ∈ R' then z - d else z

/-- Lemma 2.1 (`l.path`): let `0 < s ≤ X` and `0 < h ≤ s`, with `X + s ≤ 1` so that the rectangles
lie in the torus. The rectangles `[x, x + s] × [y, y + h]` and `[x + X, x + X + s] × [y, y + h]`
can be exchanged by translations with half turns of total cost at most `20 s X` that fix every
point outside the rectangle spanned by the two; and the same with the coordinates exchanged. -/
def lemma_2_1_statement : Prop :=
  ∀ x y s h X : ℝ, 0 < s → 0 < h → h ≤ s → s ≤ X → X + s ≤ 1 →
    (∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ 20 * s * X ∧
      (∀ z, z ∉ closedRect x y (X + s) h → compose ms z = z) ∧
      ∀ᵐ z, compose ms z = exchange (rect x y s h) (rect (x + X) y s h) (pt X 0) z) ∧
    (∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ 20 * s * X ∧
      (∀ z, z ∉ closedRect x y h (X + s) → compose ms z = z) ∧
      ∀ᵐ z, compose ms z = exchange (rect x y h s) (rect x (y + X) h s) (pt 0 X) z)

/-- The tile `ι` of the square `[x, x + S] × [y, y + S]` cut into `2^n × 2^n` congruent tiles. -/
def tile (x y S : ℝ) (n : ℕ) (ι : Fin (2 ^ n) × Fin (2 ^ n)) : Set TwoTorus :=
  rect (x + ((ι.1 : ℕ) : ℝ) * (S / 2 ^ n)) (y + ((ι.2 : ℕ) : ℝ) * (S / 2 ^ n)) (S / 2 ^ n)
    (S / 2 ^ n)

open scoped Classical in
/-- The permutation `σ` of the tiles by translations: the tile `ι` moves onto the tile `σ ι`. -/
def permuteTiles (x y S : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n)))
    (z : TwoTorus) : TwoTorus :=
  if h : ∃ ι, z ∈ tile x y S n ι then
    let ι := h.choose
    let κ := σ ι
    z + pt ((((κ.1 : ℕ) : ℝ) - ((ι.1 : ℕ) : ℝ)) * (S / 2 ^ n))
      ((((κ.2 : ℕ) : ℝ) - ((ι.2 : ℕ) : ℝ)) * (S / 2 ^ n))
  else z

/-- Lemma 2.2 (`l.permute`) (a): let `n ≥ 1` and let a square of side `S ≤ 1` be cut into
`2^n × 2^n` congruent tiles. Every permutation of the tiles can be made by translations with half
turns of total cost at most `C n² S²`, which fix every point outside the square. -/
def lemma_2_2_a_statement : Prop :=
  ∃ C > (0 : ℝ), ∀ (n : ℕ) (x y S : ℝ) (σ : Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n))),
    1 ≤ n → 0 < S → S ≤ 1 →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ C * n ^ 2 * S ^ 2 ∧
      (∀ z, z ∉ closedRect x y S S → compose ms z = z) ∧
      ∀ᵐ z, compose ms z = permuteTiles x y S n σ z

/-- Lemma 2.2 (`l.permute`) (b): every permutation of a set `T` of tiles of total area `E` that
fixes the other tiles can be made by translations with half turns of total cost at most
`C n³ S √E`, which fix every point outside the square. -/
def lemma_2_2_b_statement : Prop :=
  ∃ C > (0 : ℝ), ∀ (n : ℕ) (x y S : ℝ) (σ : Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n)))
    (T : Finset (Fin (2 ^ n) × Fin (2 ^ n))),
    1 ≤ n → 0 < S → S ≤ 1 → (∀ ι ∉ T, σ ι = ι) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ C * n ^ 3 * S * Real.sqrt (T.card * (S / 2 ^ n) ^ 2) ∧
      (∀ z, z ∉ closedRect x y S S → compose ms z = z) ∧
      ∀ᵐ z, compose ms z = permuteTiles x y S n σ z

/-- Lemma 2.3 (`l.refine`): let `D = [α, α + B]` be a column, `H = 1/N` and `k ≥ 1`. There is a
sequence of half turns of cost at most `12 (k B + H)` that fixes every point outside `D` and
carries `A_H` to `A_{H/2^k}` on `D`. -/
def lemma_2_3_statement : Prop :=
  ∀ (α B : ℝ) (N k : ℕ), 0 ≤ α → 0 < B → α + B ≤ 1 → 1 ≤ N → 1 ≤ k →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ 12 * (k * B + 1 / (N : ℝ)) ∧
      (∀ z, z ∉ column α (α + B) → compose ms z = z) ∧
      AgreeOn (compose ms '' stripes (1 / (N : ℝ))) (stripes (1 / (N : ℝ) / 2 ^ k))
        (column α (α + B))

/-- The extension of `X ∩ R` to the strip of `R = [α, α + W] × [β, β + h]` in Lemma 2.4, at the
local coordinates `(u, v)`: constant to the left of `R` as `X` on the first end rectangle, and to
the right as `X` on the second. -/
def slideExt (α β W h a : ℝ) (X : Set TwoTorus) (u v : ℝ) : Prop :=
  (u ≤ 0 ∧ volume (rect α β (3 * a / 2) h \ X) = 0) ∨
  (W ≤ u ∧ volume (rect (α + W - 3 * a / 2) β (3 * a / 2) h \ X) = 0) ∨
  (0 < u ∧ u < W ∧ pt (α + u) (β + v) ∈ X)

/-- The set of Lemma 2.4: `X` outside `R`, the extension translated to the left by `a` on the lower
half of `R`, and translated to the right by `a` on its upper half. -/
def slideImage (α β W h a : ℝ) (X : Set TwoTorus) : Set TwoTorus :=
  {z | (z ∉ rect α β W h ∧ z ∈ X) ∨
    (z ∈ rect α β W h ∧ rep (z.2 - (β : UnitAddCircle)) < h / 2 ∧
      slideExt α β W h a X (rep (z.1 - (α : UnitAddCircle)) + a) (rep (z.2 - (β : UnitAddCircle)))) ∨
    (z ∈ rect α β W h ∧ h / 2 < rep (z.2 - (β : UnitAddCircle)) ∧
      slideExt α β W h a X (rep (z.1 - (α : UnitAddCircle)) - a) (rep (z.2 - (β : UnitAddCircle))))}

/-- Lemma 2.4 (`l.slide`): let `R = [α, α + W] × [β, β + h]` with `0 < a ≤ h` and `3a < W`, inside
the torus, and let `X` contain or miss each of the two end rectangles of width `3a/2`, up to
measure zero. Then `slide_a(R)` carries `X` to the set `slideImage`. -/
def lemma_2_4_statement : Prop :=
  ∀ (α β W h a : ℝ) (X : Set TwoTorus), 0 < a → a ≤ h → 3 * a < W → W ≤ 1 → h ≤ 1 →
    (volume (rect α β (3 * a / 2) h \ X) = 0 ∨ volume (rect α β (3 * a / 2) h ∩ X) = 0) →
    (volume (rect (α + W - 3 * a / 2) β (3 * a / 2) h \ X) = 0 ∨
      volume (rect (α + W - 3 * a / 2) β (3 * a / 2) h ∩ X) = 0) →
    AgreeOn (compose [Move.slide α β W h a true] '' X) (slideImage α β W h a X) univ

/-! ## Section 3: the parameters -/

/-- `m = 2^k`. -/
def Par.m (k : ℕ) : ℝ := 2 ^ k
/-- `K = 2^24 m`. -/
def Par.K (k : ℕ) : ℝ := 2 ^ 24 * Par.m k
/-- `V = m K`. -/
def Par.V (k : ℕ) : ℝ := Par.m k * Par.K k
/-- `Λ = log₂ K`. -/
def Par.Lambda (k : ℕ) : ℕ := 24 + k
/-- `Q = 20 Λ`. -/
def Par.Q (k : ℕ) : ℕ := 20 * Par.Lambda k
/-- `H_t = 2^{-t} / m`. -/
def Par.H (k t : ℕ) : ℝ := (1 / 2 : ℝ) ^ t / Par.m k
/-- `ρ_t = H_t / m`. -/
def Par.rho (k t : ℕ) : ℝ := Par.H k t / Par.m k
/-- `w_t = ρ_t / K`. -/
def Par.w (k t : ℕ) : ℝ := Par.rho k t / Par.K k
/-- `e_t = w_t / K⁶`. -/
def Par.e (k t : ℕ) : ℝ := Par.w k t / Par.K k ^ 6
/-- `τ = w_{J+Q} / K^10`. -/
def Par.tau (k J : ℕ) : ℝ := Par.w k (J + Par.Q k) / Par.K k ^ 10
/-- The final rows `F = A_τ`. -/
def Par.F (k J : ℕ) : Set TwoTorus := stripes (Par.tau k J)
/-- The width `g = 2^{⌈log₂(400 Λ)⌉} w'` of (3.7), with `w' = w/2`. -/
def Par.g (k t : ℕ) : ℝ := (2 : ℝ) ^ Nat.clog 2 (400 * Par.Lambda k) * (Par.w k t / 2)

/-! ## Section 3.1: inputs -/

/-- A segment `[left, left + n ρ]` with the numbers `b j = b_j(D)` for `j < n`. -/
structure Segment where
  left : ℝ
  n : ℕ
  b : ℕ → ℝ

/-- An input: its segments, from left to right. -/
abbrev Input := List Segment

/-- The right edge `left + n ρ_t` of a segment. -/
def Segment.right (k t : ℕ) (D : Segment) : ℝ := D.left + D.n * Par.rho k t

/-- The finished column of the cell `j` of `D`: the column of width `2 b_j(D)` at the center of the
cell. -/
def finishedColumn (k t : ℕ) (D : Segment) (j : ℕ) : Set TwoTorus :=
  column (D.left + j * Par.rho k t + Par.rho k t / 2 - D.b j)
    (D.left + j * Par.rho k t + Par.rho k t / 2 + D.b j)

/-- The part of a segment outside its finished columns. -/
def ordinaryPart (k t : ℕ) (D : Segment) : Set TwoTorus :=
  column D.left (D.right k t) \ ⋃ (j : ℕ) (_ : j < D.n), finishedColumn k t D j

/-- The translate `(α, 0) + C_{H,ρ}` of the checkerboard
`C_{H,ρ} = {x : ⌊2x₂/H⌋ + ⌊x₁/ρ + 1/2⌋ even}`. -/
def checker (H ρ α : ℝ) : Set TwoTorus :=
  {z | Even (⌊2 * rep z.2 / H⌋ + ⌊(rep z.1 - α) / ρ + 1 / 2⌋)}

/-- An input of index `t`: nonempty, with disjoint segments in `[0, 1]` from left to right, each
with `n ≥ 1` cells and `b_j(D) ∈ w ℤ`, `0 ≤ b_j(D) ≤ ρ/16` (3.1). -/
def IsInput (k t : ℕ) (S : Input) : Prop :=
  S ≠ [] ∧
  (∀ D ∈ S, 1 ≤ D.n ∧ 0 ≤ D.left ∧ D.right k t ≤ 1 ∧
    ∀ j < D.n, (∃ i : ℤ, D.b j = i * Par.w k t) ∧ 0 ≤ D.b j ∧ D.b j ≤ Par.rho k t / 16) ∧
  S.Pairwise (fun D D' => D.right k t < D'.left)

/-- The left edge of the span of an input. -/
def spanLeft (S : Input) : ℝ := (S.map Segment.left).headD 0

/-- The right edge of the span of an input. -/
def spanRight (k t : ℕ) (S : Input) : ℝ := (S.map (Segment.right k t)).getLastD 1

/-- The active width `U(𝒮) = ∑_D ∑_j (ρ - 2 b_j(D))`. -/
def activeWidth (k t : ℕ) (S : Input) : ℝ :=
  (S.map fun D => ∑ j ∈ Finset.range D.n, (Par.rho k t - 2 * D.b j)).sum

/-- A set agrees with the input `S` of index `t`: with `F` on all finished columns and on the
columns between consecutive segments, and on the rest of each segment with the translate of
`C_{H,ρ}` to its left edge, or on all segments with its complement. -/
def Agrees (k J t : ℕ) (S : Input) (X : Set TwoTorus) : Prop :=
  (∀ D ∈ S, ∀ j < D.n, AgreeOn X (Par.F k J) (finishedColumn k t D j)) ∧
  (∀ p ∈ S.zip S.tail, AgreeOn X (Par.F k J) (column (p.1.right k t) p.2.left)) ∧
  ((∀ D ∈ S, AgreeOn X (checker (Par.H k t) (Par.rho k t) D.left) (ordinaryPart k t D)) ∨
    (∀ D ∈ S, AgreeOn X (checker (Par.H k t) (Par.rho k t) D.left)ᶜ (ordinaryPart k t D)))

/-- Property (a)_t for the sequence `ms` and the set `X`: it carries `X` to `F` on the span of
`S`. -/
def PropA (k J t : ℕ) (S : Input) (X : Set TwoTorus) (ms : List Move) : Prop :=
  AgreeOn (compose ms '' X) (Par.F k J) (column (spanLeft S) (spanRight k t S))

/-- Property (b)_t for the sequence `ms`: it fixes every point to the left of the span of `S` and
moves every point to the right of the span down by `V U(𝒮) / 2`. -/
def PropB (k t : ℕ) (S : Input) (ms : List Move) : Prop :=
  (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < spanLeft S → compose ms z = z) ∧
  (∀ z : TwoTorus, spanRight k t S < rep z.1 →
    compose ms z = down (Par.V k * activeWidth k t S / 2) z)

/-- (a)_t and (b)_t (Section 3.1): for `m` large, every `J ≥ 1`, every `t ≤ J + Q` and every input
`S` of index `t`, there is, for every set that agrees with `S`, a sequence `refine_t(S)` of valid
moves with the properties (a)_t and (b)_t. -/
def property_ab_statement : Prop :=
  ∃ k₀ : ℕ, ∀ k J : ℕ, k₀ ≤ k → 1 ≤ J → ∀ t ≤ J + Par.Q k, ∀ S : Input, IsInput k t S →
    ∀ X : Set TwoTorus, Agrees k J t S X →
      ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧ PropA k J t S X ms ∧ PropB k t S ms

/-! ## Identity (3.9) -/

/-- The half-width `d_i` of the finished column at `i r` after `edges(G)` on a segment with `n`
cells (Section 3.4): `0` for `i = 0` and `i = 2n`, `3w/2` for even `i`, and `b_{(i-1)/2}` for odd
`i`. -/
def dHalf (w : ℝ) (n : ℕ) (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = 2 * n then 0 else if i % 2 = 0 then 3 * w / 2 else b ((i - 1) / 2)

/-- The arithmetic of Step 1 of Section 3.6 only, not (3.9): on a segment of a group with `n ≥ 1`
cells, the active widths of the cells of `G'` (3.8), of the `(n - 1)/2` sequences of Lemma 3.1 and
of the `2n` sequences that finish the columns `Y_j^±` add up to the active width of the segment. -/
def step_1_arithmetic : Prop :=
  ∀ (ρ w g : ℝ) (n : ℕ) (b : ℕ → ℝ), 1 ≤ n →
    ∑ j ∈ Finset.range (2 * n), (ρ / 2 - 2 * dHalf w n b (j + 1) - 2 * g) +
        ((n : ℝ) - 1) / 2 * (6 * w) + 2 * n * (2 * g) =
      ∑ j ∈ Finset.range n, (ρ - 2 * b j)

/-! ## Lemma 3.1 -/

/-- A step of a program: a move, or a call of a sequence `refine` on an input. -/
inductive Step
  | move (μ : Move)
  | call (S : Input)

/-- The moves that a program makes on the set `X`, with the sequences `R S Y` for its calls, where
`Y` is the image of `X` when the call starts. -/
def run (R : Input → Set TwoTorus → List Move) : List Step → Set TwoTorus → List Move
  | [], _ => []
  | Step.move μ :: ss, X => μ :: run R ss (μ.map '' X)
  | Step.call S :: ss, X => R S X ++ run R ss (compose (R S X) '' X)

/-- The cost of the moves of a step other than its calls. -/
def Step.cost : Step → ℝ
  | .move μ => μ.cost
  | .call _ => 0

/-- The active width of the call of a step. -/
def Step.width (k t : ℕ) : Step → ℝ
  | .move _ => 0
  | .call S => activeWidth k t S

/-- `R` is a family of sequences with the properties (a)_t and (b)_t on the inputs of index `t`. -/
def IsRefine (k J t : ℕ) (R : Input → Set TwoTorus → List Move) : Prop :=
  ∀ S X, IsInput k t S → Agrees k J t S X →
    (∀ μ ∈ R S X, μ.Valid) ∧ PropA k J t S X (R S X) ∧ PropB k t S (R S X)

/-- The set of Lemma 3.1 outside the two columns of width `3w` at `c` and `c'`: `X`, with the part
of the torus to the right of the first column moved down by `3H/2` and then the part to the right
of the second column moved down by `3H/2`. -/
def edgeTarget (c c' w H : ℝ) (X : Set TwoTorus) : Set TwoTorus :=
  {z | (rep z.1 < c - 3 * w / 2 ∧ z ∈ X) ∨
    (c + 3 * w / 2 < rep z.1 ∧ rep z.1 < c' - 3 * w / 2 ∧ up (3 * H / 2) z ∈ X) ∨
    (c' + 3 * w / 2 < rep z.1 ∧ up (3 * H) z ∈ X)}

/-- Lemma 3.1 (`l.edge`): let `t < J` and `c`, `c' = c + ρ` be multiples of `w/2`, with the columns
`N`, `N'` of width `ρ/2` centered at `c`, `c'` in `[0, 1]`. If the set agrees with `A_H` on `N` and
with its complement on `N'`, or the reverse, there is a sequence `edges(c, c')` which carries it
to `F` on the columns of width `3w` centered at `c` and `c'`, and outside them to `edgeTarget`;
it fixes every point to the left of `N` and moves every point to the right of `N'` down by `3H`.
Its moves other than the sequences `refine_{t+Q}` cost at most `C w Λ³`, and these sequences have
total active width `6w`. -/
def lemma_3_1_statement : Prop :=
  ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k J t : ℕ, k₀ ≤ k → t < J → ∀ c : ℝ,
    (∃ i : ℤ, c = i * (Par.w k t / 2)) →
    0 ≤ c - Par.rho k t / 4 → c + Par.rho k t + Par.rho k t / 4 ≤ 1 →
    ∀ X : Set TwoTorus,
      (AgreeOn X (stripes (Par.H k t)) (column (c - Par.rho k t / 4) (c + Par.rho k t / 4)) ∧
        AgreeOn X (stripes (Par.H k t))ᶜ
          (column (c + Par.rho k t - Par.rho k t / 4) (c + Par.rho k t + Par.rho k t / 4)) ∨
       AgreeOn X (stripes (Par.H k t))ᶜ (column (c - Par.rho k t / 4) (c + Par.rho k t / 4)) ∧
        AgreeOn X (stripes (Par.H k t))
          (column (c + Par.rho k t - Par.rho k t / 4) (c + Par.rho k t + Par.rho k t / 4))) →
    ∃ ss : List Step,
      (∀ μ, Step.move μ ∈ ss → μ.Valid) ∧
      (∀ S, Step.call S ∈ ss → IsInput k (t + Par.Q k) S) ∧
      (ss.map Step.cost).sum ≤ C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 ∧
      (ss.map (Step.width k (t + Par.Q k))).sum = 6 * Par.w k t ∧
      ∀ R, IsRefine k J (t + Par.Q k) R →
        AgreeOn (compose (run R ss X) '' X) (Par.F k J)
          (column (c - 3 * Par.w k t / 2) (c + 3 * Par.w k t / 2) ∪
            column (c + Par.rho k t - 3 * Par.w k t / 2) (c + Par.rho k t + 3 * Par.w k t / 2)) ∧
        AgreeOn (compose (run R ss X) '' X) (edgeTarget c (c + Par.rho k t) (Par.w k t) (Par.H k t) X)
          (column (c - 3 * Par.w k t / 2) (c + 3 * Par.w k t / 2) ∪
            column (c + Par.rho k t - 3 * Par.w k t / 2) (c + Par.rho k t + 3 * Par.w k t / 2))ᶜ ∧
        (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < c - Par.rho k t / 4 →
          compose (run R ss X) z = z) ∧
        (∀ z : TwoTorus, c + Par.rho k t + Par.rho k t / 4 < rep z.1 →
          compose (run R ss X) z = down (3 * Par.H k t) z)

/-! ## Identity (3.9) -/

/-- A step of the program of `refine_t(𝒮)`: a move, or a child, the call of `refine_{t'}` on an
input of index `t'`. -/
inductive RStep
  | move (μ : Move)
  | call (t' : ℕ) (S : Input)

/-- The moves the program makes on `X`, with the sequences `R t' S Y` for its calls, where `Y`
is the image of `X` when the call starts. -/
def runR (R : ℕ → Input → Set TwoTorus → List Move) : List RStep → Set TwoTorus → List Move
  | [], _ => []
  | .move μ :: ss, X => μ :: runR R ss (μ.map '' X)
  | .call t' S :: ss, X => R t' S X ++ runR R ss (compose (R t' S X) '' X)

/-- The active width of the child of a step. -/
def RStep.width (k : ℕ) : RStep → ℝ
  | .move _ => 0
  | .call t' S => activeWidth k t' S

/-- Identity (3.9) (`e.tree`): for `t < J`, `refine_t(𝒮)` is a program whose children, the
sequences `refine_{t+Q}` of its moves `finish_t` and the sequences `refine_{t+1}(G')`, have
active widths adding up to `U(𝒮)`; its other moves fix every point outside the span of `𝒮`,
and with any families with (a) and (b) as its children it has (a)_t and (b)_t. -/
def identity_3_9_tree_statement : Prop :=
  ∃ k₀ : ℕ, ∀ k J : ℕ, k₀ ≤ k → ∀ t < J, ∀ S : Input, IsInput k t S →
    ∀ X : Set TwoTorus, Agrees k J t S X →
      ∃ ss : List RStep,
        (∀ μ, RStep.move μ ∈ ss → μ.Valid) ∧
        (∀ t' S', RStep.call t' S' ∈ ss → (t' = t + 1 ∨ t' = t + Par.Q k) ∧ IsInput k t' S') ∧
        (ss.map (RStep.width k)).sum = activeWidth k t S ∧
        (∀ μ, RStep.move μ ∈ ss → ∀ z : TwoTorus,
          (0 < rep z.1 ∧ rep z.1 < spanLeft S) ∨ spanRight k t S < rep z.1 → μ.map z = z) ∧
        ∀ R : ℕ → Input → Set TwoTorus → List Move,
          (∀ t', t < t' → t' ≤ J + Par.Q k → IsRefine k J t' (R t')) →
            (∀ μ ∈ runR R ss X, μ.Valid) ∧
            PropA k J t S X (runR R ss X) ∧ PropB k t S (runR R ss X)

/-! ## Lemma 3.2 -/

/-- The rows `ℛ = {x : x₂ mod H ∈ [H/4, 3H/4)}`. -/
def rowsR (H : ℝ) : Set TwoTorus :=
  {z | 1 / 4 ≤ Int.fract (rep z.2 / H) ∧ Int.fract (rep z.2 / H) < 3 / 4}

open scoped Classical in
/-- The exchange by translations, on `E`, of the columns `(a, a + d)` and `(b, b + d)`. -/
def swapColumns (E : Set TwoTorus) (a b d : ℝ) (z : TwoTorus) : TwoTorus :=
  if z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + d then (z.1 + ((b - a : ℝ) : UnitAddCircle), z.2)
  else if z ∈ E ∧ b < rep z.1 ∧ rep z.1 < b + d then (z.1 - ((b - a : ℝ) : UnitAddCircle), z.2)
  else z

/-- The exchange of Lemma 3.2 on `ℛ`, with `l = l_{i-1}`, `l' = l + r = l_i`, `d = d_i` and
`d' = d_{i+1}`: the moved halves at `l'`, the columns `[l' - 2d - d', l' - d - d']` and
`[l' + d + d', l' + 2d + d']`, are exchanged with the columns `[l, l + d]` and `[l - d, l]` of width
`d` next to `l`, taking opposite sides. -/
def compressTarget (H l r d d' : ℝ) (z : TwoTorus) : TwoTorus :=
  swapColumns (rowsR H) (l + r - 2 * d - d') l d
    (swapColumns (rowsR H) (l + r + d + d') (l - d) d z)

/-- A step of the program of Lemma 3.2: a move, or a vertical exchange across the column `Y_i` at
offset `θ` with the moves `inner` in between. -/
inductive VStep
  | move (μ : Move)
  | vexch (i : Fin 2) (θ : ℝ) (inner : List Move)

/-- The moves of a step, where a vertical exchange across `Y_i` moves the part of the torus to the
right of `Y_i`, the column `[edge i, 1]`, down by `θ` before `inner` and by `H - θ` after it. -/
def VStep.moves (H : ℝ) (edge : Fin 2 → ℝ) : VStep → List Move
  | .move μ => [μ]
  | .vexch i θ inner => Move.shift (edge i) 1 θ :: (inner ++ [Move.shift (edge i) 1 (H - θ)])

/-- The cost of the moves of a step other than the moves of the parts of the torus to the right
of `Y_i`. -/
def VStep.cost : VStep → ℝ
  | .move μ => μ.cost
  | .vexch _ _ inner => totalCost inner

/-- The moves of a step other than the moves to the right of `Y_i` are valid. -/
def VStep.Valid : VStep → Prop
  | .move μ => μ.Valid
  | .vexch _ _ inner => ∀ μ ∈ inner, μ.Valid

/-- The offsets of a vertical exchange: `0 < θ < H`, with `2θ/V` and `2(H - θ)/V` multiples of
`e`. -/
def VStep.OffsetOk (H V e : ℝ) : VStep → Prop
  | .move _ => True
  | .vexch _ θ _ => 0 < θ ∧ θ < H ∧ (∃ i : ℤ, 2 * θ / V = i * e) ∧ ∃ i : ℤ, 2 * (H - θ) / V = i * e

/-- The step is a vertical exchange across `Y_i`. -/
def VStep.across (i : Fin 2) : VStep → Bool
  | .vexch j _ _ => decide (j = i)
  | .move _ => false

/-- A half-width of Section 3.4: in `w' ℤ`, nonnegative and at most `r/512`. -/
def IsHalfWidth (k t : ℕ) (d : ℝ) : Prop :=
  (∃ i : ℤ, d = i * (Par.w k t / 2)) ∧ 0 ≤ d ∧ d ≤ Par.rho k t / 2 / 512

/-- Lemma 3.2 (`l.compress`): with `r = ρ/2`, centers `l = l_{i-1}` and `l' = l + r = l_i`,
half-widths `d₀ = d_{i-1}`, `d = d_i > 0`, `d' = d_{i+1}`, `q = q_{i-1} = 4(d₀ + d + g)` and
`q' = q_i = 4(d + d' + g)` as in (3.7), and the columns `Y = Y_{i-1}^+` and `Y' = Y_i^+` of width
`g` at distance `q` and `q'` to the right of `l` and `l'`: the exchange `compressTarget` can be
made, modulo `H` outside `Y` and `Y'`, with moves of cost at most `C (q + q') Λ` and at most `2Λ`
vertical exchanges across each of `Y` and `Y'`. -/
def lemma_3_2_statement : Prop :=
  ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k J t : ℕ, k₀ ≤ k → t < J →
    ∀ l d₀ d d' : ℝ, IsHalfWidth k t d₀ → IsHalfWidth k t d → IsHalfWidth k t d' → 0 < d →
      0 ≤ l - Par.rho k t / 4 → l + Par.rho k t / 2 + Par.rho k t / 4 ≤ 1 →
      ∃ vs : List VStep, (∀ s ∈ vs, s.Valid) ∧
        (∀ s ∈ vs, s.OffsetOk (Par.H k t) (Par.V k) (Par.e k t)) ∧
        (vs.map VStep.cost).sum ≤
          C * (4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t)) * (Par.Lambda k : ℝ) ∧
        vs.countP (VStep.across 0) ≤ 2 * Par.Lambda k ∧
        vs.countP (VStep.across 1) ≤ 2 * Par.Lambda k ∧
        ∀ᵐ z, z ∉ column (l + 4 * (d₀ + d + Par.g k t)) (l + 4 * (d₀ + d + Par.g k t) + Par.g k t) ∪
            column (l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t))
              (l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t) →
          ∃ i : ℤ, compose (vs.flatMap (VStep.moves (Par.H k t)
              ![l + 4 * (d₀ + d + Par.g k t) + Par.g k t,
                l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t])) z =
            up (i * Par.H k t) (compressTarget (Par.H k t) l (Par.rho k t / 2) d d' z)

/-! ## Section 4 -/

/-- The input `𝒮₀` of index `0`: the single segment `𝕋²` with no finished columns, whose
`1/ρ₀ = m²` cells have width `ρ₀`. -/
def S0 (k : ℕ) : Input := [⟨0, 2 ^ (2 * k), fun _ => 0⟩]

/-- The cost bound of Section 4 (`s.cost`): for `m` large and every `J ≥ 1`, `refine_0(𝒮₀)`
carries every set that agrees with `𝒮₀` to `F` at cost at most `C (m² + J Λ³ / m)`. -/
def section_4_statement : Prop :=
  ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k J : ℕ, k₀ ≤ k → 1 ≤ J → ∀ X : Set TwoTorus, Agrees k J 0 (S0 k) X →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧ PropA k J 0 (S0 k) X ms ∧
      totalCost ms ≤ C * (Par.m k ^ 2 + J * (Par.Lambda k : ℝ) ^ 3 / Par.m k)

/-! ## Appendix A -/

/-- Lemma A.1 (`l.moves`): every valid shift, half turn and slide is, almost everywhere, the
time-one map of a regular Lagrangian flow (Ambrosio 2004, Definition 6.1) of a bounded measurable
divergence-free vector field `v` on the torus of bounded variation with `|Dv|(𝕋²)` at most `16`
times its cost. -/
def lemma_A_1_statement : Prop :=
  ∀ μ : Move, μ.Valid → ∃ v : TwoTorus → Plane,
    Measurable v ∧ (∃ B, ∀ z, ‖v z‖ ≤ B) ∧ Superexponential.DivergenceFree v ∧
      Superexponential.totalVariation v ≤ ENNReal.ofReal (16 * μ.cost) ∧
      ∃ X : ℝ → Plane → Plane, Superexponential.IsRegularLagrangianFlow (v ∘ project) X ∧
        ∀ᵐ p, project (X 1 p) = μ.map (project p)

end TwoThirds

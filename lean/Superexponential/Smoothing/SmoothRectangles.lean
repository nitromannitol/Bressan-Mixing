import Mathlib

/-! Adapted from `lean/Bressan/SmoothRectangles.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace Superexponential.Smoothing.Smooth

/-- An `if` expression whose condition holds equals its first branch. -/
theorem ite_pos' {p : Prop} [Decidable p] (h : p) {α : Sort*} {x y : α} :
    (if p then x else y) = x := by simp [h]

/-- An `if` expression whose condition fails equals its second branch. -/
theorem ite_neg' {p : Prop} [Decidable p] (h : ¬p) {α : Sort*} {x y : α} :
    (if p then x else y) = y := by simp [h]

/-! ## Part A. Exact rectangle rearrangements -/

section Rearrangements

variable {a b c d w s m : ℝ}

/-- The open rectangle `(a,b) × (c,d)`. -/
def rect (a b c d : ℝ) : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d

lemma mem_rect {z : ℝ × ℝ} : z ∈ rect a b c d ↔ a < z.1 ∧ z.1 < b ∧ c < z.2 ∧ z.2 < d := by
  simp [rect, and_assoc]

/-- The half-turn of the open rectangle `(a,b)×(c,d)` about its centre, extended by the
identity off the rectangle. -/
def halfTurn (a b c d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if z ∈ rect a b c d then (a + b - z.1, c + d - z.2) else z

lemma halfTurn_of_mem {z : ℝ × ℝ} (h : z ∈ rect a b c d) :
    halfTurn a b c d z = (a + b - z.1, c + d - z.2) := ite_pos' h

lemma halfTurn_of_not_mem {z : ℝ × ℝ} (h : z ∉ rect a b c d) : halfTurn a b c d z = z :=
  ite_neg' h

lemma halfTurn_mem {z : ℝ × ℝ} (h : z ∈ rect a b c d) : halfTurn a b c d z ∈ rect a b c d := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_rect.1 h
  rw [halfTurn_of_mem h]
  exact mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith,
    by dsimp only; linarith⟩

/-- The half-turn is an involution. -/
lemma halfTurn_halfTurn (z : ℝ × ℝ) : halfTurn a b c d (halfTurn a b c d z) = z := by
  by_cases h : z ∈ rect a b c d
  · rw [halfTurn_of_mem (halfTurn_mem h), halfTurn_of_mem h]
    ext <;> dsimp only <;> ring
  · rw [halfTurn_of_not_mem h, halfTurn_of_not_mem h]

/-- The counterclockwise quarter-turn of the open square `(a,a+s)×(c,c+s)` about its centre,
extended by the identity off the square.  In the notation of the paper (square
`[e-4R,e) × [b,b+4R)`), the point `(x,y)` goes to `(e-(y-b), b+x-(e-4R))`. -/
def quarterTurn (a c s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if z ∈ rect a (a + s) c (c + s) then (a + c + s - z.2, c - a + z.1) else z

lemma quarterTurn_of_mem {z : ℝ × ℝ} (h : z ∈ rect a (a + s) c (c + s)) :
    quarterTurn a c s z = (a + c + s - z.2, c - a + z.1) := ite_pos' h

lemma quarterTurn_of_not_mem {z : ℝ × ℝ} (h : z ∉ rect a (a + s) c (c + s)) :
    quarterTurn a c s z = z := ite_neg' h

lemma quarterTurn_mem {z : ℝ × ℝ} (h : z ∈ rect a (a + s) c (c + s)) :
    quarterTurn a c s z ∈ rect a (a + s) c (c + s) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_rect.1 h
  rw [quarterTurn_of_mem h]
  exact mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith,
    by dsimp only; linarith⟩

/-- Paper's formula: the quarter-turn of the square `[e-4R,e) × [b0,b0+4R)` sends `(x,y)` to
`(e-(y-b0), b0+x-(e-4R))`. -/
lemma quarterTurn_paper_formula (e R b0 : ℝ) {z : ℝ × ℝ}
    (h : z ∈ rect (e - 4 * R) (e - 4 * R + 4 * R) b0 (b0 + 4 * R)) :
    quarterTurn (e - 4 * R) b0 (4 * R) z = (e - (z.2 - b0), b0 + z.1 - (e - 4 * R)) := by
  rw [quarterTurn_of_mem h]; ext <;> dsimp only <;> ring

/-- Two quarter-turns of a square make its half-turn. -/
lemma quarterTurn_quarterTurn (z : ℝ × ℝ) :
    quarterTurn a c s (quarterTurn a c s z) = halfTurn a (a + s) c (c + s) z := by
  by_cases h : z ∈ rect a (a + s) c (c + s)
  · rw [quarterTurn_of_mem (quarterTurn_mem h), quarterTurn_of_mem h, halfTurn_of_mem h]
    ext <;> dsimp only <;> ring
  · rw [quarterTurn_of_not_mem h, quarterTurn_of_not_mem h, halfTurn_of_not_mem h]

/-- The exchange of the two strips `(a,a+w)` and `(b-w,b)` of the row `(c,d)` by horizontal
translations; the middle gap `(a+w,b-w)` and everything else is fixed. -/
def stripExchange (a b w c d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if c < z.2 ∧ z.2 < d then
    if a < z.1 ∧ z.1 < a + w then (z.1 + (b - a - w), z.2)
    else if b - w < z.1 ∧ z.1 < b then (z.1 - (b - a - w), z.2)
    else z
  else z

/-- **Strip exchange by four half-turns** (paper, §Realization and cost).  In a row `(c,d)`,
a half-turn of the whole rectangle spanned by `L = (a,a+w)`, the gap and `H = (b-w,b)`, followed
by half-turns of the three resulting subrectangles, exchanges `L` and `H` by pure horizontal
translations, fixes the gap and restores `y`.  The identity holds off the two vertical lines
`x = a+w`, `x = b-w`. -/
theorem halfTurns_eq_stripExchange (hw : 0 ≤ w) (hgap : a + w ≤ b - w) (z : ℝ × ℝ)
    (h1 : z.1 ≠ a + w) (h2 : z.1 ≠ b - w) :
    halfTurn a (a + w) c d (halfTurn (a + w) (b - w) c d (halfTurn (b - w) b c d
      (halfTurn a b c d z))) = stripExchange a b w c d z := by
  obtain ⟨x, y⟩ := z
  dsimp only at h1 h2
  by_cases hy : c < y ∧ y < d
  swap
  · have hn : ∀ p q : ℝ, ((p, y) : ℝ × ℝ) ∉ rect p q c d := fun p q hm =>
      hy ⟨(mem_rect.1 hm).2.2.1, (mem_rect.1 hm).2.2.2⟩
    have hn' : ∀ p q : ℝ, ((x, y) : ℝ × ℝ) ∉ rect p q c d := fun p q hm =>
      hy ⟨(mem_rect.1 hm).2.2.1, (mem_rect.1 hm).2.2.2⟩
    rw [halfTurn_of_not_mem (hn' _ _), halfTurn_of_not_mem (hn' _ _), halfTurn_of_not_mem (hn' _ _),
      halfTurn_of_not_mem (hn' _ _)]
    simp [stripExchange, hy]
  obtain ⟨hy1, hy2⟩ := hy
  have hyc : c < c + d - y := by linarith
  have hyd : c + d - y < d := by linarith
  unfold stripExchange
  rw [ite_pos' ⟨hy1, hy2⟩]
  -- case analysis on the position of `x`
  rcases le_or_gt x a with hxa | hxa
  · -- left of the row rectangle: everything fixes the point
    have n0 : ((x, y) : ℝ × ℝ) ∉ rect a b c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    have n1 : ((x, y) : ℝ × ℝ) ∉ rect (b - w) b c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    have n2 : ((x, y) : ℝ × ℝ) ∉ rect (a + w) (b - w) c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    have n3 : ((x, y) : ℝ × ℝ) ∉ rect a (a + w) c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n0, halfTurn_of_not_mem n1, halfTurn_of_not_mem n2,
      halfTurn_of_not_mem n3, ite_neg' (by intro h; linarith [h.1]), ite_neg' (by intro h; linarith [h.1])]
  rcases le_or_gt b x with hxb | hxb
  · have n0 : ((x, y) : ℝ × ℝ) ∉ rect a b c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    have n1 : ((x, y) : ℝ × ℝ) ∉ rect (b - w) b c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    have n2 : ((x, y) : ℝ × ℝ) ∉ rect (a + w) (b - w) c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    have n3 : ((x, y) : ℝ × ℝ) ∉ rect a (a + w) c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n0, halfTurn_of_not_mem n1, halfTurn_of_not_mem n2,
      halfTurn_of_not_mem n3, ite_neg' (by intro h; linarith [h.2]), ite_neg' (by intro h; linarith [h.2])]
  have m0 : ((x, y) : ℝ × ℝ) ∈ rect a b c d := mem_rect.2 ⟨hxa, hxb, hy1, hy2⟩
  rw [halfTurn_of_mem m0]
  dsimp only
  rcases lt_or_gt_of_ne h1 with hL | hL
  · -- `x ∈ L = (a, a+w)`: lands in `H`, is turned back, and is translated right
    have m1 : ((a + b - x, c + d - y) : ℝ × ℝ) ∈ rect (b - w) b c d :=
      mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, hyc, hyd⟩
    rw [halfTurn_of_mem m1]
    dsimp only
    have n2 : ((b - w + b - (a + b - x), c + d - (c + d - y)) : ℝ × ℝ) ∉ rect (a + w) (b - w) c d :=
      fun hm => by have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n2]
    have n3 : ((b - w + b - (a + b - x), c + d - (c + d - y)) : ℝ × ℝ) ∉ rect a (a + w) c d :=
      fun hm => by have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n3, ite_pos' ⟨hxa, hL⟩]
    ext <;> dsimp only <;> ring
  rcases lt_or_gt_of_ne h2 with hG | hG
  · -- `x` in the gap: turned twice inside the gap
    have n1 : ((a + b - x, c + d - y) : ℝ × ℝ) ∉ rect (b - w) b c d :=
      fun hm => by have := (mem_rect.1 hm).1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n1]
    have m2 : ((a + b - x, c + d - y) : ℝ × ℝ) ∈ rect (a + w) (b - w) c d :=
      mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, hyc, hyd⟩
    rw [halfTurn_of_mem m2]
    dsimp only
    have n3 : ((a + w + (b - w) - (a + b - x), c + d - (c + d - y)) : ℝ × ℝ) ∉ rect a (a + w) c d :=
      fun hm => by have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n3, ite_neg' (by intro h; linarith [h.2]),
      ite_neg' (by intro h; linarith [h.1])]
    ext <;> dsimp only <;> ring
  · -- `x ∈ H = (b-w, b)`: lands in `L`, is turned back, and is translated left
    have n1 : ((a + b - x, c + d - y) : ℝ × ℝ) ∉ rect (b - w) b c d :=
      fun hm => by have := (mem_rect.1 hm).1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n1]
    have n2 : ((a + b - x, c + d - y) : ℝ × ℝ) ∉ rect (a + w) (b - w) c d :=
      fun hm => by have := (mem_rect.1 hm).1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n2]
    have m3 : ((a + b - x, c + d - y) : ℝ × ℝ) ∈ rect a (a + w) c d :=
      mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, hyc, hyd⟩
    rw [halfTurn_of_mem m3, ite_neg' (by intro h; linarith [h.2]), ite_pos' ⟨hG, hxb⟩]
    ext <;> dsimp only <;> ring

/-- The cyclic shift of the row interval `(a,b)` (inside the row `(c,d)`) moving `(a,m)` to the
right end and `(m,b)` to the left end, i.e. `x ↦ x + (b - m)` taken cyclically mod `b - a`. -/
def cyclicShiftX (a b m c d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if c < z.2 ∧ z.2 < d then
    if a < z.1 ∧ z.1 < m then (z.1 + (b - m), z.2)
    else if m < z.1 ∧ z.1 < b then (z.1 - (m - a), z.2)
    else z
  else z

/-- **Cyclic shift by three half-turns** (paper, §Realization and cost): a half-turn of the whole
rectangle followed by half-turns of the two subrectangles `(a, a+b-m)` and `(a+b-m, b)` exchanges
the order of `(a,m)` and `(m,b)` by translations and preserves `y`; valid off the line `x = m`. -/
theorem halfTurns_eq_cyclicShiftX (ham : a ≤ m) (hmb : m ≤ b) (z : ℝ × ℝ) (hz : z.1 ≠ m) :
    halfTurn a (a + b - m) c d (halfTurn (a + b - m) b c d (halfTurn a b c d z)) =
      cyclicShiftX a b m c d z := by
  obtain ⟨x, y⟩ := z
  dsimp only at hz
  by_cases hy : c < y ∧ y < d
  swap
  · have hn' : ∀ p q : ℝ, ((x, y) : ℝ × ℝ) ∉ rect p q c d := fun p q hm =>
      hy ⟨(mem_rect.1 hm).2.2.1, (mem_rect.1 hm).2.2.2⟩
    rw [halfTurn_of_not_mem (hn' _ _), halfTurn_of_not_mem (hn' _ _), halfTurn_of_not_mem (hn' _ _)]
    simp [cyclicShiftX, hy]
  obtain ⟨hy1, hy2⟩ := hy
  have hyc : c < c + d - y := by linarith
  have hyd : c + d - y < d := by linarith
  unfold cyclicShiftX
  rw [ite_pos' ⟨hy1, hy2⟩]
  rcases le_or_gt x a with hxa | hxa
  · have n0 : ((x, y) : ℝ × ℝ) ∉ rect a b c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    have n1 : ((x, y) : ℝ × ℝ) ∉ rect (a + b - m) b c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    have n2 : ((x, y) : ℝ × ℝ) ∉ rect a (a + b - m) c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n0, halfTurn_of_not_mem n1, halfTurn_of_not_mem n2,
      ite_neg' (by intro h; linarith [h.1]), ite_neg' (by intro h; linarith [h.1])]
  rcases le_or_gt b x with hxb | hxb
  · have n0 : ((x, y) : ℝ × ℝ) ∉ rect a b c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    have n1 : ((x, y) : ℝ × ℝ) ∉ rect (a + b - m) b c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    have n2 : ((x, y) : ℝ × ℝ) ∉ rect a (a + b - m) c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n0, halfTurn_of_not_mem n1, halfTurn_of_not_mem n2,
      ite_neg' (by intro h; linarith [h.2]), ite_neg' (by intro h; linarith [h.2])]
  have m0 : ((x, y) : ℝ × ℝ) ∈ rect a b c d := mem_rect.2 ⟨hxa, hxb, hy1, hy2⟩
  rw [halfTurn_of_mem m0]
  dsimp only
  rcases lt_or_gt_of_ne hz with hL | hL
  · have m1 : ((a + b - x, c + d - y) : ℝ × ℝ) ∈ rect (a + b - m) b c d :=
      mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, hyc, hyd⟩
    rw [halfTurn_of_mem m1]
    dsimp only
    have n2 : ((a + b - m + b - (a + b - x), c + d - (c + d - y)) : ℝ × ℝ) ∉
        rect a (a + b - m) c d :=
      fun hm => by have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n2, ite_pos' ⟨hxa, hL⟩]
    ext <;> dsimp only <;> ring
  · have n1 : ((a + b - x, c + d - y) : ℝ × ℝ) ∉ rect (a + b - m) b c d :=
      fun hm => by have := (mem_rect.1 hm).1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n1]
    have m2 : ((a + b - x, c + d - y) : ℝ × ℝ) ∈ rect a (a + b - m) c d :=
      mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, hyc, hyd⟩
    rw [halfTurn_of_mem m2, ite_neg' (by intro h; linarith [h.2]), ite_pos' ⟨hL, hxb⟩]
    ext <;> dsimp only <;> ring

/-- Vertical lines are Lebesgue-null in the plane. -/
lemma volume_vertical_line (k : ℝ) : volume {z : ℝ × ℝ | z.1 = k} = 0 := by
  have : {z : ℝ × ℝ | z.1 = k} = ({k} : Set ℝ) ×ˢ (univ : Set ℝ) := by
    ext z; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- The strip exchange identity holds almost everywhere. -/
theorem halfTurns_ae_eq_stripExchange (hw : 0 ≤ w) (hgap : a + w ≤ b - w) :
    (fun z => halfTurn a (a + w) c d (halfTurn (a + w) (b - w) c d (halfTurn (b - w) b c d
      (halfTurn a b c d z)))) =ᵐ[volume] stripExchange a b w c d := by
  have hnull : volume ({z : ℝ × ℝ | z.1 = a + w} ∪ {z : ℝ × ℝ | z.1 = b - w}) = 0 :=
    measure_union_null (volume_vertical_line _) (volume_vertical_line _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
  simp only [mem_union, not_or] at hz
  exact halfTurns_eq_stripExchange hw hgap z hz.1 hz.2

/-- The cyclic shift identity holds almost everywhere. -/
theorem halfTurns_ae_eq_cyclicShiftX (ham : a ≤ m) (hmb : m ≤ b) :
    (fun z => halfTurn a (a + b - m) c d (halfTurn (a + b - m) b c d (halfTurn a b c d z))) =ᵐ[volume]
      cyclicShiftX a b m c d := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_vertical_line m)] with z hz
  exact halfTurns_eq_cyclicShiftX ham hmb z hz

end Rearrangements

end Superexponential.Smoothing.Smooth

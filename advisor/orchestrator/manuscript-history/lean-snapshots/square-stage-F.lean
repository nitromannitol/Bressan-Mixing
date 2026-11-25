import Mathlib

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace BressanSmooth

/-- Version-neutral form of `ite_pos'` (avoids deprecation churn across Lean releases). -/
theorem ite_pos' {p : Prop} [Decidable p] (h : p) {α : Sort*} {x y : α} :
    (if p then x else y) = x := by simp [h]

/-- Version-neutral form of `ite_neg'`. -/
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

/-! ## Part B. The Hamiltonian `H_p(x,y) = ½ (x^{2p}+y^{2p})^{1/p}` -/

section Hamiltonian

/-- `s_p(x,y) = x^{2p} + y^{2p}`. -/
def sP (p : ℕ) (z : ℝ × ℝ) : ℝ := z.1 ^ (2 * p) + z.2 ^ (2 * p)

/-- The Hamiltonian of the paper, `H_p(x,y) = ½ (x^{2p} + y^{2p})^{1/p}`. -/
def Hp (p : ℕ) (z : ℝ × ℝ) : ℝ := (1 / 2) * sP p z ^ ((1 : ℝ) / p)

/-- `K_p = {H_p < 1/2}`. -/
def Kp (p : ℕ) : Set (ℝ × ℝ) := {z | Hp p z < 1 / 2}

/-- The `ℓ^{2p}`-norm `N_p = s_p^{1/(2p)}`; we show `H_p = N_p^2 / 2`. -/
def Np (p : ℕ) (z : ℝ × ℝ) : ℝ := sP p z ^ ((1 : ℝ) / (2 * p))

/-- The Euclidean counterclockwise quarter-turn of the plane about the origin. -/
def rot90 (z : ℝ × ℝ) : ℝ × ℝ := (-z.2, z.1)

variable {p : ℕ}

lemma even_pow_nonneg' (x : ℝ) (p : ℕ) : 0 ≤ x ^ (2 * p) := (even_two_mul p).pow_nonneg x

lemma sP_nonneg (p : ℕ) (z : ℝ × ℝ) : 0 ≤ sP p z :=
  add_nonneg (even_pow_nonneg' _ _) (even_pow_nonneg' _ _)

lemma sP_pos (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < sP p z := by
  have : 2 * p ≠ 0 := by omega
  rcases eq_or_ne z.1 0 with h1 | h1
  · have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h1 h2)
    exact add_pos_of_nonneg_of_pos (even_pow_nonneg' _ _) ((even_two_mul p).pow_pos h2)
  · exact add_pos_of_pos_of_nonneg ((even_two_mul p).pow_pos h1) (even_pow_nonneg' _ _)

lemma sP_zero (hp : 0 < p) : sP p 0 = 0 := by
  simp [sP, zero_pow (show 2 * p ≠ 0 by omega)]

lemma Np_nonneg (p : ℕ) (z : ℝ × ℝ) : 0 ≤ Np p z := Real.rpow_nonneg (sP_nonneg p z) _

lemma Np_pos (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < Np p z :=
  Real.rpow_pos_of_pos (sP_pos hp hz) _

lemma Np_pow (hp : 0 < p) (z : ℝ × ℝ) : Np p z ^ (2 * p) = sP p z := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold Np
  rw [← Real.rpow_natCast, ← Real.rpow_mul (sP_nonneg p z)]
  have : (1 : ℝ) / (2 * p) * ((2 * p : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [this, Real.rpow_one]

lemma Hp_eq (hp : 0 < p) (z : ℝ × ℝ) : Hp p z = Np p z ^ 2 / 2 := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold Hp Np
  rw [← Real.rpow_natCast, ← Real.rpow_mul (sP_nonneg p z)]
  have : (1 : ℝ) / (2 * p) * ((2 : ℕ) : ℝ) = 1 / p := by push_cast; field_simp
  rw [this]; ring

lemma Hp_nonneg (hp : 0 < p) (z : ℝ × ℝ) : 0 ≤ Hp p z := by
  rw [Hp_eq hp]; positivity

lemma Hp_pos (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < Hp p z := by
  rw [Hp_eq hp]; have := Np_pos hp hz; positivity

lemma Hp_zero (hp : 0 < p) : Hp p 0 = 0 := by
  have hp' : (1 : ℝ) / p ≠ 0 := by
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa using this
  simp only [Hp, sP_zero hp]
  rw [Real.zero_rpow hp']; ring

/-- Uniqueness characterisation of `N_p`. -/
lemma Np_eq_of_pow (hp : 0 < p) {z : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) (h : sP p z = r ^ (2 * p)) :
    Np p z = r := by
  rw [← pow_left_inj₀ (Np_nonneg p z) hr (by omega : 2 * p ≠ 0), Np_pow hp, h]

lemma abs_fst_le_Np (hp : 0 < p) (z : ℝ × ℝ) : |z.1| ≤ Np p z := by
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (Np_nonneg p z) (by omega : 2 * p ≠ 0), Np_pow hp,
    (even_two_mul p).pow_abs]
  exact le_add_of_nonneg_right (even_pow_nonneg' _ _)

lemma abs_snd_le_Np (hp : 0 < p) (z : ℝ × ℝ) : |z.2| ≤ Np p z := by
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (Np_nonneg p z) (by omega : 2 * p ≠ 0), Np_pow hp,
    (even_two_mul p).pow_abs]
  exact le_add_of_nonneg_left (even_pow_nonneg' _ _)

/-- Degree-one homogeneity of `N_p`. -/
lemma Np_smul (hp : 0 < p) (c : ℝ) (z : ℝ × ℝ) : Np p (c • z) = |c| * Np p z := by
  apply Np_eq_of_pow hp (mul_nonneg (abs_nonneg c) (Np_nonneg p z))
  rw [mul_pow, Np_pow hp, (even_two_mul p).pow_abs]
  simp only [sP, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
  ring

/-- Degree-two homogeneity of `H_p`: `H_p(c z) = c² H_p(z)`. -/
lemma Hp_smul (hp : 0 < p) (c : ℝ) (z : ℝ × ℝ) : Hp p (c • z) = c ^ 2 * Hp p z := by
  rw [Hp_eq hp, Hp_eq hp, Np_smul hp, mul_pow, sq_abs]; ring

/-- Fourfold rotational symmetry of `s_p`. -/
lemma sP_rot90 (p : ℕ) (z : ℝ × ℝ) : sP p (rot90 z) = sP p z := by
  simp only [sP, rot90, (even_two_mul p).neg_pow]; ring

/-- Fourfold rotational symmetry of `H_p`: `H_p(-y,x) = H_p(x,y)`. -/
lemma Hp_rot90 (p : ℕ) (z : ℝ × ℝ) : Hp p (rot90 z) = Hp p z := by
  simp only [Hp, sP_rot90]

lemma Np_rot90 (p : ℕ) (z : ℝ × ℝ) : Np p (rot90 z) = Np p z := by
  simp only [Np, sP_rot90]

lemma Hp_lt_half_iff (hp : 0 < p) (z : ℝ × ℝ) : Hp p z < 1 / 2 ↔ Np p z < 1 := by
  rw [Hp_eq hp]
  constructor
  · intro h
    by_contra h'
    have h'' := not_lt.mp h'
    nlinarith
  · intro h
    have := Np_nonneg p z
    nlinarith

lemma Hp_le_half_iff (hp : 0 < p) (z : ℝ × ℝ) : Hp p z ≤ 1 / 2 ↔ Np p z ≤ 1 := by
  rw [Hp_eq hp]
  have := Np_nonneg p z
  constructor
  · intro h
    by_contra h'
    have h'' := not_le.mp h'
    nlinarith
  · intro h
    nlinarith

/-- `K_p` lies in the open square `(-1,1)²`. -/
lemma Kp_subset_square (hp : 0 < p) : Kp p ⊆ rect (-1) 1 (-1) 1 := by
  intro z hz
  have hN : Np p z < 1 := (Hp_lt_half_iff hp z).1 hz
  have h1 := abs_fst_le_Np hp z
  have h2 := abs_snd_le_Np hp z
  rw [mem_rect]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [linarith [neg_abs_le z.1]; linarith [le_abs_self z.1];
    linarith [neg_abs_le z.2]; linarith [le_abs_self z.2]]

/-- The side `m_p = 2p/(2p+1)` of a square contained in `K_p`. -/
def innerSide (p : ℕ) : ℝ := (1 + 1 / (2 * p : ℝ))⁻¹

lemma innerSide_pow_le (hp : 0 < p) : innerSide p ^ (2 * p) ≤ 1 / 2 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have key : 1 + ((2 * p : ℕ) : ℝ) * (1 / (2 * p : ℝ)) ≤ (1 + 1 / (2 * p : ℝ)) ^ (2 * p) :=
    one_add_mul_le_pow (by have : (0 : ℝ) ≤ 1 / (2 * p) := by positivity
                           linarith) _
  have e : ((2 * p : ℕ) : ℝ) * (1 / (2 * p : ℝ)) = 1 := by push_cast; field_simp
  rw [e] at key
  have key' : (2 : ℝ) ≤ (1 + 1 / (2 * p : ℝ)) ^ (2 * p) := by linarith
  unfold innerSide
  rw [inv_pow, show (1 : ℝ) / 2 = 2⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) key'

lemma innerSide_pos (hp : 0 < p) : 0 < innerSide p := by
  unfold innerSide; positivity

lemma one_sub_innerSide (hp : 0 < p) : 1 - innerSide p = 1 / (2 * p + 1) := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  unfold innerSide
  field_simp
  ring

/-- The open square `(-m_p, m_p)²` lies in `K_p`. -/
lemma inner_square_subset_Kp (hp : 0 < p) :
    rect (-innerSide p) (innerSide p) (-innerSide p) (innerSide p) ⊆ Kp p := by
  intro z hz
  obtain ⟨h1, h2, h3, h4⟩ := mem_rect.1 hz
  have hm := innerSide_pos hp
  have hx : |z.1| < innerSide p := abs_lt.2 ⟨h1, h2⟩
  have hy : |z.2| < innerSide p := abs_lt.2 ⟨h3, h4⟩
  have hn : 2 * p ≠ 0 := by omega
  have ex : z.1 ^ (2 * p) < innerSide p ^ (2 * p) := by
    rw [← (even_two_mul p).pow_abs]
    exact pow_lt_pow_left₀ hx (abs_nonneg _) hn
  have ey : z.2 ^ (2 * p) < innerSide p ^ (2 * p) := by
    rw [← (even_two_mul p).pow_abs]
    exact pow_lt_pow_left₀ hy (abs_nonneg _) hn
  have hs : sP p z < 1 ^ (2 * p) := by
    rw [one_pow]; unfold sP; linarith [innerSide_pow_le hp]
  show Hp p z < 1 / 2
  rw [Hp_lt_half_iff hp, ← pow_lt_pow_iff_left₀ (Np_nonneg p z) zero_le_one hn, Np_pow hp]
  exact hs

/-- **`K_p` fills the square**: `|(-1,1)² \ K_p| ≤ 4/p`. -/
theorem volume_square_diff_Kp_le (hp : 0 < p) :
    volume (rect (-1) 1 (-1) 1 \ Kp p) ≤ ENNReal.ofReal (4 / p) := by
  set m := innerSide p with hm_def
  have hm := innerSide_pos hp
  have hm1 : m < 1 := by
    have := one_sub_innerSide hp
    have : (0 : ℝ) < 1 / (2 * p + 1) := by positivity
    linarith
  set I : Set ℝ := Ioo (-1 : ℝ) 1 with hI
  set A1 : Set ℝ := Ioc (-1 : ℝ) (-m) with hA1
  set A2 : Set ℝ := Ico m (1 : ℝ) with hA2
  have hsub : rect (-1) 1 (-1) 1 \ Kp p ⊆ ((A1 ×ˢ I ∪ A2 ×ˢ I) ∪ (I ×ˢ A1 ∪ I ×ˢ A2)) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨h1, h2, h3, h4⟩ := mem_rect.1 hz1
    have hnot : z ∉ rect (-m) m (-m) m := fun h => hz2 (inner_square_subset_Kp hp h)
    rw [mem_rect] at hnot
    simp only [hI, hA1, hA2, mem_union, mem_prod, mem_Ioc, mem_Ioo, mem_Ico]
    by_cases a1 : -m < z.1
    · by_cases a2 : z.1 < m
      · by_cases a3 : -m < z.2
        · have a4 : m ≤ z.2 := not_lt.mp fun a4 => hnot ⟨a1, a2, a3, a4⟩
          right; right; exact ⟨⟨h1, h2⟩, a4, h4⟩
        · have a3 := not_lt.mp a3
          right; left; exact ⟨⟨h1, h2⟩, h3, a3⟩
      · have a2 := not_lt.mp a2
        left; right; exact ⟨⟨a2, h2⟩, h3, h4⟩
    · have a1 := not_lt.mp a1
      left; left; exact ⟨⟨h1, a1⟩, h3, h4⟩
  have hvol : ∀ (A B : Set ℝ), volume (A ×ˢ B) = volume A * volume B := fun A B => by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
  have vI : volume I = ENNReal.ofReal 2 := by rw [hI, Real.volume_Ioo]; norm_num
  have vA1 : volume A1 = ENNReal.ofReal (1 - m) := by rw [hA1, Real.volume_Ioc]; ring_nf
  have vA2 : volume A2 = ENNReal.ofReal (1 - m) := by rw [hA2, Real.volume_Ico]
  have h1m : 0 ≤ 1 - m := by linarith
  calc volume (rect (-1) 1 (-1) 1 \ Kp p)
      ≤ volume ((A1 ×ˢ I ∪ A2 ×ˢ I) ∪ (I ×ˢ A1 ∪ I ×ˢ A2)) := measure_mono hsub
    _ ≤ (volume (A1 ×ˢ I) + volume (A2 ×ˢ I)) + (volume (I ×ˢ A1) + volume (I ×ˢ A2)) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ ?_) <;> exact measure_union_le _ _
    _ = ENNReal.ofReal (8 * (1 - m)) := by
        simp only [hvol, vI, vA1, vA2]
        rw [← ENNReal.ofReal_mul h1m, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (4 / p) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hm_def, one_sub_innerSide hp]
        have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hp']
        nlinarith

end Hamiltonian

/-! ### Explicit derivatives of `H_p` -/

section Derivatives

variable {p : ℕ}

/-- `∂ₓ H_p = 2 H_p x^{2p-1} / s_p` (with the convention `a/0 = 0` at the origin). -/
def dHx (p : ℕ) (z : ℝ × ℝ) : ℝ := 2 * Hp p z * z.1 ^ (2 * p - 1) / sP p z

/-- `∂_y H_p = 2 H_p y^{2p-1} / s_p`. -/
def dHy (p : ℕ) (z : ℝ × ℝ) : ℝ := 2 * Hp p z * z.2 ^ (2 * p - 1) / sP p z

/-- `∂ₓₓ H_p`. -/
def dHxx (p : ℕ) (z : ℝ × ℝ) : ℝ :=
  2 * Hp p z * ((2 * p - 1 : ℝ) * z.1 ^ (2 * p - 2) / sP p z
    - (2 * p - 2 : ℝ) * z.1 ^ (4 * p - 2) / sP p z ^ 2)

/-- `∂_yy H_p`. -/
def dHyy (p : ℕ) (z : ℝ × ℝ) : ℝ :=
  2 * Hp p z * ((2 * p - 1 : ℝ) * z.2 ^ (2 * p - 2) / sP p z
    - (2 * p - 2 : ℝ) * z.2 ^ (4 * p - 2) / sP p z ^ 2)

/-- `∂ₓ∂_y H_p`. -/
def dHxy (p : ℕ) (z : ℝ × ℝ) : ℝ :=
  -(2 * Hp p z * ((2 * p - 2 : ℝ) * z.1 ^ (2 * p - 1) * z.2 ^ (2 * p - 1) / sP p z ^ 2))

lemma sP_swap (p : ℕ) (z : ℝ × ℝ) : sP p z.swap = sP p z := by
  simp only [sP, Prod.fst_swap, Prod.snd_swap]; ring

lemma Hp_swap (p : ℕ) (z : ℝ × ℝ) : Hp p z.swap = Hp p z := by simp only [Hp, sP_swap]

lemma Np_swap (p : ℕ) (z : ℝ × ℝ) : Np p z.swap = Np p z := by simp only [Np, sP_swap]

lemma dHy_eq_dHx_swap (p : ℕ) (z : ℝ × ℝ) : dHy p z = dHx p z.swap := by
  simp only [dHy, dHx, Hp_swap, sP_swap, Prod.fst_swap]

lemma dHyy_eq_dHxx_swap (p : ℕ) (z : ℝ × ℝ) : dHyy p z = dHxx p z.swap := by
  simp only [dHyy, dHxx, Hp_swap, sP_swap, Prod.fst_swap]

lemma dHxy_swap (p : ℕ) (z : ℝ × ℝ) : dHxy p z.swap = dHxy p z := by
  simp only [dHxy, Hp_swap, sP_swap, Prod.fst_swap, Prod.snd_swap]; ring

lemma hasDerivAt_sP_x (p : ℕ) (x y : ℝ) :
    HasDerivAt (fun x => sP p (x, y)) (((2 * p : ℕ) : ℝ) * x ^ (2 * p - 1)) x := by
  have := (hasDerivAt_pow (2 * p) x).add_const (y ^ (2 * p)); exact this

lemma hasDerivAt_sP_y (p : ℕ) (x y : ℝ) :
    HasDerivAt (fun y => sP p (x, y)) (((2 * p : ℕ) : ℝ) * y ^ (2 * p - 1)) y := by
  have := (hasDerivAt_pow (2 * p) y).const_add (x ^ (2 * p)); exact this

/-- `∂ₓ H_p = dHx` along horizontal lines avoiding the origin. -/
lemma hasDerivAt_Hp_x (hp : 0 < p) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun x => Hp p (x, y)) (dHx p (x, y)) x := by
  have hS : sP p (x, y) ≠ 0 := (sP_pos hp hz).ne'
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := ((hasDerivAt_sP_x p x y).rpow_const (p := 1 / (p : ℝ)) (Or.inl hS)).const_mul (1 / 2)
  refine h1.congr_deriv ?_
  unfold dHx Hp
  rw [Real.rpow_sub_one hS]
  push_cast
  field_simp

lemma hasDerivAt_Hp_y (hp : 0 < p) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun y => Hp p (x, y)) (dHy p (x, y)) y := by
  have hz' : ((y, x) : ℝ × ℝ) ≠ 0 := fun h => hz (by
    simp only [Prod.mk_eq_zero] at h ⊢; exact ⟨h.2, h.1⟩)
  have h := hasDerivAt_Hp_x hp hz'
  have e : (fun y' => Hp p (y', x)) = fun y' => Hp p (x, y') := by
    funext y'; exact (Hp_swap p (x, y')).symm ▸ rfl
  rw [e] at h
  rwa [dHy_eq_dHx_swap]

/-- `∂ₓ (∂ₓ H_p) = dHxx` along horizontal lines avoiding the origin. -/
lemma hasDerivAt_dHx_x (hp : 0 < p) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun x => dHx p (x, y)) (dHxx p (x, y)) x := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hS : sP (k + 1) (x, y) ≠ 0 := (sP_pos hp hz).ne'
  have h := (((hasDerivAt_Hp_x hp hz).const_mul 2).mul (hasDerivAt_pow (2 * (k + 1) - 1) x)).div
    (hasDerivAt_sP_x (k + 1) x y) hS
  refine h.congr_deriv ?_
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
  have e3 : 4 * (k + 1) - 2 = 4 * k + 2 := by omega
  have e4 : 2 * k + 1 - 1 = 2 * k := by omega
  simp only [Pi.mul_apply]
  unfold dHxx dHx
  simp only [e1, e2, e3, e4]
  have hS' : x ^ (2 * (k + 1)) + y ^ (2 * (k + 1)) ≠ 0 := hS
  simp only [sP] at hS ⊢
  push_cast
  field_simp
  ring

/-- `∂_y (∂ₓ H_p) = dHxy` along vertical lines avoiding the origin. -/
lemma hasDerivAt_dHx_y (hp : 0 < p) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun y => dHx p (x, y)) (dHxy p (x, y)) y := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hS : sP (k + 1) (x, y) ≠ 0 := (sP_pos hp hz).ne'
  have h := (((hasDerivAt_Hp_y hp hz).const_mul 2).mul_const (x ^ (2 * (k + 1) - 1))).div
    (hasDerivAt_sP_y (k + 1) x y) hS
  refine h.congr_deriv ?_
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  unfold dHxy dHy
  simp only [e1]
  simp only [sP] at hS ⊢
  push_cast
  field_simp
  ring

lemma hasDerivAt_dHy_y (hp : 0 < p) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun y => dHy p (x, y)) (dHyy p (x, y)) y := by
  have hz' : ((y, x) : ℝ × ℝ) ≠ 0 := fun h => hz (by
    simp only [Prod.mk_eq_zero] at h ⊢; exact ⟨h.2, h.1⟩)
  have h := hasDerivAt_dHx_x hp hz'
  have e : (fun y' => dHx p (y', x)) = fun y' => dHy p (x, y') := by
    funext y'; rw [dHy_eq_dHx_swap]; rfl
  rw [e] at h
  rwa [dHyy_eq_dHxx_swap]

lemma hasDerivAt_dHy_x (hp : 0 < p) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun x => dHy p (x, y)) (dHxy p (x, y)) x := by
  have hz' : ((y, x) : ℝ × ℝ) ≠ 0 := fun h => hz (by
    simp only [Prod.mk_eq_zero] at h ⊢; exact ⟨h.2, h.1⟩)
  have h := hasDerivAt_dHx_y hp hz'
  have e : (fun x' => dHx p (y, x')) = fun x' => dHy p (x', y) := by
    funext x'; rw [dHy_eq_dHx_swap]; rfl
  rw [e] at h
  have e2 : dHxy p (y, x) = dHxy p (x, y) := dHxy_swap p (x, y)
  rwa [e2] at h

/-! ### Inequalities for the derivatives -/

/-- Euler's identity for the degree-two homogeneous `H_p`. -/
lemma euler_Hp (hp : 0 < p) (z : ℝ × ℝ) : z.1 * dHx p z + z.2 * dHy p z = 2 * Hp p z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dHx, dHy, Hp_zero hp]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hS : sP (k + 1) z ≠ 0 := (sP_pos hp hz).ne'
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  unfold dHx dHy
  simp only [e1]
  simp only [sP] at hS ⊢
  field_simp
  ring

lemma abs_dHx_le_Np (hp : 0 < p) (z : ℝ × ℝ) : |dHx p z| ≤ Np p z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [show dHx p 0 = 0 by simp [dHx, sP_zero hp]]; simpa using Np_nonneg p 0
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hN := Np_pos hp hz
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hx : |z.1| ^ (2 * k + 1) ≤ Np (k + 1) z ^ (2 * k + 1) :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_fst_le_Np hp z) _
  unfold dHx
  rw [e1, Hp_eq hp, ← Np_pow hp z, abs_div, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < Np (k + 1) z ^ (2 * (k + 1))),
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : (0 : ℝ) < Np (k + 1) z ^ 2 / 2)]
  rw [div_le_iff₀ (by positivity)]
  have h2 : 0 ≤ Np (k + 1) z ^ 2 := by positivity
  calc 2 * (Np (k + 1) z ^ 2 / 2) * |z.1| ^ (2 * k + 1) = Np (k + 1) z ^ 2 * |z.1| ^ (2 * k + 1) := by
        ring
    _ ≤ Np (k + 1) z ^ 2 * Np (k + 1) z ^ (2 * k + 1) := mul_le_mul_of_nonneg_left hx h2
    _ = Np (k + 1) z * Np (k + 1) z ^ (2 * (k + 1)) := by ring

lemma abs_dHy_le_Np (hp : 0 < p) (z : ℝ × ℝ) : |dHy p z| ≤ Np p z := by
  rw [dHy_eq_dHx_swap, ← Np_swap]; exact abs_dHx_le_Np hp _

lemma dHx_nonneg (hp : 0 < p) {z : ℝ × ℝ} (hx : 0 ≤ z.1) : 0 ≤ dHx p z := by
  unfold dHx
  have := Hp_nonneg hp z
  have := sP_nonneg p z
  positivity

lemma dHx_nonpos (hp : 0 < p) {z : ℝ × ℝ} (hx : z.1 ≤ 0) : dHx p z ≤ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  unfold dHx
  rw [e1]
  have h1 := Hp_nonneg hp z
  have h2 := sP_nonneg (k + 1) z
  have h3 : z.1 ^ (2 * k + 1) ≤ 0 := Odd.pow_nonpos ⟨k, rfl⟩ hx
  apply div_nonpos_of_nonpos_of_nonneg _ h2
  nlinarith

/-- Closed form of `∂ₓₓ H_p` exhibiting its sign. -/
lemma dHxx_eq (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) :
    dHxx p z = 2 * Hp p z * z.1 ^ (2 * p - 2) * (z.1 ^ (2 * p) + (2 * p - 1 : ℝ) * z.2 ^ (2 * p)) /
      sP p z ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hS : sP (k + 1) z ≠ 0 := (sP_pos hp hz).ne'
  have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
  have e3 : 4 * (k + 1) - 2 = 4 * k + 2 := by omega
  unfold dHxx
  simp only [e2, e3]
  simp only [sP] at hS ⊢
  push_cast
  field_simp
  ring

lemma dHxx_nonneg (hp : 0 < p) (z : ℝ × ℝ) : 0 ≤ dHxx p z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dHxx, Hp_zero hp]
  rw [dHxx_eq hp hz]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [e2]
  have h1 := Hp_nonneg hp z
  have h2 := even_pow_nonneg' z.1 k
  have h3 := even_pow_nonneg' z.1 (k + 1)
  have h4 := even_pow_nonneg' z.2 (k + 1)
  have h5 : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  positivity

lemma dHyy_nonneg (hp : 0 < p) (z : ℝ × ℝ) : 0 ≤ dHyy p z := by
  rw [dHyy_eq_dHxx_swap]; exact dHxx_nonneg hp _

/-- Convexity of `H_p` in the form `2|∂ₓ∂_y H_p| ≤ ∂ₓₓ H_p + ∂_yy H_p`. -/
lemma two_abs_dHxy_le (hp : 0 < p) (z : ℝ × ℝ) : 2 * |dHxy p z| ≤ dHxx p z + dHyy p z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dHxx, dHyy, dHxy, Hp_zero hp]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hSpos := sP_pos hp hz
  have hH := Hp_nonneg hp z
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
  have e3 : 4 * (k + 1) - 2 = 4 * k + 2 := by omega
  have hc : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith
  have a1 : z.1 ^ (2 * k) = (|z.1| ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, (even_two_mul k).pow_abs]
  have a2 : z.2 ^ (2 * k) = (|z.2| ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, (even_two_mul k).pow_abs]
  have a3 : z.1 ^ (4 * k + 2) = (|z.1| ^ k) ^ 4 * |z.1| ^ 2 := by
    rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, ← (even_two_mul (2 * k + 1)).pow_abs z.1]; ring
  have a4 : z.2 ^ (4 * k + 2) = (|z.2| ^ k) ^ 4 * |z.2| ^ 2 := by
    rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, ← (even_two_mul (2 * k + 1)).pow_abs z.2]; ring
  have a5 : |z.1| ^ (2 * k + 1) = (|z.1| ^ k) ^ 2 * |z.1| := by ring
  have a6 : |z.2| ^ (2 * k + 1) = (|z.2| ^ k) ^ 2 * |z.2| := by ring
  have hS : sP (k + 1) z = (|z.1| ^ k) ^ 2 * |z.1| ^ 2 + (|z.2| ^ k) ^ 2 * |z.2| ^ 2 := by
    unfold sP
    rw [← (even_two_mul (k + 1)).pow_abs z.1, ← (even_two_mul (k + 1)).pow_abs z.2]
    ring
  unfold dHxx dHyy dHxy
  simp only [e1, e2, e3]
  simp only [abs_neg, abs_mul, abs_div, abs_pow, abs_two, abs_of_nonneg hH, abs_of_nonneg hc,
    abs_of_pos hSpos]
  rw [a1, a2, a3, a4, a5, a6, hS]
  rw [hS] at hSpos
  have hS0 := hSpos.ne'
  rw [← sub_nonneg]
  convert (show (0 : ℝ) ≤ 2 * (Np (k + 1) z ^ 2 / 2) * ((|z.1| ^ k) ^ 4 * |z.1| ^ 2 +
      (|z.2| ^ k) ^ 4 * |z.2| ^ 2 + (2 * k + 1) * (|z.1| ^ k) ^ 2 * (|z.2| ^ k) ^ 2 * (|z.1| - |z.2|) ^ 2
      + 2 * (|z.1| ^ k) ^ 2 * (|z.2| ^ k) ^ 2 * |z.1| * |z.2|) /
      ((|z.1| ^ k) ^ 2 * |z.1| ^ 2 + (|z.2| ^ k) ^ 2 * |z.2| ^ 2) ^ 2 by positivity) using 1
  rw [Hp_eq hp]
  push_cast
  field_simp
  ring

end Derivatives

/-! ## Part C. The cutoff Hamiltonian `G(H_p)` and its rotation field -/

section Field

open scoped ContDiff

variable {p : ℕ}

/-- An admissible profile `g = G'` for the cutoff Hamiltonian `G ∘ H_p`: smooth, nonnegative,
vanishing on `(-∞, a]` (near energy zero) and on `[b, ∞)` with `0 < a`, `b < 1/2`
(near and above energy `1/2`). -/
structure Profile where
  g : ℝ → ℝ
  a : ℝ
  b : ℝ
  smooth : ContDiff ℝ ∞ g
  nonneg : ∀ E, 0 ≤ g E
  a_pos : 0 < a
  b_lt : b < 1 / 2
  eq_zero_of_le : ∀ E, E ≤ a → g E = 0
  eq_zero_of_ge : ∀ E, b ≤ E → g E = 0

namespace Profile

variable (P : Profile)

lemma differentiable : Differentiable ℝ P.g := P.smooth.differentiable (by simp)

lemma continuous_deriv : Continuous (deriv P.g) := P.smooth.continuous_deriv (by simp)

lemma deriv_eq_zero_of_lt {E : ℝ} (hE : E < P.a) : deriv P.g E = 0 := by
  have : P.g =ᶠ[nhds E] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hE] with x hx using P.eq_zero_of_le x (le_of_lt hx)
  rw [this.deriv_eq, deriv_const]

lemma deriv_eq_zero_of_gt {E : ℝ} (hE : P.b < E) : deriv P.g E = 0 := by
  have : P.g =ᶠ[nhds E] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hE] with x hx using P.eq_zero_of_ge x (le_of_lt hx)
  rw [this.deriv_eq, deriv_const]

end Profile

/-- The rotation field of the Hamiltonian `G ∘ H_p` with `G' = g`:
`v = g(H_p) · (-∂_y H_p, ∂ₓ H_p)`. -/
def rotField (p : ℕ) (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(g (Hp p z) * dHy p z), g (Hp p z) * dHx p z)

lemma continuous_sP (p : ℕ) : Continuous (sP p) := by
  unfold sP; fun_prop

lemma continuous_Hp (p : ℕ) : Continuous (Hp p) := by
  have h : Continuous fun z => sP p z ^ ((1 : ℝ) / p) :=
    (Real.continuous_rpow_const (by positivity)).comp (continuous_sP p)
  exact continuous_const.mul h

lemma contDiff_sP (p : ℕ) : ContDiff ℝ ∞ (sP p) := by
  unfold sP
  exact (contDiff_fst.pow _).add (contDiff_snd.pow _)

lemma contDiffAt_Hp (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (Hp p) z := by
  have h := ((contDiff_sP p).contDiffAt (x := z)).rpow_const_of_ne (p := (1 : ℝ) / p)
    (sP_pos hp hz).ne'
  exact contDiffAt_const.mul h

lemma contDiffAt_dHx (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (dHx p) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => 2 * Hp p w * w.1 ^ (2 * p - 1)) z :=
    (contDiffAt_const.mul (contDiffAt_Hp hp hz)).mul (contDiffAt_fst.pow _)
  exact h1.div ((contDiff_sP p).contDiffAt) (sP_pos hp hz).ne'

lemma contDiffAt_dHy (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (dHy p) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => 2 * Hp p w * w.2 ^ (2 * p - 1)) z :=
    (contDiffAt_const.mul (contDiffAt_Hp hp hz)).mul (contDiffAt_snd.pow _)
  exact h1.div ((contDiff_sP p).contDiffAt) (sP_pos hp hz).ne'

/-- The field vanishes where `H_p < a`, in particular near the origin. -/
lemma rotField_eq_zero_of_Hp_lt (P : Profile) {z : ℝ × ℝ} (hz : Hp p z < P.a) :
    rotField p P.g z = 0 := by
  simp [rotField, P.eq_zero_of_le _ hz.le]

/-- The field vanishes where `H_p > b`, in particular off `K_p`. -/
lemma rotField_eq_zero_of_Hp_gt (P : Profile) {z : ℝ × ℝ} (hz : P.b < Hp p z) :
    rotField p P.g z = 0 := by
  simp [rotField, P.eq_zero_of_ge _ hz.le]

/-- **Smoothness** of the rotation field. -/
theorem contDiff_rotField (hp : 0 < p) (P : Profile) : ContDiff ℝ ∞ (rotField p P.g) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have hev : rotField p P.g =ᶠ[nhds (0 : ℝ × ℝ)] fun _ => 0 := by
      have hopen : IsOpen {w : ℝ × ℝ | Hp p w < P.a} := isOpen_lt (continuous_Hp p) continuous_const
      have hmem : (0 : ℝ × ℝ) ∈ {w : ℝ × ℝ | Hp p w < P.a} := by
        show Hp p 0 < P.a; rw [Hp_zero hp]; exact P.a_pos
      filter_upwards [hopen.mem_nhds hmem] with w hw using rotField_eq_zero_of_Hp_lt P hw
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hg : ContDiffAt ℝ ∞ (fun w => P.g (Hp p w)) z :=
      P.smooth.contDiffAt.comp z (contDiffAt_Hp hp hz)
    exact ((hg.mul (contDiffAt_dHy hp hz)).neg).prodMk (hg.mul (contDiffAt_dHx hp hz))

/-- The field is supported in `{H_p ≤ b} ⊆ K_p`. -/
lemma support_rotField_subset (P : Profile) :
    Function.support (rotField p P.g) ⊆ {z | Hp p z ≤ P.b} := by
  intro z hz
  by_contra h
  exact hz (rotField_eq_zero_of_Hp_gt P (not_le.mp h))

lemma isCompact_Hp_le (hp : 0 < p) (c : ℝ) (hc : c ≤ 1 / 2) : IsCompact {z : ℝ × ℝ | Hp p z ≤ c} := by
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_le (continuous_Hp p) continuous_const)
  intro z hz
  have hN : Np p z ≤ 1 := (Hp_le_half_iff hp z).1 (le_trans hz hc)
  have h1 := abs_le.1 ((abs_fst_le_Np hp z).trans hN)
  have h2 := abs_le.1 ((abs_snd_le_Np hp z).trans hN)
  exact ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩

/-- The field has compact support. -/
theorem hasCompactSupport_rotField (hp : 0 < p) (P : Profile) : HasCompactSupport (rotField p P.g) := by
  apply HasCompactSupport.intro (isCompact_Hp_le hp P.b P.b_lt.le)
  intro z hz
  exact rotField_eq_zero_of_Hp_gt P (not_le.mp hz)

/-- The closed support of the field lies in `K_p ⊆ (-1,1)²`. -/
theorem tsupport_rotField_subset (P : Profile) :
    tsupport (rotField p P.g) ⊆ Kp p := by
  have hcl : IsClosed {z : ℝ × ℝ | Hp p z ≤ P.b} := isClosed_le (continuous_Hp p) continuous_const
  refine (closure_minimal (support_rotField_subset P) hcl).trans ?_
  intro z hz
  exact lt_of_le_of_lt hz P.b_lt

/-- `∂ₓ v` in closed form. -/
def dxField (p : ℕ) (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(deriv g (Hp p z) * dHx p z * dHy p z + g (Hp p z) * dHxy p z),
    deriv g (Hp p z) * dHx p z * dHx p z + g (Hp p z) * dHxx p z)

/-- `∂_y v` in closed form. -/
def dyField (p : ℕ) (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(deriv g (Hp p z) * dHy p z * dHy p z + g (Hp p z) * dHyy p z),
    deriv g (Hp p z) * dHy p z * dHx p z + g (Hp p z) * dHxy p z)

lemma hasDerivAt_rotField_x (hp : 0 < p) (P : Profile) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun x => rotField p P.g (x, y)) (dxField p P.g (x, y)) x := by
  have hG : HasDerivAt (fun x => P.g (Hp p (x, y))) (deriv P.g (Hp p (x, y)) * dHx p (x, y)) x :=
    (P.differentiable _).hasDerivAt.comp x (hasDerivAt_Hp_x hp hz)
  have h1 := (hG.mul (hasDerivAt_dHy_x hp hz)).neg
  have h2 := hG.mul (hasDerivAt_dHx_x hp hz)
  exact h1.prodMk h2

lemma hasDerivAt_rotField_y (hp : 0 < p) (P : Profile) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun y => rotField p P.g (x, y)) (dyField p P.g (x, y)) y := by
  have hG : HasDerivAt (fun y => P.g (Hp p (x, y))) (deriv P.g (Hp p (x, y)) * dHy p (x, y)) y :=
    (P.differentiable _).hasDerivAt.comp y (hasDerivAt_Hp_y hp hz)
  have h1 := (hG.mul (hasDerivAt_dHy_y hp hz)).neg
  have h2 := hG.mul (hasDerivAt_dHx_y hp hz)
  exact h1.prodMk h2

/-- The first column of the Jacobian matrix of `v` is `∂ₓ v`. -/
lemma fderiv_rotField_apply_e1 (hp : 0 < p) (P : Profile) {z : ℝ × ℝ} (hz : z ≠ 0) :
    fderiv ℝ (rotField p P.g) z (1, 0) = dxField p P.g z := by
  obtain ⟨x, y⟩ := z
  have hd : DifferentiableAt ℝ (rotField p P.g) (x, y) :=
    ((contDiff_rotField hp P).differentiable (by simp)) _
  have hc : HasDerivAt (fun t : ℝ => ((t, y) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h := hd.hasFDerivAt.comp_hasDerivAt x hc
  exact h.unique (hasDerivAt_rotField_x hp P hz)

/-- The second column of the Jacobian matrix of `v` is `∂_y v`. -/
lemma fderiv_rotField_apply_e2 (hp : 0 < p) (P : Profile) {z : ℝ × ℝ} (hz : z ≠ 0) :
    fderiv ℝ (rotField p P.g) z (0, 1) = dyField p P.g z := by
  obtain ⟨x, y⟩ := z
  have hd : DifferentiableAt ℝ (rotField p P.g) (x, y) :=
    ((contDiff_rotField hp P).differentiable (by simp)) _
  have hc : HasDerivAt (fun t : ℝ => ((x, t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have h := hd.hasFDerivAt.comp_hasDerivAt y hc
  exact h.unique (hasDerivAt_rotField_y hp P hz)

/-- **The field is divergence free**: `∂ₓ v₁ + ∂_y v₂ = 0`. -/
theorem divergence_rotField (hp : 0 < p) (P : Profile) (z : ℝ × ℝ) :
    (fderiv ℝ (rotField p P.g) z (1, 0)).1 + (fderiv ℝ (rotField p P.g) z (0, 1)).2 = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hev : rotField p P.g =ᶠ[nhds (0 : ℝ × ℝ)] fun _ => 0 := by
      have hopen : IsOpen {w : ℝ × ℝ | Hp p w < P.a} := isOpen_lt (continuous_Hp p) continuous_const
      have hmem : (0 : ℝ × ℝ) ∈ {w : ℝ × ℝ | Hp p w < P.a} := by
        show Hp p 0 < P.a; rw [Hp_zero hp]; exact P.a_pos
      filter_upwards [hopen.mem_nhds hmem] with w hw using rotField_eq_zero_of_Hp_lt P hw
    rw [hev.fderiv_eq]; simp
  rw [fderiv_rotField_apply_e1 hp P hz, fderiv_rotField_apply_e2 hp P hz]
  simp only [dxField, dyField]
  ring

/-! ### Matrix norms -/

/-- The sum of the absolute values of the four entries of the matrix of `L : ℝ² → ℝ²`.
It dominates the Frobenius norm and every operator norm (see `norm_le_entrySum`). -/
def entrySum (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ :=
  |(L (1, 0)).1| + |(L (0, 1)).1| + |(L (1, 0)).2| + |(L (0, 1)).2|

lemma entrySum_nonneg (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : 0 ≤ entrySum L := by
  unfold entrySum; positivity

/-- The operator norm (for the sup norm on `ℝ × ℝ`) is bounded by `entrySum`. -/
lemma norm_le_entrySum (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ‖L‖ ≤ entrySum L := by
  apply ContinuousLinearMap.opNorm_le_bound _ (entrySum_nonneg L)
  intro w
  have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have hL : L w = w.1 • L (1, 0) + w.2 • L (0, 1) := by
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
  have h1 : |w.1| ≤ ‖w‖ := by simpa using norm_fst_le w
  have h2 : |w.2| ≤ ‖w‖ := by simpa using norm_snd_le w
  rw [hL, Prod.norm_def]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs]
  have A := abs_nonneg (L (1, 0)).1
  have B := abs_nonneg (L (0, 1)).1
  have C := abs_nonneg (L (1, 0)).2
  have D := abs_nonneg (L (0, 1)).2
  unfold entrySum
  apply max_le
  · calc |w.1 * (L (1, 0)).1 + w.2 * (L (0, 1)).1|
        ≤ |w.1| * |(L (1, 0)).1| + |w.2| * |(L (0, 1)).1| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖w‖ * |(L (1, 0)).1| + ‖w‖ * |(L (0, 1)).1| := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg w]
  · calc |w.1 * (L (1, 0)).2 + w.2 * (L (0, 1)).2|
        ≤ |w.1| * |(L (1, 0)).2| + |w.2| * |(L (0, 1)).2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖w‖ * |(L (1, 0)).2| + ‖w‖ * |(L (0, 1)).2| := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg w]

/-- The Frobenius norm is bounded by `entrySum`. -/
lemma frobenius_le_entrySum (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    Real.sqrt ((L (1, 0)).1 ^ 2 + (L (0, 1)).1 ^ 2 + (L (1, 0)).2 ^ 2 + (L (0, 1)).2 ^ 2) ≤
      entrySum L := by
  rw [Real.sqrt_le_iff]
  refine ⟨entrySum_nonneg L, ?_⟩
  unfold entrySum
  have A := abs_nonneg (L (1, 0)).1
  have B := abs_nonneg (L (0, 1)).1
  have C := abs_nonneg (L (1, 0)).2
  have D := abs_nonneg (L (0, 1)).2
  rw [← sq_abs (L (1, 0)).1, ← sq_abs (L (0, 1)).1, ← sq_abs (L (1, 0)).2, ← sq_abs (L (0, 1)).2]
  nlinarith [mul_nonneg A B, mul_nonneg A C, mul_nonneg A D, mul_nonneg B C, mul_nonneg B D,
    mul_nonneg C D]

/-- The two one-dimensional integrands controlling the cost (horizontal and vertical). -/
def costX (p : ℕ) (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  |deriv g (Hp p z)| * dHx p z ^ 2 + g (Hp p z) * dHxx p z

def costY (p : ℕ) (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  |deriv g (Hp p z)| * dHy p z ^ 2 + g (Hp p z) * dHyy p z

/-- **Pointwise bound on the Jacobian** using convexity of `H_p`:
`|Dv| ≤ 2 (|g'(H)| (∂ₓH)² + g(H) ∂ₓₓH) + 2 (|g'(H)| (∂_yH)² + g(H) ∂_yyH)`. -/
lemma entrySum_fderiv_le (hp : 0 < p) (P : Profile) (z : ℝ × ℝ) :
    entrySum (fderiv ℝ (rotField p P.g) z) ≤ 2 * costX p P.g z + 2 * costY p P.g z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hev : rotField p P.g =ᶠ[nhds (0 : ℝ × ℝ)] fun _ => 0 := by
      have hopen : IsOpen {w : ℝ × ℝ | Hp p w < P.a} := isOpen_lt (continuous_Hp p) continuous_const
      have hmem : (0 : ℝ × ℝ) ∈ {w : ℝ × ℝ | Hp p w < P.a} := by
        show Hp p 0 < P.a; rw [Hp_zero hp]; exact P.a_pos
      filter_upwards [hopen.mem_nhds hmem] with w hw using rotField_eq_zero_of_Hp_lt P hw
    rw [hev.fderiv_eq]
    have h0 : Hp p 0 < P.a := by rw [Hp_zero hp]; exact P.a_pos
    simp [entrySum, costX, costY, P.eq_zero_of_le _ h0.le, P.deriv_eq_zero_of_lt h0]
  unfold entrySum
  rw [fderiv_rotField_apply_e1 hp P hz, fderiv_rotField_apply_e2 hp P hz]
  simp only [dxField, dyField, costX, costY]
  set G1 := P.g (Hp p z)
  set G2 := deriv P.g (Hp p z)
  have hG1 : 0 ≤ G1 := P.nonneg _
  have hxx := dHxx_nonneg hp z
  have hyy := dHyy_nonneg hp z
  have hxy := two_abs_dHxy_le hp z
  have e1 : |-(G2 * dHx p z * dHy p z + G1 * dHxy p z)| ≤
      |G2| * |dHx p z| * |dHy p z| + G1 * |dHxy p z| := by
    rw [abs_neg]
    calc _ ≤ |G2 * dHx p z * dHy p z| + |G1 * dHxy p z| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hG1]
  have e2 : |-(G2 * dHy p z * dHy p z + G1 * dHyy p z)| ≤ |G2| * dHy p z ^ 2 + G1 * dHyy p z := by
    rw [abs_neg]
    calc _ ≤ |G2 * dHy p z * dHy p z| + |G1 * dHyy p z| := abs_add_le _ _
      _ = _ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hG1, abs_of_nonneg hyy, ← sq_abs (dHy p z)]
        ring
  have e3 : |G2 * dHx p z * dHx p z + G1 * dHxx p z| ≤ |G2| * dHx p z ^ 2 + G1 * dHxx p z := by
    calc _ ≤ |G2 * dHx p z * dHx p z| + |G1 * dHxx p z| := abs_add_le _ _
      _ = _ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hG1, abs_of_nonneg hxx, ← sq_abs (dHx p z)]
        ring
  have e4 : |G2 * dHy p z * dHx p z + G1 * dHxy p z| ≤
      |G2| * |dHx p z| * |dHy p z| + G1 * |dHxy p z| := by
    calc _ ≤ |G2 * dHy p z * dHx p z| + |G1 * dHxy p z| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hG1]; ring
  have hcross : 2 * (|dHx p z| * |dHy p z|) ≤ dHx p z ^ 2 + dHy p z ^ 2 := by
    rw [← sq_abs (dHx p z), ← sq_abs (dHy p z)]
    nlinarith [sq_nonneg (|dHx p z| - |dHy p z|)]
  have hG2 := abs_nonneg G2
  have m1 : |G2| * (2 * (|dHx p z| * |dHy p z|)) ≤ |G2| * (dHx p z ^ 2 + dHy p z ^ 2) :=
    mul_le_mul_of_nonneg_left hcross hG2
  have m2 : G1 * (2 * |dHxy p z|) ≤ G1 * (dHxx p z + dHyy p z) := mul_le_mul_of_nonneg_left hxy hG1
  nlinarith [e1, e2, e3, e4, m1, m2]

end Field

/-! ## Part D. The uniform cost bound -/

section Cost

open scoped ContDiff

variable {p : ℕ}

lemma Hp_ge_half_of_one_le_abs_fst (hp : 0 < p) {z : ℝ × ℝ} (h : 1 ≤ |z.1|) : 1 / 2 ≤ Hp p z := by
  rw [Hp_eq hp]
  have := abs_fst_le_Np hp z
  nlinarith

lemma Hp_ge_half_of_one_le_abs_snd (hp : 0 < p) {z : ℝ × ℝ} (h : 1 ≤ |z.2|) : 1 / 2 ≤ Hp p z := by
  rw [Hp_eq hp]
  have := abs_snd_le_Np hp z
  nlinarith

lemma costX_nonneg (hp : 0 < p) (P : Profile) (z : ℝ × ℝ) : 0 ≤ costX p P.g z := by
  unfold costX
  have := P.nonneg (Hp p z)
  have := dHxx_nonneg hp z
  positivity

lemma costY_eq_costX_swap (p : ℕ) (g : ℝ → ℝ) (z : ℝ × ℝ) : costY p g z = costX p g z.swap := by
  simp only [costY, costX, Hp_swap, dHy_eq_dHx_swap, dHyy_eq_dHxx_swap]

lemma costY_nonneg (hp : 0 < p) (P : Profile) (z : ℝ × ℝ) : 0 ≤ costY p P.g z := by
  rw [costY_eq_costX_swap]; exact costX_nonneg hp P _

lemma costX_eq_zero_of_Hp_gt (P : Profile) {z : ℝ × ℝ} (h : P.b < Hp p z) : costX p P.g z = 0 := by
  simp [costX, P.eq_zero_of_ge _ h.le, P.deriv_eq_zero_of_gt h]

lemma costX_eq_zero_of_Hp_lt (P : Profile) {z : ℝ × ℝ} (h : Hp p z < P.a) : costX p P.g z = 0 := by
  simp [costX, P.eq_zero_of_le _ h.le, P.deriv_eq_zero_of_lt h]

lemma contDiffAt_dHxx (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (dHxx p) z := by
  have hS := (sP_pos hp hz).ne'
  have hsP : ContDiffAt ℝ ∞ (sP p) z := (contDiff_sP p).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => (2 * p - 1 : ℝ) * w.1 ^ (2 * p - 2)) z :=
    contDiffAt_const.mul (contDiffAt_fst.pow _)
  have h2 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => (2 * p - 2 : ℝ) * w.1 ^ (4 * p - 2)) z :=
    contDiffAt_const.mul (contDiffAt_fst.pow _)
  exact (contDiffAt_const.mul (contDiffAt_Hp hp hz)).mul
    ((h1.div hsP hS).sub (h2.div (hsP.pow 2) (pow_ne_zero 2 hS)))

/-- The horizontal cost density is continuous on the whole plane. -/
lemma continuous_costX (hp : 0 < p) (P : Profile) : Continuous (costX p P.g) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have hev : costX p P.g =ᶠ[nhds (0 : ℝ × ℝ)] fun _ => 0 := by
      have hopen : IsOpen {w : ℝ × ℝ | Hp p w < P.a} := isOpen_lt (continuous_Hp p) continuous_const
      have hmem : (0 : ℝ × ℝ) ∈ {w : ℝ × ℝ | Hp p w < P.a} := by
        show Hp p 0 < P.a; rw [Hp_zero hp]; exact P.a_pos
      filter_upwards [hopen.mem_nhds hmem] with w hw using costX_eq_zero_of_Hp_lt P hw
    exact continuousAt_const.congr hev.symm
  · have h1 : Continuous fun w => |deriv P.g (Hp p w)| :=
      continuous_abs.comp (P.continuous_deriv.comp (continuous_Hp p))
    have h2 : Continuous fun w => P.g (Hp p w) := P.smooth.continuous.comp (continuous_Hp p)
    exact (h1.continuousAt.mul ((contDiffAt_dHx hp hz).continuousAt.pow 2)).add
      (h2.continuousAt.mul (contDiffAt_dHxx hp hz).continuousAt)

lemma continuous_costY (hp : 0 < p) (P : Profile) : Continuous (costY p P.g) := by
  have : costY p P.g = costX p P.g ∘ Prod.swap := funext (costY_eq_costX_swap p P.g)
  rw [this]; exact (continuous_costX hp P).comp continuous_swap

/-- `|g'|` is integrable (it is continuous and supported in `[a,b]`). -/
lemma Profile.integrable_abs_deriv (P : Profile) : Integrable (fun E => |deriv P.g E|) := by
  apply Continuous.integrable_of_hasCompactSupport (continuous_abs.comp P.continuous_deriv)
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc P.a P.b))
  intro E hE
  simp only [mem_Icc, not_and_or, not_le] at hE
  rcases hE with h | h
  · show |deriv P.g E| = 0
    rw [P.deriv_eq_zero_of_lt h, abs_zero]
  · show |deriv P.g E| = 0
    rw [P.deriv_eq_zero_of_gt h, abs_zero]

/-- An interval integral of a nonnegative integrable function is bounded by its full integral. -/
lemma abs_intervalIntegral_le_integral {F : ℝ → ℝ} (hF : ∀ x, 0 ≤ F x) (hFi : Integrable F)
    (c d : ℝ) : |∫ x in c..d, F x| ≤ ∫ x, F x := by
  rcases le_total c d with h | h
  · rw [intervalIntegral.integral_of_le h,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc (fun x _ => hF x))]
    exact setIntegral_le_integral hFi (Filter.Eventually.of_forall hF)
  · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le h,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc (fun x _ => hF x))]
    exact setIntegral_le_integral hFi (Filter.Eventually.of_forall hF)

/-- **Cost on one horizontal line.**  For `y ≠ 0`,
`∫_{-1}^{1} (|g'(H)| (∂ₓH)² + g(H) ∂ₓₓH) dx ≤ 4 ∫ |g'|`.
Integration by parts turns `g(H) ∂ₓₓH` into `-g'(H) (∂ₓH)²`; then `|∂ₓH| ≤ 1` on the support and
the substitution `E = H(x,y)` on `x ≤ 0` and `x ≥ 0` give the bound. -/
lemma line_integral_costX_le (hp : 0 < p) (P : Profile) {y : ℝ} (hy : y ≠ 0) :
    ∫ x in (-1 : ℝ)..1, costX p P.g (x, y) ≤ 4 * ∫ E, |deriv P.g E| := by
  have hz : ∀ x : ℝ, ((x, y) : ℝ × ℝ) ≠ 0 := fun x h => hy (congrArg Prod.snd h)
  have cline : Continuous fun x : ℝ => ((x, y) : ℝ × ℝ) := continuous_id.prodMk continuous_const
  have cH : Continuous fun x : ℝ => Hp p (x, y) := (continuous_Hp p).comp cline
  have cdHx : Continuous fun x : ℝ => dHx p (x, y) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_dHx_x hp (hz x)).continuousAt
  have cdHxx : Continuous fun x : ℝ => dHxx p (x, y) :=
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := dHxx p)
      (f := fun t : ℝ => ((t, y) : ℝ × ℝ)) (x := x) (contDiffAt_dHxx hp (hz x)).continuousAt
      cline.continuousAt
  have cG : Continuous fun x : ℝ => P.g (Hp p (x, y)) := P.smooth.continuous.comp cH
  have cG' : Continuous fun x : ℝ => deriv P.g (Hp p (x, y)) := P.continuous_deriv.comp cH
  have cA : Continuous fun x : ℝ => |deriv P.g (Hp p (x, y))| * dHx p (x, y) ^ 2 :=
    (continuous_abs.comp cG').mul (cdHx.pow 2)
  have cB : Continuous fun x : ℝ => P.g (Hp p (x, y)) * dHxx p (x, y) := cG.mul cdHxx
  have cC : Continuous fun x : ℝ => deriv P.g (Hp p (x, y)) * dHx p (x, y) * dHx p (x, y) :=
    (cG'.mul cdHx).mul cdHx
  have cD : Continuous fun x : ℝ => |deriv P.g (Hp p (x, y))| * |dHx p (x, y)| :=
    (continuous_abs.comp cG').mul (continuous_abs.comp cdHx)
  -- integration by parts
  have hFTC : ∫ x in (-1 : ℝ)..1, (deriv P.g (Hp p (x, y)) * dHx p (x, y) * dHx p (x, y) +
      P.g (Hp p (x, y)) * dHxx p (x, y)) = 0 := by
    have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun x => P.g (Hp p (x, y)) * dHx p (x, y))
        (deriv P.g (Hp p (x, y)) * dHx p (x, y) * dHx p (x, y) +
          P.g (Hp p (x, y)) * dHxx p (x, y)) x := by
      intro x _
      have hG : HasDerivAt (fun x => P.g (Hp p (x, y))) (deriv P.g (Hp p (x, y)) * dHx p (x, y)) x :=
        (P.differentiable _).hasDerivAt.comp x (hasDerivAt_Hp_x hp (hz x))
      exact hG.mul (hasDerivAt_dHx_x hp (hz x))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((cC.add cB).intervalIntegrable _ _)]
    have h1 : P.g (Hp p (1, y)) = 0 :=
      P.eq_zero_of_ge _ (P.b_lt.le.trans (Hp_ge_half_of_one_le_abs_fst hp (by simp)))
    have h2 : P.g (Hp p (-1, y)) = 0 :=
      P.eq_zero_of_ge _ (P.b_lt.le.trans (Hp_ge_half_of_one_le_abs_fst hp (by simp)))
    simp [h1, h2]
  rw [intervalIntegral.integral_add (cC.intervalIntegrable _ _) (cB.intervalIntegrable _ _)] at hFTC
  have hCA : -∫ x in (-1 : ℝ)..1, deriv P.g (Hp p (x, y)) * dHx p (x, y) * dHx p (x, y) ≤
      ∫ x in (-1 : ℝ)..1, |deriv P.g (Hp p (x, y))| * dHx p (x, y) ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on (by norm_num) (cC.neg.intervalIntegrable _ _)
      (cA.intervalIntegrable _ _)
    intro x _
    have e : -(deriv P.g (Hp p (x, y)) * dHx p (x, y) * dHx p (x, y)) =
        (-deriv P.g (Hp p (x, y))) * dHx p (x, y) ^ 2 := by ring
    rw [Pi.neg_apply, e]
    exact mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)
  -- `|∂ₓH| ≤ 1` where `g'(H) ≠ 0`
  have hAD : ∫ x in (-1 : ℝ)..1, |deriv P.g (Hp p (x, y))| * dHx p (x, y) ^ 2 ≤
      ∫ x in (-1 : ℝ)..1, |deriv P.g (Hp p (x, y))| * |dHx p (x, y)| := by
    apply intervalIntegral.integral_mono_on (by norm_num) (cA.intervalIntegrable _ _)
      (cD.intervalIntegrable _ _)
    intro x _
    by_cases h : P.b < Hp p (x, y)
    · simp [P.deriv_eq_zero_of_gt h]
    · have hH : Hp p (x, y) < 1 / 2 := lt_of_le_of_lt (not_lt.mp h) P.b_lt
      have hN : Np p (x, y) < 1 := (Hp_lt_half_iff hp _).1 hH
      have hd : |dHx p (x, y)| ≤ 1 := (abs_dHx_le_Np hp _).trans hN.le
      have : dHx p (x, y) ^ 2 ≤ |dHx p (x, y)| := by
        rw [← sq_abs]; nlinarith [abs_nonneg (dHx p (x, y))]
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  -- split at `0` and substitute `E = H_p(x,y)` on each half
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (cD.intervalIntegrable (μ := volume) (-1) 0) (cD.intervalIntegrable (μ := volume) 0 1))
  have hsubst : ∀ c d : ℝ, ∫ x in c..d, |deriv P.g (Hp p (x, y))| * dHx p (x, y) =
      ∫ E in Hp p (c, y)..Hp p (d, y), |deriv P.g E| := fun c d =>
    intervalIntegral.integral_comp_mul_deriv (f := fun x => Hp p (x, y))
      (f' := fun x => dHx p (x, y)) (g := fun E => |deriv P.g E|)
      (fun x _ => hasDerivAt_Hp_x hp (hz x)) cdHx.continuousOn (continuous_abs.comp P.continuous_deriv)
  have hR : ∫ x in (0 : ℝ)..1, |deriv P.g (Hp p (x, y))| * |dHx p (x, y)| ≤ ∫ E, |deriv P.g E| := by
    have e : ∫ x in (0 : ℝ)..1, |deriv P.g (Hp p (x, y))| * |dHx p (x, y)| =
        ∫ x in (0 : ℝ)..1, |deriv P.g (Hp p (x, y))| * dHx p (x, y) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      simp only [abs_of_nonneg (dHx_nonneg hp (show 0 ≤ ((x, y) : ℝ × ℝ).1 from hx.1))]
    rw [e, hsubst]
    exact (le_abs_self _).trans (abs_intervalIntegral_le_integral (fun _ => abs_nonneg _)
      P.integrable_abs_deriv _ _)
  have hL : ∫ x in (-1 : ℝ)..0, |deriv P.g (Hp p (x, y))| * |dHx p (x, y)| ≤ ∫ E, |deriv P.g E| := by
    have e : ∫ x in (-1 : ℝ)..0, |deriv P.g (Hp p (x, y))| * |dHx p (x, y)| =
        -∫ x in (-1 : ℝ)..0, |deriv P.g (Hp p (x, y))| * dHx p (x, y) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      simp only [abs_of_nonpos (dHx_nonpos hp (show ((x, y) : ℝ × ℝ).1 ≤ 0 from hx.2))]
      ring
    rw [e, hsubst]
    exact (neg_le_abs _).trans (abs_intervalIntegral_le_integral (fun _ => abs_nonneg _)
      P.integrable_abs_deriv _ _)
  have hF : ∫ x in (-1 : ℝ)..1, costX p P.g (x, y) =
      ∫ x in (-1 : ℝ)..1, (|deriv P.g (Hp p (x, y))| * dHx p (x, y) ^ 2 +
        P.g (Hp p (x, y)) * dHxx p (x, y)) := rfl
  rw [intervalIntegral.integral_add (cA.intervalIntegrable _ _) (cB.intervalIntegrable _ _)] at hF
  linarith

/-- **Horizontal part of the cost**: `∫_{ℝ²} (|g'(H)| (∂ₓH)² + g(H) ∂ₓₓH) ≤ 8 ∫ |g'|`. -/
theorem lintegral_costX_le (hp : 0 < p) (P : Profile) :
    ∫⁻ z, ENNReal.ofReal (costX p P.g z) ≤ ENNReal.ofReal (8 * ∫ E, |deriv P.g E|) := by
  have hmeas : Measurable fun z => ENNReal.ofReal (costX p P.g z) :=
    ENNReal.measurable_ofReal.comp (continuous_costX hp P).measurable
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmeas.aemeasurable]
  set c := ∫ E, |deriv P.g E| with hc_def
  have hc : 0 ≤ c := integral_nonneg (fun E => abs_nonneg _)
  have hinner : ∀ y : ℝ, y ≠ 0 → ∫⁻ x, ENNReal.ofReal (costX p P.g (x, y)) ≤
      (Ioo (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (4 * c)) y := by
    intro y hy
    by_cases hy1 : y ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hy1]
      have hsupp : Function.support (fun x => ENNReal.ofReal (costX p P.g (x, y))) ⊆ Ioc (-1) 1 := by
        intro x hx
        by_contra hx'
        apply hx
        have h1 : 1 ≤ |x| := by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx'
          rcases hx' with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        show ENNReal.ofReal (costX p P.g (x, y)) = 0
        rw [costX_eq_zero_of_Hp_gt P (lt_of_lt_of_le P.b_lt (Hp_ge_half_of_one_le_abs_fst hp h1))]
        simp
      rw [← setLIntegral_eq_of_support_subset hsupp]
      have hcont : Continuous fun x : ℝ => costX p P.g (x, y) :=
        (continuous_costX hp P).comp (continuous_id.prodMk continuous_const)
      rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall (fun x => costX_nonneg hp P _))]
      apply ENNReal.ofReal_le_ofReal
      rw [← intervalIntegral.integral_of_le (by norm_num)]
      exact line_integral_costX_le hp P hy
    · rw [indicator_of_notMem hy1]
      have h1 : 1 ≤ |y| := by
        simp only [mem_Ioo, not_and_or, not_lt] at hy1
        rcases hy1 with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have h0 : ∀ x, costX p P.g (x, y) = 0 := fun x =>
        costX_eq_zero_of_Hp_gt P (lt_of_lt_of_le P.b_lt (Hp_ge_half_of_one_le_abs_snd hp h1))
      simp [h0]
  calc ∫⁻ y, ∫⁻ x, ENNReal.ofReal (costX p P.g (x, y))
      ≤ ∫⁻ y, (Ioo (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (4 * c)) y := by
        apply lintegral_mono_ae
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := 0))] with y hy
        exact hinner y hy
    _ = ENNReal.ofReal (4 * c) * volume (Ioo (-1 : ℝ) 1) :=
        lintegral_indicator_const measurableSet_Ioo _
    _ = ENNReal.ofReal (8 * c) := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- **Uniform cost of the smooth rotation field** (paper, §Realization and cost):
for every `p ≥ 1` and every admissible profile `g = G'`,
`∫_{ℝ²} |D v| ≤ 32 ∫ |g'|`, where `|D v|` is the sum of the absolute values of the four entries
of the Jacobian matrix (which dominates the operator and Frobenius norms).  The bound is uniform
in `p` and in the thinness of the discarded energy bands. -/
theorem lintegral_entrySum_fderiv_rotField_le (hp : 0 < p) (P : Profile) :
    ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z)) ≤
      ENNReal.ofReal (32 * ∫ E, |deriv P.g E|) := by
  set c := ∫ E, |deriv P.g E| with hc_def
  have hc : 0 ≤ c := integral_nonneg (fun E => abs_nonneg _)
  have hX := lintegral_costX_le hp P
  have hmX : Measurable fun z => ENNReal.ofReal (costX p P.g z) :=
    ENNReal.measurable_ofReal.comp (continuous_costX hp P).measurable
  have hmY : Measurable fun z => ENNReal.ofReal (costY p P.g z) :=
    ENNReal.measurable_ofReal.comp (continuous_costY hp P).measurable
  have hY : ∫⁻ z, ENNReal.ofReal (costY p P.g z) = ∫⁻ z, ENNReal.ofReal (costX p P.g z) := by
    simp_rw [costY_eq_costX_swap]
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_swap (fun z => ENNReal.ofReal (costX p P.g z))
  calc ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z))
      ≤ ∫⁻ z, (2 * ENNReal.ofReal (costX p P.g z) + 2 * ENNReal.ofReal (costY p P.g z)) := by
        apply lintegral_mono
        intro z
        calc ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z))
            ≤ ENNReal.ofReal (2 * costX p P.g z + 2 * costY p P.g z) :=
              ENNReal.ofReal_le_ofReal (entrySum_fderiv_le hp P z)
          _ = _ := by
              rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (costX_nonneg hp P z))
                (mul_nonneg zero_le_two (costY_nonneg hp P z)), ENNReal.ofReal_mul zero_le_two,
                ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ ≤ 2 * ENNReal.ofReal (8 * c) + 2 * ENNReal.ofReal (8 * c) := by
        rw [lintegral_add_left (hmX.const_mul 2), lintegral_const_mul _ hmX,
          lintegral_const_mul _ hmY, hY]
        rw [← hc_def] at hX
        gcongr
    _ = ENNReal.ofReal (32 * c) := by
        have h8 : 0 ≤ 2 * (8 * c) := mul_nonneg zero_le_two (mul_nonneg (by norm_num) hc)
        rw [show (32 : ℝ) * c = 2 * (8 * c) + 2 * (8 * c) by ring, ENNReal.ofReal_add h8 h8,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

end Cost

/-! ## Part E. The flow of the rotation field and the exact quarter-turn -/

section Flow

open scoped ContDiff
open Real

variable {p : ℕ}

/-- The unit vector `(cos θ, sin θ)`. -/
def uvec (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- The angular profile `f(θ) = H_p(cos θ, sin θ)`. -/
def fθ (p : ℕ) (θ : ℝ) : ℝ := Hp p (uvec θ)

lemma uvec_add_pi_div_two (θ : ℝ) : uvec (θ + π / 2) = rot90 (uvec θ) := by
  simp [uvec, rot90, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

lemma uvec_ne_zero (θ : ℝ) : uvec θ ≠ 0 := by
  intro h
  have h1 : Real.cos θ = 0 := congrArg Prod.fst h
  have h2 : Real.sin θ = 0 := congrArg Prod.snd h
  have := Real.cos_sq_add_sin_sq θ
  rw [h1, h2] at this; norm_num at this

lemma fθ_add_pi_div_two (p : ℕ) (θ : ℝ) : fθ p (θ + π / 2) = fθ p θ := by
  simp only [fθ, uvec_add_pi_div_two, Hp_rot90]

lemma fθ_le_half (hp : 0 < p) (θ : ℝ) : fθ p θ ≤ 1 / 2 := by
  rw [fθ, Hp_le_half_iff hp, ← pow_le_pow_iff_left₀ (Np_nonneg _ _) zero_le_one (by omega : 2 * p ≠ 0),
    Np_pow hp, one_pow]
  have h1 : Real.cos θ ^ (2 * p) ≤ Real.cos θ ^ 2 := by
    rw [pow_mul]; exact pow_le_of_le_one (sq_nonneg _) (Real.cos_sq_le_one θ) (by omega)
  have h2 : Real.sin θ ^ (2 * p) ≤ Real.sin θ ^ 2 := by
    rw [pow_mul]; exact pow_le_of_le_one (sq_nonneg _) (Real.sin_sq_le_one θ) (by omega)
  have := Real.cos_sq_add_sin_sq θ
  show Real.cos θ ^ (2 * p) + Real.sin θ ^ (2 * p) ≤ 1
  linarith

lemma quarter_le_fθ (hp : 0 < p) (θ : ℝ) : 1 / 4 ≤ fθ p θ := by
  rw [fθ, Hp_eq hp]
  have h1 := abs_fst_le_Np hp (uvec θ)
  have h2 := abs_snd_le_Np hp (uvec θ)
  have c1 : Real.cos θ ^ 2 ≤ Np p (uvec θ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have c2 : Real.sin θ ^ 2 ≤ Np p (uvec θ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have := Real.cos_sq_add_sin_sq θ
  linarith

lemma fθ_pos (hp : 0 < p) (θ : ℝ) : 0 < fθ p θ := lt_of_lt_of_le (by norm_num) (quarter_le_fθ hp θ)

lemma continuous_uvec : Continuous uvec := Real.continuous_cos.prodMk Real.continuous_sin

lemma continuous_fθ (p : ℕ) : Continuous (fθ p) := (continuous_Hp p).comp continuous_uvec

lemma hasDerivAt_uvec (θ : ℝ) : HasDerivAt uvec (-Real.sin θ, Real.cos θ) θ :=
  (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)

/-- The Fréchet derivative of `H_p` away from the origin is `w ↦ w₁ ∂ₓH + w₂ ∂_yH`. -/
lemma hasFDerivAt_Hp (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) :
    HasFDerivAt (Hp p) (fderiv ℝ (Hp p) z) z :=
  ((contDiffAt_Hp hp hz).differentiableAt (by simp)).hasFDerivAt

lemma fderiv_Hp_apply (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) (w : ℝ × ℝ) :
    fderiv ℝ (Hp p) z w = w.1 * dHx p z + w.2 * dHy p z := by
  obtain ⟨x, y⟩ := z
  have e1 : fderiv ℝ (Hp p) (x, y) (1, 0) = dHx p (x, y) := by
    have hc : HasDerivAt (fun t : ℝ => ((t, y) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have h := (hasFDerivAt_Hp hp hz).comp_hasDerivAt x hc
    exact h.unique (hasDerivAt_Hp_x hp hz)
  have e2 : fderiv ℝ (Hp p) (x, y) (0, 1) = dHy p (x, y) := by
    have hc : HasDerivAt (fun t : ℝ => ((x, t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have h := (hasFDerivAt_Hp hp hz).comp_hasDerivAt y hc
    exact h.unique (hasDerivAt_Hp_y hp hz)
  have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, e1, e2, smul_eq_mul, smul_eq_mul]

/-- The derivative of the angular profile. -/
def dfθ (p : ℕ) (θ : ℝ) : ℝ := -Real.sin θ * dHx p (uvec θ) + Real.cos θ * dHy p (uvec θ)

lemma hasDerivAt_fθ (hp : 0 < p) (θ : ℝ) : HasDerivAt (fθ p) (dfθ p θ) θ := by
  have h := (hasFDerivAt_Hp hp (uvec_ne_zero θ)).comp_hasDerivAt θ (hasDerivAt_uvec θ)
  rw [fderiv_Hp_apply hp (uvec_ne_zero θ)] at h
  exact h

/-- Euler's identity on the unit circle: `cos θ ∂ₓH + sin θ ∂_yH = 2 f(θ)`. -/
lemma euler_uvec (hp : 0 < p) (θ : ℝ) :
    Real.cos θ * dHx p (uvec θ) + Real.sin θ * dHy p (uvec θ) = 2 * fθ p θ :=
  euler_Hp hp (uvec θ)

/-- In the frame `(uvec, uvec^⊥)`, `J∇H(uvec) = -f' uvec + 2 f uvec^⊥` (first component). -/
lemma frame_fst (hp : 0 < p) (θ : ℝ) :
    dfθ p θ * Real.cos θ + 2 * fθ p θ * Real.sin θ = dHy p (uvec θ) := by
  unfold dfθ
  linear_combination (-Real.sin θ) * euler_uvec hp θ + dHy p (uvec θ) * Real.cos_sq_add_sin_sq θ

/-- In the frame `(uvec, uvec^⊥)`, `J∇H(uvec) = -f' uvec + 2 f uvec^⊥` (second component). -/
lemma frame_snd (hp : 0 < p) (θ : ℝ) :
    -(dfθ p θ * Real.sin θ) + 2 * fθ p θ * Real.cos θ = dHx p (uvec θ) := by
  unfold dfθ
  linear_combination (-Real.cos θ) * euler_uvec hp θ + dHx p (uvec θ) * Real.cos_sq_add_sin_sq θ

lemma sP_smul (p : ℕ) (c : ℝ) (z : ℝ × ℝ) : sP p (c • z) = c ^ (2 * p) * sP p z := by
  simp only [sP, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]; ring

/-- Degree-one homogeneity of `∂ₓH_p`. -/
lemma dHx_smul (hp : 0 < p) {c : ℝ} (hc : c ≠ 0) (z : ℝ × ℝ) : dHx p (c • z) = c * dHx p z := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  unfold dHx
  rw [Hp_smul hp, sP_smul, e1]
  simp only [Prod.smul_fst, smul_eq_mul, mul_pow]
  rcases eq_or_ne (sP (k + 1) z) 0 with h | h
  · simp [h]
  · field_simp
    ring

lemma dHy_smul (hp : 0 < p) {c : ℝ} (hc : c ≠ 0) (z : ℝ × ℝ) : dHy p (c • z) = c * dHy p z := by
  rw [dHy_eq_dHx_swap, dHy_eq_dHx_swap, show (c • z).swap = c • z.swap from rfl, dHx_smul hp hc]

/-! ### Angular time and its inverse -/

/-- The angular time `τ(θ) = ∫₀^θ dφ / (2 f(φ))` needed by the flow of `H_p` to turn from angle `0`
to angle `θ`. -/
def τ (p : ℕ) (θ : ℝ) : ℝ := ∫ φ in (0 : ℝ)..θ, 1 / (2 * fθ p φ)

/-- The quarter period `T_p = τ(π/2)`. -/
def Tq (p : ℕ) : ℝ := τ p (π / 2)

lemma continuous_inv_fθ (hp : 0 < p) : Continuous fun φ => 1 / (2 * fθ p φ) :=
  continuous_const.div (continuous_const.mul (continuous_fθ p))
    (fun φ => by have := fθ_pos hp φ; positivity)

lemma hasDerivAt_τ (hp : 0 < p) (θ : ℝ) : HasDerivAt (τ p) (1 / (2 * fθ p θ)) θ :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_inv_fθ hp).intervalIntegrable _ _)
    ((continuous_inv_fθ hp).stronglyMeasurableAtFilter _ _) (continuous_inv_fθ hp).continuousAt

lemma continuous_τ (hp : 0 < p) : Continuous (τ p) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_τ hp θ).continuousAt

lemma τ_strictMono (hp : 0 < p) : StrictMono (τ p) := by
  apply strictMono_of_deriv_pos
  intro θ
  rw [(hasDerivAt_τ hp θ).deriv]
  have := fθ_pos hp θ
  positivity

lemma τ_add_pi_div_two (hp : 0 < p) (θ : ℝ) : τ p (θ + π / 2) = τ p θ + Tq p := by
  have hint := continuous_inv_fθ (p := p) hp
  unfold τ Tq
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2) (hint.intervalIntegrable _ _)
    (hint.intervalIntegrable _ _)]
  have : ∫ φ in (π / 2)..(θ + π / 2), 1 / (2 * fθ p φ) = ∫ φ in (0 : ℝ)..θ, 1 / (2 * fθ p φ) := by
    have h := intervalIntegral.integral_comp_add_right (fun φ => 1 / (2 * fθ p φ)) (π / 2)
      (a := 0) (b := θ)
    simp only [zero_add] at h
    rw [← h]
    congr 1
    funext φ
    rw [fθ_add_pi_div_two]
  rw [this, add_comm]
  rfl

lemma le_τ (hp : 0 < p) {θ : ℝ} (hθ : 0 ≤ θ) : θ ≤ τ p θ := by
  have h := intervalIntegral.integral_mono_on hθ (continuous_const.intervalIntegrable (μ := volume) 0 θ)
    ((continuous_inv_fθ hp).intervalIntegrable 0 θ) (f := fun _ => (1 : ℝ))
    (fun φ _ => by
      have h1 := fθ_le_half hp φ
      have h2 := fθ_pos hp φ
      rw [le_div_iff₀ (by positivity)]; linarith)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
  exact h

lemma τ_le (hp : 0 < p) {θ : ℝ} (hθ : θ ≤ 0) : τ p θ ≤ θ := by
  have h := intervalIntegral.integral_mono_on hθ (continuous_const.intervalIntegrable (μ := volume) θ 0)
    ((continuous_inv_fθ hp).intervalIntegrable θ 0) (f := fun _ => (1 : ℝ))
    (fun φ _ => by
      have h1 := fθ_le_half hp φ
      have h2 := fθ_pos hp φ
      rw [le_div_iff₀ (by positivity)]; linarith)
  unfold τ
  rw [intervalIntegral.integral_symm]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  linarith

lemma τ_surjective (hp : 0 < p) : Function.Surjective (τ p) := by
  apply (continuous_τ hp).surjective
  · exact Filter.tendsto_atTop_mono' Filter.atTop
      (Filter.eventually_atTop.2 ⟨0, fun θ hθ => le_τ hp hθ⟩) Filter.tendsto_id
  · exact Filter.tendsto_atBot_mono' Filter.atBot
      (Filter.eventually_atBot.2 ⟨0, fun θ hθ => τ_le hp hθ⟩) Filter.tendsto_id

lemma Tq_pos (hp : 0 < p) : 0 < Tq p :=
  lt_of_lt_of_le (by positivity) (le_τ hp (by positivity : (0 : ℝ) ≤ π / 2))

/-- The quarter period is at most `π`. -/
lemma Tq_le_pi (hp : 0 < p) : Tq p ≤ π := by
  have h := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ π / 2)
    ((continuous_inv_fθ hp).intervalIntegrable (μ := volume) 0 (π / 2))
    (continuous_const.intervalIntegrable 0 (π / 2)) (g := fun _ => (2 : ℝ))
    (fun φ _ => by
      have h1 := quarter_le_fθ hp φ
      rw [div_le_iff₀ (by linarith)]; linarith)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  unfold Tq τ
  linarith

/-- The inverse `Θ = τ⁻¹` of the angular time. -/
def Θ (p : ℕ) (s : ℝ) : ℝ := Function.invFun (τ p) s

lemma τ_Θ (hp : 0 < p) (s : ℝ) : τ p (Θ p s) = s := Function.invFun_eq (τ_surjective hp s)

lemma Θ_τ (hp : 0 < p) (θ : ℝ) : Θ p (τ p θ) = θ :=
  Function.leftInverse_invFun (τ_strictMono hp).injective θ

lemma continuous_Θ (hp : 0 < p) : Continuous (Θ p) := by
  set e := StrictMono.orderIsoOfSurjective (τ p) (τ_strictMono hp) (τ_surjective hp)
  have : Θ p = ⇑e.symm := by
    funext s
    have h1 : τ p (e.symm s) = s := by
      have := e.apply_symm_apply s
      rwa [StrictMono.coe_orderIsoOfSurjective] at this
    rw [← h1, Θ_τ hp, h1]
  rw [this]; exact e.symm.continuous

lemma hasDerivAt_Θ (hp : 0 < p) (s : ℝ) : HasDerivAt (Θ p) (2 * fθ p (Θ p s)) s := by
  have h := HasDerivAt.of_local_left_inverse (continuous_Θ hp).continuousAt (hasDerivAt_τ hp (Θ p s))
    (by have := fθ_pos hp (Θ p s); positivity) (Filter.Eventually.of_forall (τ_Θ hp))
  rwa [one_div, inv_inv] at h

lemma Θ_add_Tq (hp : 0 < p) (s : ℝ) : Θ p (s + Tq p) = Θ p s + π / 2 := by
  have : s + Tq p = τ p (Θ p s + π / 2) := by rw [τ_add_pi_div_two hp, τ_Θ hp]
  rw [this, Θ_τ hp]

/-! ### The explicit flow -/

/-- The point with energy `E` on the ray of angle `θ`: `√(E/f(θ)) (cos θ, sin θ)`. -/
def rayPt (p : ℕ) (E θ : ℝ) : ℝ × ℝ := Real.sqrt (E / fθ p θ) • uvec θ

lemma Hp_rayPt (hp : 0 < p) {E : ℝ} (hE : 0 ≤ E) (θ : ℝ) : Hp p (rayPt p E θ) = E := by
  have hf := fθ_pos hp θ
  rw [rayPt, Hp_smul hp, Real.sq_sqrt (div_nonneg hE hf.le)]
  change E / fθ p θ * fθ p θ = E
  field_simp

/-- Polar angle of a point of the plane (`Complex.arg`). -/
def angle (z : ℝ × ℝ) : ℝ := Complex.arg (⟨z.1, z.2⟩ : ℂ)

/-- Euclidean modulus of a point of the plane. -/
def eucl (z : ℝ × ℝ) : ℝ := ‖(⟨z.1, z.2⟩ : ℂ)‖

lemma eucl_smul_uvec_angle (z : ℝ × ℝ) : eucl z • uvec (angle z) = z := by
  ext
  · show ‖(⟨z.1, z.2⟩ : ℂ)‖ * Real.cos (Complex.arg ⟨z.1, z.2⟩) = z.1
    rw [Complex.norm_mul_cos_arg]
  · show ‖(⟨z.1, z.2⟩ : ℂ)‖ * Real.sin (Complex.arg ⟨z.1, z.2⟩) = z.2
    rw [Complex.norm_mul_sin_arg]

lemma Hp_eq_eucl_sq (hp : 0 < p) (z : ℝ × ℝ) : Hp p z = eucl z ^ 2 * fθ p (angle z) := by
  conv_lhs => rw [← eucl_smul_uvec_angle z]
  rw [Hp_smul hp]; rfl

lemma rayPt_angle (hp : 0 < p) (z : ℝ × ℝ) : rayPt p (Hp p z) (angle z) = z := by
  have hf := fθ_pos hp (angle z)
  have hr : 0 ≤ eucl z := norm_nonneg _
  rw [rayPt, Hp_eq_eucl_sq hp, mul_div_assoc, div_self hf.ne', mul_one, Real.sqrt_sq hr,
    eucl_smul_uvec_angle]

lemma rot90_smul (c : ℝ) (w : ℝ × ℝ) : rot90 (c • w) = c • rot90 w := by
  ext <;> simp [rot90]

lemma dHx_zero (hp : 0 < p) : dHx p 0 = 0 := by simp [dHx, Hp_zero hp]

lemma dHy_zero (hp : 0 < p) : dHy p 0 = 0 := by simp [dHy, Hp_zero hp]

lemma rotField_zero (hp : 0 < p) (g : ℝ → ℝ) : rotField p g 0 = 0 := by
  simp [rotField, dHx_zero hp, dHy_zero hp]

/-- `∂_θ` of the energy-`E` ray point: `J∇H/(2f)`. -/
lemma hasDerivAt_rayPt (hp : 0 < p) {E : ℝ} (hE : 0 < E) (θ : ℝ) :
    HasDerivAt (rayPt p E)
      ((1 / (2 * fθ p θ)) • ((-(dHy p (rayPt p E θ)), dHx p (rayPt p E θ)) : ℝ × ℝ)) θ := by
  have hf := fθ_pos hp θ
  have hl0 : 0 < Real.sqrt (E / fθ p θ) := Real.sqrt_pos.2 (div_pos hE hf)
  have hl2 : Real.sqrt (E / fθ p θ) ^ 2 = E / fθ p θ := Real.sq_sqrt (div_pos hE hf).le
  have h1 : HasDerivAt (fun θ => E / fθ p θ) ((0 * fθ p θ - E * dfθ p θ) / fθ p θ ^ 2) θ :=
    (hasDerivAt_const θ E).div (hasDerivAt_fθ hp θ) hf.ne'
  have h2 := h1.sqrt (div_pos hE hf).ne'
  have h3 := h2.smul (hasDerivAt_uvec θ)
  refine h3.congr_deriv ?_
  have hfr := frame_fst hp θ
  have hsn := frame_snd hp θ
  rw [rayPt, dHx_smul hp hl0.ne', dHy_smul hp hl0.ne']
  generalize Real.sqrt (E / fθ p θ) = l at hl0 hl2 ⊢
  have hE' : E = l ^ 2 * fθ p θ := by rw [hl2]; field_simp
  subst hE'
  rw [← hfr, ← hsn]
  ext
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, uvec]
    field_simp
    ring
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, uvec]
    field_simp
    ring

/-- **The explicit flow** of `v = g(H_p)·(-∂_yH_p, ∂ₓH_p)`: the point `z` keeps its energy
`E = H_p(z)` and its angular time `τ` advances at the constant rate `g(E)`. -/
def flow (p : ℕ) (g : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  rayPt p (Hp p z) (Θ p (τ p (angle z) + g (Hp p z) * t))

lemma flow_zero (hp : 0 < p) (g : ℝ → ℝ) (z : ℝ × ℝ) : flow p g 0 z = z := by
  simp only [flow, mul_zero, add_zero, Θ_τ hp, rayPt_angle hp]

/-- Conservation of energy along the flow. -/
lemma Hp_flow (hp : 0 < p) (g : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : Hp p (flow p g t z) = Hp p z :=
  Hp_rayPt hp (Hp_nonneg hp z) _

/-- **The flow solves the ODE** `∂ₜ Φ(t,z) = v(Φ(t,z))`. -/
theorem hasDerivAt_flow (hp : 0 < p) (P : Profile) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun t => flow p P.g t z) (rotField p P.g (flow p P.g t z)) t := by
  rcases (Hp_nonneg hp z).eq_or_lt with hE | hE
  · have h0 : ∀ t, flow p P.g t z = 0 := fun t => by
      simp only [flow, ← hE, zero_div, Real.sqrt_zero, zero_smul, rayPt]
    rw [show (fun t => flow p P.g t z) = fun _ => (0 : ℝ × ℝ) from funext h0, h0 t, rotField_zero hp]
    exact hasDerivAt_const t 0
  · have hs : HasDerivAt (fun t => τ p (angle z) + P.g (Hp p z) * t) (P.g (Hp p z)) t := by
      have := ((hasDerivAt_id t).const_mul (P.g (Hp p z))).const_add (τ p (angle z))
      simpa using this
    have hθ := (hasDerivAt_Θ hp (τ p (angle z) + P.g (Hp p z) * t)).comp t hs
    have h := (hasDerivAt_rayPt hp hE (Θ p (τ p (angle z) + P.g (Hp p z) * t))).scomp t hθ
    refine h.congr_deriv ?_
    have hf := fθ_pos hp (Θ p (τ p (angle z) + P.g (Hp p z) * t))
    rw [rotField, Hp_flow hp]
    simp only [flow]
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]; field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp

/-- Points whose energy level is not moved (`g(H_p(z)) = 0`) stay fixed. -/
lemma flow_of_g_eq_zero (hp : 0 < p) (g : ℝ → ℝ) {z : ℝ × ℝ} (hg : g (Hp p z) = 0) (t : ℝ) :
    flow p g t z = z := by
  simp only [flow, hg, zero_mul, add_zero, Θ_τ hp, rayPt_angle hp]

/-- On levels where `g = 1`, advancing by the quarter period applies the quarter-turn. -/
lemma flow_add_Tq (hp : 0 < p) (g : ℝ → ℝ) {z : ℝ × ℝ} (hg : g (Hp p z) = 1) (t : ℝ) :
    flow p g (t + Tq p) z = rot90 (flow p g t z) := by
  simp only [flow, hg, one_mul]
  rw [← add_assoc, Θ_add_Tq hp, rayPt, rayPt, uvec_add_pi_div_two, fθ_add_pi_div_two, rot90_smul]

/-- **Exact quarter-turn**: on the energy levels where `g = 1`, the flow at the quarter period
`T_p = τ(π/2)` is the Euclidean counterclockwise quarter-turn. -/
theorem flow_Tq_of_g_eq_one (hp : 0 < p) (g : ℝ → ℝ) {z : ℝ × ℝ} (hg : g (Hp p z) = 1) :
    flow p g (Tq p) z = rot90 z := by
  have := flow_add_Tq hp g hg 0
  rwa [zero_add, flow_zero hp] at this

/-- **Exact half-turn**: on the energy levels where `g = 1`, the flow at time `2 T_p` is `z ↦ -z`. -/
theorem flow_two_Tq_of_g_eq_one (hp : 0 < p) (g : ℝ → ℝ) {z : ℝ × ℝ} (hg : g (Hp p z) = 1) :
    flow p g (2 * Tq p) z = -z := by
  rw [two_mul, flow_add_Tq hp g hg, flow_Tq_of_g_eq_one hp g hg]
  ext <;> simp [rot90]

/-- The flow fixes every point outside `{H_p ≤ b}`, in particular outside `K_p` and outside the
square `(-1,1)²`. -/
lemma flow_of_Hp_gt (hp : 0 < p) (P : Profile) {z : ℝ × ℝ} (hz : P.b < Hp p z) (t : ℝ) :
    flow p P.g t z = z :=
  flow_of_g_eq_zero hp P.g (P.eq_zero_of_ge _ hz.le) t

lemma flow_of_not_mem_square (hp : 0 < p) (P : Profile) {z : ℝ × ℝ}
    (hz : z ∉ rect (-1) 1 (-1) 1) (t : ℝ) : flow p P.g t z = z := by
  apply flow_of_Hp_gt hp P
  by_contra h
  exact hz (Kp_subset_square hp (lt_of_le_of_lt (not_lt.mp h) P.b_lt))

/-- **Uniqueness**: every solution of `γ' = v(γ)` on `ℝ` is a flow line. -/
theorem eq_flow_of_hasDerivAt (hp : 0 < p) (P : Profile) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (rotField p P.g (γ t)) t) : γ = fun t => flow p P.g t (γ 0) := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hasCompactSupport_rotField hp P)
    (contDiff_rotField hp P) (by simp)
  exact ODE_solution_unique_univ (v := fun _ => rotField p P.g) (s := fun _ => univ) (K := K)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨hγ t, mem_univ _⟩)
    (fun t => ⟨hasDerivAt_flow hp P (γ 0) t, mem_univ _⟩) (t₀ := 0) (flow_zero hp P.g _).symm

/-- **Group law** of the flow. -/
theorem flow_add (hp : 0 < p) (P : Profile) (s t : ℝ) (z : ℝ × ℝ) :
    flow p P.g (s + t) z = flow p P.g s (flow p P.g t z) := by
  have hγ : ∀ u, HasDerivAt (fun u => flow p P.g (u + t) z) (rotField p P.g (flow p P.g (u + t) z)) u :=
    fun u => by
      have := (hasDerivAt_flow hp P z (u + t)).scomp u ((hasDerivAt_id u).add_const t)
      simpa [Function.comp_def] using this
  have := congrFun (eq_flow_of_hasDerivAt hp P hγ) s
  simpa using this

/-- Each time-`t` map of the flow is a bijection of the plane, with inverse the time-`(-t)` map. -/
theorem flow_neg_flow (hp : 0 < p) (P : Profile) (t : ℝ) (z : ℝ × ℝ) :
    flow p P.g (-t) (flow p P.g t z) = z := by
  rw [← flow_add hp P, neg_add_cancel, flow_zero hp]

theorem flow_bijective (hp : 0 < p) (P : Profile) (t : ℝ) : Function.Bijective (flow p P.g t) := by
  refine ⟨fun z w h => ?_, fun w => ⟨flow p P.g (-t) w, ?_⟩⟩
  · have := congrArg (flow p P.g (-t)) h
    rwa [flow_neg_flow hp P, flow_neg_flow hp P] at this
  · have := flow_neg_flow hp P (-t) w
    rwa [neg_neg] at this

end Flow

/-! ## Part F. Explicit profiles, sublevel areas, and the smooth quarter-turn of the square -/

section Square

open scoped ContDiff
open Real

variable {p : ℕ}

lemma volume_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume (rect a b c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith)]

lemma volume_Kp_le (hp : 0 < p) : volume (Kp p) ≤ 4 := by
  calc volume (Kp p) ≤ volume (rect (-1) 1 (-1) 1) := measure_mono (Kp_subset_square hp)
    _ = 4 := by rw [volume_rect (by norm_num) (by norm_num)]; norm_num

lemma measurableSet_Hp_lt (p : ℕ) (E : ℝ) : MeasurableSet {z : ℝ × ℝ | Hp p z < E} :=
  measurableSet_lt (continuous_Hp p).measurable measurable_const

/-- **Area of sublevel sets** (paper, §Realization and cost): `|{H_p < E}| = 2E |K_p|`. -/
theorem volume_Hp_lt (hp : 0 < p) {E : ℝ} (hE : 0 < E) :
    volume {z : ℝ × ℝ | Hp p z < E} = ENNReal.ofReal (2 * E) * volume (Kp p) := by
  have h2E : (0 : ℝ) < 2 * E := by linarith
  have hr : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.2 h2E
  have hset : {z : ℝ × ℝ | Hp p z < E} = Real.sqrt (2 * E) • Kp p := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    show Hp p z < E ↔ Hp p ((Real.sqrt (2 * E))⁻¹ • z) < 1 / 2
    rw [Hp_smul hp, inv_pow, Real.sq_sqrt h2E.le, inv_mul_lt_iff₀ h2E]
    constructor <;> intro h <;> linarith
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hset, Measure.addHaar_smul, hfin, Real.sq_sqrt h2E.le, abs_of_pos h2E]

/-- The thin band of energies `[c, 1/2)` has area at most `4 (1 - 2c)`. -/
lemma volume_band_le (hp : 0 < p) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 2) :
    volume {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2} ≤ ENNReal.ofReal (4 * (1 - 2 * c)) := by
  have hsplit : Kp p = {z : ℝ × ℝ | Hp p z < c} ∪ {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2} := by
    ext z
    simp only [Kp, mem_union]
    show Hp p z < 1 / 2 ↔ Hp p z < c ∨ (c ≤ Hp p z ∧ Hp p z < 1 / 2)
    constructor
    · intro h
      by_cases h' : Hp p z < c
      · exact Or.inl h'
      · exact Or.inr ⟨not_lt.mp h', h⟩
    · rintro (h | h)
      · linarith
      · exact h.2
  have hdisj : Disjoint {z : ℝ × ℝ | Hp p z < c} {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2} := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact absurd h2.1 (not_le.mpr h1)
  have hmeas : MeasurableSet {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2} :=
    (measurableSet_le measurable_const (continuous_Hp p).measurable).inter (measurableSet_Hp_lt p _)
  have hK := volume_Kp_le hp
  have hKfin : volume (Kp p) ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hK
  have heq := measure_union hdisj hmeas (μ := volume)
  rw [← hsplit, volume_Hp_lt hp hc] at heq
  set B := volume {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2}
  set K := (volume (Kp p)).toReal with hKdef
  have hKeq : volume (Kp p) = ENNReal.ofReal K := (ENNReal.ofReal_toReal hKfin).symm
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hK4 : K ≤ 4 := by
    have := ENNReal.toReal_mono (by norm_num) hK
    simpa using this
  rw [hKeq, ← ENNReal.ofReal_mul (by linarith)] at heq
  have hB : B = ENNReal.ofReal K - ENNReal.ofReal (2 * c * K) :=
    ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [add_comm]; exact heq.symm)
  rw [hB, ← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-! ### An explicit admissible profile -/

/-- The profile `g(E) = st((E-a)/(a'-a)) · st((b-E)/(b-b'))` built from Mathlib's
`Real.smoothTransition`; it vanishes on `(-∞,a] ∪ [b,∞)` and equals `1` on `[a',b']`. -/
def bumpFun (a a' b' b : ℝ) (E : ℝ) : ℝ :=
  Real.smoothTransition ((E - a) / (a' - a)) * Real.smoothTransition ((b - E) / (b - b'))

/-- Admissible-profile structure on `bumpFun`. -/
def bumpProfile {a a' b' b : ℝ} (ha : 0 < a) (haa : a < a') (hbb : b' < b) (hb : b < 1 / 2) :
    Profile where
  g := bumpFun a a' b' b
  a := a
  b := b
  smooth := by
    unfold bumpFun
    exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  nonneg := fun E => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  a_pos := ha
  b_lt := hb
  eq_zero_of_le := fun E hE => by
    simp only [bumpFun]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)), zero_mul]
  eq_zero_of_ge := fun E hE => by
    simp only [bumpFun]
    rw [Real.smoothTransition.zero_of_nonpos (b := 0) (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)), mul_zero]

lemma bumpFun_eq_one {a a' b' b E : ℝ} (haa : a < a') (hbb : b' < b) (h1 : a' ≤ E) (h2 : E ≤ b') :
    bumpFun a a' b' b E = 1 := by
  unfold bumpFun
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [le_div_iff₀ (by linarith)]; linarith

lemma bumpFun_le_one (a a' b' b E : ℝ) : bumpFun a a' b' b E ≤ 1 := by
  unfold bumpFun
  calc _ ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- A profile vanishes to first order wherever it vanishes (it is nonnegative). -/
lemma Profile.deriv_eq_zero_of_eq_zero (P : Profile) {E : ℝ} (hE : P.g E = 0) : deriv P.g E = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall fun y => by rw [hE]; exact P.nonneg y

/-- **Total variation of the explicit profile**: `∫ |g'| = 2`. -/
theorem integral_abs_deriv_bumpProfile {a a' b' b : ℝ} (ha : 0 < a) (haa : a < a') (hab : a' < b')
    (hbb : b' < b) (hb : b < 1 / 2) :
    ∫ E, |deriv (bumpProfile ha haa hbb hb).g E| = 2 := by
  set P := bumpProfile ha haa hbb hb with hP
  have hg : P.g = bumpFun a a' b' b := rfl
  set u : ℝ → ℝ := fun E => Real.smoothTransition ((E - a) / (a' - a)) with hu
  set w : ℝ → ℝ := fun E => Real.smoothTransition ((b - E) / (b - b')) with hw
  have hu_mono : Monotone u := fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hw_anti : Antitone w := fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hleft : ∀ E, E < b' → deriv P.g E = deriv u E := by
    intro E hE
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Iio_mem_nhds hE] with x hx
    show bumpFun a a' b' b x = u x
    simp only [bumpFun, hu]
    rw [Real.smoothTransition.one_of_one_le (x := (b - x) / (b - b')), mul_one]
    rw [le_div_iff₀ (by linarith)]; have : x < b' := hx; linarith
  have hright : ∀ E, a' < E → deriv P.g E = deriv w E := by
    intro E hE
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hE] with x hx
    show bumpFun a a' b' b x = w x
    simp only [bumpFun, hw]
    rw [Real.smoothTransition.one_of_one_le (x := (x - a) / (a' - a)), one_mul]
    rw [le_div_iff₀ (by linarith)]; have : a' < x := hx; linarith
  set c := (a' + b') / 2 with hc
  have hac : a < c := by rw [hc]; linarith
  have hcb : c < b := by rw [hc]; linarith
  have hcont : Continuous fun E => |deriv P.g E| := continuous_abs.comp P.continuous_deriv
  have hdiff : ∀ x ∈ uIcc a c, DifferentiableAt ℝ P.g x := fun x _ => P.differentiable x
  have hdiff' : ∀ x ∈ uIcc c b, DifferentiableAt ℝ P.g x := fun x _ => P.differentiable x
  -- reduce to `[a, b]`
  have hfull : ∫ E, |deriv P.g E| = ∫ E in a..b, |deriv P.g E| := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h | h
    · rw [P.deriv_eq_zero_of_eq_zero (P.eq_zero_of_le x h), abs_zero]
    · rw [P.deriv_eq_zero_of_gt h, abs_zero]
  rw [hfull, ← intervalIntegral.integral_add_adjacent_intervals (b := c)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : ∫ E in a..c, |deriv P.g E| = ∫ E in a..c, deriv P.g E := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hac.le] at hx
    have hxb : x < b' := by have := hx.2; rw [hc] at this; linarith
    show |deriv P.g x| = deriv P.g x
    rw [abs_of_nonneg (by rw [hleft x hxb]; exact hu_mono.deriv_nonneg)]
  have h2 : ∫ E in c..b, |deriv P.g E| = ∫ E in c..b, -deriv P.g E := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hcb.le] at hx
    have hxa : a' < x := by have := hx.1; rw [hc] at this; linarith
    show |deriv P.g x| = -deriv P.g x
    rw [abs_of_nonpos (by rw [hright x hxa]; exact hw_anti.deriv_nonpos)]
  rw [h1, h2, intervalIntegral.integral_neg,
    intervalIntegral.integral_deriv_eq_sub hdiff (P.continuous_deriv.intervalIntegrable _ _),
    intervalIntegral.integral_deriv_eq_sub hdiff' (P.continuous_deriv.intervalIntegrable _ _)]
  have gc : P.g c = 1 := bumpFun_eq_one haa hbb (by rw [hc]; linarith) (by rw [hc]; linarith)
  rw [gc, P.eq_zero_of_le a le_rfl, P.eq_zero_of_ge b le_rfl]
  ring

/-- The exceptional set of the quarter-turn is contained in the boundary layer of the square, the
low-energy core and the high-energy band. -/
lemma bad_subset (hp : 0 < p) {g : ℝ → ℝ} {a' b' : ℝ} (hg : ∀ E, a' ≤ E → E ≤ b' → g E = 1)
    (S : Set (ℝ × ℝ)) (hS : ∀ z ∈ S, a' ≤ Hp p z → Hp p z ≤ b' → z ∉ S) :
    S ⊆ (rect (-1) 1 (-1) 1 \ Kp p) ∪ {z | Hp p z < a'} ∪ {z | b' ≤ Hp p z ∧ Hp p z < 1 / 2} ∪
      (S \ rect (-1) 1 (-1) 1) := by
  intro z hz
  by_cases h1 : a' ≤ Hp p z
  · by_cases h2 : Hp p z ≤ b'
    · exact absurd hz (hS z hz h1 h2)
    · by_cases hK : z ∈ Kp p
      · exact Or.inl (Or.inr ⟨(not_le.mp h2).le, hK⟩)
      · by_cases hR : z ∈ rect (-1) 1 (-1) 1
        · exact Or.inl (Or.inl (Or.inl ⟨hR, hK⟩))
        · exact Or.inr ⟨hz, hR⟩
  · exact Or.inl (Or.inl (Or.inr (not_le.mp h1)))

/-- The packaged smooth **quarter-turn and half-turn of the square `(-1,1)²`**
(paper, §Realization and cost).  For every `δ > 0` there are a smooth, compactly supported,
divergence-free field `v` supported in the open square, its flow `Φ`, and a time `T ∈ (0, π]` such
that `Φ_T` is the exact counterclockwise quarter-turn and `Φ_{2T}` the exact half-turn outside
sets of area `< δ`, while the spatial cost `∫ |Dv| ≤ 64` is uniform in `δ`.
(The time-integrated action of the quarter-turn is `T ∫|Dv| ≤ 64π`, of the half-turn `≤ 128π`.) -/
theorem smooth_quarterTurn_square {δ : ℝ} (hδ : 0 < δ) :
    ∃ (v : ℝ × ℝ → ℝ × ℝ) (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (T : ℝ),
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ rect (-1) 1 (-1) 1 ∧
      (∀ z, (fderiv ℝ v z (1, 0)).1 + (fderiv ℝ v z (0, 1)).2 = 0) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ z t, HasDerivAt (fun t => Φ t z) (v (Φ t z)) t) ∧
      (∀ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (v (γ t)) t) → γ = fun t => Φ t (γ 0)) ∧
      (∀ t, Function.Bijective (Φ t)) ∧
      (∀ t, ∀ z ∉ rect (-1) 1 (-1) 1, Φ t z = z) ∧
      0 < T ∧ T ≤ π ∧
      volume {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ T z ≠ rot90 z} < ENNReal.ofReal δ ∧
      volume {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ (2 * T) z ≠ -z} < ENNReal.ofReal δ ∧
      ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ v z)) ≤ ENNReal.ofReal 64 := by
  set δ₁ := min δ 1 with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ one_pos
  have hδ₁1 : δ₁ ≤ 1 := min_le_right _ _
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  set p : ℕ := ⌈12 / δ₁⌉₊ + 1 with hp_def
  have hp : 0 < p := Nat.succ_pos _
  have hp_gt : 12 / δ₁ < p := by
    rw [hp_def]; push_cast; linarith [Nat.le_ceil (12 / δ₁)]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h4p : 4 / (p : ℝ) < δ₁ / 3 := by
    rw [div_lt_iff₀ hpR]; rw [div_lt_iff₀ hδ₁0] at hp_gt; nlinarith
  set a' := δ₁ / 48
  set a := δ₁ / 96
  set b' := 1 / 2 - δ₁ / 48
  set b := 1 / 2 - δ₁ / 96
  have ha : 0 < a := by positivity
  have haa : a < a' := by simp only [a, a']; linarith
  have hab : a' < b' := by simp only [a', b']; linarith
  have hbb : b' < b := by simp only [b', b]; linarith
  have hb : b < 1 / 2 := by simp only [b]; linarith
  set P := bumpProfile ha haa hbb hb
  have hg1 : ∀ E, a' ≤ E → E ≤ b' → P.g E = 1 := fun E h1 h2 => bumpFun_eq_one haa hbb h1 h2
  have hcostP : ∫ E, |deriv P.g E| = 2 := integral_abs_deriv_bumpProfile ha haa hab hbb hb
  -- the exceptional sets
  have hbound : ∀ S : Set (ℝ × ℝ), S ⊆ rect (-1) 1 (-1) 1 →
      (∀ z ∈ S, a' ≤ Hp p z → Hp p z ≤ b' → z ∉ S) → volume S < ENNReal.ofReal δ := by
    intro S hSsub hS
    have hsub := bad_subset hp hg1 S hS
    have hempty : S \ rect (-1) 1 (-1) 1 = ∅ := Set.diff_eq_empty.2 hSsub
    rw [hempty, union_empty] at hsub
    have hv1 := volume_square_diff_Kp_le hp
    have hv2 : volume {z : ℝ × ℝ | Hp p z < a'} ≤ ENNReal.ofReal (8 * a') := by
      rw [volume_Hp_lt hp (by positivity)]
      calc ENNReal.ofReal (2 * a') * volume (Kp p) ≤ ENNReal.ofReal (2 * a') * 4 :=
            mul_le_mul_left' (volume_Kp_le hp) _
        _ = ENNReal.ofReal (8 * a') := by
            rw [show (8 : ℝ) * a' = 2 * a' * 4 by ring, ENNReal.ofReal_mul (by positivity)]
            norm_num
    have hv3 := volume_band_le hp (c := b') (by simp only [b']; linarith) (by simp only [b']; linarith)
    calc volume S ≤ volume ((rect (-1) 1 (-1) 1 \ Kp p) ∪ {z | Hp p z < a'} ∪
          {z | b' ≤ Hp p z ∧ Hp p z < 1 / 2}) := measure_mono hsub
      _ ≤ volume (rect (-1) 1 (-1) 1 \ Kp p) + volume {z : ℝ × ℝ | Hp p z < a'} +
          volume {z : ℝ × ℝ | b' ≤ Hp p z ∧ Hp p z < 1 / 2} :=
          (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
      _ ≤ ENNReal.ofReal (4 / p) + ENNReal.ofReal (8 * a') + ENNReal.ofReal (4 * (1 - 2 * b')) := by
          gcongr
      _ = ENNReal.ofReal (4 / p + 8 * a' + 4 * (1 - 2 * b')) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by simp only [b']; linarith)]
      _ < ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_lt_ofReal_iff hδ]
          simp only [a', b']
          linarith
  refine ⟨rotField p P.g, flow p P.g, Tq p, contDiff_rotField hp P, hasCompactSupport_rotField hp P,
    (tsupport_rotField_subset P).trans (Kp_subset_square hp), divergence_rotField hp P,
    flow_zero hp P.g, fun z t => hasDerivAt_flow hp P z t, fun γ hγ => eq_flow_of_hasDerivAt hp P hγ,
    flow_bijective hp P, fun t z hz => flow_of_not_mem_square hp P hz t, Tq_pos hp, Tq_le_pi hp,
    ?_, ?_, ?_⟩
  · apply hbound _ (fun z hz => hz.1)
    intro z hz h1 h2 hz'
    exact hz'.2 (flow_Tq_of_g_eq_one hp P.g (hg1 _ h1 h2))
  · apply hbound _ (fun z hz => hz.1)
    intro z hz h1 h2 hz'
    exact hz'.2 (flow_two_Tq_of_g_eq_one hp P.g (hg1 _ h1 h2))
  · calc ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z))
        ≤ ENNReal.ofReal (32 * ∫ E, |deriv P.g E|) := lintegral_entrySum_fderiv_rotField_le hp P
      _ = ENNReal.ofReal 64 := by rw [hcostP]; norm_num

end Square

end BressanSmooth

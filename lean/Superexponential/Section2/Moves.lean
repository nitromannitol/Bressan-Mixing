import Superexponential.Section2.Defs

/-!
# Section 2: single moves on points of the torus

This file describes the effect of a single shift or turn on a point `pt x y = (x, y) mod ℤ²` of
the torus, the grid `(h/2)ℤ` and the set `generic h` of the points with neither coordinate on it,
the stripes and the columns in coordinates, and the arithmetic of the scales `h_min`, `w`, `ℓ`.

Every move of Section 2 has its edges on the grid `(h_min/2)ℤ` and moves points by multiples of
`h_min/2`, so it maps `generic h_min` to itself (`compose_mem_generic_iff`); this set has full
measure (`volume_compl_generic`).
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential

variable {n J m : ℕ} {a : ℝ}

/-! ## Points of the torus -/

/-- The point `(x, y) mod ℤ²` of the torus. -/
def pt (x y : ℝ) : TwoTorus := ((x : UnitAddCircle), (y : UnitAddCircle))

@[simp] lemma pt_fst (x y : ℝ) : (pt x y).1 = x := rfl

@[simp] lemma pt_snd (x y : ℝ) : (pt x y).2 = y := rfl

lemma pt_add_intCast_left (x y : ℝ) (k : ℤ) : pt (x + k) y = pt x y := by
  sorry

lemma pt_add_intCast_right (x y : ℝ) (k : ℤ) : pt x (y + k) = pt x y := by
  sorry

lemma pt_eq_pt_iff {x y x' y' : ℝ} :
    pt x y = pt x' y' ↔ (∃ k : ℤ, x' = x + k) ∧ ∃ k : ℤ, y' = y + k := by
  sorry

/-- Every point of the torus is `pt x y` with `x, y ∈ [0, 1)`. -/
lemma exists_eq_pt (z : TwoTorus) : ∃ x y : ℝ, 0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1 ∧ z = pt x y := by
  sorry

lemma pt_snd_add (x y c : ℝ) : ((pt x y).1, (pt x y).2 + (c : UnitAddCircle)) = pt x (y + c) := by
  sorry

lemma pt_snd_sub (x y c : ℝ) : ((pt x y).1, (pt x y).2 - (c : UnitAddCircle)) = pt x (y - c) := by
  sorry

/-! ## The grid `(h/2)ℤ` and the generic points -/

/-- `t` lies on the grid `(h/2)ℤ`. -/
def OnGrid (h t : ℝ) : Prop := ∃ k : ℤ, t = k * (h / 2)

lemma onGrid_zero (h : ℝ) : OnGrid h 0 := by
  sorry

lemma OnGrid.add {h s t : ℝ} (hs : OnGrid h s) (ht : OnGrid h t) : OnGrid h (s + t) := by
  sorry

lemma OnGrid.neg {h t : ℝ} (ht : OnGrid h t) : OnGrid h (-t) := by
  sorry

lemma OnGrid.sub {h s t : ℝ} (hs : OnGrid h s) (ht : OnGrid h t) : OnGrid h (s - t) := by
  sorry

lemma OnGrid.intCast_mul {h t : ℝ} (ht : OnGrid h t) (k : ℤ) : OnGrid h (k * t) := by
  sorry

lemma onGrid_add_iff {h c t : ℝ} (hc : OnGrid h c) : OnGrid h (t + c) ↔ OnGrid h t := by
  sorry

lemma onGrid_sub_iff {h c t : ℝ} (hc : OnGrid h c) : OnGrid h (t - c) ↔ OnGrid h t := by
  sorry

lemma onGrid_sub_left_iff {h c t : ℝ} (hc : OnGrid h c) : OnGrid h (c - t) ↔ OnGrid h t := by
  sorry

/-- The integers lie on the grid `(h/2)ℤ` when `1/h` is an integer. -/
lemma onGrid_intCast {h : ℝ} {N : ℕ} (hN : h * N = 1) (k : ℤ) : OnGrid h k := by
  sorry

/-- `pt x y` is generic iff neither `x` nor `y` lies on the grid `(h/2)ℤ`. -/
lemma pt_mem_generic_iff {h : ℝ} {N : ℕ} (hN : h * N = 1) (x y : ℝ) :
    pt x y ∈ generic h ↔ ¬ OnGrid h x ∧ ¬ OnGrid h y := by
  sorry

/-- The non-generic points form a null set. -/
lemma volume_compl_generic (h : ℝ) : volume (generic h)ᶜ = 0 := by
  sorry

/-! ## Stripes and columns in coordinates -/

lemma pt_mem_stripes_iff {h : ℝ} {N : ℕ} (hN : h * N = 1) (x y : ℝ) :
    pt x y ∈ stripes h ↔ Int.fract (y / h) < 1 / 2 := by
  sorry

/-- A vertical shift by a multiple of `h` maps the stripes `A_h` to themselves. -/
lemma pt_mem_stripes_add_iff {h : ℝ} {N : ℕ} (hN : h * N = 1) (x y : ℝ) (k : ℤ) :
    pt x (y + k * h) ∈ stripes h ↔ pt x y ∈ stripes h := by
  sorry

lemma pt_mem_openColumn_iff {α β x : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1) (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (y : ℝ) : pt x y ∈ openColumn α β ↔ α < x ∧ x < β := by
  sorry

lemma pt_mem_column_iff {α β x : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1) (hx₀ : 0 < x) (hx₁ : x < 1)
    (y : ℝ) : pt x y ∈ column α β ↔ α ≤ x ∧ x ≤ β := by
  sorry

lemma openColumn_subset_column (α β : ℝ) : openColumn α β ⊆ column α β := by
  sorry

/-! ## Single moves -/

lemma Move.map_shift_fst (α β s : ℝ) (z : TwoTorus) : ((Move.shift α β s).map z).1 = z.1 := by
  sorry

lemma Move.map_shift_pt_of_mem {α β x : ℝ} (h₁ : α ≤ x) (h₂ : x ≤ β) (y s : ℝ) :
    (Move.shift α β s).map (pt x y) = pt x (y + s) := by
  sorry

lemma Move.map_shift_pt_of_not_mem {α β x : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1) (hx₀ : 0 < x)
    (hx₁ : x < 1) (hx : x < α ∨ β < x) (y s : ℝ) :
    (Move.shift α β s).map (pt x y) = pt x y := by
  sorry

/-- A quarter turn of the square `(a₁, a₁ + ℓ) × (a₂ + k, a₂ + k + ℓ)`, `k ∈ ℤ`, on a point of
it. -/
lemma Move.map_turn_pt_of_mem {a₁ a₂ ℓ x y : ℝ} (k : ℤ) (hx₁ : a₁ < x) (hx₂ : x < a₁ + ℓ)
    (hy₁ : a₂ + k < y) (hy₂ : y < a₂ + k + ℓ) (ccw : Bool) :
    (Move.turn a₁ a₂ ℓ ccw).map (pt x y) =
      if ccw then pt (a₁ + (a₂ + k + ℓ - y)) (a₂ + k + (x - a₁))
      else pt (a₁ + (y - (a₂ + k))) (a₂ + k + ℓ - (x - a₁)) := by
  sorry

lemma Move.map_turn_pt_of_not_mem_x {a₁ a₂ ℓ x : ℝ} (ha₁ : 0 ≤ a₁) (hℓ : a₁ + ℓ ≤ 1)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hx : x ≤ a₁ ∨ a₁ + ℓ ≤ x) (y : ℝ) (ccw : Bool) :
    (Move.turn a₁ a₂ ℓ ccw).map (pt x y) = pt x y := by
  sorry

lemma Move.map_turn_pt_of_not_mem_y {a₁ a₂ ℓ y : ℝ}
    (hy : ∀ k : ℤ, y ≤ a₂ + k ∨ a₂ + k + ℓ ≤ y) (x : ℝ) (ccw : Bool) :
    (Move.turn a₁ a₂ ℓ ccw).map (pt x y) = pt x y := by
  sorry

lemma Move.map_turn_of_not_mem {a₁ a₂ ℓ : ℝ} {z : TwoTorus} (hz : z ∉ square a₁ a₂ ℓ)
    (ccw : Bool) : (Move.turn a₁ a₂ ℓ ccw).map z = z := by
  sorry

lemma Move.map_turn_mem_square {a₁ a₂ ℓ : ℝ} {z : TwoTorus} (hz : z ∈ square a₁ a₂ ℓ)
    (ccw : Bool) : (Move.turn a₁ a₂ ℓ ccw).map z ∈ square a₁ a₂ ℓ := by
  sorry

lemma square_subset_openColumn {α β a₁ a₂ ℓ : ℝ} (h₁ : α ≤ a₁) (h₂ : a₁ + ℓ ≤ β) :
    square a₁ a₂ ℓ ⊆ openColumn α β := by
  sorry

/-! ## Sequences of moves -/

@[simp] lemma compose_nil (z : TwoTorus) : compose [] z = z := rfl

@[simp] lemma compose_cons (mv : Move) (ms : List Move) (z : TwoTorus) :
    compose (mv :: ms) z = compose ms (mv.map z) := rfl

@[simp] lemma compose_append (l₁ l₂ : List Move) (z : TwoTorus) :
    compose (l₁ ++ l₂) z = compose l₂ (compose l₁ z) := by
  sorry

lemma compose_eq_self {ms : List Move} {z : TwoTorus} (h : ∀ mv ∈ ms, mv.map z = z) :
    compose ms z = z := by
  sorry

lemma compose_mapsTo {ms : List Move} {S : Set TwoTorus} (h : ∀ mv ∈ ms, MapsTo mv.map S S) :
    MapsTo (compose ms) S S := by
  sorry

/-- Every move is a bijection of the torus; so is every sequence of moves. -/
lemma compose_surjective (ms : List Move) : Function.Surjective (compose ms) := by
  sorry

/-- A move is aligned to the grid `(h/2)ℤ` if it moves points by multiples of `h/2`: a shift by a
multiple of `h/2`, or a turn of a square whose corners lie on the grid. -/
def Move.Aligned (h : ℝ) : Move → Prop
  | .shift _ _ s => OnGrid h s
  | .turn a₁ a₂ ℓ _ => OnGrid h a₁ ∧ OnGrid h a₂ ∧ OnGrid h ℓ

lemma Move.map_mem_generic_iff {h : ℝ} {N : ℕ} (hN : h * N = 1) {mv : Move}
    (hmv : mv.Aligned h) (z : TwoTorus) : mv.map z ∈ generic h ↔ z ∈ generic h := by
  sorry

lemma compose_mem_generic_iff {h : ℝ} {N : ℕ} (hN : h * N = 1) {ms : List Move}
    (hms : ∀ mv ∈ ms, mv.Aligned h) (z : TwoTorus) :
    compose ms z ∈ generic h ↔ z ∈ generic h := by
  sorry

/-! ## The scales -/

lemma hmin_pos (hn : 0 < n) : 0 < hmin n J := by
  sorry

lemma hmin_mul_pow (hn : n ≠ 0) : hmin n J * ((n ^ J : ℕ) : ℝ) = 1 := by
  sorry

lemma width_zero : width n J 0 = hmin n J := by
  sorry

lemma width_succ : width n J (m + 1) = n * width n J m := by
  sorry

lemma width_pos (hn : 0 < n) : 0 < width n J m := by
  sorry

lemma width_self (hn : n ≠ 0) : width n J J = 1 := by
  sorry

lemma width_mul_rows (hn : n ≠ 0) (hm : m ≤ J) : width n J m * (rows n J m : ℝ) = 1 := by
  sorry

lemma width_le_one (hn : 1 ≤ n) (hm : m ≤ J) : width n J m ≤ 1 := by
  sorry

lemma le_of_width_le_one (hn : 2 ≤ n) (h : width n J m ≤ 1) : m ≤ J := by
  sorry

/-- For even `n`, half the width of a column of level `m + 1` is `n/2` widths of level `m`. -/
lemma width_succ_div_two (hn : Even n) :
    width n J (m + 1) / 2 = ((n / 2 : ℕ) : ℝ) * width n J m := by
  sorry

lemma onGrid_width (n J m : ℕ) : OnGrid (hmin n J) (width n J m) := by
  sorry

lemma onGrid_width_div_two (n J m : ℕ) : OnGrid (hmin n J) (width n J m / 2) := by
  sorry

lemma onGrid_subLeft (ha : ∃ j : ℕ, a = j * hmin n J) (m i : ℕ) :
    OnGrid (hmin n J) (subLeft n J m a i) := by
  sorry

lemma subLeft_one : subLeft n J m a 1 = a := by
  sorry

lemma subLeft_succ (i : ℕ) : subLeft n J m a (i + 1) = subLeft n J m a i + width n J m := by
  sorry

lemma subLeft_self_add_width (hn : n ≠ 0) :
    subLeft n J m a n + width n J m = a + width n J (m + 1) := by
  sorry

end Superexponential

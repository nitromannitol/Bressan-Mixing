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

/-- Two reals have the same image in the circle iff they differ by an integer. -/
lemma coe_eq_coe_iff' {x y : ℝ} :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ k : ℤ, y = x + k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨-k, by simp at hk; push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by simp; linarith⟩

lemma pt_add_intCast_left (x y : ℝ) (k : ℤ) : pt (x + k) y = pt x y := by
  unfold pt
  rw [Prod.mk.injEq]
  refine ⟨coe_eq_coe_iff'.2 ⟨-k, by push_cast; ring⟩, rfl⟩

lemma pt_add_intCast_right (x y : ℝ) (k : ℤ) : pt x (y + k) = pt x y := by
  unfold pt
  rw [Prod.mk.injEq]
  refine ⟨rfl, coe_eq_coe_iff'.2 ⟨-k, by push_cast; ring⟩⟩

lemma pt_eq_pt_iff {x y x' y' : ℝ} :
    pt x y = pt x' y' ↔ (∃ k : ℤ, x' = x + k) ∧ ∃ k : ℤ, y' = y + k := by
  unfold pt
  rw [Prod.mk.injEq, coe_eq_coe_iff', coe_eq_coe_iff']

/-- Every point of the torus is `pt x y` with `x, y ∈ [0, 1)`. -/
lemma exists_eq_pt (z : TwoTorus) : ∃ x y : ℝ, 0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1 ∧ z = pt x y := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective z.1
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.2
  refine ⟨Int.fract x, Int.fract y, Int.fract_nonneg _, Int.fract_lt_one _,
    Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
  have h1 : pt (Int.fract x) (Int.fract y) = pt x y := by
    rw [Int.fract, Int.fract, sub_eq_add_neg, sub_eq_add_neg,
      show -(⌊x⌋ : ℝ) = ((-⌊x⌋ : ℤ) : ℝ) by push_cast; ring,
      show -(⌊y⌋ : ℝ) = ((-⌊y⌋ : ℤ) : ℝ) by push_cast; ring, pt_add_intCast_left,
      pt_add_intCast_right]
  rw [h1]
  exact Prod.ext hx.symm hy.symm

lemma pt_snd_add (x y c : ℝ) : ((pt x y).1, (pt x y).2 + (c : UnitAddCircle)) = pt x (y + c) := by
  simp [pt]

lemma pt_snd_sub (x y c : ℝ) : ((pt x y).1, (pt x y).2 - (c : UnitAddCircle)) = pt x (y - c) := by
  simp [pt]

/-! ## The grid `(h/2)ℤ` and the generic points -/

/-- `t` lies on the grid `(h/2)ℤ`. -/
def OnGrid (h t : ℝ) : Prop := ∃ k : ℤ, t = k * (h / 2)

lemma onGrid_zero (h : ℝ) : OnGrid h 0 := by
  exact ⟨0, by simp⟩

lemma OnGrid.add {h s t : ℝ} (hs : OnGrid h s) (ht : OnGrid h t) : OnGrid h (s + t) := by
  obtain ⟨k, rfl⟩ := hs
  obtain ⟨l, rfl⟩ := ht
  exact ⟨k + l, by push_cast; ring⟩

lemma OnGrid.neg {h t : ℝ} (ht : OnGrid h t) : OnGrid h (-t) := by
  obtain ⟨k, rfl⟩ := ht
  exact ⟨-k, by push_cast; ring⟩

lemma OnGrid.sub {h s t : ℝ} (hs : OnGrid h s) (ht : OnGrid h t) : OnGrid h (s - t) := by
  obtain ⟨k, rfl⟩ := hs
  obtain ⟨l, rfl⟩ := ht
  exact ⟨k - l, by push_cast; ring⟩

lemma OnGrid.intCast_mul {h t : ℝ} (ht : OnGrid h t) (k : ℤ) : OnGrid h (k * t) := by
  obtain ⟨l, rfl⟩ := ht
  exact ⟨k * l, by push_cast; ring⟩

lemma onGrid_add_iff {h c t : ℝ} (hc : OnGrid h c) : OnGrid h (t + c) ↔ OnGrid h t := by
  refine ⟨fun h1 => ?_, fun h1 => h1.add hc⟩
  simpa using h1.sub hc

lemma onGrid_sub_iff {h c t : ℝ} (hc : OnGrid h c) : OnGrid h (t - c) ↔ OnGrid h t := by
  refine ⟨fun h1 => ?_, fun h1 => h1.sub hc⟩
  simpa using h1.add hc

lemma onGrid_sub_left_iff {h c t : ℝ} (hc : OnGrid h c) : OnGrid h (c - t) ↔ OnGrid h t := by
  refine ⟨fun h1 => ?_, fun h1 => hc.sub h1⟩
  simpa using hc.sub h1

/-- The integers lie on the grid `(h/2)ℤ` when `1/h` is an integer. -/
lemma onGrid_intCast {h : ℝ} {N : ℕ} (hN : h * N = 1) (k : ℤ) : OnGrid h k := by
  refine ⟨2 * N * k, ?_⟩
  push_cast
  linear_combination (-(k : ℝ)) * hN


/-- The image of `x` in the circle is on the grid iff `x` is on the grid `(h/2)ℤ`. -/
lemma exists_coe_eq_grid_iff {h : ℝ} {N : ℕ} (hN : h * N = 1) (x : ℝ) :
    (∃ k : ℤ, (x : UnitAddCircle) = ((k * (h / 2) : ℝ) : UnitAddCircle)) ↔ OnGrid h x := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, hj⟩ := coe_eq_coe_iff'.1 hk
    have : x = k * (h / 2) - j := by linarith
    rw [this]
    have h1 : OnGrid h (k * (h / 2)) := ⟨k, rfl⟩
    exact h1.sub (onGrid_intCast hN j)
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]⟩

/-- `pt x y` is generic iff neither `x` nor `y` lies on the grid `(h/2)ℤ`. -/
lemma pt_mem_generic_iff {h : ℝ} {N : ℕ} (hN : h * N = 1) (x y : ℝ) :
    pt x y ∈ generic h ↔ ¬ OnGrid h x ∧ ¬ OnGrid h y := by
  rw [← exists_coe_eq_grid_iff hN, ← exists_coe_eq_grid_iff hN]
  simp only [generic, mem_setOf_eq, pt_fst, pt_snd, forall_and, not_exists]

/-- The non-generic points form a null set. -/
lemma volume_compl_generic (h : ℝ) : volume (generic h)ᶜ = 0 := by
  set f : ℤ → UnitAddCircle := fun k => ((k * (h / 2) : ℝ) : UnitAddCircle) with hf
  have hnull : volume (range f) = 0 := by
    have hc : (range f).Countable := countable_range f
    have hmp := UnitAddCircle.measurePreserving_mk 0
    have hsub : (fun x : ℝ => (x : UnitAddCircle)) ⁻¹' (range f) ⊆
        range (fun p : ℤ × ℤ => (p.1 * (h / 2) : ℝ) + p.2) := by
      rintro x ⟨k, hk⟩
      obtain ⟨j, hj⟩ := coe_eq_coe_iff'.1 hk
      exact ⟨(k, j), by simp [hj]⟩
    have h0 : volume ((fun x : ℝ => (x : UnitAddCircle)) ⁻¹' (range f)) = 0 :=
      measure_mono_null hsub ((countable_range _).measure_zero _)
    rw [← hmp.measure_preimage hc.measurableSet.nullMeasurableSet]
    exact nonpos_iff_eq_zero.1 ((Measure.le_iff'.1 Measure.restrict_le_self _).trans h0.le)
  have hsub : (generic h)ᶜ ⊆ (range f ×ˢ univ) ∪ (univ ×ˢ range f) := by
    intro z hz
    simp only [generic, mem_compl_iff, mem_setOf_eq, not_forall, not_and_or] at hz
    obtain ⟨k, hk | hk⟩ := hz
    · exact Or.inl ⟨⟨k, (not_not.1 hk).symm⟩, trivial⟩
    · exact Or.inr ⟨trivial, ⟨k, (not_not.1 hk).symm⟩⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.volume_eq_prod, Measure.prod_prod, hnull, zero_mul]
  · rw [Measure.volume_eq_prod, Measure.prod_prod, hnull, mul_zero]

/-! ## Stripes and columns in coordinates -/

lemma pt_mem_stripes_iff {h : ℝ} {N : ℕ} (hN : h * N = 1) (x y : ℝ) :
    pt x y ∈ stripes h ↔ Int.fract (y / h) < 1 / 2 := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hN
  have e : (AddCircle.equivIco (1 : ℝ) 0 (y : UnitAddCircle) : ℝ) = Int.fract y := by
    rw [AddCircle.coe_equivIco_mk_apply]; simp
  have e2 : Int.fract y / h = y / h + ((-(⌊y⌋ * N : ℤ) : ℤ) : ℝ) := by
    have : (N : ℝ) = 1 / h := by field_simp; linarith
    rw [Int.fract]; push_cast; rw [this]; field_simp; ring
  show Int.fract ((AddCircle.equivIco 1 0 (pt x y).2 : ℝ) / h) < 1 / 2 ↔ _
  rw [pt_snd, e, e2, Int.fract_add_intCast]

/-- A vertical shift by a multiple of `h` maps the stripes `A_h` to themselves. -/
lemma pt_mem_stripes_add_iff {h : ℝ} {N : ℕ} (hN : h * N = 1) (x y : ℝ) (k : ℤ) :
    pt x (y + k * h) ∈ stripes h ↔ pt x y ∈ stripes h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hN
  rw [pt_mem_stripes_iff hN, pt_mem_stripes_iff hN, add_div, mul_div_cancel_right₀ _ hh,
    Int.fract_add_intCast]

lemma pt_mem_openColumn_iff {α β x : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1) (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (y : ℝ) : pt x y ∈ openColumn α β ↔ α < x ∧ x < β := by
  constructor
  · rintro ⟨t, ⟨ht₁, ht₂⟩, ht⟩
    obtain ⟨k, hk⟩ := coe_eq_coe_iff'.1 ht
    have h1 : (-1 : ℤ) < k := by
      have : (-1 : ℝ) < k := by linarith
      exact_mod_cast this
    have h2 : k < 1 := by
      have : (k : ℝ) < 1 := by linarith
      exact_mod_cast this
    have : k = 0 := by omega
    subst this
    simp at hk
    exact ⟨hk ▸ ht₁, hk ▸ ht₂⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x, ⟨h1, h2⟩, rfl⟩

lemma pt_mem_column_iff {α β x : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1) (hx₀ : 0 < x) (hx₁ : x < 1)
    (y : ℝ) : pt x y ∈ column α β ↔ α ≤ x ∧ x ≤ β := by
  constructor
  · rintro ⟨t, ⟨ht₁, ht₂⟩, ht⟩
    obtain ⟨k, hk⟩ := coe_eq_coe_iff'.1 ht
    have h1 : (-1 : ℤ) < k := by
      have : (-1 : ℝ) < k := by linarith
      exact_mod_cast this
    have h2 : k < 1 := by
      have : (k : ℝ) < 1 := by linarith
      exact_mod_cast this
    have : k = 0 := by omega
    subst this
    simp at hk
    exact ⟨hk ▸ ht₁, hk ▸ ht₂⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x, ⟨h1, h2⟩, rfl⟩

lemma openColumn_subset_column (α β : ℝ) : openColumn α β ⊆ column α β := by
  rintro z ⟨t, ⟨h1, h2⟩, ht⟩
  exact ⟨t, ⟨h1.le, h2.le⟩, ht⟩

/-! ## Single moves -/

lemma Move.map_shift_fst (α β s : ℝ) (z : TwoTorus) : ((Move.shift α β s).map z).1 = z.1 := by
  simp only [Move.map]
  split_ifs <;> rfl

lemma Move.map_shift_pt_of_mem {α β x : ℝ} (h₁ : α ≤ x) (h₂ : x ≤ β) (y s : ℝ) :
    (Move.shift α β s).map (pt x y) = pt x (y + s) := by
  have hm : pt x y ∈ column α β := ⟨x, ⟨h₁, h₂⟩, rfl⟩
  simp only [Move.map, if_pos hm]
  exact pt_snd_add x y s

lemma Move.map_shift_pt_of_not_mem {α β x : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1) (hx₀ : 0 < x)
    (hx₁ : x < 1) (hx : x < α ∨ β < x) (y s : ℝ) :
    (Move.shift α β s).map (pt x y) = pt x y := by
  have hm : pt x y ∉ column α β := by
    rw [pt_mem_column_iff hα hβ hx₀ hx₁]
    rcases hx with h | h <;> intro h' <;> linarith [h'.1, h'.2]
  simp only [Move.map, if_neg hm]

lemma Move.map_turn_of_not_mem {a₁ a₂ ℓ : ℝ} {z : TwoTorus} (hz : z ∉ square a₁ a₂ ℓ)
    (ccw : Bool) : (Move.turn a₁ a₂ ℓ ccw).map z = z := by
  simp only [Move.map, if_neg hz]

/-- The quarter turn about the point `pt c₁ c₂` on the point `pt x y`. -/
lemma quarterTurn_pt (ccw : Bool) (c₁ c₂ x y : ℝ) :
    quarterTurn ccw (pt c₁ c₂) (pt x y) =
      if ccw then pt (c₁ - (y - c₂)) (c₂ + (x - c₁)) else pt (c₁ + (y - c₂)) (c₂ - (x - c₁)) := by
  cases ccw <;> simp [quarterTurn, pt]

/-- A quarter turn of the square `(a₁, a₁ + ℓ) × (a₂ + k, a₂ + k + ℓ)`, `k ∈ ℤ`, on a point of
it. -/
lemma Move.map_turn_pt_of_mem {a₁ a₂ ℓ x y : ℝ} (k : ℤ) (hx₁ : a₁ < x) (hx₂ : x < a₁ + ℓ)
    (hy₁ : a₂ + k < y) (hy₂ : y < a₂ + k + ℓ) (ccw : Bool) :
    (Move.turn a₁ a₂ ℓ ccw).map (pt x y) =
      if ccw then pt (a₁ + (a₂ + k + ℓ - y)) (a₂ + k + (x - a₁))
      else pt (a₁ + (y - (a₂ + k))) (a₂ + k + ℓ - (x - a₁)) := by
  have hm : pt x y ∈ square a₁ a₂ ℓ :=
    ⟨(x, y - k), ⟨⟨hx₁, hx₂⟩, ⟨by linarith, by linarith⟩⟩, by
      show pt x (y - k) = pt x y
      rw [sub_eq_add_neg, show -(k : ℝ) = ((-k : ℤ) : ℝ) by push_cast; ring,
        pt_add_intCast_right]⟩
  have hc : (((a₁ + ℓ / 2 : ℝ) : UnitAddCircle), ((a₂ + ℓ / 2 : ℝ) : UnitAddCircle)) =
      pt (a₁ + ℓ / 2) (a₂ + ℓ / 2) := rfl
  simp only [Move.map, if_pos hm, hc, quarterTurn_pt]
  cases ccw
  · simp only [Bool.false_eq_true, if_false]
    rw [pt_eq_pt_iff]
    exact ⟨⟨-k, by push_cast; ring⟩, ⟨k, by ring⟩⟩
  · simp only [if_true]
    rw [pt_eq_pt_iff]
    exact ⟨⟨k, by ring⟩, ⟨k, by ring⟩⟩

lemma Move.map_turn_pt_of_not_mem_x {a₁ a₂ ℓ x : ℝ} (ha₁ : 0 ≤ a₁) (hℓ : a₁ + ℓ ≤ 1)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hx : x ≤ a₁ ∨ a₁ + ℓ ≤ x) (y : ℝ) (ccw : Bool) :
    (Move.turn a₁ a₂ ℓ ccw).map (pt x y) = pt x y := by
  refine Move.map_turn_of_not_mem ?_ ccw
  rintro ⟨p, ⟨hp₁, hp₂⟩, hp⟩
  obtain ⟨k, hk⟩ := coe_eq_coe_iff'.1 (congrArg Prod.fst hp)
  have h1 : (-1 : ℤ) < k := by
    have : (-1 : ℝ) < k := by linarith [hp₁.1, hp₁.2]
    exact_mod_cast this
  have h2 : k < 1 := by
    have : (k : ℝ) < 1 := by linarith [hp₁.1, hp₁.2]
    exact_mod_cast this
  have : k = 0 := by omega
  subst this
  simp at hk
  rcases hx with h | h <;> linarith [hp₁.1, hp₁.2]

lemma Move.map_turn_pt_of_not_mem_y {a₁ a₂ ℓ y : ℝ}
    (hy : ∀ k : ℤ, y ≤ a₂ + k ∨ a₂ + k + ℓ ≤ y) (x : ℝ) (ccw : Bool) :
    (Move.turn a₁ a₂ ℓ ccw).map (pt x y) = pt x y := by
  refine Move.map_turn_of_not_mem ?_ ccw
  rintro ⟨p, ⟨hp₁, hp₂⟩, hp⟩
  obtain ⟨k, hk⟩ := coe_eq_coe_iff'.1 (congrArg Prod.snd hp)
  rcases hy k with h | h <;> linarith [hp₂.1, hp₂.2]

lemma Move.map_turn_mem_square {a₁ a₂ ℓ : ℝ} {z : TwoTorus} (hz : z ∈ square a₁ a₂ ℓ)
    (ccw : Bool) : (Move.turn a₁ a₂ ℓ ccw).map z ∈ square a₁ a₂ ℓ := by
  obtain ⟨p, ⟨hp₁, hp₂⟩, rfl⟩ := hz
  have h := Move.map_turn_pt_of_mem (a₁ := a₁) (a₂ := a₂) (ℓ := ℓ) (x := p.1) (y := p.2) 0
    hp₁.1 hp₁.2 (by simpa using hp₂.1) (by simpa using hp₂.2) ccw
  show (Move.turn a₁ a₂ ℓ ccw).map (pt p.1 p.2) ∈ _
  rw [h]
  cases ccw
  · simp only [Bool.false_eq_true, if_false]
    refine ⟨(a₁ + (p.2 - (a₂ + (0 : ℤ))), a₂ + (0 : ℤ) + ℓ - (p.1 - a₁)), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
    all_goals simp only []; push_cast; linarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]
  · simp only [if_true]
    refine ⟨(a₁ + (a₂ + (0 : ℤ) + ℓ - p.2), a₂ + (0 : ℤ) + (p.1 - a₁)), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
    all_goals simp only []; push_cast; linarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]

lemma square_subset_openColumn {α β a₁ a₂ ℓ : ℝ} (h₁ : α ≤ a₁) (h₂ : a₁ + ℓ ≤ β) :
    square a₁ a₂ ℓ ⊆ openColumn α β := by
  rintro z ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
  exact ⟨p.1, ⟨by linarith [hp₁.1], by linarith [hp₁.2]⟩, rfl⟩

/-! ## Sequences of moves -/

@[simp] lemma compose_nil (z : TwoTorus) : compose [] z = z := rfl

@[simp] lemma compose_cons (mv : Move) (ms : List Move) (z : TwoTorus) :
    compose (mv :: ms) z = compose ms (mv.map z) := rfl

@[simp] lemma compose_append (l₁ l₂ : List Move) (z : TwoTorus) :
    compose (l₁ ++ l₂) z = compose l₂ (compose l₁ z) := by
  simp [compose, List.foldl_append]

lemma compose_eq_self {ms : List Move} {z : TwoTorus} (h : ∀ mv ∈ ms, mv.map z = z) :
    compose ms z = z := by
  induction ms with
  | nil => rfl
  | cons mv ms ih =>
    rw [compose_cons, h mv (List.mem_cons_self ..)]
    exact ih (fun mv' hm => h mv' (List.mem_cons_of_mem _ hm))

lemma compose_mapsTo {ms : List Move} {S : Set TwoTorus} (h : ∀ mv ∈ ms, MapsTo mv.map S S) :
    MapsTo (compose ms) S S := by
  induction ms with
  | nil => exact mapsTo_id S
  | cons mv ms ih =>
    have h1 := h mv (List.mem_cons_self ..)
    have h2 := ih (fun mv' hm => h mv' (List.mem_cons_of_mem _ hm))
    exact fun z hz => h2 (h1 hz)

lemma quarterTurn_quarterTurn (ccw : Bool) (c z : TwoTorus) :
    quarterTurn ccw c (quarterTurn (!ccw) c z) = z := by
  cases ccw <;> refine Prod.ext ?_ ?_ <;> simp [quarterTurn]

lemma Move.map_surjective (mv : Move) : Function.Surjective mv.map := by
  cases mv with
  | shift α β s =>
    intro w
    have hcol : ∀ z : TwoTorus, ∀ c : UnitAddCircle, (z.1, c) ∈ column α β ↔ z ∈ column α β :=
      fun z c => Iff.rfl
    by_cases hw : w ∈ column α β
    · refine ⟨(w.1, w.2 - (s : UnitAddCircle)), ?_⟩
      have : (w.1, w.2 - (s : UnitAddCircle)) ∈ column α β := hw
      simp only [Move.map, if_pos this]
      ext <;> simp
    · exact ⟨w, by simp only [Move.map, if_neg hw]⟩
  | turn a₁ a₂ ℓ ccw =>
    intro w
    by_cases hw : w ∈ square a₁ a₂ ℓ
    · refine ⟨(Move.turn a₁ a₂ ℓ (!ccw)).map w, ?_⟩
      have h1 := Move.map_turn_mem_square hw (!ccw)
      have e : (Move.turn a₁ a₂ ℓ (!ccw)).map w = quarterTurn (!ccw) (((a₁ + ℓ / 2 : ℝ) :
          UnitAddCircle), ((a₂ + ℓ / 2 : ℝ) : UnitAddCircle)) w := by
        simp only [Move.map, if_pos hw]
      rw [e] at h1 ⊢
      simp only [Move.map, if_pos h1]
      exact quarterTurn_quarterTurn ccw _ w
    · exact ⟨w, Move.map_turn_of_not_mem hw ccw⟩

/-- Every move is a bijection of the torus; so is every sequence of moves. -/
lemma compose_surjective (ms : List Move) : Function.Surjective (compose ms) := by
  induction ms with
  | nil => exact Function.surjective_id
  | cons mv ms ih => exact ih.comp mv.map_surjective

/-- A move is aligned to the grid `(h/2)ℤ` if it moves points by multiples of `h/2`: a shift by a
multiple of `h/2`, or a turn of a square whose corners lie on the grid. -/
def Move.Aligned (h : ℝ) : Move → Prop
  | .shift _ _ s => OnGrid h s
  | .turn a₁ a₂ ℓ _ => OnGrid h a₁ ∧ OnGrid h a₂ ∧ OnGrid h ℓ

lemma Move.map_mem_generic_iff {h : ℝ} {N : ℕ} (hN : h * N = 1) {mv : Move}
    (hmv : mv.Aligned h) (z : TwoTorus) : mv.map z ∈ generic h ↔ z ∈ generic h := by
  cases mv with
  | shift α β s =>
    obtain ⟨x, y, -, -, -, -, rfl⟩ := exists_eq_pt z
    by_cases hm : pt x y ∈ column α β
    · have e : (Move.shift α β s).map (pt x y) = pt x (y + s) := by
        simp only [Move.map, if_pos hm]
        exact pt_snd_add x y s
      rw [e, pt_mem_generic_iff hN, pt_mem_generic_iff hN, onGrid_add_iff hmv]
    · simp only [Move.map, if_neg hm]
  | turn a₁ a₂ ℓ ccw =>
    obtain ⟨h₁, h₂, h₃⟩ := hmv
    by_cases hz : z ∈ square a₁ a₂ ℓ
    · obtain ⟨p, ⟨hp₁, hp₂⟩, rfl⟩ := hz
      have e := Move.map_turn_pt_of_mem (a₁ := a₁) (a₂ := a₂) (ℓ := ℓ) (x := p.1) (y := p.2) 0
        hp₁.1 hp₁.2 (by simpa using hp₂.1) (by simpa using hp₂.2) ccw
      show (Move.turn a₁ a₂ ℓ ccw).map (pt p.1 p.2) ∈ _ ↔ pt p.1 p.2 ∈ _
      have k1 : OnGrid h (a₁ + (a₂ + ((0 : ℤ) : ℝ) + ℓ - p.2)) ↔ OnGrid h p.2 := by
        rw [show a₁ + (a₂ + ((0 : ℤ) : ℝ) + ℓ - p.2) = (a₁ + a₂ + ℓ) - p.2 by push_cast; ring]
        exact onGrid_sub_left_iff ((h₁.add h₂).add h₃)
      have k2 : OnGrid h (a₂ + ((0 : ℤ) : ℝ) + (p.1 - a₁)) ↔ OnGrid h p.1 := by
        rw [show a₂ + ((0 : ℤ) : ℝ) + (p.1 - a₁) = p.1 + (a₂ - a₁) by push_cast; ring]
        exact onGrid_add_iff (h₂.sub h₁)
      have k3 : OnGrid h (a₁ + (p.2 - (a₂ + ((0 : ℤ) : ℝ)))) ↔ OnGrid h p.2 := by
        rw [show a₁ + (p.2 - (a₂ + ((0 : ℤ) : ℝ))) = p.2 + (a₁ - a₂) by push_cast; ring]
        exact onGrid_add_iff (h₁.sub h₂)
      have k4 : OnGrid h (a₂ + ((0 : ℤ) : ℝ) + ℓ - (p.1 - a₁)) ↔ OnGrid h p.1 := by
        rw [show a₂ + ((0 : ℤ) : ℝ) + ℓ - (p.1 - a₁) = (a₁ + a₂ + ℓ) - p.1 by push_cast; ring]
        exact onGrid_sub_left_iff ((h₁.add h₂).add h₃)
      cases ccw
      · simp only [Bool.false_eq_true, if_false] at e
        rw [e, pt_mem_generic_iff hN, pt_mem_generic_iff hN, k3, k4]; tauto
      · simp only [if_true] at e
        rw [e, pt_mem_generic_iff hN, pt_mem_generic_iff hN, k1, k2]; tauto
    · rw [Move.map_turn_of_not_mem hz]

lemma compose_mem_generic_iff {h : ℝ} {N : ℕ} (hN : h * N = 1) {ms : List Move}
    (hms : ∀ mv ∈ ms, mv.Aligned h) (z : TwoTorus) :
    compose ms z ∈ generic h ↔ z ∈ generic h := by
  induction ms generalizing z with
  | nil => exact Iff.rfl
  | cons mv ms ih =>
    rw [compose_cons, ih (fun mv' hm => hms mv' (List.mem_cons_of_mem _ hm)),
      Move.map_mem_generic_iff hN (hms mv (List.mem_cons_self ..))]

/-! ## The scales -/

lemma hmin_pos (hn : 0 < n) : 0 < hmin n J := by
  unfold hmin
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma hmin_mul_pow (hn : n ≠ 0) : hmin n J * ((n ^ J : ℕ) : ℝ) = 1 := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold hmin
  push_cast
  field_simp

lemma width_zero : width n J 0 = hmin n J := by
  simp [width]

lemma width_succ : width n J (m + 1) = n * width n J m := by
  unfold width
  ring

lemma width_pos (hn : 0 < n) : 0 < width n J m := by
  unfold width
  have := hmin_pos (J := J) hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma width_self (hn : n ≠ 0) : width n J J = 1 := by
  unfold width
  have := hmin_mul_pow (J := J) hn
  push_cast at this
  linarith

lemma width_mul_rows (hn : n ≠ 0) (hm : m ≤ J) : width n J m * (rows n J m : ℝ) = 1 := by
  have h1 := hmin_mul_pow (J := J) hn
  unfold width rows
  push_cast at h1 ⊢
  rw [← h1, show (n : ℝ) ^ J = n ^ m * n ^ (J - m) from by
    rw [← pow_add, Nat.add_sub_cancel' hm]]
  ring

lemma width_le_one (hn : 1 ≤ n) (hm : m ≤ J) : width n J m ≤ 1 := by
  have h1 := width_mul_rows (n := n) (J := J) (m := m) (by omega) hm
  have h2 : (1 : ℝ) ≤ (rows n J m : ℝ) := by
    unfold rows; exact_mod_cast Nat.one_le_pow _ _ hn
  have h3 := width_pos (n := n) (J := J) (m := m) (by omega)
  nlinarith

lemma le_of_width_le_one (hn : 2 ≤ n) (h : width n J m ≤ 1) : m ≤ J := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hnr : (1 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ J < (n : ℝ) ^ m := pow_lt_pow_right₀ hnr hlt
  have h2 : (n : ℝ) ^ J > 0 := by positivity
  unfold width hmin at h
  rw [mul_one_div, div_le_one h2] at h
  linarith

/-- For even `n`, half the width of a column of level `m + 1` is `n/2` widths of level `m`. -/
lemma width_succ_div_two (hn : Even n) :
    width n J (m + 1) / 2 = ((n / 2 : ℕ) : ℝ) * width n J m := by
  obtain ⟨k, hk⟩ := hn
  have : n / 2 = k := by omega
  rw [this, width_succ, hk]
  push_cast
  ring

lemma onGrid_width (n J m : ℕ) : OnGrid (hmin n J) (width n J m) := by
  exact ⟨2 * n ^ m, by unfold width; push_cast; ring⟩

lemma onGrid_width_div_two (n J m : ℕ) : OnGrid (hmin n J) (width n J m / 2) := by
  exact ⟨n ^ m, by unfold width; push_cast; ring⟩

lemma onGrid_subLeft (ha : ∃ j : ℕ, a = j * hmin n J) (m i : ℕ) :
    OnGrid (hmin n J) (subLeft n J m a i) := by
  obtain ⟨j, rfl⟩ := ha
  have h1 : OnGrid (hmin n J) (j * hmin n J) := ⟨2 * j, by push_cast; ring⟩
  have h2 : OnGrid (hmin n J) (((i : ℤ) - 1 : ℤ) * width n J m) :=
    (onGrid_width n J m).intCast_mul _
  unfold subLeft
  push_cast at h2
  exact h1.add h2

lemma subLeft_one : subLeft n J m a 1 = a := by
  simp [subLeft]

lemma subLeft_succ (i : ℕ) : subLeft n J m a (i + 1) = subLeft n J m a i + width n J m := by
  unfold subLeft
  push_cast
  ring

lemma subLeft_self_add_width (_hn : n ≠ 0) :
    subLeft n J m a n + width n J m = a + width n J (m + 1) := by
  unfold subLeft
  rw [width_succ]
  ring

end Superexponential

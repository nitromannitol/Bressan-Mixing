import Superexponential.Section2.Moves

/-!
# Section 2, Step 1: properties (b)_w and (c)_w

This file proves, by induction on the level, that the moves of `refine(D)` are valid, that they lie
in `D` or to its right and are aligned to the grid `(h_min/2)ℤ`, that `refine(D)` maps the open
column `D` into itself and the generic points to generic points, and properties (b)_w and (c)_w
of Section 2. The statements `Outside.refine_valid`, `Outside.totalCost_refine_le`,
`Outside.refine_fixes_left` and `Outside.refine_shifts_right` are those of
`Superexponential.Section2`.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential

variable {n J m : ℕ} {a : ℝ}

/-! ## The moves of `refine(D)` -/

/-- Every move of `refine n J (m + 1) a` is a move of one of its parts. -/
theorem forall_mem_refine_succ (P : Move → Prop)
    (h1 : P (shiftSub n J m a n)) (h2 : ∀ mv ∈ turnSub n J m a n, P mv)
    (h3 : ∀ mv ∈ refine n J m (subLeft n J m a n), P mv)
    (h4 : P (shiftSub n J m a (n - 1))) (h5 : ∀ mv ∈ turnSub n J m a (n - 1), P mv)
    (h6 : ∀ i < n - 2, (∀ mv ∈ swapSub n J m a (i + 2), P mv) ∧
      (∀ mv ∈ refine n J m (subLeft n J m a (i + 2)), P mv) ∧
      ∀ mv ∈ turnSub n J m a (i + 1), P mv)
    (h7 : ∀ mv ∈ refine n J m (subLeft n J m a 1), P mv) :
    ∀ mv ∈ refine n J (m + 1) a, P mv := by
  intro mv hmv
  simp only [refine, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_reverse,
    List.mem_range] at hmv
  rcases hmv with ((((rfl | h) | h) | (rfl | h)) | ⟨i, hi, h⟩) | h
  · exact h1
  · exact h2 mv h
  · exact h3 mv h
  · exact h4
  · exact h5 mv h
  · obtain ⟨hs, hr, ht⟩ := h6 i hi
    rcases h with ((h | h) | h) | h
    · exact hs mv h
    · exact hr mv h
    · exact hs mv h
    · exact ht mv h
  · exact h7 mv h

/-- The moves of a column of quarter turns. -/
lemma mem_quarterTurns {b ℓ : ℝ} {K : ℕ} {ccw : ℕ → Bool} {mv : Move}
    (h : mv ∈ quarterTurns b ℓ K ccw) : ∃ j < K, mv = .turn b ((j : ℝ) * ℓ) ℓ (ccw j) := by
  simp only [quarterTurns, List.mem_map, List.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨j, hj, rfl⟩

/-- The moves of a column of half turns. -/
lemma mem_halfTurns {b ℓ : ℝ} {K : ℕ} {mv : Move} (h : mv ∈ halfTurns b ℓ K) :
    ∃ j < K, mv = .turn b ((j : ℝ) * ℓ) ℓ true := by
  simp only [halfTurns, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at h
  obtain ⟨j, hj, h | h⟩ := h
  · exact ⟨j, hj, h⟩
  · exact ⟨j, hj, h⟩

/-- The moves of `swap(D_i)`. -/
lemma mem_swapSub {i : ℕ} {mv : Move} (h : mv ∈ swapSub n J m a i) :
    ∃ c : ℝ, (c = -(1 / 2) ∨ c = 1 / 2 ∨ c = 0) ∧ ∃ j < rows n J m,
      mv = .turn (subLeft n J m a i + c * width n J m) ((j : ℝ) * width n J m)
        (width n J m) true := by
  simp only [swapSub, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨j, hj, rfl⟩ := mem_halfTurns h
  refine ⟨c, ?_, j, hj, rfl⟩
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp

/-- `x_i` for `1 ≤ i ≤ n` lies in `D`. -/
lemma subLeft_bounds (hn : 0 < n) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    a ≤ subLeft n J m a i ∧ subLeft n J m a i + width n J m ≤ a + width n J (m + 1) := by
  have hw := width_pos (n := n) (J := J) (m := m) hn
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have hi2 : (i : ℝ) ≤ n := by exact_mod_cast h2
  unfold subLeft
  rw [width_succ]
  constructor <;> nlinarith

lemma subLeft_natGrid (ha : ∃ j : ℕ, a = j * hmin n J) {i : ℕ} (hi : 1 ≤ i) :
    ∃ j : ℕ, subLeft n J m a i = j * hmin n J := by
  obtain ⟨j, rfl⟩ := ha
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  refine ⟨j + k * n ^ m, ?_⟩
  unfold subLeft width
  push_cast
  ring

/-- The position of the moves of `shift(D_i)`, `turn(D_i)`, `swap(D_i)`: inside `D`. -/
def InColumn (a W : ℝ) : Move → Prop
  | .shift α β _ => a ≤ α ∧ α ≤ β ∧ β ≤ a + W
  | .turn a₁ _ ℓ _ => a ≤ a₁ ∧ 0 < ℓ ∧ a₁ + ℓ ≤ a + W

/-- The position of the moves of `refine(D)`: to the right of `a`, and the turns inside `D`. -/
def PosOK (a W : ℝ) : Move → Prop
  | .shift α β _ => a ≤ α ∧ α ≤ β ∧ β ≤ 1 ∧ β ≤ α + 1
  | .turn a₁ _ ℓ _ => a ≤ a₁ ∧ a₁ + ℓ ≤ a + W ∧ 0 < ℓ ∧ ℓ ≤ 1

lemma InColumn.posOK {a W : ℝ} {mv : Move} (ha : 0 ≤ a) (haW : a + W ≤ 1) (h : InColumn a W mv) :
    PosOK a W mv := by
  cases mv with
  | shift α β s =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, by linarith, by linarith⟩
  | turn a₁ a₂ ℓ ccw =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h3, h2, by linarith⟩

lemma PosOK.mono {a a' W W' : ℝ} {mv : Move} (h1 : a ≤ a') (h2 : a' + W' ≤ a + W)
    (h : PosOK a' W' mv) : PosOK a W mv := by
  cases mv with
  | shift α β s =>
    obtain ⟨h3, h4, h5, h6⟩ := h
    exact ⟨by linarith, h4, h5, h6⟩
  | turn a₁ a₂ ℓ ccw =>
    obtain ⟨h3, h4, h5, h6⟩ := h
    exact ⟨by linarith, by linarith, h5, h6⟩

lemma shiftSub_inside (hn : 0 < n) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    InColumn a (width n J (m + 1)) (shiftSub n J m a i) := by
  have hw := width_pos (n := n) (J := J) (m := m) hn
  obtain ⟨b1, b2⟩ := subLeft_bounds (a := a) (J := J) (m := m) hn h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

lemma turnSub_inside (hn : 0 < n) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    ∀ mv ∈ turnSub n J m a i, InColumn a (width n J (m + 1)) mv := by
  intro mv hmv
  obtain ⟨j, hj, rfl⟩ := mem_quarterTurns hmv
  have hw := width_pos (n := n) (J := J) (m := m) hn
  obtain ⟨b1, b2⟩ := subLeft_bounds (a := a) (J := J) (m := m) hn h1 h2
  exact ⟨b1, hw, b2⟩

lemma swapSub_inside (hn : 0 < n) {i : ℕ} (h1 : 2 ≤ i) (h2 : i + 1 ≤ n) :
    ∀ mv ∈ swapSub n J m a i, InColumn a (width n J (m + 1)) mv := by
  intro mv hmv
  obtain ⟨c, hc, j, hj, rfl⟩ := mem_swapSub hmv
  have hw := width_pos (n := n) (J := J) (m := m) hn
  have hi1 : (2 : ℝ) ≤ i := by exact_mod_cast h1
  have hi2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast h2
  have hc1 : -(1 / 2 : ℝ) ≤ c ∧ c ≤ 1 / 2 := by rcases hc with rfl | rfl | rfl <;> norm_num
  show a ≤ subLeft n J m a i + c * width n J m ∧ 0 < width n J m ∧
    subLeft n J m a i + c * width n J m + width n J m ≤ a + width n J (m + 1)
  unfold subLeft
  rw [width_succ]
  refine ⟨by nlinarith, hw, by nlinarith⟩

/-- The positions of the moves of `refine(D)`. -/
theorem refine_posOK (hn2 : 2 ≤ n) {m : ℕ} :
    ∀ {a : ℝ}, 0 ≤ a → a + width n J m ≤ 1 → ∀ mv ∈ refine n J m a, PosOK a (width n J m) mv := by
  induction m with
  | zero =>
    intro a ha haw mv hmv
    simp only [refine, List.mem_cons, List.not_mem_nil, or_false] at hmv
    subst hmv
    have := hmin_pos (n := n) (J := J) (by omega)
    rw [width_zero] at haw ⊢
    refine ⟨by linarith, by linarith, le_refl _, by linarith⟩
  | succ m ih =>
    intro a ha haw
    have hn : 0 < n := by omega
    have hW := width_pos (n := n) (J := J) (m := m + 1) hn
    have key : ∀ i, 1 ≤ i → i ≤ n → ∀ mv ∈ refine n J m (subLeft n J m a i),
        PosOK a (width n J (m + 1)) mv := by
      intro i h1 h2 mv hmv
      obtain ⟨b1, b2⟩ := subLeft_bounds (a := a) (J := J) (m := m) hn h1 h2
      exact PosOK.mono b1 b2 (ih (by linarith) (by linarith) mv hmv)
    have fin : ∀ mv, InColumn a (width n J (m + 1)) mv → PosOK a (width n J (m + 1)) mv :=
      fun mv h => h.posOK ha haw
    refine forall_mem_refine_succ _ ?_ ?_ (key n (by omega) le_rfl) ?_ ?_ ?_
      (key 1 le_rfl (by omega))
    · exact fin _ (shiftSub_inside hn (by omega) le_rfl)
    · exact fun mv h => fin _ (turnSub_inside hn (by omega) le_rfl mv h)
    · exact fin _ (shiftSub_inside hn (by omega) (by omega))
    · exact fun mv h => fin _ (turnSub_inside hn (by omega) (by omega) mv h)
    · intro i hi
      exact ⟨fun mv h => fin _ (swapSub_inside hn (by omega) (by omega) mv h),
        key (i + 2) (by omega) (by omega),
        fun mv h => fin _ (turnSub_inside hn (by omega) (by omega) mv h)⟩

/-- The moves of `refine(D)` are aligned to the grid `(h_min/2)ℤ`. -/
theorem refine_aligned (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (_haw : a + width n J m ≤ 1) : ∀ mv ∈ refine n J m a, mv.Aligned (hmin n J) := by
  clear _haw
  induction m generalizing a with
  | zero =>
    intro mv hmv
    simp only [refine, List.mem_cons, List.not_mem_nil, or_false] at hmv
    subst hmv
    exact ⟨-n, by push_cast; ring⟩
  | succ m ih =>
    have hn : 0 < n := by omega
    have key : ∀ i, 1 ≤ i → ∀ mv ∈ refine n J m (subLeft n J m a i),
        mv.Aligned (hmin n J) :=
      fun i hi mv hmv => ih (subLeft_natGrid ha hi) mv hmv
    have hshift : ∀ i, (shiftSub n J m a i).Aligned (hmin n J) := fun i =>
      (onGrid_width_div_two n J (m + 1)).neg
    have hturn : ∀ i, ∀ mv ∈ turnSub n J m a i, mv.Aligned (hmin n J) := by
      intro i mv hmv
      obtain ⟨j, hj, rfl⟩ := mem_quarterTurns hmv
      exact ⟨onGrid_subLeft ha m i, (onGrid_width n J m).intCast_mul (j : ℤ), onGrid_width n J m⟩
    have hswap : ∀ i, ∀ mv ∈ swapSub n J m a i, mv.Aligned (hmin n J) := by
      intro i mv hmv
      obtain ⟨c, hc, j, hj, rfl⟩ := mem_swapSub hmv
      refine ⟨?_, (onGrid_width n J m).intCast_mul (j : ℤ), onGrid_width n J m⟩
      have hw2 := onGrid_width_div_two n J m
      have hx := onGrid_subLeft ha m i
      rcases hc with rfl | rfl | rfl
      · rw [show subLeft n J m a i + -(1 / 2) * width n J m
          = subLeft n J m a i - width n J m / 2 by ring]
        exact hx.sub hw2
      · rw [show subLeft n J m a i + 1 / 2 * width n J m
          = subLeft n J m a i + width n J m / 2 by ring]
        exact hx.add hw2
      · simpa using hx
    refine forall_mem_refine_succ _ (hshift _) (hturn _) (key n (by omega)) (hshift _) (hturn _)
      ?_ (key 1 le_rfl)
    intro i hi
    exact ⟨hswap _, key (i + 2) (by omega), hturn _⟩

/-- `refine(D)` maps the generic points to generic points, and the other points to other
points. -/
theorem refine_mem_generic_iff (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J m ≤ 1) (z : TwoTorus) :
    compose (refine n J m a) z ∈ generic (hmin n J) ↔ z ∈ generic (hmin n J) :=
  compose_mem_generic_iff (hmin_mul_pow (by omega)) (refine_aligned hn2 ha haw) z

/-- `refine(D)` maps the open column `D` into itself. -/
theorem refine_mapsTo (hn2 : 2 ≤ n) (ha : 0 ≤ a) (haw : a + width n J m ≤ 1) :
    MapsTo (compose (refine n J m a)) (openColumn a (a + width n J m))
      (openColumn a (a + width n J m)) := by
  refine compose_mapsTo fun mv hmv => ?_
  have hp := refine_posOK hn2 ha haw mv hmv
  cases mv with
  | shift α β s =>
    rintro z ⟨t, ht, hz⟩
    exact ⟨t, ht, by rw [Move.map_shift_fst]; exact hz⟩
  | turn a₁ a₂ ℓ ccw =>
    intro z hz
    by_cases hzs : z ∈ square a₁ a₂ ℓ
    · exact square_subset_openColumn hp.1 hp.2.1 (Move.map_turn_mem_square hzs ccw)
    · rw [Move.map_turn_of_not_mem hzs]; exact hz

/-- The moves of `refine(D)` are valid: each shift moves a column of width at most one, and each
turn turns a square of side in `(0, 1]`. -/
theorem Outside.refine_valid (_hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) : ∀ mv ∈ refine n J m a, mv.Valid := by
  intro mv hmv
  have hp := refine_posOK hn2 ha haw mv hmv
  cases mv with
  | shift α β s => exact ⟨hp.2.1, hp.2.2.2⟩
  | turn a₁ a₂ ℓ ccw => exact ⟨hp.2.2.1, hp.2.2.2⟩

/-! ## Costs -/

lemma totalCost_append (l₁ l₂ : List Move) :
    totalCost (l₁ ++ l₂) = totalCost l₁ + totalCost l₂ := by
  simp [totalCost]

lemma totalCost_cons (mv : Move) (l : List Move) :
    totalCost (mv :: l) = mv.cost + totalCost l := by
  simp [totalCost]

lemma totalCost_quarterTurns (b ℓ : ℝ) (K : ℕ) (ccw : ℕ → Bool) :
    totalCost (quarterTurns b ℓ K ccw) = K * ℓ ^ 2 := by
  simp [totalCost, quarterTurns, Move.cost, List.map_map, Function.comp_def]

lemma totalCost_halfTurns (b ℓ : ℝ) (K : ℕ) : totalCost (halfTurns b ℓ K) = 2 * K * ℓ ^ 2 := by
  induction K with
  | zero => simp [totalCost, halfTurns]
  | succ K ih =>
    have : halfTurns b ℓ (K + 1) = halfTurns b ℓ K ++
        [.turn b ((K : ℝ) * ℓ) ℓ true, .turn b ((K : ℝ) * ℓ) ℓ true] := by
      simp [halfTurns, List.range_succ]
    rw [this, totalCost_append, ih]
    simp [totalCost, Move.cost]
    ring

lemma totalCost_flatMap_le {α : Type*} (l : List α) (f : α → List Move) (c : ℝ)
    (h : ∀ x ∈ l, totalCost (f x) ≤ c) : totalCost (l.flatMap f) ≤ l.length * c := by
  induction l with
  | nil => simp [totalCost]
  | cons x l ih =>
    rw [List.flatMap_cons, totalCost_append]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons]; push_cast; linarith

/-- `shift(D_i)` costs `w`. -/
lemma cost_shiftSub (hn : n ≠ 0) (i : ℕ) :
    (shiftSub n J m a i).cost = width n J (m + 1) := by
  have := width_pos (n := n) (J := J) (m := m + 1) (by omega)
  simp only [shiftSub, Move.cost]
  rw [abs_neg, abs_of_pos (by linarith)]
  ring

/-- `turn(D_i)` costs `ℓ`. -/
lemma totalCost_turnSub (hn : n ≠ 0) (hm : m ≤ J) (i : ℕ) :
    totalCost (turnSub n J m a i) = width n J m := by
  have := width_mul_rows hn hm (J := J)
  unfold turnSub
  rw [totalCost_quarterTurns]
  linear_combination (width n J m) * this

/-- `swap(D_i)` costs `10ℓ`. -/
lemma totalCost_swapSub (hn : n ≠ 0) (hm : m ≤ J) (i : ℕ) :
    totalCost (swapSub n J m a i) = 10 * width n J m := by
  have := width_mul_rows hn hm (J := J)
  simp only [swapSub, List.flatMap_cons, List.flatMap_nil, List.append_nil, totalCost_append,
    totalCost_halfTurns]
  linear_combination (10 * width n J m) * this

/-- **(c)_w**: `refine(D)` costs at most `(n + 23m)w`. -/
theorem Outside.totalCost_refine_le (_hn : Even n) (hn2 : 2 ≤ n) (hm : m ≤ J) :
    totalCost (refine n J m a) ≤ (n + 23 * m) * width n J m := by
  have hn0 : n ≠ 0 := by omega
  induction m generalizing a with
  | zero =>
    simp only [refine, totalCost_cons, Move.cost, width_zero]
    have := hmin_pos (n := n) (J := J) (by omega)
    have h1 : |(-(n * hmin n J / 2) : ℝ)| = n * hmin n J / 2 := by
      rw [abs_neg, abs_of_pos (by positivity)]
    simp [totalCost, h1]
    nlinarith
  | succ m ih =>
    have hm' : m ≤ J := by omega
    have hℓ := width_pos (n := n) (J := J) (m := m) (by omega)
    have hW : width n J (m + 1) = n * width n J m := width_succ
    set ℓ := width n J m with hℓdef
    have key : ∀ i, totalCost (refine n J m (subLeft n J m a i)) ≤ (n + 23 * m) * ℓ :=
      fun i => ih hm'
    have hA : ∀ i, totalCost (shiftSub n J m a i :: turnSub n J m a i) = n * ℓ + ℓ := by
      intro i
      rw [totalCost_cons, cost_shiftSub hn0, totalCost_turnSub hn0 hm', hW]
    have hD : totalCost ((List.range (n - 2)).reverse.flatMap fun i =>
          swapSub n J m a (i + 2) ++ refine n J m (subLeft n J m a (i + 2)) ++
            swapSub n J m a (i + 2) ++ turnSub n J m a (i + 1)) ≤
        ((n - 2 : ℕ) : ℝ) * (21 * ℓ + (n + 23 * m) * ℓ) := by
      have := totalCost_flatMap_le (List.range (n - 2)).reverse
        (fun i => swapSub n J m a (i + 2) ++ refine n J m (subLeft n J m a (i + 2)) ++
            swapSub n J m a (i + 2) ++ turnSub n J m a (i + 1)) (21 * ℓ + (n + 23 * m) * ℓ) ?_
      · simpa using this
      · intro i _
        simp only [totalCost_append, totalCost_swapSub hn0 hm', totalCost_turnSub hn0 hm']
        linarith [key (i + 2)]
    simp only [refine, totalCost_append]
    rw [hA, hA]
    have h1 := key n
    have h2 := key 1
    rw [Nat.cast_sub hn2] at hD
    push_cast at hD
    rw [hW]
    push_cast
    nlinarith

/-- **(b)_w**, first half: `refine(D)` fixes every point to the left of `D`. -/
theorem Outside.refine_fixes_left (_hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) : ∀ z ∈ openColumn 0 a, compose (refine n J m a) z = z := by
  rintro z ⟨t, ⟨ht₁, ht₂⟩, hz⟩
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.2
  have hzpt : z = pt t y := Prod.ext hz.symm hy.symm
  have hW := width_pos (n := n) (J := J) (m := m) (by omega)
  subst hzpt
  refine compose_eq_self fun mv hmv => ?_
  have hp := refine_posOK hn2 ha haw mv hmv
  cases mv with
  | shift α β s =>
    exact Move.map_shift_pt_of_not_mem (by linarith [hp.1]) hp.2.2.1 ht₁ (by linarith)
      (Or.inl (by linarith [hp.1])) y s
  | turn a₁ a₂ ℓ ccw =>
    exact Move.map_turn_pt_of_not_mem_x (by linarith [hp.1]) (by linarith [hp.2.1]) ht₁.le
      (by linarith) (Or.inl (by linarith [hp.1])) y ccw

/-- The moves `L` move the points of the vertical line `x = t` down by `d`. -/
def Shifts (t d : ℝ) (L : List Move) : Prop := ∀ y : ℝ, compose L (pt t y) = pt t (y - d)

lemma Shifts.congr {t d d' : ℝ} {L : List Move} (h : d = d') (hL : Shifts t d L) :
    Shifts t d' L := h ▸ hL

lemma shifts_of_fixes {t : ℝ} {L : List Move} (h : ∀ mv ∈ L, ∀ y, mv.map (pt t y) = pt t y) :
    Shifts t 0 L := fun y => by
  rw [compose_eq_self fun mv hmv => h mv hmv y, sub_zero]

lemma Shifts.append {t d₁ d₂ : ℝ} {L₁ L₂ : List Move} (h1 : Shifts t d₁ L₁)
    (h2 : Shifts t d₂ L₂) : Shifts t (d₁ + d₂) (L₁ ++ L₂) := fun y => by
  rw [compose_append, h1 y, h2 (y - d₁)]
  congr 1
  ring

lemma Shifts.flatMap {t d : ℝ} {α : Type*} (l : List α) (f : α → List Move)
    (h : ∀ x ∈ l, Shifts t d (f x)) : Shifts t (l.length * d) (l.flatMap f) := by
  induction l with
  | nil => exact shifts_of_fixes (by simp) |>.congr (by simp)
  | cons x l ih =>
    rw [List.flatMap_cons]
    refine Shifts.congr ?_ ((h x (List.mem_cons_self ..)).append
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx)))
    simp only [List.length_cons]
    push_cast
    ring

lemma InColumn.fix_right {a W t : ℝ} {mv : Move} (ha : 0 ≤ a) (_haW : a + W ≤ 1)
    (hW : 0 ≤ W) (ht : a + W < t) (ht1 : t < 1) (h : InColumn a W mv) (y : ℝ) :
    mv.map (pt t y) = pt t y := by
  cases mv with
  | shift α β s =>
    exact Move.map_shift_pt_of_not_mem (by linarith [h.1]) (by linarith [h.2.2]) (by linarith)
      ht1 (Or.inr (by linarith [h.2.2])) y s
  | turn a₁ a₂ ℓ ccw =>
    exact Move.map_turn_pt_of_not_mem_x (by linarith [h.1]) (by linarith [h.2.2]) (by linarith)
      ht1 (Or.inr (by linarith [h.2.2])) y ccw

/-- The auxiliary form of (b)_w, second half: on a vertical line to the right of `D`. -/
theorem refine_shifts_aux (hn2 : 2 ≤ n) {m : ℕ} :
    ∀ {a : ℝ}, 0 ≤ a → a + width n J m ≤ 1 → ∀ t : ℝ, a + width n J m < t → t < 1 →
      Shifts t (n * width n J m / 2) (refine n J m a) := by
  induction m with
  | zero =>
    intro a ha haw t ht ht1 y
    have hh := hmin_pos (n := n) (J := J) (by omega)
    rw [width_zero] at ht ⊢
    simp only [refine, compose_cons, compose_nil]
    rw [Move.map_shift_pt_of_mem (by linarith) ht1.le]
    congr 1
  | succ m ih =>
    intro a ha haw t ht ht1
    have hn : 0 < n := by omega
    have hW := width_pos (n := n) (J := J) (m := m + 1) hn
    have hℓ := width_pos (n := n) (J := J) (m := m) hn
    have key : ∀ i, 1 ≤ i → i ≤ n →
        Shifts t (n * width n J m / 2) (refine n J m (subLeft n J m a i)) := by
      intro i h1 h2
      obtain ⟨b1, b2⟩ := subLeft_bounds (a := a) (J := J) (m := m) hn h1 h2
      exact ih (by linarith) (by linarith) t (by linarith) ht1
    have fix : ∀ mv, InColumn a (width n J (m + 1)) mv → ∀ y, mv.map (pt t y) = pt t y :=
      fun mv h y => h.fix_right ha haw hW.le ht ht1 y
    have F1 : ∀ i, 1 ≤ i → i ≤ n → Shifts t 0 (shiftSub n J m a i :: turnSub n J m a i) := by
      intro i h1 h2
      refine shifts_of_fixes fun mv hmv => ?_
      rcases List.mem_cons.1 hmv with rfl | h
      · exact fix _ (shiftSub_inside hn h1 h2)
      · exact fix _ (turnSub_inside hn h1 h2 mv h)
    have FS : ∀ i, 2 ≤ i → i + 1 ≤ n → Shifts t 0 (swapSub n J m a i) := fun i h1 h2 =>
      shifts_of_fixes fun mv hmv => fix _ (swapSub_inside hn h1 h2 mv hmv)
    have FT : ∀ i, 1 ≤ i → i ≤ n → Shifts t 0 (turnSub n J m a i) := fun i h1 h2 =>
      shifts_of_fixes fun mv hmv => fix _ (turnSub_inside hn h1 h2 mv hmv)
    have FM : Shifts t (((List.range (n - 2)).reverse.length : ℕ) * (n * width n J m / 2))
        ((List.range (n - 2)).reverse.flatMap fun i =>
          swapSub n J m a (i + 2) ++ refine n J m (subLeft n J m a (i + 2)) ++
            swapSub n J m a (i + 2) ++ turnSub n J m a (i + 1)) := by
      refine Shifts.flatMap _ _ fun i hi => ?_
      rw [List.mem_reverse, List.mem_range] at hi
      refine Shifts.congr ?_ ((((FS (i + 2) (by omega) (by omega)).append
        (key (i + 2) (by omega) (by omega))).append
        (FS (i + 2) (by omega) (by omega))).append (FT (i + 1) (by omega) (by omega)))
      ring
    simp only [refine]
    refine Shifts.congr ?_ ((((((F1 n (by omega) le_rfl).append (key n (by omega) le_rfl)).append
      (F1 (n - 1) (by omega) (by omega))).append FM).append (key 1 le_rfl (by omega))))
    simp only [List.length_reverse, List.length_range]
    rw [Nat.cast_sub hn2, width_succ]
    push_cast
    ring

/-- **(b)_w**, second half: `refine(D)` moves every point to the right of `D` down by `nw/2`. -/
theorem Outside.refine_shifts_right (_hn : Even n) (hn2 : 2 ≤ n) (ha : 0 ≤ a)
    (haw : a + width n J m ≤ 1) :
    ∀ z ∈ openColumn (a + width n J m) 1,
      compose (refine n J m a) z = (z.1, z.2 - ((n * width n J m / 2 : ℝ) : UnitAddCircle)) := by
  rintro z ⟨t, ⟨ht₁, ht₂⟩, hz⟩
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.2
  have hzpt : z = pt t y := Prod.ext hz.symm hy.symm
  subst hzpt
  rw [refine_shifts_aux hn2 ha haw t ht₁ ht₂ y]
  exact (pt_snd_sub t y _).symm

end Superexponential

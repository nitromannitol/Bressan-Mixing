import Superexponential.Section2.Moves

/-!
# Section 2: the moves `shift(D_i)`, `turn(D_i)` and `swap(D_i)` on points

This file describes the effect of a column of quarter turns or of half turns on a point, and from
it the effect of the moves of Section 2 on the generic points:

* `shift(D_i) turn(D_i)` maps a generic point of `D_i` to a generic point of `D_i`, and maps a set
  that agrees with `A_w` on `D_i` to a set that agrees with `A_ℓ` on `D_i`, as in Figure 1
  (`f.refine`), and it fixes the generic points outside `D_i` (`prepare_stripes`,
  `prepare_fixes`);
* `swap(D_k)` exchanges the right half of `D_{k-1}` and the left half of `D_{k+1}`, each turned by
  a half turn in each row of height `ℓ`, and fixes the other generic points, as in Figure 4
  (`f.swap`) (`swapSub_pt_of_mem`, `swapSub_pt_of_not_mem`).

Throughout, `D` is a column of level `m + 1` with left edge `a`, of width `w = n^{m+1} h_min`, and
`ℓ = n^m h_min`.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential

variable {n J m : ℕ} {a : ℝ}

/-! ## Columns of quarter turns and of half turns -/

/-- The lower edge `ℓ⌊y/ℓ⌋` of the row of height `ℓ` that contains `y`. -/
def rowBase (ℓ y : ℝ) : ℝ := ⌊y / ℓ⌋ * ℓ

lemma rowBase_le {ℓ : ℝ} (hℓ : 0 < ℓ) (y : ℝ) : rowBase ℓ y ≤ y := by
  unfold rowBase
  exact (le_div_iff₀ hℓ).mp (Int.floor_le _)

lemma lt_rowBase_add {ℓ : ℝ} (hℓ : 0 < ℓ) (y : ℝ) : y < rowBase ℓ y + ℓ := by
  unfold rowBase
  have h := Int.lt_floor_add_one (y / ℓ)
  rw [div_lt_iff₀ hℓ] at h
  linarith

lemma rowBase_eq {ℓ y : ℝ} (hℓ : 0 < ℓ) (k : ℤ) (h₁ : k * ℓ ≤ y) (h₂ : y < k * ℓ + ℓ) :
    rowBase ℓ y = k * ℓ := by
  unfold rowBase
  have : ⌊y / ℓ⌋ = k := by
    rw [Int.floor_eq_iff, le_div_iff₀ hℓ, div_lt_iff₀ hℓ]
    exact ⟨h₁, by linarith⟩
  rw [this]

lemma rowBase_add_intCast_mul {ℓ : ℝ} (hℓ : 0 < ℓ) (y : ℝ) (k : ℤ) :
    rowBase ℓ (y + k * ℓ) = rowBase ℓ y + k * ℓ := by
  unfold rowBase
  have : (y + k * ℓ) / ℓ = y / ℓ + k := by field_simp
  rw [this, Int.floor_add_intCast]
  push_cast
  ring

/-- The half turn of a row of height `ℓ` keeps a point in its row. -/
lemma rowBase_reflect {ℓ y : ℝ} (hℓ : 0 < ℓ) (hy : ∀ k : ℤ, y ≠ k * ℓ) :
    rowBase ℓ (2 * rowBase ℓ y + ℓ - y) = rowBase ℓ y := by
  have h1 := rowBase_le hℓ y
  have h2 := lt_rowBase_add hℓ y
  have h3 : rowBase ℓ y ≠ y := fun h => hy ⌊y / ℓ⌋ (by unfold rowBase at h; exact h.symm)
  have h4 : rowBase ℓ y < y := lt_of_le_of_ne h1 h3
  have : rowBase ℓ y = ⌊y / ℓ⌋ * ℓ := rfl
  rw [rowBase_eq hℓ ⌊y / ℓ⌋]
  · rw [this]
  · linarith
  · linarith

/-- If a single index `j₀` of a list produces a block that maps `z` to `z'`, and all the other
blocks fix both `z` and `z'`, then the whole list of blocks maps `z` to `z'`. -/
lemma compose_flatMap_of_unique {l : List ℕ} (hl : l.Nodup) (g : ℕ → List Move) {j₀ : ℕ}
    (hj₀ : j₀ ∈ l) {z z' : TwoTorus} (h0 : compose (g j₀) z = z')
    (hfix : ∀ j ∈ l, j ≠ j₀ → ∀ mv ∈ g j, mv.map z = z ∧ mv.map z' = z') :
    compose (l.flatMap g) z = z' := by
  obtain ⟨s, t, hst⟩ := List.append_of_mem hj₀
  have hnd := hst ▸ hl
  rw [List.nodup_append] at hnd
  obtain ⟨-, hnd2, -⟩ := hnd
  have hs : ∀ j ∈ s, j ≠ j₀ := fun j hj hjj => by
    subst hjj
    have := (List.nodup_append.mp (hst ▸ hl)).2.1
    have h3 := hl
    rw [hst, List.nodup_append, List.nodup_cons] at h3
    exact (h3.2.2 j hj j (by simp)) rfl
  have ht : ∀ j ∈ t, j ≠ j₀ := fun j hj hjj => by
    subst hjj
    rw [hst, List.nodup_append, List.nodup_cons] at hl
    exact hl.2.1.1 hj
  rw [hst, List.flatMap_append, List.flatMap_cons, compose_append, compose_append]
  have e1 : compose (s.flatMap g) z = z := by
    apply compose_eq_self
    intro mv hmv
    obtain ⟨j, hj, hmv⟩ := List.mem_flatMap.mp hmv
    exact (hfix j (by rw [hst]; simp [hj]) (hs j hj) mv hmv).1
  rw [e1, h0]
  apply compose_eq_self
  intro mv hmv
  obtain ⟨j, hj, hmv⟩ := List.mem_flatMap.mp hmv
  exact (hfix j (by rw [hst]; simp [hj]) (ht j hj) mv hmv).2

/-- The row of height `ℓ` that contains `y`: its index `j₀` among the `K` rows of the torus, and
the integer `t` with `rowBase ℓ y = j₀ ℓ + t`. -/
lemma exists_row {ℓ y : ℝ} {K : ℕ} (hℓ : 0 < ℓ) (hK : (K : ℝ) * ℓ = 1)
    (hy : ∀ k : ℤ, y ≠ k * ℓ) :
    ∃ (j₀ : ℕ) (t : ℤ), j₀ < K ∧ j₀ = (⌊y / ℓ⌋ % (K : ℤ)).toNat ∧
      rowBase ℓ y = j₀ * ℓ + t ∧ rowBase ℓ y < y ∧
      ∀ y' : ℝ, rowBase ℓ y < y' → y' < rowBase ℓ y + ℓ →
        ∀ j : ℕ, j < K → j ≠ j₀ → ∀ k : ℤ, y' ≤ j * ℓ + k ∨ j * ℓ + k + ℓ ≤ y' := by
  have hK0 : K ≠ 0 := by
    rintro rfl
    simp at hK
  have hKpos : (0 : ℤ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK0
  set F := ⌊y / ℓ⌋ with hF
  have hmod0 : 0 ≤ F % (K : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hK0)
  have hmodlt : F % (K : ℤ) < K := Int.emod_lt_of_pos _ hKpos
  refine ⟨(F % (K : ℤ)).toNat, F / (K : ℤ), ?_, rfl, ?_, ?_, ?_⟩
  · omega
  · have h1 : (((F % (K : ℤ)).toNat : ℕ) : ℤ) = F % (K : ℤ) := Int.toNat_of_nonneg hmod0
    have h2 : F % (K : ℤ) + (K : ℤ) * (F / (K : ℤ)) = F := Int.emod_add_mul_ediv F K
    have h3 : (((F % (K : ℤ)).toNat : ℕ) : ℝ) + (K : ℝ) * ((F / (K : ℤ) : ℤ) : ℝ) = (F : ℝ) := by
      have : (((F % (K : ℤ)).toNat : ℕ) : ℤ) + (K : ℤ) * (F / (K : ℤ)) = F := by omega
      exact_mod_cast this
    show (F : ℝ) * ℓ = _
    rw [← h3]
    have : (K : ℝ) * ℓ = 1 := hK
    linear_combination ((F / (K : ℤ) : ℤ) : ℝ) * this
  · have h1 := rowBase_le hℓ y
    exact lt_of_le_of_ne h1 (fun h => hy F (by unfold rowBase at h; exact h.symm))
  · intro y' hy₁ hy₂ j hj hjj k
    have h2 : F % (K : ℤ) + (K : ℤ) * (F / (K : ℤ)) = F := Int.emod_add_mul_ediv F K
    have hne : (j : ℤ) + K * k ≠ F := by
      intro h
      apply hjj
      have : F % (K : ℤ) = j := by
        rw [← h]; rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    have hrow : rowBase ℓ y = F * ℓ := rfl
    have e : (j : ℝ) * ℓ + k = ((j : ℤ) + K * k : ℤ) * ℓ := by
      push_cast
      linear_combination (-(k : ℝ)) * hK
    rcases lt_or_gt_of_ne hne with h | h
    · right
      have : (((j : ℤ) + K * k + 1 : ℤ) : ℝ) ≤ F := by exact_mod_cast h
      push_cast at this
      rw [hrow] at hy₁
      push_cast at e
      nlinarith
    · left
      have : (F : ℝ) + 1 ≤ (((j : ℤ) + K * k : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this
      rw [hrow] at hy₂
      push_cast at e
      nlinarith

/-- A column of quarter turns acts on a point of the column, off the lines `y ∈ ℓℤ`, by the
quarter turn of the square that contains it. -/
theorem compose_quarterTurns_pt {b ℓ x y : ℝ} {K : ℕ} (hℓ : 0 < ℓ) (hK : (K : ℝ) * ℓ = 1)
    (hx₁ : b < x) (hx₂ : x < b + ℓ) (hy : ∀ k : ℤ, y ≠ k * ℓ) (ccw : ℕ → Bool) :
    compose (quarterTurns b ℓ K ccw) (pt x y) =
      if ccw (⌊y / ℓ⌋ % (K : ℤ)).toNat then
        pt (b + (rowBase ℓ y + ℓ - y)) (rowBase ℓ y + (x - b))
      else pt (b + (y - rowBase ℓ y)) (rowBase ℓ y + ℓ - (x - b)) := by
  obtain ⟨j₀, t, hj₀K, hj₀, hrow, hlow, hother⟩ := exists_row hℓ hK hy
  have hhigh := lt_rowBase_add hℓ y
  have e : (⌊y / ℓ⌋ % (K : ℤ)).toNat = j₀ := hj₀.symm
  rw [e]
  have hmain := Move.map_turn_pt_of_mem (a₁ := b) (a₂ := (j₀ : ℝ) * ℓ) (ℓ := ℓ) (x := x) (y := y)
    t hx₁ hx₂ (by linarith) (by linarith) (ccw j₀)
  rw [← hrow] at hmain
  unfold quarterTurns
  rw [← List.flatMap_singleton' (List.range K), List.map_flatMap]
  simp only [List.map_cons, List.map_nil]
  have hy1 : rowBase ℓ y < y := hlow
  have hxs : ∀ y' : ℝ, rowBase ℓ y < y' → y' < rowBase ℓ y + ℓ → ∀ j : ℕ, j < K → j ≠ j₀ →
      ∀ (ccw' : Bool) (x' : ℝ), (Move.turn b ((j : ℝ) * ℓ) ℓ ccw').map (pt x' y') = pt x' y' :=
    fun y' h1 h2 j hj hjj ccw' x' =>
      Move.map_turn_pt_of_not_mem_y (hother y' h1 h2 j hj hjj) x' ccw'
  have hxs' : ∀ j : ℕ, j < K → j ≠ j₀ → ∀ (ccw' : Bool) (x' : ℝ) (y' : ℝ),
      rowBase ℓ y < y' → y' < rowBase ℓ y + ℓ →
        (Move.turn b ((j : ℝ) * ℓ) ℓ ccw').map (pt x' y') = pt x' y' :=
    fun j hj hjj ccw' x' y' h1 h2 => hxs y' h1 h2 j hj hjj ccw' x'
  split_ifs with hc
  all_goals
    apply compose_flatMap_of_unique (List.nodup_range) _ (List.mem_range.mpr hj₀K)
    · simp only [compose_cons, compose_nil]
      simpa [hc] using hmain
    · intro j hj hjj mv hmv
      simp only [List.mem_singleton] at hmv
      subst hmv
      have hj' := List.mem_range.mp hj
      refine ⟨hxs' j hj' hjj _ _ y hy1 hhigh, hxs' j hj' hjj _ _ _ ?_ ?_⟩ <;> linarith

theorem compose_quarterTurns_pt_of_not_mem {b ℓ x : ℝ} (hb : 0 ≤ b) (hbℓ : b + ℓ ≤ 1)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hx : x ≤ b ∨ b + ℓ ≤ x) (y : ℝ) (K : ℕ) (ccw : ℕ → Bool) :
    compose (quarterTurns b ℓ K ccw) (pt x y) = pt x y := by
  apply compose_eq_self
  intro mv hmv
  unfold quarterTurns at hmv
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hmv
  exact Move.map_turn_pt_of_not_mem_x hb hbℓ hx₀ hx₁ hx y _

/-- A column of half turns acts on a point of the column, off the lines `y ∈ ℓℤ`, by the half
turn of the square that contains it. -/
theorem compose_halfTurns_pt {b ℓ x y : ℝ} {K : ℕ} (hℓ : 0 < ℓ) (hK : (K : ℝ) * ℓ = 1)
    (hx₁ : b < x) (hx₂ : x < b + ℓ) (hy : ∀ k : ℤ, y ≠ k * ℓ) :
    compose (halfTurns b ℓ K) (pt x y) = pt (2 * b + ℓ - x) (2 * rowBase ℓ y + ℓ - y) := by
  obtain ⟨j₀, t, hj₀K, -, hrow, hlow, hother⟩ := exists_row hℓ hK hy
  have hhigh := lt_rowBase_add hℓ y
  have hm1 := Move.map_turn_pt_of_mem (a₁ := b) (a₂ := (j₀ : ℝ) * ℓ) (ℓ := ℓ) (x := x) (y := y)
    t hx₁ hx₂ (by linarith) (by linarith) true
  rw [← hrow] at hm1
  simp only [if_true] at hm1
  have hm2 := Move.map_turn_pt_of_mem (a₁ := b) (a₂ := (j₀ : ℝ) * ℓ) (ℓ := ℓ)
    (x := b + (rowBase ℓ y + ℓ - y)) (y := rowBase ℓ y + (x - b))
    t (by linarith) (by linarith) (by linarith) (by linarith) true
  rw [← hrow] at hm2
  simp only [if_true] at hm2
  have hxs : ∀ y' : ℝ, rowBase ℓ y < y' → y' < rowBase ℓ y + ℓ → ∀ j : ℕ, j < K → j ≠ j₀ →
      ∀ (ccw' : Bool) (x' : ℝ), (Move.turn b ((j : ℝ) * ℓ) ℓ ccw').map (pt x' y') = pt x' y' :=
    fun y' h1 h2 j hj hjj ccw' x' =>
      Move.map_turn_pt_of_not_mem_y (hother y' h1 h2 j hj hjj) x' ccw'
  unfold halfTurns
  apply compose_flatMap_of_unique (List.nodup_range) _ (List.mem_range.mpr hj₀K)
  · simp only [compose_cons, compose_nil]
    rw [hm1, hm2]
    have e1 : b + (rowBase ℓ y + ℓ - (rowBase ℓ y + (x - b))) = 2 * b + ℓ - x := by ring
    have e2 : rowBase ℓ y + (b + (rowBase ℓ y + ℓ - y) - b) = 2 * rowBase ℓ y + ℓ - y := by ring
    rw [e1, e2]
  · intro j hj hjj mv hmv
    have hj' := List.mem_range.mp hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmv
    have hmv' : mv = .turn b ((j : ℝ) * ℓ) ℓ true := by rcases hmv with h | h <;> exact h
    subst hmv'
    refine ⟨hxs y hlow hhigh j hj' hjj _ _, hxs _ ?_ ?_ j hj' hjj _ _⟩ <;> linarith

theorem compose_halfTurns_pt_of_not_mem {b ℓ x : ℝ} (hb : 0 ≤ b) (hbℓ : b + ℓ ≤ 1)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hx : x ≤ b ∨ b + ℓ ≤ x) (y : ℝ) (K : ℕ) :
    compose (halfTurns b ℓ K) (pt x y) = pt x y := by
  apply compose_eq_self
  intro mv hmv
  unfold halfTurns at hmv
  obtain ⟨j, -, hmv⟩ := List.mem_flatMap.mp hmv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmv
  rcases hmv with rfl | rfl <;> exact Move.map_turn_pt_of_not_mem_x hb hbℓ hx₀ hx₁ hx y _

/-! ## `shift(D_i)` and `turn(D_i)` -/

lemma ha_nonneg (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J) : 0 ≤ a := by
  obtain ⟨j, rfl⟩ := ha
  exact mul_nonneg (Nat.cast_nonneg _) (hmin_pos (by omega)).le

lemma subLeft_nonneg (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J) {i : ℕ} (hi : 1 ≤ i) :
    0 ≤ subLeft n J m a i := by
  have h0 := ha_nonneg hn2 ha
  have hw := width_pos (n := n) (J := J) (m := m) (by omega)
  have : (1 : ℝ) ≤ i := by exact_mod_cast hi
  unfold subLeft
  nlinarith

lemma subLeft_add_le (hn2 : 2 ≤ n) (haw : a + width n J (m + 1) ≤ 1) {i : ℕ} (hin : i ≤ n) :
    subLeft n J m a i + width n J m ≤ 1 := by
  have hw := width_pos (n := n) (J := J) (m := m) (by omega)
  have : (i : ℝ) ≤ n := by exact_mod_cast hin
  rw [width_succ] at haw
  unfold subLeft
  nlinarith

/-- A generic point is `pt x y` with `0 < x < 1` and `x`, `y` off the grid. -/
lemma exists_pt_of_mem_generic (hn2 : 2 ≤ n) {z : TwoTorus} (hz : z ∈ generic (hmin n J)) :
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ ¬ OnGrid (hmin n J) x ∧ ¬ OnGrid (hmin n J) y ∧ z = pt x y := by
  obtain ⟨x, y, hx₀, hx₁, -, -, rfl⟩ := exists_eq_pt z
  have := (pt_mem_generic_iff (hmin_mul_pow (n := n) (J := J) (by omega)) x y).mp hz
  refine ⟨x, y, lt_of_le_of_ne hx₀ ?_, hx₁, this.1, this.2, rfl⟩
  rintro rfl
  exact this.1 (onGrid_zero _)

lemma pt_generic_iff (hn2 : 2 ≤ n) (x y : ℝ) :
    pt x y ∈ generic (hmin n J) ↔ ¬ OnGrid (hmin n J) x ∧ ¬ OnGrid (hmin n J) y :=
  pt_mem_generic_iff (hmin_mul_pow (n := n) (J := J) (by omega)) x y

/-- `shift(D_i)` moves the right half of `D_i` down by `w/2`. -/
theorem shiftSub_map_of_mem (i : ℕ) :
    ∀ z ∈ openColumn (subLeft n J m a i + width n J m / 2) (subLeft n J m a i + width n J m),
      (shiftSub n J m a i).map z = (z.1, z.2 - ((width n J (m + 1) / 2 : ℝ) : UnitAddCircle)) := by
  intro z hz
  obtain ⟨t, ht, htz⟩ := hz
  have hzc : z ∈ column (subLeft n J m a i + width n J m / 2) (subLeft n J m a i + width n J m) :=
    ⟨t, ⟨ht.1.le, ht.2.le⟩, htz⟩
  unfold shiftSub
  simp only [Move.map, hzc, if_true]
  rw [sub_eq_add_neg, ← AddCircle.coe_neg]

/-- `shift(D_i)` fixes the generic points outside the right half of `D_i`. -/
theorem shiftSub_map_of_not_mem (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∀ z ∈ generic (hmin n J),
      z ∉ openColumn (subLeft n J m a i + width n J m / 2) (subLeft n J m a i + width n J m) →
        (shiftSub n J m a i).map z = z := by
  intro z hz hzo
  obtain ⟨x, y, hx₀, hx₁, hxg, -, rfl⟩ := exists_pt_of_mem_generic hn2 hz
  have h0 := subLeft_nonneg hn2 ha (m := m) hi
  have h1 := subLeft_add_le hn2 haw (m := m) hin
  have hw := width_pos (n := n) (J := J) (m := m) (by omega)
  have hα : OnGrid (hmin n J) (subLeft n J m a i + width n J m / 2) :=
    (onGrid_subLeft ha m i).add (onGrid_width_div_two n J m)
  have hβ : OnGrid (hmin n J) (subLeft n J m a i + width n J m) :=
    (onGrid_subLeft ha m i).add (onGrid_width n J m)
  rw [pt_mem_openColumn_iff (by linarith) h1 hx₀.le hx₁] at hzo
  have hxα : x ≠ subLeft n J m a i + width n J m / 2 := fun h => hxg (h ▸ hα)
  have hxβ : x ≠ subLeft n J m a i + width n J m := fun h => hxg (h ▸ hβ)
  have hxc : x < subLeft n J m a i + width n J m / 2 ∨ subLeft n J m a i + width n J m < x := by
    by_contra hcon
    push Not at hcon
    apply hzo
    exact ⟨lt_of_le_of_ne hcon.1 (Ne.symm hxα), lt_of_le_of_ne hcon.2 hxβ⟩
  unfold shiftSub
  exact Move.map_shift_pt_of_not_mem (by linarith) h1 hx₀ hx₁ hxc y _

/-- `turn(D_i)` fixes the generic points outside `D_i`. -/
theorem turnSub_fixes (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∀ z ∈ generic (hmin n J), z ∉ openColumn (subLeft n J m a i) (subLeft n J m a i + width n J m) →
      compose (turnSub n J m a i) z = z := by
  intro z hz hzo
  obtain ⟨x, y, hx₀, hx₁, -, -, rfl⟩ := exists_pt_of_mem_generic hn2 hz
  have h0 := subLeft_nonneg hn2 ha (m := m) hi
  have h1 := subLeft_add_le hn2 haw (m := m) hin
  rw [pt_mem_openColumn_iff h0 h1 hx₀.le hx₁] at hzo
  have hxc : x ≤ subLeft n J m a i ∨ subLeft n J m a i + width n J m ≤ x := by
    by_contra hcon
    push Not at hcon
    exact hzo hcon
  exact compose_quarterTurns_pt_of_not_mem h0 h1 hx₀.le hx₁ hxc y _ _

lemma fract_div_lt_half (n : ℕ) (hn : Even n) (hn0 : 0 < n) (u : ℝ) :
    Int.fract (u / n) < 1 / 2 ↔ ⌊u⌋ % (n : ℤ) < ((n / 2 : ℕ) : ℤ) := by
  obtain ⟨c, rfl⟩ := hn
  have hc : 0 < c := by omega
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  set F := ⌊u⌋ with hF
  have hn' : ((c + c : ℕ) : ℝ) = 2 * c := by push_cast; ring
  have hdiv : (c + c) / 2 = c := by omega
  rw [hdiv]
  have hu0 := Int.floor_le u
  have hu1 := Int.lt_floor_add_one u
  -- u = F % n + n * (F / n) + fract
  have hmod := Int.emod_add_mul_ediv F ((c + c : ℕ) : ℤ)
  have hm0 : 0 ≤ F % ((c + c : ℕ) : ℤ) := Int.emod_nonneg _ (by omega)
  have hm1 : F % ((c + c : ℕ) : ℤ) < ((c + c : ℕ) : ℤ) := Int.emod_lt_of_pos _ (by omega)
  set r := F % ((c + c : ℕ) : ℤ) with hr
  set q := F / ((c + c : ℕ) : ℤ) with hq
  have hFr : (F : ℝ) = r + (2 * c) * q := by
    have : (F : ℤ) = r + ((c + c : ℕ) : ℤ) * q := hmod.symm
    have := congrArg (fun t : ℤ => (t : ℝ)) this
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at this
    rw [this]; push_cast; ring
  have hf0 := Int.fract_nonneg u
  have hf1 := Int.fract_lt_one u
  have hu : u = F + Int.fract u := by rw [hF]; exact (Int.floor_add_fract u).symm
  have hrR : (r : ℝ) + 1 ≤ 2 * c := by
    have : r + 1 ≤ ((c + c : ℕ) : ℤ) := by omega
    have := (by exact_mod_cast this : ((r : ℝ)) + 1 ≤ ((c + c : ℕ) : ℝ))
    rw [hn'] at this; exact this
  have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast hm0
  have hfr : Int.fract (u / (2 * c)) = (r + Int.fract u) / (2 * c) := by
    rw [Int.fract_eq_iff]
    refine ⟨by positivity, ?_, q, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · field_simp
      linarith
  rw [hn'] at *
  rw [hfr, div_lt_iff₀ (by positivity)]
  constructor
  · intro h
    have : (r : ℝ) < c := by linarith
    exact_mod_cast this
  · intro h
    have : (r : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : r + 1 ≤ (c : ℤ))
    linarith

lemma fract_sub_half_lt_iff (u : ℝ) : Int.fract (u - 1 / 2) < 1 / 2 ↔ ¬ Int.fract u < 1 / 2 := by
  have hf0 := Int.fract_nonneg u
  have hf1 := Int.fract_lt_one u
  have hu : u = ⌊u⌋ + Int.fract u := (Int.floor_add_fract u).symm
  by_cases h : Int.fract u < 1 / 2
  · simp only [h, not_true_eq_false, iff_false, not_lt]
    have : Int.fract (u - 1 / 2) = Int.fract u + 1 / 2 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊u⌋ - 1, ?_⟩
      push_cast
      linarith
    rw [this]; linarith
  · simp only [h, not_false_eq_true, iff_true]
    have : Int.fract (u - 1 / 2) = Int.fract u - 1 / 2 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊u⌋, ?_⟩
      linarith
    rw [this]; linarith

lemma fract_row_div {ℓ s : ℝ} (hℓ : 0 < ℓ) (F : ℤ) (hs₀ : 0 ≤ s) (hs₁ : s < ℓ) :
    Int.fract ((F * ℓ + s) / ℓ) = s / ℓ := by
  have : (F * ℓ + s) / ℓ = (F : ℝ) + s / ℓ := by field_simp
  rw [this, Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨by positivity, by rw [div_lt_one hℓ]; exact hs₁⟩

lemma pt_row_mem_stripes_iff {ℓ : ℝ} {N : ℕ} (hℓ : 0 < ℓ) (hN : ℓ * N = 1) (x y s : ℝ)
    (hs₀ : 0 ≤ s) (hs₁ : s < ℓ) : pt x (rowBase ℓ y + s) ∈ stripes ℓ ↔ s < ℓ / 2 := by
  rw [pt_mem_stripes_iff hN]
  have := fract_row_div hℓ ⌊y / ℓ⌋ hs₀ hs₁
  unfold rowBase
  rw [this, div_lt_iff₀ hℓ]
  constructor <;> intro h <;> linarith

lemma onGrid_rowBase (n J m : ℕ) (y : ℝ) : OnGrid (hmin n J) (rowBase (width n J m) y) :=
  (onGrid_width n J m).intCast_mul _

lemma turn_ccw_iff (hn : Even n) (hn2 : 2 ≤ n) {K : ℕ} (hnK : n ∣ K)
    (hK : (K : ℝ) * width n J m = 1) (y : ℝ) :
    Int.fract (((⌊y / width n J m⌋ % (K : ℤ)).toNat : ℝ) * width n J m / width n J (m + 1))
        < 1 / 2 ↔
      Int.fract (y / width n J (m + 1)) < 1 / 2 := by
  have hK0 : K ≠ 0 := by
    rintro rfl
    simp at hK
  have hw := width_pos (n := n) (J := J) (m := m) (by omega)
  have hmod0 : 0 ≤ ⌊y / width n J m⌋ % (K : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hK0)
  set j₀ := (⌊y / width n J m⌋ % (K : ℤ)).toNat with hj₀
  have hj₀' : (j₀ : ℤ) = ⌊y / width n J m⌋ % (K : ℤ) := Int.toNat_of_nonneg hmod0
  have e1 : (j₀ : ℝ) * width n J m / width n J (m + 1) = (j₀ : ℝ) / n := by
    rw [width_succ]; field_simp
  have e2 : y / width n J (m + 1) = y / width n J m / n := by
    rw [width_succ]; field_simp
  rw [e1, e2, fract_div_lt_half n hn (by omega), fract_div_lt_half n hn (by omega)]
  have : ⌊(j₀ : ℝ)⌋ = (j₀ : ℤ) := Int.floor_natCast j₀
  rw [this, hj₀']
  rw [Int.emod_emod_of_dvd _ (by exact_mod_cast hnK)]

lemma rows_dvd (hm : m < J) : n ∣ rows n J m := by
  unfold rows
  exact dvd_pow_self n (by omega)

/-- The effect of `turn(D_i)` on a point of `D_i` off the grid. -/
lemma turnSub_pt (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {i : ℕ} {x y : ℝ}
    (hx₁ : subLeft n J m a i < x) (hx₂ : x < subLeft n J m a i + width n J m)
    (hxg : ¬ OnGrid (hmin n J) x) (hyg : ¬ OnGrid (hmin n J) y) :
    ∃ x' y' : ℝ, compose (turnSub n J m a i) (pt x y) = pt x' y' ∧
      subLeft n J m a i < x' ∧ x' < subLeft n J m a i + width n J m ∧
      ¬ OnGrid (hmin n J) x' ∧ ¬ OnGrid (hmin n J) y' ∧
      (pt x' y' ∈ stripes (width n J m) ↔
        (Int.fract (y / width n J (m + 1)) < 1 / 2 ∧ x < subLeft n J m a i + width n J m / 2) ∨
        (¬ Int.fract (y / width n J (m + 1)) < 1 / 2 ∧
          subLeft n J m a i + width n J m / 2 < x)) := by
  have hmJ : m + 1 ≤ J := le_of_width_le_one hn2 (by
    have h0 := ha_nonneg hn2 ha
    linarith)
  have hℓ := width_pos (n := n) (J := J) (m := m) (by omega)
  have hK : (rows n J m : ℝ) * width n J m = 1 := by
    rw [mul_comm]; exact width_mul_rows (by omega) (by omega)
  have hN : width n J m * (rows n J m : ℝ) = 1 := width_mul_rows (by omega) (by omega)
  set b := subLeft n J m a i with hb
  set ℓ := width n J m with hℓdef
  have hbg : OnGrid (hmin n J) b := onGrid_subLeft ha m i
  have hℓg : OnGrid (hmin n J) ℓ := onGrid_width n J m
  have hy : ∀ k : ℤ, y ≠ k * ℓ := fun k h => hyg (h ▸ hℓg.intCast_mul k)
  have hyp := compose_quarterTurns_pt (b := b) (ℓ := ℓ) (K := rows n J m) hℓ hK hx₁ hx₂ hy
    (fun j : ℕ => decide (Int.fract ((j : ℝ) * width n J m / width n J (m + 1)) < 1 / 2))
  have hccw := turn_ccw_iff (J := J) (m := m) hn hn2 (rows_dvd (by omega)) hK y
  have hr0 := rowBase_le hℓ y
  have hr1 := lt_rowBase_add hℓ y
  have hr2 : rowBase ℓ y ≠ y := fun h => hy ⌊y / ℓ⌋ (by unfold rowBase at h; exact h.symm)
  have hr3 : rowBase ℓ y < y := lt_of_le_of_ne hr0 hr2
  have hrg := onGrid_rowBase n J m y
  have hxb : ¬ OnGrid (hmin n J) (x - b) := fun h => hxg (by
    have := h.add hbg
    simpa using this)
  unfold turnSub
  rw [hyp]
  by_cases hp : Int.fract (y / width n J (m + 1)) < 1 / 2
  · have hc : Int.fract (((⌊y / ℓ⌋ % (rows n J m : ℤ)).toNat : ℝ) * width n J m /
        width n J (m + 1)) < 1 / 2 := hccw.mpr hp
    simp only [hc, decide_true, if_true]
    refine ⟨b + (rowBase ℓ y + ℓ - y), rowBase ℓ y + (x - b), rfl, by linarith, by linarith,
      ?_, ?_, ?_⟩
    · intro h
      apply hyg
      have h2 : OnGrid (hmin n J) ((b + (rowBase ℓ y + ℓ)) - (b + (rowBase ℓ y + ℓ - y))) :=
        (onGrid_sub_left_iff (hbg.add (hrg.add hℓg))).mpr h |> fun h' =>
          (hbg.add (hrg.add hℓg)).sub h
      have e : (b + (rowBase ℓ y + ℓ)) - (b + (rowBase ℓ y + ℓ - y)) = y := by ring
      rwa [e] at h2
    · intro h
      apply hxb
      have : OnGrid (hmin n J) (rowBase ℓ y + (x - b) - rowBase ℓ y) := h.sub hrg
      simpa using this
    · rw [pt_row_mem_stripes_iff hℓ hN _ y (x - b) (by linarith) (by linarith)]
      constructor
      · intro h
        exact Or.inl ⟨hp, by linarith⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · linarith
        · exact absurd hp h
  · have hc : ¬ Int.fract (((⌊y / ℓ⌋ % (rows n J m : ℤ)).toNat : ℝ) * width n J m /
        width n J (m + 1)) < 1 / 2 := fun h => hp (hccw.mp h)
    simp only [hc, decide_false, Bool.false_eq_true, if_false]
    refine ⟨b + (y - rowBase ℓ y), rowBase ℓ y + (ℓ - (x - b)), ?_, by linarith, by linarith,
      ?_, ?_, ?_⟩
    · congr 2; ring
    · intro h
      apply hyg
      have h2 : OnGrid (hmin n J) (b + (y - rowBase ℓ y) - b + rowBase ℓ y) :=
        ((h.sub hbg).add hrg)
      have e : b + (y - rowBase ℓ y) - b + rowBase ℓ y = y := by ring
      rwa [e] at h2
    · intro h
      apply hxb
      have : OnGrid (hmin n J) (ℓ - (rowBase ℓ y + (ℓ - (x - b)) - rowBase ℓ y)) :=
        hℓg.sub (h.sub hrg)
      have e : ℓ - (rowBase ℓ y + (ℓ - (x - b)) - rowBase ℓ y) = x - b := by ring
      rwa [e] at this
    · rw [pt_row_mem_stripes_iff hℓ hN _ y (ℓ - (x - b)) (by linarith) (by linarith)]
      constructor
      · intro h
        exact Or.inr ⟨hp, by linarith⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h hp
        · linarith

/-- Figure 1 (`f.refine`): `shift(D_i) turn(D_i)` maps a generic point of `D_i` to a generic
point of `D_i`, which lies in `A_ℓ` iff the point lies in `A_w`. -/
theorem prepare_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn (subLeft n J m a i) (subLeft n J m a i + width n J m),
      compose (shiftSub n J m a i :: turnSub n J m a i) z ∈
          generic (hmin n J) ∩ openColumn (subLeft n J m a i) (subLeft n J m a i + width n J m) ∧
        (compose (shiftSub n J m a i :: turnSub n J m a i) z ∈ stripes (width n J m) ↔
          z ∈ stripes (width n J (m + 1))) := by
  rintro z ⟨hz, hzo⟩
  have hmJ : m + 1 ≤ J := le_of_width_le_one hn2 (by
    have h0 := ha_nonneg hn2 ha
    linarith)
  have hN : width n J (m + 1) * (rows n J (m + 1) : ℝ) = 1 := width_mul_rows (by omega) hmJ
  have h0 := subLeft_nonneg hn2 ha (m := m) hi
  have h1 := subLeft_add_le hn2 haw (m := m) hin
  have hℓ := width_pos (n := n) (J := J) (m := m) (by omega)
  obtain ⟨x, y, hx₀, hx₁, hxg, hyg, rfl⟩ := exists_pt_of_mem_generic hn2 hz
  rw [pt_mem_openColumn_iff h0 h1 hx₀.le hx₁] at hzo
  have hsg : OnGrid (hmin n J) (subLeft n J m a i + width n J m / 2) :=
    (onGrid_subLeft ha m i).add (onGrid_width_div_two n J m)
  have hxs : x ≠ subLeft n J m a i + width n J m / 2 := fun h => hxg (h ▸ hsg)
  have hfin : ∀ y₁ : ℝ, ¬ OnGrid (hmin n J) y₁ →
      (compose (turnSub n J m a i) (pt x y₁) ∈
          generic (hmin n J) ∩ openColumn (subLeft n J m a i) (subLeft n J m a i + width n J m)) ∧
      (compose (turnSub n J m a i) (pt x y₁) ∈ stripes (width n J m) ↔
        (Int.fract (y₁ / width n J (m + 1)) < 1 / 2 ∧ x < subLeft n J m a i + width n J m / 2) ∨
        (¬ Int.fract (y₁ / width n J (m + 1)) < 1 / 2 ∧
          subLeft n J m a i + width n J m / 2 < x)) := by
    intro y₁ hy₁
    obtain ⟨x', y', hc, hx'₁, hx'₂, hx'g, hy'g, hst⟩ :=
      turnSub_pt hn hn2 ha haw hzo.1 hzo.2 hxg hy₁
    rw [hc]
    refine ⟨⟨(pt_generic_iff hn2 _ _).mpr ⟨hx'g, hy'g⟩, ?_⟩, hst⟩
    rw [pt_mem_openColumn_iff h0 h1 (by linarith) (by linarith)]
    exact ⟨hx'₁, hx'₂⟩
  simp only [compose_cons]
  rcases lt_or_gt_of_ne hxs with hlt | hgt
  · have hnot : pt x y ∉ openColumn (subLeft n J m a i + width n J m / 2)
        (subLeft n J m a i + width n J m) := by
      rw [pt_mem_openColumn_iff (by linarith) h1 hx₀.le hx₁]
      exact fun h => absurd h.1 (not_lt.mpr hlt.le)
    rw [shiftSub_map_of_not_mem hn2 ha haw hi hin _ hz hnot]
    obtain ⟨hg, hs⟩ := hfin y hyg
    refine ⟨hg, ?_⟩
    rw [hs, pt_mem_stripes_iff hN]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact h
      · linarith
    · intro h
      exact Or.inl ⟨h, hlt⟩
  · have hmem : pt x y ∈ openColumn (subLeft n J m a i + width n J m / 2)
        (subLeft n J m a i + width n J m) := by
      rw [pt_mem_openColumn_iff (by linarith) h1 hx₀.le hx₁]
      exact ⟨hgt, hzo.2⟩
    rw [shiftSub_map_of_mem i _ hmem, pt_snd_sub]
    have hy₁ : ¬ OnGrid (hmin n J) (y - width n J (m + 1) / 2) := fun h =>
      hyg ((onGrid_sub_iff (onGrid_width_div_two n J (m + 1))).mp h)
    obtain ⟨hg, hs⟩ := hfin _ hy₁
    refine ⟨hg, ?_⟩
    rw [hs, pt_mem_stripes_iff hN]
    have e : (y - width n J (m + 1) / 2) / width n J (m + 1) = y / width n J (m + 1) - 1 / 2 := by
      have : width n J (m + 1) ≠ 0 := (width_pos (by omega)).ne'
      field_simp
    rw [e, fract_sub_half_lt_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · exact not_not.mp h
    · intro h
      exact Or.inr ⟨not_not.mpr h, hgt⟩

/-- `shift(D_i) turn(D_i)` fixes the generic points outside `D_i`. -/
theorem prepare_fixes (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∀ z ∈ generic (hmin n J), z ∉ openColumn (subLeft n J m a i) (subLeft n J m a i + width n J m) →
      compose (shiftSub n J m a i :: turnSub n J m a i) z = z := by
  intro z hz hzo
  have hnot : z ∉ openColumn (subLeft n J m a i + width n J m / 2)
      (subLeft n J m a i + width n J m) := by
    intro h
    apply hzo
    obtain ⟨t, ht, htz⟩ := h
    have hℓ := width_pos (n := n) (J := J) (m := m) (by omega)
    exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, htz⟩
  simp only [compose_cons]
  rw [shiftSub_map_of_not_mem hn2 ha haw hi hin z hz hnot]
  exact turnSub_fixes hn2 ha haw hi hin z hz hzo

/-! ## `swap(D_k)` -/

/-- The five columns of half turns of `swap(D_k)`, with `p = x_k`. -/
def swapSeq (p ℓ : ℝ) (K : ℕ) : List Move :=
  [-(1 / 2 : ℝ), 1 / 2, 0, -(1 / 2), 1 / 2].flatMap fun c => halfTurns (p + c * ℓ) ℓ K

lemma compose_swapSeq (p ℓ : ℝ) (K : ℕ) (z : TwoTorus) :
    compose (swapSeq p ℓ K) z =
      compose (halfTurns (p + 1 / 2 * ℓ) ℓ K) (compose (halfTurns (p + -(1 / 2) * ℓ) ℓ K)
        (compose (halfTurns (p + 0 * ℓ) ℓ K) (compose (halfTurns (p + 1 / 2 * ℓ) ℓ K)
          (compose (halfTurns (p + -(1 / 2) * ℓ) ℓ K) z)))) := by
  simp [swapSeq, List.flatMap_cons, compose_append]

lemma refl_ne {ℓ y : ℝ} (hℓ : 0 < ℓ) (hy : ∀ k : ℤ, y ≠ k * ℓ) (k : ℤ) :
    2 * rowBase ℓ y + ℓ - y ≠ k * ℓ := by
  intro h
  have h1 := rowBase_le hℓ y
  have h2 := lt_rowBase_add hℓ y
  have h3 : rowBase ℓ y ≠ y := fun h => hy ⌊y / ℓ⌋ (by unfold rowBase at h; exact h.symm)
  have h4 : rowBase ℓ y < y := lt_of_le_of_ne h1 h3
  have hr : rowBase ℓ y = (⌊y / ℓ⌋ : ℤ) * ℓ := rfl
  have a1 : ((⌊y / ℓ⌋ : ℤ) : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  have a2 : (k : ℝ) < ⌊y / ℓ⌋ + 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have b1 : ⌊y / ℓ⌋ < k := by exact_mod_cast a1
  have b2 : k < ⌊y / ℓ⌋ + 1 := by exact_mod_cast a2
  omega

lemma halfTurns_refl_pt {b ℓ x y : ℝ} {K : ℕ} (hℓ : 0 < ℓ) (hK : (K : ℝ) * ℓ = 1)
    (hx₁ : b < x) (hx₂ : x < b + ℓ) (hy : ∀ k : ℤ, y ≠ k * ℓ) :
    compose (halfTurns b ℓ K) (pt x (2 * rowBase ℓ y + ℓ - y)) = pt (2 * b + ℓ - x) y := by
  rw [compose_halfTurns_pt hℓ hK hx₁ hx₂ (refl_ne hℓ hy), rowBase_reflect hℓ hy]
  have : 2 * rowBase ℓ y + ℓ - (2 * rowBase ℓ y + ℓ - y) = y := by ring
  rw [this]

section swapAbstract

variable {p ℓ x y : ℝ} {K : ℕ}

lemma swapSeq_P (hℓ : 0 < ℓ) (hK : (K : ℝ) * ℓ = 1) (hp0 : ℓ / 2 ≤ p) (hp1 : p + 3 * ℓ / 2 ≤ 1)
    (hx₁ : p - ℓ / 2 < x) (hx₂ : x < p) (hy : ∀ k : ℤ, y ≠ k * ℓ) :
    compose (swapSeq p ℓ K) (pt x y) = pt (2 * p + ℓ - x) (2 * rowBase ℓ y + ℓ - y) := by
  rw [compose_swapSeq]
  rw [compose_halfTurns_pt (b := p + -(1 / 2) * ℓ) hℓ hK (by linarith) (by linarith) hy]
  rw [compose_halfTurns_pt_of_not_mem (b := p + 1 / 2 * ℓ)
    (x := 2 * (p + -(1 / 2) * ℓ) + ℓ - x) (by linarith) (by linarith) (by linarith)
    (by linarith) (Or.inl (by linarith))]
  rw [halfTurns_refl_pt (b := p + 0 * ℓ) hℓ hK (by linarith) (by linarith) hy]
  rw [compose_halfTurns_pt_of_not_mem (b := p + -(1 / 2) * ℓ) (by linarith) (by linarith)
    (by linarith) (by linarith) (Or.inr (by linarith))]
  rw [compose_halfTurns_pt (b := p + 1 / 2 * ℓ) hℓ hK (by linarith) (by linarith) hy]
  have e1 : 2 * (p + 1 / 2 * ℓ) + ℓ - (2 * (p + 0 * ℓ) + ℓ - (2 * (p + -(1 / 2) * ℓ) + ℓ - x)) =
      2 * p + ℓ - x := by ring
  rw [e1]

lemma swapSeq_S (hℓ : 0 < ℓ) (hK : (K : ℝ) * ℓ = 1) (hp0 : ℓ / 2 ≤ p) (hp1 : p + 3 * ℓ / 2 ≤ 1)
    (hx₁ : p + ℓ < x) (hx₂ : x < p + 3 * ℓ / 2) (hy : ∀ k : ℤ, y ≠ k * ℓ) :
    compose (swapSeq p ℓ K) (pt x y) = pt (2 * p + ℓ - x) (2 * rowBase ℓ y + ℓ - y) := by
  rw [compose_swapSeq]
  rw [compose_halfTurns_pt_of_not_mem (b := p + -(1 / 2) * ℓ) (by linarith) (by linarith)
    (by linarith) (by linarith) (Or.inr (by linarith))]
  rw [compose_halfTurns_pt (b := p + 1 / 2 * ℓ) hℓ hK (by linarith) (by linarith) hy]
  rw [halfTurns_refl_pt (b := p + 0 * ℓ) hℓ hK (by linarith) (by linarith) hy]
  rw [compose_halfTurns_pt (b := p + -(1 / 2) * ℓ) hℓ hK (by linarith) (by linarith) hy]
  rw [compose_halfTurns_pt_of_not_mem (b := p + 1 / 2 * ℓ) (by linarith) (by linarith)
    (by linarith) (by linarith) (Or.inl (by linarith))]
  have e1 : 2 * (p + -(1 / 2) * ℓ) + ℓ - (2 * (p + 0 * ℓ) + ℓ - (2 * (p + 1 / 2 * ℓ) + ℓ - x)) =
      2 * p + ℓ - x := by ring
  rw [e1]

lemma swapSeq_Q (hℓ : 0 < ℓ) (hK : (K : ℝ) * ℓ = 1) (hp0 : ℓ / 2 ≤ p) (hp1 : p + 3 * ℓ / 2 ≤ 1)
    (hx₁ : p < x) (hx₂ : x < p + ℓ / 2) (hy : ∀ k : ℤ, y ≠ k * ℓ) :
    compose (swapSeq p ℓ K) (pt x y) = pt x y := by
  rw [compose_swapSeq]
  rw [compose_halfTurns_pt (b := p + -(1 / 2) * ℓ) hℓ hK (by linarith) (by linarith) hy]
  rw [compose_halfTurns_pt_of_not_mem (b := p + 1 / 2 * ℓ)
    (x := 2 * (p + -(1 / 2) * ℓ) + ℓ - x) (by linarith) (by linarith) (by linarith)
    (by linarith) (Or.inl (by linarith))]
  rw [compose_halfTurns_pt_of_not_mem (b := p + 0 * ℓ)
    (x := 2 * (p + -(1 / 2) * ℓ) + ℓ - x) (by linarith) (by linarith) (by linarith)
    (by linarith) (Or.inl (by linarith))]
  rw [halfTurns_refl_pt (b := p + -(1 / 2) * ℓ) hℓ hK (by linarith) (by linarith) hy]
  rw [compose_halfTurns_pt_of_not_mem (b := p + 1 / 2 * ℓ) (by linarith) (by linarith)
    (by linarith) (by linarith) (Or.inl (by linarith))]
  have e1 : 2 * (p + -(1 / 2) * ℓ) + ℓ - (2 * (p + -(1 / 2) * ℓ) + ℓ - x) = x := by ring
  rw [e1]

lemma swapSeq_R (hℓ : 0 < ℓ) (hK : (K : ℝ) * ℓ = 1) (hp0 : ℓ / 2 ≤ p) (hp1 : p + 3 * ℓ / 2 ≤ 1)
    (hx₁ : p + ℓ / 2 < x) (hx₂ : x < p + ℓ) (hy : ∀ k : ℤ, y ≠ k * ℓ) :
    compose (swapSeq p ℓ K) (pt x y) = pt x y := by
  rw [compose_swapSeq]
  rw [compose_halfTurns_pt_of_not_mem (b := p + -(1 / 2) * ℓ) (by linarith) (by linarith)
    (by linarith) (by linarith) (Or.inr (by linarith))]
  rw [compose_halfTurns_pt (b := p + 1 / 2 * ℓ) hℓ hK (by linarith) (by linarith) hy]
  rw [compose_halfTurns_pt_of_not_mem (b := p + 0 * ℓ)
    (x := 2 * (p + 1 / 2 * ℓ) + ℓ - x) (by linarith) (by linarith) (by linarith)
    (by linarith) (Or.inr (by linarith))]
  rw [compose_halfTurns_pt_of_not_mem (b := p + -(1 / 2) * ℓ)
    (x := 2 * (p + 1 / 2 * ℓ) + ℓ - x) (by linarith) (by linarith) (by linarith)
    (by linarith) (Or.inr (by linarith))]
  rw [halfTurns_refl_pt (b := p + 1 / 2 * ℓ) hℓ hK (by linarith) (by linarith) hy]
  have e1 : 2 * (p + 1 / 2 * ℓ) + ℓ - (2 * (p + 1 / 2 * ℓ) + ℓ - x) = x := by ring
  rw [e1]

lemma swapSeq_left (hp0 : ℓ / 2 ≤ p) (hp1 : p + 3 * ℓ / 2 ≤ 1) (hℓ : 0 < ℓ)
    (hx₀ : 0 ≤ x) (hx : x ≤ p - ℓ / 2) (y : ℝ) :
    compose (swapSeq p ℓ K) (pt x y) = pt x y := by
  rw [compose_swapSeq]
  rw [compose_halfTurns_pt_of_not_mem (b := p + -(1 / 2) * ℓ) (by linarith) (by linarith)
    hx₀ (by linarith) (Or.inl (by linarith))]
  rw [compose_halfTurns_pt_of_not_mem (b := p + 1 / 2 * ℓ) (by linarith) (by linarith)
    hx₀ (by linarith) (Or.inl (by linarith))]
  rw [compose_halfTurns_pt_of_not_mem (b := p + 0 * ℓ) (by linarith) (by linarith)
    hx₀ (by linarith) (Or.inl (by linarith))]
  rw [compose_halfTurns_pt_of_not_mem (b := p + -(1 / 2) * ℓ) (by linarith) (by linarith)
    hx₀ (by linarith) (Or.inl (by linarith))]
  rw [compose_halfTurns_pt_of_not_mem (b := p + 1 / 2 * ℓ) (by linarith) (by linarith)
    hx₀ (by linarith) (Or.inl (by linarith))]

lemma swapSeq_right (hp0 : ℓ / 2 ≤ p) (hℓ : 0 < ℓ)
    (hx₁ : x < 1) (hx : p + 3 * ℓ / 2 ≤ x) (y : ℝ) :
    compose (swapSeq p ℓ K) (pt x y) = pt x y := by
  rw [compose_swapSeq]
  rw [compose_halfTurns_pt_of_not_mem (b := p + -(1 / 2) * ℓ) (by linarith) (by linarith)
    (by linarith) hx₁ (Or.inr (by linarith))]
  rw [compose_halfTurns_pt_of_not_mem (b := p + 1 / 2 * ℓ) (by linarith) (by linarith)
    (by linarith) hx₁ (Or.inr (by linarith))]
  rw [compose_halfTurns_pt_of_not_mem (b := p + 0 * ℓ) (by linarith) (by linarith)
    (by linarith) hx₁ (Or.inr (by linarith))]
  rw [compose_halfTurns_pt_of_not_mem (b := p + -(1 / 2) * ℓ) (by linarith) (by linarith)
    (by linarith) hx₁ (Or.inr (by linarith))]
  rw [compose_halfTurns_pt_of_not_mem (b := p + 1 / 2 * ℓ) (by linarith) (by linarith)
    (by linarith) hx₁ (Or.inr (by linarith))]

end swapAbstract

lemma swap_setup (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    width n J m / 2 ≤ subLeft n J m a k ∧
      subLeft n J m a k + 3 * width n J m / 2 ≤ 1 ∧ 0 < width n J m ∧
      (rows n J m : ℝ) * width n J m = 1 := by
  have hmJ : m + 1 ≤ J := le_of_width_le_one hn2 (by
    have h0 := ha_nonneg hn2 ha
    linarith)
  have hℓ := width_pos (n := n) (J := J) (m := m) (by omega)
  have h0 := ha_nonneg hn2 ha
  have h1 := subLeft_add_le hn2 haw (m := m) (i := k + 1) (by omega)
  rw [subLeft_succ] at h1
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, by linarith, hℓ, ?_⟩
  · unfold subLeft
    nlinarith
  · rw [mul_comm]; exact width_mul_rows (by omega) (by omega)

/-- Figure 4 (`f.swap`): `swap(D_k)` exchanges the right half `(x_k - ℓ/2, x_k)` of `D_{k-1}` and
the left half `(x_k + ℓ, x_k + 3ℓ/2)` of `D_{k+1}`, each turned by a half turn in each row of
height `ℓ`. -/
theorem swapSub_pt_of_mem (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) {x y : ℝ}
    (_hx : ¬ OnGrid (hmin n J) x) (hy : ¬ OnGrid (hmin n J) y)
    (hxk : x ∈ Ioo (subLeft n J m a k - width n J m / 2) (subLeft n J m a k) ∪
      Ioo (subLeft n J m a k + width n J m) (subLeft n J m a k + 3 * width n J m / 2)) :
    compose (swapSub n J m a k) (pt x y) =
      pt (2 * subLeft n J m a k + width n J m - x)
        (2 * rowBase (width n J m) y + width n J m - y) := by
  obtain ⟨hp0, hp1, hℓ, hK⟩ := swap_setup hn2 ha haw hk hkn
  have hy' : ∀ k' : ℤ, y ≠ k' * width n J m := fun k' h =>
    hy (h ▸ (onGrid_width n J m).intCast_mul k')
  show compose (swapSeq _ _ _) _ = _
  rcases hxk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact swapSeq_P hℓ hK hp0 hp1 h1 h2 hy'
  · exact swapSeq_S hℓ hK hp0 hp1 h1 h2 hy'

/-- `swap(D_k)` fixes the generic points outside the right half of `D_{k-1}` and the left half of
`D_{k+1}`. -/
theorem swapSub_pt_of_not_mem (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) {x y : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1) (hx : ¬ OnGrid (hmin n J) x) (hy : ¬ OnGrid (hmin n J) y)
    (hxk : x ∉ Ioo (subLeft n J m a k - width n J m / 2) (subLeft n J m a k) ∪
      Ioo (subLeft n J m a k + width n J m) (subLeft n J m a k + 3 * width n J m / 2)) :
    compose (swapSub n J m a k) (pt x y) = pt x y := by
  obtain ⟨hp0, hp1, hℓ, hK⟩ := swap_setup hn2 ha haw hk hkn
  have hy' : ∀ k' : ℤ, y ≠ k' * width n J m := fun k' h =>
    hy (h ▸ (onGrid_width n J m).intCast_mul k')
  have hpg : OnGrid (hmin n J) (subLeft n J m a k) := onGrid_subLeft ha m k
  have hg1 : OnGrid (hmin n J) (subLeft n J m a k - width n J m / 2) :=
    hpg.sub (onGrid_width_div_two n J m)
  have hg2 : OnGrid (hmin n J) (subLeft n J m a k + width n J m / 2) :=
    hpg.add (onGrid_width_div_two n J m)
  have hg3 : OnGrid (hmin n J) (subLeft n J m a k + width n J m) :=
    hpg.add (onGrid_width n J m)
  have hg4 : OnGrid (hmin n J) (subLeft n J m a k + 3 * width n J m / 2) := by
    have := hg3.add (onGrid_width_div_two n J m)
    have e : subLeft n J m a k + width n J m + width n J m / 2 =
        subLeft n J m a k + 3 * width n J m / 2 := by ring
    rwa [e] at this
  have n1 : x ≠ subLeft n J m a k - width n J m / 2 := fun h => hx (h ▸ hg1)
  have n2 : x ≠ subLeft n J m a k := fun h => hx (h ▸ hpg)
  have n3 : x ≠ subLeft n J m a k + width n J m / 2 := fun h => hx (h ▸ hg2)
  have n4 : x ≠ subLeft n J m a k + width n J m := fun h => hx (h ▸ hg3)
  have n5 : x ≠ subLeft n J m a k + 3 * width n J m / 2 := fun h => hx (h ▸ hg4)
  simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hxk
  show compose (swapSeq _ _ _) _ = _
  rcases lt_or_gt_of_ne n1 with c1 | c1
  · exact swapSeq_left hp0 hp1 hℓ hx₀.le c1.le y
  rcases lt_or_gt_of_ne n2 with c2 | c2
  · exfalso
    rcases hxk.1 with h | h <;> linarith
  rcases lt_or_gt_of_ne n3 with c3 | c3
  · exact swapSeq_Q hℓ hK hp0 hp1 c2 c3 hy'
  rcases lt_or_gt_of_ne n4 with c4 | c4
  · exact swapSeq_R hℓ hK hp0 hp1 c3 c4 hy'
  rcases lt_or_gt_of_ne n5 with c5 | c5
  · exfalso
    rcases hxk.2 with h | h <;> linarith
  · exact swapSeq_right hp0 hℓ hx₁ c5.le y

end Superexponential

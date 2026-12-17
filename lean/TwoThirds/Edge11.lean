import TwoThirds.Edge10

/-! # Lemma 3.1, Step 2: the halvings keep the rest of the core (tex 286-288). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## The number of squares of a grid -/

theorem Edge_filter_lt_length (m : ℕ) : ∀ n : ℕ,
    ((List.range n).filter (fun q => decide (q < m))).length = min m n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, Edge_filter_lt_length m n]
    by_cases h : n < m
    · simp [List.filter_cons, h]; omega
    · simp [List.filter_cons, h]; omega

/-- The grid `{q s : q mod 2M < m, q < 2Mc}` has `c m` squares, `m` in each period. -/
theorem Edge_grid_length (M m c : ℕ) (hm : m ≤ 2 * M) (s : ℝ) :
    (Edge_grid (2 * M * c) (fun q => decide (q % (2 * M) < m)) s).length = c * m := by
  unfold Edge_grid
  rw [List.length_map]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show 2 * M * (c + 1) = 2 * M * c + 2 * M by ring, List.range_add, List.filter_append,
      List.length_append, ih, List.filter_map, List.length_map]
    have e : (List.range (2 * M)).filter ((fun q => decide (q % (2 * M) < m)) ∘ (2 * M * c + ·)) =
        (List.range (2 * M)).filter (fun q => decide (q < m)) := by
      refine List.filter_congr fun q hq => ?_
      have hq' : q < 2 * M := List.mem_range.1 hq
      simp only [Function.comp_apply]
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq']
    rw [e, Edge_filter_lt_length, min_eq_left hm]
    ring

/-! ## The target of a halving between the two columns of squares -/

/-- The target of `halving_step`. -/
def Edge_halvTarget (k J t n : ℕ) (a b x0 u : ℝ) (g1 g3 : List ℝ) (Y : Set TwoTorus) :
    Set TwoTorus :=
  {w | Edge_sqEx (a - u / 2) (b - (a - u / 2)) (u / 2) g3 w ∈ Edge_finTarget k J t n x0
    {v | Edge_sqEx (a - u) (b - (a - u)) (u / 2) g1 v ∈ Y}}

/-- Between the two columns of squares, the target of a halving is that of the finish alone. -/
theorem Edge_halv_mid {k J t n : ℕ} {a b x0 u : ℝ} {g1 g3 : List ℝ} {Y : Set TwoTorus}
    (hu : 0 < u) (hua : u ≤ a) (hb : b + u / 2 ≤ 1)
    (hg1 : ∀ y ∈ g1, 0 ≤ y ∧ y + u / 2 ≤ 1) (hg3 : ∀ y ∈ g3, 0 ≤ y ∧ y + u / 2 ≤ 1)
    {w : TwoTorus} (h1 : a ≤ rep w.1) (h2 : rep w.1 ≤ b) :
    w ∈ Edge_halvTarget k J t n a b x0 u g1 g3 Y ↔ w ∈ Edge_finTarget k J t n x0 Y := by
  have hab : a ≤ b := le_trans h1 h2
  have fix : ∀ v : TwoTorus, a ≤ rep v.1 → rep v.1 ≤ b →
      Edge_sqEx (a - u) (b - (a - u)) (u / 2) g1 v = v ∧
      Edge_sqEx (a - u / 2) (b - (a - u / 2)) (u / 2) g3 v = v := fun v v1 v2 => by
    unfold Edge_sqEx
    exact ⟨Edge_ex_out (Edge_out_sq hg1 (by linarith) (by linarith) (Or.inr (by linarith)))
        (Edge_out_sq hg1 (by linarith) (by linarith) (Or.inl (by linarith))),
      Edge_ex_out (Edge_out_sq hg3 (by linarith) (by linarith) (Or.inr (by linarith)))
        (Edge_out_sq hg3 (by linarith) (by linarith) (Or.inl (by linarith)))⟩
  show Edge_sqEx (a - u / 2) (b - (a - u / 2)) (u / 2) g3 w ∈ Edge_finTarget k J t n x0
    {v | Edge_sqEx (a - u) (b - (a - u)) (u / 2) g1 v ∈ Y} ↔ w ∈ Edge_finTarget k J t n x0 Y
  rw [(fix w h1 h2).2]
  simp only [Edge_finTarget, mem_setOf_eq]
  rw [(fix w h1 h2).1, (fix (up (Par.V k * (Par.e k t * n) / 2) w) h1 h2).1]

/-- The finished part agrees with `F` after the halving. -/
theorem Edge_halv_part {k J t n : ℕ} {a b x0 u : ℝ} {g1 g3 : List ℝ} {Y : Set TwoTorus}
    (hu : 0 < u) (hua : u ≤ a) (hax : a ≤ x0) (hxb : x0 + Par.e k t * n ≤ b)
    (hb : b + u / 2 ≤ 1) (hg1 : ∀ y ∈ g1, 0 ≤ y ∧ y + u / 2 ≤ 1)
    (hg3 : ∀ y ∈ g3, 0 ≤ y ∧ y + u / 2 ≤ 1) :
    AgreeOn (Edge_halvTarget k J t n a b x0 u g1 g3 Y) (Par.F k J)
      (column x0 (x0 + Par.e k t * n)) := by
  have he : 0 ≤ Par.e k t * n := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
  refine Edge_agree_of_eq_on fun w hw => ?_
  have hr := (mem_column_iff (by linarith) (by linarith) w).1 hw
  rw [Edge_halv_mid hu hua hb hg1 hg3 (by linarith [hr.1]) (by linarith [hr.2])]
  simp only [Edge_finTarget, mem_setOf_eq]
  constructor
  · rintro (h | h | h)
    · exfalso; linarith [h.2.1, hr.1]
    · exfalso; linarith [h.1, hr.2]
    · exact h.2
  · intro h; exact Or.inr (Or.inr ⟨hw, h⟩)

/-- A column between the two columns of squares and off the finished part keeps its agreement
with any set `Z` invariant under the shift `V e n/2` (tex 286: the moves never move the parts of
the core that wait for later columns, up to that shift). -/
theorem Edge_halv_keep {k J t n : ℕ} {a b x0 u α β : ℝ} {g1 g3 : List ℝ} {Y Z : Set TwoTorus}
    (hu : 0 < u) (hua : u ≤ a) (hb : b + u / 2 ≤ 1)
    (hg1 : ∀ y ∈ g1, 0 ≤ y ∧ y + u / 2 ≤ 1) (hg3 : ∀ y ∈ g3, 0 ≤ y ∧ y + u / 2 ≤ 1)
    (hα : a ≤ α) (hβ : β ≤ b) (hx0 : 0 ≤ x0) (hx1 : x0 + Par.e k t * n < 1)
    (hpart : β ≤ x0 ∨ x0 + Par.e k t * n ≤ α)
    (hZ : ∀ z, up (Par.V k * (Par.e k t * n) / 2) z ∈ Z ↔ z ∈ Z)
    (hYZ : AgreeOn Y Z (column α β)) :
    AgreeOn (Edge_halvTarget k J t n a b x0 u g1 g3 Y) Z (column α β) := by
  have hc : ∀ w ∈ column α β, α ≤ rep w.1 ∧ rep w.1 ≤ β := fun w hw =>
    (mem_column_iff (by linarith) (by linarith) w).1 hw
  rcases hpart with hp | hp
  · have h1 : AgreeOn (Edge_halvTarget k J t n a b x0 u g1 g3 Y) Y
        (column α β ∩ {z | rep z.1 < x0}) := Edge_agree_of_eq_on fun w hw => by
      have hr := hc w hw.1
      rw [Edge_halv_mid hu hua hb hg1 hg3 (by linarith [hr.1]) (by linarith [hr.2]),
        Edge_finTarget_left hx0 hx1 (by linarith [hr.1]) hw.2]
    refine Edge_agree_trans (Edge_agree_lines (F := {((x0 : ℝ) : UnitAddCircle)})
      (finite_singleton _) h1 fun z hz => ?_) hYZ
    rcases (hc z hz).2.trans hp |>.lt_or_eq with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr (mem_singleton_iff.2 (by rw [← coe_rep z.1, h]))
  · have h1 : AgreeOn (Edge_halvTarget k J t n a b x0 u g1 g3 Y)
        {z | up (Par.V k * (Par.e k t * n) / 2) z ∈ Y}
        (column α β ∩ {z | x0 + Par.e k t * n < rep z.1}) := Edge_agree_of_eq_on fun w hw => by
      have hr := hc w hw.1
      rw [Edge_halv_mid hu hua hb hg1 hg3 (by linarith [hr.1]) (by linarith [hr.2]),
        Edge_finTarget_right hx0 hx1 hw.2]
      rfl
    have h2 := Edge_agree_up (Par.V k * (Par.e k t * n) / 2) (fun z => Iff.rfl) hYZ
    rw [show {z | up (Par.V k * (Par.e k t * n) / 2) z ∈ Z} = Z from Set.ext hZ] at h2
    refine Edge_agree_trans (Edge_agree_lines
      (F := {(((x0 + Par.e k t * n) : ℝ) : UnitAddCircle)}) (finite_singleton _) h1
      fun z hz => ?_) h2
    rcases hp.trans (hc z hz).1 |>.lt_or_eq with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr (mem_singleton_iff.2 (by rw [← coe_rep z.1, ← h]))

end TwoThirds

import TwoThirds.Sec4_GroupBudget
import TwoThirds.Sec4_GatherGeometry
import TwoThirds.Sec4_TrimState

/-!
# The cells and columns addressed by reassembly

The reserve columns are strictly inside their own recut cell and disjoint from
all other reserve columns, split finished columns and gaps.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

def Sec4_recutCells (G : Input) : List (Segment × ℕ) :=
  G.flatMap fun D => (List.range (2 * D.n)).map (Prod.mk D)

def Sec4_leftReserveColumn (k t : ℕ) (p : Segment × ℕ) : Set TwoTorus :=
  let x := Sec4_reserveLeft k t p.1 p.2
  column x (x + Par.g k t)

def Sec4_rightReserveColumn (k t : ℕ) (p : Segment × ℕ) : Set TwoTorus :=
  let x := Sec4_reserveRight k t p.1 p.2
  column x (x + Par.g k t)

def Sec4_reserveColumns (k t : ℕ) (p : Segment × ℕ) : Set TwoTorus :=
  Sec4_leftReserveColumn k t p ∪ Sec4_rightReserveColumn k t p

theorem Sec4_mem_recutCells {G : Input} {p : Segment × ℕ} :
    p ∈ Sec4_recutCells G ↔ p.1 ∈ G ∧ p.2 < 2 * p.1.n := by
  cases p with
  | mk D j => simp [Sec4_recutCells, List.mem_flatMap, List.mem_map, List.mem_range]

theorem Sec4_recutCells_nodup {k t : ℕ} {G : Input} (hG : IsInput k t G) :
    (Sec4_recutCells G).Nodup := by
  have hh := hG.2.2
  clear hG
  induction G with
  | nil => simp [Sec4_recutCells]
  | cons D G ih =>
    obtain ⟨hD, hG⟩ := List.pairwise_cons.mp hh
    rw [Sec4_recutCells, List.flatMap_cons, List.nodup_append]
    refine ⟨List.nodup_range.map (by intro a b h; exact (Prod.mk.inj h).2), ih hG, ?_⟩
    intro p hp q hq he
    subst q
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    have hm : (D, j) ∈ Sec4_recutCells G := hq
    exact (not_lt_of_ge (Sec4_segment_left_le_right k t D)) (hD D (Sec4_mem_recutCells.mp hm).1)

theorem Sec4_recutCells_width (k t : ℕ) (G : Input) :
    ((Sec4_recutCells G).map fun _ => Par.g k t).sum = Sec4_reservesWidth k t G / 2 := by
  induction G with
  | nil => simp [Sec4_recutCells, Sec4_reservesWidth]
  | cons D G ih =>
    simp only [Sec4_recutCells, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_const', List.length_range, List.sum_replicate, nsmul_eq_mul,
      Sec4_reservesWidth, List.map_cons, List.sum_cons, Nat.cast_mul, Nat.cast_ofNat] at ih ⊢
    linarith only [ih]

theorem Sec4_recutCells_distance (k t : ℕ) (G : Input) :
    ((Sec4_recutCells G).map fun p => Sec4_reserveDistance k t p.1 p.2).sum =
      Sec4_reserveDistanceSum k t G := by
  induction G with
  | nil => simp [Sec4_recutCells, Sec4_reserveDistanceSum]
  | cons D G ih =>
    simp only [Sec4_recutCells, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, Sec4_reserveDistanceSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem Sec4_column_rep_iff {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) (z : TwoTorus) :
    z ∈ column a b ↔ a ≤ rep z.1 ∧ rep z.1 ≤ b := by
  constructor
  · rintro ⟨x, hx, he⟩
    rw [← he, rep_coe_of_mem ⟨ha.trans hx.1, hx.2.trans_lt hb⟩]
    exact hx
  · intro h
    exact ⟨rep z.1, h, coe_rep _⟩

theorem Sec4_group_halfWidths {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) (j : ℕ) (hj : j < D.n) :
    Sec4_Mul (Par.w k t) (D.b j) ∧ 0 ≤ D.b j ∧ D.b j ≤ Par.rho k t / 1024 := by
  have hp := (hG.1.2.1 D hD).2.2.2 j hj
  exact ⟨hp.1, hp.2.1, (hG.2.2.1 D hD).2 j hj⟩

theorem Sec4_reserveColumn_inner {k t : ℕ} (hk : 5 ≤ k) {G : Input}
    (hG : Sec4_GroupInput k t G) {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) {z : TwoTorus}
    (hz : z ∈ Sec4_reserveColumns k t p) :
    Sec4_recutLeft k t p.1 p.2 < rep z.1 ∧ rep z.1 < Sec4_recutLeft k t p.1 (p.2 + 1) := by
  obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
  obtain ⟨_, hx, hy, _⟩ := hG.1.2.1 p.1 hD
  obtain ⟨hL, hR⟩ := Sec4_recutLeft_bounds hj
  obtain ⟨ha, hb, hc, hd, he, hf, hg, _, _, _⟩ :=
    Sec4_movedHalves_bounds hk (Sec4_group_halfWidths hG hD) hj
  have h : Sec4_reserveLeft k t p.1 p.2 + Par.g k t < Sec4_reserveRight k t p.1 p.2 := by
    have hd₀ := (Sec4_dHalf_bounds (Sec4_group_halfWidths hG hD) hj.le).2.1
    linarith
  rcases hz with hz | hz
  · obtain ⟨hz₀, hz₁⟩ := (Sec4_column_rep_iff (hx.trans (hL.trans ha.le))
      (h.trans (lt_of_le_of_lt (le_add_of_nonneg_right (Sec4_g_pos k t).le)
        (hg.trans_le (hR.trans hy)))) z).mp hz
    exact ⟨ha.trans_le hz₀, hz₁.trans_lt
      (h.trans (lt_of_le_of_lt (le_add_of_nonneg_right (Sec4_g_pos k t).le) hg))⟩
  · obtain ⟨hz₀, hz₁⟩ := (Sec4_column_rep_iff
      (hx.trans (hL.trans (ha.le.trans ((le_add_of_nonneg_right (Sec4_g_pos k t).le).trans h.le))))
      (hg.trans_le (hR.trans hy)) z).mp hz
    exact ⟨ha.trans_le ((le_add_of_nonneg_right (Sec4_g_pos k t).le).trans (h.le.trans hz₀)),
      hz₁.trans_lt hg⟩

theorem Sec4_recutCells_sep {k t : ℕ} {G : Input} (hG : IsInput k t G)
    {p q : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) (hq : q ∈ Sec4_recutCells G) (hne : p ≠ q) :
    Sec4_recutLeft k t p.1 (p.2 + 1) ≤ Sec4_recutLeft k t q.1 q.2 ∨
      Sec4_recutLeft k t q.1 (q.2 + 1) ≤ Sec4_recutLeft k t p.1 p.2 := by
  obtain ⟨D, j⟩ := p
  obtain ⟨E, i⟩ := q
  obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
  obtain ⟨hE, hi⟩ := Sec4_mem_recutCells.mp hq
  have hρ : 0 ≤ Par.rho k t / 2 := div_nonneg (Sec4_rho_pos k t).le (by norm_num)
  by_cases he : D = E
  · subst E
    have h : j ≠ i := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne h with h | h
    · left
      simp only [Sec4_recutLeft, Nat.cast_add, Nat.cast_one]
      have hc : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith only [mul_le_mul_of_nonneg_right hc hρ]
    · right
      simp only [Sec4_recutLeft, Nat.cast_add, Nat.cast_one]
      have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith only [mul_le_mul_of_nonneg_right hc hρ]
  · rcases Sec4_segment_separated hG.2.2 hD hE he with h | h
    · exact Or.inl ((Sec4_recutLeft_bounds hj).2.trans (h.le.trans (Sec4_recutLeft_bounds hi).1))
    · exact Or.inr ((Sec4_recutLeft_bounds hi).2.trans (h.le.trans (Sec4_recutLeft_bounds hj).1))

theorem Sec4_reserves_disjoint {k t : ℕ} (hk : 5 ≤ k) {G : Input}
    (hG : Sec4_GroupInput k t G) {p q : Segment × ℕ}
    (hp : p ∈ Sec4_recutCells G) (hq : q ∈ Sec4_recutCells G) (hne : p ≠ q) :
    Disjoint (Sec4_reserveColumns k t p) (Sec4_reserveColumns k t q) := by
  rw [Set.disjoint_left]
  intro z hpz hqz
  obtain ⟨hpL, hpR⟩ := Sec4_reserveColumn_inner hk hG hp hpz
  obtain ⟨hqL, hqR⟩ := Sec4_reserveColumn_inner hk hG hq hqz
  rcases Sec4_recutCells_sep hG.1 hp hq hne with h | h <;> linarith

theorem Sec4_splitFinished_inner {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) {z : TwoTorus}
    (hz : z ∈ Sec4_splitFinished k t p.1 p.2) :
    Sec4_recutLeft k t p.1 p.2 < rep z.1 ∧ rep z.1 < Sec4_recutLeft k t p.1 (p.2 + 1) := by
  obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
  have ⟨_, hx, hy, _⟩ := hG.1.2.1 p.1 hD
  have ⟨hL, hR⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
  have hor : Sec4_recutLeft k t p.1 p.2 = Sec4_recutCenter k t p.1 p.2 - Par.rho k t / 4 :=
    Sec4_recutLeft_center k t p.1 p.2
  have hur : Sec4_recutLeft k t p.1 (p.2 + 1) = Sec4_recutCenter k t p.1 p.2 + Par.rho k t / 4 := by
    rw [Sec4_recutLeft_succ, hor]
    ring
  have inner {d : ℝ} (hd : d ≤ Par.rho k t / 2 / 512)
      (hz : z ∈ column (Sec4_recutCenter k t p.1 p.2 - d) (Sec4_recutCenter k t p.1 p.2 + d)) :
      Sec4_recutLeft k t p.1 p.2 < rep z.1 ∧ rep z.1 < Sec4_recutLeft k t p.1 (p.2 + 1) := by
    have hl : Sec4_recutLeft k t p.1 p.2 < Sec4_recutCenter k t p.1 p.2 - d := by
      rw [hor]; linarith [Sec4_rho_pos k t]
    have hr : Sec4_recutCenter k t p.1 p.2 + d < Sec4_recutLeft k t p.1 (p.2 + 1) := by
      rw [hur]; linarith [Sec4_rho_pos k t]
    have h := (Sec4_column_rep_iff (hx.trans (hL.trans hl.le)) (hr.trans_le (hR.trans hy)) z).mp hz
    exact ⟨hl.trans_le h.1, h.2.trans_lt hr⟩
  rcases hz with hz | hz
  · exact inner ((Sec4_dHalf_bounds (Sec4_group_halfWidths hG hD) (by omega : p.2 + 1 ≤ 2 * p.1.n)).2.2) hz.1
  · exact inner ((Sec4_dHalf_bounds (Sec4_group_halfWidths hG hD) hj.le).2.2) hz.1

theorem Sec4_reserves_avoid_split {k t : ℕ} (hk : 5 ≤ k) {G : Input}
    (hG : Sec4_GroupInput k t G) {p q : Segment × ℕ}
    (hp : p ∈ Sec4_recutCells G) (hq : q ∈ Sec4_recutCells G) :
    Sec4_splitFinished k t q.1 q.2 ⊆ (Sec4_reserveColumns k t p)ᶜ := by
  intro z hsz hrz
  obtain ⟨D, j⟩ := p
  obtain ⟨E, i⟩ := q
  by_cases h : (D, j) = (E, i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
    obtain ⟨_, hx, hy, _⟩ := hG.1.2.1 D hD
    have hsmall := Sec4_group_halfWidths hG hD
    obtain ⟨hL, hR⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
    have hR' : D.left + ((j : ℝ) + 1) * (Par.rho k t / 2) ≤ 1 := by
      simpa only [Sec4_recutLeft, Nat.cast_add, Nat.cast_one] using hR.trans hy
    have hinner := Sec4_reserve_inside hk hsmall hj
    have hq := Sec4_reserve_distance_bounds hk hsmall hj
    have h₀ : 0 ≤ Sec4_reserveLeft k t D j := hx.trans (hL.trans hinner.1.le)
    have h₁ : Sec4_reserveRight k t D j + Par.g k t < 1 :=
      hinner.2.trans_le hR'
    have hh : Sec4_reserveLeft k t D j + Par.g k t < Sec4_reserveRight k t D j := by
      simp only [Sec4_reserveLeft, Sec4_reserveRight]
      linarith [(Sec4_dHalf_bounds hsmall hj.le).2.1, hq.1]
    have h₂ : 0 ≤ Sec4_reserveRight k t D j := by linarith [Sec4_g_pos k t]
    have hz : z ∈ column D.left (D.right k t) \ ⋃ j < 2 * D.n, Sec4_splitFinished k t D j := by
      apply Sec4_reserve_ordinary hk hx hy hsmall hj
      exact hrz.elim (fun hz => Or.inl ((Sec4_column_rep_iff h₀
        (hh.trans (lt_of_le_of_lt (le_add_of_nonneg_right (Sec4_g_pos k t).le) h₁)) z).mp hz))
        (fun hz => Or.inr ((Sec4_column_rep_iff h₂ h₁ z).mp hz))
    exact hz.2 (mem_iUnion₂.mpr ⟨j, hj, hsz⟩)
  · obtain ⟨hpL, hpR⟩ := Sec4_reserveColumn_inner hk hG hp hrz
    obtain ⟨hqL, hqR⟩ := Sec4_splitFinished_inner hG hq hsz
    rcases Sec4_recutCells_sep hG.1 hp hq h with h | h <;> linarith

theorem Sec4_reserves_avoid_gap {k t : ℕ} (hk : 5 ≤ k) {G : Input}
    (hG : Sec4_GroupInput k t G) {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G)
    {q : Segment × Segment} (hq : q ∈ G.zip G.tail) :
    column (q.1.right k t) q.2.left ⊆ (Sec4_reserveColumns k t p)ᶜ := by
  intro z hzg hzr
  obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
  obtain ⟨hL, hR⟩ := Sec4_reserveColumn_inner hk hG hp hzr
  have ⟨hL', hR'⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
  obtain ⟨hq₀, hq₁⟩ := List.of_mem_zip hq
  have h₀ := ((hG.1.2.1 q.1 hq₀).2.1).trans (Sec4_segment_left_le_right k t q.1)
  have h₁ := (Sec4_segment_left_le_right k t q.2).trans ((hG.1.2.1 q.2 (List.mem_of_mem_tail hq₁)).2.2.1)
  have hz0 := ((hG.1.2.1 p.1 hD).2.1).trans_lt (hL'.trans_lt hL)
  apply Edge_not_mem_column h₀ h₁ _ hzg
  rcases Sec4_gap_separated hG.1.2.2 hD hq with h | h
  · exact Or.inl ⟨hz0, hR.trans_le (hR'.trans h)⟩
  · exact Or.inr (h.trans_lt (hL'.trans_lt hL))

/-- The entire closed cell of one center avoids the reserves of a different center. -/
theorem Sec4_otherCell_avoid_reserves {k t : ℕ} (hk : 5 ≤ k) {G : Input}
    (hG : Sec4_GroupInput k t G) {p q : Segment × ℕ}
    (hp : p ∈ Sec4_recutCells G) (hq : q ∈ Sec4_recutCells G) (hn : q ≠ p) :
    column (Sec4_recutLeft k t q.1 q.2) (Sec4_recutLeft k t q.1 (q.2 + 1)) ⊆
      (Sec4_reserveColumns k t p)ᶜ := by
  intro z hzc hzr
  obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hq
  obtain ⟨hE, hi⟩ := Sec4_mem_recutCells.mp hp
  obtain ⟨hl, hr⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
  have hl₀ := ((hG.1.2.1 q.1 hD).2.1).trans hl
  have hr₁ := hr.trans ((hG.1.2.1 q.1 hD).2.2.1)
  obtain ⟨hzL, hzR⟩ := Sec4_reserveColumn_inner hk hG hp hzr
  have hz₀ := ((hG.1.2.1 p.1 hE).2.1).trans_lt
    ((Sec4_recutLeft_bounds (k := k) (t := t) hi).1.trans_lt hzL)
  apply Edge_not_mem_column hl₀ hr₁ _ hzc
  exact (Sec4_recutCells_sep hG.1 hq hp hn).elim
    (fun h => Or.inr (h.trans_lt hzL)) (fun h => Or.inl ⟨hz₀, hzR.trans_le h⟩)

theorem Sec4_reserveLeft_avoidRight {k t : ℕ} (hk : 5 ≤ k) {G : Input}
    (hG : Sec4_GroupInput k t G) {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) :
    Sec4_leftReserveColumn k t p ⊆ (Sec4_rightReserveColumn k t p)ᶜ := by
  intro z hL hR
  obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
  have hg := Sec4_g_pos k t
  obtain ⟨hl, hr⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
  obtain ⟨hx, _, _, _, _, _, hy, _, _, _⟩ :=
    Sec4_movedHalves_bounds hk (Sec4_group_halfWidths hG hD) hj
  have hd := (Sec4_reserve_distance_bounds hk (Sec4_group_halfWidths hG hD) hj).1
  have hd' := (Sec4_dHalf_bounds (Sec4_group_halfWidths hG hD) hj.le).2.1
  have hs : Sec4_reserveLeft k t p.1 p.2 + Par.g k t < Sec4_reserveRight k t p.1 p.2 := by
    simp only [Sec4_reserveLeft, Sec4_reserveRight]
    linarith
  have h0 := ((hG.1.2.1 p.1 hD).2.1).trans (hl.trans hx.le)
  have h1 := hy.trans_le (hr.trans ((hG.1.2.1 p.1 hD).2.2.1))
  have h0' : 0 ≤ Sec4_reserveRight k t p.1 p.2 := by linarith
  have h1' : Sec4_reserveLeft k t p.1 p.2 + Par.g k t < 1 := by linarith
  have hL' := (Sec4_column_rep_iff h0 h1' z).mp hL
  have hR' := (Sec4_column_rep_iff h0' h1 z).mp hR
  linarith [hL'.2, hR'.1]

end TwoThirds

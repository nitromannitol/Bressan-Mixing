import TwoThirds.Sec4_ReassemblyColor
import TwoThirds.Sec4_SegmentProfile

/-!
# Disjoint exchange slots

All places used to move the finished halves lie between the two reserves of
their recut cell. Source and destination slots from different cells are
disjoint, and no slot meets a finished gap or a reserve.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

def Sec4_coreSlots (k t : ℕ) (p : Segment × ℕ) : Set TwoTorus :=
  {z | Sec4_reserveLeft k t p.1 p.2 + Par.g k t < rep z.1 ∧
    rep z.1 < Sec4_reserveRight k t p.1 p.2}

theorem Sec4_allSlots_inside {k t : ℕ} (hk : 5 ≤ k) {G : Input} (hG : Sec4_GroupInput k t G)
    {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) :
    Sec4_oldRightSlots k t p.1 p.2 ⊆ Sec4_coreSlots k t p ∧
      Sec4_beforeCompressSlots k t p.1 p.2 ⊆ Sec4_coreSlots k t p ∧
      Sec4_shiftedRightSlots k t p.1 p.2 ⊆ Sec4_coreSlots k t p := by
  obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
  have hsmall := Sec4_group_halfWidths hG hD
  obtain ⟨_, hL, hL', _, hR', hR, _, hL'', hR'', _⟩ := Sec4_movedHalves_bounds hk hsmall hj
  have hd := (Sec4_dHalf_bounds hsmall hj.le).2.1
  have hd' := (Sec4_dHalf_bounds hsmall (by omega : p.2 + 1 ≤ 2 * p.1.n)).2.1
  have hg := Sec4_g_pos k t
  refine ⟨?_, ?_, ?_⟩
  · rintro z (hz | hz) <;>
      exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  · rintro z (hz | hz) <;>
      exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  · rintro z (hz | hz) <;>
      exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩

theorem Sec4_coreSlots_interior {k t : ℕ} (hk : 5 ≤ k) {G : Input} (hG : Sec4_GroupInput k t G)
    {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) {z : TwoTorus} (hz : z ∈ Sec4_coreSlots k t p) :
    Sec4_recutLeft k t p.1 p.2 < rep z.1 ∧ rep z.1 < Sec4_recutLeft k t p.1 (p.2 + 1) := by
  obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
  obtain ⟨hL, _, _, _, _, _, hR, _, _, _⟩ := Sec4_movedHalves_bounds hk (Sec4_group_halfWidths hG hD) hj
  have hg := (Sec4_g_pos k t).le
  exact ⟨hL.trans (lt_of_le_of_lt (le_add_of_nonneg_right hg) hz.1),
    hz.2.trans (lt_of_le_of_lt (le_add_of_nonneg_right hg) hR)⟩

theorem Sec4_coreSlots_disjoint {k t : ℕ} (hk : 5 ≤ k) {G : Input} (hG : Sec4_GroupInput k t G)
    {p q : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) (hq : q ∈ Sec4_recutCells G) (hn : p ≠ q) :
    Disjoint (Sec4_coreSlots k t p) (Sec4_coreSlots k t q) := by
  rw [Set.disjoint_left]
  intro z hpz hqz
  obtain ⟨hpl, hpr⟩ := Sec4_coreSlots_interior hk hG hp hpz
  obtain ⟨hql, hqr⟩ := Sec4_coreSlots_interior hk hG hq hqz
  rcases Sec4_recutCells_sep hG.1 hp hq hn with h | h <;> linarith

theorem Sec4_coreSlots_avoid_reserves {k t : ℕ} (hk : 5 ≤ k) {G : Input} (hG : Sec4_GroupInput k t G)
    {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) :
    Sec4_coreSlots k t p ⊆ (Sec4_allReserveColumns k t G)ᶜ := by
  intro z hz hr
  obtain ⟨q, hq, hqz⟩ := mem_iUnion₂.mp hr
  by_cases h : q = p
  · subst q
    obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
    have hG' := hG.1.2.1 p.1 hD
    obtain ⟨hL, hR⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
    obtain ⟨hl, _, _, _, _, _, hv, _, _, _⟩ :=
      Sec4_movedHalves_bounds hk (Sec4_group_halfWidths hG hD) hj
    have h₀ : 0 ≤ Sec4_reserveLeft k t p.1 p.2 := hG'.2.1.trans (hL.trans hl.le)
    have h₁ : Sec4_reserveRight k t p.1 p.2 + Par.g k t < 1 := hv.trans_le (hR.trans hG'.2.2.1)
    have h₂ : 0 ≤ Sec4_reserveRight k t p.1 p.2 := by linarith [hz.1, hz.2, Sec4_g_pos k t]
    have h₃ : Sec4_reserveLeft k t p.1 p.2 + Par.g k t ≤ 1 := by
      linarith [hz.1, hz.2, Sec4_g_pos k t]
    rcases hqz with h | h
    · exact Edge_not_mem_column h₀ h₃ (Or.inr hz.1) h
    · have he := (Sec4_column_rep_iff h₂ h₁ z).mp h
      exact (not_lt_of_ge he.1) hz.2
  · obtain ⟨hl, hr⟩ := Sec4_coreSlots_interior hk hG hp hz
    obtain ⟨hl', hr'⟩ := Sec4_reserveColumn_inner hk hG hq hqz
    rcases Sec4_recutCells_sep hG.1 hq hp h with hs | hs <;> linarith

theorem Sec4_coreSlots_in_segment {k t : ℕ} (hk : 5 ≤ k) {G : Input} (hG : Sec4_GroupInput k t G)
    {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) :
    Sec4_coreSlots k t p ⊆ Sec4_segmentOutsideReserves k t G p.1 := by
  intro z hz
  obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
  obtain ⟨ha, hb⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
  obtain ⟨hl, hr⟩ := Sec4_coreSlots_interior hk hG hp hz
  exact ⟨⟨rep z.1, ⟨ha.trans hl.le, hr.le.trans hb⟩, coe_rep _⟩,
    Sec4_coreSlots_avoid_reserves hk hG hp hz⟩

theorem Sec4_coreSlots_avoid_other_segment {k t : ℕ} (hk : 5 ≤ k) {G : Input}
    (hG : Sec4_GroupInput k t G) {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G)
    {D : Segment} (hD : D ∈ G) (hn : D ≠ p.1) :
    Disjoint (Sec4_segmentOutsideReserves k t G D) (Sec4_coreSlots k t p) := by
  rw [Set.disjoint_left]
  intro z hz hzp
  obtain ⟨hpD, hj⟩ := Sec4_mem_recutCells.mp hp
  obtain ⟨ha, hb⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
  obtain ⟨hl, hr⟩ := Sec4_coreSlots_interior hk hG hp hzp
  have hd := hG.1.2.1 D hD
  have hz₀ := (hG.1.2.1 p.1 hpD).2.1.trans_lt (ha.trans_lt hl)
  apply Edge_not_mem_column hd.2.1 hd.2.2.1 _ hz.1
  rcases Sec4_segment_separated hG.1.2.2 hD hpD hn with h | h
  · exact Or.inr (h.trans (ha.trans_lt hl))
  · exact Or.inl ⟨hz₀, hr.trans_le (hb.trans h.le)⟩

theorem Sec4_coreSlots_avoid_gap {k t : ℕ} (hk : 5 ≤ k) {G : Input} (hG : Sec4_GroupInput k t G)
    {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) {q : Segment × Segment}
    (hq : q ∈ G.zip G.tail) :
    Disjoint (column (q.1.right k t) q.2.left) (Sec4_coreSlots k t p) := by
  rw [Set.disjoint_left]
  intro z hz hzp
  obtain ⟨hpD, hj⟩ := Sec4_mem_recutCells.mp hp
  obtain ⟨ha, hb⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
  obtain ⟨hl, hr⟩ := Sec4_coreSlots_interior hk hG hp hzp
  obtain ⟨hq₀, hq₁⟩ := List.of_mem_zip hq
  have ha₀ := ((hG.1.2.1 q.1 hq₀).2.1).trans (Sec4_segment_left_le_right k t q.1)
  have hb₁ := (Sec4_segment_left_le_right k t q.2).trans ((hG.1.2.1 q.2 (List.mem_of_mem_tail hq₁)).2.2.1)
  have hz₀ := (hG.1.2.1 p.1 hpD).2.1.trans_lt (ha.trans_lt hl)
  apply Edge_not_mem_column ha₀ hb₁ _ hz
  rcases Sec4_gap_separated hG.1.2.2 hpD hq with h | h
  · exact Or.inl ⟨hz₀, hr.trans_le (hb.trans h)⟩
  · exact Or.inr (h.trans_lt (ha.trans_lt hl))

theorem Sec4_displacedSlots_disjoint_center {k t : ℕ} {p : Segment × ℕ}
    (_h₀ : 0 ≤ dHalf (Par.w k t) p.1.n p.1.b p.2)
    (h₁ : 0 ≤ dHalf (Par.w k t) p.1.n p.1.b (p.2 + 1)) :
    Disjoint (Sec4_beforeCompressSlots k t p.1 p.2)
      (Sec4_oldRightSlots k t p.1 p.2 ∪ Sec4_shiftedRightSlots k t p.1 p.2) := by
  rw [Set.disjoint_left]
  intro z hz he
  rcases hz with hz | hz <;> rcases he with (he | he) | (he | he) <;>
    have hzl := hz.2.1 <;> have hzr := hz.2.2 <;>
    have hel := he.2.1 <;> have her := he.2.2 <;>
    simp only [Sec4_movedHalfLeft, Sec4_movedHalfRight] at hzl hzr <;>
    linarith only [_h₀, h₁, hzl, hzr, hel, her]

end TwoThirds

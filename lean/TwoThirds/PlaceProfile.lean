import TwoThirds.PlaceOne
import TwoThirds.Sec4_SegmentProfile

/-! ## Reading the finished center and ordinary material after compression -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus column)

variable {k J t : ℕ} {G : Input} {flip : Bool} {X : Set TwoTorus}
    {counts : Segment × ℕ → ℕ} {p : Segment × ℕ}

theorem Place_center (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G) (hp : p ∈ Sec4_recutCells G) :
    ∀ᵐ z : TwoTorus, z ∈ Sec4_centerColumn k t p →
      (Sec4_recutLeft k t p.1 p.2 < rep z.1 ∧ rep z.1 < Sec4_recutLeft k t p.1 (p.2+1)) ∧
      z ∉ Sec4_reserveColumns k t p := by
  obtain ⟨hd,hj⟩ := Sec4_mem_recutCells.mp hp
  obtain ⟨hx,hy⟩ := Place_bounds hG.1 hd hj
  obtain ⟨ha,hu,h₀,hv,hb⟩ := Place_geometry hk hG hd hj
  have hg := Sec4_g_pos k t
  let l := Sec4_recutCenter k t p.1 p.2
  let d := dHalf (Par.w k t) p.1.n p.1.b (p.2+1)
  let a := Sec4_reserveLeft k t p.1 p.2
  let b := Sec4_reserveRight k t p.1 p.2
  filter_upwards [Last.interior (show 0 ≤ l-d by unfold l d; linarith)
      (show l+d ≤ 1 by unfold l d; linarith),
    Last.interior (show 0 ≤ a by unfold a; linarith)
      (show a+Par.g k t ≤ 1 by unfold a; linarith),
    Last.interior (show 0 ≤ b by unfold b; linarith)
      (show b+Par.g k t ≤ 1 by unfold b; linarith)] with z hi hl hr hz
  obtain ⟨hlz,hrz⟩ := hi hz
  unfold l d at hlz hrz
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  rintro (h|h)
  · have h' := (hl h).2; unfold a at h'; linarith
  · have h' := (hr h).1; unfold b at h'; linarith

theorem Place_holes (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G) (hp : p ∈ Sec4_recutCells G) :
    ∀ᵐ z : TwoTorus, z ∈ Sec4_recutColumn k t p →
      (z ∈ Sec4_segmentHoles k t p.1 (Sec4_shiftedRightSlots k t p.1) ↔
        z ∈ Sec4_centerColumn k t p) := by
  obtain ⟨hd,hj⟩ := Sec4_mem_recutCells.mp hp
  obtain ⟨hx,hy⟩ := Place_bounds hG.1 hd hj
  have hh (i : Fin (2*p.1.n)) : ∀ᵐ z : TwoTorus,
      z ∈ Sec4_leftRowsFinished k t p.1 i ∪ Sec4_shiftedRightSlots k t p.1 i ↔
      z ∈ Sec4_centerColumn k t (p.1,i) := by
    obtain ⟨hl,hr⟩ := Place_bounds hG.1 hd i.isLt
    obtain ⟨ha,hu,h₀,hv,hb⟩ := Place_geometry hk hG hd i.isLt
    have hg := Sec4_g_pos k t
    filter_upwards [Sec4_middleSlots_ae (H := Par.H k t)
      (l := Sec4_recutCenter k t p.1 i) h₀ (by linarith) (by linarith)] with z hz
    change (_ ∧ z ∉ rowsR (Par.H k t)) ∨ z ∈ Sec4_middleSlots _ _ _ ↔ _
    rw [hz]
    simp only [mem_inter_iff,Sec4_centerColumn]
    tauto
  have hc (i : Fin (2*p.1.n)) := Place_center hk hG
    (p := (p.1,i)) (Sec4_mem_recutCells.mpr ⟨hd,i.isLt⟩)
  filter_upwards [ae_all_iff.mpr hh, ae_all_iff.mpr hc, Last.interior hx hy] with z hz hcz hi he
  constructor
  · intro h
    obtain ⟨i,hi',hzi⟩ := mem_iUnion₂.mp h
    have hq := (hz ⟨i,hi'⟩).mp hzi
    by_cases eq : p = (p.1,i)
    · exact eq.symm ▸ hq
    have hq' := (hcz ⟨i,hi'⟩ hq).1
    have hs := Sec4_recutCells_sep (q := (p.1,i)) hG.1 hp (Sec4_mem_recutCells.mpr ⟨hd,hi'⟩) eq
    exact (hs.elim (fun h => (not_lt_of_ge h) (hq'.1.trans (hi he).2))
      (fun h => (not_lt_of_ge h) ((hi he).1.trans hq'.2))).elim
  · intro h
    exact mem_iUnion₂.mpr ⟨p.2,hj,(hz ⟨p.2,hj⟩).mpr h⟩

theorem Place_region (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G) (hp : p ∈ Sec4_recutCells G) :
    ∀ᵐ z : TwoTorus, z ∈ Sec4_recutColumn k t p → z ∉ Sec4_reserveColumns k t p →
      z ∈ Sec4_segmentOutsideReserves k t G p.1 := by
  obtain ⟨hd,hj⟩ := Sec4_mem_recutCells.mp hp
  obtain ⟨hx,hy⟩ := Place_bounds hG.1 hd hj
  obtain ⟨hl,hr⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
  filter_upwards [Last.interior hx hy] with z hi hz hn
  refine ⟨Sec4_column_mono hl hr hz,?_⟩
  intro h
  obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp h
  have hne : p ≠ q := by rintro rfl; contradiction
  have hq' := Sec4_reserveColumn_inner hk hG hq hzq
  exact (Sec4_recutCells_sep hG.1 hp hq hne).elim
    (fun h => (not_lt_of_ge h) (hq'.1.trans (hi hz).2))
    (fun h => (not_lt_of_ge h) ((hi hz).1.trans hq'.2))

theorem Place_profile (hk : 5 ≤ k) (hG : Sec4_GroupInput k t G)
    (h : Sec4_SegmentProfile k J t G flip
      (fun D => Sec4_segmentHoles k t D (Sec4_shiftedRightSlots k t D)) counts X) :
    Sec4_RightReserveState k J t G flip counts [] X := by
  refine ⟨h.gaps,?_,h.left,?_,by simp,fun p hp _ => h.right p hp⟩
  · intro p hp
    apply Last.ae_iff_agree.mp
    filter_upwards [Place_center hk hG hp, Place_holes hk hG hp, Place_region hk hG hp,
      Last.ae_iff_agree.mpr (h.profile _ (Sec4_mem_recutCells.mp hp).1)] with z hc hh hr hx hz
    have he := Sec4_centerColumn_subcell hG hp hz
    have hmem := (hh he).mpr hz
    exact (hx (hr he (hc hz).2)).trans (by simp [Sec4_colorProfile,hmem])
  · intro p hp
    apply Last.ae_iff_agree.mp
    filter_upwards [Place_holes hk hG hp, Place_region hk hG hp,
      Last.ae_iff_agree.mpr (h.profile _ (Sec4_mem_recutCells.mp hp).1)] with z hh hr hx hz
    have hn := not_or.mp hz.2
    have hmem := mt (hh hz.1).mp hn.1
    exact (hx (hr hz.1 hn.2)).trans (by simp [Sec4_colorProfile,hmem])

end TwoThirds

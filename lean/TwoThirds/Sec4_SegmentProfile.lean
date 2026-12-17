import TwoThirds.Sec4_FinishAllReserves
import TwoThirds.Sec4_SwapProfile

/-!
# Reassembly agreement on a segment

The ordinary color throughout a segment is fixed. Its finished material is
tracked as a set of positions, with the right-reserve cursors recorded separately.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

def Sec4_allReserveColumns (k t : ℕ) (G : Input) : Set TwoTorus :=
  Sec4_preparedColumns k t (Sec4_recutCells G)

def Sec4_segmentOutsideReserves (k t : ℕ) (G : Input) (D : Segment) : Set TwoTorus :=
  column D.left (D.right k t) \ Sec4_allReserveColumns k t G

def Sec4_leftRowsFinished (k t : ℕ) (D : Segment) (j : ℕ) : Set TwoTorus :=
  Sec4_centerColumn k t (D, j) ∩ (rowsR (Par.H k t))ᶜ

def Sec4_middleSlots (H l d : ℝ) : Set TwoTorus :=
  Sec4_openSlot (l - d) d (rowsR H) ∪ Sec4_openSlot l d (rowsR H)

def Sec4_displacedSlots (H l d d' : ℝ) : Set TwoTorus :=
  Sec4_openSlot (Sec4_movedHalfLeft l d d') d (rowsR H) ∪
    Sec4_openSlot (Sec4_movedHalfRight l d d') d (rowsR H)

def Sec4_oldRightSlots (k t : ℕ) (D : Segment) (j : ℕ) : Set TwoTorus :=
  Sec4_middleSlots (Par.H k t) (Sec4_recutCenter k t D j) (dHalf (Par.w k t) D.n D.b j)

def Sec4_shiftedRightSlots (k t : ℕ) (D : Segment) (j : ℕ) : Set TwoTorus :=
  Sec4_middleSlots (Par.H k t) (Sec4_recutCenter k t D j) (dHalf (Par.w k t) D.n D.b (j + 1))

def Sec4_beforeCompressSlots (k t : ℕ) (D : Segment) (j : ℕ) : Set TwoTorus :=
  Sec4_displacedSlots (Par.H k t) (Sec4_recutCenter k t D j) (dHalf (Par.w k t) D.n D.b j)
    (dHalf (Par.w k t) D.n D.b (j + 1))

def Sec4_segmentHoles (k t : ℕ) (D : Segment) (right : ℕ → Set TwoTorus) : Set TwoTorus :=
  ⋃ j < 2 * D.n, Sec4_leftRowsFinished k t D j ∪ right j

structure Sec4_SegmentProfile (k J t : ℕ) (G : Input) (flip : Bool)
    (holes : Segment → Set TwoTorus) (counts : Segment × ℕ → ℕ) (X : Set TwoTorus) : Prop where
  gaps : Sec4_finishedGaps k J t G X
  profile : ∀ D ∈ G, AgreeOn X (Sec4_colorProfile (Sec4_recutColor k t D flip) (Par.F k J) (holes D))
    (Sec4_segmentOutsideReserves k t G D)
  left : ∀ p ∈ Sec4_recutCells G, AgreeOn X (Par.F k J) (Sec4_leftReserveColumn k t p)
  right : ∀ p ∈ Sec4_recutCells G,
    let x := Sec4_reserveRight k t p.1 p.2
    let a := Sec4_rightCursor k t p (counts p)
    AgreeOn X (Par.F k J) (column x a) ∧ AgreeOn X (stripes (Par.e k t)) (column a (x + Par.g k t))

theorem Sec4_periodic_AvoidReserves (k t : ℕ) (G : Input) (D : Segment) :
    Sec4_VerticalPeriodic (Par.H k t) (Sec4_segmentOutsideReserves k t G D) :=
  (Sec4_periodic_column _ _ _).diff
    (.iUnion fun p => .iUnion fun _ => Sec4_periodic_reserveColumns k t p)

theorem Sec4_periodic_slot {k t : ℕ} (a d : ℝ) :
    Sec4_VerticalPeriodic (Par.H k t) (Sec4_openSlot a d (rowsR (Par.H k t))) :=
  fun i z => and_congr (Sec4_periodic_rowsR k t i z) Iff.rfl

theorem Sec4_periodic_segmentHoles (k t : ℕ) (D : Segment) {right : ℕ → Set TwoTorus}
    (hright : ∀ j, Sec4_VerticalPeriodic (Par.H k t) (right j)) :
    Sec4_VerticalPeriodic (Par.H k t) (Sec4_segmentHoles k t D right) :=
  .iUnion fun j => .iUnion fun _ =>
    ((Sec4_periodic_column _ _ _).inter (Sec4_periodic_rowsR k t).compl).union (hright j)

theorem Sec4_periodic_colorProfile {H : ℝ} {P F T : Set TwoTorus}
    (hP : Sec4_VerticalPeriodic H P) (hF : Sec4_VerticalPeriodic H F)
    (hT : Sec4_VerticalPeriodic H T) :
    Sec4_VerticalPeriodic H (Sec4_colorProfile P F T) := (hF.inter hT).union (hP.diff hT)

private theorem Sec4_ae_not_vertical (x : ℝ) : ∀ᵐ z : TwoTorus, z.1 ≠ (x : UnitAddCircle) := by
  rw [ae_iff]
  exact measure_mono_null (fun z hz => Or.inl (by
    simpa only [mem_setOf_eq, not_not, mem_singleton_iff] using hz))
    (volume_lines (finite_singleton _) finite_empty)

theorem Sec4_middleSlots_ae {H l d : ℝ} (hd : 0 ≤ d)
    (hl : 0 ≤ l - d) (hr : l + d ≤ 1) :
    ∀ᵐ z, z ∈ Sec4_middleSlots H l d ↔ z ∈ column (l - d) (l + d) ∩ rowsR H := by
  filter_upwards [Sec4_ae_not_vertical (l - d), Sec4_ae_not_vertical l,
    Sec4_ae_not_vertical (l + d)] with z h₁ h₂ h₃
  have h : z ∈ column (l - d) (l + d) ↔ l - d < rep z.1 ∧ rep z.1 < l + d :=
    ⟨fun hz => Edge_col_rep hl hr hz h₁ h₃, fun hz => ⟨_, ⟨hz.1.le, hz.2.le⟩, coe_rep _⟩⟩
  have hneq : rep z.1 ≠ l := by
    intro e
    exact h₂ (by rw [← e, coe_rep])
  unfold Sec4_middleSlots Sec4_openSlot
  simp only [mem_union, mem_setOf_eq, mem_inter_iff, h]
  constructor
  · rintro (⟨he, hlo, hhi⟩ | ⟨he, hlo, hhi⟩)
    · exact ⟨⟨hlo, by linarith only [hhi, hd]⟩, he⟩
    · exact ⟨⟨by linarith only [hlo, hd], hhi⟩, he⟩
  · rintro ⟨⟨hlo, hhi⟩, he⟩
    rcases lt_or_gt_of_ne hneq with hh | hh
    · exact Or.inl ⟨he, hlo, by linarith⟩
    · exact Or.inr ⟨he, hh, hhi⟩

theorem Sec4_initialSegmentHoles_ae {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) : ∀ᵐ z,
      z ∈ Sec4_segmentHoles k t D (Sec4_oldRightSlots k t D) ↔
      z ∈ ⋃ j < 2 * D.n, Sec4_splitFinished k t D j := by
  have step (j : ℕ) (hj : j < 2 * D.n) : ∀ᵐ z,
      z ∈ Sec4_leftRowsFinished k t D j ∪ Sec4_oldRightSlots k t D j ↔
        z ∈ Sec4_splitFinished k t D j := by
    let d := dHalf (Par.w k t) D.n D.b j
    let l := Sec4_recutCenter k t D j
    have hD' := hG.1.2.1 D hD
    have hd := (Sec4_dHalf_bounds (Sec4_group_halfWidths hG hD) hj.le).2
    have hl := Sec4_recutLeft_bounds (k := k) (t := t) hj
    rw [Sec4_recutLeft_center, Sec4_recutLeft_succ, Sec4_recutLeft_center] at hl
    have h₀ : 0 ≤ l - d := by dsimp [l, d]; linarith [hd.2, hD'.2.1, hl.1, Sec4_rho_pos k t]
    have h₁ : l + d ≤ 1 := by dsimp [l, d]; linarith [hd.2, hD'.2.2.1, hl.2, Sec4_rho_pos k t]
    have h := Sec4_middleSlots_ae (H := Par.H k t) hd.1 h₀ h₁
    filter_upwards [h] with z h
    exact or_congr Iff.rfl h
  have hstep : ∀ᵐ z : TwoTorus, ∀ j (hj : j < 2 * D.n),
      (z ∈ Sec4_leftRowsFinished k t D j ∪ Sec4_oldRightSlots k t D j ↔
        z ∈ Sec4_splitFinished k t D j) :=
    ae_all_iff.mpr fun j => by
      by_cases hj : j < 2 * D.n
      · exact (step j hj).mono fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ he => (hj he).elim
  filter_upwards [hstep] with z hz
  simp only [Sec4_segmentHoles, mem_iUnion]
  exact exists_congr fun j => exists_congr fun hj => hz j hj

theorem Sec4_segmentProfile_init {k J t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {flip : Bool} {X : Set TwoTorus}
    (hX : Sec4_PrepareState k J t G flip (Sec4_recutCells G).reverse X) :
    Sec4_SegmentProfile k J t G flip
      (fun D => Sec4_segmentHoles k t D (Sec4_oldRightSlots k t D)) (fun _ => 0) X := by
  have rev : Sec4_preparedColumns k t (Sec4_recutCells G).reverse = Sec4_allReserveColumns k t G := by
    ext z
    simp only [Sec4_preparedColumns, Sec4_allReserveColumns, mem_iUnion, List.mem_reverse]
  have hprep (p : Segment × ℕ) (hp : p ∈ Sec4_recutCells G) :=
    hX.prepared p (List.mem_reverse.mpr hp)
  refine ⟨hX.gaps, ?_, fun p hp => (hprep p hp).1, ?_⟩
  · intro D hD
    have hh : ∀ᵐ z : TwoTorus, ∀ j (hj : j < 2 * D.n), z ∈ Sec4_splitFinished k t D j →
        (z ∈ X ↔ z ∈ Par.F k J) :=
      ae_all_iff.mpr fun j => by
        by_cases hj : j < 2 * D.n
        · exact (Edge_ae_of_agree (hX.finished (D, j) (Sec4_mem_recutCells.mpr ⟨hD, hj⟩))).mono
            fun _ h _ => h
        · exact Filter.Eventually.of_forall fun _ h => (hj h).elim
    have ho := hX.ordinary D hD
    rw [rev] at ho
    apply Edge_agree_of_ae
    filter_upwards [hh, Edge_ae_of_agree ho, Sec4_initialSegmentHoles_ae hG hD] with z hf ho hzone hz
    by_cases h : z ∈ Sec4_segmentHoles k t D (Sec4_oldRightSlots k t D)
    · obtain ⟨j, hj, hjz⟩ := mem_iUnion₂.mp (hzone.mp h)
      simpa [Sec4_colorProfile, h] using hf j hj hjz
    · exact (ho ⟨⟨hz.1, fun h' => h (hzone.mpr h')⟩, hz.2⟩).trans (by simp [Sec4_colorProfile, h])
  · intro p hp
    have he : Sec4_rightCursor k t p 0 = Sec4_reserveRight k t p.1 p.2 := by
      simp [Sec4_rightCursor]
    change AgreeOn X (Par.F k J) (column _ (Sec4_rightCursor k t p 0)) ∧
      AgreeOn X (stripes (Par.e k t)) (column (Sec4_rightCursor k t p 0) _)
    rw [he]
    refine ⟨Edge_agree_of_ae ((Sec4_ae_not_vertical (Sec4_reserveRight k t p.1 p.2)).mono ?_),
      (hprep p hp).2⟩
    intro z hz h
    obtain ⟨y, hy, hzy⟩ := h
    have hy' : y = Sec4_reserveRight k t p.1 p.2 := le_antisymm hy.2 hy.1
    exact (hz (by rw [← hzy, hy'])).elim

end TwoThirds

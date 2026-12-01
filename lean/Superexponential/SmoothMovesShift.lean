import Superexponential.SmoothMoves

/-!
# Smooth realization of moves: shifts

A shift of the column `[α, β]` by `s` is realized by the smooth vertical translation of the open
strip `0 < x < β - α` of `Speed.strip_speed`, conjugated by the horizontal translation by `α`. The
column and the open strip differ by two circles, which have area zero.
-/

noncomputable section

open Set Filter MeasureTheory

namespace Superexponential.SmoothMoves

open Superexponential.Smoothing

/-- A point of the circle has measure zero. -/
theorem volume_singleton_circle (c : UnitAddCircle) : volume ({c} : Set UnitAddCircle) = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h : volume ({c} : Set UnitAddCircle) ≤ volume (Metric.closedBall c ((ε : ℝ) / 2)) :=
    measure_mono (by simp only [Set.singleton_subset_iff, Metric.mem_closedBall, dist_self]; positivity)
  rw [AddCircle.volume_closedBall] at h
  calc volume ({c} : Set UnitAddCircle) ≤ _ := h
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
        have := min_le_right (1 : ℝ) (2 * ((ε : ℝ) / 2)); linarith)
    _ = 0 + ε := by simp

/-- A circle `{z | z.1 = c}` of the torus has area zero. -/
theorem volume_fst_eq (c : UnitAddCircle) : volume {z : TwoTorus | z.1 = c} = 0 := by
  have : {z : TwoTorus | z.1 = c} = ({c} : Set UnitAddCircle) ×ˢ univ := by
    ext z; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  rw [volume_singleton_circle, zero_mul]

/-- A realization of the inverse of a map yields a realization of the map. -/
theorem realizes_of_inverse {f h : TwoTorus → TwoTorus} {price η : ℝ}
    (I : Bands.SignedImplementation f price η) (hh : ∀ w, h (f w) = w) :
    Realizes h η price := by
  refine ⟨I.backward, I.forward.symm, I.forward.symm ⁻¹' I.exception, I.preserves.symm,
    I.projects, ?_, ?_, I.paid⟩
  · rw [Measure.real, I.preserves.symm.measure_preimage I.measurableException.nullMeasurableSet,
      ← Measure.real]
    exact I.area
  · intro z hz
    have e : I.forward (I.forward.symm z) = z := I.forward.apply_symm_apply z
    have := I.agrees _ hz
    rw [e] at this
    exact ((congrArg h this).trans (hh _)).symm

/-- Changing the map on a set of small area. -/
theorem Realizes.congr_off {f g : TwoTorus → TwoTorus} {η ε c : ℝ} (H : Realizes f η c)
    (N : Set TwoTorus) (hN : volume.real N ≤ ε) (h : ∀ z ∉ N, f z = g z) :
    Realizes g (η + ε) c := by
  obtain ⟨X, Φ, G, hΦ, hp, hG, hf, hc⟩ := H
  refine ⟨X, Φ, G ∪ N, hΦ, hp, ?_, ?_, hc⟩
  · exact (measureReal_union_le _ _).trans (add_le_add hG hN)
  · intro z hz
    rw [hf z (fun h => hz (Or.inl h)), h z (fun h => hz (Or.inr h))]

/-- The vertical translation by `s` of the strip `0 < x < w`. -/
def stripMap (w s : ℝ) (z : TwoTorus) : TwoTorus :=
  if (Repair.representative z).1 ∈ Ioo 0 w then (z.1, z.2 + (s : UnitAddCircle)) else z

theorem rep_fst_eq (a : UnitAddCircle) (b b' : UnitAddCircle) :
    (Repair.representative (a, b)).1 = (Repair.representative (a, b')).1 := rfl

theorem stripSignedMap_eq {w k : ℝ} (x : TwoTorus) :
    Repair.wrap ((Repair.representative x).1,
      (Repair.representative x).2 + if (Repair.representative x).1 ∈ Ioo 0 w then k else 0) =
    (x.1, x.2 + if (Repair.representative x).1 ∈ Ioo 0 w then (k : UnitAddCircle) else 0) := by
  have hw := Repair.wrap_representative x
  have h1 : (((Repair.representative x).1 : ℝ) : UnitAddCircle) = x.1 := congrArg Prod.fst hw
  have h2 : (((Repair.representative x).2 : ℝ) : UnitAddCircle) = x.2 := congrArg Prod.snd hw
  by_cases c : (Repair.representative x).1 ∈ Ioo 0 w
  · simp only [c, if_true]
    exact Prod.ext h1 (by
      change (((Repair.representative x).2 + k : ℝ) : UnitAddCircle) = _
      rw [AddCircle.coe_add, h2])
  · simp only [c, if_false, add_zero]
    exact Prod.ext h1 h2

theorem stripMap_inverse {w s : ℝ} (x : TwoTorus) :
    stripMap w s (Repair.wrap ((Repair.representative x).1,
      (Repair.representative x).2 + if (Repair.representative x).1 ∈ Ioo 0 w then -s else 0)) =
        x := by
  rw [stripSignedMap_eq]
  unfold stripMap
  rw [rep_fst_eq _ _ x.2]
  by_cases c : (Repair.representative x).1 ∈ Ioo 0 w
  · have : (Repair.representative (x.1, x.2)).1 ∈ Ioo 0 w := c
    simp only [c, if_true]
    refine Prod.ext rfl ?_
    change x.2 + ((-s : ℝ) : UnitAddCircle) + (s : UnitAddCircle) = x.2
    rw [AddCircle.coe_neg]; abel
  · have : ¬ (Repair.representative (x.1, x.2)).1 ∈ Ioo 0 w := c
    simp only [c, if_false, add_zero]

/-- The smooth realization of the vertical translation by `s` of the open strip `0 < x < w`. -/
theorem realizes_strip {w s η : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hη : 0 < η) :
    Realizes (stripMap w s) η (2 * |s|) := by
  obtain ⟨I, _⟩ := Speed.strip_speed (a := 0) (b := w) (k := -s) le_rfl hw hw1 hη
  have := realizes_of_inverse (h := stripMap w s) I (fun x => stripMap_inverse x)
  simpa using this


/-- The representative in `(0, 1]` of a point of the circle. -/
def repFst (x : UnitAddCircle) : ℝ := (Repair.representative (x, 0)).1

theorem repFst_mem (x : UnitAddCircle) : repFst x ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨a, b⟩ := (Repair.representative_mem (x, 0)).1
  exact ⟨a, by simpa [Repair.unitRoot, repFst] using b⟩

theorem coe_repFst (x : UnitAddCircle) : ((repFst x : ℝ) : UnitAddCircle) = x :=
  congrArg Prod.fst (Repair.wrap_representative (x, 0))

theorem repFst_eq {x : UnitAddCircle} {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (h : (u : UnitAddCircle) = x) :
    repFst x = u := by
  have h1 := repFst_mem x
  have h2 : (((repFst x - u : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, coe_repFst, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 h2
  have e : repFst x - u = n := by simpa using hn.symm
  have lo : (-1 : ℝ) < n := by rw [← e]; linarith [h1.1, hu.2]
  have hi : (n : ℝ) < 1 := by rw [← e]; linarith [h1.2, hu.1]
  have : n = 0 := by
    have a : (-1 : ℤ) < n := by exact_mod_cast lo
    have b : n < 1 := by exact_mod_cast hi
    omega
  rw [this] at e
  simpa [sub_eq_zero] using e

/-- A point off the two boundary circles lies in the column iff its translate lies in the open
strip. -/
theorem mem_column_iff {α β : ℝ} (hβ : β ≤ α + 1) {z : UnitAddCircle}
    (hα : z ≠ (α : UnitAddCircle)) (hβ' : z ≠ (β : UnitAddCircle)) :
    (∃ t ∈ Icc α β, (t : UnitAddCircle) = z) ↔ repFst (z - (α : UnitAddCircle)) ∈ Ioo 0 (β - α) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 : t ≠ α := fun h => hα (by rw [h])
    have h2 : t ≠ β := fun h => hβ' (by rw [h])
    have h1' : α < t := lt_of_le_of_ne ht.1 (Ne.symm h1)
    have h2' : t < β := lt_of_le_of_ne ht.2 h2
    rw [← AddCircle.coe_sub, repFst_eq (u := t - α) ⟨by linarith, by linarith⟩ rfl]
    exact ⟨by linarith, by linarith⟩
  · intro h
    refine ⟨repFst (z - (α : UnitAddCircle)) + α, ⟨by linarith [h.1], by linarith [h.2]⟩, ?_⟩
    rw [AddCircle.coe_add, coe_repFst, sub_add_cancel]


theorem volume_real_fst_eq (c : UnitAddCircle) : volume.real {z : TwoTorus | z.1 = c} = 0 := by
  rw [Measure.real, volume_fst_eq]; rfl

/-- Every shift is realized, at cost `2 |s|`. -/
theorem realizes_shift {α β s η : ℝ} (h1 : α ≤ β) (h2 : β ≤ α + 1) (hη : 0 < η) :
    Realizes (Move.shift α β s).map η (2 * |s|) := by
  rcases h1.eq_or_lt with e | hlt
  · subst e
    have H := ((realizes_id η hη.le).congr_off {z : TwoTorus | z.1 = (α : UnitAddCircle)} (ε := 0)
      (volume_real_fst_eq _).le (g := (Move.shift α α s).map) (by
        intro z hz
        have : z ∉ column α α := by
          rintro ⟨t, ht, e⟩
          apply hz
          show z.1 = _
          rw [← e, le_antisymm ht.2 ht.1]
        simp [Move.map, this]))
    rw [add_zero] at H
    exact H.mono le_rfl (by positivity)
  · let v : Plane := AffineRect.coord.symm (α, 0)
    have pv : project v = ((α : UnitAddCircle), (0 : UnitAddCircle)) := by
      change (((α : ℝ) : UnitAddCircle), (((0 : ℝ)) : UnitAddCircle)) = _
      rw [AddCircle.coe_zero]
    have H := (realizes_strip (w := β - α) (s := s) (by linarith) (by linarith) hη).conj v
    have H' := H.congr_off ({z : TwoTorus | z.1 = (α : UnitAddCircle)} ∪
      {z : TwoTorus | z.1 = (β : UnitAddCircle)}) (ε := 0)
      ((measureReal_union_le _ _).trans (by rw [volume_real_fst_eq, volume_real_fst_eq]; simp))
      (g := (Move.shift α β s).map) (by
        intro z hz
        have hα : z.1 ≠ (α : UnitAddCircle) := fun h => hz (Or.inl h)
        have hβ : z.1 ≠ (β : UnitAddCircle) := fun h => hz (Or.inr h)
        have key := mem_column_iff h2 hα hβ
        have hq : z - project v = (z.1 - (α : UnitAddCircle), z.2) := by
          rw [pv]; exact Prod.ext rfl (sub_zero _)
        have hz' : (Repair.representative (z - project v)).1 =
            repFst (z.1 - (α : UnitAddCircle)) := by
          rw [hq]; rfl
        have hcol : z ∈ column α β ↔ (Repair.representative (z - project v)).1 ∈ Ioo 0 (β - α) := by
          rw [hz']
          exact key
        simp only [Move.map]
        by_cases hc : z ∈ column α β
        · rw [if_pos hc]
          have := hcol.1 hc
          unfold stripMap
          rw [if_pos this, hq, pv]
          exact Prod.ext (sub_add_cancel _ _) (add_zero _)
        · rw [if_neg hc]
          have : ¬ (Repair.representative (z - project v)).1 ∈ Ioo 0 (β - α) :=
            fun h => hc (hcol.2 h)
          unfold stripMap
          rw [if_neg this]
          exact sub_add_cancel _ _)
    rw [add_zero] at H'
    exact H'

end Superexponential.SmoothMoves

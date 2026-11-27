import Bressan.TwoDirectionsAreaProfile

/-! # Measurability of the shear witness set -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Bressan.TwoDirections

/-- Starting points with witnesses of bounded radius. -/
def boundedShearWitnessSet (ms : List StepShear) (c R : ℝ) : Set Turns.TwoTorus :=
  {z | ∃ d ∈ Ioc 0 R, ∃ e ∈ Ioc 0 R,
    e ≤ c * verticalBand ms z d ∧ d ≤ c * horizontalBand ms z e}

private theorem StepProfile.measurable_value (g : StepProfile) : Measurable g.value := by
  unfold StepProfile.value
  apply Measurable.add measurable_const
  apply Finset.measurable_fun_sum
  intro p hp
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    measurable_const measurable_const

private theorem StepShear.measurable_map (s : StepShear) : Measurable s.map := by
  have h : Measurable fun x : UnitAddCircle => (AddCircle.equivIco 1 0 x : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  cases s with
  | vertical g =>
    exact measurable_fst.prodMk (measurable_snd.add (AddCircle.measurable_mk'.comp
      (g.measurable_value.comp (h.comp measurable_fst))))
  | horizontal g =>
    exact (measurable_fst.add (AddCircle.measurable_mk'.comp
      (g.measurable_value.comp (h.comp measurable_snd)))).prodMk measurable_snd

private theorem measurable_word_bands (ms : List StepShear) (d : ℝ) :
    Measurable (fun z => verticalBand ms z d) ∧ Measurable (fun z => horizontalBand ms z d) := by
  have h : Measurable fun x : UnitAddCircle => (AddCircle.equivIco 1 0 x : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  induction ms with
  | nil => exact ⟨measurable_const, measurable_const⟩
  | cons s ms ih =>
    cases s with
    | vertical g =>
      have hm := (StepShear.vertical g).measurable_map
      exact ⟨((g.measurable_bandMass d).comp (h.comp measurable_fst)).add (ih.1.comp hm),
        ih.2.comp hm⟩
    | horizontal g =>
      have hm := (StepShear.horizontal g).measurable_map
      exact ⟨ih.1.comp hm, ((g.measurable_bandMass d).comp (h.comp measurable_snd)).add
        (ih.2.comp hm)⟩

private theorem StepProfile.countable_bandMass (g : StepProfile) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ x d, g.bandMass x d ∈ S := by
  classical
  let f (n : (p : g.cuts) → ℕ) := ∑ p : g.cuts, |g.jump p| * n p
  refine ⟨Set.range f, Set.countable_range _, fun x d => ⟨fun p =>
    (Finset.Icc ⌈x - d - p.val⌉ ⌊x + d - p.val⌋).card, ?_⟩⟩
  exact Finset.sum_coe_sort g.cuts (fun p => |g.jump p| * ((Finset.Icc ⌈x - d - p⌉ ⌊x + d - p⌋).card : ℝ))

private theorem countable_word_bands (ms : List StepShear) :
    ∃ S T : Set ℝ, S.Countable ∧ T.Countable ∧
      ∀ z r, verticalBand ms z r ∈ S ∧ horizontalBand ms z r ∈ T := by
  induction ms with
  | nil => exact ⟨{0}, {0}, countable_singleton 0, countable_singleton 0, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons s ms ih =>
    obtain ⟨S,T,hS,hT,hST⟩ := ih
    cases s with
    | vertical g =>
      obtain ⟨A,hA,ha⟩ := g.countable_bandMass
      refine ⟨Set.image2 (·+·) A S, T, hA.image2 hS _, hT, fun z r => ?_⟩
      exact ⟨Set.mem_image2_of_mem (ha _ _) (hST _ _).1, (hST _ _).2⟩
    | horizontal g =>
      obtain ⟨A,hA,ha⟩ := g.countable_bandMass
      refine ⟨S, Set.image2 (·+·) A T, hS, hA.image2 hT _, fun z r => ?_⟩
      exact ⟨(hST _ _).1, Set.mem_image2_of_mem (ha _ _) (hST _ _).2⟩

private theorem StepProfile.monotone_bandMass (g : StepProfile) (x : ℝ) : Monotone (g.bandMass x) := by
  intro a b hab
  refine Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (Finset.Icc_subset_Icc (Int.ceil_mono (by linarith))
    (Int.floor_mono (by linarith)))

private theorem monotone_word_bands (ms : List StepShear) (z : Turns.TwoTorus) :
    Monotone (verticalBand ms z) ∧ Monotone (horizontalBand ms z) := by
  induction ms generalizing z with
  | nil => exact ⟨monotone_const, monotone_const⟩
  | cons s ms ih =>
    cases s with
    | vertical g =>
      exact ⟨(g.monotone_bandMass _).add (ih _).1, (ih _).2⟩
    | horizontal g =>
      exact ⟨(ih _).1, (g.monotone_bandMass _).add (ih _).2⟩

/-- For bounded radii each band mass takes values in a finite set. Enlarging a witness to
the next value of the opposite band mass reduces (4) to finitely many Borel tests. -/
theorem measurableSet_boundedShearWitnessSet (ms : List StepShear) {c R : ℝ} (hc : 0 < c) :
    MeasurableSet (boundedShearWitnessSet ms c R) := by
  obtain ⟨S,T,hS,hT,hST⟩ := countable_word_bands ms
  let len (s : ℝ) := min R (c*s)
  let A (s t : ℝ) : Set Turns.TwoTorus := {z | len t ∈ Ioc 0 R ∧ len s ∈ Ioc 0 R ∧
    len s ≤ c * verticalBand ms z (len t) ∧ len t ≤ c * horizontalBand ms z (len s)}
  have eq : boundedShearWitnessSet ms c R = ⋃ s ∈ S, ⋃ t ∈ T, A s t := by
    ext z
    constructor
    · rintro ⟨d, hd, e, he, h₁, h₂⟩
      let t := horizontalBand ms z e
      let s := verticalBand ms z (len t)
      have hd' : d ≤ len t := le_min hd.2 h₂
      have he' : e ≤ len s := le_min he.2
        (h₁.trans (mul_le_mul_of_nonneg_left ((monotone_word_bands _ _).1 hd') hc.le))
      apply mem_iUnion₂.mpr ⟨s,(hST _ _).1,?_⟩
      apply mem_iUnion₂.mpr ⟨t,(hST _ _).2,?_⟩
      exact ⟨⟨hd.1.trans_le hd',min_le_left ..⟩,⟨he.1.trans_le he',min_le_left ..⟩,
        min_le_right ..,(min_le_right ..).trans (mul_le_mul_of_nonneg_left
          ((monotone_word_bands _ _).2 he') hc.le)⟩
    · intro hz
      obtain ⟨s, hs, t, ht, hd, he, h₁, h₂⟩ := by
        simpa only [mem_iUnion, exists_prop] using hz
      exact ⟨_,hd,_,he,h₁,h₂⟩
  rw [eq]
  apply MeasurableSet.biUnion hS
  intro s hs
  apply MeasurableSet.biUnion hT
  intro t ht
  by_cases hd : len t ∈ Ioc 0 R
  · by_cases he : len s ∈ Ioc 0 R
    · simp only [A, hd, he, true_and]
      change MeasurableSet ({z | len s ≤ c * verticalBand ms z (len t)} ∩
        {z | len t ≤ c * horizontalBand ms z (len s)})
      apply MeasurableSet.inter
      · exact measurableSet_le measurable_const (measurable_const.mul (measurable_word_bands _ _).1)
      · exact measurableSet_le measurable_const (measurable_const.mul (measurable_word_bands _ _).2)
    · simp only [A, he, false_and, and_false, Set.setOf_false, MeasurableSet.empty]
  · simp only [A, hd, false_and, Set.setOf_false, MeasurableSet.empty]

end Bressan.TwoDirections

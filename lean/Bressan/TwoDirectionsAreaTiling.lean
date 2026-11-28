import Bressan.TwoDirectionsAreaFactor

/-! # Periodic tiling for a set on the torus -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Bressan.TwoDirections

private theorem eq_of_mem_unit_cells {n : ℕ} {i j : Fin n} {x : ℝ}
    (hi : x ∈ Ioc (i:ℝ) (i+1)) (hj : x ∈ Ioc (j:ℝ) (j+1)) : i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have h' : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    linarith [hi.2,hj.1]
  · exact h
  · have h' : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
    linarith [hj.2,hi.1]

/-- A unit-periodic set has $n^2$ times its fundamental area in a square with integer side $n$. -/
theorem periodic_area_le {T : Set Turns.TwoTorus} (hT : MeasurableSet T) (n : ℕ)
    (S : Set (ℝ × ℝ)) (hsub : ∀ z ∈ Icc (0:ℝ) n ×ˢ Icc (0:ℝ) n,
      StepShear.project z ∈ T → z ∈ S) :
    (n : ℝ≥0∞)^2 * volume T ≤ volume S := by
  let cell (i : Fin n) := Ioc (i:ℝ) (i+1)
  let C (ij : Fin n × Fin n) := StepShear.project ⁻¹' T ∩ cell ij.1 ×ˢ cell ij.2
  have hp : Measurable StepShear.project := AddCircle.measurable_mk'.prodMap AddCircle.measurable_mk'
  have hC (i : Fin n × Fin n) : MeasurableSet (C i) :=
    (hp hT).inter (measurableSet_Ioc.prod measurableSet_Ioc)
  have harea (i : Fin n × Fin n) : volume (C i) = volume T := by
    have hm := (UnitAddCircle.measurePreserving_mk (i.1:ℝ)).prod
      (UnitAddCircle.measurePreserving_mk (i.2:ℝ))
    change volume (StepShear.project ⁻¹' T ∩ _) = _
    rw [← Measure.restrict_apply (hp hT), Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hm.measure_preimage hT.nullMeasurableSet
  have disj : (univ : Set (Fin n × Fin n)).PairwiseDisjoint C := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact hij (Prod.ext (eq_of_mem_unit_cells hi.2.1 hj.2.1) (eq_of_mem_unit_cells hi.2.2 hj.2.2))
  have mem_unit (i : Fin n) {x} (hx : x ∈ cell i) : x ∈ Icc (0:ℝ) n := by
    have hi : (i:ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨(Nat.cast_nonneg _).trans hx.1.le, hx.2.trans hi⟩
  have sub : (⋃ i : Fin n × Fin n, C i) ⊆ S := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact hsub z ⟨mem_unit _ hi.2.1,mem_unit _ hi.2.2⟩ hi.1
  calc
    (n:ℝ≥0∞)^2 * volume T = ∑ i : Fin n × Fin n, volume (C i) := by simp [harea, sq]
    _ = volume (⋃ i : Fin n × Fin n, C i) := by
      have hm := measure_biUnion_finset (μ := (volume : Measure (ℝ × ℝ))) (s := Finset.univ)
        (f := C) (by simpa only [Finset.coe_univ] using disj) (fun i _ => hC i)
      simpa using hm.symm
    _ ≤ _ := measure_mono sub

end Bressan.TwoDirections

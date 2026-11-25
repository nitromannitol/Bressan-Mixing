import Bressan.PairsObserved
import Bressan.PairsIdentification

/-! Zero-area seams for both endpoints of the domino. We take a countable
union over all sampled column prefixes and all integer grid lines. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule
variable (P : ℝ) [Fact (0 < P)]

def cylinderMate (p : ℝ × AddCircle P) : ℝ × AddCircle P := (p.1+1,p.2)

theorem cylinderMate_preserving : MeasurePreserving (cylinderMate P) volume volume :=
  (measurePreserving_add_right (volume : Measure ℝ) 1).prod (MeasurePreserving.id _)

def inspectedSeams {B : ℤ} (bp : 0 < B) (top : ℕ) : Set (ℝ × AddCircle P) :=
  ⋃ i : ℕ, ⋃ c : ℕ, ⋃ k : ℤ, ⋃ l : ℤ,
    {a | (inspectedPrefix P bp top i c a).1 = k ∨ (inspectedPrefix P bp top i c a).2 = l}

theorem inspectedSeams_null {B : ℤ} (bp : 0 < B) (top : ℕ)
    (μ : Measure (ℝ × AddCircle P)) (hμ : μ ≤ volume) :
    μ (inspectedSeams P bp top) = 0 := by
  apply measure_iUnion_null
  intro i
  apply measure_iUnion_null
  intro c
  apply measure_iUnion_null
  intro k
  apply measure_iUnion_null
  intro l
  exact boundary_lines_null μ _ (((liftCyl_preserving P).measurable.comp
    (actual_word_preserving P bp _ _ _ _).measurable).aemeasurable)
    (prefix_plane_marginal P bp _ _ _ _ μ hμ) k l

theorem measurable_inspectedSeams {B : ℤ} (bp : 0 < B) (top : ℕ) :
    MeasurableSet (inspectedSeams P bp top) := by
  unfold inspectedSeams
  apply MeasurableSet.iUnion; intro i
  apply MeasurableSet.iUnion; intro c
  apply MeasurableSet.iUnion; intro k
  apply MeasurableSet.iUnion; intro l
  have hm : Measurable (inspectedPrefix P bp top i c) := (liftCyl_preserving P).measurable.comp
    (actual_word_preserving P bp _ _ _ _).measurable
  exact ((measurableSet_singleton (k:ℝ)).preimage hm.fst).union
    ((measurableSet_singleton (l:ℝ)).preimage hm.snd)

theorem domino_seams_null {B : ℤ} (bp : 0 < B) (top : ℕ)
    (μ : Measure (ℝ × AddCircle P)) (hμ : μ ≤ volume) :
    μ (inspectedSeams P bp top ∪ cylinderMate P ⁻¹' inspectedSeams P bp top) = 0 := by
  have mate := cylinderMate_preserving P
  have dom : μ.map (cylinderMate P) ≤ volume := by
    exact (Measure.map_mono hμ mate.measurable).trans_eq mate.map_eq
  have h₁ := inspectedSeams_null P bp top μ hμ
  have h₂ := inspectedSeams_null P bp top _ dom
  rw [Measure.map_apply mate.measurable (measurable_inspectedSeams P bp top)] at h₂
  exact measure_union_null h₁ h₂

theorem inspected_regular {B : ℤ} (bp : 0 < B) (top : ℕ) {a : ℝ × AddCircle P}
    (ha : a ∉ inspectedSeams P bp top) (i c : ℕ) (k : ℤ) :
    (inspectedPrefix P bp top i c a).1 ≠ k ∧ (inspectedPrefix P bp top i c a).2 ≠ k := by
  have h : ¬ ((inspectedPrefix P bp top i c a).1 = k ∨ (inspectedPrefix P bp top i c a).2 = k) := by
    intro v
    exact ha (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨c,mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨k,v⟩⟩⟩⟩)
  exact not_or.mp h

/-- If one representative misses all integer levels, so does every lift on
a circle of integer period. -/
theorem all_lifts_nonintegral {period : ℤ} {z y : ℝ}
    (h : (z:AddCircle (period:ℝ)) = (y:AddCircle (period:ℝ))) (hy : ∀ k : ℤ, y ≠ k) :
    ∀ k : ℤ, z ≠ k := by
  obtain ⟨m,eq⟩ := circle_lifts_differ h
  intro k bad
  apply hy (k-m*period)
  push_cast
  linarith

/-- At an integer radius the rotation row boundaries and midlines are
integer coordinate lines. -/
theorem nonintegral_avoids_halfrows (R : ℤ) (hr : 0 < R) {y : ℝ}
    (reg : ∀ k : ℤ, y ≠ k) :
    Int.fract (y/(4*(R:ℝ))) ≠ 0 ∧ Int.fract (y/(4*(R:ℝ))) ≠ 1/2 := by
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  let u := y/(4*(R:ℝ))
  have h := Int.fract_add_floor u
  have eq : y = (4*(R:ℝ))*u := by dsimp [u]; field_simp
  constructor
  · intro h₀
    change Int.fract u = 0 at h₀
    apply reg (4*R*⌊u⌋)
    rw [h₀,zero_add] at h
    push_cast; rw [h]; exact eq
  · intro h₁
    change Int.fract u = 1/2 at h₁
    apply reg (4*R*⌊u⌋+2*R)
    rw [h₁] at h
    push_cast; calc
      y = 4*(R:ℝ)*u := eq
      _ = 4*(R:ℝ)*(1/2+(⌊u⌋:ℝ)) := by exact congrArg (fun t : ℝ => 4*(R:ℝ)*t) h.symm
      _ = _ := by ring

end Bressan.Pairs

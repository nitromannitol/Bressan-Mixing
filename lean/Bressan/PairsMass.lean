import Bressan.PairsActual

/-! Quantitative opposite-color matching for the full original guarded
endpoint, including the unused end strip. Mass is measured on the physical
cylinder before division by its fundamental area P². -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule
variable (P : ℝ) [hP : Fact (0 < P)]

def leftLeaves : Set (ℝ × AddCircle P) :=
  {a | a.1 < P ∧ ∃ k : ℤ, 0 ≤ k ∧ a.1 ∈ Ico ((2*k:ℤ):ℝ) ((2*k+1:ℤ):ℝ)}

def failedLeaves {B : ℤ} (bp : 0 < B) (top : ℕ) : Set (ℝ × AddCircle P) :=
  {a | a ∈ leftLeaves P ∧ (guardedBlue P bp top a ↔ guardedBlue P bp top (cylinderMate P a))}

def missingLeaves {B : ℤ} (top : ℕ) : Set (ℝ × AddCircle P) :=
  {a | a ∈ leftLeaves P ∧ (stop B top:ℝ) ≤ a.1}

theorem missingLeaves_bound {B : ℤ} (bp : 0 < B) (top : ℕ) (fit : P=(period B top:ℝ)) :
    volume (missingLeaves P (B:=B) top) ≤ ENNReal.ofReal (2*(P*P)/(B:ℝ)) := by
  classical
  let r := radius B top
  let first : ℤ := (2*B-8)*r
  let count : ℕ := (8*r).toNat
  have hr : 0 < r := radius_pos bp _
  have count_cast : (count:ℤ) = 8*r := Int.toNat_of_nonneg (by omega)
  have hs : stop B top = 2*first := by unfold stop period first r; ring
  have per : period B top = 2*(first+8*r) := by unfold period first r; ring
  let site (j : ℕ) : Set (ℝ × AddCircle P) :=
    Ico ((stop B top:ℝ)+2*j) ((stop B top:ℝ)+2*j+1) ×ˢ univ
  have cover : missingLeaves P (B:=B) top ⊆ ⋃ j ∈ Finset.range count, site j := by
    rintro a ⟨⟨ax,k,hk,lo,hi⟩,cut⟩
    have lo' : (2*first : ℤ) < 2*k+1 := by exact_mod_cast (show ((2*first:ℤ):ℝ) < ((2*k+1:ℤ):ℝ) by rw [← hs]; exact cut.trans_lt hi)
    have hi' : 2*k < 2*(first+8*r) := by exact_mod_cast (show ((2*k:ℤ):ℝ) < ((2*(first+8*r):ℤ):ℝ) by rw [← per,← fit]; exact lo.trans_lt ax)
    let j := (k-first).toNat
    have cast_j : (j:ℤ) = k-first := Int.toNat_of_nonneg (by omega)
    have ltj : j < count := by omega
    have jreal : (j:ℝ)=(k:ℝ)-(first:ℝ) := by exact_mod_cast cast_j
    refine mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨Finset.mem_range.mpr ltj,?_,Set.mem_univ _⟩⟩
    change ((stop B top:ℝ)+2*j ≤ a.1 ∧ a.1 < (stop B top:ℝ)+2*j+1)
    rw [hs,jreal]; push_cast at *; constructor <;> linarith
  have each (j : ℕ) : volume (site j) = ENNReal.ofReal P := by
    change (volume.prod volume) (Ico _ _ ×ˢ (univ : Set (AddCircle P))) = _
    rw [Measure.prod_prod,Real.volume_Ico,AddCircle.measure_univ]
    simp
  calc
    _ ≤ _ := measure_mono cover
    _ ≤ _ := measure_biUnion_finset_le _ _
    _ = (count:ENNReal)*ENNReal.ofReal P := by simp [each,nsmul_eq_mul]
    _ = _ := by
      have count_real : (count:ℝ) = 8*(r:ℝ) := by exact_mod_cast count_cast
      rw [← show ENNReal.ofReal (count:ℝ) = (count:ENNReal) by simp,
        ← ENNReal.ofReal_mul (by positivity),count_real]
      congr 1
      apply (eq_div_iff (by exact_mod_cast bp.ne' : (B:ℝ) ≠ 0)).mpr
      have P_eq : P = 4*(B:ℝ)*(r:ℝ) := by rw [fit]; simp [period,r]
      rw [P_eq]; ring

theorem integer_vertical_lines_null : volume (⋃ k : ℤ, ({(k:ℝ)} ×ˢ (univ : Set (AddCircle P)))) = 0 := by
  apply measure_iUnion_null
  intro k
  change (volume.prod volume) _ = 0
  simp [Measure.prod_prod]

/-- The full guarded endpoint on every leaf domino. The two terms are
the union of the inspected collars and the missing strip, respectively. -/
theorem failedLeaves_bound {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B) (bp : 0 < B)
    (top : ℕ) (fit : P=(period B top:ℝ)) :
    volume (failedLeaves P bp top) ≤
      (top+2:ℕ)*(ENNReal.ofReal (P*P)*ENNReal.ofReal (8/(B:ℝ))) +
        ENNReal.ofReal (2*(P*P)/(B:ℝ)) := by
  let V := ⋃ k : ℤ, ({(k:ℝ)} ×ˢ (univ : Set (AddCircle P)))
  have cv : failedLeaves P bp top ⊆ (exceptional P bp top ∪ missingLeaves P (B:=B) top) ∪ V := by
    intro a ha
    obtain ⟨left,same⟩ := ha
    obtain ⟨xP,k,hk,lo,hi⟩ := left
    by_cases unworked : (stop B top:ℝ) ≤ a.1
    · exact Or.inl (Or.inr ⟨⟨xP,k,hk,lo,hi⟩,unworked⟩)
    by_cases wall : a.1 = ((2*k:ℤ):ℝ)
    · exact Or.inr (mem_iUnion.2 ⟨2*k,wall,Set.mem_univ _⟩)
    by_cases bad : a ∈ exceptional P bp top
    · exact Or.inl (Or.inl bad)
    exact False.elim (active_domino_opposite P hB ev bp top fit k hk a.1
      (lt_of_le_of_ne lo (fun e => wall e.symm)) hi (lt_of_not_ge unworked) a.2 bad same)
  calc
    _ ≤ _ := measure_mono cv
    _ ≤ _ := measure_union_le _ _
    _ = volume (exceptional P bp top ∪ missingLeaves P (B:=B) top) := by
      rw [show volume V = 0 from integer_vertical_lines_null P,add_zero]
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (exceptional_bound P bp top volume le_rfl) (missingLeaves_bound P bp top fit)

end Bressan.Pairs

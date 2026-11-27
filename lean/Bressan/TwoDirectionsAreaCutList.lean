import Bressan.TwoDirectionsAreaProfile

/-! # Finite lists of lifted cuts

On an interval of integer length, repeat the jump list once per period.
An initial half-plane shift supplies the constant value of the profile.
Outside the last period the resulting profile stays constant. -/

noncomputable section
open Set
open scoped Classical
namespace Bressan.TwoDirections.StepProfile

/-- All cuts in $[l,u)$ and a displacement by the base value to the left of $l$. -/
def liftedCuts (g : StepProfile) (l u : ℤ) : List (ℝ × ℝ) :=
  ((l : ℝ) - 1, g.base) :: ((Finset.Ico l u ×ˢ g.cuts).toList.map
    (fun kp : ℤ × ℝ => ((kp.1 : ℝ) + kp.2, g.jump kp.2)))

theorem liftedCuts_cost (g : StepProfile) (l u : ℤ) :
    ((g.liftedCuts l u).map fun ps => |ps.2|).sum =
      |g.base| + ((Finset.Ico l u).card : ℝ) * g.variation := by
  simp only [liftedCuts, List.map_cons, List.sum_cons, List.map_map, Finset.sum_map_toList]
  rw [Finset.sum_product]
  simp [variation]

/-- The displacement computed by the lifted cuts is the periodic profile on $[l,u)$. -/
theorem liftedCuts_value (g : StepProfile) {l u : ℤ} {x : ℝ} (hx : x ∈ Ico (l : ℝ) (u : ℝ)) :
    ((g.liftedCuts l u).map fun ps => if ps.1 ≤ x then ps.2 else 0).sum = g.value x := by
  simp only [liftedCuts, List.map_cons, List.sum_cons, List.map_map, Finset.sum_map_toList]
  rw [if_pos (show (l:ℝ)-1 ≤ x by linarith [hx.1]), Finset.sum_product, value]
  congr 1
  have hfloorL : l ≤ ⌊x⌋ := Int.le_floor.mpr hx.1
  have hfloorU : ⌊x⌋ < u := Int.floor_lt.mpr hx.2
  rw [Finset.sum_eq_single_of_mem ⌊x⌋ (Finset.mem_Ico.mpr ⟨hfloorL,hfloorU⟩)]
  · apply Finset.sum_congr rfl
    intro p _
    simp only [Function.comp_apply, Int.fract]
    congr 1
    exact propext (by constructor <;> intro h <;> linarith)
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hi | hi
    · have hi' : (i : ℝ) + 1 ≤ ⌊x⌋ := by exact_mod_cast (show i+1 ≤ ⌊x⌋ by omega)
      calc
        _ = ∑ p ∈ g.cuts, g.jump p := Finset.sum_congr rfl (fun p hp => if_pos
          (by linarith [Int.floor_le x, (g.cuts_mem p hp).2] : (i:ℝ) + p ≤ x))
        _ = 0 := g.sum_jump
    · have hi' : (⌊x⌋ : ℝ) + 1 ≤ i := by exact_mod_cast (show ⌊x⌋+1 ≤ i by omega)
      exact Finset.sum_eq_zero fun p hp => if_neg
        (by linarith [Int.lt_floor_add_one x, (g.cuts_mem p hp).1] : ¬ (i:ℝ)+p ≤ x)

/-- Every lifted jump in a closed band contained in $[l,u)$ occurs in the finite cut list. -/
theorem bandMass_le_liftedCuts (g : StepProfile) {l u : ℤ} {x r : ℝ}
    (hl : (l : ℝ) ≤ x-r) (hu : x+r < (u : ℝ)) :
    g.bandMass x r ≤ ((g.liftedCuts l u).map fun ps =>
      if |x-ps.1| ≤ r then |ps.2| else 0).sum := by
  simp only [liftedCuts, List.map_cons, List.sum_cons, List.map_map, Finset.sum_map_toList,
    Function.comp_apply]
  rw [Finset.sum_product, Finset.sum_comm, bandMass]
  apply le_trans _ (le_add_of_nonneg_left (ite_nonneg (abs_nonneg _) le_rfl))
  apply Finset.sum_le_sum
  intro p hp
  let s := Finset.Icc ⌈x-r-p⌉ ⌊x+r-p⌋
  have hsub : s ⊆ Finset.Ico l u := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
    have h₁' := Int.ceil_le.mp h₁
    have h₂' := Int.le_floor.mp h₂
    apply Finset.mem_Ico.mpr
    constructor
    · by_contra! hc
      have : (k:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast (show k+1 ≤ l by omega)
      linarith [(g.cuts_mem p hp).2]
    · exact_mod_cast (show (k:ℝ) < (u:ℝ) by linarith [(g.cuts_mem p hp).1])
  calc |g.jump p| * (s.card : ℝ) = ∑ _k ∈ s, |g.jump p| := by simp [mul_comm]
    _ = ∑ k ∈ s, (if |x-((k:ℝ)+p)| ≤ r then |g.jump p| else 0) := by
      refine Finset.sum_congr rfl fun k hk => (if_pos ?_).symm
      have h₁ := Int.ceil_le.mp (Finset.mem_Icc.mp hk).1
      have h₂ := Int.le_floor.mp (Finset.mem_Icc.mp hk).2
      rw [abs_le]
      constructor <;> linarith
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => ite_nonneg (abs_nonneg _) le_rfl)

theorem bandMass_add_int (g : StepProfile) (x r : ℝ) (t : ℤ) :
    g.bandMass (x+t) r = g.bandMass x r := by
  unfold bandMass
  apply Finset.sum_congr rfl
  intro p _
  rw [show x+t-r-p = (x-r-p)+t by ring, show x+t+r-p = (x+r-p)+t by ring,
    Int.floor_add_intCast, Int.ceil_add_intCast]
  rw [Int.card_Icc, Int.card_Icc]
  congr 3
  omega

end Bressan.TwoDirections.StepProfile

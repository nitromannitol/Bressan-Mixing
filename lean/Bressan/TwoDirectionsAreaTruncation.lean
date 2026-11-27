import Bressan.TwoDirectionsAreaTiling
import Bressan.TwoDirectionsAreaMeasurable

/-! # From half-plane shifts to periodic profiles

A margin larger than the total possible displacement and the band radius
keeps every transverse test in the retained periods. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace Bressan.TwoDirections
namespace StepShear

private def displacementBound : StepShear → ℝ
  | .vertical f | .horizontal f => |f.base| + f.variation

private def wordBound (ms : List StepShear) := (ms.map displacementBound).sum

private theorem bound_nonneg (s : StepShear) : 0 ≤ s.displacementBound := by
  cases s <;> exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem wordBound_nonneg (ms : List StepShear) : 0 ≤ wordBound ms := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
  exact bound_nonneg s

private theorem abs_value_le (f : StepProfile) (x : ℝ) : |f.value x| ≤ |f.base| + f.variation := by
  apply (abs_add_le ..).trans
  apply add_le_add le_rfl
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro p _
  split_ifs
  · exact le_rfl
  · simp

private theorem lift_displacement (s : StepShear) (z : ℝ × ℝ) :
    |(s.liftMap z).1-z.1| ≤ s.displacementBound ∧ |(s.liftMap z).2-z.2| ≤ s.displacementBound := by
  cases s with
  | vertical f =>
    simpa [liftMap, displacementBound] using
      (And.intro (bound_nonneg (.vertical f)) (abs_value_le f z.1))
  | horizontal f =>
    simpa [liftMap, displacementBound] using
      (And.intro (abs_value_le f z.2) (bound_nonneg (.horizontal f)))

private def factorWord (ms : List StepShear) (l u : ℤ) : PlaneWord := ms.flatMap (factor l u)

private theorem word_costs (ms : List StepShear) (l u : ℤ) :
    (factorWord ms l u).verticalMass ≤ ((Finset.Ico l u).card : ℝ) * verticalVariation ms +
      (ms.map baseCost).sum ∧
    (factorWord ms l u).horizontalMass ≤ ((Finset.Ico l u).card : ℝ) * horizontalVariation ms +
      (ms.map baseCost).sum := by
  induction ms with
  | nil =>
    change PlaneWord.verticalMass [] ≤ _ ∧ PlaneWord.horizontalMass [] ≤ _
    simp [PlaneWord.verticalMass, PlaneWord.horizontalMass, verticalVariation, horizontalVariation]
  | cons s ms ih =>
    obtain ⟨h₁,h₂⟩ := s.factor_costs l u
    change (s.factor l u ++ factorWord ms l u : PlaneWord).verticalMass ≤ _ ∧
      (s.factor l u ++ factorWord ms l u : PlaneWord).horizontalMass ≤ _
    rw [PlaneWord.verticalMass_append, PlaneWord.horizontalMass_append]
    cases s <;>
      simp only [verticalVariation, horizontalVariation, add_zero, mul_zero, zero_add, mul_add,
        List.map_cons, List.sum_cons] at * <;>
      constructor <;> linarith [ih.1, ih.2]

private theorem bands_of_factorWord (ms : List StepShear) {l u : ℤ} {z : ℝ × ℝ}
    {R d e : ℝ} (hR : 0 ≤ R) (hd : d ≤ R) (he : e ≤ R)
    (hx : (l:ℝ) + R + wordBound ms ≤ z.1 ∧ z.1 + R + wordBound ms < u)
    (hy : (l:ℝ) + R + wordBound ms ≤ z.2 ∧ z.2 + R + wordBound ms < u) :
    verticalBand ms (project z) d ≤ (factorWord ms l u).vertBand z d ∧
    horizontalBand ms (project z) e ≤ (factorWord ms l u).horizBand z e := by
  induction ms generalizing z with
  | nil =>
    change 0 ≤ PlaneWord.vertBand [] z d ∧ 0 ≤ PlaneWord.horizBand [] z e
    simp [PlaneWord.vertBand, PlaneWord.horizBand]
  | cons s ms ih =>
    have bw : wordBound (s::ms) = s.displacementBound + wordBound ms := rfl
    rw [bw] at hx hy
    have hn := wordBound_nonneg ms
    have hs := bound_nonneg s
    obtain ⟨hw, h₁, h₂⟩ := s.factor_agrees (l := l) (u := u) (z := z)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ hR hd he
    obtain ⟨dx,dy⟩ := lift_displacement s z
    obtain ⟨dx₁,dx₂⟩ := abs_le.mp dx
    obtain ⟨dy₁,dy₂⟩ := abs_le.mp dy
    obtain ⟨t₁,t₂⟩ := ih (z := s.liftMap z) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    change _ ≤ PlaneWord.vertBand (s.factor l u ++ factorWord ms l u) z d ∧
      _ ≤ PlaneWord.horizBand (s.factor l u ++ factorWord ms l u) z e
    rw [PlaneWord.vertBand_append, PlaneWord.horizBand_append, hw]
    have p₁ := add_le_add h₁ t₁
    have p₂ := add_le_add h₂ t₂
    rw [project_lift] at p₁ p₂
    cases s <;> simpa only [verticalBand, horizontalBand, add_zero, zero_add] using And.intro p₁ p₂

/-- Repeating each finite jump list over a square and its margin gives a planar
word with the required variation bounds. -/
theorem exists_factorWord (ms : List StepShear) {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ w : PlaneWord,
      w.verticalMass ≤ ((n : ℝ) + 2*m) * verticalVariation ms + C ∧
      w.horizontalMass ≤ ((n : ℝ) + 2*m) * horizontalVariation ms + C ∧
      (n : ℝ≥0∞)^2 * volume (boundedShearWitnessSet ms c R) ≤ volume (w.witnesses c) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (R+wordBound ms)
  have hC : 0 ≤ (ms.map baseCost).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    cases s <;> exact abs_nonneg _
  refine ⟨m,_,hC,?_⟩
  intro n _
  let l : ℤ := -(m : ℤ)
  let u : ℤ := (n : ℤ)+m
  have hne : l ≤ u := by dsimp [l,u]; omega
  have hcard : ((Finset.Ico l u).card : ℝ) = (n:ℝ)+2*m := by
    have hz := Int.card_Ico_of_le l u hne
    have hz' := congrArg (fun k : ℤ => (k : ℝ)) hz
    dsimp [u,l] at hz'
    push_cast at hz'
    linarith
  have price := word_costs ms l u
  rw [hcard] at price
  refine ⟨factorWord ms l u, price.1, price.2, periodic_area_le
    (measurableSet_boundedShearWitnessSet ms hc) n _ ?_⟩
  rintro z ⟨hx,hy⟩ ⟨d,hd,e,he,hdv,heh⟩
  have hble : (l:ℝ) = -(m:ℝ) := by simp [l]
  have hbhi : (u:ℝ) = (n:ℝ)+m := by simp [u]
  obtain ⟨b₁,b₂⟩ := bands_of_factorWord ms (l := l) (u := u) (z := z) hR.le hd.2 he.2
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact ⟨d,hd.1,e,he.1,hdv.trans (mul_le_mul_of_nonneg_left b₁ hc.le),
    heh.trans (mul_le_mul_of_nonneg_left b₂ hc.le)⟩

end StepShear
end Bressan.TwoDirections

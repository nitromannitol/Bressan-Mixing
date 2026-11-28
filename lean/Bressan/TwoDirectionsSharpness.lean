import Bressan.TwoDirectionsBasic
import Bressan.TurnsConstruction
import Bressan.TurnsGeometry
import Bressan.SmallRadii

/-! # The upper bound for each fixed mixing fraction -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Bressan.TwoDirections

private theorem compose_ofVertical (ms : List Turns.Move) (z : Turns.TwoTorus) :
    compose (ms.map Move.ofVertical) z = Turns.compose ms z := by
  induction ms generalizing z with
  | nil => rfl
  | cons m ms ih => exact ih (m.map z)

/-- The sharpness paragraph after Theorem 1 uses Proposition 2 of *Mixing by turns and
shears*. Its construction has the same cost in the two-direction class. -/
theorem construction_cost : ConstructionCost := by
  intro B J hB hdiv hJ
  obtain ⟨ms, hms, price, image⟩ := Turns.construction_cost B J hB hdiv hJ
  refine ⟨ms.map Move.ofVertical, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    exact hms a ha
  · have ht : Move.turnCost ∘ Move.ofVertical = Turns.Move.turnCost := rfl
    have hs : Move.shearCost ∘ Move.ofVertical = Turns.Move.shearCost := rfl
    simpa only [cost, turnCost, shearCost, List.map_map, ht, hs, Turns.turnCost,
      Turns.shearCost] using price
  · rw [funext (compose_ofVertical ms)]
    exact image

/-- The disk discrepancy estimate for stripes of reciprocal integer period. -/
theorem stripes_disk_discrepancy {M : ℕ} (hM : 0 < M) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (c : Turns.TwoTorus) :
    |volume.real (Turns.disk c ε ∩ Turns.stripes (1 / (M : ℝ))) / volume.real (Turns.disk c ε) -
      1 / 2| ≤ (1 / (M : ℝ)) / (2 * Real.pi * ε) := by
  let h := 1 / (M : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨p, rfl⟩ := Turns.exists_project_eq_turns c
  have measurable := Turns.measurableSet_stripes h
  have err : volume.real (Chord.quotientStripes h ∆ Turns.stripes h) ≤ 0 := by
    rw [← Turns.stripes_eq_quotientStripes hh, symmDiff_self]
    simp
  have bound := Chord.uniform_disk_density hM hε hε' _ measurable err p
  have lift := congrArg ENNReal.toReal (Repair.lift_disk_measure (Turns.stripes h) measurable p hε')
  change volume.real (Metric.ball p ε ∩ Repair.project ⁻¹' Turns.stripes h) =
    volume.real (Turns.disk (Repair.project p) ε ∩ Turns.stripes h) at lift
  have area : volume.real (Turns.disk (Repair.project p) ε) = Real.pi * ε^2 := by
    rw [measureReal_def, Turns.volume_disk _ hε.le hε', ENNReal.toReal_ofReal (by positivity)]
  rw [area]
  simpa only [lift, zero_div, add_zero] using bound

/-- The sharpness assertion following Theorem 1. -/
theorem sharpness : Sharpness := by
  intro κ _ hκ
  let gap := 1/2 - κ
  have hgap : 0 < gap := sub_pos.mpr hκ
  let threshold := max 16 ((1 / gap)^2)
  refine ⟨320, by norm_num, min (1/2) (Real.exp (-threshold)), lt_min (by norm_num)
    (Real.exp_pos _), ?_⟩
  intro ε hε
  let L := Real.log (1 / ε)
  have hε' := hε.1
  have hL : threshold ≤ L := by
    have h := Real.log_le_log hε' (hε.2.le.trans (min_le_right _ _))
    rw [Real.log_exp] at h
    dsimp [L]
    rw [one_div, Real.log_inv]
    linarith
  have h16 : 16 ≤ L := (le_max_left _ _).trans hL
  let n := SmallRadii.order L
  obtain ⟨hd, hn, upper, lower, _⟩ := SmallRadii.order_bounds (show 4 ≤ L by linarith)
  change 4 ∣ n at hd
  change 8 ≤ n at hn
  change (n : ℝ) ≤ 16 * L / Real.log L at upper
  change Real.sqrt L ≤ n at lower
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  let h := 1 / ((n ^ n : ℕ) : ℝ)
  have hsmall : h ≤ ε / n := by
    simpa only [h, Nat.cast_pow] using SmallRadii.mesh_le hε' (by change 4 ≤ L; linarith)
  obtain ⟨ms, hms, price, hcolor⟩ := construction_cost n n hn hd hn0
  refine ⟨ms, hms, ?_, ?_⟩
  · have hsame : compose ms '' Turns.stripes 1 =ᵐ[volume] Turns.stripes h :=
      measure_symmDiff_eq_zero_iff.mp hcolor
    have invle : 1 / (n : ℝ) ≤ gap := by
      have hsq : (1 / gap)^2 ≤ L := (le_max_right _ _).trans hL
      have hlow : 1 / gap ≤ Real.sqrt L := (Real.le_sqrt (by positivity) (by linarith)).2 hsq
      have hn' := (div_le_iff₀ hgap).mp (hlow.trans lower)
      exact (div_le_iff₀ hnr).mpr (by linarith)
    have bound : h / (2 * Real.pi * ε) ≤ gap := by
      apply le_trans _ invle
      apply (div_le_div_iff₀ (by positivity) hnr).mpr
      calc h * n ≤ ε := (le_div_iff₀ hnr).mp hsmall
        _ ≤ 1 * (2 * Real.pi * ε) := by nlinarith [mul_pos hε' (sub_pos.mpr Real.pi_gt_three)]
    intro c
    have hr := hε.2.le.trans (min_le_left _ _)
    have err := stripes_disk_discrepancy (pow_pos hn0 n) hε' hr c
    have discrepancy := abs_le.mp (le_trans err bound)
    have area : 0 < volume.real (Turns.disk c ε) := by
      rw [measureReal_def, Turns.volume_disk _ hε'.le hr, ENNReal.toReal_ofReal (by positivity)]
      positivity
    rw [measureReal_congr ((ae_eq_refl (Turns.disk c ε)).inter hsame)]
    have hpair : κ ≤ volume.real (Turns.disk c ε ∩ Turns.stripes h) /
        volume.real (Turns.disk c ε) ∧ volume.real (Turns.disk c ε ∩ Turns.stripes h) /
        volume.real (Turns.disk c ε) ≤ 1 - κ := by
      change -(1/2 - κ) ≤ _ ∧ _ ≤ 1/2 - κ at discrepancy
      constructor <;> dsimp [h] <;> linarith [discrepancy.1, discrepancy.2]
    exact ⟨(le_div_iff₀ area).mp hpair.1, (div_le_iff₀ area).mp hpair.2⟩
  · change cost ms ≤ 2 * (n : ℝ) + 15 * n + 3 at price
    change cost ms ≤ 320 * L / Real.log L
    calc cost ms ≤ 20 * n := by linarith
      _ ≤ 20 * (16 * L / Real.log L) := by gcongr
      _ = _ := by ring

end Bressan.TwoDirections

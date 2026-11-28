import Bressan.TwoDirectionsAreaPlane
import Bressan.TwoDirectionsAreaTruncation

/-! # The area estimate for a periodic word of shears -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace Bressan.TwoDirections

/-- Retaining the cuts in a margin about `[0,n)²` preserves every band with radius at most `R`.
One exterior jump per profile supplies its constant displacement. -/
theorem exists_truncated_plane_word (ms : List StepShear) {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ w : PlaneWord,
      w.verticalMass ≤ ((n : ℝ) + 2*m) * verticalVariation ms + C ∧
      w.horizontalMass ≤ ((n : ℝ) + 2*m) * horizontalVariation ms + C ∧
      (n : ℝ≥0∞)^2 * volume (boundedShearWitnessSet ms c R) ≤ volume (w.witnesses c) :=
  StepShear.exists_factorWord ms hc hR

private theorem verticalVariation_nonneg (ms : List StepShear) : 0 ≤ verticalVariation ms := by
  induction ms with
  | nil => rfl
  | cons s ms ih =>
    cases s with
    | vertical p => exact add_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) ih
    | horizontal => exact ih

private theorem horizontalVariation_nonneg (ms : List StepShear) : 0 ≤ horizontalVariation ms := by
  induction ms with
  | nil => rfl
  | cons s ms ih =>
    cases s with
    | vertical => exact ih
    | horizontal p => exact add_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) ih

private theorem bounded_witnesses_area (ms : List StepShear) {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    let k := 6*c
    volume.real (boundedShearWitnessSet ms c R) ≤
      (37+48*k+16*k^2) * verticalVariation ms * horizontalVariation ms := by
  dsimp only
  let K := 37+48*(6*c)+16*(6*c)^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let V := verticalVariation ms
  let H := horizontalVariation ms
  have hV : 0 ≤ V := verticalVariation_nonneg _
  have hH : 0 ≤ H := horizontalVariation_nonneg _
  obtain ⟨m,C,hC,htr⟩ := exists_truncated_plane_word ms hc hR
  let B := 2*(m:ℝ)*V+C
  let A := 2*(m:ℝ)*H+C
  have hr (j : ℕ) :
      volume.real (boundedShearWitnessSet ms c R) ≤
        K*(V+B*(1/((j:ℝ)+1)))*(H+A*(1/((j:ℝ)+1))) := by
    obtain ⟨w,hv,hh,he⟩ := htr (j+1) (by omega)
    have hv₀ : 0 ≤ w.verticalMass := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hh₀ : 0 ≤ w.horizontalMass := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hw : 0 ≤ K * w.verticalMass * w.horizontalMass := by positivity
    have hz := ENNReal.toReal_mono ENNReal.ofReal_ne_top (he.trans (w.measure_witnesses_le hc))
    change _ ≤ (ENNReal.ofReal (K * w.verticalMass * w.horizontalMass)).toReal at hz
    rw [ENNReal.toReal_ofReal hw, ENNReal.toReal_mul, ENNReal.toReal_pow] at hz
    have hy : ((j:ℝ)+1)^2 * volume.real (boundedShearWitnessSet ms c R) ≤
        K * w.verticalMass * w.horizontalMass := by
      simpa [measureReal_def, ENNReal.toReal_add] using hz
    have hcost : K*w.verticalMass*w.horizontalMass ≤
        K*(((j:ℝ)+1)*V+B)*(((j:ℝ)+1)*H+A) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left ?_ hK) ?_ hh₀
        (mul_nonneg hK (by dsimp [B]; positivity))
      · dsimp [V,B]
        push_cast at hv
        linarith
      · dsimp [H,A]
        push_cast at hh
        linarith
    have hden : 0 < (j:ℝ)+1 := by positivity
    calc volume.real (boundedShearWitnessSet ms c R) ≤
        K * (((j:ℝ)+1)*V+B) * (((j:ℝ)+1)*H+A) / ((j:ℝ)+1)^2 :=
          (le_div_iff₀ (sq_pos_of_pos hden)).mpr (by linarith only [hy.trans hcost])
      _ = _ := by field_simp
  have hq := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hvlim : Tendsto (fun j : ℕ => V+B*(1/((j:ℝ)+1))) atTop (𝓝 V) := by
    simpa using (tendsto_const_nhds (x := V)).add ((tendsto_const_nhds (x := B)).mul hq)
  have hhlim : Tendsto (fun j : ℕ => H+A*(1/((j:ℝ)+1))) atTop (𝓝 H) := by
    simpa using (tendsto_const_nhds (x := H)).add ((tendsto_const_nhds (x := A)).mul hq)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (((tendsto_const_nhds (x := K)).mul hvlim).mul hhlim) hr

private theorem witnesses_area (ms : List StepShear) {c : ℝ} (hc : 0 < c) :
    MeasurableSet (shearWitnessSet ms c) ∧ volume.real (shearWitnessSet ms c) ≤
      (37+48*(6*c)+16*(6*c)^2)*verticalVariation ms*horizontalVariation ms := by
  let S (n : ℕ) := boundedShearWitnessSet ms c ((n:ℝ)+1)
  have hm : Monotone S := by
    rintro i j hij z ⟨d,hd,e,he,hv,hh⟩
    have hij' : (i:ℝ)+1 ≤ (j:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hij 1
    exact ⟨d,⟨hd.1,hd.2.trans hij'⟩,e,⟨he.1,he.2.trans hij'⟩,hv,hh⟩
  have heq : shearWitnessSet ms c = ⋃ n, S n := by
    ext z
    constructor
    · rintro ⟨d,hd,e,he,hv,hh⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (max d e)
      apply mem_iUnion.mpr ⟨n,?_⟩
      exact ⟨d,⟨hd,by linarith [le_max_left d e]⟩,e,⟨he,by linarith [le_max_right d e]⟩,hv,hh⟩
    · intro hz
      obtain ⟨n,d,hd,e,he,hv,hh⟩ := mem_iUnion.mp hz
      exact ⟨d,hd.1,e,he.1,hv,hh⟩
  rw [heq]
  refine ⟨MeasurableSet.iUnion (fun n => measurableSet_boundedShearWitnessSet ms hc), ?_⟩
  rw [measureReal_def, hm.measure_iUnion]
  let B := (37+48*(6*c)+16*(6*c)^2)*verticalVariation ms*horizontalVariation ms
  have hB : 0 ≤ B := by dsimp [B]; positivity [verticalVariation_nonneg ms, horizontalVariation_nonneg ms]
  have hh : ⨆ n, volume (S n) ≤ ENNReal.ofReal B := iSup_le (fun n => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top volume (S n))]
    exact ENNReal.ofReal_le_ofReal (bounded_witnesses_area ms hc (by positivity : (0:ℝ) < (n:ℝ)+1)))
  simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh

/-- Lemma 3 of *Mixing by turns and shears in two directions*. -/
theorem shear_area_bound : ShearAreaBound := by
  intro ms c hc
  obtain ⟨hm, hb⟩ := witnesses_area ms hc
  refine ⟨hm,hb,?_⟩
  convert (witnesses_area ms (c := 2) (by norm_num)).2 using 1
  norm_num

end Bressan.TwoDirections

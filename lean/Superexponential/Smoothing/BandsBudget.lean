import Superexponential.Smoothing.BandsCounts
import Superexponential.Smoothing.BandsColor

/-! Adapted from `lean/Bressan/BandsBudget.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
namespace Superexponential.Smoothing.Bands

theorem width_succ (B : ℤ) (i : ℕ) : width B (i+1) = width B i*B := by
  unfold width r; rw [pow_succ]; ring

theorem sum_width (B : ℤ) (k : ℕ) :
    ((∑ i ∈ Finset.range k, width B i)*(B-1)) = width B k-8 := by
  induction k with
  | zero => simp [width,r]
  | succ k ih => rw [Finset.sum_range_succ,add_mul,ih,width_succ]; ring

/-- With the paper's pulse bound 2|s| and both edge shears at every
scale, the total direct-shear cost is bounded by 2B+3. -/
theorem shear_budget {B : ℤ} (hB : 8 ≤ B) (top : ℕ) :
    (pulseSet B top).card * (4*(B:ℝ)/(P B top:ℝ)) +
      ∑ i ∈ Finset.range (top+1), 4*(kick B i:ℝ)/(P B top:ℝ) ≤ 2*(B:ℝ)+3 := by
  have bp : 0<B := by omega
  have pp : 0 < (P B top:ℝ) := by exact_mod_cast wpos bp (top+1)
  have hc : ((pulseSet B top).card:ℝ) = (4*r B (top+1):ℤ) := by
    rw [pulse_count]; exact_mod_cast Int.toNat_of_nonneg (show 0≤4*r B (top+1) by have:=rpos bp (top+1); omega)
  have hunit : ((4*r B (top+1):ℤ):ℝ)*2 = (P B top:ℝ) := by unfold P width; push_cast; ring
  have hpulses : ((pulseSet B top).card:ℝ) * (4*(B:ℝ)/(P B top:ℝ)) = 2*(B:ℝ) := by
    rw [hc,mul_div_assoc',div_eq_iff pp.ne',←hunit]; ring
  rw [hpulses,add_le_add_iff_left]
  let W := ∑ i ∈ Finset.range (top+1), width B i
  have hW : W*(B-1)=P B top-8 := sum_width B (top+1)
  have hnon : 0≤ W := Finset.sum_nonneg (fun i _ => (wpos bp i).le)
  have hk : (∑ i ∈ Finset.range (top+1), 4*kick B i) = 2*B*W := by
    unfold W; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold kick fine width; ring
  have bound : 2*B*W ≤ 3*P B top := by
    nlinarith [mul_nonneg (by omega : 0≤B-3) hnon]
  rw [←Finset.sum_div,div_le_iff₀ pp]
  exact_mod_cast hk.trans_le bound

/-- All row turns in one column have a cost proportional to its
normalized width. This is the combinatorial factor for one turn per
opening and two exchanges per parked column. -/
theorem turn_budget {B : ℤ} (hB : 8 ≤ B) (top : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    (∑ i ∈ Finset.range (top+1),
      (((openingsAt B top i).card:ℝ)+2*((restoresAt B top i).card:ℝ)) *
        (C*(width B i:ℝ)/(P B top:ℝ))) ≤ 3*C*(top+1:ℕ) := by
  have pp : 0 < (P B top:ℝ) := by exact_mod_cast wpos (by omega : 0<B) (top+1)
  calc
    _ ≤ ∑ _i ∈ Finset.range (top+1), 3*C := by
      apply Finset.sum_le_sum
      intro i hi
      have hit : i ≤ top := by simpa using hi
      obtain ⟨ha,hb,_⟩ := event_counts hB hit
      have eq : (P B top:ℝ) = (width B i:ℝ)*(N B top i:ℝ) := by exact_mod_cast period_grid B hit
      have za : ((openingsAt B top i).card:ℝ) = (N B top i:ℝ) := by exact_mod_cast ha
      have zb : ((restoresAt B top i).card:ℝ) = (N B top i:ℝ)-2 := by exact_mod_cast hb
      have hw : 0 ≤ (width B i:ℝ) := by exact_mod_cast (wpos (by omega : 0<B) i).le
      rw [za,zb,mul_div_assoc',div_le_iff₀ pp,eq]
      nlinarith [mul_nonneg hC hw]
    _ = _ := by simp [mul_comm]

end Superexponential.Smoothing.Bands

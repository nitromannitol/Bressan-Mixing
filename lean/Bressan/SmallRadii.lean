import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Parameters for every sufficiently small radius in the parallel-band construction. -/
noncomputable section
namespace Bressan.SmallRadii

/-- A multiple of four comparable to L/log L. Taking an explicit multiple avoids
a minimum over all admissible integers. -/
def order (L : ℝ) : ℕ := 4 * (⌈L / Real.log L⌉₊ + 2)

theorem order_bounds {L : ℝ} (hL : 4 ≤ L) :
    4 ∣ order L ∧ 8 ≤ order L ∧
    (order L : ℝ) ≤ 16 * L / Real.log L ∧ Real.sqrt L ≤ order L ∧
    L ≤ ((order L : ℝ) - 1) * Real.log (order L) := by
  have pos : 0 < L := by linarith
  have logpos : 0 < Real.log L := Real.log_pos (by linarith)
  have logsmall := Real.log_le_sub_one_of_pos pos
  have q : 1 ≤ L / Real.log L := (le_div_iff₀ logpos).2 (by linarith)
  have hlo : 4 * (L / Real.log L) ≤ (order L : ℝ) := by
    unfold order; push_cast
    linarith [Nat.le_ceil (L/Real.log L)]
  have hhi : (order L : ℝ) ≤ 16 * L / Real.log L := by
    unfold order; push_cast; rw [mul_div_assoc]
    have hc := Nat.ceil_lt_add_one (div_nonneg pos.le logpos.le)
    linarith
  have hroot := Real.sq_sqrt pos.le
  have sr := Real.sqrt_pos.2 pos
  have logroot : Real.log L ≤ 2 * Real.sqrt L := by
    have hlog : Real.log L = 2*Real.log (Real.sqrt L) := by
      conv_lhs => rw [← hroot]
      rw [Real.log_pow]; norm_num
    rw [hlog]
    linarith [Real.log_le_sub_one_of_pos sr]
  have lnle : Real.sqrt L ≤ (order L : ℝ) := by
    apply le_trans _ hlo
    rw [← mul_div_assoc, le_div_iff₀ logpos]
    nlinarith [mul_le_mul_of_nonneg_left logroot sr.le]
  have logn : Real.log L / 2 ≤ Real.log (order L) := by
    have m := Real.log_le_log sr lnle
    simpa [Real.log_sqrt pos.le] using m
  have hn : 8 ≤ order L := by unfold order; omega
  have hn' : (8:ℝ) ≤ order L := by exact_mod_cast hn
  have nlog : 4*L ≤ (order L : ℝ) * Real.log L := by
    have h' : 4*L / Real.log L ≤ (order L : ℝ) := by simpa [mul_div_assoc] using hlo
    exact (div_le_iff₀ logpos).mp h'
  refine ⟨⟨_,rfl⟩,hn,hhi,lnle,?_⟩
  have prod := mul_le_mul_of_nonneg_left logn (show 0 ≤ (order L : ℝ)-1 by linarith)
  nlinarith [mul_nonneg (show 0 ≤ (order L : ℝ)-2 by linarith) logpos.le]

theorem mesh_le {ε : ℝ} (he : 0 < ε) (hL : 4 ≤ Real.log (1/ε)) :
    let n := order (Real.log (1/ε))
    1 / (n : ℝ)^n ≤ ε / n := by
  let L := Real.log (1/ε)
  let n := order L
  obtain ⟨_,hn,_,_,hz⟩ := order_bounds hL
  change 1 / (n:ℝ)^n ≤ ε / n
  have hn' : (0:ℝ) < n := by change (0:ℝ) < order (Real.log (1/ε)); exact_mod_cast (show 0 < order (Real.log (1/ε)) by omega)
  have hz' : Real.log (1/ε) ≤ (n:ℝ) * Real.log n - Real.log n := by
    change L ≤ (n:ℝ) * Real.log n - Real.log n
    change L ≤ ((n:ℝ)-1)*Real.log n at hz
    linarith
  have expbd := Real.exp_monotone hz'
  rw [Real.exp_log (by positivity),Real.exp_sub,← Real.log_pow,Real.exp_log (by positivity),
    Real.exp_log hn'] at expbd
  rw [div_le_div_iff₀ (pow_pos hn' n) hn']
  have ht := (div_le_div_iff₀ he hn').mp expbd
  nlinarith

end Bressan.SmallRadii

import TwoThirds.Statements
import Superexponential.Ambrosio.Assembly

/-!
# Theorem 1.2 from Proposition 1.3 (Appendix A, tex 452-456)

* `main_cost` is step 1, the choice of the parameters. Let `L = M^{3/2}/(1+log M)³`,
  `J = ⌈2L/log 2⌉` and `m = 2^k`. We take `m` the least power of two with `m ≥ C₁` and `m² ≥ M`;
  up to a factor this is the paper's `m ≈ J^{1/3}(1 + log J) ≈ M^{1/2}`. Then `2^{-J} ≤ ε²` and
  `C₁(m² + J(log m)³/m) ≤ C₃ M`.
* `theorem_1_2_of_realization` does steps 2 and 3. It assumes the smooth approximate realization
  of our sequences of moves (`ApproxCompose`) and an injective measure-preserving repair of their
  compositions (`InjectiveRepair`). It reuses the chord lemmas of `Superexponential.Ambrosio`
  (`volume_real_image_symmDiff_le_of_close`, `deviation_le_of_symmDiff`), which hold for any flow.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus Plane stripes project)

/-! ### Step 1: the parameters -/

set_option maxHeartbeats 400000 in
/-- Step 1 of the proof of Theorem 1.2: the choice of `J` and `m = 2^k`, and the cost bound. -/
theorem main_cost {C : ℝ} (hC : 0 < C) : ∃ C₃ > (0 : ℝ), ∀ M : ℝ, 1 ≤ M → ∃ J k : ℕ,
    C ≤ (2 : ℝ) ^ k ∧ 1 ≤ eps M ^ 2 * (2 : ℝ) ^ J ∧
      C * (((2 : ℝ) ^ k) ^ 2 + J * Real.log ((2 : ℝ) ^ k) ^ 3 / (2 : ℝ) ^ k) ≤ C₃ * M := by
  classical
  set K := 2 + |Real.log C| with hK
  have hK2 : 2 ≤ K := by linarith [abs_nonneg (Real.log C)]
  refine ⟨C * (4 * C ^ 2 + 4 + 30 * K ^ 3), by positivity, fun M hM => ?_⟩
  have hlogM := Real.log_nonneg hM
  set lam := 1 + Real.log M with hlam
  have hlam1 : 1 ≤ lam := by linarith
  set L := M ^ ((3 : ℝ) / 2) / lam ^ 3 with hL
  set s := Real.sqrt M with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hM
  have hM32 : M ^ ((3 : ℝ) / 2) = M * s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      hs, Real.sqrt_eq_rpow]
  have hL0 : 0 ≤ L := by rw [hL, hM32]; positivity
  have hLlam : L * lam ^ 3 = M * s := by rw [hL, hM32]; field_simp
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set J := ⌈2 * L / Real.log 2⌉₊ with hJ
  have hJ1 : 2 * L ≤ J * Real.log 2 := (div_le_iff₀ hl2).1 (Nat.le_ceil _)
  have hJ3 : (J : ℝ) ≤ 3 * L + 1 := by
    have h := (lt_div_iff₀ hl2).1 (show (J : ℝ) - 1 < 2 * L / Real.log 2 by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * L / Real.log 2 by positivity)])
    by_contra hcon
    have h1 : 3 * L * Real.log 2 < ((J : ℝ) - 1) * Real.log 2 :=
      mul_lt_mul_of_pos_right (by linarith) hl2
    have h2 : 3 * L * (2 / 3) ≤ 3 * L * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by linarith)
    linarith
  have hex : ∃ k : ℕ, C ≤ (2 : ℝ) ^ k ∧ M ≤ ((2 : ℝ) ^ k) ^ 2 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max C M) (by norm_num : (1 : ℝ) < 2)
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ n ≤ (2 ^ n) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (by linarith) h1
    exact ⟨n, (le_max_left _ _).trans hn.le, by linarith [le_max_right C M]⟩
  obtain ⟨hkC, hkM⟩ := Nat.find_spec hex
  refine ⟨J, Nat.find hex, hkC, ?_, ?_⟩
  · unfold eps
    rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) J), Real.log_pow, sq,
      ← Real.exp_add, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  set k := Nat.find hex with hk
  have hmin : ∀ j < k, ¬(C ≤ (2 : ℝ) ^ j ∧ M ≤ ((2 : ℝ) ^ j) ^ 2) :=
    fun j hj => Nat.find_min hex hj
  set m := (2 : ℝ) ^ k with hm
  clear_value m k J s L lam K
  have hm1 : 1 ≤ m := by rw [hm]; exact one_le_pow₀ (by norm_num)
  have hm0 : 0 < m := by linarith
  have hKl : K ≤ K * lam := le_mul_of_one_le_right (by linarith) hlam1
  have hlK : lam ≤ K * lam := le_mul_of_one_le_left (by linarith) (by linarith)
  have hbd : m ^ 2 ≤ 4 * C ^ 2 + 4 * M ∧ Real.log m ≤ K * lam := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · have h1 : m = 1 := by rw [hm, hk0, pow_zero]
      rw [h1, Real.log_one, one_pow]
      exact ⟨by linarith [sq_nonneg C], by linarith⟩
    · have hmk : m = 2 * (2 : ℝ) ^ (k - 1) := by
        rw [hm, ← pow_succ']; congr 1; omega
      have hq : (0 : ℝ) < 2 ^ (k - 1) := by positivity
      rcases not_and_or.1 (hmin (k - 1) (by omega)) with h | h
      · rw [not_le] at h
        have hm2 : m < 2 * C := by rw [hmk]; linarith
        have h4 : m ^ 2 < (2 * C) ^ 2 := pow_lt_pow_left₀ hm2 hm0.le two_ne_zero
        refine ⟨by linarith [show (2 * C) ^ 2 = 4 * C ^ 2 by ring], ?_⟩
        have := Real.log_lt_log hm0 hm2
        rw [Real.log_mul (by norm_num) hC.ne'] at this
        linarith [le_abs_self (Real.log C), Real.log_two_lt_d9]
      · rw [not_le] at h
        have hm2 : m ^ 2 < 4 * M := by
          have : m ^ 2 = 4 * ((2 : ℝ) ^ (k - 1)) ^ 2 := by rw [hmk]; ring
          linarith
        refine ⟨by linarith [sq_nonneg C], ?_⟩
        have := Real.log_lt_log (pow_pos hm0 2) hm2
        have e1 : Real.log (m ^ 2) = 2 * Real.log m := by rw [Real.log_pow]; norm_num
        have e2 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [e1, Real.log_mul (by norm_num) (show (0 : ℝ) < M by linarith).ne', e2] at this
        linarith [Real.log_two_lt_d9]
  obtain ⟨hA, hΛ⟩ := hbd
  have hΛ0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hΛ3 : Real.log m ^ 3 ≤ K ^ 3 * lam ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hΛ0 hΛ 3
  have hlam27 : lam ^ 3 ≤ 27 * M := by
    have h1 := Real.add_one_le_exp (Real.log M / 3)
    have h2 : (Real.log M / 3 + 1) ^ 3 ≤ M := by
      calc (Real.log M / 3 + 1) ^ 3 ≤ Real.exp (Real.log M / 3) ^ 3 :=
            pow_le_pow_left₀ (by linarith) h1 3
        _ = M := by
            rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (Real.log M / 3) = Real.log M by
              push_cast; ring, Real.exp_log (by linarith)]
    have h3 : lam ^ 3 ≤ (3 * (Real.log M / 3 + 1)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    linarith [show (3 * (Real.log M / 3 + 1)) ^ 3 = 27 * (Real.log M / 3 + 1) ^ 3 by ring]
  have hsm : s ≤ m := by
    rw [hs, ← Real.sqrt_sq hm0.le]; exact Real.sqrt_le_sqrt hkM
  have hK3 : 0 ≤ K ^ 3 := pow_nonneg (by linarith) 3
  have key : (J : ℝ) * Real.log m ^ 3 ≤ 30 * K ^ 3 * M * m := by
    have h1 : (J : ℝ) * Real.log m ^ 3 ≤ (3 * L + 1) * Real.log m ^ 3 :=
      mul_le_mul_of_nonneg_right hJ3 (pow_nonneg hΛ0 3)
    have h2 : L * Real.log m ^ 3 ≤ K ^ 3 * (M * s) :=
      calc L * Real.log m ^ 3 ≤ L * (K ^ 3 * lam ^ 3) := mul_le_mul_of_nonneg_left hΛ3 hL0
        _ = K ^ 3 * (L * lam ^ 3) := by ring
        _ = K ^ 3 * (M * s) := by rw [hLlam]
    have p1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsm (by linarith : (0 : ℝ) ≤ M)) hK3
    have p2 := mul_le_mul_of_nonneg_left hlam27 hK3
    have p3 : K ^ 3 * M ≤ K ^ 3 * M * m := le_mul_of_one_le_right
      (mul_nonneg hK3 (by linarith)) hm1
    linarith [hΛ3]
  have hB : (J : ℝ) * Real.log m ^ 3 / m ≤ 30 * K ^ 3 * M := by
    rw [div_le_iff₀ hm0]; linarith
  have hA' : m ^ 2 ≤ (4 * C ^ 2 + 4) * M := by
    have := mul_le_mul_of_nonneg_left hM (sq_nonneg C)
    linarith
  calc C * (m ^ 2 + J * Real.log m ^ 3 / m) ≤ C * ((4 * C ^ 2 + 4) * M + 30 * K ^ 3 * M) :=
        mul_le_mul_of_nonneg_left (add_le_add hA' hB) hC.le
    _ = C * (4 * C ^ 2 + 4 + 30 * K ^ 3) * M := by ring

/-! ### Steps 2 and 3, from the missing realization -/

/-- **Missing (steps 2-3).** Every sequence of valid moves is realized approximately by a smooth
incompressible flow, at cost at most `C` times its total cost: the paper's mollification of the
fields of Lemma A.1 and Ambrosio's stability, in `Superexponential`'s form `ApproxRealizes`. -/
def ApproxCompose : Prop :=
  ∃ C > (0 : ℝ), ∀ ms : List Move, (∀ μ ∈ ms, μ.Valid) → ∀ ρ > (0 : ℝ),
    Superexponential.Ambrosio.ApproxRealizes (compose ms) ρ ρ (C * totalCost ms)

/-- **Missing.** The composition of valid moves agrees almost everywhere with an injective
measure-preserving map, which carries `A` to the same set up to a null set. (The slide is not
injective on its ridge, so the composition itself need not be injective.) -/
def InjectiveRepair : Prop :=
  ∀ ms : List Move, (∀ μ ∈ ms, μ.Valid) → ∃ Ψ : TwoTorus → TwoTorus,
    MeasurePreserving Ψ volume volume ∧ Function.Injective Ψ ∧
      volume {z | Ψ z ≠ compose ms z} = 0 ∧
      volume ((Ψ '' stripes 1) ∆ (compose ms '' stripes 1)) = 0

/-- Theorem 1.2 from Proposition 1.3, step 1 (`main_cost`), and the two missing statements. -/
theorem theorem_1_2_of_realization (hP : proposition_1_3_statement) (hR : ApproxCompose)
    (hI : InjectiveRepair) : theorem_1_2_statement := by
  obtain ⟨C₁, hC₁, disc⟩ := hP
  obtain ⟨C₂, hC₂, real⟩ := hR
  obtain ⟨C₃, hC₃, hcost⟩ := main_cost hC₁
  refine ⟨C₂ * C₃, by positivity, fun M hM => ?_⟩
  obtain ⟨J, k, hk, hJ, hc⟩ := hcost M hM
  obtain ⟨ms, valid, msCost, N, hN, null⟩ := disc J k hk
  set ε := eps M with hε
  have εpos : 0 < ε := Real.exp_pos _
  have εle : ε ≤ 1 := by
    rw [hε, eps, Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg (Real.rpow_nonneg (by linarith) _)
      (pow_nonneg (by linarith [Real.log_nonneg hM]) _)
  have Npos' : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have Npos : 0 < N := by exact_mod_cast Npos'
  set η := ε ^ 3 / 16 with hη
  set ρ := η / (1 + 4 * N) with hρ
  have ρpos : 0 < ρ := by positivity
  obtain ⟨X, Φ, hΦ, comm, close, costX⟩ := real ms valid ρ ρpos
  obtain ⟨Ψ, hΨ, hinj, hae, hnullΨ⟩ := hI ms valid
  have close' : volume {z | ρ ≤ dist (Φ z) (Ψ z)} ≤ ENNReal.ofReal ρ := by
    refine (measure_mono (t := {z | ρ ≤ dist (Φ z) (compose ms z)} ∪
      {z | Ψ z ≠ compose ms z}) ?_).trans ((measure_union_le _ _).trans ?_)
    · intro z hz
      by_cases h : Ψ z = compose ms z
      · left; show ρ ≤ _; rw [← h]; exact hz
      · exact Or.inr h
    · rw [hae, add_zero]; exact close
  have hnull' : volume ((Ψ '' stripes 1) ∆ stripes (1 / (N : ℝ))) = 0 :=
    measure_mono_null (symmDiff_triangle _ _ _) (measure_union_null hnullΨ null)
  have herr := Superexponential.Ambrosio.volume_real_image_symmDiff_le_of_close Φ Ψ hΦ hΨ hinj
    hnull' Npos ρpos.le close'
  have herr' : ρ + 4 * N * ρ = η := by rw [hρ]; field_simp
  rw [herr'] at herr
  refine ⟨X, X.divergence_free, ?_, fun p => ?_⟩
  · calc Superexponential.cost X ≤ C₂ * totalCost ms := costX
      _ ≤ C₂ * (C₃ * M) := mul_le_mul_of_nonneg_left (msCost.trans hc) hC₂.le
      _ = C₂ * C₃ * M := by ring
  · refine (Superexponential.Ambrosio.deviation_le_of_symmDiff X Φ comm herr Npos εpos εle
      p).trans ?_
    have mesh : 1 / (N : ℝ) ≤ ε ^ 2 := by
      rw [div_le_iff₀ Npos']
      nlinarith [mul_le_mul_of_nonneg_left hN (sq_nonneg ε)]
    have hπ : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have t₁ : 1 / (2 * Real.pi * ε * N) ≤ ε / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ Npos'] at mesh
      nlinarith [Real.pi_pos]
    have t₂ : 8 * η / (Real.pi * ε ^ 2) = ε / (2 * Real.pi) := by
      rw [hη]
      field_simp
      ring
    have t₃ : ε / (2 * Real.pi) + ε / (2 * Real.pi) ≤ ε := by
      rw [← add_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

end TwoThirds

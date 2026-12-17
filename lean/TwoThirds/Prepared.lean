import TwoThirds.Edge5
import TwoThirds.Lemma22
import TwoThirds.Refine
import TwoThirds.Sec4_Input

/-!
# The prepared-column prelude of Section 3.3

The input to the child is determined before choosing any recursive sequence.
This exposes its single segment, exact width, and agreement at call time.
-/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus stripes column)

set_option exponentiation.threshold 512 in
/-- The nonrecursive moves of a finish on an integral number of prepared strips. -/
theorem prepared_prelude :
    ∃ C > (0 : ℝ), ∀ (k J t : ℕ) (x : ℝ) (n : ℕ), 2 ≤ k → 1 ≤ n → 0 ≤ x →
      x + Par.e k t * n ≤ 1 →
    ∃ (ms : List Move) (nc : ℕ), (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ C * (Par.Lambda k : ℝ) * (Par.e k t * n) ∧
      (∀ z, z ∉ column x (x + Par.e k t * n) → compose ms z = z) ∧
      IsInput k (t + Par.Q k) [bareSegment x nc] ∧
      activeWidth k (t + Par.Q k) [bareSegment x nc] = Par.e k t * n ∧
      (Sec4_Mul (Par.rho k (t + Par.Q k)) x →
        Sec4_Aligned k (t + Par.Q k) [bareSegment x nc]) ∧
      ∀ Y : Set TwoTorus, AgreeOn Y (stripes (Par.e k t)) (column x (x + Par.e k t * n)) →
        Agrees k J (t + Par.Q k) [bareSegment x nc] (compose ms '' Y) := by
  obtain ⟨C, hC, pre⟩ := prep_spec lemma_2_3 lemma_2_2_a
  refine ⟨156 + C, by linarith, fun k J t x n hk hn hx hxB => ?_⟩
  let r := Par.rho k (t + Par.Q k)
  let N : ℕ := 2 ^ (t + 2 * k + 7 * (24 + k))
  let d := 311 + 13 * k
  let m : ℕ := n * 2 ^ d
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hm : 1 ≤ m := Nat.mul_le_mul hn Nat.one_le_two_pow
  have hr : 0 < r := Sec4_rho_pos _ _
  have he : 1 / (N : ℝ) = Par.e k t := Edge_inv_e k t
  have hd : 2 * r * (N * 2 ^ d) = 1 := Edge_rho'_e k t
  have hB : 2 * r * m = Par.e k t * n := by
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [← he, div_mul_eq_mul_div, one_mul, eq_div_iff hN0]
    unfold m
    push_cast
    linear_combination (n : ℝ) * hd
  have hw : ((2 * m : ℕ) : ℝ) * r = Par.e k t * n := by rw [← hB]; push_cast; ring
  obtain ⟨ms,hv,hc,hf,ha⟩ := pre x r (2 ^ (k - 2)) m N d hr (by positivity) hx
    (by rw [hB]; exact hxB) hN (by unfold d; omega) hm hd (stripes (Par.e k t))
    (by rw [he]; simp [AgreeOn])
  have hq : 4 * r * (((2 ^ (k - 2) : ℕ)) : ℝ) = Par.H k (t + Par.Q k) := by
    rw [Edge_H_eq, Edge_m_eq]
    have h4 : (4 : ℝ) * 2 ^ (k - 2) = 2 ^ k := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hk]
    push_cast
    rw [← h4]
    unfold r
    ring
  rw [hB] at hf
  rw [hq,hB] at ha
  refine ⟨ms,2*m,hv,?_,hf,bare_isInput _ _ _ _ (by omega) hx (by rw [← hw] at hxB; exact hxB),
    by rw [bare_activeWidth]; exact hw, ?_, ?_⟩
  · have ec : (m : ℝ) * (N * 2 ^ d) * r ^ 2 = Par.e k t * n / 4 := by
      rw [← hB]
      linear_combination ((m : ℝ) * r / 2) * hd
    push_cast at hc
    rw [ec,he,hB] at hc
    have ep := Sec4_e_pos k t
    have en : Par.e k t ≤ Par.e k t * n := le_mul_of_one_le_right ep.le (by exact_mod_cast hn)
    have hb : 0 ≤ Par.e k t * n := by positivity
    have hL : (1 : ℝ) ≤ Par.Lambda k := by unfold Par.Lambda; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdl : (d : ℝ) + 1 = 13 * Par.Lambda k := by unfold d Par.Lambda; push_cast; ring
    linarith only [hc,en,congrArg (fun x : ℝ => x * (Par.e k t * n)) hdl,
      mul_le_mul_of_nonneg_right hL (mul_nonneg hC.le hb), mul_nonneg hC.le hb]
  · intro hgrid D hD
    rw [List.mem_singleton] at hD
    subst D
    exact hgrid
  · intro Y hY
    apply bare_agrees
    change AgreeOn _ _ (column x (x + ((2 * m : ℕ) : ℝ) * r))
    rw [hw]
    exact Edge_agree_trans (Edge_agree_image (Edge_compose_aeBij_half ms
      (fun μ hμ => (hv μ hμ).1)) hf hY) ha

end TwoThirds

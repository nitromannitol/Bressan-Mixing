import TwoThirds.ChargeChildren

/-! ## The budget passed to recursive calls -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

def ChargeSlope (C : ℝ) (k J t : ℕ) : ℝ :=
  40 * Par.V k + C * ((J - t : ℕ) : ℝ) * ChargeLevel k

def ChargeBudget (C : ℝ) (k J t : ℕ) (S : Input) : ℝ :=
  ChargeSlope C k J t * activeWidth k t S + C * ChargePotential k t S

variable {C : ℝ} {k J t u : ℕ} {S : Input} {ss : List RStep}

theorem ChargeSlope.anti (hC : 0 < C) (k J : ℕ) (htu : t ≤ u) :
    ChargeSlope C k J u ≤ ChargeSlope C k J t := by
  have h : 0 ≤ ChargeLevel k := mul_nonneg (by norm_num) (ChargeScale.nonneg k)
  have he : ((J - u : ℕ) : ℝ) ≤ ((J - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_left htu J
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hC.le) h)

theorem ChargeSlope.step (C : ℝ) (k : ℕ) (ht : t < J) :
    ChargeSlope C k J t = ChargeSlope C k J (t+1) + C * ChargeLevel k := by
  unfold ChargeSlope
  rw [show J-t = J-(t+1)+1 by omega, Nat.cast_add, Nat.cast_one]
  ring

theorem ChargeBudget.run (k : ℕ) (C slope : ℝ)
    (R : ℕ → Input → Set TwoTorus → List Move)
    (ss : List RStep)
    (h : ∀ u T, RStep.call u T ∈ ss → ∀ Y,
      totalCost (R u T Y) ≤ slope * activeWidth k u T + C * ChargePotential k u T)
    (X : Set TwoTorus) :
    totalCost (runR R ss X) ≤ (ss.map Sec4_stepCost).sum +
      slope * (ss.map (RStep.width k)).sum + C * (ss.map (ChargeChild k)).sum := by
  induction ss generalizing X with
  | nil => simp [runR, totalCost]
  | cons s ss ih =>
    have e := ih (fun u T hm => h u T (List.mem_cons_of_mem _ hm))
    cases s with
    | move μ =>
      have hd : totalCost (runR R (.move μ :: ss) X) =
          μ.cost + totalCost (runR R ss (μ.map '' X)) := by simp [runR, totalCost]
      rw [hd]
      simp only [List.map_cons, List.sum_cons, Sec4_stepCost, RStep.width, ChargeChild]
      linarith only [e (μ.map '' X)]
    | call u T =>
      rw [runR, Sec4_totalCost_append]
      simp only [List.map_cons, List.sum_cons, Sec4_stepCost, RStep.width, ChargeChild]
      linarith only [h u T List.mem_cons_self X, e (compose (R u T X) '' X)]

theorem ChargeLocal.range (hc : ChargeLocal C k t S ss) (ht : t < J) {T : Input}
    (hm : RStep.call u T ∈ ss) : t < u ∧ u ≤ J + Par.Q k := by
  have he := Sec4_Q_eq k
  rcases (hc.child u T hm).2.2 with rfl | ⟨rfl, _⟩ <;> omega

theorem ChargeLocal.budget (hc : ChargeLocal C k t S ss) (hC : 0 < C) (hk : 1 ≤ k)
    (hS : IsInput k t S) (ht : t < J)
    (R : ℕ → Input → Set TwoTorus → List Move)
    (h : ∀ u T, RStep.call u T ∈ ss → ∀ Y, totalCost (R u T Y) ≤ ChargeBudget C k J u T)
    (X : Set TwoTorus) :
    totalCost (runR R ss X) ≤ ChargeBudget C k J t S := by
  have e := ChargeBudget.run k C (ChargeSlope C k J (t+1)) R ss
    (fun u T hm Y => (h u T hm Y).trans (add_le_add (mul_le_mul_of_nonneg_right
      (ChargeSlope.anti hC k J (hc.range ht hm).1)
      (Sec4_activeWidth_nonneg (hc.child u T hm).1)) le_rfl)) X
  rw [hc.balance] at e
  rw [ChargeBudget, ChargeSlope.step C k ht]
  linarith only [e, hc.own, mul_le_mul_of_nonneg_left (hc.estimate hk hS) hC.le]

end TwoThirds

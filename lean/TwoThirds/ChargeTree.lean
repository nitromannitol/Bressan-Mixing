import TwoThirds.ChargeBudget
import TwoThirds.ChargeInput
import TwoThirds.LastSteps

/-! ## Balanced trees for the actual recursive programs -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

abbrev ChargeFamily := ℕ → Input → Set TwoTorus → List Sec4_Tree

def ChargeMoves (R : ChargeFamily) (u : ℕ) (T : Input) (Y : Set TwoTorus) :=
  Sec4_Tree.movesL (R u T Y)

structure ChargeCertified (C : ℝ) (k J t : ℕ) (S : Input) (X : Set TwoTorus)
    (b : List Sec4_Tree) : Prop where
  balance : (Sec4_Tree.node t S b).WidthBalance k J
  cost : totalCost (Sec4_Tree.movesL b) ≤ ChargeBudget C k J t S
  valid : ∀ μ ∈ Sec4_Tree.movesL b, μ.Valid
  effect : Agrees k J t S X →
    PropA k J t S X (Sec4_Tree.movesL b) ∧ PropB k t S (Sec4_Tree.movesL b)

def ChargeHigher (C : ℝ) (k J t : ℕ) (R : ChargeFamily) : Prop :=
  ∀ u T Y, t < u → u ≤ J + Par.Q k → IsInput k u T → Sec4_Aligned k u T →
    ChargeCertified C k J u T Y (R u T Y)

variable {C : ℝ} {k J t : ℕ} {S : Input} {X : Set TwoTorus} {R : ChargeFamily}

theorem ChargeHigher.refine (h : ChargeHigher C k J t R) :
    ∀ u, t < u → u ≤ J + Par.Q k → Sec4_IsRefineAl k J u (ChargeMoves R u) := by
  intro u hu hv T Y hi ha hy
  have c := h u T Y hu hv hi ha
  exact ⟨c.valid, c.effect hy⟩

theorem ChargeHigher.balance (h : ChargeHigher C k J t R) (ss : List RStep)
    (hc : ∀ u T, RStep.call u T ∈ ss → t < u ∧ u ≤ J + Par.Q k ∧
      IsInput k u T ∧ Sec4_Aligned k u T) (X : Set TwoTorus) :
    Sec4_Tree.WidthBalanceL k J (Sec4_runTree R ss X) := by
  induction ss generalizing X with
  | nil => trivial
  | cons s ss ih =>
    have e := ih (fun u T hm => hc u T (List.mem_cons_of_mem _ hm))
    cases s with
    | move μ => exact ⟨trivial, e _⟩
    | call u T =>
      obtain ⟨hu, hv, hi, ha⟩ := hc u T List.mem_cons_self
      exact ⟨(h u T X hu hv hi ha).balance, e _⟩

theorem ChargeLocal.certified {ss : List RStep} (hc : ChargeLocal C k t S ss)
    (hC : 0 < C) (hk : 1 ≤ k) (ht : t < J) (hS : IsInput k t S)
    (h : ChargeHigher C k J t R)
    (hv : ∀ μ ∈ runR (ChargeMoves R) ss X, μ.Valid)
    (ha : PropA k J t S X (runR (ChargeMoves R) ss X))
    (hb : PropB k t S (runR (ChargeMoves R) ss X)) :
    ChargeCertified C k J t S X (Sec4_runTree R ss X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨hS, ?_, ?_, h.balance ss (fun u T hm =>
      ⟨(hc.range ht hm).1, (hc.range ht hm).2, (hc.child u T hm).1, (hc.child u T hm).2.1⟩) X⟩
    · intro u T b hm
      exact (hc.range ht (Sec4_runTree_children R ss X u T b hm)).1
    · rw [if_pos ht, Sec4_runTree_width, hc.balance]
  · rw [Sec4_runTree_moves]
    exact hc.budget hC hk hS ht (ChargeMoves R) (fun u T hm Y =>
      (h u T Y (hc.range ht hm).1 (hc.range ht hm).2
        (hc.child u T hm).1 (hc.child u T hm).2.1).cost) X
  · rw [Sec4_runTree_moves]
    exact hv
  · rw [Sec4_runTree_moves]
    exact fun _ => ⟨ha,hb⟩

theorem ChargeCertified.leaf (hC : 0 < C) (hk : 5 ≤ k) (ht : J ≤ t)
    (ht' : t ≤ J + Par.Q k) (hS : IsInput k t S) (hX : Agrees k J t S X) :
    ∃ b, ChargeCertified C k J t S X b := by
  obtain ⟨ms,hv,ha,hb,hcost⟩ := last_steps hk ht ht' hS hX
  have e : Sec4_Tree.movesL (ms.map Sec4_Tree.move) = ms ∧
      (∀ u T b, Sec4_Tree.node u T b ∈ ms.map Sec4_Tree.move → t < u) ∧
      Sec4_children (ms.map Sec4_Tree.move) = [] ∧
      Sec4_Tree.WidthBalanceL k J (ms.map Sec4_Tree.move) := by
    clear hv ha hb hcost
    induction ms with
    | nil => exact ⟨rfl, by simp, rfl, trivial⟩
    | cons μ ms ih =>
      refine ⟨?_, by simp, ih.2.2.1, trivial, ih.2.2.2⟩
      simp [Sec4_Tree.movesL, Sec4_Tree.moves, ih.1]
  refine ⟨ms.map Sec4_Tree.move, ⟨hS, e.2.1, ?_, e.2.2.2⟩, ?_, ?_, ?_⟩
  · rw [if_neg (not_lt.mpr ht)]
    exact e.2.2.1
  · rw [e.1, ChargeBudget, ChargeSlope, Nat.sub_eq_zero_of_le ht, Nat.cast_zero, mul_zero,
      zero_mul, add_zero]
    exact hcost.trans (le_add_of_nonneg_right (mul_nonneg hC.le (ChargePotential.nonneg hS)))
  · rwa [e.1]
  · rw [e.1]
    exact fun _ => ⟨ha, hb⟩

theorem ChargeCertified.total (hS : IsInput k t S)
    (h : ∀ Y, Agrees k J t S Y → ∃ b, ChargeCertified C k J t S Y b) (X : Set TwoTorus) :
    ∃ b, ChargeCertified C k J t S X b := by
  by_cases he : Agrees k J t S X
  · exact h X he
  obtain ⟨Y, hy⟩ := ChargeInput.exists J hS
  obtain ⟨b, hb⟩ := h Y hy
  exact ⟨b, hb.balance, hb.cost, hb.valid, fun hx => (he hx).elim⟩

end TwoThirds

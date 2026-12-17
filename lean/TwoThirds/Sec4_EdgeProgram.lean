import TwoThirds.Sec4_GroupPattern
import TwoThirds.Sec4_Finish

/-!
# Edge calls in a refinement program

A Lemma 3.1 program uses one child index. Lifting those calls into the refinement
program preserves execution, cost and width. This separates the actual movements
inside the pair from the two exterior maps used to sequence neighboring pairs.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

/-- Label the edge program's recursive calls with their actual index. -/
def Sec4_edgeStep (u : ℕ) : Step → RStep
  | .move μ => .move μ
  | .call S => .call u S

theorem Sec4_edgeRun (R : ℕ → Input → Set TwoTorus → List Move) (u : ℕ) :
    ∀ (ss : List Step) (X : Set TwoTorus), runR R (ss.map (Sec4_edgeStep u)) X = run (R u) ss X
  | [], _ => rfl
  | .move μ :: ss, X => by simp [Sec4_edgeStep, runR, run, Sec4_edgeRun R u ss]
  | .call S :: ss, X => by simp [Sec4_edgeStep, runR, run, Sec4_edgeRun R u ss]

theorem Sec4_edgeProgram_width (k u : ℕ) (ss : List Step) :
    ((ss.map (Sec4_edgeStep u)).map (RStep.width k)).sum = (ss.map (Step.width k u)).sum := by
  rw [List.map_map]
  congr
  funext s
  cases s <;> rfl

theorem Sec4_edgeProgram_cost (u : ℕ) (ss : List Step) :
    ((ss.map (Sec4_edgeStep u)).map Sec4_stepCost).sum = (ss.map Step.cost).sum := by
  rw [List.map_map]
  congr
  funext s
  cases s <;> rfl

/-- The color hypotheses on the two bands in one edge pair. -/
def Sec4_edgeReady (k t : ℕ) (c : ℝ) (X : Set TwoTorus) : Prop :=
  let ρ := Par.rho k t
  let P := stripes (Par.H k t)
  let N := column (c - ρ / 4) (c + ρ / 4)
  let N' := column (c + ρ - ρ / 4) (c + ρ + ρ / 4)
  (AgreeOn X P N ∧ AgreeOn X Pᶜ N') ∨ (AgreeOn X Pᶜ N ∧ AgreeOn X P N')

/-- The two new finished columns of one edge pair. -/
def Sec4_edgePairFinished (k t : ℕ) (c : ℝ) : Set TwoTorus :=
  let ρ := Par.rho k t
  let w := Par.w k t
  column (c - 3 * w / 2) (c + 3 * w / 2) ∪
    column (c + ρ - 3 * w / 2) (c + ρ + 3 * w / 2)

theorem Sec4_edgePair_program (h31 : Sec4_lemma_3_1_strong) :
    ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ {k J t : ℕ} {c : ℝ} {X : Set TwoTorus},
      k₀ ≤ k → t < J → Sec4_Mul (Par.w k t / 2) c →
      0 ≤ c - Par.rho k t / 4 → c + Par.rho k t + Par.rho k t / 4 ≤ 1 →
      Sec4_edgeReady k t c X →
      ∃ ss : List RStep,
        (∀ μ, RStep.move μ ∈ ss → μ.Valid) ∧
        (∀ u S, RStep.call u S ∈ ss → u = t + Par.Q k ∧
          IsInput k u S ∧ Sec4_Aligned k u S ∧ S.length = 1 ∧ Par.e k t ≤ activeWidth k u S) ∧
        (ss.map Sec4_stepCost).sum ≤ C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 ∧
        (ss.map (RStep.width k)).sum = 6 * Par.w k t ∧
        ∀ R, Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
          AgreeOn (compose (runR R ss X) '' X) (Par.F k J) (Sec4_edgePairFinished k t c) ∧
          AgreeOn (compose (runR R ss X) '' X) (edgeTarget c (c + Par.rho k t) (Par.w k t) (Par.H k t) X)
            (Sec4_edgePairFinished k t c)ᶜ ∧
          Sec4_Exterior (c - Par.rho k t / 4) (c + Par.rho k t + Par.rho k t / 4)
            (3 * Par.H k t) (runR R ss X) := by
  obtain ⟨C, hC, k₀, h⟩ := h31
  refine ⟨C, hC, k₀, ?_⟩
  intro k J t c X hk ht hc h₀ h₁ hX
  obtain ⟨ss, hv, hcall, hcost, hw, he⟩ := h k J t hk ht c hc h₀ h₁ X hX
  let u := t + Par.Q k
  refine ⟨ss.map (Sec4_edgeStep u), ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨s, hs, h⟩ := List.mem_map.mp hμ
    cases s with
    | move ν =>
      have he : ν = μ := RStep.move.inj h
      exact he ▸ hv ν hs
    | call T => cases h
  · intro v T hT
    obtain ⟨s, hs, h⟩ := List.mem_map.mp hT
    cases s with
    | move μ => cases h
    | call S =>
      obtain ⟨rfl, rfl⟩ := RStep.call.inj h
      exact ⟨rfl, hcall S hs⟩
  · rwa [Sec4_edgeProgram_cost]
  · rwa [Sec4_edgeProgram_width]
  · intro R hR
    rw [Sec4_edgeRun]
    exact he (R u) hR

/-- The first child family receives the right active width after all edge and reserve
calls have been accounted for. -/
theorem Sec4_group_width_balance (k t : ℕ) (G : Input)
    (hG : ∀ D ∈ G, Odd D.n) :
    activeWidth k (t + 1) (Sec4_nextGroup k t G) +
      (G.map fun D => ((D.n / 2 : ℕ) : ℝ) * (6 * Par.w k t)).sum +
      (G.map fun D => (2 * D.n : ℕ) * (2 * Par.g k t)).sum =
    activeWidth k t G := by
  induction G with
  | nil => simp [activeWidth, Sec4_nextGroup]
  | cons D G ih =>
    have hD := Sec4_nextSegment_width k t D (hG D List.mem_cons_self)
    have hrest := ih fun E hE => hG E (List.mem_cons_of_mem _ hE)
    simp only [Sec4_nextGroup, activeWidth, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil, add_zero] at hD hrest ⊢
    linarith

end TwoThirds

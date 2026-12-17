import TwoThirds.Sec4_FinishAllReserves

/-! ## Contract for the two internal steps of reassembly -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

def PlaceCompression : Prop :=
  ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ {k J t : ℕ} {G : Input}
    {R : ℕ → Input → Set TwoTorus → List Move} {X : Set TwoTorus} {flip : Bool},
    k₀ ≤ k → t < J → Sec4_GroupInput k t G →
    Sec4_PrepareState k J t G flip (Sec4_recutCells G).reverse X →
    Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
    ∃ (counts : Segment × ℕ → ℕ) (ss : List RStep),
      (∀ p ∈ Sec4_recutCells G, counts p ≤ 4 * Par.Lambda k) ∧
      Sec4_FinishPhase k t G R X
        (((Sec4_recutCells G).map fun p => (counts p : ℝ) * (2 * Par.w k t)).sum)
        (C * (Par.Lambda k : ℝ) * Sec4_reserveDistanceSum k t G) ss ∧
      Sec4_RightReserveState k J t G flip counts [] (compose (runR R ss X) '' X)

end TwoThirds

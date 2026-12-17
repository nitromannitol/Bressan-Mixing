import TwoThirds.Sec4_GroupPattern
import TwoThirds.Sec4_TrimWidths
import TwoThirds.Sec4_Execute

/-! ## Local costs and the children of one refinement step -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

def ChargeCells (S : Input) : ℝ := (S.map fun D => (D.n : ℝ)).sum

def ChargeHoles (S : Input) : ℝ :=
  (S.map fun D => ∑ j ∈ Finset.range D.n, D.b j).sum

def ChargeRetired (k t : ℕ) (S : Input) : ℝ :=
  (S.map fun D => ((Sec4_trimRetireOrder k t D).length : ℝ)).sum

def ChargeGroups (k t : ℕ) (S : Input) : List Input :=
  Sec4_groups k t (Sec4_trimInput k t S)

def ChargeGroup (k t : ℕ) (G : Input) : ℝ :=
  (Par.rho k t / Par.m k + Par.w k t * (Par.Lambda k : ℝ) ^ 3) * ChargeCells G +
    (Par.Lambda k : ℝ) * ChargeHoles G + Par.H k t + Sec4_groupGapWidth k t G

def ChargeOwn (k t : ℕ) (S : Input) : ℝ :=
  (Par.Lambda k : ℝ) ^ 2 * Par.rho k t * ChargeRetired k t S +
    ((ChargeGroups k t S).map (ChargeGroup k t)).sum

def ChargeNext (t : ℕ) : RStep → Option Input
  | .move _ => none
  | .call u S => if u = t + 1 then some S else none

def ChargeFinish (k t : ℕ) : RStep → ℝ
  | .move _ => 0
  | .call u S => if u = t + Par.Q k then ChargeHoles S else 0

/-- Only the calls made by the edge and reassembly routines can contribute initial
finished columns. The two children of every retired cell are bare. -/
def ChargeBirth (k t : ℕ) (G : Input) : ℝ :=
  (3 * Par.w k t + 4 * Par.g k t) * ChargeCells G

structure ChargeLocal (C : ℝ) (k t : ℕ) (S : Input) (ss : List RStep) : Prop where
  groups : ∀ G ∈ ChargeGroups k t S, Sec4_GroupInput k t G
  child : ∀ u T, RStep.call u T ∈ ss → IsInput k u T ∧ Sec4_Aligned k u T ∧
    (u = t + 1 ∨ (u = t + Par.Q k ∧ T.length = 1 ∧ Par.e k t ≤ activeWidth k u T))
  balance : (ss.map (RStep.width k)).sum = activeWidth k t S
  retained : ss.filterMap (ChargeNext t) = (ChargeGroups k t S).map (Sec4_nextGroup k t)
  initial : (ss.map (ChargeFinish k t)).sum ≤ ((ChargeGroups k t S).map (ChargeBirth k t)).sum
  own : (ss.map Sec4_stepCost).sum ≤ C * ChargeOwn k t S

/-- The recursive program may be chosen after the higher-index family is fixed. -/
def ChargeConstruction : Prop :=
  ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k J t : ℕ, k₀ ≤ k → t < J →
    ∀ (S : Input) (X : Set TwoTorus), IsInput k t S → Sec4_Aligned k t S → Agrees k J t S X →
    ∀ R : ℕ → Input → Set TwoTorus → List Move,
      (∀ u, t < u → u ≤ J + Par.Q k → Sec4_IsRefineAl k J u (R u)) →
      (∀ T Y, IsInput k (t + Par.Q k) T → Sec4_Aligned k (t + Par.Q k) T →
        ∀ μ ∈ R (t + Par.Q k) T Y, μ.Valid) →
      ∃ ss : List RStep, ChargeLocal C k t S ss ∧
        (∀ μ ∈ runR R ss X, μ.Valid) ∧ PropA k J t S X (runR R ss X) ∧ PropB k t S (runR R ss X)

end TwoThirds

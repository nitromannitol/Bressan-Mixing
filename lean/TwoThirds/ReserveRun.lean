import TwoThirds.CompressBlocks
import TwoThirds.Sec4_Reserve
import TwoThirds.Sec4_Execute
import TwoThirds.Sec4_Exterior

/-! ## Substituting actual child calls for shifts at the two reserve columns

The cursor `p i` is an absolute horizontal coordinate. The part to its left in
reserve `i` is finished and the part to its right is still prepared.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

def ReserveZone (edge : Fin 2 → ℝ) (g : ℝ) : Set TwoTorus :=
  column (edge 0 - g) (edge 0) ∪ column (edge 1 - g) (edge 1)

def ReserveOpen (edge : Fin 2 → ℝ) (g : ℝ) : Set ℝ :=
  Ioo (edge 0 - g) (edge 0) ∪ Ioo (edge 1 - g) (edge 1)

structure ReserveLayout (g lo hi : ℝ) (edge : Fin 2 → ℝ) : Prop where
  nonneg : 0 ≤ lo
  top : hi ≤ 1
  left : ∀ i, lo ≤ edge i - g
  right : ∀ i, edge i ≤ hi
  sep : edge 0 ≤ edge 1 - g

def ReserveCursor (k t : ℕ) (edge p : Fin 2 → ℝ) : Prop :=
  ∀ i, edge i - Par.g k t ≤ p i ∧ p i ≤ edge i ∧
    Sec4_Mul (Par.rho k (t + Par.Q k)) (p i)

def ReserveReady (k J t : ℕ) (edge p : Fin 2 → ℝ) (X : Set TwoTorus) : Prop :=
  ∀ i, AgreeOn X (Par.F k J) (column (edge i - Par.g k t) (p i)) ∧
    AgreeOn X (stripes (Par.e k t)) (column (p i) (edge i))

/-- A comparison of two programs on points starting outside the two reserves. -/
def ReserveEffect (E : Set TwoTorus) (ms model : List Move) : Prop :=
  ∀ᵐ z, z ∉ E → compose ms z = compose model z ∧ compose ms z ∉ E

/-- A program with a prescribed transition on the two reserves, exact child width,
cost outside the child calls, and comparison with the artificial shift model. -/
def ReserveProgram (k J t : ℕ) (lo hi : ℝ) (edge p q : Fin 2 → ℝ)
    (B cost : ℝ) (model : List Move) : Prop :=
  ∃ ss : List RStep,
    (∀ μ, RStep.move μ ∈ ss → μ.Valid) ∧
    (∀ u S, RStep.call u S ∈ ss → u = t + Par.Q k ∧ IsInput k u S ∧
      Sec4_Aligned k u S ∧ S.length = 1 ∧ Par.e k t ≤ activeWidth k u S) ∧
    (ss.map Sec4_stepCost).sum ≤ cost ∧
    (ss.map (RStep.width k)).sum = B ∧
    ∀ (R : ℕ → Input → Set TwoTorus → List Move) (X : Set TwoTorus),
      Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
      ReserveReady k J t edge p X →
      Sec4_callsAgree k J R ss X ∧
      (∀ μ ∈ runR R ss X, μ.Valid) ∧
      ReserveReady k J t edge q (compose (runR R ss X) '' X) ∧
      Sec4_Exterior lo hi (Par.V k * B / 2) (runR R ss X) ∧
      ReserveEffect (ReserveZone edge (Par.g k t)) (runR R ss X) model

def ReserveUsed (k t : ℕ) (vs : List VStep) (i : Fin 2) : ℝ :=
  (vs.countP (VStep.across i) : ℝ) * (2 * Par.w k t)

def ReserveTotal (k t : ℕ) (vs : List VStep) : ℝ :=
  ReserveUsed k t vs 0 + ReserveUsed k t vs 1

def ReserveSubstitution : Prop :=
  ∃ C > (0 : ℝ), ∀ {k J t : ℕ} {lo hi : ℝ} {edge : Fin 2 → ℝ} {vs : List VStep},
    2 ≤ k → t < J → ReserveLayout (Par.g k t) lo hi edge →
    Compress_Blocks lo hi (ReserveOpen edge (Par.g k t)) vs →
    (∀ s ∈ vs, s.Valid) → (∀ s ∈ vs, s.OffsetOk (Par.H k t) (Par.V k) (Par.e k t)) →
    ∀ p, ReserveCursor k t edge p → (∀ i, p i + ReserveUsed k t vs i ≤ edge i) →
    ReserveProgram k J t lo hi edge p (fun i => p i + ReserveUsed k t vs i)
      (ReserveTotal k t vs)
      ((vs.map VStep.cost).sum + C * (Par.Lambda k : ℝ) * ReserveTotal k t vs)
      (vs.flatMap (VStep.moves (Par.H k t) edge))

end TwoThirds

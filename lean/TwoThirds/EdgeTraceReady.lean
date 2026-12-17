import TwoThirds.EdgeTrace

/-! # Preconditions of the finishes in a Step 2 trace -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

/-- A finish acts on a prepared column. A tile exchange has no color
precondition. -/
def EdgeAction.Ready (k t : ℕ) (Y : Set TwoTorus) : EdgeAction → Prop
  | .swap .. => True
  | .finish x n => AgreeOn Y (stripes (Par.e k t)) (column x (x + Par.e k t * n))

def Edge_trace_ready (k J t : ℕ) : List EdgeAction → Set TwoTorus → Prop
  | [], _ => True
  | op :: ops, Y => op.Ready k t Y ∧ Edge_trace_ready k J t ops (op.image k J t Y)

theorem Edge_trace_ready_congr (k J t : ℕ) (ops : List EdgeAction) {X Y : Set TwoTorus}
    (h : AgreeOn X Y univ) (hX : Edge_trace_ready k J t ops X) :
    Edge_trace_ready k J t ops Y := by
  induction ops generalizing X Y with
  | nil => trivial
  | cons op ops ih =>
    refine ⟨?_, ih (Edge_trace_congr k J t [op] h) hX.2⟩
    cases op with
    | swap => trivial
    | finish x n =>
      exact Edge_agree_trans (Edge_agree_mono (Edge_agree_symm h) (subset_univ _)) hX.1

theorem Edge_trace_ready_append (k J t : ℕ) (l r : List EdgeAction) (Y : Set TwoTorus) :
    Edge_trace_ready k J t (l ++ r) Y ↔
      Edge_trace_ready k J t l Y ∧ Edge_trace_ready k J t r (Edge_trace k J t l Y) := by
  induction l generalizing Y with
  | nil => simp [Edge_trace_ready, Edge_trace]
  | cons op ops ih =>
    change (op.Ready k t Y ∧ Edge_trace_ready k J t (ops ++ r) (op.image k J t Y)) ↔
      ((op.Ready k t Y ∧ Edge_trace_ready k J t ops (op.image k J t Y)) ∧
        Edge_trace_ready k J t r (Edge_trace k J t ops (op.image k J t Y)))
    rw [ih, and_assoc]

/-- A trace has all finish preconditions and gives the actual output up to null sets. -/
def Edge_trace_matches (k J t : ℕ) (ops : List EdgeAction) (Y Z : Set TwoTorus) : Prop :=
  Edge_trace_ready k J t ops Y ∧ AgreeOn Z (Edge_trace k J t ops Y) univ

theorem Edge_trace_matches_append {k J t : ℕ} {l r : List EdgeAction} {X Y Z : Set TwoTorus}
    (hl : Edge_trace_matches k J t l X Y) (hr : Edge_trace_matches k J t r Y Z) :
    Edge_trace_matches k J t (l ++ r) X Z := by
  refine ⟨(Edge_trace_ready_append k J t l r X).2
    ⟨hl.1, Edge_trace_ready_congr k J t r hl.2 hr.1⟩, ?_⟩
  rw [Edge_trace_append]
  exact Edge_agree_trans hr.2 (Edge_trace_congr k J t r hl.2)

theorem Edge_trace_matches_swap {k J t : ℕ} {A B X Y : Set TwoTorus} {d : TwoTorus}
    (h : AgreeOn Y (exchange A B d ⁻¹' X) univ) :
    Edge_trace_matches k J t [.swap A B d] X Y := ⟨⟨trivial, trivial⟩, h⟩

theorem Edge_trace_matches_finish {k J t n : ℕ} {x : ℝ} {Y Z : Set TwoTorus}
    (hprep : AgreeOn Y (stripes (Par.e k t)) (column x (x + Par.e k t * n)))
    (h : AgreeOn Z (Edge_finTarget k J t n x Y) univ) :
    Edge_trace_matches k J t [.finish x n] Y Z := ⟨⟨hprep, trivial⟩, h⟩

/-- The first square exchange in a halving is exterior to the supply being
finished. Thus the symbolic trace reaches that finish on a prepared column. -/
theorem Edge_halving_trace_ready {k J t n : ℕ} {a b x u : ℝ} {g₁ g₂ : List ℝ} {Y : Set TwoTorus}
    (hu : 0 < u) (ha : u ≤ a) (hx : a ≤ x) (hb : x + Par.e k t * n ≤ b) (hb₁ : b + u / 2 ≤ 1)
    (hg₁ : ∀ y ∈ g₁, 0 ≤ y ∧ y + u / 2 ≤ 1)
    (hprep : AgreeOn Y (stripes (Par.e k t)) (column x (x + Par.e k t * n))) :
    Edge_trace_ready k J t (Edge_halving_trace a b x u n g₁ g₂) Y := by
  refine ⟨trivial, ?_, trivial, trivial⟩
  have ix : 0 ≤ x := by linarith
  have iy : x + Par.e k t * n < 1 := by linarith
  refine Edge_agree_trans (Edge_agree_of_eq_on fun z hz => ?_) hprep
  have hz' := (mem_column_iff ix iy z).1 hz
  change Edge_sqEx (a - u) (b - (a - u)) (u / 2) g₁ z ∈ Y ↔ z ∈ Y
  unfold Edge_sqEx
  have he : 0 ≤ Par.e k t * n := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
    positivity
  have hleft := Edge_out_sq hg₁ (by linarith : 0 ≤ a - u) (by linarith)
    (w := z) (Or.inr (by linarith [hz'.1]))
  have hright := Edge_out_sq hg₁ (by linarith : 0 ≤ b) hb₁
    (w := z) (Or.inl (by linarith [hz'.2]))
  rw [show a - u + (b - (a - u)) = b by ring, Edge_ex_out hleft hright]

end TwoThirds

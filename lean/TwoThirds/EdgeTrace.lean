import TwoThirds.Edge11

/-! # The set transformation of the core program

Completed exchanges have an explicit inverse. A prepared-column finish has a
fixed image on its column and a known translation outside it. These two actions
determine the set after Step 2 up to null sets, independently of the recursive
refinement family.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus)

/-- The set transformations executed by the completed blocks of Step 2. -/
inductive EdgeAction
  | swap (left right : Set TwoTorus) (offset : TwoTorus)
  | finish (x : ℝ) (widthUnits : ℕ)

def EdgeAction.image (k J t : ℕ) : EdgeAction → Set TwoTorus → Set TwoTorus
  | .swap A B d => fun Y => exchange A B d ⁻¹' Y
  | .finish x n => Edge_finTarget k J t n x

def Edge_trace (k J t : ℕ) (ops : List EdgeAction) (Y : Set TwoTorus) : Set TwoTorus :=
  ops.foldl (fun Y op => op.image k J t Y) Y

theorem Edge_trace_append (k J t : ℕ) (l r : List EdgeAction) (Y : Set TwoTorus) :
    Edge_trace k J t (l ++ r) Y = Edge_trace k J t r (Edge_trace k J t l Y) := by
  simp only [Edge_trace, List.foldl_append]

theorem Edge_trace_congr (k J t : ℕ) (ops : List EdgeAction) {X Y : Set TwoTorus}
    (h : AgreeOn X Y univ) : AgreeOn (Edge_trace k J t ops X) (Edge_trace k J t ops Y) univ := by
  induction ops generalizing X Y with
  | nil => exact h
  | cons op ops ih =>
    apply ih
    cases op with
    | swap A B d =>
      exact Edge_agree_pre (fun N hN => Edge_exchange_null d hN) h
    | finish x n => exact Edge_finTarget_congr h

/-- Horizontal exchange of two columns of squares at the same heights. -/
def Edge_square_action (x X u : ℝ) (heights : List ℝ) : EdgeAction :=
  .swap (⋃ y ∈ heights, rect x y u u) (⋃ y ∈ heights, rect (x + X) y u u) (pt X 0)

/-- The two exchanges and the finish in one halving. -/
def Edge_halving_trace (a b x u : ℝ) (n : ℕ) (g₁ g₂ : List ℝ) : List EdgeAction :=
  [Edge_square_action (a - u) (b - (a - u)) (u / 2) g₁, .finish x n,
    Edge_square_action (a - u / 2) (b - (a - u / 2)) (u / 2) g₂]

theorem Edge_halving_trace_image (k J t n : ℕ) (a b x u : ℝ) (g₁ g₂ : List ℝ) (Y : Set TwoTorus) :
    Edge_trace k J t (Edge_halving_trace a b x u n g₁ g₂) Y =
      Edge_halvTarget k J t n a b x u g₁ g₂ Y := rfl

end TwoThirds

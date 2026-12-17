import TwoThirds.Statements

/-! # Agreement of callbacks on the calls of an edge program -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus)

/-- A program depends only on the restriction of the callback to its own call inputs.
Equality for every current set accounts for the result of earlier calls in the list. -/
theorem Edge_run_eq_of_calls {R R' : Input → Set TwoTorus → List Move} {ss : List Step}
    (h : ∀ S, Step.call S ∈ ss → ∀ Y, R S Y = R' S Y) (X : Set TwoTorus) :
    run R ss X = run R' ss X := by
  induction ss generalizing X with
  | nil => rfl
  | cons step ss ih =>
    have htail : ∀ S, Step.call S ∈ ss → ∀ Y, R S Y = R' S Y :=
      fun S hS => h S (List.mem_cons_of_mem _ hS)
    cases step with
    | move μ =>
      rw [run, run, ih htail]
    | call S =>
      rw [run, run, h S List.mem_cons_self, ih htail]

open Classical in
/-- An aligned callback can be extended with a full callback on other inputs. The two
executions coincide whenever every call in the program lies in the alignment domain. -/
theorem Edge_extend_refine {k J t : ℕ} {aligned : Input → Prop}
    {R fallback : Input → Set TwoTorus → List Move} (hf : IsRefine k J t fallback)
    (hr : ∀ S X, aligned S → IsInput k t S → Agrees k J t S X →
      (∀ μ ∈ R S X, μ.Valid) ∧ PropA k J t S X (R S X) ∧ PropB k t S (R S X)) :
    ∃ R' : Input → Set TwoTorus → List Move, IsRefine k J t R' ∧
      ∀ ss, (∀ S, Step.call S ∈ ss → aligned S) → ∀ X, run R' ss X = run R ss X := by
  classical
  let R' (S : Input) (X : Set TwoTorus) := if aligned S then R S X else fallback S X
  refine ⟨R', ?_, fun ss hss X => ?_⟩
  · intro S X hS hX
    by_cases h : aligned S
    · simpa [R', h] using hr S X h hS hX
    · simpa [R', h] using hf S X hS hX
  · exact Edge_run_eq_of_calls (fun S hS Y => if_pos (hss S hS)) X

/-- Any callback selected using the unrestricted existence statement can be fixed at a
single index. The value on inputs that do not satisfy the hypotheses is irrelevant. -/
theorem Edge_refine_of_ab (hab : property_ab_statement) :
    ∃ k₀ : ℕ, ∀ k J t : ℕ, k₀ ≤ k → 1 ≤ J → t ≤ J + Par.Q k →
      ∃ R : Input → Set TwoTorus → List Move, IsRefine k J t R := by
  classical
  obtain ⟨k₀, h⟩ := hab
  refine ⟨k₀, fun k J t hk hJ ht => ?_⟩
  let R (S : Input) (X : Set TwoTorus) : List Move :=
    if good : IsInput k t S ∧ Agrees k J t S X then
      Classical.choose (h k J hk hJ t ht S good.1 X good.2)
    else []
  refine ⟨R, fun S X hS hX => ?_⟩
  simpa [R, hS, hX] using Classical.choose_spec (h k J hk hJ t ht S hS X hX)

end TwoThirds

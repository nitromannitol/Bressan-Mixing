import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic

/-! Error in terminal colors for a chronological list of approximate rearrangements. -/
open Set MeasureTheory
open scoped ENNReal symmDiff

namespace Bressan.Approximation
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

structure Step (μ : Measure X) where
  ideal : X ≃ᵐ X
  actual : X ≃ᵐ X
  ideal_preserves : MeasurePreserving ideal μ μ
  actual_preserves : MeasurePreserving actual μ μ

def disagree (f g : X → X) : Set X := {x | f x ≠ g x}

def run (choose : Step μ → X ≃ᵐ X) : List (Step μ) → X ≃ᵐ X
  | [] => MeasurableEquiv.refl X
  | s :: rest => (choose s).trans (run choose rest)

def budget (steps : List (Step μ)) :=
  (steps.map fun s => μ (disagree s.ideal s.actual)).sum

theorem run_preserves (choose : Step μ → X ≃ᵐ X)
    (h : ∀ s, MeasurePreserving (choose s) μ μ) (steps : List (Step μ)) :
    MeasurePreserving (run choose steps) μ μ := by
  induction steps with
  | nil => exact MeasurePreserving.id _
  | cons s steps ih => exact ih.comp (h s)

theorem disagreement_le (steps : List (Step μ)) :
    μ (disagree (run Step.ideal steps) (run Step.actual steps)) ≤ budget steps := by
  induction steps with
  | nil => simp [run, budget, disagree]
  | cons s steps ih =>
    have incl : disagree (run Step.ideal (s :: steps)) (run Step.actual (s :: steps)) ⊆
        disagree s.ideal s.actual ∪ s.ideal ⁻¹' disagree (run Step.ideal steps) (run Step.actual steps) := by
      intro x hx
      by_contra hn
      simp only [mem_union, mem_preimage, disagree, mem_setOf_eq, not_or, not_not] at hn
      apply hx
      change run Step.ideal steps (s.ideal x) = run Step.actual steps (s.actual x)
      exact hn.2.trans (congrArg (run Step.actual steps) hn.1)
    calc
      _ ≤ _ := measure_mono incl
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := by
        rw [s.ideal_preserves.measure_preimage_equiv]
        simpa [budget] using add_le_add_right ih (μ (disagree s.ideal s.actual))

theorem image_area (f : X ≃ᵐ X) (h : MeasurePreserving f μ μ) (A : Set X) :
    μ (f '' A) = μ A := by
  simpa only [preimage_image_eq _ f.injective] using (h.measure_preimage_equiv (f '' A)).symm

theorem terminal_color_loss (steps : List (Step μ)) (A : Set X) :
    μ (((run Step.ideal steps) '' A) ∆ ((run Step.actual steps) '' A)) ≤ 2 * budget steps := by
  let f := run Step.ideal steps
  let g := run Step.actual steps
  let D := disagree f g
  have incl : (f '' A) ∆ (g '' A) ⊆ f '' D ∪ g '' D := by
    intro y hy
    rcases hy with ⟨⟨x,hx,rfl⟩,hn⟩ | ⟨⟨x,hx,rfl⟩,hn⟩
    · left; refine ⟨x,?_,rfl⟩
      exact fun eq => hn ⟨x,hx,eq.symm⟩
    · right; refine ⟨x,?_,rfl⟩
      exact fun eq => hn ⟨x,hx,eq⟩
  calc
    _ ≤ _ := measure_mono incl
    _ ≤ _ := measure_union_le _ _
    _ = μ D + μ D := by
      rw [image_area f (run_preserves _ Step.ideal_preserves steps),
          image_area g (run_preserves _ Step.actual_preserves steps)]
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (disagreement_le steps) (disagreement_le steps)

end Bressan.Approximation

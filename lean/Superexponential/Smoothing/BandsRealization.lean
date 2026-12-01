import Superexponential.Smoothing.FlowList
import Superexponential.Smoothing.RepairProjection

/-! Adapted from `lean/Bressan/BandsRealization.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.Repair

/-- A signed local implementation. The smooth flow realizes the inverse
of the forward torus map, the direction needed to evolve the initial color. -/
structure SignedImplementation (f : Torus → Torus) (price error : ℝ) where
  forward : Torus ≃ᵐ Torus
  preserves : MeasurePreserving forward volume volume
  backward : IncompressibleFlow
  projects : ∀ p, project (backward.trajectory 1 p) = forward.symm (project p)
  paid : cost backward ≤ price
  exception : Set Torus
  measurableException : MeasurableSet exception
  area : volume.real exception ≤ error
  agrees : ∀ x ∉ exception, forward x = f x

variable {α : Type*} (ideal : α → Torus → Torus) (price : α → ℝ)

/-- Ideal forward chronological application to a torus point. -/
def forwardWord (w : List α) (x : Torus) := w.foldl (fun z a => ideal a z) x

structure SignedWord (w : List α) (budget : ℝ) extends
    SignedImplementation (forwardWord ideal w) ((w.map price).sum) budget

/-- Compose a smooth realization of each inverse letter in reverse
chronological order. The only discarded points are pulled back by
volume-preserving smooth forward maps. -/
def signedWordAux (ε : ℝ) (H : ∀ a ∈ w, SignedImplementation (ideal a) (price a) ε) :
    SignedWord ideal price w (w.length*ε) := by
  induction w with
  | nil =>
    refine ⟨⟨MeasurableEquiv.refl _,MeasurePreserving.id _,Concatenation.stationary,?_,?_,∅,
      MeasurableSet.empty,?_,?_⟩⟩
    · intro p; rfl
    · simp [Concatenation.stationary_cost]
    · simp
    · intro p _; rfl
  | cons a w ih =>
    let A := H a List.mem_cons_self
    let W := ih (fun b hb => H b (List.mem_cons_of_mem _ hb))
    refine ⟨⟨A.forward.trans W.forward,W.preserves.comp A.preserves,
      Concatenation.append W.backward A.backward,?_,?_,
      A.exception ∪ A.forward ⁻¹' W.exception,
      A.measurableException.union (A.forward.measurable W.measurableException),?_,?_⟩⟩
    · intro p
      change project (Concatenation.motion W.backward A.backward 1 p) = _
      rw [Concatenation.endpoint_motion,A.projects,W.projects]
      rfl
    · rw [Concatenation.cost_append,List.map_cons,List.sum_cons,add_comm]
      exact add_le_add A.paid W.paid
    · calc
        _ ≤ volume.real A.exception + volume.real (A.forward ⁻¹' W.exception) :=
          measureReal_union_le _ _
        _ = volume.real A.exception + volume.real W.exception := by
          simp only [Measure.real,A.preserves.measure_preimage_equiv]
        _ ≤ ε+w.length*ε := add_le_add A.area W.area
        _ = _ := by simp; ring
    · intro x hx
      have ha : x ∉ A.exception := fun h => hx (Or.inl h)
      have hw : A.forward x ∉ W.exception := fun h => hx (Or.inr h)
      change W.forward (A.forward x) = forwardWord ideal w (ideal a x)
      rw [W.agrees _ hw,A.agrees _ ha]

/-- Arbitrary positive total area tolerance; no dependence on the length
of the finite calendar enters its cost. -/
def signedWord (w : List α) (η : ℝ) (hη : 0 < η)
    (H : ∀ a ∈ w, ∀ ε : ℝ, 0 < ε → Nonempty (SignedImplementation (ideal a) (price a) ε)) :
    SignedWord ideal price w η := by
  let ε := η/((w.length:ℝ)+1)
  have pos : 0 < ε := by dsimp [ε]; positivity
  let W := signedWordAux ideal price ε (fun a ha => (H a ha ε pos).some)
  refine ⟨{ W.toSignedImplementation with area := W.area.trans ?_ }⟩
  dsimp [ε]
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

end Superexponential.Smoothing.Bands

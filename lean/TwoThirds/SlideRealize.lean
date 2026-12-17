import TwoThirds.AmbrosioSlideStab
import TwoThirds.AmbrosioSlideProps
import TwoThirds.Theorem12Slide

/-!
The slide field of Lemma A.1 satisfies the stability hypothesis for smooth approximate realization.
Together with the shift and half turn this gives the approximation of compositions required for
Theorem 1.2.
-/

noncomputable section

open MeasureTheory

namespace TwoThirds

open Superexponential (Plane TwoTorus project)

/-- A bounded measurable representative of the slide Hamiltonian field realizes the slide by
smooth incompressible flows. -/
theorem slide_realizable_of_field {x y W h a : ℝ} {cw : Bool}
    (hv : (Move.slide x y W h a cw).Valid) {v : TwoTorus → Plane}
    (hm : Measurable v) (hb : ∃ B, ∀ q, ‖v q‖ ≤ B)
    (hae : AmbrosioSlide_matches x y W h a cw (v ∘ project)) :
    MoveRealizable 16 (Move.slide x y W h a cw) := by
  intro ε hε
  obtain ⟨B, hB⟩ := hb
  obtain ⟨hd, htv⟩ := AmbrosioSlide_field_props hv hae
  exact MovesR_of_field (MovesM_mp hv).measurable hm ⟨B, hB⟩ hd
    (mul_nonneg (by norm_num) (MovesR_cost_nonneg hv)) htv
    (slide_stability_of_field hv hm hB hae) hε

/-- Every valid slide is realizable to arbitrary precision at most sixteen times its cost. -/
theorem slide_realizable (x y W h a : ℝ) (cw : Bool) (hv : (Move.slide x y W h a cw).Valid) :
    MoveRealizable 16 (Move.slide x y W h a cw) := by
  obtain ⟨hm, hb, _, _⟩ := FlowSlide_static x y W h a cw hv
  exact slide_realizable_of_field hv hm hb (AmbrosioSlide_field_matches hv)

/-- The smooth approximate realization of every finite sequence of valid moves. -/
theorem approxCompose : ApproxCompose :=
  approxCompose_of_slide ⟨16, by norm_num, slide_realizable⟩

/-- Proposition 1.3 supplies the discrete construction required for Theorem 1.2. -/
theorem theorem_1_2_of_proposition_1_3 (hP : proposition_1_3_statement) :
    theorem_1_2_statement :=
  theorem_1_2_of_realization hP approxCompose injectiveRepair

end TwoThirds

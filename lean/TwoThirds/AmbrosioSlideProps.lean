import TwoThirds.AmbrosioSlideVelocity

/-!
The distributional divergence and variation bound of the explicit slide field pass to every
representative with the same almost-everywhere Hamiltonian derivatives.
-/

noncomputable section

open MeasureTheory

namespace TwoThirds

open Superexponential (Plane TwoTorus project unitCell)

theorem AmbrosioSlide_field_props {x y W h a : ℝ} {cw : Bool}
    (hv : (Move.slide x y W h a cw).Valid) {v : TwoTorus → Plane}
    (hvHam : AmbrosioSlide_matches x y W h a cw (v ∘ project)) :
    Superexponential.DivergenceFree v ∧
      Superexponential.totalVariation v ≤ ENNReal.ofReal (16 * (Move.slide x y W h a cw).cost) := by
  have ⟨_, hW1, ha, hah, hh1⟩ := hv
  have hh := ha.trans_le hah
  have he : v ∘ project =ᵐ[volume] slideField x y W h a cw ∘ project :=
    (AmbrosioSlide_ae_velocity hW1 hh1 ha hh hvHam).trans
      (AmbrosioSlide_ae_velocity hW1 hh1 ha hh (AmbrosioSlide_field_matches hv)).symm
  have he' := ae_restrict_of_ae (s := unitCell) he
  obtain ⟨_, _, hdiv, htv⟩ := FlowSlide_static x y W h a cw hv
  constructor
  · intro φ hφ
    refine (integral_congr_ae ?_).trans (hdiv φ hφ)
    filter_upwards [he'] with p hp
    exact congrArg (fderiv ℝ φ p) hp
  · have heq : Superexponential.totalVariation v =
        Superexponential.totalVariation (slideField x y W h a cw) := by
      unfold Superexponential.totalVariation
      refine iSup_congr fun ψ => iSup_congr fun hψ => iSup_congr fun hnorm => ?_
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [he'] with p hp
      change v (project p) = slideField x y W h a cw (project p) at hp
      rw [hp]
    rw [heq]
    exact htv

end TwoThirds

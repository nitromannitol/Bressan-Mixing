import Superexponential.Ambrosio.MollifyBasic
import Superexponential.Ambrosio.MollifyDiv
import Superexponential.Ambrosio.MollifyCost

/-!
# Mollification of fields on the torus

The mollification `mollify δ (v ∘ project)` of a bounded measurable field `v` on the torus is smooth
and periodic (`mollifySmooth`, in `MollifyBasic`), divergence-free if `v` is (`mollifyDivergenceFree`,
in `MollifyDiv`) and does not increase the cost (`mollifyCost`, in `MollifyCost`). The supporting
lemmas (integrals of periodic functions over the unit cell, integration by parts on the torus,
Fubini for the mollifier) are in `Superexponential.Ambrosio.Mollify`, in `TorusCell` and
`MollifyFubini`.
-/

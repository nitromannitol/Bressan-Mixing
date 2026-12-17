import TwoThirds.Edge1
import TwoThirds.SlideMP

/-!
# Valid moves are a.e. bijections

The slides are measure preserving (`slide_measurePreserving`) and map null sets to null sets
(`slide_image_null`), so the hypothesis `SlideAeBij` of `Edge1.lean` holds, and every valid move
and every composition of valid moves is an a.e. bijection.
-/

namespace TwoThirds

theorem slideAeBij_holds : SlideAeBij := fun x y W h a cw hv =>
  ⟨slide_measurePreserving x y W h a cw hv, fun _ hN => slide_image_null x y W h a cw hv hN⟩

theorem move_aeBij' (μ : Move) (hμ : μ.Valid) : AeBij μ.map :=
  move_aeBij slideAeBij_holds μ hμ

theorem compose_aeBij' (ms : List Move) (h : ∀ μ ∈ ms, μ.Valid) : AeBij (compose ms) :=
  compose_aeBij slideAeBij_holds ms h

end TwoThirds

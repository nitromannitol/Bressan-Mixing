import TwoThirds.EdgeMain
import TwoThirds.PlaceAssembly
import TwoThirds.PlaceMerge
import TwoThirds.Sec4_PlaceUpdates

/-! ## The recursive cost bound and its two consequences -/

namespace TwoThirds

theorem gather_phase : Sec4_GatherPhase :=
  gather_of_compression (Place_merge (Sec4_placeUpdates Place_execute))

theorem section_4 : section_4_statement :=
  section_4_of_edge_gather (lemma_3_1_strong lemma_2_1) gather_phase

theorem proposition_1_3 : proposition_1_3_statement :=
  proposition_1_3_of section_4 lemma_2_3

theorem theorem_1_2 : theorem_1_2_statement :=
  theorem_1_2_of_proposition_1_3 proposition_1_3

end TwoThirds

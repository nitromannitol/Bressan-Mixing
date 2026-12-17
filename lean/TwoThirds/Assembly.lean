import TwoThirds.TrimAssembly
import TwoThirds.GroupEdgePhase
import TwoThirds.Discrete
import TwoThirds.Refine
import TwoThirds.SlideRealize

/-! ## From the strong edge lemma and reserve reassembly to the main results -/

namespace TwoThirds

theorem section_4_of_edge_gather (h31 : Sec4_lemma_3_1_strong) (h : Sec4_GatherPhase) :
    section_4_statement :=
  section_4_of_phases (Sec4_edges_phase h31) h

theorem proposition_1_3_of_edge_gather (h31 : Sec4_lemma_3_1_strong) (h : Sec4_GatherPhase) :
    proposition_1_3_statement :=
  proposition_1_3_of (section_4_of_edge_gather h31 h) lemma_2_3

theorem theorem_1_2_of_edge_gather (h31 : Sec4_lemma_3_1_strong) (h : Sec4_GatherPhase) :
    theorem_1_2_statement :=
  theorem_1_2_of_proposition_1_3 (proposition_1_3_of_edge_gather h31 h)

end TwoThirds

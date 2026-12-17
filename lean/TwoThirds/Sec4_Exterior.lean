import TwoThirds.Edge5
import TwoThirds.SlideAeBijProof

/-!
# Exterior behavior of local refinement programs

The subprograms of a refinement fix the points on their left and apply a rigid vertical
shift to the points on their right. Exterior behavior composes by addition of the shifts,
and determines the agreement of the image on every disjoint column.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- The two exterior maps of a move sequence on a span. -/
def Sec4_Exterior (x y d : ℝ) (ms : List Move) : Prop :=
  (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < x → compose ms z = z) ∧
  (∀ z : TwoTorus, y < rep z.1 → compose ms z = down d z)

theorem Sec4_Exterior.enlarge {x y d x' y' : ℝ} {ms : List Move}
    (h : Sec4_Exterior x y d ms) (hL : x' ≤ x) (hR : y ≤ y') :
    Sec4_Exterior x' y' d ms :=
  ⟨fun z hz hzx => h.1 z hz (lt_of_lt_of_le hzx hL), fun z hzy => h.2 z (hR.trans_lt hzy)⟩

theorem Sec4_Exterior.append {x y d d' : ℝ} {a b : List Move}
    (ha : Sec4_Exterior x y d a) (hb : Sec4_Exterior x y d' b) :
    Sec4_Exterior x y (d + d') (a ++ b) := by
  refine ⟨fun z hz hx => ?_, fun z hy => ?_⟩
  · rw [compose_append, ha.1 z hz hx, hb.1 z hz hx]
  · rw [compose_append, ha.2 z hy, hb.2 (down d z) hy]
    simp [down, sub_sub]

theorem Sec4_Exterior.of_fix {x y : ℝ} {ms : List Move} (hx : 0 ≤ x) (hy : y ≤ 1)
    (h : ∀ z ∉ column x y, compose ms z = z) :
    Sec4_Exterior x y 0 ms := by
  refine ⟨fun z hz hx' => h z ?_, fun z hy' => ?_⟩
  · exact Edge_not_mem_column hx hy (Or.inl ⟨hz, hx'⟩)
  · rw [h z (Edge_not_mem_column hx hy (Or.inr hy'))]
    simp [down]

theorem Sec4_Exterior.agreeLeft {x y d α β : ℝ} {ms : List Move}
    (he : Sec4_Exterior x y d ms) (hv : ∀ μ ∈ ms, μ.Valid)
    (hα : 0 ≤ α) (hβ : β ≤ x) (hx : x ≤ 1)
    {X P : Set TwoTorus} (h : AgreeOn X P (column α β)) :
    AgreeOn (compose ms '' X) P (column α β) := by
  have he' := (image_outside (compose_aeBij' ms hv) he.1 he.2 X).1
  exact Edge_agree_trans
    (Edge_agree_lines ((finite_singleton _).insert _) he' fun z hz =>
      Edge_column_left hα hβ hx hz) h

theorem Sec4_Exterior.agreeRight {x y d α β : ℝ} {ms : List Move}
    (he : Sec4_Exterior x y d ms) (hv : ∀ μ ∈ ms, μ.Valid)
    (hy : 0 ≤ y) (hα : y ≤ α) (hβ : β ≤ 1)
    {X P : Set TwoTorus} (h : AgreeOn X P (column α β)) :
    AgreeOn (compose ms '' X) {z | up d z ∈ P} (column α β) := by
  have he' := (image_outside (compose_aeBij' ms hv) he.1 he.2 X).2
  exact Edge_agree_trans
    (Edge_agree_lines ((finite_singleton _).insert _) he' fun z hz =>
      Edge_column_right hy hα hβ hz)
    (Edge_agree_up d (fun _ => Iff.rfl) h)

end TwoThirds

import TwoThirds.GroupMendSlideEnds
import TwoThirds.Sec4_Exterior

/-!
The end and gap intervals of a group are disjoint and lie inside its span. Their separation
comes from the width of the intervening segment, which has at least one whole cell.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

abbrev GroupMend_Gaps (G : Input) := Fin (G.zip G.tail).length

def GroupMend_gapL (k t : ℕ) (G : Input) (i : GroupMend_Gaps G) : ℝ :=
  (G.zip G.tail)[i.val].1.right k t

def GroupMend_gapR (G : Input) (i : GroupMend_Gaps G) : ℝ :=
  (G.zip G.tail)[i.val].2.left

theorem GroupMend_gapIndex {G : Input} (i : GroupMend_Gaps G) :
    ∃ hi : i.val < G.length, ∃ hj : i.val + 1 < G.length,
      (G.zip G.tail)[i.val] = (G[i.val]'hi, G[i.val + 1]'hj) := by
  have hi := i.isLt
  simp only [List.length_zip, List.length_tail] at hi
  refine ⟨by omega, by omega, ?_⟩
  rw [List.getElem_zip, List.getElem_tail]

theorem GroupMend_segment_width {k t : ℕ} {G : Input} (hG : IsInput k t G) {D : Segment} (hD : D ∈ G) :
    D.left + Par.rho k t ≤ D.right k t := by
  have hn : (1 : ℝ) ≤ D.n := by exact_mod_cast (hG.2.1 D hD).1
  rw [Segment.right]
  linarith [le_mul_of_one_le_left (Sec4_rho_pos k t).le hn]

theorem GroupMend_span_bounds {k t : ℕ} {G : Input} (hG : IsInput k t G) :
    0 ≤ spanLeft G ∧ spanRight k t G ≤ 1 ∧
      ∀ D ∈ G, spanLeft G ≤ D.left ∧ D.right k t ≤ spanRight k t G := by
  have hL : (G.head hG.1).left = spanLeft G := by
    cases G with
    | nil => exact (hG.1 rfl).elim
    | cons D Ds => rfl
  have hR : (G.getLast hG.1).right k t = spanRight k t G := by
    simp [spanRight, List.getLast?_eq_getLast_of_ne_nil hG.1]
  have hmin := (hG.2.1 (G.head hG.1) (List.head_mem hG.1)).2.1
  have hmax := (hG.2.1 (G.getLast hG.1) (List.getLast_mem hG.1)).2.2.1
  rw [hL] at hmin
  rw [hR] at hmax
  refine ⟨hmin, hmax, ?_⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hD
  rw [← hL, ← hR, List.head_eq_getElem, List.getLast_eq_getElem]
  have hsep := List.pairwise_iff_getElem.1 hG.2.2
  have hw := GroupMend_segment_width hG (List.getElem_mem (l := G) (n := 0)
    (List.length_pos_iff.mpr hG.1))
  have hw' := GroupMend_segment_width hG (List.getElem_mem (l := G) (n := G.length - 1)
    (by omega))
  constructor
  · by_cases e : i = 0
    · subst i; exact le_rfl
    · have ho := hsep 0 i (by omega) hi (by omega)
      linarith [Sec4_rho_pos k t]
  · by_cases e : i = G.length - 1
    · subst i; exact le_rfl
    · have ho := hsep i (G.length - 1) hi (by omega) (by omega)
      linarith [Sec4_rho_pos k t]

theorem GroupMend_gap_bounds {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    (i : GroupMend_Gaps G) :
    let a := Par.rho k t / 4
    let L := GroupMend_gapL k t G i
    let R := GroupMend_gapR G i
    spanLeft G + 2 * a ≤ L - a ∧ R + a ≤ spanRight k t G - 2 * a ∧
      a ≤ R - L ∧ Sec4_Mul (Par.rho k t) (R - L) := by
  obtain ⟨hi, hj, he⟩ := GroupMend_gapIndex i
  have hiM : G[i.val]'hi ∈ G := List.getElem_mem _
  have hjM : G[i.val + 1]'hj ∈ G := List.getElem_mem _
  have hiW := GroupMend_segment_width hG.1 hiM
  have hjW := GroupMend_segment_width hG.1 hjM
  have hiB := (GroupMend_span_bounds hG.1).2.2 _ hiM
  have hjB := (GroupMend_span_bounds hG.1).2.2 _ hjM
  have ho := List.pairwise_iff_getElem.1 hG.1.2.2 i.val (i.val + 1) hi hj (by omega)
  have hgap := Sec4_aligned_gap_lower hG.2.1 hiM hjM ho
  have hal := Sec4_aligned_gap hG.2.1 hiM hjM
  dsimp [GroupMend_gapL, GroupMend_gapR]
  rw [he]
  have hρ := Sec4_rho_pos k t
  exact ⟨by linarith [hiB.1], by linarith [hjB.2], by linarith, hal⟩

theorem GroupMend_gap_gap {k t : ℕ} {G : Input} (hG : IsInput k t G)
    {i j : GroupMend_Gaps G} (hij : i < j) :
    GroupMend_gapR G i + Par.rho k t / 4 ≤ GroupMend_gapL k t G j - Par.rho k t / 4 := by
  obtain ⟨hi, hi', hei⟩ := GroupMend_gapIndex i
  obtain ⟨hj, hj', hej⟩ := GroupMend_gapIndex j
  have hw := GroupMend_segment_width hG (List.getElem_mem (l := G) (n := j.val) hj)
  have hout : (G[i.val + 1]'hi').left ≤ (G[j.val]'hj).left := by
    have hle : i.val + 1 ≤ j.val := by exact hij
    rcases lt_or_eq_of_le hle with h | h
    · have ho := List.pairwise_iff_getElem.1 hG.2.2 (i.val + 1) j.val hi' hj h
      have hwi := GroupMend_segment_width hG (List.getElem_mem (l := G) (n := i.val + 1) hi')
      linarith [Sec4_rho_pos k t]
    · simp only [h, le_refl]
  dsimp [GroupMend_gapR, GroupMend_gapL]
  rw [hei, hej]
  linarith [Sec4_rho_pos k t]

theorem GroupMend_gapIndex_cover {G : Input} {p : Segment × Segment} (hp : p ∈ G.zip G.tail) :
    ∃ i : GroupMend_Gaps G, (G.zip G.tail)[i.val] = p := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hp
  exact ⟨⟨i, hi⟩, he⟩

theorem GroupMend_gap_near_segment {k t : ℕ} {G : Input} (hG : IsInput k t G)
    {D : Segment} (hD : D ∈ G) {z : TwoTorus} (hz : z ∈ GroupMend_band D.left (D.right k t))
    (i : GroupMend_Gaps G)
    (hi : z ∈ GroupMend_band (GroupMend_gapL k t G i - Par.rho k t / 4)
      (GroupMend_gapR G i + Par.rho k t / 4)) :
    D = (G.zip G.tail)[i.val].1 ∨ D = (G.zip G.tail)[i.val].2 := by
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.1 hD
  obtain ⟨h0, h1, ei⟩ := GroupMend_gapIndex i
  have hz0 := hz.1
  have hz1 := hz.2
  rw [← ej] at hz0 hz1
  have hi0 := hi.1
  have hi1 := hi.2
  dsimp [GroupMend_gapL, GroupMend_gapR] at hi0 hi1
  rw [ei] at hi0 hi1
  rw [ei, ← ej]
  have hρ := Sec4_rho_pos k t
  have hsort := List.pairwise_iff_getElem.1 hG.2.2
  have hmin (j : ℕ) (hj : j < G.length) :
      (G[j]'hj).left + Par.rho k t ≤ (G[j]'hj).right k t :=
    GroupMend_segment_width hG (List.getElem_mem hj)
  by_cases hji : j < i.val
  · have ho := hsort j i.val hj h0 hji
    exfalso
    linarith [hmin i.val h0]
  by_cases hij : i.val + 1 < j
  · have ho := hsort (i.val + 1) j h1 hj hij
    exfalso
    linarith [hmin (i.val + 1) h1]
  have hcases : j = i.val ∨ j = i.val + 1 := by omega
  rcases hcases with h | h
  · exact Or.inl (by subst j; rfl)
  · exact Or.inr (by subst j; rfl)

theorem GroupMend_left_gap {k t : ℕ} {G : Input} (hG : IsInput k t G) {D : Segment} (hD : D ∈ G) :
    D.left = spanLeft G ∨ ∃ i : GroupMend_Gaps G, D = (G.zip G.tail)[i.val].2 := by
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.1 hD
  by_cases h : j = 0
  · left
    subst j
    cases G with
    | nil => simp at hj
    | cons a as => simpa [spanLeft] using (congrArg Segment.left ej).symm
  · right
    let i : GroupMend_Gaps G := ⟨j - 1, by
      simp only [List.length_zip, List.length_tail]; omega⟩
    refine ⟨i, ?_⟩
    obtain ⟨hi, hi', he⟩ := GroupMend_gapIndex i
    have hij : i.val + 1 = j := by dsimp [i]; omega
    rw [he, ← ej]
    exact getElem_congr_idx hij.symm

theorem GroupMend_right_gap {k t : ℕ} {G : Input} (hG : IsInput k t G) {D : Segment} (hD : D ∈ G) :
    D.right k t = spanRight k t G ∨ ∃ i : GroupMend_Gaps G, D = (G.zip G.tail)[i.val].1 := by
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.1 hD
  by_cases h : j + 1 < G.length
  · right
    let i : GroupMend_Gaps G := ⟨j, by simp only [List.length_zip, List.length_tail]; omega⟩
    refine ⟨i, ?_⟩
    obtain ⟨hi, hi', he⟩ := GroupMend_gapIndex i
    rw [he, ← ej]
  · left
    have hj' : j = G.length - 1 := by omega
    rw [← ej, spanRight, List.getLastD_eq_getLast?, List.getLast?_map,
      List.getLast?_eq_getLast_of_ne_nil hG.1]
    simp only [Option.map_some, Option.getD_some, List.getLast_eq_getElem]
    exact congrArg (Segment.right k t) (getElem_congr_idx hj')

end TwoThirds

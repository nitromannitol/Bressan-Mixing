import TwoThirds.Sec4_GroupPattern
import TwoThirds.Sec4_TrimWidths

/-!
# The inputs formed by trimming

A retained run contains only cells below the retirement threshold, has odd length, and
has the same horizontal bounds as the corresponding cells of the original segment.
The retained segments stay in strict left-to-right order. Thus splitting them at large
gaps produces the group inputs required by the edge and slide phases.
-/

noncomputable section

namespace TwoThirds

theorem Sec4_rawRuns_small (large : ℕ → Bool) (s n : ℕ) :
    ∀ {j m}, Sec4_RawRun.run j m ∈ Sec4_rawRuns large s n →
      ∀ i ∈ List.range' j m, large i = false := by
  induction n generalizing s with
  | zero => simp [Sec4_rawRuns]
  | succ n ih =>
    intro j m hr i hi
    by_cases h : large s = true
    · exact ih (s + 1) (by simpa [Sec4_rawRuns, h] using hr) i hi
    · have hfalse : large s = false := Bool.eq_false_iff.mpr h
      cases hrest : Sec4_rawRuns large (s + 1) n with
      | nil =>
        have he : j = s ∧ m = 1 := by simpa [Sec4_rawRuns, hfalse, hrest] using hr
        obtain ⟨rfl, rfl⟩ := he
        obtain rfl := List.mem_singleton.mp hi
        exact hfalse
      | cons r tail =>
        cases r with
        | large l =>
          have he : (j = s ∧ m = 1) ∨ Sec4_RawRun.run j m ∈ tail := by
            simpa [Sec4_rawRuns, hfalse, hrest] using hr
          rcases he with ⟨rfl, rfl⟩ | htail
          · obtain rfl := List.mem_singleton.mp hi
            exact hfalse
          · exact ih (s + 1) (by rw [hrest]; exact List.mem_cons_of_mem _ htail) i hi
        | run l p =>
          have hhead := Sec4_rawRuns_head large (s + 1) n (.run l p) (by simp [hrest])
          change l = s + 1 ∧ 0 < p at hhead
          obtain ⟨rfl, _⟩ := hhead
          have he : (j = s ∧ m = p + 1) ∨ Sec4_RawRun.run j m ∈ tail := by
            simpa [Sec4_rawRuns, hfalse, hrest] using hr
          rcases he with ⟨rfl, rfl⟩ | htail
          · rw [List.range'_succ, List.mem_cons] at hi
            rcases hi with rfl | hi
            · exact hfalse
            · exact ih (j + 1) (by simp [hrest]) i hi
          · exact ih (s + 1) (by rw [hrest]; exact List.mem_cons_of_mem _ htail) i hi

theorem Sec4_trimPieces_small {k t : ℕ} {D : Segment} {j m : ℕ}
    (h : .keep j m ∈ Sec4_trimPieces k t D) {i : ℕ} (hi : i < m) :
    D.b (j + i) ≤ Par.rho k t / 1024 := by
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.mp h
  have hc : j + i ∈ (Sec4_TrimPiece.keep j m).cells := by
    rw [Sec4_TrimPiece.cells, List.mem_range'_1]
    omega
  have hmem := List.mem_flatMap.mpr ⟨Sec4_TrimPiece.keep j m, hk, hc⟩
  rw [Sec4_trimRun_cells] at hmem
  cases r with
  | large a => simp [Sec4_trimRun] at hk
  | run s n =>
    have he := Sec4_rawRuns_small (fun u => decide (Par.rho k t / 1024 < D.b u))
      0 D.n hr (j + i) hmem
    exact le_of_not_gt (of_decide_eq_false he)

private theorem Sec4_trimSegments_mem {k t : ℕ} {D E : Segment}
    (h : E ∈ Sec4_trimSegments k t D) :
    ∃ j m, Sec4_TrimPiece.keep j m ∈ Sec4_trimPieces k t D ∧ E = Sec4_subsegment k t D j m := by
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
  cases p <;> simp at he
  subst E
  exact ⟨_, _, hp, rfl⟩

private theorem Sec4_subsegment_right (k t : ℕ) (D : Segment) (j m : ℕ) :
    (Sec4_subsegment k t D j m).right k t = D.left + (j + m : ℕ) * Par.rho k t := by
  simp only [Segment.right, Sec4_subsegment, Nat.cast_add]
  ring

private theorem Sec4_trimSegment_bounds {k t : ℕ} {D E : Segment}
    (hE : E ∈ Sec4_trimSegments k t D) : D.left ≤ E.left ∧ E.right k t ≤ D.right k t := by
  obtain ⟨j, m, hj, rfl⟩ := Sec4_trimSegments_mem hE
  have h := (Sec4_trimPieces_keep hj).2.2
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Sec4_rho_pos k t).le), ?_⟩
  rw [Sec4_subsegment_right, Segment.right]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Sec4_rho_pos k t).le)

private def Sec4_RawSeparated : Sec4_RawRun → Sec4_RawRun → Prop
  | .run j m, .run j' m' => 0 < m' → j + m < j'
  | _, _ => True

private theorem Sec4_rawRuns_separated (large : ℕ → Bool) (s n : ℕ) :
    (Sec4_rawRuns large s n).Pairwise Sec4_RawSeparated := by
  induction n generalizing s with
  | zero => simp [Sec4_rawRuns]
  | succ n ih =>
    have ih' := ih (s + 1)
    by_cases h : large s = true
    · simp [Sec4_rawRuns, h, List.pairwise_cons, Sec4_RawSeparated, ih']
    have hf := Bool.eq_false_iff.mpr h
    cases e : Sec4_rawRuns large (s + 1) n with
    | nil => simp [Sec4_rawRuns, hf, e]
    | cons r tail =>
      have hhead := Sec4_rawRuns_head large (s + 1) n r (by simp [e])
      cases r with
      | large l =>
        have hl : l = s + 1 := hhead
        subst l
        have hw : ((Sec4_rawRuns large (s + 1) n).flatMap Sec4_RawRun.cells).Pairwise (· < ·) := by
          rw [Sec4_rawRuns_cells]
          exact List.pairwise_lt_range'
        rw [e] at hw
        have ho := (List.pairwise_cons.mp (List.pairwise_flatMap.mp hw).2).1
        rw [Sec4_rawRuns, if_neg h, e]
        refine List.pairwise_cons.mpr ⟨?_, by rwa [e] at ih'⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · trivial
        cases q with
        | large a => trivial
        | run j m =>
          intro hm
          exact ho _ hq (s + 1) (by simp [Sec4_RawRun.cells]) j
            (List.mem_range'_1.mpr (by omega))
      | run l m =>
        have hl : l = s + 1 := hhead.1
        subst l
        rw [e, List.pairwise_cons] at ih'
        rw [Sec4_rawRuns, if_neg h, e]
        refine List.pairwise_cons.mpr ⟨?_, ih'.2⟩
        intro q hq
        cases q with
        | large a => trivial
        | run j p =>
          intro hp
          have ho := ih'.1 _ hq hp
          change s + (m + 1) < j
          omega

private def Sec4_PiecesSeparated : Sec4_TrimPiece → Sec4_TrimPiece → Prop
  | .keep j m, .keep j' _ => j + m < j'
  | _, _ => True

private theorem Sec4_trimEnd_separated (j m : ℕ) :
    (Sec4_trimEnd j m).Pairwise Sec4_PiecesSeparated := by
  cases m with
  | zero => simp [Sec4_trimEnd]
  | succ m =>
    by_cases h : m % 2 = 0 <;> simp [Sec4_trimEnd, h, Sec4_PiecesSeparated, List.pairwise_cons]

private theorem Sec4_trimRun_separated (r : Sec4_RawRun) :
    (Sec4_trimRun r).Pairwise Sec4_PiecesSeparated := by
  cases r with
  | large j => simp [Sec4_trimRun]
  | run j m =>
    cases m with
    | zero => simp [Sec4_trimRun]
    | succ m =>
      by_cases h : j % 2 = 0
      · simpa [Sec4_trimRun, h] using Sec4_trimEnd_separated j (m + 1)
      · simpa [Sec4_trimRun, h, List.pairwise_cons, Sec4_PiecesSeparated] using
          Sec4_trimEnd_separated (j + 1) m

private theorem Sec4_trimRun_keep_bounds {r : Sec4_RawRun} {j m : ℕ}
    (h : Sec4_TrimPiece.keep j m ∈ Sec4_trimRun r) :
    ∃ a n, r = Sec4_RawRun.run a n ∧ a ≤ j ∧ j + m ≤ a + n ∧ 0 < n := by
  cases r with
  | large j => simp [Sec4_trimRun] at h
  | run a n =>
    have ho := (Sec4_trimRun_keep h).2
    have hm : 0 < m := by obtain ⟨u, hu⟩ := ho; omega
    have hleft : j ∈ (Sec4_TrimPiece.keep j m).cells := List.mem_range'_1.mpr (by omega)
    have hright : j + m - 1 ∈ (Sec4_TrimPiece.keep j m).cells := List.mem_range'_1.mpr (by omega)
    have hleft' := List.mem_flatMap.mpr ⟨Sec4_TrimPiece.keep j m, h, hleft⟩
    have hright' := List.mem_flatMap.mpr ⟨Sec4_TrimPiece.keep j m, h, hright⟩
    rw [Sec4_trimRun_cells, Sec4_RawRun.cells, List.mem_range'_1] at hleft' hright'
    exact ⟨a, n, rfl, hleft'.1, by omega, by omega⟩

private theorem Sec4_trimPieces_separated (k t : ℕ) (D : Segment) :
    (Sec4_trimPieces k t D).Pairwise Sec4_PiecesSeparated := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun r _ => Sec4_trimRun_separated r, (Sec4_rawRuns_separated _ _ _).imp ?_⟩
  intro r r' h p hp q hq
  cases p <;> cases q <;> try trivial
  rename_i j m j' m'
  obtain ⟨a, n, rfl, _, hL, _⟩ := Sec4_trimRun_keep_bounds hp
  obtain ⟨a', n', rfl, hR, _, hn'⟩ := Sec4_trimRun_keep_bounds hq
  have he := h hn'
  change j + m < j'
  omega

theorem Sec4_trimSegments_order (k t : ℕ) (D : Segment) :
    (Sec4_trimSegments k t D).Pairwise (fun E E' => E.right k t < E'.left) := by
  apply List.pairwise_filterMap.mpr
  refine (Sec4_trimPieces_separated k t D).imp ?_
  intro p q hp E hE E' hE'
  cases p <;> simp at hE
  cases q <;> simp at hE'
  subst E
  subst E'
  rename_i a n b m
  rw [Sec4_subsegment_right]
  change D.left + (a + n : ℕ) * Par.rho k t < D.left + b * Par.rho k t
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hp) (Sec4_rho_pos k t))

theorem Sec4_trimInput_order {k t : ℕ} {S : Input} (hS : IsInput k t S) :
    (Sec4_trimInput k t S).Pairwise (fun E E' => E.right k t < E'.left) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun D _ => Sec4_trimSegments_order k t D, hS.2.2.imp ?_⟩
  intro D D' h E hE E' hE'
  exact (Sec4_trimSegment_bounds hE).2.trans_lt (h.trans_le (Sec4_trimSegment_bounds hE').1)

theorem Sec4_trimGroup_ready {k t : ℕ} {S G : Input} (hS : IsInput k t S)
    (hA : Sec4_Aligned k t S) (hG : G ∈ Sec4_groups k t (Sec4_trimInput k t S)) :
    Sec4_GroupInput k t G := by
  have hor := Sec4_trimInput_order hS
  have hsub : List.Sublist G (Sec4_trimInput k t S) := by
    rw [← Sec4_groups_flatten k t (Sec4_trimInput k t S)]
    exact List.sublist_flatten_of_mem hG
  have hmem : ∀ E ∈ G, ∃ D ∈ S, E ∈ Sec4_trimSegments k t D := fun E hE =>
    List.mem_flatMap.mp (Sec4_group_mem hG hE)
  have hall : ∀ E ∈ G, Odd E.n ∧ ∀ j < E.n, E.b j ≤ Par.rho k t / 1024 := by
    intro E hE
    obtain ⟨D, _, hD⟩ := hmem E hE
    obtain ⟨j, n, hkeep, rfl⟩ := Sec4_trimSegments_mem hD
    exact ⟨(Sec4_trimPieces_keep hkeep).2.1, fun i hi => Sec4_trimPieces_small hkeep hi⟩
  refine ⟨⟨Sec4_group_ne_nil hG, ?_, hor.sublist hsub⟩, ?_, hall, Sec4_group_smallGaps hG⟩
  · intro E hE
    obtain ⟨D, hD, hE'⟩ := hmem E hE
    obtain ⟨j, n, hkeep, he⟩ := Sec4_trimSegments_mem hE'
    obtain ⟨_, hn, hright⟩ := Sec4_trimPieces_keep hkeep
    obtain ⟨_, hl, hr, hs⟩ := hS.2.1 D hD
    have hb := Sec4_trimSegment_bounds hE'
    refine ⟨?_, hl.trans hb.1, hb.2.trans hr, ?_⟩
    · rw [he]
      obtain ⟨a, ha⟩ := hn
      change 1 ≤ n
      omega
    · subst E
      intro i hi
      exact hs (j + i) (by change i < n at hi; omega)
  · intro E hE
    exact Sec4_trimInput_aligned hA E (Sec4_group_mem hG hE)

end TwoThirds

import TwoThirds.Charge
import TwoThirds.Sec4_TrimData
import Mathlib.Data.List.Sort

/-!
# The three trim passes

Each task identifies the original cell and the pass on which it is retired.
Sorting the tasks by pass keeps their left-to-right order within a pass.
-/

noncomputable section

namespace TwoThirds

/-- An original cell and the number of the trim pass that retires it. -/
structure Sec4_TrimTask where
  pass : ℕ
  segment : Segment
  index : ℕ

def Sec4_TrimTask.cell (p : Sec4_TrimTask) : Segment × ℕ := (p.segment, p.index)

def Sec4_TrimTask.width (k t : ℕ) (p : Sec4_TrimTask) : ℝ :=
  Par.rho k t - 2 * p.segment.b p.index

def Sec4_trimTask (D : Segment) : Sec4_TrimPiece → Option Sec4_TrimTask
  | .large j => some ⟨0, D, j⟩
  | .first j => some ⟨1, D, j⟩
  | .last j => some ⟨2, D, j⟩
  | .keep _ _ => none

def Sec4_trimTasks (k t : ℕ) (S : Input) : List Sec4_TrimTask :=
  (S.flatMap fun D => (Sec4_trimPieces k t D).filterMap (Sec4_trimTask D)).mergeSort
    (fun a b => decide (a.pass ≤ b.pass))

theorem Sec4_trimTasks_perm (k t : ℕ) (S : Input) :
    (Sec4_trimTasks k t S).Perm
      (S.flatMap fun D => (Sec4_trimPieces k t D).filterMap (Sec4_trimTask D)) :=
  List.mergeSort_perm _ _

theorem Sec4_trimTask_some {D : Segment} {r : Sec4_TrimPiece} {p : Sec4_TrimTask}
    (h : Sec4_trimTask D r = some p) :
    p.segment = D ∧ p.index ∈ r.cells := by
  cases r <;> simp [Sec4_trimTask] at h <;> subst p <;> simp [Sec4_TrimPiece.cells]

theorem Sec4_trimTasks_mem {k t : ℕ} {S : Input} {p : Sec4_TrimTask}
    (hp : p ∈ Sec4_trimTasks k t S) : p.segment ∈ S ∧ p.index < p.segment.n := by
  obtain ⟨D, hD, hp⟩ := List.mem_flatMap.mp ((Sec4_trimTasks_perm k t S).mem_iff.mp hp)
  obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp hp
  obtain ⟨hseg, hi⟩ := Sec4_trimTask_some he
  have h := List.mem_flatMap.mpr ⟨r, hr, hi⟩
  rw [Sec4_trimPieces_cells] at h
  rw [hseg]
  exact ⟨hD, List.mem_range.mp h⟩

private theorem Sec4_trimTasks_cells_sublist (D : Segment) (pieces : List Sec4_TrimPiece) :
    ((pieces.filterMap (Sec4_trimTask D)).map Sec4_TrimTask.index).Sublist
      (pieces.flatMap Sec4_TrimPiece.cells) := by
  induction pieces with
  | nil => simp
  | cons r rs ih =>
    cases r with
    | large j | first j | last j =>
      simpa [Sec4_trimTask, Sec4_TrimPiece.cells, Sec4_TrimTask.index] using ih.cons_cons j
    | keep j n =>
      simpa [Sec4_trimTask, Sec4_TrimPiece.cells] using ih.trans (List.sublist_append_right _ _)

theorem Sec4_trimTasks_cells_nodup {k t : ℕ} {S : Input} (hS : IsInput k t S) :
    ((Sec4_trimTasks k t S).map Sec4_TrimTask.cell).Nodup := by
  rw [((Sec4_trimTasks_perm k t S).map Sec4_TrimTask.cell).nodup_iff, List.map_flatMap]
  have hseg := hS.2.2
  clear hS
  induction S with
  | nil => simp
  | cons D S ih =>
    rw [List.flatMap_cons, List.nodup_append]
    obtain ⟨hL, hR⟩ := List.pairwise_cons.mp hseg
    refine ⟨?_, ih hR, ?_⟩
    · have hn := Sec4_trimTasks_cells_sublist D (Sec4_trimPieces k t D)
      rw [Sec4_trimPieces_cells] at hn
      have hm := (List.Sublist.nodup hn List.nodup_range).map
        (f := fun i => (D, i)) (by intro a b h; exact (Prod.mk.inj h).2)
      rw [List.map_map] at hm
      have he : ∀ q ∈ (Sec4_trimPieces k t D).filterMap (Sec4_trimTask D),
          ((fun i => (D, i)) ∘ Sec4_TrimTask.index) q = q.cell := by
        intro q hq
        obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hq
        simp [Sec4_TrimTask.cell, (Sec4_trimTask_some hr).1]
      rwa [List.map_congr_left he] at hm
    · intro x hx y hy hxy
      subst y
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨E, hE, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hy
      obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp ha
      obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp hb
      have he := congrArg Prod.fst he
      change b.segment = a.segment at he
      rw [(Sec4_trimTask_some hv).1, (Sec4_trimTask_some hu).1] at he
      have hd := hL E hE
      rw [he] at hd
      exact (not_lt_of_ge (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg D.n) (Sec4_rho_pos k t).le))) hd

private theorem Sec4_trimTask_widths (k t : ℕ) (D : Segment) (pieces : List Sec4_TrimPiece) :
    ((pieces.filterMap (Sec4_trimTask D)).map (Sec4_TrimTask.width k t)).sum =
      ((pieces.filterMap Sec4_TrimPiece.retired).flatMap fun j =>
        [Sec4_halfOrdinaryWidth k t D j, Sec4_halfOrdinaryWidth k t D j]).sum := by
  induction pieces with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | large j | first j | last j =>
      change Par.rho k t - 2 * D.b j +
          ((ps.filterMap (Sec4_trimTask D)).map (Sec4_TrimTask.width k t)).sum =
        Sec4_halfOrdinaryWidth k t D j + (Sec4_halfOrdinaryWidth k t D j +
          ((ps.filterMap Sec4_TrimPiece.retired).flatMap fun i =>
            [Sec4_halfOrdinaryWidth k t D i, Sec4_halfOrdinaryWidth k t D i]).sum)
      rw [ih]
      unfold Sec4_halfOrdinaryWidth
      ring
    | keep j n => exact ih

theorem Sec4_trimTasks_width (k t : ℕ) (S : Input) :
    ((Sec4_trimTasks k t S).map (Sec4_TrimTask.width k t)).sum + activeWidth k t (Sec4_trimInput k t S) =
      activeWidth k t S := by
  rw [((Sec4_trimTasks_perm k t S).map (Sec4_TrimTask.width k t)).sum_eq, List.map_flatMap]
  have hsum : (S.flatMap (fun D =>
        ((Sec4_trimPieces k t D).filterMap (Sec4_trimTask D)).map (Sec4_TrimTask.width k t))).sum =
      (S.flatMap (Sec4_trimmedWidths k t)).sum := by
    induction S with
    | nil => rfl
    | cons D S ih =>
      simp only [List.flatMap_cons, List.sum_append, ih, Sec4_trimmedWidths]
      rw [Sec4_trimTask_widths]
  rw [hsum]
  exact Sec4_trimInput_width k t S

private theorem Sec4_trimTask_length (D : Segment) (pieces : List Sec4_TrimPiece) :
    (pieces.filterMap (Sec4_trimTask D)).length =
      (pieces.filterMap (fun | .large j => some j | _ => none)).length +
      (pieces.filterMap (fun | .first j => some j | _ => none)).length +
      (pieces.filterMap (fun | .last j => some j | _ => none)).length := by
  induction pieces with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp [Sec4_trimTask] at *
    all_goals omega

theorem Sec4_trimTasks_count (k t : ℕ) (S : Input) :
    ((Sec4_trimTasks k t S).length : ℝ) = ChargeRetired k t S := by
  rw [(Sec4_trimTasks_perm k t S).length_eq]
  unfold ChargeRetired
  induction S with
  | nil => simp
  | cons D S ih =>
    simp only [List.flatMap_cons, List.length_append, Nat.cast_add, List.map_cons, List.sum_cons, ih]
    congr 1
    have he : ((Sec4_trimPieces k t D).filterMap (Sec4_trimTask D)).length =
        (Sec4_trimRetireOrder k t D).length := by
      unfold Sec4_trimRetireOrder
      simp only [List.length_append]
      exact Sec4_trimTask_length D (Sec4_trimPieces k t D)
    exact_mod_cast he

end TwoThirds

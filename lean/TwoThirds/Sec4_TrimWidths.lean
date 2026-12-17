import TwoThirds.Sec4_Trim

/-!
# The trim partition and its width budget

The two finish calls of every retired cell use its ordinary width. The retained pieces
become the group's input segments. Together these use exactly the input's active width.
The order of the actual calls is large cells, left parity corrections, then right parity
corrections, traversing the cells from left to right within each of these three phases.
-/

noncomputable section

namespace TwoThirds

/-- This piece contributes a retired cell if it was removed at either trim pass. -/
def Sec4_TrimPiece.retired : Sec4_TrimPiece → Option ℕ
  | .large j | .first j | .last j => some j
  | .keep _ _ => none

/-- The surviving segments obtained from trimming one segment. -/
def Sec4_trimSegments (k t : ℕ) (D : Segment) : Input :=
  (Sec4_trimPieces k t D).filterMap fun
    | .keep j n => some (Sec4_subsegment k t D j n)
    | _ => none

/-- The retained segments of an input, before splitting into groups. -/
def Sec4_trimInput (k t : ℕ) (S : Input) : Input :=
  S.flatMap (Sec4_trimSegments k t)

/-- The width of either ordinary part of a retired cell. -/
def Sec4_halfOrdinaryWidth (k t : ℕ) (D : Segment) (j : ℕ) : ℝ :=
  Par.rho k t / 2 - D.b j

/-- The widths of the two finish calls of each retired cell. -/
def Sec4_trimmedWidths (k t : ℕ) (D : Segment) : List ℝ :=
  ((Sec4_trimPieces k t D).filterMap Sec4_TrimPiece.retired).flatMap fun j =>
    [Sec4_halfOrdinaryWidth k t D j, Sec4_halfOrdinaryWidth k t D j]

private theorem Sec4_range_sum (f : ℕ → ℝ) (j n : ℕ) :
    ((List.range' j n).map f).sum = ∑ i ∈ Finset.range n, f (j + i) := by
  rw [List.range'_eq_map_range, List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  rfl

private theorem Sec4_trim_sum (k t : ℕ) (D : Segment) (pieces : List Sec4_TrimPiece) :
    (((pieces.filterMap Sec4_TrimPiece.retired).flatMap fun j =>
      [Sec4_halfOrdinaryWidth k t D j, Sec4_halfOrdinaryWidth k t D j]).sum) +
      activeWidth k t (pieces.filterMap fun
        | .keep j n => some (Sec4_subsegment k t D j n)
        | _ => none) =
    ((pieces.flatMap Sec4_TrimPiece.cells).map fun j => Par.rho k t - 2 * D.b j).sum := by
  induction pieces with
  | nil => simp [activeWidth]
  | cons p pieces ih =>
    cases p with
    | large j | first j | last j =>
      simp only [Sec4_TrimPiece.retired, Sec4_TrimPiece.cells, List.filterMap_cons,
        List.flatMap_cons, List.cons_append, List.nil_append,
        List.map_cons, List.sum_cons, Sec4_halfOrdinaryWidth] at ih ⊢
      linarith
    | keep j n =>
      simp only [Sec4_TrimPiece.retired, Sec4_TrimPiece.cells, List.filterMap_cons,
        List.flatMap_cons, List.map_append, List.sum_append,
        activeWidth, List.map_cons, List.sum_cons, Sec4_subsegment] at ih ⊢
      rw [Sec4_range_sum]
      linarith

theorem Sec4_trimSegment_width (k t : ℕ) (D : Segment) :
    (Sec4_trimmedWidths k t D).sum + activeWidth k t (Sec4_trimSegments k t D) =
      activeWidth k t [D] := by
  unfold Sec4_trimmedWidths Sec4_trimSegments
  rw [Sec4_trim_sum, Sec4_trimPieces_cells, List.range_eq_range', Sec4_range_sum]
  simp [activeWidth]

/-- The widths of all finish calls of `trim`, plus the width left in its retained segments,
give the width at the start of the refinement. -/
theorem Sec4_trimInput_width (k t : ℕ) (S : Input) :
    (S.flatMap (Sec4_trimmedWidths k t)).sum + activeWidth k t (Sec4_trimInput k t S) =
      activeWidth k t S := by
  induction S with
  | nil => simp [Sec4_trimInput, activeWidth]
  | cons D S ih =>
    have h := Sec4_trimSegment_width k t D
    simp only [Sec4_trimInput, List.flatMap_cons, activeWidth, List.map_cons, List.sum_cons,
      List.sum_nil, List.map_nil, add_zero, List.map_append, List.sum_append] at h ih ⊢
    linarith

theorem Sec4_subsegment_aligned {k t : ℕ} {D : Segment} (hD : Sec4_Mul (Par.rho k t) D.left)
    (j n : ℕ) : Sec4_Mul (Par.rho k t) (Sec4_subsegment k t D j n).left :=
  hD.add ⟨j, by simp⟩

theorem Sec4_trimInput_aligned {k t : ℕ} {S : Input} (hS : Sec4_Aligned k t S) :
    Sec4_Aligned k t (Sec4_trimInput k t S) := by
  intro D hD
  obtain ⟨E, hE, hD⟩ := List.mem_flatMap.mp hD
  obtain ⟨p, _, he⟩ := List.mem_filterMap.mp hD
  cases p <;> simp at he
  subst D
  exact Sec4_subsegment_aligned (hS E hE) _ _

/-- The phase order of the retired cells of a segment. -/
def Sec4_trimRetireOrder (k t : ℕ) (D : Segment) : List ℕ :=
  let pieces := Sec4_trimPieces k t D
  (pieces.filterMap fun | .large j => some j | _ => none) ++
    (pieces.filterMap fun | .first j => some j | _ => none) ++
    (pieces.filterMap fun | .last j => some j | _ => none)

end TwoThirds

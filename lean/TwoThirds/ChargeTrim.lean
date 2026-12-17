import TwoThirds.ChargeTrimRuns

/-! ## Accounting for the retained columns and all three kinds of retirement -/

noncomputable section
namespace TwoThirds

private theorem charge_range_sum (f : ℕ → ℝ) (j n : ℕ) :
    ((List.range' j n).map f).sum = ∑ i ∈ Finset.range n, f (j + i) := by
  rw [List.range'_eq_map_range, List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  rfl

theorem ChargeDelta.pieces (k t : ℕ) (D : Segment) (ps : List Sec4_TrimPiece) :
    ChargeColumns k t (ChargeKeep k t D ps) +
      55 * ChargeUnit k t * (ChargeKeep k t D ps).length + 5 * ChargeUnit k t * ChargeDropped ps =
      ((ps.flatMap Sec4_TrimPiece.cells).map (fun i => ChargeHole k t (D.b i))).sum +
      (ps.map (ChargeDelta k t D)).sum ∧
    ChargeCells (ChargeKeep k t D ps) + ChargeDropped ps =
      ((ps.flatMap Sec4_TrimPiece.cells).length : ℝ) := by
  induction ps with
  | nil => simp [ChargeColumns, ChargeCells, ChargeKeep, ChargeDropped]
  | cons p ps ih =>
    cases p <;>
      simp only [ChargeKeep, ChargeDropped, ChargeColumns, ChargeCells, List.filterMap_cons,
        List.flatMap_cons, Sec4_TrimPiece.cells, Sec4_TrimPiece.retired, ChargeDelta,
        List.cons_append, List.nil_append, List.map_cons, List.map_append, List.sum_append,
        List.sum_cons, List.length_cons, List.length_append, List.length_range', Nat.cast_add,
        Nat.cast_one, Sec4_subsegment, charge_range_sum] at ih ⊢ <;>
      constructor <;> linarith only [ih.1, ih.2]

theorem ChargeDelta.segment (k t : ℕ) (D : Segment) (hb : ∀ i < D.n, 0 ≤ D.b i) :
    ChargeColumns k t (Sec4_trimSegments k t D) +
      55 * ChargeUnit k t * (Sec4_trimSegments k t D).length +
      5 * ChargeUnit k t * (Sec4_trimRetireOrder k t D).length ≤
      (∑ j ∈ Finset.range D.n, ChargeHole k t (D.b j)) + 100 * ChargeUnit k t ∧
    ChargeCells (Sec4_trimSegments k t D) + (Sec4_trimRetireOrder k t D).length = (D.n : ℝ) := by
  have h := ChargeDelta.pieces k t D (Sec4_trimPieces k t D)
  rw [ChargeDropped.order, Sec4_trimPieces_cells, List.length_range,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at h
  have e : ((Sec4_trimPieces k t D).map (ChargeDelta k t D)).sum ≤ 65 * ChargeUnit k t :=
    (ChargeRuns.le hb 0 D.n (by omega)).1
  exact ⟨h.1.le.trans (add_le_add le_rfl (e.trans (by linarith [ChargeUnit.nonneg k t]))), h.2⟩

theorem ChargeDelta.trim (k t : ℕ) (S : Input) (hb : ∀ D ∈ S, ∀ i < D.n, 0 ≤ D.b i) :
    ChargeColumns k t (Sec4_trimInput k t S) +
      55 * ChargeUnit k t * (Sec4_trimInput k t S).length +
      5 * ChargeUnit k t * ChargeRetired k t S ≤
      ChargeColumns k t S + 100 * ChargeUnit k t * S.length ∧
    ChargeCells (Sec4_trimInput k t S) + ChargeRetired k t S = ChargeCells S := by
  induction S with
  | nil => simp [ChargeRetired, ChargeCells, ChargeColumns, Sec4_trimInput]
  | cons D S ih =>
    have h := ChargeDelta.segment k t D (hb D List.mem_cons_self)
    have ht := ih (fun E hE => hb E (List.mem_cons_of_mem _ hE))
    simp only [Sec4_trimInput, List.flatMap_cons, ChargeColumns, ChargeCells, ChargeRetired,
      List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.length_cons,
      List.length_append, Nat.cast_add, Nat.cast_one] at h ht ⊢
    constructor
    · linarith only [h.1, ht.1]
    · linarith only [h.2, ht.2]

end TwoThirds

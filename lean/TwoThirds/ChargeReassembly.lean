import TwoThirds.ChargeWeight

/-! ## Potential of the recut segments and their inherited gaps -/

noncomputable section
namespace TwoThirds

/-- Increment for new columns per old cell, including the last term of the old weight. -/
def ChargeNew (k t : ℕ) : ℝ :=
  (Par.Lambda k : ℝ) * Par.w k t + 1000001 * (Par.Lambda k : ℝ) ^ 2 *
    (2 * Par.g k t + 3 * Par.w k t / 2)

theorem ChargeHole.recut {k t : ℕ} {D : Segment} {j : ℕ} (hb : 0 ≤ D.b j)
    (hb' : D.b j ≤ Par.rho k t) :
    ChargeHole k (t + 1) ((Sec4_nextSegment k t D).b (2 * j)) +
      ChargeHole k (t + 1) ((Sec4_nextSegment k t D).b (2 * j + 1)) +
      (Par.Lambda k : ℝ) * D.b j ≤ ChargeHole k t (D.b j) + ChargeNew k t := by
  rw [Sec4_nextSegment_inherited, Sec4_nextSegment_new]
  have e : (if j + 1 = D.n then (0 : ℝ) else 3 * Par.w k t / 2) ≤ 3 * Par.w k t / 2 := by
    split <;> linarith [Sec4_w_pos k t]
  have h := mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ 1000001 * (Par.Lambda k : ℝ) ^ 2)
  unfold ChargeNew
  linarith only [h, ChargeHole.inherit hb hb', ChargeHole.upper k (t+1)
    ((if j + 1 = D.n then 0 else 3 * Par.w k t / 2) + Par.g k t)]

theorem ChargeColumns.recut {k t : ℕ} {G : Input} (h : IsInput k t G) :
    ChargeColumns k (t + 1) (Sec4_nextGroup k t G) + (Par.Lambda k : ℝ) * ChargeHoles G ≤
      ChargeColumns k t G + ChargeNew k t * ChargeCells G := by
  simp only [ChargeColumns, ChargeHoles, ChargeCells, Sec4_nextGroup, List.map_map,
    ← List.sum_map_mul_left, ← List.sum_map_add]
  apply List.sum_le_sum
  intro D hD
  have hc : ∀ j ∈ Finset.range D.n,
      ChargeHole k (t + 1) ((Sec4_nextSegment k t D).b (2 * j)) +
        ChargeHole k (t + 1) ((Sec4_nextSegment k t D).b (2 * j + 1)) +
        (Par.Lambda k : ℝ) * D.b j ≤ ChargeHole k t (D.b j) + ChargeNew k t := by
    intro j hj
    obtain ⟨_, h0, h1⟩ := (h.2.1 D hD).2.2.2 j (Finset.mem_range.mp hj)
    exact ChargeHole.recut h0 (by linarith)
  simp only [Function.comp_apply, show (Sec4_nextSegment k t D).n = 2 * D.n from rfl,
    Tree_sum_range_two_mul, Finset.mul_sum]
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_comm (D.n : ℝ)] using Finset.sum_le_sum hc

theorem ChargeGaps.cons (k t : ℕ) (D E : Segment) (S : Input) :
    ChargeGaps k t (D :: E :: S) =
      ChargeCap (Par.H k) k t (E.left - D.right k t) + ChargeGaps k t (E :: S) := by
  simp [ChargeGaps]

theorem ChargeGaps.recut (k t : ℕ) (G : Input) (h : G.IsChain fun D E =>
    E.left - D.right k t < Par.H k t) :
    ChargeGaps k (t + 1) (Sec4_nextGroup k t G) + Sec4_groupGapWidth k t G ≤
      ChargeGaps k t G + Par.rho k t * G.length := by
  induction G with
  | nil => simp [Sec4_nextGroup, ChargeGaps, Sec4_groupGapWidth]
  | cons D G ih =>
    cases G with
    | nil => simpa [Sec4_nextGroup, ChargeGaps, Sec4_groupGapWidth] using (Sec4_rho_pos k t).le
    | cons E G =>
      obtain ⟨hgap, htail⟩ := List.isChain_cons_cons.mp h
      have e := ChargeCap.step (Par.H k) k t (E.left - D.right k t)
      rw [min_eq_left hgap.le, Sec4_H_add_k] at e
      have eg : Sec4_groupGapWidth k t (D :: E :: G) =
          E.left - D.right k t + Sec4_groupGapWidth k t (E :: G) := by
        simp [Sec4_groupGapWidth]
      rw [eg, ChargeGaps.cons, show Sec4_nextGroup k t (D :: E :: G) =
        Sec4_nextSegment k t D :: Sec4_nextSegment k t E :: Sec4_nextGroup k t G from rfl,
        ChargeGaps.cons, Sec4_nextSegment_right, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ih' := ih htail
      change ChargeGaps k (t + 1) (Sec4_nextSegment k t E :: Sec4_nextGroup k t G) +
        Sec4_groupGapWidth k t (E :: G) ≤ _ at ih'
      rw [show (Sec4_nextSegment k t E).left = E.left from rfl]
      linarith only [e, ih']

end TwoThirds
